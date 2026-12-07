# A Note on Confluence in Typed Probabilistic Lambda Calculi (`arXiv:2106.06633`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Rafael Romero and Alejandro Díaz-Caro, *"A Note on Confluence in Typed Probabilistic Lambda Calculi"* (`arXiv:2106.06633`, LSFA 2021, EPTCS 357), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Note on Confluence in Typed Probabilistic Lambda Calculi*
- **Author(s)**: Rafael Romero, Alejandro Díaz-Caro
- **Copyright**: Copyright © 2021 Rafael Romero, Alejandro Díaz-Caro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.06633 (`arXiv:2106.06633`); DOI: https://doi.org/10.4204/EPTCS.357.2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2106_06633` and are re-exported by `Papers/arxiv_2106_06633.lean`. The formalization reuses `Mathlib`'s `PMF` (`Mathlib.Probability.ProbabilityMassFunction.*`) for probability distributions over terms and `Cslib`'s abstract rewriting (`Cslib.Foundations.Relation.{Confluence, Termination, RelatesInSteps}`) and locally nameless lambda-calculus infrastructure (`Cslib.Foundations.Data.HasFresh`, `Cslib.Languages.LambdaCalculus.LocallyNameless.{Context, Stlc.Basic}`).

| Module | Contents |
| :--- | :--- |
| `Syntax.lean` | Simple types `Ty` (`𝔹`, `A → B`), locally nameless $\lambda_\circ$ terms `Term`, opening/closing, capture-avoiding substitution, local closure, free-variable counting, and Lemma 4.2 (`lem:subst`). |
| `ProbRewriting.lean` | Fair-coin `halfPMF`, convex distribution lifting (`ConvexStep`, `DistStep`, `DistSteps`), Probabilistic Newman's Lemma (`probabilistic_newman`, Section 2), and deterministic strategy confluence (`deterministic_strategy_confluent`, Section 3.1). |
| `Reduction.lean` | Table 1 (`tab:TRS`) probabilistic rewrite system (`Step`, `WeightedStep`, `WeightedSteps`), equivalence `weightedStep_iff_step`, Lemma 4.3 (`lem:distRed`), and Figure 1 (`fig:noconfl`) non-confluence counterexample (`not_probConfluent_lambdaCoin`). |
| `Typing.lean` | Simple (Table 2, `HasType`), affine (Table 3, `HasAffineType`), and sub-affine (Section 4, `HasSubAffineType`) type systems, weakening, substitution, subject reduction, and canonical forms. |
| `StrongNormalization.lean` | Strong normalization of simply typed $\lambda_\circ$ (`HasType.sn`, Section 2) via Girard–Tait reducibility candidates, with corollaries for affine and sub-affine terms. |
| `Strategies.lean` | Deterministic normalizing call-by-name (`StepCBN`) and call-by-value (`StepCBV`) strategies, their probabilistic confluence (`cbn_probConfluent`, `cbv_probConfluent`), and Figure 1 paths (`cbn_fig1_right`, `cbv_fig1_left`). |
| `Internalised.lean` | Extended syntax with internalised probabilistic choice `t ⊕_p r` (`InternalTerm`, `InternalTerm.toPMF`), deterministic rule `○ → 0 ⊕_{1/2} 1` (`InternalTerm.InternalStep`), unconditional confluence (`InternalTerm.internalStep_confluent`), and Figure 1 convergence (`InternalTerm.internal_fig1_join`). |
| `Affine.lean` | Affine occurrence bound (`HasAffineType.countFVar_le_one`), untypability of Figure 1's term (`counterexampleTerm_not_affine_typable`), Lemma 3.1 repair + counterexample + Section 3.3 remark, and global probabilistic confluence of affine $\lambda_\circ$ (`affine_probConfluent`). |
| `SubAffineSemantics.lean` | Multi-affine affine-space denotational semantics (`AffSpace`, `semSpace`, `SubAffineDeriv`, `denote`), derivation substitution and reduction soundness, and derivation-independent base-type normal-form invariance (`semBool_distSteps`). |
| `SubAffine.lean` | Elimination contexts (`ElimCtx`, `IsElimCtx`), Definition 4.1 (`CompEquiv`), Section 4 syntactic non-confluence example (`not_probConfluent_subAffine`, `subAffine_example_eval_bool`), and **Theorem 4.4** (`subAffine_computational_confluence`, `subAffine_compEquiv_forall_paths`). |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2106_06633.*`) |
| :--- | :--- |
| Figure 1 (`fig:noconfl`, L87–97) | `counterexampleTerm`, `counterexampleTerm_hasType`, `fig1_left_reduction`, `fig1_right_reduction`, `not_probConfluent_lambdaCoin` |
| Section 2 syntax & Table 1 (`tab:TRS`, L110–151) | `Term`, `Step`, `WeightedStep`, `WeightedSteps`, `weightedStep_iff_step` |
| Section 2 Table 2 (`tab:TS`, L153–177) | `Ty`, `HasType`, `HasType.subject_reduction` |
| Section 2 Strong Normalization & Probabilistic Newman (L179–180) | `HasType.sn`, `probabilistic_newman_unique_nf`, `probabilistic_newman` |
| Section 3.1 Strategies (`sec:strategy`, L191–195) | `deterministic_strategy_confluent`, `StepCBN`, `StepCBV`, `cbn_probConfluent`, `cbv_probConfluent`, `cbn_fig1_right`, `cbv_fig1_left` |
| Section 3.2 Internalising probabilities (`sec:circulito`, L196–207) | `InternalTerm`, `InternalTerm.toPMF`, `InternalTerm.InternalStep`, `InternalTerm.InternalPar.diamond`, `InternalTerm.internalStep_confluent`, `InternalTerm.internal_fig1_join` |
| Section 3.3 Affine type system (`tab:AffineTS`, L209–248) | `HasAffineType`, `HasAffineType.countFVar_le_one`, `counterexampleTerm_not_affine_typable`, `affine_local_confluence`, `affine_probConfluent` |
| Section 3.3 Lemma 3.1 & Remark (L241–244) | `affine_subst_step_of_mem_fv`, `affine_subst_step_or_eq`, `affine_subst_step_counterexample`, `nonAffine_subst_coin_example` |
| Section 4 Sub-affine example (L263–293) | `subAffineExampleTerm_hasSubAffineType`, `subAffine_example_left`, `subAffine_example_right`, `not_probConfluent_subAffine`, `subAffine_example_eval_bool` |
| Section 4 Elimination contexts & Definition 4.1 (L294–309) | `ElimCtx`, `IsElimCtx`, `CompEquiv`, `CompEquiv.symm`, `CompEquiv.trans` |
| Section 4 Lemma 4.2 (`lem:subst`, L313–316) | `Term.subst_subst`, `Term.subst_subst_eq_var_counterexample` |
| Section 4 Lemma 4.3 (`lem:distRed`, L318–321) | `Step.subst`, `DistSteps.subst_dist`, `DistSteps.subst` |
| Section 4 Theorem 4.4 (`thm:confmodulo`, L323–424) | `subAffine_computational_confluence`, `subAffine_compEquiv_forall_paths`, `subAffine_theorem_nonvacuity` |

## Formalization Notes

1. **Lemma 3.1 (`main.tex:241–243`, `arXiv:2106.06633`) — Affine weakening when $x \notin \mathsf{FV}(t)$:**
   The source states *"If $r \to_p s$ then $t[r/x] \to_p t[s/x]$"* for affine-typed terms $t$. Because the affine typing rules in Table 3 permit weakening (for instance $\Gamma, x : \mathbb{B} \vdash 0 : \mathbb{B}$), a free variable $x$ may occur either zero times or once in $t$. When $x \notin \mathsf{FV}(t)$, substitution leaves $t$ unchanged ($t[r/x] = t = t[s/x]$), so $t[r/x]$ need not take a one-step reduction to $t[s/x]$; this is witnessed under standard Lean axioms by `Papers.arxiv_2106_06633.affine_subst_step_counterexample` (taking $t = 0$, $x = 0$, $r = \circ \to_{1/2} 1 = s$). Adding the condition $x \in \mathsf{FV}(t)$ (so $x$ occurs free exactly once in $t$) recovers the exact one-step conclusion (`Papers.arxiv_2106_06633.affine_subst_step_of_mem_fv`), while for general affine terms the reflexive dichotomy $(x \notin \mathsf{FV}(t) \land t[r/x] = t[s/x]) \lor t[r/x] \to_p t[s/x]$ holds (`Papers.arxiv_2106_06633.affine_subst_step_or_eq`), and is sufficient to close the critical pair in `affine_local_confluence` and prove global probabilistic confluence (`affine_probConfluent`).

2. **Lemma 4.2 (`lem:subst`, `main.tex:313–316`, `arXiv:2106.06633`) — Distinct variables $x \neq y$:**
   The source states *"Let $y \notin \mathsf{FV}(r)$, then $t[q/y][r/x] = t[r/x][q[r/x]/y]$"*, leaving the standard distinct-variable side condition $x \neq y$ implicit. If $x = y$, the identity fails even when $y \notin \mathsf{FV}(r)$, as witnessed by `Papers.arxiv_2106_06633.Term.subst_subst_eq_var_counterexample` ($t = x$, $q = 1$, $r = 0$, $x = y$). Explicitly adding `x ≠ y` alongside `y ∉ r.fv` yields `Papers.arxiv_2106_06633.Term.subst_subst`.
