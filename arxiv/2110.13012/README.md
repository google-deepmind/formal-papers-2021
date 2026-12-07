# Parameterized Convexity Testing (`arXiv:2110.13012`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package is a Lean 4 (`v4.36.0`) formalization of all compiled definitions, observations,
facts, claims, lemmas, algorithms, and theorems of Abhiruk Lahiri, Ilan Newman, and Nithin Varma,
*Parameterized Convexity Testing* (`arXiv:2110.13012`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero megatheorem axioms,
and zero conjecture axioms.

## Source & Attribution

- **Title**: *Parameterized Convexity Testing*
- **Author(s)**: Abhiruk Lahiri, Ilan Newman, Nithin Varma
- **Copyright**: Copyright © 2021 Abhiruk Lahiri, Ilan Newman, Nithin Varma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.13012 (`arXiv:2110.13012v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

The oracle query and property-testing framework in `Papers.arxiv_2110_13012.Defs` is built
directly on `Cslib.OracleComp`, `Cslib.ProbOracleComp`, `Cslib.ProbComp`,
`Cslib.OracleComp.IsQueryBounded`, `Cslib.ProbOracleComp.IsQueryBounded`,
`Cslib.ProbOracleComp.QueriesSatisfy`, and `Cslib.Code.decodeLaw` from `Cslib` / `CslibFrontier`,
together with Mathlib's `hammingDist`, `Finset.orderEmbOfFin`, `Matrix.cramer`, and real logarithm
and exponential bounds. Every theorem, lemma, algorithm, and proof in the paper—including the
unconditional adaptive lower bound of Section 5 (proved directly via Yao's principle, integer-lattice
Faber–Schauder sawtooth distributions, Cramer-shift pivot arguments, one-sided Markov truncation,
and piecewise-linear stretching)—is formalized from first principles inside
`namespace Papers.arxiv_2110_13012`, using zero-based `Fin n` domains and eliminating the
paper's simplifying divisibility assumptions ($s/\varepsilon \mid n$ in Section 4 and $s \mid n$ in
Section 5) via explicit floor/ceiling block sizes and tail extension.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2110_13012.Defs` | Section 2 preliminaries (`IsConvexOn`, `IsConvex`, `discreteDeriv`, `HasAtMostDerivs`, `pointOrder`, Fact 2.1, convex extension, `IsFarFromConvexOn`, `IsFarFromConvex`, Section 2 distance separation) and oracle/tester definitions |
| `Papers.arxiv_2110_13012.TwoDerivatives` | Section 3 adaptive 5-query exact convexity decider for `s ≤ 2` (Observation 3.1, Algorithm 1 `alg:determine-test`, Remark 3.2 note & repairs, Lemma 3.3, Theorem 1.1) |
| `Papers.arxiv_2110_13012.TwoDerivativesNonadaptive` | Section 3.1 nonadaptive exactness lower bound and repaired deterministic nonadaptive `O(1/ε)`-query 1-sided error `ε`-tester (Algorithm 2 `alg:nonadaptive-test`, Claim 3.4, Theorem 1.2) |
| `Papers.arxiv_2110_13012.SubdomainTester` | Appendix A test-set hierarchy (Definition A.1, Lemmas A.2 and A.3), Algorithm 4 (`alg:pseudo-er-POT-convexity`), and Theorem 4.1 (`thm:belovs-pseudo-er-POT`) |
| `Papers.arxiv_2110_13012.GeneralTester` | Section 4 boundary-pair/interval tester (Algorithm 3 `alg:convexity-r-derivative-tester`, Lemma 4.2, Theorem 1.3) achieving `O((log s) / ε)` nonadaptive 1-sided error queries |
| `Papers.arxiv_2110_13012.YaoSawtooth` | Yao's minimax principle for `RandAlgo n`, deterministic query traces, dyadic sawtooth basis, and Faber–Schauder convexity and interpolated `(1/4)`-farness |
| `Papers.arxiv_2110_13012.LowerBoundCore` | Greedy pivot selection, Cramer's-rule integer lattice shifts, and core `Ω(log m)` adaptive distinguishing bound on `Fin (2^L + 1)` |
| `Papers.arxiv_2110_13012.StretchGlue` | Yao two-distribution helper, Section 5 piecewise-linear stretching reduction (`stretchFunc`, `simStretch`), and multi-block Faber–Schauder gluing (`blockBase`, `glueFS`) |
| `Papers.arxiv_2110_13012.LowerBound` | Section 5 unconditional adaptive lower bound `Ω((log (ε * s)) / ε)` across all three parameter regimes (Lemma 5.1, Theorem 1.4) and non-vacuity witness |

## Formalized Results

All compiled items in `main.tex` are formalized (blocks wrapped in `\ignore{...}` such as the
commented-out `obs:1`, `algo:convexity-2-tester`, and `lem:2deriv` do not appear in the compiled
paper and are excluded):

| Paper item (`main.tex` line) | Lean declaration (`Papers.arxiv_2110_13012.*`) |
| :--- | :--- |
| Convexity (`eq:convex`, L124–129) | `IsConvexOn`, `IsConvex`, `isConvexOn_iff_mul` |
| Discrete derivatives & monotonicity (L132–135) | `discreteDeriv`, `numDiscreteDerivs`, `HasAtMostDerivs`, `isConvex_iff_monotone_discreteDeriv`, `isConvex_of_hasAtMostDerivs_one` |
| Fact 2.1 (L138–140) | `exists_consecutive_violation_of_not_isConvexOn` |
| Convexity vs. derivative-monotonicity distance example (L143–149) | `stepFunc_far_from_convex_small_deriv_dist` |
| `ε`-farness & basic/standard testers (L153–157) | `IsFarFromConvexOn`, `IsFarFromConvex`, `IsBasicTesterOn`, `IsConvexityTester`, `IsOneSidedConvexityTester`, `IsDetOneSidedConvexityTester`, `IsDetConvexityDecider` |
| Observation 3.1 (`obs:0.2`, L176–183) | `twoPiecewiseLinear`, `isConvex_twoPiecewiseLinear`, `convex_two_derivs_eq_twoPiecewiseLinear` |
| Algorithm 1 (`alg:determine-test`, L206–217) | `adaptiveTwoDerivAlgo`, `isQueryBounded_adaptiveTwoDerivAlgo` |
| Remark 3.2 (L230–234) | `remark_intersection_counterexample`, `exists_intersection_of_distinct_endpoint_derivs`, `exists_intersection_of_endpoint_convex` (see Formalization Notes) |
| Lemma 3.3 (L236–240) | `lemma_adaptive_two_derivs` |
| Theorem 1.1 (`thm:convexity-2-deriv-test-adaptive`, L86–88) | `thm_convexity_2_deriv_test_adaptive` |
| Section 3.1 nonadaptive exactness lower bound (L380–386) | `exists_indistinguishable_two_derivs_of_card_lt`, `no_det_nonadaptive_exact_two_derivs` |
| Algorithm 2 (`alg:nonadaptive-test`, L397–410) | `literal_nonadaptive_two_deriv_counterexample_eq_slopes`, `literal_nonadaptive_two_deriv_counterexample_early_bend`, `nonadaptiveTwoDerivAlgo` (see Formalization Notes) |
| Claim 3.4 (L423–428) | `claim_nonadaptive_two_derivs` |
| Theorem 1.2 (`thm:convexity-2-deriv-test-nonadaptive`, L94–96) | `thm_convexity_2_deriv_test_nonadaptive` |
| Definition A.1 (`def:test-sets`, L654–660) | `nextIn`, `hubIn`, `testSetTuple`, `testSet`, `IsTestSet` |
| Lemma A.2 (`lem:test-triplet-common-hub`, L662–664) | `lemma_test_triplet_common_hub` |
| Lemma A.3 (`lem:conv-violation`, L674–677) | `lemma_conv_violation` |
| Algorithm 4 (`alg:pseudo-er-POT-convexity`, L507–523) | `subdomainBasicTester`, `subdomainSingleIter`, `subdomainSingleIter_accept_convex`, `subdomainSingleIter_reject_far` |
| Theorem 4.1 (`thm:belovs-pseudo-er-POT`, L483–486) | `isBasicTesterOn_subdomainBasicTester`, `thm_belovs_pseudo_er_POT` |
| Algorithm 3 (`alg:convexity-r-derivative-tester`, L489–505) | `boundaryFinset`, `intervalTuple5`, `generalBasicTester`, `generalBasicTester_accept_convex` |
| Lemma 4.2 (`lem:conv-general-analysis`, L529–531) | `lemma_conv_general_analysis` |
| Theorem 1.3 (`thm:convexity-r-deriv-test`, L100–102) | `thm_convexity_r_deriv_test`, `thm_convexity_one_deriv_zero_queries` |
| Section 5 stretching reduction (L621–642) | `stretchFunc`, `hasAtMostDerivs_stretchFunc`, `isConvex_stretchFunc`, `simStretch`, `detEval_simStretch`, `isFarFromConvex_stretchFunc_of_slice_far` |
| Lemma 5.1 (L610–612) | `lemma_lower_bound` |
| Theorem 1.4 (`thm:lower-bound`, L106–108) | `thm_lower_bound` |

## Formalization Notes

1. **Remark 3.2 (`main.tex:233`, `arXiv:2110.13012`)**: The remark states that whenever $f : [n] \to \mathbb{R}$ has at most $2$ distinct discrete derivatives, there is always an integer point $j \in [n]$ where the left and right endpoint-tangent lines $f_1(x) = f(1) + (x-1)(f(2)-f(1))$ and $f_2(x) = f(n) - (n-x)(f(n)-f(n-1))$ intersect. When $f$ is non-convex and both endpoint discrete derivatives are equal ($f(2) - f(1) = f(n) - f(n-1)$), the lines $f_1$ and $f_2$ are parallel and distinct, so they have no intersection point at all. This is witnessed under standard Lean axioms by `Papers.arxiv_2110_13012.remark_intersection_counterexample` on `Fin 5` ($f = (0, 0, 1, 1, 1)$). Adding either distinct endpoint slopes or convexity on $\{1, 2, n-1, n\}$ restores an integer intersection in $[n]$ (`Papers.arxiv_2110_13012.exists_intersection_of_distinct_endpoint_derivs` and `Papers.arxiv_2110_13012.exists_intersection_of_endpoint_convex`), and `adaptiveTwoDerivAlgo` handles the equal-slope branch directly to preserve Lemma 3.3 and Theorem 1.1 in full generality.

2. **Literal pseudocode of Algorithm 2 (`alg:nonadaptive-test`, `main.tex:397-410`, `arXiv:2110.13012`)**: The literal pseudocode chooses grid points $x_i = i \varepsilon n$ ($i = 1, \dots, 1/\varepsilon$), rejects if $r_1 > r_2$, sets $j \in [1/\varepsilon]$ to the largest index with $f(x_j) = f(1) + r_1(x_j - 1)$, and rejects if some $i \ge j + 1$ has $f(x_i) \neq f(n) - r_2(n - x_i)$. Two edge cases arise under this literal acceptance condition:
   - When $r_1 = r_2$ and $f$ is non-convex with $f(n) \neq f(1) + r_1(n - 1)$ (for instance, a step function that rises on the middle of the domain while $f(2)-f(1) = f(n)-f(n-1) = 0$), the literal criterion can accept an $\varepsilon$-far function by matching $f_1$ on $x_1, \dots, x_j$ and $f_2$ on $x_{j+1}, \dots, x_m$ (witnessed by `Papers.arxiv_2110_13012.literal_nonadaptive_two_deriv_counterexample_eq_slopes`).
   - When $f$ is convex with $r_1 < r_2$ and bend point $j^* < x_1$, no grid index $j \ge 1$ satisfies $f(x_j) = f(1) + r_1(x_j - 1)$, so $j \in [1/\varepsilon]$ is undefined (witnessed by `Papers.arxiv_2110_13012.literal_nonadaptive_two_deriv_counterexample_early_bend`).
   Our `Papers.arxiv_2110_13012.nonadaptiveTwoDerivAlgo` (in `TwoDerivativesNonadaptive.lean`) repairs both edge cases without increasing the $O(1/\varepsilon)$ deterministic nonadaptive query bound: for small domains ($n \le \lceil 2/\varepsilon \rceil_+ + 4$), it performs a full-domain convexity check; otherwise, it uses step size $L = \lfloor \varepsilon n \rfloor_+$ and grid points $x_i = \min(i \cdot L, n - 1)$ (in zero-based `Fin n` indexing), checks $r_1 \le r_2$, and checks whether $\exists j,\ (\forall i \le j,\ g(i) = f_1(x_i)) \land (\forall i > j,\ g(i) = f_2(x_i))$ (where $g(i) = f(x_i)$), so Claim 3.4 (`claim_nonadaptive_two_derivs`) and Theorem 1.2 (`thm_convexity_2_deriv_test_nonadaptive`) hold for all $\varepsilon \in (0, 1)$ and all $n \ge 1$.
