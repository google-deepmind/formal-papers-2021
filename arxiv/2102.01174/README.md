# On Optimal Relay Placement in Directional Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Mine Gokce Dogan, Yahya H. Ezzeldin, Christina Fragouli
- **Title**: *On optimal relay placement in directional networks*
- **Source**: `arXiv:2102.01174v2` (https://arxiv.org/abs/2102.01174)

## Overview & Scope

This formalization proves every mathematical definition, linear-programming equivalence, lemma,
theorem, corollary, and analytical remark in `arXiv:2102.01174v2` completely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms
or external megatheorems.

- Empirical simulation figures (Figs. 1, 3, and 5) and the prose-only conclusion (Section V) do not
  state mathematical theorems.
- Minor local discrepancies and standing-hypothesis clarifications in the source preprint (the
  1-bit capacity-gap remark under $\gamma / d_{j,i}^a > 1$ alone, the strict vs. weak inequality
  in Appendix A Eqs. (29)/(39), and the standing SNR threshold $\gamma / d^a > 3^a$ used in
  Appendix B.3 for Lemma 2) are documented with formal counterexamples and sharp repairs in
  [Formalization Notes](#formalization-notes); all main results (Lemmas 1–3, Theorem 1,
  Corollary 1, and Remarks 2–3) hold in full.

## Module Map

- [`Papers/arxiv_2102_01174.lean`](Papers/arxiv_2102_01174/): top-level export module.
- [`Model.lean`](Papers/arxiv_2102_01174/Model.lean): 2D Euclidean placements in `EuclideanSpace ℝ (Fin 2)`, path-loss
  link capacities `exactLinkCap` and `linkCap`, general `N`-relay LPs P1 and P2, 2-relay cut-set
  LP P3, reduced symmetric LP P4, exact specialization `P2 = P3`, constructive 4-node
  Max-Flow = Min-Cut (`P1 = P3`), compactness existence of optimal solutions, monotonicity, and
  Remark 1 link-capacity bounds.
- [`SymmetricReduction.lean`](Papers/arxiv_2102_01174/SymmetricReduction.lean): pairwise-distinct topology predicate
  `ValidTwoRelayPos`, relay-swap and source-destination reversal symmetries, projection onto the
  source-destination axis (covering all interior, exterior, boundary, and coinciding-$x$ cases),
  and Lemma 1 (Appendix A).
- [`SymmetricProperties.lean`](Papers/arxiv_2102_01174/SymmetricProperties.lean): path LP P6, dual LP D1, weak duality and
  KKT optimality, analytic proof of Appendix B Eqs. (50)–(52), direct-link rerouting for
  $\ell_1 \le \ell_3$, Lemma 2 (Appendix B), LP P3 = LP P4 equivalence, closed-form symmetric
  capacity for $\beta \in (0, 1/3)$, and Remark 2 ($\beta \in [1/3, 1/2)$ routing optimality).
- [`CategoryBounds.lean`](Papers/arxiv_2102_01174/CategoryBounds.lean): Category 1 monotonicity and strict upper bound,
  Lemma 3 and Appendix C derivative analysis for Category 2, and the combined strict P4 upper bound
  `< cStar` on $(0, 1/2)$.
- [`MainResults.lean`](Papers/arxiv_2102_01174/MainResults.lean): Theorem 1 (strict upper bound over all valid planar
  topologies + asymptotic achievability as $\beta \to 0^+$), Corollary 1 (exact supremum capacity
  $2\log_2(\gamma / d^a)$ for both P3 and P1), Remark 3 (line network outperforming $C^\star$ for
  $d \ge \gamma^{1/a} / 3$), Remark 1 sharp 2-bit bound and 1-bit counterexample, Appendix A
  Eq. (29) counterexample, and a concrete non-vacuity witness.

## Source Correspondence

All declarations live in `namespace Papers.arxiv_2102_01174`.

| Source Item (`template_isit21.tex`) | Lean Declaration(s) |
|---|---|
| LP P1, P2, P3 (Section II, Eqs. (1)–(3)) | `IsFeasibleP1`, `approxCapP1`, `IsFeasibleP2`, `approxCapP2`, `IsFeasibleP3`, `approxCapP3`, `isFeasibleP2_two_iff_isFeasibleP3`, `approxCapP1_two_eq_approxCapP3` |
| Path-loss model (Section II, Eq. (4)) | `exactLinkCap`, `linkCap`, `topoLinkCap`, `exactTopoLinkCap` |
| Remark 1 (Section II, lines 289–297) | `exactLinkCap_le_linkCap_add_one`, `approxCapP3_exact_le_approx_add_one`, `approxCapP3_exact_le_approx_add_two`, `remark1_one_bit_counterexample` |
| Theorem 1 (Section III, lines 339–341) | `main_theorem_strict_upper_bound`, `main_theorem_strict_upper_bound_P1`, `main_theorem_asymptotic_achievability`, `main_theorem` |
| Corollary 1 (Section III, lines 345–356) | `corollary1_optimum_cap`, `corollary1_optimum_cap_P1` |
| Remark 2 (Section III, lines 357–361) | `remark2_routing_optimal` |
| Remark 3 (Section III, lines 373–378) | `remark3_line_network_outperforms`, `remark3_line_network_strictly_outperforms` |
| Projection Step 1 (Section IV.A, lines 401–407) | `dist_projectX_le`, `approxCapP3_projectX_interior`, `reduce_validTwoRelayPos_to_proj_or_lt_cStar` |
| Lemma 1 & Appendix A (lines 413–418, 721–1014) | `exists_optimal_P1_proj_zero_backflow`, `exists_optimal_P1_proj_step1`, `proj_step2_F20_tight`, `lemma1_symmetric_network`, `exists_symm_or_lt_cStar`, `appendixA_eq29_strict_counterexample` |
| Lemma 2, LP P4 & Appendix B (lines 442–492, 1015–1164) | `IsFeasibleP6`, `IsFeasibleD1`, `weak_duality_P6_D1`, `kkt_optimal_P6`, `eq50_optimality_cond`, `reroute_direct_link_of_ell1_le_ell3`, `lemma2_properties`, `approxCapP3_symm_lt_third`, `approxCapP3_symm_eq_approxCapP4` |
| Category 1 proof (Section IV.B, lines 574–601) | `gCat1`, `gCat1_mono`, `category1_rhsP4d_lt_cStar`, `category1_approxCapP4_lt_cStar` |
| Lemma 3 & Appendix C (lines 645–653, 1193–1243) | `fAux`, `hasDerivAt_fAux`, `fAux_at_endpoint_neg`, `fAux_neg`, `lemma3_third_range`, `category2_approxCapP4_lt_cStar`, `approxCapP4_lt_cStar` |

## Source & Attribution

- **Title**: *On optimal relay placement in directional networks*
- **Author(s)**: Mine Gokce Dogan, Yahya H. Ezzeldin, Christina Fragouli
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.01174 (`arXiv:2102.01174v2`); arXiv cs.IT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records minor mathematical discrepancies and standing-hypothesis clarifications
identified in the compiled source of Mine Gokce Dogan, Yahya H. Ezzeldin, and Christina Fragouli,
*On optimal relay placement in directional networks* (`arXiv:2102.01174v2`, `template_isit21.tex`),
together with formal counterexamples and sharp repairs proved under standard Lean axioms. All main
results of the paper (Lemmas 1–3, Theorem 1, Corollary 1, and Remarks 2–3) are unaffected and
proved in full.

### 1. Remark 1: One-bit capacity approximation bound under $\gamma / d_{j,i}^a > 1$

- **Location**: Section II, Remark 1 (`template_isit21.tex:289-297`, `arXiv:2102.01174v2`).
- **Source claim**: From $\gamma / d_{j,i}^a > 1 \implies \log_2(1 + \gamma / d_{j,i}^a) \le
  \log_2(\gamma / d_{j,i}^a) + 1$, the remark concludes that using the approximate link capacity
  $\log_2(\gamma / d_{j,i}^a)$ in LP P1 can reduce the approximate network capacity by at most a
  single bit.
- **Issue**: While the per-link bound $\log_2(1 + x) \le \log_2(x) + 1$ for $x > 1$ is exact
  (`Papers.arxiv_2102_01174.exactLinkCap_le_linkCap_add_one`), in a $2$-relay network the
  cut-set constraints `(P3f)` and `(P3g)` each sum four link activation fractions whose total can
  reach $2$ (namely $(\lambda_{2,1} + \lambda_{3,1}) + (\lambda_{2,0} + \lambda_{3,0}) \le 2$).
  Consequently, under $\gamma / d_{j,i}^a > 1$ alone, the LP P1/P3 capacity reduction can exceed
  $1$ bit (and approach $2$ bits as $\gamma / d^a \to 1^+$ and relays approach the source and
  destination).
- **Formal counterexample**: `Papers.arxiv_2102_01174.remark1_one_bit_counterexample`
  (`MainResults.lean`) constructs the valid symmetric topology $d = 1$, $a = 2$, $\gamma = 11/10$,
  $\beta = 1/100$, where every distinct node pair satisfies $\gamma / d_{j,i}^a > 1$, yet the
  exact LP P1 capacity exceeds the approximate LP P1 capacity by strictly more than $1$ bit
  ($\ge 1.9$ vs. $\le 0.5$).
- **Sharp repairs**:
  - Under $\gamma / d_{j,i}^a > 1$ alone for $N = 2$, the sharp universal gap is $2$ bits:
    `Papers.arxiv_2102_01174.approxCapP3_exact_le_approx_add_two` (`MainResults.lean`).
  - Under the stronger threshold $\gamma / d_{j,i}^a \ge 3$ (which implies per-link gap $\le 1/2$
    bit and holds throughout the Theorem 1 regime $\gamma / d^a > 3^a$ with $a > 1$ and
    $d_{j,i} \le d$), the $1$-bit bound holds:
    `Papers.arxiv_2102_01174.approxCapP3_exact_le_approx_add_one` (`Model.lean`).

### 2. Appendix A, Eqs. (29) and (39): Strict vs. weak inequality between $F_{3,1}$ and $F_{2,0}$

- **Location**: Appendix A, Steps 2 and 3, Eqs. (29) and (39) (`template_isit21.tex:862-864` and
  `template_isit21.tex:969-973`, `arXiv:2102.01174v2`).
- **Source claim**: For a projected asymmetric network with $\beta_1 < \beta_2$, Eq. (29) asserts
  $F_{3,1} < F_{2,0}$ in the Step-1 optimal solution (deduced from $F_{2,0} = \lambda \ell_{2,0}$,
  $F_{3,1} \le \lambda \ell_{3,1}$, and $\ell_{2,0} > \ell_{3,1}$); symmetrically, Eq. (39) asserts
  $F_{2,0} < F_{3,1}$ for $\beta_1 > \beta_2$.
- **Issue**: When $\lambda = \lambda_{3,1} = \lambda_{2,0} = 0$ (which holds for every Step-1
  optimal solution in the routing-optimal regime), $F_{2,0} = \lambda \ell_{2,0} = 0$ and
  $F_{3,1} = 0$, so strict inequality fails.
- **Formal counterexample**: `Papers.arxiv_2102_01174.appendixA_eq29_strict_counterexample`
  (`MainResults.lean`) exhibits $d = 1$, $a = 2$, $\gamma = 10$ (satisfying $\gamma / d^a > 3^a$),
  $\beta_1 = 2/5$, $\beta_2 = 9/20$, where every Step-1 optimal solution satisfies
  $F_{3,1} = F_{2,0} = 0$.
- **Sharp repair**: `Papers.arxiv_2102_01174.proj_step2_F20_tight` (`SymmetricReduction.lean`)
  proves $F_{2,0} = \lambda_{2,0}\ell_{2,0}$, the weak inequality $F_{3,1} \le F_{2,0}$
  unconditionally, and the strict inequality $F_{3,1} < F_{2,0}$ whenever $\lambda_{2,0} > 0$.
  The weak inequality $F_{3,1} \le F_{2,0}$ suffices to establish Lemma 1 in full
  (`Papers.arxiv_2102_01174.lemma1_symmetric_network`).

### 3. Lemma 2 and LP P3 = LP P4: Standing SNR threshold $\gamma / d^a > 3^a$ and interior $\beta \in (0, 1/2)$

- **Location**: Section IV.A, Lemma 2 and LP P4 (`template_isit21.tex:442-492`, `arXiv:2102.01174v2`)
  and Appendix B.3.
- **Clarification**: Both `Papers.arxiv_2102_01174.lemma2_properties` and
  `Papers.arxiv_2102_01174.approxCapP3_symm_eq_approxCapP4` (`SymmetricProperties.lean`) require
  Theorem 1's standing SNR hypothesis $\gamma / d^a > 3^a$ (with $a > 1$) as well as the open
  interior $0 < \beta < 1/2$ (excluding the degenerate endpoints $\beta = 0$ and $\beta = 1/2$ where
  nodes coincide). Although Lemma 2's standalone statement omits the SNR threshold, Appendix B.3
  explicitly invokes $s = \gamma / d^a > 3^a$ in the proof, and the threshold is genuinely necessary
  for property (c) ($\lambda_{\ell_{3,0}} = 0$, $\lambda_1 + \lambda_2 = 1$) and the equivalence
  LP P3 = LP P4: for instance, at $\gamma = 2$, $a = 2$, $d = 1$, $\beta = 1/4$ (where
  $1 < \gamma / d^a = 2 < 3^2$), direct-link transmission improves capacity and the LP P4 optimal
  value is strictly smaller than the LP P3 optimal value. Because Theorem 1 assumes
  $\gamma / d^a > 3^a$, restoring this standing hypothesis does not weaken Theorem 1 or Corollary 1.

### Notes on Proof Steps (Non-Falsifying)

The following two proof-step details do not falsify any compiled theorem or lemma statement, and
are handled rigorously in the formalization:

- **Appendix A, Steps 2–3 (`template_isit21.tex:881-896`, `990-1005`)**: When
  $\max(\beta_1, \beta_2) \ge 1/2$ (both relays lie in the same half of $[0, d]$), setting
  $\beta = \max(\beta_1, \beta_2)$ causes the relays to cross over or coincide at $d/2$. Lemma 1
  still holds because the asymmetric network's capacity is then bounded above by
  $\log_2(\gamma / (d / 2)^a)$, which is strictly exceeded by the symmetric line network at
  $\beta = 1/3$ (`Papers.arxiv_2102_01174.lemma1_symmetric_network`).
- **Appendix C, Eq. (57) (`template_isit21.tex:1232-1234`)**: The displayed derivative
  $df(\beta)/d\beta$ omits an overall positive factor ($a$ in natural logarithms, or $a / \ln 2$ in
  base-$2$ logarithms). Including this positive factor
  (`Papers.arxiv_2102_01174.hasDerivAt_fAux`) preserves $df/d\beta > 0$ and completes Lemma 3
  (`Papers.arxiv_2102_01174.lemma3_third_range`).
