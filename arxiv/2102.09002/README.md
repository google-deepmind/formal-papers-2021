# Impartial Selection with Prior Information (`arXiv:2102.09002`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ioannis Caragiannis, George Christodoulou, and Nicos Protopapas,
*Impartial selection with prior information* (`arXiv:2102.09002`).

All declarations live in `namespace Papers.arxiv_2102_09002` and are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero custom axioms. Every compiled result in `main.tex` (all 6
theorems, 14 lemmas, 1 corollary, 1 claim, and 1 example) is formalized on genuine `Mathlib`
probability, measure, and digraph carriers. Four auxiliary or example statements (Lemma 3,
Corollary 4, Lemma 11, and Example 1) require minor local hypotheses or an adjusted twin-candidate
construction as stated; each is accompanied by a compiling counterexample and a sharp repair in
[Formalization Notes](#formalization-notes), while all six main theorems (Theorems 5, 6, 7, 13, 21,
and 22) hold unconditionally as stated.

## Source & Attribution

- **Title**: *Impartial selection with prior information*
- **Author(s)**: Ioannis Caragiannis, George Christodoulou, Nicos Protopapas
- **Copyright**: Copyright © 2021 Ioannis Caragiannis, George Christodoulou, Nicos Protopapas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.09002v1 (`arXiv:2102.09002v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv-2102.09002.lean` — Root entry point re-exporting all submodules.
- `Papers/arxiv-2102.09002/Defs.lean` — Nomination profiles (`NominationProfile`), outgoing/incoming
  vote views (`OutVotes`, `InVotes`), restricted and full in-degrees (`inDegreeOn`, `inDegree`,
  `maxInDegree`), deterministic and randomized impartiality (`IsImpartial`,
  `IsRandomizedImpartial`), additive approximation (`additiveApprox`, `expectedAdditiveApprox`),
  the constant mechanism (`constMech`), Approval Voting with Default (`Beats`, `BeatsAll`, `avd`),
  and the three prior models (`opinionPollMeasure`, `aprioriPopularityMeasure`, `uniformMeasure`)
  with independence and binomial marginal laws.
- `Papers/arxiv-2102.09002/TailInequalities.lean` — Hoeffding's inequality (Lemma 1) and upper and
  lower Okamoto and multiplicative Chernoff bounds (Lemma 2).
- `Papers/arxiv-2102.09002/ReverseChernoff.lean` — Robbins Stirling estimates, Ash's reverse
  Chernoff bound (Lemma 3, counterexample and sharp repair), and the inverse Chernoff bound
  (Corollary 4, counterexample and sharp repair for `n ≥ 8`).
- `Papers/arxiv-2102.09002/ConstantMechanism.lean` — `O(√(n ln n))` upper bound for the constant
  mechanism and AVD on opinion-poll priors (Theorem 5) and `Ω(√(n ln n))` lower bound for the
  constant mechanism on uniform `p = 1/2` instances (Theorem 6).
- `Papers/arxiv-2102.09002/ComfortZones.lean` — Event `A` decomposition (Lemmas 8–9), comfort-zone
  width (Lemma 10), almost-intersecting comfort-zone ratio (Lemma 11, counterexamples and sharp
  repair), and the binomial hazard-ratio bound (Lemma 12).
- `Papers/arxiv-2102.09002/AVDUpperBound.lean` — `O((ln n)²)` upper bound for AVD under a priori
  popularity priors (Theorem 7).
- `Papers/arxiv-2102.09002/AVDLowerBoundLemmas.lean` — Threshold and binomial point-mass estimates
  (Lemmas 14–16, Claim 17, Lemmas 18–20) for the uniform `p = 1/2` lower bound.
- `Papers/arxiv-2102.09002/AVDLowerBound.lean` — `Ω(ln n)` lower bound for AVD on uniform `p = 1/2`
  instances (Theorem 13).
- `Papers/arxiv-2102.09002/OpinionPollAndAppendix.lean` — `Ω(√(n ln n))` lower bound for AVD on
  opinion-poll instances (Theorem 21), the `2 - ε` multiplicative ratio lower bound for impartial
  mechanisms (Theorem 22), Example 1 (disproof of the literal `8k + 2` instance and repaired
  `8k + 4` twin-candidate instance), and non-degenerate joint non-vacuity witnesses.

## Formalized Results (1-to-1 Source Map)

### Core Models and Mechanisms

| Source concept (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2102_09002` | Module |
| :--- | :--- | :--- |
| Nomination profile & degrees (§2, L480–486) | `NominationProfile`, `OutVotes`, `InVotes`, `inDegreeOn`, `inDegree`, `maxInDegree` | `Defs.lean` |
| Impartiality & additive approximation (§2, L486–492) | `SelectionMechanism`, `IsImpartial`, `RandomizedMechanism`, `IsRandomizedImpartial`, `additiveApprox`, `expectedAdditiveApprox` | `Defs.lean` |
| Prior models (§2, L493–499) | `opinionPollMeasure`, `aprioriPopularityMeasure`, `uniformMeasure`, `iIndepFun_inEdgeIndicator_opinionPoll`, `hasLaw_inDegree_apriori` | `Defs.lean` |
| Constant mechanism (§3, L568–576) | `constMech`, `constMech_isImpartial` | `Defs.lean` |
| AVD mechanism & dominance (§4, L623–626) | `Beats`, `BeatsAll`, `avd`, `avd_isImpartial`, `expectedAdditiveApprox_avd_le_constMech` | `Defs.lean` |
| Comfort zones (§4, L662–673) | `EventA`, `comfortThreshold`, `comfortLower`, `comfortUpper`, `comfortZone`, `AlmostIntersect` | `ComfortZones.lean` |
| Uniform lower-bound thresholds (§5, L822–837) | `lbL`, `lbU` | `AVDLowerBoundLemmas.lean` |
| Multiplicative ratio (App. A, L1045–1048) | `randomizedExpectedInDegree`, `approxRatio` | `OpinionPollAndAppendix.lean` |

### Statements (Theorems, Lemmas, Corollary, Claim, Example)

| Source item (`main.tex` line, label) | Lean declaration(s) in `Papers.arxiv_2102_09002` | Module |
| :--- | :--- | :--- |
| Lemma 1 (L504–506, `lem:hoeffding`) | `hoeffding_inequality` | `TailInequalities.lean` |
| Lemma 2 (L508–530, `lem:chernoff`) | `chernoff_okamoto_upper`, `chernoff_upper`, `chernoff_okamoto_lower`, `chernoff_lower`, `chernoff_bounds` | `TailInequalities.lean` |
| Lemma 3 (L532–537, `lem:reverse-chernoff`) | `reverse_chernoff` (repair), `reverse_chernoff_counterexample` (see Notes) | `ReverseChernoff.lean` |
| Corollary 4 (L539–544, `cor:inverse`) | `inverse_chernoff` (`n ≥ 8`), `inverse_chernoff_of_nat`, `inverse_chernoff_counterexample` (see Notes) | `ReverseChernoff.lean` |
| Theorem 5 (L578–580, `UB:constant`) | `constantMechanism_expectedAdditiveApprox_le`, `constantMechanism_upper_bound`, `avd_opinionPoll_upper_bound` (L625) | `ConstantMechanism.lean` |
| Theorem 6 (L595–597, `LB:GeneralmodelLB`) | `constantMechanism_uniform_expectedAdditiveApprox_ge`, `constantMechanism_lower_bound` | `ConstantMechanism.lean` |
| Theorem 7 (L627–629, `thm:plurality-with-default`) | `avd_apriori_expectedAdditiveApprox_le`, `avd_apriori_upper_bound` | `AVDUpperBound.lean` |
| Lemma 8 (L636–638, `lem:d-star-minus-d_t-leq-1`) | `additiveApprox_avd_le_one_of_not_eventA`, `avd_expected_loss_compl_eventA_le_one` | `ComfortZones.lean` |
| Lemma 9 (L650–652, `lem:bound-apx-event-A`) | `exists_runnerUp_of_eventA` | `ComfortZones.lean` |
| Lemma 10 (L675–677, `lem:zone-width`) | `comfortZone_width` | `ComfortZones.lean` |
| Lemma 11 (L703–705, `lem:mu-xi-ratio`) | `comfortZone_almostIntersect_mu_xi_ratio`, `comfortZone_almostIntersect_sharp_ratio`, `mu_xi_ratio_disj_counterexample`, `mu_xi_ratio_small_xi_counterexample` (see Notes) | `ComfortZones.lean` |
| Lemma 12 (L725–728, `lem:technical`) | `binomial_hazard_ratio_le_of_le_upper`, `binomial_hazard_ratio_le` | `ComfortZones.lean` |
| Theorem 13 (L818–820, `thm:lb-uniform`) | `avd_uniform_expectedAdditiveApprox_ge`, `avd_uniform_lower_bound` | `AVDLowerBound.lean` |
| Lemma 14 (L838–840, `lem:lb-step1`) | `lbL_ge` | `AVDLowerBoundLemmas.lean` |
| Lemma 15 (L848–850, `lem:chernoff-U`) | `lbU_le` | `AVDLowerBoundLemmas.lean` |
| Lemma 16 (L856–862, `lem:lb-step2`) | `binomial_half_eq_ge_mul_ge` | `AVDLowerBoundLemmas.lean` |
| Claim 17 (L879–884, `claim:expo`) | `binomial_half_eq_le_pow_mul` | `AVDLowerBoundLemmas.lean` |
| Lemma 18 (L893–898, `lem:pdf-vs-one-minus-cdf-p-equals-half`) | `binomial_half_eq_lbU_le` | `AVDLowerBoundLemmas.lean` |
| Lemma 19 (L943–945, `lem:lb-step3`) | `lbU_sub_lbL_ge` | `AVDLowerBoundLemmas.lean` |
| Lemma 20 (L965–967, `lem:n-1`) | `binomial_pred_half_eq_ge`, `binomial_sub_two_half_eq_ge` | `AVDLowerBoundLemmas.lean` |
| Theorem 21 (L1006–1009, `thm:lb-opinion-poll`) | `avd_opinionPoll_lower_bound` | `OpinionPollAndAppendix.lean` |
| Theorem 22 (L1049–1051, Appendix A) | `impartial_two_node_expected_winner_le`, `impartial_approx_ratio_lower_bound`, `impartial_det_approx_ratio_lower_bound` | `OpinionPollAndAppendix.lean` |
| Example 1 (L1065–1067, `ex:1`) | `example1_literal_avd_approx_eq_zero` (disproof), `example1_repaired_avd_approx_ge`, `example1_repaired_avd_approx_eq` (see Notes) | `OpinionPollAndAppendix.lean` |

## Formalization Notes

Four local statements in `arXiv:2102.09002` require small boundary conditions or a minor structural
refinement as literally written. In each case, all downstream main theorems remain valid as stated,
and we provide both a compiling counterexample to the literal formulation and a sharp repaired
theorem proved under standard Lean axioms.

1. **Lemma 3 (`lem:reverse-chernoff`, `main.tex:532–537`)**: The stated reverse Chernoff
   bound
   $\Pr[B \ge n(p+\delta)] \ge \frac{1}{\sqrt{8n(p+\delta)(1-p-\delta)}} \left(\left(\frac{p}{p+\delta}\right)^{p+\delta}\left(\frac{1-p}{1-p-\delta}\right)^{1-p-\delta}\right)^n$
   (citing Ash, *Information Theory*, Lemma 4.7.2) omits the integrality hypothesis that
   $k = n(p+\delta)$ is an integer with $1 \le k < n$. For $n = 1$, $p = 1/2$, $\delta = 0$, the
   left-hand side is $\Pr[B \ge 1/2] = 1/2$ whereas the right-hand side is $1/\sqrt{2} > 1/2$
   (`Papers.arxiv_2102_09002.reverse_chernoff_counterexample`). Under the standard integrality
   hypothesis $k = n(p+\delta) \in \{1, \dots, n-1\}$, the bound holds unconditionally
   (`Papers.arxiv_2102_09002.reverse_chernoff`).

2. **Corollary 4 (`cor:inverse`, `main.tex:539–544`)**: The stated inverse Chernoff bound
   $\Pr[B \ge n(1/2 + \delta)] \ge \frac{1}{\sqrt{2n}}\exp(-3\delta^2 n)$ for
   $B \sim \mathcal{B}(n, 1/2)$ and $\delta \in [0, 1/10]$ drops the integrality of $n(1/2+\delta)$
   without specifying a minimum value of $n$. At $n = 1$ and $\delta = 0$, the left-hand side is
   $\Pr[B \ge 1/2] = 1/2$ while the right-hand side is $1/\sqrt{2} > 1/2$
   (`Papers.arxiv_2102_09002.inverse_chernoff_counterexample`), and small values
   $n \in \{1, 2, 4, 5, 7\}$ fail for $\delta \in [0, 1/10]$ due to ceiling rounding. We prove the
   sharp repair for all $n \ge 8$ and all $\delta \in [0, 1/10]$
   (`Papers.arxiv_2102_09002.inverse_chernoff`), together with the integer-threshold version for
   all $n \ge 2$ (`Papers.arxiv_2102_09002.inverse_chernoff_of_nat`), which suffices directly for
   all asymptotic uses in Theorems 6 and 13.

3. **Lemma 11 (`lem:mu-xi-ratio`, `main.tex:701–705`)**: Two small conditions are needed
   for the conclusion $\frac{3}{4}\mu_k \le \mu_{k'} \le \frac{4}{3}\mu_k$ and
   $\frac{3}{4}\xi_k \le \xi_{k'} \le \frac{4}{3}\xi_k$:
   - The definition of "almost intersecting" at `main.tex:701` writes a disjunction
     ($L_{k'} - U_k \le 2$ or $L_k - U_{k'} \le 2$) rather than a conjunction
     ($L_{k'} - U_k \le 2$ and $L_k - U_{k'} \le 2$). Under the disjunction, any pair of zones
     with $Z_k$ well below $Z_{k'}$ satisfies $L_k - U_{k'} \le 2$ automatically even when
     $\mu_{k'} = 2\mu_k$ and $\xi_k, \xi_{k'} \ge 8200\ln n$
     (`Papers.arxiv_2102_09002.mu_xi_ratio_disj_counterexample`).
   - Even under the conjunctive definition `AlmostIntersect`, the constant factor $4/3$ requires
     the large-$\xi$ regime $\max(\xi_k, \xi_{k'}) \ge 8200\ln n$ (which is where Lemma 11 is
     invoked inside Theorem 7). When $\xi_k = 0$ and $\xi_{k'} = 1/n^6$, the zones overlap at $0$
     yet $\mu_k = 0 < \mu_{k'}$
     (`Papers.arxiv_2102_09002.mu_xi_ratio_small_xi_counterexample`).
   Under the conjunctive definition and $\max(\xi_k, \xi_{k'}) \ge 8200\ln n$ for $n \ge 3$, both
   ratio bounds hold unconditionally (`Papers.arxiv_2102_09002.comfortZone_almostIntersect_mu_xi_ratio`),
   and Theorem 7 (`Papers.arxiv_2102_09002.avd_apriori_upper_bound`) follows in full.

4. **Example 1 (`ex:1`, `main.tex:1065–1067`)**: In the literal $(8k+2)$-node correlated
   instance with voter groups $A, B$ of size $4k$ and single candidates $a, b$, AVD actually achieves
   expected additive approximation **literally $0$** for every $k \ge 1$ and every choice of default
   node $t$ (`Papers.arxiv_2102_09002.example1_literal_avd_approx_eq_zero`): on outcomes $(1,0)$
   and $(0,1)$ the unique approved candidate beats every other node, while on outcome $(1,1)$ if
   $t \in A$ then excluding $\{a, b, t\}$ lowers $a$'s count to $4k - 1 < 4k$ so $b$ strictly beats
   all other nodes and wins with maximum degree $4k$ (symmetrically $a$ wins if $t \in B$, and if
   $t \in \{a, b\}$ then $t$ already attains degree $4k$). Replacing each single candidate by a
   pair of twin candidates $\{a_1, a_2\}$ and $\{b_1, b_2\}$ yields an $(8k+4)$-node correlated
   instance (`Ex1RepV k`, probability distribution `ex1RepMeasure k` verified by
   `isProbabilityMeasure_ex1RepMeasure`) on which no node ever beats its twin, AVD always returns
   the default node $t$, and the expected additive approximation is at least $k$ for every choice
   of $t$ (`Papers.arxiv_2102_09002.example1_repaired_avd_approx_ge`) and equal to $k$ for an
   optimal default candidate (`Papers.arxiv_2102_09002.example1_repaired_avd_approx_eq`).

In addition, two internal proof arguments in the source are streamlined while preserving the exact
statements of Theorems 7 and 13:
- In Section 4 (`main.tex:667–671, 765–781`), the medium-regime sum restricts only to $h - 2 \le U_j$
  and invokes `binomial_hazard_ratio_le_of_le_upper` directly.
- In Section 5 (`main.tex:825–834`), the disjoint bad events $D'_{u, v, d}$ evaluate the tied
  in-degrees on $N \setminus \{u, v, t\}$ (distributed as $\mathcal{B}(n - 2, 1/2)$) so that
  `inDegree G t` and the tied degrees are independent, while Lemma 20 (`lem:n-1`,
  `binomial_pred_half_eq_ge`) is still proved verbatim alongside its $(n - 2)$ companion
  `binomial_sub_two_half_eq_ge`.

A concrete non-degenerate witness (`Papers.arxiv_2102_09002.nonvacuity_avd_vs_constMech`) on
`Fin 4` verifies that `avd` and `constMech` are jointly inhabited, impartial, and strictly
separated (`additiveApprox (avd 0) G = 0` vs `additiveApprox (constMech 0) G = 3`).
