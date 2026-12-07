# On Information Links (`arXiv:2103.02002v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pierre Baudot, *"On Information Links"* (`arXiv:2103.02002v3`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including formal disproofs and
sharp repaired characterizations for statements in `arXiv:2103.02002v3` that fail literally under
the paper's standing definitions.

## Source & Attribution

- **Title**: *On Information Links*
- **Author(s)**: Pierre Baudot
- **Copyright**: Copyright © 2021 Pierre Baudot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.02002 (`arXiv:2103.02002v3`); DOI: https://doi.org/10.1007/978-3-030-80209-7_68; Lecture Notes in Computer Science - GSI2021 -Springer Nature Switzerland AG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Section 1, mutual-independence index range (`paper1_GSI2021.tex:46`)**: The prose writes
  "$1 < k < n$, giving $(2^n - n - 1)$ functions", whereas $\sum_{k=2}^n \binom{n}{k} = 2^n - n - 1$
  counts subsets $S$ with $1 < |S| \le n$ (including $S = [n]$). `KirkwoodSuperposition.lean` proves
  both `mutuallyIndependent_iff_forall_subsetMutualInfoBits_eq_zero` ($1 < |S|$) and
  `card_subsets_card_gt_one` ($2^n - n - 1$), while `BorromeanThreeLinks.lean` witnesses via
  `exists_probDist_fin_three_forall_proper_subsetMutualInfoBits_eq_zero_and_not_mutuallyIndependent`
  that vanishing on $1 < |S| < n$ alone does not imply mutual independence.
- **Section 2, KL–Kirkwood sign convention (`paper1_GSI2021.tex:83,89,91,93`)**: With
  $c = -1 / \ln 2 < 0$, $D(p \Vert q) = c \sum_x p(x) \ln(q(x)/p(x)) \ge 0$, and
  $J_n = (-1)^{n-1} I_n$ (reversing Jakulin–Bratko's convention $I_{\mathrm{JB}} = (-1)^n I_n$),
  the joint entropy term $S = [n]$ enters $J_n$ with sign $+1$ and proper subsets $S \subsetneq [n]$
  enter with sign $-(-1)^{n-1-|S|}$. Hence the exact identities are
  $$J_n(p) = -D(p \Vert \hat{p}), \qquad I_n(p) = (-1)^n D(p \Vert \hat{p})$$
  (`Papers.arxiv_2103_02002.interactionInfoBits_eq_neg_klDivBits_kirkwoodApprox`,
  `Papers.arxiv_2103_02002.mutualInfoBits_eq_neg_one_pow_mul_klDivBits_kirkwoodApprox`). In
  particular, $I_3 = J_3 = -D(p \Vert \hat{p})$ and $-I_4 = J_4 = -D(p \Vert \hat{p})$
  (equivalently $I_4 = +D(p \Vert \hat{p})$). On `borromeanEvenThreeProb` ($J_3 = I_3 = -1$),
  $\hat{p} \equiv 1/8$ is uniform on $\{0, 1\}^3$ and $D(p \Vert \hat{p}) = +1$
  (`Papers.arxiv_2103_02002.exists_probDist_fin_three_interactionInfoBits_ne_klDivBits_kirkwoodApprox`);
  on `brunnianParityProb 4 false` ($J_4 = -1, I_4 = +1$), $D(p \Vert \hat{p}) = +1 \ne -I_4 = -1$
  (`Papers.arxiv_2103_02002.exists_probDist_fin_four_neg_mutualInfoBits_ne_klDivBits_kirkwoodApprox`).
  Moreover, since $\hat{p}$ need not normalize to $1$, intermediate-value interpolation between
  `borromeanEvenThreeProb` and `kirkwoodExcessThreeProb` yields a distribution with $J_3(p) = 0$
  and $p \ne \hat{p}$
  (`Papers.arxiv_2103_02002.exists_probDist_fin_three_interactionInfoBits_eq_zero_and_ne_kirkwoodApprox`),
  whereas $J_n(p) = 0 \iff p = \hat{p}$ holds whenever $\hat{p}$ is a probability distribution
  (`Papers.arxiv_2103_02002.interactionInfoBits_eq_zero_iff_eq_kirkwoodApprox_of_isProbDist`).
  (Note also Eq. (6) prints $(-1)^{k-1}$ inline as a factor rather than an exponent, and Eq. (8)
  prints $(-1)^{i-1}$ for $(-1)^{n-1}$; Eq. (6) is formalized with the exponent $(-1)^{k-1}$ in
  `Papers.arxiv_2103_02002.kirkwoodApprox_eq_level_prod`.)
- **Section 3, Theorem 3.2 and 4-cube marginal equations (`paper1_GSI2021.tex:124-184`, Figure 2)**:
  The global lower bound $J_4 \ge -1$ holds unconditionally on the entire 15-simplex
  (`Papers.arxiv_2103_02002.fourLink_interactionInfoBits_ge_neg_one`), where
  `Papers.arxiv_2103_02002.fourLinkMinimizerFinset` has cardinality `10`: the 2 chiral
  4-Brunnian parity laws plus 8 antipodal two-point laws `antipodalProb u` (such as
  `synchronizedFourProb`, with $p_{0000} = p_{1111} = 1/2$, refuting literal full-simplex
  uniqueness via
  `Papers.arxiv_2103_02002.not_forall_isProbDist_fin_four_interactionInfoBits_eq_neg_one_imp_brunnian`
  and `Papers.arxiv_2103_02002.synchronizedFourProb_counterexample`). Assuming $(k-1)$-wise
  (2- and 3-wise) independence `IsSubtupleIndependent` — or even vanishing total correlation on a
  single pair — forces the unique 2 chiral 4-Brunnian parity laws
  (`Papers.arxiv_2103_02002.fourLink_interactionInfoBits_eq_neg_one_iff`,
  `Papers.arxiv_2103_02002.fourLink_interactionInfoBits_eq_neg_one_of_pair_totalCorrelation_zero`).
  In the 3-marginal coordinate equations (`paper1_GSI2021.tex:173-176`, where line 173 lists the
  `(1, 2, 4)` marginals, line 174 lists `(1, 2, 3)`, line 175 lists `(2, 3, 4)`, and line 176 lists
  `(1, 3, 4)`) and profile (`line 184`), minor typographic slips (`c+h` for `c+k`, `vg+o` for
  `g+o`, `k+n` for `h+n`, and `J_3 = -1` for `J_4 = -1`) are formalized in their mathematically
  intended form via
  `Papers.arxiv_2103_02002.fourLink_three_marginal_edge_eq`,
  `Papers.arxiv_2103_02002.fourLink_three_marginal_edge_eq_of_isSubtupleIndependent`,
  `Papers.arxiv_2103_02002.fourLink_eq_brunnian_of_edge_eq_and_origin`, and
  `Papers.arxiv_2103_02002.brunnianParityProb_four_profile`. For Figure 2 (`4-links.png`),
  distinct vertices of equal probability on the 4-cube have Hamming distance `2` or `4`
  (`Papers.arxiv_2103_02002.brunnianParityProb_four_hammingDist`,
  `Papers.arxiv_2103_02002.exists_brunnianParityProb_four_eq_hammingDist_four`), while on the
  3-cube (Figure 1, `3-links.png`) they have exact Hamming distance `2`
  (`Papers.arxiv_2103_02002.brunnianParityProb_three_eq_iff_hammingDist_eq_two`).
- **Section 3, Theorem 3.3 (`paper1_GSI2021.tex:187-198`)**:
  Without subtuple independence, `sixPointFiveProb` on `Fin 5 → Bool` attains
  $J_5 = 6 \log_2 3 - 32/3 \approx -1.1569 < -1$
  (`Papers.arxiv_2103_02002.not_forall_isProbDist_fin_five_interactionInfoBits_ge_neg_one`,
  `Papers.arxiv_2103_02002.not_forall_isProbDist_fin_five_interactionInfoBits_ge_neg_singleton_entropy`,
  `Papers.arxiv_2103_02002.not_forall_ge_two_isProbDist_interactionInfoBits_ge_neg_one`,
  `Papers.arxiv_2103_02002.not_forall_ge_two_isProbDist_interactionInfoBits_ge_neg_singleton_entropy`),
  and `synchronizedProb k` attains $J_k = -1$ for every even $k \ge 4$
  (`Papers.arxiv_2103_02002.not_forall_isProbDist_even_ge_four_interactionInfoBits_eq_neg_one_imp_brunnian`,
  `Papers.arxiv_2103_02002.not_forall_ge_two_isProbDist_interactionInfoBits_eq_neg_one_imp_brunnian`).
  Under `IsSubtupleIndependent p` for all $k \ge 2$, the sharp bounds
  $J_k \ge -\min_i H(X_i) \ge -1$ and $I_k \le \min_i H(X_i) \le 1$, the two-solution
  characterization, and the $k$-hypercube covering characterization all hold unconditionally
  (`Papers.arxiv_2103_02002.interactionInfoBits_ge_neg_one_of_isSubtupleIndependent`,
  `Papers.arxiv_2103_02002.mutualInfoBits_le_singleton_entropy_of_isSubtupleIndependent`,
  `Papers.arxiv_2103_02002.isSubtupleIndependent_and_interactionInfoBits_eq_neg_one_iff`,
  `Papers.arxiv_2103_02002.interactionInfoBits_eq_neg_one_iff_hypercube_covering`,
  `Papers.arxiv_2103_02002.exists_brunnian_link_witness`). On the $k$-Brunnian minima,
  $I_k = (-1)^{k-1} J_k = (-1)^k$
  (`Papers.arxiv_2103_02002.mutualInfoBits_brunnianParityProb`, correcting the printed
  `I_k = (-1)^{k-1}` on line 198, disproved in
  `Papers.arxiv_2103_02002.mutualInfoBits_brunnianParityProb_ne_neg_one_pow_sub_one`), and in
  the combinatorial reduction on line 193, $\sum_{i=1}^{k-1} (-1)^{i-1} \binom{k}{i} i = (-1)^k k$
  gives $I_k = (-1)^{k-1}(H_k - k)$ (which equals $k - H_k$ when $k$ is even and $H_k - k$ when
  $k$ is odd; proved in
  `Papers.arxiv_2103_02002.IsProbDist.mutualInfoBits_eq_alternating_binomial_of_isSubtupleIndependent`
  and `Papers.arxiv_2103_02002.IsProbDist.mutualInfoBits_eq_of_isSubtupleIndependent`).
- **Section 4, Theorem 4.3 (`paper1_GSI2021.tex:223-237`)**:
  Because $J_n = -D(p \Vert \hat{p})$, $J_n < 0$ means $D(p \Vert \hat{p}) > 0$ (and $\hat{p} = 1/8$
  sums to $1$ on `borromeanEvenThreeProb`, refuting literal Theorem 4.3 via
  `Papers.arxiv_2103_02002.not_forall_isProbDist_fin_three_interactionInfoBits_neg_imp_inconsistent_kirkwoodApprox`,
  `Papers.arxiv_2103_02002.not_forall_gt_two_isProbDist_interactionInfoBits_neg_imp_inconsistent_kirkwoodApprox`,
  and
  `Papers.arxiv_2103_02002.exists_probDist_fin_three_interactionInfoBits_neg_and_isConsistentDist_kirkwoodApprox`).
  `KirkwoodInconsistency.lean` proves three sharp repaired versions of Theorem 4.3:
  1. For $J_n(p) > 0$ (i.e., $D(p \Vert \hat{p}) < 0$, corresponding to negativity in Jakulin and
     Bratko's sign convention), Gibbs' inequality forces $\sum_x \hat{p}(x) > 1$, so $\hat{p}$
     and every marginal $\hat{p}_K$ are inconsistent
     (`Papers.arxiv_2103_02002.one_lt_sum_kirkwoodApprox_of_interactionInfoBits_pos`,
     `Papers.arxiv_2103_02002.isInconsistentDist_kirkwoodApprox_of_interactionInfoBits_pos`,
     `Papers.arxiv_2103_02002.isInconsistentDist_marginalProb_kirkwoodApprox_of_interactionInfoBits_pos`,
     `Papers.arxiv_2103_02002.exists_gt_kirkwoodApprox_of_interactionInfoBits_pos`, witnessed by
     `kirkwoodExcessThreeProb` with $\sum_x \hat{p}(x) = 35/27$ and
     `Papers.arxiv_2103_02002.exists_inconsistent_kirkwoodApprox_of_interactionInfoBits_pos_witness`).
  2. For $J_n(p) < 0$, $p \ne \hat{p}$ and any Kirkwood-factorized distribution sharing all
     proper marginals with $p$ equals $\hat{p} \ne p$
     (`Papers.arxiv_2103_02002.ne_kirkwoodApprox_of_interactionInfoBits_lt_zero`,
     `Papers.arxiv_2103_02002.eq_kirkwoodApprox_and_ne_of_isKirkwoodFactorized_of_hasSameProperMarginals`,
     `Papers.arxiv_2103_02002.not_exists_kirkwoodFactorized_with_same_proper_marginals_eq_of_interactionInfoBits_lt_zero`,
     `Papers.arxiv_2103_02002.exists_lt_kirkwoodApprox_of_interactionInfoBits_lt_zero`, with
     non-vacuity witnesses `Papers.arxiv_2103_02002.exists_isKirkwoodFactorized_witness` and
     `Papers.arxiv_2103_02002.exists_kirkwoodFactorized_with_same_proper_marginals_witness`).
  3. For $J_n(p) < 0$ with $\hat{p} \le p$ on $\mathrm{supp}(p)$, the support-restricted Kirkwood
     measure `supportRestrictedKirkwood p` has total mass strictly less than $1$ (evaluating to
     $1/2 \ne 1$ on `borromeanEvenThreeProb`), and both it and every marginal are inconsistent for
     both $J_n > 0$ and $J_n < 0$
     (`Papers.arxiv_2103_02002.sum_supportRestrictedKirkwood_lt_one_of_interactionInfoBits_lt_zero`,
     `Papers.arxiv_2103_02002.isInconsistentDist_supportRestrictedKirkwood_of_interactionInfoBits_lt_zero`,
     `Papers.arxiv_2103_02002.isInconsistentDist_marginalProb_supportRestrictedKirkwood_of_interactionInfoBits_lt_zero`,
     `Papers.arxiv_2103_02002.sum_supportRestrictedKirkwood_borromeanEvenThreeProb`, and
     `Papers.arxiv_2103_02002.exists_inconsistent_supportRestrictedKirkwood_lt_zero_witness`).
- **Downstream results**: Every sound upstream and independent definition, proposition, and theorem
  in `arXiv:2103.02002v3` is formalized, and sharp repaired theorems are proved for every literal
  claim that admits a counterexample.

## Section-to-Module Mapping

| Paper Section (`arXiv:2103.02002v3`) | Lean 4 Module(s) | Mathematical Scope |
| :--- | :--- | :--- |
| Section 2 (Eqs. (1)–(2), lines 55–65) | `InformationFunctions.lean` | Base-2 constant $c = -1/\ln 2$, canonical `ProbabilityTheory.IsProbDist` bridges (`Measure`, `PMF`, `Convexity.StdSimplex`), random-variable and subset marginals, Shannon entropy in bits $H_k$ (Eq. 1), partition-coarsening inequalities, polymatroid rank, and KL divergence in bits $D$ (Eq. 2) |
| Section 2 (Eqs. (3)–(5), lines 68–80) | `MutualInformation.lean` | Co-information $I_k$ (Eqs. 3–4), odd/even marginal log-ratio formula, and dual Möbius inversion for $H_n$ (Eq. 5) |
| Section 1 (lines 46–47), Section 2 (lines 81–98), Section 4 Remark (line 239) | `KirkwoodSuperposition.lean` | Total correlation $G_k$ and mutual independence ($G_n = 0$ and $2^n - n - 1$ vanishing $I_S$, bridged to `totalCorrelationReal`, `multiInfo`, `iIndepFun`), Kirkwood superposition $\hat{p}$ (Eqs. 6–7), interaction information $J_n$ (Eqs. 8–9), direct-sum entropy, $J_n = -D(p \Vert \hat{p})$, and $I_n = (-1)^n D(p \Vert \hat{p})$ |
| Section 1 (lines 48–50) & Section 2 (Eq. (10), lines 100–103) | `ConditionalInformation.lean` | Conditional subset entropy, conditional co-information (Eq. 10) and interaction information, conditioning chain rule, `Fin (n + 1)`-indexed chain rule, and Matsuda's chain-rule inequalities |
| Section 3, Figures 1–2 (lines 106–199) | `BrunnianParityLinks.lean` | Boolean parity, chiral $k$-Brunnian parity distributions (`brunnianParityProb`, `brunnianParityPMF`, `brunnianParityMeasure`), bipartite alternation on `SimpleGraph.hypercubeGraph k`, Hasse covering (Figure 2), and Hamming-distance properties (Figures 1–2) |
| Section 3 (lines 140–199) & Section 1 (line 50) | `SubtupleIndependence.lean` | Subtuple ($(k-1)$-wise) independence `IsSubtupleIndependent` (characterized via $1 < |S| < k$ subsets and bridged to `totalCorrelationBits` and `iIndepFun`), conditional interaction chain rule, and combinatorial/binomial reductions for $J_k$ and $I_k$ |
| Section 3, Theorem 3.3 (lines 186–199) | `GeneralKLinks.lean` | Complete $(H_i, I_i, G_i, J_i)$ profile of $k$-Brunnian parity laws, $I_k = (-1)^k$ sign theorem, Theorem 3.3 lower bound $J_k \ge -1$, upper bound $I_k \le 1$, uniqueness, hypercube-covering characterization, and non-vacuity witness for all $k \ge 2$ under subtuple independence |
| Section 3, Theorem 3.1 (lines 114–121) | `BorromeanThreeLinks.lean` | Unconditional Borromean 3-link global minimum and uniqueness on the full 7-simplex, arbitrary-alphabet lower bound, binary atomic tables and profile, ternary Borromean 3-link in base-3 trits, and $1 < |S| < n$ counterexample |
| Section 3, Theorems 3.2 & 3.3 (lines 123–198) & Section 2 (line 89) | `FullSimplexCounterexamples.lean` | Antipodal/synchronized distributions (`antipodalProb`, `synchronizedProb`), 6-point 5-variable distribution (`sixPointFiveProb`), and formal disproofs of literal full-simplex uniqueness ($k \ge 4$ even), literal full-simplex lower bound ($k = 5$ and general $k \ge 2$), and $-I_4 = D(p \Vert \hat{p})$ |
| Section 3, Theorem 3.2 (lines 124–181) | `FourLinkClassification.lean` | Unconditional 4-link lower bound $-1 \le J_4$ on the full 15-simplex and exact 10-minimizer classification (`fourLink_fullSimplex_minimizers_iff`) |
| Section 3, Theorem 3.2 & Figure 2 (lines 124–185) | `FourLinkUniquenessAndProfile.lean` | Cardinality `10` of `fourLinkMinimizerFinset`, repaired uniqueness under subtuple and single-pair independence, 16-state tables, 64 marginal equations, and 16-conjunct profile |
| Section 4, Definition 4.1 & Theorem 4.2 (lines 200–220) | `KLNegativityInconsistency.lean` | Consistent/inconsistent distributions and measures, Gibbs' total-mass bound, KL negativity implies mass $> 1$ and inconsistency (finite weights, random-variable pushforwards, and arbitrary `Measure Ω`), and non-vacuity witness |
| Section 2 (lines 89, 93) & Section 4, Theorem 4.3 (lines 223–237) | `KirkwoodCounterexamples.lean` | Explicit 3-variable counterexamples `borromeanEvenThreeProb` ($J_3 = -1$, $\sum \hat{p} = 1$), `kirkwoodExcessThreeProb` ($J_3 > 0$, $\sum \hat{p} = 35/27$), and interpolation witness for $J_3 = 0 \land p \ne \hat{p}$ |
| Section 4, Theorem 4.3 (lines 223–237) | `KirkwoodInconsistency.lean` | Formal refutation of literal Theorem 4.3 and all three sharp repaired Kirkwood inconsistency theorems (`J_n > 0` total-mass excess, `J_n < 0` factorization obstruction, and support-restricted inconsistency) |

## Highlighted Declarations

- **Information functions (`InformationFunctions.lean`, `MutualInformation.lean`, `KirkwoodSuperposition.lean`, `ConditionalInformation.lean`)**:
  `Papers.arxiv_2103_02002.subsetEntropyBits`, `Papers.arxiv_2103_02002.rvEntropyBits_le_entropyBits`,
  `Papers.arxiv_2103_02002.rvEntropyBits_fst_le`, `Papers.arxiv_2103_02002.klDivBits`,
  `Papers.arxiv_2103_02002.subsetMutualInfoBits`,
  `Papers.arxiv_2103_02002.subsetEntropyBits_eq_alternating_sum_mutualInfo`,
  `Papers.arxiv_2103_02002.totalCorrelationBits`,
  `Papers.arxiv_2103_02002.totalCorrelationBits_eq_zero_iff`,
  `Papers.arxiv_2103_02002.totalCorrelationBits_map_eq_zero_iff_iIndepFun`,
  `Papers.arxiv_2103_02002.mutuallyIndependent_iff_forall_subsetMutualInfoBits_eq_zero`,
  `Papers.arxiv_2103_02002.kirkwoodApprox`, `Papers.arxiv_2103_02002.interactionInfoBits`,
  `Papers.arxiv_2103_02002.interactionInfoBits_eq_neg_klDivBits_kirkwoodApprox`,
  `Papers.arxiv_2103_02002.subsetMutualInfoBits_insert`,
  `Papers.arxiv_2103_02002.condSubsetMutualInfoBits_nonneg_iff_le`,
  `Papers.arxiv_2103_02002.condSubsetMutualInfoBits_neg_iff_lt`.
- **Brunnian links & simplex counterexamples (`BrunnianParityLinks.lean`, `SubtupleIndependence.lean`, `GeneralKLinks.lean`, `BorromeanThreeLinks.lean`, `FullSimplexCounterexamples.lean`, `FourLinkClassification.lean`, `FourLinkUniquenessAndProfile.lean`)**:
  `Papers.arxiv_2103_02002.brunnianParityProb`,
  `Papers.arxiv_2103_02002.brunnianParityProb_hypercubeGraph_adj_alternating`,
  `Papers.arxiv_2103_02002.trueCoords_covBy_iff`,
  `Papers.arxiv_2103_02002.borromeanThree_interactionInfoBits_ge_neg_one`,
  `Papers.arxiv_2103_02002.borromeanThree_interactionInfoBits_eq_neg_one_iff`,
  `Papers.arxiv_2103_02002.ternaryBorromeanProb_trit_profile`,
  `Papers.arxiv_2103_02002.ternaryBorromeanProb_trit_interactionInfoBits_ge_neg_one`,
  `Papers.arxiv_2103_02002.fourLink_interactionInfoBits_ge_neg_one`,
  `Papers.arxiv_2103_02002.fourLink_fullSimplex_minimizers_iff`,
  `Papers.arxiv_2103_02002.card_fourLinkMinimizerFinset`,
  `Papers.arxiv_2103_02002.fourLink_interactionInfoBits_eq_neg_one_iff`,
  `Papers.arxiv_2103_02002.interactionInfoBits_ge_neg_one_of_isSubtupleIndependent`,
  `Papers.arxiv_2103_02002.mutualInfoBits_le_singleton_entropy_of_isSubtupleIndependent`,
  `Papers.arxiv_2103_02002.isSubtupleIndependent_and_interactionInfoBits_eq_neg_one_iff`,
  `Papers.arxiv_2103_02002.interactionInfoBits_eq_neg_one_iff_hypercube_covering`,
  `Papers.arxiv_2103_02002.synchronizedFourProb_counterexample`,
  `Papers.arxiv_2103_02002.interactionInfoBits_sixPointFiveProb_lt_neg_one`.
- **Inconsistency & Kirkwood repair (`KLNegativityInconsistency.lean`, `KirkwoodCounterexamples.lean`, `KirkwoodInconsistency.lean`)**:
  `Papers.arxiv_2103_02002.IsConsistentDist`, `Papers.arxiv_2103_02002.IsInconsistentDist`,
  `Papers.arxiv_2103_02002.IsConsistentMeasure`,
  `Papers.arxiv_2103_02002.IsInconsistentMeasure`,
  `Papers.arxiv_2103_02002.isInconsistentDist_of_klDivBits_lt_zero`,
  `Papers.arxiv_2103_02002.isInconsistentDist_of_rvKLDivBits_lt_zero`,
  `Papers.arxiv_2103_02002.isInconsistentMeasure_of_klDivBits_map_lt_zero`,
  `Papers.arxiv_2103_02002.not_forall_isProbDist_fin_three_interactionInfoBits_neg_imp_inconsistent_kirkwoodApprox`,
  `Papers.arxiv_2103_02002.isInconsistentDist_kirkwoodApprox_of_interactionInfoBits_pos`,
  `Papers.arxiv_2103_02002.ne_kirkwoodApprox_of_interactionInfoBits_lt_zero`,
  `Papers.arxiv_2103_02002.isInconsistentDist_supportRestrictedKirkwood_of_interactionInfoBits_lt_zero`.
