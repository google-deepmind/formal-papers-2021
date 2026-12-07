# SWIPT-Enabled Multiple Access Channel: Effects of Decoding Cost and Non-linear EH Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record factual statement discrepancies identified during the Lean 4 formalization of
Pouria Nezhadmohammad, Mohsen Abedi, Mohammad Javad Emadi, and Risto Wichman, *"SWIPT-Enabled
Multiple Access Channel: Effects of Decoding Cost and Non-linear EH Model"* (`arXiv:2111.06444v1`,
compiled from `main.tex`). All counterexamples and repaired
theorems compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Section II-B, Remark 2 (`main.tex:235-237`): Convexity vs. Concavity of $\varphi^{-1} \circ \psi$ for MDRB Concavity.**
   - *Source statement*: Remark 2 asserts that if $\varphi^{-1}(\psi(x))$ is convex on
     $[a \rho_1^*, a \rho_c^*]$, then $d^2 R_1^* / d(R_2^*)^2 \le 0$ so the MDRB branch in (10)
     bounds a convex region (and similarly for (11)).
   - *Formalization note*: Along Branch 1, $R_2^*(\rho)$ is strictly decreasing and concave in
     $\rho$, so its inverse $\rho(R_2)$ is strictly decreasing and concave in $R_2$. Therefore
     concavity of $R_1^*(R_2) = \varphi^{-1}(\psi(\rho(R_2) a)) - R_2$ follows when
     $x \mapsto \varphi^{-1}(\psi(x))$ is monotone non-decreasing and *concave* on
     $[a \rho_1^*, a \rho_c^*]$.
   - *Counterexample & repair (`Papers/arxiv_2111_06444/SimultaneousMDRB.lean`)*:
     `remark2_convex_composition_not_concave_counterexample` exhibits physical parameters
     ($h_1 = 3/10$, $h_2 = 1/10$, $P_1 = P_2 = 1$, $N = 1/1000$, $N_p = 1$) with strictly
     increasing $\psi = \mathrm{id}$ and $\varphi(R) = \sqrt{R}$ ($\varphi^{-1}(y) = y^2$ convex on
     $[0, \infty)$) for which three points on Branch 1 satisfy $R_{2m} = (R_{2a} + R_{2b})/2$ yet
     $R_{1m} < (R_{1a} + R_{1b})/2$, giving a counterexample to concavity. `swiptSimul_branch1_concaveOn_of_cost_concave`
     and `swiptSimul_branch2_concaveOn_of_cost_concave` prove the repaired concavity theorems under
     monotonicity and concavity of $\varphi^{-1} \circ \psi$.

2. **Section II-C, Theorem 4 (`main.tex:380`): Typo in Branch-2 Sum-Rate Objective $f_2(x)$.**
   - *Source statement*: The unnumbered display for $f_2(x)$ in Theorem 4 (`main.tex:380`) writes
     $f_2(x) = \varphi^{-1}(\psi(x a) - \varphi(g_1(1-x))) + g_2(1-x)$.
   - *Formalization note*: Substituting the active User 1 constraint $R_1^* = g_2(1-x)$ from
     equation (21) into $R_2^* = \varphi^{-1}(\psi(x a) - \varphi(R_1^*))$
     gives $f_2(x) = \varphi^{-1}(\psi(x a) - \varphi(g_2(1-x))) + g_2(1-x)$.
   - *Counterexample & repair (`Papers/arxiv_2111_06444/SicSumRate.lean`)*:
     `sicF2Printed_ne_sicF2_example` exhibits an interior point $x = 1/3 \in (\rho_2^*, \rho_c^*)$
     with $h_1 = 2 > h_2 = 1 > 0$, $P_1 = P_2 = 1$, $N = 1/100$, $N_p = 1$,
     $\varphi(R) = 2^{2R} - 1$, and $\psi = \mathrm{id}$ where the printed formula `sicF2Printed`
     and the Branch-2 sum rate `sicF2` strictly disagree. `sicP2_optimal_branch_characterization`,
     `sicP2_optimal_branch_hasDerivAt_zero`, and `sicP2_optimal_sumRate_eq_max_candidates` formalize
     Theorem 4 using `sicF2`.

3. **Section II-C, Lemma 3 (`main.tex:388-412`) & Appendix B (`main.tex:647-695`): Branch-1 Restriction, Inequality (64), and Equation (63) Typo.**
   - *Source statement*: Lemma 3 gives the closed-form $\tilde{\rho}$ of (24) and sum rate (25)
     with $\tilde{R}_1 + \tilde{R}_2 = g(\frac{(1-\tilde{\rho})A}{(1-\tilde{\rho})N_u + N_p}) + g(\frac{(1-\tilde{\rho})B}{N_p})$
     as the global solution to $\mathbf{P2}$ in the linear-EH, exponential-cost, $N \ll N_p$
     regime, asserting $\beta C N_p < \Delta$ unconditionally in (64) and writing
     the expanded logarithm numerator in (63) with
     $\frac{\eta a |h_2|^2 P_2 (1-\rho)}{\beta N_p}$.
   - *Formalization notes & counterexamples (`Papers/arxiv_2111_06444/SicLinearSpecialCase.lean`)*:
     1. In Appendix B, substituting (60) into (62) requires both
        $\beta (A + B) N_p \le \Delta$ (equivalently $\tilde{\rho} \le \rho_c$) and restriction to
        Branch 1 ($R_2 = g_1(1-\rho)$). `sicLinearOptimal_not_global_max_on_branch2_counterexample`
        exhibits parameters ($h_1 = 5$, $h_2 = 4.9$, $P_1 = P_2 = 1$, $N = 0$, $N_p = 1$,
        $\beta = 20$, $\eta = 1/2$) satisfying $0 < h_2 < h_1$, $0 < \eta \le 1$, and
        $\beta (A+B) N_p < \Delta$ where a feasible Branch-2 point achieves a strictly higher sum
        rate than (25).
     2. `sicLinear_eq64_failure_example` ($h_1 = \sqrt{10}$, $h_2 = \sqrt{2}$, $P_1 = P_2 = 1$,
        $N = 0$, $N_p = 1$, $\beta = 10$, $\eta = 1/5$) gives $\Delta < \beta (A + B) N_p$ and
        $\rho_c < \tilde{\rho}$, giving a counterexample to unconditional inequality (64).
     3. `sicLinearSumRateArgPrinted_ne_sicLinearSumRateArg_example` ($h_1 = 2$, $h_2 = 1$,
        $P_1 = P_2 = 1$, $N = 0$, $N_p = 1$, $\beta = 1$, $\eta = 1/2$, $\rho = 1/2$) shows that
        equation (63) omits a factor of $\rho$ in $\frac{\eta a |h_2|^2 P_2 \rho (1 - \rho)}{\beta N_p}$.
     4. `sicLinearOptimal_branch1_global_max` proves the repaired global optimality theorem over
        Branch 1 under the explicit condition $\beta (A + B) N_p \le \Delta$.

4. **Section III-B, Lemma 4 (`main.tex:470-478`): Active-Cooperation Requirement ($P_{u1}, P_{u2} > 0$).**
   - *Source statement*: Lemma 4 states that at an optimal solution of
     $\mathbf{P3}$, all constraints (37)–(40) hold with
     equality, while lines 477–478 note that decreasing $P_{u1}$ and $P_{u2}$ in the proof requires
     $P_{u1}, P_{u2} > 0$.
   - *Counterexamples & repair (`Papers/arxiv_2111_06444/CoopModel.lean`, `Papers/arxiv_2111_06444/CoopLinearSolution.lean`)*:
     `coopP3_optimal_constraints_not_eq_of_Pu_zero` ($P_{u1} = P_{u2} = 0$) and
     `coopP3_optimal_constraints_not_eq_of_single_Pu_zero` ($P_{u1} = 1$, $P_{u2} = 0$) construct
     globally optimal solutions to $\mathbf{P3}$ satisfying all standing assumptions
     ($0 < \mu_1, \mu_2$, $N = 1000 N_1 = 1000 N_2 > 0$, $1 - \beta^2 b c \neq 0$, $0 < \eta \le 1$)
     where destination constraints (39)–(40) (and in the single-zero case user constraint (37))
     hold with strict inequality. `coopP3_optimal_constraints_eq` proves all four equalities under
     the active-cooperation hypotheses $P_{u1} > 0$ and $P_{u2} > 0$ (and non-trivial weights
     $\mu_1 \ge 0$, $\mu_1 + \mu_2 > 0$).

5. **Section III-B, Theorem 5 (`main.tex:514-547`) & Remark 5 (`main.tex:549-552`): Negative Unconstrained Powers from the Linear System.**
   - *Source statement*: Theorem 5 expresses the optimal
     $(\tilde{P}_{u1}, \tilde{P}_{u2})$ of $\mathbf{P4}$ via the $2 \times 2$ matrix formula (57)
     solving the stationarity equations (55)–(56)
     obtained by differentiating (54), and Remark 5 notes non-negativity is required
     on $\tilde{P}_{12}, \tilde{P}_{21}, \tilde{P}_{u1}, \tilde{P}_{u2}$ and states that otherwise
     cooperation is not optimal and classical PS-SWIPT should be used instead.
   - *Formalization note (`Papers/arxiv_2111_06444/CoopLinearSolution.lean`, `Papers/arxiv_2111_06444/Benchmarks.lean`)*:
     When forming (55)–(56) from $\partial(\text{obj})/\partial P_{u1} = 0$ and
     $\partial(\text{obj})/\partial P_{u2} = 0$ without the destination constraints (46)–(47), the
     resulting matrix solution (57) evaluates identically to $\tilde{P}_{u1} = P_{U1} + 1/b + \beta$
     and $\tilde{P}_{u2} = P_{U2} + 1/c + \beta$ whenever $E D - F C \neq 0$, which upon
     substitution into (52)–(53) yields $\tilde{P}_{12} = -1/b < 0$ and
     $\tilde{P}_{21} = -1/c < 0$ for every non-degenerate parameter choice.
   - *Disproof & repair*: `Papers.arxiv_2111_06444.not_isCoopP4Feasible_coopMatrix` (with exact algebraic evaluations
     `Papers.arxiv_2111_06444.coopElimP12_coopMatrix_eq` and
     `Papers.arxiv_2111_06444.coopElimP21_coopMatrix_eq`) proves that
     (57) paired with (52)–(53) is never feasible for $\mathbf{P4}$ whenever $b, c, \mu_1, \mu_2 > 0$
     and $1 - \beta^2 b c \neq 0$. `Papers.arxiv_2111_06444.coopP4_optimal_characterization`
     proves the sound active-cooperation characterization (all four constraints equal, linear
     eliminations (52)–(53), reduced objective (54), and optimal PS factor (58)) at
     any $\mathbf{P4}$-optimal tuple with $P_{u1}, P_{u2} > 0$, and
     `Papers.arxiv_2111_06444.coopBenchmark_active_optimal_and_outperforms` proves that on the
     Section IV physical parameters ($1 - \beta^2 b c \neq 0$, $\mathrm{coopDet} \neq 0$, so (57)
     gives negative powers), an active interior cooperation global optimum with $P_{u1}, P_{u2} > 0$
     exists and strictly outperforms both non-cooperative allocations and classical simultaneous
     decoding (also refuting the Remark 5 claim at `main.tex:550-551` that negative powers from (57)
     imply cooperation is suboptimal). No downstream results in the paper are left unformalized due to
     this discrepancy: Eq. (58) for $\tilde{\rho}$ and the linear eliminations (52)–(53) at
     active-cooperation optima are formalized in `Papers.arxiv_2111_06444.coopP4_optimal_characterization`,
     and Section IV analyzes Problem $\mathbf{P3}$ with the non-linear rectifier directly.

## Source & Attribution

- **Title**: *SWIPT-Enabled Multiple Access Channel: Effects of Decoding Cost and Non-linear EH Model*
- **Author(s)**: Pouria Nezhadmohammad, Mohsen Abedi, Mohammad Javad Emadi, Risto Wichman
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2111.06444 (`arXiv:2111.06444v1`); DOI: https://doi.org/10.1109/TCOMM.2021.3121035; arXiv cs.IT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all sound analytical results, optimization problems ($\mathbf{P1}$–$\mathbf{P4}$),
closed-form expressions, boundary characterizations, decoding-cost comparisons, and numerical
hardware parameter regimes of `arXiv:2111.06444v1` (`main.tex`).
The physical information-theoretic rate bounds ((6)–(9), (17)–(19), and (30)–(35)) are modeled
directly via the paper's Gaussian mutual-information expressions using `Real.logb 2` and real-valued
channel gains, decoding costs, and RF-to-DC rectifier maps. Empirical simulation plots in Section IV
(Figs. 3–5) are formalized via the analytical comparison theorems and exact Section IV parameter
instantiations rather than rasterized curve data.

All modules compile without `sorry` and depend strictly on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or external postulates.
Where compiled source statements contained domain or formula discrepancies (Remark 2, Theorem 4,
Lemma 3 / Appendix B, Lemma 4, and Theorem 5 / Remark 5), compiling counterexamples, disproofs, and
amended theorems are documented in `## Formalization Notes`. In particular, Theorem 5's
unconstrained $2 \times 2$ matrix power formula (57) is formally disproved in `## Formalization Notes`
under standard Lean axioms, while its active-cooperation power-splitting formula (58)
and linear eliminations (52)–(53) are proved in full.

## Module Map

- [`Papers/arxiv_2111_06444.lean`](Papers/arxiv_2111_06444/): Root export module for `Papers.arxiv_2111_06444`.
- [`SystemModel.lean`](Papers/arxiv_2111_06444/SystemModel.lean): Gaussian MAC rate `macRate`, power-split ID rate `swiptIdRate`
  and its concavity, non-linear logistic rectifier `swiptRectifierDC`, linear EH `linearEH`, and
  decoding-cost functions (`expCost`, `expCostInv`, `concaveCost`, `linearCost`, `constCost`).
- [`SimultaneousRegion.lean`](Papers/arxiv_2111_06444/SimultaneousRegion.lean): Simultaneous decoding rate bounds,
  `IsSwiptSimulAchievableAt`, threshold functions $\Gamma_c, \Gamma_1, \Gamma_2$, and existence,
  uniqueness, and strict ordering ($\rho_1^*, \rho_2^* < \rho_c^*$) of the thresholds.
- [`SimultaneousMDRB.lean`](Papers/arxiv_2111_06444/SimultaneousMDRB.lean): Theorem 1 three-branch MDRB characterization,
  Remark 2 slope bounds (`HasDerivAt` and secant slope $\le -1$), repaired concavity theorems,
  Remark 2 counterexample, and convex-hull maximum departure region.
- [`SimultaneousSumRate.lean`](Papers/arxiv_2111_06444/SimultaneousSumRate.lean): Problem $\mathbf{P1}$, Lemma 1 active
  constraints, Theorem 2 unique PS factor, Remark 3 bound, and Remark 4 closed-form solution.
- [`SicMDRB.lean`](Papers/arxiv_2111_06444/SicMDRB.lean): SIC rate bounds, chain rule `sicG2_add_sicG1`, Theorem 3
  thresholds and bidirectional MDRB characterization, swapped decoding order, and convex hull.
- [`SicSumRate.lean`](Papers/arxiv_2111_06444/SicSumRate.lean): Problem $\mathbf{P2}$, Lemma 2, Appendix A convex-hull
  time-sharing bound, Theorem 4 finite-candidate `MAX`/`ARGMAX` characterization, and `sicF2`
  formalization note witness.
- [`SicLinearSpecialCase.lean`](Papers/arxiv_2111_06444/SicLinearSpecialCase.lean): Lemma 3 & Appendix B closed-form
  Branch-1 solution, quadratic feasibility equivalence, and counterexamples for Branch-2
  suboptimality, Eq. (64), and Eq. (63).
- [`CoopModel.lean`](Papers/arxiv_2111_06444/CoopModel.lean): Section III cooperative signal power `coopSignalPower`,
  Problem $\mathbf{P3}$ equivalence and compactness existence, and amended Lemma 4.
- [`CoopLinearSolution.lean`](Papers/arxiv_2111_06444/CoopLinearSolution.lean): Problem $\mathbf{P4}$, Lemma 4 zero-power
  counterexamples, partial derivatives of `coopReducedObj`, Theorem 5 matrix system and
  determinant factorization, Remark 5 degeneracy/non-uniqueness, negative-power formalization note, and
  repaired active-cooperation characterization.
- [`DecodingCostComparison.lean`](Papers/arxiv_2111_06444/DecodingCostComparison.lean): Section IV region inclusions and
  equality across `expCost` (SIC $\supsetneq$ Simultaneous), `concaveCost` (Simultaneous $\supset$
  SIC), `linearCost` (exact equality), and `constCost` thresholds, plus non-linear rectifier
  saturation bounds.
- [`Benchmarks.lean`](Papers/arxiv_2111_06444/Benchmarks.lean): Section IV physical hardware parameters, closed-form
  inverse `swiptRectifierDCInv`, joint non-vacuity across all schemes, and active-cooperation vs.
  weak-interuser benchmark theorems.
- `## Formalization Notes`: Source discrepancies, counterexamples, and amended statements.
