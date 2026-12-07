# About Evaluation Metrics for Contextual Uplift Modeling (`arXiv:2107.00537v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christophe Renaudin and Matthieu Martin, *About evaluation metrics for
contextual uplift modeling* (`arXiv:2107.00537v3`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2107_00537`.

## Formalization Notes

The notes below record five minor statement discrepancies encountered while formalizing the compiled
source of Christophe Renaudin and Matthieu Martin, *About evaluation metrics for contextual uplift
modeling* (`arXiv:2107.00537v3`, submitted 2021-07-01). None affect the main conclusions of the
report (the failure of unweighted AUUC on observational and unbalanced RCT datasets, the two-axis
importance-weighted $\mathrm{AUNUC}$ equivalence, or the optimal variance-reducing estimator
$V_\nu$). Each note below cites the exact compiled source location in `arXiv:2107.00537v3`, pairs
it with a Lean counterexample satisfying the paper's standing assumptions, and points to the
corresponding amended theorem.

---

### 1. Conditional vs. Marginal Propensity Weights in the 3-Term CATE Decomposition

- **Source location**: `main.tex`, Section 3.6, displayed
  equations on lines 421–427 (`arXiv:2107.00537v3`).
- **Note**: Prior to introducing Assumption 1 (Unconfoundedness), the decomposition of
  $\tau(x) = \mathbb{E}[y^{(1)} - y^{(0)} \mid x]$ into observed uplift plus two counterfactual
  bias terms writes the marginal treatment probabilities $P(t = 1)$ and $P(t = 0)$ as weights on
  the second and third terms rather than the conditional propensities $P(t = 1 \mid x)$ and
  $P(t = 0 \mid x)$. By the conditional law of total expectation given $x$, conditioning on $x$
  requires $P(t = 1 \mid x)$ and $P(t = 0 \mid x)$; when the policy is non-RCT ($P(t = 1 \mid x)
  \neq P(t = 1)$) and unconfoundedness fails, replacing conditional propensities by marginal
  probabilities changes the right-hand side on positive-probability feature fibers.
- **Lean counterexample**: `Papers.arxiv_2107_00537.exists_cate_marginal_decomp_counterexample`
  (`Papers/arxiv_2107_00537/Setting.lean`) constructs a probability space on `Bool × Bool` with
  non-zero fiber masses and strict overlap $0 < \mathbb{P}(T = 1 \mid X = x) < 1$ for every $x$
  ($1/4$ on `false`, $3/4$ on `true`, marginal $1/2$) where the marginal-weight formula evaluates
  to $1/2$ while $\tau(\mathrm{false}) = 1/4$.
- **Amended statements**: `Papers.arxiv_2107_00537.fiberCATE_eq_uplift_add_bias` and
  `Papers.arxiv_2107_00537.condAvgTreatmentEffect_ae_eq_condUplift_add_bias` prove the exact
  3-term decomposition with conditional propensities $\mathbb{P}(T = 1 \mid X = x)$ and
  $\mathbb{P}(T = 0 \mid X = x)$; `Papers.arxiv_2107_00537.fiberCATE_eq_marginal_decomp_of_rct`
  proves that the marginal-weight display holds under any RCT policy; and
  `Papers.arxiv_2107_00537.condAvgTreatmentEffect_ae_eq_condUplift` proves $\tau(x) = u(x)$ under
  Assumption 1 (Unconfoundedness) and Assumption 2 (Overlap).

---

### 2. Typographical Group Argument in the Perfect-RCT Control-Responder Split

- **Source location**: `main.tex`, Section 4.2.2, line 602 (`arXiv:2107.00537v3`).
- **Note**: In the four identities deduced from the perfect-RCT prefix decomposition
  $\Upsilon(D_N, k) = \Upsilon(T, p|T|) \cup \Upsilon(C, p|C|)$, the fourth relation is printed as
  $R_{\Upsilon}^C(D_N, k) = R_{\Upsilon}(T, p|C|)$, writing $T$ in place of the control group $C$
  on the right-hand side ($R_{\Upsilon}(C, p|C|)$).
- **Lean counterexample**:
  `Papers.arxiv_2107_00537.exists_perfectRCT_controlResponders_typo_counterexample`
  (`Papers/arxiv_2107_00537/Metrics.lean`) exhibits a 2-unit balanced perfect-RCT sample
  (`D : LoggedBanditSample Unit 2`, score model `uHat`, and decreasing-score permutation `ϕ` with
  `jointTreatedNat D ϕ 2 = 1` and `jointControlNat D ϕ 2 = 1`, consisting of one treated responder
  and one control non-responder) at $p = 1$ ($k = 2$, $k_T = k_C = 1$), where
  $R_{\Upsilon}^C(D_2, 2) = 0 = R_{\Upsilon}(C, 1) \neq 1 = R_{\Upsilon}(T, 1)$
  (`jointControlResponders D ϕ 2 = sepControlResponders D ϕ 1` and
  `jointControlResponders D ϕ 2 ≠ sepTreatedResponders D ϕ 1`).
- **Amended statements**: `Papers.arxiv_2107_00537.jointControlResponders_eq_sepControlResponders`
  (`Papers/arxiv_2107_00537/Metrics.lean`) proves
  $R_{\Upsilon}^C(D_N, k) = R_{\Upsilon}(C, N_{\Upsilon}^C(D_N, k))$ (`sepControlResponders`)
  for every sample and permutation, and
  `Papers.arxiv_2107_00537.sample_perfectRCT_proportionality` (together with algebraic
  `perfectRCT_proportionality`) deduces exact proportionality across all five rebalanced curves
  from the arm-count split relations alone.

---

### 3. Table 1 Reference (`Uplift/Sep./Abs.` vs. `Uplift/Sep./Rel.`) for Un-Rebalanced Curves

- **Source location**: `main.tex`, Section 4.2.2, lines 597 and 604, referring to Table 1
  (lines 569–575) (`arXiv:2107.00537v3`).
- **Note**: Lines 597 and 604 state that among the formulas in Table 1, only
  `Uplift/Sep./Rel.` omits population re-balancing and fails proportionality under perfect RCT. In
  Table 1, however, `Uplift/Sep./Rel.` is $\frac{R_{\Upsilon}(T, p|T|)}{|T|} -
  \frac{R_{\Upsilon}(C, p|C|)}{|C|} = \frac{1}{|T|}\bigl(R_{\Upsilon}(T, p|T|) -
  R_{\Upsilon}(C, p|C|)\frac{|T|}{|C|}\bigr)$, which *is* rebalanced and proportional to
  `Qini/Sep./Abs.` by the constant factor $1 / |T|$; it is instead `Uplift/Sep./Abs.`,
  $V(p) = R_{\Upsilon}(T, p|T|) - R_{\Upsilon}(C, p|C|)$, that omits the $|T| / |C|$ scaling factor
  and fails proportionality whenever $|T| \neq |C|$.
- **Lean counterexample**:
  `Papers.arxiv_2107_00537.exists_perfectRCT_upliftSepAbs_not_proportional`
  (`Papers/arxiv_2107_00537/Metrics.lean`) constructs an explicit $N = 8$ unbalanced perfect-RCT
  sample (`D : LoggedBanditSample Bool 8`, projected from 4 convincible `true`-feature units with
  $Y(1) = 1, Y(0) = 0$ and 4 sure-thing `false`-feature units with $Y(1) = 1, Y(0) = 1$, with 3
  treated and 1 control unit in each 4-unit block so $|T| = 6 \neq 2 = |C|$) sorted by ground-truth
  uplift (`IsDecreasingScorePerm uHat D.x ϕ`), with exact perfect-RCT splits at both $p = 1 / 2$
  ($k = 4, k_T = 3, k_C = 1$) and $p = 1$ ($k = 8, k_T = 6, k_C = 2$). At both prefixes,
  `sampleUpliftSepRel` (with constant $1 / 6$) and the remaining rebalanced sample curves are
  proportional to `sampleQiniSepAbs`, whereas no constant $c \in \mathbb{R}$ makes
  `sampleUpliftSepAbs` ($3$ at $k = 4$, $5$ at $k = 8$) proportional to `sampleQiniSepAbs` ($3$ at
  both $k = 4$ and $k = 8$).
- **Amended statements**: `Papers.arxiv_2107_00537.sample_perfectRCT_proportionality` and
  `Papers.arxiv_2107_00537.perfectRCT_proportionality` (`Papers/arxiv_2107_00537/Metrics.lean`)
  prove exact constant-factor proportionality among all five rebalanced Table 1 curves
  (`sampleQiniSepAbs` / `qiniSepAbs`, `sampleUpliftSepRel` / `upliftSepRel`, `sampleQiniJointAbs` /
  `qiniJointAbs`, `sampleUpliftJointAbs` / `upliftJointAbs`, and `sampleQiniUpliftJointRel` /
  `qiniUpliftJointRel`).

---

### 4. Pointwise $\mathrm{V_N}$ Quantile-Threshold Identities under Point-Mass Atoms

- **Source location**: `section_unbalanced_dataset.tex`, Section 6.3, line 60, and
  `appendix_lebesgue.tex`, Appendix A.2–A.3, Theorems A.4, A.5, A.7, and A.8
  (`arXiv:2107.00537v3`).
- **Note**: Appendix A.1–A.2 explicitly allows $\mathcal{R}$ and the score image
  $\mathcal{U}^*$ to be bounded unions of closed intervals including singletons (covering discrete
  and atomic uplift distributions). Under Definition 3 (`main.tex` line 714),
  $\xi(r) = \inf\{\xi \in \mathbb{R} : \mathbb{P}(\widehat{u}(x) \ge \xi) \le r\}$. Because
  $u \mapsto \mathbb{P}(\widehat{u}(x) \ge u)$ is left-continuous and constant across gaps between
  discrete score atoms, at a rank $r = R(x) \in \mathcal{R}$ corresponding to an atom, the infimum
  $\xi(r)$ jumps down to the next lower score atom rather than equaling $\xi_e(r) = \inf\{u \in
  \mathcal{U}: \mathbb{P}(\widehat{u} \ge u) = r\}$. Consequently, the pointwise identities
  $\xi(r) = \xi_e(r)$, $\xi(r) = \xi(N(r))$, $\mathrm{V_N}(r) = \mathrm{V_N}(N(r))$, and
  $\mathrm{V_N}(R(x)) = \mathrm{V_N^{\mathcal{X}}}(x)$ do not hold when $\widehat{u}_{\#}\mathbb{P}$
  has atoms, even though the integrated identity $\mathrm{AUNUC}(R(x)) =
  \mathrm{AUNUC^{\mathcal{X}}}(x)$ remains valid everywhere because the boundary rank set where
  $\mathrm{V_N}$ jumps has Lebesgue measure zero.
- **Lean counterexample**: `Papers.arxiv_2107_00537.exists_discrete_atomic_vn_discrepancy`
  (`Papers/arxiv_2107_00537/LebesgueEquiv.lean`) constructs the uniform probability measure on
  `Bool` ($1/2$ on `false`, $1/2$ on `true`) with $\widehat{u}(\mathrm{false}) = -1$,
  $\widehat{u}(\mathrm{true}) = 1$, $\tau = \widehat{u}$, $\mathcal{U} = \{-1, 1, 2\}$, and
  $\mathcal{R} = \{0, 1/2, 1\}$ (satisfying `IsGrowingMeasureFamily`), proving:
  - $\xi(1/2) = -1 \neq 1 = \xi_e(1/2)$;
  - $\xi(1/4) = 1 \neq -1 = \xi(N(1/4))$;
  - $\mathrm{V_N}(1/4) = 1/2 \neq 0 = \mathrm{V_N}(N(1/4))$ (holding on the whole interval $(0,
    1/2)$ of Lebesgue measure $1/2$);
  - $\mathrm{V_N}(R(\mathrm{true})) = 0 \neq 1/2 = \mathrm{V_N^{\mathcal{X}}}(\mathrm{true})$ (on
    an atom of probability $1/2$).
- **Amended statements**: `Papers/arxiv_2107_00537/LebesgueEquiv.lean` proves both natural
  repairs alongside the general area identity:
  1. **Exact-threshold formulation**: using $\xi_e \circ N$ (`normUpliftCurveExact`),
     `normUpliftCurveExact_eq_nextRank`, `normUpliftCurveExact_tailRank_eq_normUpliftCurveX`, and
     `normUpliftCurveExact_tailRank_eq_normUpliftCurveX_of_finite_range` hold for all finite-range
     (discrete) and compact continuous-tail uplift models.
  2. **Atomless connected-range regime**: under atomless $\widehat{u}$ with connected compact image
     $[a, b]$ and strictly antitone tail probability on $[a, b]$,
     `upliftThreshold_eq_exactThreshold_of_atomless_Icc` and
     `normUpliftCurve_tailRank_eq_normUpliftCurveX_of_atomless_Icc` establish $\xi(r) = \xi_e(r)$
     on $[0, 1)$ and $\mathrm{V_N}(R(x)) = \mathrm{V_N^{\mathcal{X}}}(x)$ for Definition 3's
     `normUpliftCurve`.
  3. **General $\mathrm{AUNUC}$ equivalence**: `aunuc_tailRank_eq_aunucX` proves
     $\mathrm{AUNUC}(R(x)) = \mathrm{AUNUC^{\mathcal{X}}}(x)$ for **every** probability space,
     measurable $\widehat{u}$, and integrable $\tau$, including distributions with arbitrary atoms
     and score ties.

---

### 5. Block-End Inequality Direction and Step 4 Tie-Weight Dependence in Section 6.5

- **Source location**: `section_unbalanced_dataset.tex`, Section 6.5, lines 135–144,
  referring to Eq. (31) on line 104 (`arXiv:2107.00537v3`).
- **Note**: Section 6.5 addresses datasets sorted by decreasing predicted uplift
  ($\widehat{u}(1) \ge \dots \ge \widehat{u}(N)$) that contain iso-predicted-uplift sub-sequences:
  1. On line 135, the set $L \subseteq \{1, \dots, N\}$ of last individuals of all
     iso-predicted-uplift sub-sequences is written as
     $\widehat{u}(i) < \widehat{u}(i + 1) \lor i = N$. Because the scores are sorted in
     non-increasing order, $\widehat{u}(i) < \widehat{u}(i + 1)$ never holds for $i < N$, so the
     literal condition collapses to $\{N\}$; the intended boundary condition is a strict score drop
     $\widehat{u}(i) > \widehat{u}(i + 1)$ (equivalently $\widehat{u}(i) \neq \widehat{u}(i + 1)$).
  2. In Steps 1–4 (lines 137–144), the text proposes linearly interpolating $V(k)$ between
     consecutive endpoints in $\{0\} \cup L$ and then computing $\mathrm{AUUC}(k)$ (or
     $\mathrm{AUNUC}(k)$) via Eq. (31),
     $\frac{1}{N} \sum_{i=1}^k \frac{V_{\mathrm{interp}}(i)}{2 q_i}$, to eliminate tie-ordering
     indeterminacy. While linear interpolation makes $V_{\mathrm{interp}}(k)$ completely invariant
     under tie-preserving permutations, Eq. (31) multiplies
     $V_{\mathrm{interp}}(i)$ by the per-unit $x$-axis step weight $\frac{1}{2 q_i}$. Whenever an
     iso-uplift tie block contains units with distinct logged propensities $q_i$ — in particular,
     on any unbalanced RCT dataset ($|T| \neq |C|$, $q_i = |T|/N$ on treated vs. $|C|/N$ on
     control) where a tie block contains both treated and control units — reordering tied treated
     and control units permutes $\frac{1}{2 q_i}$ against the varying interpolated values
     $V_{\mathrm{interp}}(i)$, so Step 4's $\mathrm{AUUC}$ and $\mathrm{AUNUC}$ still depend on
     internal tie ordering.
- **Lean counterexamples**:
  - `Papers.arxiv_2107_00537.filter_lt_adj_eq_singleton_of_antitone`
    (`Papers/arxiv_2107_00537/UnbalancedDiscrete.lean`) proves that for every $N > 0$ and
    non-increasing score vector, filtering $k \in \{1, \dots, N\}$ by
    $\widehat{u}_{k-1} < \widehat{u}_k$ collapses to $\{N\}$, whereas `isoBlockEnds 2 ![1, 0] =
    {1, 2}`.
  - `Papers.arxiv_2107_00537.exists_unbalanced_rct_tie_perm_interpDiscreteAUUC_ne`
    (`Papers/arxiv_2107_00537/UnbalancedDiscrete.lean`) constructs a 3-unit full-feedback sample
    `F : FullFeedbackSample Unit 3` ($Y(1) = 1, Y(0) = 0$), treatment assignment
    `t = ![true, true, false]` ($|T| = 2, |C| = 1$), and constant strict-RCT Markov kernel `π` with
    treatment probability $2/3$ (`IsStrictRCTPolicy π`), projecting to `D := F.toLoggedBandit t π`
    with $q = (2/3, 2/3, 1/3) = (|T|/3, |T|/3, |C|/3)$ and tied predicted uplift `uHat = fun _ ↦ 1`.
    Swapping a tied treated and control unit (`σ = Equiv.swap 0 2`) preserves
    `IsDecreasingScorePerm` and `interpDiscreteV` at every prefix ($1, 2, 3$), yet changes Step 4's
    `interpDiscreteAUUC` from $9/4$ to $7/4$ (and `interpDiscreteAUNUC` from $3/4$ to $7/12$).
- **Amended statements**: `Papers/arxiv_2107_00537/UnbalancedDiscrete.lean` defines `isoBlockEnds`
  via $\widehat{u}_k \neq \widehat{u}_{k-1}$ (`mem_isoBlockEnds_iff_lt`), proves full
  tie-permutation invariance of `interpDiscreteV` (`interpDiscreteV_perm_eq`), proves
  tie-permutation invariance of Step 4's `interpDiscreteAUUC` and `interpDiscreteAUNUC` whenever
  propensities are constant within each tie block (`interpDiscreteAUUC_perm_eq_of_const_tie_q`,
  `interpDiscreteAUNUC_perm_eq_of_const_tie_q`), and proves unconditional tie-permutation invariance
  across arbitrary unbalanced RCT and observational samples when $x$-axis step weights are averaged
  within each iso-uplift block (`blockAvgInterpAUUC`, `blockAvgInterpAUUC_perm_eq`, agreeing with
  `interpDiscreteAUUC` via `blockAvgInterpAUUC_eq_interpDiscreteAUUC` whenever propensities are
  constant on ties).

## Source & Attribution

- **Title**: *About evaluation metrics for contextual uplift modeling*
- **Author(s)**: Christophe Renaudin, Matthieu Martin
- **Copyright**: Copyright © 2021 Christophe Renaudin, Matthieu Martin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.00537v3 (`arXiv:2107.00537v3`, submitted 2021-07-01); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, propositions, theorems, corollaries,
counterexamples, and appendix derivations from the compiled source of `arXiv:2107.00537v3` under
standard Lean axioms. Specifically:

- **Causal potential-outcome framework and uplift identification (Section 3)**: full-information
  vs. anonymized observable feature $\sigma$-algebras and tower identities, Markov-kernel treatment
  assignment policies, Randomized Controlled Trial (`IsRCTPolicy`, `IsStrictRCTPolicy`) and
  pointwise/open-neighborhood non-RCT characterizations, full-feedback and logged-bandit sample
  projections, strict propensity overlap (`HasStrictOverlap`), the 3-term CATE decomposition, and
  unconfounded CATE-to-uplift identification.
- **Evaluation metrics, Qini/Uplift curve variants, QoI/RoI trade-offs, and empirical
  $\Delta\mathrm{AUNUC}$ (Section 4)**: finite-sample PEHE, decreasing-score permutations
  (`IsDecreasingScorePerm`), sample-level joint and separated responder counts
  (`jointTreatedResponders`, `jointControlResponders`, `sepTreatedResponders`,
  `sepControlResponders`) and their prefix bridge identities, algebraic and sample-level separated
  and joint Qini/Uplift curve variants (Table 1), local and standard inverse-propensity-scored
  uplift curves, algebraic and sample-level perfect-RCT proportionality
  (`perfectRCT_proportionality`, `sample_perfectRCT_proportionality`) across all five rebalanced
  Table 1 curves, three explicit concave piecewise-linear uplift curves with identical AUUC
  separating unconstrained peak gain, peak RoI, and high-RoI constrained optima, transferred
  pushforward measures (`transferredMeasure`), quantile thresholds (`upliftThresholdEReal`,
  `upliftThreshold`), normalized uplift curves (`normUpliftCurve`), $\mathrm{AUNUC}$ (`aunuc`), and
  continuous piecewise-linear empirical uplift curves with trapezoidal formulas for
  `empiricalAUNUC` and `deltaAUNUC`.
- **Counterexamples to unweighted AUUC on observational and unbalanced RCT studies (Section 5)**:
  the four-group observational probability measure (`fourGroupObsMeasure` across `CO`, `ST`, `LC`,
  `SD`), exact conditional and pooled $V_1$ slopes, Toy Example 1 (non-RCT ranking inversion under
  overall 50% treatment rate, both in expectation and on an explicit $N = 48$ finite dataset, plus
  IPS optimality restoration), Toy Example 2 (unbalanced RCT inversion at $q_0 = 3/4$, $N = 16$
  finite realization, and global balanced-RCT optimality at $q_0 = 1/2$), and Toy Example 3
  (two-group independent Bernoulli inversion for every $q_0 \in (0, 1) \setminus \{1/2\}$, the
  concrete $q_0 = 1/10$ witness with identical model capacity, and balanced $q_0 = 1/2$ global
  optimality).
- **Two-axis importance-weighted re-balancing, Riemann-to-Lebesgue transformation, and tie
  interpolation (Section 6, Appendix A, and Appendix B)**: growing measure families and pushforward
  equality `map_minRank_eq_map_nextRank`, the Riemann-to-Lebesgue transformation theorem
  (`setIntegral_nextRank_eq_integral_minRank`), gap linear interpolation, uplift sublevel sets and
  exact/atomless $\mathrm{V_N}$ equivalences, the general Fubini identity
  `aunuc_tailRank_eq_aunucX` ($\mathrm{AUNUC}(R(x)) = \mathrm{AUNUC^{\mathcal{X}}}(x)$ for all
  measurable models including atomic and tied distributions), signed outcomes and joint measures
  $\mathbb{Q}_u$ and $\mathbb{Q}_o$, Bochner integrability under mere a.e. strict overlap, $y$-axis
  and $x$-axis importance-weighted identities for $\mathrm{V_N}$, $\mathrm{V_N^{\mathcal{X}}}$,
  $\mathrm{AUNUC^{\mathcal{X}}}$, and $\mathrm{AUNUC}(R(x))$, discrete logged-bandit estimators and
  empirical RCT scaling sums, and tie-block permutation invariance and piecewise-linear
  interpolation (`isoBlockEnds`, `interpDiscreteV`, `interpDiscreteAUUC`, `blockAvgInterpAUUC`).
- **Dual inverted-label estimator $V_2$ and variance-minimizing convex combination $V_\nu$
  (Section 7.1–7.3 and Appendix C)**: empirical $V_1$, $V_2$, and $V_\nu$ rules, the 8-atom RCT
  category measure (`rctCategoryMeasure`), rescaled increments $Q_1(\alpha)$, $Q_2(\alpha)$, and
  $Q_\nu(\alpha)$, pointwise and $m$-sample prefix unbiasedness, second-moment sum
  $\frac{1}{\alpha(1 - \alpha)}$, covariance $-(p_1 - p_0)^2$, exact variance derivative, and
  strict global variance minimization at $\nu^* = p_1(1 - \alpha) + p_0 \alpha$ (equivalently
  $\nu^* + \mathbb{P}(Y = 1) = p_0 + p_1$, reducing to $\nu^* = \frac{p_0 + p_1}{2} =
  \mathbb{P}(Y = 1)$ when $\alpha = 1/2$).

*Scope notes*: Section 7.4 summarizes empirical simulation plots from an external repository
without additional theorems; `appendix_nu.tex` is commented out (`%\input{appendix_nu}`) in
`main.tex` and is therefore outside the compiled paper. Five minor statement discrepancies in
`arXiv:2107.00537v3` are documented with compiling counterexamples and amended theorems in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`arXiv:2107.00537v3`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 3, Section 4.1–4.2 (standard IPS), Section 5.1 | `Papers/arxiv_2107_00537/Setting.lean` | `IsRCTPolicy`, `IsStrictRCTPolicy`, `HasStrictOverlap`, `fiberCATE_eq_uplift_add_bias`, `condAvgTreatmentEffect_ae_eq_condUplift`, `pehe`, `IsDecreasingScorePerm`, `upliftCurveStandardIPS`, `condExp_standardIPSTerm_ae_eq` |
| Section 4.2 (Table 1, local IPS) | `Papers/arxiv_2107_00537/Metrics.lean` | `jointTreatedNat`, `jointControlNat`, `sepTreatedResponders`, `sepControlResponders`, `jointTreatedResponders_eq_sepTreatedResponders`, `sampleQiniSepAbs`, `sampleUpliftCurveLocalIPS`, `perfectRCT_proportionality`, `sample_perfectRCT_proportionality` |
| Section 4.3.2 (Figures 3–4), Section 4.5 | `Papers/arxiv_2107_00537/EmpiricalCurve.lean` | `upliftRoI`, `exists_three_concave_curves_same_auuc_distinct_qoi`, `empiricalUpliftCurvePL`, `empiricalAUNUC_eq_trapezoidal`, `deltaAUNUC_eq_sub_half` |
| Section 4.4, Section 6.3 defs, Appendix A.1 | `Papers/arxiv_2107_00537/Lebesgue.lean` | `transferredMeasure`, `upliftThresholdEReal`, `upliftThreshold`, `normUpliftCurve`, `aunuc`, `tailRank`, `normUpliftCurveX`, `aunucX`, `setIntegral_nextRank_eq_integral_minRank`, `setIntegral_nextRank_Icc_gap_linear` |
| Appendix A.2–A.3 (Theorems A.3–A.8, Theorem A.9) | `Papers/arxiv_2107_00537/LebesgueEquiv.lean` | `tailProb`, `upliftSublevel`, `exactThreshold`, `normUpliftCurveExact_tailRank_eq_normUpliftCurveX`, `normUpliftCurve_tailRank_eq_normUpliftCurveX_of_atomless_Icc`, `aunuc_tailRank_eq_aunucX` |
| Section 5.2 (Tables 2–3, Remark 8) | `Papers/arxiv_2107_00537/Counterexamples.lean` | `fourGroupObsMeasure`, `fourGroupV1CondSlope_eq`, `fourGroupV1MergedSlope_eq`, `toyExample1_nonRCT_inversion`, `exists_finite_dataset_toyExample1_inversion`, `fourGroupIPS_slopes_and_global_optimality` |
| Section 5.3–5.4 (Tables 4–5, Remark 9) | `Papers/arxiv_2107_00537/UnbalancedCounterexamples.lean` | `toyExample2_unbalanced_RCT_inversion`, `exists_finite_dataset_toyExample2_inversion`, `toyExample2_balanced_RCT_global_optimality`, `twoGroupBernoulliMeasure`, `exists_twoGroup_unbalanced_inversion`, `toyExample3_concrete_inversion`, `toyExample3_balanced_RCT_optimality` |
| Section 6.1–6.3 & Appendix B | `Papers/arxiv_2107_00537/Unbalanced.lean` | `signedOutcome`, `underlyingJointMeasure`, `observedJointMeasure`, `integrable_signedOutcome_div_observed`, `normUpliftCurve_eq_observedJointMeasure`, `normUpliftCurveX_eq_observedJointMeasure`, `aunucX_eq_observedJointMeasure`, `aunuc_tailRank_eq_observedJointMeasure`, `aunuc_tailRank_eq_double_observedJointMeasure` |
| Section 6.4–6.5 (Eq. (31)) | `Papers/arxiv_2107_00537/UnbalancedDiscrete.lean` | `discreteV_eq_rct`, `discreteAUUC_eq_rct`, `sum_rct_yaxis_scaling`, `sum_rct_xaxis_scaling`, `isoBlockEnds`, `interpDiscreteV_perm_eq`, `interpDiscreteAUUC_perm_eq_of_const_tie_q`, `blockAvgInterpAUUC_perm_eq`, `exists_unbalanced_rct_tie_perm_interpDiscreteAUUC_ne` |
| Section 7.1–7.3 & Appendix C | `Papers/arxiv_2107_00537/VarianceReduction.lean` | `v1Step`, `v2Step`, `rctCategoryMeasure`, `rescaledQ1`, `rescaledQ2`, `rescaledQNu`, `integral_prefixVNu`, `variance_prefixVNu`, `deriv_variance_rescaledQNu`, `optimalNu`, `variance_rescaledQNu_strict_min`, `optimalNu_add_prob_outcome_true`, `optimalNu_balanced_eq_prob_outcome_true` |
| Paper umbrella | `Papers/arxiv_2107_00537.lean` | Re-exports all ten modules above |
