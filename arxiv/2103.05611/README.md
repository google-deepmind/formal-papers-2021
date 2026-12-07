# Optimal Pricing with a Single Point (`arXiv:2103.05611v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source `Main_MS_paper_R1.tex` (`arXiv:2103.05611v2`,
Amine Allouah, Achraf Bahamou, and Omar Besbes, *Optimal Pricing with a Single Point*). Every
discrepancy below is accompanied by a formal counterexample proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in
[`Errata.lean`](Papers/arxiv_2103_05611/Errata.lean) or
[`Asymptotics.lean`](Papers/arxiv_2103_05611/Asymptotics.lean), alongside the amended statement
proved in the main modules.

### 1. $\alpha$-Virtual Value Definition (§2)

- **Source text**: Section 2 (`Main_MS_paper_R1.tex:779, 860`) defines $\alpha$-strongly regular
  distributions via "$(1 - \alpha) v - \overline{F}(v)/f(v)$ is non-increasing" (and at l. 860
  writes $(1 - \alpha)v - f(v)/\overline{F}(v)$ non-increasing), whereas the preceding paragraph
  (`l. 775`, "non-decreasing virtual value $v - \overline{F}(v)/f(v)$") and Appendix A (`l. 2203`)
  define $\phi_F^\alpha(v) := (1 - \alpha) v - \overline{F}(v)/f(v)$ as non-decreasing.
- **Counterexample and formalization**: `Papers.arxiv_2103_05611.expMeasure_virtualValue_literal_not_antitone`
  (`l. 779`) and `Papers.arxiv_2103_05611.expMeasure_virtualValue_not_antitone` (`l. 860`) verify
  that `expMeasure 1` belongs to `alphaRegularDistSet 0 1 {Real.exp (-1)}` while both
  $v \mapsto (1 - 0)v - \overline{F}(v)/f(v) = v - 1$ and $v \mapsto (1 - 0)v - f(v)/\overline{F}(v) = v - 1$
  are strictly increasing on $(0, \infty)$.
- **Formalization**: `Papers.arxiv_2103_05611.IsAlphaStronglyRegular`
  ([`Model.lean`](Papers/arxiv_2103_05611/Model.lean)) uses the monotone non-decreasing
  $\alpha$-virtual value $(1 - \alpha)v - \overline{F}(v)/f(v)$ on the open support interval.

### 2. Nature Reduction Domain (Theorem 3.1 and Proposition F.1)

- **Source text**: In `Main_MS_paper_R1.tex` (v2), Eq. (3.4) (`l. 924`) for Theorem 3.1 and
  Eq. (F.1) (`l. 4259`) for Proposition F.1 use the split domain
  $[\underline{r}_\alpha(w, q_l), w) \cup [w, \overline{r}_\alpha(w, q_h)]$ (with empty right
  branch when $\overline{r}_\alpha(w, q_h) < w$) and lower integral limit $0$ at `l. 4773` (minor
  $(w, q)$ denominator typos remain in intermediate displays at `l. 4750, 4772`), refining the
  closed-interval formulation $[\underline{r}_\alpha(w, q), \overline{r}_\alpha(w, q)]$ from `v1`.
- **Counterexample and formalization**: `Papers.arxiv_2103_05611.eq_subset_literal_omits_mem` and
  `Papers.arxiv_2103_05611.eq_subset_literal_refutes_thm_LB_1D` document why the split-domain
  convention is necessary whenever $\overline{r}_\alpha(w, q) < w$ (at $\alpha = 1, w = 1,
  q = e^{-2}$, $\overline{r}_1(1, q) = 1/2 < 3/4$ while $F_{1, 3/4, 1, q} \in \mathcal{F}_1(1, \{q\})$
  has optimal reserve $3/4$, and $\Psi = \delta_{1/2}$ achieves worst-case ratio $\ge 3/4$ on
  $[1/3, 1/2]$ but $\le 2/3$ on $\mathcal{F}_1(1, \{q\})$).
- **Formalization**: `reducedParamSet`
  ([`NatureReduction.lean`](Papers/arxiv_2103_05611/NatureReduction.lean)) uses
  $\{r \ge \underline{r}_\alpha(w, q) \mid r < w \lor (r: \mathrm{WithTop}\ \mathbb{R}) \le
  \overline{r}_\alpha(w, q)\}$, and `reducedDistSetInterval` /
  `maximinRatio_alphaRegularDistSet_Icc_eq_reduced`
  ([`MechanismReduction.lean`](Papers/arxiv_2103_05611/MechanismReduction.lean)) formalize
  Proposition F.1 with lower integral limit $0$, $(w, q_h)$, and split domain
  $[\underline{r}_\alpha(w, q_l), w) \cup [w, \overline{r}_\alpha(w, q_h)]$.

### 3. Feasibility Set $\mathcal{B}_h$ at $r^* = w$ (Lemma C.4)

- **Source text**: In `Main_MS_paper_R1.tex` (v2), Lemma C.4 (`l. 2688--2689`) separates
  $\mathcal{B}_l$ on $[0, w) \times [0, 1]$ and $\mathcal{B}_h$ on $[w, +\infty) \times [0, 1]$
  (resolving the `v1` defect $(w, 1) \in \mathcal{B}_l$), while $\mathcal{B}_h$ at $r^* = w$
  still requires $w \le \overline{r}_\alpha(w, q)$.
- **Counterexample and formalization**:
  `Papers.arxiv_2103_05611.lem_opt_feas_literal_counterexample` verifies that $(1, 1)$ satisfies
  every inequality of the `v1` $\mathcal{B}_l$ formula at $\alpha = 1, w = 1, q = 1/2$, while
  $(1, 1) \notin \mathcal{B}_1(1, 1/2)$ because $\overline{F}(1) = 1/2 \ne 1$.
- **Formalization**: `mem_feasibleReservePairSet_iff`
  ([`NatureReduction.lean`](Papers/arxiv_2103_05611/NatureReduction.lean)) separates $r^* < w$
  ($\mathcal{B}_l$), $r^* = w$ ($q^* = q$ and $w \le \overline{r}_\alpha(w, q)$), and $r^* > w$
  ($\mathcal{B}_h$). Reserve-price uniqueness in the proof of Lemma C.3 is also bypassed via direct
  revenue comparison.

### 4. Deterministic Inner Infimum Reduction and $\hat{q}$ Domain (Proposition D.1, Lemma D.2)

- **Source text**: In `v2`, Proposition D.1 (`Main_MS_paper_R1.tex:2907--2920`) uses the unified
  formulas $\mu_{\alpha,q}(p)$ and $1/\mu_{1,q}(p)$ (replacing the commented-out `v1` $\mu_q(p)$
  expression at `l. 2930--2932`). The boundary expression $\alpha^{\alpha/(\alpha-1)}$ at
  $\alpha = 1$ and the left-hand term at $p = 1$ (`l. 1665, 2912`) are interpreted by their
  continuous limits $e$ and $q$, and the defining equation for $\hat{q}$ (`l. 1692, 2966`) is
  quantified on $(0, 1)$ rather than $[0, 1]$ to avoid the undefined endpoints $q \in \{0, 1\}$.
- **Counterexample and formalization**:
  `Papers.arxiv_2103_05611.thm_deterministic_perf_pb_literal_muQ_false` records that plugging the
  `v1` `muOneQ` formula into $(q/e)\mu e^\mu$ yields $\le 1/4$ across $[1/(1+\log q^{-1}), 1]$
  at $q = 1/4$, strictly below the true MHR deterministic maximin ratio.
- **Formalization**: `muQ`, `detRatioPb_one_eq`, and `existsUnique_lambertW_prod_eq_one`
  ([`Deterministic.lean`](Papers/arxiv_2103_05611/Deterministic.lean)), together with
  `detPbRightConst` and `detRatioPb`
  ([`DeterministicRegular.lean`](Papers/arxiv_2103_05611/DeterministicRegular.lean)), formalize the
  exact formulas on their well-defined domains.

### 5. Deterministic Ratio Properties (Lemmas D.1–D.2)

- **Source text**: In `v2` (`Main_MS_paper_R1.tex:2950--2967`), Lemmas D.1–D.2 replace the earlier
  `v1` regular-only monotonicity lemma (`ratio_regular_properties`, which wrote $[1, q]$ and claimed
  $q \ge 1/2$ for $R_3 \le R_2$ and $q \ge 1/4$ for $R_1 \le R_2$ when $p \le p_{13,0,q}$) with
  `ratio_alpha_properties` (Items 1–3 for all $\alpha \in [0, 1]$, Item 4 for $\alpha \in \{0, 1\}$)
  and `r3_properties` (yielding $\hat{q}_0 = 1/4$ and $\hat{q}_1 = \hat{q}$). In the proof of Item 2
  of `ratio_alpha_properties` (`l. 3322`), `Main_MS_paper_R1.tex` writes
  $\lim_{p \to 1} R_{12,\alpha,q}(p) = 0$, whereas the true limit is $q \in (0, 1)$ (which still
  strictly separates $R_{12,\alpha,q}(1) = q < 1$ from $R_{12,\alpha,q}(\underline{r}_\alpha(1, q))
  = 1 + \Gamma_\alpha^{-1}(q) > 1$).
- **Counterexample and formalization**:
  `Papers.arxiv_2103_05611.ratio_regular_properties_literal_item2_false` shows
  $\forall p \in [2/5, 1], R_3(p, 2/5) \le R_2(p, 2/5)$ even though $2/5 < 1/2$, and
  `Papers.arxiv_2103_05611.ratio_regular_properties_literal_item5_false` shows at
  $q = 9/25 \ge 1/4$ and $p = 1/2 \le 1 - (1 - 2q)^2/(1 - q)$ that $R_2(p, q) < R_1(p, q)$.
- **Formalization**: [`DeterministicAlpha.lean`](Papers/arxiv_2103_05611/DeterministicAlpha.lean)
  formalizes $\tilde{v}_\alpha$, $\underline{q}_\alpha$, $R_{1,\alpha}$, $R_{2,\alpha}$,
  $R_{3,\alpha}$, and Lemma D.1 (`ratio_alpha_properties`: Items 1–3 for all $\alpha \in [0, 1]$
  and $q \in (0, 1)$, and Item 4 for $\alpha \in \{0, 1\}$). In addition,
  `ratio_regular_properties`
  ([`DeterministicRegular.lean`](Papers/arxiv_2103_05611/DeterministicRegular.lean)) establishes
  the sharp $\alpha = 0$ inequalities: $q \ge (3 - \sqrt{5})/2$ for $\forall p \in [q, 1],
  R_3 \le R_2$, and $R_1 \le R_2 \iff p \ge 2\sqrt{q}/(1 + \sqrt{q})$ (which holds at
  $p_{13,0,q}$ iff $q \ge 1/4$).

### 6. Truncation Bound (Lemma E.1)

- **Source text**: In `v2`, Lemma E.1 (`Main_MS_paper_R1.tex:3508`) states the sharp linear
  denominator $1 / (q (1 + (q^{-1} - 1)(b / w))) \mathbf{1}\{b \le \overline{r}_\alpha\}$
  (fixing the `v1` squared denominator $(1 + (q^{-1} - 1)b)^2$ and missing $b/w$ scaling).
- **Counterexample and formalization**: `Papers.arxiv_2103_05611.lem_bsupport_literal_false`
  ($\alpha = 0, w = 1, q = 1/2, b = 2, r = 10, \Psi = \delta_{10}$ gives $11/15 < 7/9$) and
  `Papers.arxiv_2103_05611.lem_bsupport_unscaled_false` ($w = 10, b = 20, q = 1/2, r = 100$
  refutes the unscaled $b$ denominator even without the square).
- **Formalization**: `competitiveRatio_truncateMech_ge`
  ([`MechanismReduction.lean`](Papers/arxiv_2103_05611/MechanismReduction.lean)) proves the
  $b / w$-scaled bound $1 / (q (1 + (q^{-1} - 1)(b / w))) \mathbf{1}\{b < \overline{r}_\alpha(w, q)\}$.

### 7. Grid Reduction (Proposition 5.1 and Proposition F.2)

- **Source text**: In `Main_MS_paper_R1.tex` (v2), Proposition 5.1 (`l. 1795--1801`) still
  requires only $0 < a_1 \le w \le a_N$ (omitting $a_1 \le \underline{r}_\alpha(w, q)$) and omits
  $1/w$ scaling on $a_N$ in the truncation term (whereas its proof at `l. 3580` cites Lemma E.1
  with $a_N / w$ scaling). Meanwhile, Proposition F.2 (`l. 4283--4289`) includes
  $a_0 = \underline{r}_\alpha(w, q_l)$ and $a_N / w$ scaling (repairing `v1`).
- **Counterexample and formalization**:
  `Papers.arxiv_2103_05611.thm_mechanismreduction_literal_a0_false` (grid on $[9/10, 20]$ with
  $w = 1, q = 1/10$, where $\underline{r}_0 = 1/10 < 9/10$) and
  `Papers.arxiv_2103_05611.thm_mechanismreduction_literal_unscaled_false` ($w = 1000$ grid on
  $[750, 1000]$) refute literal Proposition 5.1 (`thm_mechanismreduction_uncertainty_unscaled_false`
  also documents the necessity of $a_N/w$ scaling in Proposition F.2).
- **Formalization**: `exists_discreteMech_worstCaseRatio_ge` and
  `exists_discreteMech_worstCaseRatio_Icc_ge`
  ([`MechanismReduction.lean`](Papers/arxiv_2103_05611/MechanismReduction.lean)) require
  $0 < a_0 \le \underline{r}_\alpha(w, q_l)$, $w \le a_N$, and include $a_N / w$ scaling (strictly
  generalizing $a_0 = \underline{r}_\alpha(w, q_l)$ in Proposition F.2).

### 8. Lower-Bound Linear Programs (Theorem 5.1 and Theorem 6.1)

- **Source text**: In `Main_MS_paper_R1.tex` (v2), the lower-bound LPs (`eq:small-LP` at
  `l. 1811--1814`, `eq:small-LP-2` at `l. 2055--2060`) and Theorems 5.1 (i) (`l. 1818--1824`) and
  6.1 (i) (`l. 2064--2070`) include $p_{2N} \ge 0$, while Part (i) still omits
  $a_0 \le \underline{r}_\alpha(w, q_l)$, $a_{2N+1} \le \overline{r}_\alpha(w, q_h)$ when
  $w < \overline{r}_\alpha(w, q_h)$, unified $0\dots 2N+1$ grid indexing (as used in Part (ii) at
  `l. 2071` and Appendix F at `l. 4292`), and the right-tail truncation penalty (or tail
  constraint).
- **Counterexample and formalization**:
  `Papers.arxiv_2103_05611.eq_small_LP_literal_exceeds_maximinRatio` (with
  `Papers.arxiv_2103_05611.maximinRatio_regular_threeQuarters_le`) exhibits feasible weights on the
  5-point grid $[3/4, 17/20, 19/20, 1, 1001/1000]$ achieving objective $9/11 > 503/800 \ge
  \mathcal{R}$, and `Papers.arxiv_2103_05611.lpLowerVal_exceeds_maximinRatio` confirms the same
  overflow even on the 6-point grid when the truncation penalty or tail constraint is omitted.
- **Formalization**: [`RandomizedLP.lean`](Papers/arxiv_2103_05611/RandomizedLP.lean) formalizes
  both the truncation-penalized soundness theorem (`lpLowerVal_sub_trunc_le_maximinRatio_Icc` /
  `_singleton`) and the zero-penalty attainment and lower-bound theorems with restored tail
  constraint (`exists_discreteMech_lpLowerValTail_le_worstCaseRatio_Icc` / `_singleton`,
  `lpLowerValTail_le_maximinRatio_Icc` / `_singleton`) on a unified $(2N+2)$-point grid, while
  [`RandomizedLPConvergence.lean`](Papers/arxiv_2103_05611/RandomizedLPConvergence.lean) proves
  matching $O(1/\sqrt{N})$ convergence for both `lpLowerValTail`
  (`exists_grid_maximinRatio_Icc_le_lpLowerValTail_add_div_sqrt` / `_singleton`) and the
  truncation-penalized `lpLowerVal` objective
  (`exists_grid_maximinRatio_Icc_le_lpLowerVal_sub_trunc_add_div_sqrt` / `_singleton`)
  (Theorem 5.1 (ii) and Theorem 6.1 (ii)). Note that `lpLowerLeftRhs` sums over
  `j : Fin (N + 1)` ($a_0, \dots, a_N < w$) and conservatively omits the nonnegative $j = N + 1$
  incumbent-price term $w q_l p_{N+1}$ present in `eq:small-LP` (`l. 1812`) and `eq:small-LP-2`
  (`l. 2056`), tightening feasibility in the safe direction for lower-bound soundness while
  remaining compatible with the $O(1/\sqrt{N})$ convergence upper bound.

### 9. Asymptotic Bounds at $q \to 0$ and $q \to 1$ (Proposition 5.2 and Proposition 5.3)

- **Source text**:
  1. Section 5.2 (`Main_MS_paper_R1.tex:2007--2017`) states Proposition 5.2 pointwise ($\forall q
     \in (0, 0.4), \forall \alpha \in [0, 1], \exists c_1, c_2 > 0, \dots$), while the surrounding
     prose asserts uniform $\Theta(\log(q^{-1}))$ (intended $\Theta(1/\log(q^{-1}))$) scaling for
     both regular and MHR distributions and Appendix E (`l. 3755`) analyzes only $\alpha = 0$.
  2. In `v2`, Appendix E Step 1 of Proposition 5.3 (`l. 4099--4102`) uses $9/16$ and $9/32$
     (fixing the `v1` $9/4$ / $9/6$ constant typo). In Step 2 (`l. 4112`), the adversarial mixture
     uses $\alpha = 0$ laws $F_0 \in \mathcal{F}_0$, which lower-bound $\mathcal{F}_\alpha$ for
     $\alpha > 0$.
- **Counterexample and formalization**:
  `Papers.arxiv_2103_05611.not_exists_mhr_small_q_upper_inv_log`
  ([`Asymptotics.lean`](Papers/arxiv_2103_05611/Asymptotics.lean)) proves that no uniform $c_2 > 0$
  satisfies $\mathcal{R}(\mathcal{P}, \mathcal{F}_1(w, \{q\})) \le c_2 / \log(q^{-1})$ for all
  $q \in (0, 2/5)$, since `maximinRatio_mhr_lower_small_q` gives a lower bound of
  $(1/2)/\log(1 + \log(q^{-1}))$. Meanwhile, `alphaRegular_small_q_bounds_uniform` proves that
  uniform $\Theta_\alpha(1/\log(q^{-1}))$ scaling does hold for every fixed $\alpha \in [0, 1)$.
  `Papers.arxiv_2103_05611.lem_qonebounds_proof_constant_false`
  ([`Errata.lean`](Papers/arxiv_2103_05611/Errata.lean)) verifies why the `v1` constant
  $(9/6)/\log(1/(1 - 3/4)) > 1 \ge \mathcal{R}$ fails at $q = 3/4$.
- **Formalization**: [`Asymptotics.lean`](Papers/arxiv_2103_05611/Asymptotics.lean) proves
  pointwise Proposition 5.2 (`maximinRatio_small_q_bounds`), uniform $\Theta_\alpha(1/\log(q^{-1}))$
  bounds for all $\alpha \in [0, 1)$ (`alphaRegular_small_q_bounds_uniform`,
  `regular_small_q_bounds_uniform`), uniform $\Omega(1/\log(q^{-1}))$ lower bounds for all
  $\alpha \in [0, 1]$ (`maximinRatio_alphaRegular_zero_lower_small_q`), and uniform
  $\Theta(1/\log((1 - q)^{-1}))$ bounds for all $\alpha \in [0, 1]$
  (`maximinRatio_large_q_bounds_uniform`, `maximinRatio_large_q_bounds`) using the valid lower
  constant $(1/4)\log 2$ and an explicit $\alpha = 1$ upper-bound mixture.

### 10. Upper-Bound Linear Program (Appendix F.3)

- **Source text**: In `v2` (`Main_MS_paper_R1.tex:4815--4862`), Appendix F.3 corrects the `v1`
  upper-bound LP formulation (using lower integration limit $a_0 = 0$, upper-index range
  $i = N+1 \dots 2N$, simplex indices $j = 1 \dots 2N+1$, and valid bracket placement on the tail
  term).
- **Counterexample and formalization**: `Papers.arxiv_2103_05611.apx_upb_params_literal_tail_zero`
  documents why the `v1` closing bracket before $p_{2N+1}$ forced the tail constraint RHS to `0`
  whenever $p_{2N+1} = 0$.
- **Formalization**: [`UpperBoundLP.lean`](Papers/arxiv_2103_05611/UpperBoundLP.lean) formalizes
  the upper-bound LP (`lpUpperVal`, `lpUpperLeftVal`) and proves
  `maximinRatio_alphaRegularDistSet_Icc_le_lpUpperVal` and
  `maximinRatio_alphaRegularDistSet_Icc_le_lpUpperLeftVal`.

## Source & Attribution

- **Title**: *Optimal Pricing with a Single Point*
- **Author(s)**: Amine Allouah, Achraf Bahamou, Omar Besbes
- **Copyright**: Copyright © 2021 Amine Allouah, Achraf Bahamou, Omar Besbes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.05611 (`arXiv:2103.05611v2`); arXiv cs.GT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, constructions, lemmas,
propositions, and theorems (all 24 labeled statements plus the Appendix F.3 upper-bound linear
program) in `Main_MS_paper_R1.tex` (`arXiv:2103.05611v2`). Every result is proved inside
`namespace Papers.arxiv_2103_05611` strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Where literal formulas or hypotheses in `arXiv:2103.05611v2` contain minor local discrepancies
(such as omitted boundary/scaling conditions in Proposition 5.1 and Theorems 5.1 (i) / 6.1 (i), or
the monotonicity sign typo in Section 2), the main modules prove the repaired mathematical
statements and `Papers/arxiv_2103_05611/Errata.lean` gives self-contained counterexamples on the
canonical pricing carriers refuting both `v2` literal typos and historical `v1` formulas (see
[Formalization Notes](#formalization-notes)). While the pointwise asymptotic small-$q$ bound
(Proposition 5.2) holds as literally quantified ($\forall q \in (0, 0.4), \forall \alpha \in
[0, 1], \exists c_1, c_2 > 0, \dots$),
`Papers.arxiv_2103_05611.alphaRegular_small_q_bounds_uniform` establishes uniform
$\Theta_\alpha(1 / \log(q^{-1}))$ scaling for every fixed $\alpha \in [0, 1)$, and
`Papers.arxiv_2103_05611.not_exists_mhr_small_q_upper_inv_log` establishes that no uniform
$O(1 / \log(q^{-1}))$ upper bound holds for MHR distributions ($\alpha = 1$).

Numerical data plots (Figures 1–7), table summaries (Table 1), empirical binomial
confidence-interval heuristics in the Sensitivity Analysis of Section 6, and fixed LP
implementation numbers ($N = 2500$, $\eta = 10^{-5}$, $b = 250$ in Appendix F) are
empirical/numerical illustrations rather than formal theorem statements; the analytical LP lower
and upper bounds are formalized for arbitrary grids and parameters. In
[`RegularRevenue.lean`](Papers/arxiv_2103_05611/RegularRevenue.lean), `reserve_price_gamma_lambda`
(Lemma A.2) is stated over the finite-maximum domain $\alpha \in (0, 1]$, $\beta > 0$, and $v_0 >
w - 1/((1-\alpha)\beta)$ (for $\alpha < 1$), excluding the $+\infty$-maximum boundary cases
$\alpha = 0$ and $\beta = 0$ as well as the denominator pole $v_0 = w - 1/((1-\alpha)\beta)$ (while
`ParetoKernel.monotoneOn_mul_gammaAlpha_sub` also covers $\alpha = 0$ on bounded intervals
$[v_0, r]$). In [`TwoPiecePareto.lean`](Papers/arxiv_2103_05611/TwoPiecePareto.lean), Eq. (3.2) and
Lemma C.1 (`twoPieceTruncMeasure_mem_alphaRegularDistSet_iff`,
`twoPieceTruncMeasure_mem_alphaRegularDistSet_symm_iff`) are formalized for arbitrary upper
truncation $t \ge \max(w_1, w_2)$ (with the non-degeneracy guard $w_1 = w_2 \implies q_1 = q_2
\land t = w_1$ where $s' - s = 0$), alongside the $t = \max(w_1, w_2)$ specialization
`twoPieceMeasure`.

## Canonical Upstream Carriers Used

- `PaperLib.Probability.Cdf.Basic` (`ProbabilityTheory.IsCdf`)
- `PaperLib.Statistics.Survival.Defs` (`ProbabilityTheory.survivalFun`)
- `TauCeti.Probability.Distributions.Exponential.Basic` (`expMeasure`, used for canonical MHR/regular distribution witnesses)
- `PaperLib.Analysis.SpecialFunctions.LambertW` (`Real.lambertW`, used in closed-form MHR deterministic pricing and $\hat{q}$ characterization)

## Module & Theorem Map

All 16 modules reside in [`Papers/arxiv_2103_05611/`](Papers/arxiv_2103_05611/).

| Module | Paper Section / Appendix | Key Formalized Items |
|:--- |:--- |:--- |
| [`ParetoKernel.lean`](Papers/arxiv_2103_05611/ParetoKernel.lean) | §3 (Eq. (3.1)) | Generalized Pareto kernel `gammaAlpha` ($\Gamma_\alpha$), inverse `gammaAlphaInv` ($\Gamma_\alpha^{-1}$), interpolant `condSurvivalH` ($\overline{H}_\alpha$), derivatives, monotonicity |
| [`Model.lean`](Papers/arxiv_2103_05611/Model.lean) | §2 (Problem formulation) | `survival`, `mechSet` ($\mathcal{P}$), `detMechSet` ($\mathcal{P}_d$), `expectedRevenue`, `oracleOpt` ($\mathrm{opt}(F)$), `competitiveRatio`, `worstCaseRatio`, `maximinRatio`, `generalDistSet` ($\mathcal{G}(w, I)$), `IsAlphaStronglyRegular`, `alphaRegularDistSet` ($\mathcal{F}_\alpha(w, I)$), Yao minimax upper bounds |
| [`SingleCrossing.lean`](Papers/arxiv_2103_05611/SingleCrossing.lean) | §3, App. A (Lemma 3.1, Lemma A.1) | `condSurvivalH_alphaVirtualValue` (Lemma A.1), `singleCrossing_alphaRegular_le`, `singleCrossing_alphaRegular_ge` (Lemma 3.1) |
| [`RegularRevenue.lean`](Papers/arxiv_2103_05611/RegularRevenue.lean) | App. A (Lemma A.2) | `reserve_price_gamma_lambda` (Lemma A.2 under finite-maximum guard $\alpha > 0, \beta > 0, v_0 > w - 1/((1-\alpha)\beta)$), `mul_condSurvivalH_le_max`, unimodality of $v \mapsto v\overline{F}(v)$, quantity-space revenue secant concavity |
| [`TwoPiecePareto.lean`](Papers/arxiv_2103_05611/TwoPiecePareto.lean) | App. C (Lemma C.1) | Two-piece Pareto laws `twoPieceTruncCdf` / `twoPieceTruncMeasure` ($G_{\alpha, t}$ for arbitrary $t \ge \max(w_1, w_2)$) and $t = \max(w_1, w_2)$ specialization `twoPieceCdf` / `twoPieceMeasure`, `twoPieceTruncMeasure_mem_alphaRegularDistSet_iff` / `twoPieceMeasure_mem_alphaRegularDistSet_iff` (Lemma C.1) |
| [`EdgeCases.lean`](Papers/arxiv_2103_05611/EdgeCases.lean) | §2, App. B (Proposition 2.1, Lemma B.1) | `worstCaseRatio_alphaRegular_zero_or_one` ($q \in \{0, 1\}$, Lemma B.1), `worstCaseRatio_generalDistSet_eq_zero` ($\mathcal{G}(w, I)$, Proposition 2.1) |
| [`NatureReduction.lean`](Papers/arxiv_2103_05611/NatureReduction.lean) | §3, App. C (Theorem 3.1, Lemmas C.2–C.5) | `rLower`, `rUpper`, `worstCaseDistF`, `reducedDistSet`, `worstCaseDistF_mem_alphaRegularDistSet`, `isOptimalReserve_worstCaseDistF` (Lemma C.2), `mem_feasibleReservePairSet_iff_twoPiece` (Lemma C.3), `mem_feasibleReservePairSet_iff` (Lemma C.4), `competitiveRatio_twoPieceMeasure_antitoneOn_q` (Lemma C.5), `maximinRatio_alphaRegularDistSet_eq_reduced` (Theorem 3.1) |
| [`DeterministicRegular.lean`](Papers/arxiv_2103_05611/DeterministicRegular.lean) | §4, App. D (Proposition D.1; Lemma D.2 and Theorem 4.1 for $\alpha = 0$) | `muAlpha`, `detRatioPb`, `maximinRatio_detMechSet_eq_sSup_detRatioPb` (Proposition D.1), `ratio_regular_properties`, `maximinRatio_detMechSet_regular`, `worstCaseRatio_optDetPriceRegular` (Theorem 4.1) |
| [`Deterministic.lean`](Papers/arxiv_2103_05611/Deterministic.lean) | §4, App. D (Proposition D.1; Lemma D.2 and Theorem 4.1 for $\alpha = 1$) | `muOneQ`, `muQ`, `betaQ`, `rhoQ`, `qHat` ($\hat{q} \in (0.52, 0.53)$, Lemma D.2), `detRatioPb_one_eq`, `maximinRatio_detMechSet_mhr`, `worstCaseRatio_optDetPriceMhr` (Theorem 4.1) |
| [`DeterministicAlpha.lean`](Papers/arxiv_2103_05611/DeterministicAlpha.lean) | §4, App. D (Lemma D.1 for general $\alpha \in [0, 1]$) | `vTilde` ($\tilde{v}_\alpha$), `qLower` ($\underline{q}_\alpha$), `alphaRatio1`, `alphaRatio2`, `alphaRatio3`, `ratio_alpha_item1`, `ratio_alpha_item2`, `ratio_alpha_item3`, `ratio_alpha_properties` (Lemma D.1) |
| [`MechanismReduction.lean`](Papers/arxiv_2103_05611/MechanismReduction.lean) | §5.1, §6, App. E–F (Lemmas E.1–E.2, Proposition 5.1, Propositions F.1–F.2) | `discreteMech`, `truncateMech`, `shiftMassMech`, `competitiveRatio_truncateMech_ge` (Lemma E.1), `competitiveRatio_shiftMassMech_ge` (Lemma E.2), `exists_discreteMech_worstCaseRatio_ge` (Proposition 5.1), `maximinRatio_alphaRegularDistSet_Icc_eq_reduced` (Proposition F.1), `exists_discreteMech_worstCaseRatio_Icc_ge` (Proposition F.2) |
| [`UpperBoundLP.lean`](Papers/arxiv_2103_05611/UpperBoundLP.lean) | App. F.3 (Upper-bound LP) | `rUpperRevBound`, `lpUpperVal`, `lpUpperLeftVal`, `maximinRatio_alphaRegularDistSet_Icc_le_lpUpperVal`, `maximinRatio_alphaRegularDistSet_Icc_le_lpUpperLeftVal` |
| [`RandomizedLP.lean`](Papers/arxiv_2103_05611/RandomizedLP.lean) | §5.1, §6, App. E–F (Theorem 5.1 (i), Theorem 6.1 (i)) | `lpLowerVal`, `lpLowerValTail`, `lpLowerVal_sub_trunc_le_maximinRatio_singleton` & `_Icc`, `exists_discreteMech_lpLowerValTail_le_worstCaseRatio_singleton` & `_Icc`, `lpLowerValTail_le_maximinRatio_singleton` & `_Icc` |
| [`RandomizedLPConvergence.lean`](Papers/arxiv_2103_05611/RandomizedLPConvergence.lean) | §5.1, §6, App. E–F (Theorem 5.1 (ii), Theorem 6.1 (ii)) | `exists_grid_maximinRatio_singleton_le_lpLowerValTail_add_div_sqrt` & `_Icc_le_lpLowerValTail_add_div_sqrt`, `exists_grid_maximinRatio_singleton_le_lpLowerVal_sub_trunc_add_div_sqrt` & `_Icc_le_lpLowerVal_sub_trunc_add_div_sqrt` |
| [`Asymptotics.lean`](Papers/arxiv_2103_05611/Asymptotics.lean) | §5.2, App. E (Propositions 5.2–5.3) | `maximinRatio_small_q_bounds`, `alphaRegular_small_q_bounds_uniform`, `maximinRatio_alphaRegular_upper_small_q`, `regular_small_q_bounds_uniform`, `maximinRatio_mhr_lower_small_q`, `not_exists_mhr_small_q_upper_inv_log` (Proposition 5.2); `maximinRatio_regular_lower_large_q`, `maximinRatio_mhr_upper_large_q`, `maximinRatio_large_q_bounds_uniform`, `maximinRatio_large_q_bounds` (Proposition 5.3) |
| [`Errata.lean`](Papers/arxiv_2103_05611/Errata.lean) | §2–§6, App. C–F | Standard-Lean-axiom counterexamples refuting the literal source discrepancies documented in [Formalization Notes](#formalization-notes) |
