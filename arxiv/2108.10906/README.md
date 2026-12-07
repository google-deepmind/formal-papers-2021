# Central Limit Theorems for Associated Possibly Moving Partial Sums and Application to the Non-Stationary Invariance Principle

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2108.10906v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom or external axioms.

## Formalization Notes

The notes below record two statement discrepancies identified during the Lean 4 formalization of
Akim Adekpedjou, Aladji Babacar Niang, Chérif Mamadou Moctar Traoré, and Gane samb Lo,
*"Central limit theorems for associated possibly moving partial sums and application to the
non-stationary invariance principle"* (`arXiv:2108.10906v1`, compiled from
`main.tex`), together with probability-space counterexamples
satisfying all standing and local assumptions of the paper and the corresponding repaired Lean
theorems.

---

### 1. Sufficiency vs. Equivalence in Theorem 6(2) (Section 3.3, ``)

- **Source location**: `arXiv:2108.10906v1`, Section 3.3, Theorem 6, Part (2)
  (`main.tex`, lines 680–703, equation `(3.11)` / ``), in comparison with
  Section 3.3 (`main.tex`, line 664) and Section 4(A3)–(B) (`main.tex`, lines 969–987, equation
  `(4.10)` / ``).
- **Note**: Under centeredness, square-integrability, positive association, block
  decomposition `(L)`, `(H0)`, `(Ha)`, `(Hab)`, `(Hb)`, and uniform variance negligibility
  $$
  \frac{\ell(n)^2}{\varepsilon^2 s_n^{\prime 2}}
    \max_{p(n)+1 \le j \le p(n)+n} \mathbb{E}[X_j^2] \longrightarrow 0,
  $$
  Theorem 6(2) writes that $S'_n / s'_n \rightsquigarrow \mathcal{N}(0, 1)$ holds *"if and only if"*
  $$
  L'_n\!\left(\frac{\varepsilon}{2\ell(n)}\right) \longrightarrow 0 \quad (n \to +\infty),
  \qquad
  L'_n(\varepsilon)
    = \frac{\ell(n)^2}{s_n^{\prime 2}}
        \sum_{p(n)+1 \le j \le p(n)+n} \int_{(|X_j| > \varepsilon s'_n)} X_j^2 \,\mathrm{d}\mathbb{P}.
  $$
  In Section 3.3 (line 664), Theorem 6 is introduced as providing *sufficient* conditions on the
  unregrouped variables $(X_j)$ for the regrouped central limit theorem, and the justification in
  Section 4 (`main.tex`, lines 976–987) establishes only the one-sided upper bound
  $L''_n(\varepsilon) \le (s'_n / \tau'_n)^2 L'_n(\varepsilon / (2\ell(n)))$, which yields
  sufficiency (`⇐`). Because $L'_n$ carries an extra factor of $\ell(n)^2$ from bounding block sums
  by $\ell(n)$ times the block maximum, the reverse implication (`⇒`) does not hold in general when
  $\ell(n) \to +\infty$.
- **Counterexample in Lean**: `Papers.arxiv_2108_10906.exists_counterexample_simpleAssocLindeberg_converse`
  (in `Papers/arxiv_2108_10906/Counterexamples.lean`) constructs an i.i.d. centered, symmetric,
  square-integrable sequence (`heavyTailSeq`) on an infinite product probability space
  (`heavyTailSampleMeasure`) with discrete marginal tail $\mathbb{E}[X_1^2 \mathbf{1}_{|X_1| > M}]
  \ge \frac{9/4}{M + 3}$, shift $p(n) = 0$, and integer quartic-root block length
  $\ell(n) = \max(1, \lfloor n^{1/4} \rfloor)$. Being mutually independent, centered, and in $L^2$,
  the sequence is positively associated and satisfies `(L)`, `(H0)`, `(Ha)`, `(Hab)`, `(Hb)`,
  uniform variance negligibility $B'_n(\varepsilon) \to 0$ (since $\ell(n)^2 / n \lesssim n^{-1/2}
  \to 0$), and $S'_n / s'_n \rightsquigarrow \mathcal{N}(0, 1)$ by the classical i.i.d. central
  limit theorem, whereas $L'_n(1 / (2\ell(n))) \to +\infty$
  (`tendsto_simpleAssocLindebergRatio_heavyTailSeq_atTop`).
- **Amended statements in Lean**:
  `Papers.arxiv_2108_10906.tendstoInDistribution_movingSum_of_simpleAssocLindebergRatio`
  (in `Papers/arxiv_2108_10906/AssociatedUnregroupedCLT.lean`) proves the sufficiency of
  $\forall \varepsilon > 0,\; L'_n(\varepsilon / (2\ell(n))) \to 0$ for
  $S'_n / s'_n \rightsquigarrow \mathcal{N}(0, 1)$, and
  `Papers.arxiv_2108_10906.tendstoInDistribution_movingSum_iff_isRegroupedLindeberg` records the
  two-sided equivalence under $B'_n(\varepsilon) \to 0$ in terms of the regrouped Lindeberg
  condition `IsRegroupedLindeberg`.

---

### 2. Left-Endpoint Inclusion `0 ≤ s₁` and Origin Normalization `a(0) = 0` in `(H1-NSA)` and Theorem 7 (Section 3.4, ``)

- **Source location**: `arXiv:2108.10906v1`, Section 3.4, Hypothesis `(H1-NSA)` and
  Theorem 7 (`main.tex`, lines 721–736), in comparison with Section 1 (`main.tex`, line 209) and
  the proof of Theorem 7 (`main.tex`, lines 739–816).
- **Note**: In Section 3.4 (line 721), `(H1-NSA)` is written for strict positivity
  $0 < s_1 < s_2 \le t_1 < t_2 \le 1$:
  $$
  \frac{1}{s_n^2}\,\mathrm{Var}\!\left(
    \sum_{h = \lfloor n s_1 \rfloor + 1}^{\lfloor n s_2 \rfloor} X_h
    + \sum_{h = \lfloor n t_1 \rfloor + 1}^{\lfloor n t_2 \rfloor} X_h
  \right) \longrightarrow \{a(s_2) - a(s_1)\} + \{a(t_2) - a(t_1)\},
  $$
  without specifying $a(0) = 0$ or allowing $s_1 = 0$ (whereas Section 1, line 209 writes
  $0 = s_1 < s_2 < t_1 < t_2 \le 1$, and the proof of Theorem 7 on lines 739–816 sets $t_0 = 0$,
  uses $\Delta a(t_1) = a(t_1) - a(0) = a(t_1)$ to identify $\mathbb{E}[V_j^2] = a(t_j)$, and
  evaluates $R_n(1, 1)$ at $s_1 = t_0 = 0$). When $0 < s_1$ is strict, differences
  $a(s_2) - a(s_1)$ on $(0, 1]$ are invariant under adding any positive jump to $a$ on $(0, 1]$,
  even if $a$ is measurable, nondecreasing on $[0, 1]$, and satisfies $a(0) = 0$.
- **Counterexample in Lean**:
  `Papers.arxiv_2108_10906.exists_counterexample_literalTwoIntervalVarProfile_invariance`
  (in `Papers/arxiv_2108_10906/Counterexamples.lean`) takes i.i.d. Rademacher variables
  (`rademacherSeq`) on the countable Rademacher product space (`rademacherSampleMeasure`) together
  with the measurable, nondecreasing profile
  $$
  a(t) = \begin{cases} 0, & t \le 0, \\ t + 1, & t > 0, \end{cases}
  $$
  which satisfies $a(0) = 0$ and the literal `0 < s₁` condition `HasLiteralTwoIntervalVarProfile`
  along with all moving-window and interval-window block and Lindeberg hypotheses, whereas
  $Y_n(1) \rightsquigarrow \mathcal{N}(0, 1)$ does not converge in distribution to
  $W(a(1)) = W(2) \sim \mathcal{N}(0, 2)$ (`not_tendstoFDDTimeChangedWiener_rademacherSeq`).
- **Amended statement in Lean**: `Papers.arxiv_2108_10906.HasTwoIntervalVarProfile` (in
  `Papers/arxiv_2108_10906/Defs.lean`) includes $a(0) = 0$ and $0 \le s_1 < s_2 \le t_1 < t_2 \le 1$
  (from which choosing the midpoint $s_2 = t_1 = (s + t)/2$ automatically recovers single-interval
  variance convergence for all $0 \le s \le t \le 1$, including $a(1) = 1$), and
  `Papers.arxiv_2108_10906.tendstoFDDTimeChangedWiener_of_assoc_lindeberg` (in
  `Papers/arxiv_2108_10906/AssociatedInvariance.lean`) establishes Theorem 7 under
  `HasTwoIntervalVarProfile`.

## Source & Attribution

- **Title**: *Central limit theorems for associated possibly moving partial sums and application to the non-stationary invariance principle*
- **Author(s)**: Akim Adekpedjou, Aladji Babacar Niang, Chérif Mamadou Moctar Traoré, Gane samb Lo
- **Copyright**: Copyright © 2021 Akim Adekpedjou, Aladji Babacar Niang, Chérif Mamadou Moctar Traoré, Gane samb Lo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.10906 (`arXiv:2108.10906v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every formalizable definition, lemma, proposition, theorem, and remark in the compiled LaTeX source of `arXiv:2108.10906v1` (Sections 1–4 and the Section 6 Appendix) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Moving partial sums of independent random variables (Section 2 & Section 6 Appendix)**:
  moving-window Lyapunov central limit theorems (for single sequences and row-indexed arrays), the two-sided moving Feller–Lévy–Lindeberg equivalence between uniform coordinate variance negligibility plus Gaussian weak convergence and the moving Lindeberg condition, full-to-moving Lindeberg and Lyapunov dominance transfers (Remark `(R1)`), the diagonalization threshold lemma (`\eqref{seqTravail}`), and finite-dimensional distributional convergence of the normalized step partial-sum process $Y_n(t) = (S_{\lfloor n t \rfloor} / s_n)\mathbf{1}_{n t \ge 1}$ on $[0, 1]$ to a time-changed Wiener process $\{W(a(t)),\, 0 \le t \le 1\}$ under `(H1)`.
- **Moving partial sums of positively associated random variables (Sections 3.1–3.3)**:
  the Newman–Wright multivariate characteristic-function inequality (with exact constant $1/2$ over off-diagonal pairs), asymptotic equivalence between the characteristic function of a normalized moving sum and the product of scaled block characteristic functions under Euclidean block decompositions `(L)`, `(H0)`, `(Ha)`, `(Hab)`, and `(Hb)`, and regrouped moving Lyapunov and two-sided Feller–Lévy–Lindeberg central limit theorems.
- **Comparisons between regrouped-data and full-data conditions (Section 4 & Section 3.3 Theorem 6)**:
  the Bounded Variance Hypothesis (`BVH`), Chebyshev's uniform asymptotic negligibility bound, variance-negligibility comparison `(A1)`, convex $r$-power Lyapunov comparison `(A2)`, block-supremum Lindeberg comparison `(A3)`, and the resulting unregrouped Lyapunov and Lindeberg-type central limit theorems.
- **Non-stationary invariance principle for positively associated sequences (Section 3.4)**:
  two-interval variance profile properties, asymptotic orthogonality of disjoint normalized increments, and finite-dimensional distributional convergence of $\{Y_n(t),\, 0 \le t \le 1\}$ to $\{W(a(t)),\, 0 \le t \le 1\}$ for any real Brownian motion (`ProbabilityTheory.IsBrownianReal`).
- **Statement discrepancies (`## Formalization Notes`) and concrete non-stationary models**:
  two statement discrepancies in `arXiv:2108.10906v1` — the one-way sufficiency vs. `"if and only if"` phrasing in Theorem 6(2) and the inclusion of $s_1 = 0$ with $a(0) = 0$ in `(H1-NSA)` for Theorem 7 — are documented in `## Formalization Notes` with probability-space counterexamples in `Counterexamples.lean` and amended theorems in `AssociatedUnregroupedCLT.lean` and `AssociatedInvariance.lean`. Concrete non-stationary models with cubic variance profile $a(t) = t^3$ are constructed for both independent data ($X_k(\omega) = k \omega_k$) and genuinely dependent positively associated data ($X_k(\omega) = k(\omega_k + \omega_{k+1})$, $\mathrm{Cov}(X_1, X_2) = 2$).

## Section-to-Module Mapping

| Source section (`arXiv:2108.10906v1`) | Lean module | Principal declarations (`namespace Papers.arxiv_2108_10906`) |
|:--- |:--- |:--- |
| Section 1 (``): moving partial sums, variances, sequence predicates | `Papers/arxiv_2108_10906/Defs.lean` | `IsCenteredSeq`, `IsL2Seq`, `IsIndepSeq`, `IsAssociatedSeq`, `shiftedSum`, `partialSum`, `movingSum`, `shiftedVar`, `partialVar`, `movingVar`, `partialSumProcess`, `TendstoFDDTimeChangedWiener` |
| Section 2.1 (``, ``, ``) & Section 6 (``) | `Papers/arxiv_2108_10906/IndependentCLT.lean` | `tendstoInDistribution_movingSum_of_lyapunov`, `tendstoInDistribution_movingArraySum_of_lyapunov`, `tendsto_movingMaxVarRatio_and_movingSum_iff`, `tendsto_movingLindebergRatio_of_isFullLindeberg`, `tendsto_movingLyapunovRatio_of_full`, `exists_tendsto_zero_and_zpow_neg_two_mul_tendsto_zero` |
| Section 2.2 (``): independent finite-dimensional invariance principle | `Papers/arxiv_2108_10906/IndependentCLT.lean` | `hasVarianceProfile_id_of_const_termSecondMoment`, `tendstoFDDTimeChangedWiener_of_indep_lindeberg`, `nonstationary_indep_moving_and_invariance_witness` |
| Sections 3.1–3.3 (``, ``, ``, ``) | `Papers/arxiv_2108_10906/AssociatedCLT.lean` | `norm_charFun_sub_prod_le_half_sum_cov`, `tendsto_norm_charFun_movingSum_sub_prod_scaledBlock`, `tendstoInDistribution_movingSum_of_assoc_lyapunov`, `tendstoInDistribution_movingSum_and_maxRegroupedStdRatio_iff` |
| Section 3.3 (``) & Section 4 (``) | `Papers/arxiv_2108_10906/AssociatedUnregroupedCLT.lean` | `sum_variance_regroupedBlock_div_regroupedTotalStdDev_le_one`, `exists_pos_sum_variance_regroupedBlock_div_movingStdDev_le`, `regroupedUANProb_le_regroupedVarBound`, `regroupedVarBound_le_mul_simpleVarBound`, `regroupedLyapunovRatio_le_mul_simpleAssocLyapunovRatio`, `eventually_regroupedLindebergRatio_le_mul_simpleAssocLindebergRatio`, `tendstoInDistribution_movingSum_of_simpleAssocLyapunovRatio`, `tendstoInDistribution_movingSum_of_simpleAssocLindebergRatio`, `tendstoInDistribution_movingSum_iff_isRegroupedLindeberg` |
| Section 3.4 (``): associated non-stationary invariance principle | `Papers/arxiv_2108_10906/AssociatedInvariance.lean` | `HasTwoIntervalVarProfile.tendsto_covariance_increments_zero`, `tendstoFDDTimeChangedWiener_of_assoc_lindeberg`, `tendstoFDDTimeChangedWiener_of_assoc_lyapunov`, `tendstoFDDTimeChangedWiener_of_assoc_uniformSchedule`, `tendstoFDDTimeChangedWiener_dependentNonStatSeq` |
| Counterexamples for `## Formalization Notes` | `Papers/arxiv_2108_10906/Counterexamples.lean` | `exists_counterexample_simpleAssocLindeberg_converse`, `exists_counterexample_literalTwoIntervalVarProfile_invariance` |
| Dependent non-stationary positively associated model | `Papers/arxiv_2108_10906/Witnesses.lean` | `dependentNonStatSeq`, `dependent_nonstationary_associated_joint_witness`, `indep_and_dependent_cubic_profile_witnesses` |
| Top-level umbrella | `Papers/arxiv_2108_10906.lean` | Re-exports all modules above |
