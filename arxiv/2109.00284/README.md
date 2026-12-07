# Linearization of Complex Hyperbolic Dulac Germs (`arXiv:2109.00284`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of D. Peran, M. Resman, J. P. Rolin, and T. Servi, *Linearization of complex hyperbolic Dulac germs*, `arXiv:2109.00284v1` (2021), published in Journal of Mathematical Analysis and Applications (2022), DOI `10.1016/j.jmaa.2021.125833`.

## Source & Attribution

- **Title**: *Linearization of complex hyperbolic Dulac germs*
- **Author(s)**: D. Peran, M. Resman, J.P. Rolin, T. Servi
- **Copyright**: Copyright © 2021–2022 D. Peran, M. Resman, J.P. Rolin, T. Servi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.00284 (`arXiv:2109.00284v1`, 2021); DOI: https://doi.org/10.1016/j.jmaa.2021.125833; Journal of Mathematical Analysis and Applications (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2109_00284` and are proved with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conjecture axioms.

Every formalizable definition, example, lemma, proposition, and theorem in `main.tex` (Sections 2–4) is formalized:

- **Formal linearization (Lemma 4.2)**: Rather than assuming results from the unrefereed March 2021 preprint `[PRRS21]`, the formal parabolic Dulac linearization $\widehat{\varphi}$ of any hyperbolic complex Dulac series and preservation of real coefficients are constructed and proved unconditionally inside Lean (`FormalTransseries.lean`, `FormalDulac.lean`).
- **Theorem A Example (2)**: In addition to analyticity, invariance of standard quadratic germs, failure of (3.18), $o(M_{\varepsilon,3})$ closeness to $f_0$, and Footnote 3's $z$-chart asymptotic expansions, non-linearizability of $f$ and $f_0$ by any tangent-to-identity analytic map on $(\mathcal{R}_C)_R$ or any parabolic complex Dulac series is proved unconditionally via Cauchy derivative estimates (`TheoremAExamples.lean`).
- **Source precision repairs**: Four literal precision gaps in `main.tex` (sign of $\Im(\beta)$ in opposite lower/upper maps, left-boundary exit in Theorem A (ii), $\beta \ge 0$ in real Dulac series, and left-boundary exit in Theorem B's real-Dulac invariance) are documented in [Formalization Notes](#formalization-notes) with explicit counterexample theorems and sharp repaired theorems.
- **Domain interior for analyticity**: Because general admissible domains $D$ and invariant subdomains $D_R^f = (D^f) \cap \{\Re(\zeta) \ge R\}$ include the left boundary $\Re(\zeta) = R$ and need not be open, `theorem_A_i`, `theorem_A`, and `lemma_4_4_homological_equation` state `AnalyticOnNhd ℂ` on `interior (domainTail ...)` (and `theorem_A_i` additionally proves analyticity on every open $f$-invariant subset $U \subseteq D_R^f$), whereas `theorem_B` states analyticity on the full open standard quadratic domain `stdQuadDomain C'`.

## Module Map

| Module | Source Coverage | Key Public Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §§2.1–2.2, §3.1 (Eq. (2.1), Def. 2.1, Eq. (2.2), Eq. (3.1), Def. 3.1) | `RiemannLogSurface`, `logChart`, `expNegChart`, `stdQuadDomain`, `stdQuadGerm`, `ComplexDulacSeries`, `HasDulacExpansionOn`, `IsComplexDulacGerm`, `IsRealDulacGerm`, `IsRealAxisDulacGerm`, `IsAdmissibleDomain`, `maximalInvariantSub` |
| `StandardQuadraticDomains.lean` | §2.1 (Remark 2.2, Remark 2.3 / Eq. (2.4), quasianalyticity, $\mathcal{E}_{C,M}$, Abel–Schröder) | `exists_stdQuadDomain_subset_stdQuadGerm`, `eq_zero_on_stdQuadDomain_of_isLittleO_exp`, `dulacSeries_unique_on_stdQuadDomain`, `isReal_of_hasDulacExpansionOn_realAxis`, `schroeder_of_abel_logChart`, `isSpiralingNeighborhood_stdQuadDomain`, `exists_stdQuadDomain_subset_expGrowthDomain` |
| `AdmissibleDomains.lean` | §§3.1, 3.3 (Remark 3.2, Proposition 3.4) | `summable_decayBound_add_mul`, `isLowerMap_neg_of_isUpperMap_im_nonneg`, `isLowerMap_conj_neg_of_isUpperMap`, `not_isLowerMap_neg_of_isUpperMap_im_neg`, `isTypeDomain_sUnion`, `prop_3_4_invariance` |
| `AdmissibleExamples.lean` | §3.2 (Examples (1)–(4), Taylor criteria) | `upperMap_of_taylor_im_nonneg`, `upperMap_of_asymptotic_rpow_gt_one`, `upperMap_of_asymptotic_linear`, `upperMap_of_asymptotic_rpow_lt_one`, `isTypeDomain_stdQuadGerm`, `isAdmissibleDomain_stdQuadDomain`, `exists_upperMap_lowerMap_log_rpow` |
| `TheoremA.lean` | §3.3 (Theorem A (i)–(iv), Theorem A (ii) counterexamples & repair) | `koenigsLimit`, `theorem_A_i`, `theorem_A_iii`, `theorem_A_iv`, `theorem_A_ii_counterexample_rightHalfPlane`, `theorem_A_ii_counterexample_exp`, `not_theorem_A_ii_literal`, `theorem_A_real_invariance_repair`, `theorem_A`, `theorem_A_nonvacuity_witness` |
| `TheoremAExamples.lean` | §2.1 Note 3, §3.3 Examples (1)–(2) & Footnote 3 | `erratum_3_real_dulac_counterexample`, `not_isReal_of_isRealDulacGerm`, `isReal_of_isRealDulacGerm_of_isHyperbolicPos`, `theoremAExample1Fn`, `theoremA_example_1`, `theoremAExample2Fn`, `theoremAExample2NormalForm`, `theoremA_example_2`, `theoremA_example_2_no_linearization`, `theoremA_example_2_no_parabolic_dulac_linearization` |
| `FormalTransseries.lean` | §4.1 ($\mathcal{L}_1(\mathbb{C})$, exponential transseries composition) | `LogTransseries`, `l1OfParabolicExp`, `parabolicExpOfL1`, `ComplexDulacSeries.toLogTransseries`, `blockPoly`, `compExp` |
| `FormalDulac.lean` | §4.1 (Lemma 4.2) | `solvePolyShift`, `formalDulacLinearization`, `compExp_formalDulacLinearization`, `eq_formalDulacLinearization_of_compExp`, `formalDulacLinearization_isReal`, `lemma_4_2_formal_linearization` |
| `LogChartAlgebra.lean` | §2.1, §4.2 (finite $z$-support subalgebra & $\mathcal{R}_C$ estimates) | `finZSubalg`, `evalAlgHom`, `HasZSupportIn`, `evalFinite_isLittleO_exp`, `exists_gap_of_hasZSupport_closure` |
| `LogChartDulacExpansion.lean` | §2.1 (Remark 2.3 / Eq. (2.4)) | `RiemannLogSurface.toComplex`, `ComplexDulacSeries.evalLogChartTrunc`, `hasLogDulacExpansion_of_hasDulacExpansionOn`, `hasLogDulacExpansionOn_zChart` |
| `FormalHomologicalRemainder.lean` | §4.2 (formal remainder order estimate) | `ComplexDulacSeries.truncSeries`, `compExp_truncSeries_sub_support_gt` |
| `PartialLinearizationApprox.lean` | §4.2 (Lemma 4.3) | `lemma_4_3_partial_linearization_trunc`, `formalDulacLinearization_evalTrunc_eq_Icc`, `lemma_4_3_partial_linearizations`, `lemma_4_3_partial_linearizations_Icc` |
| `TheoremB.lean` | §2.2, §§4.2–4.3 (Lemma 4.4, Theorem B, Eq. (2.8)) | `stdQuadGerm_invariant_of_hasDulacExpansionOn`, `homologicalSeries`, `lemma_4_4_homological_equation`, `theorem_B`, `theorem_B_parabolic_of_nontrivial`, `theorem_B_zChart`, `theorem_B_real_counterexample`, `not_theorem_B_real_literal`, `theorem_B_nonvacuity_witness` |

## Formalization Notes

The following four literal precision discrepancies were identified in `main.tex` (`arXiv:2109.00284v1`, D. Peran, M. Resman, J. P. Rolin, and T. Servi, *Linearization of complex hyperbolic Dulac germs*) during formalization under standard Lean axioms. For each item, a concrete counterexample theorem and a sharp repaired theorem are proved in `Papers/arxiv_2109_00284/`.

### 1. Opposite of an Upper Map When $\Im(\beta) < 0$ (`main.tex:531`, Section 3.1)

- **Source statement**: `main.tex:531` remarks that *"the opposite of an upper map of type $(\beta,\varepsilon,k)$ is a lower map of type $(\beta,\varepsilon,k)$."*
- **Issue**: In Definition `(i)`–`(iii)` (`main.tex:486-524`), the step-size conditions for $\Im(\beta) > 0$ and $\Im(\beta) < 0$ are asymmetric: when $\Im(\beta) < 0$, an increasing map $h_u$ automatically qualifies as an upper map (`main.tex:519`), whereas $-h_u$ is decreasing and must satisfy the drift inequality $(-h_u)(x + \rho_{\beta,\varepsilon,k}^-(x)) - (-h_u)(x) \le \Im(\beta) - M_{\varepsilon,k}(x)$ (`main.tex:517`), i.e., $h_u(x + \rho_{\beta,\varepsilon,k}^-(x)) - h_u(x) \ge -\Im(\beta) + M_{\varepsilon,k}(x)$, which fails for slow-growing increasing functions such as $h_u(x) = 0$ or $h_u(x) = x$ (for sufficiently negative $\Im(\beta)$).
- **Counterexample**: `Papers.arxiv_2109_00284.not_isLowerMap_neg_of_isUpperMap_im_neg` (`AdmissibleDomains.lean`), which witnesses $h_u(x) = x$ (with $\beta = 1 - 10\mathrm{i}$).
- **Sharp repair**:
  - `Papers.arxiv_2109_00284.isLowerMap_neg_of_isUpperMap_im_nonneg`: holds for the same $\beta$ whenever $\Im(\beta) \ge 0$.
  - `Papers.arxiv_2109_00284.isLowerMap_conj_neg_of_isUpperMap`: holds for all $\beta \in \mathbb{C}^+$ upon conjugating $\beta \mapsto \overline{\beta}$ (mapping `IsUpperMap β ε k t hu` to `IsLowerMap (starRingEnd ℂ β) ε k t (-hu)`).

### 2. Real-Axis Invariance of $D_R^f \cap \{\Im(\zeta) = 0\}$ in Theorem A (ii) (`main.tex:836-838, 922-928`, Section 3.3)

- **Source statement**: Theorem A (ii) (`main.tex:836-838`) states: *"If $D_R^f \cap \{\zeta \in \mathbb{C}^+ : \Im(\zeta) = 0\}$ is $f$-invariant, so is $\varphi$-invariant."*
- **Issue**: By Theorem A (iii), $\varphi(\zeta) = \zeta + o(1)$. Near the left boundary $\Re(\zeta) = R$ of $D_R^f$, points $x \ge R$ with $x < R + (\beta - (f(x) - x)) + \dots$ can satisfy $\varphi(x) < R$ while remaining real and positive, exiting $D_R^f$ on the left even though $f(D_R^f \cap \{\Im(\zeta) = 0\}) \subseteq D_R^f \cap \{\Im(\zeta) = 0\}$.
- **Counterexamples**:
  - `Papers.arxiv_2109_00284.theorem_A_ii_counterexample_rightHalfPlane` (`TheoremA.lean`): $\beta = 1$, $D = \mathbb{C}^+$, $f(\zeta) = \zeta + 1 - \zeta^{-3}$ leaves $(D_R^f \cap \{\Im(\zeta) = 0\}) = [R, +\infty)$ invariant for every $R \ge 2$, yet $\varphi(R) < R$.
  - `Papers.arxiv_2109_00284.theorem_A_ii_counterexample_exp` (`TheoremA.lean`): Dulac-exponential example $f(\zeta) = \zeta + 1 - \mathrm{e}^{-\zeta}$ on the sector $\{0 < \Re(\zeta),\ |\Im(\zeta)| < \Re(\zeta)\}$.
  - `Papers.arxiv_2109_00284.not_theorem_A_ii_literal` (`TheoremA.lean`): formal negation of the literal implication.
- **Sharp repair**: `Papers.arxiv_2109_00284.theorem_A_real_invariance_repair` (`TheoremA.lean`, also incorporated into `theorem_A`) proves that $\Im(\beta) = 0$ (under the explicit nonemptiness guard `(D_R^f ∩ {ζ : ℂ | ζ.im = 0}).Nonempty`), $\varphi$ maps $D_R^f \cap \{\Im(\zeta) = 0\}$ into $\mathbb{C}^+ \cap \{\Im(\zeta) = 0\}$, and $\varphi$ maps $D_R^f \cap \{\Im(\zeta) = 0\}$ into $D \cap \{\Im(\zeta) = 0\}$ whenever $D$ contains a real ray $[R', +\infty)$ with $R' + 1 \le R$.

### 3. Nonnegativity of $\beta$ in Real Dulac Series (`main.tex:356`, Section 2.1)

- **Source statement**: `main.tex:356` defines a *real Dulac series* as having $\beta \in \mathbb{R}_{\ge 0}$ and $P_i \in \mathbb{R}[\zeta]$, and then states: *"If a complex Dulac germ $f$ additionally satisfies that the image of $\{\zeta \in \mathcal R_C : \Im(\zeta) = 0\}$ is again a subset of $\{\zeta \in \mathcal R_C : \Im(\zeta) = 0\}$, then $f$ admits a real Dulac asymptotic expansion (2.2), and we call $f$ a real Dulac germ."*
- **Issue**: Without restricting $\alpha = 1$ and $0 \le \Re(\beta)$ (for instance, hyperbolic germs on $\mathbb{C}^+$), preserving $\mathcal{R}_C \cap \{\Im(\zeta) = 0\} = (C, +\infty)$ forces $\beta$ and all coefficients of $P_i$ to be real, but does not force $\beta \ge 0$.
- **Counterexamples**:
  - `Papers.arxiv_2109_00284.erratum_3_real_dulac_counterexample` (`TheoremAExamples.lean`): $f(\zeta) = 2\zeta - 10$ on $\mathcal{R}_{100}$ is a complex Dulac germ ($\alpha = 2$, $\beta = -10$) mapping $(100, +\infty)$ into $(190, +\infty) \subset \mathcal{R}_{100} \cap \{\Im(\zeta) = 0\}$, yet $\beta = -10 < 0$, so its expansion is not a real Dulac series.
  - `Papers.arxiv_2109_00284.not_isReal_of_isRealDulacGerm` (`TheoremAExamples.lean`): literal negation of the implication.
- **Sharp repair**: `Papers.arxiv_2109_00284.isReal_coeffs_of_hasDulacExpansionOn_realAxis` (`StandardQuadraticDomains.lean`) proves that $\beta \in \mathbb{R}$ and $P_i \in \mathbb{R}[\zeta]$; `Papers.arxiv_2109_00284.isReal_of_hasDulacExpansionOn_realAxis` proves `s.IsReal` under the additional hypothesis $0 \le \Re(\beta)$; and `Papers.arxiv_2109_00284.isReal_of_isRealDulacGerm_of_isHyperbolicPos` (`TheoremAExamples.lean`) proves `s.IsReal` for all hyperbolic real Dulac germs with $\Re(\beta) > 0$.

### 4. Real-Axis Invariance of $\varphi$ on $\mathcal{R}_{C'}$ in Theorem B (`main.tex:415, 1420`, Sections 2.2 and 4.3)

- **Source statement**: Theorem B (`main.tex:415`) concludes: *"Furthermore, if $f$ is a real Dulac germ, then $\varphi$ is also a real Dulac germ"*, deduced in `main.tex:1420` from Theorem A (ii).
- **Issue**: Inherited from Note 2 above: because every standard quadratic domain $\mathcal{R}_{C'}$ has real-axis slice $(C', +\infty)$ with a finite left endpoint $C'$, a hyperbolic real Dulac germ $f$ preserving $(C, +\infty)$ can have Koenigs linearization $\varphi$ satisfying $\varphi(x) < C'$ for $x$ close to $C'$, so $\varphi$ fails to map $\mathcal{R}_{C'} \cap \{\Im(\zeta) = 0\}$ into $\mathcal{R}_{C'} \cap \{\Im(\zeta) = 0\}$ for any $C' > 0$.
- **Counterexamples**:
  - `Papers.arxiv_2109_00284.theorem_B_real_counterexample` (`TheoremB.lean`): for $f(\zeta) = \zeta + 1 - \mathrm{e}^{-\zeta}$, every $\mathcal{R}_C$ ($C > 0$) makes $f$ a hyperbolic real Dulac germ (`IsRealDulacGerm f C`), yet for every $C' > 0$ the point $x = C' + \frac{1}{2}\mathrm{e}^{-(C'+1)} \in \mathcal{R}_{C'} \cap \{\Im(\zeta) = 0\}$ satisfies $\varphi(x) < C'$, so `¬ IsRealDulacGerm φ C'`.
  - `Papers.arxiv_2109_00284.not_theorem_B_real_literal` (`TheoremB.lean`): formal negation of the literal real-Dulac invariance claim across all $C' \ge C$.
- **Sharp repair**: In `Papers.arxiv_2109_00284.theorem_B` (`TheoremB.lean`), when $f$ is a real-axis preserving (or real) Dulac germ on $\mathcal{R}_C$, the formal linearization $\widehat{\varphi}$ is a real Dulac series (`φhat.IsReal`), $\varphi$ is a real-axis preserving parabolic Dulac germ on $\mathcal{R}_{C'}$ (`IsRealAxisDulacGerm φ C'`) mapping $\mathcal{R}_{C'} \cap \{\Im(\zeta) = 0\}$ into $\mathbb{C}^+ \cap \{\Im(\zeta) = 0\}$, and there exists $C'' > C'$ such that $\varphi$ maps $\mathcal{R}_{C''} \cap \{\Im(\zeta) = 0\}$ into $\mathcal{R}_{C'} \cap \{\Im(\zeta) = 0\}$.
