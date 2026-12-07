# Separation of Solutions to Fractional Differential Equations (`arXiv:2110.13147v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kai Diethelm and Hoang The Tuan, *Upper and Lower Estimates for the Separation of Solutions to Fractional Differential Equations* (`arXiv:2110.13147v1`, *Fract. Calc. Appl. Anal.* 2022, DOI `10.1007/s13540-021-00007-x`).

## Formalization Notes

The notes below record source statement discrepancies and refinements identified during the formalization of Kai Diethelm and Hoang The Tuan, *Upper and Lower Estimates for the Separation of Solutions to Fractional Differential Equations* (`arXiv:2110.13147v1`, DOI `10.1007/s13540-021-00007-x`).

### 1. Lemma 2.1 (Section 2): $\lambda < 0$ asymptotic coefficient

- **Source location**: Section 2, Lemma 2.1 (`arXiv:2110.13147v1`), citing Gorenflo, Kilbas, Mainardi, and Rogosin (*Mittag-Leffler Functions, Related Topics and Applications*, 2nd ed., 2020, Proposition 3.5).
- **Literal source statement**: For $\lambda \in \mathbb{R} \setminus \{0\}$ with $\lambda < 0$ and $t \to \infty$,
  $$E_\alpha(\lambda t^\alpha) = -\lambda \frac{t^{-\alpha}}{\Gamma(1 - \alpha)} + O(t^{-2\alpha}).$$
- **Note**: For $\alpha \in (0, 1)$ and $\lambda < 0$ with $\lambda \neq -1$, the factor $\lambda$ appears in the numerator instead of the denominator. Substituting $z = \lambda t^\alpha$ into the standard asymptotic $E_\alpha(-x) = \frac{1}{x\,\Gamma(1 - \alpha)} + O(x^{-2})$ ($x \to +\infty$) gives
  $$E_\alpha(\lambda t^\alpha) = -\frac{1}{\lambda} \frac{t^{-\alpha}}{\Gamma(1 - \alpha)} + O(t^{-2\alpha}).$$
  When $\lambda \neq -1$ and $\alpha \in (0, 1)$, the difference between the two leading terms is $(\lambda^{-1} - \lambda) t^{-\alpha} / \Gamma(1 - \alpha)$, which is not $O(t^{-2\alpha})$ as $t \to \infty$.
- **Lean formalization (`MittagLefflerAsymptotics.lean`, under standard Lean axioms)**:
  - **Refutation of literal formula**:
    - `Papers.arxiv_2110_13147.lemma_ml_asymp_neg_literal_false_of_mem_Ioo` proves for every $\alpha \in (0, 1)$ and every $\lambda < 0$ with $\lambda \neq -1$ that $E_\alpha(\lambda t^\alpha) - \left(-\lambda \frac{t^{-\alpha}}{\Gamma(1 - \alpha)}\right)$ is not $O(t^{-2\alpha})$ as $t \to \infty$.
    - `Papers.arxiv_2110_13147.lemma_ml_asymp_neg_literal_false` proves the negation of the universally quantified literal formula over $\alpha \in (0, 1]$ and $\lambda < 0$ (instantiated at $\alpha = 1/2$, $\lambda = -2$).
  - **Sharp amended statement**:
    - `Papers.arxiv_2110_13147.lemma_ml_asymp_neg_repaired` proves for all $\alpha \in (0, 1]$ and all $\lambda < 0$ that $E_\alpha(\lambda t^\alpha) - \left(-\frac{1}{\lambda} \frac{t^{-\alpha}}{\Gamma(1 - \alpha)}\right) = O(t^{-2\alpha})$ as $t \to \infty$ (together with an explicit bound valid for all $t > 0$; at $\alpha = 1$, $1 / \Gamma(0) = 0$ and the leading term vanishes cleanly alongside exponential decay).
    - `Papers.arxiv_2110_13147.tendsto_mittagLefflerOne_neg_atTop_zero` derives $\lim_{t \to \infty} E_\alpha(\lambda t^\alpha) = 0$, which is all that downstream stability arguments in Sections 3–5 use.

### 2. Lemma 4.1 (Section 4.2): pointwise and local boundedness of $a_*$ and $a^*$ on $J = [0, \infty)$

- **Source location**: Section 4.2, Lemma 4.1 and eq. (4.5) (`arXiv:2110.13147v1`).
- **Note**: Lemma 4.1 states that $a_*$ and $a^*$ are bounded on $J$. On a compact interval $J = [0, T]$ this holds globally, whereas on the unbounded ray $J = [0, \infty)$ the continuous Lipschitz bound $L(t)$ need not be globally bounded (for example, $f(t, x) = t x$ with $L(t) = t$ gives $a^*(t) = t$, which is unbounded on $[0, \infty)$). The proof in the text establishes for every $t \in J$ the pointwise bound $-L^*(t) \le a_*(t) \le a^*(t) \le L^*(t)$, which yields global boundedness on compact $[0, T]$ and local boundedness on $[0, \infty)$.
- **Lean formalization (`Defs.lean`)**: `Papers.arxiv_2110_13147.lemma_astar` formalizes this exact pointwise/local bound: for every $t \in J$, the quotient set $\{f(s, x)/x : s \in [0, t],\, x \neq 0\}$ is nonempty, bounded below and bounded above, and satisfies $-L^*(t) \le a_*(t) \le a^*(t) \le L^*(t)$. This is sufficient for all subsequent Section 4.2 theorems and corollaries.

## Source & Attribution

- **Title**: *Upper and lower estimates for the separation of solutions to fractional differential equations*
- **Author(s)**: Kai Diethelm, Hoang The Tuan
- **Copyright**: Copyright © 2021 Kai Diethelm, Hoang The Tuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.13147 (`arXiv:2110.13147v1`); DOI: https://doi.org/10.1007/s13540-021-00007-x; *Fract. Calc. Appl. Anal.* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All Lean 4 statements and proofs in `Papers.arxiv_2110_13147` are completely `sorry`-free and depend **solely on standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero imported external megatheorems.
- **Lemma 2.1 discrepancy and repair (see [Formalization Notes](#formalization-notes))**: In Lemma 2.1 (Section 2), the literal negative-parameter asymptotic prints $-\lambda \frac{t^{-\alpha}}{\Gamma(1 - \alpha)} + O(t^{-2\alpha})$ instead of $-\frac{1}{\lambda} \frac{t^{-\alpha}}{\Gamma(1 - \alpha)} + O(t^{-2\alpha})$. Both the refutation of the literal formula for $\alpha \in (0, 1)$, $\lambda < 0$, $\lambda \neq -1$ (`lemma_ml_asymp_neg_literal_false_of_mem_Ioo`, `lemma_ml_asymp_neg_literal_false`) and the sharp repaired asymptotic (`lemma_ml_asymp_neg_repaired`) are proved under standard Lean axioms, and all downstream asymptotic stability theorems (`cor_stability_lin`, `cor_stability_nonlin`, `ex_stability`, `ex_bounds_comparison`) hold unconditionally from `tendsto_mittagLefflerOne_neg_atTop_zero`.
- **Editorial numbering note**: In the unlabelled corollary after Theorem 4.3 (Corollary 4.2), the third case ($x_{10} < x_{20} < 0$) is printed in the source preprint with a duplicate `(ii)` item label. All three cases are formalized in `cor_nonlin0_bounds`.
- **Section 5 numerical plots**: The paper's numerical approximations computed with Garrappa's trapezoidal solver at step size $h = 10^{-5}$ for $\alpha = 0.65$ (Figures 1–3) are external illustrations; all exact analytical claims of Section 5 (strict negativity of $a(t)$, exact global supremum $A^* < 0$, exact running minimum $a_*(6)$, asymptotic stability, $L^*(t) = -a_*(t)$, and decay vs. divergence of the new and classical upper bounds) are proved formally in [`Example.lean`](Papers/arxiv_2110_13147/Example.lean).

## Module Map

| Module | Contents | Source correspondence |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2110_13147/Defs.lean) | Admissible intervals `IsSolInterval`, `caputoDerivPaper`, `IsCaputoIVPSol`, `isCaputoIVPSol_iff_volterra`, running extrema `lStar`, `linAInf`, `linASup`, `nonlinAInf`, `nonlinASup`, `lemma_astar` | Section 2 operators, eq. (2.1), eq. (3.1), eq. (4.5), Lemma 4.1 |
| [`MittagLefflerAsymptotics.lean`](Papers/arxiv_2110_13147/MittagLefflerAsymptotics.lean) | Global monotonicity `mittagLeffler_monotone_of_le`, positive-$\lambda$ Hankel asymptotic `lemma_ml_asymp_pos`, negative-$\lambda$ refutation `lemma_ml_asymp_neg_literal_false`, adjusted formulation `lemma_ml_asymp_neg_repaired`, decay/growth limits | Lemma 2.1, monotonicity cited in Corollary 4.1 |
| [`LinearVariation.lean`](Papers/arxiv_2110_13147/LinearVariation.lean) | Positivity `mittagLeffler_pos_of_le_one`, Volterra linear uniqueness `volterra_linear_unique_of_eq`, `volterra_linear_variation_of_constants`, comparison bounds `volterra_linear_ge_homogeneous` / `volterra_linear_le_homogeneous` | Linear variation-of-constants machinery used in Theorems 4.1, 4.2, and 4.3 |
| [`Fundamental.lean`](Papers/arxiv_2110_13147/Fundamental.lean) | `caputoIVPSol_unique`, Bielecki-Picard global existence `caputoIVPSol_exists`, strict order preservation `caputoIVPSol_lt_of_lt`, non-intersection `caputoIVPSol_ne_of_ne`, `thm_fundamental` | Theorem 2.1 (parts (i)–(iii)) |
| [`Estimates.lean`](Papers/arxiv_2110_13147/Estimates.lean) | `thm_lower`, `thm_upper`, constant-coefficient comparison (`isCaputoIVPSol_constCoeff`, `constCoeff_diff_eq`, `constCoeff_sharp_zero`, `constCoeff_pos_gap`, `constCoeff_neg_gap`), `thm_convergence_rate`, `thm_divergence_rate`, `cor_stability_lin`, `thm_nonlin0_pos`, `thm_nonlin0_neg`, `thm_nonlin0`, `cor_nonlin0_bounds`, `cor_stability_nonlin`, `thm_nonlin_general` | Theorems 3.1–3.2, Section 3 items 1–5, Theorems 4.1–4.4, Corollary 4.1, and the two unlabelled Section 4.2 corollaries |
| [`Example.lean`](Papers/arxiv_2110_13147/Example.lean) | `exCoeff`, `exCoeff_neg`, `exASupVal`, `exASupVal_neg`, `ex_sup_eq_exASupVal`, `ex_linAInf_six`, `ex_stability`, `ex_lStar_eq_neg_linAInf`, `ex_bounds_comparison` | Section 5, eq. (5.1) |
