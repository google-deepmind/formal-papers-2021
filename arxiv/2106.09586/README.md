# Prevalence and Propagation of Fake News (`arXiv:2106.09586v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two analytical assertions in `FakeNews_arXiv.tex` (`arXiv:2106.09586v1`) require domain qualifications relative to the explicit model formula in Equation `(1)` (`FakeNews_arXiv.tex:97–103`). Each discrepancy is documented below together with its compiling Lean 4 counterexample and adjusted formulation proved under standard Lean axioms. In addition, the scaling-parameter positivity and probability-range assumptions left implicit in Section 2 are stated explicitly in the Lean theorem signatures.

### 1. Global Concavity in Truthfulness (Section 2, `FakeNews_arXiv.tex:92–103`)

- **Source statement**: Assumption 2 of Section 2 (`FakeNews_arXiv.tex:92`) posits *"diminishing marginal increases in sharing rate as $t_i$ increases"* (concavity in $t_i$), and the next paragraph introduces Equation `(1)` (`FakeNews_arXiv.tex:97–103`) as a probability function satisfying these assumptions.
- **Note**: For any fixed $(b_i, B_j)$ with positive parameters $f_l, f_r, k_l, k_r > 0$, the second derivative of $t_i \mapsto \frac{f}{1 + e^{-k(t_i - (b_i - B_j)^2)}}$ changes sign at the inflection point $t_i = (b_i - B_j)^2$: the curve is strictly convex for $t_i \le (b_i - B_j)^2$ and strictly concave only for $t_i \ge (b_i - B_j)^2$. Whenever $b_i \neq B_j$ (for example, $b_i = 0.90, B_j = 0.45$, where $(b_i - B_j)^2 = 0.2025 \in (0, 1)$, as shown in Figure 1(a)), diminishing marginal increases fail on $[0, \min(1, (b_i - B_j)^2)]$.
- **Lean counterexample & adjusted formulation (`Papers/arxiv_2106_09586/Model.lean`)**:
  - Disproof on `[0, 1]`: `Papers.arxiv_2106_09586.sharingProb_not_concaveOn_truth_unitInterval` proves `¬ ConcaveOn ℝ (Set.Icc 0 1) (fun t ↦ sharingProb fₗ fᵣ kₗ kᵣ b t B)` whenever `b ≠ B` and `0 < fₗ, fᵣ, kₗ, kᵣ`.
  - Exact convexity/concavity regimes: `Papers.arxiv_2106_09586.sharingProb_strictConvexOn_truth` (strict convexity on `Set.Iic ((b - B) ^ 2)`) and `Papers.arxiv_2106_09586.sharingProb_strictConcaveOn_truth` (strict concavity on `Set.Ici ((b - B) ^ 2)`).

### 2. Low-Truthfulness Attenuation of Diversity Reduction (Appendix D, `FakeNews_arXiv.tex:1245`)

- **Source statement**: The final sentence of Appendix D (`FakeNews_arXiv.tex:1245`) asserts: *"Moreover, because the deviation between $b_i$ and $B_j$ is attenuated multiplicatively by the term $e^{-kt_i}$ in equation (1), the decrease in sharing probability between the partisan and unimodal populations is greatest for low-truth content."*
- **Note**: While the unimodal-vs.-partisan inequality $p^U(b_i, t_i) \ge p^P(b_i, t_i)$ holds unconditionally under the Appendix D hypotheses (`popSharingProb_partisan_le_unimodal`), the *absolute* decrease $p^U(b_i, t_i) - p^P(b_i, t_i)$ is not maximized at low truthfulness in general. Its $t_i$-derivative has the sign of $1 - e^{2k(t_i - (b_i^2 + B_j^2))}$, so it strictly *increases* with $t_i$ on $(-\infty, b_i^2 + B_j^2]$ and strictly decreases only on $[b_i^2 + B_j^2, \infty)$.
- **Lean counterexample & adjusted formulations (`Papers/arxiv_2106_09586/PopulationDiversity.lean`)**:
  - Concrete feasible counterexample: `Papers.arxiv_2106_09586.errata_absDecrease_counterexample` proves that for feasible article parameters $(b_i, 0), (b_i, 1/2) \in \text{feasibleRegion}$ with $b_i = 1/2$, $B_j = 1/2$, $q = 1/2$, $k = 4$ (inside Table 2's sensitivity range), and any $f > 0$, the absolute decrease is strictly smaller at $t_i = 0$ than at $t_i = 1/2$.
  - **Repair 1 (Relative decrease)**: `Papers.arxiv_2106_09586.relDecrease_eq_and_strictAnti` proves that the *relative* decrease $(p^U(b_i, t_i) - p^P(b_i, t_i)) / p^U(b_i, t_i)$ is strictly decreasing in $t_i$ on all of $\mathbb{R}$, hence genuinely maximized at low truthfulness $t_i = 0$.
  - **Repair 2 (Odds-ratio attenuation)**: `Papers.arxiv_2106_09586.oddsDeviation_eq_and_strictAnti` proves that $(f / p(b_i, t_i, -B_j) - 1) - (f / p(b_i, t_i, B_j) - 1) = e^{-k t_i} (e^{k(b_i + B_j)^2} - e^{k(b_i - B_j)^2})$, isolating the exact multiplicative $e^{-k t_i}$ factor.
  - **Repair 3 (Threshold for absolute decrease)**: `Papers.arxiv_2106_09586.absDecrease_strictMonoOn_le` and `Papers.arxiv_2106_09586.absDecrease_strictAntiOn_ge` prove that $p^U - p^P$ is strictly increasing on $t_i \le b_i^2 + B_j^2$ and strictly decreasing on $t_i \ge b_i^2 + B_j^2$.

### 3. Explicit Scaling Parameter Hypotheses (Section 2, `FakeNews_arXiv.tex:89–103`)

- Section 2 requires Equation `(1)` (`FakeNews_arXiv.tex:97–103`) to be a valid probability function bounded in $[0, 1]$ satisfying monotonicity Assumptions 1 and 2 (`FakeNews_arXiv.tex:89–94`), leaving the sign and normalization constraints on the scaling parameters $f_l, f_r, k_l, k_r$ implicit (and later estimating $f_l = 0.010, f_r = 0.007, k_l = 4.465, k_r = 5.581$ in Table 2). The Lean formalization states these hypotheses explicitly: $0 < f_l, f_r \le 1$ (where probability bounds in $(0, 1)$ are proved, and $0 < f_l, f_r$ or $0 \le f$ where upper bounds are not needed) and $0 < k_l, k_r$ (or $0 \le k$ for weak monotonicity).

### Typographical Notes

- In `FakeNews_arXiv.tex:98` (Equation `(1)`), the left-hand side prints `p(b_t, t_i, B_j)` as a typographical misprint for `p(b_i, t_i, B_j)`.
- In `FakeNews_arXiv.tex:157`, the inequality `t_i + |B_j| <= 1` appears in ASCII syntax.

## Source & Attribution

- **Title**: *Prevalence and Propagation of Fake News*
- **Author(s)**: Banafsheh Behzad, Bhavana Bheem, Daniela Elizondo, Deyana Marsh, Susan Martonosi
- **Copyright**: Copyright © 2021 Banafsheh Behzad, Bhavana Bheem, Daniela Elizondo, Deyana Marsh, Susan Martonosi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.09586 (`arXiv:2106.09586v1`); DOI: https://doi.org/10.1080/2330443X.2023.2190368; arXiv cs.SI (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the analytical mathematical content of Behzad, Bheem, Elizondo, Marsh, and Martonosi (`arXiv:2106.09586v1`, `FakeNews_arXiv.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external axiomatized theorems.

All mathematical results in the source paper are covered:

- **Section 2 (`FakeNews_arXiv.tex:81–121`, Equation `(1)` at `FakeNews_arXiv.tex:97–103`)**: the logistic sharing probability `sharingProb` formulated via Mathlib's `Real.sigmoid`, unit-interval bounds, monotonicity with respect to `|b - B|` and truthfulness `t`, and the convexity/concavity inflection characterization around `(b - B) ^ 2`.
- **Section 3.1 (`FakeNews_arXiv.tex:136–167`)**: constrained optimization over the feasible triangle `feasibleRegion` (`|b| + t ≤ 1`, `b ∈ [-1, 1]`, `t ∈ [0, 1]`), showing absence of interior local maxima, the unique piecewise global maximizer `(singleReaderOptBias B, singleReaderOptTruth B)` split at `|B| = 1 / 2`, boundary optima along `b = 0` and `t = 0`, fixed-truthfulness optimal bias `fixedTruthOptBias t B` (split at `t + |B| = 1`), and fixed-bias optimal truthfulness `t = 1 - |b|`.
- **Section 3.2 (`FakeNews_arXiv.tex:173–223`, Equation `(2)` at `FakeNews_arXiv.tex:176–179`)**: population-averaged sharing probability `popSharingProb` over an arbitrary discrete reader belief distribution `μ : PMF ℝ`, `[0, 1]` bounds, strict monotonicity in truthfulness `t`, and fixed-bias / global constrained boundary optimality `t = 1 - |b|` (`popSharingProb_le_fixedBias_opt`, `popSharingProb_eq_one_sub_abs_of_isMaxOn`).
- **Appendix D (`FakeNews_arXiv.tex:1233–1246`)**: formalization of `"Proof that Population Diversity Reduces Sharing Rates"` comparing unimodal (`unimodalPop`) and partisan (`partisanPop`) populations (`p^P(b, t) ≤ p^U(b, t)` and strict inequality), together with a counterexample and sharp mathematical repairs for the paper's low-truthfulness attenuation claim.

**Non-theorem scope note**: Empirical social-media data curation (Grinberg et al. / Media Bias Monitor), nonlinear least-squares regression parameter estimation, numerical BARON/NEOS optimization experiments and plots (Section 3.2 bullets 1–2, Figures 2–3), policy recommendations (Sections 5–6), and sensitivity-analysis graphics (Sections 4–8 and Appendices A–C) are empirical/numerical and lie outside the scope of mathematical theorem formalization.

## Module Map

| File | Namespace | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2106_09586/Model.lean` | `Papers.arxiv_2106_09586` | Sharing probability `sharingProb`, bounds, monotonicity, inflection analysis, `feasibleRegion`, and `popSharingProb` |
| `Papers/arxiv_2106_09586/SingleReader.lean` | `Papers.arxiv_2106_09586` | Section 3.1 constrained optimization theorems and Table 2/3 non-vacuity witness |
| `Papers/arxiv_2106_09586/PopulationDiversity.lean` | `Papers.arxiv_2106_09586` | Section 3.2 fixed-bias optimality, Appendix D diversity inequality, attenuation counterexample, and adjusted formulations |
| `## Formalization Notes` | — | Statement discrepancies and formalization notes against `arXiv:2106.09586v1` |
