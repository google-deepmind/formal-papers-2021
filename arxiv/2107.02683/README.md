# Formalization of arXiv:2107.02683

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mindaugas Bloznelis, Joona Karjalainen, and Lasse Leskelä, *Normal and stable approximation to subgraph counts in superpositions of Bernoulli random graphs*.

## Source & Attribution

- **Title**: *Normal and stable approximation to subgraph counts in superpositions of Bernoulli random graphs*
- **Author(s)**: Mindaugas Bloznelis, Joona Karjalainen, Lasse Leskelä
- **Copyright**: Copyright © 2023 Mindaugas Bloznelis, Joona Karjalainen, Lasse Leskelä (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.02683 (`arXiv:2107.02683v2`); DOI: https://doi.org/10.1017/jpr.2023.48; Journal of Applied Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Exact formalized source**: `main.tex` (`arXiv:2107.02683`, publication date `2023-08-18`, DOI `10.1017/jpr.2023.48`).
- **Scope**: Formalizes the full mathematical development of Sections 1 and 2, including the superposition random graph model `G_{[n, m]}`, single-layer subgraph count `N_F` and conditional expectation `N_F^*`, monochromatic/polychromatic decomposition, Lemmas 1–5, Remarks 1–3, Theorems 1–2, Corollary 1(i)–(ii), non-degenerate Pareto-`K_3` witnesses, and machine-checked counterexamples for two minor statement discrepancies documented in [Formalization Notes](#formalization-notes).
- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2107_02683`.

## Module Overview

| Module | Source correspondence | Key declarations |
| :--- | :--- | :--- |
| [`Model.lean`](Papers/arxiv_2107_02683/Model.lean) | Sec. 1.1–1.2, Sec. 2.1–2.2 (Eq. (14)) | `copyConst`, `LayerSample`, `layerMeasure`, `bernoulliGraphAt`, `singleCopyCount`, `condExpCopyCount`, `SuperpositionSpace`, `superpositionMeasure`, `superpositionGraph`, `tendsto_measureReal_sumTruncatedLayerCopyCount_ne_of_div` |
| [`Polychromatic.lean`](Papers/arxiv_2107_02683/Polychromatic.lean) | Sec. 2.1–2.2 (Eqs. (9)–(13)) | `IsMonochromaticSubgraph`, `superpositionCopyCount`, `monoCopyCount`, `polyCopyCount`, `coloredPolyCopyCount`, `abs_sumTruncated_sub_superposition_le_coloredPoly`, `expectedPolyColorings`, `integral_coloredPolyCopyCount_eq` |
| [`TwoConnectedComponents.lean`](Papers/arxiv_2107_02683/TwoConnectedComponents.lean) | Sec. 2.2–2.3 (Eqs. (16)–(17)) | `classGraph`, `classComponentCount`, `card_verts_add_sum_componentCount_le_sum_classVertCount` |
| [`TwoConnectedBounds.lean`](Papers/arxiv_2107_02683/TwoConnectedBounds.lean) | Sec. 2.3 (Eq. (15), Lemma 1) | `tendsto_integral_min_rpow_mul_div_rpow_zero`, `tendsto_expectedPolyColorings_mul_rpow_zero_of_isTwoConnected`, `isLittleO_expectedPolyColorings_normal_of_isTwoConnected` |
| [`CliqueBounds.lean`](Papers/arxiv_2107_02683/CliqueBounds.lean) | Sec. 2.3 (Lemmas 2–4) | `minVertsForEdges`, `minVertsForEdges_add_sub_one_add_two_le`, `sum_minVertsForEdges_ge`, `tendsto_expectedPolyColorings_completeGraph`, `tendsto_expectedPolyColorings_completeGraph_normal` |
| [`NormalLimit.lean`](Papers/arxiv_2107_02683/NormalLimit.lean) | Sec. 1.2 & 2.2 (Theorem 1, Remark 1, Remark 2) | `memLp_two_singleCopyCount_iff_integrable_sq_condExpCopyCount`, `memLp_two_singleCopyCount_iff_integrable_pow`, `normal_limit_B`, `remark_clique_normal` |
| [`PowerLawTails.lean`](Papers/arxiv_2107_02683/PowerLawTails.lean) | Sec. 2.4 (Lemma 5, $\alpha = 1$ truncated-mean comparison) | `tendsto_rpow_mul_singleCopyCount_gt`, `tendsto_rpow_mul_singleCopyCount_Ici`, `tendsto_truncatedMean_singleCopyCount_sub_condExpCopyCount_zero` |
| [`IndependentMarginals.lean`](Papers/arxiv_2107_02683/IndependentMarginals.lean) | Sec. 1.2 (`Independent marginals`, Corollary 1(i)) | `memLp_two_singleCopyCount_iff_integrable_pow_of_indepFun`, `corollary_normal`, `corollary_normal_of_indepFun`, `tendsto_rpow_mul_condExpCopyCount_of_indepFun`, `integrable_stable_moments_of_tail` |
| [`StableLimit.lean`](Papers/arxiv_2107_02683/StableLimit.lean) | Sec. 1.2 & 2.2–2.4 (Theorem 2, Remark 3, Corollary 1(ii)) | `stableCentering`, `stableLimitMeasure`, `tendstoInDistribution_sumCondExpCopyCount`, `stable_limit_B`, `remark_clique_stable`, `corollary_stable` |
| [`Counterexamples.lean`](Papers/arxiv_2107_02683/Counterexamples.lean) | Sec. 1.2 (`K_3` checks, non-vacuity witnesses, errata disproofs) | `copyConst_completeGraph_fin_three`, `not_tendstoInDistribution_add_of_tendsto_abs_atTop`, `exists_counterexample_alpha_one_log_centering`, `exists_pareto_clique_three_model_witness` |
| [`../arxiv_2107_02683.lean`](Papers/arxiv_2107_02683/) | Umbrella export | Re-exports all ten modules above |

## Verification

Run the scoped build, linter, module-system, and axiom checks from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2107_02683
lake exe axioms --module Papers.arxiv_2107_02683
```

## Formalization Notes

Formalized against `main.tex` (`arXiv:2107.02683`, publication date `2023-08-18`, DOI `10.1017/jpr.2023.48`). Every formalization adjustment below is paired with a machine-checked theorem or counterexample in [`Counterexamples.lean`](Papers/arxiv_2107_02683/Counterexamples.lean), [`StableLimit.lean`](Papers/arxiv_2107_02683/StableLimit.lean), or [`IndependentMarginals.lean`](Papers/arxiv_2107_02683/IndependentMarginals.lean), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Centering sequence $B_m$ for $\alpha = 1$ in Theorem 2 and Corollary 1(ii)

- **Source location**: `main.tex`, line 284 (introducing Theorem 2), inherited by Theorem 2 (lines 289–303) and Corollary 1(ii) (lines 422–433).
- **Printed text**: For $\alpha = 1$, the text states $B_m = c^{\star}_{\alpha,a}\ln m$, where the constant $c^{\star}_{\alpha,a} > 0$ depends only on $a$ and $\alpha$.
- **Mathematical note**: Two separate points arise for $\alpha = 1$ under the regular-variation tail assumption $\PP\{N_F^* > t\} = (a + o(1))t^{-1}$ (Eq. (4)):
  1. By scaling of the normalized sum $m^{-1}(S_F^* - B_m)$ (note that $m \int_0^m \PP\{N_F^* > t\}\,dt \sim a\, m \ln m$), a logarithmic centering for $S_F^*$ requires the leading factor $m$, i.e., $O(m \ln m)$ rather than $O(\ln m)$.
  2. Even with the factor $m$ restored, a fixed multiple $m c \ln m$ depending only on $a$ and $\alpha = 1$ is insufficient under general $(a + o(1))t^{-1}$ tails: Theorem 2 in $\S$ 35 of Gnedenko–Kolmogorov uses the truncated-expectation centering $B_m = m \, \mathrm{truncatedMean}(\mathcal{L}(N_F^*), m) = m \, \E\bigl[N_F^* \mathbf{1}_{\{|N_F^*| \le m\}}\bigr]$, because an arbitrary $o(1)/t$ tail remainder can shift the truncated expectation by $\Theta(\ln\ln m)$ and break tightness of $m^{-1}(S_F^* - m c \ln m)$.
- **Formalization repair and counterexample**:
  - `stableCentering` (`StableLimit.lean`) defines $B_m$ at $\alpha = 1$ as `(m : ℝ) * truncatedMean (P₀.map (condExpCopyCount F X Q)) (m : ℝ)`, and `stable_limit_B` and `corollary_stable` establish convergence in distribution to `stableLimitMeasure 1 a` (`G_{1, a}`) under this centering.
  - `exists_counterexample_alpha_one_log_centering` (`Counterexamples.lean`) constructs an explicit model on $F = K_3$ with $P_0 = \mathrm{Pareto}(1, 1)$, $X(\omega) = \lceil(6\psi(\omega))^{1/3}\rceil + 2$ where $\psi(\omega) = \max(\omega, 3)(1 + 1/\ln\max(\omega, 3))$, and $Q \equiv 1$; verifies every standing and stated hypothesis of Theorem 2 and Corollary 1(ii) at $\alpha = 1, a = 1, \gamma = 3, b = 6$ (including $t\,\PP\{N_{K_3}^* > t\} \to 1$, $t^3\,\PP\{X > t\} \to 6$, $\E X < \infty$, and all mixed-moment bounds); proves convergence of $(\mathcal{N}_{K_3} - m\,\mathrm{truncatedMean}(\mathcal{L}(N_{K_3}^*), m))/m$ to $G_{1,1}$; and proves that for every $c \in \mathbb{R}$, both $B_m = c \ln m$ and $B_m = m c \ln m$ fail to converge in distribution on both $S_{K_3}^*$ and $\mathcal{N}_{K_3}$.

---

### 2. Missing factor $m$ in the $1 < \alpha < 2$ centering identity

- **Source location**: `main.tex`, line 284.
- **Printed text**: "Here $B_m = m\E N_F^* = \E N_F$ for $1 < \alpha < 2$".
- **Mathematical note**: Since $N_F^* = \E(N_F \mid X, Q)$, the tower law gives $\E N_F^* = \E N_F$, so $m\E N_F^* = m\E N_F$; the factor $m$ on the right-hand side $\E N_F$ was omitted in the print expression.
- **Formalization alignment**: `stableCentering` (`StableLimit.lean`) uses $m \E[N_F^*]$ for $1 < \alpha$, and `stableCentering_eq_mul_integral_singleCopyCount` proves `(m : ℝ) * ∫ ω₀, condExpCopyCount F X Q ω₀ ∂P₀ = (m : ℝ) * ∫ ω, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀)`.

---

### 3. Explicit non-degeneracy hypothesis $0 < \mathrm{Var}(N_F)$ in Corollary 1(i)

- **Source location**: `main.tex`, Corollary 1(i) (lines 415–419).
- **Printed text**: Corollary 1(i) assumes $X$ and $Q$ are independent, $\PP\{Q > 0\} > 0$, and $\E X^{2v_F} < \infty$, and concludes that $({\cal N}_F - \E {\cal N}_F)/(\sigma_F\sqrt{m})$ converges in distribution to the standard normal distribution.
- **Mathematical note**: Normalizing by $\sigma_F = \sqrt{\mathrm{Var}(N_F)}$ requires $\mathrm{Var}(N_F) > 0$. If $X < v_F$ almost surely (or if $N_F$ is constant almost surely), then $\sigma_F = 0$ even when $\PP\{Q > 0\} > 0$ and $\E X^{2v_F} < \infty$.
- **Formalization alignment**: `corollary_normal` and `corollary_normal_of_indepFun` (`IndependentMarginals.lean`) make explicit the implicit non-degeneracy hypothesis `0 < Var[singleCopyCount F X Q; layerMeasure P₀]` (`0 < \sigma_F^2`) required to normalize by $\sigma_F\sqrt{m}$.
