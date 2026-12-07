# Weakly Private Information Retrieval Under Rényi Divergence (`arXiv:2105.08114v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Weakly Private Information Retrieval Under Rényi Divergence*
- **Author(s)**: Jun-Woo Tak, Sang-Hyo Kim, Yongjune Kim, Jong-Seon No
- **Copyright**: Copyright © 2021 Jun-Woo Tak, Sang-Hyo Kim, Yongjune Kim, Jong-Seon No (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.08114 (`arXiv:2105.08114v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, constructions, lemmas, theorems, remarks, appendices, and concrete finite-field examples of `PIR.tex` (`arXiv:2105.08114v1`) completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero open-conjecture hypotheses.

Non-theorem numerical plots (`PIR.tex`, Figures 2–6) are not reproduced as graphical plots; their mathematical content—the optimal tradeoff curves (`Theorem 1`, `Theorem 2`), strict monotonicity of optimal leakage in download cost $D$ and low-cost option probability $\tau_1$, low-download-cost crossover superiority under unnormalized Rényi divergence, normalized Rényi divergence, and maximal leakage (including the exact $D < 5/4$ crossing for $N=3, K=2, L=1$), monotonicity in $L$, and the concrete examples ($N=3, K=2$ and $N=4, K=2$)—is proved formally.

## Module Structure

All declarations live strictly inside `namespace Papers.arxiv_2105_08114`:

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2105_08114.Defs` | Classical PIR capacity `pirCapacity`, `altUniformDownloadCost`, `symbolEntropy`, and `ProbabilisticPIR` framework (`IsDecodable`, `IsEntropyCorrect`, `HasQueryPrivacy`, `HasEpsPrivacy`, `HasMutualInfoPrivacy`, `maximalLeakage`, `uniformFinPMF`). |
| `Papers.arxiv_2105_08114.RenyiLeakage` | `renyiLeakage`, `renyiLeakage_eq_zero_iff`, finite-alphabet closed forms ($\alpha \in (0,\infty) \setminus \{1\}$, $\alpha = 1$, $\alpha = \infty$), continuity limits ($\alpha \to 1$, $\alpha \to \infty$), uniform-reference complementarity, and `normalizedRenyiLeakage`. |
| `Papers.arxiv_2105_08114.Scheme` | Step option counts, `SubsetSumQuery`, uniform symbol entropy of non-empty queries, unified `subsetSumPIRProtocol` ($1 \le L \le N - 1$), `symmetricTSCProtocol` ($L = N - 1$), decodability, exact download costs, and query-fiber bijections. |
| `Papers.arxiv_2105_08114.SchemeLeakage` | Perfect query privacy under `uniformFinPMF`, uniform download costs (`(pirCapacity N K)⁻¹` and `altUniformDownloadCost L K`), two-level maximal leakage closed form, and Pascal-telescoping maximal-leakage lower bounds across all option distributions. |
| `Papers.arxiv_2105_08114.Optimization` | General two-level download-cost convex optimization, Appendix A Lagrangians, coordinate partial derivatives, explicit interior multipliers, and strict global optimality/uniqueness for $0 < \alpha < \infty$. |
| `Papers.arxiv_2105_08114.OptimizationTop` | Appendix B epigraph KKT theory, high-cost active-set exclusion, complete characterization of $\alpha = \infty$ minimizers, and explicit converse-failure distribution when $M \ge N + 2$. |
| `Papers.arxiv_2105_08114.SymmetricTradeoff` | Lemma 1, Remarks 1–3, Theorem 1 (Eqs. (7)–(9)), extreme points ($D = 1/C$, $D = 1$), and Section III.D examples ($N=3,K=2$, $N=4,K=2$) + joint non-vacuity. |
| `Papers.arxiv_2105_08114.AlternativeScheme` | Lemma 2, Theorem 2 (Section IV.B), and extreme points ($D = D_{\mathrm{unif}}^{alt}$, $D = 1/C$, $D = 1$) for the shorter-message alternative PIR scheme. |
| `Papers.arxiv_2105_08114.TradeoffComparison` | Strict monotonicity in $D$ and $\tau_1$ (Rényi and maximal leakage), Section IV.C low-download-cost superiority (unnormalized, normalized, maximal leakage), and strict $L$-monotonicity / shorter-$L$ superiority. |
| `Papers.arxiv_2105_08114.Examples` | Exact `N=3,K=2,L=1` maximal-leakage crossover ($D < 5/4$, equality at $D = 5/4$), concrete `ZMod 2` examples ($N=3,K=2,L=1$ and $N=4,K=2$), and joint interior non-vacuity witness. |

## Formalization Notes

All definitions, intermediate lemmas, remarks, theorems, and appendices in `PIR.tex` (`arXiv:2105.08114v1`) are mathematically consistent and formalized cleanly on canonical carriers. Notice that in Section IV.B (`PIR.tex`, Theorem 2), the paper states the optimal tradeoff formulas for $1 \le D \le 1/C$ under $1 \le L < N - 1$ and $K \ge 2$; because the alternative scheme's uniform-distribution download cost satisfies $1/C < D_{\mathrm{unif}}^{alt} < 1 + 1/L$ (`inv_pirCapacity_lt_altUniformDownloadCost`), the same two-level closed forms remain valid across the entire operational interval $1 \le D \le D_{\mathrm{unif}}^{alt}$ and are formalized at that natural generality (with explicit specialization to $1 \le D \le 1/C$ in `alt_tradeoff_le_inv_pirCapacity`).

### Explicit Theorem and Section Cross-References (`PIR.tex`)

- **Lemma 1** (Section III.B, `PIR.tex:801-816`; proofs in **Appendix A**, `PIR.tex:1523-1659` and **Appendix B**, `PIR.tex:1670-1771`): `Papers.arxiv_2105_08114.tscOptimalPMF`, `Papers.arxiv_2105_08114.tsc_renyiLeakage_min_ofReal`, `Papers.arxiv_2105_08114.tsc_renyiLeakage_eq_min_ofReal_iff`, `Papers.arxiv_2105_08114.tsc_renyiLeakage_min_top`, and `Papers.arxiv_2105_08114.tsc_renyiLeakage_eq_min_top_iff` (via general two-level optimality `renyiLeakage_twoLevelPMF_le_ofReal`, `renyiLeakage_eq_twoLevelPMF_ofReal_iff`, `renyiLeakage_twoLevelPMF_le_top`, `renyiLeakage_eq_twoLevelPMF_top_iff`, Appendix A Lagrangians `lagrangianAlphaGtOne`, `lagrangianAlphaLtOne`, `lagrangianKL`, and Appendix B epigraph KKT theory `lagrangianTop`, `kkt_certificate_lagrangianTop`, `not_exists_highBlock_active_pmf`).
- **Remark 1** (`PIR.tex:819-823`): `Papers.arxiv_2105_08114.tsc_pmfRenyiEntropy_max_ofReal`, `Papers.arxiv_2105_08114.tsc_pmfRenyiEntropy_eq_max_ofReal_iff`, `Papers.arxiv_2105_08114.tsc_pmfRenyiEntropy_max_top`, `Papers.arxiv_2105_08114.tsc_pmfRenyiEntropy_eq_max_top_iff`, `Papers.arxiv_2105_08114.tsc_exists_maxDiv_minimizer_ne`, and `Papers.arxiv_2105_08114.exists_maxDiv_minimizer_ne_twoLevelPMF`.
- **Remark 2** (`PIR.tex:825-827`): `Papers.arxiv_2105_08114.tscOptimalPMF_maximalLeakage` and `Papers.arxiv_2105_08114.tsc_maximalLeakage_optimal`.
- **Theorem 1** (Section III.C, Eqs. (7)–(9), `PIR.tex:833-857`): `Papers.arxiv_2105_08114.tsc_tradeoff_ofReal`, `Papers.arxiv_2105_08114.tsc_tradeoff_one`, `Papers.arxiv_2105_08114.tsc_tradeoff_top`, `Papers.arxiv_2105_08114.tsc_renyiLeakage_min`, and `Papers.arxiv_2105_08114.tsc_optimal_tradeoff`.
- **Remark 3** (Section III.C, Eq. (10), `PIR.tex:941-962`): `Papers.arxiv_2105_08114.tsc_perfect_privacy_endpoint` and `Papers.arxiv_2105_08114.tsc_minimum_download_endpoint`.
- **Lemma 2** (Section IV.B, `PIR.tex:1200-1214`): `Papers.arxiv_2105_08114.altOptimalPMF`, `Papers.arxiv_2105_08114.alt_renyiLeakage_min_ofReal`, `Papers.arxiv_2105_08114.alt_renyiLeakage_eq_min_ofReal_iff`, `Papers.arxiv_2105_08114.alt_renyiLeakage_min_top`, `Papers.arxiv_2105_08114.alt_renyiLeakage_eq_min_top_iff`, `Papers.arxiv_2105_08114.alt_exists_maxDiv_minimizer_ne`, and `Papers.arxiv_2105_08114.alt_maximalLeakage_optimal`.
- **Theorem 2** (Section IV.B, `PIR.tex:1289-1314`): `Papers.arxiv_2105_08114.alt_tradeoff_ofReal`, `Papers.arxiv_2105_08114.alt_tradeoff_one`, `Papers.arxiv_2105_08114.alt_tradeoff_top`, `Papers.arxiv_2105_08114.alt_tradeoff_le_inv_pirCapacity`, `Papers.arxiv_2105_08114.altOptimalPMF_unifCost`, `Papers.arxiv_2105_08114.alt_renyiLeakage_unifCost`, `Papers.arxiv_2105_08114.alt_renyiLeakage_pos_at_inv_pirCapacity`, `Papers.arxiv_2105_08114.alt_renyiLeakage_one`, and `Papers.arxiv_2105_08114.alt_normalizedRenyiLeakage_one`.
