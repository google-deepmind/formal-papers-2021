# Yet Another Proof of the Strong Law of Large Numbers (`arXiv:2109.04315v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Yet another proof of the strong law of large numbers*
- **Author(s)**: Nicolas Curien
- **Copyright**: Copyright © 2021 Nicolas Curien, retained under CC BY 4.0
- **Source**: https://arxiv.org/abs/2109.04315v1 (`arXiv:2109.04315v1`, 2021-09-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available" basis without warranties or conditions of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2109_04315/*.lean`, together with `Papers/arxiv_2109_04315/README.md`, constitute an AI-generated formalization adapted from the preprint above, translating its mathematical definitions, lemma, theorem, and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

This directory provides a complete, `sorry`-free Lean 4 formalization of every mathematical statement and proof step in `arXiv:2109.04315v1` (`LLN.tex`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, conditional assumptions, or omitted proof steps.

Rather than invoking pre-existing Strong Law of Large Numbers theorems, the formalization follows Curien's random-walk duality and optional-sampling proof step by step on `MeasureTheory.Measure`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.IdentDistrib`, and `ProbabilityTheory.walkSum`:

1. **Step 1 — Upper truncation of increments**: Given independent and identically distributed integrable real random variables $X_0, X_1, \dots$ with $\mathbb{E}[X_0] > 0$, dominated convergence yields a threshold $C > 0$ such that the upper-truncated increments $Y_i = X_i \mathbf{1}_{X_i < C}$ satisfy $\mathbb{E}[Y_0] > 0$ (`exists_pos_integral_truncLt_pos`) and $\tilde{S}_n \le S_n$ (`walkSum_truncLt_le`).
2. **Step 2 — Time-space reversal duality**: Reversing the first $n$ i.i.d. increments shows that $(\tilde{S}_n - \tilde{S}_{n - k})_{0 \le k \le n}$ and $(\tilde{S}_k)_{0 \le k \le n}$ have the same joint distribution (`identDistrib_rev_walkSum`). Evaluating on the nonpositive orthant proves $\mathbb{P}(T > n) = \mathbb{P}(n \text{ is a weak descending record time})$ for $T = \inf \{i \ge 0 : \tilde{S}_i > 0\}$ (`measure_lt_posHittingTime_eq_isWeakDescRecord`), and summing over $n \ge 0$ gives $\mathbb{E}[T] = \mathbb{E}[\# \text{ weak descending record times}]$ (`lintegral_posHittingTime_eq_lintegral_weakDescRecordCount`), so $\mathbb{E}[T] < \infty$ implies $\tilde{S}_n$ is almost surely bounded from below (`ae_bddBelow_walkSum_of_lintegral_posHittingTime_ne_top`).
3. **Step 3 — Martingale optional sampling**: For the centered walk martingale $M_n = \tilde{S}_n - \mathbb{E}[Y_0] n$ (`martingale_centeredTruncWalk`) with respect to the past-increment filtration (`walkPastFiltration`), optional stopping at the bounded stopping time $n \wedge T$ yields $\mathbb{E}[Y_0] \mathbb{E}[n \wedge T] = \mathbb{E}[\tilde{S}_{n \wedge T}] \le C$ (`integral_minStoppingTime_posHittingTime_eq`, `walkSum_minStoppingTime_posHittingTime_le`), whence monotone convergence gives $\mathbb{E}[T] \le C / \mathbb{E}[Y_0] < \infty$ (`lintegral_posHittingTime_le_of_le_const`, `lintegral_posHittingTime_ne_top_of_le_const`).
4. **Main Lemma and Kolmogorov's Strong Law of Large Numbers**: Combining Steps 1–3 proves that $\inf_{n \ge 0} S_n$ is almost surely finite whenever $\mathbb{E}[X_0] > 0$ (`ae_bddBelow_walkSum_of_pos_mean`, `ae_exists_ereal_iInf_walkSum_eq_of_pos_mean`), and applying this lemma to $X_i - (\mathbb{E}[X_0] - \varepsilon)$ and $(\mathbb{E}[X_0] + \varepsilon) - X_i$ yields $n^{-1} S_n \to \mathbb{E}[X_0]$ almost surely (`strong_law_ae_curien`, `strong_law_ae_curien_div`).

## Module Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2109_04315`:

| Source section in `LLN.tex` (`arXiv:2109.04315v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Step 1 ("Bounding the increments from above", line 122) and Step 2 definitions (lines 125, 133) | `Papers/arxiv_2109_04315/Defs.lean` | `truncLt`, `exists_pos_integral_truncLt_pos`, `bddBelow_range_walkSum_of_truncLt`, `posHittingTime`, `IsWeakDescRecord`, `weakDescRecordCount`, `bddBelow_range_of_finite_weakDescRecord` |
| Step 2 ("Duality", Figure 1, lines 124–133) | `Papers/arxiv_2109_04315/Duality.lean` | `identDistrib_rev_increments`, `identDistrib_rev_walkSum`, `measure_lt_posHittingTime_eq_isWeakDescRecord`, `lintegral_posHittingTime_eq_lintegral_weakDescRecordCount`, `ae_bddBelow_walkSum_of_lintegral_posHittingTime_ne_top` |
| Step 3 ("Optional sampling theorem", lines 134–136) | `Papers/arxiv_2109_04315/OptionalSampling.lean` | `walkPastFiltration`, `centeredTruncWalk`, `martingale_centeredTruncWalk`, `isStoppingTime_posHittingTime_walkSum`, `integral_minStoppingTime_posHittingTime_eq`, `walkSum_minStoppingTime_posHittingTime_le`, `lintegral_posHittingTime_le_of_le_const`, `lintegral_posHittingTime_ne_top_of_le_const` |
| Kolmogorov's Strong Law of Large Numbers (line 117), Main Lemma (lines 119–120), and concrete witnesses | `Papers/arxiv_2109_04315/Main.lean` | `ae_bddBelow_walkSum_of_pos_mean`, `ae_exists_ereal_iInf_walkSum_eq_of_pos_mean`, `strong_law_ae_curien`, `strong_law_ae_curien_div`, `biasedWalkStepMeasure`, `exists_curien_slln_nontrivial_witness`, `curien_duality_sample_path_check` |
