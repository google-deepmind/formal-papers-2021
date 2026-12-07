# Formalization of *Evidence for Long-Tails in SLS Algorithms* (`arXiv:2107.00378`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, resolution soundness results, and
probability-theoretic restart theorems in Florian Wörz and Jan-Hendrik Lorenz, *Evidence for
Long-Tails in SLS Algorithms* (`arXiv:2107.00378`, ESA 2021), proved unconditionally under
standard Lean axioms.

## Source & Attribution

- **Title**: *Evidence for Long-Tails in SLS Algorithms*
- **Author(s)**: Florian Wörz, Jan-Hendrik Lorenz
- **Copyright**: Copyright © 2021 Florian Wörz and Jan-Hendrik Lorenz
- **Source**: https://arxiv.org/abs/2107.00378 (`arXiv:2107.00378v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, propositions, lemmas, theorems, and
resolution soundness properties compiled in `main.tex` inside
`namespace Papers.arxiv_2107_00378`, reusing canonical carriers from `Mathlib`
(`ProbabilityTheory.cdf`, `MeasureTheory.HasPDF`, `ProbabilityTheory.gaussianReal`,
`ProbabilityTheory.expMeasure`, `MeasureTheory.Measure.infinitePi`), `TauCeti`
(`MeasureTheory.Measure.quantile`, `TauCeti.Probability.logNormalMeasure`,
`TauCeti.Probability.paretoMeasure`, `TauCeti.Probability.Hazard`), and `CslibFrontier`
(`Cslib.Logic.PL.ClauseSet`, `Cslib.Logic.PL.Clause.resolvent`).

- **Empirical evaluation and open conjectures (Section 4)**: The experimental SAT-solver
  benchmarks, empirical distribution plots (Figures 1–3), statistical test tables (Tables 1–2),
  and bootstrap testing procedure (Algorithm 3) are empirical experiments rather than mathematical
  theorems. Likewise, the Strong Conjecture (``), Weak Conjecture
  (``), and Corollary of the Weak Conjecture (`main.tex:1113-1115`) are open
  empirical conjectures about concrete SLS implementations (`SRWA`, `probSAT`, `YalSAT`); we
  formally prove every theoretical implication linking them (three-parameter lognormal implies
  long-tailed, the converse fails, and both imply that restarts are useful).

## Module Structure

- `Papers/arxiv_2107_00378.lean` — Root umbrella re-exporting all submodules.
- `Papers/arxiv_2107_00378/Defs.lean` — Core probability definitions: the restarted runtime
  random variable `restartedRuntime` on the i.i.d. product space `ℕ → ℝ`, `RestartsUseful` /
  `RestartsUsefulRV`, `IsRealPDF`, `survivalFunction`, `empiricalCDF`, `empiricalSurvival`,
  `threeParamLogNormalMeasure` / `IsThreeParamLogNormal`, `IsLongTailed` / `IsLongTailedRV`,
  `hazardRate`, and `restartRatio` / `restartRatioReal`.
- `Papers/arxiv_2107_00378/Resolution.lean` — Logical implication `F ⊨ C` and `F ⊨ L`,
  width-`w` resolution closure `Res_w`, `Res_w^n`, `Res_w^*`, soundness, logical equivalence of
  `F` and `F ∪ L`, finiteness/stabilization for finite `ClauseSet V`, and independent
  Bernoulli-`p` resolvent sampling `resSamplePMF` (Algorithms 1 and 2).
- `Papers/arxiv_2107_00378/RestartCriteria.lean` — Exact renewal expectation of the restarted
  process `X_t`, Theorem `` (Lorenz 2018), Equation
  ``, Lemma ``, and the tail density
  limit `lim_{t → ∞} t² f(t) = 0`.
- `Papers/arxiv_2107_00378/LongTailRestarts.lean` — Equation
  ``, Lemma `` and its
  stronger Appendix three-way equivalence, Equation ``,
  Theorem ``, lognormal long-tailedness and non-converse, and
  positive/negative non-vacuity and sharpness witnesses.

## Mapping to Source Statements (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2107_00378` | Notes |
| :--- | :--- | :--- |
| Logical implication `F ⊨ C`, `F ⊨ L` (`L301`) | `ClauseFamilyImpliesClause`, `ClauseFamilyImplies`, `LogicallyEquiv` | On `Cslib.Logic.PL.ClauseSet` / `FinClause` |
| Definition `` (`L304-319`) | `restartedRuntime`, `expectedRuntime`, `expectedRestartedRuntime`, `RestartsUseful`, `RestartsUsefulRV` | Genuine i.i.d. restarted process on `Measure.infinitePi` |
| Definition `` (`L322-342`) | `ProbabilityTheory.cdf`, `Measure.quantile`, `IsRealPDF`, `isRealPDF_iff_eq_withDensity` | Bridges literal PDF def to `withDensity` and `HasPDF` |
| Three-parameter lognormal (`L345-349`) | `threeParamLogNormalMeasure`, `IsThreeParamLogNormal`, `isThreeParamLogNormal_iff_map_log_sub` | Exact `log(X - γ) ~ N(m, v)` characterization |
| Empirical CDF & survival (`L352-360, L717`) | `empiricalCDF`, `survivalFunction`, `empiricalSurvival` | With monotonicity and `±∞` limits |
| Algorithms ``, `` & Definition `` (`L372-421`) | `resStep`, `resIter`, `resClosure`, `resClosure_sound`, `logicallyEquiv_union_of_subset_resClosure`, `resSamplePMF`, `resSamplePMF_support_logicallyEquiv` | Soundness, finiteness, stabilization, and Bernoulli sampling |
| Definition `` (`L933-941`) | `IsLongTailed`, `IsLongTailedRV`, `isLongTailedRV_iff` | Exact tail-ratio definition |
| Lognormal long-tail & non-converse (`L948`) | `isLongTailed_logNormalMeasure`, `isLongTailed_threeParamLogNormalMeasure`, `isLongTailed_of_isThreeParamLogNormal`, `exists_isLongTailed_not_isThreeParamLogNormal` | Non-converse witnessed by `paretoMeasure 1 1` |
| Theorem `` (`L965-972`) | `restartsUseful_iff_exists_restartRatio_lt`, `restartsUsefulRV_iff_exists_restartRatio_lt`, `restartsUseful_iff_exists_restartRatioReal_lt` | Proved unconditionally for all positive laws (finite or infinite mean) |
| Equation `` (`L997`) | `hasDerivAt_quantile_of_continuousAt_pdf` | Inverse-function derivative of `Q` |
| Lemma `` (`L979-1032`) | `tendsto_restartRatioReal_one`, `tendsto_restartRatioReal_one_rv`, `tendsto_sq_mul_pdf_zero` | Generalizes the paper lemma by dropping the auxiliary PDF and `lim t² f(t)` hypotheses |
| Definition `` (`L1036-1043`) | `hazardRate`, `hazardRate_nonneg` | `r(t) = f(t) / (1 - F(t))` |
| Equation `` (`L1170`) | `survivalFunction_eq_exp_neg_integral_hazardRate` | Via `TauCeti.Probability.Hazard` |
| Lemma `` & Appendix TFAE (`L1048-1053, L1155-1206`) | `isLongTailed_tfae_of_tendsto_hazardRate`, `isLongTailed_tfae_of_tendsto_hazardRate_real`, `isLongTailed_iff_tendsto_hazardRate_zero`, `isLongTailedRV_iff_tendsto_hazardRate_zero` | Covers both finite and `+∞` hazard-rate limits in `EReal` |
| Equation `` (`L1084-1099`) | `hasDerivAt_restartRatioReal_sub_id`, `tendsto_deriv_restartRatioReal_sub_id_atTop` | Derivative formula and `+∞` limit |
| Theorem `` & Weak Conjecture Corollary (`L1063-1117`) | `restartsUseful_of_expectedRuntime_eq_top`, `restartsUseful_of_isLongTailed`, `restartsUsefulRV_of_isLongTailed`, `restartsUseful_threeParamLogNormalMeasure`, `restartsUsefulRV_of_isThreeParamLogNormal` | Generalizes Theorem `` to all positive long-tailed laws |
| Intended-domain witnesses & sharpness | `intendedDomain_witness_finiteMean`, `intendedDomain_witness_infiniteMean`, `not_isLongTailed_expMeasure`, `not_restartsUseful_expMeasure` | Three-parameter lognormal, Pareto `(1, 1)`, and memoryless exponential |

## Notes on Generality and Conventions

- **Strictly stronger forms of Lemma `` and Theorem
  ``**: Both statements hold as stated in `arXiv:2107.00378`, and
  our formalization proves strictly more general versions: `tendsto_restartRatioReal_one` holds
  for every positive random variable with finite expectation (via quantile monotonicity and
  `L¹`-tail vanishing) without needing a PDF or the existence of `lim_{t → ∞} t² f(t)`, and
  `restartsUseful_of_isLongTailed` holds for every positive long-tailed random variable (via the
  layer-cake representation of `E[min(X, t)]`) without needing a continuous PDF or existence of
  `lim_{t → ∞} r(t)` and `lim_{t → ∞} t² f(t)`. The paper's auxiliary steps (`Q' = 1 / (f ∘ Q)`,
  `lim_{t → ∞} t² f(t) = 0`, and `(R(p, X) - p)' → +∞`) are also formalized individually.
- **Well-definedness of the hazard rate on `(0, ∞)`**: In Lemma `` and
  its Appendix restatement, the hazard rate `r(t) = f(t) / (1 - F(t))` is treated as a function
  on `ℝ⁺`, which requires `1 - F(t) > 0` for all `t > 0` (infinite right endpoint); we state
  this domain condition explicitly (`∀ t > 0, cdf μ t < 1`) to guard division in Lean.
