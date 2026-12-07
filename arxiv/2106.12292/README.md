# Dispersion Indices Based on Kerridge Inaccuracy and Kullback–Leibler Divergence

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Francesco Buono, Camilla Calì, and Maria Longobardi**, *Dispersion indices based on Kerridge inaccuracy and Kullback-Leibler divergence* (`arXiv:2106.12292v2`).

## Source & Attribution

- **Title**: *Dispersion indices based on Kerridge inaccuracy and Kullback-Leibler divergence*
- **Authors**: Francesco Buono, Camilla Calì, and Maria Longobardi
- **Copyright**: Copyright © 2021 Francesco Buono, Camilla Calì, and Maria Longobardi (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2106.12292 (`arXiv:2106.12292v2`; staged TeX source `Variance210915.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2106_12292.lean` and `Papers/arxiv_2106_12292/*.lean`) and companion documentation files (`README.md`) constitute an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, theorems, propositions, corollaries, and examples into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Sections 1–3**: Every definition, proposition, corollary, mathematical remark, and closed-form parametric example (Shannon differential entropy translation invariance, Kerridge inaccuracy $I(f; g)$, Kullback–Leibler divergence $K(f : g)$ and the decomposition $K(f : g) = I(f; g) - H(X)$, differential varentropy $\mathrm{Var}H(X)$, varinaccuracy $\mathrm{Var}I(f; g)$ and its identical-distribution reduction to $\mathrm{Var}H(X)$, exponential and uniform–power evaluations, affine invariance, strictly monotone transformation formulas, the zero-varinaccuracy uniformity characterization, Chebyshev lower bounds, survival/CDF specializations, upper-tail overflow vanishing in Examples 2.3–2.4, the KL dispersion index $\mathrm{Var}K(f : g)$, its covariance decomposition, positive-definiteness, non-symmetry / triangle-inequality counterexamples on power distributions, and unconditional intended-domain witnesses).
- **Section 4**: The standardized threshold preference score $(r - K)/\sqrt{\mathrm{Var}K}$, all three properties in Remark 4, the adaptive $r = 2 K(f : g_1)$ selection inequality $K(f : g_2) < (2 - \sqrt{\mathrm{Var}K(f : g_2)/\mathrm{Var}K(f : g_1)})\,K(f : g_1)$, discrete KL divergence and discrete $\mathrm{Var}K$ on finite probability spaces, and the discrete coin-tossing goodness-of-fit study in Example 4.1 (bridging the empirical, binomial, beta-binomial, and discrete uniform laws on `Fin 4`, proving unique maximum-likelihood optimality of $p = 0.55$ on Table 1, and verifying all six four-decimal values in Table 2 together with strict dominance orderings).
- **Empirical MATLAB `ksdensity` illustrations in Examples 4.2 and 4.3**: In Examples 4.2 and 4.3, the preprint estimates the data density $f$ numerically via MATLAB's `ksdensity` (and in Example 4.3 uses an external female-crab width sample cited from Murphy & Aha 1994 whose raw observations are not printed in the preprint). For these two empirical illustrations, `Defs.lean` and `KLDispersion.lean` formalize the exact candidate two-parameter Weibull and log-normal probability densities as supported Lebesgue densities on $(0, \infty)$ together with the standardized and adaptive mean–variance preference inequalities on the reported $(K, \mathrm{Var}K)$ summary values.

## Formalization Notes

- **Range-membership hypotheses in Corollaries 2.1 and 2.2**: In Section 2, Corollaries 2.1 and 2.2 specialize Proposition 2.4 to strictly decreasing or strictly increasing densities $g$ on a common support $S$ by inverting $g$ at the two exponential thresholds $e^{-\varepsilon - I(f; g)}$ and $e^{\varepsilon - I(f; g)}$. When the upper threshold $e^{\varepsilon - I(f; g)}$ exceeds $\sup_S g$ (the overflow regime that the authors analyze explicitly in Examples 2.3 and 2.4, where $\mathbb{P}(g(X) \ge e^{\varepsilon - I(f; g)}) = 0$), the inverse $g^{-1}$ is not defined at $e^{\varepsilon - I(f; g)}$ on $S$. Accordingly, the two-sided Lean formalizations `Papers.arxiv_2106_12292.varInaccuracy_ge_of_strictAntiOn` (Corollary 2.1) and `Papers.arxiv_2106_12292.varInaccuracy_ge_of_strictMonoOn` (Corollary 2.2) include the explicit range-membership hypotheses `Real.exp (-ε - inaccuracy f g) ∈ g '' S` and `Real.exp (ε - inaccuracy f g) ∈ g '' S` so that `Function.invFunOn g S` genuinely inverts $g$ on $S$. To cover the upper-tail overflow regime seamlessly, `ChebyshevBounds.lean` also provides the one-sided companions `varInaccuracy_ge_of_strictAntiOn_of_bddAbove` and `varInaccuracy_ge_of_strictMonoOn_of_bddAbove`, which require only `Real.exp (-ε - inaccuracy f g) ∈ g '' S` and directly yield the piecewise bounds in Examples 2.3 and 2.4.
- **Explicit regularity hypotheses and generalizations**: Standard implicit analytic assumptions from the paper—such as finite second moments (`MemLp ... 2`) for $\log g(X)$, $\log f(X)$, and $\log |\varphi'(X)|$, non-vanishing derivative `deriv φ x ≠ 0` in Proposition 2.2, and positive variances $0 < \mathrm{Var}K$ in the standardized criterion of Section 4—are stated explicitly as Lean hypotheses. In addition, Proposition 2.1 (`varInaccuracy_affine_of_hasLaw`) is proved for all $b \in \mathbb{R}$ on arbitrary measurable supports $S$, and Corollary 2.2 (`varInaccuracy_ge_of_strictMonoOn`) is proved for arbitrary measurable supports $S$ without requiring boundedness.
- **Axioms**: All proofs compile with zero `sorry`s using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

| Module | Paper Coverage (`Variance210915.tex`) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2106_12292/Defs.lean` | Section 1 (`lines 78–126`), Definition 2.1 & Remark 1 (`lines 133–152`), Definition 3.1 & Remark 2 (`lines 411–427`), Weibull & log-normal densities (`lines 584, 610`) | `densityMeasure`, `IsSupportedPDF`, canonical distribution bridges (`expMeasure`, `uniformMeasure`, `powerPDFReal`/`betaMeasure`, `weibull2PDFReal`/`weibullMeasure`, `logNormalMeasure`), `inaccuracy`, `klDensity`, `diffVarentropy`, `varInaccuracy`, `klDispersion`, identical-distribution reductions, `klDiv`/`llr` bridges, and $K(f : g) = I(f; g) - H(X)$ |
| `Papers/arxiv_2106_12292/Varinaccuracy.lean` | Section 2: Examples 2.1–2.2 (`lines 156–233`), Propositions 2.1–2.3 (`lines 237–289`) | Closed-form exponential and uniform–power evaluations, minimality and monotonicity analyses, affine invariance `varInaccuracy_affine_of_hasLaw`, strictly monotone transformation formula `varInaccuracy_monotone_of_hasLaw`, uniformity characterization `varInaccuracy_eq_zero_iff_isUniform`, and concrete intended-domain witnesses |
| `Papers/arxiv_2106_12292/ChebyshevBounds.lean` | Section 2: Chebyshev bound, Proposition 2.4, Corollaries 2.1–2.2, Examples 2.3–2.4 (`lines 291–406`) | Centered Chebyshev bound, `chebyshev_lower_bound_varInaccuracy`, strictly decreasing and strictly increasing survival/CDF corollaries (`varInaccuracy_ge_of_strictAntiOn`, `varInaccuracy_ge_of_strictMonoOn`), upper-tail overflow vanishing lemmas, and piecewise bounds for the exponential and uniform–power families |
| `Papers/arxiv_2106_12292/KLDispersion.lean` | Section 3: Propositions 3.1–3.2 & Remark 3 (`lines 431–478`); Section 4: criterion, Remarks 4–5, Examples 4.1–4.3 (`lines 482–630`) | Covariance decomposition of `klDispersion`, positive-definiteness `klDispersion_eq_zero_iff_map_eq`, exponential witness, power-law closed form and metric counterexamples, threshold and adaptive $r = 2 K_1$ preference rules, discrete `klDiv` & `relVarentropy` bridges, `Fin 4` MLE and Table 2 verification of Example 4.1, and candidate/criterion verifications for Examples 4.2–4.3 |
| `Papers/arxiv_2106_12292.lean` | Paper umbrella | Re-exports all four modules |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2106_12292
```
