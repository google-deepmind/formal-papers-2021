# Formalization of `arXiv:2108.12180v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. Imomov and A. Meyliyev, *On application of slowly varying functions with remainder in the theory of Markov branching processes with mean one and infinite variance* (`arXiv:2108.12180v1`, DOI `10.37863/umzh.v73i8.684`, *Ukrain. Math. J.*, Vol. 73, no. 8, 2021, pp. 1056–1066).

All compiled definitions, lemmas, propositions, theorems, and corollaries in `main.tex` are formalized inside `namespace Papers.arxiv_2108_12180` on canonical continuous-time Markov branching semigroup and Markov $Q$-process carriers (`PaperLib.Probability.BranchingProcess.*`), Karamata regular-variation and Hardy–Littlewood–Karamata Tauberian theory (`PaperLib.Analysis.Asymptotics.*`), stable subordinators (`PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator`), and Esseen's two-measure smoothing inequality (`PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing`).

## Source & Attribution

- **Title**: *On application of slowly varying functions with remainder in the theory of Markov branching processes with mean one and infinite variance*
- **Author(s)**: A. Imomov, A. Meyliyev
- **Copyright**: © 2019 Imomov A.A and Meyliyev A.Kh.
- **Source**: https://arxiv.org/abs/2108.12180 (`arXiv:2108.12180v1`); DOI: https://doi.org/10.37863/umzh.v73i8.684; *Ukrain. Math. J.*, Vol. 73, no. 8, 2021, pp. 1056–1066
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Reusable `PaperLib` Foundations
- `PaperLib/Probability/BranchingProcess/ContinuousTime.lean` — Continuous-time Markov branching semigroups `IsMarkovBranchingSemigroup`, critical branching intensity `IsCriticalBranchingIntensity`, infinitesimal PGF/CPGF, survival PGF $R(t; s)$, survival probability $q(t)$, backward and forward Kolmogorov ODEs, Gronwall uniqueness, and $P_{11}(t) = f(1 - q(t))/a_0$.
- `PaperLib/Probability/BranchingProcess/FractionalIntensity.lean` — Explicit critical fractional-binomial and two-term fractional branching intensities with closed-form infinitesimal generating functions.
- `PaperLib/Probability/BranchingProcess/Existence.lean` — Construction of continuous-time Markov branching semigroups for general critical branching intensities (`exists_isMarkovBranchingSemigroup_of_critical`) and explicit fractional intensities.
- `PaperLib/Probability/BranchingProcess/MarkovQProcess.lean` — Continuous-time Markov $Q$-process transition measures `mbpQProcessMeasure`, generating functions $G_i(t; s) = F(t; s)^{i-1} G(t; s)$ and $G(t; s) = s f(F(t; s))/f(s)$, conditioned survival limit, and invariant measure generating functions $\sum \pi_j s^j = s/f(s)$ and $\sum \mu_j s^j = \int_0^s f(u)^{-1}\,du$.

### Paper Modules (`Papers/arxiv_2108_12180/`)
- `Papers/arxiv_2108_12180/Defs.lean` — Basic assumptions `[f_\nu]` (`HasSlowlyVaryingPGF`) and `[\Lambda_\delta]` (`HasRemainderRepresentation`), slow-variation remainder `(1.9)`, Karamata representation `(1.10)`, remainder estimate `(1.11)`, canonical specification `(1.12)` ($\delta = \Lambda$), unnumbered Remark in Section 1.3, Karamata scaling $\mathcal{N}(t)$, drift integrals $\mho(t; s)$ and $\mho(t)$, invariant PGF $\pi(s)$, normalized $Q$-process CDF $D(t; x)$, limiting Laplace transform $\Psi(\theta)$, and limiting measure/CDF $D(x)$.
- `Papers/arxiv_2108_12180/PakesAndLemmaOne.lean` — Pakes' relation `(1.6)` ($1/R(t; s) = U(t + V(1/(1-s)))$, $q(t) = 1/U(t)$) and Lemma 1 (`(1.7)`–`(1.8)`).
- `Papers/arxiv_2108_12180/RemainderAndLemmas.lean` — Logarithmic slope bound `(1.11)`, Lemma 2 (`(2.1)`–`(2.2)`), and Lemma 3 (`(2.7)`).
- `Papers/arxiv_2108_12180/SurvivalAndQProcess.lean` — Theorem 1 (`(1.13)`–`(1.14)`), Theorem 2 (`(1.15)`–`(1.16)`), Theorem 3 (`(1.20)`–`(1.22)`), and the Feller power-series Tauberian asymptotic $\sum_{j=1}^n \pi_j \sim n^{1+\nu} \mathcal{L}_\pi(n) / \Gamma(2 + \nu)$.
- `Papers/arxiv_2108_12180/ComplexBackwardODE.lean` — Distribution `scaledMQPMeasure P t` of $q(t) W(t)$, characteristic function formula via `mbpQProcessCPGF`, complex continuation of $f_{\mathbb{C}}$ on the closed unit disk under `(1.12)`, complex backward ODE, and logarithmic bound on `complexSecondOrderDrift`.
- `Papers/arxiv_2108_12180/LimitDistribution.lean` — Density, probability-measure proof, global Lipschitz regularity, Laplace transform $\int_0^\infty e^{-\theta x}\,dD(x) = (1 + \theta^\nu)^{-(1 + 1/\nu)}$, and characteristic function $(1 + (-iu)^\nu)^{-(1 + 1/\nu)}$ of the limiting law `limitMeasure ν`.
- `Papers/arxiv_2108_12180/LaplaceAsymptotics.lean` — Theorem 4 (`(3.13)` and sharp uniform `(1.23)`): pointwise Laplace transform expansion for every $\theta > 0$ and exact supremum asymptotic $\sup_{\theta > 0} \Delta(t; \theta) / ((\ln t)/t) \to (1 + \nu)^{2 + 1/\nu} / (\nu^2 (1 + 2\nu)^{2 + 1/\nu})$.
- `Papers/arxiv_2108_12180/BerryEsseen.lean` — Corollary 1 (`(1.24)`): global uniform Kolmogorov distance rate $|D(t; x) - D(x)| \le C (\ln t)/t$, supremum bound $\sup_{x \in (0, \infty)} |D(t; x) - D(x)| = \mathcal{O}((\ln t)/t)$, and pointwise convergence $D(t; x) \to D(x)$ via Esseen's smoothing inequality.
- `Papers/arxiv_2108_12180/ExamplesAndErrata.lean` — Non-vacuity domain witnesses on genuine critical Markov branching semigroups for `[f_\nu]`/`[\Lambda_\delta]` with $\delta \equiv 0$, nontrivial $\delta \ne 0$, and the exact `(1.12)` specification $\delta = \Lambda$, together with formal counterexamples for the two minor statement discrepancies noted below.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2108_12180.*`) |
| --- | --- |
| Condition `(1.5)` / `[f_\nu]` (`L139, L203`) | `HasSlowlyVaryingPGF` |
| Basic assumptions `[f_\nu]`, `[\Lambda_\delta]` (`L203–L215`) | `HasRemainderRepresentation` |
| Karamata representation `(1.10)` (`L241`) | `HasRemainderRepresentation.L_eq_a_zero_mul_exp_integral`, `isKaramataRepresentation_L` |
| Remainder bounds `(1.9)`, `(1.11)`, unnumbered Remark in Section 1.3 (`L221–L297`) | `HasRemainderRepresentation.svRemainder_isBigO_delta`, `svLogSlope_isBigO_svRemainder`, `svRemainder_isBigO_of_delta_eq` |
| Pakes relation `(1.6)` (`L147–L156`) | `HasSlowlyVaryingPGF.one_div_mbpSurvivalPGF_eq_pakesU`, `one_div_mbpSurvivalProb_eq_pakesU` |
| Lemma 1 (`(1.7)`–`(1.8)`, `L162–L183`) | `HasSlowlyVaryingPGF.mbpSurvivalPGF_eq_karamata_sub`, `tendsto_karamataNormFn_rpow_mul_L`, `tendsto_mbpKaramataRemainder`, `tsum_mbpInvariantCoeff_eq_integral` |
| Lemma 2 (`(2.1)`–`(2.2)`, `L451–L463`) | `HasRemainderRepresentation.one_div_lambdaFn_sub`, `one_div_lambdaFn_asymptotic_of_delta_eq` |
| Lemma 3 (`(2.7)`, `L509–L522`) | `HasRemainderRepresentation.L_one_div_sub_mul_asymptotic` |
| Theorem 1 (`(1.13)`–`(1.14)`, `L299–L316`) | `HasRemainderRepresentation.mbpSurvivalProb_asymptotic_general`, `mbpSurvivalProb_asymptotic_of_tendsto_abs_drift`, `mbpSurvivalProb_asymptotic_of_delta_eq` |
| Theorem 2 (`(1.15)`–`(1.16)`, `L318–L334`) | `HasRemainderRepresentation.mbp_real_one_one_asymptotic_general`, `mbp_real_one_one_asymptotic_of_tendsto_abs_drift`, `mbp_real_one_one_asymptotic_of_delta_eq` |
| Theorem 3 (`(1.20)`–`(1.22)`, `L377–L396`) | `HasRemainderRepresentation.tendsto_mbpQProcessPGF_scaled`, `mbpQProcessPGF_asymptotic_of_delta_eq`, `HasSlowlyVaryingPGF.invariantPGF_eq_one_sub_rpow_mul_invariantSV`, `tsum_mqpInvariantCoeff_mul_qProcess` |
| Power-series Tauberian consequence (`L398–L405`) | `HasSlowlyVaryingPGF.isEquivalent_sum_mqpInvariantCoeff` |
| Theorem 4 (`(1.23)` & `(3.13)`, `L419–L431, L746`) | `HasRemainderRepresentation.scaledMQPLaplace_asymptotic_of_delta_eq`, `sSup_laplaceAbsDiff_asymptotic_of_delta_eq` |
| Corollary 1 (`(1.24)`, `L436–L443`) | `HasRemainderRepresentation.sSup_scaledMQPCdf_sub_limitCdf_isBigO_of_delta_eq`, `exists_abs_scaledMQPCdf_sub_limitCdf_le_of_delta_eq`, `tendsto_scaledMQPCdf_of_delta_eq` |

## Formalization Notes

The following notes record two repairable statement discrepancies in `main.tex` (`arXiv:2108.12180v1`)—for each of which we prove an explicit counterexample on genuine critical Markov branching semigroups alongside the sharp corrected statement and all downstream results—as well as an explicit regularity hypothesis used in the general Section 1.2 remainder bounds:

1. **Theorems 1 and 2 (`(1.13)` at `main.tex:301–306` and `(1.15)` at `main.tex:320–325`, `arXiv:2108.12180v1`)**:
   - From `(3.1)` (`1/\Lambda(q(t)) = \nu t + a_0^{-1} + \mho(t)`), expanding $(1 + (\mho(t) + a_0^{-1})/(\nu t))^{-1/\nu}$ yields the general second-order numerator $\mho(t) + a_0^{-1}$ rather than $\mho(t)$ with remainder $o(\mho(t)/t)$.
   - **Counterexamples**: For the pure fractional-binomial critical MBP $f(s) = a_0 (1 - s)^{1 + \nu}$ ($0 < \nu < 1$, $a_0 > 0$), the Basic assumptions hold with $\delta \equiv 0$ and $\mho(t) \equiv 0$, yet `Papers.arxiv_2108_12180.erratum_theorem1_survival_asymptotic_counterexample` and `Papers.arxiv_2108_12180.erratum_theorem2_p11_asymptotic_counterexample` prove that the scaled relative deviations converge to $-a_0^{-1}/\nu^2 \ne 0$ and $-((1+\nu)/\nu^2)a_0^{-1} \ne 0$, respectively.
   - **Sharp repair**: `Papers.arxiv_2108_12180.HasRemainderRepresentation.mbpSurvivalProb_asymptotic_general` and `mbp_real_one_one_asymptotic_general` establish the exact formulas with $\mho(t) + a_0^{-1}$ under the Basic assumptions alone; `mbpSurvivalProb_asymptotic_of_tendsto_abs_drift` and `mbp_real_one_one_asymptotic_of_tendsto_abs_drift` recover the literal `(1.13)` and `(1.15)` statements whenever $|\mho(t)| \to \infty$ as $t \to \infty$ (and in particular `(1.14)` and `(1.16)` under `(1.12)` hold verbatim).

2. **Theorem 4 (`(1.23)` at `main.tex:426–430`, `arXiv:2108.12180v1`)**:
   - The proof's equation `(3.13)` (`main.tex:746`) correctly gives $\Delta(t; \theta) = \frac{\theta^\nu}{(1 + \theta^\nu)^{2 + 1/\nu}} \frac{1 + \nu}{\nu^3} \frac{\ln t}{t}(1 + o(1))$ for every $\theta > 0$ (`Papers.arxiv_2108_12180.HasRemainderRepresentation.scaledMQPLaplace_asymptotic_of_delta_eq`). Taking $\sup_{\theta \in (0, \infty)}$, the prefactor attains its maximum at $\theta^\nu = \nu/(1 + \nu)$ with value $\frac{(1 + \nu)^{2 + 1/\nu}}{\nu^2 (1 + 2\nu)^{2 + 1/\nu}}$, rather than $\frac{1 + \nu}{\nu^3}$ (which is only a strict upper bound).
   - **Counterexample / strict inequality**: `Papers.arxiv_2108_12180.sSup_laplaceErrorPrefactor_eq` and `Papers.arxiv_2108_12180.erratum_theorem4_prefactor_strict_ineq` prove that for every $0 < \nu < 1$, this sharp supremum is strictly less than $\frac{4}{27}\frac{1 + \nu}{\nu^3} < \frac{1 + \nu}{\nu^3}$.
   - **Sharp repair**: `Papers.arxiv_2108_12180.HasRemainderRepresentation.sSup_laplaceAbsDiff_asymptotic_of_delta_eq` proves the exact limit $\sup_{\theta > 0} \Delta(t; \theta) / ((\ln t)/t) \to \frac{(1 + \nu)^{2 + 1/\nu}}{\nu^2 (1 + 2\nu)^{2 + 1/\nu}}$ as $t \to \infty$, and Corollary 1 (`(1.24)`, `Papers.arxiv_2108_12180.HasRemainderRepresentation.sSup_scaledMQPCdf_sub_limitCdf_isBigO_of_delta_eq`) holds verbatim.

3. **Section 1.2 remainder bounds (`(1.11)` and $\varrho(x) = \mathcal{O}(\delta(1/x))$ at `main.tex:241–273`, `arXiv:2108.12180v1`)**:
   - While the Karamata representation `(1.10)` holds verbatim under the Basic assumptions (`Papers.arxiv_2108_12180.HasRemainderRepresentation.L_eq_a_zero_mul_exp_integral`, `isKaramataRepresentation_L`), for a general continuous function $\delta(y) \to 0$ (which may oscillate or vanish along a sequence) the unguarded remainder bounds $\varrho(x) = \mathcal{O}(\delta(1/x))$ and $\varepsilon(x) = \mathcal{O}(\varrho(x))$ `(1.11)` do not hold unconditionally (and $\varrho \equiv 0$ when $\lambda = 1$).
   - Accordingly, `Papers.arxiv_2108_12180.HasRemainderRepresentation.svRemainder_isBigO_delta` and `svLogSlope_isBigO_svRemainder` explicitly include the local domination hypothesis `hdom` (together with `lam ≠ 1` in `svLogSlope_isBigO_svRemainder`). In the paper's main `(1.12)` specification ($\delta = \Lambda$), `Papers.arxiv_2108_12180.HasRemainderRepresentation.svRemainder_isBigO_of_delta_eq` proves the unnumbered Remark in Section 1.3 ($\varrho(x) = \mathcal{O}(\mathcal{L}(x)/x^\nu)$) with no extra domination hypothesis.
