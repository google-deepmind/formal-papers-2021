# Dimension-Free Anticoncentration Bounds for Gaussian Order Statistics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Damian Kozbur's preprint *"Dimension-Free Anticoncentration Bounds for Gaussian Order Statistics with Discussion of Applications to Multiple Testing"* (`arXiv:2107.10766`, 2021-07-22), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom or external axioms.

## Source & Attribution

- **Title**: *Dimension-Free Anticoncentration Bounds for Gaussian Order Statistics with Discussion of Applications to Multiple Testing*
- **Author(s)**: Damian Kozbur
- **Copyright**: Copyright © 2021 Damian Kozbur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.10766 (`arXiv:2107.10766v1`, 2021-07-22); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Fidelity

This formalization covers all formal mathematical constructions, lemmas, theorems, and multiple-testing bounds in the compiled source `Anticoncentration_kmax.tex` (lines 274–470, strictly preceding `\end{document}` at line 481):

1. **Theorem 1 and Lemma 1 (Anticoncentration for `Statistics.descOrderStat`)**:
   - Construction of the randomized tie-breaking surrogate `kTildeMax` over uniform permutations of maximizing `k`-subsets and indices (`OrderStatTieSpace`, `tieMeasure`, `randomArgmaxSet`, `randomArgmaxIndex`, `kTildeMax`), the coupling lower bound `P(kTildeMax(X) = Statistics.descOrderStat X k) ≥ 1 / k` (`coupling_kTildeMax_eq_descOrderStat_ge`), and the level-set inequality `P(Statistics.descOrderStat X k ∈ B) ≤ k P(kTildeMax(X) ∈ B)` (`coupling_descOrderStat_mem_le_mul_kTildeMax`).
   - Residual projection `V_{jl} = X_l - cov[X_l, X_j] X_j` (`gaussianResidual`), independence between `X_j` and `V_j` (`indepFun_eval_gaussianResidual`), monotone slice inclusion weights `gaussianOrderStatSliceWeight`, and Lemma 1's absolute continuity, `HasPDF`, and centered density factorization `kTildeMaxDensity P X k y = φ(y) kTildeMaxWeightSum P X k y` with monotone `kTildeMaxWeightSum`.
   - Reciprocal Mills' ratio bound `(millsRatio u)⁻¹ < 1 + max u 0` (`inv_millsRatio_lt_one_add_max`), Gaussian $\ell^\infty$ centering inequality `E[‖X - E[X]‖] ≤ E[‖X‖]` (`integral_norm_sub_mean_le_integral_norm`), and Theorem 1's dimension-free interval anticoncentration bound `2 ε k (1 + E[‖X‖])` (proved both for `multivariateGaussian 0 S` via `theorem1_multivariateGaussian` and for centered/general `HasGaussianLaw` vectors with unit marginal variances via `theorem1_centered` and `anticoncentration_descOrderStat_of_variance_eq_one`, under `1 ≤ k ≤ p` and `0 ≤ ε`).
2. **Multiple Testing with Romano–Wolf Step-Down and Empirical Bootstrap**:
   - Real sample space `Fin n → ι → ℝ` (`1 ≤ n`) with i.i.d. jointly Gaussian observations `U_1, ..., U_n` having unit marginal variances and unknown mean `μ`, one-sided null family `meanNonposNull` ($H_{0j} : \mu_j \le 0$), sample test statistics `sampleTestStat` ($T_j = n^{-1/2} \sum_i U_{ij}$), centered empirical bootstrap statistics `bootstrapTestStat` ($T_j^*$), conditional $(1 - \alpha)$-quantile critical values `bootstrapCriticalValue` ($\hat c_K(1-\alpha, k)$), and Romano–Wolf (2007) Algorithm 2.1 step-down rejection set `rejectionSet`.
   - Subset monotonicity of `bootstrapCriticalValue`, covariance equality between `sampleTestStat` and `U_0`, exact centered law equivalence yielding `E[‖T_I - E[T_I]‖] ≤ E[‖U_0‖]` even when true nulls have negative means $\mu_j \le 0$, and the finite-sample bound `kFWER ≤ α + 2 k γ (1 + E[‖U_0‖]) + δ`.
3. **Compiled-Source Discrepancies and Repairs**:
   - Five statement discrepancies in the compiled preprint (at lines 385, 392, 425, 449/453–454, and 459) are accompanied by compiling Gaussian/bootstrap counterexamples and proved repaired theorems in `Papers/arxiv_2107_10766/Errata.lean` (items 1–4) and `Papers/arxiv_2107_10766/ErrataKolmogorov.lean` (item 5), detailed in [Formalization Notes](#formalization-notes).
4. **Additional Remarks and Informal Prose Comparisons**:
   - Speculative future-research commentary in the *Additional remarks* section (lines 464–470: smooth Gaussian processes on $\bigsqcup_{j=1}^p [0,1]_j$, comparison with empirical-process Lemma 2.3.1 of van der Vaart–Wellner, and non-Gaussian CLT/interpolation extensions) and informal prose comparisons (Nazarov's dimension-dependent bound at line 345; heterogeneous variances $\sigma_j^2$ at line 349) are informal commentary rather than formal theorem claims.

## Module Architecture & Source Correspondence

| Module | Mathematical Content | Source Correspondence (`Anticoncentration_kmax.tex`) |
| :--- | :--- | :--- |
| [Papers/arxiv_2107_10766.lean](Papers/arxiv_2107_10766/) | Top-level umbrella module re-exporting all paper modules | Full paper |
| [Anticoncentration.lean](Papers/arxiv_2107_10766/Anticoncentration.lean) | `kTildeMax` surrogate, coupling bounds, residual independence, Lemma 1 factorization, Mills' ratio steps, Theorem 1 (`multivariateGaussian` & `HasGaussianLaw`), `Fin 3` rank-2 witness | Abstract, Introduction, Theorem 1, Lemma 1, proofs (lines 298–410) |
| [MultipleTesting.lean](Papers/arxiv_2107_10766/MultipleTesting.lean) | `meanNonposNull`, `sampleTestStat`, `bootstrapTestStat`, `bootstrapCriticalValue`, Romano–Wolf `rejectionSet`, `prob_descOrderStat_ge_bootstrapCriticalValue_le`, `kFWER_rejectionSet_bound`, `Fin 2` correlated witness | Multiple testing discussion (lines 414–459) |
| [Errata.lean](Papers/arxiv_2107_10766/Errata.lean) | Counterexamples and repaired statements for discrepancies 1–4 | Lines 385, 392, 425, 449, 453–454 |
| [ErrataKolmogorov.lean](Papers/arxiv_2107_10766/ErrataKolmogorov.lean) | Counterexample and repaired quantile, exceedance, and `k-FWER` theorems for discrepancy 5 | Line 459 |

Reusable general infrastructure developed alongside this formalization resides in:
- `PaperLib.Probability.Gaussian.OrderStat.{Defs, TieBreaking, Density, Anticoncentration}`: counting/measurability characterizations for `Statistics.descOrderStat`, maximizing `k`-subsets (`kSubsetArgmax`) and `tieInclusionWeight`, tie-breaking randomization `kTildeMax`, residual projection `gaussianResidual`, monotone slice weights `gaussianOrderStatSliceWeight`, Lebesgue `HasPDF` presentation, reciprocal Mills' ratio envelope (`inv_millsRatio_lt_one_add_max`), and Gaussian supremum-norm `‖·‖` centering (`integral_norm_sub_mean_le_integral_norm`).
- `PaperLib.Statistics.MultipleTesting.RomanoWolf`: generalized familywise error rate `kFWER`, `Statistics.descOrderStat` subtype counting/measurability/quantile-monotonicity bridges, and Romano–Wolf (2007) Algorithm 2.1 and Theorem 2.1.

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2107_10766'
lake exe axioms --module 'Papers.arxiv_2107_10766'
```

## Formalization Notes

All references below are to the compiled LaTeX source `Anticoncentration_kmax.tex` (Damian Kozbur, *"Dimension-Free Anticoncentration Bounds for Gaussian Order Statistics with Discussion of Applications to Multiple Testing"*, `arXiv:2107.10766`, publication date 2021-07-22), strictly before `\end{document}` (line 481). Counterexamples and repaired statements are formalized in Lean 4 in [`Errata.lean`](Papers/arxiv_2107_10766/Errata.lean) (items 1–4) and [`ErrataKolmogorov.lean`](Papers/arxiv_2107_10766/ErrataKolmogorov.lean) (item 5) under `namespace Papers.arxiv_2107_10766`.

---

### 1. Marginal Domination Inequality in the Proof of Lemma 1 (Line 385)

- **Source location**: `Anticoncentration_kmax.tex`, Proof of Lemma 1, line 385.
- **Compiled statement**: *"Absolute continuity follows from $\Pr(k\text{-}\widetilde{\max}(X) \in B) \le k \Pr(X_j \in B)$ for any $j$ and Borel set $B$."*
- **Discrepancy**: Choosing a single coordinate $j$ fails to control the probability of $k\text{-}\widetilde{\max}(X)$, even when $k = 1$ and the coordinates are independent standard normal. For $p = 2$, $k = 1$, $X \sim \mathcal{N}(0, I_2)$, $j = 0$, and $B = [0, \infty)$, we have $k\text{-}\widetilde{\max}(X) = \max(X_0, X_1)$ identically, so $\Pr(k\text{-}\widetilde{\max}(X) \in [0, \infty)) = 3/4 > 1/2 = 1 \cdot \Pr(X_0 \in [0, \infty))$.
- **Lean counterexample**: `erratum1_counterexample` (`Papers/arxiv_2107_10766/Errata.lean`).
- **Repaired statement**: Summing over all $p$ coordinates gives the valid marginal upper bounds $\Pr(k\text{-}\widetilde{\max}(X) \in B) \le k^{-1} \sum_{j=1}^p \Pr(X_j \in B)$ (`erratum1_repaired_sum_inv`) and $\Pr(k\text{-}\widetilde{\max}(X) \in B) \le \sum_{j=1}^p \Pr(X_j \in B)$ (`erratum1_repaired_sum`), which still immediately establish absolute continuity of $k\text{-}\widetilde{\max}(X)$ with respect to Lebesgue measure.

---

### 2. Unadjusted Tie Indicator in Slice Representation (Line 392)

- **Source location**: `Anticoncentration_kmax.tex`, Proof of Lemma 1, line 392.
- **Compiled statement**: *"note $\Pr(j \in A^* \mid X_j = y) = \Pr(\min_{l \in A}(X_l) \le X_j \text{ for all } A \subseteq \{1,\dots,p\}, |A|=k \mid X_j = y)$."*
- **Discrepancy**: The standing assumptions explicitly allow arbitrary covariance structure $\Sigma$ with unit diagonal (including singular covariances where ties among coordinates occur with positive probability). On the perfectly correlated Gaussian vector $X = (Z, Z)$ with $Z \sim \mathcal{N}(0, 1)$, $p = 2$, $k = 1$, and $j = 0$, the condition $\min_{l \in A} X_l \le X_0$ holds identically for every $1$-element subset $A$ at every slice $X_0 = y$ (probability $1$), whereas $A^*$ selects uniformly among maximizing subsets $\{\{0\}, \{1\}\}$, giving conditional inclusion probability $\Pr(0 \in A^* \mid X_0 = y) = 1/2$ for every $y \in \mathbb{R}$ (and unconditionally $1/2 \ne 1$).
- **Lean counterexample**: `erratum2_counterexample` (`Papers/arxiv_2107_10766/Errata.lean`).
- **Repaired statement**: Replacing the indicator by the combinatorial tie-inclusion fraction `tieInclusionWeight k x j` yields the exact slice weight `gaussianOrderStatSliceWeight P X k j y`, which takes values in $[0, 1]$, is monotone nondecreasing in $y$ (`monotone_gaussianOrderStatSliceWeight`), and satisfies the exact joint marginal integral identity `measureReal_mem_randomArgmaxSet_and_eval_mem_eq` (`erratum2_repaired`).

---

### 3. Direction of Inequality in the Definition of `k-FWER` (Line 425)

- **Source location**: `Anticoncentration_kmax.tex`, Discussion of multiple testing, line 425.
- **Compiled statement**: *"$k\text{-}\mathsf{FWER} = \Pr(H_{0j} \text{ rejected for at most } k \text{ true nulls } j)$."*
- **Discrepancy**: Under *"at most $k$ true nulls"* (`paperKFwerDef`), a trivial procedure that rejects no hypotheses (`R ≡ ∅`) produces $0 \le k$ false discoveries almost surely and therefore has $k\text{-}\mathsf{FWER} = 1$, exceeding any target level $\alpha \in (0, 1)$.
- **Lean counterexample**: `erratum3_counterexample` (`Papers/arxiv_2107_10766/Errata.lean`), demonstrated on i.i.d. $\mathcal{N}(0, I_2)$ observations with $n = 2$ and $k = 1$.
- **Repaired statement**: Using the standard definition *"at least $k$ true nulls"* (`Statistics.kFWER`), the empty rejection rule gives $k\text{-}\mathsf{FWER} = 0$ (`erratum3_repaired_empty`) and the Romano–Wolf bootstrap step-down rule satisfies the finite-sample control bound (`erratum3_repaired`).

---

### 4. Whole-Vector `Statistics.descOrderStat` vs. True-Null Subset `descOrderStat` and Citation Number (Lines 449, 453–454)

- **Source locations**: `Anticoncentration_kmax.tex`, lines 449 and 453–454.
- **Compiled statements**: Line 449 writes $\Pr(k\text{-}\max(T) \ge \hat{c}_I(1-\alpha, k)) \le \alpha + 2k\gamma(1 + \mathbb{E}[\|U\|_\infty]) + \delta$ over all $p$ coordinates rather than restricting to the true-null subset $I$. Line 453 cites *"Theorem 2.2 of Romano and Wolf (2007)"* instead of *"Theorem 2.1"* (the step-down $k\text{-}\mathsf{FWER}$ theorem already cited accurately at line 430).
- **Discrepancy**: When false null hypotheses have sufficiently large positive mean, the whole-vector order statistic $k\text{-}\max(T)$ (`Statistics.descOrderStat T k`) can exceed $\hat{c}_I(1-\alpha, k)$ with probability close to $1$ even when $\beta = 0$. Specifically, for $p = 2$, $n = 2$, $k = 1$, $\alpha = 1/2$, $\gamma = 1/100$, $\delta = 0$, and $U_i \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}((10, 0), I_2)$, the true null set is $I = \{1\}$, $\hat{c}_I(1/2, 1) = 0$ identically, $q_{1/2}(T_I) = 0$, so $\Pr(\beta \ge 1/100) = 0 \le \delta$, yet $\Pr(k\text{-}\max(T) \ge \hat{c}_I) > 4/5 > \alpha + 2k\gamma(1 + \mathbb{E}[\|U_0\|_\infty]) + \delta$.
- **Lean counterexample**: `erratum4_counterexample` (`Papers/arxiv_2107_10766/Errata.lean`).
- **Repaired statement**: Restricting to the true-null subset order statistic `Statistics.descOrderStat (fun j : I ↦ sampleTestStat n (U ω) j.1) k` recovers both the quantile exceedance bound `prob_descOrderStat_ge_bootstrapCriticalValue_le` (for $k \le |I|$) and the Romano–Wolf Theorem 2.1 `kFWER` bound `kFWER_rejectionSet_bound` (`erratum4_repaired`). (Note also that the weak-inequality exceedance bound requires $k \le |I|$ because `descOrderStat` on fewer than $k$ elements defaults to $0$, whereas `prob_descOrderStat_gt_bootstrapCriticalValue_le` and `kFWER` itself hold unconditionally without $k \le |I|$.)

---

### 5. Uniform Kolmogorov Closeness vs. Quantile Deviation (Line 459)

- **Source location**: `Anticoncentration_kmax.tex`, Discussion of multiple testing, line 459.
- **Compiled statement**: *"Note that $\Pr(\beta \ge \gamma) \le \delta$ is ... implied by $\Pr(\sup_{y \in \mathbb{R}} |\Pr(k\text{-}\max(T_j : j \in I) < y) - \Pr(k\text{-}\max(T_j^* : j \in I) < y \mid U_1, \dots, U_n)| < \gamma) \ge 1 - \delta$."*
- **Discrepancy**: Small uniform Kolmogorov distance between cumulative distribution functions controls differences in *probability levels*, not horizontal differences between *quantiles* at a fixed level $1 - \alpha$ (unless combined with an anticoncentration lower bound on the density or CDF slope, which goes the reverse direction). Take $n = 2$, $p = 1$, $k = 1$, $U_0, U_1 \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, 1)$, $\alpha = 1/10$, $\gamma = 3/5$, and $\delta = 0$. For every sample $u$, the two-point empirical bootstrap law of $T_0^*$ assigns masses $1/4, 1/2, 1/4$ to $\{-d, 0, d\}$, so the Kolmogorov distance to $\Phi$ is at most $1/2 < 3/5$ identically (holding with probability $1 \ge 1 - \delta$). Yet $q_{9/10}(T_0) > 1$, while whenever $U_0, U_1 \in [0, 1/2]$ (an event of strictly positive probability), $\hat{c}_{\{0\}}(9/10, 1) \le 2^{-1/2} \cdot \frac{1}{2} < 2/5$, giving $\beta = q_{9/10}(T_0) - \hat{c}_{\{0\}} \ge 3/5$ with positive probability $> 0 = \delta$.
- **Lean counterexample**: `erratum5_counterexample` (`Papers/arxiv_2107_10766/ErrataKolmogorov.lean`).
- **Repaired statement**: Uniform Kolmogorov distance $< \gamma$ outside a set of probability $\le \delta$ instead shifts the quantile level from $1 - \alpha$ to $1 - \alpha - \gamma$ (for $\alpha + \gamma < 1$), giving $\Pr(\hat{c}_I(1-\alpha, k) < q_{1-\alpha-\gamma}) \le \delta$ (`erratum5_repaired_quantile`), $\Pr(\hat{c}_I(1-\alpha, k) < k\text{-}\max(T_I)) \le \alpha + \gamma + \delta$ (`erratum5_repaired_exceedance`), and $k\text{-}\mathsf{FWER} \le \alpha + \gamma + \delta$ (`erratum5_repaired_kFWER`, all in `Papers/arxiv_2107_10766/ErrataKolmogorov.lean`).
