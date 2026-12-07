# Local and Uniform Moduli of Continuity of Chi-Square Processes (`arXiv:2106.00542`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory formalizes the theorems, lemmas, definitions, and remark of Marcus and Rosen's *Local and uniform moduli of continuity of chi--square processes* (`arXiv:2106.00542v1`, DOI `10.1214/22-ecp471`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with Lemma 2.2 (`lem-med` / `(medgen)` / `(2.65)` at `main.tex:536-556`) refuted under all standing hypotheses of Theorem 1.2 (`theo-2.1m`) (see [Formalization Notes](#formalization-notes)) and Theorem 1.2 proved unconditionally without invoking Lemma 2.2 so that no downstream paper theorem is omitted.

## Source & Attribution

- **Title**: *Local and uniform moduli of continuity of chi--square processes*
- **Author(s)**: Michael B. Marcus, Jay Rosen
- **Copyright**: Copyright © 2022 Michael B. Marcus, Jay Rosen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00542 (`arXiv:2106.00542v1`, 2021); DOI: https://doi.org/10.1214/22-ecp471; Electronic Communications in Probability (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2106_00542.lean`: Root export importing all ten submodules inside `namespace Papers.arxiv_2106_00542`.
- `Defs.lean`: Covariance kernel `covKernel`, chi-square processes `chiSquareProcess` (`(1.9mm)`), independent Gaussian copy families `AreIndependentCopiesOnIcc`, non-degenerate subintervals `IsNondegenerateInterval` with shrinking subinterval and finite overlapping cover lemmas, and `ContinuousMap` measurability for local and uniform modulus maps (`localModulusMap`, `realUniformModulusSup`, `uniformModulusMap`).
- `LocalModulus.lean`: Proof of Theorem 1.1 (`theo-1.3m`, `(rev.2qq)`) as `localModulus_chiSquare`, including `(c2.12)`/`(res)` (`tendsto_sqrt_gaussianIncrementVar_div`), covariance decay `(2.30mm)` (`tendsto_covKernel_sub_div`), symmetry `(rev.1wqb)` (`liminf_localModulus_eq_neg_one`), the direct `k = 1` proof `(rev.2ff)` (`localModulus_chiSquare_one`), quadratic remainder decay `(5.8mm)` (`tendsto_sum_sq_sub_div`), and path-space rotational invariance `(2.10mm)` (`projectedProcess_continuousMap_hasSameLaw`).
- `LocalModulusWitness.lean`: Infinite-dimensional Faber–Schauder dyadic tent Gaussian process inhabiting all hypotheses and conclusions of Theorem 1.1 at `k = 2` (`localModulus_chiSquare_nonvacuity`).
- `UniformModulusLemmas.lean`: Lemma 2.1 (`lem-G` / `(Gbound)`, `abs_remainderProcess_le`), the uniform normal-tail ratio lemma `(2.45mm)`/`(2.60nn)` without monotonicity hypotheses on `φ` (`tendsto_sup_sigma_div_phi_zero_of_rev1wqu`), and sharp conditional repairs of Lemma 2.2 (`borell_tis_sum_increment_sup_tail`, `borell_tis_sum_increment_sup_median_tail`, `lem_med_of_asymptotic_median`, `lem_med_of_median_small`).
- `UniformModulus.lean`: Unconditional proof of Theorem 1.2 (`theo-2.1m` / `(rev.2quu)`) as `uniformModulus_chiSquare` and `uniformModulus_chiSquare_eq_sSup_sqrt` without invoking Lemma 2.2.
- `Remark21.lean`: Proof of Remark 2.1 (`rem-2.1`) as `stationaryIncrements_entails_ovabs3`, deducing `(ovabs.3)` for centered continuous-path Gaussian processes with stationary increments comparable to a monotone function via Sudakov minoration and dominated convergence.
- `CounterexampleBase.lean`, `CounterexampleProcess.lean`, `CounterexampleModulus.lean`, `Counterexample.lean`: Multi-scale bipolar-wavelet Gaussian process `(P_ce, ceProcess, cePhi)` satisfying all hypotheses of Theorem 1.2, proving `lem_med_asymptotic_disproof`, `lem_med_literal_disproof`, and the infinite-dimensional `k = 2` non-vacuity witness `theo_2_1m_nonvacuity` for Theorem 1.2.

## Formalization Notes

This file records statement discrepancies observed during the Lean 4 formalization of Michael B. Marcus and Jay Rosen, *Local and uniform moduli of continuity of chi--square processes* (`arXiv:2106.00542v1`, DOI `10.1214/22-ecp471`).

### 1. Lemma 2.2 (`lem-med`, `(medgen)`, `(2.65)`, `main.tex:536-556`, `arXiv:2106.00542v1`)

### Source statement

For a centered continuous Gaussian process `η` on `[0, 1]` satisfying the standing hypotheses of Theorem 1.2 (`theo-2.1m`), independent copies `η_1, …, η_k`, a subinterval `Δ ⊆ [0, 1]` with `d ∈ Δ`, and `C > 0`, Lemma 2.2 asserts
```math
P\Bigl(\sum_{i=1}^{k} \sup_{u \in \Delta} |\eta_i(u) - \eta_i(d)| \ge k ((1 + 2C) \widetilde{\sigma}^2(|\Delta|) \log(1 / |\Delta|))^{1/2}\Bigr) \le 2k |\Delta|^C, \qquad (\text{medgen})
```
deriving `(medgen1)` from Borell–TIS concentration (`(2.64)`) together with the claim
```math
\mathbf{a} = o\bigl(\widetilde{\sigma}^2(|\Delta|) \log(1 / |\Delta|)\bigr)^{1/2} \qquad (2.65)
```
cited from Marcus–Rosen (2006), `(7.113)`, where `\mathbf{a}` denotes the median of `\sup_{u \in \Delta} (\eta_1(u) - \eta_1(d))`.

### Discrepancy and mathematical mechanism

In Marcus–Rosen (2006), `(7.113)` applies under stationary-type global entropy / Dudley bounds; it need not hold for arbitrary centered continuous Gaussian processes satisfying only the standing hypotheses of Theorem 1.2 (`inf_{t ∈ [0, 1]} U(t, t) > 0`, `\lim_{x → 0} \widetilde{\sigma}^2(x) \log(1/x) = 0`, and uniform modulus `(rev.1wqu)`). Specifically, at dyadic scales `L_m = 2^{-A_{m+1}} → 0`, a Gaussian process can concentrate `N_m = 2^{A_{m+1} + M_{m+1}}` nearly independent wavelet bumps inside `[0, L_m]` with `M_{m+1} = (m + 3)^2 A_{m+1}`. Because the log-cardinality `\log N_m ≈ (m + 3)^2 \log(1/L_m)` grows much faster than `\log(1/L_m)`, the median on `[0, L_m]` satisfies
`\mathbf{a} ≥ \tfrac{1}{4} \gamma_m` whereas `\widetilde{\sigma}(L_m) \sqrt{\log(1/L_m)} = O(\gamma_m / (m + 3))`.

### Formal counterexample and conditional repairs (standard Lean axioms)

1. **Counterexample process** (`CounterexampleBase.lean`–`Counterexample.lean`, specifically `CounterexampleBase.lean`, `CounterexampleProcess.lean`, `CounterexampleModulus.lean`, `Counterexample.lean`):
   `(P_ce, ceProcess, cePhi)` is constructed as an explicit infinite series of compactly supported bipolar dyadic wavelets weighted by independent standard normal random variables on `CEIdx = Unit ⊕ (Σ k : ℕ, Fin (ceCount k))`. It satisfies every standing and local hypothesis of Theorem 1.2:
   - centered continuous-path Gaussian process on `[0, 1]` (`ceProcess_isGaussianProcess`, `ceProcess_mean_zero`, `ceProcess_continuousOn`);
   - non-degenerate variance (`inf_{t ∈ [0, 1]} U(t, t) ≥ 1 > 0`, `1 ≤ covKernel ceProcess P_ce t t` on `[0, 1]`, `ceProcess_sInf_covKernel_pos`);
   - uniform increment entropy decay `σ̃²(x) log(1/x) → 0` (`ceProcess_ovabs3`);
   - exact uniform modulus `(rev.1wqu)` with limit `1` a.s. on every non-degenerate subinterval `Δ ⊆ [0, 1]` (`ceProcess_rev1wqu`).
2. **Standard-Lean-axioms refutation theorems**:
   - `Papers.arxiv_2106_00542.lem_med_asymptotic_disproof`: verifies all standing hypotheses of Theorem 1.2 for `(P_ce, ceProcess, cePhi)` and refutes the asymptotic median estimate `(2.65)`, showing that for every `c : ℝ` and `δ > 0` there is a non-degenerate subinterval `Δ = [0, L_m] ⊆ [0, 1]` with `0 < |Δ| < min δ 1` and `d = 0 ∈ Δ` where `c * √(σ̃²(|Δ|) log(1/|Δ|)) < a` for any median `a`.
   - `Papers.arxiv_2106_00542.lem_med_literal_disproof`: verifies all standing hypotheses of Theorem 1.2 together with `AreIndependentCopiesOnIcc P_ce 1 ceProcess (fun _ ↦ ceProcess)` and literally refutes the tail inequality `(medgen)` at `k = 1`, showing that for every `C > 0` and `δ > 0` there exists `Δ = [0, L_m]` with `|Δ| < δ` where `2 * 1 * |Δ|^C < P_ce(...)`.
3. **Sharp conditional repairs (`UniformModulusLemmas.lean`)**:
   - `borell_tis_sum_increment_sup_tail`: unconditional Borell–TIS concentration bound around the mean `𝔼[M_1]` with strict inequality (`<`) to guard the degenerate `σ_Δ = 0` case.
   - `borell_tis_sum_increment_sup_median_tail`: mean-to-median replacement via symmetry and the mean–median inequality on `closure Δ`.
   - `lem_med_of_asymptotic_median` and `lem_med_of_median_small`: recover the literal `(medgen)` conclusion under explicit smallness hypotheses on the median `m_1`.
4. **Effect on downstream results**:
   Downstream results not formalized: None. Although the source proof of Theorem 1.2 (`theo-2.1m`, `main.tex:483-511`) applies `(2.67mm)` from `lem-med`, Theorem 1.2 itself remains true and is proved unconditionally under standard Lean axioms in `Papers.arxiv_2106_00542.uniformModulus_chiSquare` and `Papers.arxiv_2106_00542.uniformModulus_chiSquare_eq_sSup_sqrt` (`UniformModulus.lean`), bypassing Lemma 2.2 via `borell_tis_sum_increment_sup_tail` (Borell–TIS concentration) together with sample-path uniform continuity of `η` on `[0, 1]` on shrinking subintervals and finite overlapping covers. Consequently, no downstream theorem of the paper is omitted.

### 2. Minor Notational Notes

- **Remark 2.1 (`rem-2.1`, `main.tex:206, 561, 567`, `arXiv:2106.00542v1`)**:
  1. At `main.tex:206, 567`, the source text literally writes that `\widetilde{\sigma}^2(x)` is asymptotic to an increasing function at `0`. Because `\widetilde{\sigma}^2(x) = \sup_{|u - v| \le x} \sigma^2(u, v)` is already nondecreasing in `x`, that literal condition would be vacuous and fails `(ovabs.3)` for lacunary continuous stationary Gaussian processes. `Papers.arxiv_2106_00542.stationaryIncrements_entails_ovabs3` (`Remark21.lean`) repairs this hypothesis to two-sided comparability of the stationary increment variance `\sigma^2(x)` (`ψ`) itself to a monotone nondecreasing function `g` on `(0, δ₀]` (generalizing asymptotic equivalence to two-sided comparability).
  2. At `main.tex:561`, the displayed rearrangement formula writes `\mu(s : \sigma^2(x) \le x)` where the variable of the set comprehension is `s` (`\sigma^2(s) \le x`). `Papers.arxiv_2106_00542.stationaryIncrements_entails_ovabs3` proves the mathematical claim of Remark 2.1 directly via finite Sudakov minoration and dominated convergence without relying on that display typo.
- **Proof of Theorem 1.2 (`main.tex:493, 503`, `arXiv:2106.00542v1`)**: In the upper-bound display `(2.68pp)` on `\Delta_{m,n}` (`main.tex:503`), the third term omits a factor of `2` compared against the lower-bound display `(2.68mm)` (`main.tex:493`); `UniformModulus.lean` proves both one-sided bounds consistently with matching `2 * ∑ i, sup |η_i u - η_i d|` remainder estimates.
