# Convergence Rate of Peng's Law of Large Numbers Under Sublinear Expectations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Mingshang Hu, Xiaojuan Li, and Xinpeng Li, *"A note on the convergence rate of Peng's law of large numbers under sublinear expectations"* (`arXiv:2107.02465v1`, 2021-07-06) inside `namespace Papers.arxiv_2107_02465`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### Remark 3.1, Second Display — Statement Discrepancy & Repair

- **Source location**: `main.tex`, Section 3, Remark 3.1, lines 675–684 (`arXiv:2107.02465v1`, 2021-07-06).

#### Summary of the Discrepancy

Under the standing assumptions of Corollary 3.1 — namely, `{X_i}_{i=1}^∞` is an independent and identically distributed sequence on a complete sublinear expectation space `(Ω, ℋ, 𝔼̂)` with `μ̄ = 𝔼̂[X_1]`, `μ̲ = -𝔼̂[-X_1]`, and `𝔼̂[|X_1|^2] < ∞`, where `σ̄^2 := sup_{P ∈ 𝒫} E_P[(X̃_1 - E_P[X̃_1])^2]` — Remark 3.1 states two inequalities for `d_{[μ̲, μ̄]}(x) = inf_{y ∈ [μ̲, μ̄]} |x - y|` and `n ≥ 1`:

1. **First display (credal expectation bound, line 681)**:
   $$E_P\left[\left|d_{[\underline{\mu}, \overline{\mu}]}\left(\frac{S_n}{n}\right)\right|^2\right] \le \frac{1}{n^2} E_P\left[\left|\tilde{S}_n - \tilde{S}_n^P\right|^2\right] \le \frac{\overline{\sigma}^2}{n} \qquad \text{for every } P \in \mathcal{P}.$$
   This credal inequality holds as stated and is proved in `Papers.arxiv_2107_02465.remark_r1_credal_bound` (`Papers/arxiv_2107_02465/UpperVarianceRate.lean`).

2. **Second display (sublinear expectation bound, line 683)**:
   $$\hat{\mathbb{E}}\left[d_{[\underline{\mu}, \overline{\mu}]}^2\left(\frac{S_n}{n}\right)\right] \le \frac{\overline{\sigma}^2}{n}.$$
   As stated, this second inequality does not follow from the hypotheses of Corollary 3.1 alone without an additional quadratic uniform integrability condition (nor is `d_{[μ̲, μ̄]}^2(S_n / n)` guaranteed to belong to `ℋ` or satisfy `𝔼̂[φ(S_n)] = max_{P ∈ 𝒫} E_P[φ]` for quadratic functions `φ`). Specifically, Theorem 2.1 (Eq. (5)) extends the credal representation `𝔼̂[φ(X)] = max_{P ∈ 𝒫} E_P[φ]` from `C_{b,Lip}(ℝ^n)` to `C_{Lip}(ℝ^n)` (functions of at most linear growth) when `max_{1 ≤ i ≤ n} 𝔼̂[|X_i|^r] < ∞` for some `r > 1`; however, `x ↦ d_{[μ̲, μ̄]}^2((x_1 + … + x_n)/n)` has quadratic growth, so taking the supremum over `P ∈ 𝒫` in the first display does not control `𝔼̂[d_{[μ̲, μ̄]}^2(S_n / n)]` unless `|X_i|^2` is uniformly integrable under `𝔼̂` (or an explicit quadratic representation hypothesis `𝔼̂[X_1^2] = sup_{P ∈ 𝒫} E_P[X̃_1^2]` is imposed).

#### Formal Counterexample

In `Papers/arxiv_2107_02465/Counterexample.lean`, theorem `Papers.arxiv_2107_02465.exists_counterexample_remark_r1` constructs a complete sublinear expectation space `(Ω, ℋ, 𝔼̂)` on `Ω = (ℕ → Bool) ⊕ ℕ` defined by

$$\hat{\mathbb{E}}[Y] = \int_{\{0, 1\}^{\mathbb{N}}} Y(\mathrm{inl}\,\omega)\, d\mathbb{P}_{\mathrm{fair}}(\omega) + \limsup_{m \to \infty} \frac{\max(Y(\mathrm{inr}\,m), 0)}{(m + 1)^2}$$

and random variables `X_i(inl ω) = rad_i(ω) ∈ {-1, 1}`, `X_i(inr m) = m + 1`. This space and sequence satisfy every hypothesis of Corollary 3.1:
- `(Ω, ℋ, 𝔼̂)` is a complete sublinear expectation space (`isSublinearExpectationSpace_counterExpectSpace`, `isComplete_counterExpectSpace`);
- `{X_i}` is sequentially independent and identically distributed (`counterRV_isSeqIndependent`, `counterRV_identicallyDistributed`) with `μ̲ = μ̄ = 0`;
- `|X_i|^2 ∈ ℋ` with `𝔼̂[|X_0|^2] = 2 < ∞` (`counterRV_sq_mem`), and `σ̄^2 = 1` (`counterRV_credalUpperVariance`);

yet for every `n ≥ 1`, `d_{[0, 0]}^2(S_n / n) ∈ ℋ` and

$$\hat{\mathbb{E}}\left[d_{[0, 0]}^2\left(\frac{S_n}{n}\right)\right] = \frac{1}{n} + 1 > \frac{1}{n} = \frac{\overline{\sigma}^2}{n}.$$

#### Amended Statement

In `Papers/arxiv_2107_02465/UpperVarianceRate.lean`, theorem `Papers.arxiv_2107_02465.remark_r1_sublinear_bound_of_ui` proves that if in addition `{X_i}` satisfies Peng's quadratic uniform integrability condition

$$\lim_{\lambda \to +\infty} \hat{\mathbb{E}}\left[(|X_i|^2 - \lambda)^+\right] = 0 \qquad \text{for every } i,$$

then `d_{[μ̲, μ̄]}^2(S_n / n) ∈ ℋ` and `𝔼̂[d_{[μ̲, μ̄]}^2(S_n / n)] ≤ σ̄^2 / n` for all `n ≥ 1`.

### Explicit Completion and Domain Hypotheses

- **Norm-dominated saturation in `IsComplete` (`Papers/arxiv_2107_02465/Preliminaries.lean`)**: Because `‖X‖ = 𝔼̂[|X|]` is a seminorm on `Ω → ℝ` (nonzero polar-null functions may satisfy `𝔼̂[|Z|] = 0`), `IsComplete` explicitly conjoins sequential Cauchy completeness with closure under norm-dominated limits (`∀ ε > 0, ∃ U ∈ ℋ, Z ∈ ℋ, |U - Y| ≤ Z ∧ 𝔼̂[Z] < ε`). Both the Knightian witness (`isComplete_knightianSpace`) and the Remark 3.1 counterexample (`isComplete_counterExpectSpace`) satisfy both conditions.
- **Explicit sample-size and moment-membership guards**: Theorem 3.1, Corollary 3.1, and Remark 3.1 explicitly require `1 ≤ n` (preventing division by zero in `S_n / n`); Theorem 3.1 explicitly records `∀ i, |X_i|^{1+α} ∈ ℋ` (and `BddAbove` for `C_α < ∞`), while Corollary 3.1 and Remark 3.1 explicitly record `∀ i, |X_i|^2 ∈ ℋ` (recording membership of the second moment for all coordinates in `ℋ`).

## Source & Attribution

- **Title**: *A note on the convergence rate of Peng's law of large numbers under sublinear expectations*
- **Author(s)**: Mingshang Hu, Xiaojuan Li, Xinpeng Li
- **Copyright**: Copyright © 2021 Mingshang Hu, Xiaojuan Li, Xinpeng Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.02465 (`arXiv:2107.02465`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Results

All formalizable compiled definitions, equations, propositions, theorems, corollaries, and remarks in Sections 2 and 3 of `arXiv:2107.02465v1` are formalized and proved under standard Lean axioms, building on shared canonical infrastructure in `Mathlib` and `PaperLib`:

- **Shared `PaperLib` foundations**:
  - `PaperLib.Probability.SublinearExpectation.Basic` (`ProbabilityTheory.IsNonlinearExpectation`, `ProbabilityTheory.IsSublinearExpectation`, `ProbabilityTheory.lowerExpectation`)
  - `PaperLib.Probability.SublinearExpectation.Duality` (`ProbabilityTheory.dominatingExpectations`, `ProbabilityTheory.IsSublinearExpectation.exists_mem_dominatingExpectations_apply_eq`)
  - `PaperLib.Probability.Martingale.VonBahrEsseen` (`MeasureTheory.IsMartingaleDifference`, `MeasureTheory.IsMartingaleDifference.integral_abs_martingaleSum_rpow_le`, `ProbabilityTheory.iIndepFun.integral_abs_sum_rpow_le`)
- **Section 2 (`Preliminaries`)**:
  - Sublinear expectation spaces `(Ω, ℋ, 𝔼̂)` (`SublinearExpectationSpace`, `IsSublinearExpectationSpace`, Definition 2.1), completeness under the sublinear `L^1` norm `‖X‖ = 𝔼̂[|X|]` (`IsComplete`), identical distribution (`IdenticallyDistributed`, Definition 2.2), and sequential independence (`IsIndependentOf`, `IsSeqIndependent`, Definition 2.3).
  - Credal set `credalSet` (Eq. (3)), weak compactness (`isCompact_credalSet`), nonemptiness (`nonempty_credalSet`), and maximum attainment `𝔼̂[φ(X)] = max_{P ∈ 𝒫} E_P[φ]` on `C_{b,Lip}(ℝ^n)` (`expect_eq_max_integral_of_isBoundedLipschitz`, Eq. (4)) and on `C_{Lip}(ℝ^n)` under `r > 1` moment finiteness (`expect_eq_max_integral_of_isLipschitz`, Eq. (5), Theorem 2.1).
  - Coordinate random variables and filtration (`coordRV`, `coordProj`, `coordFiltration`, Eq. (6)) and conditional expectation interval bounds `-𝔼̂[-X_{j+1}] ≤ E_P[X̃_{j+1} | ℱ_j] ≤ 𝔼̂[X_{j+1}]` `P`-a.s. (`condExp_coordRV_mem_Icc`, `condExp_coordRV_zero_mem_Icc`, `condExp_coordRV_mem_Icc_of_seq`, Proposition 2.1, Eq. (7)).
- **Section 3 (`Main result`)**:
  - Martingale-difference von Bahr–Esseen moment bound (`integral_abs_sum_sub_condExp_rpow_le`, Eq. (8)) and `L^{1+α}` (`α ∈ (0, 1]`) convergence rate for Peng's law of large numbers (`convergence_rate_sublinear_lln`, Theorem 3.1).
  - Conditional variance comparison (`integral_sub_condExp_sq_le`, `integral_sub_condExp_sq_le_walley`, Eq. (9)), Walley and credal upper variances (`walleyUpperVariance`, `credalUpperVariance`, `credalUpperVariance_le_walleyUpperVariance`), and the `L^2` upper-variance convergence rate (`convergence_rate_sublinear_lln_sq`, `sup_convergence_rate_sublinear_lln_sq`, Corollary 3.1).
  - Remark 3.1: credal quadratic interval distance bound (`remark_r1_credal_bound`), repaired sublinear quadratic interval distance bound under Peng's quadratic uniform integrability condition (`remark_r1_sublinear_bound_of_ui`), and an explicit counterexample (`exists_counterexample_remark_r1`) showing that the second display of Remark 3.1 does not hold under the hypotheses of Corollary 3.1 alone without quadratic uniform integrability (see `## Formalization Notes`).
- **Joint non-vacuity witness**:
  - Concrete complete adaptive Knightian sublinear expectation space on `ℕ → Bool` (`knightianSpace`, `isSublinearExpectationSpace_knightianSpace`, `isComplete_knightianSpace`) carrying an i.i.d. Rademacher sequence `{rad i}` with `μ_lo = -1/2 < 1/2 = μ_hi`, `σ̄^2 = 1`, and quadratic uniform integrability (`exists_sublinearExpectation_witness`).

## Module Map & Source Correspondence

| Module | Source Reference | Key Public Declarations |
|:--- |:--- |:--- |
| `Preliminaries.lean` | Section 2, Definitions 2.1–2.3, Eq. (6) | `SublinearExpectationSpace`, `IsSublinearExpectationSpace`, `IsComplete`, `IdenticallyDistributed`, `IsIndependentOf`, `IsSeqIndependent`, `coordFiltration` |
| `Representation.lean` | Theorem 2.1, Eqs. (3)–(5) | `credalSet`, `isCompact_credalSet`, `nonempty_credalSet`, `expect_eq_max_integral_of_isBoundedLipschitz`, `expect_eq_max_integral_of_isLipschitz` |
| `ConditionalExpectation.lean` | Proposition 2.1, Eq. (7) | `condExp_coordRV_mem_Icc`, `condExp_coordRV_zero_mem_Icc`, `condExp_coordRV_mem_Icc_of_seq` |
| `ConvergenceRate.lean` | Section 3, Eq. (8), Theorem 3.1 | `intervalDist`, `walleyUpperVariance`, `credalUpperVariance`, `integral_abs_sum_sub_condExp_rpow_le`, `convergence_rate_sublinear_lln` |
| `UpperVarianceRate.lean` | Eq. (9), Corollary 3.1, Remark 3.1 | `integral_sub_condExp_sq_le`, `integral_sub_condExp_sq_le_walley`, `convergence_rate_sublinear_lln_sq`, `sup_convergence_rate_sublinear_lln_sq`, `remark_r1_credal_bound`, `remark_r1_sublinear_bound_of_ui` |
| `RademacherSpace.lean` | Section 3 (reference space) | `fairCoin`, `fairProd`, `boolBit`, `rad`, `fairFinSum`, `fairProd_limsup_eq_zero` |
| `KnightianSpace.lean` | Section 2 (concrete model) | `stepExpect`, `dpExpect`, `knightianSpace`, `isSublinearExpectationSpace_knightianSpace`, `isComplete_knightianSpace`, `knightianExpect_fin_eq_dpExpect` |
| `KnightianWitness.lean` | Theorem 3.1, Corollary 3.1, Remark 3.1 | `exists_sublinearExpectation_witness` |
| `Counterexample.lean` | Remark 3.1 (second display) | `exists_counterexample_remark_r1` |
