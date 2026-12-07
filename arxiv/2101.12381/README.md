# Potential well in Poincaré recurrence (`arXiv:2101.12381v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Potential well in Poincaré recurrence*
- **Author(s)**: Miguel Abadi, Vitor G. de Amorim, Sandro Gallo
- **Copyright**: Copyright © 2021 Miguel Abadi, Vitor G. de Amorim, Sandro Gallo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.12381 (`arXiv:2101.12381v1`); DOI: https://doi.org/10.3390/e23030379; arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete Lean 4 formalization of the compiled results and proofs in `potential_well.tex` (`arXiv:2101.12381v1`), built inside `namespace Papers.arxiv_2101_12381` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.Probability.Ergodic.PhiPsiMixing` and `PaperLib.Probability.Ergodic.StationaryProcess`).

- **Repairs & Witnesses**: Where literal statements or intermediate steps in `arXiv:2101.12381v1` require refinement in edge cases (incomplete-grammar second-order returns, summable antitone tail rates, small-scale block independence, Remark 5 second-order return index, single-letter atomicity, and large-time threshold conditions), both the sharp repaired theorems and compiling witnesses are formalized and documented in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2101_12381.lean`](Papers/arxiv_2101_12381/): umbrella export module importing all submodules below.
- [`Setting.lean`](Papers/arxiv_2101_12381/Setting.lean): coordinate process `coordProcess`, suffix cylinders `wordSuffix`, second-order return sets (`escapingReturnSet`, `secondOrderReturnTime`) alongside the literal paper versions (`paperSecondOrderReturns`, `paperSecondOrderReturnTime`), mixing error terms (`psiError`, `phiError`), Lemma 5 (`abs_prod_sub_prod_le`, `abs_prod_sub_prod_le_max_pow`), and real-time hitting events `hittingTimeGtReal`.
- [`Errata.lean`](Papers/arxiv_2101_12381/Errata.lean): fair Bernoulli coin shift witness `fairCoinMeasure` and explicit witnesses for Notes 1–3 (`erratum1_omitted_escaping_short_return`, `erratum2_paperSecondOrderReturnTime_counterexample`, `erratum2_partition_step_counterexample`, `exists_summable_antitone_pos_not_eventually_le_inv_mul_log`).
- [`RecurrenceBounds.lean`](Papers/arxiv_2101_12381/RecurrenceBounds.lean): shortest-return upper bounds (Lemma 2), uniform decay of `μ.real A * τ(A)` and mixing error terms (Remark 2), and short-return bounds (Proposition 1).
- [`SurvivalApproximation.lean`](Papers/arxiv_2101_12381/SurvivalApproximation.lean): conditional-vs.-unconditional survival approximations (Proposition 2) under $\psi$-mixing and under $\phi$-mixing (repaired general bound, $n_A \le n + 1$, and complete grammar).
- [`BlockIndependence.lean`](Papers/arxiv_2101_12381/BlockIndependence.lean): Kac half-scale `kacHalfScale` / `kacHalfScaleNat`, Lemma 4 (`hittingTime_eq_succ_eq`), block-independence inequalities (Lemma 3, including conditional $\phi$-mixing), and the small-scale counterexample (`erratum4_lemfat_small_scale_counterexample`).
- [`BlockFactorization.lean`](Papers/arxiv_2101_12381/BlockFactorization.lean): additive block factorization estimates (Proposition 3(a)) for unconditional and conditional measures under $\psi$-mixing and $\phi$-mixing.
- [`BlockPowerFactorization.lean`](Papers/arxiv_2101_12381/BlockPowerFactorization.lean): power-telescoping block factorization estimates (Proposition 3(b)) for unconditional and conditional measures under $\psi$-mixing and $\phi$-mixing.
- [`SmallTimeApprox.lean`](Papers/arxiv_2101_12381/SmallTimeApprox.lean): threshold Eq. (22) (`hittingApproxThreshold`), Remark 1 finiteness, repaired error `repairedPhiError`, small-$t$ bounds of Theorem 1, Remark 4 small-$t$ constants, and Remark 5/6 sharpness (`secondOrderReturnTime_allTrue_fairCoinMeasure`, `remark5_fairCoinMeasure_sharpness`).
- [`IncompleteGrammarErratum.lean`](Papers/arxiv_2101_12381/IncompleteGrammarErratum.lean): stationary 100-dependent (width-101 block factor) finite-alphabet process `incompleteGrammarMeasure` witnessing the incomplete-grammar obstruction for literal Proposition 2 and literal Remark 4 (Theorem 1(2)), and verifying `repaired_phi_bounds_hold_incompleteGrammar`.
- [`UniformPositivity.lean`](Papers/arxiv_2101_12381/UniformPositivity.lean): Theorem 2(a)–(b), finite-alphabet $n \ge 1$ extension, joint `fairCoinMeasure` witness (`fairCoinMeasure_uniformPositivity_witness`), and the Dirac point-mass witness (`diracTrue_nonatomicity_counterexample`).
- [`LargeTimeApprox.lean`](Papers/arxiv_2101_12381/LargeTimeApprox.lean): large-$t$ exponential approximations, unified Theorem 1 (`theorem_1_psi`, `theorem_1_phi_of_secondOrderReturnTime_le`, `theorem_1_phi_completeGrammar`, `theorem_1_phi_repaired`, `theo_correct_*`) with explicit Remark 4 constants, and joint `fairCoinMeasure` witness (`fairCoinMeasure_theorem1_witness`).

## Source-to-Lean Correspondence

| Paper Item (`potential_well.tex`) | Lean Declaration(s) | Module / Upstream Home |
|---|---|---|
| Definition 2.1 ($\phi$- / $\psi$-mixing) | `ProbabilityTheory.phiMixingCoeff`, `psiMixingCoeff`, `IsProcessPhiMixing`, `IsProcessPsiMixing` | `PaperLib.Probability.Ergodic.PhiPsiMixing` |
| Potential well $\rho(A)$ & hitting/return times | `ProbabilityTheory.hittingTime`, `shortestReturn`, `potentialWell` | `PaperLib.Probability.Ergodic.PhiPsiMixing` |
| Second-order returns $\mathcal{R}(A)$, $n_A$ | `escapingReturnSet`, `secondOrderReturnTime`, `paperSecondOrderReturns`, `paperSecondOrderReturnTime` | `Setting.lean` |
| Error terms $\epsilon_\psi$, $\epsilon_\phi$, Eq. (22) | `psiMixingDelay`, `psiMixingConst`, `psiError`, `phiError`, `repairedPhiError`, `hittingApproxThreshold` | `Setting.lean`, `SmallTimeApprox.lean` |
| Theorem 1 & Remarks 1–6 | `theorem_1_psi`, `theorem_1_phi_repaired`, `theorem_1_phi_of_secondOrderReturnTime_le`, `theorem_1_phi_completeGrammar`, `theo_correct_*`, `remark5_fairCoinMeasure_sharpness` | `SmallTimeApprox.lean`, `LargeTimeApprox.lean` |
| Theorem 2(a) & (b) | `ae_tendsto_potentialWell_one`, `ae_tendsto_potentialWell_wordCylinder_one`, `exists_uniform_lower_bound_potentialWell_*`, `exists_sInf_pos_potentialWell_*` | `UniformPositivity.lean` |
| Lemma 1 | `ProbabilityTheory.measureReal_wordCylinder_le_exp` | `PaperLib.Probability.Ergodic.PhiPsiMixing` |
| Lemma 2 | `shortestReturn_le_two_mul_of_psiThreshold_le`, `shortestReturn_le_neg_two_div_mul_log_add`, `tendsto_uniform_mul_shortestReturn_*` | `RecurrenceBounds.lean` |
| Proposition 1(a)–(b) | `cond_measureReal_hittingTime_mem_escapingShortReturns_le`, `cond_measureReal_hittingTime_between_le` | `RecurrenceBounds.lean` |
| Proposition 2 | `abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_{psi,phi_repaired,phi_of_secondOrderReturnTime_le,phi_of_completeGrammar}` | `SurvivalApproximation.lean` |
| Lemma 3 | `{measureReal,cond_measureReal}_hittingTimeGtReal_block_inter_le_{psi,phi}` | `BlockIndependence.lean` |
| Proposition 3(a)–(b) | `abs_{measureReal,cond}_hittingTimeGtReal_{add,mul}_sub_{mul,pow}_le_{psi,phi,phi_repaired}` | `BlockFactorization.lean`, `BlockPowerFactorization.lean` |
| Lemma 4 | `hittingTime_eq_succ_eq` | `BlockIndependence.lean` |
| Lemma 5 | `abs_prod_sub_prod_le`, `abs_prod_sub_prod_le_max_pow` | `Setting.lean` |

## Formalization Notes

This section documents mathematical adjustments, edge-case clarifications, and accompanying Lean 4 witnesses identified during formalization of Miguel Abadi, Vitor G. de Amorim, and Sandro Gallo, *Potential well in Poincaré recurrence* (`arXiv:2101.12381v1`, `potential_well.tex`). Where a literal statement or proof step in the preprint requires refinement in an edge case, both a compiling witness in `Papers.arxiv_2101_12381` and the corresponding repaired formulation are provided.

---

### 1. Escaping Short Returns When Remainder $r = 0$

- **Compiled location (`arXiv:2101.12381v1`)**: `potential_well.tex`, Section 3.1, lines 394–420.
- **Source statement**: Given a cylinder $A \in \mathcal{A}^n$ with $\tau(A) = k$ and Euclidean division $n = qk + r$ ($0 \le r < k$), the preprint defines
  $$\mathcal{R}(A) = \{j \in \{qk + 1, \dots, qk + r - 1\} : \mu_A(\sigma^{-j}(A)) > 0\}$$
  and states that when $\mathcal{R}(A) = \emptyset$, one has $n_A \ge n$. When $r = 0$, the interval $\{qk + 1, \dots, qk + r - 1\}$ is empty, forcing $\mathcal{R}(A) = \emptyset$ and $n_A \ge n$, even though escaping short returns can occur at non-multiple indices $j < n$.
- **Witness (`Papers/arxiv_2101_12381/Errata.lean`)**: `erratum1_omitted_escaping_short_return` on the 6-bit word `errataWord6 = (false, true, false, false, true, false)` under the fair Bernoulli coin shift `fairCoinMeasure`. Here $n = 6$, $\tau(A) = 3$, $r = 0$, and `paperSecondOrderReturns fairCoinMeasure errataCylinder6 6 = ∅`, yet $5 \in \mathrm{escapingReturnSet}$ with `(μ[|A]).real (((shift)^[3] ⁻¹' A)ᶜ ∩ (shift)^[5] ⁻¹' A) > 0`, giving true `secondOrderReturnTime = 5 < 6`, $\rho(A) = 7/8$, and conditional survival `(μ[|A]).real (T_A > 5) = 27/32 ≠ (7/8) * μ.real (T_A > 5)`.
- **Formalization adjustment**: [`Setting.lean`](Papers/arxiv_2101_12381/Setting.lean) defines `escapingReturnSet μ A` as all $j \ge 1$ with $(\mu[|A]).\mathrm{real}((\sigma^{-\tau(A)}(A))^c \cap \sigma^{-j}(A)) > 0$, `escapingShortReturns μ A n := {j ∈ escapingReturnSet μ A | j < n}`, and `secondOrderReturnTime μ A := sInf (escapingReturnSet μ A)`.

---

### 2. Intermediate Escaping Returns When Remainder $r > 0$

- **Compiled location (`arXiv:2101.12381v1`)**: `potential_well.tex`, Section 3.1, lines 394–420, and Section 4.1 (Proof of Proposition 2), lines 851–857.
- **Source statement**: Even when $r > 0$, restricting $\mathcal{R}(A)$ to $\{qk + 1, \dots, qk + r - 1\}$ omits escaping non-multiple returns $j \le qk$ whenever $q \ge 2$ and $\tau(A) + j - \gcd(\tau(A), j) > n$. Consequently, `paperSecondOrderReturnTime` can exceed the true first escaping return time, and the partition inequality
  $$\mu_A(T_A > \tau(A);\; T_A^{[\tau(A)]} \le 2n) \le \mu_A(T_A \in \mathcal{R}(A)) + \mu_A(n \le T_A \le \tau(A) + 2n)$$
  in the proof of Proposition 2 does not hold in general.
- **Witness (`Papers/arxiv_2101_12381/Errata.lean`)**: `erratum2_paperSecondOrderReturnTime_counterexample` and `erratum2_partition_step_counterexample` on the 32-bit word `errataWord32` under `fairCoinMeasure` ($n = 32$, $\tau(A) = 15$, $q = 2$, $r = 2$). Here `paperSecondOrderReturns` equals `{31}` (`paperSecondOrderReturnTime = 31`), whereas $19 \in \mathrm{escapingReturnSet}$ gives true `secondOrderReturnTime = 19 < 32`. Using `paperSecondOrderReturnTime = 31` exceeds both Proposition 2 (`4 * (M + 1) * ε`) and Theorem 1(2) (`C_4 = 12M + 15 = 27`) at $t = 19$ (`(1/2)^19 > 27 * 2^-26`), while trajectories returning at time $19$ yield LHS $\ge 2^{-19}$ against RHS $\le 50 \cdot 2^{-32}$ in the partition inequality.
- **Formalization adjustment**: Using `escapingReturnSet` and `secondOrderReturnTime` (whose Fine–Wilf overlap lower bound `n + 1 ≤ 2 * secondOrderReturnTime` is proved in `Setting.lean`), both bounds hold with `psiError` (`erratum2_paperSecondOrderReturnTime_counterexample`, `SurvivalApproximation.lean`, `SmallTimeApprox.lean`).

---

### 3. Pointwise Rate $\phi(g) \le 1 / (g \ln g)$ in the Proof of Lemma 2

- **Compiled location (`arXiv:2101.12381v1`)**: `potential_well.tex`, Section 4.1 (Proof of Lemma 2), line 684.
- **Source proof step**: The proof of Lemma 2 asserts that summability of $\phi$ implies $\phi(g) \le 1/(g \ln g)$ for all sufficiently large $g$. Because $\sum_{g \ge 2} 1/(g \ln g) = \infty$, a summable antitone positive sequence can violate $\phi(g) \le 1/(g \ln g)$ at arbitrarily large indices $g$ via sparse flat plateaus.
- **Witness (`Papers/arxiv_2101_12381/Errata.lean`)**: `exists_summable_antitone_pos_not_eventually_le_inv_mul_log` constructs a strictly positive, antitone, summable sequence $\phi : \mathbb{N} \to \mathbb{R}$ (`(1/2)^g + ∑' k, spikeTerm k g`) satisfying $1/(g \ln g) < \phi(g)$ for arbitrarily large $g \ge 2$.
- **Formalization adjustment (`Papers/arxiv_2101_12381/RecurrenceBounds.lean`)**: `shortestReturn_le_neg_two_div_mul_log_add` proves Lemma 2(2) without any pointwise $(g \ln g)^{-1}$ step, combining the quadratic gap-summation bound `gap_sq_mul_measureReal_le_sum_phiMixingCoeff` (`((G * (G + 1)) / 2) * μ.real A ≤ Φ`) with sub-exponential decay (Lemma 1).

---

### 4. Scale Guard $2n \le f_A$ in Lemma 3

- **Compiled location (`arXiv:2101.12381v1`)**: `potential_well.tex`, Section 4.1, Lemma 3, lines 902–909.
- **Source statement**: Lemma 3 is stated for all $n \ge 1$, $A \in \mathcal{A}^n$, $k \ge 1$, and $B \in \mathcal{F}_{k f_A}^\infty$ without requiring $2n \le f_A = (2\mu(A))^{-1}$, and treats $f_A$ as an integer step. When $f_A < 1$ (so $\lfloor f_A \rfloor = 0 < 2n$), item (c) does not hold.
- **Witness (`Papers/arxiv_2101_12381/BlockIndependence.lean`)**: `erratum4_lemfat_small_scale_counterexample` exhibits i.i.d. Bernoulli($3/4$) at $n = 2$, $w = (\mathrm{true}, \mathrm{true})$, $A = \mathrm{wordCylinder } w$, $k = 1$, and $B = \{y : y_1 = \mathrm{true}\}$. Here $\mu(A) = 9/16$, $f_A = 8/9 < 1$, $\lfloor f_A \rfloor = 0$, $\psi(2) = 0$, and $\mu(B) = 3/4$, yet $(\mu[|A]).\mathrm{real}(T_A > f_A \cap B) = 1 > 3/4 = (\psi(2) + 1)^1 \mu(T_A > f_A - 4)^0 \mu(B)$ (and likewise at $\lfloor f_A \rfloor = 0$).
- **Formalization adjustment (`Papers/arxiv_2101_12381/BlockIndependence.lean`)**: Lemma 3 is proved at integer scale `fNat := Nat.floor (2 * μ.real A)⁻¹` under the hypothesis `2 * n ≤ fNat` (which is automatically discharged for $n \ge n_0$ in `LargeTimeApprox.lean`).

---

### 5. Incomplete-Grammar Obstruction for Unrepaired $\phi$-Mixing Bounds

- **Compiled location (`arXiv:2101.12381v1`)**: `potential_well.tex`, Section 4.1 (Proposition 2, unnumbered display, lines 819–828), Remark 4 ($n_0$ from Eq. (22) with $n' = 1$ and $C_4 = 14$, lines 518–520), and Section 3.2 (Theorem 1(2), lines 460–486).
- **Source statement**: Proposition 2 asserts $|\mu_A(T_A > t) - \rho(A)\mu(T_A > t)| \le 4\epsilon_\phi(A)$, and Theorem 1(2) with Remark 4 constants asserts error $14\epsilon_\phi(A)$ starting at `hittingApproxThreshold μ 1`, without assuming complete grammar. When complete grammar fails, $n_A$ can exceed $n + 1$ arbitrarily while $\epsilon_\phi(A)$ weights $\mu(A^{(k)})$ only by $n + \tau(A)$, omitting the $(n_A - k)\mu(A)$ shift contribution.
- **Witness (`Papers/arxiv_2101_12381/IncompleteGrammarErratum.lean`)**: `refutation_literal_proposition_PR_incompleteGrammar` and `refutation_literal_remark4_phi_incompleteGrammar` construct a stationary 100-dependent (width-101 block factor) finite-alphabet process `incompleteGrammarMeasure` ($\phi(g) = 0$ for $g \ge 101$, `hittingApproxThreshold incompleteGrammarMeasure 1 = 1`) and 1-cylinder $A_0 = \{y_0 = 0\}$ with $\mu(A_0) = 499^{-101}$, $\tau(A_0) = 1$, and $n_{A_0} = 102$. At $t = 101$, both $4\epsilon_\phi(A_0)$ and $14\epsilon_\phi(A_0)$ are strictly exceeded.
- **Formalization adjustment**:
  1. Under `n_A ≤ n + 1` or complete grammar (`secondOrderReturnTime_le_succ_of_completeGrammar`), the literal `4 * phiError` and Theorem 1 (`phiError`) bounds hold (`SurvivalApproximation.lean`, `SmallTimeApprox.lean`, `LargeTimeApprox.lean`).
  2. For general $\phi$-mixing without complete grammar, replacing `phiError μ w` by `repairedPhiError μ w := phiError μ w + (secondOrderReturnTime μ A : ℝ) * μ.real A + phiMixingCoeff (coordProcess α) μ n` restores Proposition 2, Proposition 3, and Theorem 1 with exact Remark 4 constants (`repaired_phi_bounds_hold_incompleteGrammar`, `theorem_1_phi_repaired`). Moreover, for Proposition 3, `BlockFactorization.lean` and `BlockPowerFactorization.lean` establish the sharper `4 * phiError + 2 * φ(n)` bound (which vanishes for every $\phi$-mixing process and implies `4 * repairedPhiError`).

---

### 6. Second-Order Return Time Index in Remark 5

- **Compiled location (`arXiv:2101.12381v1`)**: `potential_well.tex`, Section 3.2, Remark 5, line 534.
- **Source note**: For an i.i.d. process and $A_n = (b, b, \dots, b)$ ($n \ge 1$) with $\mu(b) = p \in (0, 1)$, Remark 5 writes $n_{A_n} = n$. However, escaping $A_n$ at $\tau(A_n) = 1$ requires $X_n \ne b$, so any overlapping return to $A_n$ must start at index $j \ge n + 1$, giving $n_{A_n} = n + 1$.
- **Witness & verification (`Papers/arxiv_2101_12381/SmallTimeApprox.lean`)**: `secondOrderReturnTime_allTrue_fairCoinMeasure` proves `secondOrderReturnTime fairCoinMeasure (wordCylinder (fun _ : Fin n ↦ true)) = n + 1` for all $n \ge 1$. Under $g_0 = 0$, $A_n^{(n+1)} = A_n$, so `psiError` remains $n \cdot 2^{-n}$ and the sharpness lower bound of Remark 5 continues to hold unchanged (`remark5_fairCoinMeasure_sharpness`).

---

### 7. Single-Letter Non-Atomicity Guard in Lemma 1, Lemma 2(2), and Theorem 2

- **Compiled location (`arXiv:2101.12381v1`)**: `potential_well.tex`, Section 3.3 (Theorem 2, lines 595–604) and Section 4.1 (Lemma 1, lines 646–652; Lemma 2, lines 671–676).
- **Source statement**: Theorem 2(a)–(b), Lemma 1, and Lemma 2(2) are stated for arbitrary stationary $\phi$-mixing (resp. $\psi$-mixing / summable $\phi$-mixing) probability measures without explicitly excluding single-letter full atoms ($\forall a \in \mathcal{A},\ \mu(a) < 1$), whereas the proof of Lemma 1 at line 652 uses $\lambda = \sup\{\mu(a) : a \in \mathcal{A}\} < 1$. For a deterministic constant process $\mu = \delta_{(b, b, \dots)}$, $\mu$ is stationary, $\psi$-mixing, and summably $\phi$-mixing, yet $\mu(b^n) = 1$, $\tau(b^n) = 1$, $\ln \mu(b^n) = 0$, and $\rho(b^n) = 0$ for all $n \ge 1$.
- **Witness (`Papers/arxiv_2101_12381/UniformPositivity.lean`)**: `diracTrue_nonatomicity_counterexample` constructs `μ := Measure.dirac (fun _ : ℕ ↦ true)` on `ℕ → Bool` and proves that it is strictly stationary, $\psi$-mixing, and summably $\phi$-mixing, while `¬ (∀ a : Bool, μ {y | y 0 = a} < 1)` and for every $n \ge 1$ the all-`true` cylinder satisfies $\mu(A) = 1$, $\tau(A) = 1$, $\rho(A) = 0$, and $\mu(A)\tau(A) = 1$, violating literal Lemma 1, literal Theorem 2(a) (a.s. limit $0 \ne 1$), and literal Theorem 2(b).
- **Formalization adjustment**: `measureReal_wordCylinder_le_exp` (`PaperLib.Probability.Ergodic.PhiPsiMixing`), `shortestReturn_le_neg_two_div_mul_log_add` (`RecurrenceBounds.lean`), and all Theorem 2 declarations (`UniformPositivity.lean`) explicitly assume `hatom : ∀ a : α, μ {y | y 0 = a} < 1`. (By contrast, Theorem 1 under $\psi$-mixing, `theorem_1_psi` in `LargeTimeApprox.lean`, holds unconditionally even on single-atom point masses via `psiMixing_singleAtom_theorem1`.)

---

### 8. Large-Time Threshold Shift and Block-Factorization Error in Theorem 1

- **Compiled location (`arXiv:2101.12381v1`)**: `potential_well.tex`, Section 3.2 (Theorem 1 and Remark 4), and Section 4.2 (Eq. (22) and line 1374).
- **Threshold shift (`Papers/arxiv_2101_12381/LargeTimeApprox.lean`)**: While the small-$t$ bounds in `SmallTimeApprox.lean` hold starting at the explicit Eq. (22) threshold (`hittingApproxThreshold`), the large-$t$ bounds in `LargeTimeApprox.lean` prove the existential statement `∃ n₀` of Theorem 1 with the additional scale conditions `2 * n ≤ kacHalfScaleNat` and `3000 ≤ kacHalfScaleNat`. These conditions preserve the exact Remark 4 constants (`C_2`, `C_3`, `C_5`) while avoiding the invalid inequality $2n\mu(A) \le 2\sup\mu(A)\tau(A)$ at `potential_well.tex` line 1374 (which fails when $\tau(A) < n$).
- **Block-factorization bound (`Papers/arxiv_2101_12381/BlockFactorization.lean`, `BlockPowerFactorization.lean`)**: Under general $\phi$-mixing without complete grammar, the formalized Proposition 3(a)–(b) bounds establish the sharper error `4 * phiError + 2 * φ(n)`, which vanishes for every $\phi$-mixing process and directly implies the `4 * repairedPhiError` bound used in the unified `theorem_1_phi_repaired` statement.
