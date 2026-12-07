# Zeckendorf Expansion, Dirichlet Series and Infinite Series Involving the Infinite Fibonacci Word

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Shuo Li
- **Source**: `arXiv:2106.05672v2` (<https://arxiv.org/abs/2106.05672>, June 10, 2021)
- **Namespace**: `Papers.arxiv_2106_05672`
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Scope

This formalization covers all definitions, propositions, remarks, theorems, corollaries, and proofs in Sections 1–5 of `arXiv:2106.05672v2` under standard Lean axioms. Where literal equations or constants printed in `arXiv:2106.05672v2` contain algebraic or boundary-term discrepancies (detailed in [Formalization Notes](#formalization-notes)), both the repaired statements and compiling counterexample witnesses to the literal expressions are formalized.

## Module Overview

| Module | Paper Sections & Results | Main Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2106_05672.lean`](Papers/arxiv_2106_05672/) | Root export module | Re-exports all 16 modules below |
| [`ZeckendorfDelta.lean`](Papers/arxiv_2106_05672/ZeckendorfDelta.lean) | Section 2: Propositions 1, 2, 4, 6; Corollary 1 | `beta`, `zeckBit`, `zeckWordMSB`, `lastZeckBit`, `delta`, `deltaPrime`, `zeckTrailingZeros`, `zeckSuffixClass`, `tau0`, `tau1`, `scaled_union_eq_two_le_delta`, `scaled_inter_eq_zeckSuffixClass_two_delta` |
| [`MorphicWords.lean`](Papers/arxiv_2106_05672/MorphicWords.lean) | Section 3 (part 1): morphic sequences & OEIS A270788 | `IsMorphicSeq`, `IsUniformMorphicSeq`, `fibMorphism`, `fibWord`, `isUniformMorphicSeq_thueMorse`, `oeisA270788`, `seqRMorphism` |
| [`FibonacciAutomata.lean`](Papers/arxiv_2106_05672/FibonacciAutomata.lean) | Section 3 (part 2): Proposition 5, Remark 1; Subsection 5.3: Proposition 11 | `fibonacciWord_eq_decide_zeckSuffixClass`, `fibWord_eq_suffixToFib_zeckSuffixClass`, `fibDiff_eq_suffixToFibDiff_zeckSuffixClass`, `mssFibDFAO`, `remarkFibDFAO`, `seqR`, `seqT`, `seqS`, `one_div_delta_eq_sqrt_five_div` |
| [`DirichletSeries.lean`](Papers/arxiv_2106_05672/DirichletSeries.lean) | Section 4 (part 1): `F(s), G(s), H(s), I(s), J(s)` on `{1 < Re(s)}` | `dirichletF`, `dirichletG`, `dirichletH`, `dirichletI`, `dirichletJ`, `denomF`, `denomF_mul_dirichletF_eq` |
| [`DirichletContinuation.lean`](Papers/arxiv_2106_05672/DirichletContinuation.lean) | Section 4 (part 2): Proposition 3, Theorem 1, Corollary 2 | `meroF`, `meroG`, `meroH`, `meroI`, `meroJ`, `analyticOnNhd_meroF_pos_re`, `residue_meroF_one`, `meromorphicNFOn_meroF`, `pole_meroF_dichotomy` |
| [`DirichletDifference.lean`](Papers/arxiv_2106_05672/DirichletDifference.lean) | Section 5 (part 1): Proposition 7 (`K_{a,b}^{(i)}(s)`) | `dirichletX`, `meroX`, `meroK`, `continuation_meroK`, `meroK_zero_apply_zero`, `meroK_three_apply_zero` |
| [`IntervalBounds.lean`](Papers/arxiv_2106_05672/IntervalBounds.lean) | Rational disk bounds for Section 4 counterexamples | `CBall`, `beta_bounds`, `log_beta_bounds`, `theta_im_bounds`, `delta_bounds_lt_twenty` |
| [`ShiftedPoleTable.lean`](Papers/arxiv_2106_05672/ShiftedPoleTable.lean) | Base rational disk enclosures & 20-term table | `thetaPole`, `shiftedPolePoint`, `fFullBall`, `deltaCpowBall`, `sumCBallRound`, `iterStepBallFrom` |
| [`FastDiskOps.lean`](Papers/arxiv_2106_05672/FastDiskOps.lean) | Integer-backed fast disk ops & range verification | `FR`, `FB`, `BT`, `checkRangeSplit`, `logDiv16Nat`, `logDiv16FR`, `logDiv16Rat`, `deltaFR` |
| [`ShiftedPoleTrees.lean`](Papers/arxiv_2106_05672/ShiftedPoleTrees.lean) | Precomputed balanced binary checkpoint trees | `csBT`, `b4BT`, `b8BT`, `s2ExBT`, `s3ExBT`, `sum20BT`, `rpBT`, `ch1BT`, `ch0BT`, `acc1aBT`, `acc1bBT`, `acc0aBT`, `acc0bBT` |
| [`ShiftedPoleCheckpoints.lean`](Papers/arxiv_2106_05672/ShiftedPoleCheckpoints.lean) | Verified single-step transitions for checkpoint trees | `deltaCpowFB`, `csSmallFor`, `sumRoundFrom`, `extraTermFB`, `sum20At`, `fFullFB`, `rpAt`, `chStep`, `ofMu_csBT_eq` |
| [`ShiftedPoleBridge.lean`](Papers/arxiv_2106_05672/ShiftedPoleBridge.lean) | Checkpoint-to-`CBall` bridge & `f(2 + iπ/ln β)`, `f(3 + iπ/ln β)` disks | `extraTermBall`, `deltaCpowFB_toCBall`, `sum20At_toCBall`, `fFullFB_toCBall`, `fTwoFullBall`, `fThreeFullBall` |
| [`ShiftedPoleBounds.lean`](Papers/arxiv_2106_05672/ShiftedPoleBounds.lean) | 100-term rational disk enclosures & lower bounds along the shifted pole tower | `fOneFullBall`, `rhsS1FullBall`, `rhsS1FullBall_im_sub_rad_pos`, `extraTermBall_spec` |
| [`PoleCounterexample.lean`](Papers/arxiv_2106_05672/PoleCounterexample.lean) | Section 4 discrepancy witnesses (Theorem 1 & Eqs. (3)–(5)) | `eq3_false_at_two`, `eq4_false_at_two`, `eq5_false_at_two`, `denomF_shiftedPolePoint_ne_zero`, `not_analyticAt_meroF_shiftedPolePoint`, `meromorphicOrderAt_meroF_shiftedPolePoint_lt_zero` |
| [`InfiniteSeries.lean`](Papers/arxiv_2106_05672/InfiniteSeries.lean) | Subsection 5.1: `P(s)`, Eqs. (14)–(17), Proposition 8, Corollary 3, Proposition 9 | `dirichletP`, `meroP`, `deriv_meroP_zero`, `meroP_one`, `eq23_false`, `tsum_seqR_mul_inv_delta_sub`, `tsum_inv_delta_sub_of_zeckSuffixClass_one`, `tsum_seqT_mul_inv_delta_sub` |
| [`SignedSeriesTheorem2.lean`](Papers/arxiv_2106_05672/SignedSeriesTheorem2.lean) | Subsection 5.2: `Q(s)`, Eq. (31), Proposition 10; Section 1: Theorem 2 | `dirichletQ`, `meroQ`, `meromorphicOn_meroQ`, `deriv_meroQ_zero`, `tendsto_partialSum_seqS_div_delta`, `theorem2_part1`–`theorem2_part4`, `tendsto_partialSum_theorem2_part5` |

## Source & Attribution

- **Title**: *Zeckendorf expansion, Dirichlet series and infinite series involving the infinite Fibonacci word*
- **Author(s)**: Shuo Li
- **Copyright**: Copyright © 2021 Shuo Li (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2106.05672> (`arXiv:2106.05672v2`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint; see [Formalization Notes](#formalization-notes) for documented repairs to source equations and constants. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All items below refer to the compiled LaTeX source (`g0_5_.tex`) of `arXiv:2106.05672v2`. Each discrepancy is accompanied by a compiling Lean 4 counterexample witness on the paper's actual definitions and by the repaired formal statement.

### 1. Fibonacci Morphism (`g0_5_.tex`, lines 74 and 177): Swapped image rules `0 → 0, 1 → 0,1`

- **Source statement (`arXiv:2106.05672v2`, lines 74 and 177)**: Sections 1 and 3 describe the infinite Fibonacci word $(f(n))_{n \in \mathbb{N}^+}$ as the fixed point of the morphism $0 \to 0$ and $1 \to 0, 1$.
- **Discrepancy**: The morphism $0 \to 0, 1 \to 0, 1$ has unique infinite fixed point $0000\dots$ (and is non-prolongable at $1$). The infinite Fibonacci word $f = 01001010\dots$ (OEIS A003849) is the unique infinite fixed point starting at $0$ of the standard Fibonacci morphism $0 \to 0, 1$ and $1 \to 0$.
- **Counterexample witness**: [`isInfiniteFixedPoint_swappedFibMorphism_iff`](Papers/arxiv_2106_05672/MorphicWords.lean) proves that every infinite fixed point of `swappedFibMorphism` (`0 ↦ [0]`, `1 ↦ [0, 1]`) is identically `0`.
- **Repaired statement**: [`fibMorphism`](Papers/arxiv_2106_05672/MorphicWords.lean) (`0 ↦ [0, 1]`, `1 ↦ [0]`) defines the standard Fibonacci morphism, `List.fibonacciWord` (`PaperLib.Combinatorics.Words.FibonacciWord`, exposed as 1-indexed [`fibWord`](Papers/arxiv_2106_05672/MorphicWords.lean)) is proved to be its unique infinite fixed point ([`isInfiniteFixedPoint_fibonacciWord`](Papers/arxiv_2106_05672/MorphicWords.lean), [`eq_fibonacciWord_of_isInfiniteFixedPoint`](Papers/arxiv_2106_05672/MorphicWords.lean)).

### 2. Corollary 1 (`g0_5_.tex`, line 272): Missing `n = 1` exclusion in the union identity

- **Source statement (`arXiv:2106.05672v2`, line 272)**:
  $$\{\beta\delta(n) \mid n \in \mathbb{N}^+\} \cup \left\{\beta\delta(n) + \frac{1}{\sqrt{5}}\beta^2 \;\middle|\; n \in \mathbb{N}^+\right\} = \{\delta(n) \mid n \in \mathbb{N}^+, n \geq 1\}.$$
- **Discrepancy**: In Proposition 6 (line 261), the index union is $\{\tau_0(n) \mid n \in \mathbb{N}^+\} \cup \{\tau_1(n) \mid n \in \mathbb{N}^+\} = \{n \in \mathbb{N}^+ \mid n \geq 2\}$. Since $\delta(\tau_0(n)) = \beta\delta(n)$, $\delta(\tau_1(n)) = \beta\delta(n) + \beta^2/\sqrt{5}$, and $\delta$ is strictly increasing, the image under $\delta$ is $\{\delta(n) \mid n \geq 2\}$ and omits $\delta(1) = \beta^2/\sqrt{5}$.
- **Counterexample witness**: [`delta_one_not_mem_scaled_union`](Papers/arxiv_2106_05672/ZeckendorfDelta.lean) and [`scaled_union_ne_all_pos_delta`](Papers/arxiv_2106_05672/ZeckendorfDelta.lean).
- **Repaired statement**: [`scaled_union_eq_two_le_delta`](Papers/arxiv_2106_05672/ZeckendorfDelta.lean) proves the equality with $\{\delta(n) \mid 2 \leq n\}$.

### 3. Remark 1 (`g0_5_.tex`, lines 231–246): Incomplete transition diagram on `(state 1, input 1)`

- **Source statement (`arXiv:2106.05672v2`, lines 231–246)**: Remark 1 states that $(f(n))_{n \in \mathbb{N}^+}$ is the output of the direct automaton with transitions $s_0 \xrightarrow{1} s_0$, $s_0 \xrightarrow{0} s_1$, and $s_1 \xrightarrow{0} s_0$ on the Zeckendorf expansion of $n$.
- **Discrepancy**: Although a valid Zeckendorf expansion contains no adjacent `11`, the automaton enters state $s_1$ after reading `0` and therefore reaches `(s_1, 1)` on inputs containing the valid substring `101` (for example, $n = 4 = F_4 + F_2$, whose MSB-first Zeckendorf expansion is `101`). No outgoing edge from $s_1$ labeled `1` is drawn in the TikZ diagram.
- **Counterexample witness**: [`foldlM_remarkPartialStep_zeckWordMSB_four`](Papers/arxiv_2106_05672/FibonacciAutomata.lean) proves that running the literal three-edge transition table `remarkPartialStep` on `zeckWordMSB 4 = [1, 0, 1]` halts with `none`.
- **Repaired statement**: [`remarkFibDFAO`](Papers/arxiv_2106_05672/FibonacciAutomata.lean) completes the diagram with the reset edge $s_1 \xrightarrow{1} s_0$, and [`remarkFibDFAO_output_zeckWordMSB`](Papers/arxiv_2106_05672/FibonacciAutomata.lean) proves that its output equals $f(n)$ for all $n \geq 1$.

### 4. Equations (3)–(5) (`g0_5_.tex`, lines 297, 305, 312): Boundary term and denominator factor

- **Source statements (`arXiv:2106.05672v2`, lines 297, 305, 312)**:
  - Eq. (3): $F(s) = \beta^{-s} F(s) + G(s) + \frac{1}{\delta^s(1)}$.
  - Eq. (4): $G(s) = H(s) - \frac{\beta^{-2s}}{1 - \beta^{-2s}} G(s)$.
  - Eq. (5): $(1 - \beta^{-s}) F(s) = (1 - \beta^{-2s}) H(s) + \frac{1}{\delta^s(1)}$.
- **Discrepancy**:
  - In Eq. (3), $\{\delta(n) \mid n \geq 2\}$ is the disjoint union of $\{\beta\delta(n) \mid n \geq 1\}$ (corresponding to $d(m) \in \{1, 2\}$) and $\{\delta(m) \mid m \geq 2, d(m) = 0\}$. Because $d(1) = 0$, the term $1/\delta(1)^s$ is already included in $G(s) = \sum_{n \geq 1, d(n)=0} 1/\delta(n)^s$, so adding $1/\delta(1)^s$ double-counts $n = 1$. The true identity is $F(s) = \beta^{-s} F(s) + G(s)$.
  - In Eq. (4), the geometric series identity $J(s) = \sum_{n \geq 1, d(n)=2} \delta(n)^{-s} = \frac{\beta^{-2s}}{1 - \beta^{-2s}} G(s)$ is correct (`m = \tau_0^2(k)` shifts by $\beta^2$), but by Proposition 6 the image $\{\tau_1(n) \mid n \in \mathbb{N}^+\} = \{n \geq 2 \mid d(n) = 0\} \cup \{n \geq 1 \mid d(n) = 2\}$ omits $n = 1$. Hence $H(s) = J(s) + G(s) - \delta(1)^{-s}$, so Eq. (4) omits $-\delta(1)^{-s}$ and should read $G(s) = H(s) + \delta(1)^{-s} - \frac{\beta^{-2s}}{1 - \beta^{-2s}} G(s)$.
  - Combining the corrected forms of (3) and (4) yields $(1 - \beta^{-s}) F(s) = (1 - \beta^{-2s})\bigl(H(s) + \delta(1)^{-s}\bigr) = (1 - \beta^{-2s}) H(s) + (1 - \beta^{-2s})\delta(1)^{-s}$, rather than Eq. (5).
- **Counterexample witnesses**: [`eq3_false_at_two`](Papers/arxiv_2106_05672/PoleCounterexample.lean), [`eq4_false_at_two`](Papers/arxiv_2106_05672/PoleCounterexample.lean), and [`eq5_false_at_two`](Papers/arxiv_2106_05672/PoleCounterexample.lean) prove that all three literal equations fail at $s = 2$.
- **Repaired statements**: [`dirichletF_eq_beta_cpow_neg_mul_add_dirichletG`](Papers/arxiv_2106_05672/DirichletSeries.lean), [`one_sub_beta_cpow_neg_mul_dirichletF`](Papers/arxiv_2106_05672/DirichletSeries.lean), [`dirichletJ_eq_mul_dirichletG`](Papers/arxiv_2106_05672/DirichletSeries.lean), [`dirichletH_eq_dirichletJ_add_dirichletG_sub`](Papers/arxiv_2106_05672/DirichletSeries.lean), and [`one_sub_beta_cpow_neg_mul_dirichletF_eq_dirichletH`](Papers/arxiv_2106_05672/DirichletSeries.lean).

### 5. Theorem 1 (`g0_5_.tex`, lines 80, 328–332): Shifted pole locus in the meromorphic continuation of `F(s)`

- **Source statement (`arXiv:2106.05672v2`, lines 80, 331–332)**: Theorem 1 states that the poles of the meromorphic continuation of $F(s)$ are located on the set of zeros of $s \mapsto 1 - 2\beta^{-s} + \beta^{-3s}$.
- **Discrepancy**: Substituting the corrected identity $(1 - \beta^{-s}) F(s) = (1 - \beta^{-2s})(H(s) + \delta(1)^{-s})$ into the binomial expansion (6) gives
  $$(1 - 2\beta^{-s} + \beta^{-3s}) F(s) = (\beta^{-s} - \beta^{-3s}) \sum_{m \geq 1} \left(\frac{\beta}{\sqrt{5}}\right)^m \binom{-s}{m} F(s + m) + (1 - \beta^{-2s})\delta(1)^{-s}.$$
  Because the right-hand side contains $F(s + m)$ for all $m \geq 1$, poles of $F$ at $w$ propagate leftward to $s = w - m$ for positive integers $m$. In particular, $w_0 = -1 + \frac{i\pi}{\ln\beta}$ lies on $\mathrm{Re}(w) = -1$, satisfies $1 - 2\beta^{-w_0} + \beta^{-3w_0} = 1 + 2\beta - \beta^3 = 0$, and is a pole of `meroF`, which propagates to a pole of `meroF` at $s_0 = w_0 - 1 = -2 + \frac{i\pi}{\ln\beta}$, where $1 - 2\beta^{-s_0} + \beta^{-3s_0} = 1 + 2\beta^2 - \beta^6 = -6\beta - 2 = -5 - 3\sqrt{5} \neq 0$.
- **Counterexample witness**: [`shiftedPolePoint`](Papers/arxiv_2106_05672/ShiftedPoleTable.lean), [`denomF_shiftedPolePoint_ne_zero`](Papers/arxiv_2106_05672/PoleCounterexample.lean), [`not_analyticAt_meroF_shiftedPolePoint`](Papers/arxiv_2106_05672/PoleCounterexample.lean), and [`meromorphicOrderAt_meroF_shiftedPolePoint_lt_zero`](Papers/arxiv_2106_05672/PoleCounterexample.lean).
- **Repaired statement**: [`pole_meroF_dichotomy`](Papers/arxiv_2106_05672/DirichletContinuation.lean) proves that every pole $s$ of `meroF` either equals $1$ or satisfies $\mathrm{Re}(s + k) = -1$ and $1 - 2\beta^{-(s + k)} + \beta^{-3(s + k)} = 0$ for some $k \in \mathbb{N}$ (and on $\{\mathrm{Re}(s) > -2\}$ every pole satisfies $1 - 2\beta^{-s} + \beta^{-3s} = 0$, proved in [`denomF_eq_zero_of_not_analyticAt_meroF_of_neg_two_lt_re`](Papers/arxiv_2106_05672/DirichletContinuation.lean)).

### 6. Section 5 & Theorem 2 (`g0_5_.tex`, lines 84–92, 469–604): Right-hand side constants in Propositions 8–10, Corollary 3, Equation (23), and Theorem 2

- **Source statements (`arXiv:2106.05672v2`, lines 86–90, 476, 485, 492, 495, 508, 514, 588–603)**:
  - Eq. (19) (line 476): $\lim_{s \to 0} \frac{P(s)}{s} = \frac{\beta + 1}{\sqrt{5}} P(1)$, yielding $P(1) = \frac{\beta - 1}{\beta^2} \ln\beta$ in Proposition 8 (line 485) and Theorem 2 (1) (line 86).
  - Corollary 3 (lines 492, 495) and Theorem 2 (2)–(3) (lines 87–88): right-hand sides $\beta^{-1}\ln\beta$ and $\beta^{-2}\ln\beta$.
  - Eq. (23) (line 508): $\delta(2) = \sum_{n \geq 2} (\delta(n) - \delta(n + 1))$, yielding $\beta^2 - \frac{\beta - 1}{\beta^2}\ln\beta$ in Proposition 9 (line 514) and Theorem 2 (4) (line 89).
  - Eq. (32) (lines 588–596), Proposition 10 (line 602), and Theorem 2 (5) (line 90): $\sum_{n \geq 2} \frac{s(n)}{\delta(n)} = \left(\frac{3}{2}\beta^{-4} - \beta^{-2}\right)\ln\beta$.
- **Discrepancy**:
  1. In Eq. (19) (line 471), $\lim_{s \to 0} \frac{\binom{-s}{1}}{s} = -1$ cancels the sign in $(\beta^{-s} - 1)\binom{-s}{1} = (1 - \beta^{-s}) s + O(s^2)$, and the denominator limit at $s = 0$ is $\lim_{s \to 0} \frac{1 - \beta^{-s}}{1 - \beta^{-1-s} - \beta^{-2-2s}} = \frac{\ln\beta}{(\beta^{-1} + 2\beta^{-2})\ln\beta} = \frac{1}{\beta^{-1} + 2\beta^{-2}} = \frac{\beta}{\sqrt{5}}$ (not $1$). With $(1 + \beta^{-1})\frac{\beta}{\sqrt{5}} = \frac{\beta^2}{\sqrt{5}}$, this gives $P'(0) = \frac{\beta^3}{5} P(1)$ (rather than $\frac{\beta + 1}{\sqrt{5}} P(1)$) and therefore $P(1) = \frac{\sqrt{5}}{\beta^4}\ln\beta$.
  2. Solving the linear system in Corollary 3 with $P(1) = \frac{\sqrt{5}}{\beta^4}\ln\beta$ gives $\frac{\sqrt{5}}{\beta^2}\ln\beta$ and $\frac{\sqrt{5}}{\beta^3}\ln\beta$.
  3. In Eq. (23), the telescoping series has reciprocal differences $\frac{1}{\delta(n - 1)} - \frac{1}{\delta(n)}$ (not $\delta(n) - \delta(n + 1)$), which telescope to $\frac{1}{\delta(1)} = \frac{\sqrt{5}}{\beta^2}$ (not $\delta(2)$ or $\beta^2$), yielding $\frac{\sqrt{5}}{\beta^2} - \frac{\sqrt{5}}{\beta^4}\ln\beta$ in Proposition 9 and Theorem 2 (4).
  4. In Subsection 5.2, summation by parts with $s(n) = r(n) - r(n + 1)$ gives $Q(s) = -P(s)$ (as partial-sum limit on $\{\mathrm{Re}(s) > 0\}$), while Eq. (32) drops signs and omits the $s = 0$ derivative contribution of the boundary term. Thus $Q(1) = -P(1) = -\frac{\sqrt{5}}{\beta^4}\ln\beta$, and subtracting the $n = 1$ term $\frac{s(1)}{\delta(1)} = -\frac{\sqrt{5}}{\beta^2}$ gives the conditionally (non-absolutely) convergent sum $\sum_{n \geq 2} \frac{s(n)}{\delta(n)} = \frac{\sqrt{5}}{\beta^2} - \frac{\sqrt{5}}{\beta^4}\ln\beta$.
- **Counterexample witnesses**: [`eq23_false`](Papers/arxiv_2106_05672/InfiniteSeries.lean) proves the divergence discrepancy of literal Eq. (23), and [`theorem2_part1_literal_ne`](Papers/arxiv_2106_05672/SignedSeriesTheorem2.lean), [`theorem2_part2_literal_ne`](Papers/arxiv_2106_05672/SignedSeriesTheorem2.lean), [`theorem2_part3_literal_ne`](Papers/arxiv_2106_05672/SignedSeriesTheorem2.lean), [`theorem2_part4_literal_ne`](Papers/arxiv_2106_05672/SignedSeriesTheorem2.lean), and [`theorem2_part5_literal_ne`](Papers/arxiv_2106_05672/SignedSeriesTheorem2.lean) prove that each of the five literal right-hand constants printed in Theorem 2 differs from the true sum.
- **Repaired statements**: [`meroP_one`](Papers/arxiv_2106_05672/InfiniteSeries.lean), [`tsum_seqR_mul_inv_delta_sub`](Papers/arxiv_2106_05672/InfiniteSeries.lean), [`tsum_inv_delta_sub_of_zeckSuffixClass_one`](Papers/arxiv_2106_05672/InfiniteSeries.lean), [`tsum_inv_delta_sub_of_zeckSuffixClass_two`](Papers/arxiv_2106_05672/InfiniteSeries.lean), [`hasSum_inv_delta_succ_sub`](Papers/arxiv_2106_05672/InfiniteSeries.lean), [`tsum_seqT_mul_inv_delta_sub`](Papers/arxiv_2106_05672/InfiniteSeries.lean), [`tendsto_partialSum_seqS_div_delta`](Papers/arxiv_2106_05672/SignedSeriesTheorem2.lean), [`not_summable_abs_seqS_div_delta`](Papers/arxiv_2106_05672/SignedSeriesTheorem2.lean), [`theorem2_part1`](Papers/arxiv_2106_05672/SignedSeriesTheorem2.lean)–[`theorem2_part4`](Papers/arxiv_2106_05672/SignedSeriesTheorem2.lean), and [`tendsto_partialSum_theorem2_part5`](Papers/arxiv_2106_05672/SignedSeriesTheorem2.lean).
