# Formalization of `arXiv:2105.01825`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below concern strictly compiled text before `\end{document}` in `main.tex` (`arXiv:2105.01825`, lines `47–286`). Each discrepancy is documented with a compiling Lean counterexample on genuine objects satisfying the stated hypotheses and a sharp amended theorem proved under standard Lean axioms.

### 1. Proposition 2.2 (``, `main.tex:94–96`, `arXiv:2105.01825`)

- **Compiled statement**: If $r \ge 4$ and $n \ge \lceil r(\log_2 r + \log_2 \log_2 r + \log_2 \log_2 \log_2 r) \rceil$, then $2^{n-r} \ge 2 \binom{n}{r}$.
- **Note**: At $r = 4$, the threshold evaluates to
  $$\lceil 4(\log_2 4 + \log_2 2 + \log_2 1) \rceil = \lceil 4(2 + 1 + 0) \rceil = 12,$$
  so the integers $n \in \{12, 13, 14, 15\}$ satisfy both $r \ge 4$ and the density hypothesis, yet
  $$2^{12-4} = 256 < 990 = 2\binom{12}{4}, \quad 2^{13-4} = 512 < 1430 = 2\binom{13}{4},$$
  $$2^{14-4} = 1024 < 2002 = 2\binom{14}{4}, \quad 2^{15-4} = 2048 < 2730 = 2\binom{15}{4}.$$
  The inequality first holds at $r = 4$ for $n \ge 16$ ($2^{12} = 4096 \ge 3640 = 2\binom{16}{4}$).
- **Lean counterexample**: `Papers.arxiv_2105_01825.not_two_mul_choose_le_two_pow_sub_at_four` (`Papers/arxiv_2105_01825/BinomialGrowth.lean`), together with `Papers.arxiv_2105_01825.densityThreshold_four`.
- **Formalization**: `Papers.arxiv_2105_01825.two_mul_choose_le_two_pow_sub` (`Papers/arxiv_2105_01825/BinomialGrowth.lean`) proves $2 \binom{n}{r} \le 2^{n-r}$ under `5 ≤ r ∨ (r = 4 ∧ 16 ≤ n)` and `Papers.arxiv_2105_01825.densityThreshold r ≤ n`. Theorem 2.1 (``) itself holds unconditionally even for `r = 4, 12 ≤ n ≤ 15` (`Papers.arxiv_2105_01825.eval_zero_two_ge_two_mul_eval_one_one_of_density` and `Papers.arxiv_2105_01825.merinoWelshIneq_of_density` in `Papers/arxiv_2105_01825/Density.lean`) via simplification of $M^*$ and cocircuit bounds.

### 2. Section 2 Small-Rank Table (`main.tex:135–150`, `arXiv:2105.01825`)

- **Compiled statement**: Lines `135–150` seek integers $n_r$ satisfying $n_r \le \lceil r(\log_2 r + \log_2 \log_2 r + \log_2 \log_2 \log_2 r) \rceil$ and $2^{n_r - r} \ge 2 \binom{n_r}{r}$, listing sixteen pairs $(r, n_r)$ for $1 \le r \le 16$.
- **Statement discrepancies**:
  1. For $r = 13$, the table prints $n_{13} = 54$, whereas
     $$2^{54 - 13} = 2^{41} = 2{,}199{,}023{,}255{,}552 < 2{,}216{,}352{,}204{,}360 = 2\binom{54}{13}.$$
     The minimal valid integer is $n_{13} = 55$ ($2^{42} = 4{,}398{,}046{,}511{,}104 \ge 2{,}902{,}365{,}981{,}900 = 2\binom{55}{13}$).
  2. For $r = 4$ and $r = 5$, the printed entries $n_4 = 16$ and $n_5 = 21$ exceed the thresholds `densityThreshold 4 = 12` and `densityThreshold 5 = 20`. At $r = 5$, $n = 20$ already satisfies both $20 \le 20$ and $2^{20-5} = 32{,}768 \ge 31{,}008 = 2\binom{20}{5}$.
- **Lean counterexamples**: `Papers.arxiv_2105_01825.sectionTwoTable_r13_counterexample`, `Papers.arxiv_2105_01825.table_r4_exceeds_threshold`, and `Papers.arxiv_2105_01825.table_r5_exceeds_threshold` (`Papers/arxiv_2105_01825/BinomialGrowth.lean`); `Papers.arxiv_2105_01825.sectionTwoTable_valid_except_13` confirms all other entries satisfy $2^{n_r - r} \ge 2\binom{n_r}{r}$.
- **Formalization**: Replace $n_{13} = 54$ with $n_{13} = 55$ (`Papers.arxiv_2105_01825.sectionTwoTable_r13_repaired`), use $n_5 = 20 = \mathrm{densityThreshold}\ 5$ as the base case for $r = 5$, and discharge $r = 4, 12 \le n \le 15$ directly on finite matroids in `Papers/arxiv_2105_01825/Density.lean`.

### 3. Lemma 3.2 (`main.tex:199–205`, `arXiv:2105.01825`)

- **Compiled statement** (with positive integer $r \ge 1$ as in `main.tex:117, 191`):
  $$\sum_{j=0}^{r-1} \binom{r - j - 1}{j} y^{r - 1 - j} = \binom{2r-2}{r-1} + \binom{2r-3}{r-2} y + \cdots + \binom{r}{1} y^{r-2} + y^{r-1} = 2^{2r-2}.$$
- **Statement discrepancies**:
  1. Left-hand binomial index: `main.tex:200` prints $\binom{r - j - 1}{j}$ in place of $\binom{r + j - 1}{j}$ (the middle expansion and the $r = 4$ numerical check at `main.tex:209` correspond to $\binom{r + j - 1}{j}$). At $r = 2, y = 2$, $\sum_{j=0}^{1} \binom{2 - j - 1}{j} 2^{1 - j} = 2 \neq 4$.
  2. Evaluation parameter $y$: the identity yields $2^{2r-2}$ only when $y = 2$, while $y$ appears as a free symbol on the left-hand and middle expressions; at $r = 2, y = 1$, $\sum_{j=0}^1 \binom{2 + j - 1}{j} 1^{1 - j} = 3 \neq 4$.
- **Lean counterexamples**: `Papers.arxiv_2105_01825.lemma_three_two_lhs_typo_counterexample` and `Papers.arxiv_2105_01825.lemma_three_two_variable_y_counterexample` (`Papers/arxiv_2105_01825/Cocircuits.lean`).
- **Formalization**: `Papers.arxiv_2105_01825.two_pow_sum_binom_eq` and `Papers.arxiv_2105_01825.int_two_pow_sum_binom_eq` (`Papers/arxiv_2105_01825/Cocircuits.lean`) prove the exact identity $\sum_{j=0}^{r-1} \binom{r+j-1}{j} 2^{r - 1 - j} = 2^{2r-2}$ for all `1 ≤ r`, together with the `r = 4` numerical check `Papers.arxiv_2105_01825.two_pow_sum_binom_four_example`.

### 4. Intermediate Inequality in the Proof of Theorem 3.1 (`main.tex:220`, `arXiv:2105.01825`)

- **Compiled statement**: In the proof of Theorem 3.1 (``), line `220` states: "The hypothesis on cocircuits implies that $n \geq 2r$ and under this condition, $2^{n-1} \geq 2 \binom{n}{r}$."
- **Formalization note**: Although Theorem 3.1 itself is true unconditionally (`Papers.arxiv_2105_01825.merinoWelshIneq_of_forall_isCocircuit`), the binomial step $n \ge 2r \implies 2^{n-1} \ge 2 \binom{n}{r}$ fails at the seven positive-rank pairs
  $$(1, 2), (1, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 8).$$
  Each pair is realized by the finite loopless, coloopless uniform matroid `unif r n`, every cocircuit of which has size $n - r + 1 \ge r + 1$ and satisfies $n \ge 2r$, yet $2^{n-1} < 2\binom{n}{r}$.
- **Lean counterexample**: `Papers.arxiv_2105_01825.cocircuits_proof_binom_counterexamples` (`Papers/arxiv_2105_01825/Cocircuits.lean`).
- **Formalization**: When $M$ is loopless of rank $r \ge 1$ with $n \ge 2r$, use both orthant terms $T_M(2, 0) + T_M(0, 2) \ge 2^r + 2^{n-1} \ge 2\binom{n}{r} \ge 2 T_M(1, 1)$; when $M$ has at least one loop, loop deletion yields $2 T_M(1, 1) \le 2\binom{n-1}{r} \le 2^{n-1} \le T_M(0, 2)$; and rank $0$ holds unconditionally (`Papers.arxiv_2105_01825.merinoWelshIneq_of_forall_isCocircuit` in `Papers/arxiv_2105_01825/Cocircuits.lean`).

### 5. Proposition 3.3 (`main.tex:225–234`, `arXiv:2105.01825`)

- **Compiled statement**: "Let $M$ be a rank-$r$ size-$n$ isthmus-free matroid with at least $r - 1$ loops. Then inequality (1.1) holds for $M$." Proof (`main.tex:231`): "$T(M; 0, 2) \geq 2^{n-r} \geq 2 \binom{n-r+1}{r} \geq 2 T(M; 1, 1)$."
- **Note**: Both the proposition and the binomial bound $2^{n-r} \ge 2\binom{n-r+1}{r}$ fail at rank $r = 2$ with $1$ loop. Let $M = U_{2,3} \oplus U_{0,1}$ (`(unif 2 3).sum (unif 0 1)`). Then $M$ is a finite coloopless matroid (`M✶.Loopless`) of rank $r = 2$, size $n = 4$, with $1 = r - 1$ loop, yet
  $$2^{4 - 2} = 4 < 6 = 2\binom{4 - 2 + 1}{2}$$
  and $T_M(x, y) = (x^2 + x + y)y$, giving $T_M(2, 0) + T_M(0, 2) = 0 + 4 = 4 < 6 = 2 \cdot 3 = 2 T_M(1, 1)$. (In addition, the intermediate binomial inequality $2^{n-r} \ge 2\binom{n-r+1}{r}$ fails for small sizes at ranks $r \in \{1, 2, 3, 4\}$, whereas Proposition 3.3 itself holds unconditionally whenever $r \neq 2$ or $M$ has at least $2$ loops.)
- **Lean counterexample**: `Papers.arxiv_2105_01825.not_merinoWelshIneq_loop_bound_r_eq_two` (`Papers/arxiv_2105_01825/LoopBounds.lean`).
- **Adjusted formulations**: Complete sharp criteria covering all cases except `(M.rank, M.loops.ncard) = (2, 1)` are proved in `Papers/arxiv_2105_01825/LoopBounds.lean`:
  1. `Papers.arxiv_2105_01825.merinoWelshIneq_of_rank_sub_one_le_loops`: holds under `M.rank - 1 ≤ M.loops.ncard` whenever `¬ (M.rank = 2 ∧ M.loops.ncard = 1)`.
  2. `Papers.arxiv_2105_01825.merinoWelshIneq_of_rank_ne_two_and_loops`: holds for all `M.rank ≠ 2` under `M.rank - 1 ≤ M.loops.ncard` (including ranks `3` and `4` via loop deletion and simplification of `M.removeLoops✶`).
  3. `Papers.arxiv_2105_01825.merinoWelshIneq_of_rank_le_loops`: holds for all ranks when `M.rank ≤ M.loops.ncard`.
  4. `Papers.arxiv_2105_01825.merinoWelshIneq_of_five_le_rank_and_loops`: holds under `M.rank - 1 ≤ M.loops.ncard` whenever `5 ≤ M.rank`.
  5. `Papers.arxiv_2105_01825.merinoWelshIneq_of_rank_le_one_and_coloopless`: holds unconditionally for coloopless matroids of rank at most `1`.
  6. `Papers.arxiv_2105_01825.merinoWelshIneq_of_two_mul_choose_sdiff_loops`: holds whenever `2 * Nat.choose (M.E.ncard - M.loops.ncard) M.rank ≤ 2 ^ (M.E.ncard - M.rank)`.

## Source & Attribution

- **Title**: *Inconsequential results on the Merino-Welsh conjecture for Tutte polynomials* (printed in `main.tex` as *Inconsquential results on the Merino-Welsh conjecture for Tutte polynomials*)
- **Author(s)**: Joseph P. S. Kung
- **Copyright**: Copyright © 2021 Joseph P. S. Kung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.01825 (`arXiv:2105.01825v2`); DOI: https://doi.org/10.1016/j.aam.2025.102866; Advances in Applied Mathematics (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization is verified in Lean 4 (`v4.36.0`, `module` system) on top of Mathlib's `Matroid` and `Matroid.tuttePoly` (`MvPolynomial (Fin 2) ℤ`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Unconditional main results**: Theorems 2.1 (``) and 3.1 (``), Lemma 2.3, the asymptotic iterated-logarithm calculus inequality (`x ≥ 16`), the factorial bound (`r ≥ 5`), the fixed-rank finiteness reduction, the low-rank and boundary-rank cases, and the sharp amended versions of Proposition 2.2, Lemma 3.2, and Proposition 3.3 are proved unconditionally under standard Lean axioms.
- **Open conjecture**: Conjecture 1.1 (``) is defined as the canonical `Prop` predicate `Matroid.MerinoWelshConjecture` (together with `Matroid.merinoWelshConjecture_iff` and `Matroid.MerinoWelshConjecture.holds`); it is never assumed as an axiom.
- **Compiled source boundary**: Only compiled TeX strictly before `\end{document}` (`main.tex`, lines `47–286`, excluding commented-out text) is formalized.
- **Statement discrepancies resolved**: Five discrepancies in `arXiv:2105.01825` (Proposition 2.2 at `r = 4, n ∈ {12, 13, 14, 15}`; table entry `n_13 = 54` and `n_4 = 16`, `n_5 = 21` threshold comparisons; Lemma 3.2's `\binom{r - j - 1}{j}` typo and free `y`; Theorem 3.1's proof step `n ≥ 2r → 2^{n - 1} ≥ 2 \binom{n}{r}`; and Proposition 3.3's `(unif 2 3).sum (unif 0 1)` counterexample at `r = 2, |loops| = 1`) are documented with Lean counterexamples and adjusted formulations in `## Formalization Notes`. Theorem 2.1 and Theorem 3.1 themselves both hold unconditionally as stated.

## Module Architecture

### Reusable Matroid & Tutte Polynomial Infrastructure

Located in `PaperLib/Combinatorics/Matroid/`:

- `UniformTutte.lean`: Tutte coefficient nonnegativity (`Matroid.tuttePoly_coeff_nonneg`), orthant nonnegativity and monotonicity (`Matroid.aeval_tuttePoly_nonneg`, `Matroid.aeval_tuttePoly_mono`), uniform matroid looplessness/colooplessness (`Matroid.unif_loopless_iff`, `Matroid.unif_dual_loopless_iff`), and exact Tutte polynomial evaluations for `unif r n`.
- `TutteEval.lean`: Direct-sum duality, cardinality, rank, and multiplicativity (`Matroid.sum_dual_eq`, `Matroid.sum_ncard_ground`, `Matroid.sum_rank_eq`, `Matroid.sum_tuttePoly`, `Matroid.sigma_tuttePoly`, `Matroid.sum'_tuttePoly`), duality (`Matroid.eval_tuttePoly_dual`), simplification invariance at `y = 0` (`Matroid.Loopless.aeval_tuttePoly_simplification_zero_right`, `Matroid.Simple.two_pow_rank_add_mul_le_eval_two_zero_tuttePoly`), high-`y`-degree expansion under cocircuit lower bounds (`Matroid.tuttePoly_eq_sum_y_pow_add_of_forall_isCocircuit`, `Matroid.aeval_sum_le_aeval_zero_left_of_forall_isCocircuit`), orthant lower bounds (`Matroid.pow_corank_le_aeval_zero_left`, `Matroid.pow_rank_le_aeval_zero_right`), and basis-count upper bounds (`Matroid.eval_one_one_tuttePoly_le_choose`, `Matroid.eval_one_one_tuttePoly_le_choose_sdiff_loops`, `Matroid.eval_one_one_tuttePoly_le_choose_sub_choose_of_isCocircuit`, `Matroid.Loopless.eval_one_one_tuttePoly_le_choose_simplification_mul_two_pow`).
- `MerinoWelsh.lean`: Additive Merino–Welsh inequality (`Matroid.MerinoWelshIneq`), no-broken-circuit evaluation (`Matroid.eval_two_zero_tuttePoly_eq_ncard_isNBC`) and strict positivity (`Matroid.eval_two_zero_tuttePoly_pos`, `Matroid.eval_zero_two_tuttePoly_pos`), direct sums of `U_{1, 2}` (`Matroid.IsDirectSumUnifOneTwo`), canonical conjecture (`Matroid.MerinoWelshConjecture`), unconditional low-rank and boundary-rank theorems (ranks `0`, `1`, corank `1`, full rank), and positive/sharpness witnesses.

### Paper-Specific Modules

Located in `Papers/arxiv_2105_01825/` (`namespace Papers.arxiv_2105_01825`) and exported by `Papers/arxiv_2105_01825.lean`:

| Paper Source Section (`main.tex`) | Module | Key Declarations (`Papers.arxiv_2105_01825.*`) |
|:--- |:--- |:--- |
| Section 1 (``, ``, lines 61–78) | `PaperLib/Combinatorics/Matroid/{UniformTutte,MerinoWelsh}.lean` | `Matroid.MerinoWelshIneq`, `Matroid.IsDirectSumUnifOneTwo`, `Matroid.MerinoWelshConjecture`, `Matroid.eval_two_zero_tuttePoly_eq_ncard_isNBC`, `Matroid.tuttePoly_coeff_nonneg` |
| Section 2 (``, Proposition ``, Lemma 2.3, table, calculus bound, lines 94–170) | `Papers/arxiv_2105_01825/BinomialGrowth.lean` | `densityThreshold`, `binomGapReal_forward_lt`, `binomGap_forward_lt`, `binomGapReal_add_one_pos`, `binomGap_add_one_pos`, `two_mul_choose_le_two_pow_sub_of_base`, `two_mul_choose_lt_two_pow_sub_of_base`, `sectionTwoTable`, `sectionTwoTable_valid_except_13`, `sectionTwoTable_r13_counterexample`, `sectionTwoTable_r13_repaired`, `logb_mul_logb_logb_ge`, `two_pow_add_one_le_factorial`, `not_two_mul_choose_le_two_pow_sub_at_four`, `two_mul_choose_le_two_pow_sub` |
| Section 2 (Theorem ``, fixed-rank finiteness remark, lines 84–90, 171–176) | `Papers/arxiv_2105_01825/Density.lean` | `eval_zero_two_ge_two_mul_eval_one_one_of_density`, `merinoWelshIneq_of_density`, `merinoWelshIneq_of_large_ground`, `finite_rank_conjecture_reduction`, boundary/sharpness witnesses |
| Section 3 (``, cocircuit duality, Theorem ``, Lemma 3.2, lines 189–221) | `Papers/arxiv_2105_01825/Cocircuits.lean` (& `TutteEval.lean`) | `isCocircuit_iff_compl_isFlat_rk_add_one_eq_rank`, `dual_loopless_iff_forall_not_singleton_isCocircuit`, `dual_loopless_iff_forall_two_le_isCocircuit`, `two_pow_sum_binom_eq`, `int_two_pow_sum_binom_eq`, `lemma_three_two_{lhs_typo,variable_y}_counterexample`, `eval_zero_two_ge_pow_of_forall_isCocircuit`, `merinoWelshIneq_of_forall_isCocircuit`, `cocircuits_proof_binom_counterexamples` |
| Section 3 (Proposition 3.3 loop conditions, lines 225–234) | `Papers/arxiv_2105_01825/LoopBounds.lean` | `not_merinoWelshIneq_loop_bound_r_eq_two`, `merinoWelshIneq_of_{rank_le_loops,five_le_rank_and_loops,rank_le_one_and_coloopless,two_mul_choose_sdiff_loops,rank_ne_two_and_loops,rank_sub_one_le_loops}` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2105_01825'
lake exe module-system 'Papers.arxiv_2105_01825'
```
