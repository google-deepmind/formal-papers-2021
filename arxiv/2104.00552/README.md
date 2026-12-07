# Formalization of `arXiv:2104.00552`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Using Graph Theory to Derive Inequalities for the Bell Numbers* by
Alain Hertz, Anaelle Hertz, and Hadrien Mélot (`arXiv:2104.00552`, *Journal of Integer
Sequences*, 24 (2021), Article 21.10.6), compiled from `ArticleBellSubmissionRevised.tex`
(lines 1–783).

## Formalization Notes

All line citations below refer to the compiled text (`L1`–`L783` before `\end{document}`, excluding `%`-commented material) of `ArticleBellSubmissionRevised.tex` for Alain Hertz, Anaelle Hertz, and Hadrien Mélot, *Using Graph Theory to Derive Inequalities for the Bell Numbers* (`arXiv:2104.00552`; *Journal of Integer Sequences*, 24 (2021), Article 21.10.6).

### 1. Tree Graphical Stirling Numbers (`Section 2`, `L191`)

- **Compiled statement**: Before Proposition `prop:2`, line `L191` writes that if $G$ is a tree of order $n$, then $S(G, k) = \genfrac{\{}{\}}{0pt}{}{n - 1}{k}$ for $k = 1, \dots, n$.
- **Note**: In the proof of Proposition `prop:2` immediately following (`L195`), the paper uses the correct shifted identity $S(G, k) = \genfrac{\{}{\}}{0pt}{}{n - 1}{k - 1}$. At $k = n$ (for $n \ge 1$), every tree has a unique $n$-color partition ($S(G, n) = 1$), whereas $\genfrac{\{}{\}}{0pt}{}{n - 1}{n} = 0$.
- **Counterexample and formalization**:
  - Counterexample: [`erratum_tree_stirling_index`](Papers/arxiv_2104_00552/Errata.lean) exhibits the tree `SimpleGraph.pathGraph 3` ($n = 3$) at $k = 3$, where `(SimpleGraph.pathGraph 3).colorPartitionCount 3 = 1` and `(Nat.card (Fin 3) - 1).stirlingSecond 3 = 0`.
  - Amended statement: [`duncan_tree_colorPartitionCount`](Papers/arxiv_2104_00552/Basic.lean) proves $S(T, k) = \genfrac{\{}{\}}{0pt}{}{n - 1}{k - 1}$ for every finite tree $T$ and $k \ge 1$.

### 2. Specialization $p = 1$ of Corollary `cor:9` (`Section 3`, `L337`–`L341`)

- **Compiled statement**: In the second example after Corollary `cor:9` (`L337`–`L341`), the paper writes that setting $p = 1$ in `cor:9` gives
  $$(B_n + B_{n+1} + B_{n+2})(B_n + B_{n+1}) < (B_{n-1} + B_n + B_{n+1})(B_{n+1} + B_{n+2}).$$
- **Note**: Setting $p = 1$ in `cor:9` (`L314`–`L320`) yields sums over $i \in \{0, 1, 2\}$ weighted by $\binom{2}{i}$, so the middle terms carry coefficient $2 = \binom{2}{1}$:
  $$(B_n + 2B_{n+1} + B_{n+2})(B_n + B_{n+1}) < (B_{n-1} + 2B_n + B_{n+1})(B_{n+1} + B_{n+2}),$$
  which reduces algebraically to $(B_n + B_{n+1})^2 < (B_{n-1} + B_n)(B_{n+1} + B_{n+2})$ rather than $B_n(B_n + B_{n+1}) < B_{n-1}(B_{n+1} + B_{n+2})$. Moreover, the binomial inequality at $p = 1$ does not algebraically entail the displayed inequality for general positive integer sequences, although the displayed inequality itself is true for the Bell numbers via strict log-convexity (as noted alongside the example at `L337`).
- **Counterexample and formalization**:
  - Counterexamples: [`erratum_cor_nine_p_one_values`](Papers/arxiv_2104_00552/Errata.lean) evaluates the `cor:9` ($p = 1, n = 1$) products as $30$ and $35$ versus the displayed products $24$ and $28$; [`erratum_cor_nine_p_one_sequence`](Papers/arxiv_2104_00552/Errata.lean) gives $(b_0, b_1, b_2, b_3) = (2, 5, 4, 10)$ satisfying the binomial inequality ($207 < 224$) while failing the displayed inequality ($171 < 154$ is false).
  - Formalized statements: [`cor_nine_p_one`](Papers/arxiv_2104_00552/PathTailInequalities.lean) proves the exact $p = 1$ specialization of `cor:9`, and [`bell_mul_bell_add_lt`](Papers/arxiv_2104_00552/PathTailInequalities.lean) proves the displayed inequality for all $n \ge 1$ from strict log-convexity (`bell_sq_lt_bell_mul_bell`).

### 3. Binomial Coefficients in Lemma `lem:16` and Cycle-Shift Proof (`Section 3`, `L435`–`L446`, `L601`–`L654`)

- **Compiled statement**: Lemma `lem:16` (`L435`–`L446`) writes
  $$\mathcal{B}(H_{n,r} \cup p K_1) = \sum_{i=0}^{(n-3)/2} \binom{(n-3)/2}{i} \mathcal{B}(H_{3, 2i+r} \cup p K_1)$$
  for odd $n \ge 3$ (and $\binom{(n-4)/2}{i}$ for even $n \ge 4$, plus $\mathcal{B}(P_{2+r} \cup p K_1)$), and similarly for $\mathcal{T}$. The proof of the cycle-shift theorem (`L586`) then invokes these binomial coefficients in Case 1 (`L601`–`L617`) and Case 2 (`L636`–`L654`).
- **Note**: The two-step recurrence proved in `lem:16` (`L458`–`L464`),
  $$\mathcal{B}(H_{n,r} \cup p K_1) = \mathcal{B}(H_{3, n - 3 + r} \cup p K_1) + \mathcal{B}(H_{n - 2, r} \cup p K_1),$$
  telescopes with unit coefficients equal to $1$ at every index $i$ (as the paper itself uses at `L481`–`L491` and `L596`, `L628`–`L630` when $r = 0$). Whenever $n \ge 7$ (odd) or $n \ge 8$ (even), the middle binomial coefficients $\binom{(n-3)/2}{i}$ or $\binom{(n-4)/2}{i}$ exceed $1$. Consequently, the intermediate binomial identities in `L601`–`L617` and `L636`–`L654` do not hold for $n \ge 9$ (odd) or $n \ge 10$ (even), although the theorem statement $\mathcal{A}(C_{n-2} \cup (p+2) K_1) < \mathcal{A}(C_n \cup p K_1)$ itself remains true for all $n \ge 5$ and $p \ge 0$ when proved using the unit-coefficient expansion.
- **Counterexample and formalization**:
  - Counterexamples: [`erratum_lem_sixteen_odd`](Papers/arxiv_2104_00552/Errata.lean) verifies $\mathcal{B}(H_{7,0}) = 162 \neq 172$ and $\mathcal{T}(H_{7,0}) = 714 \neq 751$; [`erratum_lem_sixteen_even`](Papers/arxiv_2104_00552/Errata.lean) verifies $\mathcal{B}(H_{8,0}) = 715 \neq 752$ and $\mathcal{T}(H_{8,0}) = 3426 \neq 3577$; [`erratum_cycle_shift_proof_odd`](Papers/arxiv_2104_00552/Errata.lean) verifies at $n = 9, p = 0$ that $\mathcal{B}(C_7 \oplus_g 2 K_1) = 5014 \neq 5249$; [`erratum_cycle_shift_proof_even`](Papers/arxiv_2104_00552/Errata.lean) verifies at $n = 10, p = 0$ that $\mathcal{B}(C_8 \oplus_g 2 K_1) = 25290 \neq 26303$.
  - Amended statements: [`lem_sixteen_repaired`](Papers/arxiv_2104_00552/Tadpole.lean) (and parity variants `graphicalBell_tadpoleGraph_sum_bot_of_odd`, `graphicalBell_tadpoleGraph_sum_bot_of_even`, etc.) and [`thm_cycle_shift_lt`](Papers/arxiv_2104_00552/CycleInequalities.lean).

### 4. Equality at $n = 3$ in Theorem `thm:18`, Its Corollary/Example, and Section 4 Bullet 4 (`L476`, `L497`, `L514`–`L518`, `L695`–`L697`)

- **Compiled statements**: Theorem `thm:18` (`L476`) and its Corollary (`L497`) state strict inequality `<` for all $n \ge 3$ and $p \ge 0$; the $p = 0$ Example (`L514`–`L518`) and Section 4 bullet 4 (`L695`–`L697`) state strict inequality `<` for $n \ge 3$ (and all $n \ge 2$).
- **Note**: When $n = 3$, $H_{3, n - 3} = H_{3, 0}$ is isomorphic to $C_3$, so $C_3 \cup p K_1 \simeq_g H_{3, 0} \cup p K_1$ and $\mathcal{A}(C_3 \cup p K_1) = \mathcal{A}(H_{3, 0} \cup p K_1)$ for every $p \ge 0$ (both sides equal $3$ when $p = 0$). Strict inequality holds for $n \ge 4$ (and also at $n = 2$ in the $p = 0$ specialization), while weak inequality $\le$ holds for all $n \ge 3$ (resp. $n \ge 2$).
- **Counterexample and formalization**:
  - Counterexamples: [`erratum_thm_eighteen_at_three`](Papers/arxiv_2104_00552/Errata.lean), [`erratum_cor_eighteen_at_three`](Papers/arxiv_2104_00552/Errata.lean), and [`erratum_example_eighteen_at_three`](Papers/arxiv_2104_00552/Errata.lean).
  - Amended statements: [`thm_eighteen_eq_three`](Papers/arxiv_2104_00552/CycleInequalities.lean), [`thm_eighteen_repaired`](Papers/arxiv_2104_00552/CycleInequalities.lean) ($n \ge 4$), [`thm_eighteen_le`](Papers/arxiv_2104_00552/CycleInequalities.lean) ($n \ge 3$), together with `cor_eighteen_*`, `cor_eighteen_p_zero_*`, and `conclusion_four_*`.

## Source & Attribution

- **Title**: *Using Graph Theory to Derive Inequalities for the Bell Numbers*
- **Author(s)**: Alain Hertz, Anaelle Hertz, Hadrien Mélot
- **Copyright**: Copyright © 2021 Alain Hertz, Anaelle Hertz, Hadrien Mélot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.00552 (`arXiv:2104.00552v2`); Journal of Integer Sequences, 24 (2021), 21.10.6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, propositions, lemmas, theorems, corollaries, examples, and
concluding Bell-number inequalities in the compiled paper are formalized in Lean 4 inside
`namespace Papers.arxiv_2104_00552` on canonical `Mathlib` and `PaperLib` carriers.

## Module Structure & Source Correspondence

| Module | Paper Section(s) | Main Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2104_00552.lean](Papers/arxiv_2104_00552/) | Full paper umbrella | Re-exports all modules below |
| [Basic.lean](Papers/arxiv_2104_00552/Basic.lean) | Sections 1–2 (`rec_minusk`–`rec_plus`, `prop:1`–`prop:7`) | `seqTwoBell`, `seqAvgBell`, `bell_values`, `seqTwoBell_values`, `dobinski_bell`, `colorPartitionCount_cycleGraph_five`, `avgColorCount_cycleGraph_five`, deletion-contraction identities, `prop_one`, `duncan_tree_colorPartitionCount`, `prop_two`–`prop_seven`, `section_two_joint_nonvacuity` |
| [Tadpole.lean](Papers/arxiv_2104_00552/Tadpole.lean) | Section 3 ($H_{n,r}$, `lem:16`, `lem:15`) | `tadpoleGraph`, `isoTadpoleZero`, `isoTadpoleThree`, `*_tadpoleGraph_*`, `lem_sixteen_repaired`, `lem_fifteen`, `avgColorCount_tadpoleGraph_three_sum_bot_lt`, `avgColorCount_pathGraph_sum_lt` |
| [PathTailInequalities.lean](Papers/arxiv_2104_00552/PathTailInequalities.lean) | Section 3 (Theorem `L301`, `cor:9`, `Examples`, `thm:10`, Corollary & Example) | `avgColorCount_pathGraph_sum_bot_succ_right_lt`, `cor_nine`, `bell_sq_lt_bell_mul_bell`, `alzer_bell_log_convexity_identity`, `cor_nine_p_one`, `bell_mul_bell_add_lt`, `thm_ten`, `cor_ten`, `cor_ten_p_zero` |
| [CycleInequalities.lean](Papers/arxiv_2104_00552/CycleInequalities.lean) | Section 3 (`thm:18`, `thm:12`, cycle-shift theorem & corollaries), Section 4 (`Conclusion`) | `thm_eighteen_eq_three`, `thm_eighteen_repaired`, `thm_eighteen_le`, `cor_eighteen_*`, `cor_eighteen_p_zero_*`, `thm_twelve`, `cor_twelve`, `cor_twelve_p_zero`, `thm_cycle_shift_lt`, `cor_cycle_shift`, `cor_cycle_shift_p_zero`, `conclusion_one`–`conclusion_six` |
| [Errata.lean](Papers/arxiv_2104_00552/Errata.lean) | Counterexamples for compiled discrepancies | `erratum_tree_stirling_index`, `erratum_cor_nine_p_one_*`, `erratum_lem_sixteen_*`, `erratum_cycle_shift_proof_*`, `erratum_thm_eighteen_at_three`, `erratum_cor_eighteen_at_three`, `erratum_example_eighteen_at_three` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
```
