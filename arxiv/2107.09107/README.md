# Repetitions of Multinomial Coefficients and a Generalization of Singmaster's Conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Jean-Marie de Koninck, Nicolas Doyon, and
William Verreault, *Repetitions of multinomial coefficients and a generalization of Singmaster's
conjecture* (`arXiv:2107.09107v1`; *Integers* 21 (2021), Paper No. A34).

## Formalization Notes

All notes below refer to compiled LaTeX in `main.tex`
(`arXiv:2107.09107v1`; *Integers* 21 (2021), Paper No. A34).

1. **Proof of Theorem 2 (Section 2, lines 371–384) — largest-coordinate selection and multi-parameter count in $B$**:
   - *Source discrepancy*: For a tuple $\mathbf{M} = (M_1, \ldots, M_k) \in B$ sorted in nondecreasing order $M_1 \le \cdots \le M_k$ with sum $M = \sum_{i=1}^k M_i$, the text selects a prime $P$ satisfying $M_1 \le P < M$ (using $S = M - M_1$) and concludes that $P$ divides $a = M! / (M_1! \cdots M_k!)$, and subsequently bounds $\#B \le M - P$. When $M_1 \le P \le M_k$, the prime $P$ divides $M_k!$ and need not divide $a$; moreover, for $k \ge 3$, each fixed sum $m \in [P, M]$ can admit up to $O((\log a)^{k-2})$ distinct tuples in $B$ rather than a single tuple.
   - *Formalization resolution*: In `Papers/arxiv_2107_09107/UpperBound.lean` (`card_smallSumSortedFinset_eventually_le`), using $S_k = M - M_k$ in place of $S = M - M_1$ locates a prime $P$ satisfying $M_k < P < M$, which guarantees $P \nmid M_i!$ for every $i \in \{1, \ldots, k\}$ and hence $P \mid a$. Counting up to $(\lfloor \log_2 a \rfloor + 1)^{k-2}$ choices for $(m_0, \ldots, m_{k-3})$ per sum $m \in [P, M]$ yields $\#B = O((\log a)^{k - 13/10}) = O((\log a / \log \log a)^{k - 1})$, preserving the full statement of Theorem 2 (`isBigO_multinomialMultiplicity_log_div_log_log_pow`).

2. **Proof of Proposition 4 (Section 2, lines 473–481) — argument sum and multiplicity of the fourth denominator**:
   - *Source discrepancy*: In the proof of Proposition 4 for $k = 7$, the fourth displayed expression $\frac{m!}{23!\, 6!\, 4!\, 0!\, 11!\, 4!\, 0!\, (m-47)!}$ lists $8$ factorials in the denominator whose arguments sum to $23 + 6 + 4 + 0 + 11 + 4 + 0 + (m - 47) = m + 1 \ne m$ (and even if $m - 47$ is replaced by $m - 48$ so the sum equals $m$, the resulting multinomial coefficient equals $(m - 47) a(m) \ne a(m)$, while the multiset $\{23, 11, 6, 4, 4, 0, 0\}$ has two repeated pairs $(4, 4)$ and $(0, 0)$ giving $k! / 4$ permutations rather than $k! / 2$).
   - *Lean verification & formalization resolution*: Verified in `Papers/arxiv_2107_09107/LowerBounds.lean` (`errata_prop4_fourth_denominator_mismatch`), which checks at $m = 72$ that $23 + 6 + 4 + 0 + 11 + 4 + 0 + (72 - 47) = 73 \ne 72$ and $\binom{73}{23, 6, 4, 0, 11, 4, 0, 25} \ne \binom{72}{24, 12, 5, 3, 2, 1, 25}$. The statement of Proposition 4 ($\#\{a : N_k(a) \ge 7 k! / 2 + k(k - 1)\} = \infty$ for all $k \ge 7$) holds unconditionally and is proved in `Papers/arxiv_2107_09107/LowerBounds.lean` (`infinite_setOf_seven_halves_factorial_add_le_multinomialMultiplicity`) via the five sum-$29$ $6$-tuples $(0, 1, 4, 6, 7, 11)$, $(0, 2, 3, 5, 7, 12)$, $(1, 1, 2, 5, 9, 11)$, $(1, 1, 2, 6, 7, 12)$, and $(1, 2, 2, 3, 10, 11)$, which share the factorial product $0!\, 1!\, 4!\, 6!\, 7!\, 11!$ and contribute $k! + k! + k!/2 + k!/2 + k!/2 = 7 k! / 2$ permutations alongside the $k(k - 1)$ two-support tuples.

3. **Numerical witness for $N_3(a)$ (Section 2, line 504) — typographical `7!` for `17!`**:
   - *Source discrepancy*: For $a = 2\,671\,465\,728\,531\,600$, line 504 writes $a = \frac{37!}{7!\, 11!\, 9!}$, where $7 + 11 + 9 = 27 \ne 37$; line 508 gives the corresponding $4$-term denominator as $17!\, 11!\, 9!\, 0!$ ($17 + 11 + 9 = 37$).
   - *Formalization resolution*: Formalized with the corrected tuple $(17, 11, 9)$ in `Papers/arxiv_2107_09107/LowerBounds.lean` (`thirty_le_multinomialMultiplicity_three_witness`).

4. **Cited external Lemma 1 (Baker, Harman, and Pintz 2001) — substitution with unconditional $3/5$ short-interval primes in Theorem 2**:
   - *Formalization note*: Cited external Lemma 1 (Baker, Harman, and Pintz 2001, stating that $[x, x + x^{0.525}]$ contains a prime for $x > x_0$) is not formalized or axiomatized at exponent $0.525$. Instead, `Papers/arxiv_2107_09107/UpperBound.lean` replaces it in Theorem 2's proof with the weaker unconditional short-interval prime theorem `exists_prime_short_interval_three_fifths` (primes in $(x, x + x^{3/5}]$, derived from `PaperLib`'s Heath-Brown result `Nat.exists_prime_gt_and_le_add_rpow`) and adapts the split threshold to $(\log a)^{7/6}$, which yields the full unmodified statement of Theorem 2 (`isBigO_multinomialMultiplicity_log_div_log_log_pow`) under standard Lean axioms.

## Source & Attribution

- **Title**: *Repetitions of multinomial coefficients and a generalization of Singmaster's conjecture*
- **Author(s)**: Jean-Marie de Koninck, Nicolas Doyon, William Verreault
- **Copyright**: Copyright © 2021 Jean-Marie de Koninck, Nicolas Doyon, William Verreault (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.09107 (`arXiv:2107.09107v1`); *Integers* 21 (2021), Paper No. A34
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, remarks, propositions, theorems, Lemma 2, and explicit
numerical witnesses in `main.tex` (`arXiv:2107.09107v1`), proved completely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) (with cited external Lemma 1 replaced in
Theorem 2's proof by an unconditional $3/5$ short-interval prime bound):

- **Multiplicity function $N_k(a)$ and Singmaster's conjecture**: defines
  `Papers.arxiv_2107_09107.multinomialMultiplicity k a` as the cardinality of
  $\{\mathbf{m} \in \mathbb{N}^k : \binom{\sum_i m_i}{m_0, \ldots, m_{k-1}} = a\}$, connects
  $N_2(a)$ to `Nat.pascalMultiplicity a` and `Nat.SingmasterConjecture`, establishes monotonicity
  $N_k(a) \le N_{k+1}(a)$ for $a > 1$, evaluates $N_k(2) = \binom{k}{2}$, and proves $N_k(a) \ge k(k-1)$
  for $k \ge 2$ and $a > 2$.
- **Average and normal order (Theorem 1)**: proves $\sum_{1 < a \le M} N_k(a) = \binom{k}{2} +
  k(k-1)(M - 2) + O(M^{1/2} (\log M)^{k-1})$, $\lim_{M \to \infty} \frac{1}{M} \sum_{1 < a \le M}
  N_k(a) = k(k-1)$, and `Nat.HasNormalOrder` with normal order $k(k-1)$ for all $k \ge 2$.
- **Upper bounds (Proposition 1, Lemma 2, Theorem 2)**: proves both the elementary bound
  $N_k(a) = O((\log a)^{k-1})$ and the sharper bound $N_k(a) = O((\log a / \log \log a)^{k-1})$
  for every fixed $k \ge 2$. Cited external Lemma 1 (Baker, Harman, and Pintz 2001, primes in
  $[x, x + x^{0.525}]$) is not formalized at exponent $0.525$ and is replaced in Theorem 2's proof
  by the weaker unconditional short-interval prime theorem `exists_prime_short_interval_three_fifths`
  (primes in $(x, x + x^{3/5}]$, via `PaperLib`'s Heath-Brown result
  `Nat.exists_prime_gt_and_le_add_rpow`), yielding the full unmodified Theorem 2 under standard Lean
  axioms.
- **Large-multiplicity lower bounds & numerical witnesses (Propositions 2–4)**: proves
  $\#\{a \le x : N_k(a) \ge k!\} \gg x^{2 / ((k-1)(k-2))}$ for $k > 2$,
  $\#\{a : N_k(a) \ge 2 k! + k(k-1)\} = \infty$ for $k \ge 4$,
  $\#\{a : N_k(a) \ge 7 k! / 2 + k(k-1)\} = \infty$ for $k \ge 7$, and the explicit lower bounds
  $N_3(2671465728531600) \ge 30$ and $N_4(2671465728531600) \ge 180$.

## Module Map

| Module | Source Reference (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2107_09107/Defs.lean` | Section 1, Remark 1, Proposition 1, Lemma 2, Section 3 | `multinomialSet`, `multinomialFinset`, `multinomialMultiplicity`, `multinomialMultiplicity_two_eq_pascalMultiplicity`, `isBigO_multinomialMultiplicity_two_one_iff_singmasterConjecture`, `multinomialMultiplicity_two_arg`, `mul_sub_one_le_multinomialMultiplicity`, `isBigO_multinomialMultiplicity_log_pow`, `div_pow_le_multinomial` |
| `Papers/arxiv_2107_09107/AverageNormalOrder.lean` | Section 2, Theorem 1 | `sum_Ioc_one_multinomialMultiplicity`, `card_singleMajorFinset`, `isBigO_card_nonSingleMajorFinset`, `tendsto_average_multinomialMultiplicity`, `hasNormalOrder_multinomialMultiplicity`, `average_and_normal_order_multinomialMultiplicity` |
| `Papers/arxiv_2107_09107/UpperBound.lean` | Section 2, Theorem 2 (substituting cited external Lemma 1 with $3/5$ short-interval primes) | `exists_prime_short_interval_three_fifths`, `card_largeSumSortedFinset_eventually_le`, `card_smallSumSortedFinset_eventually_le`, `isBigO_multinomialMultiplicity_log_div_log_log_pow` |
| `Papers/arxiv_2107_09107/LowerBounds.lean` | Section 2, Propositions 2–4, numerical witnesses | `isBigO_rpow_card_le_factorial_multinomialMultiplicity`, `infinite_setOf_two_mul_factorial_add_le_multinomialMultiplicity`, `infinite_setOf_seven_halves_factorial_add_le_multinomialMultiplicity`, `thirty_le_multinomialMultiplicity_three_witness`, `one_hundred_eighty_le_multinomialMultiplicity_four_witness` |
