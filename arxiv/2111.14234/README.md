# Formalization of *On the Solution of the Equation $n = ak + bp_k$ by Means of an Iterative Method*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified during the formalization of Juan Luis Varona,
*On the Solution of the Equation $n = ak + bp_k$ by Means of an Iterative Method* (`arXiv:2111.14234`,
*Journal of Integer Sequences*, Vol. 24 (2021), Article 21.10.5, compiled source
`main.tex`).

### 1. Eventual Monotonicity of $a k + b p_k$ for $a < 0$ (Section 3.2)

- **Source location**: `main.tex`, Section 3.2,
  lines 504–507:
  > "Anyway, taking into account that $p_k \sim k \log k$ when $k \to \infty$, we have
  > $ak + bp_k \sim ak + bk\log k = (a+b\log k)k$.
  > Thus, $ak + bp_k$ is increasing with $k$ for $k$ big enough.
  > In particular, this ensures that, for fixed $a$, $b$ and $n$, the number of solutions of
  > $n = ak + bp_k$ is always finite."
- **Note**: The asymptotic equivalences $p_k \sim k \log k$ and
  $a k + b p_k \sim (a + b \log k) k$ are true (`isEquivalent_nthPrime1_mul_log` and
  `isEquivalent_linearPrime` in `GeneralCase.lean`), and they do imply $a k + b p_k \to +\infty$
  (`tendsto_linearPrime_atTop`) and hence finiteness of the solution set (`finite_eqSol`). However,
  an asymptotic equivalence $f(k) \sim (a + b \log k) k$ does not imply that $f(k)$ is eventually
  increasing: consecutive increments satisfy
  $$a(k+1) + b p_{k+1} - (a k + b p_k) = a + b(p_{k+1} - p_k).$$
  Whenever $a < -2 b$ and $p_{k+1} - p_k < -a/b$, the sequence decreases. By bounded gaps between
  primes (`Nat.exists_bounded_prime_gap`), there exists a constant $B \ge 2$ such that
  $p_{k+1} - p_k \le B$ occurs for infinitely many $k$. Thus, for every $b > 0$ and every
  $a \le -(b B + 1)$ (for example, $b = 1$ and $a = -B - 1$), $a k + b p_k$ decreases at infinitely
  many steps $k \to k + 1$ and is never eventually increasing. (Under the stronger hypothesis
  $-b < a$, $k \mapsto a k + b p_k$ is strictly increasing on all $k \ge 1$ by
  `strictMonoOn_linearPrime_of_neg_lt`.)
- **Formalized counterexample**: `not_eventually_monotone_linearPrime_neg_of_pos`,
  `not_eventually_monotone_linearPrime_neg`, and `not_forall_eventually_monotoneOn_linearPrime_neg`
  in [`Errata.lean`](Papers/arxiv_2111_14234/Errata.lean) (using `Nat.exists_bounded_prime_gap` from
  `PaperLib.NumberTheory.BoundedPrimeGaps.MaynardTao`).
- **Formalized statement**: Replace eventual monotonicity with divergence $a k + b p_k \to +\infty$
  (`tendsto_linearPrime_atTop` in [`GeneralCase.lean`](Papers/arxiv_2111_14234/GeneralCase.lean)), finiteness of the
  solution set (`finite_eqSol`), and the Chebyshev-derived explicit upper bound
  `linearPrimeSearchBound n a b` beyond which $n < a k + b p_k$ for every $k$
  (`linearPrimeSearchBound_spec`), all proved under standard Lean axioms.

### 2. Naive Post-$k^*$ Search Stopping Criterion for $a < 0$ (Section 3.2)

- **Source location**: `main.tex`, Section 3.2,
  lines 554–557:
  > "In practice, we can continue checking whether $k^*$, $k^*+1$, $k^*+2$, $\dots$ are solutions
  > or not of (4) until, when substituting in $ak+bp_k$, we get a value greater than $n$; actually, an
  > additional precaution is necessary: we must continue the checking until reaching values of $k$
  > for which the sequence $ak+bp_k$ is already increasing."
- **Note**: Because $k \mapsto a k + b p_k$ need not be eventually increasing for $a < 0$,
  there is in general no threshold where the sequence becomes permanently increasing (Section 1 above).
  Moreover, checking only until the first index $k > k^*$ where $a k + b p_k > n$ — even when also
  requiring a local increase $a(k - 1) + b p_{k-1} < a k + b p_k$ — can stop before an actual
  solution.
- **Concrete counterexample (standard axioms)**: Take $n = 7$, $a = -3$, $b = 1$
  (`stopping_exceed_counterexample` in [`Errata.lean`](Papers/arxiv_2111_14234/Errata.lean)). The iterative sequence
  $(k_j)$ takes values $4, 8, 11, 12, 14, 15, 15, \dots$, stabilizing at $k^* = 15$, where:
  - $k = 15$: $-3 \cdot 15 + p_{15} = -45 + 47 = 2 < 7$;
  - $k = 16$: $-3 \cdot 16 + p_{16} = -48 + 53 = 5 < 7$;
  - $k = 17$: $-3 \cdot 17 + p_{17} = -51 + 59 = 8 > 7$ (strictly increasing from $5$ to $8$ and exceeding $n = 7$);
  - $k = 18$: $-3 \cdot 18 + p_{18} = -54 + 61 = 7 = n$, so $k = 18$ is a solution.
- **Formalized statement**: Using Chebyshev's estimate $\pi(x) \le (\log 4)\,x / \log\sqrt{x} + \sqrt{x}$
  (`Chebyshev.pi_le_log4_mul_div`), `linearPrimeSearchBound n a b` in
  [`GeneralCase.lean`](Papers/arxiv_2111_14234/GeneralCase.lean) provides an explicit computable threshold such that every
  solution $s$ satisfies $k^* < s < \mathrm{linearPrimeSearchBound}(n, a, b)$
  (`eqSol_mem_Ico_succ_fixedPoint_searchBound` and `repaired_neg_search_summary` in
  [`Errata.lean`](Papers/arxiv_2111_14234/Errata.lean)). Thus scanning the finite interval
  `Finset.Ico (kStar + 1) (linearPrimeSearchBound n a b)` is guaranteed to find every solution in
  standard Lean axioms.

## Source & Attribution

- **Title**: *On the Solution of the Equation $n = ak + bp_k$ by Means of an Iterative Method*
- **Author(s)**: Juan Luis Varona
- **Copyright**: Copyright © 2021 Juan Luis Varona (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.14234 (`arXiv:2111.14234v1`); Journal of Integer Sequences, Vol. 24 (2021), Article 21.10.5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization (`Papers.arxiv_2111_14234`) covers Juan Luis Varona's paper `arXiv:2111.14234`
(source snapshot `main.tex`, *Journal of Integer Sequences*, Vol. 24
(2021), Art. 21.10.5) inside `namespace Papers.arxiv_2111_14234`:

- **Section 3.2 scope & repair (`GeneralCase.lean`, `Errata.lean`)**: Formalizes the valid Section
  3.2 results ($a k + b p_k \sim (a + b \log k) k$, $a k + b p_k \to +\infty$, finiteness of
  solutions, and the repaired Chebyshev-derived search cutoff `linearPrimeSearchBound`), alongside
  formal disproofs of eventual monotonicity (`not_eventually_monotone_linearPrime_neg`,
  `not_eventually_monotone_linearPrime_neg_of_pos`, and
  `not_forall_eventually_monotoneOn_linearPrime_neg`, via bounded gaps between consecutive primes in
  `PaperLib.NumberTheory.BoundedPrimeGaps.MaynardTao`).
- **Computational scope (`Examples.lean`)**: All inline examples from Section 1 (`n = 39, 51, 76, 41`),
  Section 3.1 ($n = 7k + 2p_k$ for $n \in \{10040, 10041, 10073, 10300, 10325, 10532\}$,
  $12660 = 3k + 2p_k$, $203 = 2k + p_k$, $1141 = 6k + p_k$), Section 3.2 ($n = -2k + p_k$,
  $-3k + p_k$, $-4k + p_k$, $3389 = -7k + p_k$), the small Fibonacci entries of Table 1
  ($F_{12}, F_{13}, F_{14}, F_{15}$), the amicable pair $(220, 284)$ with $220 = 41 + p_{41}$ and
  $284 = 51 + p_{51}$, and Euler's amicable pair $(1\,392\,368, 1\,464\,592)$ are verified in Lean.
  Larger Fibonacci rows in Table 1 ($F_{27}$ through $F_{70}$) and the prime-index identities
  $p_{99525} = 1\,292\,843$ and $p_{104283} = 1\,360\,309$ for Euler's pair are omitted due to the
  cost of certifying $\pi(x)$ at $x \approx 10^6$–$10^{14}$ inside the Lean kernel.

## Section-to-Module Mapping

| Paper Section / Labels | Formalized Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Sec. 2 | 1-indexed primes $p_k$, $\pi(x)$ on $\mathbb{R}$, iteration map, strict monotonicity of $k + p_k$, uniqueness | [`Basic.lean`](Papers/arxiv_2111_14234/Basic.lean): `nthPrime1`, `primeCountingReal`, `iterStep`, `iterSeq`, `EqSol`, `strictMonoOn_add_nthPrime1`, `unique_eqSol_one` |
| Sec. 1–2 (, , ) | Alternating convergence to a fixed point $k^*$ or a $2$-cycle $\{k', k' + 1\}$ with $n - k'$ prime ($n \ge 4$) | [`Basic.lean`](Papers/arxiv_2111_14234/Basic.lean): `antitone_iter_eventually_alternating`, `theo_iter` |
| Sec. 1–2 () | Fixed-point maximization, solvability equivalence, and non-existence of solutions in the $2$-cycle case | [`Basic.lean`](Papers/arxiv_2111_14234/Basic.lean): `theo_sol_fixedPoint`, `no_fixedPoint_of_cycle_one`, `theo_sol_cycle`, `theo_sol` |
| Sec. 3 (, ) | General iteration $k_{j+1} = \pi((n - a k_j)/b)$ and first-step monotonicity for $a > 0$ vs $a < 0$ | [`Basic.lean`](Papers/arxiv_2111_14234/Basic.lean), [`GeneralCase.lean`](Papers/arxiv_2111_14234/GeneralCase.lean): `iterStep_antitone_of_pos`, `iterStep_monotone_of_neg`, `iterSeq_one_le_zero_of_pos`, `iterSeq_zero_le_one_of_neg` |
| Sec. 3.1 (, , , ) | PNT asymptotics $k_0, k_1 \sim n/(b\log n)$, admissibility $k_1 \ge 1$, alternating convergence, gap bound $(2b - a)(k'' - k') < 2b$, complete characterization for $a \le b$, bracketing $k' < k < k''$ for $a > b$ | [`GeneralCase.lean`](Papers/arxiv_2111_14234/GeneralCase.lean): `isEquivalent_iterSeq_zero_pnt`, `isEquivalent_iterSeq_one_pnt`, `eventually_one_le_iterSeq_one`, `one_le_iterSeq_one_iff_four_le`, `iterSeq_pos_convergence`, `fixedPoint_pos_isGreatest`, `cycle_gap_bound_of_pos`, `cycle_gap_lt_div_of_lt_two_mul`, `cycle_succ_of_le`, `eqSol_between_cycle_of_pos`, `theo_sol_pos_of_le` |
| Sec. 3.2 () | Monotonicity for $-b < a$, $p_k \sim k \log k$, $a k + b p_k \sim (a + b \log k) k \to +\infty$, Chebyshev search cutoff, finiteness of solutions, monotone convergence $k_j \uparrow k^* < s$ | [`GeneralCase.lean`](Papers/arxiv_2111_14234/GeneralCase.lean): `strictMonoOn_linearPrime_of_neg_lt`, `isEquivalent_nthPrime1_mul_log`, `isEquivalent_linearPrime`, `tendsto_linearPrime_atTop`, `linearPrimeSearchBound`, `finite_eqSol`, `iterSeq_neg_converges`, `iterSeq_neg_lt_eqSol`, `iterSeq_neg_fixedPoint_not_eqSol` |
| Sec. 1, Table 1 ($12 \le m \le 15$), Sec. 3.1, Sec. 3.2, Sec. 4 | Explicit trajectories, multi-solution $a < 0$ equations, and amicable pairs $(220, 284)$, $(1\,392\,368, 1\,464\,592)$ | [`Examples.lean`](Papers/arxiv_2111_14234/Examples.lean): `eqSol_39`, `iterSeq_51`, `no_eqSol_51`, `iterSeq_76`, `iterSeq_41`, `iterSeq_fib_12`–`15`, `iterSeq_7_2_*`, `iterSeq_3_2_12660`, `iterSeq_2_1_203`, `iterSeq_6_1_1141`, `eqSol_neg*`, `iterSeq_neg7_3389`, `IsAmicablePair`, `amicable_220_284`, `amicable_1392368_1464592` |
| Sec. 3.2 formalization notes | Disproof of eventual monotonicity when $a < 0$, stopping-rule counterexample, and repaired finite search interval $[k^* + 1, \mathrm{linearPrimeSearchBound}(n, a, b))$ | [`Errata.lean`](Papers/arxiv_2111_14234/Errata.lean), `## Formalization Notes`: `not_eventually_monotone_linearPrime_neg`, `stopping_exceed_counterexample`, `eqSol_mem_Ico_succ_fixedPoint_searchBound`, `repaired_neg_search_summary` |
