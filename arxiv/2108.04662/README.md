# Properties of Higher-Order Prime Number Sequences

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Michael P. May**, *Properties of Higher-Order Prime Number Sequences*,
Missouri Journal of Mathematical Sciences, Vol. 32, No. 2 (Fall 2020), DOI
`10.35834/2020/3202158`, `arXiv:2108.04662v2`.

## Formalization Notes

Source: Michael P. May, *Properties of Higher-Order Prime Number Sequences*, Missouri Journal of
Mathematical Sciences, Vol. 32, No. 2 (Fall 2020), DOI `10.35834/2020/3202158`,
`arXiv:2108.04662v2` (`Higher_Order_Prime_Number_Sequences.tex`).

All numbered theorems of `arXiv:2108.04662v2` (Theorem 1.1, Theorem 2.1, and Theorem 6.1) hold as
stated without additional hypotheses. Below we record three minor proof and notation discrepancies
encountered during formalization, together with their verified Lean counterexamples and repaired
formulations.

---

### 1. Intermediate Inequality $q > p_{q_n}$ in the Proofs of Theorems 1.1 and 6.1

- **Source location (`arXiv:2108.04662v2`)**:
  - Section 1, proof of Theorem 1.1 (`Higher_Order_Prime_Number_Sequences.tex`, line 135).
  - Section 6, proof of Theorem 6.1 (`Higher_Order_Prime_Number_Sequences.tex`, line 477).
- **Observation**:
  In the proof of Theorem 1.1, $q_1 < \dots < q_n$ denote the $n$ smallest elements of $I$,
  $p_{q_1} < \dots < p_{q_n}$ denote the $n$ smallest elements of $\mathbb{P}_I$, and $q$ is chosen
  as the smallest prime distinct from $q_1, \dots, q_n$ and $p_{q_1}, \dots, p_{q_n}$. Line 135
  states *"Now we assumed that $q > p_{q_n}$"*, and line 477 repeats the same step for
  $\mathbb{P}^{(i)} \subseteq P^{(i)}$. Choosing $q$ outside $\{q_1, \dots, q_n, p_{q_1}, \dots,
  p_{q_n}\}$ does not by itself force $q > p_{q_n}$:
  - For Theorem 1.1 at $n = 2$, the two smallest elements of $I = \mathbb{P}'$ are $q_1 = 2$ and
    $q_2 = 5$, with $p_{q_1} = 3$ and $p_{q_2} = 11$; the least prime outside $\{2, 5, 3, 11\}$ is
    $q = 7 < 11 = p_{q_2}$.
  - For Theorem 6.1 at $i = 2, n = 2$, the two smallest elements of $\mathbb{P}^{(2)}$ are
    $q_1 = 3$ and $q_2 = 11$, with $p_{q_1} = 5$ and $p_{q_2} = 31$; the least element of $P^{(2)}$
    outside $\{3, 11, 5, 31\}$ is $q = 17 < 31 = p_{q_2}$.
- **Lean counterexamples**:
  - `Nat.least_remaining_prime_step_two_lt` (`Papers/arxiv_2108_04662/Defs.lean`)
  - `Nat.least_remaining_higherOrder_two_step_two_lt` (`Papers/arxiv_2108_04662/GeneralCase.lean`)
- **Resolution**:
  Both Theorem 1.1 and Theorem 6.1, as well as the greedy characterization that the least remaining
  element $q$ belongs to $I$ (resp. $\mathbb{P}^{(i)}$), hold unconditionally without assuming
  $q > p_{q_n}$: if $q = p_r$ with $r \in I$ (resp. $r \in \mathbb{P}^{(i)}$), then $r < p_r = q$,
  $r \notin \{q_1, \dots, q_n\}$ because $q \notin \{p_{q_1}, \dots, p_{q_n}\}$, and
  $r \notin \{p_{q_1}, \dots, p_{q_n}\}$ by disjointness of $I$ and $\mathbb{P}_I$, contradicting
  minimality of $q$. See `Nat.existsUnique_primeIndexPartition` and
  `Nat.least_remaining_prime_mem_primeIndexSet` in `Defs.lean`, and
  `Nat.existsUnique_higherOrderPrimePartition` and
  `Nat.least_remaining_higherOrderPrime_mem_alternatingPrimeClass` in `GeneralCase.lean`.

---

### 2. Zero-Valued Rows in Lateral Cross-Summation Set Expressions

- **Source location (`arXiv:2108.04662v2`)**:
  - Section 2, Table 1 discussion (`Higher_Order_Prime_Number_Sequences.tex`, lines 209–218).
  - Section 3, N-sieve summary (`Higher_Order_Prime_Number_Sequences.tex`, line 310).
  - Section 4, N-sieve of $\mathbb{P}$ (`Higher_Order_Prime_Number_Sequences.tex`, line 353).
- **Observation**:
  Lines 217 and 310 write $\mathbb{P}' = \{\sum_{n=1}^\infty (-1)^{n-1} p_r^{(n)}\}_{r=1}^\infty$,
  and line 353 writes $\mathbb{P}'' = \{\sum_{n=2}^\infty (-1)^n p_r^{(n)}\}_{r=1}^\infty$.
  - Under the Table 1 row-alignment convention stated on line 214 (`Nat.primeTableEntry`), row $r$
    places $p_r$ in column $n$ when $p_r \in P^{(n)}$ and $0$ otherwise. Every row series then has
    finite support and converges (`Nat.summable_primeTableRow`,
    `Nat.summable_primeTableRowFromTwo`), but any row with $p_r \notin \mathbb{P}'$ evaluates to
    $0$ (as displayed in Table 1, line 188, row `(2)`, where $+3 - 3 = 0$, and line 191, row `(5)`,
    where $+11 - 11 + 11 - 11 = 0$). Hence the unfiltered image over all $r \ge 1$ contains $0$,
    whereas $0 \notin \mathbb{P}' \subseteq \mathbb{P}$ (and similarly row $r = 1$ gives $0 \notin
    \mathbb{P}''$ in line 353).
  - Under the alternative sequence-index reading $p_r^{(n)} = p^{(n)}_r$ (the $r$-th element of
    $P^{(n)}$), $p_r^{(n)} \ge r + n \to \infty$ as $n \to \infty$, so the alternating series in
    $\mathbb{Z}$ does not converge for any $r \ge 1$.
- **Lean counterexamples**:
  - `Nat.zero_mem_image_primeRowAlternatingSum` (`Papers/arxiv_2108_04662/AlternatingSum.lean`)
  - `Nat.zero_mem_image_primeRowAlternatingSumFromTwo`
    (`Papers/arxiv_2108_04662/AlternatingSum.lean`)
  - `Nat.not_summable_alternating_iterate_oneIndexedPrime`
    (`Papers/arxiv_2108_04662/AlternatingSum.lean`)
- **Resolution**:
  Retaining the positive (nonzero) lateral row sums recovers $\mathbb{P}'$ and $\mathbb{P}''$
  exactly; see `Nat.primeRowAlternatingSum_eq_ite`, `Nat.primeRowAlternatingSumFromTwo_eq_ite`,
  `Nat.primeIndexSet_eq_pos_primeRowAlternatingSum`, and
  `Nat.primeComplementSet_eq_pos_primeRowAlternatingSumFromTwo` in `AlternatingSum.lean`.

---

### 3. Unit $1$ in Ring No. 1 of the Venn Diagram Description

- **Source location (`arXiv:2108.04662v2`)**:
  - Section 5, Venn diagram description (`Higher_Order_Prime_Number_Sequences.tex`, lines 422 and
    429).
- **Observation**:
  Line 422 identifies the outermost ring $\mathbb{C}$ as the composite numbers, and line 429 writes
  `Ring No. 1:` $\mathbb{N} - \mathbb{P} = \mathbb{C}$. Under the paper's $1$-indexed natural
  number convention $\mathbb{N} = \{1, 2, 3, \dots\}$ (lines 76, 158, 279, and Table 2), the number
  $1$ belongs to $\mathbb{N} \setminus \mathbb{P}$ while $1$ is neither prime nor composite.
- **Lean counterexamples**:
  - `Nat.one_mem_posNatSet_sdiff_primeSet_and_notMem_compositeSet`
    (`Papers/arxiv_2108_04662/GeneralCase.lean`)
  - `Nat.posNatSet_sdiff_primeSet_ne_compositeSet` (`Papers/arxiv_2108_04662/GeneralCase.lean`)
- **Resolution**:
  On $\{1, 2, 3, \dots\}$ we have $\mathbb{N} \setminus \mathbb{P} = \mathbb{C} \cup \{1\}$
  (`Nat.posNatSet_sdiff_primeSet` in `Defs.lean`), and restricting to integers $\ge 2$ gives
  $\{n \in \mathbb{N} \mid 2 \le n\} \setminus \mathbb{P} = \mathbb{C}$
  (`Nat.two_le_sdiff_primeSet_eq_compositeSet` in `GeneralCase.lean`).

## Source & Attribution

- **Title**: *Properties of Higher-Order Prime Number Sequences*
- **Author / Creator**: Michael P. May
- **Copyright**: Copyright © 2020–2021 Michael P. May (retained under the source license)
- **Source**: [https://arxiv.org/abs/2108.04662v2](https://arxiv.org/abs/2108.04662v2)
  (`arXiv:2108.04662v2`); published in *Missouri Journal of Mathematical Sciences*, Vol. 32, No. 2
  (Fall 2020), DOI [https://doi.org/10.35834/2020/3202158](https://doi.org/10.35834/2020/3202158)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical
  summary [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  full legal code
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is licensed on an "as-is" basis without warranties
  of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of
  `CC BY 4.0`.
- **Adaptation / Modification Notice**: The Lean 4 modules under `Papers/arxiv_2108_04662/`,
  together with `README.md`, are an AI-generated formalization adapted and modified from the
  `arXiv:2108.04662v2` LaTeX preprint.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by Michael
  P. May or any licensor of the original article.

## Mathematical Scope

This formalization covers all six mathematical sections of `arXiv:2108.04662v2` unconditionally in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems and no unproven conjecture hypotheses:

1. **Self-indexing partition of the primes (Section 1, Theorem 1.1)**: Defining the $1$-indexed
   prime enumeration $p_n$ (`Nat.oneIndexedPrime`), prime-indexed subsets $\mathbb{P}_I = \{p_n
   \mid n \in I,\, 1 \le n\}$ (`Nat.primeSubseq`), and the descending tower of $k$-th order prime
   sets $P^{(k)}$ (`Nat.higherOrderPrimeSet`), we prove that there exists a unique subset
   $I \subseteq \mathbb{P}$ (`Nat.primeIndexSet`, $\mathbb{P}'$, OEIS A333242) partitioning
   $\mathbb{P}$ into $I$ and $\mathbb{P}_I$ (`Nat.primeComplementSet`, $\mathbb{P}''$, OEIS
   A262275); see `Nat.existsUnique_primeIndexPartition`.
2. **Alternating set sums and lateral cross-summation (Section 2, Theorem 2.1)**: Modeling finite
   and infinite alternating set operations (`Set.partialAlternatingSum`, `Set.alternatingSum`), we
   define the higher alternating prime classes $\mathbb{P}^{(i)}$ (`Nat.alternatingPrimeClass`),
   prove Theorem 2.1 (`Nat.primeIndexSet_eq_alternatingSum`) and the companion alternating-sum
   representation of $\mathbb{P}''$ (`Nat.primeComplementSet_eq_alternatingSum`), and formalize the
   convergent Table 1 lateral row sums (`Nat.primeTableEntry`, `Nat.primeRowAlternatingSum`,
   `Nat.primeIndexSet_eq_pos_primeRowAlternatingSum`).
3. **The N-sieve on $\mathbb{N}$ and $\mathbb{P}$ (Section 3 and Section 4)**: We formalize both
   the canonical N-sieve operator $\lfloor \underline{S} \rfloor$ (`Nat.nSieve`) and the
   step-by-step sequential elimination algorithm (`Nat.nSieveState`, `Nat.nSieveSubscript`,
   `Nat.nSieveTerm`), proving strict monotonicity and exact range agreement on every infinite subset
   of the positive integers, $\lfloor \underline{\mathbb{N}} \rfloor = \mathbb{P}'$
   (`Nat.nSieve_posNatSet`), the exact Table 2 trace on $\{1, \dots, 100\}$
   (`Nat.table_nSieve_posNatSet_100`), and $\lfloor \underline{\mathbb{P}} \rfloor = \mathbb{P}''$
   (`Nat.nSieve_primeSet`).
4. **Higher-order N-sieves, Venn annuli, and the general partition (Sections 4–6, Theorem 6.1)**:
   We establish $\lfloor \underline{P^{(i)}} \rfloor = \mathbb{P}^{(i+1)} =
   \mathbb{P}_{\dots \mathbb{P}_I}$ (`Nat.nSieve_higherOrderPrimeSet`,
   `Nat.alternatingPrimeClass_succ_eq_iterate_primeSubseq`), the difference and disjoint-union
   decompositions of $P^{(k)}$ into consecutive N-sieved sets, infinitude of every prime-order
   annulus $P^{(i)} \setminus P^{(i+1)}$ and strict inclusions for Rings No. 2–6, the general
   existence and uniqueness Theorem 6.1 (`Nat.existsUnique_higherOrderPrimePartition`), and the
   disjointness of each already N-sieved class $\mathbb{P}^{(i)}$ from its prime-indexed image.

Minor proof-step and notation notes encountered during formalization are documented with Lean
witnesses in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2108.04662v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 & Eqs. (2.3)–(2.7): Higher-order primes & Theorem 1.1 | `Papers/arxiv_2108_04662/Defs.lean` | `Nat.oneIndexedPrime`, `Nat.primeSubseq`, `Nat.higherOrderPrimeSet`, `Nat.primeOrder`, `Nat.existsUnique_primeIndexPartition`, `Nat.primeIndexSet`, `Nat.primeComplementSet` |
| Section 2: Alternating set sums, Table 1 lateral sums & Theorem 2.1 | `Papers/arxiv_2108_04662/AlternatingSum.lean` | `Set.partialAlternatingSum`, `Set.alternatingSum`, `Nat.alternatingPrimeClass`, `Nat.primeIndexSet_eq_alternatingSum`, `Nat.primeComplementSet_eq_alternatingSum`, `Nat.primeRowAlternatingSum`, `Nat.primeIndexSet_eq_pos_primeRowAlternatingSum` |
| Section 3 & Section 4 (first half): N-sieve algorithm, Table 2 & $\lfloor \underline{\mathbb{P}} \rfloor$ | `Papers/arxiv_2108_04662/NSieve.lean` | `Nat.nSieve`, `Nat.nSieve_unique`, `Nat.nSieveTerm`, `Nat.range_nSieveTerm_eq_nSieve`, `Nat.nSieve_posNatSet`, `Nat.table_nSieve_posNatSet_100`, `Nat.nSieve_primeSet` |
| Sections 3–6: Higher-order N-sieves, Venn annuli & Theorem 6.1 | `Papers/arxiv_2108_04662/GeneralCase.lean` | `Nat.nSieve_higherOrderPrimeSet`, `Nat.nSieve_higherOrderPrimeSet_two`, `Nat.nSieve_higherOrderPrimeSet_three`, `Nat.higherOrderPrimeSet_sdiff_ssubset_alternatingPrimeClass`, `Nat.existsUnique_higherOrderPrimePartition`, `Nat.alternatingPrimeClass_sdiff_nSieve` |
