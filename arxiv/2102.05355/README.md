# Formalization of `arXiv:2102.05355v1`: Partitions into $d$-th Powers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maciej Ulas, *"Some observations and speculations on partitions into $d$-th powers"* (`arXiv:2102.05355v1`).

## Source & Attribution

- **Title**: *Some observations and speculations on partitions into $d$-th powers*
- **Author(s)**: Maciej Ulas
- **Copyright**: Copyright © 2021 Maciej Ulas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.05355 (`arXiv:2102.05355v1`); DOI: https://doi.org/10.1017/S0004972721000034; Cambridge University Press Mathematics (Rank #144)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, generating-series identities, infinite Euler products, congruences, partition identities, recurrences, computational cutoff bounds, and counterexamples and sharp repairs for three source formula discrepancies are formalized and proved in Lean 4.
- The open conjectures and open questions stated in Section 3 of the paper (``, ``, the arithmetic-progression congruence question, the strict eventual convexity conjecture, and the strict eventual log-concavity conjecture) are formalized as explicit `Prop` predicates, together with proved implications to eventual convexity and eventual log-concavity and concrete small-index threshold bounds.
- Experimental Mathematica residue tables (`Tables 1–4` for $n \le 10^5$ / $10^6$) and heuristic threshold estimates ($N_2 = 379, N_3 = 6769, N_4 = 239603$ and $M_2 = 1042, M_3 = 15656, M_4 = 637855$) in Section 3 are empirical observations motivating the conjectures; the formalization verifies the exact truncation cutoff bounds (`317`, `100`, `32`, `16`) and small-index residue counts and threshold lower bounds (`N₂ ≥ 5`, `M₂ ≥ 4`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The open conjectures and questions of Section 3 (`InfinitelyManyModConjecture`, `EquidistributedModQuestion`, `HasArithProgCongruence`, `ArithProgCongruenceQuestion`, `StrictConvexityConjecture`, `StrictLogConcavityConjecture`) are formalized as explicit `Prop` definitions and passed as hypotheses to `eventual_convex_of_strictConvexityConjecture`, `eventual_logConcave_of_strictLogConcavityConjecture`, and `eventual_neg_log_convex_of_strictLogConcavityConjecture`.

## Formalization Notes

Three minor typographical or boundary discrepancies in the compiled formulas of `main.tex` (`arXiv:2102.05355v1`) were identified during formalization; in each case a formal counterexample to the literal statement and a proof of the sharp repair are included under standard Lean axioms:

1. **Chinese Remainder Theorem congruence system (`main.tex:147`, `arXiv:2102.05355v1`)**:
   - The remark following Theorem 2.1 prints the system determining $a, b$ for distinct primes $p_1, p_2$ as $a \equiv 1 \pmod{p_1}$, $a \equiv 0 \pmod{p_2}$, $b \equiv 0 \pmod{p_1}$, $b \equiv 1 \pmod{p_1}$, repeating $\pmod{p_1}$ in the final congruence instead of $\pmod{p_2}$.
   - `Papers.arxiv_2102_05355.erratum_remark_crt_system_inconsistent` proves the literal system for $b$ is inconsistent for every prime $p_1$; `exists_crt_idempotents`, `crt_idempotents_unique`, `prime_mul_dvd_coeff_powPartitionASeries_crt`, `powPartitionASeries_zmod_mul_eq_crt_inv`, `sum_powPartitionA_mul_powPartitionC_crt`, and `sum_Iic_powPartitionA_mul_powPartitionC_crt` establish existence, uniqueness modulo $p_1 p_2$, and the repaired CRT congruences with $b \equiv 1 \pmod{p_2}$.

2. **Divisor-sum recurrence for $p_d(n)$ (`main.tex:181`, `arXiv:2102.05355v1`)**:
   - The recurrence is printed as $n p_d(n) = \sum_{i=0}^{n-1} \sigma^{(d)}(i) p_d(n - i)$ with $\sigma^{(d)}(0) = 0$, which omits the $i = n$ summand $\sigma^{(d)}(n) p_d(0)$ (already failing at $d = 2, n = 1$, where LHS $= 1$ and RHS $= 0$).
   - `Papers.arxiv_2102_05355.erratum_powPartitionCount_recurrence_counterexample` establishes the $d = 2, n = 1$ counterexample, and `mul_powPartitionCount_eq_sum_Icc` ($n p_d(n) = \sum_{i=1}^{n} \sigma^{(d)}(i) p_d(n - i)$) and `mul_powPartitionCount_eq_sum_range` ($n p_d(n) = \sum_{i=0}^{n-1} \sigma^{(d)}(n - i) p_d(i)$) prove the repaired recurrences.

3. **Boundary condition in the truncated partition recurrence (`main.tex:195`, `arXiv:2102.05355v1`)**:
   - For $k \ge 2$, the first branch is printed as $p_{d,k}(n) = p_{d,k-1}(n)$ for $n \le k^d$ alongside $p_{d,k}(n) = p_{d,k-1}(n) + p_{d,k}(n - k^d)$ for $n \ge k^d$; at $n = k^d$, $p_{d,k}(k^d) = p_{d,k-1}(k^d) + 1 \ne p_{d,k-1}(k^d)$ (e.g., $p_{2,2}(4) = 2 \ne 1 = p_{2,1}(4)$).
   - `Papers.arxiv_2102_05355.erratum_powPartitionTruncCount_boundary_counterexample` proves $p_{2,2}(4) \ne p_{2,1}(4)$, and `powPartitionTruncCount_eq_of_lt` ($n < k^d$) and `powPartitionTruncCount_eq_add_of_ge` ($k^d \le n$) prove the sharp recurrence.

## Module Structure

- [`Papers/arxiv_2102_05355.lean`](Papers/arxiv_2102_05355/): Top-level module re-exporting all formalization modules under `namespace Papers.arxiv_2102_05355`.
- [`Papers/arxiv_2102_05355/Defs.lean`](Papers/arxiv_2102_05355/Defs.lean): Canonical combinatorial definitions of $p_d(n)$, $p_{d,k}(n)$, $A_{p_1, p_2}(n)$, $B_{p_1, p_2}(n)$, $C_{p_1, p_2}(n)$, $D_{p_2}(n)$, and $\sigma^{(d)}(n)$ over `Nat.Partition` and `Combinatorics.ColoredPartition`, together with computable dynamic-programming evaluation bridges and small-index witnesses (Sections 1–3).
- [`Papers/arxiv_2102_05355/EulerProducts.lean`](Papers/arxiv_2102_05355/EulerProducts.lean): Formal power series $\mathcal{A}_{p_1, p_2}(X)$, $\mathcal{B}_{p_1, p_2}(X)$, $\mathcal{C}_{p_1, p_2}(X)$, and $\mathcal{D}_{p_2}(X)$, finite-cutoff product formulas, and infinite Euler products in `PowerSeries.WithPiTopology` (Section 2).
- [`Papers/arxiv_2102_05355/Congruences.lean`](Papers/arxiv_2102_05355/Congruences.lean): Frobenius power-series congruences, modulo-$p_1$ and modulo-$p_2$ generating-series reciprocity, parity congruence $A_{2, p_2}(n) \equiv B_{2, p_2}(n) \pmod{2}$ (Theorem 2.1(1)), convolution congruence $\sum_{i=0}^n A_{p_1, p_2}(i) C_{p_1, p_2}(n-i) \equiv 0 \pmod{p_1}$ (Theorem 2.1(2)), Chinese Remainder Theorem congruences modulo $p_1 p_2$ (Remark 2.2), Andrews' identity $A_{2, p_2}(n) = D_{p_2}(n)$ (Remark 2.3), and a joint intended-domain witness (Section 2).
- [`Papers/arxiv_2102_05355/RecurrencesAndConjectures.lean`](Papers/arxiv_2102_05355/RecurrencesAndConjectures.lean): Generating function $P_d(X)$, formal logarithm and logarithmic derivative ($q P_d'(q) / P_d(q) = \sum_{n=1}^{\infty} \frac{n^d q^{n^d}}{1 - q^{n^d}} = \sum_{n=1}^{\infty} \sigma^{(d)}(n) q^n$), divisor-sum and truncated recurrences, $O(q^{10^5+1})$ / $O(q^{10^6+1})$ cutoff bounds for $d \in \{2, 3, 4, 5\}$, and the open conjectures and questions of Section 3.
