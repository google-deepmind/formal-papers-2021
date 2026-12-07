# Lean 4 Formalization of `arXiv:2108.02004v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Antonio Linero-Bas and Daniel Nieves-Roldán, *The maximum of the complementary of a semigroup with restricted conditions* (`arXiv:2108.02004v1`).

## Formalization Notes

The notes below record three minor statement discrepancies identified while formalizing Antonio Linero-Bas and Daniel Nieves-Roldán, *The maximum of the complementary of a semigroup with restricted conditions* (`arXiv:2108.02004v1`, `Linero_Bas_Nieves_Roldan_Maximum_of_a_semigroup_complementary.tex`) under the paper's defining equation:
$$\mathcal{A} = \{10a + 11b \mid \gcd(a, b) = 1,\; a \ge 1,\; b \ge 2a + 1\}.$$

Every element $10a + 11b \in \mathcal{A}$ satisfies $a \ge 1$ and $b \ge 3$, so $\min \mathcal{A} = 43$ (`fortyThree_le_of_mem_A` in `Papers/arxiv_2108_02004/Defs.lean`). In Section 1 (line 80), the authors also note that the period set of the fourth-order max-type difference equation is $\mathrm{Per}(F_4) = \mathcal{A} \cup \{1, 8, 11\}$; the first two discrepancies below arise from occasional conflation of $\mathcal{A}$ with $\mathcal{A} \cup \{1, 8, 11\}$ and four individual entries in Table 1, while the third is a reversed inequality typo in Section 3.

### 1. Inclusion of $11 \in \mathcal{A}$ in Proposition 3(c) (lines 139–147) and Section 2 Prime List

- **Source location**: Section 2 prime list (line 90, encircling $11$), introductory sentence before Proposition 3 (line 137), and Proposition 3(c) (lines 140 and 144–145: *"Consider $11$, $a = 0, b = 1$. It holds: ... (c) $11q \in \mathcal{A}$ whenever $\gcd(11, q) = 1$ and $q \in \{1\} \cup (\{q : q \ge 33\} \setminus \{43, 54, 76, 120\})$"*).
- **Note**: Taking $q = 1$ gives $11 \cdot 1 = 11$, which corresponds to $(a, b) = (0, 1)$ and violates the defining condition $a \ge 1$ of $\mathcal{A}$.
- **Counterexample in Lean**: `eleven_not_mem_A : 11 ∉ A` (proved in `Papers/arxiv_2108_02004/Defs.lean` via `fortyThree_le_of_mem_A`).
- **Resolution in Lean**: `primes_le_401_mem_A_iff` and `eleven_mul_mem_A_iff` (`Papers/arxiv_2108_02004/PrimesAndMultiples.lean`) prove the exact characterizations for $\mathcal{A}$,
  $$11q \in \mathcal{A} \iff q \ge 33 \text{ and } q \notin \{43, 54, 76, 120\} \quad (\gcd(11, q) = 1),$$
  while `primes_le_401_mem_A_union_eleven_iff` and `eleven_mul_mem_A_union_eleven_iff` formalize the companion equivalences for $\mathcal{A} \cup \{11\}$ matching the source's inclusion of $11$ and $q = 1$.

### 2. Four Individual Entries in Table 1 (lines 490–528)

- **Source location**: Subsection 2.11, Table 1 (lines 490–528).
- **Discrepancies**:
  1. **Row $n \in [1, 100]$ (line 494)**: Lists $1, 8, 11$ alongside $43, 54, 65, 75, 76, 87, 97, 98$. Those three numbers belong to $\mathrm{Per}(F_4) = \mathcal{A} \cup \{1, 8, 11\}$ rather than $\mathcal{A}$, since $\min \mathcal{A} = 43$.
  2. **Row $n \in [301, 400]$ (lines 502–505)**: Omits $310$ (on line 502), which belongs to $\mathcal{A}$ via $310 = 10 \cdot 9 + 11 \cdot 20$ ($\gcd(9, 20) = 1$ and $20 \ge 2 \cdot 9 + 1 = 19$).
  3. **Row $n \in [401, 500]$ (lines 507–509)**: Omits $489$ (at line 509) from the excluded set $\mathcal{NA} \cap [401, 500]$, although $489 \notin \mathcal{A}$ (as the paper itself notes in Subsection 2.6, line 348).
  4. **Row $n \in [801, 900]$ (line 518)**: Omits $816$ from the excluded set $\mathcal{NA} \cap [801, 900]$, although $816 \notin \mathcal{A}$ (as the paper itself notes in Subsection 2.9, line 435).
- **Counterexamples and witnesses in Lean**:
  - `one_not_mem_A : 1 ∉ A`, `eight_not_mem_A : 8 ∉ A`, `eleven_not_mem_A : 11 ∉ A` (`Defs.lean`, `MainBounds.lean`).
  - `three_hundred_ten_mem_A : 310 ∈ A` (`MainBounds.lean`).
  - `four_hundred_eightyNine_not_mem_A : 489 ∉ A` (`MainBounds.lean`).
  - `eight_hundred_sixteen_not_mem_A : 816 ∉ A` (`MainBounds.lean`).
- **Resolution in Lean**: `table1InA` and `mem_A_iff_table1InA` (`Papers/arxiv_2108_02004/MainBounds.lean`) verify the corrected row-by-row membership classification across all $1 \le n \le 1700$ (and `gt_1674_mem_A` verifies the final row $n > 1674$).

### 3. Bounded-$a$ Restriction in Section 3 (line 547)

- **Source location**: Section 3 (Conclusion), line 547 (*"the existence of certain additional conditions, to wit, $1 \ge a \ge 10$, that yield to the unboundedness character of the complementary, since it can be proved that there exists a strictly increasing sequence of positive numbers $(n_j)_j$ such that $2^{n_j} \notin \mathcal{A}$"*).
- **Note**: Printing $1 \ge a \ge 10$ is a typographical reversal of the intended upper bound $1 \le a \le 10$ (since $1 \ge a \ge 10$ defines an empty range, making the restricted subset trivially empty), and $2^{n_j} \notin \mathcal{A}$ refers to membership in the restricted subset where $1 \le a \le 10$ (for the unrestricted set $\mathcal{A}$, every $n > 1674$ lies in $\mathcal{A}$ by `gt_1674_mem_A`).
- **Resolution in Lean**: `restrictedA 10` (`Papers/arxiv_2108_02004/Defs.lean`) formalizes the intended $1 \le a \le 10$ condition, and `two_pow_ten_mul_succ_not_mem_restrictedA`, `exists_strictMono_two_pow_not_mem_restrictedA`, and `infinite_compl_restrictedA_ten` (`Papers/arxiv_2108_02004/MainBounds.lean`) prove that $2^{10(j+1)} \notin \mathcal{A}_{10}$ for every $j \ge 0$ and hence $\mathbb{N} \setminus \mathcal{A}_{10}$ is infinite.

## Source & Attribution

- **Title**: *The maximum of the complementary of a semigroup with restricted conditions*
- **Author(s)**: Antonio Linero-Bas, Daniel Nieves-Roldán
- **Copyright**: Copyright © 2021 Antonio Linero-Bas, Daniel Nieves-Roldán (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.02004 (`arXiv:2108.02004v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, corollaries, residue-class maxima, table verifications, and conclusion results in `Papers.arxiv_2108_02004` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Mathematical Overview

For the restricted subset of the numerical semigroup $\langle 10, 11 \rangle$,
$$\mathcal{A} = \{10a + 11b \mid \gcd(a, b) = 1,\; a \ge 1,\; b \ge 2a + 1\} \subseteq \mathbb{N},$$
and its complement $\mathcal{NA} = \mathbb{N} \setminus \mathcal{A}$, the formalization establishes:

1. **Unrestricted $\{10, 11\}$ Frobenius bound & modulo-$11$ partition**: every $n \ge 90$ is representable as $10a + 11b$ with $a, b \in \mathbb{N}$ while $89$ is not (`frobenius_ten_eleven_ge_ninety`, `frobenius_ten_eleven_eightyNine`), and every $N \ge 100$ not divisible by $11$ lies in a unique arithmetic progression $\mathcal{C}_m = \{10m + 11k \mid k \ge 0\}$ with $1 \le m \le 10$ (`exists_unique_residueClass_of_ge_hundred`).
2. **Primes, prime powers, and multiples of $11$**: every prime $p \ge 281$ lies in $\mathcal{A}$ (`prime_ge_281_mem_A`, Proposition 1), products $pq$ (for $aq \ge 12, (b-2a)q \ge 33$, and in particular $q \ge 33$) and $p^k q$ ($k \ge 2, q \ge 1$) inherit membership from primes $p \in \mathcal{A}$ with $p \ge 43$ without even needing the coprimality hypothesis $\gcd(p, q) = 1$ (`prime_mul_mem_A`, `prime_mul_mem_A_of_ge_33`, `prime_pow_mul_mem_A`, Proposition 2), and $1320 = 11 \cdot 120$ is the greatest positive multiple of $11$ outside $\mathcal{A}$ (`eleven_pow_mul_mem_A`, `eleven_sq_mul_mem_A`, `eleven_mul_mem_A_iff`, `eleven_mul_mem_A_union_eleven_iff`, `isGreatest_posMultiplesOfEleven_NA`, Proposition 3 and Corollary 1).
3. **Maxima across the ten residue classes $\mathcal{C}_1, \dots, \mathcal{C}_{10}$**:
   - $N_1 = \max(\mathcal{NA} \cap \mathcal{C}_1) = 32$ (`isGreatest_NA_inter_C1`)
   - $N_2 = \max(\mathcal{NA} \cap \mathcal{C}_2) = 1560$ (`isGreatest_NA_inter_C2`)
   - $N_3 = \max(\mathcal{NA} \cap \mathcal{C}_3) = 1350$ (`isGreatest_NA_inter_C3`)
   - $N_4 = \max(\mathcal{NA} \cap \mathcal{C}_4) = 1140$ (`isGreatest_NA_inter_C4`)
   - $N_5 = \max(\mathcal{NA} \cap \mathcal{C}_5) = 1260$ (`isGreatest_NA_inter_C5`)
   - $N_6 = \max(\mathcal{NA} \cap \mathcal{C}_6) = 918$ (`isGreatest_NA_inter_C6`)
   - $N_7 = \max(\mathcal{NA} \cap \mathcal{C}_7) = 840$ (`isGreatest_NA_inter_C7`)
   - $N_8 = \max(\mathcal{NA} \cap \mathcal{C}_8) = 1026$ (`isGreatest_NA_inter_C8`)
   - $N_9 = \max(\mathcal{NA} \cap \mathcal{C}_9) = 1674$ (`isGreatest_NA_inter_C9`)
   - $N_{10} = \max(\mathcal{NA} \cap \mathcal{C}_{10}) = 1332$ (`isGreatest_NA_inter_C10`)
4. **Global maximum $M = 1674$, Table 1 verification, and bounded-$a$ restriction**: $1674 = \max(\mathcal{NA})$ (`isGreatest_NA`), every $n > 1674$ lies in $\mathcal{A}$ (`gt_1674_mem_A`), $\mathcal{A}$ is infinite (`infinite_A`, `unbounded_A`), membership in $\mathcal{A} \cap [1, 1700]$ is completely verified against Table 1 (`mem_A_iff_table1InA`), and imposing the upper bound $1 \le a \le 10$ yields infinitely many powers $2^{10(j+1)}$ outside the restricted set (`exists_strictMono_two_pow_not_mem_restrictedA`, `infinite_compl_restrictedA_ten`).

## Module Map

- `Papers/arxiv_2108_02004/Defs.lean`: sets `A`, `NA`, `residueClass`, `multiplesOfEleven`, `posMultiplesOfEleven`, `restrictedA`, decidable membership instances, minimum element $43$, $\{10, 11\}$ Frobenius bound $89$, and modulo-$11$ partition.
- `Papers/arxiv_2108_02004/PrimesAndMultiples.lean`: primes up to $401$, Proposition 1 (`prime_ge_281_mem_A`), Proposition 2 (`prime_mul_mem_A`, `prime_mul_mem_A_of_ge_33`, `prime_pow_mul_mem_A`), Proposition 3 (`eleven_pow_mul_mem_A`, `eleven_sq_mul_mem_A`, `eleven_mul_mem_A_iff`, `eleven_mul_mem_A_union_eleven_iff`), and Corollary 1 (`isGreatest_posMultiplesOfEleven_NA`).
- `Papers/arxiv_2108_02004/ResidueClassesLow.lean`: shared prime-sieving lemma `mem_A_of_linear_family`, exact residue-class membership equivalence `mem_A_residue_iff`, and maxima $N_1, \dots, N_5$ (`isGreatest_NA_inter_C1`–`isGreatest_NA_inter_C5`).
- `Papers/arxiv_2108_02004/ResidueClassesHigh.lean`: maxima $N_6, \dots, N_{10}$ (`isGreatest_NA_inter_C6`–`isGreatest_NA_inter_C10`).
- `Papers/arxiv_2108_02004/MainBounds.lean`: global maximum $M = 1674$ (`isGreatest_NA`, `gt_1674_mem_A`, `infinite_A`), Table 1 classification (`mem_A_iff_table1InA`), and infinitude of the complement for $1 \le a \le 10$ (`infinite_compl_restrictedA_ten`).
