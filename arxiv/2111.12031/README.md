# Partitions Associated to Class Groups of Imaginary Quadratic Number Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kathleen L. Petersen and James A. Sellers, *Partitions Associated to Class Groups of Imaginary Quadratic Number Fields* (`arXiv:2111.12031v1`).

## Formalization Notes

All notes below refer strictly to the compiled text of `arXiv:2111.12031v1` (`attain1.tex`, prior to `\end{document}`).

### 1. Section 2, Table of Attainable Partitions of $6$ (``)

- **Source statement**: In Section 2, the table of attainable partitions of $6$ lists the group corresponding to $\lambda = (4, 2)$ as $\mathbb{Z}/p^2\mathbb{Z} \times \mathbb{Z}/p^2\mathbb{Z}$.
- **Discrepancy & amended statement**: Since $\lambda = (4, 2)$ has parts $4$ and $2$, the corresponding abelian $p$-group is $G_{(4,2)}(p) = \mathbb{Z}/p^4\mathbb{Z} \times \mathbb{Z}/p^2\mathbb{Z}$ (which has order $p^6$, whereas $\mathbb{Z}/p^2\mathbb{Z} \times \mathbb{Z}/p^2\mathbb{Z}$ has order $p^4$).
- **Lean witness**: `Papers.arxiv_2111_12031.example_four_two` proves that for $\lambda = (4, 2)$, `cyclicityIndex lam = 2`, `IsAttainable lam`, `partitionAbelianPGroup p lam ≃+ ZMod (p ^ 4) × ZMod (p ^ 2)`, and for every prime $p$, `IsEmpty (partitionAbelianPGroup p lam ≃+ ZMod (p ^ 2) × ZMod (p ^ 2))`.

### 2. Section 3, Secondary-Addition Cyclicity Formula and Zero-Cyclicity Remark (``)

- **Source statement**: In Section 3 (``), the second bullet prints $c(\lambda') = c(\lambda) - 1$ for a secondary addition $\lambda''$ (using $\lambda'$ in place of $\lambda''$), and the following paragraph states without qualification: *"Moreover, if $c(\lambda)=0$ then $\lambda$ cannot be obtained using a secondary addition."*
- **Discrepancy & amended statement**: A secondary addition $\lambda''$ satisfies $c(\lambda'') = c(\lambda) - 1$. A partition with $c(\lambda) = 0$ *can* arise as a secondary addition (namely from a partition of cyclicity index $1$, such as $(5, 2, 1)$ arising from $(5, 1, 1)$), and can arise as a primary addition to a non-attainable partition of cyclicity index $-1$ (such as $(4, 1, 1)$ arising from $(3, 1, 1)$); rather, a partition with $c(\lambda) = 0$ cannot arise as a *primary* addition to an *attainable* partition, nor as a secondary addition to a partition with cyclicity index $0$.
- **Lean witnesses**:
  - `Papers.arxiv_2111_12031.cyclicityIndex_secondaryAdd` proves `cyclicityIndex (secondaryAdd lam) = cyclicityIndex lam - 1` under `CanSecondaryAdd lam`.
  - `Papers.arxiv_2111_12031.example_five_two_one_secondaryAdd` proves that `(5, 1, 1)` of $7$ has cyclicity index $1$ and secondary addition `(5, 2, 1)` of $8$ with cyclicity index $0$.
  - `Papers.arxiv_2111_12031.ne_primaryAdd_of_cyclicityIndex_eq_zero` proves that no partition of $n + 1$ with cyclicity index $0$ equals `primaryAdd mu` for an attainable partition `mu` of $n$.

### 3. Section 3, Table of Attainable Partitions for $n \le 15$ (``)

- **Source statement**: In Section 3 (``), the row $n = 2$ lists the attainable partitions as $(3), (2, 1)$.
- **Discrepancy & amended statement**: $(3)$ and $(2, 1)$ are partitions of $3$; the attainable partitions of $2$ are $(2)$ and $(1, 1)$ (with cyclicity indices $2$ and $0$, respectively, so $a(2) = 2$).
- **Lean witness**: `Papers.arxiv_2111_12031.attainableCount_two` proves `attainableCount 2 = 2` via the two partitions `indiscrete 2` (`[2]`) and `TauCeti.Nat.Partition.ones 2` (`[1, 1]`).

### 4. Section 4, Fractional-Part Characterization of $\lfloor \sqrt{n} \rfloor$ vs. $\lfloor \sqrt{n} \rfloor + 1$

- **Source statement**: In Section 4, following ``, the text states that $r = \lfloor \sqrt{n} \rfloor$ when the fractional part of $\sqrt{n} + \tfrac{1}{4}$ is less than $\tfrac{1}{2}$, and $r = \lfloor \sqrt{n} \rfloor + 1$ when the fractional part of $\sqrt{n} + \tfrac{1}{4}$ is at least $\tfrac{1}{2}$ (citing integers one less than a perfect square as examples of the latter).
- **Discrepancy & amended statement**: Since $r = \lfloor \sqrt{n + \tfrac{1}{4}} + \tfrac{1}{2} \rfloor$, the fractional-part condition applies to $\sqrt{n + \tfrac{1}{4}}$ rather than $\sqrt{n} + \tfrac{1}{4}$. For instance, at $n = 15 = 4^2 - 1$, $r = 4 = \lfloor \sqrt{15} \rfloor + 1$, whereas $\sqrt{15} + \tfrac{1}{4} \approx 4.123$ has fractional part less than $\tfrac{1}{2}$.
- **Lean witnesses**: `Papers.arxiv_2111_12031.example_fifteen_fract_source_note` verifies `maxAttainableLength 15 = Nat.floor (Real.sqrt 15) + 1` together with `Int.fract (Real.sqrt 15 + 1 / 4) < 1 / 2`, and `Papers.arxiv_2111_12031.maxAttainableLength_eq_floor_sqrt_iff` / `maxAttainableLength_eq_floor_sqrt_add_one_iff` establish the exact characterization in terms of `Int.fract (Real.sqrt (n + 1 / 4))`.

### 5. Section 5, Definition of Triangular Numbers

- **Source statement**: In Section 5, the definition writes $t_i = i(i+2)/2$ for the $i$-th triangular number.
- **Discrepancy & amended statement**: The $i$-th triangular number is $t_i = i(i+1)/2$, as used throughout the rest of Section 5 (for example $t_1 = 1$, $t_2 = 3$, Corollary ``, and Theorem ``).
- **Lean definition**: `Papers.arxiv_2111_12031.triangularNumber i` is defined as `i * (i + 1) / 2` (`triangularNumber_one : triangularNumber 1 = 1`, `triangularNumber_two : triangularNumber 2 = 3`).

## Source & Attribution

- **Title**: *Partitions Associated to Class Groups of Imaginary Quadratic Number Fields*
- **Author(s)**: Kathleen L. Petersen, James A. Sellers
- **Copyright**: Copyright © 2021 Kathleen L. Petersen, James A. Sellers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.12031 (`arXiv:2111.12031v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All mathematical definitions, lemmas, propositions, theorems, and corollaries proved in Sections 1–5 of `arXiv:2111.12031v1` (`Theorem 1`, `Theorem 2`, `Theorem 3`, the automorphism order formula and conditional Cohen–Lenstra asymptotic in Section 2, `Lemma 3.1`–`Lemma 3.8`, `Remark 3.4`, `Lemma 4.1`, `Lemma 5.1`, and `Corollary 5.5`) are formalized in `namespace Papers.arxiv_2111_12031`. The open heuristic predictions on imaginary quadratic class-group frequencies (Holmin et al., Conjecture 1.2) and external numerical tables cited for motivation in Section 2 are not theorems proved in the source paper and are excluded from the proved theorems.

## Module Structure

| Source Section | Lean Module | Key Declarations (`Papers.arxiv_2111_12031.*`) |
|:--- |:--- |:--- |
| Sections 1 & 3 (Definitions, parity, additions, growth recurrences) | `Papers/arxiv_2111_12031/Defs.lean` | `sortedParts`, `cyclicityIndex`, `IsAttainable`, `attainableCount`, `zeroCyclicityCount`, `evenZeroCyclicityCount`, `one_sub_sq_le_cyclicityIndex`, `cyclicityIndex_le`, `cyclicityIndex_mod_two`, `primaryAdd`, `secondaryAdd`, `cyclicityIndex_primaryAdd`, `cyclicityIndex_secondaryAdd`, `attainableCount_succ`, `attainableCount_two_mul_add_one`, `attainableCount_two_mul_add_one_lt_two_mul_add_two` |
| Sections 1 & 4 (Part bounds, maximal length, square-root interval) | `Papers/arxiv_2111_12031/LengthBounds.lean` | `part_mul_le_of_isAttainable`, `sortedParts_le_div_of_isAttainable`, `maxAttainableLength`, `length_sortedParts_le_of_isAttainable`, `longestAttainablePartition`, `cyclicityIndex_longestAttainablePartition_lt_sqrt`, `floor_sqrt_le_maxAttainableLength`, `maxAttainableLength_le_floor_sqrt_add_one`, `maxAttainableLength_eq_floor_sqrt_iff`, `maxAttainableLength_eq_floor_sqrt_add_one_iff` |
| Sections 1 & 2 (Abelian $p$-groups, automorphisms, Cohen–Lenstra weights) | `Papers/arxiv_2111_12031/Automorphisms.lean` | `isAddCyclic_partitionAbelianPGroup_iff_cyclicityIndex`, `ratCast_natCard_addAut_partitionAbelianPGroup`, `realCast_natCard_addAut_partitionAbelianPGroup`, `natCard_addAut_pair_eq_sq`, `natCard_addAut_pair_succ`, `natCard_addAut_le_pair_eq_of_isAttainable`, `natCard_addAut_le_pair_succ_of_isAttainable`, `partitionCohenLenstraProb`, `tendsto_partitionCohenLenstraProb_div_zpow` |
| Sections 1 & 5 (Partial-sum recurrence & triangular-number bijection) | `Papers/arxiv_2111_12031/TriangularBijection.lean` | `attainableCount_two_mul_eq_sum_range`, `triangularNumber`, `oblongNumber`, `IsTriangularNumber`, `IsTriangularPartition`, `IsOblongNumber`, `zeroCyclicityEquivTriangular`, `evenZeroCyclicityCount_eq_card_restricted` |
| Sections 1 & 5 (Formal power series generating functions) | `Papers/arxiv_2111_12031/GeneratingFunctions.lean` | `evenZeroCyclicityGenFun`, `hasProd_evenZeroCyclicityGenFun`, `evenZeroCyclicityGenFun_eq_tprod`, `attainableGenFun`, `one_sub_X_mul_attainableGenFun_eq_tprod`, `hasProd_attainableGenFun`, `attainableGenFun_eq_inv_one_sub_X_mul_tprod` |
| Umbrella export | `Papers/arxiv_2111_12031.lean` | Re-exports all five modules above |
