# On Invariance Properties of Entries of Matrix Powers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shalosh B. Ekhad and Doron Zeilberger, *On Invariance Properties of Entries of Matrix Powers* (`arXiv:2107.13092v1`, July 27, 2021).

## Formalization Notes

All main theorems of `arXiv:2107.13092v1` (`main.tex`, dated July 27, 2021) hold as stated. Below we record one proof-step clarification in the first section and two minor typographical index/length notes in the case-by-case description of the bijection in the second section, together with Lean witnesses and repaired intermediate lemmas in `namespace Papers.arxiv_2107_13092`.

### 1. Off-Diagonal Subspace Dimension vs. Order-$(n - 1)$ Recurrence (`main.tex` lines 96–99, `arXiv:2107.13092v1`)

- **Source passage**: After proving that $\sum_{k=1}^n p_k A^k = -\det(A) I$ is a diagonal matrix (`main.tex` lines 96–98), lines 98–99 state:
  > *"hence for a non-diagonal entry $ij$ ($i \neq j$), $(A^m)_{ij}$ always satisfies the **same** linear recurrence equation (with constant coefficients) of order $n-1$, hence any $n$ such non-diagonal entries must be **linearly dependent**."*
- **Discussion**: The unshifted matrix $\sum_{k=1}^n p_k A^k = -\det(A) I$ is indeed diagonal (`sum_Icc_one_secCharPoly_coeff_smul_pow`), so its $(i, j)$ entry vanishes for $i \neq j$. However, multiplying by $A^m$ ($m \ge 1$) gives $\sum_{k=1}^n p_k A^{m+k} = -\det(A) A^m$ (`sum_Icc_one_secCharPoly_coeff_smul_pow_add`), whose $(i, j)$ entry is $-\det(A)(A^m)_{ij}$ rather than $0$. Consequently, an individual off-diagonal sequence $m \mapsto (A^m)_{ij}$ ($m \ge 1$) need not satisfy any nontrivial constant-coefficient linear recurrence of order $n - 1$: for $n = 2$ and $A = \bigl(\begin{smallmatrix} 1 & 2 \\ 3 & 4 \end{smallmatrix}\bigr)$ over $\mathbb{Q}$, the $(1, 2)$ entry of $A^m$ for $m = 1, 2, 3$ takes values $(2, 10, 54)$, which satisfies no nonzero order-$1$ homogeneous constant-coefficient recurrence.
- **Why the stated main claim (`main.tex` line 91) remains true**: Every entry sequence $m \mapsto (A^m)_{ij}$ ($m \ge 0$) satisfies the $n$-th order Cayley–Hamilton recurrence $\sum_{k=0}^n p_k (A^{m+k})_{ij} = 0$, and for every off-diagonal position ($i \neq j$) the $m = 0$ term vanishes because $(A^0)_{ij} = I_{ij} = 0$. All off-diagonal entry sequences therefore lie in the $(n - 1)$-dimensional subspace of $n$-th order Cayley–Hamilton solutions satisfying the homogeneous boundary condition $u(0) = 0$ (spanned by evaluation at the $n - 1$ powers $m = 1, \dots, n - 1$), so any $n$ off-diagonal entry sequences ($n > 0$) are linearly dependent as claimed on line 91.
- **Lean witnesses and amended lemmas** (`Papers/arxiv_2107_13092/CayleyHamiltonRelations.lean`):
  - Counterexamples to the order-$(n - 1)$ recurrence step on $A = \bigl(\begin{smallmatrix} 1 & 2 \\ 3 & 4 \end{smallmatrix}\bigr) \in \mathrm{Matrix}\,(\mathrm{Fin}\,2)\,(\mathrm{Fin}\,2)\,\mathbb{Q}$ (`offDiagCounterexampleMatrix`): `offDiagCounterexample_shifted_diag_sum_ne_zero`, `not_exists_order_one_recurrence_offDiagCounterexample`, and `not_exists_linearRecurrence_order_one_offDiagCounterexample`.
  - Repaired $(n - 1)$-dimensional subspace representation and Eq. (1) for $n$ off-diagonal entries: `offDiag_pow_apply_eq_sum_Icc_one`, `sum_offDiag_mul_pow_apply_eq_zero_of_Icc_one`, `exists_mvPolynomial_offDiag_pow_relation`, and `eval_offDiagEntryRelation_sum_eq_zero`.

### 2. Boundary Exponent Typo in Case I of $U_i$ (`main.tex` line 225, `arXiv:2107.13092v1`)

- **Source passage**: In the inverse mapping $U_i : i'\,\mathcal{W}_m(i, i') \to i\,\mathcal{W}_m(i', i)$, Case I ($k = m + 1$, line 225) reads:
  > *"If $m = 2$ the $w = i'\,i\,i'$ and we let $U_i(w)$ be $i\,i'\,i$. Otherwise we can write $w = i'\,i\,u\,i\,i'$ for some $(m - 2)$-letter word $u$..."*
- **Discussion**: Words in $i'\,\mathcal{W}_m(i, i')$ have $m + 2$ letters. Thus the $3$-letter word $w = i'\,i\,i'$ occurs when $m = 1$ (matching Case I of $T_i$ on line 178: *"If $m = 1$ then the word must be $i\,i'\,i$"*), whereas for $m = 2$ words in $i'\,\mathcal{W}_2(i, i')$ have $4$ letters (falling into the general $m \ge 2$ formula $w = i'\,i\,u\,i\,i'$ with empty $0$-letter subword $u$).
- **Lean witness and amended case** (`Papers/arxiv_2107_13092/TridiagonalBijection.lean`): `erratum_larcombeMapU_case_one_m_two_ne_three_letter`, `larcombeMapU_case_one_eq_one` ($m = 1$), and `larcombeMapU_case_one_of_two_le` ($m \ge 2$).

### 3. Subword Length Sum in Case III of $T_i$ and $U_i$ (`main.tex` lines 211 and 255, `arXiv:2107.13092v1`)

- **Source passage**: In Case III ($2 < k < m + 1$) of $T_i$ (lines 208–211) and $U_i$ (lines 251–255), an $(m + 2)$-letter word is written as $w = i\,i'\,u\,i'\,i\,v\,i$ (respectively $w = i'\,i\,v\,i\,i'\,u\,i'$) *"for some words $u$ and $v$, whose total length is $m - 2$"*.
- **Discussion**: Because the five explicit positions $1 < 2 < k < k + 1 < m + 2$ are strictly distinct when $2 < k < m + 1$, removing those five letters from an $(m + 2)$-letter word leaves $|u| + |v| = (m + 2) - 5 = m - 3$ (rather than $m - 2$). The mapping formulas $T_i(w) = i'\,i\,v\,i\,i'\,u\,i'$ and $U_i(w) = i\,i'\,u\,i'\,i\,v\,i$ themselves are unaffected and preserve total length $5 + (m - 3) = m + 2$.
- **Lean witness and amended cases** (`Papers/arxiv_2107_13092/TridiagonalBijection.lean`): `erratum_case_three_subword_length_sum`, `larcombeMapT_case_three`, and `larcombeMapU_case_three`.

## Source & Attribution

- **Title**: *On Invariance Properties of Entries of Matrix Powers*
- **Author(s)**: Shalosh B. Ekhad, Doron Zeilberger
- **Copyright**: Copyright © 2021 Shalosh B. Ekhad, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.13092 (`arXiv:2107.13092v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, example, lemma, bijection, and theorem in the compiled TeX source `main.tex` (`arXiv:2107.13092v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or open-conjecture hypotheses. (The external web files `oLarcombe1.txt` and `Larcombe.txt` cited by URL in `main.tex` for additional Maple-generated $n = 3, 4$ tables and empirical checks are not part of the TeX source.)

All paper-specific declarations live in `namespace Papers.arxiv_2107_13092`, indexing $n \times n$ matrices on `Fin n` ($0$-indexed `0, ..., n - 1` corresponding to $1$-indexed $\{1, \dots, n\}$ in the paper).

## Section-to-Module Mapping

| Paper Section (`arXiv:2107.13092v1`) | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| *Peter Larcombe's Surprising Discovery* (`main.tex` lines 46–124) | `Papers/arxiv_2107_13092/CayleyHamiltonRelations.lean` | Secular characteristic polynomial $P_A(x) = \det(A - x I)$ (`secCharPoly`) and Cayley–Hamilton recurrence (`sum_secCharPoly_coeff_mul_pow_apply`, `isSolution_ofMonic_charpoly_pow_apply`); linear dependence of $> d$ solutions of an order-$d$ linear recurrence (`exists_ne_zero_linear_combination_of_isSolution`) and $n$-term initial-condition vanishing (`sum_mul_pow_apply_eq_zero_of_Icc_one`); universal integer polynomial relation Eq. (1) for any $n + 1$ entries (`exists_mvPolynomial_pow_relation_of_card_eq_succ`, `eval_generalEntryRelation_sum_eq_zero`) and for any $n$ off-diagonal entries ($n > 0$, `exists_mvPolynomial_offDiag_pow_relation`, `eval_offDiagEntryRelation_sum_eq_zero`) via the $(n - 1)$-dimensional $u(0) = 0$ subspace representation (`offDiag_pow_apply_eq_sum_Icc_one`); Larcombe's $2 \times 2$ anti-diagonal identity $A_{12}(A^m)_{21} = A_{21}(A^m)_{12}$ over commutative rings and commutative semirings (`larcombe_fin_two_antidiagonal_invariance`); explicit $3 \times 3$ cubic off-diagonal identity (`three_by_three_offDiag_pow_relation`) and non-vacuity witness (`threeByThreeWitness_nonvacuous`). |
| *A bijective proof of the Larcombe-Fennessey theorem about Tridiagonal matrices* (`main.tex` lines 127–260) | `Papers/arxiv_2107_13092/TridiagonalBijection.lean` | Word transition weights (`wordWeight`, `wordWeight_append`) and weight-enumerator expansion of $(A^m)_{ij}$ over all $(m + 1)$-letter words (`pow_apply_eq_sum_endpointWords`) and over continuous legal words $\mathcal{W}_m(i, j)$ for tridiagonal matrices (`pow_apply_eq_sum_legalWords`), with the $n = 5$ legal and illegal word examples (`exampleLegalWord_isContinuousWord`, `exampleIllegalWord_not_isContinuousWord`); prefix families $i\,\mathcal{W}_m(i', i)$ and $i'\,\mathcal{W}_m(i, i')$, discrete crossing indices `firstDownIdx` and `lastUpIdx`, and the weight-preserving bijection $T_i$ with inverse $U_i$ (`larcombeWordEquiv`, `wordWeight_larcombeWordEquiv`) along with all explicit Case I–III decompositions; the Larcombe–Fennessey theorem Eq. (2), $a_{i,i+1}(A^m)_{i+1,i} = a_{i+1,i}(A^m)_{i,i+1}$, over arbitrary commutative semirings (`larcombe_fennessey_tridiagonal_invariance_of_one_le`, `larcombe_fennessey_tridiagonal_invariance`), specialized to `Matrix.tridiagonalMatrix` and generic polynomial tridiagonal matrices (`larcombe_fennessey_genericTridiagMatrix`), plus a $4 \times 4$ asymmetric witness (`asymmetricTridiagWitness_nonvacuity`) and a $3 \times 3$ non-tridiagonal sharpness counterexample (`exists_not_isTridiagonal_larcombe_ne`). |
| Umbrella export | `Papers/arxiv_2107_13092.lean` | Re-exports both modules above. |

See `## Formalization Notes` for minor formalization and exposition notes on `arXiv:2107.13092v1`.
