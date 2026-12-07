# Abelian Subalgebras and Ideals of Maximal Dimension in Leibniz Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manuel Ceballos and David A. Towers, *"Abelian subalgebras and ideals of
maximal dimension in Leibniz algebras"* (`arXiv:2105.06797v1`, 2021), carried out over the
canonical right Leibniz algebra carrier `RightLeibnizAlgebra` in
`PaperLib.Algebra.NonAssociative.Leibniz.Right` under standard Lean axioms.

## Scope & Formalization Summary

- **Version formalized**: `arXiv:2105.06797v1` (`main.tex`).
- **Axiom footprint**: Verified strictly under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- **Theoretical coverage (Sections 1–4)**: Every compiled definition, lemma, proposition, theorem,
  and corollary in Sections 1–4 is formalized with full proofs and concrete intended-domain
  witnesses (including sharp amended hypotheses where the original preprint omitted characteristic
  or field-cardinality assumptions; see `## Formalization Notes`).
- **Computational tables (Section 5, Tables 1–9)**: All 82 tabulated 5- and 6-dimensional
  Leibniz algebras in Tables 1–9 (`main.tex:428–1040`) are formalized exhaustively across
  `TableAlgebra.lean`, `TablesOneTwo.lean`, `TablesThreeFour.lean`, `TablesFiveSix.lean`,
  `TablesSevenEightNine.lean`, `Tables.lean`, and `ClassificationTables.lean`:
  - 66 valid entries (all `dim`, `IsSolvable`/`IsNilpotent`, `alpha_eq`, and `beta_eq` theorems,
    retaining standard field assumptions such as `(2 : F) ≠ 0` or `i ^ 2 = -1` where used).
  - 13 printed entries proved inconsistent or non-Leibniz (`table1L2_not_rightLeibniz`,
    `table1L3_not_rightLeibniz`, `table1L8_not_rightLeibniz`, `table3L1_inconsistent`,
    `table4L17_not_rightLeibniz`, `table7L29_not_rightLeibniz`, `table7L30_not_rightLeibniz`,
    `table8L34_not_rightLeibniz`, `table8L35_not_rightLeibniz`, `table8L36_not_rightLeibniz`,
    `table9L39_not_rightLeibniz`, `table9L40_not_rightLeibniz`, `table9L41_not_rightLeibniz`).
  - 3 conditionally valid entries proved non-Leibniz away from their consistency locus and
    verified on their valid specialization (`Table7L23` at `a = 0`, `Table7L25` at `b = 0`,
    `Table9L42` at `b = a`, including `α = β = 5 ≠ 4` when `a = b = 0, i ^ 2 = -1`).

## Section-to-Module Map

| Paper Section | Source Reference | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| Preliminaries | Section 1 (`main.tex:30–79`) | `Papers/arxiv_2105_06797/Substructures.lean`, `Papers/arxiv_2105_06797/Series.lean` | `Ideal`, `centerIdeal`, `leibnizKernel`, `frattiniIdeal`, `SplitsOverDerived`, `IsSolvable`, `nilradical`, `radical`, `IsSupersolvable`, `IsPFiliform`, `IsKAbelian`, `alpha`, `beta` |
| Fitting & Linear Algebra | Sections 2–3 (`main.tex:82–320`) | `Papers/arxiv_2105_06797/Fitting.lean` | `exists_ne_zero_forall_apply_eq_zero_of_commute`, `exists_fitting_isCompl_of_commute`, `finrank_le_two_of_commute_dim_two` |
| Codimension One | Section 2: Thm 2.1, Ex 2.1, Prop 2.2, Thm 2.3 (`main.tex:82–167`) | `Papers/arxiv_2105_06797/CodimOne.lean` | `exists_isAbelian_ideal_codim_one_of_subalgebra`, `solvcodim1`, `CharTwoCounterexample`, `exists_isCoatom_isAbelian_iff_codim_one`, `exists_isCoatom_isAbelian_iff_of_isSolvable` |
| Codimension Two (Helpers & Examples) | Section 3: Lem 1–3, Prop 3.7, Ex 3.1, Ex 3.2 (`main.tex:171–244, 325–361`) | `Papers/arxiv_2105_06797/Nilradical.lean` | `codim2_structure`, `codim2_finrank_of_not_isAbelian`, `centraliser_nilradical_le`, `core_codim_one_of_codim_one_of_isSolvable`, `lie_self_eq_zero_of_type_two`, `Example31`, `Example32` |
| Nilpotent Codimension Two | Section 3: Prop 3.2 (`main.tex:210–231`) | `Papers/arxiv_2105_06797/NilpotentCodimTwo.lean` | `beta_eq_of_isNilpotent_of_alpha_codim_two`, `nilpcodim2` |
| Solvable & Supersolvable Codimension Two | Section 3: Thm 3.5, Cor 3.6, Prop 3.7 (`main.tex:249–345`) | `Papers/arxiv_2105_06797/CodimTwo.lean` | `solvcodim2_codim_two`, `solvcodim2`, `lie_self_eq_zero_of_solvcodim2_branch_two`, `beta_eq_of_isSupersolvable_of_alpha_codim_two`, `supsolvcodim2` |
| Codimension-Two Witnesses | Section 3 (`main.tex:210–361`) | `Papers/arxiv_2105_06797/CodimTwoExamples.lean` | `Heisenberg5`, `Example31.satisfies_solvcodim2_branch_two`, `Example32.satisfies_solvcodim2_branch_three` |
| Filiform Leibniz Algebras | Section 4: Lem 4, Prop 4.2 (`main.tex:364–425`) | `Papers/arxiv_2105_06797/Filiform.lean` | `exists_nullFiliform_basis`, `exists_pFiliform_adapted_basis`, `nullFiliform_unique_max_abelian_ideal`, `nullFiliform_alpha_beta`, `nullFiliform_alpha_beta_of_isKAbelian` |
| Section 4 Counterexamples & Table Consistency | Section 4 (`main.tex:383–425`) & Section 5 Tables 1, 3, 4 (`main.tex:455–679`) | `Papers/arxiv_2105_06797/Tables.lean` | `FiliformF2Counterexample`, `NullFiliformModel`, `Heisenberg3`, `FiliformMu1Zero`, `table1L3_not_rightLeibniz`, `table1L8_not_rightLeibniz`, `table3L1_inconsistent`, `table4L17_not_rightLeibniz` |
| Section 5 Table Framework | Section 5 (`main.tex:428–1037`) | `Papers/arxiv_2105_06797/TableAlgebra.lean` | `BracketSpec`, `SpecAlgebra`, `isSolvable_of_coord_support`, `isNilpotent_of_triang`, `alpha_eq_of_bounds`, `beta_eq_of_bounds` |
| Section 5 Tables 1–2 | Section 5 Tables 1–2 (`main.tex:434–566`) | `Papers/arxiv_2105_06797/TablesOneTwo.lean` | `Table1L1`, `table1L2_not_rightLeibniz`, `Table1L4`–`Table1L7`, `Table1L9`, `Table2L10`–`Table2L18` |
| Section 5 Tables 3–4 | Section 5 Tables 3–4 (`main.tex:569–711`) | `Papers/arxiv_2105_06797/TablesThreeFour.lean` | `Table3L2`, `Table3L4`–`Table3L14`, `Table4L15`–`Table4L16`, `Table4L18`–`Table4L22` |
| Section 5 Table Benchmarks (`L₃`) | Section 5 Tables 3 & 5 (`main.tex:588–591, 733–736, 1039`) | `Papers/arxiv_2105_06797/ClassificationTables.lean` | `Table3L3`, `Table5L3` |
| Section 5 Tables 5–6 | Section 5 Tables 5–6 (`main.tex:715–852`) | `Papers/arxiv_2105_06797/TablesFiveSix.lean` | `Table5L1`–`Table5L2`, `Table5L4`–`Table5L10`, `Table6L11`–`Table6L20` |
| Section 5 Tables 7–9 | Section 5 Tables 7–9 (`main.tex:856–1037`) | `Papers/arxiv_2105_06797/TablesSevenEightNine.lean` | `Table7L21`–`Table7L28`, `table7L23_not_rightLeibniz`, `table7L25_not_rightLeibniz`, `table7L29_not_rightLeibniz`, `table7L30_not_rightLeibniz`, `Table8L31`–`Table8L33`, `table8L34_not_rightLeibniz`–`table8L36_not_rightLeibniz`, `Table8L37`–`Table8L38`, `table9L39_not_rightLeibniz`–`table9L42_not_rightLeibniz`, `Table9L42` |

## Formalization Notes

All line references below refer to the compiled body of `main.tex`
(`arXiv:2105.06797v1`, Manuel Ceballos and David A. Towers, *Abelian subalgebras and ideals of
maximal dimension in Leibniz algebras*).

### 1. Section 1, Line 77 — Supersolvable $\alpha(L) = n - 1 \Rightarrow \beta(L) = n - 1$ in Characteristic $2$

- **Source location**: `arXiv:2105.06797v1`, `main.tex` Section 1, line 77: *"In Section $2$, we
  study the case of codimension one proving that every $n$-dimensional solvable Leibniz algebra $L$
  over a field of characteristic different from two with $\alpha(L)=n-1$ also satisfies
  $\beta(L)=n-1$. We also show that this is true for supersolvable Leibniz algebra over any field."*
- **Note**: Over any field $F$ of characteristic $2$, the $3$-dimensional right Leibniz
  algebra `CharTwoCounterexample F` with basis $e_1, e_2, e_3$ and nonzero brackets
  $[e_1, e_2] = [e_2, e_1] = e_1$, $[e_1, e_1] = e_3$ is supersolvable (via the ideal flag
  $0 \subset F e_3 \subset F e_1 + F e_3 \subset L$) and satisfies $\alpha(L) = 2 = \dim L - 1$
  (realized by $F e_2 + F e_3$), yet every abelian ideal has dimension at most $1$, so
  $\beta(L) = 1 \neq 2$. (By contrast, Theorem 2.1 / `solvcodim1` drops solvability while retaining
  $\mathrm{char}(F) \neq 2$, and Corollary 3.6 / `supsolvcodim2` likewise assumes
  $\mathrm{char}(F) \neq 2$.)
- **Lean witness & amended theorem**: `Papers.arxiv_2105_06797.CharTwoCounterexample`
  (`finrank_eq_three`, `isSupersolvable`, `alpha_eq_two`, `beta_eq_one`) and
  `Papers.arxiv_2105_06797.beta_eq_of_alpha_codim_one` in `Papers/arxiv_2105_06797/CodimOne.lean`.

### 2. Section 3, Example 3.1, Line 354 — Leibniz Kernel of a Lie Algebra

- **Source location**: `arXiv:2105.06797v1`, `main.tex` Section 3, Example 3.1, line 354: *"For
  $L^2 = Fe_2 + Fe_3 + Fe_4$, $I=L^{(2)}=Z(L)=\phi(L)=Fe_4$, and $L^2/(L^{(2)}+I)$ is a
  two-dimensional chief factor of $L$."*
- **Note**: Example 3.1 is a $4$-dimensional Lie algebra (`[x, x] = 0` for all $x \in L$),
  so its Leibniz kernel $I = \mathrm{span}\{[x, x] : x \in L\}$ is $0$, not $F e_4$. In
  Theorem 3.5(ii) (`solvcodim2`, line 252), the invariant matching
  $F[x, y] + I = \phi(L) = Z(L) \cap L^2$ is $L^{(2)} + I$, which equals $F e_4 + 0 = F e_4$.
- **Lean witness & amended statement**: `Papers.arxiv_2105_06797.Example31.leibnizKernel_eq_bot`
  (`Papers/arxiv_2105_06797/Nilradical.lean`) and
  `Papers.arxiv_2105_06797.Example31.satisfies_solvcodim2_branch_two`
  (`Papers/arxiv_2105_06797/CodimTwoExamples.lean`).

### 3. Section 4, Lemma 4, Lines 383–403 — Field-Cardinality Condition for Adapted Bases

- **Source location**: `arXiv:2105.06797v1`, `main.tex` Section 4, Lemma 4,
  lines 383–403.
- **Note**: The proof constructs an adapted basis $e_1, \dots, e_n$ with $[e_i, e_1] = e_{i+1}$
  for $p + 1 \le i \le n - 1$ by choosing an element outside a union of proper subspaces without a
  field-size assumption. Over $\mathbb{F}_2$, the $8$-dimensional filiform Lie (hence right Leibniz)
  algebra `FiliformF2Counterexample` ($p = 1$) satisfies $(R_u)^6 = 0$ for every element $u$, so no
  adapted basis exists.
- **Lean witness & amended theorem**: `Papers.arxiv_2105_06797.FiliformF2Counterexample`
  (`isFiliform`, `rightMul_pow_six_eq_zero`, `no_adapted_basis` in
  `Papers/arxiv_2105_06797/Tables.lean`), and the sharp theorems
  `Papers.arxiv_2105_06797.exists_nullFiliform_basis`,
  `Papers.arxiv_2105_06797.exists_pFiliform_adapted_basis`, and
  `Papers.arxiv_2105_06797.exists_pFiliform_adapted_basis_of_infinite` in
  `Papers/arxiv_2105_06797/Filiform.lean` (under the sharp condition
  `p = 0 ∨ dim L ≤ p + 2 ∨ Infinite F ∨ dim L ≤ |F| + p + 1`).

### 4. Section 4, Proposition and Example, Lines 405–425 — Uniqueness and Maximality of $L^k$ for $p \ge 1$

- **Source location**: `arXiv:2105.06797v1`, `main.tex` Section 4, Proposition (lines 405–419) and
  Example (lines 422–425).
- **Note**: The Proposition states that for every $k$-abelian $p$-filiform Leibniz algebra $L$
  of dimension $n$, $L^k$ is the unique abelian ideal of maximal dimension $n - k + 1$ and
  $\alpha(L) = \beta(L) = n - k + 1$. While true for null-filiform ($p = 0$) Leibniz algebras, for
  filiform ($p = 1$) algebras the dimension formula $n - k + 1$ does not hold in general:
  - The $3$-dimensional Heisenberg Lie algebra `Heisenberg3 F` ($p = 1, n = 3, k = 2$) has
    $n - k + 1 = 2$ and two distinct $2$-dimensional abelian ideals $\mathrm{span}\{e_1, e_3\}$
    and $\mathrm{span}\{e_2, e_3\}$, strictly larger than $L^2 = F e_3$ ($\dim L^2 = 1$).
  - The $4$-dimensional non-Lie $1$-filiform right Leibniz algebra `FiliformMu1Zero F` ($p = 1, n = 4,
    k = 2$, $[e_2, e_1] = e_3$, $[e_3, e_1] = e_4$) has $L^2 = \mathrm{span}\{e_3, e_4\}$ of
    dimension $2$, yet $\mathrm{span}\{e_2, e_3, e_4\}$ is a $3$-dimensional abelian ideal
    strictly containing $L^2$.
- **Lean witnesses & amended theorems**: `Papers.arxiv_2105_06797.Heisenberg3` and
  `Papers.arxiv_2105_06797.FiliformMu1Zero` (`Papers/arxiv_2105_06797/Tables.lean`), and the
  null-filiform ($p = 0$) uniqueness and maximality theorems
  `nullFiliform_unique_max_abelian_ideal`, `nullFiliform_alpha_beta`,
  `nullFiliform_unique_max_abelian_ideal_of_isKAbelian`, and
  `nullFiliform_alpha_beta_of_isKAbelian` (`Papers/arxiv_2105_06797/Filiform.lean`).

### 5. Section 5, Tables 1–9 and Concluding Remark, Lines 434–1039

- **Source locations**: `arXiv:2105.06797v1`, `main.tex` Section 5, Tables 1–9 (lines 434–1037)
  and concluding remark (line 1039): *"Note that Leibniz algebra $L_3$ of Table 3 is an example over
  the complex numbers for which $\alpha$ and $\beta$ are different, unlike the Lie algebra case
  (see Proposition 2.6)."*
- **Discrepancies across Tables 1–9**:
  - **Concluding remark on Table 3 $L_3$ (line 1039)**: Line 1039 cites $L_3$ of Table 3 as an
    example with $\alpha \neq \beta$, whereas Table 3 itself lists $\alpha(L_3) = \beta(L_3) = 2$
    (confirmed by `Table3L3` over every field with $\mathrm{char}(F) \neq 2$), while Table 1
    $L_3$ is the table entry listing $\alpha = 2 \neq 1 = \beta$.
  - **Printed non-Leibniz / inconsistent entries (13 rows)**:
    - Table 1 $L_2$ (lines 448–453): fails the right Leibniz identity on $(e_5, e_2, e_5)$
      over every field `F` (`table1L2_not_rightLeibniz`, discrepancy $e_4$; notice that omitting
      `$+ e_4$` in $[e_5, e_2]$ recovers $L_1^i$).
    - Table 1 $L_3$ (lines 455–460): fails the right Leibniz identity on $(e_2, e_3, e_5)$
      (`table1L3_not_rightLeibniz`, discrepancy $e_4$).
    - Table 1 $L_8$ (lines 487–491): fails the right Leibniz identity on $(e_1, e_5, e_1)$
      (`table1L8_not_rightLeibniz`, discrepancy $-e_4$).
    - Table 3 $L_1$ (lines 576–581): prescribes both $[e_5, e_2] = e_2$ and $[e_5, e_2] = -e_2$
      (`table3L1_inconsistent` whenever $\mathrm{char}(F) \neq 2$).
    - Table 4 $L_{17}$ (lines 675–679): fails the right Leibniz identity on $(e_1, e_4, e_5)$
      (`table4L17_not_rightLeibniz`, discrepancy $e_2 - e_3$).
    - Table 7 $L_{29}$ and $L_{30}$ (lines 908–917): fail the right Leibniz identity on
      $(e_1, e_2, e_4)$ (`table7L29_not_rightLeibniz`, `table7L30_not_rightLeibniz`, discrepancy
      $e_6$).
    - Table 8 $L_{34}$, $L_{35}$, and $L_{36}^a$ (lines 951–968): fail the right Leibniz identity
      on $(e_1, e_2, e_4)$ (`table8L34_not_rightLeibniz`, `table8L35_not_rightLeibniz`,
      `table8L36_not_rightLeibniz`, discrepancy $-e_6$).
    - Table 9 $L_{39}^a$, $L_{40}^{a,b}$, and $L_{41}^{a,b}$ (lines 998–1023): fail the right
      Leibniz identity on $(e_1, e_2, e_4)$ (`table9L39_not_rightLeibniz`,
      `table9L40_not_rightLeibniz`, discrepancy $e_6$; and `table9L41_not_rightLeibniz` whenever
      $i \neq 0$, discrepancy $-i e_6$).
  - **Conditionally valid entries (3 rows) and Table 9 $L_{42}^{0,0}$ invariant discrepancy**:
    - Table 7 $L_{23}^a$ (lines 875–879): fails right Leibniz on $(e_1, e_2, e_3)$ whenever
      $a \neq 0$ (`table7L23_not_rightLeibniz`); valid at $a = 0$ with $\alpha = \beta = 4$
      (`Table7L23`).
    - Table 7 $L_{25}^{a,b}$ (lines 886–889): fails right Leibniz on $(e_1, e_2, e_3)$ whenever
      $b \neq 0$ (`table7L25_not_rightLeibniz`); valid at $b = 0$ with $\alpha = \beta = 4$
      (`Table7L25`).
    - Table 9 $L_{42}^{a,b}$ (lines 1025–1033): fails right Leibniz on $(e_1, e_2, e_3)$ whenever
      $a \neq b$ (`table9L42_not_rightLeibniz`, discrepancy $(a - b) e_6$); valid at $b = a$
      (`Table9L42`). When $a \neq 0$, $\alpha = \beta = 4$ (`Table9L42.alpha_eq`,
      `Table9L42.beta_eq`), whereas at $a = b = 0$ with $i^2 = -1$ (over $\mathbb{C}$),
      $\mathrm{span}\{e_1 + i e_2, e_3, e_4, e_5, e_6\}$ is a $5$-dimensional abelian ideal, so
      $\alpha = \beta = 5 \neq 4$ (`Table9L42.alpha_eq_of_zero`, `Table9L42.beta_eq_of_zero`),
      contrary to the printed value $4$ in Table 9.
  - **Field-assumption notes**: Over fields without a square root of $-1$, `Table1L1`,
    `Table5L9`, and `Table9L42` at $a = 0$ require $i \in F$ with $i^2 = -1$ (automatic over
    $\mathbb{C}$), and `Table1L1`, `Table3L3`, and `Table3L4` require $\mathrm{char}(F) \neq 2$.
- **Lean witnesses**: `Tables.lean`, `ClassificationTables.lean`, `TablesOneTwo.lean`,
  `TablesThreeFour.lean`, `TablesFiveSix.lean`, and `TablesSevenEightNine.lean`.

## Source & Attribution

- **Title**: *Abelian subalgebras and ideals of maximal dimension in Leibniz algebras*
- **Author(s)**: Manuel Ceballos, David A. Towers
- **Copyright**: Copyright © 2021 Manuel Ceballos, David A. Towers (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2105.06797> (`arXiv:2105.06797v1`); arXiv `math.RA` (2021).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (Section 5).
- **Modifications & Non-Endorsement**: Adapted AI-generated Lean 4 formalization translating and formalizing the mathematical definitions, statements, and proofs into Lean 4; no endorsement by the original authors is implied.
