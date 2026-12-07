# Formalization of *Cyclic codes over a non-chain ring $R_{e,q}$ and their application to LCD codes* (`arXiv:2106.07962v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of the paper by Habibul Islam, Edgar Martínez-Moro, and Om Prakash (`arXiv:2106.07962v1`). All declarations in `Papers/arxiv_2106_07962/` reside in `namespace Papers.arxiv_2106_07962` and are verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib.InformationTheory.Coding`.

## Source & Attribution

- **Title**: *Cyclic codes over a non-chain ring $R_{e,q}$ and their application to LCD codes*
- **Author(s)**: Habibul Islam, Edgar Martínez-Moro, Om Prakash
- **Copyright**: Copyright © 2021 Habibul Islam, Edgar Martínez-Moro, Om Prakash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07962 (`arXiv:2106.07962v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Notes

- **Standard Lean axioms only**: No extra axioms or external megatheorems are used anywhere in `Papers.arxiv_2106_07962` or in its newly added prerequisite module `PaperLib.InformationTheory.Coding.ReversibleCyclic`.
- **Errata and repaired statements**: Eight mathematical misstatements or parameter/factorization slips in `arXiv:2106.07962v1` are formally refuted on genuine carriers in [`Errata.lean`](Papers/arxiv_2106_07962/Errata.lean) and documented in [Formalization Notes](#formalization-notes). The affected main results and table entries are formalized in repaired form (`theorem_1_grayImage_parameters`, `theorem_1_grayImage`, `tableA_row6_crt`, `example6`, `table1_row13`, `table1_row14`, `table2_row6`, `table3_row6`, and `remark1_part2`).
- **External database remarks**: The source tables and examples include `"Optimal"` / `"BKLC"` labels referencing Grassl's external online database (`codetables.de`) and Magma computations; those database comparisons lie outside the internal mathematical claims. Every code's exact `[N, k, d_H]` parameters, cyclicity, Euclidean dual / MDS Singleton equality where applicable, and LCD property are formally verified in Lean 4.

## Module Architecture

| Module | Scope & Highlights |
| --- | --- |
| [`Papers/arxiv_2106_07962.lean`](Papers/arxiv_2106_07962/) | Root re-export of all 11 paper modules |
| [`PaperLib/InformationTheory/Coding/ReversibleCyclic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ReversibleCyclic.lean) | Paper-independent theory of self-reciprocal polynomials (`Polynomial.IsSelfReciprocalPoly`), reversible codes (`TauCeti.LinearCode.IsReversibleCode`), unique monic cyclic generators, Massey (1964) & Yang–Massey (1994) LCD cyclic characterizations |
| [`RingCRT.lean`](Papers/arxiv_2106_07962/RingCRT.lean) | Ring $R_{e,q} = \mathbb{F}_q[u]/\langle u^e - 1\rangle$, semi-local Frobenius PID and non-chain structure, CRT idempotents (`lemma_1_crt_bezout`), `ringRCrtEquiv`, `example1_and_tableA_row2_crt`, `tableA_row1_crt`..`tableA_row6_crt` |
| [`GrayMap.lean`](Papers/arxiv_2106_07962/GrayMap.lean) | Scaled-orthogonal matrix existence (`exists_mul_transpose_eq_scalar_iff`), Gray map `grayMap` and isometry (`lemma_2_grayMap_isometry`), component codes (`componentCode`, `directSumRingCode`), `grayGeneratorMatrix_isGeneratorMatrix`, Theorem 1 (`theorem_1_grayImage_parameters`, `theorem_1_grayImage`), Theorem 2 (`theorem_2_dual_and_selfDual`) |
| [`CyclicCodes.lean`](Papers/arxiv_2106_07962/CyclicCodes.lean) | Definition 3.1 (`isCyclicCode_ringR_iff`), Theorem 3 (`isCyclicCode_ringR_iff_exists_ideal`), Theorem 4 (`theorem_4_cyclic_field_generator_and_dual`), Theorem 5 (`theorem_5_cyclic_decomposition`), Theorem 6 (`theorem_6_cyclic_generator_poly`), Corollaries 3.1–3.2 |
| [`CodeParameters.lean`](Papers/arxiv_2106_07962/CodeParameters.lean) | Reusable $e = 2$ Gray-image dimension (`finrank_grayImage_directSum_cyclic_e2`), LCD criteria, and polynomial-remainder distance checkers up to $d_H \ge 4$ |
| [`LCDCodes.lean`](Papers/arxiv_2106_07962/LCDCodes.lean) | Definition 4.1 (`isReversibleCyclicCode_ringR_iff`), Lemma 3 (`lemma_3_part1_lcd_cyclic_field`, `lemma_3_part2_lcd_cyclic_field`), Theorem 7, Corollary 4.1, Theorem 8, Corollary 4.2, Lemma 4, Theorem 9, Lemma 5, Theorem 10 (`theorem_10_part1_free`, `theorem_10_part2_nonfree`), and `exists_free_and_nonfree_isLCD_cyclic_ringR` |
| [`ParityCheckDist.lean`](Papers/arxiv_2106_07962/ParityCheckDist.lean) | Explicit Gray parity-check matrices (`flatGrayParityMatrix`, `flatGrayParityMatrix2`) and computable column-rank distance/MDS certificates (`le_hammingMinDist_of_checkIncreasing_sub_one`, `isMDS_of_checkIncreasing`) |
| [`Errata.lean`](Papers/arxiv_2106_07962/Errata.lean) | Compiling counterexamples for all 8 errata (`erratum_theorem_1_part_1_dim`, `erratum_tableA_row6_s2`, `erratum_example6_factorization`, `erratum_table1_row13_dim`, `erratum_table1_row14_length_and_div`, `erratum_table2_row6_dim`, `erratum_table3_row6_length_and_div`, `erratum_remark1_part2_gaps`) |
| [`MDSExamples.lean`](Papers/arxiv_2106_07962/MDSExamples.lean) | Example 3 (`example3`, $[10,6,5]$ MDS) and Table 2 Rows 1–7 (`table2_row1`..`table2_row7`, incl. repaired Row 6 $[18,16,3]$) |
| [`CyclicExamples.lean`](Papers/arxiv_2106_07962/CyclicExamples.lean) | Example 2 (`example2`, $[20,15,4]$), Example 4 (`example4_matrix_setup`), and Table 1 Rows 1–10 (`table1_row1`..`table1_row10`) |
| [`CyclicExamplesExt.lean`](Papers/arxiv_2106_07962/CyclicExamplesExt.lean) | Canonical $\mathbb{F}_9$ existence (`exists_field_card_nine_root`) and Table 1 Rows 11–22 (`table1_row11`..`table1_row22`, incl. repaired Rows 13–14 and polymorphic $\mathbb{F}_9$ Rows 21–22) |
| [`LCDExamples.lean`](Papers/arxiv_2106_07962/LCDExamples.lean) | Examples 5–7 (`example5`, `example6`, `example7_matrix_setup`, `example7_nonfree_lcd`), `free_lcd_concrete_witness`, Table 3 Rows 1–10 (`table3_row1`..`table3_row10`), and Remark 1 (`remark1_part1`, `remark1_part2`) |

## Paper-to-Lean Result Mapping

| Source Reference (`main.tex`) | Mathematical Statement | Lean Declaration(s) |
| --- | --- | --- |
| Sec. 2 (`127–132`) | Ring $R_{e,q}$, semi-local Frobenius PID, non-chain for $e \ge 2$ | `RingR`, `finite_maximalSpectrum_ringR`, `isPrincipalIdealRing_ringR`, `ringRFrobeniusBilin_nondegenerate`, `not_isChain_ideal_ringR` |
| Lemma 1 (`135–144`) | Orthogonal CRT idempotents $\{\mu_i\}_{i=1}^e$ | `lemma_1_crt_bezout`, `crtIdempotent_mul_ne`, `crtIdempotent_mul_self`, `sum_crtIdempotent`, `ringRCrtEquiv` |
| Sec. 2 (`168–185`) | Existence of $MM^T = \gamma I_e$, Gray map $\varphi$, Gray weight/distance | `exists_mul_transpose_eq_scalar_iff`, `grayMapSingle`, `grayMap`, `grayWeight`, `grayWordWeight`, `grayDist`, `grayMinDist` |
| Example 1 (`186–211`) | Explicit $e=3, q=7$ idempotents and Gray map | `example1_and_tableA_row2_crt` |
| Table A (`549–591`) | Rows 1–6 idempotents and canonical CRT components (Row 6 repaired) | `tableA_row1_crt`, `example1_and_tableA_row2_crt`, `tableA_row3_crt`..`tableA_row6_crt` |
| Sec. 2 (`217–225`) | Component decomposition $\mathcal{C} = \bigoplus \mu_i \mathcal{C}_i$ & generator matrix | `componentCode`, `directSumRingCode`, `directSumRingCode_componentCode`, `card_eq_prod_card_componentCode`, `grayGeneratorMatrix_isGeneratorMatrix` |
| Lemma 2 (`226–228`) | $\varphi$ is a linear isometry ($d_G \to d_H$) | `lemma_2_grayMap_isometry` |
| Theorem 1 (`234–242`) | Gray image parameters $[en, ek, d_H]$ (repaired), dual, self-orthogonality, self-duality | `theorem_1_grayImage_parameters`, `euclideanDual_grayImage`, `isSelfOrthogonal_grayImage`, `isSelfDual_grayImage`, `theorem_1_grayImage` |
| Theorem 2 (`268–274`) | $\mathcal{C}^\perp = \bigoplus \mu_i \mathcal{C}_i^\perp$ and self-dual iff componentwise | `componentCode_euclideanDual`, `euclideanDual_directSumRingCode`, `isSelfDual_iff_forall_component`, `theorem_2_dual_and_selfDual` |
| Def. 3.1 (`289–291`) | Cyclic codes over $R_{e,q}$ | `TauCeti.IsCyclicCode`, `isCyclicCode_ringR_iff`, `isCyclicCode_ringR_iff_coord` |
| Theorem 3 (`295–297`) | Cyclic codes $\leftrightarrow$ ideals of $R_{e,q}[x]/\langle x^n - 1\rangle$ | `isCyclicCode_ringR_iff_exists_ideal` |
| Theorem 4 (`305–307`) | Cyclic codes over $\mathbb{F}_q$: unique monic $g$ and dual $\langle h^*\rangle$ | `theorem_4_cyclic_field_generator_and_dual` |
| Theorem 5 (`310–312`) | $\mathcal{C}$ cyclic $\iff$ each $\mathcal{C}_i$ cyclic over $\mathbb{F}_q$ | `theorem_5_cyclic_decomposition` |
| Theorem 6 (`322–324`) | Unique ring generator $g(x) = \sum \mu_i g_i(x)$ dividing $x^n - 1$ | `theorem_6_cyclic_generator_poly` |
| Corollary 3.1 (`331–333`) | Every cyclic code is principal; $R_{e,q}[x]/\langle x^n - 1\rangle$ is a PIR | `cyclicCode_isPrincipal_ringR`, `isPrincipalIdealRing_polyQuot_ringR` |
| Corollary 3.2 (`335–341`) | $\mathcal{C}^\perp$ cyclic, generator $\sum \mu_i h_i^*(x)$, size $q^{\sum \deg g_i}$ | `corollary_3_2_cyclic_dual` |
| Example 2 (`352–372`) | $e=2, q=5, n=10$ Gray image $[20, 15, 4]$ | `example2` |
| Example 3 (`375–388`) | $e=2, q=11, n=5$ Gray image $[10, 6, 5]$ MDS | `example3` |
| Example 4 (`391–400`) & Table 1 (`597–661`) | $e=2$ setup and Rows 1–22 (Rows 13–14 repaired; Rows 21–22 over any $\mathbb{F}_9$) | `example4_matrix_setup`, `table1_row1`..`table1_row10`, `table1_row11`..`table1_row22`, `exists_field_card_nine_root` |
| Table 2 (`667–697`) | Rows 1–7 MDS codes over $\mathbb{F}_q$ (Row 6 repaired to $[18, 16, 3]$) | `table2_row1`..`table2_row7` |
| Def. 4.1 (`412–414`) | Reversible cyclic codes | `TauCeti.LinearCode.IsReversibleCyclicCode`, `isReversibleCyclicCode_ringR_iff`, `isReversibleCyclicCode_ringR_iff_coord` |
| Lemma 3 (`417–425`) | Yang–Massey (1994) LCD cyclic criteria over $\mathbb{F}_q$ | `lemma_3_part1_lcd_cyclic_field`, `lemma_3_part2_lcd_cyclic_field` |
| Theorem 7 (`428–430`) | $\mathcal{C}$ LCD $\iff$ each $\mathcal{C}_i$ LCD over $\mathbb{F}_q$ | `theorem_7_isLCD_cyclic_ringR`, `theorem_7_isLCD_cyclic_directSumRingCode` |
| Corollary 4.1 (`435–437`) | $\gcd(n,q) \neq 1$: LCD iff $g_i$ self-reciprocal with matching factor multiplicities | `corollary_4_1_lcd_cyclic_ringR` |
| Theorem 8 (`443–445`) | $\gcd(n,q) = 1$: $\mathcal{C}$ LCD $\iff$ each $\mathcal{C}_i$ reversible | `theorem_8_lcd_reversible_of_coprime`, `theorem_8_lcd_reversibleCyclic_of_coprime` |
| Corollary 4.2 (`449–451`) | $\gcd(n,q) = 1$: $\mathcal{C}$ LCD $\iff$ each $g_i$ self-reciprocal | `corollary_4_2_lcd_selfReciprocal_of_coprime` |
| Lemma 4 (`455–457`) | $\varphi(\mathcal{C} \cap \mathcal{C}^\perp) = \varphi(\mathcal{C}) \cap \varphi(\mathcal{C})^\perp$ | `lemma_4_grayMap_inter_dual`, `lemma_4_grayMap_image_inter_dual` |
| Theorem 9 (`463–465`) | $\mathcal{C}$ LCD over $R_{e,q} \iff \varphi(\mathcal{C})$ LCD over $\mathbb{F}_q$ | `theorem_9_isLCD_grayImage_iff` |
| Lemma 5 (`474–476`) | $\sum_{i \in T} \mu_i$ is a zero divisor for $\emptyset \subsetneq T \subsetneq \mathrm{Fin}\,e$ | `lemma_5_sum_crtIdempotent_isZeroDivisor` |
| Theorem 10 (`481–487`) | Free if $\deg g_i$ all equal; non-free if $\deg g_i$ not all equal; both exist as LCD | `theorem_10_part1_free`, `theorem_10_part2_nonfree`, `exists_free_and_nonfree_isLCD_cyclic_ringR`, `free_lcd_concrete_witness` |
| Example 5 (`489–502`) | $e=2, q=5, n=6$ non-free LCD image $[12, 8, 4]$ | `example5` |
| Example 6 (`505–519`) | $e=3, q=7, n=3$ non-free LCD image $[9, 6, 3]$ (repaired factorization & gcd) | `example6` |
| Example 7 (`521–530`) & Table 3 (`708–743`) | $e=2$ non-free LCD setup & Rows 1–10 (Row 6 repaired $n=6$; Rows 1, 5 proved `IsMDS`) | `example7_matrix_setup`, `example7_nonfree_lcd`, `table3_row1`..`table3_row10` |
| Remark 1 (`532–537`) | Polynomial list notation & Singleton gaps of Tables 1 and 3 | `remark1_part1`, `remark1_part2` |

## Formalization Notes

This file documents mathematical discrepancies found in the compiled text of `main.tex` (`arXiv:2106.07962v1`) under the paper's standing assumptions. Every item below has a formal, `sorry`-free counterexample verified under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2106_07962/Errata.lean) inside `namespace Papers.arxiv_2106_07962`, together with a formally proved sharp repair.

---

### 1. Theorem 1(1): Gray-image dimension is $ek$, not $k$

- **Source location**: Theorem 1 (``, `main.tex:235, 237`), `arXiv:2106.07962v1`.
- **Printed claim**: If $\mathcal{C}$ is a linear code of length $n$ over $R_{e,q}$ with $|\mathcal{C}| = q^{ek}$ and Gray distance $d_G$, then $\varphi(\mathcal{C})$ is an $[en, k, d_H]$ linear code over $\mathbb{F}_q$ with $d_H = d_G$.
- **Why it fails**: The Gray map $\varphi : R_{e,q}^n \to \mathbb{F}_q^{en}$ is an $\mathbb{F}_q$-linear bijection, so $|\varphi(\mathcal{C})| = |\mathcal{C}| = q^{ek}$ implies $\dim_{\mathbb{F}_q} \varphi(\mathcal{C}) = ek$ rather than $k$ (for any $e \ge 2$ and $k \ge 1$).
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2106_07962.erratum_theorem_1_part_1_dim` exhibits $e = 2$, $q = 5$, $n = 1$, $k = 1$, $M = \begin{psmallmatrix} 1 & 4 \\ 1 & 1 \end{psmallmatrix}$ ($M M^T = 2 I_2$), and $\mathcal{C} = R_{2,5}^1$, where $|\mathcal{C}| = 5^{2 \cdot 1}$ yet $\dim_{\mathbb{F}_5} \varphi(\mathcal{C}) = 2 \neq 1$.
- **Sharp repair**: `Papers.arxiv_2106_07962.theorem_1_grayImage_parameters` and `Papers.arxiv_2106_07962.theorem_1_grayImage` (`GrayMap.lean`), proving $\dim_{\mathbb{F}_q} \varphi(\mathcal{C}) = ek$ whenever $|\mathcal{C}| = q^{ek}$ (and more generally $\sum_i \dim_{\mathbb{F}_q} \mathcal{C}_i$).

---

### 2. Table A, Row 6: Second CRT coordinate formula for $e = 4, q = 17$

- **Source location**: Table A, Row 6 (``, `main.tex:584`), `arXiv:2106.07962v1`.
- **Printed claim**: For $e = 4, q = 17$ and $r = a_0 + u a_1 + u^2 a_2 + u^3 a_3 \in R_{4,17}$ with $\mu_2 = 16(u+1)(u+13)(u+16)$, the table prints $s_2 = a_0 + 13a_1 + 16a_2 + 4a_2$.
- **Why it fails**: The last term repeats $a_2$ instead of $a_3$ (evaluating $u \mapsto 13$ modulo $17$ gives $13^3 = 4 \pmod{17}$ as the coefficient of $a_3$).
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2106_07962.erratum_tableA_row6_s2` evaluates at $r = u^3$ ($a = (0, 0, 0, 1)$), where the true second CRT component is $4 \in \mathbb{F}_{17}$ while the printed formula gives $0 \neq 4$.
- **Sharp repair**: `Papers.arxiv_2106_07962.tableA_row6_crt` (`RingCRT.lean`), proving $s_2 = a_0 + 13a_1 + 16a_2 + 4a_3$.

---

### 3. Example 6: Factorization of $g_3(x)$ and coprimality index

- **Source location**: Example 6 (`main.tex:510`), `arXiv:2106.07962v1`.
- **Printed claim**: For $e = 3, q = 7, n = 3$, the source writes $g_3(x) = (x+2)(x+3) = x^2+x+1$ and states $\gcd(4, 7) = 1$ (instead of $\gcd(3, 7) = 1$).
- **Why it fails**: In $\mathbb{F}_7[x]$, $(x+2)(x+3) = x^2 + 5x + 6 \neq x^2 + x + 1$, which neither divides $x^3 - 1$ nor is self-reciprocal. The quadratic self-reciprocal factor of $x^3 - 1 = (x+3)(x+5)(x+6)$ is $(x+3)(x+5) = x^2 + x + 1$, and the code length is $n = 3$ (not $4$).
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2106_07962.erratum_example6_factorization` verifies $(x+2)(x+3) = x^2+5x+6 \neq x^2+x+1$, $(x+2)(x+3) \nmid x^3 - 1$, and non-self-reciprocity of $(x+2)(x+3)$, alongside the true factorization $(x+3)(x+5) = x^2+x+1 \mid x^3-1$.
- **Sharp repair**: `Papers.arxiv_2106_07962.example6` (`LCDExamples.lean`), establishing all $[9, 6, 3]$ non-free LCD properties with $g_3(x) = (x+3)(x+5) = x^2+x+1$ and $\gcd(3, 7) = 1$.

---

### 4. Table 1, Row 13: Gray-image dimension is $23$, not $24$

- **Source location**: Table 1, Row 13 (`main.tex:635`), `arXiv:2106.07962v1`.
- **Printed claim**: For $q = 7, n = 14$, $g_1(x) = x^4 + 5x^3 + 2x + 6$, $g_2(x) = x + 6$, and $M = \begin{psmallmatrix} -2 & 2 \\ 2 & 2 \end{psmallmatrix}$, the Gray image has parameters $[28, 24, 4]$.
- **Why it fails**: Both polynomials divide $x^{14} - 1$ and generate component dimensions $14 - 4 = 10$ and $14 - 1 = 13$, so $\dim_{\mathbb{F}_7} \varphi(\mathcal{C}) = 10 + 13 = 23 \neq 24$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2106_07962.erratum_table1_row13_dim` proves $g_1, g_2 \mid x^{14} - 1$, $\dim_{\mathbb{F}_7} \varphi(\mathcal{C}) = 23 \neq 24$, and $d_H(\varphi(\mathcal{C})) = 4$.
- **Sharp repair**: `Papers.arxiv_2106_07962.table1_row13` (`CyclicExamplesExt.lean`), verifying parameters $[28, 23, 4]$.

---

### 5. Table 1, Row 14: Component code length is $n = 16$, not $n = 14$

- **Source location**: Table 1, Row 14 (`main.tex:637`), `arXiv:2106.07962v1`.
- **Printed claim**: For $q = 7$, $g_1(x) = x + 6$, $g_2(x) = x^4 + 3x^3 + 5x^2 + 4x + 1$, and $M = \begin{psmallmatrix} -2 & 2 \\ 2 & 2 \end{psmallmatrix}$, the table prints $n = 14$ with Gray-image parameters $[32, 27, 4]$.
- **Why it fails**: At $n = 14$, the Gray-image length is $2n = 28 \neq 32$, $g_2 \nmid x^{14} - 1$, and the cyclic code generated by $\mu_1 g_1 + \mu_2 g_2$ has Gray-image dimension $23 \neq 27$. At $n = 16$, $2n = 32$ and $g_1, g_2 \mid x^{16} - 1$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2106_07962.erratum_table1_row14_length_and_div`.
- **Sharp repair**: `Papers.arxiv_2106_07962.table1_row14` (`CyclicExamplesExt.lean`), proving the cyclic Gray image at $n = 16$ has parameters $[32, 27, 4]$.

---

### 6. Table 2, Row 6: MDS Gray-image dimension is $16$, not $6$

- **Source location**: Table 2, Row 6 (`main.tex:689`), `arXiv:2106.07962v1`.
- **Printed claim**: For $q = 19, n = 9$, $g_1(x) = x + 3$, $g_2(x) = x + 8$, and $M = \begin{psmallmatrix} -2 & 2 \\ 2 & 2 \end{psmallmatrix}$, the table prints MDS parameters $[18, 6, 3]$.
- **Why it fails**: Since $g_1, g_2 \mid x^9 - 1$ both have degree $1$, the Gray image has dimension $(9 - 1) + (9 - 1) = 16 \neq 6$. Moreover, $18 - 6 + 1 = 13 \neq 3$ violates the Singleton bound for an MDS code, whereas $18 - 16 + 1 = 3$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2106_07962.erratum_table2_row6_dim` proves $\dim_{\mathbb{F}_{19}} \varphi(\mathcal{C}) = 16 \neq 6$ and exhibits a nonzero Gray codeword of weight $\le 3$.
- **Sharp repair**: `Papers.arxiv_2106_07962.table2_row6` (`MDSExamples.lean`), proving that $\varphi(\mathcal{C})$ is an $[18, 16, 3]$ MDS code.

---

### 7. Table 3, Row 6: Non-free LCD code length is $n = 6$, not $n = 4$

- **Source location**: Table 3, Row 6 (`main.tex:730`), `arXiv:2106.07962v1`.
- **Printed claim**: For $q = 7$, $g_1(x) = x^3 + 5x^2 + 2x + 6$, $g_2(x) = x + 1$, and $M = \begin{psmallmatrix} 1 & -1 \\ 1 & 1 \end{psmallmatrix}$, the table prints $n = 4$ with Gray-image parameters $[12, 8, 4]$.
- **Why it fails**: At $n = 4$, the Gray-image length is $2n = 8 \neq 12$, $g_1 \nmid x^4 - 1$, and the cyclic code generated by $\mu_1 g_1 + \mu_2 g_2$ has Gray-image dimension $4 \neq 8$. At $n = 6$, $\gcd(6, 7) = 1$ and $g_1, g_2 \mid x^6 - 1$ are self-reciprocal of distinct degrees.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2106_07962.erratum_table3_row6_length_and_div`.
- **Sharp repair**: `Papers.arxiv_2106_07962.table3_row6` (`LCDExamples.lean`), proving that at $n = 6$ the Gray image is an LCD code with parameters $[12, 8, 4]$.

---

### 8. Remark 1(2): Misprinted triple `46,21,4]` and Singleton-gap classification

- **Source location**: Remark 1(2) (`main.tex:535`), `arXiv:2106.07962v1`.
- **Printed claim**: Remark 1(2) prints `46,21,4]` (missing `[`) among the codes in Tables 1 and 3 satisfying $n - k + 1 - d = 2$, and asserts that all remaining codes in Tables 1 and 3 satisfy $n - k + 1 - d = 1$.
- **Why it fails**: First, $46 - 21 + 1 - 4 = 22 \neq 2$ (`46,21,4]` is a misprint for Table 3 Row 9 $[26, 21, 4]$, which has gap $26 - 21 + 1 - 4 = 2$). Second, among the remaining codes in Tables 1 and 3, not all satisfy $n - k + 1 - d = 1$:
  - Table 1 Row 13 (repaired $[28, 23, 4]$) has Singleton gap $28 - 23 + 1 - 4 = 2$;
  - Table 3 Row 9 ($[26, 21, 4]$) has Singleton gap $26 - 21 + 1 - 4 = 2$;
  - Table 3 Row 4 ($[48, 42, 4]$) has Singleton gap $48 - 42 + 1 - 4 = 3$;
  - Table 3 Rows 1 and 5 ($[6, 3, 4]$) are MDS codes with Singleton gap $6 - 3 + 1 - 4 = 0$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2106_07962.erratum_remark1_part2_gaps`.
- **Sharp repair**: `Papers.arxiv_2106_07962.remark1_part2` (`LCDExamples.lean`), proving the gap-$2$ identity for the nine valid listed codes and repaired Table 3 Row 9 $[26, 21, 4]$, as well as the exact Singleton gap of all ten Table 3 codes.
