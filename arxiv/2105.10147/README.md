# New Construction of Z-Complementary Code Sets and Mutually Orthogonal Complementary Sequence Sets (`arXiv:2105.10147v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bingsheng Shen, Yang Yang, and Zhengchun Zhou, *New Construction of Z-Complementary Code Sets and Mutually Orthogonal Complementary Sequence Sets* (`arXiv:2105.10147v1`).

## Formalization Notes

The notes below record the mathematical discrepancies identified between the compiled LaTeX source of Bingsheng Shen, Yang Yang, and Zhengchun Zhou, *New Construction of Z-Complementary Code Sets and Mutually Orthogonal Complementary Sequence Sets* (`arXiv:2105.10147v1`, `main.tex`), and the formal statements proved in Lean 4.

---

### 1. ZCCS Family-Size Upper Bound When $Z \nmid L$ (`Lemma 2`, Section 2.1)

- **Source location**: Section 2.1, `Lemma 2` (Eq. (7), `main.tex` lines 141–147).
- **Source statement**: States that any $(M, N, L, Z)$-ZCCS satisfies $M \le N \lfloor L / Z \rfloor$.
- **Note**: When $N \ge 2$ and $Z \nmid L$, the quantity $N \lfloor L / Z \rfloor$ can be strictly smaller than $\lfloor N L / Z \rfloor$, and codes can exceed $N \lfloor L / Z \rfloor$. For $(M, N, L, Z) = (3, 2, 3, 2)$ over $\mathbb{Z}_6$, $N \lfloor L / Z \rfloor = 2 \lfloor 3 / 2 \rfloor = 2$, whereas $M = 3 \le \lfloor 2 \cdot 3 / 2 \rfloor = 3$. The tight bound is $M Z \le N L$ (equivalently $M \le \lfloor N L / Z \rfloor$), which agrees with $M \le N \lfloor L / Z \rfloor$ whenever $Z \mid L$.
- **Counterexample & Repair in Lean** ([Preliminaries.lean](Papers/arxiv_2105_10147/Preliminaries.lean)):
  - `lemma2Counterexample` defines an explicit $6$-ary $(3, 2, 3, 2)$-ZCCS family over $\mathbb{Z}_6$.
  - `lemma2Counterexample_isZCCS` and `lemma2Counterexample_refutes_floor_bound` prove `IsZCCS 6 _ 3 2 3 2 lemma2Counterexample` and `¬ (3 ≤ 2 * (3 / 2))`.
  - `zccs_mul_le`, `zccs_card_le_div`, and `zccs_card_le_of_dvd` establish $M Z \le N L$ for all $1 \le N$ and $1 \le Z \le L$, and recover $M \le N (L / Z)$ when $Z \mid L$.

---

### 2. Univariate Evaluation Offset in `Example 2` (Section 3)

- **Source location**: Section 3, `Example 2` (`main.tex` lines 220–235).
- **Source statement**: Sets $q = 5$, $m = 2$, $\alpha = 1$, $\pi(1) = 2$, $\pi(2) = 1$, $c_0 = 0$, $(c_{1,1}, c_{1,2}) = (1, 3)$, $(c_{2,1}, c_{2,2}) = (2, 4)$, $(c_{3,1}, c_{3,2}) = (1, 1)$, $(c_{4,1}, c_{4,2}) = (0, 3)$, and displays five length-$25$ sequences $\mathbf{f}_1, \dots, \mathbf{f}_5$ over $\mathbb{Z}_5$.
- **Note**: Evaluating the formula $f(x_1, x_2) = x_1 x_2 + \sum_{l=1}^4 \sum_{k=1}^2 c_{l,k} x_k^l + c_0 \pmod 5$ at $x = 15$ ($x_1 = 0, x_2 = 3$) and $x = 20$ ($x_1 = 0, x_2 = 4$) gives $3(3) + 4(9) + 1(27) + 3(81) = 315 \equiv 0 \pmod 5$ and $3(4) + 4(16) + 1(64) + 3(256) = 908 \equiv 3 \pmod 5$, whereas the printed sequences have $4$ and $2$ at those positions, shifting all entries at indices $15 \dots 24$ ($x_2 \in \{3, 4\}$) by $-1 \pmod 5$. Because altering values solely as a function of $x_2$ replaces the univariate $x_2$-polynomial by another polynomial over $\mathbb{Z}_5$, the printed matrix remains a valid $(5, 25)$-CSS.
- **Witnesses in Lean** ([EBFComplementarySets.lean](Papers/arxiv_2105_10147/EBFComplementarySets.lean)):
  - `example2Seq_mismatch_15` proves `example2Seq 0 ⟨15, _⟩ = 4` while `ebfCSSSet 5 _ 2 _ 1 (Equiv.swap 0 1) example2Coeff 0 0 ⟨15, _⟩ = 0`.
  - `example2Seq_isCSS` verifies directly that the printed matrix `example2Seq` is a $(5, 25)$-CSS.

---

### 3. Nonemptiness Condition $v < m$ and Permutation Terminology in `Theorem 2` (Section 3)

- **Source location**: Section 3, `Theorem 2` (`main.tex` lines 238–249).
- **Source statement**: States "Let $q \ge 2$, $m \ge 2$ and $v \le m$ be a nonnegative integer, $\pi$ be a partition of $\{1, 2, \dots, m - v\}$", and evaluates $x_{\pi(m - v)}$ in $s_n^p(\mathbf{x})$.
- **Note**: First, "partition" is a typographical slip for "permutation" (matching `Theorem 1` and `Example 3`). Second, evaluating $\pi(m - v)$ requires $\{1, \dots, m - v\}$ to be nonempty, i.e., $m - v \ge 1$ ($v < m$; at $v = m$ the domain $\{1, \dots, m - v\} = \emptyset$ has no element $\pi(m - v)$).
- **Formalization in Lean** ([ZCCSConstruction.lean](Papers/arxiv_2105_10147/ZCCSConstruction.lean)):
  - `ebfZCCSFunc`, `ebfZCCSFamily`, and `ebfZCCSFamily_isZCCS` take `hv : v < m` and `π : Equiv.Perm (Fin (m - v))`.

---

### 4. Additive Negation $-\mathbf{B}^m$ vs. Phase Negation $\mathbf{B}^m \oplus (q / 2)$ in `Theorem 5` (Section 4)

- **Source location**: Section 4, `Theorem 5` (`main.tex` lines 490–547).
- **Source statement**: Given an $(M, L_1)$-CCC $\mathcal{A}$ and an $(M, L_2)$-CCC $\mathcal{B}$ over $\mathbb{Z}_q$, defines $\mathbf{C}^m = \begin{bmatrix} \mathbf{A}^m \mid \mathbf{B}^m \\ \mathbf{A}^m \mid -\mathbf{B}^m \end{bmatrix}$ "where $-\mathbf{B}^m$ means that the additive inverse of $\mathbf{B}^m$ over $\mathbb{Z}_q$", and states in the proof that $R_{\mathbf{b}_n^{m_2}, \mathbf{a}_n^{m_1}}^*(L_1 - \tau) + R_{-\mathbf{b}_n^{m_2}, \mathbf{a}_n^{m_1}}^*(L_1 - \tau) = 0$.
- **Note**: Under the $q$-th root-of-unity lift $b \mapsto \xi^b = e^{2\pi i b / q}$, additive negation in $\mathbb{Z}_q$ corresponds to complex conjugation $\xi^{-b} = \overline{\xi^b}$ rather than complex negation $-\xi^b$. In particular, $-0 \equiv 0 \pmod q$ for all $q \ge 2$ (and over $\mathbb{Z}_2$, $-b \equiv b \pmod 2$ for every element), so cross-terms between $\mathbf{A}^m$ and $\mathbf{B}^m$ add constructively rather than cancelling. Phase negation $\xi^{b'} = -\xi^b$ over $\mathbb{Z}_q$ requires $2 \mid q$ and $b' = b + q / 2$ (`halfShiftSeq q`), or complex-valued CCCs over $\mathbb{C}$ with entrywise complex negation. (Additionally, splitting non-negative shifts $\tau \ge 0$ at $L_1$ handles both $L_1 \le L_2$ and $L_2 < L_1$ uniformly without assuming $L_1 \le L_2$.)
- **Counterexamples & Repairs in Lean** ([ConcatenationConstructions.lean](Papers/arxiv_2105_10147/ConcatenationConstructions.lean)):
  - `mosccLiteral_q2_not_isMOCSS` and `mosccLiteral_q3_not_isMOCSS` exhibit explicit $(2, 1)$-CCCs over $\mathbb{Z}_2$ and $(3, 1)$-CCCs over $\mathbb{Z}_3$ whose literal concatenation `mosccLiteralFamily` fails `IsMOCSS`.
  - `mosccHalfShiftFamily` and `mosccHalfShiftFamily_isMOCSS` prove that replacing $-\mathbf{B}^m$ with $\mathbf{B}^m \oplus (q / 2)$ (`halfShiftSeq q`) yields a valid $(M, 2 M, L_1 + L_2)$-MOCSS for every even $q$ (`2 ∣ q`) and all $M, L_1, L_2 \in \mathbb{N}$, instantiated on the binary $(2, 4, 11)$-MOCSS witness `binaryMOCSS_2_4_11_isMOCSS` (`Remark 5`).
  - `mosccComplexFamily` and `mosccComplexFamily_isTypeIZCCS` prove the corresponding construction for complex-valued CCCs over $\mathbb{C}$ using entrywise complex negation.

## Source & Attribution

- **Title**: *New Construction of Z-Complementary Code Sets and Mutually Orthogonal Complementary Sequence Sets*
- **Author(s)**: Bingsheng Shen, Yang Yang, Zhengchun Zhou
- **Copyright**: Copyright © 2021 Bingsheng Shen, Yang Yang, Zhengchun Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.10147 (`arXiv:2105.10147v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, family-size bounds, constructions, remarks, and explicit numerical examples in Sections 2–4 of `arXiv:2105.10147v1` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s. (Section 5 of the preprint contains only a narrative comparison table and concluding summary.) Four statement discrepancies identified during formalization are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Map & Source Correspondence

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [Preliminaries.lean](Papers/arxiv_2105_10147/Preliminaries.lean) | Section 2.1–2.2 (`Definitions 1–5`, `Lemmas 1–2`, `Example 1`) | `interleaveSeq`, `shiftSeq`, `concatSeq`, `negSeq`, `halfShiftSeq`, `seqCrossCorr`, `setCrossCorr`, `IsCSS`, `IsESCSS`, `IsZCCS`, `IsMOCSS`, `IsCCC`, `mocss_card_le`, `zccs_mul_le`, `zccs_card_le_of_dvd`, `lemma2Counterexample_refutes_floor_bound`, `littleEndianDigit`, `littleEndianDigitEquiv`, `littleEndianSplitEquiv`, `ebfSeq`, `example1_x1`, `example1_x2`, `example1_x1_mul_x2_add_one` |
| [EBFComplementarySets.lean](Papers/arxiv_2105_10147/EBFComplementarySets.lean) | Section 3 (`Lemma 3`, `Theorem 1`, `Example 2`) | `ebfCSSFunc`, `ebfCSSSet`, `ebfCSSPair_crossCorr_eq_zero`, `ebfCSSSet_isCSS`, `ternaryCSSFunc`, `ternaryCSSSet`, `ternaryCSSSet_isCSS`, `example2Seq`, `example2Seq_isCSS`, `example2Seq_mismatch_15` |
| [ZCCSConstruction.lean](Papers/arxiv_2105_10147/ZCCSConstruction.lean) | Section 3 (`Theorem 2`, `Remarks 1–2`, `Example 3`, `Table 1`) | `ebfZCCSFunc`, `ebfZCCSFamily`, `ebfZCCSFamily_isZCCS`, `ebfZCCSFamily_optimal`, `ebfZCCSFamily_ccc_of_v_zero`, `example3ZCCS`, `table1Matrices`, `example3ZCCS_eq_table1`, `table1Matrices_isZCCS` |
| [ConcatenationConstructions.lean](Papers/arxiv_2105_10147/ConcatenationConstructions.lean) | Section 4 (`Lemma 4`, `Theorems 3–5`, `Remarks 3–5`) | `phiSeq`, `mocssConcatFamily`, `mocssConcatFamily_crossCorr_eq_zero`, `mocssConcatFamily_isMOCSS_of_evenOrtho`, `mocssConcatFamily_isMOCSS`, `escssInterleaveFamily`, `escssInterleaveFamily_orth`, `escssInterleaveFamily_isESCSS`, `cccFromESCSSFamily`, `cccFromESCSSFamily_isCCC`, `ccc2x8_isCCC`, `mosccLiteral_q2_not_isMOCSS`, `mosccLiteral_q3_not_isMOCSS`, `mosccHalfShiftFamily`, `mosccHalfShiftFamily_isMOCSS`, `mosccComplexFamily`, `mosccComplexFamily_isTypeIZCCS`, `binaryMOCSS_2_4_11_isMOCSS` |

## Highlights of Formalized Results

1. **Sequence Set Predicates & Tight Family-Size Bounds ([Preliminaries.lean](Papers/arxiv_2105_10147/Preliminaries.lean))**:
   - Bridges $q$-ary aperiodic correlation and code predicates (`IsCSS`, `IsESCSS`, `IsZCCS`, `IsMOCSS`, `IsCCC`) to `PaperLib.InformationTheory.aperiodicCrossCorr`, `PaperLib.InformationTheory.codeCrossCorr`, `PaperLib.InformationTheory.IsGolayComplementarySet`, `PaperLib.InformationTheory.IsTypeIZCCS`, and `PaperLib.InformationTheory.IsCompleteComplementaryCode`.
   - Proves the Suehiro–Hatori bound $M \le N$ (`mocss_card_le`) and the tight Feng–Fan–Zhou bound $M Z \le N L$ (`zccs_mul_le`), together with an explicit $6$-ary $(3, 2, 3, 2)$-ZCCS (`lemma2Counterexample_refutes_floor_bound`) refuting $M \le N \lfloor L / Z \rfloor$ when $Z \nmid L$.

2. **Direct EBF Constructions of CSSs and ZCCSs ([EBFComplementarySets.lean](Papers/arxiv_2105_10147/EBFComplementarySets.lean), [ZCCSConstruction.lean](Papers/arxiv_2105_10147/ZCCSConstruction.lean))**:
   - Proves `ebfCSSSet_isCSS` (Theorem 1) and its ternary specialization `ternaryCSSSet_isCSS` (Lemma 3) via single-coordinate radix shift orbits (`PaperLib.InformationTheory.sum_eq_zero_of_fin_orbit`) and modular character orthogonality (`PaperLib.InformationTheory.sum_rootOfUnity_eq_zero`), and verifies the $5$-ary $(5, 25)$-CSS of Example 2 (`example2Seq_isCSS`).
   - Proves `ebfZCCSFamily_isZCCS` (Theorem 2) producing $(q^{v+1}, q, q^m, q^{m-v})$-ZCCSs for $q \ge 2$, $m \ge 2$, $0 \le v < m$, proves optimality $q^{v+1} = q \cdot (q^m / q^{m-v})$ (`ebfZCCSFamily_optimal`), proves reduction to $(q, q^m)$-CCCs at $v = 0$ (`ebfZCCSFamily_ccc_of_v_zero`), and verifies all $9 \times 3 \times 27$ entries of Table 1 (`example3ZCCS_eq_table1`, `table1Matrices_isZCCS`).

3. **Concatenation Constructions of MOCSSs and CCCs ([ConcatenationConstructions.lean](Papers/arxiv_2105_10147/ConcatenationConstructions.lean))**:
   - Proves `mocssConcatFamily_isMOCSS_of_evenOrtho` and `mocssConcatFamily_isMOCSS` (Lemma 4 and Remark 3), `escssInterleaveFamily_orth` and `escssInterleaveFamily_isESCSS` (Theorem 3 and Remark 4), and the recursive $(M_1 M_2 / 2, 2 L_1 L_2)$-CCC construction `cccFromESCSSFamily_isCCC` (Theorem 4), instantiated on a concrete binary $(2, 8)$-CCC (`ccc2x8_isCCC`).
   - Refutes the literal $\mathbb{Z}_q$ additive-inverse formulation of Theorem 5 (`mosccLiteral_q2_not_isMOCSS`, `mosccLiteral_q3_not_isMOCSS`), proves both the repaired even-$q$ half-alphabet phase-negation construction `mosccHalfShiftFamily_isMOCSS` and the complex-valued construction `mosccComplexFamily_isTypeIZCCS` (without needing $L_1 \le L_2$), and verifies the concrete binary $(2, 4, 11)$-MOCSS of Remark 5 (`binaryMOCSS_2_4_11_isMOCSS`).
