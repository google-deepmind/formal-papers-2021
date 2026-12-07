# A Crank-Based Approach to the Theory of 3-Core Partitions (`arXiv:2101.01512v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record five mathematical statement discrepancies encountered when formalizing Olivier Brunat and Rishi Nath, *"A crank-based approach to the theory of 3-core partitions"*, `arXiv:2101.01512v1` (`3cores-brunat-nath.tex`, DOI: https://doi.org/10.1090/proc/15748), in Lean 4 under standard Lean axioms. For each item we cite the compiled source location in `arXiv:2101.01512v1`, describe the discrepancy in mathematical terms, point to a compiling counterexample on canonical carriers, and point to the amended theorem proved in `Papers.arxiv_2101_01512`.

---

### 1. Sign Factor in the $2 \times 2$ Orthogonal Group Parametrizations

- **Source location**: `3cores-brunat-nath.tex` (`arXiv:2101.01512v1`), Section 2, proof of Theorem 2.1, lines 522–530.
- **Note**: In the displayed rotation-reflection parametrizations of $\mathcal{O}_2(\mathbb{R})$ and $\mathcal{O}_2(D) = P^{-1}\mathcal{O}_2(\mathbb{R})P$ (with $\varepsilon \in \{-1, 1\}$), entry $(2, 2)$ is printed as $\cos\theta$ rather than $\varepsilon\cos\theta$:
  \[
    \begin{pmatrix} \cos\theta & -\varepsilon\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix},
    \qquad
    \begin{pmatrix} \cos\theta & -\varepsilon\sqrt{3}\sin\theta \\ \frac{1}{\sqrt{3}}\sin\theta & \cos\theta \end{pmatrix}.
  \]
  When $\varepsilon = -1$, omitting $\varepsilon$ in entry $(2, 2)$ excludes reflections such as $\mathrm{diag}(1, -1) \in \mathcal{O}_2(\mathbb{R}) \cap \mathcal{O}_2(D)$ (which would require $\cos\theta = 1$ and $\cos\theta = -1$ simultaneously). Note that the order-$6$ matrix $R$ used subsequently in Section 2 specializes to $\varepsilon = 1$ and $\theta = \pi / 3$, which is unaffected.
- **Lean counterexample**: `Papers.arxiv_2101_01512.erratum_orthogonalGroup_unedited_param` (`Papers/arxiv_2101_01512/OrthogonalGroup.lean`).
- **Amended statements**: `Papers.arxiv_2101_01512.mem_orthogonalGroup_fin_two_iff` and `Papers.arxiv_2101_01512.mem_orthogonalGroupOf_dMat_iff` (`Papers/arxiv_2101_01512/OrthogonalGroup.lean`), using $(2, 2)$-entry $\varepsilon\cos\theta$ (`rotReflMatrix`, `dRotReflMatrix`).

---

### 2. Codomain and Modulus Conditions for the Crank in Remark 2.2(iii)

- **Source location**: `3cores-brunat-nath.tex` (`arXiv:2101.01512v1`), Section 2, Remark 2.2(iii), lines 666–670.
- **Note**: Following Dyson's definition of a crank in Section 1 (lines 345–347, a map $A \to B$ whose fibers all have equal cardinality), Remark 2.2(iii) states that $\mathfrak{c} : \mathcal{U}_k \to (\mathbb{Z}/3\mathbb{Z})^2$, $(x, y) \mapsto (\overline{2x}, \overline{2x + 2y})$, is a crank for $\mathcal{U}_k$ for any positive even integer $k$, deducing $|\mathcal{U}_k| \equiv 0 \pmod 6$. Two refinements are needed:
  1. When $k = 12n + 4$ and $\mathcal{U}_k \neq \emptyset$ (for instance $n = 1$, $k = 16$), $\mathfrak{c}$ takes values in the $6$-element subset $\{(\overline{1}, \overline{1}), (\overline{2}, \overline{1}), (\overline{1}, \overline{0}), (\overline{2}, \overline{2}), (\overline{1}, \overline{2}), (\overline{2}, \overline{0})\} \subsetneq (\mathbb{Z}/3\mathbb{Z})^2$, so the three pairs with first coordinate $\overline{0}$ have empty fibers unless the codomain is restricted to that $6$-element image.
  2. When $k$ is a positive even integer divisible by $3$ (for instance $k = 12$), every $(x, y) \in \mathcal{U}_{12}$ satisfies $3 \mid x$, so $\mathfrak{c}(\mathcal{U}_{12}) = \{(\overline{0}, \overline{1}), (\overline{0}, \overline{2})\}$ is disjoint from the $6$-element set and does not partition $\mathcal{U}_{12}$ into six equal fibers. Nevertheless, the divisibility $6 \mid |\mathcal{U}_k|$ itself holds for every positive even integer $k$ because $G = \langle R \rangle$ of order $6$ stabilizes $\mathcal{U}_k$ and acts freely whenever $k > 0$.
- **Lean counterexamples**: `Papers.arxiv_2101_01512.not_isCrank_crankMap_sixteen` and `Papers.arxiv_2101_01512.erratum_remark_crank_twelve` (`Papers/arxiv_2101_01512/Crank.lean`).
- **Amended statements**: `Papers.arxiv_2101_01512.isCrank_crankRestricted` (codomain-restricted crank on $\mathcal{U}_{12n+4}$ onto `crankImage`) and `Papers.arxiv_2101_01512.six_dvd_intSolCount_of_even_pos` ($6 \mid u(k)$ for every positive even $k$) (`Papers/arxiv_2101_01512/Crank.lean`).

---

### 3. Crank Value on the $(1, 1) \bmod 3$ Representative Set in Remark 3.4

- **Source location**: `3cores-brunat-nath.tex` (`arXiv:2101.01512v1`), Section 3, Remark 3.4, lines 838–844.
- **Note**: Remark 3.4 states that the fiber of $(\overline{1}, \overline{1})$ with respect to the crank $\mathfrak{c}$ corresponds to $\mathcal{C}_n$ (via $\vartheta : \mathcal{C}_n \to \mathcal{U}_{12n+4}$, $(x, y) \mapsto (6x + 3y + 1, 3y + 1)$). Because $\mathfrak{c}(u, v) = (\overline{2u}, \overline{2(u + v)})$ records the modulo-$3$ coordinates of $R(u, v)$ rather than of $(u, v)$, every vector $(u, v) \in \mathrm{Im}(\vartheta) = \mathcal{F}_n$ (satisfying $u \equiv v \equiv 1 \pmod 3$) has crank value $\mathfrak{c}(u, v) = (\overline{2}, \overline{1})$, whereas $\mathfrak{c}^{-1}(\{(\overline{1}, \overline{1})\}) = R^5(\vartheta(\mathcal{C}_n))$ consists of vectors congruent to $(\overline{2}, \overline{0}) \pmod 3$. (Similarly, in Subsection 5.2 on line 1318, $(2X, 2Y)$ has coordinate residue $(\overline{2}, \overline{1})$ (`mod_three_prodTwo`) and crank value $\mathfrak{c}(2X, 2Y) = (\overline{1}, \overline{0})$ (`crankMap_prodTwo`), so applying $R^{-1} = R^5$ indeed lands in $\mathcal{F}_N = \mathrm{Im}(\vartheta)$ (`stepR_iter_five_prodTwo`).)
- **Lean counterexample**: `Papers.arxiv_2101_01512.erratum_remark_reverse_one` at $n = 1$ ($k = 16$), where $\vartheta(0, -1) = (-2, -2)$ satisfies $\mathfrak{c}(-2, -2) = (\overline{2}, \overline{1}) \neq (\overline{1}, \overline{1})$ while $(-4, 0) \in \mathfrak{c}^{-1}(\{(\overline{1}, \overline{1})\}) \setminus \mathrm{Im}(\vartheta)$ (`Papers/arxiv_2101_01512/ThreeCoreParam.lean`).
- **Amended statements**: `Papers.arxiv_2101_01512.crankMap_eq_two_one_iff_mem_repSet`, `Papers.arxiv_2101_01512.threeCoreEquivCrankFiberTwoOne` (via $\vartheta$ onto the $(\overline{2}, \overline{1})$-fiber), and `Papers.arxiv_2101_01512.threeCoreEquivCrankFiberOneOne` (via $R^5 \circ \vartheta$ onto the $(\overline{1}, \overline{1})$-fiber) (`Papers/arxiv_2101_01512/ThreeCoreParam.lean`).

---

### 4. Unit Adjustment Factor $\xi_{\underline{j}} \in \mathcal{R}^{\times}$ in Theorem 4.1

- **Source location**: `3cores-brunat-nath.tex` (`arXiv:2101.01512v1`), Section 4, Theorem 4.1 (, ), lines 1080–1095.
- **Note**: Theorem 4.1 defines $y_{\underline{j}} = x_{\underline{j}} q_n$ without a unit factor and asserts that for every $\underline{j} \in \mathcal{V}_n$ there exist integers $u_{\underline{j}} \equiv v_{\underline{j}} \equiv 1 \pmod 3$ such that $y_{\underline{j}} = \frac{1}{2}(u_{\underline{j}} + v_{\underline{j}} i\sqrt{3})$. In both the proof of Theorem 4.1 (line 1147, $\xi q_n x_{\underline{j}}$) and Example 4.4 (lines 1197–1199, $y_{1,0} = (1 + \mathbf{j})^2 \alpha_2$ and $y_{1,1} = (1 + \mathbf{j})^2 \alpha_4$), the product $x_{\underline{j}} q_n$ is multiplied by a unique unit $\xi_{\underline{j}} \in \mathcal{R}^{\times} = \langle 1 + \mathbf{j} \rangle$ so that its half-lattice coordinates lie in $\mathcal{F}_n$. Without this unit factor, at $n = 2$ ($3n + 1 = 7 \in \Pi_1$, $q_2 = 1$), for *any* choice of Eisenstein prime $x_7$ of norm $7$, the two products $x_{\underline{j}} q_2$ are $\overline{x_7}$ and $x_7$, whose second coordinates $-v$ and $v$ cannot both be congruent to $1$ modulo $3$.
- **Lean counterexamples**: `Papers.arxiv_2101_01512.erratum_unedited_yElem_two` (`Papers/arxiv_2101_01512/EisensteinFactorization.lean`) and `Papers.arxiv_2101_01512.erratum_thm_eisenstein_two` (`Papers/arxiv_2101_01512/EisensteinCores.lean`).
- **Amended statements**: `Papers.arxiv_2101_01512.existsUnique_unit_repSet_of_exponentBox`, `Papers.arxiv_2101_01512.exponentBoxEquivCharVec`, `Papers.arxiv_2101_01512.charVecSet_eq_range_exponentBox`, and `Papers.arxiv_2101_01512.thm_eisenstein` (`Papers/arxiv_2101_01512/EisensteinCores.lean`).

---

### 5. Prime-Modulus Non-Congruence Condition in Subsection 5.3(ii)–(iii)

- **Source location**: `3cores-brunat-nath.tex` (`arXiv:2101.01512v1`), Section 5, Subsection 5.3 (*Remarks on a question of Han*), items (ii) and (iii), lines 1366–1373 and 1391–1392.
- **Note**: For $N = (6k - 1)^2 n + (6k - 1) m + 4k - 1$ ($n \ge 0$, $m \ge 1$, $k \ge 1$), lines 1366–1373 add to Han's condition $m \not\equiv 2k - 1 \pmod{6k - 1}$ the assumption that $\nu_p(6k - 1)$ is odd for primes $p \equiv 2 \pmod 3$ dividing $6k - 1$, then deduce from $p \mid 3n(6k - 1) + 3m + 2$ that $m \equiv 2k - 1 \pmod p$ and conclude that this contradicts $m \not\equiv 2k - 1 \pmod{6k - 1}$. When $6k - 1$ is a proper power or multiple of $p$, $m \equiv 2k - 1 \pmod p$ is compatible with $m \not\equiv 2k - 1 \pmod{6k - 1}$: for instance, at $n = 0$, $m = 1$, $k = 21$, one has $6k - 1 = 125 = 5^3$ (whose sole prime factor is $5 \in \Pi_2$, with odd valuation $\nu_5(125) = 3$) and $m = 1 \not\equiv 41 = 2k - 1 \pmod{125}$, yet $N = 208$ satisfies $3N + 1 = 625 = 5^4$ and $a_3(208) = 1 \neq 0$. Strengthening the non-congruence condition to hold modulo a prime $p \in \Pi_2$ with $\nu_p(6k - 1)$ odd ($m \not\equiv 2k - 1 \pmod p$, which is the exact condition established in the proof of item (iii) on line 1384 when $6k - 1 = p^{\nu_p(3N+1)}$) makes both item (ii) and the full characterization in item (iii) hold verbatim.
- **Lean counterexamples**: `Papers.arxiv_2101_01512.erratum_han_part_two_unedited_208` and `Papers.arxiv_2101_01512.exists_erratum_han_part_two_unedited` (`Papers/arxiv_2101_01512/HanQuestion.lean`).
- **Amended statements**: `Papers.arxiv_2101_01512.threeCoreCount_hanFamilyTwo_repaired`, `Papers.arxiv_2101_01512.threeCoreCount_eq_zero_iff_han`, and `Papers.arxiv_2101_01512.threeCoreCount_ne_zero_iff_not_han` (`Papers/arxiv_2101_01512/HanQuestion.lean`).

## Source & Attribution

- **Title**: *A crank-based approach to the theory of 3-core partitions*
- **Author(s)**: Olivier Brunat, Rishi Nath
- **Copyright**: Copyright © 2021 Olivier Brunat, Rishi Nath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.01512 (`arXiv:2101.01512v1`, `arXiv:2101.01512`); DOI: https://doi.org/10.1090/proc/15748; *Proceedings of the American Mathematical Society*, 150 (2022), 977–988.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2101.01512v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes `arXiv:2101.01512v1` (`3cores-brunat-nath.tex`) in Lean 4 inside `namespace Papers.arxiv_2101_01512`. Every definition, lemma, theorem, remark, concrete worked example, and diagram in Sections 1–5 is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no assumed open conjectures.

### Shared Mathematical Carriers

- **Partitions, Young diagrams, Frobenius symbols, and $p$-core characteristic vectors**: `Nat.Partition`, `YoungDiagram`, `YoungDiagram.IsCore`, `Nat.Partition.IsCore`, `YoungDiagram.frobeniusTop`, `YoungDiagram.frobeniusBot`, `YoungDiagram.pCoreVec`, `YoungDiagram.isCoreEquivZeroSumVec`, and `Nat.Partition.threeCoreEquiv` (`PaperLib.Combinatorics.Young.CoreVector`).
- **Eisenstein integers, cyclotomic number fields, and ideal norms**: `EisensteinInt`, `EisensteinInt.eisensteinNorm`, `NumberField.RingOfIntegers`, and `Ideal.absNorm`.
- **Linear and dihedral symmetry groups**: `GL (Fin 2) ℝ`, `Matrix.orthogonalGroup (Fin 2) ℝ`, and `DihedralGroup 6`.

---

## Section-to-Module Mapping

| Paper Section (`arXiv:2101.01512v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2101_01512`) |
|:--- |:--- |:--- |
| Section 1: Dyson cranks, $x^2 + 3y^2 = k$, $\mathcal{U}_k$, $u(k)$, Fermat–Euler nonvanishing | `OrthogonalGroup.lean`, `EisensteinCores.lean` | `IsCrank`, `IsCrank.card_mul_eq`, `intSolSet`, `intSolCount`, `intSolCount_ne_zero_of_prime_mod_three_eq_one` |
| Section 2: $\mathcal{O}_2(A)$, $\mathcal{A}_k$, $\mathcal{B}_k$, $\mathcal{O}_2(\mathbb{R}) \simeq \mathcal{O}_2(D)$, order-$6$ subgroup $G = \langle R \rangle$ | `OrthogonalGroup.lean` | `orthogonalGroupOf`, `orthogonalGroupOfOneEquiv`, `mem_orthogonalGroup_fin_two_iff`, `orthogonalGroupOneEquivD`, `mem_orthogonalGroupOf_dMat_iff`, `circleEquivEllipse`, `rMat`, `crankG`, `natCard_crankG` |
| Section 2, Theorem 2.1, 6-cycle diagram, Remark 2.2 | `Crank.lean` | `stepR`, `crankMap`, `crankImage`, `crankCycle`, `crankRestricted`, `thm_action`, `exists_cyclic_subgroup_thm_action`, `isCrank_crankRestricted`, `six_dvd_intSolCount_of_even_pos`, `existsUnique_mod_three_one_one_in_orbit` |
| Section 3: $\mathcal{E}$, $\mathcal{C}$, $\mathcal{E}_n$, $a_3(n)$, $\mathcal{C}_n$, pointed $3$-abacus, Lemma 3.1, Theorem 3.2, Remarks 3.3–3.4 | `ThreeCoreParam.lean` | `threeCorePartitions`, `threeCoreCount`, `charVecSet`, `threeCoreEquivCharVec`, `hasBlackBeadOverFence`, `hasWhiteBeadUnderFence`, `thetaMap`, `thetaMap_injective`, `repSet`, `thm_main`, `threeCoreMulFinSixEquivIntSol`, `intSolCount_twelve_mul_add_four`, `threeCoreEquivCrankFiberTwoOne`, `threeCoreEquivCrankFiberOneOne` |
| Section 3, Example 3.5 ($n = 9$ abaci and $n = 37, \mathcal{U}_{448}$) and Remark 3.6 (conjugation, $S$, $\mathrm{asc}_3(n)$, $D_6 \simeq \langle R, S \rangle$) | `SelfConjugateCores.lean` | `abacus_diagramFiveThreeOne`, `abacus_diagramThreeTwoTwoOneOne`, `intSolFinset_fourHundredFortyEight_eq`, `conjSol`, `sMat`, `selfConjThreeCoresEquivSqModThree`, `selfConjThreeCoreCount_le_one`, `selfConjThreeCoreCount_quad_eq`, `dihedralEquivClosureRS` |
| Section 4: arithmetic of $\mathbb{Z}[\omega]$, units $C_6 = \langle 1 + \omega \rangle$, $\Pi_1, \Pi_2$, $\mathcal{V}_n$, $x_{\underline{j}}$, $q_n$, unique norm-$(3n+1)$ factorization | `EisensteinRing.lean`, `EisensteinFactorization.lean` | `eisensteinEuclideanDomain`, `eisensteinIntEquivRingOfIntegers`, `orderOf_oneAddOmegaUnit`, `finSixEquivUnits`, `prime_three_mod_two`, `exists_prime_eisensteinNorm_eq_of_mod_three_eq_one`, `halfLattice`, `exponentBox`, `xElem`, `qNat`, `eisensteinNorm_eq_three_mul_add_one_iff_existsUnique` |
| Section 4, Theorem 4.1, Han–Ono ideal bijection, Remark 4.2, Remark 4.3, Example 4.4 ($n = 100$) | `EisensteinCores.lean` | `rhoMap`, `rhoEquivNormSet`, `thm_eisenstein`, `exponentBoxEquivCharVec`, `exponentBoxEquivThreeCores`, `threeCoreEquivEisensteinIdeals`, `threeCoreEquivRingOfIntegersIdeals`, `threeCoreCount_eq_prod_of_even`, `threeCoreCount_eq_ite`, `threeCoreDiagrams_hundred` |
| Section 5.1, Remark 5.1(i)–(ii), and Section 5.2 (, explicit crank/Eisenstein bijection $\alpha$) | `AmazingEquality.lean` | `threeCoreCount_hirschhorn_sellers`, `threeCoreCount_eq_of_isSquare_no_prime_mod_one`, `scaleCharVecEquiv`, `scaleThreeCoreEquiv`, `threeCoreCount_three_mul_mul_add`, `threeCoreCount_amazing_equality`, `alphaMap`, `alphaCharVecEquiv`, `amazingThreeCoreEquiv` |
| Section 5.3 (*Remarks on a question of Han*): family (i), $N = 58$ counterexample, repaired family (ii), complete characterization (iii) | `HanQuestion.lean` | `threeCoreCount_hanFamilyOne`, `han_conjecture_part_two_counterexample_58`, `erratum_han_part_two_unedited_208`, `threeCoreCount_hanFamilyTwo_repaired`, `threeCoreCount_eq_zero_iff_han`, `threeCoreCount_ne_zero_iff_not_han` |

 Companion reusable Frobenius-symbol / $p$-abacus core-vector background (`YoungDiagram.pCoreVec`, `YoungDiagram.isCoreEquivZeroSumVec`, `Nat.Partition.threeCoreEquiv`) is developed in `PaperLib/Combinatorics/Young/CoreVector.lean`.

---
