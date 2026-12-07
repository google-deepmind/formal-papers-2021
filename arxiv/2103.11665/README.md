# New Constructions of MDS Self-Dual and Self-Orthogonal Codes via GRS Codes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2103.11665v2` — Ziteng Huang, Weijun Fang, and Fang-Wei Fu,
*"New constructions of MDS self-dual and self-orthogonal codes via GRS codes"*.

## Formalization Notes

The notes below record one arithmetic branch-assignment discrepancy identified while formalizing
`arXiv:2103.11665v2` — Ziteng Huang, Weijun Fang, and Fang-Wei Fu, *"New constructions of MDS
self-dual and self-orthogonal codes via GRS codes"*.

### 1. Section 4, Example 2 (`New-constr-of-MDS-self-dual.tex`, lines 543–545, p. 7)

#### Source Statement (`arXiv:2103.11665v2`)

In Section 4, Example 2, the paper states:

> Let $q = 151^2$. Choose $(a, b, s_1, t_1) = (456, 150, 76, 23)$, $(a, b, s_2, t_2) = (456, 150, 75, 23)$, by Theorem 2, we can obtain two $151^2$-ary MDS self-dual codes of lengths $n_1 = 7296$ and $n_2 + 2 = 7248$.

#### Discrepancy Explanation

For $r = 151 \equiv 3 \pmod{4}$ ($q = 151^2 = 22801$) and $(a, b) = (456, 150)$, we have
$\frac{q - 1}{a} = 50$, $\frac{q - 1}{b} = 152$, and the parity factor in Theorem 2 is

$$\frac{(r + 1) b}{2 a} = \frac{152 \times 150}{2 \times 456} = \frac{22800}{912} = 25,$$

which is odd. Consequently, the parity of $\frac{(r + 1) b}{2 a} s^2 = 25 s^2$ coincides with the
parity of $s$:

* For $(s_1, t_1) = (76, 23)$, we have $n_1 = 76 \times 50 + 23 \times 152 = 7296$ and
  $\frac{(r + 1) b}{2 a} s_1^2 = 25 \times 76^2 = 144400$, which is **even** rather than odd.
  Moreover, on the evaluation set $T_1 = \mathrm{evalSetT}(\theta, 456, 150, 76, 23)$ of size
  $7296$, the nodal-derivative quadratic character $\eta(\delta_{T_1}(x))$ takes value $+1$ on the
  left coset branch and $-1$ on the right coset branch, so the constant-character criterion of
  Lemma 2 fails on $T_1$. Applying Theorem 2(ii) (the even branch) to $(s_1, t_1) = (76, 23)$
  yields a $151^2$-ary MDS Euclidean self-dual code of length $n_1 + 2 = 7298$ rather than
  $n_1 = 7296$.
* For $(s_2, t_2) = (75, 23)$, we have $n_2 = 75 \times 50 + 23 \times 152 = 7246$ and
  $\frac{(r + 1) b}{2 a} s_2^2 = 25 \times 75^2 = 140625$, which is **odd** rather than even.
  Moreover, on $T_2 = \mathrm{evalSetT}(\theta, 456, 150, 75, 23)$ of size $7246$, the element
  $x = 1 \in T_2$ satisfies $\eta(-x \, \delta_{T_2}(x)) = -1 \neq 1$, so the translation-infinity
  criterion of Corollary 1 fails on $T_2$. Applying Theorem 2(i) (the odd branch) to
  $(s_2, t_2) = (75, 23)$ yields a $151^2$-ary MDS Euclidean self-dual code of length $n_2 = 7246$
  rather than $n_2 + 2 = 7248$.

#### Lean 4 Counterexample and Amended Statement

In `Papers/arxiv_2103_11665/ExamplesAndErrata.lean` (supported by
`Papers/arxiv_2103_11665/NodalCharacters.lean`):

* `Papers.arxiv_2103_11665.not_odd_example2_s1_and_not_even_example2_s2` verifies that for
  $(r, a, b) = (151, 456, 150)$, $\frac{(r + 1) b}{2 a} s_1^2$ is not odd at $s_1 = 76$ and
  $\frac{(r + 1) b}{2 a} s_2^2$ is not even at $s_2 = 75$.
* `Papers.arxiv_2103_11665.example2_evalSetT_criterion_failure` and
  `Papers.arxiv_2103_11665.example2_galoisField_151_sq_criterion_failure` prove that on any field
  of order $151^2$ (and specifically `GaloisField 151 2`), $T_1$ fails Lemma 2's constant-character
  hypothesis and $T_2$ fails Corollary 1's translation-infinity hypothesis.
* `Papers.arxiv_2103_11665.example2_mds_isSelfDual_151_sq` and
  `Papers.arxiv_2103_11665.example2_galoisField_151_sq` prove the repaired existence statement from
  Theorem 2(ii) and Theorem 2(i), producing $151^2$-ary MDS Euclidean self-dual codes of lengths
  $n_1 + 2 = 7298$ and $n_2 = 7246$ (including over `GaloisField 151 2`).

## Source & Attribution

* **Title**: *New constructions of MDS self-dual and self-orthogonal codes via GRS codes*
* **Authors**: Ziteng Huang, Weijun Fang, Fang-Wei Fu
* **Copyright**: Copyright © 2021 Ziteng Huang, Weijun Fang, Fang-Wei Fu (retained under CC BY 4.0)
* **Source**: [https://arxiv.org/abs/2103.11665](https://arxiv.org/abs/2103.11665) (`arXiv:2103.11665v2`, submitted 2021-03-22, updated 2021-10-27)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The original work is provided "as-is" without warranties of any kind, as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2103_11665.lean` and `Papers/arxiv_2103_11665/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2103.11665v2` by translating its mathematical definitions, lemmas, propositions, theorems, corollaries, remarks, and examples into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization proves all mathematical definitions, lemmas, propositions, theorems,
corollaries, remarks, and explicit parameter examples of `arXiv:2103.11665v2` (Sections 1–5) in
Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems and no open-conjecture hypotheses; for Section 4 Example 2 ($q = 151^2$), where the
source text assigns the even and odd parity branches in reverse, the formalization proves both
counterexamples to the unswapped parameter assignments and the repaired existence theorems of lengths
$n_1 + 2 = 7298$ and $n_2 = 7246$ (see `## Formalization Notes`). (Table 1 summarizes previously published code
lengths from the literature, of which Fang–Liu–Luo [16, Theorem 1] is formalized in Remark 1;
Table 2 reports empirical computer-enumeration counts of distinct MDS self-dual lengths for the
five primes $r \in \{149, 151, 157, 163, 167\}$, i.e., $q = r^2 \in \{22201, 22801, 24649, 26569, 27889\}$.)

1. **Extended GRS codes and self-duality / self-orthogonality criteria (Section 2, Lemmas 1–5 and Corollary 1)**:
   * `TauCeti.extendedGRSEvalLinearMap`, `TauCeti.extendedGRSCode`, `TauCeti.extendedReedSolomonCode`:
     `k`-dimensional extended generalized Reed–Solomon codes $\mathrm{GRS}_k(\mathbf{a}, \mathbf{v}, \infty) \subseteq F^{\mathrm{Option}\,\iota}$ sending $f$ to $v_i f(a_i)$ at evaluation coordinates $\mathrm{some}\,i$ and to the unit-weight leading coefficient $f_{k-1}$ at the infinity coordinate $\mathrm{none}$.
   * `TauCeti.finrank_extendedGRSCode`, `TauCeti.hammingMinDist_extendedGRSCode`,
     `TauCeti.isMDS_extendedGRSCode`, `Papers.arxiv_2103_11665.grsCode_isMDS`,
     `Papers.arxiv_2103_11665.euclideanDual_grsCode_isMDS`,
     `Papers.arxiv_2103_11665.extendedGRSCode_isMDS`,
     `Papers.arxiv_2103_11665.euclideanDual_extendedGRSCode_isMDS`: dimension $k$, minimum Hamming distance $n + 2 - k$, MDS property, and dual MDS property.
   * `TauCeti.extendedGRSDualMultiplier`, `TauCeti.euclideanDual_extendedGRSCode`: explicit Euclidean
     dual $\mathrm{GRS}_k(\mathbf{a}, \mathbf{v}, \infty)^{\perp} = \mathrm{GRS}_{n+1-k}(\mathbf{a}, \mathbf{v}', \infty)$ with $v'_i = -(\delta_A(a_i) v_i)^{-1}$ at evaluation coordinates $\mathrm{some}\,i$ and unit weight $1$ at the infinity coordinate $\mathrm{none}$ (matching `TauCeti.extendedGRSEvalLinearMap`).
   * `TauCeti.nodalDeriv`, `TauCeti.nodalDeriv_disjoint_biUnion`, `TauCeti.eval_nodal_subgroup`,
     `TauCeti.eval_nodal_coset`, `TauCeti.nodalDeriv_subgroup`, `TauCeti.nodalDeriv_coset`,
     `Papers.arxiv_2103_11665.eval_nodal_subgroup_eq`,
     `Papers.arxiv_2103_11665.nodalDeriv_subgroup_eq`: nodal polynomial $f_{\gamma H}(x) = x^{|H|} - \gamma^{|H|}$ and nodal derivative $\delta_{\gamma H}(\gamma \alpha^j) = |H| \gamma^{|H|-1} \alpha^{-j}$ on multiplicative subgroups and cosets (**Lemma 1(i)–(ii)**).
   * `Papers.arxiv_2103_11665.exists_grsCode_isSelfDual_of_quadraticChar_nodalDeriv_eq`,
     `Papers.arxiv_2103_11665.exists_isMDS_isSelfDual_of_finset_even_quadraticChar_eq`: **Lemma 2**.
   * `Papers.arxiv_2103_11665.exists_extendedGRSCode_isSelfDual_of_quadraticChar_neg_nodalDeriv`: **Lemma 3**.
   * `Papers.arxiv_2103_11665.exists_grsCode_isSelfOrthogonal_of_poly`,
     `Papers.arxiv_2103_11665.exists_isMDS_isSelfOrthogonal_of_finset_const`,
     `Papers.arxiv_2103_11665.exists_isMDS_isSelfOrthogonal_of_finset_mul_self`: **Lemma 4**.
   * `Papers.arxiv_2103_11665.exists_extendedGRSCode_isSelfOrthogonal_of_poly`,
     `Papers.arxiv_2103_11665.exists_isMDS_isAlmostSelfDual_of_finset_even`: **Lemma 5**.
   * `Papers.arxiv_2103_11665.exists_isMDS_isSelfDual_of_quadraticChar_nodalDeriv`,
     `Papers.arxiv_2103_11665.exists_isMDS_isSelfDual_of_finset_quadraticChar_nodalDeriv`: **Corollary 1**.
2. **Coset evaluation sets and four families of MDS self-dual codes (Section 3, Theorems 1–2 and Propositions 1–2)**:
   * `Papers.arxiv_2103_11665.evalSetS`, `Papers.arxiv_2103_11665.card_evalSetS`,
     `Papers.arxiv_2103_11665.even_card_evalSetS`,
     `Papers.arxiv_2103_11665.quadraticChar_nodalDeriv_evalSetS_left`,
     `Papers.arxiv_2103_11665.quadraticChar_nodalDeriv_evalSetS_right`: evaluation set
     $S = \bigl(\bigcup_{i=0}^{s-1} \beta^i A\bigr) \cup \bigl(\bigcup_{j=0}^{t-1} \gamma^{2j+1} B\bigr)$
     (**Eq. (1)**) and nodal derivative character identities **Eq. (2)** and **Eq. (3)**.
   * `Papers.arxiv_2103_11665.exists_isMDS_isSelfDual_of_mod_four_eq_one_even`,
     `Papers.arxiv_2103_11665.exists_isMDS_isSelfDual_add_two_of_mod_four_eq_one_odd`: **Theorem 1(i)–(ii)**.
   * `Papers.arxiv_2103_11665.evalSetT`, `Papers.arxiv_2103_11665.card_evalSetT`,
     `Papers.arxiv_2103_11665.even_card_evalSetT`,
     `Papers.arxiv_2103_11665.quadraticChar_nodalDeriv_evalSetT_left`,
     `Papers.arxiv_2103_11665.quadraticChar_nodalDeriv_evalSetT_right`: evaluation set
     $T = \bigl(\bigcup_{i=0}^{t-1} \alpha^i B\bigr) \cup \bigl(\bigcup_{j=0}^{s-1} \xi^{2j+1} A\bigr)$
     (**Eq. (4)**) and nodal derivative character identities **Eq. (5)** and **Eq. (6)**.
   * `Papers.arxiv_2103_11665.exists_isMDS_isSelfDual_of_mod_four_eq_three_odd`,
     `Papers.arxiv_2103_11665.exists_isMDS_isSelfDual_add_two_of_mod_four_eq_three_even`: **Theorem 2(i)–(ii)**.
   * `Papers.arxiv_2103_11665.validDivisorPairs`,
     `Papers.arxiv_2103_11665.constructedLengthsFamilyOne`,
     `Papers.arxiv_2103_11665.constructedLengthsFamilyTwo`,
     `Papers.arxiv_2103_11665.constructedLengths`,
     `Papers.arxiv_2103_11665.constructedLengths_subset_canonical`,
     `Papers.arxiv_2103_11665.canonicalDivisorPairs`,
     `Papers.arxiv_2103_11665.biUnion_constructedLengths_eq_oddDivisors`,
     `Papers.arxiv_2103_11665.exists_isMDS_isSelfDual_of_mem_constructedLengths`: **Propositions 1 and 2** covering both $r \equiv 1 \pmod 4$ and $r \equiv 3 \pmod 4$ and both length families ($n$ and $n + 2$), together with the existence bridge.
3. **Special cases and concrete examples (Section 4, Remarks 1–2 and Examples 1–2)**:
   * `Papers.arxiv_2103_11665.exists_isMDS_isSelfDual_fang_liu_luo_one`,
     `Papers.arxiv_2103_11665.exists_isMDS_isSelfDual_fang_liu_luo_three`: **Remark 1** ($(a, b) = (r + 1, r - 1)$).
   * `Papers.arxiv_2103_11665.exists_isMDS_isSelfDual_card_add_one`: **Remark 2** (maximal length $q + 1$).
   * `Papers.arxiv_2103_11665.example1_mds_isSelfDual_149_sq`,
     `Papers.arxiv_2103_11665.example1_galoisField_149_sq`: **Example 1** ($q = 149^2$, lengths $7252$ and $7402$).
   * `Papers.arxiv_2103_11665.not_odd_example2_s1_and_not_even_example2_s2`,
     `Papers.arxiv_2103_11665.example2_evalSetT_criterion_failure`,
     `Papers.arxiv_2103_11665.example2_galoisField_151_sq_criterion_failure`,
     `Papers.arxiv_2103_11665.example2_mds_isSelfDual_151_sq`,
     `Papers.arxiv_2103_11665.example2_galoisField_151_sq`: **Example 2** ($q = 151^2$; see `## Formalization Notes` for the parity-branch swap between $s_1 = 76$ and $s_2 = 75$, giving lengths $n_1 + 2 = 7298$ and $n_2 = 7246$, together with the symbolic Lemma 2 / Corollary 1 criterion failure witnesses).
4. **MDS self-orthogonal and almost self-dual codes (Section 5, Theorems 3–4, and Section 1 Summary)**:
   * `Papers.arxiv_2103_11665.IsAlmostSelfDual`, `Papers.arxiv_2103_11665.isAlmostSelfDual_iff`: Euclidean almost self-dual codes.
   * `Papers.arxiv_2103_11665.exists_isMDS_isSelfOrthogonal_of_mod_four_eq_one`,
     `Papers.arxiv_2103_11665.exists_isMDS_isSelfOrthogonal_of_mod_four_eq_three`: **Theorem 3(i)–(ii)**.
   * `Papers.arxiv_2103_11665.exists_isMDS_isAlmostSelfDual_of_mod_four_eq_one_odd`,
     `Papers.arxiv_2103_11665.exists_isMDS_isAlmostSelfDual_of_mod_four_eq_three_even`: **Theorem 4(i)–(ii)**.
   * `Papers.arxiv_2103_11665.main_result_one`, `Papers.arxiv_2103_11665.main_result_two`,
     `Papers.arxiv_2103_11665.main_result_three`: **Section 1 summary items (1), (2), and (3)**.
   * `Papers.arxiv_2103_11665.nonvacuity_galoisField_5_sq`,
     `Papers.arxiv_2103_11665.nonvacuity_galoisField_3_sq`,
     `Papers.arxiv_2103_11665.nonvacuity_galoisField_11_sq`: concrete joint non-vacuity witnesses on `GaloisField`.

## Section-to-Module Mapping

| Paper Section | Items | Lean Module |
|:--- |:--- |:--- |
| Section 1 (Introduction) | Definition of almost self-dual code | `Papers/arxiv_2103_11665/CodingCriteria.lean` |
| Section 1 (Introduction) | Main Results (1), (2), (3) | `Papers/arxiv_2103_11665/MainResults.lean` |
| Section 2 (Preliminaries) | Extended GRS codes, dual of extended GRS codes, Lemmas 1–5, Corollary 1 | `PaperLib/InformationTheory/Coding/ExtendedReedSolomon.lean`, `Papers/arxiv_2103_11665/CodingCriteria.lean` |
| Section 3 (MDS self-dual codes) | Finite-field Frobenius & divisor parity | `Papers/arxiv_2103_11665/SquareField.lean` |
| Section 3 (MDS self-dual codes) | Eq. (1), Eq. (4), coset disjointness & cardinalities | `Papers/arxiv_2103_11665/EvaluationSets.lean` |
| Section 3 (MDS self-dual codes) | Eq. (2)–(3), Eq. (5)–(6), branch character formulas | `Papers/arxiv_2103_11665/NodalCharacters.lean` |
| Section 3 (MDS self-dual codes) | Propositions 1–2 (full divisor-pair reduction) | `Papers/arxiv_2103_11665/DivisorReduction.lean` |
| Section 3 (MDS self-dual codes) | Theorems 1–2 | `Papers/arxiv_2103_11665/MainResults.lean` |
| Section 4 (Comparison & Examples) | Remarks 1–2 | `Papers/arxiv_2103_11665/MainResults.lean` |
| Section 4 (Comparison & Examples) | Examples 1–2, Example 2 disproofs & `GaloisField` witnesses | `Papers/arxiv_2103_11665/ExamplesAndErrata.lean` |
| Section 5 (Self-orthogonal & almost self-dual) | Theorems 3–4 | `Papers/arxiv_2103_11665/MainResults.lean` |
