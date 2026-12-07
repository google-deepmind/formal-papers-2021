# The Equivalence of Linear Codes Implies Semi-Linear Equivalence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Simeon Ball and James Dixon**, *"The equivalence of linear codes implies
semi-linear equivalence"* (`arXiv:2107.07912v1`).

## Source & Attribution

- **Title**: *The equivalence of linear codes implies semi-linear equivalence*
- **Author(s)**: Simeon Ball, James Dixon
- **Copyright**: Copyright © 2021 Simeon Ball, James Dixon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.07912 (`arXiv:2107.07912v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview and Scope

A code $C$ of length $n$ over an alphabet $F$ is a subset of $F^n$. Two codes $A, B \subseteq F^n$
are **equivalent** (`IsCodeEquivalent`, defined via `TauCeti.hammingIsometry`) if $B$ is obtained
from $A$ by applying a coordinate permutation $\alpha$ followed by independent permutations
$\sigma_1, \dots, \sigma_n \in S_F$ at each coordinate. When $F = \mathbb{F}_q$ is a finite field
and $A, B \le \mathbb{F}_q^n$ are linear codes (`TauCeti.LinearCode`), two stronger notions of
equivalence are standard:
- **Linear (monomial) equivalence** (`TauCeti.IsMonomialEquivalent`), where each coordinate map is
  multiplication by a nonzero scalar $c_i \in \mathbb{F}_q^\times$ combined with a coordinate
  permutation;
- **Semilinear equivalence** (`TauCeti.IsSemilinearEquivalent`), where a global field automorphism
  $\beta \in \mathrm{Aut}(\mathbb{F}_q)$ is applied across all coordinates before nonzero scalar
  multiplications and a coordinate permutation.

For additive codes $A, B \le \mathbb{F}_q^n$ (`TauCeti.AdditiveCode`), **additive equivalence** is
captured by the canonical `TauCeti.AdditiveCode.IsAdditiveEquivalent` (coordinate permutation
combined with coordinatewise additive automorphisms $\sigma_i \in \mathrm{Aut}_+(F)$, proved
equivalent over $\mathbb{F}_{p^h}$ to bijective linearized $p$-polynomials
$x \mapsto \sum_{i=0}^{h-1} c_{ij} x^{p^i}$).

All paper-specific declarations live inside `namespace Papers.arxiv_2107_07912`.

---

## Formalization Notes

1. **Incidence condition in Lemma 2 (`main.tex:116–206`, `arXiv:2107.07912v1`)**:
   In the proof of Lemma 2 (`main.tex:174–190`), after assuming that the $r$-th parity column of
   $A$ is not of weight one ($\alpha_{1r}, \alpha_{2r} \neq 0$) and deducing that $\tau_r$ is
   additive, transferring additivity from column $r$ to information coordinate $j$ via
   $\beta_{jr}\,\tau_j(a_j) = \tau_r(\alpha_{jr} a_j)$ (`main.tex:183`) requires $\alpha_{jr} \neq 0$
   (and $\beta_{jr} \neq 0$) for that row $j$ and heavy column $r$ (or at least that row $j$ has a
   nonzero entry in *some* parity column of weight at least $2$). When the parity block
   $M = (\alpha_{jr})$ contains at least one column of weight $\ge 2$ alongside an information row
   $j$ whose only nonzero parity entry lies in a weight-$1$ parity column $r'$, the single-entry
   relation $\beta_{jr'}\,\tau_j(x) = \tau_{r'}(\alpha_{jr'} x)$ (`main.tex:193–205`) only couples
   $\tau_j$ and $\tau_{r'}$ to each other.
   * **Counterexample and refutations**: Over $\mathbb{F}_5$ (`ZMod 5`) with $k = 3$, $m = 2$
     ($n = 5$), take $A = B = [I_3 \mid M]$ (`counterexampleBlockLemma2`) with
     $$M = \begin{pmatrix} 1 & 0 \\ 1 & 0 \\ 0 & 1 \end{pmatrix}.$$
     Every column of $A$ and $B$ is nonzero and the code has minimum distance $2$, while parity
     column $0$ has weight $2$ ($M_{0,0} = M_{1,0} = 1$). Taking $\sigma_i = \mathrm{id}$ on
     $\mathrm{inl}(0), \mathrm{inl}(1), \mathrm{inr}(0)$ and the transposition $(1\;\;2)$ on
     $\mathrm{inl}(2), \mathrm{inr}(1)$ (`counterexamplePermsLemma2`) fixes $0 \in \mathbb{F}_5$
     and maps $A.\mathrm{generatedBy}$ bijectively onto $B.\mathrm{generatedBy}$, yet at
     $j = \mathrm{inl}(2)$ we have
     $\tau_j(1 + 1) = \tau_j(2) = 1 \neq 4 = 2 + 2 = \tau_j(1) + \tau_j(1)$ in $\mathbb{F}_5$
     (`Papers.arxiv_2107_07912.exists_counterexample_additivelemma`). This yields formal
     standard-Lean-axioms refutations `Papers.arxiv_2107_07912.not_additivelemma` and
     `Papers.arxiv_2107_07912.not_additivelemma_of_two_le_minDist`, together with the
     standing-hypothesis non-vacuity witness `Papers.arxiv_2107_07912.nonvacuity_additivelemma`.
   * **Sharp repaired statements and downstream results**: `shiftPerm_inr_add_of_two_nonzeros`
     (additivity on every parity column of weight $\ge 2$),
     `shiftPerm_inl_add_iff_shiftPerm_inr_add_of_ne_zero` (bidirectional transfer across nonzero
     entries), `shiftPerm_add_of_row_incident_heavy_col` (sharp global additivity when every parity
     column is nonzero and every row meets a heavy column), and
     `shiftPerm_add_of_forall_entry_ne_zero`. All downstream results are formalized (Lemma 3 holds
     unconditionally via `Papers.arxiv_2107_07912.coordShiftMap_image_eq`, and the valid regimes
     of Theorem 1 hold via these sharp row-incident/heavy-column repairs).

2. **Heavy-column connectedness in Theorem 1 (`main.tex:98–100` & `247–319`, `arXiv:2107.07912v1`)**:
   In Case 2 of the proof (`main.tex:271–319`), after expanding the additive maps $\sigma_j$ as
   linearized $p$-polynomials $\sigma_j(x) = \sum_{i=0}^{h-1} c_{ji} x^{p^i}$ over
   $\mathbb{F}_q = \mathbb{F}_{p^h}$ and deriving Equation (9)
   ($\beta_{jr} c_{ji} = c_{ri} \alpha_{jr}^{p^i}$, `main.tex:286`), propagating a single Frobenius
   exponent $t \in \{0, \dots, h-1\}$ across all coordinates (`main.tex:288–306`) assumes that the
   heavy parity columns (weight $\ge 2$) of $M_A$ lie in a single connected component of the
   row-column support incidence graph `HeavyColAdj`.
   * **Counterexample and refutations**: Over $\mathbb{F}_4 = \{0, 1, \omega, \omega^2\}$
     (`GaloisField 2 2`) in dimension $k = 4$, consider the $4 \times 8$ block-diagonal matrices
     $$\mathrm{blockGenA} = \begin{pmatrix}
     1 & 0 & 1 & 1 & 0 & 0 & 0 & 0 \\
     0 & 1 & 1 & \omega & 0 & 0 & 0 & 0 \\
     0 & 0 & 0 & 0 & 1 & 0 & 1 & 1 \\
     0 & 0 & 0 & 0 & 0 & 1 & 1 & \omega
     \end{pmatrix}, \qquad
     \mathrm{blockGenB} = \begin{pmatrix}
     1 & 0 & 1 & 1 & 0 & 0 & 0 & 0 \\
     0 & 1 & 1 & \omega & 0 & 0 & 0 & 0 \\
     0 & 0 & 0 & 0 & 1 & 0 & 1 & 1 \\
     0 & 0 & 0 & 0 & 0 & 1 & 1 & \omega^2
     \end{pmatrix},$$
     and repeat each column $m \in \{0, \dots, 7\}$ across a fiber of size $m + 1$ in
     `DecompCoord := Σ m : Fin 8, Fin (m.val + 1)` of total length $\sum_{m=0}^7 (m + 1) = 36$ (and
     its `Fin 36` reindexing). The resulting $4$-dimensional linear codes `decompCodeA` and
     `decompCodeB` have no zero columns and minimum distance $\ge 2$ (`decompCodeA_ne_bot`,
     `decompCodeB_ne_bot`, `two_le_hammingMinDist_decompCodeA`,
     `two_le_hammingMinDist_decompCodeB`), and are code-equivalent via $\mathrm{id}$ on fibers
     $m \in \{0, 1, 2, 3\}$ and Frobenius $x \mapsto x^2$ on fibers $m \in \{4, 5, 6, 7\}$
     (`isCodeEquivalent_decompCodeA_decompCodeB`). However, preserving the distinct fiber sizes
     $1, \dots, 8$ forces any global semilinear automorphism $\beta \in \mathrm{Aut}(\mathbb{F}_4)$
     to satisfy both $\beta(\omega) = \omega$ and $\beta(\omega) = \omega^2$
     (`not_isSemilinearEquivalent_decompCodeA_decompCodeB`,
     `Papers.arxiv_2107_07912.exists_counterexample_mainthm_decomposable`). This yields the
     formal refutations `Papers.arxiv_2107_07912.not_mainthm`,
     `Papers.arxiv_2107_07912.not_mainthm_of_two_le_minDist`,
     `Papers.arxiv_2107_07912.not_mainthm_fin`, and
     `Papers.arxiv_2107_07912.not_mainthm_fin_of_two_le_minDist`, alongside the standing-hypothesis
     non-vacuity witness `Papers.arxiv_2107_07912.nonvacuity_mainthm`.
   * **Repaired theorems across all valid regimes**:
     `isSemilinearEquivalent_iff_isCodeEquivalent_of_connectedHeavyCols` (connected heavy parity
     columns), `isMonomialEquivalent_standardGenMatrix_of_colWeight_le_one` (all columns of weight
     $\le 1$), `isSemilinearEquivalent_iff_isCodeEquivalent_of_forall_entry_ne_zero` (all-nonzero
     parity block, matching `main.tex:288–305`),
     `isSemilinearEquivalent_iff_isCodeEquivalent_of_isMDS` (all MDS linear codes),
     `isSemilinearEquivalent_iff_isCodeEquivalent_of_finrank_le_three` (all linear codes of
     dimension $k \le 3$, which also covers Example 5 unconditionally), and
     `isMonomialEquivalent_iff_isCodeEquivalent_of_card_eq_prime` /
     `isSemilinearEquivalent_iff_isCodeEquivalent_of_card_eq_prime` (all linear codes over prime
     fields $\mathbb{F}_p$).

3. **Printed matrix entry in Example 5 (`main.tex:368–377`, `arXiv:2107.07912v1`)**:
   In the displayed generator matrix $G_2$ (`main.tex:368–372`), entry $(2, 4)$ ($0$-indexed
   $(1, 3)$) is printed as $e$ rather than $e^5$ (as obtained from $G_1$ via $e \mapsto e^5$,
   $e^6 \mapsto e^7$ in `[BGL2021, Table 3]`). On the literally printed matrix `exampleG2Printed`,
   columns $i \neq 3$ vanish on the conic $x_1 x_2 + e^3 x_1 x_3 + x_2 x_3 = 0$
   (`exampleConic_col_exampleG2Printed_of_ne_three`), whereas the fourth column $(1, e, e^7)^T$
   evaluates to $e + e^{10} + e^8 = e + e^2 + 1 = 2e + 2 = e^6 \neq 0$
   (`exampleConic_col_three_exampleG2Printed`, `exampleConic_col_three_exampleG2Printed_ne_zero`).
   With $(1, 3)$-entry $e^5$ (`exampleG2`), the fourth column $(1, e^5, e^7)^T$ evaluates to
   $e^5 + e^{10} + e^{12} = (2e + 1) + (e + 1) + 1 = 0$, all eight columns lie on the conic
   (`exampleConic_col_exampleG2`), no nonzero ternary quadratic form vanishes on the columns of $G_1$
   (`eq_zero_of_forall_col_exampleG1_on_conic`), all three codes $C_1, C_2, C_3$ are $(8, 9^3, 6)_9$
   MDS codes, and $C_1, C_2, C_3$ are pairwise inequivalent (`not_isCodeEquivalent_exampleC1_exampleC2`,
   `not_isCodeEquivalent_exampleC1_exampleC3`, `not_isCodeEquivalent_exampleC2_exampleC3`).

4. **Closing remark (`main.tex:394`)**:
   The informal remark conjecturing that no further equivalence class of $(8, 9^3, 6)_9$ MDS codes
   exists is an open classification question outside the proved theorems of the paper.

---

## Module Structure

| Module | Paper Section | Mathematical Content |
| :--- | :--- | :--- |
| [`CodeEquivalence.lean`](Papers/arxiv_2107_07912/CodeEquivalence.lean) | Section 1 & Section 2 (part I) | General code equivalence (`coordPermMap`, `codeEquivMap := TauCeti.hammingIsometry`, `IsCodeEquivalent`), Hamming distance invariance, bridges from permutation/monomial/semilinear equivalence, standard-form generator matrices $(I_k \mid M)$ (`standardGenMatrix`), shifted permutations (`shiftPerm`, `coordShiftMap`), Lemma 3 (`coordShiftMap_image_eq`), Equations (1)–(6), repaired Lemma 2, and Case-2 refutations (`not_additivelemma`, `not_additivelemma_of_two_le_minDist`, `nonvacuity_additivelemma`) |
| [`LinearizedPolynomials.lean`](Papers/arxiv_2107_07912/LinearizedPolynomials.lean) | Section 2 (part II) | Bijective representation of additive maps $\mathbb{F}_{p^h} \to \mathbb{F}_{p^h}$ by linearized $p$-polynomials (`linearizedPolyEval`, `linearizedPolyAddMonoidHom`, `bijective_linearizedPolyAddMonoidHom`, `linearizedPolyAddEquiv`), Equation (9) (`mul_coeff_eq_coeff_mul_pow`), and iterated Frobenius automorphisms (`frobeniusPowRingEquiv`) |
| [`SemilinearEquivalence.lean`](Papers/arxiv_2107_07912/SemilinearEquivalence.lean) | Section 2 (part III) | Row-and-column scaling criteria (`isSemilinearEquivalent_standardGenMatrix_of_scale`, `isMonomialEquivalent_standardGenMatrix_of_scale`), Case 1 and Case 2 of Theorem 1 (`isMonomialEquivalent_standardGenMatrix_of_colWeight_le_one`, `isSemilinearEquivalent_standardGenMatrix_of_connectedHeavyCols`, `isSemilinearEquivalent_iff_isCodeEquivalent_of_connectedHeavyCols`), and unconditional Theorem 1 for all-nonzero parity blocks, MDS codes, $k \le 3$, and prime fields $\mathbb{F}_p$ |
| [`MainThmCounterexample.lean`](Papers/arxiv_2107_07912/MainThmCounterexample.lean) | Section 2 (part IV) | Decomposable $4$-dimensional counterexample over `GaloisField 2 2` (`decompCodeA`, `decompCodeB`, `exists_counterexample_mainthm_decomposable`), formal Case-2 refutations of literal Theorem 1 (`not_mainthm`, `not_mainthm_of_two_le_minDist`, `not_mainthm_fin`, `not_mainthm_fin_of_two_le_minDist`), and standing-hypothesis witness (`nonvacuity_mainthm`) |
| [`AdditiveMDS.lean`](Papers/arxiv_2107_07912/AdditiveMDS.lean) | Section 3 (part I) | Bridges between `IsCodeEquivalent` and canonical `TauCeti.AdditiveCode.IsAdditiveEquivalent`, additive MDS codes (`IsAdditiveMDS`, `isAdditiveMDS_iff_card_eq_of_nontrivial`, `isAdditiveMDS_toAddSubgroup_iff_isMDS`), systematic operator blocks $(I_h \mid \alpha_{r, j})$ (`additiveMDSRestrictEquiv`, `additiveMDSBlockEquiv`), Theorem 4 (`isCodeEquivalent_iff_isAdditivelyEquivalent_of_isAdditiveMDS`, `isCodeEquivalent_iff_linearizedPoly_of_isAdditiveMDS`), and `nonvacuity_addmdsthm` |
| [`Example5F9.lean`](Papers/arxiv_2107_07912/Example5F9.lean) | Section 3 (part II) | Example 5 over any 9-element field `(F, e)` with $e^2 = e + 1$ and `GaloisField 3 2` (`example5_gf9`): MDS/distance proofs for $C_1, C_2, C_3$, conic separation of $G_1$ and $G_2$ (plus `exampleG2Printed` typo analysis), non-linearity of $C_3$, and proof that $C_3$ is not equivalent as a code to any linear code (`not_isCodeEquivalent_linear_exampleC3`, `not_isCodeEquivalent_exampleC1_exampleC3`, `not_isCodeEquivalent_exampleC2_exampleC3`) |

---

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2107.07912v1`) | Lean 4 Declaration(s) | Module |
| :--- | :--- | :--- |
| Section 1: Code equivalence via $\alpha$ and $\sigma_i$ | `coordPermMap`, `codeEquivMap`, `IsCodeEquivalent`, `IsCodeEquivalent.refl`, `IsCodeEquivalent.symm`, `IsCodeEquivalent.trans` | [`CodeEquivalence.lean`](Papers/arxiv_2107_07912/CodeEquivalence.lean) |
| Section 1: Hamming distance and minimum distance preservation | `hammingDist_coordPermMap`, `hammingDist_codeEquivMap`, `IsCodeEquivalent.card_eq`, `IsCodeEquivalent.hammingMinDist_eq`, `IsCodeEquivalent.finrank_eq` | [`CodeEquivalence.lean`](Papers/arxiv_2107_07912/CodeEquivalence.lean) |
| Section 1: Linear and semilinear equivalence imply code equivalence | `semilinearMonomialEquiv_eq_codeEquivMap`, `isCodeEquivalent_of_isSemilinearEquivalent`, `isCodeEquivalent_of_isMonomialEquivalent`, `isCodeEquivalent_of_isPermutationEquivalent` | [`CodeEquivalence.lean`](Papers/arxiv_2107_07912/CodeEquivalence.lean) |
| Section 2: Standard-form generator matrix $G = (I_k \mid M)$ | `standardGenMatrix`, `mem_generatedBy_standardGenMatrix_iff`, `linearIndependent_row_standardGenMatrix`, `finrank_generatedBy_standardGenMatrix`, `standardGenMatrix_inj`, `exists_standardGenMatrix_of_coordPermMap_mem` | [`CodeEquivalence.lean`](Papers/arxiv_2107_07912/CodeEquivalence.lean) |
| Section 2, Lemma 3 | `shiftPerm`, `shiftPermEquiv`, `coordShiftMap`, `coordShiftMap_mem_of_coordPermMap_mem`, `coordShiftMap_image_eq` | [`CodeEquivalence.lean`](Papers/arxiv_2107_07912/CodeEquivalence.lean) |
| Section 2, Equations (1)–(6) | `coordPermMap_vecMul_standardGenMatrix_eq`, `sum_mul_perm_inl_eq_perm_inr_sum`, `mul_perm_inl_add_sum_erase_eq_perm_inr`, `sum_mul_perm_inl_zero_eq_perm_inr_zero`, `mul_shiftPerm_inl_eq_shiftPerm_inr_mul`, `sum_shiftPerm_inr_eq_shiftPerm_inr_sum`, `sum_perm_inr_sub_card_pred_mul_zero_eq` | [`CodeEquivalence.lean`](Papers/arxiv_2107_07912/CodeEquivalence.lean) |
| Section 2, Lemma 2: repairs, refutation & witness | `shiftPerm_inr_add_of_two_nonzeros`, `shiftPerm_inl_add_iff_shiftPerm_inr_add_of_ne_zero`, `shiftPerm_add_of_row_incident_heavy_col`, `shiftPerm_add_of_forall_entry_ne_zero`, `exists_counterexample_additivelemma`, `not_additivelemma`, `not_additivelemma_of_two_le_minDist`, `nonvacuity_additivelemma` | [`CodeEquivalence.lean`](Papers/arxiv_2107_07912/CodeEquivalence.lean) |
| Section 2: Linearized $p$-polynomials and Equation (9) | `linearizedPolyEval`, `linearizedPolyAddMonoidHom`, `injective_linearizedPolyAddMonoidHom`, `bijective_linearizedPolyAddMonoidHom`, `linearizedPolyAddEquiv`, `mul_coeff_eq_coeff_mul_pow`, `frobeniusPowRingEquiv` | [`LinearizedPolynomials.lean`](Papers/arxiv_2107_07912/LinearizedPolynomials.lean) |
| Section 2, Case 1 (Equation (7)) and Case 2 of Theorem 1 | `isSemilinearEquivalent_standardGenMatrix_of_scale`, `isMonomialEquivalent_standardGenMatrix_of_scale`, `isMonomialEquivalent_standardGenMatrix_of_colWeight_le_one`, `IsHeavyCol`, `HeavyColAdj`, `isSemilinearEquivalent_standardGenMatrix_of_connectedHeavyCols`, `isSemilinearEquivalent_iff_isCodeEquivalent_of_connectedHeavyCols` | [`SemilinearEquivalence.lean`](Papers/arxiv_2107_07912/SemilinearEquivalence.lean) |
| Section 2, Theorem 1: valid unconditional regimes | `isSemilinearEquivalent_iff_isCodeEquivalent_of_forall_entry_ne_zero`, `isSemilinearEquivalent_iff_isCodeEquivalent_of_isMDS`, `isSemilinearEquivalent_iff_isCodeEquivalent_of_finrank_le_three`, `isMonomialEquivalent_iff_isCodeEquivalent_of_card_eq_prime`, `isSemilinearEquivalent_iff_isCodeEquivalent_of_card_eq_prime` | [`SemilinearEquivalence.lean`](Papers/arxiv_2107_07912/SemilinearEquivalence.lean) |
| Section 2, Theorem 1: counterexample, refutation & witness | `DecompCoord`, `decompCodeA`, `decompCodeB`, `isCodeEquivalent_decompCodeA_decompCodeB`, `not_isSemilinearEquivalent_decompCodeA_decompCodeB`, `exists_counterexample_mainthm_decomposable`, `not_mainthm`, `not_mainthm_of_two_le_minDist`, `not_mainthm_fin`, `not_mainthm_fin_of_two_le_minDist`, `nonvacuity_mainthm` | [`MainThmCounterexample.lean`](Papers/arxiv_2107_07912/MainThmCounterexample.lean) |
| Section 3: Additive equivalence bridges and additive MDS systematic form | `isCodeEquivalent_of_isAdditivelyEquivalent`, `isAdditivelyEquivalent_of_isSemilinearEquivalent`, `isAdditivelyEquivalent_of_isMonomialEquivalent`, `IsAdditiveMDS`, `isAdditiveMDS_iff_card_eq_of_nontrivial`, `isAdditiveMDS_toAddSubgroup_iff_isMDS`, `additiveMDSRestrictEquiv`, `additiveMDSBlockHom`, `bijective_additiveMDSBlockHom`, `additiveMDSBlockEquiv`, `isAdditiveEquivalent_iff_linearizedPoly` | [`AdditiveMDS.lean`](Papers/arxiv_2107_07912/AdditiveMDS.lean) |
| Section 3, Theorem 4 and witness | `sum_additiveMDSBlockHom_shiftPerm_eq`, `additiveMDSBlockHom_shiftPerm_eq`, `shiftPerm_add_of_isAdditiveMDS`, `isAdditivelyEquivalent_of_isCodeEquivalent_of_isAdditiveMDS`, `isCodeEquivalent_iff_isAdditivelyEquivalent_of_isAdditiveMDS`, `isCodeEquivalent_iff_linearizedPoly_of_isAdditiveMDS`, `nonvacuity_addmdsthm` | [`AdditiveMDS.lean`](Papers/arxiv_2107_07912/AdditiveMDS.lean) |
| Section 3, Example 5: $(8, 9^3, 6)_9$ MDS codes $C_1, C_2, C_3$, conic separation, and pairwise inequivalence | `exampleG1`, `exampleC1`, `exampleG2`, `exampleG2Printed`, `exampleC2`, `exampleG3Subfield`, `exampleC3`, `isMDS_exampleC1`, `isMDS_exampleC2`, `isAdditiveMDS_exampleC3`, `hammingMinDist_exampleC1`, `hammingMinDist_exampleC2`, `hammingMinDist_exampleC3`, `exampleConic_col_exampleG2`, `exampleConic_col_three_exampleG2Printed_ne_zero`, `eq_zero_of_forall_col_exampleG1_on_conic`, `not_isCodeEquivalent_exampleC1_exampleC2`, `exists_mem_exampleC3_smul_notMem`, `not_isSemilinearEquivalent_linear_exampleC3`, `not_isCodeEquivalent_linear_exampleC3`, `not_isCodeEquivalent_exampleC1_exampleC3`, `not_isCodeEquivalent_exampleC2_exampleC3`, `example5_gf9` | [`Example5F9.lean`](Papers/arxiv_2107_07912/Example5F9.lean) |
