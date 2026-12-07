# Freidel-Maillet type presentations of $U_q(sl_2)$ (`arXiv:2106.11715v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Pascal Baseilhac, *Freidel-Maillet type presentations of $U_q(sl_2)$*, Nuclear Physics B 975 (2022) 115682 (`arXiv:2106.11715v2`), covering Notation 1.1 and Sections 2–4 (`main.tex` lines 499–1881). All definitions, lemmas, propositions, theorems, remarks, and explicit spin-0 and spin-1/2 representations are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. Ten local formula and parameter-side-condition discrepancies in the compiled preprint are formally refuted by genuine-carrier counterexamples over arbitrary fields and over $\mathbb{C}(q)$ (`RatFunc ℂ`), repaired sharply, and all downstream results proved in full (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Freidel-Maillet type presentations of $U_q(sl_2)$*
- **Author(s)**: Pascal Baseilhac
- **Copyright**: Copyright © 2021 Pascal Baseilhac (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.11715 (`arXiv:2106.11715v2`); DOI: https://doi.org/10.1016/j.nuclphysb.2022.115682; Nuclear Physics B 975 (2022) 115682
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

The formalization builds on canonical shared quantum-group carriers over arbitrary fields (and bridges over `ℂ` to `TauCeti.QuantumGroups.UqSl2.Casimir.Basic` and `TauCeti.UqSl2.LadderModule`):

- `PaperLib.Algebra.QuantumGroup.UqGl2.{Basic,Tensor,Hopf,FRT,FrtQuot}`: Chevalley presentation `QuantumGroup.UqGl2`, central elements $\Omega_{1,c}, \Omega_{2,c}$, central quotient $U'_q(\mathfrak{sl}_2)$ (`UqGl2Quot`), Hopf structure, $2 \times 2$ tensor-leg calculus, constant and spectral/non-symmetric XXZ $R$-matrices, RTT exchange predicate `IsRTTPair`, FRT presentation `Frt`, and quotient Hopf algebra `FrtQuot`.
- `PaperLib.Algebra.QuantumGroup.UqSl2.Equitable.{Basic,Hopf,LadderRep}`: Chevalley (`QuantumGroup.Chevalley`), equitable (`QuantumGroup.Equitable`), and non-homogeneous Borel (`QuantumGroup.BorelAlg`) presentations of $U_q(\mathfrak{sl}_2)$, equitable-to-Chevalley algebra and Hopf isomorphisms (`equitableEquivChevalley`, `equitableBialgEquivChevalley`), central Casimir elements $\Omega_c, \Omega_e$, `TauCeti.UqSl2` bridges, and $(m+1)$-dimensional ladder representations (`equitableLadderRep`).

## Module Map

Root import: `Papers.arxiv_2106_11715` (`Papers/arxiv_2106_11715.lean`), strictly inside `namespace Papers.arxiv_2106_11715`:

1. [Defs.lean](Papers/arxiv_2106_11715/Defs.lean): Notation 1.1 (`qComm`, `TauCeti.quantumInteger`) and Section 2 ($U_q(\mathfrak{gl}_2)$, Chevalley/equitable $U_q(\mathfrak{sl}_2)$, Casimir elements, ladder representations, and the repaired embedding into $U'_q(\mathfrak{sl}_2)$).
2. [FrtAndDressing.lean](Papers/arxiv_2106_11715/FrtAndDressing.lean): Subsection 3.1 (Theorem 3.1 FRT presentation, Remark 3.2 inverse $\mathcal{L}$-operators, quantum determinants $\det_q^{(1)}, \det_q^{(2)}$, quotient Lax operators `lPlusQuot`, `lMinusQuot`) and abstract Sklyanin-type Freidel–Maillet dressing (`IsFreidelMailletPair`, `IsScalarFreidelMailletPair`).
3. [KOperators.lean](Papers/arxiv_2106_11715/KOperators.lean): Subsection 3.2 dressed $K$-operators $\mathcal{K}^{\pm,\alpha}$ in $U_q(\mathfrak{gl}_2)$, Hopf coaction laws (Lemma 3.3 & Lemma 3.4), and Subsection 3.3 Chevalley and equitable $K$-operators $\mathcal{K}_c^\pm, \mathcal{K}_e^\pm$.
4. [FreidelMaillet.lean](Papers/arxiv_2106_11715/FreidelMaillet.lean): Theorem 3.5 Freidel–Maillet presentation isomorphisms (`FmChevalley`, `FmEquitable`), swapped $R_{21}^{-1}$ relations `(3.40)`–`(3.41)` (disproof and diagonal repair), Remark 3.6 inverse $K$-operators, and Proposition 3.7 inverse Freidel–Maillet relations.
5. [FreidelMailletBorel.lean](Papers/arxiv_2106_11715/FreidelMailletBorel.lean): Remark 3.8 cyclic rotation presentation (`FmRotEquitable`), `(3.50)` non-homogeneous Borel Freidel–Maillet presentation (`FmBorel`), and Remark 3.9 modified $(R^{(0)})^{-1}$ presentations (including `(3.51)` disproof and repair).
6. [FreidelMailletHopf.lean](Papers/arxiv_2106_11715/FreidelMailletHopf.lean): Proposition 3.10 comultiplication and counit rules on $\mathcal{K}_c^\pm, \mathcal{K}_e^\pm$, antipode compatibility `(3.56)`, and quantum determinant/trace Casimir derivations `(3.57)`–`(3.58)`.
7. [IntertwinersAndKMatrices.lean](Papers/arxiv_2106_11715/IntertwinersAndKMatrices.lean): Subsection 3.4 intertwining maps (`chevTildeDeltaHalf`, Drinfeld-twist factorization, `eqTildeDeltaHalf`, `borelTildeDeltaHalf`) and Subsection 3.5 constant spin-0 and spin-1/2 $K$-matrices.
8. [SpectralLax.lean](Papers/arxiv_2106_11715/SpectralLax.lean): Section 4 spectral $R$-matrix $R(u)$, spectral Yang–Baxter equation, quantum Lax operator $\mathcal{L}(u)$ on $U'_q(\mathfrak{sl}_2)$, spectral RTT presentation equivalence, and quantum determinant `(4.6)` (disproof and repair).
9. [SpectralAlgebra.lean](Papers/arxiv_2106_11715/SpectralAlgebra.lean): Four-generator spectral Freidel–Maillet algebra $\mathcal{A}$ (`SpectralAlg`), sharp conditional redundancy derivations for `(4.7)` and `(4.10)` (with counterexamples when parameters vanish), and Lemma 4.1 universal $\tilde{\mathcal{K}}_g(u)$ equivalence.
10. [SklyaninDeterminant.lean](Papers/arxiv_2106_11715/SklyaninDeterminant.lean): Sklyanin quantum determinant $\Gamma(u)$ `(4.13)`–`(4.14)`, centrality of $\Gamma_0, \Gamma_1$, and Table 1 specializations $\varphi_c, \varphi_e, r \circ \varphi_e, \varphi'_c$.
11. [SpectralSpecializations.lean](Papers/arxiv_2106_11715/SpectralSpecializations.lean): Subsection 4.1 specialized spectral $K$-operators $\mathcal{K}_c(u), \mathcal{K}_e(u), \mathcal{K}_{\mathcal{B}X}(u)$, Laurent tensor realizations `(4.19)`, and spectral Sklyanin dressing `(4.21)`–`(4.27)` (disproof of literal `(4.27)` and both exact repairs).
12. [SpectralDecomposition.lean](Papers/arxiv_2106_11715/SpectralDecomposition.lean): Subsection 4.1 non-symmetric $R^{ns}(u)$, similarity `(4.29)`, $\mathcal{L}^{ns}(u)$ and $\mathcal{K}^{ns}(u)$ decompositions `(4.30)`–`(4.33)` (disproofs and gauge repairs), 7-equation expansion, and Subsection 4.2 spin-0 and spin-1/2 spectral $K$-matrices `(4.34)`–`(4.38)`.
13. [Counterexamples.lean](Papers/arxiv_2106_11715/Counterexamples.lean): Joint instantiation of all standing parameter hypotheses over $\mathbb{C}(q)$ (`RatFunc ℂ`, `q = RatFunc.X`, `u = 2`, `v = 3`), algebra nontriviality and non-commutativity witnesses, and parameter-free counterexamples for all 10 compiled-source discrepancies.

## Formalization Notes

Ten local formula, direction, and parameter-side-condition discrepancies in the compiled preprint (`arXiv:2106.11715v2`, `main.tex`) were encountered during formalization and are verified and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2106_11715`. In each case, the literal compiled claim is refuted on genuine quantum-group carriers (`Chevalley`, `UqGl2Quot`, `SpectralAlg`, `Matrix`) satisfying all standing assumptions (with parameter-free concrete witnesses over $\mathbb{C}(q)$ in [Counterexamples.lean](Papers/arxiv_2106_11715/Counterexamples.lean)), and a sharp mathematical repair is proved so that all downstream results in Sections 2–4 hold without loss.

### 1. Central quotient $U_q(\mathfrak{gl}_2) / \langle K_1 K_2 - 1 \rangle$ vs. $U_q(\mathfrak{sl}_2)$ (`main.tex:634–638`, eq. `(2.19)`)

- **Compiled statement**: Immediately after `(2.18)`, `main.tex:634` states that in the Chevalley presentation $U_q(\mathfrak{sl}_2)$ is the quotient of $U_q(\mathfrak{gl}_2)$ by $K_1 K_2 = 1$, generated by $\{E, F, K = K_1 K_2^{-1}, K^{-1} = K_1^{-1} K_2\}$.
- **Discrepancy**: In the quotient algebra $U_q(\mathfrak{gl}_2) / \langle K_1 K_2 - 1 \rangle$, one has $K_2 = K_1^{-1}$, so $K_1 K_2^{-1} = K_1^2$. Hence the quotient is the Cartan square-root extension $U'_q(\mathfrak{sl}_2)$ (`UqGl2Quot`), and the Cartan square-root generator $K_1$ does not lie in the subalgebra generated by $\{E, F, K_1 K_2^{-1}, K_1^{-1} K_2\}$ whenever $\mathrm{char}(\mathbb{k}) \ne 2$.
- **Disproof & witness**: `quotMk_k₁_notMem_range_chevalleyToUqGl2Quot` ([Defs.lean](Papers/arxiv_2106_11715/Defs.lean)), concrete `RatFunc ℂ` witness `chevalleyToUqGl2Quot_ratFunc_strict_subalgebra` ([Counterexamples.lean](Papers/arxiv_2106_11715/Counterexamples.lean)).
- **Sharp repair**: `chevalleyToUqGl2Quot_embedding` ([Defs.lean](Papers/arxiv_2106_11715/Defs.lean)) and `chevalleyToUqGl2Quot_injective` show that $U_q(\mathfrak{sl}_2)$ embeds injectively into $U'_q(\mathfrak{sl}_2) = U_q(\mathfrak{gl}_2) / \langle K_1 K_2 - 1 \rangle$ via $K^{\pm 1} \mapsto K_1^{\pm 2}$, and `chevalleyToUqGl2Quot_range` identifies its image with the quotient image of `sl2Subalgebra`.

### 2. Mixed right-hand side in the swapped $R_{21}^{-1}$ Freidel–Maillet equation (`main.tex:1130–1132`, eq. `(3.40)`)

- **Compiled statement**: Equation `(3.40)` prints
  $$R_{21}^{-1}(\mathcal{K}^\pm \otimes \mathbb{I}) R^{(0)} (\mathbb{I} \otimes \mathcal{K}^\pm) = (\mathbb{I} \otimes \mathcal{K}^+) R^{(0)} (\mathcal{K}^- \otimes \mathbb{I}) R_{21}^{-1}.$$
- **Discrepancy**: The right-hand side mistakenly mixes $\mathcal{K}^+$ and $\mathcal{K}^-$ rather than matching the $\pm$ superscripts on the left-hand side; at entry `((0, 0), (0, 0))` of `Chevalley 𝕜 q`, the identity fails for both signs whenever $q \ne 0, 1$ and $q - q^{-1} \ne 0$.
- **Disproof & witness**: `rMatrix21Inv_kChevPlus_ne_literal_rhs`, `rMatrix21Inv_kChevMinus_ne_literal_rhs` ([FreidelMaillet.lean](Papers/arxiv_2106_11715/FreidelMaillet.lean)); concrete `RatFunc ℂ` witnesses `rMatrix21Inv_kChevPlus_ne_literal_rhs_ratFunc`, `rMatrix21Inv_kChevMinus_ne_literal_rhs_ratFunc` ([Counterexamples.lean](Papers/arxiv_2106_11715/Counterexamples.lean)).
- **Sharp repair**: `IsFreidelMailletPair.swap_inv_left`, `isFreidelMailletPair_rMatrix21Inv_kChevPlus`, `isFreidelMailletPair_rMatrix21Inv_kChevMinus`, `isFreidelMailletPair_rMatrix21Inv_kEqPlus`, `isFreidelMailletPair_rMatrix21Inv_kEqMinus` ([FreidelMaillet.lean](Papers/arxiv_2106_11715/FreidelMaillet.lean)) establish the diagonal relation $R_{21}^{-1} \mathcal{K}^\pm_1 R^{(0)} \mathcal{K}^\pm_2 = \mathcal{K}^\pm_2 R^{(0)} \mathcal{K}^\pm_1 R_{21}^{-1}$ alongside the mixed relation `(3.41)`.

### 3. Factor $K$ in the `(2, 1)` entry of the modified Chevalley negative $K$-operator (`main.tex:1225`, Remark 3.9, eq. `(3.51)`)

- **Compiled statement**: Remark 3.9 defines the modified negative Chevalley $K$-operator with `(2, 1)` entry $-q(q - q^{-1}) K E$.
- **Discrepancy**: Under the substitution $R^{(0)} \mapsto (R^{(0)})^{-1}$, the mixed Freidel–Maillet equation between $\mathcal{K}_c^{+,\mathrm{bis}}$ and the literal printed $\mathcal{K}_c^{-,\mathrm{bis}}$ fails at matrix entry `((0, 1), (1, 0))` for every $q \ne 0$ with $q - q^{-1} \ne 0$.
- **Disproof & witness**: `not_isFreidelMailletPair_kChevPlusBis_kChevMinusBisLiteral`, `not_isFreidelMailletPair_kChevPlusBis_kChevMinusBisLiteral_two` ([FreidelMailletBorel.lean](Papers/arxiv_2106_11715/FreidelMailletBorel.lean)); concrete `RatFunc ℂ` witness `not_isFreidelMailletPair_kChevPlusBis_kChevMinusBisLiteral_ratFunc` ([Counterexamples.lean](Papers/arxiv_2106_11715/Counterexamples.lean)).
- **Sharp repair**: Replacing $-q(q - q^{-1}) K E$ by $-q(q - q^{-1}) E$ in `kChevMinusBis` recovers the exact Freidel–Maillet presentation equivalence `isFreidelMaillet_chevalleyBis_iff` and `isFreidelMaillet_kChevBis` ([FreidelMailletBorel.lean](Papers/arxiv_2106_11715/FreidelMailletBorel.lean)), as well as the quantum trace Casimir formula `qTrace_kChevBis_eq_casimir` ([FreidelMailletHopf.lean](Papers/arxiv_2106_11715/FreidelMailletHopf.lean)).

### 4. Spectral exponent in the Lax quantum determinant $\det_q(\mathcal{L}(u))$ (`main.tex:1519`, eq. `(4.6)`)

- **Compiled statement**: Equation `(4.6)` prints $\det_q(\mathcal{L}(u)) = q u^2 + q^{-1} u^2 - (q - q^{-1})^2 \Omega_c$.
- **Discrepancy**: Evaluating $\mathrm{tr}_{12}(P^-_{12} \mathcal{L}_1(u) \mathcal{L}_2(u q))$ from `(4.5)` gives $q^{-1} u^{-2}$ rather than $q^{-1} u^2$ in the second scalar term; the two expressions differ whenever $q \ne 0$ and $u^4 \ne 1$.
- **Disproof & witness**: `qDetLax_ne_literal_ratFunc` ([Counterexamples.lean](Papers/arxiv_2106_11715/Counterexamples.lean)).
- **Sharp repair**: `qDetLax_eq_casimir` and `qDetLax_mem_center` ([SpectralLax.lean](Papers/arxiv_2106_11715/SpectralLax.lean)) prove $\det_q(\mathcal{L}(u)) = q u^2 + q^{-1} u^{-2} - (q - q^{-1})^2 \Omega_c$ and its centrality in $U'_q(\mathfrak{sl}_2)$.

### 5. Unconditional relation-redundancy remark for the spectral algebra $\mathcal{A}$ (`main.tex:1542–1543`, following eq. `(4.10)`)

- **Compiled statement**: The remark immediately after `(4.10)` states unconditionally that `(4.10)` can be derived from `(4.7)`–`(4.9)` and conversely `(4.7)` can be derived from `(4.8)`–`(4.10)`.
- **Discrepancy**: At $(k_+, k_-) = (0, 0)$ (realized by $\varphi_c$ in Table 1), relations `(4.7)`–`(4.9)` do not imply `(4.10)`; symmetrically, at $(\bar{\epsilon}_+, \bar{\epsilon}_-) = (0, 0)$ (realized by $\varphi'_c$ in Table 1), relations `(4.8)`–`(4.10)` do not imply `(4.7)`.
- **Disproof & witness**: Counterexample algebras constructed on `Chevalley (RatFunc ℂ) RatFunc.X` in `spectralAlg_relations_4_7_to_4_9_not_imply_4_10_ratFunc` and `spectralAlg_relations_4_8_to_4_10_not_imply_4_7_ratFunc` ([Counterexamples.lean](Papers/arxiv_2106_11715/Counterexamples.lean)).
- **Sharp repair**: `SpectralAlg` ([SpectralAlgebra.lean](Papers/arxiv_2106_11715/SpectralAlgebra.lean)) retains all six defining relations `(4.7)`–`(4.10)`, while `spectral_adwg_of_wg1_wg3` and `spectral_wg1_of_wg2_adwg` prove the sharp conditional derivations under $k_+ \ne 0 \lor k_- \ne 0$ and $\bar{\epsilon}_+ \ne 0 \lor \bar{\epsilon}_- \ne 0$ respectively (and Lemma 4.1 `isFreidelMailletPair_kGenMat_iff` holds for all scalar parameters).

### 6. Missing overall scalar denominator in the Sklyanin quantum determinant $\Gamma(u)$ (`main.tex:1609`, eq. `(4.14)`)

- **Compiled statement**: Equation `(4.14)` expands `(4.13)` as $\Gamma(u) = u^2 q^4 \Gamma_0 - (q - q^{-1})^2 q^2 \Gamma_1 - k_+ k_- u^4 q^6 + (q - q^{-1})^2 \bar{\epsilon}_+ \bar{\epsilon}_- u^{-2}$.
- **Discrepancy**: Evaluating $\mathrm{tr}_{12}(P^-_{12} (\tilde{\mathcal{K}}_g(u) \otimes \mathbb{I}) R^{(0)} (\mathbb{I} \otimes \tilde{\mathcal{K}}_g(u q)))$ from `(4.11)` produces an extra factor $(q^2 (q - q^{-1})^2)^{-1}$ relative to the printed polynomial right-hand side.
- **Disproof & witness**: `specPhiChev_sklyaninGamma_ne_literal_ratFunc` and `sklyaninGamma_ne_literal_ratFunc` ([Counterexamples.lean](Papers/arxiv_2106_11715/Counterexamples.lean)).
- **Sharp repair**: `sq_mul_sklyaninGamma_eq` and `sklyaninGamma_eq` ([SklyaninDeterminant.lean](Papers/arxiv_2106_11715/SklyaninDeterminant.lean)) prove $q^2 (q - q^{-1})^2 \Gamma(u)$ equals the printed right-hand side, preserving centrality (`sklyaninGamma_mem_center`).

### 7. Gauge and $u$-shift mismatch in the spectral Sklyanin dressing construction (`main.tex:1777–1780`, eq. `(4.27)`)

- **Compiled statement**: Equation `(4.27)` asserts that $\mathcal{L}_0(u) \mathcal{K}_0^{e \to c}(u) \mathcal{L}(u)$ built from `(4.5)`, `(4.25)`, and `(4.26)` coincides with the image of $\mathcal{K}_e(u)$ (`(4.18)`) under the equitable-to-Chevalley isomorphism `(2.23)`.
- **Discrepancy**: Direct multiplication yields `((0, 0))` entry $u K - u^{-1}$ for $\mathcal{L}_0(u) \mathcal{K}_0^{e \to c}(u) \mathcal{L}(u)$, versus $u q K - u^{-1}$ in the image of $\mathcal{K}_e(u)$, as well as off-diagonal $q$-factors on entries `(1, 0)` and `(1, 1)`.
- **Disproof & witness**: `kDressedSpectralQuot_ne_mapMatrix_kEqSpectral` ([SpectralSpecializations.lean](Papers/arxiv_2106_11715/SpectralSpecializations.lean)) and concrete `RatFunc ℂ` witness `kDressedSpectralQuot_ne_mapMatrix_kEqSpectral_ratFunc` ([Counterexamples.lean](Papers/arxiv_2106_11715/Counterexamples.lean)).
- **Sharp repairs**: Two exact repairs are proved in [SpectralSpecializations.lean](Papers/arxiv_2106_11715/SpectralSpecializations.lean) (and instantiated over `RatFunc ℂ` in [Counterexamples.lean](Papers/arxiv_2106_11715/Counterexamples.lean)):
  1. When $s^2 = q$, shifting $u \mapsto u s$, scaling by $s$, and conjugating by $\mathrm{diag}(1, s)$ recovers the image of $\mathcal{K}_e(u)$ on the nose (`mapMatrix_kEqSpectral_eq_shift_conj_kDressedSpectralQuot`).
  2. Over any field $\mathbb{k}$ without adjoining $q^{1/2}$, dressing the asymmetric Lax operator `laxAsymQuot` with `lZeroSpectralQuot` and `kZeroUnit` satisfies `(4.21)`–`(4.24)` and equals the image of $\mathcal{K}_e(u)$ on the nose (`lZeroSpectralQuot_mul_kZeroUnit_mul_laxAsymQuot_eq_mapMatrix_kEqSpectral`).

### 8. Reversed similarity transformation between $R(u/v)$ and $R^{ns}(u/v)$ (`main.tex:1794`, eq. `(4.29)`)

- **Compiled statement**: Equation `(4.29)` prints $R_{12}(u/v) = \mathcal{M}(u)_1 \mathcal{M}(v)_2 R^{ns}_{12}(u/v) \mathcal{M}(v)_2^{-1} \mathcal{M}(u)_1^{-1}$ with $\mathcal{M}(u) = \mathrm{diag}(u^{1/2}, u^{-1/2})$.
- **Discrepancy**: Conjugating $R^{ns}_{12}(u/v)$ in that direction multiplies entry `((0, 1), (1, 0))` by $u / v$ instead of cancelling it, giving $(u/v)^2 (q - q^{-1})$ rather than $q - q^{-1}$ whenever $(u/v)^2 \ne 1$ and $q - q^{-1} \ne 0$.
- **Disproof & witness**: `similMatrix_conj_rMatrixNonSymm_ne_rMatrixSpectral` ([SpectralDecomposition.lean](Papers/arxiv_2106_11715/SpectralDecomposition.lean)); concrete `RatFunc ℂ` witness `similMatrix_conj_rMatrixNonSymm_ne_rMatrixSpectral_ratFunc` ([Counterexamples.lean](Papers/arxiv_2106_11715/Counterexamples.lean)).
- **Sharp repair**: `rMatrixNonSymm_eq_simil` (`PaperLib/Algebra/QuantumGroup/UqGl2/Tensor.lean`) and `rMatrixSpectral_eq_inv_simil_rMatrixNonSymm` ([SpectralDecomposition.lean](Papers/arxiv_2106_11715/SpectralDecomposition.lean)) establish the exact direction $R^{ns}_{12}(u/v) = \mathcal{M}(u)_1 \mathcal{M}(v)_2 R_{12}(u/v) \mathcal{M}(v)_2^{-1} \mathcal{M}(u)_1^{-1}$, equivalently $R_{12}(u/v) = \mathcal{M}(u)_1^{-1} \mathcal{M}(v)_2^{-1} R^{ns}_{12}(u/v) \mathcal{M}(v)_2 \mathcal{M}(u)_1$, together with the square-root-free transport equivalences `isRTTPair_rMatrixNonSymm_iff_specNSGrad` and `isFreidelMailletPair_rMatrixNonSymm_iff_specNSGrad`.

### 9. Compiled expansion of the non-symmetric Lax operator $\mathcal{L}^{ns}(u)$ (`main.tex:1801`)

- **Compiled statement**: Inline text at `main.tex:1801` states that $\mathcal{L}^{ns}(u) = \mathcal{M}(u) \mathcal{L}(u) \mathcal{M}(u)^{-1}$ satisfies $\mathcal{L}^{ns}(u) = u q^{1/2} \mathcal{L}^+ - u^{-1/2} q^{-1/2} \mathcal{L}^-$.
- **Discrepancy**: In `UqGl2Quot 𝕜 q`, the diagonal entries of $\mathcal{M}(u) \mathcal{L}(u) \mathcal{M}(u)^{-1}$ are $u K^{\pm 1/2} - u^{-1} K^{\mp 1/2}$ (exponent $u^{-1}$, not $u^{-1/2}$, and without $q^{\pm 1/2}$ scalars), and its off-diagonal entries differ from $u \mathcal{L}^+ - u^{-1} \mathcal{L}^-$ by conjugation by $\mathrm{diag}(1, q)$.
- **Disproof & witness**: `laxNSQuot_ne_literal_formula` and `laxNSQuot_ne_lPlusQuot_sub_lMinusQuot` ([SpectralDecomposition.lean](Papers/arxiv_2106_11715/SpectralDecomposition.lean)); concrete `RatFunc ℂ` witness `laxNSQuot_ne_literal_formula_ratFunc` ([Counterexamples.lean](Papers/arxiv_2106_11715/Counterexamples.lean)).
- **Sharp repair**: `gaugeDiagQ_conj_laxNSQuot` ([SpectralDecomposition.lean](Papers/arxiv_2106_11715/SpectralDecomposition.lean)) proves $\mathrm{diag}(1, q) \mathcal{L}^{ns}(u) \mathrm{diag}(1, q^{-1}) = u \mathcal{L}^+|_{U'_q(\mathfrak{sl}_2)} - u^{-1} \mathcal{L}^-|_{U'_q(\mathfrak{sl}_2)}$, and `isRTTPair_laxNSQuot` shows both satisfy the non-symmetric spectral RTT equation and encode the FRT relations `(3.3)`–`(3.5)`.

### 10. Off-diagonal $\mathrm{diag}(1, q)$ gauge in the Chevalley non-symmetric decomposition $\mathcal{K}_c^{ns}(u)$ (`main.tex:1805–1815`, eqs. `(4.30)`–`(4.31)`)

- **Compiled statement**: Equations `(4.30)`–`(4.31)` state that $\mathcal{K}^{ns}(u) = \mathcal{M}(u) \mathcal{K}(u) \mathcal{M}(u)^{-1}$ satisfies $\mathcal{K}^{ns}(u) = u q \mathcal{K}^+ - u^{-1} \mathcal{K}^-$ for both $\mathcal{K} = \mathcal{K}_e$ and $\mathcal{K} = \mathcal{K}_c$.
- **Discrepancy**: While the equitable decomposition $\mathcal{K}_e^{ns}(u) = u q \mathcal{K}_e^+ - u^{-1} \mathcal{K}_e^-$ holds verbatim (`kEqNS_eq_decomp`), for the Chevalley specialization $\mathcal{K}_c^{ns}(u)$ entry `(0, 1)` is $u(q - q^{-1}) F K = u q (q - q^{-1}) K F$ rather than $u q (q - q^{-1}) F K$ (off by a factor of $q$ when $q \ne 0, 1$, $q - q^{-1} \ne 0$, $u \ne 0$).
- **Disproof & witness**: `kChevNS_ne_decomp` ([SpectralDecomposition.lean](Papers/arxiv_2106_11715/SpectralDecomposition.lean)); concrete `RatFunc ℂ` witness `kChevNS_ne_decomp_ratFunc` ([Counterexamples.lean](Papers/arxiv_2106_11715/Counterexamples.lean)).
- **Sharp repair**: `gaugeDiagQ_conj_kChevNS` ([SpectralDecomposition.lean](Papers/arxiv_2106_11715/SpectralDecomposition.lean)) proves $\mathrm{diag}(1, q) \mathcal{K}_c^{ns}(u) \mathrm{diag}(1, q^{-1}) = u q \mathcal{K}_c^+ - u^{-1} \mathcal{K}_c^-$, and `isFreidelMailletPair_kChevNS` together with `isFreidelMailletNonSymm_chevalley_iff` establish `(4.32)` and the Chevalley presentation equivalence cleanly.
