# Formalization of `arXiv:2112.15438` — *HS-integral and Eisenstein integral mixed Cayley graphs over abelian groups*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Standing `(0 : Γ) ∉ S` convention**: Theorem 2.8 (`isHSIntegral_symm_addCayley_iff_mem_subgroupBooleanAlgebra`), Lemma 4.5 (`isHSIntegral_addCayley_iff_sdiff_and_skewPart`), Theorem 4.6 (`isHSIntegral_addCayley_iff_mem_algebras`), Lemma 5.7 (`isEisensteinIntegral_addCayley_iff_two_mul_same_parity`), Lemma 5.8 (`isEisensteinIntegral_addCayley_iff_symmCharSum_and_skew_int`), and Theorem 5.9 (`isEisensteinIntegral_addCayley_iff_isHSIntegral`) all hold unconditionally on `Digraph.addCayley Γ S` without requiring `(0 : Γ) ∉ S`.
- **Divisibility hypothesis in Lemma 5.4**: `tClassSum_eq_three_mul_sum_coprimeModThree` holds without requiring `¬ 3 ∣ m`, because `9 ∣ addOrderOf x` already holds whenever `2 ≤ t` and `addOrderOf x = 3 ^ t * m`.
- **Case 2 of Lemma 3.3**: `sum_modThreeMultiplesFinset_one_hs_mem_range_intCast` explicitly handles the `ψ(x) = 1` case (e.g., `α = 0`) alongside `ω₃` and `ω₃^2` in Case 2 of the proof.

## Source & Attribution

- **Title**: *HS-integral and Eisenstein integral mixed Cayley graphs over abelian groups*
- **Author(s)**: Monu Kadyan, Bikash Bhattacharjya
- **Copyright**: Copyright © 2022 Monu Kadyan, Bikash Bhattacharjya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.15438 (`arXiv:2112.15438v1`); DOI: https://doi.org/10.1016/j.laa.2022.03.008; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Root umbrella**: `Papers/arxiv-2112.15438.lean` (`namespace Papers.arxiv_2112_15438`)
- **Shared `PaperLib` modules**:
  - `PaperLib.Combinatorics.SpectralGraph.HermitianSpectrum`
  - `PaperLib.Combinatorics.SpectralGraph.IntegralCayley`
  - `PaperLib.NumberTheory.Cyclotomic.EisensteinSplitting`

## Overview

This directory formalizes every definition, lemma, theorem, corollary, proof argument, and explicit spectral example of Kadyan and Bhattacharjya (`arXiv:2112.15438`) inside `namespace Papers.arxiv_2112_15438`:

1. **Irreducible Representations, Mixed Cayley Spectra, and Boolean Atoms (`CayleySpectra.lean`)**:
   - Classifies irreducible complex representations of finite abelian groups, cyclic groups $\mathbb{Z}_n$, products, pi-types, and direct sums via additive characters (`existsUnique_equiv_toCharRepresentation`, `zmodAddEquiv_apply_eq_exp`, `prodEquiv`, `piEquiv`, `directSumEquiv`) and constructs the symmetric pairing `symmIsoAddChar` (`symmIsoAddChar_apply_comm`, `symmIsoAddChar_pow_addOrderOf_right`).
   - Connects Cayley color matrices, mixed HS-spectra, simple Cayley spectra, oriented Cayley HS-spectra, Alperin–Peterson cyclic-class atoms of the subgroup Boolean algebra $\mathbb{B}(\Gamma)$, and the Bridges–Mena / Alperin–Peterson simple integrality theorem (`isHSIntegral_symm_addCayley_iff_mem_subgroupBooleanAlgebra`).
2. **Mod-3 Multiples, Oriented Cyclic Classes, and Cyclotomic Splitting (`OrientedClasses.lean`)**:
   - Develops $\Gamma(3)$ (`gammaThree`), mod-3 multiples $M_r(x)$ (`modThreeMultiples`), oriented cyclic classes $\langle\!\langle x \rangle\!\rangle$ (`orientedCyclicClass`), divisor decompositions $M_1(x) \cup M_2(x) = \bigcup_{h \in D_{g,3}} [h \cdot x]$ (`modThreeMultiples_one_eq_biUnion`, `modThreeMultiples_one_union_two`), and cyclotomic irreducibility and half-cyclotomic splitting over $\mathbb{Q}(\omega_3)$ (`irreducible_cyclotomic_adjoin_omegaThree_iff`, `cyclotomic_split_adjoin_omegaThree`).
3. **Sufficiency Criterion for Oriented HS-Integrality (`Sufficiency.lean`)**:
   - Proves skew-symmetry of $M_1(x), M_2(x)$, the vanishing Lemma 3.1, the $\Gamma(3) = \emptyset$ characterization (Theorem 3.2, `isHSIntegral_oriented_addCayley_iff_eq_empty_of_gammaThree_eq_empty`), integrality of $M_1(x)$ and $\langle\!\langle x \rangle\!\rangle$ character sums (Lemmas 3.3 and 3.4, `zClassSum_mem_range_intCast`), and sufficiency (Theorem 3.5) for the oriented Eisenstein algebra $\mathbb{E}(\Gamma)$ (`isHSIntegral_addCayley_of_mem_orientedEisensteinAlgebra`).
4. **Characterization of HS-Integral Oriented and Mixed Cayley Graphs (`HSCharacterization.lean`)**:
   - Constructs the Fourier character matrix `fourierMatrix` ($E E^* = n I_n$) and class vectors `orientedClassVec`, proves Lemma 4.1 (`eq_of_fourierMatrix_mulVec_mem_range_ratCast`), characterizes oriented HS-integrality (Theorem 4.2, `isHSIntegral_addCayley_iff_mem_orientedEisensteinAlgebra_of_disjoint`), and proves the $i t \sqrt{3}$ criteria (Lemmas 4.3 and 4.4), symmetric/oriented separation (Lemma 4.5), and the full mixed Cayley HS-integrality characterization (Theorem 4.6, `isHSIntegral_addCayley_iff_mem_algebras`), alongside the $\mathbb{Z}_{12}$ separation witness and both $\mathbb{Z}_3 \times \mathbb{Z}_3$ explicit spectral examples (Examples 4.1 and 4.2).
5. **Divisibility by 3 and Parity of Class Character Sums (`ClassDivisibility.lean`)**:
   - Introduces $C_x(\psi)$ (`cClassSum`) and $T_y(\psi)$ (`tClassSum`), establishes $2 Z_x(\psi) = C_x(\psi) + T_x(\psi)$ and Lemma 5.1, proves the coset translation identity $m \cdot x + [3 \cdot x] = \langle\!\langle \pm x \rangle\!\rangle$ (Lemma 5.2), the Ramanujan-sum formula (Lemma 5.3), the $9 \mid \mathrm{ord}(x)$ reduction (Lemma 5.4), divisibility $3 \mid T_x(\psi)$ (Lemma 5.5), and parity agreement between $C_x(\psi)$ and $T_x(\psi)/3$ (Lemma 5.6).
6. **Characterization of Eisenstein Integral Mixed Cayley Graphs (`EisensteinCharacterization.lean`)**:
   - Decomposes $(0, 1)$-adjacency eigenvalues as $f_\psi(S) + g_\psi(S) + \omega_3(g_\psi(S) - g_{-\psi}(S))$, proves both intermediate criteria (Lemmas 5.7 and 5.8), proves the main equivalence (Theorem 5.9) in additive (`isEisensteinIntegral_addCayley_iff_isHSIntegral`, `isEisensteinIntegral_addCayley_iff_mem_algebras`) and multiplicative (`isEisensteinIntegral_cayley_iff_isHSIntegral`) forms, and verifies all 9 Eisenstein-integer eigenvalues of the Section 5 $\mathbb{Z}_3 \times \mathbb{Z}_3$ example (`mixedCayley_zmod_three_sq_eisenstein_ex`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2112_15438`) |
|:--- |:--- |:--- |
| Sec. 1–2, Defs. & Lemmas 2.1, 2.2, Eq. (1), Lemma 2.3 (L72–143) | `CayleySpectra.lean` | `instIsIrreducibleToCharRepresentation`, `existsUnique_equiv_toCharRepresentation_zmod`, `existsUnique_equiv_toCharRepresentation_prod`, `symmIsoAddChar`, `symmIsoAddChar_directSum`, `symmIsoAddChar_apply_comm`, `symmIsoAddChar_pow_addOrderOf_right` |
| Sec. 2, Thm. 2.4, Lem. 2.5, Cors. 1 & 2, Lemmas 2.6 & 2.7, Thm. 2.8 (L145–195) | `CayleySpectra.lean` | `skewPart`, `roots_charpoly_cayleyColorMatrix_symmIso`, `spectrum_cayleyColorMatrix_symmIso`, `hsMixedCharEig_eq_skewPart`, `hsSpectrum_addCayley_symmIso`, `spectrum_addCayley_symmIso`, `oriented_addCayley_hsSpectrum_symmIso`, `isAtom_subgroupBooleanAlgebra_iff_cyclicClass`, `isHSIntegral_symm_addCayley_iff_mem_subgroupBooleanAlgebra` |
| Sec. 2, $\Gamma(3)$, $M_r(x)$, Lemma 2.9(i),(iii),(iv), Lemma 2.10, Lemma 2.11, Thm. 2.12 (L197–284) | `OrientedClasses.lean` | `gammaThree`, `modThreeMultiples`, `iUnion_modThreeMultiples`, `neg_modThreeMultiples_one`, `image_add_modThreeMultiples_one`, `orientedCyclicClass`, `cyclicClass_eq_orientedCyclicClass_union_neg`, `modThreeMultiples_one_union_two`, `modThreeMultiples_one_eq_biUnion`, `irreducible_cyclotomic_adjoin_omegaThree_iff`, `cyclotomic_split_adjoin_omegaThree` |
| Sec. 2 Lemma 2.9(ii) & Sec. 3, Lemma 3.1, Thm. 3.2, Lemmas 3.3–3.4, Thm. 3.5 (L204, L290–387) | `Sufficiency.lean` | `disjoint_modThreeMultiples_one_neg`, `disjoint_modThreeMultiples_two_neg`, `skewSymmetric_eq_empty_of_forall_sum_sqrt_three_eq_zero`, `isHSIntegral_oriented_addCayley_iff_eq_empty_of_gammaThree_eq_empty`, `sum_modThreeMultiplesFinset_one_hs_mem_range_intCast`, `zClassSum_mem_range_intCast`, `orientedEisensteinAlgebra`, `isHSIntegral_addCayley_of_mem_orientedEisensteinAlgebra` |
| Sec. 2 L224 witness & Sec. 4, Lemma 4.1, Thm. 4.2, Ex. 4.1, Lemmas 4.3–4.5, Thm. 4.6, Ex. 4.2 (L224, L393–712) | `HSCharacterization.lean` | `sameCyclicSubgroup_five_seven_and_not_orientedCyclicRel_zmod12`, `fourierMatrix`, `orientedClassVec`, `eq_of_fourierMatrix_mulVec_mem_range_ratCast`, `isHSIntegral_addCayley_iff_mem_orientedEisensteinAlgebra_of_disjoint`, `orientedCayley_zmod_three_sq_ex1`, `mem_orientedEisensteinAlgebra_of_forall_sum_mul_sqrt_three_int`, `forall_sum_union_neg_mem_range_intCast_of_sum_mul_sqrt_three_int`, `isHSIntegral_addCayley_iff_sdiff_and_skewPart`, `isHSIntegral_addCayley_iff_simple_and_skewPart`, `isHSIntegral_addCayley_iff_mem_algebras`, `mixedCayley_zmod_three_sq_ex2` |
| Sec. 5A, Lemmas 5.1–5.6 (L715–837) | `ClassDivisibility.lean` | `cClassSum`, `tClassSum`, `two_mul_zClassSum_eq_cClassSum_add_tClassSum`, `tClassSum_mem_range_intCast`, `image_add_cyclicClass_three_nsmul`, `tClassSum_eq_ite_three_mul_cClassSum`, `tClassSum_eq_zero_or_pm_three_mul_cClassSum`, `tClassSum_eq_three_mul_sum_coprimeModThree`, `tClassSum_div_three_mem_range_intCast`, `cClassSum_and_tClassSum_div_three_same_parity` |
| Sec. 5B, Lemmas 5.7–5.8, Thm. 5.9, Example 5.1 (L839–892) | `EisensteinCharacterization.lean` | `symmCharSum`, `skewEisensteinCharSum`, `adjMixedCharEig_eq_symmCharSum_add_skewEisensteinCharSum_add_omegaThree`, `isEisensteinIntegral_addCayley_iff_two_mul_same_parity`, `isEisensteinIntegral_addCayley_iff_symmCharSum_and_skew_int`, `isEisensteinIntegral_addCayley_iff_isHSIntegral`, `isEisensteinIntegral_addCayley_iff_mem_algebras`, `isEisensteinIntegral_cayley_iff_isHSIntegral`, `mixedCayley_zmod_three_sq_eisenstein_ex` |
