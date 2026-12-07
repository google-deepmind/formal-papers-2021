# Attaining Sudan's Decoding Radius with No Genus Penalty for Algebraic Geometry Codes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Isabella Panaccione, *"Attaining Sudan's decoding radius with no genus
penalty for algebraic geometry codes"* (`arXiv:2103.11188v2`, https://arxiv.org/abs/2103.11188).

## Overview

This package formalizes the theory of Ehrhard unique decoding and power decoding for algebraic
geometry codes $C = C_L(\mathcal{P}, G)$ over function fields $F/k$ of genus $g$, showing how
increasing the power parameter $\ell \ge 2$ eliminates the genus penalty in the decoding radius under
an empirical dimension-drop condition on the locator spaces $S_1(F) \cap \dots \cap S_\ell(F)$:

- **Section 1 (`Defs.lean`):** Functional Goppa codes $C_L(\mathcal{P}, G)$ and $C_\Omega(\mathcal{P}, G)$,
  Riemann–Roch and Clifford bounds, Schur star products, and the error divisor $D_e$.
- **Section 2 (`Basic.lean`, `ResidueDuality.lean`, `Ehrhard.lean`):** Ambient evaluation divisor $G'$,
  interpolation subspace $V \simeq k^n$, direct-sum splittings
  $L(F + mG') = L(F + mG) \oplus L(F + mG' - D) \oplus Z_m$, Weil residue duality identifying
  $\operatorname{ev}_{\mathcal{P}}(S_m(F))$ with the star-product error-locating kernel $K_y^{(m)}$
  (Theorem 3.5, Remark 3.1), and Ehrhard's unique decoding algorithm up to
  $(d^* - 1)/2$ (Theorem 2.6, `ehrhard_unique_decoding`) together with `[E92, Proposition 1]`
  (Remark 2.7).
- **Section 3 (`PowerDecodingTwo.lean`):** Power decoding for $\ell = 2$, establishing the divisor
  descent inequality (Lemma 3.7), bad-point cardinality bound (Lemma 3.8), gap reduction
  $\Delta(F - P) \le \Delta(F) - 1$ (Proposition 3.9), the 3-drop descent criterion
  (Remark 3.10), and the $\ell = 2$ decoding radius (Theorem 3.11,
  `powerDecodingTwo_theorem`).
- **Section 4 (`PowerDecodingGeneral.lean`):** General $\ell \ge 2$ locator chains
  `locatorChainSpace`, $(\ell + 1)$-drop gap bounds, empirical termination, and the general decoding
  radius (Theorem 4.6, `powerDecodingGeneral_theorem`).
- **Section 5 (`PowerDecodingGeneral.lean`):** Parameter conditions `(i)`–`(v)` and `(i')`–`(iv')`,
  the sum-space empirical condition `(*)` (`powerDecoding_star_regime_termination`), and notes on
  Sections 5.2–5.3 empirical experiments.
- **Appendix A (`SudanAppendix.lean`):** Original and modified Sudan polynomial linear systems,
  $(Y - f_c)$ factorization lift (`sudanModified_to_original`), and decoding-radius comparison
  (`sudan_radius_comparison`).
- **Counterexamples & Non-Vacuity (`ErrataDivisor.lean`, `Errata.lean`, `DecodingWitness.lean`):**
  Concrete counterexamples on `RatFunc (ZMod 7)` and $\mathbb{Z}$ attesting the five local repairs
  detailed below, and an unconditional non-degenerate joint decoding witness
  (`nonvacuity_decoding_witness`) on a nontrivial $[7, 2, 6]$ Reed–Solomon code over
  `RatFunc (ZMod 7)`.

## Formalization Notes

All mathematical claims of `ms.tex` (`arXiv:2103.11188v2`) are
formalized in full generality on `TauCeti` and `PaperLib` carriers. Five local source slips
identified during verification are attested by concrete counterexamples and repaired with full
downstream proofs:

1. **Complement dimension in Lemma 4.1 (`ms.tex:829–832`, `arXiv:2103.11188v2`):**
   The printed statement writes $\dim Z_i = \deg(D - F - G) + g - 1$, omitting the factor $i$ on
   $G$. When $i \ge 2$ and $\deg G \ne 0$, the printed formula fails; `erratum1_dimZ_counterexample`
   (`ErrataDivisor.lean`) gives an explicit counterexample on a 6-point code over `RatFunc (ZMod 7)`.
   The corrected dimension $\deg(D - F - iG) + g - 1$ is proved in
   `IsAmbientSplitting.finrank_eq_of_nonspecial` (`Basic.lean`) and used throughout
   `ResidueDuality.lean`, `PowerDecodingTwo.lean`, and `PowerDecodingGeneral.lean`.
2. **General step locator space in Eq. (25) (`ms.tex:844–846`, `arXiv:2103.11188v2`):**
   Equation (25) prints $\delta_{y^2}(f)$ instead of $\delta_{y^i}(f)$ inside the
   definition of $S_i(F)$. When $G$ is non-effective, this breaks Proposition 4.4
   ($L(F - D_e) \subseteq S_i(F)$) for $i \ne 2$ (`erratum2_noneffective_counterexample`,
   `ErrataDivisor.lean`); even when $G \ge 0$ is effective (where $L(F - D_e) \subseteq
   S_i^{\mathrm{printed}}(F)$ still holds for $i \ge 2$, while failing at $i = 1$ when $\deg G > 0$),
   it falsifies $S_i^{\mathrm{printed}}(F) = S_i(F)$
   and $\operatorname{ev}_{\mathcal{P}}(S_i^{\mathrm{printed}}(F)) = K_y^{(i)}$
   (`erratum2_effective_counterexample`, `Errata.lean`). Defining `locatorStepSpace` with
   $\delta_{y^i}$ (`Basic.lean`) restores `riemannRochSpace_sub_errorDivisor_le_locatorStepSpace`
   (`Ehrhard.lean`) and `riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace`
   (`PowerDecodingTwo.lean`).
3. **Power error-locating kernel in Eq. (26) (`ms.tex:849–851`, `arXiv:2103.11188v2`):**
   Equation (26) prints $\langle a * y, b \rangle = 0$ instead of
   $\langle a * y^i, b \rangle = 0$ for $b \in (B^\perp * C^{i-1})^\perp$, which breaks
   $\operatorname{ev}_{\mathcal{P}}(S_i(F)) = K_y^{(i)}$ when $i \ne 1$.
   `erratum3_powerKernel_counterexample` (`Errata.lean`) gives a counterexample over `RatFunc (ZMod 7)`,
   and `Submodule.powerErrorLocatingKernel` (`StarProduct.lean`) together with
   `locatorStepSpace_map_eq_powerErrorLocatingKernel` (`ResidueDuality.lean`) and
   `locatorStepSpace_map_eq_powerErrorLocatingKernel_of_standing` (`PowerDecodingGeneral.lean`)
   formalizes the repaired characterization for all $i \ge 1$.
4. **Sign typos in Remark 3.10 (`ms.tex:681, 691`, `arXiv:2103.11188v2`):**
   Lines 681 and 691 print $L(F - 2G)$ for $L(F + 2G)$ and $L(F - P - 2G' - D + D_e)$ for
   $L(F - P + 2G' - D + D_e)$. `remark3_10_sign_typos_counterexample` (`Errata.lean`) exhibits
   explicit functions over `RatFunc (ZMod 7)` failing the printed inclusions, and
   `mem_locatorStepSpace_two_sub_ofPoint_iff` / `inter_locatorStepSpace_two_sub_ofPoint_eq_iff`
   (`PowerDecodingTwo.lean`) formalize the corrected inclusions and equivalence.
5. **Parameter implication `(ii') → (iii')` in Section 5.1 (`ms.tex:936`, `arXiv:2103.11188v2`):**
   Line 936 states that `(ii')` implies both `(iii')` and `(iv')` whenever $g > \ell/2$ ($2g > \ell$)
   and $\deg G \ge 0$. While `(ii') → (iv')` holds under $2g > \ell$ (`powerDecoding_param_ii_implies_iv`),
   `(ii') → (iii')` can fail when $\deg G$ is small relative to $g$, as witnessed by
   `erratum4_param_implication_counterexample` (`Errata.lean`, $\ell = 2, g = 2, \deg G = 1, n = 16,
   t = 9$). Adding the sharp sufficient hypothesis $2(\ell - 1)(\ell + 1)\deg G \ge 2g(\ell + 1) + 2$
   establishes `(ii') → (iii')` in `powerDecoding_param_ii_implies_iii_repair`
   (`PowerDecodingGeneral.lean`).
6. **Sections 5.2–5.3 empirical tables (Tables 1–2):**
   Section 5.2 (Table 1) and Section 5.3 (Table 2) report single-run test and failure instances
   (including two non-random two-solution failure cases) on three curves over $\mathbb{F}_{7^3}$,
   $\mathbb{F}_{7^2}$, and $\mathbb{F}_{11^3}$; all algebraic parameter conditions and the sum-space
   empirical-drop termination theorem (`powerDecoding_star_regime_termination`) are formalized, while
   experimental test runs are outside deductive scope.

## Modules

- `Papers/arxiv_2103_11188/Defs.lean`: Section 1 preliminaries, Riemann–Roch/Clifford bounds,
  Goppa duality, star products, and error divisors.
- `Papers/arxiv_2103_11188/Basic.lean`: Ambient evaluation divisor `G'`, interpolation subspace `V`,
  direct-sum splittings, locator step spaces `S_m(F)`, and gap `Δ(F)`.
- `Papers/arxiv_2103_11188/ResidueDuality.lean`: Nonspecialty bounds, Weil residue duality,
  Remark 3.1, and Theorem 3.5.
- `Papers/arxiv_2103_11188/Ehrhard.lean`: Section 2 Ehrhard unique decoding (Theorem 2.6)
  and `[E92, Proposition 1]` (Remark 2.7).
- `Papers/arxiv_2103_11188/PowerDecodingTwo.lean`: Section 3.2 `ℓ = 2` power decoding
  (Theorem 3.11).
- `Papers/arxiv_2103_11188/PowerDecodingGeneral.lean`: Section 4 general `ℓ ≥ 2` power decoding and
  Section 5.1 parameter analysis and `(*)` sum-space regime.
- `Papers/arxiv_2103_11188/SudanAppendix.lean`: Appendix A original and modified Sudan decoding.
- `Papers/arxiv_2103_11188/ErrataDivisor.lean`: Counterexamples for Lemma 4.1 and
  non-effective Proposition 4.4.
- `Papers/arxiv_2103_11188/Errata.lean`: Counterexamples for effective Eq. (25) (`S_3 ≠ K_y^{(3)}`),
  Eq. (26), Remark 3.10, and Section 5.1 `(ii') → (iii')`.
- `Papers/arxiv_2103_11188/DecodingWitness.lean`: Unconditional non-degenerate joint decoding
  witness (`nonvacuity_decoding_witness`).
- `PaperLib/InformationTheory/Coding/StarProduct.lean`: Reusable Schur star-product and
  power error-locating kernel library.
- `PaperLib/FieldTheory/FunctionField/MumfordGeneration.lean`: Reusable Mumford normal
  generation and Goppa star-product equality library.

## Source & Attribution

- **Title:** Attaining Sudan's decoding radius with no genus penalty for algebraic geometry codes
- **Author:** Isabella Panaccione
- **Copyright:** Copyright (c) 2021 Isabella Panaccione
- **Source:** https://arxiv.org/abs/2103.11188 (`arXiv:2103.11188v2`)
- **License:** CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer:** Provided without warranties, as set forth in Section 5 of the CC BY 4.0
  Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation:** Adapted (AI-generated Lean 4 formalization) from the original paper; mathematical
  statements and proofs were translated and formalized in Lean 4 under the Apache-2.0 license.
- **Non-Endorsement:** No endorsement by the original author is implied.
