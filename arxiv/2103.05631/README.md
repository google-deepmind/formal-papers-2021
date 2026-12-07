# Improved Upper Bounds for the Rigidity of Kronecker Products (`arXiv:2103.05631`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bohdan Kivva, *"Improved upper bounds for the rigidity of Kronecker
products"* (`arXiv:2103.05631v2`, MFCS 2021), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) across all sections of the paper — including a full
unconditional proof of the Dvir–Liu (2020) and Babai–Kivva (2021) complex row–column rigidity upper
bound for Paley Type I and Type II Hadamard matrices (Theorem 6.2) and its application to the
Kronecker closure of Paley–Hadamard and bounded-order Hadamard matrices (Theorem 1.7 / Theorem 6.3).

## Source & Attribution

- **Title**: *Improved upper bounds for the rigidity of Kronecker products*
- **Author(s)**: Bohdan Kivva
- **Copyright**: Copyright © 2021 Bohdan Kivva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.05631 (`arXiv:2103.05631v2`); DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.68; Leibniz International Proceedings in Informatics (LIPIcs) 202 (2021) 68:1--68:18
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every result in Sections 1–6 and Appendix A is proved unconditionally under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) alone, including Valiant and row–column rigidity,
  algebraic-closure invariance, monomial and permutation invariance (Sections 1.1, 1.3, 1.5;
  Lemmas 1.12 and 6.4), Bernstein and binomial tail bounds (Section 2: Theorem 2.1, Corollary 2.2,
  Lemma 2.3), V-matrix factorization and decomposition (Section 3.1 and Appendix A:
  Observation 3.2/A.1, Corollary 3.3), reduction to Kronecker products of V-matrices (Section 3:
  Lemmas 3.4, 3.5, 3.6), uniform-size rigidity bounds with absolute constants (Section 4:
  Theorems 4.1 and 4.2, sharpening Alman's Theorem 1.2), weighted unequal-size rigidity bounds
  (Section 5: Theorem 5.1), constant-ratio unequal-size bounds (Corollary 5.2, Theorem 1.4),
  square-root threshold bounds (Corollary 5.3), and general unequal-size bounds without size-gap
  assumptions (Theorem 5.4 and Theorem 1.3).
- In Section 6 and Section 1.4, finite-field Paley Type I ($|F| \equiv 3 \pmod{4}$, order
  $|F| + 1$) and Paley Type II ($|F| \equiv 1 \pmod{4}$, order $2(|F| + 1)$) Hadamard constructions,
  between-squares and double-exponential dyadic bucketing bounds (Lemmas 6.5 and 6.6), the general
  bounded-or-non-rigid Kronecker product dichotomy (Theorem 6.1 / Theorem 1.10), Kronecker closure
  non-rigidity (Corollary 1.11), the Dvir–Liu (2020) and Babai–Kivva (2021) complex row–column
  rigidity upper bound for Paley Type I and Type II Hadamard matrices (Theorem 6.2, proved via
  two-dimensional Selberg sieving of shifted primes, Good–Thomas CRT, Rader's prime-order circulant
  reduction, Cooley–Tukey, Bluestein's embedding, and multiplicative cyclic-group reduction),
  absolute non-rigidity of the Kronecker closure of Paley–Hadamard and bounded-order Hadamard
  matrices (Theorem 1.7 / Theorem 6.3), and conditional strict rational non-rigidity (Remark 1.8)
  are all proved under standard Lean axioms alone.
- Open conjectures (Conjecture 1.6, Babai's conjecture, and the strict rational Paley–Hadamard
  bound of Remark 1.8) are formulated strictly as `Prop` definitions, never as axioms.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2103_05631.PaleyHadamardStrictRowColumnBoundConjecture` — open strict rational row–column rigidity bound for Paley–Hadamard matrices, passed as an explicit hypothesis in `Papers.arxiv_2103_05631.isNotValiantRigidFamily_kroneckerClosure_paleyHadamard_of_strict` (Remark 1.8).
  - `Papers.arxiv_2103_05631.BabaiHadamardNotStrictlyValiantRigidConjecture` — Babai's open conjecture that Hadamard matrices over $\mathbb{Q}$ are not strictly Valiant-rigid (Conjecture 1.6), stated as a `Prop` definition.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1.1, 1.3, 1.5; Def. 1.1, 1.5; Lem. 1.12, 6.4 | `Papers/arxiv_2103_05631/Rigidity.lean` | `rigidity`, `rowColumnRigidity`, `rigidity_map_eq_of_isAlgClosed`, `IsValiantRigidSeq`, `IsNotValiantRigidFamily`, `IsNotAbsolutelyValiantRigidFamily`, `rowColumnRigidity_mul_le`, `rowColumnRigidity_kronecker_le`, `IsPermMatrix`, `IsMonomialMatrix`, `rowColumnRigidity_mul_monomial_left` |
| Sec. 2; Thm. 2.1; Cor. 2.2; Lem. 2.3 | `Papers/arxiv_2103_05631/TailBounds.lean` | `bernstein_measureReal_sum_ge_le`, `bernstein_measureReal_sum_ge_le_variance`, `bernoulli_inv_measureReal_sum_ge_le`, `bernoulli_inv_measureReal_sum_le_le`, `sum_choose_le_exp_div_pow`, `tupleScore`, `tupleMeanScore`, `highScoreSet`, `lowScoreSet`, `card_highScoreSet_le`, `card_lowScoreSet_le` |
| Sec. 1.4 & Sec. 6 (Paley Type I/II Hadamard matrices & Kronecker closure) | `Papers/arxiv_2103_05631/PaleyHadamard.lean` | `paleyHadamardTypeI`, `paleyHadamardTypeI_eq_reindex`, `isHadamard_paleyHadamardTypeI`, `paleyHadamardAllFamily`, `isHadamard_of_mem_paleyHadamardAllFamily`, `iteratedKronecker`, `isHadamard_iteratedKronecker` |
| Sec. 3.1 & App. A; Obs. 3.2/A.1; Cor. 3.3 | `Papers/arxiv_2103_05631/VMatrixDecomp.lean` | `vMatrix`, `piKronecker`, `vMatrixKronecker`, `vMatrixKroneckerUniform`, `rank_piKronecker`, `isMonomialMatrix_piKronecker`, `exists_vMatrix_factor`, `exists_vMatrix_decomp`, `exists_piKronecker_strip_ones` |
| Sec. 3; Lem. 3.4, 3.5, 3.6 | `Papers/arxiv_2103_05631/VMatrixKroneckerRigidity.lean` | `rowColumnRigidity_uniformKronecker_le_vMatrix`, `rowColumnRigidity_piKronecker_le_vMatrix`, `rowCandidates`, `colCandidates`, `maxRowCandidates`, `maxColCandidates`, `rowColumnRigidity_vMatrixKronecker_le` |
| Sec. 4; uniform score, candidate, Chebyshev & binomial unimodality bounds | `Papers/arxiv_2103_05631/UniformBinomial.lean` | `uniformVMatrixDelta`, `uniformVMatrixGamma`, `maxCandidates_uniform_le`, `binomCount`, `sum_binomCount_chebyshev_ge`, `rowColumnRigidity_vMatrixKroneckerUniform_mode_le`, `mid_prob_lower_bound_of_intermediate` |
| Sec. 4 & Sec. 1.1; Thm. 4.1, 4.2 (sharpening Thm. 1.2) | `Papers/arxiv_2103_05631/UniformRigidity.lean` | `rowColumnRigidity_vMatrixKroneckerUniform_le`, `rowColumnRigidity_vMatrixKroneckerUniform_le_half`, `uniformKroneckerGamma`, `rowColumnRigidity_uniformKronecker_le`, `rowColumnRigidity_uniformKronecker_le_half`, `rigidity_uniformKronecker_le`, `rigidity_uniformKronecker_le_half` |
| Sec. 5; Thm. 5.1 | `Papers/arxiv_2103_05631/WeightedKroneckerRigidity.lean` | `rowColumnRigidity_piKronecker_reindex_equiv`, `rigidity_piKronecker_reindex_equiv`, `rowColumnRigidity_piKronecker_weighted_le`, `rowColumnRigidity_piKronecker_weighted_real_le`, `rowColumnRigidity_piKronecker_weighted_le_of_two_le_div` |
| Sec. 5 & Sec. 1.2; Cor. 5.2, 5.3; Thm. 5.4, 1.3, 1.4 | `Papers/arxiv_2103_05631/NonUniformRigidity.lean` | `rowColumnRigidity_piKronecker_linearGap_le`, `rigidity_piKronecker_linearGap_le`, `rowColumnRigidity_piKronecker_sqrtBound_le`, `exists_bin_packing_sqrt_threshold`, `rowColumnRigidity_piKronecker_noAssum_quant_le`, `rigidity_piKronecker_noAssum_quant_le`, `rigidity_piKronecker_noAssum_half_le`, `rigidity_piKronecker_noAssum_le` |
| Sec. 6 (Thm. 6.2 sieve machinery: 2D Selberg shifted-prime upper bound) | `Papers/arxiv_2103_05631/SelbergShiftedSieve.lean` | `card_bad_primes_for_m_le` |
| Sec. 6 (Thm. 6.2 prime supply: balanced smooth shifted-prime products) | `Papers/arxiv_2103_05631/SmoothShiftedPrimes.lean` | `card_smooth_shifted_primes_ge`, `exists_balanced_smooth_shifted_prime_product` |
| Sec. 6 (Thm. 6.2 DFT algebra: Good–Thomas, Rader, Cooley–Tukey, Bluestein) | `Papers/arxiv_2103_05631/DFTFactorizations.lean` | `dftMatrix`, `dftMatrixFin`, `circulantFin`, `rowColumnRigidity_circulant_le_dftMatrix_sq`, `rowColumnRigidity_dftMatrix_le_sq_of_two_mul_le`, `rowColumnRigidity_dftMatrix_prod_eq_piKronecker`, `rowColumnRigidity_piKronecker_dftMatrixFin_mul_le`, `exists_rader_decomp` |
| Sec. 6 (Thm. 6.2 cyclic DFT rigidity bound, Dvir–Liu 2020) | `Papers/arxiv_2103_05631/CyclicDFTRigidity.lean` | `rowColumnRigidity_dftMatrix_of_large_log` |
| Sec. 6; Thm. 6.2 (unconditional complex Paley–Hadamard rigidity bound) | `Papers/arxiv_2103_05631/PaleyRigidity.lean` | `dvirLiu_babaiKivva_paleyHadamard_rowColumnRigidity` |
| Sec. 6; Lem. 6.5, 6.6 | `Papers/arxiv_2103_05631/HadamardApplications.lean` | `rowColumnRigidity_piKronecker_between_squares`, `rowColumnRigidity_piKronecker_ge_bound`, `rowColumnRigidity_piKronecker_ge_bound_logb` |
| Sec. 6 & Sec. 1.4; Conj. 1.6; Thm. 6.1, 6.2, 6.3, 1.7, 1.10; Rem. 1.8; Cor. 1.11 | `Papers/arxiv_2103_05631/KroneckerClosureNonRigidity.lean` | `rowColumnRigidity_piKronecker_bounded_or_nonRigid`, `kroneckerClosureFamily`, `isNotValiantRigidFamily_kroneckerClosure`, `paleyHadamard_rowColumnRigidity_le`, `rowColumnRigidity_of_mem_paleyHadamardAllFamily_le`, `paleyOrBoundedHadamardFamily`, `isNotAbsolutelyValiantRigidFamily_kroneckerClosure_paleyHadamard`, `isNotValiantRigidFamily_kroneckerClosure_paleyHadamard_of_strict`, `PaleyHadamardStrictRowColumnBoundConjecture`, `BabaiHadamardNotStrictlyValiantRigidConjecture`, `exists_unequal_paley_hadamard_in_kroneckerClosure`, `exists_strictMono_hadamard_kroneckerClosure_paleyHadamard` |
