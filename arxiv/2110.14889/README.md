# Formalization of `arXiv:2110.14889v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all compiled definitions, lemmas, propositions, theorems, corollaries, and constructions from Manik Dhar, *"The Kakeya Set Conjecture for $\mathbb{Z}/N\mathbb{Z}$ for general $N$"* (`arXiv:2110.14889v3`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The source contains no figures. All main theorems — including the unconditional resolution of the Hickman--Wright Kakeya set conjecture over $\mathbb{Z}/N\mathbb{Z}$ (`Papers.arxiv_2110_14889.kakeyaConjectureZMod_holds`) — are proved under standard Lean axioms, with counterexamples and sharp repairs for the unstated $\ell \ge 2$ restriction in Lemma 3.6, Lemma 4.1, and Claim 5.5 and the Section 6 intermediate sum bound in Theorem 1.11 and Comment 6.3 documented under [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *The Kakeya Set Conjecture for $\mathbb{Z}/N\mathbb{Z}$ for general $N$*
- **Author(s)**: Manik Dhar
- **Copyright**: Copyright © 2021 Manik Dhar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.14889 (`arXiv:2110.14889v3`, 2024); DOI: https://doi.org/10.19086/aic.2024.2; arXiv math.CO (2021, v3 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

Namespace: `Papers.arxiv_2110_14889`.

| Module | Scope | Key Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2110_14889/Defs.lean) | Sec. 1 definitions, projective geometry, non-vacuity witnesses | `IsUnimodular`, `ProjectiveSpaceZMod`, `affineLine`, `projectiveLine`, `IsRichLine`, `IsMEpsKakeya`, `IsKakeya`, `KakeyaConjectureZMod`, `ProjectiveSpaceZMod.glAct_primePow_transitive`, `isUnimodular_composite_witness`, `isKakeya_univ_erase_zero`, `isMEpsKakeya_nondegenerate_witness` |
| [CrankKronecker.lean](Papers/arxiv_2110_14889/CrankKronecker.lean) | Sec. 2 `polyRank`, `crank`, coefficient matrices, Kronecker bounds | `PolyQuot`, `polyRem`, `polyEquivVec`, `coeffMatrix`, `polyRank`, `le_polyRank_iff_exists_linearIndependent_cols`, `concatCols`, `crank`, `crank_left_mul_le`, `crank_left_mul_const_le`, `crank_kronecker_field`, `crank_blockTriangular_kronecker_field`, `crank_kronecker_polyQuot` |
| [CyclotomicReduction.lean](Papers/arxiv_2110_14889/CyclotomicReduction.lean) | Sec. 3.1 cyclotomic quotient rings and rank reduction | `ZetaRing`, `ZetaField`, `psiZeta`, `psiZetaQuotEquiv`, `psiPolyQuotEquiv`, `TBar`, `TRing`, `TQRing`, `psiTRing`, `polyRank_psiTRing_le`, `crank_psiTRing_le`, `vandermondeZModMat` |
| [VandermondeRank.lean](Papers/arxiv_2110_14889/VandermondeRank.lean) | Sec. 3.2 & App. A LU decomposition, Lucas's theorem, Vandermonde rank | `vandermondePolyMat_eq_mul`, `exists_vandermondePolyMat_lu_decomp`, `lucas_choose_modEq`, `lucas_choose_ne_zero_iff`, `polyRank_vandermondeZModMat_ge`, `polyRank_vandermondeZModMat_ge_realBinom`, `polyRank_vandermondeZModMat_ell_one_ge`, `vandermondeZModMat_ell_one_counterexample`, `appendix_intermediate_ineq_counterexample`, `polyRank_vandermondeZMod_projective` |
| [HasseDecoding.lean](Papers/arxiv_2110_14889/HasseDecoding.lean) | Sec. 3.3 multivariate Hasse derivatives, Hermite interpolation, rich-line decoding | `multiWeight`, `BoundedMultiIndex`, `mvHasseDeriv`, `evalHasseVec`, `evalHasseTorusMat`, `dvd_pow_X_sub_C_iff_hasseDeriv_eval_eq_zero`, `exists_hasseDeriv_comp_coeffs`, `hermiteEvalEquiv`, `exists_hermite_interp_polys`, `exists_richLine_decoding_polys`, `exists_decoding_subset_row_matrix` |
| [PrimePowerBound.lean](Papers/arxiv_2110_14889/PrimePowerBound.lean) | Sec. 4 random rotation, rich-line rank bound, Theorems 1.6, 1.7, 1.8 | `liftedDirs`, `liftedDirs_gl_rotation_rank_ge`, `liftedDirs_gl_rotation_rank_ge_realBinom`, `liftedDirs_gl_rotation_rank_ell_one_ge`, `liftedDirs_gl_rotation_counterexample`, `primePow_rich_rank_le`, `card_isMEpsKakeya_primePow_ge`, `card_isMEpsKakeya_primePow_ge_of_gt`, `card_isKakeya_primePow_arsovski_ge`, `card_isMEpsKakeya_arsovski_ge`, `primePower_kakeya_nondegenerate_witness` |
| [CRTGeometry.lean](Papers/arxiv_2110_14889/CRTGeometry.lean) | Sec. 5.1 Chinese Remainder geometry on lines and Kakeya sets | `crtVecEquiv`, `crtProjectiveEquiv`, `image_crtVecEquiv_projectiveLine`, `exists_crt_kakeya_lines`, `isKakeya_product`, `exists_isKakeya_prod_moduli` |
| [GeneralModulusBound.lean](Papers/arxiv_2110_14889/GeneralModulusBound.lean) | Sec. 5 general-modulus bounds, Theorem 1.9, Obs. 1.10, Conjecture 1.4 | `claim_general_kronecker_upper`, `claim_general_decoding_le`, `claim_general_indicator_rank_eq`, `claim_general_vandermonde_crank_ge`, `claim_general_vandermonde_crank_ell_one_ge`, `claim_general_vandermonde_crank_ell_one_counterexample`, `card_isKakeya_general_ge`, `card_isKakeya_general_ge_of_le_primeFactors`, `card_isKakeya_primeFactorList_ge`, `thm_main_expr_subpoly_ge`, `card_isKakeya_general_subpoly_ge`, `kakeyaConjectureZMod_holds`, `general_kakeya_nondegenerate_witness` |
| [SquarefreeBound.lean](Papers/arxiv_2110_14889/SquarefreeBound.lean) | Theorem 1.5 square-free Kakeya bound & multiplicity Schwartz--Zippel | `mvHasseDeriv_eval_eq_zero_imp_eq_zero`, `card_isKakeya_squarefree_step`, `card_isKakeya_prime_ge`, `card_isKakeya_squarefree_primeFactors_ge`, `card_isKakeya_squarefree_ge`, `squarefree_kakeya_nondegenerate_witness` |
| [Construction.lean](Papers/arxiv_2110_14889/Construction.lean) | Sec. 6 small Kakeya constructions over $\mathbb{Z}/p^k\mathbb{Z}$ and $\mathbb{Z}/N\mathbb{Z}$ (Thm. 1.11, Cor. 1.12) | `kakeyaCoeffSeq`, `exists_kakeyaCoeffSeq_modEq`, `kakeyaCompressionMap`, `exists_kakeyaCompressionMap_bound`, `exists_small_kakeya_primePow`, `exists_small_kakeya_primePow_chain`, `exists_small_kakeya_primePow_of_ge_three`, `small_kakeya_nondegenerate_witness`, `geom_kakeya_chain_real_counterexample`, `exists_small_kakeya_primePow_chain_counterexample`, `exists_small_kakeya_general`, `exists_small_kakeya_general_of_ge_three` |
| [TruncPolyConstruction.lean](Papers/arxiv_2110_14889/TruncPolyConstruction.lean) | Sec. 6 small Kakeya constructions over $\mathbb{F}_q[x]/\langle x^k \rangle$ (Comment 6.3) | `TruncPolyRing`, `IsUnimodularTruncPoly`, `ProjectiveSpaceTruncPoly`, `IsKakeyaTruncPoly`, `exists_small_kakeya_truncPoly`, `exists_small_kakeya_truncPoly_chain`, `isKakeyaTruncPoly_univ_erase_zero`, `isKakeyaTruncPoly_nondegenerate_witness`, `small_kakeya_truncPoly_nondegenerate_witness`, `exists_small_kakeya_truncPoly_chain_counterexample` |

Reusable prime-factor and divisor asymptotic bounds supporting Observation 1.10 and Conjecture 1.4 live in `PaperLib.NumberTheory.ArithmeticFunction.DivisorAsymptotics`.

## Formalization Notes

### 1. Unstated $\ell \ge 2$ restriction in Lemma 3.6, Lemma 4.1, and Claim 5.5

- **Source locations (`arXiv:2110.14889v3`)**:
  - Lemma 3.6 (`body.tex:301-304`, and restated in Appendix A at `appendix.tex:43-72`).
  - Lemma 4.1 (`body.tex:445-448`).
  - Claim 5.5 (unlabelled, `body.tex:620-625`; in Section 5's notation $\ell = k_0 + \lceil \log_{p_0} n \rceil$ at `body.tex:561`, $\ell = 1$ occurs at $k_0 = 1, n = 1$).
- **Verified counterexamples and proof-step note**:
  - At $\ell = 1$ and $n = 1$, $M_{p, 1}$ is a $p \times p$ matrix over $\overline{T}_1$, so its $\mathbb{F}_p$-column rank equals $p < p + 1 = \lceil \binom{p \cdot 1^{-1} + 1}{1} \rceil$ for every prime $p$ (`Papers.arxiv_2110_14889.vandermondeZModMat_ell_one_counterexample` in `VandermondeRank.lean`).
  - For Lemma 4.1 at $\ell = 1, k = 1, n = 1, \varepsilon = 1$, and $D = \mathbb{P}(\mathbb{Z}/p\mathbb{Z})^0$, every $W \in \mathrm{GL}_1(\mathbb{Z}/p\mathbb{Z})$ gives $\mathrm{rank}_{\mathbb{F}_p} M_{p, 1}(D'_W) \le p < p + 1$ (`Papers.arxiv_2110_14889.liftedDirs_gl_rotation_counterexample` in `PrimePowerBound.lean`).
  - For Claim 5.5 at $\ell = 1, n = 1$, `crank` over $\overline{T}_1$ equals $p_0 < p_0 + 1$ (`Papers.arxiv_2110_14889.claim_general_vandermonde_crank_ell_one_counterexample` in `GeneralModulusBound.lean`).
  - In Appendix A (`appendix.tex:69`), the intermediate inequality $\lceil p^\ell / \ell \rceil (\ell - (\ell - 1)/p) \le p^\ell - 1$ also fails at $\ell = 1$ and at $(\ell, p) = (2, 3)$ ($\lceil 9/2 \rceil (2 - 1/3) = 25/3 > 8$, verified in `Papers.arxiv_2110_14889.appendix_intermediate_ineq_counterexample`), even though for $(\ell, p) = (2, 3)$ every tuple $(j_1, \dots, j_n)$ with $\sum_r j_r \le \lceil 9/2 \rceil = 5$ still satisfies the exact $3$-adic valuation sum bound $\sum_r E(j_r) \le 7 < 9$.
- **Sharp repair and preservation of downstream results**:
  - For all $\ell \ge 2$ and every prime $p$, Lemma 3.6 (`polyRank_vandermondeZModMat_ge`, `polyRank_vandermondeZModMat_ge_realBinom`), Lemma 4.1 (`liftedDirs_gl_rotation_rank_ge`, `liftedDirs_gl_rotation_rank_ge_realBinom`), and Claim 5.5 (`claim_general_vandermonde_crank_ge`) hold verbatim with the exact stated binomial bounds.
  - For $\ell = 1$, the sharp rank/`crank` lower bound is $\binom{p - 1 + n}{n}$ (`polyRank_vandermondeZModMat_ell_one_ge`, `liftedDirs_gl_rotation_rank_ell_one_ge`, and `claim_general_vandermonde_crank_ell_one_ge`).
  - All downstream results — Theorems 1.6, 1.7, 1.8, 1.9, Observation 1.10, and the resolution of Conjecture 1.4 — remain unconditionally valid as stated for all $n, k \ge 1$ (`card_isMEpsKakeya_primePow_ge` handles $n \ge 2$ via $\ell = k + \lceil \log_p n \rceil \ge 2$ and $n = 1$ directly; `card_isKakeya_primePow_arsovski_ge` uses the sharp $\ell = 1$ bound $\binom{p - 1 + n}{n} \ge (p/n)^n$ at $k = 1$; and `card_isKakeya_general_ge` handles $n = 1$ directly via `card_isKakeya_dim_one` so every inductive step has $n \ge 2$ and hence $\ell \ge 2$).

### 2. Section 6 intermediate fiber-sum bound in Theorem 1.11 and Comment 6.3

- **Source locations (`arXiv:2110.14889v3`)**:
  - Restated Theorem 1.11 (`body.tex:645`) and Comment 6.3 (`body.tex:681`) write the intermediate upper bound $|S| \le \sum_{i=1}^n \frac{q^{ki}}{(k(1 - 1/q))^{i-1}}$ (with $q = p$ prime in Theorem 1.11 and prime power $q$ in Comment 6.3).
- **Verified counterexamples**:
  - Because earlier non-unit coordinates contribute compression factors of $q^{k - s - 1}$ rather than $1$, the fiber count exceeds the printed intermediate sum even at $q = 3, s = 1, n = 2$ ($2916 > 20331/8$, `Papers.arxiv_2110_14889.geom_kakeya_chain_real_counterexample` in `Construction.lean`).
  - Moreover, every Kakeya set in $(\mathbb{Z}/2^7\mathbb{Z})^2$ (`p = 2, s = 2, n = 2, k = 7`) has cardinality at least $4916 > 33664/7$ (`Papers.arxiv_2110_14889.exists_small_kakeya_primePow_chain_counterexample` in `Construction.lean`), and every Kakeya set in $(\mathbb{F}_2[x]/\langle x^7 \rangle)^2$ has cardinality at least $4916 > 33664/7$ (`Papers.arxiv_2110_14889.exists_small_kakeya_truncPoly_chain_counterexample` in `TruncPolyConstruction.lean`).
- **Sharp repair and preservation of final bounds**:
  - Partitioning projective directions by their first unit coordinate and compressing earlier non-unit coordinates via a shifted map yields the two-step inequality $|S| \le \sum_{i=0}^{n-1} \frac{q^{kn}}{(k(1 - 1/q))^{n-1} q^i} \le \frac{q^{kn}}{k^{n-1}}(1 - 1/q)^{-n}$ (`exists_small_kakeya_primePow_chain` and `exists_small_kakeya_truncPoly_chain`), establishing the stated final upper bounds of Theorem 1.11, Corollary 1.12, and Comment 6.3 (`exists_small_kakeya_primePow`, `exists_small_kakeya_general`, `exists_small_kakeya_truncPoly`) unconditionally for all primes/prime powers, $s \in \mathbb{N}$, and $n \ge 1$.

## Typographical Notes on `arXiv:2110.14889v3`

- In Section 5 (`body.tex:561`, `616`), $p^{\lceil \log_{p_0}(n) \rceil}$ stands for $p_0^{\lceil \log_{p_0}(n) \rceil}$ and $d_1 \in \mathbb{P} R_1^{n-1}$ stands for $u_1 \in \mathbb{P} R_1^{n-1}$.
- In Section 6 (`body.tex:677, 680`), `q^s - 1/(q - 1)` stands for `(q^{s+1} - 1)/(q - 1)`, and the non-unit first-coordinate directions in `body.tex:677` are described as `(0, u_2, ..., u_n)` rather than `(p u_1, u_2, ..., u_n)`.
