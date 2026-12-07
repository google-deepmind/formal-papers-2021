# On the Positive Powers of $q$-Analogs of Euler Series

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Changgui Zhang, *On the positive powers of $q$-analogs of Euler series*
(`arXiv:2107.03536v1`, 2021, written in English).

## Formalization Notes

Source paper: Changgui Zhang, *On the positive powers of $q$-analogs of Euler series*,
`arXiv:2107.03536v1` (`https://arxiv.org/abs/2107.03536`).

### 1. Inline Exponent Factor of $1/2$ in Remark 5.1 (`main.tex:414`)

- **Compiled statement (`main.tex:407-415`)**: Remark 5.1 (Eq. (5.1)) specializes
  Theorem 2.1 at $P = 1$ to obtain, for $n \ge 2$,
  $$(x \sigma_q + 1)\,\frac{1}{P_{n-1}}\,(x^2 \sigma_q - 1)\cdots(x^n \sigma_q - (-1)^n)
    \hat E_q(x)^n = (-1)^{n(n-1)/2}\,P_n,$$
  followed at `main.tex:414` by the inline description
  $$P_k = 1 - x + \dots + q^{(k-1)(k-2)}(-x)^{k-1} \qquad (1 \le k \le n).$$
- **Note**: By Eq. (2.1) (`main.tex:121-123`),
  $(-x \sigma_q)^j(1) = q^{j(j-1)/2}(-x)^j$, so the final term of $P_k$ ($j = k - 1$) carries the
  triangular exponent $q^{(k-1)(k-2)/2}$ rather than $q^{(k-1)(k-2)}$. At $n = 2$ ($P_2 = 1 - x$),
  $(2 - 1)(2 - 2) = 0$ so both expressions coincide; however, at $n = 3$, the left-hand side of
  Eq. (5.1) depends only on $P_2 = 1 - x$ and evaluates to $-(1 - x + q x^2)$, which
  differs from $-(1 - x + q^2 x^2)$ at the $x^2$-coefficient whenever $q \in K^\times$ and
  $q \ne 1$ (in particular for every real $q > 1$).
- **Formalization**:
  - Counterexample under standard Lean axioms:
    `Papers.arxiv_2107_03536.firstQEulerSeries_cube_ne_unhalved_rhs` (and real-$q > 1$ non-vacuity
    witness `Papers.arxiv_2107_03536.firstQEulerSeries_cube_unhalved_discrepancy_witness`).
  - Amended formula and downstream proofs: `Papers.arxiv_2107_03536.PSeq_one_eq` proves
    $P_k = \sum_{j=0}^{k-1} (-1)^j q^{j(j-1)/2} x^j$,
    `Papers.arxiv_2107_03536.firstQEulerSeries_pow_eq_Eulern` proves Eq. (5.1) for
    all $n \ge 2$ using `PSeq q 1 k`, and all downstream results in Section 5 (including Theorem 5.1,
    `Papers.arxiv_2107_03536.isQGqSummable_qEuler_powers`) hold without modification.

## Source & Attribution

- **Title**: *On the positive powers of $q$-analogs of Euler series*
- **Author(s)**: Changgui Zhang
- **Copyright**: Copyright © 2021 Changgui Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.03536 (`arXiv:2107.03536v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All sections of `arXiv:2107.03536v1` (Sections 1–5) are formalized and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine formal/convergent power-series and
Laurent-series carriers (`K⟦X⟧`, `K⸨X⸩`, `PowerSeries.convergentSubalgebra`,
`LaurentSeries.convergentSubfield`) and skew-polynomial Ore operator rings
(`TauCeti.OreExtension`):

- **Sections 2–3**: auxiliary Laurent sequence $P_n$, leading-term valuation/coefficient analysis,
  pairwise distinctness $P_m \ne P_n$, iterated $q$-difference operators $L_{n,k}^P$, partial
  fraction expansion (Lemma 2.1), both the inductive proof and J. Sauloy's Lagrange interpolation
  proof over $K(T)[X]$ of the symmetric polynomial identity (Lemma 2.2), and the $n$-th order
  equation $L_{n,n}^P(f^n) = (-1)^{n(n-1)/2}$ (Theorem 2.1).
- **Section 4**: general first-order equation $\alpha \sigma_q y + y = \beta$, skew-rescaling
  automorphism $-\alpha \sigma_q$, equivalence between non-vanishing and pairwise distinctness of
  $\beta_j$ (Proposition 4.1), exact valuation formulas for $\nu_0(\beta_n)$, Remark 4.1, and the
  generalized $n$-th order identity $L_n^{\alpha,\beta}(f^n) = (-1)^{n(n-1)/2}$ (Theorem 4.1).
- **Sections 1 & 5**: divergence for $q > 1$ and unconditional single-level $[1]$-$Gq$-summability
  of $\hat E_q(x)$ via Zhang's log-Gaussian $q$-Laplace integral; first-, second-, and $n$-th order
  operator identities for $\hat E_q(x)^n$ (Remark 5.1, Eq. (5.1)) and the $q = 1$ product identity;
  classical Euler ODEs of orders $1$ and $2$; first- and second-order $\sigma_q$- and
  $\delta_q$-operator equations for the basic-hypergeometric $q$-analog $\hat E(x; q)$
  (Remark 5.2); exact Newton slope multisets $\{1, 2, \dots, n\}$ for $L_n^{\alpha,\beta}$; and
  multi-level $Gq$-summability of order $(1, 2, \dots, n)$ for $\hat E_q(x)^n$ and
  $\hat E(x; q)^n$ ($n \ge 2$, Theorem 5.1), proved via
  `QDifference.isQGqSummable_of_isConvergent_laurentOp` and
  `QDifference.marotteZhang_isQGqSummable_of_integerSlopes` in
  `PaperLib.Analysis.QDifference.Multisummability` (themselves fully proved under standard Lean
  axioms).

## Module Structure

- `Papers/arxiv_2107_03536/LagrangeIdentity.lean`: Lemma 2.2 with both the
  inductive proof and the Lagrange interpolation proof over rational functions.
- `Papers/arxiv_2107_03536/BasicOperator.lean`: Sections 2–3 (`PSeq`, `iteratedQDiffOp`, Lemma 2.1,
  and Theorem 2.1).
- `Papers/arxiv_2107_03536/GeneralOperator.lean`: Section 4 (`negAlphaRescale`, `betaSeq`,
  Proposition 4.1, valuation formulas, Remark 4.1, and Theorem 4.1).
- `Papers/arxiv_2107_03536/QEulerSummability.lean`: Sections 1 & 5 ($\hat E_q(x)$, $\hat E(x)$,
  $\hat E(x; q)$, Remarks 5.1–5.2, and Theorem 5.1).
- Companion reusable `q`-difference foundations in `PaperLib/Analysis/QDifference/`:
  `ConvergentSeries.lean`, `Operator.lean`, `NewtonPolygon.lean`, `Summability.lean`,
  `SlopeFactorization.lean`, `NonpositiveSlope.lean`, `PureSlopeBorel.lean`,
  `BorelContinuation.lean`, `LaplaceAcceleration.lean`, and `Multisummability.lean`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`, `arXiv:2107.03536v1`) | Lean Declaration(s) in `Papers.arxiv_2107_03536` |
| --- | --- |
| Eq. (1.1)–(1.3) | `firstQEulerSeries`, `apply_eulerOp_firstQEulerSeries`, `apply_orderTwo_firstQEulerSeries_sq` |
| Eq. (2.1)–(2.2) | `PSeq`, `coeff_PSeq_add_sub_PSeq`, `PSeq_injective`, `PSeq_ne_zero` |
| Eq. (2.3)–(2.5) | `iteratedQDiffOp`, `iteratedQDiffOp_one`, `iteratedQDiffOp_succ` |
| Theorem 2.1 (Eq. (2.6)–(2.7)) | `iteratedQDiffOp_apply_pow_top` |
| Lemma 2.1 (Eq. (2.8)–(2.9)) | `denomProd`, `iteratedQDiffOp_apply_pow` |
| Lemma 2.2 (Eq. (2.10)) & Section 3 proofs | `nodeProd`, `sym_partial_fraction_poly_by_induction`, `sym_partial_fraction_poly`, `sym_partial_fraction_eval` |
| Eq. (4.1)–(4.3) & Proposition 4.1 | `negAlphaRescale`, `negAlphaRescaleLinearEquiv`, `betaSeq`, `betaSeq_sub_eq`, `betaSeq_ne_zero_iff_pairwise_ne` |
| Valuation formula & Remark 4.1 | `order_betaSeq_of_order_ne_zero`, `betaSeq_ne_zero_of_order_ne_zero`, `betaSeq_conditions_of_order_ne_zero` |
| Theorem 4.1 (Eq. (4.4)–(4.5)) | `genIteratedQDiffOp`, `genQDiffOp`, `genQDiffOp_apply_pow`, `genQDiffOp_apply_pow_of_order_ne_zero` |
| Remark 5.1 (Eq. (5.1)) & `q = 1` identity | `PSeq_one_eq`, `firstQEulerSeries_pow_eq_Eulern`, `one_add_X_mul_firstQEulerSeries_one`, `prod_sub_neg_one_pow_div_geom` |
| Eq. (5.2)–(5.4) | `classicalEulerSeries`, `not_isConvergent_classicalEulerSeries`, `diffApply_classicalEulerSeries`, `diffApply_classicalEulerSeries_sq` |
| Eq. (5.5)–(5.7) | `secondQEulerSeries`, `apply_qEulerOp_secondQEulerSeries`, `qEulerAlpha`, `qEulerBeta`, `apply_secondQEulerSeries` |
| Remark 5.2 (Eq. (5.8)–(5.9)) | `betaSeq_qEuler_two`, `apply_euler2L_secondQEulerSeries_sq`, `apply_qEuler2_secondQEulerSeries_sq`, `diffApply_classicalEulerSeries_sq_reduced` |
| Theorem 5.1 | `levelsUpTo`, `isQGqSummable_firstQEulerSeries_pow`, `isQGqSummable_secondQEulerSeries_pow`, `isQGqSummable_qEuler_powers` |
