# Exceptional Gegenbauer Polynomials via Isospectral Deformation (`arXiv:2110.04059v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of María Ángeles García-Ferrero, David Gómez-Ullate, Robert Milson, and James Munday, *Exceptional Gegenbauer polynomials via isospectral deformation* (`arXiv:2110.04059v1`, `arxiv-xgegen.tex`).

## Overview

This formalization covers all definitions, algebraic and analytic Darboux-transformation results, confluent Darboux transformations, exceptional Gegenbauer operator and polynomial theory, determinantal and recursive representations of $n$-parameter exceptional Gegenbauer polynomials of the second kind, spectral and $L^2([-1,1], W_{\mathbf{m}}^{(\alpha)})$ orthogonality/completeness theorems, degree and codimension formulas, and explicit 1-parameter and 2-parameter examples from `arXiv:2110.04059v1`.

All declarations live in `namespace Papers.arxiv_2110_04059` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.OreExtension`, `PaperLib.FieldTheory.RatFunc.Derivative`, `PaperLib.Analysis.ODE.CrumDarboux`, `PaperLib.Analysis.OrthogonalPolynomials.{GegenbauerClassical,JacobiHilbertBasis,SturmLiouvilleDarboux}`, and `MeasureTheory.Lp ℝ 2`).

## Modules

- `Papers/arxiv_2110_04059.lean` — Umbrella module re-exporting all formalization submodules.
- `Papers/arxiv_2110_04059/RationalDiffOp.lean` — Ring `DiffOp K = K(X)[D; id, ∂]` of rational linear differential operators (`TauCeti.OreExtension`), real-analytic evaluation `evalReal`, regularity `DiffOp.IsRegularAt`, and `DiffOp.evalAnalytic` (Section 1 Notation, lines 359–366).
- `Papers/arxiv_2110_04059/RationalDarboux.lean` — Rational Darboux transformations (`DiffOp.IsDarbouxChainWith`, Definition 2.1), factorization chains (`DiffOp.IsFactorizationChainWith`, Definition 2.5), equivalence and reversibility (`DiffOp.isDarbouxChain_iff_isFactorizationChain`, Proposition 2.6 and Remark 2.7), Bell differential polynomials, Crum Wronskian definitions, and gauge transformations (`crumOp_eq_gauge_conj`, `crumIntertwiner_eq_gauge_conj`, Lemma 2.11).
- `Papers/arxiv_2110_04059/GeneralizedCrum.lean` — Generalized Crum formula for multi-step rational Darboux transformations of second-order differential operators (`isDarbouxChainWith_crumOp_of_distinct_eigenvalues`, Theorem 2.1), Wronskian ratio identities (`evalAnalytic_descendingOpProd_crumUnitIntertwiner`, Lemma 2.9), intermediate unit-gauge operators (`isDarbouxChainWith_crumUnitOp_of_distinct_eigenvalues`, Lemma 2.10), Schrödinger specialization (Remark 2.8), permutation and gauge-product invariance (Remark 2.12), and a non-degenerate two-step Legendre witness (`legendreTwoStepDarboux_witness`).
- `Papers/arxiv_2110_04059/ConfluentDarboux.lean` — Confluent Darboux transformations (`DiffOp.IsConfluentDarbouxWith`, Definition 3.1), generalized eigenfunctions (`DiffOp.IsGeneralizedEigenfunction`, Definition 3.2), explicit second seed eigenfunction construction (`isGeneralizedEigenfunctionOn_cdtPhiGen`, Lemma 3.3), and the rational CDT operator and intertwining formulas (`isConfluentDarbouxWith_cdtOp`, `isConfluentDarbouxWith_of_quasiRational_rho`, `isConfluentDarboux_of_quasiRational_rho`, Proposition 3.5).
- `Papers/arxiv_2110_04059/ExceptionalGegenbauer.lean` — Exceptional Gegenbauer operators $T_\tau^{(\alpha)}$ and polynomial families (`IsExceptionalGegenbauerOp`, `IsExceptionalGegenbauerPolys`, Definitions 4.1–4.2), quadratic eigenvalue formula (Lemma 4.3), Sturm–Liouville orthogonality (Lemma 4.4), classical $\tau = 1$ base case, and first-order Darboux factorizations $A_{\tau\pi}, B_{\pi\tau}^{(\alpha)}$ (Propositions 4.5–4.6).
- `Papers/arxiv_2110_04059/GegenbauerCDT.lean` — Confluent Darboux transformations of exceptional Gegenbauer operators (`isConfluentDarboux_exceptionalGegenbauerOp`, Proposition 4.9) and eigenpolynomial transformation formulas (`exceptionalGegenbauerOp_apply_cdtPi`, Proposition 4.10).
- `Papers/arxiv_2110_04059/GegenbauerCDTNorms.lean` — Integrated weight transform $\rho_{m;ij}$, positivity on $[-1,1]$ (`gegenbauerCDTTau_pos_on_Icc_iff`, Proposition 4.12), norm transformation formulas (`inv_gegenbauerNorm_cdtPi_eq`, Proposition 4.13), and the counterexample `not_printed_prop_norms_eq_numi2` to the printed index typo in Proposition 4.13 Eq. (68).
- `Papers/arxiv_2110_04059/GegenbauerCompleteness.lean` — $L^2([-1,1], W_\tau^{(\alpha)})$ completeness preservation under single-step confluent Darboux transformations (`isComplete_gegenbauerMeasure_cdt`, Proposition 4.15).
- `Papers/arxiv_2110_04059/SecondKindMatrix.lean` — Positive half-integer condition `IsPosHalfInt`, antiderivative polynomials $R_{ij}^{(\alpha)}$, matrix `gegenbauerRMatrix` and vector `gegenbauerQVec`, determinants $\tau_{\mathbf{m}}^{(\alpha)}$ and $C_{\mathbf{m};i}^{(\alpha)}$ (Definition 5.1), parameter invariance (Remark 5.2), and recursive formulas (`gegenbauerRecTau_snoc`, `gegenbauerRecPi_snoc`, Proposition 5.9).
- `Papers/arxiv_2110_04059/SecondKindDegrees.lean` — Recursive $\rho$-identities (Proposition 5.8), duplicate-index and zero-parameter reductions (Proposition 5.7), degree and codimension formulas (`natDegree_gegenbauerTauPoly`, `natDegree_secondKindGegenbauerPoly`, `natCard_compl_range_natDegree_secondKindGegenbauerPoly`, Proposition 5.3 and Remark 5.4), and the counterexample `not_printed_prop_degPtau_at_zero` at $t = 0$.
- `Papers/arxiv_2110_04059/SecondKindPositivity.lean` — Evaluation at $z = 1$ and characterization of non-vanishing and positivity of $\tau_{\mathbf{m}}^{(\alpha)}$ on $[-1, 1]$ (`gegenbauerTauPoly_eval_ne_zero_on_Icc_iff`, `gegenbauerTauPoly_eval_pos_on_Icc_iff`, Theorem 5.2).
- `Papers/arxiv_2110_04059/MainTheorems.lean` — Main spectral and orthogonality theorems (`secondKindGegenbauerOp_apply_poly`, `isExceptionalGegenbauerOp_secondKind`, Theorem 5.1; `isExceptionalGegenbauerPolys_secondKind_and_norms`, `secondKindGegenbauerPoly_orthogonal`, Theorem 5.2), non-vacuity witness (`secondKindGegenbauer_nonvacuity_witness`), explicit 1-parameter and 2-parameter examples (`secondKindGegenbauer_one_param_ortho_and_norms`, `secondKindGegenbauer_one_param_gamma_ortho_and_norms`, `secondKindGegenbauer_three_halves_four_explicit`, `secondKindGegenbauer_two_param_ortho_and_norms`, `secondKindGegenbauer_two_param_gamma_ortho_and_norms`, Section 6), and the Section 6.2 display-typo counterexample (`not_printed_secondKindGegenbauerPoly_two_param_eq`).

## Source Mapping

- **Section 2**:
  - Definition 2.1: `DiffOp.IsDarbouxChainWith`, `DiffOp.IsDarbouxChain` (`RationalDarboux.lean`).
  - Proposition 2.2: `DiffOp.riccati_eq_C_of_isDarbouxChainWith`, `DiffOp.evalAnalytic_exp_integral_of_isDarbouxChainWith` (`RationalDarboux.lean`).
  - Definition 2.5 (Eq. (8)): `DiffOp.IsFactorizationChainWith`, `DiffOp.IsFactorizationChain` (`RationalDarboux.lean`).
  - Proposition 2.6: `DiffOp.isDarbouxChain_iff_isFactorizationChain`, `DiffOp.IsDarbouxChain.reverse` (`RationalDarboux.lean`).
  - Theorem 2.1: `isDarbouxChainWith_crumOp_of_distinct_eigenvalues`, `evalAnalytic_crumOp_schrodinger` (`GeneralizedCrum.lean`).
  - Lemmas 2.9–2.11: `wronskianRatDet_prefix_ne_zero_of_distinct_eigenvalues`, `isDarbouxChainWith_crumUnitOp_of_distinct_eigenvalues`, `crumOp_eq_gauge_conj`, `crumIntertwiner_eq_gauge_conj` (`RationalDarboux.lean`, `GeneralizedCrum.lean`).
- **Section 3**:
  - Definitions 3.1–3.2: `DiffOp.IsConfluentDarbouxWith`, `DiffOp.IsConfluentDarboux`, `DiffOp.IsGeneralizedEigenfunction`, `DiffOp.IsGeneralizedEigenfunctionOn` (`ConfluentDarboux.lean`).
  - Lemma 3.3: `evalAnalytic_cdtPhiGen`, `isGeneralizedEigenfunctionOn_cdtPhiGen` (`ConfluentDarboux.lean`).
  - Proposition 3.5: `isConfluentDarbouxWith_cdtOp`, `isConfluentDarbouxWith_of_quasiRational_rho`, `isConfluentDarboux_of_quasiRational_rho` (`ConfluentDarboux.lean`).
- **Section 4**:
  - Definitions 4.1–4.2: `exceptionalGegenbauerOp`, `IsExceptionalGegenbauerOp`, `gegenbauerWeight`, `gegenbauerMeasure`, `IsExceptionalGegenbauerPolys` (`ExceptionalGegenbauer.lean`).
  - Lemmas 4.3–4.4: `eigenvalue_eq_of_exceptionalGegenbauerOp`, `integral_mul_gegenbauerWeight_eq_zero`, `gegenbauerNorm_pos` (`ExceptionalGegenbauer.lean`).
  - Propositions 4.5–4.6: `factorOpB_mul_factorOpA_eq`, `factorOpA_mul_factorOpB_eq`, `factorizations_of_hatTau_eigenfunction` (`ExceptionalGegenbauer.lean`).
  - Propositions 4.9–4.10: `isConfluentDarboux_exceptionalGegenbauerOp`, `exceptionalGegenbauerOp_apply_cdtPi` (`GegenbauerCDT.lean`).
  - Propositions 4.11–4.13: `gegenbauerCDTRho_step_eq`, `gegenbauerCDTTau_pos_on_Icc_iff`, `inv_gegenbauerNorm_cdtPi_eq` (`GegenbauerCDTNorms.lean`).
  - Proposition 4.15: `isComplete_gegenbauerMeasure_cdt` (`GegenbauerCompleteness.lean`).
- **Sections 5–6**:
  - Definition 5.1 (Eq. (84)): `gegenbauerAntiderivPoly`, `gegenbauerRMatrix`, `gegenbauerQVec`, `gegenbauerTauPoly`, `secondKindGegenbauerPoly` (`SecondKindMatrix.lean`).
  - Theorem 5.1: `secondKindGegenbauerOp_apply_poly`, `isExceptionalGegenbauerOp_secondKind` (`MainTheorems.lean`).
  - Theorem 5.2: `isExceptionalGegenbauerPolys_secondKind_and_norms`, `gegenbauerNorm_secondKindGegenbauerPoly_mem`, `gegenbauerNorm_secondKindGegenbauerPoly_not_mem`, `secondKindGegenbauerPoly_orthogonal` (`MainTheorems.lean`).
  - Proposition 5.3: `natDegree_gegenbauerTauPoly`, `natDegree_secondKindGegenbauerPoly`, `natCard_compl_range_natDegree_secondKindGegenbauerPoly` (`SecondKindDegrees.lean`).
  - Propositions 5.7–5.9: `gegenbauerTauPoly_snoc_snoc_same`, `secondKindGegenbauerPoly_snoc_snoc_same`, `eval_gegenbauerRecRho_eq_intervalIntegral`, `gegenbauerRecTau_snoc`, `gegenbauerRecPi_snoc` (`SecondKindMatrix.lean`, `SecondKindDegrees.lean`).
  - Section 6 Examples: `gegenbauerTauPoly_one_param`, `secondKindGegenbauerPoly_one_param`, `secondKindGegenbauer_one_param_ortho_and_norms`, `secondKindGegenbauer_one_param_gamma_ortho_and_norms`, `secondKindGegenbauer_three_halves_four_explicit`, `gegenbauerTauPoly_two_param`, `secondKindGegenbauerPoly_two_param`, `secondKindGegenbauer_two_param_ortho_and_norms`, `secondKindGegenbauer_two_param_gamma_ortho_and_norms` (`MainTheorems.lean`; Figures 1–2 are illustrative numerical plots of these closed-form polynomials).

## Formalization Notes

Three minor index/parameter discrepancies in `arxiv-xgegen.tex` (`arXiv:2110.04059v1`) were identified during formal verification under all standing hypotheses of the paper. Each discrepancy has a formally verified counterexample and adjusted formulation under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Proposition 4.13, Eq. (68), `arxiv-xgegen.tex:1801` (`arXiv:2110.04059v1`)**
   - **Compiled statement**: For $\pi_{m;i}(z,t)$ defined as in Proposition 4.10 and $1 + t \nu_m > 0$, the reciprocal squared norm formula is printed as
     $$\nu_{m;i}^{-1} = \nu_m^{-1} + \delta_{im} t$$
     with $\nu_m^{-1}$ instead of $\nu_i^{-1}$ on the right-hand side (and the proof at `arxiv-xgegen.tex:1813` similarly writes $\nu_{m;m} = \nu_m$ in the $i \neq m$ case).
   - **Counterexample**: Taking the classical Legendre family $\alpha = 1/2$, $\tau(z) = 1$, $m = 0$, $i = 1$, and $t = 0$, all standing hypotheses hold ($1 + t \nu_0 = 1 > 0$), while $\nu_{0;1}^{-1} = \nu_1^{-1} = 3/2 \neq 1/2 = \nu_0^{-1} + \delta_{1,0}\cdot 0$.
   - **Lean verification & adjusted formulation**:
     - Counterexample: `Papers.arxiv_2110_04059.not_printed_prop_norms_eq_numi2` in `Papers/arxiv_2110_04059/GegenbauerCDTNorms.lean`.
     - Adjusted formulation: $\nu_{m;i}^{-1} = \nu_i^{-1} + \delta_{im} t$, proved in `Papers.arxiv_2110_04059.inv_gegenbauerNorm_cdtPi_eq` (and used in `Papers.arxiv_2110_04059.isExceptionalGegenbauerPolys_secondKind_and_norms` in `Papers/arxiv_2110_04059/MainTheorems.lean`).

2. **Proposition 5.3, Eqs. (90)–(91), `arxiv-xgegen.tex:2160-2180` (`arXiv:2110.04059v1`)**
   - **Compiled statement**: For $\alpha \in \mathbb{N}_0 + \frac{1}{2}$ and $\mathbf{m} = (m_1, \dots, m_n) \in \mathbb{N}_0^n$ with distinct entries, the degree formulas
     $$\deg \tau^{(\alpha)}_{\mathbf{m}} = 2\left(\sum_{j=1}^n m_j + \alpha n\right), \qquad \deg C^{(\alpha)}_{\mathbf{m};i} = 2\left(\sum_{j=1}^n m_j + \alpha n\right) + i - 2\delta_{i,\mathbf{m}}(i + \alpha)$$
     are stated without requiring the deformation parameters $t_{m_j}$ to be nonzero.
   - **Counterexample**: Taking $\alpha = 1/2$, $n = 1$, $m = (0)$, and $t = (0)$ (which satisfies the admissibility condition $t_{m_1} = 0 > -(\nu_0^{(1/2)})^{-1}$), one has $\tau^{(1/2)}_{(0)}(z; 0) = 1$ of degree $0 \neq 1$, and $C^{(1/2)}_{(0);1}(z; 0) = z$ of degree $1 \neq 2$.
   - **Lean verification & adjusted formulation**:
     - Counterexample: `Papers.arxiv_2110_04059.not_printed_prop_degPtau_at_zero` in `Papers/arxiv_2110_04059/SecondKindDegrees.lean`.
     - Adjusted formulation: Requiring $t_{m_j} \neq 0$ for all $j$ yields the exact printed degree formulas (`Papers.arxiv_2110_04059.natDegree_gegenbauerTauPoly` and `Papers.arxiv_2110_04059.natDegree_secondKindGegenbauerPoly`), while for arbitrary $t \in \mathbb{R}^n$ with distinct $m_j$ the exact degrees sum over the active support $\{j : t_{m_j} \neq 0\}$ (`Papers.arxiv_2110_04059.natDegree_gegenbauerTauPoly_of_injective` and `Papers.arxiv_2110_04059.natDegree_secondKindGegenbauerPoly_of_injective` in `Papers/arxiv_2110_04059/SecondKindDegrees.lean`).

3. **Section 6.2, two-parameter polynomial display equation, `arxiv-xgegen.tex:2562` (`arXiv:2110.04059v1`)**
   - **Compiled statement**: In the unnumbered display formula for $C_{\mathbf{m};i}^{(\alpha)}(z; \mathbf{t}_{\mathbf{m}})$ with $\mathbf{m} = (m_1, m_2)$ and $\mathbf{t}_{\mathbf{m}} = (t_{m_1}, t_{m_2})$, the third term is printed as
     $$- t_{m_2} C_{m_2}^{(\alpha)}(z) \tau_{m_1}^{(\alpha)}(z; t_{m_2}) \rho_{m_1; m_2 i}^{(\alpha)}(z, t_{m_1})$$
     writing $\tau_{m_1}^{(\alpha)}(z; t_{m_2})$ in place of $\tau_{m_1}^{(\alpha)}(z; t_{m_1})$.
   - **Counterexample**: Taking $\alpha = 1/2$, $\mathbf{m} = (0, 1)$, $\mathbf{t} = (0, 1)$ (which satisfies all admissibility constraints $0 > -(\nu_0^{(1/2)})^{-1}$ and $1 > -(\nu_1^{(1/2)})^{-1}$), and $i = 1$, we have $\tau_0^{(1/2)}(z; 1) = z + 2 \neq 1 = \tau_0^{(1/2)}(z; 0)$, $C_1^{(1/2)}(z) = z \neq 0$, and $\rho_{0; 11}^{(1/2)}(z, 0) = (z^3 + 1)/3 \neq 0$, so the printed RHS differs from $C_{(0,1);1}^{(1/2)}(z; (0,1))$.
   - **Lean verification & adjusted formulation**:
     - Counterexample: `Papers.arxiv_2110_04059.not_printed_secondKindGegenbauerPoly_two_param_eq` in `Papers/arxiv_2110_04059/MainTheorems.lean`.
     - Adjusted formulation: Replacing $\tau_{m_1}^{(\alpha)}(z; t_{m_2})$ with $\tau_{m_1}^{(\alpha)}(z; t_{m_1})$ yields the exact identity proved in `Papers.arxiv_2110_04059.secondKindGegenbauerPoly_two_param` (`Papers/arxiv_2110_04059/MainTheorems.lean`).

## Source & Attribution

- **Title**: *Exceptional Gegenbauer polynomials via isospectral deformation*
- **Author(s)**: María Ángeles García-Ferrero, David Gómez-Ullate, Robert Milson, James Munday
- **Copyright**: Copyright © 2021 María Ángeles García-Ferrero, David Gómez-Ullate, Robert Milson, James Munday (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.04059 (`arXiv:2110.04059v1`); arXiv math.CA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying documentation (including the [Formalization Notes](#formalization-notes) above) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
