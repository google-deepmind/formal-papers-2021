# Formalization of `arXiv:2104.04338v2` — *The $q,t$-symmetry of the generalized $q,t$-Catalan number $C_{(k_1,k_2,k_3)}(q,t)$ and $C_{(k,k,k,k)}(q,t)$*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of `arXiv:2104.04338v2` in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The $q,t$-symmetry of the generalized $q,t$-Catalan number $C_{(k_1,k_2,k_3)}(q,t)$ and $C_{(k,k,k,k)}(q,t)$*
- **Authors**: Guoce Xin and Yingrui Zhang
- **Source**: https://arxiv.org/abs/2104.04338 (`arXiv:2104.04338v2`, `Qtsym34K2.tex`, dated May 24, 2022)
- **Copyright**: Copyright © 2021–2022 Guoce Xin and Yingrui Zhang (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work is licensed "as-is" and provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2104_04338.lean` and `Papers/arxiv_2104_04338/*.lean`) together with `README.md` and `formalization.yaml` constitute an AI-generated formalization adapted from the `arXiv:2104.04338v2` preprint; no endorsement by the original authors is implied.

## Scope & Overview

- **Complete coverage under standard Lean axioms**: Every theorem, proposition, corollary, lemma, rational generating function identity, and bijection across Sections 1–5 of `arXiv:2104.04338v2` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms or imported megatheorems, and zero open-conjecture hypotheses.
- **Combinatorial foundation for $\mathrm{area}$ and $\mathrm{bounce}$**: Rather than treating the length-$3$ piecewise formula $b(r_2, r_3)$ (Section 2.1) or Niu's 8-branch $k^4$ piecewise formula (Section 4, equation `(3)`, ``) as axiomatic definitions, `Defs.lean` defines $\vec{k}$-Dyck paths `Papers.arxiv_2104_04338.KDyckPath k` together with their red-rank $\mathrm{area}$ and general capacity-depletion $\mathrm{bounce}$ statistics for arbitrary length $n$ and step vector $\vec{k} : \mathrm{Fin}\,n \to \mathbb{N}$, and `Defs.lean` and `FourBounce.lean` prove both piecewise bounce formulas directly from `KDyckPath.bounce`.
- **Canonical shared carriers**: MacMahon's $\Omega_{\ge}$ operator and univariate geometric series $(1 - w X)^{-1}$ reuse the canonical `PaperLib.RingTheory.PowerSeries.MacMahonOmega` definitions `AddMonoidAlgebra.omegaGe` and `PowerSeries.geomXSeries` directly alongside `Mathlib`'s `Composition`, `Nat.Partition`, `AddMonoidAlgebra`, `MvPolynomial`, `PowerSeries`, and `MvPowerSeries`.
- **Open conjecture remark (Sections 1 & 5)**: In Sections 1 (lines 169–170) and 5 (lines 999–1000), the authors remark on their open conjecture that $C_\lambda(q, t)$ is $q,t$-symmetric for $\lambda = ((a+1)^s, a^{n-s})$ when $n \ge 4$, while noting that $C_\lambda(q, t)$ is not symmetric in general for $\ell(\lambda) \ge 4$. No theorem in the paper assumes this conjecture; `Witnesses.lean` formally proves the length-$4$ failure of symmetry in general on $\lambda = (3, 1, 1, 1) \vdash 6$ (`qtCatalanPartition_3111_not_symm`) and on $\vec{k} = (1, 2, 1, 1)$ (`qtCatalanVec_1211_not_symm`).

## Formalization Notes

- **Sign correction in the sixth branch (`G32`) of $\psi$ (`Qtsym34K2.tex:753`, `arXiv:2104.04338v2`)**: In Section 3.2 (`Qtsym34K2.tex:742–758`), the sixth branch (`G32`: $\min(2(a-b), 2c) > d$ and $2b + \lceil \frac{d}{2} \rceil > c$) of $\psi(b, d) = (b', d')$ is printed with a minus sign before $\frac{c + \lceil d/2 \rceil - Y}{2}$,
  $$(b', d') = \left(a - b - d - \frac{c + \lceil \frac{d}{2} \rceil - Y}{2},\; 2\left\lfloor \frac{d}{2} \right\rfloor + Y\right),$$
  where $Y = \chi\!\left(c + \lceil \frac{d}{2} \rceil \text{ is odd}\right)$, whereas the analogous `L22` branch of $\varphi$ in Section 3.1 (`Qtsym34K2.tex:495`) has a plus sign $+\frac{c + \lceil d/2 \rceil - Y}{2}$. Under the printed minus sign on positive-integer vectors $\vec{k} = (a, c, e)$ with $c < a$, `Papers.arxiv_2104_04338.psiGtPrintedCoords` fails range preservation into $\mathcal{D}_{\vec{k}}$ (`Papers.arxiv_2104_04338.erratum_psiGt_printed_out_of_range`, sending $(b, d) = (1, 1) \in \mathcal{D}_{(2,1,1)}$ to $(-1, 0)$ with $b' = -1 < 0$) and fails both involutivity and $(\mathrm{area}, \mathrm{bounce})$ interchange even when the image coordinates lie inside $\mathcal{D}_{\vec{k}}$ (`Papers.arxiv_2104_04338.erratum_psiGt_printed_not_involutive_or_stat_swap`, sending $(b, d) = (2, 0) \in \mathcal{D}_{(4,2,1)}$ with $(\mathrm{area}, \mathrm{bounce}) = (6, 4)$ to $(1, 0)$ with $(8, 2)$ and then to $(4, 0)$). Replacing that minus sign with a plus sign in `Papers.arxiv_2104_04338.psiGtCoords` and `Papers.arxiv_2104_04338.psiGt` restores range preservation, subcase exchange (`G11 ↔ G11`, `G12 ↔ G21`, `G22 ↔ G31`, `G32 ↔ G32`), involutivity (`Papers.arxiv_2104_04338.psiGt_involutive`), and $(\mathrm{area}, \mathrm{bounce})$ swap (`Papers.arxiv_2104_04338.area_psiGt`, `Papers.arxiv_2104_04338.bounce_psiGt`) for Proposition 6 (``, `Qtsym34K2.tex:776–779`) and Theorem 1 (``, `Qtsym34K2.tex:187–189`, `Papers.arxiv_2104_04338.qtCatalanVec_three_symm_bijective`).
- **Notational conventions in displayed intermediate formulas**:
  - In Section 2.2 (`Qtsym34K2.tex:352`, $F_{21}$), the denominator factor writes $\lambda$ without subscript in $\left(1 - \frac{y_2 q \lambda}{t^2 \lambda_1 \lambda_3 \lambda_4}\right)$ for $\lambda_2$; for nonnegative summation indices $r_2 \ge 0$, the constraint $k_2 - r_2 - r_3 \ge 0$ already implies $k_2 - r_3 \ge 0$ and $r_2 + k_2 - r_3 \ge 0$, so both define the same summation cone.
  - In Section 4, equation `(3)` (``, `Qtsym34K2.tex:832`), the fifth branch ($b$ even) writes $c < 3k - 3a - 3s$ using the half-integer shorthand $b = 2s$ ($3s = \frac{3b}{2}$) introduced explicitly at `Qtsym34K2.tex:895`.
  - In Section 4.1 (`Qtsym34K2.tex:948`, $H_{32}$), the final factor prints $(1 - \frac{t}{u^2})$ with Latin $u$ in place of the elimination variable $\mu$ in $(1 - \frac{t}{\mu^2})$.

## Mathematical Overview & Module Mapping

All declarations reside strictly in `namespace Papers.arxiv_2104_04338`, exported via [`Papers/arxiv_2104_04338.lean`](Papers/arxiv_2104_04338/):

| Module | Source Section (`Qtsym34K2.tex`) | Key Declarations (`namespace Papers.arxiv_2104_04338`) |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2104_04338/Defs.lean) | Sec. 1 (pp. 1–3), Sec. 2.1 (p. 3), Sec. 3 intro (p. 5), Sec. 4 intro (p. 11) | `KDyckPath`, `KDyckStep`, `KDyckPath.toSteps`, `KDyckPath.redRank`, `KDyckPath.area`, `bounceAux`, `IsBounceState`, `KDyckPath.bounce`, `qtCatalanVec`, `qtCatalanUnif`, `qtCatalanPartition`, `qtCatalanVecPoly`, `qtCatalanVec_symm_of_poly`, `redRankEquiv3`, `blueStepsEquiv3`, `blueStepsEquiv4`, `bounce3RedRankFormula`, `bounce3BlueStepsFormula`, `bounce_three_eq_redRank`, `bounce_three_eq_blueSteps`, `area_four_eq` |
| [`PartitionAnalysis.lean`](Papers/arxiv_2104_04338/PartitionAnalysis.lean) | Sec. 1 (MacMahon's $\Omega_{\ge}$, $\Omega_{\mu=}$, p. 3), Sec. 2.1 Lemma 3 (``, p. 4) | `laurentMonomial`, `laurentMonomial1`, `omegaGe` (`AddMonoidAlgebra.omegaGe`), `omegaEq`, `ceil_mul_sub_bounds`, `omegaEq_sum_laurentMonomial1_eq_ite`, `mul_mem_Icc_iff_eq_ceil`, `skill_formula`, `invOneSubCX` (`PowerSeries.geomXSeries`), `coeff_monomial_mul_prod_invOneSubCX`, `mvInvOneSub`, `coeff_monomial_mul_prod_mvInvOneSub`, `exp3` |
| [`AlgebraicThree.lean`](Papers/arxiv_2104_04338/AlgebraicThree.lean) | Sec. 1 Theorem 1 (``) & Corollary 2 (p. 2), Sec. 2 (``, ``, pp. 3–5) | `genSeriesThree`, `genSeriesThree11`–`genSeriesThree22`, `genSeriesThree_eq_sum_parts`, `coeff_genSeriesThree11_eq_omegaGe`, `coeff_genSeriesThree12_eq_omegaGe_omegaEq`, `coeff_genSeriesThree21_eq_omegaGe`, `coeff_genSeriesThree22_eq_omegaGe_omegaEq`, `genSeriesThree11_eq_rat`–`genSeriesThree22_eq_rat`, `genSeriesThree_one_one_eq_factored`, `genSeriesThree_one_one_eq_symm_prod`, `genSeriesThree_one_one_symm`, `qtCatalanVec_three_symm`, `qtCatalanVec_fin3_symm`, `qtCatalanPartition_symm_of_card_three` |
| [`BijectiveThree.lean`](Papers/arxiv_2104_04338/BijectiveThree.lean) | Sec. 3 (``, Lemma 4 ``, Prop. 5 ``, Prop. 6 ``, pp. 5–11) | `oddChi`, `oddChi_ceil_transformed`, `IsCaseL11`–`IsCaseL22`, `phiLeCoords`, `phiLe`, `phiLe_involutive`, `area_phiLe`, `bounce_phiLe`, `IsCaseG11`–`IsCaseG32`, `psiGtPrintedCoords`, `erratum_psiGt_printed_out_of_range`, `erratum_psiGt_printed_not_involutive_or_stat_swap`, `psiGtCoords`, `psiGt`, `psiGt_involutive`, `area_psiGt`, `bounce_psiGt`, `qtInvolutionThree`, `qtCatalanVec_three_symm_bijective` |
| [`FourBounce.lean`](Papers/arxiv_2104_04338/FourBounce.lean) | Sec. 4 intro (``) & Sec. 4.1 (pp. 11–13) | `bounce4Formula`, `bounce_four_eq`, `genSeriesFour`, `genSeriesFour11`–`genSeriesFour33`, `genSeriesFour_eq_sum_parts`, `coeff_genSeriesFour11_eq_omegaGe`–`coeff_genSeriesFour33_eq_omegaGe_omegaEq` |
| [`AlgebraicFour.lean`](Papers/arxiv_2104_04338/AlgebraicFour.lean) | Sec. 4.2 (``) & $C_{k^4}(q,t) = C_{k^4}(t,q)$ (pp. 13–14) | `genSeriesFour11_eq_rat`–`genSeriesFour33_eq_rat`, `genSeriesFourNum`, `genSeriesFour_ones_eq_rat`, `genSeriesFourNum_symm`, `genSeriesFour_ones_symm`, `qtCatalanUnif_four_symm`, `qtCatalanVec_four_const_symm`, `partitionReplicateFour`, `qtCatalanPartition_replicate_four_symm` |
| [`Witnesses.lean`](Papers/arxiv_2104_04338/Witnesses.lean) | Intended-domain benchmarks & Sec. 1 / Sec. 5 length-$4$ asymmetry remarks | `card_kDyckPath_ones_four` (`14`), `card_kDyckPath_twos_four` (`55`), `exists_kDyckPath_twos_four_pos_area_ne_bounce`, `exists_all_cases_phiLe_341`, `exists_all_cases_psiGt_421`, `partition421`, `qtCatalanPartition_421_symm`, `qtCatalanVec_1211_not_symm`, `partition3111`, `qtCatalanPartition_3111_not_symm` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2104_04338'
```
