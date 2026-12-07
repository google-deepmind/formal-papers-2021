# Formalization of `arXiv:2103.13307v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Labib Haddad, *"Des critères de transcendance inspirés par un texte de
Kolberg daté de 1962"* (`arXiv:2103.13307v1`, original language: French).

## Source & Attribution

- **Title**: *Des crit\`eres de transcendance inspir\'es par un texte de Kolberg dat\'e de 1962*
- **Author(s)**: Labib Haddad
- **Copyright**: Copyright © 2021 Labib Haddad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.13307 (`arXiv:2103.13307v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All declarations in `Papers/arxiv_2103_13307/` are placed inside `namespace Papers.arxiv_2103_13307`
and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero custom axioms. Hermite–Lindemann transcendence for
`t * exp (-t)` is obtained from `TauCeti.transcendental_rat_of_mem_algebraicLogs` (via
`PaperLib.NumberTheory.Transcendental.ElementaryValues`), and algebraic coefficients are
represented on Mathlib's `algebraicClosure ℚ ℂ` and `algebraicClosure ℚ ℝ` together with
`RatFunc` and `Polynomial`.

Every compiled mathematical definition, lemma, proposition, theorem, and remark in
`main.tex` (`arXiv:2103.13307v1`, lines 140–720) is formalized in
English Lean 4 identifiers mapped 1-to-1 to the French source labels below. Four minor source
discrepancies encountered during formalization are documented, sharply repaired, and witnessed by
public standard-Lean-axioms counterexamples under `## Formalization Notes` below. (The `Addendum`
section at lines 731–762 contains historical commentary on Legendre's 1811 treatise rather than new
theorems, while quoting Kolberg's $f_1(x, y) = x^y e^{yt} / y = t^y / y$, which is proved as
`kolbergF_one`.)

## Formalization Notes

1. **Missing $g \ne 0$ hypothesis and $g(r)$ typo in `Lemme (un critère de transcendance)`
   (`main.tex:167`, `arXiv:2103.13307v1`)**:
   Line 167 writes "$t^r g(r)$" (a typographical slip for $t^r g(t)$, as used in lines 151, 152,
   and 169–178) and omits the requirement $g \ne 0$. When $g = 0$, $s^n g(s) = 0$ is constant for
   every $n \in \mathbb{Z}$, so $E(0) = \mathbb{Z}$; thus any non-integer $r \in \mathbb{Q} \setminus
   \mathbb{Z}$ (such as $r = 1/2$) satisfies $r \in \mathbb{Q} \setminus E(0)$, while $t^r g(t) = 0$
   is algebraic. (For integer $r = n \in \mathbb{Z}$, $n \notin E(g)$ already rules out $g = 0$.)
   `Papers.arxiv_2103_13307.Complex.transcendental_cpow_mul_evalAlgRatFunc` and
   `Papers.arxiv_2103_13307.Real.transcendental_rpow_mul_evalAlgRatFunc` state the criterion for
   $t^r g(t)$ with `g ≠ 0` (while `transcendental_zpow_mul_evalAlgRatFunc` and
   `transcendental_evalAlgRatFunc` derive `g ≠ 0` from `n ∉ RatFunc.exceptionalExponents g`), and
   `Papers.arxiv_2103_13307.Complex.not_transcendental_cpow_mul_evalAlgRatFunc_zero_half` and
   `Papers.arxiv_2103_13307.Real.not_transcendental_rpow_mul_evalAlgRatFunc_zero_half` witness
   $g = 0$, $r = 1/2$, $t = e$.

2. **Boundary smoothness at $x = 0$ (`main.tex:389`), integral primitives `(2k)`–`(8k)`, and
   $y < 0$ uniqueness/seriality (`main.tex:345, 353, 362, 372,
   389, 391–395, 451`, `arXiv:2103.13307v1`)**:
   First-order differentiability of every $H_k$ on $[0, \varepsilon)$ together with `(3k)` yields
   $C^\infty$ smoothness on the open intervals $(0, \varepsilon)$ and $(0, \eta)$
   (`Papers.arxiv_2103_13307.Real.IsQuatuorOn.contDiffOn_H_Ioo`, etc.), whereas smoothness at the
   boundary point $0$ can fail across all $y \in \mathbb{R}$: for $y = 0$, $H_k(x) = (3/2)^{-k}
   x^{3/2}$ on $[0, e^{-1})$ satisfies `IsQuatuorOn 0` yet is not $C^2$ at $0$
   (`Papers.arxiv_2103_13307.Real.isQuatuorOn_powThreeHalvesQuatuor`,
   `Papers.arxiv_2103_13307.Real.not_contDiffOn_two_powThreeHalvesQuatuorH_zero`); for non-integer
   $y > 0$, even Kolberg's $K_1(x, 1/2)$ is not right-differentiable at $x = 0$
   (`Papers.arxiv_2103_13307.not_differentiableWithinAt_kolbergK_one_half_zero`). Moreover, for
   $y < 0$, improper integral primitives `(2k)`, `(4k)`, `(6k)`, `(8k)` starting at $0$ can diverge
   (`Papers.arxiv_2103_13307.Real.not_intervalIntegrable_kolbergF1_neg_half` at $y = -1/2$), and
   without $C^\infty$ regularity at $0$ single-generator uniqueness fails at $y = -2$
   (`Papers.arxiv_2103_13307.Real.isQuatuorOn_logQuatuor`,
   `Papers.arxiv_2103_13307.Real.not_contDiffOn_two_logQuatuorH_two`). Accordingly, all four
   integral relations `(2k)`–`(8k)`, single-generator uniqueness (`eqOn_of_eqOn_gen_nonneg`), and
   single-generator seriality (`isSerialQuatuor_of_hasSum_H_nonneg`,
   `isSerialQuatuor_of_hasSum_G_nonneg`) are proved unconditionally for all $y \ge 0$, and general
   $y \in \mathbb{R}$ uniqueness is proved under $C^\infty$ regularity of each $H_k$ on
   $[0, \varepsilon)$ (`eqOn_of_eqOn_gen_of_contDiffOn`).

3. **Omitted $n = 0$ term in $L = x^r S$ when $P(0) \ne 0$
   (`main.tex:151, 607`, `arXiv:2103.13307v1`)**:
   For $r \ne 0$, lines 151 and 607 write $L = x^r S$ for $L = \sum_{k=b}^c A_k f_k(x, r)$ and
   $S = \sum_{n=1}^\infty (n + r)^{n - a} P(n) x^n / n!$. Because $f_k(x, r)$ begins at $n = 0$
   while $S$ begins at $n = 1$, their exact relationship is $L = x^r (S + r^{-a} P(0))$ (proved in
   `Papers.arxiv_2103_13307.kolbergSeriesPolyComplex_decomp_of_ne_zero`,
   `Papers.arxiv_2103_13307.kolbergSeriesPoly_decomp_of_ne_zero`, and
   `Papers.arxiv_2103_13307.kolbergK_one_eq_rpow_mul_kolbergSeriesPoly_add_inv`). Since
   $r^{-a} P(0)$ is algebraic, adding it to $S$ preserves the transcendence conclusion of `Théorème`.
   `Papers.arxiv_2103_13307.not_kolbergL_eq_rpow_mul_kolbergSeriesPoly_of_eval_zero_ne_zero` and
   `Papers.arxiv_2103_13307.kolbergK_one_quarter_ne_mul_kolbergSeriesPoly` (at $a = 1$, $r = 1$,
   $P = 1$, $x = 1/4$) witness $L \ne x^r S$ under all hypotheses of Kolberg's theorem.

4. **Exponent sign convention and nonzero-combination requirement in `Kolbergisation`
   (`main.tex:702, 708`, `arXiv:2103.13307v1`)**:
   Line 702 prints $(n - 1) n^{n + k - 2} x^n / n!$ in $K_k(x)$, reversing the sign of $k$ relative
   to the `(1k)` relation $x K_{k+1}'(x) = K_k(x)$ used to generate $\mathcal{E}$ from
   $G_0(t) = t^2 / 2$ (while line 718 uses $(n - 1) n^{n + a} P(1 / n)$). In addition, line 708
   writes $L = \sum_k A_k K_k(x)$ without repeating that at least one algebraic coefficient $A_k$
   must be nonzero (as stated in lines 599, 603, 637, and 719). `Papers.arxiv_2103_13307.kolbergisationComplex`
   and `Papers.arxiv_2103_13307.kolbergisation` use the `(1k)`-consistent exponent $n^{n - k - 2}$,
   and `Papers.arxiv_2103_13307.transcendental_sum_kolbergisationComplex` /
   `Papers.arxiv_2103_13307.transcendental_sum_kolbergisation` include `∃ k ∈ s, A k ≠ 0`, with
   `Papers.arxiv_2103_13307.not_mul_deriv_kolbergisation_plus_sign` and
   `Papers.arxiv_2103_13307.not_transcendental_sum_kolbergisation_zero` witnessing both points.

## Module Map

Entry point: [`Papers/arxiv_2103_13307.lean`](Papers/arxiv_2103_13307/).

| Module | Source section (`main.tex`) | Key Lean declarations |
| :--- | :--- | :--- |
| [`TranscendenceCriterion.lean`](Papers/arxiv_2103_13307/TranscendenceCriterion.lean) | `Lemme (un critère de transcendance)` (L163–179), `Un rappel` (L152, L577) | `RatFunc.exceptionalExponents`, `Complex.transcendental_cpow_mul_evalAlgRatFunc`, `Real.transcendental_rpow_mul_evalAlgRatFunc`, `Complex.transcendental_evalAlgRatFunc`, `Real.transcendental_evalAlgRatFunc`, `Complex.transcendental_of_mul_exp_neg_isAlgebraic`, `Real.transcendental_of_mul_exp_neg_isAlgebraic`, positive & zero-$g$ witnesses |
| [`AssociatedSeries.lean`](Papers/arxiv_2103_13307/AssociatedSeries.lean) | `Quelques identités remarquables` (L182–221), `Série associée` & `Un exemple prototype` (L230–302) | `Polynomial.kolbergRemarkablePoly_eq_zero`, `kolbergRemarkableSum_eq_zero`, `PowerSeries.assocForwardCoeff`, `PowerSeries.assocInverseCoeff`, `PowerSeries.assocCoeffLinearEquiv`, `Complex.hasSum_assocForwardCoeff_of_summable_mul_exp`, `Real.tsum_assocForwardCoeff_eq_of_abs_mul_exp_neg_lt` |
| [`Quatuor.lean`](Papers/arxiv_2103_13307/Quatuor.lean) | `Les quatuors` (L305–440): `(1k)`–`(8k)`, $C^\infty$, permanence, uniqueness | `Real.IsQuatuorOn`, `Real.IsQuatuor`, `(1k)`–`(8k)` relations, `Real.IsQuatuorOn.contDiffOn_H_Ioo`, `Real.quatuorSubmodule`, `Real.quatuorShiftLinearEquiv`, `Real.IsQuatuorOn.eqOn_of_eqOn_gen_nonneg`, `Real.IsQuatuorOn.eqOn_of_eqOn_gen_of_contDiffOn` |
| [`SerialQuatuor.lean`](Papers/arxiv_2103_13307/SerialQuatuor.lean) | `Une classe très particulière de quatuors` (L443–472) & boundary counterexamples | `Real.IsSerialQuatuorWith`, `Real.IsSerialQuatuor`, reciprocity lemmas, `Real.not_isSerialQuatuor_flatQuatuor`, `Real.not_intervalIntegrable_kolbergF1_neg_half`, `Real.isQuatuorOn_powThreeHalvesQuatuor`, `Real.not_contDiffOn_two_powThreeHalvesQuatuorH_zero`, `Real.isQuatuorOn_logQuatuor`, `Real.not_contDiffOn_two_logQuatuorH_two` |
| [`TreeSeries.lean`](Papers/arxiv_2103_13307/TreeSeries.lean) | Shared $x = t e^{-t}$ domain and rational ODE transfer | `treeDomain`, `isOpen_treeDomain`, `isPreconnected_treeDomain`, `polyStep`, `downNum`, `hasSum_assocForwardCoeff_of_ratFunc_ball` |
| [`KolbergQuatuor.lean`](Papers/arxiv_2103_13307/KolbergQuatuor.lean) | `L'exemple princeps` / `Le quatuor de Kolberg` ($y \ne 0$, L403–415, L492–530) | `kolbergTComplex`, `kolbergT`, `kolbergK`, `kolbergG`, `kolbergF`, `tendsto_kolbergCoeff_ratio_complex`, `kolbergSeries_radius`, `analyticOnNhd_kolbergTComplex_x`, `analyticOnNhd_kolbergTComplex_y`, `analyticOnNhd_kolbergGComplex_y`, `analyticOnNhd_kolbergKComplex_y`, `analyticOnNhd_kolbergFComplex_y`, `analyticOnNhd_kolbergT_y`, `analyticOnNhd_kolbergK_y`, `analyticOnNhd_kolbergG_y`, `analyticOnNhd_kolbergF_y`, `kolbergTComplex_one_comp`, `kolbergF_one`, `not_differentiableWithinAt_kolbergK_one_half_zero` |
| [`KolbergRational.lean`](Papers/arxiv_2103_13307/KolbergRational.lean) | Equation `(9)` ($y \ne 0$, L513–546) & seriality | `kolbergPolyP`, `kolbergPolyQ`, `kolbergRatFunc`, `kolbergRatFuncAt`, `kolbergTComplex_comp_eq_exp_mul_evalRatFunc`, `kolbergF_zero`, `kolbergF_neg_one`, `kolbergF_two`, `kolbergF_three`, `isSerialQuatuorWith_kolberg` |
| [`Opus2.lean`](Papers/arxiv_2103_13307/Opus2.lean) | `Pour y = 0` / Opus 2 ($y = 0$, L547–566) & Lambert-$W$ tree inverse $f_1^\vee$ | `kolbergOpus2Complex`, `kolbergOpus2`, `kolbergOpus2F`, `mul_deriv_kolbergOpus2Complex_succ`, `kolbergOpus2Complex_one_comp`, `kolbergOpus2Complex_one_mul_exp_neg`, `kolbergOpus2_one_comp`, `kolbergOpus2_one_mul_exp_neg` |
| [`Opus2Rational.lean`](Papers/arxiv_2103_13307/Opus2Rational.lean) | Equation `(10)` ($y = 0$, L561–566) & `Remarque 2` (L680–684) | `kolbergOpus2Poly`, `kolbergOpus2NegNum`, `kolbergOpus2RatFunc`, `kolbergOpus2Complex_comp_eq_evalRatFunc`, `kolbergOpus2F_eq_evalRatFunc`, `isSerialQuatuorWith_kolbergOpus2`, `kolbergOpus2_exp_neg_one_eq_eval_poly`, `exists_rat_eq_kolbergOpus2_exp_neg_one` |
| [`SingleGenSerial.lean`](Papers/arxiv_2103_13307/SingleGenSerial.lean) | Single-generator seriality characterization (L451) | `Real.IsQuatuorOn.isSerialQuatuor_of_hasSum_H_nonneg`, `Real.IsQuatuorOn.isSerialQuatuor_of_hasSum_G_nonneg` |
| [`Kolbergisation.lean`](Papers/arxiv_2103_13307/Kolbergisation.lean) | `Kolbergisation` (L688–706): quatuor $\mathcal{E}$, radius $1/e$, `(1k)`, rationality | `kolbergisationComplex`, `kolbergisation`, `kolbergisationF`, `kolbergisationSeries_radius`, `mul_deriv_kolbergisation_succ`, `kolbergisationComplex_zero_comp`, `kolbergisationPoly`, `kolbergisationRatFunc`, `isSerialQuatuor_kolbergisation` |
| [`KolbergisationTheorem.lean`](Papers/arxiv_2103_13307/KolbergisationTheorem.lean) | `Kolbergisation` transcendence theorems (L707–720) & sharpness witnesses | `transcendental_sum_kolbergisationComplex`, `transcendental_sum_kolbergisation`, `transcendental_kolbergisation_poly_complex`, `transcendental_kolbergisation_poly_real`, `exists_poly_eq_sum_kolbergisationComplex`, `exists_poly_eq_sum_kolbergisation`, `exists_sum_eq_poly_kolbergisationComplex`, `exists_sum_eq_poly_kolbergisation`, `exists_transcendental_kolbergisation`, `exists_transcendental_kolbergisation_poly`, `not_mul_deriv_kolbergisation_plus_sign`, `not_transcendental_sum_kolbergisation_zero` |
| [`KolbergTheorem.lean`](Papers/arxiv_2103_13307/KolbergTheorem.lean) | `Théorème` & `Démonstration` over $\mathbb{C}$ (L140–155, L573–652) | `kolbergSeriesPolyComplex`, `tendsto_kolbergSeriesPoly_ratio_complex`, `kolbergSeriesPoly_radius`, `kolbergSeriesPolyComplex_decomp_of_ne_zero`, `kolbergSeriesPolyComplex_decomp_zero`, `transcendental_kolbergSeriesPolyComplex`, `exists_transcendental_kolbergSeriesPolyComplex` |
| [`KolbergTheoremReal.lean`](Papers/arxiv_2103_13307/KolbergTheoremReal.lean) | Real `Théorème`, `Remarque 1` ($a \le 0$, L676–678), & L151/L607 witness | `kolbergSeriesPoly`, `tendsto_kolbergSeriesPoly_ratio`, `kolbergSeriesPoly_decomp_of_ne_zero`, `kolbergL_comp_eq_rpow_mul_evalAlgRatFunc_of_ne_zero`, `kolbergSeriesPoly_comp_eq_evalAlgRatFunc_zero`, `transcendental_kolbergSeriesPoly`, `exists_transcendental_kolbergSeriesPoly`, `transcendental_kolbergSeriesPolyComplex_nonpos`, `transcendental_kolbergSeriesPoly_nonpos`, `kolbergK_one_quarter_ne_mul_kolbergSeriesPoly` |
