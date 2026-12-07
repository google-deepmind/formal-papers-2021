# Casting Light on Shadow Somos Sequences (`arXiv:2111.10905`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrew N. W. Hone, *Casting light on shadow Somos sequences*
(`main.tex`, `arXiv:2111.10905`).

## Source & Attribution

- **Title**: *Casting light on shadow Somos sequences*
- **Author(s)**: Andrew N. W. Hone
- **Copyright**: Copyright © 2022 Andrew N. W. Hone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.10905 (`arXiv:2111.10905v2`); DOI: https://doi.org/10.1017/s0017089522000167; Glasgow Mathematical Journal
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every theorem, lemma, proposition, corollary, remark, and worked example
from Sections 1–4 of `main.tex` **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no open-conjecture axioms.
All paper-specific declarations live inside `namespace Papers.arxiv_2111_10905`.

Two explicit conjectures and one prose remark in the source are noted accurately without altering
the scope of the proved theorems:

- **Empirical positivity conjectures** (`main.tex:818-819`, `973`, `1011`): positivity for all
  `n ≥ 2` of the fourth shadow sequence $y_n^{(iv)}$ in Example 3.8 (`shadowEx4`), of
  the odd part of the dual `s4be` sequence (`s4beOdd`), and of the odd part of the dual `s4al`
  sequence (`s4alOdd`) are stated in the paper as open empirical conjectures without proof. The
  recurrences, invariants, integrality for all $n \in \mathbb{Z}$, Table 1 entries (`n = -1..12`),
  and dual Hankel identities are all formalized and proved.
- **Analytic initial-value problem over dual numbers** (`main.tex:465-472`): the remark in
  Section 2 notes that solving the initial-value problem directly over $\mathbb{D}$ via elliptic
  integrals is only conjectured there, motivating the algebraic approach in Sections 3–4; all
  claims of Proposition 2.2 (`dual_sigma_formula_isDualSomos4`,
  `dual_sigma_formula_even_odd`) and the modular derivative formula for $y_n^{(iv)}$
  (`shadowIV_eq_logDeriv`, `shadow_linearIndependent`) are proved in full.
- **Section 5 (`Conclusions`)** (`main.tex:1059-1097`) consists of prose outlook and
  acknowledgements.

## Module Architecture

### Reusable Library Modules (`PaperLib/`)

Three genuinely paper-independent mathematical modules were extracted to `PaperLib/`:

- `PaperLib/Analysis/SpecialFunctions/WeierstrassZetaAddition.lean`
  (`PaperLib.Analysis.SpecialFunctions.WeierstrassZetaAddition`): addition and duplication
  formulas for Weierstrass $\zeta$ and $\wp$, the Frobenius–Stickelberger squared identity, and the
  bilinear Somos-4 recurrence for Weierstrass $\sigma$.
- `PaperLib/Analysis/SpecialFunctions/WeierstrassSigmaDependence.lean`
  (`PaperLib.Analysis.SpecialFunctions.WeierstrassSigmaDependence`): invariant parameterization
  $(g_2, g_3, z) \mapsto \sigma(z; g_2, g_3)$ via `PeriodPair.ofInvariants`, joint holomorphy and
  smoothness on the nonsingular discriminant locus, and the weighted Euler homogeneity PDE.
- `PaperLib/RingTheory/LaurentSeries/JacobiContinuedFraction.lean`
  (`PaperLib.RingTheory.LaurentSeries.JacobiContinuedFraction`): bordered Hankel matrices and
  determinants, Stieltjes–Heine orthogonal polynomials, formal power-series J-fractions, quartic
  radicand square roots, and discrete Toda J-fraction identities.

### Paper Modules (`Papers/arxiv_2111_10905/`)

- `Papers/arxiv_2111_10905.lean` (`Papers.arxiv_2111_10905`): top-level paper entrypoint
  re-exporting all nine leaf modules.
- `Papers/arxiv_2111_10905/Defs.lean`: dual-number units (`eq (recip)`), Somos-4 and dual Somos-4
  recurrences (`eq (s4)`, `eq (ds4)`), even/odd separation (`eq (s4even)`, `eq (s4odd)`),
  homogeneous shadow equation (`eq (shad)`), QRT ratio map and conserved invariant $J$ (`eq (dn)`,
  `eq (qrt)`, `eq (J)`, `eq (Jx)`), second rational integral $J^{(1)}$ (Lemma 3.6,
  `eq (j1form)`), third-order linear difference operator $L_n(y_n) = F_n$ (`eq (lin3)`–`eq (inhg)`),
  discrete Toda map (`eq (dtoda)`), and Hankel moment recursion (`eq (srec)`, `eq (hank)`).
- `Papers/arxiv_2111_10905/LaurentPhenomenon.lean`: universal Laurent polynomial construction for
  Somos-4 (`eq (lprop)`) and dual Somos-4 (`eq (lp)`), Section 1 Lemma 1.1 (`main.tex:323-334`),
  specialization uniqueness, and integer corollaries for `eq (s4be)` and `eq (s4al)`
  (`main.tex:253-255`).
- `Papers/arxiv_2111_10905/AnalyticFormulae.lean`: Weierstrass sigma general solution (Theorem
  2.1, `eq (sig)`), parameter relations (`eq (ab)`, `eq (g23)`, `eq (abjsys)`),
  trigonometric and rational singular-fiber limits (`main.tex:398-399`), and dual-number
  logarithmic-derivative expansion (Proposition 2.2, `eq (Xsig)`, `eq (xyan)`).
- `Papers/arxiv_2111_10905/LinearDifference.lean`: operator factorization (`main.tex:701-710`), first
  three shadow solutions (Lemma 3.1, Remark 3.2 at `main.tex:517-518`), `j1Invariant`
  vanishing on $y^{(iii)}$, and the `3 × 3` Casoratian determinant (`eq (vop)`).
- `Papers/arxiv_2111_10905/DiscreteToda.lean`: symplectic preservation of $\mathrm{d}v \wedge
  \mathrm{d}d$, conserved Hamiltonian $H$, QRT identification (`eq (abjform)`), forward and inverse
  elliptic solutions (Proposition 3.3, `eq (vdan)`), Poisson-bracket compatibility and
  continuous Toda flow (Remark 3.4, `eq (toda)`), and telescoping representation of
  $y_n^{(iii)}$ (Corollary 3.5, `eq (vsum)`).
- `Papers/arxiv_2111_10905/VariationOfParameters.lean`: discrete variation of parameters (Theorem
  3.7, `eq (vopsol)`, `eq (req)`, `eq (varp)`, `eq (vop)`), cofactor formulas, and
  existence/uniqueness of solutions to `IsLin3` and `IsOddSomos4`.
- `Papers/arxiv_2111_10905/HankelFormulae.lean`: J-fraction moment series and quadratic
  irrationality, dual-number Hankel Somos-4 theorem (Theorem 4.1), scaling-symmetry
  remark (`main.tex:897-906`), Hankel nonvanishing, and bordered-Hankel formulas for $v_n$ and
  $y_n^{(iii)}$ (`eq (vform)`, `eq (cas)`, Proposition 4.6 at `main.tex:1039-1047`).
- `Papers/arxiv_2111_10905/AnalyticShadows.lean`: implicit modular curve `(g₂(J), g₃(J), z(J))`
  from `eq (abjsys)`, fourth analytic shadow `shadowIV` (`eq (y4)`), weighted homogeneity PDE
  (`main.tex:545`), `isHomogShadow_shadowIV`, `j1Invariant_shadowIV`, and linear independence of
  all four shadow solutions (Lemma 3.1, `shadow_linearIndependent`).
- `Papers/arxiv_2111_10905/Examples.lean`: original Somos-4 sequence and its four linearly
  independent shadows (Example 3.8, Table 1), positivity of
  $y^{(i)}$, $y^{(ii)}$ (`n ≥ 1`), and $y^{(iii)}$ (`n ≥ 1`), and the three Section 4 dual-number
  Hankel examples (Example 4.3, `s4be`, `s4al`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declarations (`Papers.arxiv_2111_10905`) |
| :--- | :--- |
| §1 Dual units, Somos-4, dual Somos-4, QRT (`eq (recip)`–`eq (s4odd)`, `eq (lprop)`) | `Defs`: `isUnit_dualNumber_iff`, `dualNumber_inv_eq`, `IsSomos4`, `IsOddSomos4`, `isSomos4_dualNumber_iff`, `IsHomogShadow`, `IsQRT`, `somos4Invariant_succ` |
| §1 Laurent Lemma 1.1 (`main.tex:323-334`), `eq (lp)`, `s4be`/`s4al` integrality | `LaurentPhenomenon`: `univSomos4`, `isSomos4_univSomos4`, `evalSomos4_unique`, `univDualEven`, `univDualOdd`, `isSomos4_univDualEven`, `isOddSomos4_univDual`, `dualSomos4_s4be_int`, `dualSomos4_s4al_int` |
| §2 Theorem 2.1 (`eq (sig)`, `eq (ab)`, `eq (g23)`, `eq (J)`, `eq (Jx)`) | `AnalyticFormulae`: `sigmaSeq`, `sigma_formula_isSomos4`, `trig_sigma_formula_isSomos4`, `rat_sigma_formula_isSomos4`, `somos4_ab_eq_weierstrassP`, `weierstrass_g2_g3_eq`, `somos4Invariant_sigmaSeq`, `sigma_formula_of_somos4` |
| §2 Proposition 2.2 (`eq (Xsig)`, `eq (xyan)`) | `AnalyticFormulae`: `dualWeierstrassSigma`, `dualSigmaSeq`, `dual_sigma_formula_isDualSomos4`, `dual_sigma_formula_even_odd` |
| §3 Lemma 3.1 & Remark 3.2 (`eq (shad)`, `eq (y4)`, `main.tex:545`) | `LinearDifference`: `diffOpL_self`, `isHomogShadow_self`, `diffOpL_id_mul`, `isHomogShadow_id_mul`, `shadowIII`, `isHomogShadow_shadowIII`, `diffOpL_shadowIII`; `AnalyticShadows`: `shadowIV`, `shadowIV_eq_logDeriv`, `weierstrassSigma_homogeneity_pde`, `isHomogShadow_shadowIV`, `shadow_linearIndependent` |
| §3 Proposition 3.3 (`eq (dtoda)`, `eq (abjform)`, `eq (vdan)`) | `DiscreteToda`: `todaStep_preserves_symplectic`, `discreteTodaH_const`, `isQRT_of_isDiscreteToda`, `toda_qrt_parameter_identities`, `toda_elliptic_solution_forward`, `toda_elliptic_solution_inverse` |
| §3 Remark 3.4 (`eq (toda)`) | `DiscreteToda`: `poissonBracket`, `toda_hamiltonian_poisson_compat`, `toda_flow_compat_discreteToda`, `toda_elliptic_flow` |
| §3 Corollary 3.5 (`eq (vsum)`) | `DiscreteToda`: `toda_elliptic_y3_sum`, `toda_elliptic_y3` |
| §3 Lemma 3.6 (`eq (j1form)`, `eq (lin3)`) | `Defs`: `j1Invariant_succ`, `isOddSomos4_iff_isLin3`; `LinearDifference`: `j1Invariant_shadowIII`; `AnalyticShadows`: `j1Invariant_shadowIV` |
| §3 Factorization (`main.tex:701-710`) & Theorem 3.7 (`eq (varp)`, `eq (vop)`) | `LinearDifference`: `diffOpL_eq_factorized`, `casoratianDet_shadowThree_eq`; `VariationOfParameters`: `varParamStep_eq_cofactors`, `varParamSol_diffOpL_eq_diffOpF`, `existsUnique_varParamSol_nat`, `varParamSol_isOddSomos4`, `existsUnique_isOddSomos4_varParamSol` |
| §3 Example 3.8 & Table 1 | `Examples`: `origSomos4`, `shadowEx2`, `origTodaD`, `origTodaV`, `shadowEx3`, `shadowEx4`, `shadowEx3_pos`, `shadowBasis_linearIndependent`, `origSomos4_table`, `shadowEx2_table`, `shadowEx3_table`, `shadowEx4_table` |
| §4 Theorem 4.1 (`eq (srec)`, `eq (hankel)`) | `HankelFormulae`: `momentSeries_quadratic_eq`, `momentSeries_eq_discreteTodaTail`, `hankelDet_somos4_nat`, `hankelDet_somos4_ge_one`, `hankelDet_somos4Invariant`, `hankelDet_dualNumber_isSomos4`, `hankelDet_dualNumber_somos4Invariant_of_isUnit` |
| §4 Remark 4.2 (`main.tex:897-906`) | `HankelFormulae`: `IsSomos4.scale_dualNumber`, `momentSeq_unit_scale`, `hankelDet_unit_scale` |
| §4 Examples (Example 4.3, `s4be`, `s4al`) | `Examples`: `hankelEx1_params`, `hankelEx1_moments`, `hankelEx1_det_small`, `hankelEx1_det_eq`, `s4beOdd`, `hankelEx2_det_eq`, `s4alOdd`, `hankelEx3_det_eq` |
| §4 Proposition 4.6 (`main.tex:1039-1047`, `eq (vform)`, `eq (cas)`) | `HankelFormulae`: `hankelDet_ne_zero_of_toda`, `toda_v_eq_borderedHankelDet_sub`, `thirdShadow_eq_borderedHankelDet`, `hankelToda_thirdShadow_eq_borderedHankelDet` |

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2111_10905
```

## Formalization Notes

All compiled mathematical definitions, equations, lemmas, propositions, theorems, corollaries,
remarks, examples, and Table 1 numerical entries in `main.tex`
(`arXiv:2111.10905`, Andrew N. W. Hone, *Casting light on shadow Somos sequences*) hold as stated
and have been verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
