# Sums of Triangular Numbers and Sums of Squares (`arXiv:2107.00787`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sums of triangular numbers and sums of squares*
- **Author(s)**: Amir Akbary, Zafer Selcuk Aygin
- **Copyright**: Copyright © 2023 Amir Akbary, Zafer Selcuk Aygin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.00787 (`arXiv:2107.00787v1`); DOI: https://doi.org/10.1016/j.jmaa.2022.126580; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This formalization covers all definitions, lemmas, propositions, and theorems in Akbary and Aygin's
`arXiv:2107.00787` (`main.tex`, unversioned archive source matching
the journal version) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero external axiomatic assumptions.

All declarations live strictly inside `namespace Papers.arxiv_2107_00787` and are stated on
canonical `Mathlib` and `TauCeti` carriers (`ModularForm`, `CuspForm`, `TauCeti.modFormCharSpace`,
`TauCeti.cuspFormCharSpace`, `TauCeti.EisensteinSeries.congruenceEisensteinSubspace`,
`TauCeti.EisensteinSeries.congruenceG2Subspace`, `ZLattice.thetaFormOfLevel`,
`TauCeti.kroneckerChar`, and `DirichletCharacter.twistedDivisorSum`).

Three minor statement discrepancies identified in the source text—display `(1.19)`
(``), Lemma 5.1 (`lemma3_2`), and Lemma 6.3 (`lem4_1`)—are documented with
compiling counterexamples and sharp repairs under `## Formalization Notes` below. Every main
theorem (Theorems 1.1, 1.2, 1.5, 1.5 (Second Version), and 5.3, Proposition 1.4, and
Propositions 4.1–4.4) holds as stated (with the standing assumption `(a, b) ≠ (0, 0)`, i.e.
`0 < a + b`, from `main.tex:344` made explicit in Theorem 1.1(i) and Proposition 1.4;
`prop_thchi12` proves the stronger cuspidality in `TauCeti.cuspFormCharSpace` where
`main.tex:1214, 1230` writes `M_{2k}`, and `PolyVanishing` additionally verifies
`N*(0, 4; 8n + 12) = \widetilde{N}(0, 4; 8n + 12)` alongside `a + 3b = 4`).

## Formalization Notes

1. **Display `(1.19)` (``, `main.tex:775–779`)**:
   - *Printed statement*: With `f_{N^*}`, `f_N`, and `f_{\widetilde{N}}` defined in Proposition 1.4
     (`main.tex:647–670`) and `\alpha_n`, `\beta_n` defined in Section 4 (`\Psi_8^a(z)\Psi_8^b(3z)
     = \sum \alpha_n q^n + \sum \gamma_n q^n`, `\varphi^a(z)\varphi^b(3z) = \sum \beta_n q^n +
     \sum \gamma'_n q^n`), display `(1.19)` writes `[8n+a+3b] f_{N^*}^E = \alpha_{8n+a+3b}`,
     `[8n+a+3b] f_N^E = \beta_{8n+a+3b} / 2^{a+b}`, and
     `[8n+a+3b] f_{\widetilde{N}}^E = (\beta_{8n+a+3b} - \beta_{2n+(a+3b)/4}) / 2^{a+b}`.
   - *Observation*: Because `f_{N^*}(z) = 2^{a+b} \Psi_8^a(z)\Psi_8^b(3z)` (`main.tex:755`) while
     `f_N(z)` and `f_{\widetilde{N}}(z)` carry no `1/2^{a+b}` prefactor (`main.tex:659, 750`), all
     three right-hand sides in `(1.19)` are scaled down by `2^{a+b}` relative to Proposition 1.4.
     The common factor `2^{a+b}` cancels in the proportionality relations of Theorem 1.5
     (`alp_rels3`), which holds verbatim.
   - *Counterexample & repair*: `Papers.arxiv_2107_00787.eq_relations_printed_counterexample`
     (`MainEisenstein.lean`) checks `(a, b) = (4, 0)` at `n = 0` (`16 ≠ 1`, `24 ≠ 24 / 16`, and
     `16 ≠ 1`); `qExpansion_eisensteinPart_fNStarModForm_coeff`,
     `qExpansion_eisensteinPart_fNModForm_coeff`, and `qExpansion_eisensteinPart_fNTildeModForm_coeff`
     prove the exact `2^{a+b}`-adjusted identities.

2. **Lemma 5.1 (``, `main.tex:1313–1317`)**:
   - *Printed statement*: Writes a trailing factor `(\psi(2) 2^k)^e` on the right-hand side of
     `\sigma_k(\varepsilon, \psi; 2^e) - \varepsilon^r(2)\sigma_k(\varepsilon, \psi; 2^{e-r})`.
   - *Observation*: This trailing factor is a typographical duplication; subsequent applications in
     Section 5 use the identity without it.
   - *Counterexample & repair*: `Papers.arxiv_2107_00787.lemma3_2_counterexample`
     (`DivisorIdentities.lean`) verifies at `k = 1`, `e = 1`, `r = 1`, `\varepsilon = \psi = \chi_1`
     that `2 ≠ 4`; `sigmaTwisted_two_pow_sub` and `sigmaTwistedRat_two_pow_sub` prove the exact
     difference identity for all `r ≤ e`.

3. **Lemma 6.3 (``, `main.tex:1724–1732`)**:
   - *Printed statement*: Claims `\lim_{n \to \infty} n^{(a+b-1)/4} / \alpha_{8n+a+3b} = 0` for
     all `1 < a \in \mathbb{N}`, `b \in \mathbb{N}_0` with `a + b \ge 4` even.
   - *Observation*: The exception `(a, b) = (2, 2)` is omitted (`a = 2 > 1`, `a + b = 4`). In Case 1
     (`k = 1`, `a = 2`), `(-3)^{a/2}(3^{2k-1} - 1) + 2 \cdot 3^{2k-1} = -3 \cdot 2 + 6 = 0`, so
     along `n = 3^r - 1` (`8n + 8 = 8 \cdot 3^r`), `\alpha_{8 \cdot 3^r} = 1` and
     `n^{3/4} / \alpha_{8n+8} \to \infty`. Theorem 1.2 (`mainth`) still holds verbatim at
     `(a, b) = (2, 2)` because the cusp parts vanish identically (`CuspVanishing`).
   - *Counterexample & repair*: `Papers.arxiv_2107_00787.alpha_two_two_eight_mul_three_pow` and
     `Papers.arxiv_2107_00787.lem4_1_counterexample` (`DivisorBounds.lean`) prove
     `\alpha_{8 \cdot 3^r} = 1` and refute the limit at `(2, 2)`; `tendsto_rpow_div_alpha_zero`
     proves the sharp limit for `(a, b) ≠ (2, 2)`, `tendsto_rpow_div_alpha_zero_of_six_le` proves
     the stronger `n^{(a+b)/4} / \alpha_{8n+a+3b} \to 0` for `6 ≤ a + b` even, and
     `alpha_eight_mul_add_ne_zero` proves `\alpha_{8n+a+3b} \ne 0` for all `1 < a`, `4 ≤ a + b` even.

## Module Map

| Module | Source correspondence | Key declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Sections 1–2 (`N`, `N^*`, `\widetilde{N}`, `S`, `\widetilde{S}`, `\delta`, `\varphi`, `\Psi_8`, `\chi_D`, `\sigma_k`) | `N`, `NStar`, `NTilde`, `triCount`, `NStar_eight_mul_add`, `NTilde_eq_sub`, `chi1`, `chiNeg3`, `chiNeg4`, `chi12`, `sigmaTwisted`, `phi`, `psi8`, `S`, `STilde`, `delta`, `limitRatioN`, `limitRatioNTilde`, `limitRatioNMod8` |
| `AlphaBetaDefs.lean` | Section 4 (`\alpha_n`, `\beta_n` explicit formulas) | `alpha`, `beta`, `alpha_of_*`, `beta_of_*` |
| `ThetaModular.lean` | Section 2 (diagonal lattices and weight-1 theta building blocks) | `L1D`, `L2D`, `thetaForm2D`, `P1Form`, `P3Form`, `P13Form`, `B1Form`, `B3Form`, `B13Form` |
| `GeneratingForms.lean` | Section 2 & Proposition 1.4 (`gen`) | `phiModForm`, `psi8ModForm`, `fNStarModForm`, `fNModForm`, `fNTildeModForm`, `prop_gen_i`, `prop_gen_ii`, `prop_gen_iii` |
| `DivisorIdentities.lean` | Section 5 (multiplicativity, Lemma 5.1 `lemma3_2`, Lemma 5.2 `chi-4`, dyadic factorizations) | `sigmaTwisted_mul_of_coprime`, `lemma3_2_counterexample`, `sigmaTwisted_two_pow_sub`, `sigmaTwistedRat_chiNeg4_*`, `sigmaTwistedRat_chiNeg3_*`, `alpha_case*_factored`, `beta_case*_factored` |
| `AlphaBetaRelations.lean` | Theorem 5.3 (`alp_rels_2`), Lemma 5.4 (`lem_b`), Theorem 1.5 Second Version (`alp_rels`) | `alpha_eq_beta_of_not_four_dvd_add_mul`, `alpha_eq_beta_sub_of_four_dvd_add_mul`, `beta_div_four_of_mod_eight_eq_four`, `beta_div_four_of_eight_dvd`, `alpha_eq_limitRatioN_mul_beta`, `alpha_eq_limitRatioNMod8_mul_beta`, `alpha_eq_limitRatioNTilde_mul_beta_sub` |
| `CuspTerms.lean` | Section 4 (`R(12)`, `R(48)`, cuspidality criteria, lattice Gauss sums) | `cuspsR12`, `cuspsR48`, `mem_cuspFormSubmodule_of_cuspsR12`, `mem_cuspFormSubmodule_of_cuspsR48`, `constantTermAt_thetaForm2D`, `gaussSum_L1D` |
| `PolyVanishing.lean` | Section 3 (non-polynomial vanishing, Lemma 3.1(ii), Lemma 3.3 `eight`, Theorem 1.1 necessity) | `eq_zero_of_eq_finset_sum_qParam`, `lemma_identities_ii`, `NStar_zero_four_eq_NTilde`, `lemma_eight_i`, `lemma_eight_ii`, `mem_S_of_exists_rat_mul_N`, `mem_STilde_of_exists_rat_mul_NTilde` |
| `CuspConstantTerms.lean` | Section 4 (all 18 cusp constant terms of `\varphi^a \varphi(3z)^b` and `\Psi_8^a \Psi_8(3z)^b`) | `quadGaussSum_*`, `constantTermAt_phiModForm_*`, `constantTermAt_psi8ModForm_*` |
| `DivisorBounds.lean` | Section 6 (Lemma 6.1 `lem_10`, Lemma 6.2 `lem_11`, Lemma 6.3 `lem4_1` + `(2,2)` repair) | `lemma_lem_10`, `lemma_lem_11`, `lemma_lem_11_strong`, `alpha_two_two_eight_mul_three_pow`, `lem4_1_counterexample`, `alpha_eight_mul_add_ne_zero`, `tendsto_rpow_div_alpha_zero`, `tendsto_rpow_div_alpha_zero_of_six_le` |
| `EisensteinSeries.lean` | Section 4 (explicit Eisenstein series `E_m(dz; \varepsilon, \psi)`, weight-2 corrected `E_2`, `q`-expansions) | `paperEis`, `correctedE2At`, `psi8Eis`, `phiEis`, `qExpansion_psi8Eis_coeff`, `qExpansion_phiEis_coeff` |
| `ModularIdentities.lean` | Section 4 (Propositions 4.1–4.4: `thchi1`, `thchi3`, `thchi4`, `thchi12`) | `psi8ModForm_sub_psi8Eis_mem_cuspFormSubmodule`, `phiModForm_sub_phiEis_mem_cuspFormSubmodule`, `prop_thchi1`, `prop_thchi3`, `prop_thchi4`, `prop_thchi12` |
| `CuspVanishing.lean` | Section 3 & Section 6 (Sturm-bound cusp vanishing for the 8 small pairs) | `psi8ModForm_eq_psi8Eis_*`, `phiModForm_eq_phiEis_*` for `(4,0), (2,2), (3,1), (1,3), (6,0), (5,1), (1,5), (8,0)` |
| `ExactRelations.lean` | Lemma 3.1(i), (iii) (`identities`) & Theorem 1.1 (`alp_rels3-0`) | `lemma_identities_i`, `lemma_identities_iii`, `theorem_alp_rels3_0_i`, `theorem_alp_rels3_0_ii` |
| `Asymptotics.lean` | Theorem 1.2 (`mainth`, parts (i)–(iii)) | `neBot_atTop_inf_factorization_two`, `theorem_mainth_i`, `theorem_mainth_ii`, `theorem_mainth_iii` |
| `EisensteinProjection.lean` | Section 1 (`f^E` Eisenstein projection on `M_k(\Gamma_1(N))` for `k \ge 2`) & twist closure | `eisensteinSubmodule`, `eisensteinPart`, `isCompl_eisensteinSubmodule_cuspFormSubmodule`, `twist_indDivPow_paperEis_mem`, `twist_indDiv2Chi4_paperEis_mem` |
| `MainEisenstein.lean` | Section 1 display `(1.19)` (`relations`) & Theorem 1.5 (`alp_rels3`, parts (i)–(iii)) | `eisensteinPart_fNStarModForm`, `qExpansion_eisensteinPart_*`, `eq_relations_printed_counterexample`, `theorem_alp_rels3_i`, `theorem_alp_rels3_ii`, `theorem_alp_rels3_iii` |

## Entry Point

Import the full formalization via:

```lean
import Papers.arxiv_2107_00787
```
