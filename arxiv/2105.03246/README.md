# FKN, first proof, rewritten (`arXiv:2105.03246v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ehud Friedgut, Gil Kalai, and Assaf Naor, *FKN, first proof, rewritten*
(`arXiv:2105.03246v1`, 2021-05-06).

## Source & Attribution

- **Title**: FKN, first proof, rewritten
- **Authors**: Ehud Friedgut, Gil Kalai, and Assaf Naor
- **Copyright**: Copyright © 2021 Ehud Friedgut, Gil Kalai, and Assaf Naor (retained by the
  authors under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2105.03246](https://arxiv.org/abs/2105.03246)
  (`arXiv:2105.03246v1`, dated `2021-05-06`, `math.CO`; source file
  `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this formalization are provided as-is,
  without warranties of any kind; see Section 5 of
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2105_03246.lean`,
  `Papers/arxiv_2105_03246/Defs.lean`, `Papers/arxiv_2105_03246/BalancedExtension.lean`,
  `Papers/arxiv_2105_03246/BalancedBounds.lean`, `Papers/arxiv_2105_03246/MainTheorem.lean`) and
  accompanying notes (`README.md`) are an AI-generated formalization adapted from the
  source preprint above by translating and formalizing its mathematical definitions, theorem
  statements, and proofs into Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope & Results

This formalization covers all definitions, reductions, cited external theorem instantiations, and
main results in `main.tex`, with all paper declarations isolated
inside `namespace Papers.arxiv_2105_03246` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero megatheorem axioms, and zero unproven
conjecture hypotheses:

- **Sharp $L^1$ Khintchine inequality of König, Schütt, and Tomczak-Jaegermann (1999)**:
  proved unconditionally under standard Lean axioms in
  `PaperLib.Analysis.BanachLocalTheory.KoenigSchuettTomczak` (with Fourier–cosine integral
  identities and small-coordinate tail estimates in
  `PaperLib.Analysis.BanachLocalTheory.KoenigSchuettFourier`), via Fourier–cosine integral
  representations, fourth/sixth-order Gaussian comparisons, oscillatory integration by parts,
  multi-factor Hölder tail bounds, and real-space conditioning for large coordinates.
- **Explicit FKN constants**:
  - Unconditional non-strict formulation
    (`Papers.arxiv_2105_03246.friedgut_kalai_naor_zero_one`,
    `Papers.arxiv_2105_03246.IsZeroOneValued.fkn_trichotomy`): `K' = K = 12`.
  - Strict-inequality formulation when `0 < δ`
    (`Papers.arxiv_2105_03246.friedgut_kalai_naor_zero_one_strict_of_pos`,
    `Papers.arxiv_2105_03246.IsZeroOneValued.fkn_trichotomy_strict_of_pos`): `K' = 13`, `K = 12`.
- **Statement boundary at `δ = 0`**: In Theorem `` (`main.tex:105–114`,
  `arXiv:2105.03246v1`), the first two disjuncts are written with strict inequalities `p < K' δ`
  and `p > 1 - K' δ`, which fail at `δ = 0` for constant functions `f ≡ 0` (`p = 0`) and
  `f ≡ 1` (`p = 1`); see `## Formalization Notes` below.

## Formalization Notes

All line and label references below refer to `main.tex`
(`arXiv:2105.03246v1`, 2021-05-06).

1. **Strict inequalities at `δ = 0` in Theorem `` (`main.tex:105–114`)**:
   For `f : {0, 1}^n → {0, 1}` with `p = ‖f‖_2^2` and `δ = ∑_{|S| > 1} f̂(S)^2`, the source
   writes strict inequalities `p < K' δ` and `p > 1 - K' δ` in the first two disjuncts. When
   `δ = 0`, constant `f ≡ 0` (`p = 0`) and `f ≡ 1` (`p = 1`) satisfy `IsZeroOneValued f` and
   `δ = 0`, while for every `K', K ∈ ℝ` both `0 < K' · 0` and `0 > 1 - K' · 0` are false (and
   `‖0 - x_i‖_2^2 = ‖0 - (1 - x_i)‖_2^2 = 1 / 2 > K · 0`, and symmetrically for `f ≡ 1`).
   - **Counterexamples**: `Papers.arxiv_2105_03246.not_fkn_strict_constant_bound_zero` and
     `Papers.arxiv_2105_03246.not_friedgut_kalai_naor_strict_unconditional`
     (`Papers/arxiv_2105_03246/BalancedBounds.lean`) disprove the literal unconditional
     strict-inequality statement under standard Lean axioms.
   - **Sharp repairs**:
     - Unconditional non-strict bounds (`K' = K = 12`):
       `Papers.arxiv_2105_03246.IsZeroOneValued.fkn_trichotomy_fin`,
       `Papers.arxiv_2105_03246.IsZeroOneValued.fkn_trichotomy`, and
       `Papers.arxiv_2105_03246.friedgut_kalai_naor_zero_one` establish `p ≤ K' δ` and
       `1 - K' δ ≤ p` for all `n : ℕ` and all `{0, 1}`-valued functions without assuming `0 < δ`.
     - Strict bounds when `0 < δ` (`K' = 13`, `K = 12`):
       `Papers.arxiv_2105_03246.IsZeroOneValued.fkn_trichotomy_strict_of_pos` and
       `Papers.arxiv_2105_03246.friedgut_kalai_naor_zero_one_strict_of_pos` recover `p < K' δ`
       and `1 - K' δ < p` whenever `0 < δ`.

2. **Proof-text boundary conditions**:
   - **Normalization threshold `δ < 1 / 4` (`main.tex:153–156`)**: In the balanced case
     `p = 1 / 2`, normalizing `h = f^{=1} / ‖f^{=1}‖_2` requires `‖f^{=1}‖_2 = √(1 / 4 - δ) > 0`,
     i.e., `δ < 1 / 4`. Two-bit parity on `Fin 2 → Bool` attains `p = 1 / 2`, `δ = 1 / 4`, and
     `f^{=1} = 0` (`Papers.arxiv_2105_03246.exists_balanced_highDegreeFourierWeight_eq_quarter_fin_two`).
     `Papers.arxiv_2105_03246.IsZeroOneValued.exists_sub_coordBit_or_antiCoordBit_le_of_balanced`
     handles `1 / 20 ≤ δ` directly from `min (‖f - x_i‖_2^2) (‖f - (1 - x_i)‖_2^2) = 1 / 2 - |f̂({i})|`
     without normalizing, and applies the normalized KST argument when `δ < 1 / 20 < 1 / 4`.
   - **Strict versus non-strict KST inequality at `δ = 0` (`main.tex:175`)**: At `δ = 0` (such as
     `coordBit 0` on `Fin 2 → Bool`, verified in
     `Papers.arxiv_2105_03246.coordBit_fin_two_witness`), the KST quotient gives
     `(1 - √(2 / π) - 4 δ) / (1 - √(2 / π)) = 1 = 1 - 20 δ`, so `> 1 - 20 δ` holds for
     `0 < δ` and `≥ 1 - 20 δ` holds for all `0 ≤ δ < 1 / 4`. Both forms are proved in
     `Papers.arxiv_2105_03246.IsZeroOneValued.exists_isMax_fourierCoeff_fknNormalizedLinear`.

## Source-to-Module Mapping

| Source section / label (`main.tex`) | Lean module | Main declarations |
| :--- | :--- | :--- |
| `{0, 1}` functions, dictators, Fourier tail (lines 105–114) | `Papers.arxiv_2105_03246.Defs` | `Papers.arxiv_2105_03246.IsZeroOneValued`, `Papers.arxiv_2105_03246.coordBit`, `Papers.arxiv_2105_03246.antiCoordBit`, `Papers.arxiv_2105_03246.highDegreeFourierWeight`, `Papers.arxiv_2105_03246.fourierCoeff_empty_sq_add_sum_singleton_add_highDegreeFourierWeight` |
| Symmetrization / balancing extension (lines 116–121) | `Papers.arxiv_2105_03246.BalancedExtension` | `Papers.arxiv_2105_03246.fknBalancedExt`, `Papers.arxiv_2105_03246.cubeExpect_fknBalancedExt`, `Papers.arxiv_2105_03246.highDegreeFourierWeight_fknBalancedExt`, `Papers.arxiv_2105_03246.cubeLpNorm_two_sq_or_exists_sub_coordBit_le`, `Papers.arxiv_2105_03246.IsZeroOneValued.one_sub_cubeLpNorm_two_sq_or_exists_sub_antiCoordBit_le` |
| Antipodal $L^1$–$L^2$ degree-one estimates & `δ = 0` counterexample (lines 105–114, 122–157) | `Papers.arxiv_2105_03246.BalancedBounds` | `Papers.arxiv_2105_03246.fourierLevelProj_one_antipodal`, `Papers.arxiv_2105_03246.IsZeroOneValued.cubeLpNorm_two_fourierLevelProj_one_sq`, `Papers.arxiv_2105_03246.IsZeroOneValued.half_sub_two_mul_le_cubeLpNorm_one_fourierLevelProj_one`, `Papers.arxiv_2105_03246.fknNormalizedLinear`, `Papers.arxiv_2105_03246.IsZeroOneValued.one_sub_four_mul_le_cubeLpNorm_one_fknNormalizedLinear`, `Papers.arxiv_2105_03246.not_fkn_strict_constant_bound_zero`, `Papers.arxiv_2105_03246.not_friedgut_kalai_naor_strict_unconditional` |
| KST $L^1$ Khintchine inequality (``, ``, lines 158–172) | `PaperLib.Analysis.BanachLocalTheory.KoenigSchuettTomczak`, `Papers.arxiv_2105_03246.MainTheorem` | `TauCeti.koenig_schuett_tomczak_jaegermann`, `BooleanFunction.koenig_schuett_tomczak_jaegermann_cube_fin`, `Papers.arxiv_2105_03246.fkn_koenig_schuett_tomczak_exists`, `Papers.arxiv_2105_03246.fkn_koenig_schuett_tomczak_fin` |
| Normalized degree-one KST bound (lines 158–176) | `Papers.arxiv_2105_03246.MainTheorem` | `Papers.arxiv_2105_03246.IsZeroOneValued.exists_isMax_fourierCoeff_fknNormalizedLinear` |
| Balanced & general FKN theorem (``, lines 105–121, 158–176) | `Papers.arxiv_2105_03246.MainTheorem` | `Papers.arxiv_2105_03246.IsZeroOneValued.exists_sub_coordBit_or_antiCoordBit_le_of_balanced`, `Papers.arxiv_2105_03246.IsZeroOneValued.fkn_trichotomy_fin`, `Papers.arxiv_2105_03246.IsZeroOneValued.fkn_trichotomy`, `Papers.arxiv_2105_03246.friedgut_kalai_naor_zero_one`, `Papers.arxiv_2105_03246.IsZeroOneValued.fkn_trichotomy_strict_of_pos`, `Papers.arxiv_2105_03246.friedgut_kalai_naor_zero_one_strict_of_pos` |
| Non-vacuity and sharpness witnesses | `Papers.arxiv_2105_03246.BalancedBounds`, `Papers.arxiv_2105_03246.MainTheorem` | `Papers.arxiv_2105_03246.majThreeZeroOne_witness`, `Papers.arxiv_2105_03246.majThreeZeroOne_satisfies_fkn_strict`, `Papers.arxiv_2105_03246.fkn_trichotomy_fin_zero_dim_witness`, `Papers.arxiv_2105_03246.coordBit_fin_two_witness`, `Papers.arxiv_2105_03246.koenig_schuett_tomczak_fin_two_witness`, `Papers.arxiv_2105_03246.exists_balanced_highDegreeFourierWeight_eq_quarter_fin_two` |
| Public umbrella export | `Papers.arxiv_2105_03246` | Re-exports `Defs`, `BalancedExtension`, `BalancedBounds`, and `MainTheorem` |
