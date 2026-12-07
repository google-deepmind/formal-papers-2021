# A Lower Bound for the Wilf Density, Deduced from a Result of Zhai

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Michael Hellus, Anton Rechenauer, and Rolf Waldi, *"A lower bound for
the Wilf density, deduced from a result of Zhai"* (`arXiv:2107.06752v2`).

## Source & Attribution

- **Title**: *A lower bound for the Wilf density, deduced from a result of Zhai*
- **Author(s)**: Michael Hellus, Anton Rechenauer, Rolf Waldi
- **Copyright**: Copyright © 2021 Michael Hellus, Anton Rechenauer, Rolf Waldi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.06752 (`arXiv:2107.06752v2`, submitted 2021-07-14); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, and cited prerequisite in `arXiv:2107.06752v2` is formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical numerical
semigroups `S : AddSubmonoid ℕ` (`S.IsNumericalSemigroup`). No additional axioms are assumed:
Zhai's Apéry-sum and density bound (`arXiv:1111.2779v1`, Theorem 1), Eliahou's small-conductor
theorem (`f + 1 ≤ 3 * m → d ≥ 1 / e`, *J. Eur. Math. Soc.* 20, 2018), Sylvester's `e = 2` case,
and the Fröberg–Gottlieb–Häggkvist `e = 3` case are all proved under standard Lean axioms.

## Paper-to-Lean Correspondence

| Paper Location (`arXiv:2107.06752v2`) | Mathematical Content | Lean Declarations (`Papers.arxiv_2107_06752`) |
|:--- |:--- |:--- |
| Abstract (`main.tex`, lines 47–50) | Known cases $e = 2, 3$ and quadratic bound $\frac{f + 1 - g}{f + 1} \ge \frac{2}{e^2 - e + 2}$ for $e \ge 4$ | `one_div_le_wilfDensity_of_embeddingDim_eq_two`, `one_div_le_wilfDensity_of_embeddingDim_eq_three`, `abstract_wilfDensity_lower_bound_of_four_le`, `abstract_wilfDensity_lower_bound_real_of_four_le` |
| Setup & Eq. (1) (`main.tex`, lines 53–59) | Gaps, genus $g$, Frobenius number $f$, atoms $E = S^* \setminus (S^* + S^*)$, embedding dimension $e$, multiplicity $m$, sporadic elements $L$, Wilf density $d = \frac{f + 1 - g}{f + 1}$, and Wilf's question $d \ge \frac{1}{e}$ | `isGreatest_numericalGaps_toNat_numericalFrobenius`, `minimalGenerators_eq_sdiff_pointwise_add`, `minimalGeneratingSet_sdiff_pointwise_add`, `isLeast_minimalGenerators_numericalMultiplicity`, `sInf_minimalGenerators_eq_numericalMultiplicity`, `ncard_numericalLeftElements_eq_frobenius_add_one_sub_genus`, `wilfDensity`, `wilfConjectureFor_iff_one_div_le_wilfDensity`, `wilfConjecture_iff_forall_one_div_le_wilfDensity` |
| Proposition (a) (`main.tex`, line 65 & lines 85–87) | $d > \frac{1}{6}$ for $e = 4$ and $d > \frac{1}{10}$ for $e = 5$ (via Eliahou's $f + 1 \le 3m$ bound and $d > \frac{8 - e}{6e}$ for $\frac{f + 1}{3} > m$) | `one_div_le_wilfDensity_of_frobenius_add_one_le_three_mul`, `eight_sub_div_six_mul_lt_wilfDensity_of_three_mul_lt`, `eight_sub_div_six_mul_lt_wilfDensity`, `one_sixth_lt_wilfDensity_of_embeddingDim_eq_four`, `one_tenth_lt_wilfDensity_of_embeddingDim_eq_five`, `wilfDensity_gt_of_embeddingDim_four_and_five` |
| Proposition (b) (`main.tex`, line 66 & lines 88–92) | If $e \ge 2$, then $d \ge \frac{2}{e^2 - e + 2}$ (via Eq. (2*) and Eq. (3*)) | `two_mul_frobenius_add_one_le_zhai`, `two_mul_frobenius_add_one_le_sq_sub_add_two_mul`, `two_div_sq_sub_add_two_le_wilfDensity`, `two_div_sq_sub_add_two_le_wilfDensity_of_ne_top`, `two_div_sq_sub_add_two_le_wilfDensity_real` |
| Zhai's Theorem 1, Eq. (2) (`main.tex`, lines 69–70) | If $e \ge 2$, then $d \ge \frac{1}{e} - \frac{m - 1}{f + 1} \cdot \frac{e - 2}{2e}$ | `zhai_wilfDensity_bound`, `zhai_wilfDensity_bound_of_ne_top` (re-exporting `AddSubmonoid.IsNumericalSemigroup.zhai_wilf_density_bound_rat`) |
| Lemma, Eq. (3) (`main.tex`, lines 73–81 & line 90) | Non-multiples of $m$ in $\{f + 1, \dots, f + m\}$ lie in $\bigcup_{i = 2}^e (a_i + L)$, yielding $(e - 1)(f + 1 - g) \ge m - 1$ | `conductorWindow_nonMultiples_subset_atom_shifts`, `multiplicity_sub_one_le_mul_numericalLeftCard`, `multiplicity_sub_one_le_embeddingDim_sub_one_mul_sporadic` |

## Module Structure

- `Papers/arxiv_2107_06752.lean`: top-level umbrella module.
- `Papers/arxiv_2107_06752/WilfDensityBound.lean`: Wilf density, Zhai's inequality, the atom-shift covering lemma, Proposition (a) and (b), and concrete sharpness/regime witnesses (`⟨2, 3⟩`, `⟨4, 13, 14, 15⟩`, `⟨4, 17, 18, 19⟩`, `⟨5, 16, 17, 18, 19⟩`, `⟨5, 21, 22, 23, 24⟩`).
- Supporting general numerical-semigroup modules in `PaperLib/NumberTheory/NumericalSemigroup/Wilf/`:
  - `ZhaiBound.lean`: Zhai's Apéry-sum inequality and sporadic-density bound.
  - `EliahouBound.lean`: Eliahou's small-conductor theorem (`c(S) ≤ 3 * m(S)`).
