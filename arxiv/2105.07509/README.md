# Characterizing Biautomatic Groups (`arXiv:2105.07509v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aischa Amrhein, *Characterizing Biautomatic Groups* (`arXiv:2105.07509v1`). Every definition, counterexample, lemma, and theorem is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems, open conjectures, or `sorry`s.

## Source & Attribution

- **Title**: *Characterizing Biautomatic Groups*
- **Author(s)**: Aischa Amrhein
- **Copyright**: Copyright © 2021 Aischa Amrhein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07509 (`arXiv:2105.07509v1`); arXiv math.GR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes all mathematical conventions, definitions, counterexamples, lemmas, and theorems from `Characterizing_Biautomatic.tex` (`arXiv:2105.07509v1`), including:

- Core conventions and definitions (`Convention`, `de: automatic`, `de: biautomatic`, `lem: wrong`).
- The $\mathbb{Z}^2$ counterexample (`Example 4` and Figure 1 geometry) refuting Lemma 2.5.5 of Epstein et al., and the simpler $\mathbb{Z}$ counterexample (`Characterizing_Biautomatic.tex:98`).
- The bounded length-difference lemma (`lem: bounded length difference`) for finite-to-one regular languages.
- The finite-to-one characterization theorem (`thm: characterizing finite-to-one biautomatic`) and a concrete non-vacuity witness on `Multiplicative ℤ`.

## Formalization Notes

- **Inverse-language formula for the $\mathbb{Z}^2$ counterexample (`Characterizing_Biautomatic.tex:95`, `arXiv:2105.07509v1`, Example 4):**
  For $G = \mathbb{Z}^2$, $A = \{x, y, x^{-1}, y^{-1}\}$, and $L = \{x^m y^n \mid m, n \in \mathbb{Z}\}(x y x^{-1} y^{-1})^*$, the preprint writes $L^{-1} = (y x y^{-1} x^{-1})^* L$. Under formal word inversion $(a_1 \cdots a_r)^{-1} = a_r^{-1} \cdots a_1^{-1}$, inverting $x^m y^n (x y x^{-1} y^{-1})^k \in L$ reverses the $x$- and $y$-blocks to $(y x y^{-1} x^{-1})^k y^{-n} x^{-m}$, so $L^{-1}$ and $(y x y^{-1} x^{-1})^* L$ are distinct subsets of $A^*$:
  - `Papers.arxiv_2105_07509.z2_errata_counterexample` proves under standard Lean axioms and all standing assumptions of Example 4 that $y^{-1} x^{-1} \in L^{-1} \setminus (y x y^{-1} x^{-1})^* L$ and $x y \in (y x y^{-1} x^{-1})^* L \setminus L^{-1}$.
  - `Papers.arxiv_2105_07509.z2_langInv_eq` establishes the exact inverse language $L^{-1} = (y x y^{-1} x^{-1})^* \{y^n x^m \mid m, n \in \mathbb{Z}\}$.
  - This has no effect on the proof of Example 4: the separating words $w_1 = (y x y^{-1} x^{-1})^n x^n$ and $w_2 = x^n$ used on line 95 have $y$-exponent $0$, so both lie in the exact inverse language (`Papers.arxiv_2105_07509.z2Lang_not_isBiautomatic`).

## Module Map

- `Papers/arxiv_2105_07509.lean` — root entry point re-exporting all paper modules.
- [`Papers/arxiv_2105_07509/Defs.lean`](Papers/arxiv_2105_07509/Defs.lean) — group word evaluation `wordEval`, formal word reversal `wordInv` and language inverse `langInv` (preserving regularity `isRegular_langInv`), unit-speed Cayley paths `cayleyPath` on `(mulCayley A).OneComplex`, the exact path-reversal identity `cayleyPath_wordInv`, uniform path distance `uniformPathDist`, `FiniteToOne`, `IsAutomaticStructure`, `IsBiautomaticStructure`, `TwoSidedFellowTraveler`, and `EpsteinLemma255Statement`.
- [`Papers/arxiv_2105_07509/BoundedLengthDiff.lean`](Papers/arxiv_2105_07509/BoundedLengthDiff.lean) — finiteness of closed Cayley balls (`finite_mulCayley_dist_le`), DFA/fiber pumping, and the left- and right-concatenated bounded length-difference lemmas (`bounded_length_difference`, `bounded_length_difference_concat`, `bounded_length_difference_right`).
- [`Papers/arxiv_2105_07509/BiautomaticCharacterization.lean`](Papers/arxiv_2105_07509/BiautomaticCharacterization.lean) — proof of `characterizing_biautomatic` (`IsBiautomaticStructure A L ↔ TwoSidedFellowTraveler A L` for finite-to-one regular surjective languages) and a concrete non-vacuity witness `characterizing_biautomatic_int_witness` on `Multiplicative ℤ` with geodesic normal-form words `intGeodesicLang`.
- [`Papers/arxiv_2105_07509/Z2Counterexample.lean`](Papers/arxiv_2105_07509/Z2Counterexample.lean) — formalization of the $\mathbb{Z}^2$ counterexample (`Multiplicative (ℤ × ℤ)` with `z2GenSet = {x, y, x⁻¹, y⁻¹}` and `z2Lang = {x^m y^n} (x y x⁻¹ y⁻¹)*`): exact $\ell^1$ Cayley metric (`z2_mulCayley_dist_eq`), NFA regularity (`z2Lang_isRegular`), surjectivity (`z2Lang_surjective`), automaticity (`z2Lang_isAutomatic`, constant `3`), two-sided fellow-traveling (`z2Lang_twoSidedFellowTraveler`, constant `4`), failure of biautomaticity (`z2Lang_not_isBiautomatic`), refutation `epsteinLemma255Statement_false`, and the line-95 inverse-language counterexample and repair (`z2_errata_counterexample`, `z2_langInv_eq`).
- [`Papers/arxiv_2105_07509/ZCounterexample.lean`](Papers/arxiv_2105_07509/ZCounterexample.lean) — formalization of the simpler one-dimensional counterexample over `Multiplicative ℤ` (`zLang = {x^n} (x x⁻¹)*`): regularity (`zLang_isRegular`), surjectivity (`zLang_surjective`), automaticity (`zLang_isAutomatic`), two-sided fellow-traveling (`zLang_twoSidedFellowTraveler`), and failure of biautomaticity (`zLang_not_isBiautomatic`).
- Shared path-metric and word-metric infrastructure in `PaperLib.Combinatorics.SimpleGraph.OneComplex.Metric`, `PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian`, and `PaperLib.GroupTheory.GeometricGroupTheory.WordMetric`.
