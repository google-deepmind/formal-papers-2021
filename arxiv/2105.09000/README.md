# Formalization of `arXiv:2105.09000v1` (*Continuants with Equal Values, a Combinatorial Approach*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Continuants with equal values, a combinatorial approach*
- **Authors**: Gerhard Ramharter, Luca Q. Zamboni
- **arXiv Version**: [`arXiv:2105.09000v1`](https://arxiv.org/abs/2105.09000) (`math.CO`, `2021-05-19`; source in `main.tex`)
- **Umbrella Module**: `Papers.arxiv_2105_09000` ([`Papers/arxiv_2105_09000.lean`](Papers/arxiv_2105_09000/))

## Formalization Notes

# Source Notes and Errata for `arXiv:2105.09000v1`

Source preprint: Gerhard Ramharter and Luca Q. Zamboni, *"Continuants with equal values, a combinatorial approach"*, `arXiv:2105.09000v1` (`main.tex`).

### Boundary Equality in Equation `(1)` (``)

1. **Source location**: `main.tex` (`arXiv:2105.09000v1`), Preliminaries, line 115, ``.
2. **Mathematical explanation**: Under the paper's standing assumptions `n ≥ 2`, `w_i ∈ ℕ_{≥ 1}`, and `j ∈ {1, …, n - 1}`, Perron's identity `W_{1, n} = W_{1, j} W_{j + 1, n} + W_{1, j - 1} W_{j + 2, n}` yields `W_{1, n} ≤ 2 W_{1, j} W_{j + 1, n}`. Strict inequality `<` fails in the unique boundary case `w = (1, 1)` (`n = 2`, `j = 1`), where `W_{1, 0} = W_{3, 2} = 1`, `W_{1, 1} = W_{2, 2} = 1`, and `W_{1, 2} = K(1, 1) = 2 = 2 · K(1) · K(1)`. Every word with `n ≥ 3` or `w ≠ (1, 1)` satisfies the strict inequality, and all subsequent upper bounds in the paper remain unaffected because the resulting factor `2^{2s - 1}` on line 186 is strictly bounded by `2^{2s}`.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2105_09000.counterexample_ineq1` in [`Preliminaries.lean`](Papers/arxiv_2105_09000/Preliminaries.lean): explicitly exhibits `w = [1, 1]` (`2 ≤ w.length`, `∀ x ∈ w, 1 ≤ x`, `j = 1`) refuting `K(w) < 2 * K(subword w 1 j) * K(subword w (j + 1) w.length)`.
4. **Amended statements**:
   - `Papers.arxiv_2105_09000.perron_continuant_le_two_mul` (unconditional non-strict bound `≤`),
   - `Papers.arxiv_2105_09000.perron_continuant_eq_two_mul_iff` (exact equality characterization `w = [1, 1]`), and
   - `Papers.arxiv_2105_09000.perron_continuant_lt_two_mul` (sharp strict inequality `<` under `3 ≤ w.length ∨ w ≠ [1, 1]`) in [`Preliminaries.lean`](Papers/arxiv_2105_09000/Preliminaries.lean).

- **Parameter range `t ≤ l` (lines 80 and 247)**: The main theorem `Papers.arxiv_2105_09000.main_theorem_lacunary` and the monotonicity/convergence analysis of `fAux t l` hold for all `0 ≤ t ≤ l`, slightly generalizing the paper's stated `1 ≤ t ≤ l` and `l - t ≥ 1` (which also aligns with the `b₁ = t = l = 1` full-alphabet specialization on line 86).
- **Limit notation `\lim_{m → ∞}` (lines 239 and 257)**: The asymptotic lower bound written with `\lim_{m → ∞}` is formalized via `Filter.liminf` (`Papers.arxiv_2105_09000.HVal_le_liminf_abelianRevClass_div_distinctContinuantCount_rpow`).
- **Editorial notation on line 289**: `m_2 > m_1(s')` denotes `m_2 > m_1` (the preceding block multiplicity `m_1` chosen as a function of `s'`).

## Source & Attribution

- **Source Work**: Gerhard Ramharter and Luca Q. Zamboni, *"Continuants with equal values, a combinatorial approach"*, [`arXiv:2105.09000v1`](https://arxiv.org/abs/2105.09000) (`2021-05-19`, source files in the source archive).
- **Copyright**: Copyright © 2021 Gerhard Ramharter and Luca Q. Zamboni (retained by the original authors/copyright holders under the source license; no separate copyright line appears in `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (full legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Both the source preprint and this adapted Lean 4 formalization are provided without warranties or representations of any kind (see Section 5 of the [`CC BY 4.0 legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2105_09000.lean` and `Papers/arxiv_2105_09000/*.lean`) and companion documentation (`README.md`) are an AI-generated adapted work created from the source preprint by translating its definitions, asymptotic estimates, combinatorial proofs, and theorems into Lean 4, including one boundary-equality clarification for equation `(1)` documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with Gerhard Ramharter, Luca Q. Zamboni, or any copyright holder is implied.

## Scope

This formalization is verified in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s. It formalizes every mathematical definition, combinatorial lemma, Stirling estimate, theorem, full-alphabet specialization, infinite-alphabet corollary, and open-conjecture predicate in `arXiv:2105.09000v1`.

- **Reused general mathematical infrastructure**:
  - `Mathlib` (Robbins–Stirling factorial bounds, multinomial coefficients, filters, real asymptotics).
  - `PaperLib.LinearAlgebra.Determinant.UpperHessenberg` (tridiagonal continuant determinant representation).
  - `PaperLib.Analysis.SpecialFunctions.StirlingBinet` (two-sided Robbins–Stirling estimates).
  - `PaperLib.Algebra.ContinuedFractions.Extremal` (subword-reversal matrix calculus, Ramharter's 1983 extremal continuants theorem `continuant_le_continuant_ramharterMaxWord`, uniqueness up to reversal `eq_ramharterMaxWord_or_reverse_of_continuant_eq`, and sub-multiset bounds).
  - `PaperLib.Algebra.ContinuedFractions.Multiplicity` (reversal quotient `GenContFract.RevClass`, Abelian reversal class `GenContFract.abelianRevClass`, continuant multiplicity `GenContFract.continuantMultiplicity`, distinct-value count `GenContFract.distinctContinuantCount`, pigeonhole criterion `exists_perm_lt_continuantMultiplicity_of_mul_lt`, and the open conjecture predicate `GenContFract.ExactContinuantMultiplicityConjecture`).
- **Boundary clarification (``)**: Equation `(1)` on line 115 of `main.tex` holds as a non-strict inequality `≤` everywhere and strictly `<` away from the single boundary case `w = [1, 1]`, as documented with a compiling counterexample and sharp characterization in `## Formalization Notes`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The concluding open conjecture (`main.tex` lines 308–309) is represented strictly as a `Prop` predicate (`GenContFract.ExactContinuantMultiplicityConjecture`, proved equivalent to its `Finset ℕ` form in `Papers.arxiv_2105_09000.exactContinuantMultiplicityConjecture_iff_finset`) rather than asserted as an axiom.

## Module Inventory

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`Papers.arxiv_2105_09000`](Papers/arxiv_2105_09000/) | 102 | Umbrella module re-exporting paper results and underlying CF multiplicity/extremal modules |
| [`StirlingAsymptotics.lean`](Papers/arxiv_2105_09000/StirlingAsymptotics.lean) | 598 | Explicit `12 / 11` Robbins–Stirling bounds, thresholds `m0Threshold` and `s0Threshold`, `fAux`, growth factor `HVal`, and factorial-ratio `liminf` bounds |
| [`Preliminaries.lean`](Papers/arxiv_2105_09000/Preliminaries.lean) | 795 | Matrix/CF continuant identities, subwords, Perron splitting & `` boundary analysis, `genFib`, lacunary alphabets `lacunaryFinset`, `equipartitionWord`, `maxContinuant` (``, ``), ``, ``, `` |
| [`UnboundedMultiplicity.lean`](Papers/arxiv_2105_09000/UnboundedMultiplicity.lean) | 656 | Equipartition Parikh counts, alphabet distinctness, `IsAdmissibleAlphabet` (``), `` and `liminf` on `abelianRevClass`, inductive sequence construction, main theorems, `Finset ℕ` conjecture equivalence, and non-vacuity witnesses |

## Source-to-Lean Correspondence

| Source Location (`main.tex`) | Mathematical Content | Lean Declarations |
|:--- |:--- |:--- |
| Abstract & Introduction (L36–37, L53–58, L71–74) | Regular CF denominators, reversal identification `K(w) = K(\bar{w})`, Abelian classes, multiplicity `μ(w)`, infinite lacunary alphabets | `GenContFract.RevClass`, `GenContFract.abelianRevClass`, `GenContFract.continuantMultiplicity`, `Papers.arxiv_2105_09000.infinite_lacunaryAlphabets_unbounded_multiplicity`, `Papers.arxiv_2105_09000.infinite_strictlyLacunaryAlphabets_unbounded_multiplicity` |
| Theorem (L77–84) | Unbounded multiplicity `μ(w_k) → ∞` over lacunary `{b₁ < ⋯ < bₜ < l + 1 < ⋯ < s}` for large `s` | `Papers.arxiv_2105_09000.main_theorem_lacunary` |
| Full-alphabet remark (L86) | Specialization `b₁ = t = l = 1` giving `{1 < ⋯ < s}` | `Papers.arxiv_2105_09000.lacunaryFinset_at_one`, `Papers.arxiv_2105_09000.equipartitionWord_eq_fullAlphabetWord_at_one`, `Papers.arxiv_2105_09000.main_theorem_full_alphabet` |
| Preliminaries (L91–105) | Tridiagonal matrix determinant and recursive evaluation of `K(w)` | `Papers.arxiv_2105_09000.continuantTridiagMatrix_det`, `Papers.arxiv_2105_09000.continuant_eq_ofSimpList_dens`, `Papers.arxiv_2105_09000.convs_ofSimpList_zero_cons`, `Papers.arxiv_2105_09000.continuant_subword_one_right_rec` |
| Preliminaries (L106–116, ``) | Subwords `w_{k, m}`, Perron's splitting formula, sharp factor-`2` bound & `[1, 1]` boundary equality | `Papers.arxiv_2105_09000.subword`, `Papers.arxiv_2105_09000.perron_continuant_split`, `Papers.arxiv_2105_09000.counterexample_ineq1`, `Papers.arxiv_2105_09000.perron_continuant_le_two_mul`, `Papers.arxiv_2105_09000.perron_continuant_eq_two_mul_iff`, `Papers.arxiv_2105_09000.perron_continuant_lt_two_mul` |
| Preliminaries (L118–136, ``) | Abelian reversal-class lower bound `n! / (2 ∏ pᵢ!) ≤ N(A, p)` and Ramharter's maximizing arrangement `W_max` | `Papers.arxiv_2105_09000.card_abelianRevClass_flatMap_replicate_ge`, `Papers.arxiv_2105_09000.maxContinuant_flatMap_replicate_eq`, `Papers.arxiv_2105_09000.revContinuant_eq_maxContinuant_flatMap_replicate_iff` |
| Proof (L141–164) | Equipartitioned words and generalized Fibonacci bound `Q_{r, j - 1} < (r + 1)^j` | `Papers.arxiv_2105_09000.equipartitionWord`, `Papers.arxiv_2105_09000.equipartitionWord_count`, `Papers.arxiv_2105_09000.genFib`, `Papers.arxiv_2105_09000.genFib_lt_succ_pow` |
| Proof (L165–195, ``, ``) | Monotonicity `P(A, p) ≤ W_max(A, p) ≤ W_max(A', p')`, full-alphabet maximizer ``, factorial upper bound `` | `Papers.arxiv_2105_09000.distinctContinuantCount_le_max_continuant`, `Papers.arxiv_2105_09000.max_continuant_lacunary_le_full`, `Papers.arxiv_2105_09000.maxContinuant_fullAlphabetWord_eq`, `Papers.arxiv_2105_09000.max_continuant_full_lt`, `Papers.arxiv_2105_09000.distinctContinuantCount_lt_ineq4` |
| Proof (L198–211, ``, ``) | Threshold `m₀(s)`, absorbed upper bound ``, and equipartition lower bound `` | `Papers.arxiv_2105_09000.m0Threshold`, `Papers.arxiv_2105_09000.distinctContinuantCount_lt_ineq5`, `Papers.arxiv_2105_09000.card_abelianRevClass_equipartitionWord_ge` |
| Proof (L218–260) | Explicit `12 / 11` Stirling bounds, auxiliary sequence `f(t, l, s)` (`fAux`), `s₀` (`s0Threshold`), growth base `H(t, l, s)` (`HVal`), `liminf` estimate | `Papers.arxiv_2105_09000.factorial_lt_twelve_div_eleven_stirling`, `Papers.arxiv_2105_09000.stirling_lt_factorial_mul_rpow`, `Papers.arxiv_2105_09000.two_mul_factorial_pow_rpow_lt`, `Papers.arxiv_2105_09000.rpow_distinctContinuantCount_lt`, `Papers.arxiv_2105_09000.fAux`, `Papers.arxiv_2105_09000.strictMonoOn_fAux`, `Papers.arxiv_2105_09000.tendsto_fAux`, `Papers.arxiv_2105_09000.s0Threshold`, `Papers.arxiv_2105_09000.HVal`, `Papers.arxiv_2105_09000.HVal_le_liminf_abelianRevClass_div_distinctContinuantCount_rpow` |
| Proof (L262–298, ``, ``) | Admissibility `H(t, l, s') > 1` (``), asymptotic ratio `N / P > H^m` (``), and inductive sequence `w_k` | `Papers.arxiv_2105_09000.IsAdmissibleAlphabet`, `Papers.arxiv_2105_09000.exists_threshold_isAdmissibleAlphabet`, `Papers.arxiv_2105_09000.eventually_HVal_pow_lt_abelianRevClass_div_distinctContinuantCount`, `Papers.arxiv_2105_09000.exists_word_lt_continuantMultiplicity_of_isAdmissibleAlphabet`, `Papers.arxiv_2105_09000.exists_word_seq_tendsto_continuantMultiplicity_of_isAdmissibleAlphabet` |
| Conjecture (L308–309) | Exact continuant multiplicity conjecture over finite alphabets `A ⊆ ℕ_{≥ 1}` (`lvert A \rvert ≥ 2`) | `GenContFract.ExactContinuantMultiplicityConjecture`, `Papers.arxiv_2105_09000.exactContinuantMultiplicityConjecture_iff_finset`, `Papers.arxiv_2105_09000.continuant_multiplicity_two_witness` |
