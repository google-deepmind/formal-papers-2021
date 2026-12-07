# Approximate Membership Query Filters with a False Positive Free Set (`arXiv:2111.06856`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the theoretical definitions, space lower bounds, XOR probing
filter constructions, probabilistic guarantees, memory analyses, parameter optimization theorems,
and tightness bounds from Reviriego, Sánchez-Macián, Walzer, and Dillinger, *"Approximate
Membership Query Filters with a False Positive Free Set"* (`arXiv:2111.06856`).

## Source & Attribution

- **Title**: *Approximate Membership Query Filters with a False Positive Free Set*
- **Author(s)**: Pedro Reviriego, Alfonso Sánchez-Macián, Stefan Walzer, Peter C. Dillinger
- **Copyright**: Copyright © 2021 Pedro Reviriego, Alfonso Sánchez-Macián, Stefan Walzer, Peter C. Dillinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.06856 (`arXiv:2111.06856v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lower bounds, filter constructions, exact and expected probabilistic
guarantees, memory cost formulas, optimal parameter selections, cross-construction comparisons,
constant-factor tightness bounds, and Section 3.8 optimizations from Sections 2.3 and 3.1–3.8 of
`main.tex` are proved unconditionally under standard Lean axioms in
`namespace Papers.arxiv_2111_06856`.

Sections 4 (*Evaluation*) and 5 (*Case studies*) report empirical Java simulation benchmarks and
application dataset experiments rather than mathematical theorems, and are therefore outside the
formal proof scope.

## Module Overview & Source Correspondence

All public declarations live in `namespace Papers.arxiv_2111_06856`, re-exported via
`Papers/arxiv_2111_06856.lean`, and build on canonical `Mathlib`, `Cslib` (`Cslib.BitString`,
`Cslib.Probability.PMF.uniformOfFintype`, `Cslib.DataStructure.ApproximateMembership.spec`), and
`CslibFrontier` (`CslibFrontier.Foundations.Data.BitString.Basic`,
`CslibFrontier.Probability.PMF.{Event,Uniform}`) carriers.

| Source section (`main.tex`) | Module | Key Lean declarations (`Papers.arxiv_2111_06856.*`) |
| :--- | :--- | :--- |
| §2.3 XOR probing filters (`154–160`) | `Defs.lean` | `xorEval`, `xorQuery`, `PeelingOrder`, `buildFromPeeling`, `xorEval_buildFromPeeling`, `exists_peelingOrder_of_injOn` |
| §3.1 FPFS filter specification & special cases (`197–207`) | `Defs.lean` | `FPFSFilter`, `CombFPFSFilter`, `FPFSFilter.exact_of_fpp_zero`, `FPFSFilter.exact_of_cover`, `FPFSFilter.toStaticQuerySpec` |
| §3.2 Combinatorial reduction & counting (`208–217`) | `SpaceLowerBound.lean` | `fpfsFilter_exists_combFPFSFilter`, `inputCount`, `stateCoverage`, `card_validInputs_eq`, `card_compatibleInputs_eq`, `fpfsFilter_pigeonhole_bound` |
| §3.2 Exact asymptotics & Eq. (`eq:lower-bound`) (`217–233`) | `SpaceLowerBound.lean` | `abs_log2_inputCount_div_coverage_sub_le`, `tendsto_log2_inputCount_div_coverage_sub`, `optApproxLowerBound_le`, `optApproxLowerBound_regime_small_t`, `optApproxLowerBound_regime_large_t`, `fpfsFilter_space_lower_bound_explicit`, `fpfsFilter_space_lower_bound_asymptotic` |
| §3.4 Naive construction (`275–296`) | `Constructions.lean` | `naiveBuildTable`, `naiveQuery`, `naive_no_false_negatives`, `naive_false_positive_free`, `naive_fpp_eq`, `naiveFPFSFilter` |
| §3.5 Two Filters (TF) construction (`298–343`) | `Constructions.lean` | `tfResidualSet`, `tfBuildTables`, `tfQuery`, `tf_no_false_negatives`, `tf_false_positive_free`, `tf_expected_residual_card`, `tf_fpp_eq`, `tfFPFSFilter` |
| §3.6 Integrated Filters (IF) construction (`344–420`) | `Constructions.lean` | `ifSubfilterKeySet`, `ifBuildTable`, `ifQuery`, `if_no_false_negatives`, `if_false_positive_free`, `if_fpp_eq`, `if_expected_subfilter_card`, `ifFPFSFilter` |
| §3.8 Hybrid TF/IF & Generalized IF (`461–471`) | `Constructions.lean` | `hybridBuildTables`, `hybridQuery`, `hybrid_correct`, `genIFBuildTable`, `genIFQuery`, `genIF_correct`, `genIF_load_conservation`, `genIF_reduced_fpp`, `nondegenerate_fpfs_witness` |
| §3.4–3.6 TF & IF memory formulas and optimal `a`, `c` (`291–419`) | `MemoryAnalysis.lean` | `memNaive`, `memTF`, `memIF1`, `memIFGeneral`, `cMin`, `ifExtraBits`, `optATF`, `optAIF`, `memTF_initial_lt_memNaive`, `memTF_optATF_le`, `memIF1_diff_mono`, `memIF1_greedy_optimal`, `cMin_minimal_le`, `cMin_after_optAIF_eq_two`, `ifExtraBits_optAIF_le`, `if_worked_example_3_6` |
| §3.7 Cross-construction comparisons & tightness (`232, 424–440`) | `MemoryAnalysis.lean` | `memTF_le_memIF1`, `memTF_le_memIFcMin`, `memTF_opt_le_both_IF`, `memIF1_lt_memIF2_small_T`, `memIF2_lt_memIF1_large_T`, `memTF_opt_le_two_mul_lower_bound`, `memIF_opt_le_two_mul_lower_bound` |
| Minor boundary & arithmetic notes (`316, 375–380, 415`) | `FormalizationNotes.lean` | `tf_strict_ineq_boundary_witness`, `cMin_strict_ineq_boundary_witness`, `if_example_1_8_bits_witness`, `if_example_1_8_concrete_witness` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2111.06856`), three minor
boundary/arithmetic points were recorded with compiling witnesses under standard Lean axioms and
repaired sharp statements:

1. **Two Filters residual threshold at power-of-two boundaries (`main.tex:316`, `arXiv:2111.06856`)**:
   In Section 3.5, when $t / 2^{r-1} > 2 s$, the text writes that adding
   $a = \lceil \log_2(t / (2^{r-1} s)) \rceil - 1$ bits to Filter 1 ensures
   $t / 2^{r+a-1} < 2 s$. Whenever $t / (2^{r-1} s)$ is a power of two $\ge 4$ (for example,
   $s = 100$, $r = 4$, $t = 3200$, satisfying all standing assumptions), this choice gives equality
   $t / 2^{r+a-1} = 2 s$ rather than strict inequality, while both $a$ and $a + 1$ achieve the exact
   global minimum memory. This boundary case is witnessed by
   `Papers.arxiv_2111_06856.tf_strict_ineq_boundary_witness`, and the sharp bound
   $t / 2^{r+a-1} \le 2 s$ together with global optimality of `optATF` are proved in
   `Papers.arxiv_2111_06856.tf_residual_bounds_optATF` and
   `Papers.arxiv_2111_06856.memTF_optATF_le`.

2. **Integrated Filter `c_min` non-strict load threshold (`main.tex:375–380`, Eq. `eqfmin`, `arXiv:2111.06856`)**:
   In Section 3.6, Eq. (`eqfmin`) defines $c_{\min} = 1 + \lceil t / (s \cdot 2^{r-1}) \rceil$ to
   ensure $(s + f) / c < s$. Whenever $t / (s \cdot 2^{r-1})$ is a positive integer (for example,
   $s = 100$, $r = 4$, $t = 800$), $c_{\min}$ attains exact equality $(s + f) / c_{\min} = s$. This
   boundary case is witnessed by `Papers.arxiv_2111_06856.cMin_strict_ineq_boundary_witness`, and
   the exact threshold equivalence $(s + t / 2^{r+a-1}) / c \le s \iff c_{\min} \le c$ is proved in
   `Papers.arxiv_2111_06856.cMin_minimal_le`.

3. **Integrated Filter `1.8` worked example bit count (`main.tex:415`, Eq. `eqra`, `arXiv:2111.06856`)**:
   In Section 3.6, the prose example at $t / (s \cdot 2^{r-1}) = 1.8$ states that $a = 0$ and
   $a = 1$ tie at four bits in Eq. (`eqra`). Evaluating $a + 1 + \lceil t / (s \cdot 2^{r+a-1}) \rceil$
   gives $0 + 1 + \lceil 1.8 \rceil = 3$ for $a = 0$ ($c_{\min} = 3$) and
   $1 + 1 + \lceil 0.9 \rceil = 3$ for $a = 1$ ($c_{\min} = 2$): both choices tie at three bits
   (with strictly lower FPP at $a = 1$, confirming the conclusion of the example). This is verified
   universally and concretely ($s = 100$, $t = 1440$, $r = 4$) by
   `Papers.arxiv_2111_06856.if_example_1_8_bits_witness` and
   `Papers.arxiv_2111_06856.if_example_1_8_concrete_witness`.
