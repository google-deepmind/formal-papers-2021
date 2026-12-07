# On Separation between the Degree of a Boolean Function and the Block Sensitivity

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Nikolay V. Proskurin, *On Separation between the Degree of a
Boolean Function and the Block Sensitivity* (`arXiv:2101.08600`).

## Source & Attribution

- **Title**: *On Separation between the Degree of a Boolean Function and the Block Sensitivity*
- **Author(s)**: Nikolay V. Proskurin
- **Copyright**: Copyright © 2021 Nikolay V. Proskurin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.08600 (`arXiv:2101.08600v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2101_08600/Defs.lean`: Standing definitions (`IsFullySensitiveAtZero`,
  `intervalSupNorm`, `polySupNorm`, `symmetrization`, `binomialBasisPoly`, `naeFunction`,
  `notAllEqualFunction`, `symExamplePoly`), iterated Rolle's theorem, and non-degenerate witnesses.
- `Papers/arxiv_2101_08600/MarkovInterlacing.lean`: Internal support module for Steps 1–2 of the
  higher-order Markov brothers' inequality (root interlacing under differentiation, bounds at
  Chebyshev extrema, and the outer region `|x| ≥ γ_{max}`).
- `Papers/arxiv_2101_08600/MarkovAlgebra.lean`: Internal support module for Step 4b of the
  higher-order Markov brothers' inequality (elementary logarithm, Stirling, and factorial
  inequalities).
- `Papers/arxiv_2101_08600/MarkovHigher.lean`: Full self-contained proof of the higher-order
  V. A. Markov brothers' inequality (`abs_eval_iterate_derivative_le_chebyshev`,
  `markov_brothers_inequality_sharp`, `markov_brothers_inequality`).
- `Papers/arxiv_2101_08600/GridBounds.lean`: Nisan–Szegedy derivative bound
  (`nisan_szegedy_deriv_degree_bound`), Ehlich–Zeller quadratic-step bound (`ehlich_zeller_bound`),
  Theorem `\ref{approach}` (`exact_derivative_ratio_bound`), and
  Lemma `\ref{approxiamte_derivative_bound}` (`approx_derivative_ratio_bound`).
- `Papers/arxiv_2101_08600/ExactDegree.lean`: Minsky–Papert symmetrization
  (`symmetrization_lemma`, `symmetrization_binomial_repr`), Nisan–Szegedy reduction
  (`exists_fullySensitiveAtZero_reduction`), Lemmas `\ref{c3_bound}` and `\ref{sum_bound}`,
  repaired Theorems `\ref{warm-up}` and `\ref{main}`, repaired Corollaries 1 and 2, and compiling
  counterexamples for the unguarded `bs(f) = 1` boundary case.
- `Papers/arxiv_2101_08600/ApproxDegree.lean`: Unconditional approximate-degree bound
  `deg_{1/3}(f)² ≥ √(6 / 101) * bs(f)` (`approxDegree_sq_ge_sqrt_six_div_101_mul_blockSensitivity`)
  and Chebyshev upper bound for `NAE_n` (`exists_nae_approx_poly`, `nae_approxDegree_upper_bound`,
  `notAllEqual_approxDegree_upper_bound`).
- `Papers/arxiv_2101_08600/SmallDegreeTen.lean`: Section 5.1 interpolation bound and degree-free
  uniqueness (`fourth_derivative_lower_bound`, `fourth_derivative_eq_one_sixth_iff`), Section 5.2
  exact rational uniqueness proof for `n = 10` and `deg(f) ≤ 4`
  (`unique_symmetrization_deg_le_four_ten`), and realizability witness for `symExamplePoly`
  (`symExamplePoly_choose_mul_nat`, `exists_fullySensitiveAtZero_ten_symmetrization_eq`).
- `Papers/arxiv_2101_08600.lean`: Package re-export module.

## Upstream Declarations Reused

This formalization builds directly on canonical Boolean-function, query-complexity, and polynomial
definitions and theorems in `Mathlib`, `Cslib`, and `CslibFrontier`:

- `Cslib.BooleanFunction`, `Cslib.BitString.sensitivityAt`, `Cslib.BitString.sensitivity`,
  `Cslib.QueryComplexity.blockSensitivityAt`, `Cslib.QueryComplexity.blockSensitivity`
- `Cslib.QueryComplexity.degree`, `Cslib.QueryComplexity.approxDegree`,
  `Cslib.DecisionTree.complexity`
- `Cslib.BitString.lowDegree`, `Cslib.BitString.layerAverage`,
  `Cslib.BitString.exists_natDegree_le_eval_eq_layerAverage`,
  `Cslib.BitString.eval_weight_mem_lowDegree`, `Cslib.BitString.comp_mem_lowDegree`
- `Cslib.QueryComplexity.degree_le_sensitivity_sq` (Huang),
  `Cslib.DecisionTree.complexity_le_degree_mul_blockSensitivity` (Midrijanis),
  `Cslib.DecisionTree.complexity_le_blockSensitivity_pow_three`
- `Polynomial.abs_eval_derivative_le_sq_mul` and
  `Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative` (`CslibFrontier`)
- `Polynomial.Chebyshev.T`, `Polynomial.Chebyshev.U`,
  `Polynomial.Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eq_poly_in_T`,
  `Polynomial.Chebyshev.iterate_derivative_T_eval_one_eq_div`,
  `Polynomial.Chebyshev.T_iterate_derivative_mem_span_T`,
  `Polynomial.Chebyshev.abs_iterate_derivative_T_real_le`, `Complex.norm_le_of_forall_mem_frontier_norm_le` (`Mathlib`)

## Correspondence with Source Paper (`arXiv:2101.08600`)

| Source Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2101_08600.*`) | Notes |
|---|---|---|
| Lemma `\ref{symmetrization}` & Eq. `\eqref{representation}` (`main.tex:94-104`) | `symmetrization_lemma`, `symmetrization_binomial_repr` | Exact match via `symmetrization_eq_layerAverage` |
| Theorem `\ref{previous}` (`main.tex:110-113`) | `nisan_szegedy_deriv_degree_bound` | Follows from `CslibFrontier` Nisan–Szegedy lemma |
| Theorem `\ref{zeller}` (`main.tex:117-124`) | `ehlich_zeller_bound`, `ehlich_zeller_bound_strict` | Proved unconditionally from higher-order Markov (`k = 2`) |
| Theorem `\ref{markov}` (`main.tex:126-131`) | `abs_eval_iterate_derivative_le_chebyshev`, `markov_brothers_inequality_sharp`, `markov_brothers_inequality` | Full sharp V. A. Markov bound proved for all `d, k` |
| Theorem `\ref{reduction}` (`main.tex:135-137`) | `exists_fullySensitiveAtZero_reduction` | Preserves both `degree` and `approxDegree ε` |
| Theorem `\ref{warm-up}` (`main.tex:149-154`) | `degree_sq_ge_sqrt_six_fifths_mul_blockSensitivity`, `not_warm_up_literal` | Repaired with `blockSensitivity f ≠ 1` (see Notes) |
| Theorem `\ref{approach}` (`main.tex:158-173`) | `exact_derivative_ratio_bound` | Holds for `0 < n`, `1 ≤ k`, `0 < c` |
| Lemma `\ref{c3_bound}` (`main.tex:222-224`) | `third_derivative_lower_bound` | Exact match |
| Lemma `\ref{sum_bound}` (`main.tex:226-230`) | `tsum_inv_mul_two_pow_lt_one_eighth` | Exact match |
| Theorem `\ref{main}` (`main.tex:53-58`) | `degree_sq_ge_sqrt_ten_sub_two_mul_blockSensitivity`, `not_main_literal` | Repaired with `blockSensitivity f ≠ 1` (see Notes) |
| Corollary 1 (`main.tex:281-286`) | `sensitivity_pow_four_ge_sqrt_ten_sub_two_mul_blockSensitivity`, `not_corollary1_literal` | Repaired with `blockSensitivity f ≠ 1` (see Notes) |
| Corollary 2 (`main.tex:299-304`) | `degree_cube_ge_sqrt_ten_sub_two_mul_complexity`, `not_corollary2_literal` | Repaired with `complexity f ≠ 1` (see Notes) |
| Lemma `\ref{approxiamte_derivative_bound}` (`main.tex:320-333`) | `approx_derivative_ratio_bound` | Holds for `0 < n`, `1 ≤ k`, `0 < c` |
| Theorem `\ref{approximate_main}` (`main.tex:63-68`) | `approxDegree_sq_ge_sqrt_six_div_101_mul_blockSensitivity` | Unconditional for all `n` and all `f` |
| Theorem `\ref{example}` (`main.tex:366-373`) | `exists_nae_approx_poly`, `nae_approxDegree_upper_bound`, `notAllEqual_approxDegree_upper_bound` | Proved for both `naeFunction` and `notAllEqualFunction` |
| Section 5.1 Theorem (`main.tex:424-426`) | `fourth_derivative_lower_bound`, `fourth_derivative_eq_one_sixth_iff` | Uniqueness proved for arbitrary polynomial degree |
| Section 5.2 Theorem (`main.tex:453-455`) | `unique_symmetrization_deg_le_four_ten` | Exact rational interpolation proof (no LP solver) |

## Formalization Notes

1. **Boundary case `bs(f) = 1` in Theorems `\ref{warm-up}`, `\ref{main}`, and Corollaries 1–2**:
   In `arXiv:2101.08600`, Theorem `\ref{main}` (`main.tex:53-58`), Theorem `\ref{warm-up}`
   (`main.tex:149-154`), Corollary 1 (`main.tex:281-286`), and Corollary 2 (`main.tex:299-304`) are
   stated for all Boolean functions `f : {0, 1}ⁿ → {0, 1}`. When `bs(f) = 1`—for example, the
   1-variable dictatorship `f(x) = x₀`—all four measures equal `1` (`deg(f) = bs(f) = s(f) =
   D(f) = 1`), whereas `√(6 / 5) > 1` and `√10 - 2 > 1`, so the unguarded inequalities fail at
   `bs(f) = 1` (in `main.tex:235`, the small-`n` case invokes Tal's `d²(f) ≥ bs(f)` without
   separating `bs(f) = 1`, and `main.tex:201` interpolates at `{0, 1, 2}`, which requires
   `bs(f) ≥ 2`). We record explicit disproofs of the four literal unguarded statements on
   `f(x) = x₀` in `not_warm_up_literal`, `not_main_literal`, `not_corollary1_literal`, and
   `not_corollary2_literal`, and prove the sharp repaired inequalities under `blockSensitivity f ≠ 1`
   (and `complexity f ≠ 1` for Corollary 2, noting `bs(f) = 1 ↔ D(f) = 1`). Every other value of
   `bs(f)`—including `bs(f) = 0`, `bs(f) = 2`, and `bs(f) = 3` (since `deg(f) ≤ 1 → bs(f) ≤ 1`,
   forcing `deg(f)² ≥ 4 > 3 (√10 - 2)`)—satisfies all four bounds. By contrast,
   Theorem `\ref{approximate_main}` (`main.tex:63-68`) holds unconditionally for all Boolean
   functions because `4 √(6 / 101) < 1`.

2. **Numerator in Theorem `\ref{markov}` and `AE_n` / `NAE_n` convention in Theorem `\ref{example}`**:
   - At `main.tex:129`, Theorem `\ref{markov}` writes the numerator
     `d² (d² - 1) ⋯ (d² - k + 1)` rather than the sharper Chebyshev constant
     `T_d^{(k)}(1) = (∏_{l < k} (d² - l²)) / (2 k - 1)!!`. We prove the sharp Chebyshev bound
     (`abs_eval_iterate_derivative_le_chebyshev`, `markov_brothers_inequality_sharp`), from which
     the literal printed inequality (`markov_brothers_inequality`) follows immediately.
   - At `main.tex:364`, the prose defines `NAE_n(x) = 1` iff `x ∈ {0ⁿ, 1ⁿ}`, while the polynomial
     `p(x)` at `main.tex:387` equals `1/3` on `{0ⁿ, 1ⁿ}` and lies in `[2/3, 4/3]` elsewhere (thus
     `1/3`-approximating the negation `!naeFunction n`). Replacing `p` by `1 - p` preserves the
     degree and `1/3`-approximates `naeFunction n`; we prove Theorem `\ref{example}` for both
     conventions (`nae_approxDegree_upper_bound` and `notAllEqual_approxDegree_upper_bound`).
     Property 3 (`T_k''(θ) ≥ T_k''(1)` for `θ ≥ 1`) is proved directly from the nonnegative
     Chebyshev-basis expansion of `T_k''` (`chebyshev_second_deriv_ge_eval_one`), holding for all
     `k : ℕ` (including `k = 2`).

3. **Exact rational proof of Section 5.2 and degree-free uniqueness in Section 5.1**:
   The source paper verifies Section 5.2 (`main.tex:453-455`) numerically with `scipy.optimize.linprog`.
   Our formalization (`unique_symmetrization_deg_le_four_ten`) replaces the numerical solver with
   an exact rational certificate combining the fourth-derivative interpolation identities on
   `{0, 1, 2, 7, 8}`, `{0, 1, 2, 5, 7}`, and `{0, 2, 5, 8, 10}`. In Section 5.1
   (`fourth_derivative_eq_one_sixth_iff`), uniqueness of `symExamplePoly` is established for
   symmetrization polynomials of arbitrary degree via iterated Rolle's theorem and monotonicity of
   the third derivative.
