# Size of Local Finite Field Kakeya Sets (`arXiv:2108.07652v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, bounds, probabilistic constructions, dense-regime corollaries, and boundary counterexamples for local Kakeya sets over finite fields from **Ghurumuruhan Ganesan**, *"Size of local finite field Kakeya sets"* (`arXiv:2108.07652v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Ghurumuruhan Ganesan, *"Size of local finite field Kakeya sets"*, `arXiv:2108.07652v1` (compiled source `paper_1.tex`), together with concrete counterexamples verified under standard Lean axioms on finite-field vector spaces `Fin n → F` and the corresponding sharp amended theorems.

Routine tacit conventions (such as assuming `T` is nonempty when indexing `1 ≤ i ≤ M` and evaluating `(1 - 1 / q^{n-1})^{M - 1}` in the upper-bound recursion) are made explicit directly in theorem hypotheses without being listed as discrepancies below.

---

### 1. Upper Bound in Theorem 1 (``, eq. `(2.2)` / ``, `paper_1.tex` lines 89–94 and 135–140)

#### Source Statement (`arXiv:2108.07652v1`)
For a finite field `𝔽` of size `q`, integer `n ≥ 1`, and any subset `𝒯 ⊆ 𝔽^n` whose cardinality `#𝒯` is an integer multiple of `q - 1`, setting `M := #𝒯 / (q - 1)`, Theorem 1 (``, eq. ``) states:

$$
\theta(\mathcal{T}) \leq q + q^n \left(1 - \left(1 - \frac{1}{q^{n-1}}\right)^{M - 1}\right).
$$

In the upper-bound proof (`paper_1.tex`, lines 135–140), `{x_1, ..., x_M} ⊆ 𝒯` is the pairwise non-equivalent subset extracted in Step 1 (`lines 105–110`), `𝒮_M := ⋃_{j=1}^M L(x_j, Y_j)`, and line 140 asserts that *"the set `𝒮_M` forms a Kakeya set with respect to `𝒯`."*

#### Discrepancy Explanation
In Step 1 (`lines 105–110`), each greedy step removes *at most* `q - 1` scalar-equivalent vectors from `𝒯`, guaranteeing that *at least* `M = #𝒯 / (q - 1)` pairwise non-equivalent vectors can be extracted (which suffices for the lower bound since `𝒩 ⊆ 𝒯` implies `θ(𝒩) ≤ θ(𝒯)`). However, when `𝒯` is not closed under nonzero scalar multiplication, `𝒯` can intersect strictly more than `M` projective direction classes (`directionCount T > M`) by containing partial equivalence classes. In that case, `M` pairwise non-equivalent vectors `{x_1, ..., x_M}` cannot represent every direction in `𝒯`, so `𝒮_M` is a Kakeya set with respect to `{x_1, ..., x_M}` rather than all of `𝒯`.

#### Verified Counterexample (`Papers/arxiv_2108_07652/UpperBound.lean`)
Take `𝔽 = 𝔽_3` (`ZMod 3`, `q = 3`), `n = 2`, and the two standard basis vectors `𝒯 = {(1, 0), (0, 1)} ⊆ 𝔽_3^2 \ {(0, 0)}`:
- All standing and theorem assumptions hold (`q = 3`, `n = 2 ≥ 1`, `𝒯` nonempty, `0 ∉ 𝒯`, `#𝒯 = 2 = 1 · (3 - 1)` an integer multiple of `q - 1`, so `M = 1`).
- The stated upper bound evaluates at `M = 1` to `3 + 3^2 (1 - (1 - 1/3)^0) = 3`.
- Any Kakeya set with respect to `{(1, 0), (0, 1)}` contains two non-parallel affine lines of size `3` in `𝔽_3^2`, which share at most `1` point, so `θ(𝒯) = 2q - 1 = 5 > 3`.

Formalized in `Papers.arxiv_2108_07652.counterexample_upper_bound_not_scaleClosed` (via `Papers.arxiv_2108_07652.minKakeyaSize_pair_of_not_vecEquiv`).

#### Amended Statements (`UpperBound.lean` and `MainTheorem.lean`)
1. **General projective direction-count upper bound**: For any `T ⊆ (Fin n → F)` containing at least one nonzero vector (`(T \ {0}).Nonempty`, `1 ≤ n`), replacing `M` by the actual number `r := directionCount T` of nonzero projective direction classes met by `T` yields both the exact expected-size bound and the simplified bound
   `minKakeyaSize T ≤ q + q^n (1 - (1 - 1 / q^{n-1})^{r - 1})`
   (`Papers.arxiv_2108_07652.minKakeyaSize_upper_bound_directionCount_exact` and `Papers.arxiv_2108_07652.minKakeyaSize_upper_bound_directionCount`).
2. **Scale-closed local direction sets (matching `M = #T / (q - 1)`)**: Whenever `T ⊆ (Fin n → F)` is nonempty, avoids `0`, and is closed under nonzero scalar multiplication (`IsScaleClosed T`, as in standard direction sets including the global Kakeya set `𝔽^n \ {0}`), `directionCount T = T.ncard / (q - 1) = M` and Theorem 1's upper bound holds verbatim (`Papers.arxiv_2108_07652.minKakeyaSize_upper_bound_of_isScaleClosed`).

---

### 2. Lower Bound in Theorem 1 (``, eq. `(2.2)` / ``, `paper_1.tex` lines 89–94 and 118–131)

#### Source Statement (`arXiv:2108.07652v1`)
Under the same hypotheses (`#𝒯` an integer multiple of `q - 1`, `M := #𝒯 / (q - 1)`), Theorem 1 (``, eq. ``) states:

$$
q\sqrt{M} + \min\left(0, q - \sqrt{M}\right) \leq \theta(\mathcal{T}).
$$

In Step 2 of the proof (`paper_1.tex`, lines 118–131), the argument assumes each line `L(x_i, y_i)` has cardinality `q` (`line 118`), splits into the cases where every point of `𝒦` lies on at most `t` lines (`#𝒦 ≥ Mq / t`) versus some point `v ∈ 𝒦` lying on at least `t + 1` distinct lines (`#𝒦 ≥ (q - 1)(t + 1) + 1`), and substitutes the real parameter `t = √M` (`lines 130–131`).

#### Discrepancy Explanation
Two boundary phenomena arise in Step 1–2:
1. **Non-integer threshold `t = √M` (`lines 123–131`)**: Because line multiplicity at a point `v ∈ 𝒦` is an integer `k ∈ ℕ`, the negation of `k ≤ t` is `k ≥ t + 1` when `t` is an integer, whereas for non-integer `t = √M` an integer multiplicity can satisfy `t < k < t + 1` (for example, `M = 3`, `t = √3 ≈ 1.732`, `k = 2`), where neither `k ≤ √3` nor `k ≥ √3 + 1` holds.
2. **Inclusion of the zero vector over `𝔽_2` (`line 118`)**: For `x = 0`, `L(0, y) = {y}` has cardinality `1` rather than `q`, and its nonzero scalar equivalence class `{0}` has cardinality `1`. When `q ≥ 3`, `#(𝒯 \ {0}) ≥ M(q - 1) - 1 > (M - 1)(q - 1)` still forces `M` pairwise non-equivalent *nonzero* vectors in `𝒯`; when `q = 2` (`q - 1 = 1`) and `0 ∈ 𝒯`, `0` itself can occupy one of the `M` classes while contributing only `1` point rather than `2`.

#### Verified Counterexamples (`Papers/arxiv_2108_07652/LowerBound.lean`)
1. **Non-square `M` on scale-closed nonzero directions (`0 ∉ 𝒯`)**: Take `𝔽 = 𝔽_2` (`ZMod 2`, `q = 2`), `n = 2`, and the global nonzero direction set `𝒯 = 𝔽_2^2 \ {(0, 0)}`:
   - `𝒯` is nonempty, `0 ∉ 𝒯`, `𝒯` is closed under nonzero scalar multiplication (`IsScaleClosed T`), and `#𝒯 = 3 = 3 · (2 - 1)`, so `M = 3`.
   - The `3`-element set `𝒦 = {(0, 0), (1, 0), (0, 1)} ⊆ 𝔽_2^2` contains an affine line in all three nonzero directions (`L((1,0),(0,0))`, `L((0,1),(0,0))`, and `L((1,1),(1,0)) = {(1,0),(0,1)}`), giving `θ(𝒯) = 3`.
   - The stated lower bound evaluates to `2√3 + min(0, 2 - √3) = 2√3 ≈ 3.464 > 3 = θ(𝒯)`.
   Formalized in `Papers.arxiv_2108_07652.counterexample_lower_bound_non_square`.
2. **Square `M` when `0 ∈ 𝒯` over `𝔽_2`**: Take `𝔽 = 𝔽_2` (`ZMod 2`, `q = 2`), `n = 2`, and `𝒯 = 𝔽_2^2`:
   - `#𝒯 = 4 = 4 · (2 - 1)`, so `M = 4 = 2^2` is a perfect square (`√M = 2 ∈ ℕ`), yet the same `3`-point set covers `0` as well via `L(0, 0) = {(0, 0)}`, giving `θ(𝔽_2^2) = 3 < 4 = 2√4 + min(0, 2 - 2)`.
   Formalized in `Papers.arxiv_2108_07652.counterexample_lower_bound_zero_mem_square`.

#### Amended Statements (`LowerBound.lean` and `MainTheorem.lean`)
Under `(q - 1) ∣ T.ncard` and `0 ∉ T ∨ 3 ≤ q` (or unconditionally in terms of `directionCount T`):
1. **Exact source formula when `M` is a perfect square**: Whenever `IsSquare M` (`M = m^2`), `t = m = √M` is an integer and `q√M + min(0, q - √M) ≤ minKakeyaSize T` holds verbatim (`Papers.arxiv_2108_07652.minKakeyaSize_lower_bound_of_isSquare` and `Papers.arxiv_2108_07652.kakeya_bounds_of_isSquare`).
2. **Sharp integer-threshold bound for all `M ≥ 1`**: Applying the integer dichotomy at `t = ⌊√M⌋` (`Nat.sqrt M`) gives `min(Mq / ⌊√M⌋, (q - 1)(⌊√M⌋ + 1) + 1) ≤ minKakeyaSize T` (`Papers.arxiv_2108_07652.minKakeyaSize_lower_bound_floor_sqrt`).
3. **Smooth universal square-root bound and `q^{n/2}` growth for all `M`**: Using `⌊√M⌋ ≤ √M ≤ ⌊√M⌋ + 1` yields `q√M + min(0, 1 - √M) ≤ minKakeyaSize T` for all `M` (`Papers.arxiv_2108_07652.minKakeyaSize_lower_bound_sqrt`), which implies the quantitative `√(ε / 2) · q^{n/2} + 1 ≤ minKakeyaSize T` growth rate in the paper's proportional-direction regime `M = ε (q^n - 1) / (q - 1)` (`Papers.arxiv_2108_07652.minKakeyaSize_lower_bound_proportional_directions`).

## Source & Attribution

- **Title**: *Size of local finite field Kakeya sets*
- **Author(s)**: Ghurumuruhan Ganesan
- **Copyright**: Copyright © 2021 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07652 (`arXiv:2108.07652v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

Let `F` be a finite field of cardinality `q = Fintype.card F` and let `n ≥ 1`. A subset `K ⊆ (Fin n → F)` is a *local Kakeya set* with respect to a subset `T ⊆ (Fin n → F)` if for every direction vector `x ∈ T` there exists a base point `y ∈ (Fin n → F)` such that the affine line `L(x, y) = {y + a • x | a : F}` is contained in `K`. Writing `θ(T) = minKakeyaSize T` for the minimum cardinality of such a set `K`, the paper studies two-sided bounds on `θ(T)` in terms of `q`, `n`, and `T`.

Every mathematical definition, intermediate counting and probabilistic lemma, main bound, and dense-regime corollary in `arXiv:2108.07652v1` is formalized directly on `Fin n → F` and `Set (Fin n → F)` under standard Lean axioms, with zero external axioms or unproven hypotheses. Formalization uncovered two boundary discrepancies in the literal statement of Theorem 1 when stated solely under `(q - 1) ∣ #T` (`M := #T / (q - 1)`):

1. **Upper bound (`## Formalization Notes` §1)**: Non-scale-closed subsets `T` of cardinality `M(q - 1)` can meet strictly more than `M` projective direction classes (for example, `T = {(1, 0), (0, 1)} ⊆ 𝔽_3^2` has `M = 1` and `θ(T) = 5 > 3`). Replacing `M` with the projective direction count `directionCount T` for arbitrary subsets containing a nonzero vector, or requiring `T` to be nonempty, zero-free, and closed under nonzero scalar multiplication (`IsScaleClosed T`, as in direction sets such as `𝔽^n \ {0}`), yields the exact probabilistic upper bound.
2. **Lower bound (`## Formalization Notes` §2)**: Substituting a non-integer real threshold `t = √M` into the integer multiplicity dichotomy (or including `0 ∈ T` when `q = 2`) can exceed `θ(T)` (for example, `T = 𝔽_2^2 \ {0}` has `M = 3` and `θ(T) = 3 < 2√3`, and `T = 𝔽_2^2` has `M = 4 = 2^2` and `θ(T) = 3 < 4`). Under `0 ∉ T ∨ 3 ≤ q`, the literal bound `q√M + min(0, q - √M) ≤ θ(T)` holds whenever `IsSquare M`, while choosing the integer threshold `t = ⌊√M⌋` gives both the sharp step-2 dichotomy bound and the universal smooth bound `q√M + min(0, 1 - √M) ≤ θ(T)` (preserving `Ω(q^{n/2})` growth in the proportional-direction regime).

Full details and references to the Lean counterexample proofs are recorded in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Item (`arXiv:2108.07652v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2108_07652`) |
|:--- |:--- |:--- |
| §1 Introduction (``) | — | Historical context only (no formal statements). |
| §2 Affine lines, local Kakeya sets, `θ(T)`, direction equivalence, Step 1 greedy extraction & minimal union (``, ``, ``, pairwise line intersections) | `Papers/arxiv_2108_07652/Defs.lean` | `kakeyaLine`, `IsKakeyaSetWRTVec`, `IsKakeyaSetWRT`, `minKakeyaSize`, `VecEquiv`, `vecEquivClass`, `IsScaleClosed`, `directionCount`, `exists_representatives_eq_directionCount`, `exists_subset_pairwise_not_vecEquiv`, `exists_subset_ne_zero_pairwise_not_vecEquiv`, `exists_minimal_kakeyaSet_eq_biUnion`, `ncard_inter_kakeyaLine_le_one_of_not_vecEquiv` |
| §2 Proof of Lower Bound: Step 2 incidence & concurrent-fan bounds (``), repaired lower bounds (``, ``), `q^{n/2}` growth, and `𝔽_2^2` counterexamples | `Papers/arxiv_2108_07652/LowerBound.lean` | `mul_card_le_mul_ncard_of_line_multiplicity_le`, `div_le_ncard_of_line_multiplicity_le_real`, `ncard_biUnion_concurrent_kakeyaLines`, `ncard_kakeya_ge_min_nat_threshold`, `minKakeyaSize_ge_min_nat_threshold`, `minKakeyaSize_lower_bound_of_isSquare`, `minKakeyaSize_lower_bound_floor_sqrt`, `minKakeyaSize_lower_bound_sqrt`, `minKakeyaSize_lower_bound_proportional_directions`, `counterexample_lower_bound_non_square`, `counterexample_lower_bound_zero_mem_square` |
| §2 Proof of Upper Bound: probabilistic line-union model, expectation recurrence (``), repaired upper bounds (``, ``), exponential bound, and `𝔽_3^2` counterexample | `Papers/arxiv_2108_07652/UpperBound.lean` | `randomKakeyaPrefix`, `expectedPrefixSize`, `sum_ncard_kakeyaLine_inter_randomKakeyaPrefix_div`, `expectedPrefixSize_succ`, `expectedPrefixSize_succ_one_sub`, `expectedPrefixSize_closed_form`, `exists_realization_ncard_le_expectedPrefixSize`, `minKakeyaSize_upper_bound_directionCount`, `minKakeyaSize_upper_bound_of_isScaleClosed`, `exp_neg_add_sq_le_one_sub`, `one_sub_inv_pow_ge_exp_neg_delta`, `minKakeyaSize_le_exponential_bound`, `minKakeyaSize_pair_of_not_vecEquiv`, `counterexample_upper_bound_not_scaleClosed` |
| §2 Unified two-sided Theorem 1 statements (``, ``), dense-regime two-sided corollary, and concrete `𝔽_3^2` / `𝔽_3^3` witnesses | `Papers/arxiv_2108_07652/MainTheorem.lean` | `kakeya_bounds_directionCount`, `kakeya_bounds_directionCount_floor_sqrt`, `kakeya_bounds_repaired`, `kakeya_bounds_repaired_floor_sqrt`, `kakeya_bounds_of_isSquare`, `kakeya_bounds_proportional_directions`, `witness_global_kakeya_zmod3_dim2`, `localPlaneDirectionsZMod3`, `witness_local_kakeya_zmod3_dim3` |
| Paper umbrella export | `Papers/arxiv_2108_07652.lean` | Re-exports `Defs`, `LowerBound`, `UpperBound`, and `MainTheorem`. |
