# Weighted Simplicial Complexes and Weighted Analytic Torsions (`arXiv:2103.04252v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shiquan Ren and Chengyuan Wu, *Weighted Simplicial Complexes and Weighted Analytic Torsions* (`arXiv:2103.04252v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiomatized theorems or open-conjecture assumptions.

## Formalization Notes

Statement discrepancies and formalization notes relative to the compiled LaTeX source of Shiquan Ren and Chengyuan Wu, *Weighted Simplicial Complexes and Weighted Analytic Torsions*, `arXiv:2103.04252v2` (`main.tex`).

### Statement Discrepancies (with Compiling Counterexamples)

#### 1. Section 3 Corollary: Positive-Definiteness Criterion on `H_n(K, f, g; ℝ)` (`main.tex`, lines 409–412)
- **Compiled text (`arXiv:2103.04252v2`)**: The unlabelled Corollary following Theorem `\ref{pr-3.19.g}` asserts that `\langle \cdot, \cdot \rangle_g` is an inner product on `H_n(K, f, g; \mathbb{R})` if and only if `N_n(K, g; \mathbb{R})` is a subspace of `\partial^f_{n+1} C_n(K; \mathbb{R})`.
- **Note**:
  1. `\partial^f_{n+1} C_n(K; \mathbb{R})` is a domain-index misprint for `\partial^f_{n+1} C_{n+1}(K; \mathbb{R}) = \mathrm{im}\,\partial^f_{n+1}`.
  2. When applying Lemma `\ref{le-1.q}` to `W = \ker \partial^f_n` and `U = \mathrm{im}\,\partial^f_{n+1}`, the null subspace of the restricted bilinear form on `W` is `N_n(K, g; \mathbb{R}) \cap \ker \partial^f_n`, rather than the full chain null subspace `N_n(K, g; \mathbb{R})`. Thus the `"if"` implication `N_n(K, g; \mathbb{R}) \subseteq \mathrm{im}\,\partial^f_{n+1}` holds, whereas the `"only if"` direction fails in general whenever `N_n(K, g; \mathbb{R})` contains non-cycles.
- **Formalization**: `isPosDef_weightedHomologyForm_iff` (`WeightedChain.lean`) establishes the exact characterization
  `(weightedHomologyForm K f g n).IsPosDef ↔ chainNullSubspace K g n ⊓ LinearMap.ker (weightedOutBoundary K f n) ≤ LinearMap.range (weightedBoundary K f n)`,
  and `isPosDef_weightedHomologyForm_of_chainNullSubspace_le` preserves the `"if"` direction.
- **Compiling counterexample**: `erratum_cor3_2_counterexample` (`WeightedChain.lean`) constructs the 5-vertex complex consisting of the disjoint union of the edge `{0, 1}` and the hollow triangle on `{2, 3, 4}` with `f \equiv 1`, `g(0) = 0`, `g(i) = 1` for `i \neq 0`, and `n = 1`: `(weightedHomologyForm K f g 1).IsPosDef` holds and `H_1(K, f, g; \mathbb{R})` is nontrivial, yet `N_1(K, g; \mathbb{R}) \not\subseteq \mathrm{im}\,\partial^f_2`.

#### 2. Example `\ref{ex-1}` (2): Unnormalized Harmonic Generator on the Hollow Triangle (`main.tex`, lines 877–893)
- **Compiled text (`arXiv:2103.04252v2`)**: On `\mathcal{L} = \{v_0, v_1, v_2, v_0v_1, v_1v_2, v_0v_2, v_0v_3, v_1v_3, v_2v_3\}` with `f` nonvanishing, `g(v_0), g(v_1), g(v_2) \neq 0`, and `g(v_3) = 0`, line 878 chooses `h_1 = \frac{f(v_0)v_1v_2 - f(v_1)v_0v_2 + f(v_2)v_0v_1}{g(v_0)g(v_1)g(v_2)}`, obtains `[b_1, h_1, \tilde{b}_1/\omega_1] = |f(v_1)| / |g(v_1)|` (line 887), and concludes `T(\mathcal{L}, f, g) = \sqrt{\sum_{i=0}^2 (f(v_i)/g(v_i))^2}` (lines 891–892).
- **Note**: The vector written in line 878 has `\langle \cdot, \cdot \rangle_g`-norm `S^{1/2}` where `S = \sum_{i=0}^2 (f(v_i)/g(v_i))^2`, rather than unit norm. Normalizing `h_1` by `S^{-1/2}` divides `[b_1, h_1, \tilde{b}_1/\omega_1]` by `S^{1/2}` (giving `|f(v_1)/g(v_1)| / S^{1/2}`), so the true torsion is `S` rather than `S^{1/2}` (equivalently, `\Delta_0^{f,g}` has eigenvalue `S` of multiplicity `2` and `\Delta_2^{f,g} = 0`).
- **Formalization**: `weightedAnalyticTorsion_ex1HollowTriangle` (`ExampleTriangle.lean`) proves `weightedAnalyticTorsion ex1HollowTriangle f g = ∑ i : Fin 3, (f i.castSucc / g i.castSucc) ^ 2`.
- **Compiling counterexample**: `erratum_ex1HollowTriangle_counterexample` (`ExampleTriangle.lean`) shows for `f \equiv 1` and `g = (1, 1, 1, 0)` that `T(\mathcal{L}, f, g) = 3 \neq \sqrt{3}`.

#### 3. Example `\ref{ex-2}` (1): Copied 4-Vertex Path Index Bounds on `P_5` (`main.tex`, line 909)
- **Compiled text (`arXiv:2103.04252v2`)**: For the 5-vertex path `\mathcal{K} = \{v_0, v_1, v_2, v_3, v_4, v_0v_1, v_1v_2, v_2v_3, v_3v_4\}`, line 909 prints the formula
  `\frac{1}{\sqrt{\sum_{i=0}^3 (f(v_i)/g(v_i))^2}} \left| \sum_{k=0}^3 \frac{f(v_k)}{g(v_k)} \prod_{0 \le j \le k-1} \frac{f(v_{j+1})}{g(v_{j+1})} \prod_{k \le j \le 2} \frac{f(v_j)}{g(v_j)} \right|`.
- **Note**: The printed index bounds `i \le 3`, `k \le 3`, and `j \le 2` belong to the 4-vertex path `P_4`, omitting vertex `v_4` and edge `v_3v_4`.
- **Formalization**: `weightedAnalyticTorsion_ex2Path5` and `weightedAnalyticTorsion_ex2Path5_eq_sum_formula` (`Examples.lean`) prove the true torsion of `P_5`:
  `|r_1 r_2 r_3| \sqrt{\sum_{i=0}^4 r_i^2} = \frac{1}{\sqrt{\sum_{i=0}^4 r_i^2}} \left| \sum_{k=0}^4 r_k \left(\prod_{0 \le j \le k-1} r_{j+1}\right) \left(\prod_{k \le j \le 3} r_j\right) \right|` (`r_i = f(v_i)/g(v_i)`).
- **Compiling counterexample**: `erratum_ex2Path5_counterexample` (`Examples.lean`) verifies that at `f \equiv 1, g \equiv 1`, the true torsion is `\sqrt{5}` whereas the printed 4-vertex formula gives `2`.

#### 4. Example `\ref{ex-2}` (2): `K_4` Harmonic Generators and Torsion Formula (`main.tex`, lines 912–952)
- **Compiled text (`arXiv:2103.04252v2`)**: On the 1-skeleton of the tetrahedron `\mathcal{L} = \{0, 1, 2, 3, 01, 12, 23, 02, 03, 13\}`, line 935 writes `h_0 = \{ \frac{\sum_{i=0}^3 f(v_i)v_i}{\sqrt{\sum_{i=0}^3 f(v_i)g(v_i)^2}} \}`, line 939 writes `h_1 = \{ \frac{v_0v_2}{g(v_0)g(v_2)}, \frac{v_0v_3}{g(v_0)g(v_3)}, \frac{v_1v_3}{g(v_1)g(v_3)} \}`, and lines 943 & 951 conclude the `P_4` torsion formula.
- **Note**: The vector in line 935 is neither in `\ker \partial_1^{f*}` (which requires coefficients `f(v_i)/g(v_i)^2`) nor unit-normed in general (`\sum f(v_i) g(v_i)^2` can even be negative); the 1-chains in line 939 are not `f`-weighted cycles (for instance `\partial_1^f(v_0v_2) = f(v_0)v_2 - f(v_2)v_0 \neq 0`), nor mutually orthogonal to `\tilde{b}_1`; and `\Delta_0^{f,g}` on `K_4` has positive eigenvalue `S = \sum_{i=0}^3 (f(v_i)/g(v_i))^2` of multiplicity `3` (corresponding to `H_1(K_4) \cong \mathbb{R}^3`), giving `T(\mathcal{L}, f, g) = S^{3/2}` rather than the `P_4` formula.
- **Formalization**: `weightedAnalyticTorsion_ex2TetraSkeleton` (`Examples.lean`) proves `weightedAnalyticTorsion ex2TetraSkeleton f g = (∑ i : Fin 4, (f i.castSucc / g i.castSucc) ^ 2) ^ ((3 : ℝ) / 2)`.
- **Compiling counterexample**: `erratum_ex2TetraSkeleton_counterexample` (`Examples.lean`) verifies that at `f \equiv 1, g \equiv 1`, `T(\mathcal{L}, 1, 1) = 8 \neq 2`.

#### 5. Example `\ref{ex-2}` (3): Missing Absolute Value on `(f(v_0)/g(v_0))^3` (`main.tex`, lines 986 and 994)
- **Compiled text (`arXiv:2103.04252v2`)**: On the star graph `\mathcal{M} = \{v_0, v_1, v_2, v_3, v_4, v_0v_1, v_0v_2, v_0v_3, v_0v_4\}`, lines 986 and 994 state `T(\mathcal{M}, f, g) = \frac{f(v_0)^3}{g(v_0)^3}\sqrt{\sum_{i=0}^4 \frac{f(v_i)^2}{g(v_i)^2}}`.
- **Note**: Analytic torsion is defined via `\exp(\frac{1}{2} \sum (-1)^n n \zeta_n'(0)) > 0` and is always strictly positive, whereas `(f(v_0)/g(v_0))^3` is negative whenever `f(v_0)/g(v_0) < 0`.
- **Formalization**: `weightedAnalyticTorsion_ex2Star4` (`Examples.lean`) proves `weightedAnalyticTorsion ex2Star4 f g = |f 0 / g 0| ^ 3 * Real.sqrt (∑ i : Fin 5, (f i / g i) ^ 2)`, and `weightedAnalyticTorsion_ex2Star4_eq_signed_iff` proves that the unsigned formula holds if and only if `0 < f 0 / g 0`.
- **Compiling counterexample**: `erratum_ex2Star4_counterexample` (`Examples.lean`) verifies that at `f = (-1, 1, 1, 1, 1)` and `g \equiv 1`, `T(\mathcal{M}, f, g) = \sqrt{5} \neq -\sqrt{5}`.

### Formalization Notes (Degree-Index and Domain/Codomain Typos)

The following degree-index slips in `arXiv:2103.04252v2` produce uncomposable domain/codomain expressions if taken verbatim and are adjusted to their well-typed mathematical counterparts throughout the formalization:

1. **Section 3 reduced boundary operator (`\ref{eq-3.22-1}` and `\ref{eq-3.22-2}`, `main.tex`, lines 477–482; and adjoint domain on line 655)**: Lines 477–482 print `\tilde{\partial}^f_n : C_n(\mathcal{K}; \mathbb{R})/N_n(\mathcal{K}, g; \mathbb{R}) \to C_n(\mathcal{K}; \mathbb{R})/N_n(\mathcal{K}, g; \mathbb{R})` and `\tilde{\partial}^f_n = \iota_n \circ (\partial^f_n|_{\mathcal{K}_g^\times}) \circ \iota_n^{-1}`, and line 655 prints `C_{n-1}(\mathcal{K}; \mathbb{R})/N_n(\mathcal{K}, g; \mathbb{R})`. Consistent with `\ref{eq-3.22-3}` (line 485), `\partial^f_n|_{\mathcal{K}_g^\times}` maps degree `n` to degree `n - 1`, so the target is `C_{n-1}(\mathcal{K}; \mathbb{R})/N_{n-1}(\mathcal{K}, g; \mathbb{R})` (for `n \ge 1`, and `0` for `n = 0`) and the left factor is `\iota_{n-1}` (`reducedWeightedBoundary`, `reducedWeightedChainComplex` in `WeightedChain.lean`).
2. **Section 4 Hodge-Laplace operator second summand (`main.tex`, lines 667 and 687)**: Lines 667 and 687 print `(\tilde{\partial}^f_{n+1})^*_g \tilde{\partial}^f_{n+1}(c)` and `(\partial^f_{n+1}|_{\mathcal{K}_g^\times})^*_g \partial^f_{n+1}(c)` for the second summand of `\tilde{\Delta}_n^{f,g}(c)` and `\Delta_n^{f,g}(c)` on an `n`-chain `c`. Since `\partial^f_{n+1} : C_{n+1} \to C_n` and its adjoint maps `C_n \to C_{n+1}`, the domain/codomain-consistent degree-`n` Hodge-Laplace operator is `d_n^* \circ d_n + d_{n+1} \circ d_{n+1}^*`, matching Proposition `\ref{pr-add}` and the spectral computations (`hodgeLaplacian`, `reducedHodgeLaplacian` in `HodgeLaplacian.lean`).
3. **Minor typographical slips handled silently**: In `main.tex` line 614, Section 3's Remark cites `Theorem~\ref{th-main}` instead of `Theorem~\ref{th-isom}`; in line 827 (`Example~\ref{ex-1}`), the first sentence writes `"non-vanishing"` before stating `(i) f is non-vanishing on V; (ii) g(v_0), g(v_1), g(v_2) \neq 0 and g(v_3) = 0`; in line 931, `\tilde{b}_1` writes `g(v_3)g(v_3)` instead of `g(v_2)g(v_3)`; and in lines 964 & 976, `C_0(\mathcal{L};\mathbb{R})` appears instead of `C_0(\mathcal{M};\mathbb{R})`.

## Source & Attribution

- **Title**: *Weighted Simplicial Complexes and Weighted Analytic Torsions*
- **Author(s)**: Shiquan Ren, Chengyuan Wu
- **Copyright**: Copyright © 2021 Shiquan Ren, Chengyuan Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.04252 (`arXiv:2103.04252`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, preliminaries, theorems, propositions, lemmas, corollaries, remarks, and worked examples in `main.tex` (`arXiv:2103.04252v2`), proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- finite abstract simplicial complexes (`PreAbstractSimplicialComplex V`, `TauCeti.SetLike.Face K`, `PreAbstractSimplicialComplex.dimension`),
- symmetric positive-semidefinite and positive-definite bilinear forms (`LinearMap.BilinForm ℝ W`, `LinearMap.BilinForm.IsPosSemidef`, `LinearMap.IsPosDef`, `WithFormInner`),
- real chain complexes and homology (`ChainComplex (ModuleCat ℝ) ℕ`), and
- spectral theory and adjoints on finite-dimensional real inner product spaces (`InnerProductSpace.ofCore`, `LinearMap.adjoint`, `LinearMap.IsSymmetric.eigenvalues`).

All compiled statements are formalized faithfully. Where a compiled claim in `arXiv:2103.04252v2` requires a sharpened hypothesis or corrected formula, the Lean formalization proves the adjusted formulation together with an explicit counterexample to the literal text; see `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2103_04252.lean](Papers/arxiv_2103_04252/): Root umbrella importing all submodules below.
- [QuadraticQuotient.lean](Papers/arxiv_2103_04252/QuadraticQuotient.lean): Section 2 preliminaries (``) on null subspaces, quotient inner products (``), induced symmetric positive-semidefinite quotient forms (``), orthogonal decompositions, and quotient isometries (``).
- [Defs.lean](Papers/arxiv_2103_04252/Defs.lean): Sections 1 and 3 foundational definitions of support indicators (`ε`), multiplicative simplex weights (`f(σ)`), open stars, maximal nonvanishing subcomplexes (`K_g^×`), weighted boundary operators (`∂^f_n`), categorical weighted chain complexes (`C_*(K, f, g; ℝ)`), weighted quadratic forms (`⟨·, ·⟩_g`), null subspaces (`N_n`), and `(f, g)`-weighted homology (`H_n(K, f, g; ℝ)`).
- [WeightedChain.lean](Papers/arxiv_2103_04252/WeightedChain.lean): Section 3A results (``, Corollary on positive-definiteness of `H_n` with sharp criterion and counterexample, ``, ``, ``, ``).
- [WeightedHomology.lean](Papers/arxiv_2103_04252/WeightedHomology.lean): Section 3B weight-scaling chain and homology isomorphisms (``, ``, ``, Remark on ratio dependence `f / g`, and ``).
- [HodgeLaplacian.lean](Papers/arxiv_2103_04252/HodgeLaplacian.lean): Section 4 weighted Hodge-Laplace operators (`\tilde{\Delta}_n^{f,g}` and `\Delta_n^{f,g}`), spectral zeta function (`\zeta_n(s)`), weighted analytic torsion (`T(K, f, g)`, ``), and finite-dimensional spectral determinant lemmas.
- [AnalyticTorsion.lean](Papers/arxiv_2103_04252/AnalyticTorsion.lean): Section 4 scaling invariance (``), scalar scaling formulas (``, ``), Main Result (``), and low-dimensional spectral formulas.
- [ExampleTriangle.lean](Papers/arxiv_2103_04252/ExampleTriangle.lean): Section 4 `Example~\ref{ex-1}` (1) and (2) (solid and hollow triangles with cone vertex of weight `0`), unit-weight chain/Gram evaluation helpers, adjusted formulation, and counterexample for `(2)`.
- [Examples.lean](Papers/arxiv_2103_04252/Examples.lean): Section 4 `Example~\ref{ex-2}` (1)–(3) (`P_5`, `K_4`, and star `K_{1,4}`), adjusted formulations and counterexamples, and `joint_nonvacuity_main_results` jointly instantiating the main theorems on `ex1SolidTriangle`.

## Source-to-Declaration Index

| Source (`main.tex`) | Lean Declaration(s) | File |
|:--- |:--- |:--- |
| Sec. 2 Null subspace `N` | `nullSubspace`, `mem_nullSubspace_iff_self_eq_zero` | `QuadraticQuotient.lean` |
| Lemma `\ref{le-1.1}` | `quotientNullForm`, `isPosDef_quotientNullForm`, `QuotientNullInnerSpace` | `QuadraticQuotient.lean` |
| Lemma `\ref{le-1.q}` | `quotientSubspaceForm`, `isPosSemidef_quotientSubspaceForm`, `isPosDef_quotientSubspaceForm_iff` | `QuadraticQuotient.lean` |
| Lemma `\ref{le-1.qq}` | `quotientSubspaceForm_equiv`, `quotientSubspaceInnerEquiv` | `QuadraticQuotient.lean` |
| Sec. 1 & 3 `ε`, `K_g^×`, `∂^f_n`, `⟨·,·⟩_g` | `supportIndicator`, `nonvanishingSubcomplex`, `weightedBoundary`, `weightedChainForm` | `Defs.lean` |
| Theorem `\ref{pr-3.19.g}` | `weightedHomologyForm`, `isPosSemidef_weightedHomologyForm`, `weightedChainComplexHomologyForm` | `Defs.lean`, `WeightedChain.lean` |
| Sec. 3 Corollary (positive-definiteness) | `isPosDef_weightedHomologyForm_of_chainNullSubspace_le`, `isPosDef_weightedHomologyForm_iff`, `erratum_cor3_2_counterexample` | `WeightedChain.lean` |
| Lemma `\ref{le-2.3}` | `simplexWeight_eq_zero_iff_mem_iUnion_openStar`, `chainNullSubspaceBasis` | `WeightedChain.lean` |
| Lemma `\ref{le-2.3y}` | `nonvanishingSubcomplex_eq_sdiff_iUnion_openStar`, `iotaChainEquiv` | `WeightedChain.lean` |
| `\ref{eq-3.22-1}`–`\ref{eq-3.22-3}`, Prop. `\ref{pr-zzz}` | `reducedWeightedBoundary`, `reducedWeightedChainComplex`, `reducedChainComplexIso` | `WeightedChain.lean` |
| Corollary `\ref{co-3.19.x}` | `weightedHomologySubcomplexEquiv` | `WeightedChain.lean` |
| Lemma `\ref{le-5.a}` | `weightScaleChainEquiv`, `weightScaleChainComplexIso`, `weightedChainForm_weightScaleChainEquiv` | `WeightedHomology.lean` |
| Corollary `\ref{co-3.25.1}` | `weightScaleSubcomplexChainIso`, `weightScaleSubcomplexChainIsometry` | `WeightedHomology.lean` |
| Theorem `\ref{th-isom}` | `weightScaleHomologyEquiv`, `weightedHomologyForm_weightScaleHomologyEquiv` | `WeightedHomology.lean` |
| Sec. 3 Remark (`f / g` dependence) | `weightedHomologyRatioEquiv`, `weightedHomologyIsometryOfRatioEq` | `WeightedHomology.lean` |
| Corollary `\ref{co-isom}` | `weightScaleSubcomplexHomologyIsometry`, `weightedHomologySelfWeightIsoUnweighted` | `WeightedHomology.lean` |
| Sec. 4 `Δ_n^{f,g}`, `ζ_n`, `\ref{eq-t-def}` | `hodgeLaplacian`, `reducedHodgeLaplacian`, `spectralZeta`, `weightedAnalyticTorsion` | `HodgeLaplacian.lean` |
| Proposition `\ref{pr-6.f}` | `weightedAnalyticTorsion_mul_left` | `AnalyticTorsion.lean` |
| Proposition `\ref{pr-3.v}` | `weightedAlternatingBoundaryDim`, `weightedAnalyticTorsion_smul_right` | `AnalyticTorsion.lean` |
| Proposition `\ref{pr-add}` | `weightedAnalyticTorsion_smul_left` | `AnalyticTorsion.lean` |
| Theorem `\ref{th-main}` (i)–(ii) | `weightedAnalyticTorsion_mul_indicator`, `weightedAnalyticTorsion_indicator_smul_right`, `weightedAnalyticTorsion_indicator_smul_left` | `AnalyticTorsion.lean` |
| Example `\ref{ex-1}` (1) | `ex1SolidTriangle`, `weightedAnalyticTorsion_ex1SolidTriangle` | `ExampleTriangle.lean` |
| Example `\ref{ex-1}` (2) | `ex1HollowTriangle`, `weightedAnalyticTorsion_ex1HollowTriangle`, `erratum_ex1HollowTriangle_counterexample` | `ExampleTriangle.lean` |
| Example `\ref{ex-2}` (1) | `ex2Path5`, `weightedAnalyticTorsion_ex2Path5`, `weightedAnalyticTorsion_ex2Path5_eq_sum_formula`, `erratum_ex2Path5_counterexample` | `Examples.lean` |
| Example `\ref{ex-2}` (2) | `ex2TetraSkeleton`, `weightedAnalyticTorsion_ex2TetraSkeleton`, `erratum_ex2TetraSkeleton_counterexample` | `Examples.lean` |
| Example `\ref{ex-2}` (3) | `ex2Star4`, `weightedAnalyticTorsion_ex2Star4`, `weightedAnalyticTorsion_ex2Star4_eq_signed_iff`, `erratum_ex2Star4_counterexample` | `Examples.lean` |
