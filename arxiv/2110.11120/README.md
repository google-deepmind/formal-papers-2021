# Formalization of `arXiv:2110.11120`: Exploring New Solutions to Tingley's Problem for Function Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Exploring new solutions to Tingley's problem for function algebras*
- **Author(s)**: María Cueto-Avellaneda, Daisuke Hirota, Takeshi Miura, Antonio M. Peralta
- **Copyright**: Copyright © 2021 María Cueto-Avellaneda, Daisuke Hirota, Takeshi Miura, Antonio M. Peralta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11120v1 (`arXiv:2110.11120v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, intermediate lemmas, propositions, corollaries, and both main theorems of Sections 2 and 3 of `arXiv:2110.11120v1` in `namespace Papers.arxiv_2110_11120`, proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Two statement discrepancies and one proof-notation typo in Section 3 of the preprint are documented in [Formalization Notes](#formalization-notes), with the statement discrepancies accompanied by concrete counterexamples (`not_circleEquivariant_global_counterexample`, `not_circleEquivariant_global_tingley_counterexample`, `functional_calculus_face_without_norm_bound_counterexample`) and sharp repaired theorems (`surjective_realLinearIsometryEquiv_circleZeroAtInfty`, `tripleFuncCalc_mem_face_of_norm_le_one`, `thm_tingley_commutative_JBTriples`).

## Module Map & Paper Correspondence

- **`Papers/arxiv_2110_11120/Defs.lean`**: Core definitions for Section 2 (`IsStronglySeparating`, `IsUniformlyClosedFunctionAlgebra`, `ranPi`, `IsPeakingFunction`, `IsPeakSet`, `IsWeakPeakSet`, `IsPeakPoint`, `IsWeakPeakPoint`, `choquetBoundary`, `peakAtSet`, `peakingAt`, `rotPeakingAt`, `valAtSet`) and Section 3 (`IsPrincipalCircleBundle`, `circleZeroAtInftySubmodule`, `tripleProd`, `tripleOddPow`, `IsFaceOf`, `ballFace`, `IsNonOverlapping`, `IsMaximalNonOverlapping`).

### Section 2: Tingley's Problem for Uniformly Closed Function Algebras

- **`Papers/arxiv_2110_11120/ChoquetBoundary.lean`**:
  - Bishop's weak-peak-point theorem (`exists_isWeakPeakPoint_of_isWeakPeakSet`, `[miu1, Proposition 2.1]`), Choquet boundary norm attainment (`exists_mem_choquetBoundary_norm_eq`, `[miu1, Proposition 2.2]`), and Urysohn-type peaking functions on neighborhoods of Choquet boundary points (`exists_peakingFunction_lt_of_isOpen`, `[miu1, Proposition 2.3]`).
  - Surjective unit-circle isometry classification on `S(ℂ)` (`circle_isometryEquiv_dichotomy`, `[Ding2002]`).
- **`Papers/arxiv_2110_11120/FunctionAlgebras.lean`**:
  - Peak-set and value-set invariance (`lem1_dist_eq_two_gt_of_ne` through `lem10_existsUnique_image_valAtSet_eq`, corresponding to `Lemma 2.2`–`Lemma 2.11`), defining `valCircleParam` (`α`) and `valPointParam` (`φ`).
- **`Papers/arxiv_2110_11120/FunctionAlgebrasExtension.lean`**:
  - Independence of `φ(λ, x)` from `λ` (`lem11_exists_rotPeakingAt_dist_lt_sqrt_two` through `lem13_valPointParam_eq_one`), boundary bijection `inducedBoundaryEquiv` and circle isometries `inducedCircleIsometryEquiv` (`Lemma 2.15`, `Lemma 2.16`), circle dichotomy (`inducedCircleMap_dichotomy`, `Eq. (2.5)`), Bishop radial combination (`lem18_exists_radial_comb_mem_valAtSet`, `Lemma 2.17`), weighted composition formula on `Ch(B)` (`eval_image_weighted_composition`), homogeneous isometric extension (`homogIsometryEquiv`), and the main extension theorem `thm1_tingley_function_algebras` (`Theorem 2.1`).

### Section 3: Tingley's Problem for Commutative JB*-Triples

- **`Papers/arxiv_2110_11120/AbelianJBTriplesStructure.lean`**:
  - Structural properties of principal `𝕋`-bundles (`IsPrincipalCircleBundle.{t2Space, locallyCompactSpace, mulActionCircle, continuousSMulCircle, smul_eq_iff}`, `isPrincipalCircleBundle_sphere_one`), norm and triple-power closure of `C₀ᵀ(X)`, contractive `𝕋`-averaging projection `circleAvgCLM` (`π_𝕋`), Urysohn-type lemmas (`urysohn_circleZeroAtInfty`, `Remark 3.4`; `exists_circleZeroAtInfty_eq_one_supp_orbit`), and nonemptiness of evaluation faces (`ballFace_nonempty`).
- **`Papers/arxiv_2110_11120/AbelianJBTriplesMSummands.lean`**:
  - Olsen's dual extreme-point characterization (`mem_extremePoints_dual_closedBall_circleZeroAtInfty_iff`, `[Ol74, Lemma 11]`, `Eq. (3.1)`) and `M`-summands of `C₀ᵀ(X)` (`isMSummand_circleZeroAtInfty_iff`, `Lemma 3.1`).
- **`Papers/arxiv_2110_11120/BanachSphereFaces.lean`**:
  - Self-contained proofs of the Eidelheit–Tanaka equivalence (`isMaximalConvexSphere_iff_isMaximalClosedProperFace`), Cheng–Dong–Tanaka sphere-isometry invariance (`sphereImg_isMaximalConvexSphere_iff`, `Proposition 3.7`), and Mori's antipodal face identity (`sphereImg_neg_of_isMaximalConvexSphere`, `[Mori2017, Proposition 2.3(a)]`).
- **`Papers/arxiv_2110_11120/TripleFunctionalCalculus.lean`**:
  - The invariant subalgebra `circleHomZeroAtInftySubalgebra` (`C₀^{hom}(X)`), continuous triple functional calculus `tripleFuncCalc` (`tripleFuncCalc_oddPow`), face preservation under `‖f‖ ≤ 1` (`tripleFuncCalc_mem_face_of_norm_le_one`, sharp repair of `Lemma 3.3`), and the necessity counterexample `functional_calculus_face_without_norm_bound_counterexample`.
- **`Papers/arxiv_2110_11120/AbelianJBTriplesIsometries.lean`**:
  - Classification of surjective real-linear isometries between abelian JB*-triples (`circleVanishSubmodule`, `surjective_realLinearIsometryEquiv_circleZeroAtInfty`, sharp repair of `Lemma 3.2`) and the counterexample `not_circleEquivariant_global_counterexample`.
- **`Papers/arxiv_2110_11120/AbelianJBTriplesFaces.lean`**:
  - Classification of maximal convex subsets of `S(C₀ᵀ(X))` (`isMaximalConvexSphere_circleZeroAtInfty_iff`, `Lemma 3.5`), image preservation (`sphere_isometry_map_ballFace`, `Corollary 3.8`), and maximal non-overlapping orbit slices `X₀` (`exists_isMaximalNonOverlapping`, `eq_of_ballFace_eq_on_isMaximalNonOverlapping`, `Eq. (3.2)`).
- **`Papers/arxiv_2110_11120/AbelianJBTriplesTingley.lean`**:
  - Induced bijection `phiMap` (`Lemma 3.9`), vanishing preservation (`apply_phiMap_eq_zero_of_apply_eq_zero`, `Lemma 3.10`), maximality of `φ(X₀)` (`phiMap_image_isMaximalNonOverlapping`, `Lemma 3.11`), parity and self-determination (`tildePhiMap_neg_and_sigmaMap_neg`, `tildePhiMap_eq_phiMap`, `Lemma 3.12`, `Proposition 3.13`), inversion and circle-isometry properties (`sigmaMap_symm_comp`, `sigmaCircleIsometry`, `Lemma 3.14`, `Lemma 3.15`), and the orbit-slice dichotomy `X₀ = X₀⁺ ∪ X₀⁻` (`sigmaMap_circle_dichotomy`, `plusOrbitSlice_union_minusOrbitSlice`).
- **`Papers/arxiv_2110_11120/AbelianJBTriplesTingleyExtension.lean`**:
  - Variation of the continuous triple functional calculus (`exists_variation_tripleFuncCalc`, `Lemma 3.16`), point-evaluation formula on `φ(X₀)` (`sphere_isometry_eval_phiMap`, `Proposition 3.17`), real-linear isometric extension (`abelianJBTriple_tingleyExtension`), the main Tingley theorem for commutative JB*-triples (`thm_tingley_commutative_JBTriples`, sharp form of `Theorem 3.6`), and the global equivariance counterexample (`not_circleEquivariant_global_tingley_counterexample`).

## Formalization Notes

All items below are statement or notation discrepancies found while formalizing `main.tex` (`arXiv:2110.11120v1`). The first two discrepancies admit concrete counterexamples on canonical carriers satisfying all paper hypotheses (proved under standard Lean axioms), together with sharp repairs that yield the full downstream theory; the third is a proof-notation typo documented below.

### 1. Equivariance of `φ : Y → X` on the Conjugate-Linear Locus

- **Source location**: `Lemma 3.2` (`main.tex:1189–1200`) and `Theorem 3.6` (`main.tex:1265–1269`).
- **Discrepancy**: Both statements assert that the induced homeomorphism `φ : Y → X` is globally `𝕋`-equivariant (`φ(λ s) = λ φ(s)` for all `(λ, s) ∈ 𝕋 × Y`) while also asserting `T(a)(s) = \overline{a(φ(s))}` (resp. `Δ(a)(s) = \overline{a(φ(s))}`) for `s ∈ Y \ φ⁻¹(D)`. However, for `a ∈ C₀ᵀ(X)`, `s ∈ Y \ φ⁻¹(D)`, and `λ ∈ 𝕋`, equivariance of `T(a)` requires
  $$λ \overline{a(φ(s))} = T(a)(λ s) = \overline{a(φ(λ s))},$$
  so `a(φ(λ s)) = \overline{λ} a(φ(s)) = a(λ⁻¹ φ(s))`. Because `X` is a principal `𝕋`-bundle (free `𝕋`-action) and `C₀ᵀ(X)` separates orbits, `φ` must be *conjugate-`𝕋`-equivariant* (`φ(λ s) = λ⁻¹ φ(s)`) on `Y \ φ⁻¹(D)`, rather than `𝕋`-equivariant there. (In the proof of `Lemma 3.2` at `main.tex:1197`, `\overline{T_2}` is conjugate-linear rather than complex-linear when viewed as a map into `C₀ᵀ(Y \ \tilde{D})`, so Kaup's theorem does not apply without adjusting the `𝕋`-action by conjugation on the target or source.)
- **Counterexamples**:
  - `Papers.arxiv_2110_11120.not_circleEquivariant_global_counterexample` (`Papers/arxiv_2110_11120/AbelianJBTriplesIsometries.lean`)
  - `Papers.arxiv_2110_11120.not_circleEquivariant_global_tingley_counterexample` (`Papers/arxiv_2110_11120/AbelianJBTriplesTingleyExtension.lean`)
  Both exhibit `X = Y = Metric.sphere (0 : ℂ) 1` (`isPrincipalCircleBundle_sphere_one`) with `(T a)(s) = (Δ a)(s) = star (a (star s))`, where any `φ` satisfying the weighted composition representation cannot satisfy `φ(λ • s) = λ • φ s` for all `(λ, s)`.
- **Sharp repair**: Replace global `𝕋`-equivariance of `φ` with `𝕋`-equivariance on `φ⁻¹(D)` and conjugate-`𝕋`-equivariance (`φ(λ • s) = λ⁻¹ • φ(s)`) on `Y \ φ⁻¹(D)`. Both `surjective_realLinearIsometryEquiv_circleZeroAtInfty` (`AbelianJBTriplesIsometries.lean`) and `thm_tingley_commutative_JBTriples` (`AbelianJBTriplesTingleyExtension.lean`) prove this sharp characterization in full.

### 2. Missing Norm Bound `‖f‖ ≤ 1` in `Lemma 3.3`

- **Source location**: `Lemma 3.3` (`main.tex:1209–1212`).
- **Discrepancy**: The statement requires `f ∈ C₀ᵀ(B_ℂ)` to equal the identity on `𝕋` (`f(z) = z` for `z ∈ 𝕋`), without requiring `‖f‖ ≤ 1` (`f ∈ B_{C₀ᵀ(B_ℂ)}`). Without `‖f‖ ≤ 1`, `f_t(a) = f ∘ a` need not have norm at most `1`, so it need not even lie in the closed unit ball `B_{C₀ᵀ(X)}` (let alone in a face `F ⊆ B_{C₀ᵀ(X)}`). In the proof (`main.tex:1222–1223`), the bound `‖f‖ ≤ 1` is needed to verify that the approximating truncation `g_ε` lies in `B_{C₀ᵀ(B_ℂ)}`.
- **Counterexample**: `Papers.arxiv_2110_11120.functional_calculus_face_without_norm_bound_counterexample` (`Papers/arxiv_2110_11120/TripleFunctionalCalculus.lean`) takes `X = Metric.sphere (0 : ℂ) 1`, `F = Metric.closedBall (0 : C₀ᵀ(X)) 1` (a norm-closed face of itself), `f(ζ) = (1 + 4(1 - ‖ζ‖)) ζ ∈ C₀ᵀ(B_ℂ)` (which is the identity on `𝕋`), and `a(x) = (1 / 2) x ∈ F`, giving `(f_t(a))(1) = 3 / 2` and hence `f_t(a) ∉ F`.
- **Sharp repair**: Adding `‖f‖ ≤ 1` suffices to prove `tripleFuncCalc f a ∈ F` (`tripleFuncCalc_mem_face_of_norm_le_one`, `TripleFunctionalCalculus.lean`), and holds for the norm-`1` piecewise kernel `affineFaceKernel` used downstream in `Lemma 3.5` (`ballFace_isMaximalConvexSphere`, `AbelianJBTriplesFaces.lean`).

### 3. Evaluation Point Typo in `Eq. (3.9)`

- **Source location**: Proof of `Theorem 3.6` (`main.tex:1478, 1484–1486`, equation `Eq. (3.9)`).
- **Discrepancy**: The displayed equations in the proof write `\delta_{\sigma^\Delta(t_0, 1) \phi(t_0)}(a)` (for `t_0 ∈ X₀⁺`) and `\overline{\delta_{\overline{\sigma^\Delta(t_0, 1)} \phi(t_0)}}(a)` (for `t_0 ∈ X₀⁻`). Because `φ(t_0)` lies in `Y` rather than `X` and `a ∈ S(C₀ᵀ(X))` is defined on `X`, these functionals should evaluate `a` at `t_0 ∈ X` (equivalently `\sigma^\Delta(t_0, 1) t_0` and `\overline{\sigma^\Delta(t_0, 1)} t_0` in `X`), matching `Proposition 3.17` (`main.tex:1428–1435`).
- **Formalization note**: Using the exact `X`-evaluation formula proved in `sphere_isometry_eval_phiMap` (`AbelianJBTriplesTingleyExtension.lean`), the extension proof proceeds without issue.
