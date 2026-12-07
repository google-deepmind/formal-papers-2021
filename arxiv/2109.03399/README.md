# Quadratic Growth and Strong Metric Subregularity of the Subdifferential for a Class of Non-prox-regular Functions (`arXiv:2109.03399`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Nguyen Huy Chieu, Nguyen Thi Quynh Trang, and Ha Anh Tuan,
> *Quadratic Growth and Strong Metric Subregularity of the Subdifferential for a Class of Non-prox-regular Functions*,
> [arXiv:2109.03399v1](https://arxiv.org/abs/2109.03399) (2021).

All proofs are verified without `sorry` and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quadratic Growth and Strong Metric Subregularity of the Subdifferential for a Class of Non-prox-regular Functions*
- **Author(s)**: Nguyen Huy Chieu, Nguyen Thi Quynh Trang, Ha Anh Tuan
- **Copyright**: Copyright © 2021 Nguyen Huy Chieu, Nguyen Thi Quynh Trang, Ha Anh Tuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03399 (`arXiv:2109.03399v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Parabolic regularity in Proposition 3.2(ii) (`QG_and_SMR_ArXiv2021.tex:519`, `arXiv:2109.03399v1`)**:
  - The paper's proof of Proposition 3.2(ii) establishes the infimal parabolic regularity identity
    `d²ψ(x̄ | v̄)(w) = inf_z { d²ψ(x̄; w | z) - ⟨v̄, z⟩ }` for every critical direction `w ∈ K_ψ(x̄, v̄)` (`Papers.arxiv_2109_03399.IsInfimallyParabolicallyRegularAtFor`), which suffices for the dual second-order formula (eq. `(30)`) and for proving twice epi-differentiability in Proposition 3.2(iii) (`Papers.arxiv_2109_03399.proposition_3_2_iii`).
  - However, under assumptions (H1)–(H3) alone—when `∇F(x̄)` is not surjective—the primal second-order infimum defining `d²ψ(x̄ | v̄)(w)` need not be attained, so sequential parabolic regularity `VariationalAnalysis.IsParabolicallyRegularAtFor ψ xBar vBar` (Definition 2.6, eq. `(5)`, which requires an attaining `z̄` with `d²ψ(x̄ | v̄)(w) = d²ψ(x̄; w | z̄) - ⟨v̄, z̄⟩` as in eq. `(8)`) does not hold in general.
  - We formalize all three aspects:
    - `Papers.arxiv_2109_03399.proposition_3_2_ii` and `Papers.arxiv_2109_03399.proposition_3_2` (proving `IsInfimallyParabolicallyRegularAtFor ψ xBar vBar` and all dual second-order identities under (H1)–(H3)),
    - `Papers.arxiv_2109_03399.proposition_3_2_strong_parabolicRegularity_of_surjective` (proving sequential `VariationalAnalysis.IsParabolicallyRegularAtFor ψ xBar vBar` when `∇F(x̄)` is surjective), and
    - `Papers.arxiv_2109_03399.proposition_3_2_strong_parabolicRegularity_counterexample` in `Papers/arxiv_2109_03399/ParabolicRegularityCounterexample.lean` (constructing an explicit linear embedding `F : ℝ³ → ℝ⁴` and closed convex distance function `g = dist(·, C)` satisfying `IsCompositeRep`, `SatisfiesMSQCWith`, and `(H1)`–`(H3)`, where `¬ VariationalAnalysis.IsParabolicallyRegularAtFor ψ 0 v̄`).
- **Tacit lower-semicontinuity guard in Theorem 4.1 (`QG_and_SMR_ArXiv2021.tex:577`, `arXiv:2109.03399v1`)**:
  - The proof of Theorem 4.1 invokes the graphical-derivative sum rule of Theorem 3.1 (`QG_and_SMR_ArXiv2021.tex:320`), which assumes `ψ` is lower semicontinuous around `x̄`.
  - In `Papers/arxiv_2109_03399/QuadraticGrowth.lean`, `Papers.arxiv_2109_03399.theorem_4_1` (along with `theorem_4_1_tfae`, `theorem_4_1_i_iff_ii`–`theorem_4_1_i_iff_vi`, and `theorem_4_1_modulus`) carries this tacit local lower-semicontinuity guard explicitly as `hψ_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x` (together with the properness guards `hφ_bot` / `hψ_bot`). In `remark_4_1_zero_phi` (`φ = 0`), local lower semicontinuity follows directly from `IsProxRegularAtFor ψ xBar 0` without needing `hψ_lsc`; in Corollary 4.1 (`Papers/arxiv_2109_03399/CompositeQuadraticGrowth.lean`), `hψ_lsc` is discharged automatically from the composite representation `IsCompositeRep`.

## Module Architecture

### Reusable `PaperLib` Modules
- `PaperLib/Optimization/VariationalAnalysis/ExtendedTwiceDiff.lean`: Extended twice differentiability (`VariationalAnalysis.IsExtendedTwiceDiffAt`, `VariationalAnalysis.IsExtendedTwiceDiffAtVec`), quadratic expansion (`isLittleO_quadraticExpansion`), Hessian symmetry (`inner_hessian_comm`), subdifferential continuity/expansion (`innerLimitingSubdiff_expansion`), and `hessianComp`.
- `PaperLib/Optimization/VariationalAnalysis/TwiceEpiDifferentiability.lean`: Proximal subdifferential (`VariationalAnalysis.proximalSubdiff`), subdifferential continuity (`VariationalAnalysis.IsSubdifferentiallyContinuousAtFor`), second subderivative (`VariationalAnalysis.secondSubderiv`), twice epi-differentiability (`VariationalAnalysis.IsTwiceEpiDiffAtFor`), critical cone (`VariationalAnalysis.criticalCone`), local hypomonotonicity (`hypomonotone_of_isProxRegularAtFor`), and quadratic growth equivalence (`quadraticGrowth_iff_secondSubderiv_pos`).
- `PaperLib/Optimization/VariationalAnalysis/ParabolicSubderivative.lean`: Parabolic derivability (`VariationalAnalysis.IsParabolicallyDerivableAtFor`), parabolic subderivative (`VariationalAnalysis.parabolicSubderiv`), parabolic epi-differentiability (`VariationalAnalysis.IsParabolicallyEpiDiffAtFor`), parabolic regularity (`VariationalAnalysis.IsParabolicallyRegularAtFor`), epi-convergence of parabolic difference quotients (`epiTendsto_parabolicDiffQuotient`), and polyhedral / nonpositive-orthant instances.

### Paper Modules (`Papers/arxiv_2109_03399/`)
- `Papers/arxiv_2109_03399/Examples.lean`: Examples 3.1 and 3.2.
- `Papers/arxiv_2109_03399/SumRules.lean`: Lemma 2.1, Lemma 3.1, and Theorem 3.1 second-order sum rules for `φ + ψ`.
- `Papers/arxiv_2109_03399/CompositeFirstOrder.lean`: Relative Lipschitz continuity, MSQC (`SatisfiesMSQCWith`), composite representation (`IsCompositeRep`), and Proposition 3.1 first- and parabolic second-order chain rules.
- `Papers/arxiv_2109_03399/ParabolicConjugate.lean`: Lemma 3.2 Fenchel conjugate of the parabolic subderivative `d²f(x̄; w | ·)⋆`.
- `Papers/arxiv_2109_03399/CompositeSecondOrderDefs.lean`: Lagrange multipliers `Λ(x̄, v̄)`, basic assumptions `(H1)`–`(H3)`, primal/dual second-order problems, and `IsInfimallyParabolicallyRegularAtFor`.
- `Papers/arxiv_2109_03399/CompositeSecondOrder.lean`: Proposition 3.2 second-order duality, parabolic regularity, twice epi-differentiability of `g ∘ F`, and surjective strengthening.
- `Papers/arxiv_2109_03399/ParabolicRegularityCounterexample.lean`: Counterexample showing sequential parabolic regularity can fail for `g ∘ F` when `∇F(x̄)` is non-surjective under `(H1)`–`(H3)`.
- `Papers/arxiv_2109_03399/SubregularGrowth.lean`: Strong local minimality (`SatisfiesQGC`), exact modulus `quadraticGrowthModulus`, strong metric subregularity (`IsStronglyMetricallySubregularWithAt`), Lemma 4.1, CHNT21 Theorem 3.2, and Lemma 4.2.
- `Papers/arxiv_2109_03399/QuadraticGrowth.lean`: Theorem 4.1 six-way equivalence and exact modulus formula plus Remark 4.1 (`φ = 0`).
- `Papers/arxiv_2109_03399/CompositeQuadraticGrowth.lean`: Composite Lagrangian `L(x, y)`, partial Hessian `∇²_{xx} L(x̄, y)`, and Corollary 4.1.
- `Papers/arxiv_2109_03399/CompositeExamples.lean`: Example 4.1 (eq. `(53)`) composite NLP application.

## Formalization Correspondence Table

| Paper Item | Source Reference | Lean Declaration(s) |
| :--- | :--- | :--- |
| Definition 2.1 (Proximal & limiting subdiff.) | `QG_and_SMR_ArXiv2021.tex` §2 | `VariationalAnalysis.proximalSubdiff`, `VariationalAnalysis.innerLimitingSubdiff` |
| Definition 2.2 (Prox-regularity & subdiff. continuity) | `QG_and_SMR_ArXiv2021.tex` §2, eq. `(1)` | `VariationalAnalysis.IsProxRegularAtFor`, `VariationalAnalysis.IsSubdifferentiallyContinuousAtFor` |
| Lemma 2.1 (Hypomonotonicity) | `QG_and_SMR_ArXiv2021.tex` §2, Lemma 2.1, eq. `(2)` | `Papers.arxiv_2109_03399.lemma_2_1_proxRegular_hypomonotone` |
| Definition 2.3 (Subderivative, second subderiv. & twice epi-diff.) | `QG_and_SMR_ArXiv2021.tex` §2, eq. `(3)` | `VariationalAnalysis.subderiv`, `VariationalAnalysis.secondSubderiv`, `VariationalAnalysis.criticalCone`, `VariationalAnalysis.IsTwiceEpiDiffAtFor` |
| Definition 2.4 (Tangent cones & parabolic derivability) | `QG_and_SMR_ArXiv2021.tex` §2 | `posTangentConeAt`, `VariationalAnalysis.secondOrderTangentSet`, `VariationalAnalysis.IsParabolicallyDerivableAtFor` |
| Definition 2.5 (Graphical derivative) | `QG_and_SMR_ArXiv2021.tex` §2, eq. `(4)` | `VariationalAnalysis.graphicalDeriv` |
| Definition 2.6 (Parabolic regularity) | `QG_and_SMR_ArXiv2021.tex` §2, eq. `(5)` (see also eqs. `(7)`–`(8)`) | `VariationalAnalysis.IsParabolicallyRegularAtFor` |
| Definition 2.7 (Parabolic subderiv. & parabolic epi-diff.) | `QG_and_SMR_ArXiv2021.tex` §2, eq. `(6)` | `VariationalAnalysis.parabolicSubderiv`, `VariationalAnalysis.IsParabolicallyEpiDiffAtFor` |
| Definition 3.1 (Extended twice differentiability) | `QG_and_SMR_ArXiv2021.tex` §3 | `VariationalAnalysis.IsExtendedTwiceDiffAt`, `VariationalAnalysis.IsExtendedTwiceDiffAtVec` |
| Example 3.1 (Extended `C^2` but not `C^2` / prox-regular) | `QG_and_SMR_ArXiv2021.tex` §3, Example 3.1 | `Papers.arxiv_2109_03399.example_3_1_claim1`, `example_3_1_not_twiceDiffAt_zero`, `example_3_1_claim2` |
| Example 3.2 (`C^2` with unbounded Hessian, non-prox-regular) | `QG_and_SMR_ArXiv2021.tex` §3, Example 3.2, eq. `(9)` | `Papers.arxiv_2109_03399.example_3_2` |
| Lemma 3.1 (Quadratic expansion & subdiff. continuity) | `QG_and_SMR_ArXiv2021.tex` §3, Lemma 3.1, eqs. `(10)`–`(11)` | `Papers.arxiv_2109_03399.lemma_3_1_extendedTwiceDiff` |
| Theorem 3.1 (Sum rules for `D∂f`, `d²f`, `d²f(x̄;w\|·)`) | `QG_and_SMR_ArXiv2021.tex` §3, Theorem 3.1, eqs. `(12)`–`(14)` | `Papers.arxiv_2109_03399.theorem_3_1` (`_graphicalDeriv`, `_secondSubderiv`, `_parabolicSubderiv`) |
| MSQC & Composite Setup | `QG_and_SMR_ArXiv2021.tex` §3, eqs. `(17)`–`(19)` | `Papers.arxiv_2109_03399.SatisfiesMSQCWith`, `Papers.arxiv_2109_03399.IsCompositeRep` |
| Proposition 3.1 (Composite chain rules) | `QG_and_SMR_ArXiv2021.tex` §3, Proposition 3.1 | `Papers.arxiv_2109_03399.proposition_3_1_subderiv`, `_tangentCone`, `_subdiff`, `_i`–`_iv` |
| Lemma 3.2 (Conjugate of parabolic subderivative) | `QG_and_SMR_ArXiv2021.tex` §3, Lemma 3.2 | `Papers.arxiv_2109_03399.lemma_3_2_parabolicConjugate` |
| Proposition 3.2 & Remark 3.1 (Composite second-order duality) | `QG_and_SMR_ArXiv2021.tex` §3, Proposition 3.2, eqs. `(27)`–`(30)` | `Papers.arxiv_2109_03399.proposition_3_2`, `_i`–`_iii`, `_strong_parabolicRegularity_of_surjective`, `_counterexample` |
| Quadratic growth & strong metric subregularity | `QG_and_SMR_ArXiv2021.tex` §4, eq. `(34)` | `Papers.arxiv_2109_03399.SatisfiesQGC`, `quadraticGrowthModulus`, `IsStronglyMetricallySubregularWithAt` |
| Lemma 4.1 (DMN14 subregularity & growth) | `QG_and_SMR_ArXiv2021.tex` §4, Lemma 4.1, eqs. `(35)`–`(36)` | `Papers.arxiv_2109_03399.lemma_4_1_dmn14` |
| Cited CHNT21 Theorem 3.2 | `QG_and_SMR_ArXiv2021.tex` §4 | `Papers.arxiv_2109_03399.chnt21_theorem_3_2` |
| Lemma 4.2 (Euler identity for deg-2 pos. hom. functions) | `QG_and_SMR_ArXiv2021.tex` §4, Lemma 4.2 | `Papers.arxiv_2109_03399.lemma_4_2_posHomTwo` |
| Theorem 4.1 & Remark 4.1 (TFAE & exact QG modulus) | `QG_and_SMR_ArXiv2021.tex` §4, Theorem 4.1, eqs. `(37)`–`(41)` | `Papers.arxiv_2109_03399.theorem_4_1`, `theorem_4_1_tfae`, `theorem_4_1_modulus`, `remark_4_1_zero_phi` |
| Corollary 4.1 & Remark 4.2 (Composite Lagrangian TFAE) | `QG_and_SMR_ArXiv2021.tex` §4, Corollary 4.1, eqs. `(51)`–`(52)` | `Papers.arxiv_2109_03399.corollary_4_1`, `corollary_4_1_tfae`, `corollary_4_1_modulus` |
| Example 4.1 (Non-prox-regular composite NLP) | `QG_and_SMR_ArXiv2021.tex` §4, Example 4.1, eq. `(53)` | `Papers.arxiv_2109_03399.example_4_1`, `isStrongLocalMinWith_example4`, `satisfiesQGC_example4` |
