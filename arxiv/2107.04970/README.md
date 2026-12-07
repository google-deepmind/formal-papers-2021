# Formalization of *Unified products for Jordan algebras. Applications*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of A. L. Agore and G. Militaru, *Unified products for Jordan algebras. Applications*, Journal of Pure and Applied Algebra (2023), `arXiv:2107.04970` (`arXiv:2107.04970v4`, `main.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or conjecture hypotheses.

## Formalization Notes

The notes below record mathematical statements in A. L. Agore and G. Militaru, *Unified products for Jordan algebras. Applications*, `arXiv:2107.04970v4` (`main.tex`), that do not hold as stated under the paper's standing hypotheses (a field `k` of characteristic `≠ 2`), together with formally verified counterexamples and amended formulations.

### 1. Flag classification for abelian Jordan algebras (`main.tex:1033–1075`)

- **Compiled location**: Section 2 (``), Example `A := k^n` immediately following Theorem `` (`main.tex:1033–1075` in `arXiv:2107.04970v4`).
- **Issue**:
  1. In defining `\mathcal{F}_1(k^n)` (`main.tex:1038–1040`) and `\mathcal{F}_2(k^n)` (`main.tex:1041–1044`) and stating `\mathcal{J}_{k^n}(k, k^n) \cong (\mathcal{F}_1(k^n)/\equiv_1) \sqcup (\mathcal{F}_1(k^n)/\equiv_2)` (`main.tex:1048–1050`, also miswriting `\mathcal{F}_1` for `\mathcal{F}_2` in the second summand), the example imposes only `(E1)`–`(E7)` and omits the polarization / missing relations `(E8)`.
  2. Over any reduced commutative ring `k` with `2` invertible (in particular, any field of characteristic `≠ 2`), condition `(E8)` forces:
     - `λ = 0` (`preFlagDatum_lam_eq_zero_of_isFlagDatum`, `not_isFlagDatum_of_lam_ne_zero` in [`FlagAbelian.lean`](Papers/arxiv_2107_04970/FlagAbelian.lean)), rendering the `λ ≠ 0` summand `\mathcal{F}_2(k^n)` empty; and
     - the cubic identity `2 D^3 - 3 α_0 D^2 + α_0^2 D = 0` on `D` (`isFlagDatum_iff_of_mul_eq_zero` in [`FlagAbelian.lean`](Papers/arxiv_2107_04970/FlagAbelian.lean)).
- **Formal counterexamples** (in [`FlagAbelian.lean`](Papers/arxiv_2107_04970/FlagAbelian.lean)):
  - `paperF2_counterexample`: on `CommJordan.Abelian (Fin 1 → ℚ)`, `(D, λ, a_0, α_0) = (0, x ↦ x 0, 0, 0)` satisfies `D(a_0) = 0`, `λ(a_0) = 0`, and `λ ≠ 0` (thus lying in `\mathcal{F}_2(ℚ)`), yet `UnifiedProd` violates the Jordan identity (`¬ IsFlagDatum P`).
  - `paperF1_counterexample`: on `CommJordan.Abelian (Fin 1 → ℚ)`, `(D, λ, a_0, α_0) = (id, 0, 0, 0)` satisfies `D^2(a_0) = α_0 D(a_0)` (thus lying in `\mathcal{F}_1(ℚ)`), yet `2 D^3 - 3 α_0 D^2 + α_0^2 D = 2 id ≠ 0` and `UnifiedProd` violates the Jordan identity (`¬ IsFlagDatum P`).
- **Formalization**: `FlagAbelianDatum`, `FlagAbelianMatrixDatum` (adding `2 D^3 - 3 α_0 D^2 + α_0^2 D = 0` and dropping `\mathcal{F}_2`), `flagClassAbelianFinEquiv`, and `exists_codim_one_abelianFin_iff_exists_flagAlgebra` in [`FlagAbelian.lean`](Papers/arxiv_2107_04970/FlagAbelian.lean).

### 2. Simplicity in the `1`-dimensional base step of iterated crossed products (`main.tex:1228–1244`)

- **Compiled location**: Section 3 (``), Corollary `` and its proof (`main.tex:1228–1244` in `arXiv:2107.04970v4`).
- **Issue**:
  1. The proof's base case (`n = 1`, `main.tex:1238`) asserts that every `1`-dimensional Jordan algebra `A` over `k` satisfies `A ≅ k` and is simple.
  2. Over any field `k`, there are two non-isomorphic `1`-dimensional commutative Jordan algebras (`OneDimJordan k 0` with zero multiplication `x * y = 0`, and `OneDimJordan k 1 ≅ k`, proved in `oneDim_jordan_dichotomy` and `isEmpty_oneDimJordan_zero_equiv_one` in [`JordanQuotient.lean`](Papers/arxiv_2107_04970/JordanQuotient.lean)). Under the standard definition of simplicity (`IsSimpleJordanAlgebra`: nontrivial with `∃ x y, x * y ≠ 0` and no proper nonzero Jordan ideals, equivalent to `NonAssocAlgebra.IsSimple` via `isSimpleJordanAlgebra_iff_nonAssocSimple`), `OneDimJordan k 0` is not simple.
  3. Moreover, in any left-associated iterated crossed product `((S_1 # S_2) # ⋯ # S_t)`, the leftmost factor `S_1` embeds injectively; if every `S_i` is strictly simple, `S_1` has nonzero multiplication, so the iterated crossed product also has nonzero multiplication (`IteratedCrossedProd.exists_mul_ne_zero_of_simple`).
- **Formal counterexamples** (in [`ExtensionCohomology.lean`](Papers/arxiv_2107_04970/ExtensionCohomology.lean)):
  - `not_iteratedCrossedProd_simple_of_mul_eq_zero`: no nontrivial commutative algebra with `∀ a b, a * b = 0` is isomorphic to any iterated crossed product of strictly simple Jordan algebras.
  - `not_exists_iteratedCrossedProd_simple_oneDimJordan_zero`: `OneDimJordan k 0` has `Module.finrank k (OneDimJordan k 0) = 1` yet is not isomorphic to any iterated crossed product of strictly simple Jordan algebras.
- **Formalization**: Replacing strict simplicity by ideal-simplicity (`IsIdealSimpleJordanAlgebra`: nontrivial with no proper nonzero Jordan ideals, equivalent by `isIdealSimpleJordanAlgebra_iff` to being either strictly simple or isomorphic to `OneDimJordan k 0`) yields the complete finite-dimensional decomposition `exists_iteratedCrossedProd_idealSimple` in [`ExtensionCohomology.lean`](Papers/arxiv_2107_04970/ExtensionCohomology.lean).

### 3. Omitted `ε` factors and `ε = 0` bijection in `1`-dimensional non-abelian cohomology (`main.tex:1419–1455`, `161–162`, `276`)

- **Compiled location**: Section 3 (``), Example `` (`main.tex:1408–1455`), together with the Abstract (`main.tex:161–162`) and Introduction (`main.tex:273–278`) of `arXiv:2107.04970v4`.
- **Issue**:
  1. The printed system (`main.tex:1419–1425`, captured literally by `SatisfiesPaperOneDimEqs`) includes the spurious equation `ε D(a_0) = D(a_0)` (`main.tex:1420`) and omits factors of `ε` in the `(CP5)` equations (`main.tex:1421–1424`), effectively specializing to `ε = 1` while claiming the system holds for `ε ∈ {0, 1}`.
  2. Setting `A = k^n_0` (abelian `n`-dimensional Jordan algebra) and `ε = 0`, `main.tex:1449–1454` asserts `H^2_nab(k_0, k^n_0) ≅ { D ∈ M_n(k) | 2 D^3 - 3 D^2 + D = 0 }`, claiming `a_0 = 0`, `D(a) + 2 D^2(a) = 3 D^2(a)`, and trivial equivalence `D' = D`. The Abstract (`161–162`) and Introduction (`276`) likewise state `H^2_nab(k, k^n) ≅ { D ∈ M_n(k) | 2 D^3 - 3 D^2 + D = 0 }` without specifying `k_1` (`ε = 1`).
  3. At `ε = 0` over an abelian algebra `A`, the true crossed-system conditions are `D^2(a_0) = 0` and `D^3 = 0` (with no constraint `a_0 = 0` and no linear/quadratic term `3 D^2 - D`), modulo `(D, a_0) ≈ (D, a_0 - 2 D r)`.
- **Formal counterexamples** (in [`OneDimCohomology.lean`](Papers/arxiv_2107_04970/OneDimCohomology.lean)):
  - `paper_1420_1422_counterexample`: on `CommJordan.Abelian (Fin 2 → ℚ)` with `D = ![![0, 1], ![0, 0]]` and `a_0 = ![0, 1]`, `(D, a_0)` gives a valid crossed system over `OneDimJordan ℚ 0`, yet `(0 : ℚ) • D a_0 ≠ D a_0` and `main.tex:1421–1422` fails at `a = a_0`, so `¬ SatisfiesPaperOneDimEqs 0 D a_0`.
  - `paper_1423_1424_counterexample`: on the `4`-dimensional nilpotent algebra `Nilp4` (`e_0 * e_1 = e_2`), `D(x) = x_2 e_3` with `a_0 = 0` gives a valid crossed system over `OneDimJordan ℚ 0`, yet `main.tex:1423–1424` fails at `(e_0, e_1)`, so `¬ SatisfiesPaperOneDimEqs 0 D 0`.
  - `paper_h2nab_zero_matrix_counterexamples`:
    1. At `n = 1`, `D = 1` satisfies `2 D^3 - 3 D^2 + D = 0`, yet `(D, 0)` is not a crossed system over `OneDimJordan ℚ 0`.
    2. At `n = 2`, `D = ![![0, 1], ![0, 0]]` with `a_0 = 0` is a crossed system over `OneDimJordan ℚ 0`, yet `2 D^3 - 3 D^2 + D ≠ 0`.
    3. `IsEmpty (JordanH2Nab ℚ (OneDimJordan ℚ 0) (CommJordan.Abelian (Fin 1 → ℚ)) ≃ { D : Matrix (Fin 1) (Fin 1) ℚ // 2 D^3 - 3 D^2 + D = 0 })`: the cohomology set on the left is infinite (`a_0` ranges freely over `ℚ` when `D = 0`) whereas the cubic locus on the right is finite (`D_00 ∈ {0, 1/2, 1}`).
- **Adjusted formulations** (in [`OneDimCohomology.lean`](Papers/arxiv_2107_04970/OneDimCohomology.lean)):
  - General `1`-dimensional extensions (`k_ε`): `isCrossedSystem_oneDim_iff` (the `7`-equation characterization restoring all `ε` factors and dropping `ε D(a_0) = D(a_0)`) and `jordanH2NabEquivOneDim`.
  - General abelian `A` (`a * b = 0`, arbitrary `ε`): `isCrossedSystem_oneDim_of_mul_eq_zero_iff` (`D(D a_0) = ε • D a_0` and `2 D^3 - 3 ε D^2 + ε^2 D = 0`).
  - `ε = 1` matrix theorem: `jordanH2NabOneAbelianFinEquiv` and `jordanExtOneAbelianFinEquiv` establish `H^2_nab(k_1, k_0^n) ≃ Ext(k_1, k_0^n) ≃ { D ∈ M_n(k) // 2 D^3 - 3 D^2 + D = 0 }`.
  - `ε = 0` matrix theorem: `jordanH2NabZeroEquivOfMulEqZero` and `jordanH2NabZeroAbelianFinEquiv` classify `H^2_nab(k_0, k_0^n)` by `ZeroAbelianMatrixDatum` (`D^3 = 0`, `D^2 a_0 = 0`) modulo `(D, a_0) ≈ (D, a_0 - 2 D r)`.

## Source & Attribution

- **Title**: *Unified products for Jordan algebras. Applications*
- **Author(s)**: A. L. Agore, G. Militaru
- **Copyright**: Copyright © 2023 A. L. Agore, G. Militaru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.04970 (`arXiv:2107.04970v4`); DOI: https://doi.org/10.1016/j.jpaa.2022.107268; Journal of Pure and Applied Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, construction, proposition, theorem, corollary, and mathematical example in `main.tex` (`arXiv:2107.04970v4`) is formalized inside `namespace Papers.arxiv_2107_04970` on canonical `Mathlib` and `PaperLib` carriers (`CommJordan.IsRightAction`, `CommJordan.IsLeftAction`, `CommJordan.Abelian`, `CommJordan.IsMatchedPair`, `CommJordan.Bicrossed`, `CommJordan.JordanIdeal`, `SpinFactor`, `NormSymAlg`, `LinearMap.BilinAlg`, `NonAssocAlgebra.IsSimple`).
- All declarations compile cleanly under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- Three mathematical inaccuracies in `arXiv:2107.04970v4` (concerning omitted `(E8)` compatibility relations in the abelian flag classification, strict simplicity in the `1`-dimensional base case of iterated crossed products, and omitted `ε` factors / `ε = 0` claims in `1`-dimensional non-abelian cohomology) are formally shown not to hold as stated via counterexample on genuine Jordan algebras and amended in the corresponding modules; see `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2107_04970.lean`](Papers/arxiv_2107_04970/): Root umbrella module re-exporting all 12 submodules.
- [`Preliminaries.lean`](Papers/arxiv_2107_04970/Preliminaries.lean): Section 1 — polarization map `polarizationMap`, sum criterion `isCommJordan_iff_polarizationMap_sum_eq_zero`, Jordan actions and Jacobson representations (`leftJordanActionEquivJacobsonRep`, `rightJordanActionEquivJacobsonRep`, `isLeftAction_of_normSymAlgHom`), extensions `JordanExtension`, Short Five Lemma `JordanExtension.equivOfComm`, and `JordanExt`.
- [`JordanQuotient.lean`](Papers/arxiv_2107_04970/JordanQuotient.lean): `1`-dimensional Jordan algebras `OneDimJordan k ε`, separation `isEmpty_oneDimJordan_zero_equiv_one`, classification dichotomy `oneDim_jordan_dichotomy`, quotient Jordan algebras `JordanQuotient I`, universal property `JordanQuotient.liftQ`, and simplicity of maximal-ideal quotients `JordanQuotient.no_proper_nonzero_ideal_of_isCoatom`.
- [`UnifiedProduct.lean`](Papers/arxiv_2107_04970/UnifiedProduct.lean): Section 2 — Jordan algebra structures `JordanStructOn`, classifying quotient `Jext ι`, extending data `ExtendingDatum`, unified products `UnifiedProd`/`JordanUnifiedProd`, Theorem 2.4 (`isJordanExtendingStruct_iff_E1_to_E8`), spin factor recovery (`spinFactorUnifiedProdEquiv`, `spinFactor_isSpecial`, `spinFactor_simple`), and bicrossed products (`isJordanExtendingStruct_of_cocycle_eq_zero_iff`, `jordanUnifiedProdBicrossedEquiv`).
- [`ExtendingStructures.lean`](Papers/arxiv_2107_04970/ExtendingStructures.lean): Section 2 — retraction reconstruction (`retractionExtendingDatum`, `retractionJordanStruct`, `exists_unifiedProd_equiv_of_compl`, `exists_unifiedProd_equiv_of_subalgebra`), stabilizing morphisms `StabilizingHomPair`, equivalence `JordanExtendingStruct.Equiv`, and main classification theorem `jClassEquivJext`.
- [`FlagAlgebras.lean`](Papers/arxiv_2107_04970/FlagAlgebras.lean): Section 2 (Flag Jordan algebras) — ascending chains `IsFlagChain`, `IsFlagExtendingSubalgebra`, `IsFlagJordanAlgebra`, dimension additivity `IsFlagChain.finrank_eq`, flag data `PreFlagDatum`/`IsFlagDatum`/`FlagDatum`/`FlagAlgebra`, and the `1`-dimensional bijection `jordanExtendingStructEquivFlagDatumOfFinrankOne`.
- [`FlagClassification.lean`](Papers/arxiv_2107_04970/FlagClassification.lean): Section 2 — `(E1)`–`(E7)` characterization `preFlagDatum_satisfiesE1_to_E7_iff`, codimension-one characterization `codim_one_of_injective_iff_exists_flagAlgebra`, `FlagClass`, classification `flagClassEquivJext`, and the strictly non-associative `2`-dimensional witness `isFlagJordanAlgebra_peirceHalf`.
- [`FlagAbelian.lean`](Papers/arxiv_2107_04970/FlagAbelian.lean): Section 2 (Abelian flag specialization, Note 1 disproof & repair) — `isFlagDatum_iff_of_mul_eq_zero`, vanishing `preFlagDatum_lam_eq_zero_of_isFlagDatum`, `FlagAbelianDatum`/`FlagAbelianMatrixDatum`, `flagClassAbelianFinEquiv`, refutations `paperF2_counterexample`/`paperF1_counterexample`, and `3`-dimensional witness `abelianMatrixWitness_not_associative`.
- [`ArtinInvariants.lean`](Papers/arxiv_2107_04970/ArtinInvariants.lean): Section 2 (Artin-type theorem) — twisted products `IsTwistedStruct`, invariant subalgebra `invariantSubalgebra`, trace operator `traceLinearMap`, Artin-type reconstruction `exists_twistedUnifiedProd_equiv_of_compl`, and cyclic trace kernel `ker_traceLinearMap_eq_range_id_sub`.
- [`ArtinWitnesses.lean`](Papers/arxiv_2107_04970/ArtinWitnesses.lean): Non-associative spin-factor witnesses instantiating the Artin-type theorem (`artin_and_hilbert_spinSwap01`) and cyclic-shift actions with simultaneously nonzero cocycle, multiplication, and right action (`cocycle_and_mulV_ne_zero_spinTripleCycle`).
- [`CrossedProduct.lean`](Papers/arxiv_2107_04970/CrossedProduct.lean): Section 3 — crossed systems `(CP1)`–`(CP5)` (`PreCrossedSystem`, `IsCrossedSystem`, `isCrossedSystem_iff_CP1_to_CP5`, `CrossedSystem`), crossed products `CrossedProd`, ideal `CrossedProd.idealA`, functoriality, and complement-based ideal reconstruction (`exists_crossedProd_equiv_of_ideal`).
- [`ExtensionCohomology.lean`](Papers/arxiv_2107_04970/ExtensionCohomology.lean): Section 3 (Note 2 disproof & repair, extensions & cohomology) — quotient ideal reconstruction (`exists_crossedProd_jordanQuotient_equiv_of_ideal`), refutation `not_exists_iteratedCrossedProd_simple_oneDimJordan_zero`, sharp ideal-simple decomposition `exists_iteratedCrossedProd_idealSimple`, `exists_crossedProd_cohomologous`, `JordanH2Nab`, and `jordanH2NabEquivExt`.
- [`OneDimCohomology.lean`](Papers/arxiv_2107_04970/OneDimCohomology.lean): Section 3 (`H^2_nab(k_ε, A)`, Note 3 disproof & repair) — general `7`-equation characterization `isCrossedSystem_oneDim_iff`, `jordanH2NabEquivOneDim`, sharp `ε = 1` matrix theorem `jordanH2NabOneAbelianFinEquiv`, sharp `ε = 0` classification `jordanH2NabZeroAbelianFinEquiv`, and counterexamples `paper_1420_1422_counterexample`, `paper_1423_1424_counterexample`, and `paper_h2nab_zero_matrix_counterexamples`.

## Source-to-Lean Correspondence

| Paper Location (`main.tex`) | Mathematical Result | Lean Declaration(s) |
|---|---|---|
| Sec. 1, ``–`` | Polarization map and Jordan criterion on sums | `polarizationMap`, `polarizationMap_eq_zero`, `isCommJordan_iff_polarizationMap_sum_eq_zero` |
| Sec. 1, ``, `` | Jordan bimodule actions and Jacobson reps | `leftJordanActionEquivJacobsonRep`, `rightJordanActionEquivJacobsonRep`, `isLeftAction_of_normSymAlgHom` |
| Sec. 1, `` | Jordan algebra extensions and equivalence | `JordanExtension`, `JordanExtension.Cohomologous`, `JordanExtension.equivOfComm`, `JordanExt` |
| Sec. 2, ``, `` | Extending structures and unified products | `JordanStructOn`, `Jext`, `ExtendingDatum`, `UnifiedProd`, `JordanExtendingStruct`, `JordanUnifiedProd` |
| Sec. 2, `` | Spin factors as unified products | `spinFactorExtendingDatum`, `spinFactorUnifiedProdEquiv`, `spinFactor_isSpecial`, `spinFactor_simple` |
| Sec. 2, `` | Characterization via `(E1)`–`(E8)` | `ExtendingDatum.SatisfiesE1`–`SatisfiesE8`, `isJordanExtendingStruct_iff_E1_to_E8` |
| Sec. 2, `` | Zero-cocycle case and bicrossed products | `isJordanExtendingStruct_of_cocycle_eq_zero_iff`, `isJordanExtendingStruct_iff_isCommJordan_and_isMatchedPair`, `jordanUnifiedProdBicrossedEquiv` |
| Sec. 2, `` | Reconstruction via linear retraction | `retractionExtendingDatum`, `retractionJordanStruct`, `retractionUnifiedProdEquiv`, `exists_unifiedProd_equiv_of_compl` |
| Sec. 2, ``, ``, `` | Stabilizing morphisms and `J_A(V, A) ≃ Jext` | `StabilizingHomPair`, `stabilizingHomEquiv`, `JordanExtendingStruct.Equiv`, `JClass`, `jClassEquivJext` |
| Sec. 2, ``–`` | Flag Jordan algebras and `1`-dim unified products | `IsFlagChain`, `IsFlagJordanAlgebra`, `PreFlagDatum`, `FlagDatum`, `FlagAlgebra`, `jordanExtendingStructEquivFlagDatumOfFinrankOne` |
| Sec. 2, ``–`` | Codimension-one and flag classifications | `preFlagDatum_satisfiesE1_to_E7_iff`, `codim_one_of_injective_iff_exists_flagAlgebra`, `FlagClass`, `flagClassEquivJext` |
| Sec. 2, Example `A := k^n` (`1033–1075`) | Abelian flag classification (repaired; Note 1) | `isFlagDatum_iff_of_mul_eq_zero`, `FlagAbelianDatum`, `FlagAbelianMatrixDatum`, `flagClassAbelianFinEquiv` |
| Sec. 2, ``, `` | Twisted products, Artin theorem, cyclic trace | `IsTwistedStruct`, `invariantSubalgebra`, `traceLinearMap`, `exists_twistedUnifiedProd_equiv_of_compl`, `ker_traceLinearMap_eq_range_id_sub` |
| Sec. 3, `` | Crossed systems `(CP1)`–`(CP5)` and ideals | `PreCrossedSystem`, `IsCrossedSystem`, `isCrossedSystem_iff_CP1_to_CP5`, `CrossedProd`, `exists_crossedProd_equiv_of_ideal` |
| Sec. 3, `` | Iterated crossed products (repaired; Note 2) | `IteratedCrossedProd`, `not_exists_iteratedCrossedProd_simple_oneDimJordan_zero`, `exists_iteratedCrossedProd_idealSimple` |
| Sec. 3, ``–`` | Extension classification via `H^2_nab(V, A)` | `exists_crossedProd_cohomologous`, `CrossedSystem.Cohomologous`, `JordanH2Nab`, `jordanH2NabEquivExt` |
| Sec. 3, ``, Abstract, Intro | `H^2_nab(k_ε, A)` and `k_0^n` (repaired; Note 3) | `isCrossedSystem_oneDim_iff`, `jordanH2NabEquivOneDim`, `jordanH2NabOneAbelianFinEquiv`, `jordanH2NabZeroAbelianFinEquiv` |
