# The Algebraic and Geometric Classification of Nilpotent Left-Symmetric Algebras (`arXiv:2106.00336`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The algebraic and geometric classification of nilpotent left-symmetric algebras*
- **Author(s)**: Jobir Adashev, Ivan Kaygorodov, Abror Khudoyberdiyev, Aloberdi Sattarov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2106.00336 (`arXiv:2106.00336v1`); DOI: https://doi.org/10.1016/j.geomphys.2021.104287; Elsevier Mathematics Journals (Rank #180)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, classifications, cohomology tables, degenerations, non-degenerations, Krull dimension bounds, and both main theorems (**Theorem A** and **Theorem B**, plus the non-rigidity statement from the Abstract) from `main.tex` (identified in `NOTICE` as `arXiv:2106.00336` and DOI `10.1016/j.geomphys.2021.104287`, with no separate `vN` tag or `arxiv_metadata.json`).

Every theorem is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s. In particular, the cited external orbit-closure classification of 4-dimensional complex nilpotent Novikov algebras (Karimjanov–Kaygorodov–Khudoyberdiyev 2019, `main.tex:1212-1220`) is proved from scratch in `NovikovNormalForm.lean` and `NovikovReduction.lean`.

All declarations live inside `namespace Papers.arxiv_2106_00336` and are built directly on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`AlgebraVariety.AlgStruct`, `nilpotentLeftSymmVariety`, `nilpotentNovikovVariety`, `zariskiTopology`, `irreducibleComponentsIn`, `topologicalKrullDim`, `IsRigidIn`, `DegeneratesTo`, `FamilyDegeneratesTo`, `Grassmannian`, `TauCeti.derivationLieAlgebra`).

Several printed formulas and unqualified statements in `main.tex` fail as written; each has a compiling Lean counterexample and verified repair recorded in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Section | Contents and Key Theorems |
| :--- | :--- | :--- |
| `CentralExtensions.lean` | Sec 1.1 (`main.tex:194-395`) | `cocycles`, `coboundaries`, `SecondCohomology`, `CentralExtension`, `lemma1_annihilator_decomposition`, `HasAnnihilatorComponent`, `IsNonSplitCentralExtension`, `goodGrassmannian`, `nonempty_algEquiv_centralExtension_iff_cohomOrbit_eq`, `novikovGoodGrassmannian`, `nonNovikovGoodGrassmannian`. |
| `LowDimModels.lean` | Sec 1.2–1.3 (`main.tex:399-437`) | `mkAlgStruct`, `deltaForm`, `bilinFormEquivMatrix`, nilpotency bridge (`nilpotentIdentities` vs `lowerCentralSubmodule`), `L2s_01`, `L3s_01`–`L3s_06`, and full 1D/2D/3D nilpotent LSA classifications (`dim1_nilpotent_lsa_classification`, `dim2_nilpotent_lsa_classification`, `dim3_nilpotent_lsa_classification`, `nilpotentLeftSymmVariety_eq_nilpotentNovikovVariety_le_three`). |
| `Cohomology3D.lean` | Sec 1.4.1 (`main.tex:442-495`) | `deltaCocycle`, `H²_L = H²_N` for `0_n` and `L^{2*}_{01}`, full Table of `H²_N` and `H²_L` for `L^{3*}_{01}`–`L^{3*}_{06}` (including Remark 1 on `L^{3*}_{04}(0)`). |
| `Models.lean` | Sec 1.4–2.3 (`main.tex:569-1220`) | Multiplication tables, polynomial families, left-symmetry, nilpotency, and non-Novikov/Novikov variety membership for `L^4_{01}`–`L^4_{24}`, `N^4_{20}`, `N^4_{22}`, and printed-`N^4_{22}` counterexample (`not_isLeftSymmetric_N4_22_printed`, `N4_22_printed_not_mem_nilpotentLeftSymmVariety`). |
| `CentralExtensionsLow.lean` | Sec 1.4.2–1.4.4 (`main.tex:498-765`) | Automorphism groups, orbit decompositions, distinctness, and classifications for `L^{3*}_{01}` (`L^4_{01}`–`L^4_{04}`), `L^{3*}_{02}` (`L^4_{05}`–`L^4_{08}`), and `L^{3*}_{03}` (`L^4_{09}`–`L^4_{10}`), with Sec 1.4.3 errata counterexamples/repairs. |
| `CentralExtensionsParam.lean` | Sec 1.4.5 (`main.tex:768-879`) | Orbit decomposition and classification for `L^{3*}_{04}(λ)` (`λ ≠ 0`) yielding `L^4_{11}`–`L^4_{16}`, including the `λ = 1/4` parameter coincidence (`L3s_04_quarter_pairs_eq`). |
| `CentralExtensionsParam05.lean` | Sec 1.4.6 (`main.tex:882-975`) | Orbit decomposition and classification for `L^{3*}_{05}` yielding `L^4_{17}`–`L^4_{21}`, including `L^4_{21}(-α) ≅ L^4_{21}(α)` (`L3s_05_W21_neg_orbit_eq`, `L4_21_neg_isomorphic`). |
| `CentralExtensionsHigh.lean` | Sec 1.4.7 (`main.tex:978-1043`) | Orbit decomposition and classification for `L^{3*}_{06}(λ)` yielding `L^4_{22}`, `L^4_{23}`, and `L^4_{24}`. |
| `ClassificationA.lean` | Sec 1.5 (`main.tex:1049-1126`) | **Main Theorem A**: `theoremA_algebraic_classification`, proving every 4D complex nilpotent LSA is either Novikov or isomorphic to one of `L^4_{01}`–`L^4_{24}`. |
| `ClassificationADistinct.lean` | Sec 1.4–1.5 | Separation of all 24 non-Novikov families from `nilpotentNovikovVariety ℂ 4` (`nonNovikovFamily_not_isomorphic_novikov`) and complete exact isomorphism criterion `nonNovikovFamily_isomorphic_iff`. |
| `NovikovNormalForm.lean` | Sec 2.3 (`main.tex:1212-1220`) | 14-parameter strictly upper-triangular 4D nilpotent Novikov normal form `UpperTriNovikov` and Zariski closure reductions for Branches `A1`, `F_M100`, and `A2`. |
| `NovikovReduction.lean` | Sec 2.3 (`main.tex:1212-1220`) | Branches `B1` and `B2` and unconditional proof of `nilpotentNovikovVariety_subset_closure` (`nilpotentNovikovVariety ℂ 4 ⊆ Cl(N^4_{20}) ∪ Cl(N^4_{22})`). |
| `DegenerationsLow.lean` | Sec 2.2–2.3 (`main.tex:1189-1270`) | `borelStability_degeneration` (Lemma `gmain`), derivation dimensions (`L^4_{12}`, `L^4_{21}`, `L^4_{23}` plus `finrank_derivationLieAlgebra_L4_23_eq_four`), and Table A Rows 1–12 with printed-basis errata and repairs. |
| `DegenerationsMid.lean` | Sec 2.3 (`main.tex:1272-1309`) | Polynomial-family irreducibility bridge `zariskiClosure_orbitUnion_L4_12_ne_zero` and Table A Rows 13–18 with Rows 15 and 17 errata and repairs. |
| `DegenerationsHigh.lean` | Sec 2.3 (`main.tex:1310-1340`) | Table A Rows 19–23 with Rows 19, 22, and 23 errata and repairs, plus `nonNovikovModels_subset_closure`, `zariskiClosure_orbitUnion_N4_20_subset_L4_12`, and `zariskiClosure_orbitUnion_N4_22_subset_L4_23`. |
| `GeometricInvariants.lean` | Sec 2.3 (`main.tex:1201-1207`) | Zariski irreducibility of `Cl(L^4_{12})`, `Cl(L^4_{21})`, `Cl(L^4_{23})`, all six non-degenerations `¬ (Cl(F_i) ⊆ Cl(F_j))`, and exact Krull dimension `15` for all three closures. |
| `GeometricClassification.lean` | Sec 2.3 & Abstract (`main.tex:1201-1207`) | **Main Theorem B**: `nilpotentLeftSymmVariety_eq_union_closures`, `irreducibleComponentsIn_nilpotentLeftSymmVariety`, `topologicalKrullDim_nilpotentLeftSymmVariety`, `not_isRigidIn_nilpotentLeftSymmVariety`, and `theoremB_geometric_classification`. |
| `Papers/arxiv_2106_00336.lean` | Root umbrella | Re-exports all 17 formalization modules under `Papers.arxiv_2106_00336`. |

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2106.00336`, DOI: `10.1016/j.geomphys.2021.104287`). Each discrepancy below fails mathematically as printed under the paper's standing hypotheses and has a formal counterexample and repaired theorem under standard Lean axioms.

### 1. Section 1.4.3 — Case 2 Coordinate Reduction of `L^{3*}_{02}` (`main.tex:648, 652, 658`)

- **Printed claim**: In Case 2 (`α₅ = ±i α₄`, `α₄ ≠ 0`), choosing `t = (α₁ y² - α₂ x² - α₃ x y) / (α₄ (x ± i y))` and `z = (-2 α₁ x y - 2 α₂ x y + α₃ (x² - y²) + α₄ (-y ± i x)) / (α₄ (x ± i y))` is claimed to produce `α₂^* = α₃^* = 0` and `α₁^* = -(α₁ + α₂ ± i α₃) (x² + y²)² / (x ± i y)²`.
- **Discrepancy**: The signs of the `α₁, α₂, α₄` terms in `t` and `z` fail to cancel `α₃^*`.
- **Counterexample**: At the representative `L3s_02_rep 2` (`α = ![0, 0, 0, 1, i]`) with `(x, y, s) = (1, 0, 1)`, `sec143_printed_t` and `sec143_printed_z` yield `α₃^* ≠ 0` (`CentralExtensionsLow.lean:884-898`, `not_alpha3_zero_sec143_printed`).
- **Repair**: Setting `y = 0`, `t = -α₂ x / α₄`, and `z = (α₃ - s i α₂) x / α₄` (`s² = 1`) zeroes both `α₂^*` and `α₃^*` while preserving `α₁^* = (α₁ + α₂ + s i α₃) x²` (`CentralExtensionsLow.lean:903-919`, `L3s_02_case2_repair`).

### 2. Section 1.4.3 — Diagonal Automorphism Action on `L^{3*}_{02}` (`main.tex:663-665`)

- **Printed claim**: The automorphism `φ = diag(1, -1, 1)` is claimed to satisfy both `φ(∇₄ + i ∇₅) = ⟨∇₄ - i ∇₅⟩` and `φ(∇₁ + ∇₄ + i ∇₅) = ⟨∇₁ + ∇₄ - i ∇₅⟩`.
- **Discrepancy**: For `φ = diag(1, -1, 1)`, `x = -1` and `y = 0` in the second automorphism type (`main.tex:595-599`), which multiplies `∇₁` by `-1` while mapping `∇₄ + i ∇₅` to `+(∇₄ - i ∇₅)`, sending `∇₁ + ∇₄ + i ∇₅` to `-∇₁ + ∇₄ - i ∇₅ ∉ span {∇₁ + ∇₄ - i ∇₅}`.
- **Counterexample**: `CentralExtensionsLow.lean:922-944`, `sec143_printed_diag_ne`.
- **Repair**: Using `φ₂(-1, 0, 0, 0) = diag(-1, 1, 1)` maps `∇₄ + i ∇₅ ↦ -(∇₄ - i ∇₅)` and `∇₁ + ∇₄ + i ∇₅ ↦ -(∇₁ + ∇₄ - i ∇₅)`, identifying the pairs of spanned subspaces (`CentralExtensionsLow.lean:948-960`, `sec143_diag_repair`).

### 3. Section 1.4.5 — Orbit Coincidence of `L^{3*}_{04}(1/4)` (`main.tex:847-857`)

- **Printed claim**: Section 1.4.5 states without excluding `λ = 1/4` that the six displayed orbit representatives for `L^{3*}_{04}(λ)` (`λ ≠ 0`) are distinct.
- **Discrepancy**: At `λ = 1/4`, `√(1 - 4λ) = 0`, so `1 - √(1 - 4λ) = 1 + √(1 - 4λ)`; hence `L^4_{13}(1/4) = L^4_{15}(1/4)` and `L^4_{14}(1/4) = L^4_{16}(1/4)`, leaving 4 distinct orbits rather than 6.
- **Counterexample & verification**: `CentralExtensionsParam.lean:633-641`, `L3s_04_quarter_pairs_eq` (and `ClassificationADistinct.lean:1056-1057`, `nonNovikovFamily_isomorphic_iff`).
- **Repair**: Pairwise distinctness of the six families holds precisely for `λ ∉ {0, 1/4}` (`CentralExtensionsParam.lean:850-855`, `L3s_04_models_pairwise_not_isomorphic`), with the exact coincidence `λ = 1/4` recorded in `nonNovikovFamily_isomorphic_iff`.

### 4. Section 1.4.6 — Parameter Symmetry `L^4_{21}(-α) ≅ L^4_{21}(α)` (`main.tex:954-960, 1107-1109`)

- **Printed claim**: The orbits `⟨∇₁ + α ∇₂ + ∇₄⟩` and resulting algebras `L^4_{21}(α)` are listed as distinct for all `α ∈ ℂ`.
- **Discrepancy**: The automorphism `φ` of `L^{3*}_{05}` with `(x, y, z) = (-1, 0, 0)` maps `∇₁ + (-α) ∇₂ + ∇₄` to `-(∇₁ + α ∇₂ + ∇₄)`, so `L^4_{21}(-α) ≅ L^4_{21}(α)` for all `α ∈ ℂ`.
- **Counterexample & repair**: `CentralExtensionsParam05.lean:544-567` (`L3s_05_W21_neg_orbit_eq`, `L4_21_neg_isomorphic`); in the complete isomorphism classification `ClassificationADistinct.lean:1059` (`nonNovikovFamily_isomorphic_iff`), `L^4_{21}(α₁) ≅ L^4_{21}(α₂)` holds iff `α₁² = α₂²`.

### 5. Section 2.3 — Multiplication Table of `N^4_{22}(λ)` (`main.tex:1219`)

- **Printed claim**: In Section 2.3, the second Novikov family `N^4_{22}(λ)` is printed with `e₂ e₁ = λ e₄` alongside `e₁ e₁ = e₂`, `e₁ e₂ = e₃`, `e₁ e₃ = (2 - λ) e₄`, `e₂ e₂ = λ e₄`, `e₃ e₁ = λ e₄`.
- **Discrepancy**: With `e₂ e₁ = λ e₄`, the resulting algebra violates the left-symmetric identity at `(e₁, e₂, e₁)` (`2 λ e₄ = 0`) whenever `λ ≠ 0`.
- **Counterexample**: `Models.lean:881-909, 1436-1438` (`N4_22_printed`, `not_isLeftSymmetric_N4_22_printed`, `N4_22_printed_not_mem_nilpotentLeftSymmVariety`).
- **Repair**: Replacing `e₂ e₁ = λ e₄` with `e₂ e₁ = λ e₃` defines the genuine 4D nilpotent Novikov algebra `N4_22` (`Models.lean:863-878, 1422-1432`, `N4_22_mem_nilpotentNovikovVariety`), matching Karimjanov–Kaygorodov–Khudoyberdiyev (2019).

### 6. Section 2.3 — Derivation Dimension of `L^4_{23}(λ, α)` (`main.tex:1225`)

- **Printed claim**: Section 2.3 states unconditionally that `dim Der(L^4_{23}(λ, α)) = 3`.
- **Discrepancy**: Along the algebraic curve `λ ((λ - λ²) α + λ + 3) = 0` (for example at `(λ, α) = (0, 0)`, as well as along `α = (λ + 3) / (λ (λ - 1))` for `λ ∉ {0, 1}`), the derivation Lie algebra has dimension `4`, not `3`.
- **Counterexample**: `DegenerationsLow.lean:349-384` (`finrank_derivationLieAlgebra_L4_23_eq_four`, `finrank_derivationLieAlgebra_L4_23_zero_zero`).
- **Repair**: The inequality `3 ≤ dim Der(L^4_{23}(λ, α))` holds unconditionally (`DegenerationsLow.lean:297-317`, `three_le_finrank_derivationLieAlgebra_L4_23`), and `dim Der(L^4_{23}(λ, α)) = 3` holds off the exceptional locus (`DegenerationsLow.lean:321-339`, `finrank_derivationLieAlgebra_L4_23_eq_three`), which suffices for the Krull dimension lower bound `15 ≤ dim Cl(L^4_{23})` (`GeometricInvariants.lean`) and non-rigidity (`GeometricClassification.lean`).

### 7. Section 2.3, Table A — Printed Parametrized Bases (Rows 1, 2, 3, 15, 17, 19, 22, 23)

Eight parametrized basis formulas in Table A (`main.tex:1239-1338`) fail to witness the stated degenerations as printed:

1. **Row 1 (`L^4_{12}(t) → N^4_{20}(α)`, `main.tex:1240-1243`)**:
   - *Discrepancy*: `E₁^t` and `E₂^t` are swapped relative to `N^4_{20}(α)`, causing the `(0, 1, 2)` structure constant to converge to `0 ≠ 1` (and at `α = 0` the basis is singular).
   - *Counterexample & repair*: `not_eventuallyIsFamilyParametrizedBasis_row1_printed` (`DegenerationsLow.lean:486-540`); repaired by swapping `E₁^t, E₂^t` and specializing `α = t` at `α = 0` (`familyDegeneratesTo_L4_12_N4_20`, `DegenerationsLow.lean:543-660`).
2. **Row 2 (`L^4_{23}(*) → N^4_{22}(λ)`, `main.tex:1244-1246`)**:
   - *Discrepancy*: At `λ = 0`, `E₄^t = -t² e₄` yields `(0, 2, 3)` structure constant `4 - 2 t² → 4 ≠ 2`.
   - *Counterexample & repair*: `not_eventuallyIsFamilyParametrizedBasis_row2_printed_zero` (`DegenerationsLow.lean:685-719`); repaired at `λ = 0` using `E₄^t = -2 t² e₄` (`familyDegeneratesTo_L4_23_N4_22`, `DegenerationsLow.lean:722-885`).
3. **Row 3 (`L^4_{21}(-t) → L^4_{01}`, `main.tex:1247-1249`)**:
   - *Discrepancy*: The printed basis gives `(0, 0, 1)` structure constant `t⁻²`, which diverges as `t → 0`.
   - *Counterexample & repair*: `not_eventuallyIsFamilyParametrizedBasis_row3_printed` (`DegenerationsLow.lean:913-944`); repaired with an upper-triangular basis (`row3_repaired_basis`, `familyDegeneratesTo_L4_21_L4_01`, `DegenerationsLow.lean:947-997`).
4. **Row 15 (`L^4_{12}(*) → L^4_{14}(λ)`, `main.tex:1275-1284`)**:
   - *Discrepancy*: At `λ = -2, γ = 3`, the `(0, 1, 2)` structure constant is `3 (t - 2) / (4 t)`, which diverges as `1/t`.
   - *Counterexample & repair*: `not_eventuallyIsFamilyParametrizedBasis_row15_printed` (`DegenerationsMid.lean:276-335`); repaired via a quadratic parametrized basis (`row15_repaired_basis`, `familyDegeneratesTo_L4_12_L4_14`, `DegenerationsMid.lean:339-564`).
5. **Row 17 (`L^4_{12}(*) → L^4_{16}(λ)`, `main.tex:1291-1302`)**:
   - *Discrepancy*: At `λ = -2, γ = 3`, the `(0, 0, 3)` structure constant equals `32 / (t - 2)² → 8 ≠ 0`.
   - *Counterexample & repair*: `not_eventuallyIsFamilyParametrizedBasis_row17_printed` (`DegenerationsMid.lean:750-821`); repaired via the sign-flip symmetry `L^4_{16,param}(λ, γ) = L^4_{14,param}(λ, -γ)` applied to Row 15 (`familyDegeneratesTo_L4_12_L4_16`, `DegenerationsMid.lean:585-618`).
6. **Row 19 (`L^4_{21}(*) → L^4_{18}`, `main.tex:1310-1312`)**:
   - *Discrepancy*: The printed basis gives constant `(0, 2, 3)` structure constant `-3 ≠ -1`.
   - *Counterexample & repair*: `not_eventuallyIsFamilyParametrizedBasis_row19_printed` (`DegenerationsHigh.lean:208-254`); repaired via `row19_repaired_basis` (`familyDegeneratesTo_L4_21_L4_18`, `DegenerationsHigh.lean:257-330`).
7. **Row 22 (`L^4_{23}(*) → L^4_{22}(α)`, `main.tex:1318-1320`)**:
   - *Discrepancy*: The negative sign on the `e₄` coordinate of `E₂^t` causes the `(0, 0, 3)` structure constant to blow up as `2 / (9 t²)`.
   - *Counterexample & repair*: `not_eventuallyIsFamilyParametrizedBasis_row22_printed` (`DegenerationsHigh.lean:426-493`); repaired by flipping that sign (`row22_repaired_basis`, `familyDegeneratesTo_L4_23_L4_22`, `DegenerationsHigh.lean:497-582`).
8. **Row 23 (`L^4_{23}(*) → L^4_{24}(λ)`, `main.tex:1326-1337`)**:
   - *Discrepancy*: At `λ = 2`, the `(0, 0, 3)` structure constant is `(715 t + 456) / ((t + 2)² (5 t - 2) (5 t + 13)²)` which converges to `-57 / 169 ≠ 0`, and the denominators have a spurious `λ - 3` pole.
   - *Counterexample & repair*: `not_eventuallyIsFamilyParametrizedBasis_row23_printed` (`DegenerationsHigh.lean:739-829`); repaired by a pole-free basis for all `λ ∉ {0, 1}` (`row23_repaired_basis`, `familyDegeneratesTo_L4_23_L4_24`, `DegenerationsHigh.lean:833-945`).
