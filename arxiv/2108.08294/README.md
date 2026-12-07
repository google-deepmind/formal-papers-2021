# Representations and Cohomologies of Relative Rota-Baxter Lie Algebras and Applications (`arXiv:2108.08294`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `main.tex` (Jun Jiang and Yunhe Sheng, *Representations and cohomologies of relative Rota-Baxter Lie algebras and applications*, `arXiv:2108.08294`, DOI `10.1016/j.jalgebra.2022.03.027`, *Journal of Algebra*).

### Note

None. Every definition, proposition, theorem, and example statement in Sections 2–6 of `main.tex` is mathematically sound and formalized as stated (generalized from characteristic-zero vector spaces to arbitrary commutative rings `R`, with linear sections in Theorems 4.6 and 6.13 treated both for split extensions over any `R` and unconditionally whenever the base modules are projective over `R`).

### Minor Proof-Display Notes

The following minor typographical slips occur inside displayed proof lines or intermediate prose in `main.tex` and do not affect any formal statement:

- **Proof of Theorem 4.4 (`main.tex` lines 1016–1018)**: writes `x, y` instead of `x₁, x₂` in the intermediate expansion; formalized with `x₁, x₂` in `RelRBSection.twoCochain_mem_ker_dRelRB`.
- **Proof of Theorem 4.4 (`main.tex` line 1071)**: omits `ρ_h(x)(N(y)) - ρ_h(y)(N(x))` from the middle step of `-N([x, y]) = ... = d_CE N(x, y)` when `ρ_h ≠ 0`, while the full identity `ω' - ω = d_CE N` holds identically (`RelRBSection.twoCochain_sub_eq_dRelRB`).
- **Section 5 (`main.tex` line 1322)**: writes `-f_{V₁}(z, x, ρ(y)u)` in the expanded `3`-cocycle display, which agrees with `+f_{V₁}(x, z, ρ(y)u)` by skew-symmetry of `f_{V₁}` (`mem_ker_dRelRB_three_iff`).
- **Proof of Theorem 6.13 (`main.tex` lines 1503–1506)**: writes `V ⊕ W` and `u ∈ V, ξ ∈ W` (carried over from Theorem 4.6) where `g ⊕ h` and `x ∈ g, α ∈ h` are intended; formalized on `g × h` (`rbExtOfTwoCocycle`).

## Source & Attribution

- **Title**: *Representations and cohomologies of relative Rota-Baxter Lie algebras and applications*
- **Author(s)**: Jun Jiang, Yunhe Sheng
- **Copyright**: Copyright © 2022 Jun Jiang, Yunhe Sheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.08294 (`arXiv:2108.08294v1`); DOI: https://doi.org/10.1016/j.jalgebra.2022.03.027; Journal of Algebra (Rank #77)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: `NOTICE` identifies the source as `arXiv:2108.08294` without a separate `vN` version suffix, matching the published *Journal of Algebra* DOI `10.1016/j.jalgebra.2022.03.027`.)*

## Scope & Verification Summary

- **Coverage**: 100% of compiled definitions, propositions, theorems, examples, and remarks in Sections 2–6 of `main.tex` (1,627 lines up to `\end{document}`).
- **Axioms**: Proved entirely under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`s and zero external pillar axioms.
- **Ring generality**: The paper states its constructions over characteristic-zero vector spaces (real/complex finite-dimensional spaces). The formalization proves every result over an arbitrary commutative ring `R` (with no characteristic or finite-dimensionality restriction). In the abelian extension classifications (Theorems 4.6 and 6.13), isomorphism classes of split abelian extensions correspond bijectively to `ℋ²` over every commutative ring `R`, and isomorphism classes of all abelian extensions correspond bijectively to `ℋ²` whenever the base `R`-modules are projective (in particular, over every field `K`).

## Canonical Shared Foundations Used

- **Mathlib**: `LieRing`, `LieAlgebra`, `LieModule`, `LieDerivation`, `LieAlgebra.IsExtension`, `IsLieAbelian`, `LieModule.IsTrivial`, `Module.Projective`, `AlternatingMap`, `CochainComplex (ModuleCat R) ℕ`, `ShortComplex.ShortExact`, `HomologicalComplex.HomologySequence`.
- **TauCeti**: `TauCeti.LieModule.Cohomology.{d, cochainComplex, cohomology, oneCochainEquiv, twoCochainEquiv}`, `TauCeti.heisenberg`.
- **PaperLib**:
  - `PaperLib.Algebra.NonAssociative.RotaBaxter.Basic` (`IsRotaBaxterOp`, `IsLieRotaBaxterOp`, `lowerToUpperMatrixEnd`)
  - `PaperLib.Algebra.NonAssociative.RotaBaxter.PreLieModule` (`LeftPreLieAlgebra.{IsLeftPreLieModule, IsLeftPreLieModule.toLieHom, IsLeftPreLieModule.diffLieHom, thetaDual, varthetaDual}`)
  - `PaperLib.Algebra.NonAssociative.RotaBaxter.PreLieCohomology` (`LeftPreLieAlgebra.{preLieCochain, dPreLie, cochainComplex, cohomology}`)
  - `PaperLib.Algebra.Lie.LieTwoAlgebra` (`LieAlgebra.{LieTwoAlgebra, LieTwoHom, TwoTermComplex.EndZero, TwoTermComplex.endDelta, TwoTermComplex.endLieTwo, LieTwoRep, heisenbergSkeletal}`, `LieAlgebra.LieTwoAlgebra.{adjointRep, IsSkeletal, SkeletalZero, SkeletalOne, skeletalFiberEquivThreeCocycle}`)

## Module Overview & Source Correspondence

| Module | Paper Section | Key Formalized Items |
|:--- |:--- |:--- |
| `Papers/arxiv_2108_08294/Defs.lean` | Sec. 2 (Def. 2.1–Prop. 2.9) | `IsRelRotaBaxterOp`, `RelRBHom`, `RelRBEquiv`, `EndZeroTargetHom`, `endZeroOmega`, `IsRelRotaBaxterRep`, `adjMu`, `SemidirectLie`, `SemidirectMod`, `semidirectRelRB`, `dualMu`, `coadjointMu`, `RelRBPreLie`, `relRBPreLieTheta`, `relRBPreLieVartheta`, `isLeftPreLieModule_relRBPreLie` |
| `Papers/arxiv_2108_08294/CohomologyCE.lean` | Sec. 3.1 (Differentials & CE proofs) | `lieRepCochain`, `relRBOpCochain`, `relRBCochain`, `deltaLieRep`, `dRelRBOp`, `hMap`, `deltaLieRep_d`, `dRelRBOp_d`, `dRelRBOp_hMap_add_hMap_deltaLieRep` |
| `Papers/arxiv_2108_08294/Cohomology.lean` | Sec. 3.1 (Thm. 3.1–Rmk. 3.4) | `dRelRB`, `dRelRB_dRelRB`, `dRelRBAdj`, `dRelRBAdj_dRelRBAdj`, `semidirectCochainIncl`, `cochainComplex`, `cohomology`, `opCochainComplex`, `opCohomology`, `lieRepCochainComplex`, `lieRepCohomology`, `adjCochainComplex`, `adjCohomology`, `firstCohomologyEquivKer`, `mem_ker_dRelRB_{one,two,three}_iff` |
| `Papers/arxiv_2108_08294/CohomologyMaps.lean` | Sec. 3.2 (Def. 3.5–Thm. 3.9) | `RelRBDerivation`, `RBDerivation`, `relRBDerivationEquivOneCocycle`, `semidirectRBOp`, `relRBDerivationEquivSemidirect`, `cochainShortComplex`, `shortExact_cochainShortComplex`, `homology_exact{₁,₂,₃}`, `connectingMap_apply`, `xiLinearMap`, `xiCochainHom`, `xiCohomologyMap` |
| `Papers/arxiv_2108_08294/AbelianExtension.lean` | Sec. 4 (Def. 4.1–4.5, Prop. 4.3, Thm. 4.4) | `RelRBExtension`, `RelRBSection`, `indRhoH`, `indRhoW`, `indMu`, `isRelRotaBaxterRep_induced`, section independence, `twoCochain`, `twoCochain_mem_ker_dRelRB`, `twoCochain_sub_eq_dRelRB`, `RelRBExtEquiv` |
| `Papers/arxiv_2108_08294/AbelianExtensionClass.lean` | Sec. 4 (Thm. 4.6) | `TwistedLie`, `TwistedMod`, `extOfTwoCocycle`, `extOfTwoCocycle_equiv_of_cohomologous`, `splitAbelianExtEquivSecondCohomology`, `abelianExtEquivSecondCohomology` |
| `Papers/arxiv_2108_08294/RelativeRBLieTwo.lean` | Sec. 5 (Def. 5.5, Thm. 5.6) | `RelRBOpLieTwo`, `IsSkeletalRelRBLieTwo`, `SkeletalRepV0`, `SkeletalRepV1`, `isRelRotaBaxterOp_skeletalT0`, `isRelRotaBaxterRep_skeletalT1`, `skeletalThreeCocycle`, `ofThreeCocycleLieTwo`, `ofThreeCocycleRep`, `ofThreeCocycleRelRBOp`, `skeletalRelRBLieTwoEquivThreeCocycle` |
| `Papers/arxiv_2108_08294/RotaBaxterSpecialization.lean` | Sec. 6.1–6.2 (Def. 6.1–Prop. 6.9) | `IsLieRotaBaxterRep`, adjoint/dual/coadjoint/semidirect reps, associative RB-module consistency, `rbCochain`, `dRB`, `rbCochainIncl`, `dRB_dRB`, `rbCochainComplex`, `rbCohomology`, `rbDerivationEquivOneCocycle` |
| `Papers/arxiv_2108_08294/RotaBaxterApplications.lean` | Sec. 6.3–6.4 (Def. 6.10–Thm. 6.15) | `RBLieAbelianExtension`, `RBLieSection`, `rbExtOfTwoCocycle`, `splitRBLieAbelianExtEquivSecondCohomology`, `rbAbelianExtEquivSecondCohomology`, `RBLieTwoOp`, `rbSkeletalThreeCocycle`, `ofThreeCocycleRBLieTwo`, `skeletalRBLieTwoEquivThreeCocycle` |
| `Papers/arxiv_2108_08294/Witnesses.lean` | Secs. 2–6 (Non-vacuity) | Concrete `[CommRing R] [Nontrivial R]` witnesses: `lowerToUpperMatrixEnd`, `endZeroOmega`, nonzero `RelRBPreLie`, nontrivial `H¹`/`RBDerivation`/`RelRBDerivation`, `connectingMap ≠ 0`, Heisenberg `H²` and non-split extensions, skeletal non-strict `heisenbergSkeletal` `H³`, associative RB module |
| `Papers/arxiv_2108_08294.lean` | Entrypoint | Top-level module importing all submodules |
