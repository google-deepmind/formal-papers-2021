# Counting Tripods on the Torus (`arXiv:2111.01891v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Counting Tripods on the Torus*
- **Author(s)**: Jayadev S. Athreya, David Aulicino, Harry Richman
- **Copyright**: Copyright © 2021 Jayadev S. Athreya, David Aulicino, Harry Richman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.01891 (`arXiv:2111.01891v1`, compiled source `Tripods_on_the_Torus_v7.tex`); DOI: https://doi.org/10.1007/s40598-022-00216-z; *Arnold Math. J.* 9 (2023) 359–379
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a `sorry`-free Lean 4 formalization of every compiled mathematical definition, lemma, proposition, theorem, corollary, and remark in *Counting Tripods on the Torus* (`arXiv:2111.01891v1`, `Tripods_on_the_Torus_v7.tex`). Every declaration in `Papers/arxiv_2111_01891/` lives inside `namespace Papers.arxiv_2111_01891` (under sub-namespace `TorusTripod`) and is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions.

**Non-theorem scope boundary**: Appendix A (Section A "Numerics", lines 1314–1382 of `Tripods_on_the_Torus_v7.tex`) consists solely of an experimental Sage script and floating-point numerical check (`tripod_counts(35) = 312488`) illustrating Theorem 1.1; as non-theorem experimental numerics, it is outside the formalized scope.

### Paper Modules (`Papers/arxiv_2111_01891/`)

All listed paper declarations live in `namespace Papers.arxiv_2111_01891` (and sub-namespace `TorusTripod`).

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `FermatSteiner.lean` | Section 2.1, Theorem 2.1, Lemma 2.2, Remark 2 | `fermatSteiner_positive_construction`, `torricelliFermatPoint_mem_segments_iff_allAnglesLe`, `fermatLength_eq_norm_torricelliPoint`, `fermatPoint_strict_and_arg_eq`, `triangleLength_le_two_mul_fermatObj`, `boundary_two_pi_div_three_arg_ne`, `negativelyOriented_arg_lt_arg_length_ne` |
| `Defs.lean` | Section 1, Definition 1.1 | `FlatTorus`, `torusMk`, `metricTripodGraph`, `ImmersedTripod`, `TripodEquiv`, `TorusTripod` |
| `TripodLifting.lean` | Sections 1 & 2.2 | `exists_lift_immersedTripod`, `lift_immersedTripod_unique`, `length`, `tripodPoint`, `image`, `minLegLength`, `maxLegLength` |
| `CanonicalLift.lean` | Sections 2.2 & 4.1 | `CanonLiftPair`, `canonLiftPair_arg_lt`, `canonLengths`, `canonPhi`, `canonicalLiftEquiv` |
| `TripodDefs.lean` | Sections 1, 2.2, 4, 6 | `nsmul`, `IsScaledCopy`, `isScaledCopy_iff_canonLiftPair`, `IsPrimitive`, `isPrimitive_iff_mem_primitiveSet`, `isPrimitive_iff_not_isScaledCopy`, `IsNonReducedImmersed`, `IsReduced`, `totalTripodCount`, `primitiveTripodCount`, `reducedTripodCount`, `nonReducedTripodCount`, `nonReducedPrimitiveTripodCount`, `primitiveTripodCount_eq_reduced_add_nonReducedPrimitive` |
| `SpanningLattice.lean` | Section 3, Propositions 3.1 & 3.4 | `spanningLattice`, `tripodVolume`, `latticeIndex`, `l2Length`, `tripodVolume_eq_lengths`, `latticeIndex_eq_tripodVolume_of_covolume_one`, `latticeIndex_eq_lengths_of_covolume_one`, `finite_tripods_spanningLattice_eq`, `gaussianIntLattice`, `gaussianUnitTripod_properties` |
| `PlanarHexagonTiling.lean` | Section 3.2 | `metricTripodOpenLegs`, `HasOnlyTransverseSelfIntersections`, `selfIntersectionSet`, `hexRegion`, `hexRegion_tiling_iff`, `existsUnique_cyclic_parallelogram` |
| `SelfIntersections.lean` | Section 3, Proposition 3.2 | `ncard_coveringSheet_inter_eq_two`, `ncard_selfIntersectionSet_eq` |
| `HexagonalCells.lean` | Section 3.2 | `pi2`, `hexCell`, `cellMinPt`, `torusAnchorDir` |
| `IntersectionsRegions.lean` | Section 3, Proposition 3.3 | `equivConnectedComponentsComplImage`, `finite_connectedComponents_compl_image`, `card_connectedComponents_compl_image` |
| `TransverseWitnesses.lean` | Section 3 non-vacuity witnesses | `gaussianUnitTripod_intersections_regions`, `checkerboardGaussianLattice`, `checkerboardUnitTripod_intersections_regions` |
| `OmegaVolume.lean` | Section 5, Lemmas 5.1, 5.2 & 5.3 | `omegaTripod`, `omegaTripodStrict`, `torricelliCoordEquiv`, `measurePreserving_torricelliCoordEquiv`, `phiOmegaSlice`, `unitEquilateralTriangle`, `phiOmegaStrictSlice_one_eq_interior`, `one_notMem_phiOmegaSlice_one`, `volume_real_phiOmegaSlice`, `volume_real_omegaTripod`, `volume_frontier_omegaTripod` |
| `MainCounting.lean` | Sections 1 & 4, Lemma 4.1, Corollary 4.2, Theorem 1.1, Remark 1 | `upperHalfPlaneLattice`, `primitiveTripodCount_upperHalfPlaneLattice_eq`, `boundary_eisenstein_mem_weak_latticepoint`, `tendsto_primitiveTripodCount_div_pow_four_omega`, `inv_riemannZeta_four_mul_volume_omegaTripod`, `tendsto_primitiveTripodCount_unit_covolume`, `tendsto_primitiveTripodCount_gaussianIntLattice`, `sqrt_three_mul_pi_div_24_notMem_rat_mul_pow_four`, `volume_real_omegaTripod_notMem_rat_mul_pow_four` |
| `NonReducedGeneric.lean` | Section 6, Theorem 1.2 | `tauLattice`, `unimodularTauLattice`, `rotatedUnimodularTauLattice`, `sl2ComplexLattice`, `nonReduced_rational_line_constraint`, `ae_tau_nonReducedTripodCount_eq_zero`, `ae_unimodularTau_nonReducedTripodCount_isLittleO`, `ae_unimodularTau_reducedTripodCount_eq_primitive`, `ae_rotatedUnimodularTau_nonReducedTripodCount_isLittleO` |
| `NonReducedSL2.lean` | Section 6, Theorem 1.2 (`SL(2, ℝ)` Haar measure) | `ae_sl2_nonReducedTripodCount_isLittleO` |
| `EisensteinTripods.lean` | Section 6.1 | `eisensteinLattice`, `torricelliPoint_eisenstein_coords`, `isNonReducedImmersed_eisenstein_of_half_lt`, `exists_nonReducedPrimitive_eisenstein`, `omegaStrict`, `omegaHalf`, `wedgeSet` |
| `NonReducedHexagonal.lean` | Section 6, Theorem 1.3, Corollary 6.1 | `exists_pos_eventually_le_nonReducedTripodCount_eisenstein`, `exists_pos_eventually_le_nonReducedPrimitiveTripodCount_eisenstein`, `exists_pos_eventually_le_nonReducedTripodCount_unimodularHexagonal`, `exists_pos_eventually_le_nonReducedPrimitiveTripodCount_unimodularHexagonal`, `tendsto_totalTripodCount_div_pow_four_eisenstein`, `eisenstein_totalTripod_density_ne_pi_div_twelve` |

### Reusable Background Modules (`PaperLib/`)

Supporting paper-independent background results are imported from concrete leaf modules under standard Lean axioms:

- `PaperLib.Geometry.Euclidean.FermatTorricelli.Basic`: General Euclidean Fermat–Torricelli uniqueness and characterization (`EuclideanGeometry.fermatObj`, `EuclideanGeometry.IsStrictFermatPoint`, `EuclideanGeometry.AllAnglesLtTwoPiDivThree`, `EuclideanGeometry.AllAnglesLeTwoPiDivThree`).
- `PaperLib.Geometry.Euclidean.FermatTorricelli.Complex`: Complex-plane Torricelli point, equilateral-triangle coordinates, and length/argument identities.
- `PaperLib.Geometry.Euclidean.FermatTorricelli.SpecialTriangles`: Concrete right-isosceles (`Δ(0, 1, i)`) and `2π/3`-boundary (`Δ(0, 1, e^{2πi/3})`) Fermat–Torricelli witnesses.
- `PaperLib.NumberTheory.GeometryOfNumbers.PrimitiveCounting.GaussDirichlet`: Jordan-measurable lattice-point counting asymptotics `|Λ ∩ R • Ω| / R^d → volume(Ω) / covolume(Λ)`.
- `PaperLib.NumberTheory.GeometryOfNumbers.PrimitiveCounting.HardyWright`: Primitive lattice-point counting asymptotics `|Λ_prim ∩ R • Ω| / R^d → ζ(d)⁻¹ * volume(Ω) / covolume(Λ)` via Möbius inversion, specialized at `d = 2` and `d = 4` (`ζ(4) = π^4 / 90`).
- `PaperLib.NumberTheory.SiegelShidlovsky.Defs`: Transcendence of `π` over `ℚ` (`Real.transcendental_rat_pi`).

## Formalization Notes

In the compiled source (`Tripods_on_the_Torus_v7.tex`, `arXiv:2111.01891v1`), all main theorems hold as stated, with four precision notes regarding boundary, orientation, and covolume conventions:

1. **Strict vs. weak `2π/3` angle boundary in Theorem 2.1 (lines 301–322), Lemma 2.2 (lines 329–342, equation (2.2)), and Lemma 4.1 (lines 678–695, equation (4.1)):**
   - When an interior angle of `Δ(0, z, w)` equals `2π/3` (for example, at `0` for `z = 1, w = e^{2πi/3}`), the Fermat–Torricelli minimizer collapses to the vertex `p = 0`, so the leg from `0` has zero length (`\ell_0 = 0`, violating `\ell_1, \ell_2, \ell_3 > 0` in Definition 1.1), `\arg(p) = \arg(0) = 0 ≠ π/3 = \arg(e^{i\pi/3} z + e^{-i\pi/3} w)`, and on the Eisenstein lattice `ℤ + ℤ e^{i\pi/3}` the primitive tuple `(a, b, c, d) = (1, 0, -1, 1)` satisfies every weak inequality of equation (4.1) for `R ≥ 2` without defining an immersed tripod.
   - **Formalization & counterexamples:** `Papers.arxiv_2111_01891.TorusTripod.boundary_two_pi_div_three_arg_ne` and `Papers.arxiv_2111_01891.TorusTripod.boundary_eisenstein_mem_weak_latticepoint` establish these boundary counterexamples. The strict tripod characterization (`Papers.arxiv_2111_01891.TorusTripod.fermatPoint_strict_and_arg_eq`), canonical sector lift bijection (`Papers.arxiv_2111_01891.TorusTripod.canonicalLiftEquiv`), and exact lattice-point count (`Papers.arxiv_2111_01891.TorusTripod.primitiveTripodCount_upperHalfPlaneLattice_eq`) use strict interior angles `< 2π/3` (`EuclideanGeometry.AllAnglesLtTwoPiDivThree 0 z w`), while `Papers.arxiv_2111_01891.TorusTripod.torricelliFermatPoint_mem_segments_iff_allAnglesLe` and `Papers.arxiv_2111_01891.TorusTripod.fermatSteiner_positive_construction` formalize the weak `≤ 2π/3` Steiner construction. Because the `{angle = 2π/3}` boundary has Lebesgue measure zero in `ℂ × ℂ`, all asymptotic volume and counting results (Corollary 4.2, Lemma 5.1, Theorem 1.1, Theorem 1.2, Theorem 1.3, Corollary 6.1) hold unchanged.

2. **Upper-half-plane orientation bound `\arg(w) < \pi + \arg(z)` in the setup to Lemma 2.2 (lines 325–327):**
   - Lines 325–327 write `\arg(z) < \arg(w)` without `\arg(w) < \pi + \arg(z)` (which Section 4 line 612, Corollary 4.2 line 712, and Section 5 lines 815, 827, 842 include). With principal argument `\arg ∈ (-π, π]`, the negatively oriented pair `(z, w) = (-i, -1)` satisfies `\arg(z) = -π/2 < π = \arg(w)` and has all angles `< 2π/3`, yet `|e^{i\pi/3} z + e^{-i\pi/3} w| = √(2 - √3) ≠ √(2 + √3) = \ell(0, z, w)`.
   - **Formalization & counterexample:** `Papers.arxiv_2111_01891.TorusTripod.negativelyOriented_arg_lt_arg_length_ne` establishes this counterexample, and `Papers.arxiv_2111_01891.TorusTripod.fermatLength_eq_norm_torricelliPoint` and `Papers.arxiv_2111_01891.TorusTripod.fermatPoint_strict_and_arg_eq` require positive orientation `0 < Im(\bar{z} w)` (equivalent on the canonical sector to `\arg(z) < \arg(w) < \pi + \arg(z)` via `Papers.arxiv_2111_01891.TorusTripod.canonLiftPair_arg_lt` and `Papers.arxiv_2111_01891.TorusTripod.im_conj_mul_pos_of_arg_lt`).

3. **Boundary exclusion at `z = 1` in the slice `\phi(\Omega^\downY)_1` of Lemma 5.2 (lines 861–866):**
   - Lemma 5.2 states set equality between `\phi(\Omega^\downY)_1` and the closed equilateral triangle `\Delta(0, 1, e^{-i\pi/3})`. At `z = 1` with `u = 1`, the inverse coordinate change yields `w = e^{-i\pi/3} z + e^{i\pi/3} u = 1`, so `\arg(z) = 0 = \arg(w)`, violating the strict inequality `\arg(z) < \arg(w)` defining `\Omega^\downY`.
   - **Formalization & counterexample:** `Papers.arxiv_2111_01891.TorusTripod.one_notMem_phiOmegaSlice_one` proves `(1 : ℂ) ∈ unitEquilateralTriangle ∧ (1 : ℂ) ∉ phiOmegaSlice 1`. `OmegaVolume.lean` establishes the exact inclusions `interior unitEquilateralTriangle ⊆ phiOmegaSlice 1 ⊆ unitEquilateralTriangle`, the strict interior equality `Papers.arxiv_2111_01891.TorusTripod.phiOmegaStrictSlice_one_eq_interior`, the closure equality `Papers.arxiv_2111_01891.TorusTripod.closure_phiOmegaSlice_one`, Lebesgue almost-everywhere equality `Papers.arxiv_2111_01891.TorusTripod.phiOmegaSlice_one_ae_eq`, and the exact area `Papers.arxiv_2111_01891.TorusTripod.volume_real_phiOmegaSlice_one`, leaving all downstream slice and volume results (Lemma 5.3, Lemma 5.1, Theorem 1.1) intact.

4. **Eisenstein lattice covolume factor in Section 6.1 (`Tripods_on_the_Torus_v7.tex`, lines 1254–1255 and 1272–1275) and Proposition 3.1 (line 420):**
   - In Proposition 3.1(2) (line 420), the equality `n(\downY, \Lambda) = \covol(\Lambda(\downY))` reflects the standing unit-covolume convention (`\covol(\Lambda) = 1`); `SpanningLattice.lean` proves both the general formula `Papers.arxiv_2111_01891.TorusTripod.latticeIndex_mul_covolume` (`n(\downY, \Lambda) \cdot \covol(\Lambda) = \mathrm{vol}(\downY)`) and the unit-covolume specialization `Papers.arxiv_2111_01891.TorusTripod.latticeIndex_eq_tripodVolume_of_covolume_one`.
   - In Section 6.1, for the fixed Eisenstein lattice `\Lambda = \mathbb{Z} + \mathbb{Z} e^{i\pi/3}` of covolume `√3 / 2` (line 1092), lines 1254–1255 omit the density factor `\covol(\Lambda)^{-1} = 2 / √3` in the radial integral over `u ∈ \Lambda` (`\frac{\pi}{16} R^4` in place of `\frac{\sqrt{3}\pi}{24} R^4`), and line 1274 consequently writes `\#\{\downY \text{ in } \Lambda : \ell(\downY) \le R\} \sim \frac{\pi}{12} R^4` in place of `\frac{\sqrt{3}\pi}{18} R^4 = \frac{\mathrm{vol}(\Omega^{\downY})}{\covol(\Lambda)^2} R^4` (the ratio `3 / 4` in line 1288 is unchanged, and both Theorem 1.3 and Corollary 6.1 hold intact since `\frac{\sqrt{3}\pi}{24} > \frac{\pi}{16}`). `Papers.arxiv_2111_01891.TorusTripod.tendsto_totalTripodCount_div_pow_four_eisenstein` establishes the exact asymptotic `√3 * π / 18`, `Papers.arxiv_2111_01891.TorusTripod.eisenstein_totalTripod_density_ne_pi_div_twelve` proves `√3 * π / 18 ≠ π / 12`, and `Papers.arxiv_2111_01891.TorusTripod.tendsto_totalTripodCount_div_pow_four_unimodularHexagonal` gives the unit-covolume hexagonal total density `√3 * π / 24`.
