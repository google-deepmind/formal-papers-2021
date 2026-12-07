# Topological Full Groups of Line-Like Minimal Group Actions Are Amenable

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nóra Gabriella Szőke, *"Topological full groups of line-like minimal group actions are amenable"* (`arXiv:2101.02042v1`, 2021-01-06; `top_full_gr_QI_Z_Schreier_graph.tex`, 0 figures), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiomatized theorems or unproved hypotheses.

All declarations live strictly in `namespace Papers.arxiv_2101_02042`. In Section 3.3, the formalization uses the Baire category theorem to select an action continuity point (`IsActionContinuityPoint`), transfers the `ℤ`-quasi-isometric orbit to that continuity point via König's lemma (`Papers.arxiv_2101_02042.exists_continuityPoint_orbit_qi_int`), establishes ubiquitous local patterns there (`Papers.arxiv_2101_02042.ubiquitous_pattern_at_continuityPoint`), and deduces local finiteness of the quasi-half-line stabilizer (`locallyFinite_orbitSetStabilizer`), Theorem 1.1 (`thm:main`), Corollary 1.2 (Matte Bon), and Corollary 1.3 (Nekrashevych) unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Topological full groups of line-like minimal group actions are amenable*
- **Author(s)**: Nóra Gabriella Szőke
- **Copyright**: Copyright © 2021 Nóra Gabriella Szőke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.02042 (`arXiv:2101.02042v1`, `arXiv:2101.02042`); arXiv math.GR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv-2101.02042.lean`: top-level module importing and re-exporting all nine submodules.
- `Papers/arxiv-2101.02042/Preliminaries.lean`: Section 2 and opening of Section 3.1 (`PW(G ↷ X)`, `Sch(G, X, S)`, `len(g)`, `B_n`, `Γ_n`, `D • p`, quasi-isometry equivalences and generating-set invariance, Proposition 2.4, bounded-step recurrence transfer, Proposition 2.5, locally finite kernel amenability, `epsOrbitHom`).
- `Papers/arxiv-2101.02042/LineLikeGraph.lean`: Sections 3.1–3.3 (`le:localfin`, `le:bi-inf`, `prop:bi-inf`, `prop:m_geod`, `def:Y`, `le:boundY`, `le:cocycle`, `prop:cocycle`, `def:cocycle`, `rem:cocycle`, `eq:kernel_stab`, `le:d_phi`, `def:N_phi`, `le:oneend`, `cor:oneend`).
- `Papers/arxiv-2101.02042/DihedralAction.lean`: Cayley graph of `DihedralGroup 0` (`D_∞`), Baire topological freeness on Cantor spaces, and Nekrashevych fragmentations `IsFragmentation` supporting Corollary 1.3.
- `Papers/arxiv-2101.02042/GrigorchukOrbit.lean`: First Grigorchuk group boundary continuity and minimality, and reflected Gray-code exact `ℤ`-isometry on the `0^∞` orbit supporting Corollary 1.2.
- `Papers/arxiv-2101.02042/UbiquitousPatterns.lean`: Section 3.3 `SameActionOnNbhd` (Definition 3.12), `SameLocalAction`, `IsActionContinuityPoint`, Baire category density (`dense_isActionContinuityPoint`), continuity-point `le:upp` (`ubiquitous_pattern_at_continuityPoint`), and Baire-point orbit QI transfer (`exists_continuityPoint_orbit_qi_int`).
- `Papers/arxiv-2101.02042/StabilizerTranslation.lean`: Section 3.3 `le:stab` (Lemma 3.18) and its four inline claims (Claims 3.19–3.22).
- `Papers/arxiv-2101.02042/StabilizerLocallyFinite.lean`: Section 3.4 `prop:stab_loc_fin` (Proposition 3.23) and its two inline claims (Claims 3.24–3.25).
- `Papers/arxiv-2101.02042/MainTheorem.lean`: Theorem 1.1 (`thm:main`) and Section 3.4 proof.
- `Papers/arxiv-2101.02042/Corollaries.lean`: Corollary 1.2 (Matte Bon), Corollary 1.3 (Nekrashevych), and non-vacuity witness `exists_nonvacuous_nekrashevych_fragmentation`.

## Theorem Correspondence

| Paper Reference (`top_full_gr_QI_Z_Schreier_graph.tex`) | Lean Declaration(s) in `Papers.arxiv_2101_02042` |
|:--- |:--- |
| Theorem 1.1 (`thm:main`, lines 75–77; proof lines 560–566) | `topologicalFullGroup_hasFoelnerSets_of_orbit_isQuasiIsometric_int`, `topologicalFullGroup_amenable_of_orbit_isQuasiIsometric_int`, `topologicalFullGroup_amenable_of_exists_orbit_isQuasiIsometric_int` |
| Corollary 1.2 (Matte Bon, lines 81–83) | `grigorchukGroup_topologicalFullGroup_hasFoelnerSets`, `grigorchukGroup_topologicalFullGroup_amenable` |
| Fragmentation definition & Corollary 1.3 (Nekrashevych, lines 87–91) | `IsFragmentation`, `nekrashevych_fragmentation_topologicalFullGroup_hasFoelnerSets`, `nekrashevych_fragmentation_topologicalFullGroup_amenable`, `exists_nonvacuous_nekrashevych_fragmentation` |
| §2.1 Quasi-isometry & §3.1 `def:qi` (Def 3.1, lines 104–110, 181–188) | `IntQuasiIsometry`, `isQuasiIsometry_iff_intQuasiIsometry`, `intQuasiIsometry_iff_isQuasiIsometric`, `isQuasiIsometry_leftSchreier_of_finite_symm_gen` |
| §2.2 `PW`, `Sch`, `len`, `B_n`, `Γ_n`, `D • p` (Defs 2.1–2.2, lines 117–143) | `MulAction.piecewiseSubgroup`, `SimpleGraph.leftSchreier`, `Group.wordLength`, `SimpleGraph.graphBall`, `graphNbhd`, `setSmulPoint`, `setSmulSet`, `graphBall_leftSchreier_eq_pow_of_symm`, `graphNbhd_leftSchreier_eq_pow_of_symm` |
| §2.3 Extensive amenability (Def 2.3), Prop 2.4 (`prop:recurrent_orbits`), Prop 2.5 (`prop:cocycle_amen_kernel`) | `MulAction.IsExtensivelyAmenable`, `piecewise_isExtensivelyAmenable_of_recurrent_orbits`, `isExtensivelyAmenable_piecewiseSubgroup_of_isRecurrentGraph`, `hasFoelnerSets_of_cocycle_amenable_kernel`, `amenable_of_cocycle_amenable_kernel` |
| §3.1 Orbit restriction `ε_X` (lines 174–179) | `epsOrbitHom`, `epsOrbitHom_injective` |
| Lemma 3.2 (`le:localfin`, lines 191–202) | `finite_preimage_eq_of_intQuasiIsometry`, `finite_preimage_Icc_of_intQuasiIsometry` |
| Prop 3.3 & Lemma 3.4 (`prop:bi-inf`, `le:bi-inf`, lines 210–244) | `IsCenteredGeodesic`, `IsBiInfiniteGeodesic`, `exists_biInfiniteGeodesic_through_iff`, `exists_biInfiniteGeodesic_of_intQuasiIsometry` |
| Prop 3.5 (`prop:m_geod`, lines 246–270) | `mGeodConst`, `subset_graphNbhd_biInfiniteGeodesic_of_intQuasiIsometry`, `univ_subset_graphNbhd_biInfiniteGeodesic` |
| Def 3.6 & Boundary (`def:Y`, lines 276–282) | `quasiHalfLine`, `graphBoundary` |
| Lemma 3.7 (`le:boundY`, lines 285–295) | `infinite_quasiHalfLine`, `infinite_compl_quasiHalfLine`, `finite_graphBoundary_quasiHalfLine`, `finite_graphBoundary_compl_quasiHalfLine` |
| Lemma 3.8, Prop 3.9, Def 3.10, Rem 3.11 (`le:cocycle`–`eq:kernel_stab`, lines 298–332) | `finite_symmDiff_smul_quasiHalfLine`, `finite_symmDiff_piecewise_quasiHalfLine`, `piecewiseCocycle`, `fullGroupCocycle`, `orbitSetStabilizer`, `kerSubgroup_fullGroupCocycle_eq_orbitSetStabilizer` |
| Def 3.12 (`SameActionOnNbhd`, lines 337–339) & Lemma 3.13 (`le:upp`, lines 341–361) | `SameActionOnNbhd`, `SameLocalAction`, `IsActionContinuityPoint`, `ubiquitous_pattern_at_continuityPoint`, `exists_continuityPoint_orbit_qi_int` |
| Lemma 3.14 (`le:d_phi`, lines 364–370) | `piecewiseDispBound`, `dist_epsOrbitHom_le_sup_wordLength_of_isOrbitCocycle` |
| Def 3.15 (`def:N_phi`, lines 372–381) | `PosEndIn`, `NegEndIn`, `stabRadiusBound` |
| Lemma 3.16 & Cor 3.17 (`le:oneend`, `cor:oneend`, lines 383–399) | `exists_end_of_infinite_finite_boundary`, `unique_end_of_infinite_compl_finite_boundary`, `exists_biInfiniteGeodesic_quasiHalfLine_ends` |
| Lemma 3.18 & Claims 3.19–3.22 (`le:stab`, lines 401–508) | `exists_translated_quasiHalfLine_invariant` |
| Prop 3.23 & Claims 3.24–3.25 (`prop:stab_loc_fin`, lines 512–556) | `locallyFinite_orbitSetStabilizer_of_finite_boundary`, `locallyFinite_orbitSetStabilizer` |

## Formalization Notes

Three minor hypotheses and side-conditions in Section 3.3–3.4 of the preprint were strengthened during formalization so that every intermediate lemma holds unconditionally under standard Lean axioms while leaving Theorem 1.1 and Corollaries 1.2–1.3 completely unconditional:

1. **Lemma 3.13 (`le:upp`, `ubiquitous_pattern_at_continuityPoint`)**: The formalization adds the hypothesis `(hp : IsActionContinuityPoint G Ω p)` (every stabilizer element fixing `p` fixes an open neighborhood of `p`) and corrects the quantifier typo `$z \in B_r(x)$` to `$z \in B_r(y)$`. Without `IsActionContinuityPoint`, the neighborhood translates `{g • V}_{g ∈ S^n}` need not be pairwise disjoint at stabilizer discontinuity points (for instance, at `1^∞` in the First Grigorchuk group). By the Baire category theorem (`dense_isActionContinuityPoint`), continuity points form a dense $G_\delta$ subset, and `exists_continuityPoint_orbit_qi_int` transfers the `ℤ`-quasi-isometric orbit to a continuity point.
2. **Lemma 3.18 (`le:stab`, `exists_translated_quasiHalfLine_invariant`)**: The formalization adds `(hm1 : 1 ≤ m)` (automatically satisfied by `mGeodConst α β ≥ 1`), `(hn0 : stabRadiusBound m R 0 < n)` (guarding the case of empty `F`), and `SameLocalAction S n F p z.1`, which strengthens `SameActionOnNbhd` with a shared locally constant orbit cocycle bounded by `cocycleWordDisp` matching the invariance argument in Claim 3.21 (Case 3).
3. **Proposition 3.23 (`prop:stab_loc_fin`, `locallyFinite_orbitSetStabilizer_of_finite_boundary`, `locallyFinite_orbitSetStabilizer`)**: Inherits `(hp : IsActionContinuityPoint G Ω p)` from Lemma 3.13; Theorem 1.1 (`MainTheorem.lean`) bypasses this hypothesis unconditionally via `exists_continuityPoint_orbit_qi_int`.
