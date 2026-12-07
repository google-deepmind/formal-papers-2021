# $n \times n \times n$ Rubik's Cubes and God's Number

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Daniel Salkinder, *"$n \times n \times n$ Rubik's Cubes and God's Number: A Group Theoretical Analysis"* (`arXiv:2112.08602`).

## Source & Attribution

- **Title**: "$n \times n \times n$ Rubik's Cubes and God's Number" (full preprint title: *"$n \times n \times n$ Rubik's Cubes and God's Number: A Group Theoretical Analysis"*)
- **Author**: Daniel Salkinder
- **Source**: arXiv:2112.08602v1 (`math.CO`, submitted 2021-12-15), <https://arxiv.org/abs/2112.08602>
- **Copyright**: Copyright (c) 2021 Daniel Salkinder
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 legal code.
- **Adaptation & Non-Endorsement Notice**: Adapted (AI-generated Lean 4 formalization) from the source paper above. Modifications: all mathematical definitions, theorems, corollaries, proofs, worked examples, and boundary-case counterexamples were translated into and mechanically verified in Lean 4; no endorsement by the original author is implied.

## Module Overview

All declarations reside in `namespace Papers.arxiv_2112_08602.RubiksCube` and are re-exported by `Papers/arxiv_2112_08602.lean`:

1. `Geometry.lean` — 3D cube lattice carrier `Sticker n` ($6n^2$ stickers), slice quarter-turns `sliceTurn`, whole-cube rotations `wholeRot`, move homomorphism `sliceTurnHom : FreeGroup (Face × Fin (n / 2)) →* Equiv.Perm (Sticker n)`, symmetry group `CubeGroup n`, coloring space `PhysConfig n`, and orbit index types (`CoupledSliceIdx n`, `CenterSliceIdx n`, `CenterEdgeOrbitIdx n`).
2. `OrbitTemplates.lean` — Size-independent finite cubie-orbit position and sticker carriers (`CornerPos`/`CornerSticker`, `SingleEdgePos`/`SingleEdgeSticker`, `CoupledEdgePos`/`CoupledEdgeSticker`, `CenterCornerPos`, `CenterEdgePos`) and template slice turns with exact permutation signs and orientation shifts.
3. `OrbitPartition.lean` — Tagged disjoint union `OrbitSticker n` of all six cubie-orbit types with forward embedding `orbitToSticker` and inverse coordinate classifier `stickerToOrbit`.
4. `OrbitBijection.lean` — Bijection `orbitEquiv : OrbitSticker n ≃ Sticker n` ($n \ge 2$) and induced symmetric-group isomorphism `orbitPermEquiv : Equiv.Perm (OrbitSticker n) ≃* Equiv.Perm (Sticker n)`.
5. `OrbitEmbeddings.lean` — Disjoint-support monoid embeddings `embedCornerPerm`, `embedSingleEdgePerm`, `embedCoupledEdgePerm`, `embedCenterCornerPerm`, and `embedCenterEdgePerm` into `Equiv.Perm (Sticker n)`.
6. `SliceEquivariance.lean` — Exact equivariance between geometric 3D slice rotations `sliceTurn` and orbit-level template actions `sliceOrbitPerm` / `midSliceOrbitPerm`, plus whole-cube conjugation closure and central-slice coset membership in `CubeGroup n`.
7. `TemplateGenerators.lean` — Left-to-right word semantics (`seqPerm`, `seqConj`, `seqComm`), conjugation-closure machinery (`conjClosure`, `map_conjClosure_le_of_normal`), and generation of $\mathcal{A}_8$ and zero-sum corner twists $\mathbb{Z}_3^7$ by commutator move words.
8. `TemplateSliceGenerators.lean` — Commutator move-word generation of zero-sum single-edge flips $\mathbb{Z}_2^{11}$, $\mathcal{A}_{12}$ on single edges, $\mathcal{A}_{24}$ on coupled edges, center corners, and center edges (both non-central and central slices), and the odd coupled-edge word `oddCoupledWord`.
9. `ConfigSpace.lean` — First Isomorphism Theorem `cubeGroup_mulEquiv_quotient_ker`, order-4 relations `pow_four_mem_ker_sliceTurnHom`, $RL$/$FB$ example `rl_ne_fb_in_moveGroup_and_same_perm`, geometric cubie-reassembly group `ConfigGroup n` (`IsCubieReassembly`), inclusion `cubeGroup_le_configGroup`, and cubie-transitivity `exists_cubeGroup_pos_eq`.
10. `ConfigSubgroups.lean` — Wreath-product representations, `orbitConfigTupleMulEquiv : OrbitConfigTuple n ≃* ConfigGroup n`, **Theorems 1–7**, **Corollaries 1–2**, and worked examples for $n = 2, 3, 5$.
11. `FirstLawNecessary.lean` — Coordinate projections (`cornerPermHom`, `cornerOrient`, `singleEdgePermHom`, `singleEdgeOrient`, `coupledEdgePermHom`, `coupledEdgeOrient`, `centerCornerPermHom`, `centerEdgePermHom`, `coupledSliceSignHom`), predicates `FirstLawOdd` and `FirstLawEven`, and **Theorems 8–9** (`firstLaw_necessary_odd`, `firstLaw_necessary_even`).
12. `PureMoveWords.lean` — Extended slice group `ExtCubeGroup n` ($n$ odd), normality `cubeGroup_normal_in_extCubeGroup`, orbit-equivariance combinators `IsEquivOn`, and pure move-word sufficiency theorems lifting all template commutator generators into `CubeGroup n`.
13. `CubeSubgroups.lean` — Pairwise-commuting pure subgroups ($\mathbf{C}, \mathbf{E}_S, \mathbf{Z}_{C_i}, \mathbf{Z}_{E_{i,j}}, \mathbf{E}_{C_i}, \mathbf{O}_C, \mathbf{O}_E$), **Theorems 10–16** (including boundary classifications at $n = 2$, $n = 4$, and even $n \ge 6$), **Theorems 17–18** (`firstLaw_sufficient_odd`, `firstLaw_sufficient_even`), full solvability equivalences `mem_cubeGroup_iff_firstLawOdd` / `mem_cubeGroup_iff_firstLawEven`, and non-vacuity witnesses.
14. `GroupOrder.lean` — Free action of `CubeGroup n` on `ConfigGroup n`, orbit-counting formulas (`card_orbits_configGroup_odd`, `card_orbits_configGroup_even`), **Corollaries 3–4** (`card_cubeGroup_odd`, `card_cubeGroup_even`), and worked examples $n = 2, 3, 5$.
15. `GodsNumber.lean` — Transitive action on `PhysConfig n` (`card_orbits_physConfig_eq_one`), stabilizer bijection `stabilizerSolvedEquiv`, **Theorem 19** (`card_stabilizer_physConfig_odd`, `card_stabilizer_physConfig_even`), **Corollaries 5–6** (`card_physConfig_odd`, `card_physConfig_even`), quarter-turn metric `solveDist`, `godsNumber`, logarithmic lower bounds, and **Theorem 20** (`godsNumber_asymptotic_lower_bound`).
16. `Counterexamples.lean` — Compiled zero-sorry refutation theorems (`not_*`) on the shared carriers backing every boundary case and source discrepancy noted below.

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration(s) |
|---|---|---|
| Sticker space ($6n^2$), move group $\mathbf{M}_n$, $\varphi$, $\mathbf{G} \cong \mathbf{M}_n / \ker\varphi$ | Section 2 (`main.tex:211-218`) | `Sticker`, `Sticker.card_sticker`, `sliceTurnHom`, `CubeGroup`, `cubeGroup_mulEquiv_quotient_ker`, `rl_ne_fb_in_moveGroup_and_same_perm` |
| Configuration space $\mathcal{S}_{\mathrm{conf}}$ & physical space $\mathcal{S}_{\mathrm{phys}}$ | Section 2 (`main.tex:219-221`) | `IsCubieReassembly`, `ConfigGroup`, `cubeGroup_le_configGroup`, `PhysConfig` |
| **Theorem 1** ($\mathbf{C}' \cong \mathbb{Z}_3 \wr \mathbf{S}_8$, set $\mathbf{S}_8 \times \mathbb{Z}_3^8$) |  (`main.tex:234-236`) | `cornerConfigSubgroup_mulEquiv`, `cornerConfigSubgroup_equiv_prod` |
| **Theorem 2** ($\mathbf{E}_S' \cong \mathbb{Z}_2 \wr \mathbf{S}_{12}$, set $\mathbf{S}_{12} \times \mathbb{Z}_2^{12}$) |  (`main.tex:238-240`) | `singleEdgeConfigSubgroup_mulEquiv`, `singleEdgeConfigSubgroup_equiv_prod` |
| **Theorem 3** ($\mathbf{E}_{C_i}' \cong \mathbb{Z}_2 \wr \mathbf{S}_{24}$, set $\mathbf{S}_{24} \times \mathbb{Z}_2^{24}$) |  (`main.tex:307-309`) | `coupledEdgeConfigSubgroup_mulEquiv`, `coupledEdgeConfigSubgroup_equiv_prod` |
| **Theorem 4** ($\mathbf{Z}_{C_i}' \cong \mathbf{S}_{24}$) |  (`main.tex:346-348`) | `centerCornerConfigSubgroup_mulEquiv` |
| **Theorem 5** ($\mathbf{Z}_{E_{i,j}}' \cong \mathbf{S}_{24}$) |  (`main.tex:350-352`) | `centerEdgeConfigSubgroup_mulEquiv` |
| **Theorem 6** ($\mathcal{S}_{\mathrm{conf,odd}}$ decomposition) |  (`main.tex:441-443`) | `configGroup_odd_mulEquiv` |
| **Theorem 7** ($\mathcal{S}_{\mathrm{conf,even}}$ decomposition) |  (`main.tex:449-451`) | `configGroup_even_mulEquiv` |
| **Corollary 1** ($|\mathcal{S}_{\mathrm{conf,odd}}|$) & worked $n = 3, 5$ |  (`main.tex:457-465`) | `card_configGroup_odd`, `card_configGroup_three`, `card_configGroup_five` |
| **Corollary 2** ($|\mathcal{S}_{\mathrm{conf,even}}|$) & worked $n = 2$ |  (`main.tex:461-465`) | `card_configGroup_even`, `card_configGroup_two` |
| **Theorem 8** (First Law necessity, odd $n \ge 3$) |  (`main.tex:471-480`) | `FirstLawOdd`, `firstLaw_necessary_odd` |
| **Theorem 9** (First Law necessity, even $n \ge 2$) |  (`main.tex:500-508`) | `FirstLawEven`, `firstLaw_necessary_even` |
| **Theorem 10** ($\mathbf{C} \cong \mathcal{A}_8$ for $n \ge 3$; $\mathbf{S}_8$ at $n = 2$) |  (`main.tex:524-526`) | `cornerOnlySubgroup_mulEquiv_alternating`, `cornerOnlySubgroup_odd_mulEquiv`, `cornerOnlySubgroup_even_ge_four_mulEquiv`, `cornerOnlySubgroup_two_mulEquiv_symm` |
| **Theorem 11** ($\mathbf{E}_S \cong \mathcal{A}_{12}$, odd $n \ge 3$) |  (`main.tex:583-585`) | `singleEdgeOnlySubgroup_mulEquiv_alternating` |
| **Theorem 12** ($\mathbf{Z}_{C_i} \cong \mathcal{A}_{24}$) |  (`main.tex:629-631`) | `centerCornerOnlySubgroup_mulEquiv_alternating` |
| **Theorem 13** ($\mathbf{Z}_{E_{i,j}} \cong \mathcal{A}_{24}$) |  (`main.tex:692-694`) | `centerEdgeOnlySubgroup_mulEquiv_alternating` |
| **Theorem 14** ($\mathbf{E}_{C_i}$: $\mathcal{A}_{24}$ odd & even $n \ge 6$; $\mathbf{S}_{24}$ at $n = 4$) |  (`main.tex:768-770`) | `coupledEdgeOnlySubgroup_odd_mulEquiv_alternating`, `coupledEdgeOnlySubgroup_four_mulEquiv_symm`, `coupledEdgeOnlySubgroup_even_ge_six_mulEquiv_alternating` |
| **Theorem 15** ($\mathbf{O}_C \cong \mathbb{Z}_3^7$) |  (`main.tex:838-840`) | `cornerOrientSubgroup_mulEquiv`, `card_cornerOrientSubgroup` |
| **Theorem 16** ($\mathbf{O}_E \cong \mathbb{Z}_2^{11}$, odd $n \ge 3$) |  (`main.tex:899-901`) | `singleEdgeOrientSubgroup_mulEquiv`, `card_singleEdgeOrientSubgroup` |
| **Theorem 17** (First Law sufficiency, odd $n \ge 3$) |  (`main.tex:949-958`) | `firstLaw_sufficient_odd`, `mem_cubeGroup_iff_firstLawOdd` |
| **Theorem 18** (First Law sufficiency, even $n \ge 2$) |  (`main.tex:987-996`) | `firstLaw_sufficient_even`, `mem_cubeGroup_iff_firstLawEven` |
| Free action on $\mathcal{S}_{\mathrm{conf}}$, orbit counts, **Corollaries 3–4**, worked $n = 2, 3, 5$ | Section 3.3 (`main.tex:1004-1024`) | `cubeGroup_smul_configGroup_eq_iff`, `stabilizer_configGroup_eq_bot`, `orbit_configGroup_equiv_cubeGroup`, `card_orbits_configGroup_odd`, `card_orbits_configGroup_even`, `card_cubeGroup_odd`, `card_cubeGroup_even`, `card_cubeGroup_two`, `card_cubeGroup_three`, `card_cubeGroup_five` |
| **Theorem 19** ($|\mathbf{G}_s|_{\mathrm{odd}}$, $|\mathbf{G}_s|_{\mathrm{even}}$) | Section 4 (`main.tex:1044-1046`) | `card_stabilizer_physConfig_odd`, `card_stabilizer_physConfig_even` |
| **Corollaries 5–6** ($|\mathcal{S}_{\mathrm{phys}}|_{\mathrm{odd}}$, $|\mathcal{S}_{\mathrm{phys}}|_{\mathrm{even}}$) | Section 4 (`main.tex:1052-1058`) | `card_physConfig_odd`, `card_physConfig_even`, `pow_six_24_dvd_factorial_24` |
| **Theorem 20** (God's Number $d(n) = \Omega(n^2 / \log n)$) | Section 4 (`main.tex:1060-1071`) | `godsNumber`, `card_physConfig_le_pow_succ`, `godsNumber_even_log_lower_bound`, `godsNumber_odd_log_lower_bound`, `godsNumber_explicit_lower_bound`, `godsNumber_asymptotic_lower_bound` |

## Formalization Notes

### Move Composition Convention and indexing

In Section 2 (`main.tex:195-217`), move words such as $[[R:U], D] = (R U R^{-1}) D (R U^{-1} R^{-1}) D^{-1}$ compose moves left-to-right, whereas `Equiv.Perm` multiplication in Mathlib composes right-to-left (`(σ * τ) x = σ (τ x)`). In `Geometry.lean`, `sliceTurnHom` maps each generator to its physical right-hand-rule clockwise quarter-turn `sliceTurn`, and `TemplateGenerators.lean` defines left-to-right sequence evaluation `seqPerm`, conjugation `seqConj`, and commutators `seqComm` so every commutator word in Section 3.2 matches the paper's move sequences directly. Paper 1-indexed internal slice indices $1 < i \le \lfloor n/2 \rfloor$ and $1 < j \le \lceil n/2 \rceil$ correspond in Lean to 0-indexed `CoupledSliceIdx n` (`1 ≤ k < n / 2`) and `CenterSliceIdx n` (`1 ≤ k < (n + 1) / 2`).

### Wreath Product vs. Cartesian Product in Theorems 1–3

In Section 3.1 (`main.tex:234-240, 304, 307-309, 316`), **Theorems 1–3** write $\mathbf{C}' \cong \mathbf{S}_8 \times \mathbb{Z}_3^8$, $\mathbf{E}_S' \cong \mathbf{S}_{12} \times \mathbb{Z}_2^{12}$, and $\mathbf{E}_{C_i}' \cong \mathbf{S}_{24} \times \mathbb{Z}_2^{24}$, and their proofs explicitly construct set bijections with pairs $(\sigma, x)$ of permutations and orientation vectors. As groups, permuting cubies permutes the coordinates of the orientation vector, so the group structure is the wreath product (`TauCeti.WreathProduct`, i.e., semidirect product $\mathbb{Z}_m^k \rtimes \mathbf{S}_k$) rather than the direct product of groups. We prove both the exact wreath-product group isomorphisms (`cornerConfigSubgroup_mulEquiv`, `singleEdgeConfigSubgroup_mulEquiv`, `coupledEdgeConfigSubgroup_mulEquiv`) and the underlying Cartesian bijections (`cornerConfigSubgroup_equiv_prod`, `singleEdgeConfigSubgroup_equiv_prod`, `coupledEdgeConfigSubgroup_equiv_prod`), together with the compiled non-isomorphism `not_cornerConfigSubgroup_mulEquiv_directProd` showing `CornerConfigSubgroup hn` is not group-isomorphic to `Equiv.Perm (Fin 8) × Multiplicative (Fin 8 → ZMod 3)`.

### Generator Remark for $\mathcal{S}_{\mathrm{conf}}$ in Section 2

In Section 2 (`main.tex:220`), after defining $\mathcal{S}_{\mathrm{conf}}$ geometrically as all cubie-orbit-preserving physical disassemblies and reassemblies (`IsCubieReassembly` / `ConfigGroup n`), a prose remark states that $\mathcal{S}_{\mathrm{conf}}$ is also generated by slice rotations, single edge flips, and single corner twists. For $n \ge 3$, slice rotations, single corner twists, and single edge flips all preserve corner-vs-single-edge sign equality (odd $n$) or corner-vs-center-corner sign equality (even $n$), so they cannot generate a single transposition of two corner cubies in `ConfigGroup n`. We formalize the canonical cubie-reassembly definition as `ConfigGroup n` (matching **Theorems 1–7** and **Corollaries 1–2**) and prove the refutation `not_sliceFlipTwist_closure_eq_configGroup` for all $n \ge 3$.

### Central-Slice Sign Term in Theorem 8 Condition 2

In Section 3.1 (`main.tex:475`), **Theorem 8** Condition 2 writes $\mathrm{sgn}(\rho_{e_{i,j}}) = \mathrm{sgn}(\sigma)\mathrm{sgn}(\tau_i)\mathrm{sgn}(\tau_j)$ for $1 < i \le (n-1)/2$ and $1 < j \ne i \le (n+1)/2$. When $j = (n+1)/2$ is the central slice of an odd cube ($n \ge 5$), slice $j$ contains single edges rather than a coupled-edge orbit $\tau_{c_j}$; as explained in the paper's proof (`main.tex:491-493`), only internal coupled-edge slice turns flip the sign factor, whereas central-slice turns are excluded from $\mathbf{M}_n$ and outer face turns induce an odd 4-cycle on both $\sigma$ and $\rho_{e_{i,(n+1)/2}}$ while inducing even permutations on every coupled-edge orbit. Thus the $j = (n+1)/2$ factor is $+1$ (`coupledSliceSignHom`), whereas substituting $\mathrm{sgn}(\tau_s)$ (`singleEdgePermHom`) fails on an outer face turn of the $5 \times 5 \times 5$ cube as certified by `not_odd_centerEdge_sign_eq_mul_singleEdge_sign`, with repaired invariant `firstLaw_necessary_odd`.

### Pocket Cube Boundary Case $n = 2$ in Theorem 10

In Section 3.2 (`main.tex:524-526`), **Theorem 10** states $\mathbf{C}_{\mathrm{odd}} \cong \mathbf{C}_{\mathrm{even}} \cong \mathcal{A}_8$, arguing in its proof (`main.tex:577-579`) that odd corner permutations cannot fix center corners. On the $2 \times 2 \times 2$ Pocket Cube ($n = 2$), there are no edge or center orbits (`CoupledSliceIdx 2` is empty), and an outer face turn induces an odd 4-cycle on corners with zero polar twist (consistent with the paper's own $n = 2$ order calculation $|\mathbf{G}_2| = 8! \cdot 3^7 = |\mathbf{C}| \cdot |\mathbf{O}_C|$ at `main.tex:1024`). We prove `not_cornerOnlySubgroup_two_mulEquiv_alternating` ($\mathbf{C}_2 \not\cong \mathcal{A}_8$), the $n = 2$ classification `cornerOnlySubgroup_two_mulEquiv_symm` ($\mathbf{C}_2 \cong \mathbf{S}_8$), and the sharp repaired theorem `cornerOnlySubgroup_mulEquiv_alternating` ($\mathbf{C}_n \cong \mathcal{A}_8$ for all $n \ge 3$, specialized in `cornerOnlySubgroup_odd_mulEquiv` and `cornerOnlySubgroup_even_ge_four_mulEquiv`).

### Even Cubes $n \ge 6$ in Theorem 14

In Section 3.2 (`main.tex:768-770`), **Theorem 14** states $\mathbf{E}_{C_i,\mathrm{odd}} \cong \mathcal{A}_{24}$ and $\mathbf{E}_{C_i,\mathrm{even}} \cong \mathbf{S}_{24}$, exhibiting an odd pure coupled-edge permutation on the $4 \times 4 \times 4$ cube (`main.tex:813-836`). On the $4 \times 4 \times 4$ cube ($n = 4$), `CenterEdgeOrbitIdx 4` is empty because there is only one internal slice index $i = 2$, so $\mathbf{E}_{C_1} \cong \mathbf{S}_{24}$ holds (`coupledEdgeOnlySubgroup_four_mulEquiv_symm`). However, for every even $n \ge 6$, a second internal slice $j \ne i$ exists, so Condition 2 of **Theorem 9** (`main.tex:504`, $\mathrm{sgn}(\rho_{e_{i,j}}) = \mathrm{sgn}(\sigma)\mathrm{sgn}(\tau_i)\mathrm{sgn}(\tau_j)$) forces $1 = 1 \cdot \mathrm{sgn}(\tau_i) \cdot 1$, locking $\mathrm{sgn}(\tau_i) = +1$ whenever corners, center edges, and other coupled-edge orbits are fixed. Note that this affects only the pure subgroup $\mathbf{E}_{C_i}$ and not **Corollary 4** ($|\mathbf{G}|_{\mathrm{even}}$), because in $\mathbf{G}_n$ an odd coupled-edge permutation $\tau_i$ is realizable simultaneously with matching odd center-edge permutations $\rho_{e_{i,j}}$. We prove the refutations `not_coupledEdgeOnlySubgroup_even_ge_six_mulEquiv_symm` and `not_coupledEdgeOnlySubgroup_six_mulEquiv_symm` together with `coupledEdgeOnlySubgroup_odd_mulEquiv_alternating`, `coupledEdgeOnlySubgroup_four_mulEquiv_symm`, and the sharp $n \ge 6$ even classification `coupledEdgeOnlySubgroup_even_ge_six_mulEquiv_alternating` ($\mathbf{E}_{C_i,\mathrm{even}} \cong \mathcal{A}_{24}$ for all even $n \ge 6$).

### Worked Example $n = 3$ in Section 3.3

In Section 3.3 (`main.tex:1024`), when substituting $n = 3$ into **Corollary 3** (`main.tex:1017`), the prose writes $|\mathbf{G}| = 8! \cdot 3^7 \cdot 12! \cdot 2^{11}$ while immediately identifying its numerical value as the "43 quintillion valid configurations" of the $3 \times 3 \times 3$ Rubik's Cube. Evaluating **Corollary 3** at $n = 3$ divides by $2^{((3-3)/2)^2 + (3-3)/2 + 1} = 2^1$, giving $8! \cdot 3^7 \cdot 12! \cdot 2^{10} = 43{,}252{,}003{,}274{,}489{,}856{,}000$. We prove both the refutation `not_card_cubeGroup_three_eq_two_pow_eleven` and the exact evaluation `card_cubeGroup_three`.
