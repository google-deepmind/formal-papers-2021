# Bier spheres of extremal volume and generalized permutohedra (`arXiv:2108.00618v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Filip D. Jevtić and Rade T. Živaljević, *"Bier spheres of extremal volume and generalized permutohedra"* (`arXiv:2108.00618v1`, compiled source `bier_fans-3.tex`).

All definitions, intermediate lemmas, propositions, theorems, corollaries, repairs, and literal-claim disproofs are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems, zero conjecture axioms, and zero `sorry`s.

## Source & Attribution

- **Title**: *Bier spheres of extremal volume and generalized permutohedra*
- **Author(s)**: Filip D. Jevtić, Rade T. Živaljević
- **Copyright**: Copyright © 2021 Filip D. Jevtić, Rade T. Živaljević (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.00618 (`arXiv:2108.00618`, pinned to `arXiv:2108.00618v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

Modules under [`Papers/arxiv_2108_00618/`](Papers/arxiv_2108_00618/) (11 leaf modules under `namespace Papers.arxiv_2108_00618`):

| Module | Paper Scope (`bier_fans-3.tex`) | Core Content |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2108_00618/Defs.lean) | Preliminaries (§1–§3) | `stdCircuit`, `IsCircuit`, `IsEquiangularCircuit`, `bierSphere`, `BierExtendedFace`, `IsPreposetContraction`, `bierPreposet`, `bierCone`, `starBody`, `vkfPolytope`, `oddMedianPolytope` |
| [`BierCones.lean`](Papers/arxiv_2108_00618/BierCones.lean) | §1 Part 1 (`l. 131–177`) | `bierSphereOrderIsoExtendedFace`, `isCircuit_stdCircuit`, `bierCone_eq_hull`, `linearIndependent_bierCone_gens`, `salient_bierCone`, `isSimplicial_bierCone`, `bierCone_le_bierCone_iff` |
| [`BierPreposets.lean`](Papers/arxiv_2108_00618/BierPreposets.lean) | §1 Part 2 (`l. 195–247`) | Lemma 2 (`bierPreposet_transGen_sup_eq`, `isPreposetContraction_bierPreposet_left/right`, `bierCone_inf`), `braidFan`, `existsUnique_facet_braidPermCone_le_bierCone` |
| [`BierFans.lean`](Papers/arxiv_2108_00618/BierFans.lean) | §1 Part 3 (`l. 181–280`) | Theorem 1 (`bierFan`, `isComplete_bierFan`, `isSimplicial_bierFan`, `braidFan_refines_bierFan`, `bierFanFaceOrderIso`, sharp `bierFan_injective`), Proposition 3 (`bierFan_cones_eq_negRadialBierCones`) |
| [`ExtremalVolume.lean`](Papers/arxiv_2108_00618/ExtremalVolume.lean) | §2 Part 1 (`l. 282–324`) | `bierFacetCount_eq_sum_boundaryCount`, `simplexBaseVol_pos`, `volumeReal_starBody_eq_mul_bierFacetCount`, `volumeReal_starBody_eq` |
| [`BistellarVolume.lean`](Papers/arxiv_2108_00618/BistellarVolume.lean) | §2 Part 2 (`l. 329–380`) | Proposition 4 (`insertMinimalNonFace`, `volumeReal_starBody_insertMinimalNonFace_sub`, `starBody_subset_insertMinimalNonFace_iff`, `starBody_ssubset_insertMinimalNonFace_iff`), Proposition 5 (`volumeReal_starBody_le_of_odd`, `volumeReal_starBody_eq_of_odd_iff`, `volumeReal_starBody_le_of_even`, `volumeReal_starBody_eq_of_even_iff`, `volumeReal_starBody_eq_mul_iff_of_three_le`) |
| [`BalancedVKF.lean`](Papers/arxiv_2108_00618/BalancedVKF.lean) | §2 Part 3 (`l. 384–408`) | Corollary 6 (`starBody_eq_vkfPolytope_of_isBalancedComplex`, `iUnion_starBody_eq_vkfPolytope`), Theorem 7 (`balanced_van_kampen_flores`, `balanced_van_kampen_flores_convexHull`, `balanced_van_kampen_flores_pi`) |
| [`HypersimplexDuality.lean`](Papers/arxiv_2108_00618/HypersimplexDuality.lean) | §3 (`l. 410–558`) | Propositions 8–10 (`extremePoints_vkfPolytope`, `isFace_vkfPolytope_iff`, `oneSidedPolar_vkfPolytope_eq_inter`, `gauge_oneSidedPolar_vkfPolytope`), Corollary 11 (`mem_oneSidedPolar_vkfPolytope_iff`), Definition 12 (`paperHypersimplex_eq_matroid_hypersimplex`, `paperHypersimplex_eq_newton_esymm`), Theorem 13 (`even_oneSidedPolar_vkfPolytope_affineEquiv_hypersimplex`, `odd_oneSidedPolar_vkfPolytope_affineEquiv_oddMedianPolytope`) |
| [`WallCrossing.lean`](Papers/arxiv_2108_00618/WallCrossing.lean) | §4 Part 1 (`l. 566–610`) | Proposition 14 (`prop_wall_crossing`, `prop_wall_crossing_pos_shift`), Definition 15 (`isBoundaryPair_iff_facet`, `boundaryPairEquivFacet`), Proposition 16 (`prop_ridges`, `areAdjacentChambers_bierFan_iff`, `adjacentChambersEquivRidgeConfig`) |
| [`KSubmodularPolytopality.lean`](Papers/arxiv_2108_00618/KSubmodularPolytopality.lean) | §4 Part 2 (`l. 611–665`) | Definition 17 (`IsKSubmodular`), Theorem 18 (`satisfiesWallCrossing_bierFan_iff_isKSubmodular`, `normalFanPolytopeEquivKSubmodular`, `exists_polar_realization_of_isKSubmodular`, `isPolytopalSphere_bierSphereAbstract_of_isKSubmodular`), Corollary 19 (`isGeneralizedPermutahedron_subtype_image_of_normalFan_bierFan`, `thresholdComplex`, `isKSubmodular_thresholdWeight`, `isPolytopalSphere_bierSphereAbstract_thresholdComplex`, `exists_generalizedPermutahedron_polar_thresholdComplex`) |
| [`Errata.lean`](Papers/arxiv_2108_00618/Errata.lean) | Refuted literal claims | Standard-Lean-axioms counterexamples for all 7 source discrepancies (`refute_*`) and non-vacuity witness `isEquiangularCircuit_sqrt_smul_stdCircuit` |

Reusable convex polyhedral fan wall-crossing infrastructure (`SatisfiesWallCrossing`, `facetPolyhedron`, `normalFan_facetPolyhedron_eq_iff_satisfiesWallCrossing`, `exists_pos_shift_satisfiesWallCrossing`, `wall_dependence_unique_scale`) was added in [`PaperLib/Geometry/Convex/PolyhedralFan/WallCrossing.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/PolyhedralFan/WallCrossing.lean). Other reused canonical carriers come from `PaperLib` (`AlexanderDual`, `LpProjectionBody/Bodies` for `ConvexBody.zeroSumSubspace`, `PolyhedralFan/{Basic,SimplicialCoordinates}`, `Polar`, `Polytope/{NormalCone,SimplicialDuality,BoundaryComplex,MakaiVolume}`, `GeneralizedPermutahedron/Basic`, `BasePolytopeEhrhart`, `OctahedralTucker`), `TauCeti`, and `Mathlib` (`PreAbstractSimplicialComplex`, `StdSimplex`, `MvPolynomial.esymm`).

## Formalization Notes

Every claim in `arXiv:2108.00618v1` is faithfully formalized under its natural sharp hypotheses; seven printed inequalities/characterizations containing typographical errors, missing side conditions, or reversed signs are documented below, proved under their sharp repairs in the section modules, and explicitly refuted in [`Errata.lean`](Papers/arxiv_2108_00618/Errata.lean):

1. Eq. (3) (`bier_fans-3.tex:166-170`): reflexive closure vs. reflexive-transitive closure (`refute_eqn_preposet_reflGen_isPreposet`).
2. Theorem 1 (`bier_fans-3.tex:187, 191`): faithfulness of `Fan(K)` fails at `n = 2` (`refute_thm_star_faithfulness_eq_two`), holding for `n ≠ 2`.
3. Proposition 4 (`bier_fans-3.tex:334, 359`): sign `(|B| - |C|) Vol₀` vs. `(|C| - |B|) Vol₀` and inclusion direction `|B| > |C|` vs. `|B| < |C|` (`refute_prop_vol_3_cases_sign_and_inclusion`, `refute_prop_vol_3_cases_gt_direction`).
4. Proposition 5 (`bier_fans-3.tex:375`): minimal-volume uniqueness fails at `n = 2` (`refute_prop_max_vol_minimal_uniqueness_eq_two`), holding for `n ≥ 3`.
5. Proposition 8 (`bier_fans-3.tex:431-435`): `|I|, |J| ≤ n/2` misses `J = Iᶜ` when `2|I| = n` (`refute_prop8_properFace_card_half`).
6. Section 3 polarity, Proposition 10 & Corollary 11 (`bier_fans-3.tex:484-541`): `Δ° = ∇`, `Ω_n° = Δ ∩ ∇`, Prop. 10 `μ_{Ω_n°}`, and Cor. 11 `Ω_n° = Conv(Δ ∩ ∇)` fail for general unnormalized `IsCircuit` (`refute_sec3_general_circuit_polar_identities`), holding under polar-normalized `IsEquiangularCircuit`, while Corollary 11's `|λᵢ| ≤ 1` misses the `1/n` factor (`refute_cor11_oneSidedPolar_bound_one`); Proposition 9 (`μ_K = h_{K°}`) and Theorem 13 hold for every `IsCircuit`.
7. Definition 17 Eq. (23) (`bier_fans-3.tex:614`) and Corollary 19 Eq. (26) (`bier_fans-3.tex:660-662`): `j ∉ X` double-counts `c̄₁, c̄₂` (`refute_def_K_submodular_literal_not_necessary`, `refute_def_K_submodular_literal_not_sufficient`), and `ν μ_L(Y) > (1 - ν) μ_L(Yᶜ)` swaps `ν` and `1 - ν` (`refute_cor19_literal_both`).

This note documents the mathematical discrepancies identified while formalizing Filip D. Jevtić and Rade T. Živaljević, *"Bier spheres of extremal volume and generalized permutohedra"* (`arXiv:2108.00618v1`, `bier_fans-3.tex`). Every literal counterexample below is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Errata.lean`](Papers/arxiv_2108_00618/Errata.lean), and the sharp repaired statements are proved across the main modules.

### 1. Preposet Definition (Eq. (3), `bier_fans-3.tex:166-170`)

- **Source statement**: Defines $\preccurlyeq_\tau$ for $\tau = (A_1, A_2; B)$ as the *reflexive closure* of $\rho_\tau := (A_1 \times B) \cup (B \times B) \cup (B \times A_2)$.
- **Discrepancy**: Whenever $A_1, A_2, B$ are all nonempty, $(a_1, b) \in \rho_\tau$ and $(b, a_2) \in \rho_\tau$ hold for $a_1 \in A_1, b \in B, a_2 \in A_2$, while $(a_1, a_2) \notin \rho_\tau$ and $a_1 \neq a_2$; thus the reflexive closure is not transitive and fails to be a preposet (whereas Lemma 2 and the preposet–braid cone correspondence require transitivity).
- **Disproof**: `Papers.arxiv_2108_00618.refute_eqn_preposet_reflGen_isPreposet` ($n = 3$, $K = \{\{0\}\}$, $\tau = (\{0\}, \{2\}; \{1\})$).
- **Repair**: Define `bierPreposet` as the reflexive-transitive closure `Relation.ReflTransGen (bierGenRel τ)` ([`Defs.lean`](Papers/arxiv_2108_00618/Defs.lean)), so `isPreposet_bierPreposet` and Lemma 2 ([`BierPreposets.lean`](Papers/arxiv_2108_00618/BierPreposets.lean)) hold identically.

### 2. Faithfulness of `Fan(K)` for $n = 2$ (Theorem 1, `bier_fans-3.tex:187, 191`)

- **Source statement**: Theorem 1 asserts unconditionally that $Fan(K_1) = Fan(K_2)$ implies $K_1 = K_2$.
- **Discrepancy**: When $n = 2$, $\delta_0 + \delta_1 = 0$ in $H_0$, so $\delta_1 = -\delta_0$. Consequently, the empty complex $K_1 = \emptyset$ and the single-vertex complex $K_2 = \{\{0\}\}$ are distinct proper complexes whose canonical Bier fans coincide (`{⊥, hull {δ₀}, hull {-δ₀}}`).
- **Disproof**: `Papers.arxiv_2108_00618.exists_ne_bierFan_eq_two` ([`BierFans.lean`](Papers/arxiv_2108_00618/BierFans.lean)) and `Papers.arxiv_2108_00618.refute_thm_star_faithfulness_eq_two` ([`Errata.lean`](Papers/arxiv_2108_00618/Errata.lean)).
- **Repair**: Prove sharp faithfulness `bierFan_injective` for all $n \neq 2$ ([`BierFans.lean`](Papers/arxiv_2108_00618/BierFans.lean)).

### 3. Bistellar Volume Sign and Inclusion Direction (Proposition 4, `bier_fans-3.tex:334, 359`)

- **Source statement**: Line 334 prints $Vol(Star(K')) - Vol(Star(K)) = V(K', K) = (|B| - |C|) Vol_0$, and line 359 states $Star(K) \subsetneq Star(K') \iff |B| > |C|$.
- **Discrepancy**: Both formulas reverse the sign/direction relative to lines 338–340 ($V(K', K) > 0$ when $|B| < n/2$). Inserting a minimal non-face $B$ into $K$ removes the $|B|$ facets in the bistellar link extending $B \setminus \{i\}$ and adds the $|C|$ facets extending $B$, changing the total facet count by $|C| - |B|$ and the volume by $(|C| - |B|) Vol_0$. Likewise $Star(K) \subsetneq Star(K')$ holds iff $|B| < |C|$, while $|B| > |C|$ gives the reverse strict inclusion $Star(K') \subsetneq Star(K)$.
- **Disproofs**: `Papers.arxiv_2108_00618.refute_prop_vol_3_cases_sign_and_inclusion` ($n = 3$, $K = \emptyset$, $B = \{0\}$) and `Papers.arxiv_2108_00618.refute_prop_vol_3_cases_gt_direction` ($n = 3$, $K = \{\{0\}, \{1\}\}$, $B = \{0, 1\}$).
- **Repair**: Proved exact identities `bierFacetCount_insertMinimalNonFace_sub`, `volumeReal_starBody_insertMinimalNonFace_sub`, `starBody_ssubset_insertMinimalNonFace_iff`, and `starBody_insertMinimalNonFace_ssubset_iff` ([`BistellarVolume.lean`](Papers/arxiv_2108_00618/BistellarVolume.lean)).

### 4. Minimal-Volume Uniqueness for $n = 2$ (Proposition 5, `bier_fans-3.tex:375`)

- **Source statement**: Proposition 5 asserts that $Bier(K)$ has minimal volume iff $K = \partial\Delta_{[n]}$ or $K = \{\emptyset\}$.
- **Discrepancy**: For $n = 2$, every proper complex $K \subsetneq 2^{[2]}$ has `bierFacetCount K = 2`, including $K = \{\{0\}\} \notin \{\emptyset, \partial\Delta_{[2]}\}$.
- **Disproof**: `Papers.arxiv_2108_00618.exists_minimal_bierFacetCount_ne_two`, `Papers.arxiv_2108_00618.exists_minimal_volumeReal_starBody_ne_two` ([`BistellarVolume.lean`](Papers/arxiv_2108_00618/BistellarVolume.lean)), and `Papers.arxiv_2108_00618.refute_prop_max_vol_minimal_uniqueness_eq_two` ([`Errata.lean`](Papers/arxiv_2108_00618/Errata.lean)).
- **Repair**: Sharp characterization `bierFacetCount_eq_iff_of_three_le` and `volumeReal_starBody_eq_mul_iff_of_three_le` for all $n \ge 3$ ([`BistellarVolume.lean`](Papers/arxiv_2108_00618/BistellarVolume.lean)).

### 5. Proper Faces of the Van Kampen–Flores Polytope (Proposition 8, `bier_fans-3.tex:431-435, 443`)

- **Source statement**: Proposition 8 characterizes proper faces $\mathrm{Conv}(\{u_i\}_{i \in I} \cup \{-u_j\}_{j \in J})$ of $\Omega_n$ by $I \cap J = \emptyset$ and $|I|, |J| \le n/2$.
- **Discrepancy**: When $n$ is even and $|I| = n/2$, any linear functional satisfying $\langle z, u_i \rangle = 1$ for $i \in I$ and $-1 \le \langle z, u_k \rangle \le 1$ with $\sum_{k=1}^n \langle z, u_k \rangle = 0$ is forced to satisfy $\langle z, -u_j \rangle = 1$ for every $j \in I^c$. Hence $(I, J)$ is a face iff either $|I|, |J| < n/2$ (with $I \cap J = \emptyset$), or $2|I| = n$ and $J = I^c$ (symmetrically, $2|J| = n$ implies $I = J^c$, which also forces $2|I| = n$ and $J = I^c$). Moreover, $n \ge 3$ is required for $\{\pm u_i\}$ to form $2n$ distinct vertices (at $n = 2$, $u_0 = -u_1$). Notice line 443 also prints $\{u_j\}_{j \in J}$ without the minus sign from line 431.
- **Disproof**: `Papers.arxiv_2108_00618.refute_prop8_properFace_card_half` ($n = 4$, $I = \{0, 1\}$, $J = \emptyset$).
- **Repair**: `isFace_vkfPolytope_iff` and `exists_pair_eq_of_isFace_vkfPolytope` for $n \ge 3$ ([`HypersimplexDuality.lean`](Papers/arxiv_2108_00618/HypersimplexDuality.lean)).

### 6. Polarity Normalization and Polar Coordinate Bound (§3, Prop. 10, Cor. 11, `bier_fans-3.tex:484-541`)

- **Source statement**: Section 3 (`l. 484-491`), Proposition 10 (`l. 506-511`), and Corollary 11 (`l. 539`) assert $\Delta^\circ = \nabla$, $\nabla^\circ = \Delta$, $\Omega_n^\circ = \Delta \cap \nabla$, $\mu_{\Omega_n^\circ}(x) = n \max_i |\lambda_i|$, and $\Omega_n^\circ = \mathrm{Conv}(\Delta \cap \nabla) = \{x = \sum_{i=1}^n \lambda_i a_i \mid \sum_{i=1}^n \lambda_i = 0 \text{ and } (\forall i)\, |\lambda_i| \le 1\}$ for any circuit $u = (a_i)_{i=1}^n$. (Proposition 9 itself, $\mu_K = h_{K^\circ}$ at `l. 474-479`, holds unconditionally and is proved via `gauge_vkfPolytope_eq_innerSupportFun_polar`.)
- **Discrepancy**:
  1. For a general unnormalized circuit (e.g. `stdCircuit` with $\langle \delta_i, \delta_j \rangle = \delta_{ij} - 1/n$), the polar identities $\Delta^\circ = \nabla$, $\nabla^\circ = \Delta$, $\Omega_n^\circ = \Delta \cap \nabla$, $\mu_{\Omega_n^\circ}(x) = n \max_i |\lambda_i|$, and $\Omega_n^\circ = \mathrm{Conv}(\Delta \cap \nabla)$ fail unless $u$ is **polar-normalized** (`IsEquiangularCircuit`, $\langle u_i, u_j \rangle = n\delta_{ij} - 1$, such as $\sqrt{n}\,\delta_i$). Note that Theorem 13 (`Ω_n° ≃ Δ_{2k,k}` / `oddMedianPolytope`) still holds unconditionally for *every* `IsCircuit u`.
  2. Even for polar-normalized equiangular circuits where Proposition 10 holds ($\mu_{\Omega_n^\circ}(x) = n \max_i |\lambda_i|$), the unit ball $\mu_{\Omega_n^\circ}(x) \le 1$ in Corollary 11 is cut out by $|\lambda_i| \le 1/n$, not $|\lambda_i| \le 1$. (The proof of Theorem 13 at line 555 uses the rescaling $\lambda_i = 2x_i - 1$ corresponding to $|\lambda_i| \le 1$ on $x_i \in [0, 1]$, whereas $R_n = \Omega_n^\circ$ requires $|n\lambda_i| \le 1$, i.e. $x_i = (n\lambda_i + 1)/2 \in [0, 1]$.)
- **Disproofs**: `Papers.arxiv_2108_00618.refute_sec3_general_circuit_polar_identities` (`stdCircuit` on `Fin 3`, witnessing $-3\delta_0 \in \Delta^\circ \setminus \nabla$, $3\delta_0 \in \nabla^\circ \setminus \Delta$, and $\delta_0 - \delta_1 \in \Omega_3^\circ \setminus (\Delta \cap \nabla)$ with $\mu_{\Omega_3^\circ}(\delta_0 - \delta_1) \le 1 \neq 3$) and `Papers.arxiv_2108_00618.refute_cor11_oneSidedPolar_bound_one` ($n = 3$, $u_i = \sqrt{3}\delta_i$, $\lambda = (1, -1, 0)$).
- **Repair**: `oneSidedPolar_simplex_eq_neg`, `oneSidedPolar_neg_simplex_eq`, `oneSidedPolar_vkfPolytope_eq_inter`, `gauge_oneSidedPolar_vkfPolytope`, `mem_inter_convexHull_circuit_iff`, and `mem_oneSidedPolar_vkfPolytope_iff` with $|\lambda_i| \le n^{-1}$, together with unconditional `IsCircuit` realizations `even_oneSidedPolar_vkfPolytope_affineEquiv_hypersimplex` and `odd_oneSidedPolar_vkfPolytope_affineEquiv_oddMedianPolytope` ([`HypersimplexDuality.lean`](Papers/arxiv_2108_00618/HypersimplexDuality.lean)).

### 7. $K$-Submodular $V$-Inequality and Threshold Verification (`bier_fans-3.tex:614, 660-662`)

- **7a (Eq. (23), `bier_fans-3.tex:614`)**:
  - **Source statement**: Definition 17 writes the $V$-configuration inequality as $f(\bar{c}_1) + f(\bar{c}_2) + \sum_{j \notin X} f(\bar{j}) > \sum_{i \in X} f(i)$, where $Y = X \cup \{c_1, c_2\}$.
  - **Discrepancy**: Because $c_1, c_2 \notin X$, summing over $j \notin X$ double-counts $f(\bar{c}_1)$ and $f(\bar{c}_2)$ compared to the unique wall-crossing linear dependence $-\sum_{i \in X} \delta_i + \sum_{j \notin Y} \bar{\delta}_j + \bar{\delta}_{c_1} + \bar{\delta}_{c_2} = 0$. The literal condition with $j \notin X$ is neither necessary nor sufficient for $Fan(K)$ to be the normal fan of $P_f$.
  - **Disproofs**: `Papers.arxiv_2108_00618.refute_def_K_submodular_literal_not_necessary` ($n = 3$, $K = \emptyset$, $f(\bar{0}) = f(\bar{1}) = -1$, $f(\bar{2}) = 3$) and `Papers.arxiv_2108_00618.refute_def_K_submodular_literal_not_sufficient` ($n = 3$, $K = \{\{2\}\}$, $f(2) = 6$, $f(\bar{0}) = f(\bar{1}) = 2$, $f(\bar{2}) = -5$).
  - **Repair**: Define `IsKSubmodular` with $j \notin Y$ (`(X ∪ {c₁, c₂})ᶜ`), under which `satisfiesWallCrossing_bierFan_iff_isKSubmodular` and `normalFanPolytopeEquivKSubmodular` hold ([`KSubmodularPolytopality.lean`](Papers/arxiv_2108_00618/KSubmodularPolytopality.lean)).
- **7b (Eq. (26), `bier_fans-3.tex:660-662`)**:
  - **Source statement**: The first inequality in Eq. (26) is printed as $\nu \mu_L(Y) > (1 - \nu) \mu_L(Y^c)$ for any non-simplex $Y \notin T_{\mu_L < \nu}$.
  - **Discrepancy**: For `thresholdWeight` ($f(i) = (1 - \nu) L_i$, $f(\bar{j}) = \nu L_j$), the $\Lambda$-inequality Eq. (22) evaluates to $(1 - \nu) \mu_L(Y) > \nu \mu_L(Y^c)$, with coefficients $(1 - \nu)$ and $\nu$ swapped compared to the printed text.
  - **Disproof**: `Papers.arxiv_2108_00618.refute_cor19_literal_both` ($n = 3$, $L = (1/2, 1/4, 1/4)$, $\nu = 1/10$, $Y = \{1, 2\}$).
  - **Repair**: Proved `isKSubmodular_thresholdWeight` and `isPolytopalSphere_bierSphereAbstract_thresholdComplex` ([`KSubmodularPolytopality.lean`](Papers/arxiv_2108_00618/KSubmodularPolytopality.lean)).

### Editorial & Cross-Reference Notes

- In `bier_fans-3.tex`, Theorem 1 (`l. 181`) and Lemma 2 (`l. 218`) share a single LaTeX `problem` counter, so the proof heading at `l. 223` reads `Proof of Lemma 1` (and `l. 238, 243` have minor subscript typos $A_1' \cup B$ and $A_2 \setminus A_2''$); the formalized statement and proof in [`BierPreposets.lean`](Papers/arxiv_2108_00618/BierPreposets.lean) establish the intended result cleanly.
- In Theorem 18 (`l. 619-620`), the paper informally states a bijection between convex realizations of $Bier(K)$ with radial fan $\mathcal{F}$ and $K$-submodular functions $f$. Since a $K$-submodular function $f$ need not be strictly positive, the associated polytope $P_f$ need not contain $0$ in its interior (`zero_mem_interior_iff_pos_of_normalFan_bierFan`); accordingly, `normalFanPolytopeEquivKSubmodular` states the exact bijection with full-dimensional polytopes in $H_0$ having normal fan `bierFan hK`, complemented by `exists_polar_realization_of_isKSubmodular` which extracts a polar simplicial polytope realization of $Bier(K)$ via an interior positive shift (`prop_wall_crossing_pos_shift`).
- In Corollary 19 (`l. 646-650`), for $T_{\mu_L < \nu} \subsetneq 2^{[n]}$ to be proper when $\mu_L([n]) = 1$, $\nu \le 1$ is required alongside $\nu > 0$.
