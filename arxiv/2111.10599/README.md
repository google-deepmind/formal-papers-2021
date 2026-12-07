# Canonical Coordinates and Natural Equation for Lorentz Surfaces in $\mathbb{R}^3_1$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper by Krasimir Kanchev, Ognian Kassabov, and Velichka Milousheva (`arXiv:2111.10599v1`).

## Formalization Notes

Target source: Krasimir Kanchev, Ognian Kassabov, and Velichka Milousheva, *"Canonical Coordinates and Natural Equation for Lorentz Surfaces in $\mathbb{R}^3_1$"* (`arXiv:2111.10599v1`).

None.

## Source & Attribution

- **Title**: *Canonical Coordinates and Natural Equation for Lorentz Surfaces in $\mathbb R^3_1$*
- **Author(s)**: Krasimir Kanchev, Ognian Kassabov, Velichka Milousheva
- **Copyright**: Copyright © 2021 Krasimir Kanchev, Ognian Kassabov, Velichka Milousheva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.10599 (`arXiv:2111.10599v1`); arXiv math.DG (2021), submitted 2021-11-20
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, remarks, Bonnet-type fundamental theorems, natural equations, and all six Section 5 examples from the compiled manuscript (`arXiv:2111.10599v1`) are formalized and machine-checked in Lean 4 (`Papers.arxiv_2111_10599`) with zero `sorry`s and using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Following standard formalization practice for local differential geometry, surface parametrizations carry explicit open domain and $C^n$ regularity hypotheses (`n ≥ 2` or `n ≥ 3`, and `k + 2` for local existence of $C^{k+2}$ immersions via Frobenius integrability), and domains of coordinate rectangles (`IsCoordRectAround p₀ D`) are stated explicitly for path-integral reconstruction of the second fundamental form coefficients.

## Module Overview

| Module | Source Section | Mathematical Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2111_10599/Minkowski31.lean` | Section 2 | $\mathbb{R}^3_1$ inner product, oriented cross product, proper and general Lorentz motions, isotropic triples, null-curve acceleration nonnegativity, `Fin 2 → ℝ` calculus lemmas |
| `Papers/arxiv_2111_10599/LorentzSurface.lean` | Section 2–3 | First and second fundamental forms, curvatures $K$ and $H$, isotropic coordinates, Frenet formulas, Gauss and Codazzi equations, Theorema Egregium, motion invariance |
| `Papers/arxiv_2111_10599/Bonnet.lean` | Section 2 | Local Bonnet-type existence and rigidity theorem for $(F, L, M, N)$ via Frobenius integrability |
| `Papers/arxiv_2111_10599/CoordChanges.lean` | Section 3 | Direct/swapped isotropic coordinate changes, transformation laws, general-type ($H^2 - K \neq 0$) and first/second kind classification, principal curvatures |
| `Papers/arxiv_2111_10599/CanonicalCoords.lean` | Section 3 | Canonical coordinates, local existence, sign options on first/second kind, uniqueness, and pseudo arc-length characterization on null curves |
| `Papers/arxiv_2111_10599/NaturalEquation.lean` | Section 4 | Natural integro-differential equation, Bonnet-type theorems for general $(F, H)$, CMC two-surface theorem, and minimal surface uniqueness up to arbitrary Lorentz motions |
| `Papers/arxiv_2111_10599/Examples.lean` | Section 5 | Explicit verification of Examples 5.1–5.6 (minimal Enneper surfaces 1 & 2, Lorentz sphere, inequivalent CMC cylinders 1 & 2, hyperbolic Lorentz cone) |

## Source Correspondence

| Source Label / Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 2, Equations `(2.2)`–`(2.4)` (`Frene_X_Y_n-R^3_1-tl`, `Gauss_Null_2-R^3_1-tl`, `Codazzi_12_Null_2-R^3_1-tl`, Theorema Egregium) | `frenet_Xu`, `frenet_Xv`, `frenet_Yu`, `frenet_Yv`, `frenet_lu`, `frenet_lv`, `satisfiesGaussEqOn_of_isotropic`, `satisfiesCodazziEqOn_of_isotropic`, `theorema_egregium_isotropic` | `LorentzSurface.lean` |
| Theorem 2.1 (`Thm-Bonnet_FLMN_R31-tl`) | `bonnet_forward_gauss_codazzi`, `bonnet_unique_proper_lorentzMotion`, `bonnet_unique_of_isIsotropicSurface3`, `bonnet_existence_flmn` | `Bonnet.lean` |
| Equations `(3.3)`–`(3.4)` (`FLMN_tild_1-R^3_1-tl`, `FLMN_tild_2-R^3_1-tl`) | `isotropic_coordChange_classification`, `coeffF_comp_direct`, `coeffL_comp_direct`, `coeffM_comp_direct`, `coeffN_comp_direct`, `coeffF_comp_swapped`, `coeffL_comp_swapped`, `coeffM_comp_swapped`, `coeffN_comp_swapped` | `CoordChanges.lean` |
| Definitions 3.1–3.2, Remark 3.1 (`Def-Gen_Typ_R^3_1-tl`, `Def-Kind12_R^3_1-tl`, `Rem-Gen_Typ_Kind12_R^3_1-tl`) | `IsGeneralTypeOn`, `IsFirstKindOn`, `IsSecondKindOn`, `isGeneralTypeOn_iff_coeffL_coeffN_ne_zero`, `isFirstKindOn_iff_two_distinct_principal`, `isSecondKindOn_iff_no_real_principal` | `CoordChanges.lean` |
| Definition 3.3, Remark 3.2 (`Def_Can_R31-tl`, `Rem_Can_R31-tl`) | `IsCanonicalCoordsOn`, `isCanonicalCoordsOn_independent_of_base_of_const_meanCurv` | `CanonicalCoords.lean` |
| Theorem 3.1, Remark 3.3 (`Can_Coord-exist_R42-tl`, `Rem-Can_Coord-exist_R42-tl`) | `can_coord_exist_signs`, `can_coord_exist`, `can_coord_exist_firstKind_both_signs`, `can_coord_exist_secondKind_invariant_signs` | `CanonicalCoords.lean` |
| Theorem 3.2 (`Can_Coord-uniq_R31-tl`) | `can_coord_uniq` | `CanonicalCoords.lean` |
| Theorem 3.3 (`Can_Coord-Nat-Param_R31-tl`) | `isGeneralTypeOn_iff_regular_null_curves_nondegenerate`, `can_coord_iff_natural_param` | `CanonicalCoords.lean` |
| Equations `(4.1)`–`(4.2)`, Theorem 4.1 (`Thm-Bonnet_Nat_Eq_FH_R31-tl`) | `coeffLFromFH`, `coeffMFromFH`, `coeffNFromFH`, `SatisfiesNatEqOn`, `coeffLMN_from_FH_of_canonical`, `nat_eq_fh_forward`, `bonnet_nat_eq_fh` | `NaturalEquation.lean` |
| Equations `(4.3)`–`(4.6)`, Theorem 4.2, Remark 4.1 (`Thm-Bonnet_Nat_Eq_H_cnst_HK_R31-tl`, `Rem-Bonnet_Nat_Eq_H_cnst_HK_R31-tl`) | `SatisfiesCMCNatEqOn`, `cmc_nat_eq_formulas`, `cmc_nat_eq_forward`, `cmc_two_surfaces_not_equiv`, `bonnet_cmc_two_surfaces` | `NaturalEquation.lean` |
| Equation `(4.7)`, Theorem 4.3 (`Thm-Bonnet_Nat_Eq_Min_K_R31-tl`) | `SatisfiesMinNatEqOn`, `satisfiesMinNatEqOn_iff_satisfiesCMCNatEqOn_zero`, `min_nat_eq_forward`, `bonnet_min_unique` | `NaturalEquation.lean` |
| Example 5.1 (`Exmp-Ennp1_R^3_1-tl`) | `ennp1`, `ennp1Domain`, `isFirstKindOn_ennp1`, `isCanonicalCoordsOn_ennp1`, `satisfiesMinNatEqOn_ennp1` | `Examples.lean` |
| Example 5.2 (`Exmp-Ennp2_R^3_1-tl`) | `ennp2`, `ennp2Domain`, `isSecondKindOn_ennp2`, `isCanonicalCoordsOn_ennp2`, `satisfiesMinNatEqOn_ennp2` | `Examples.lean` |
| Example 5.3 (`Exmp-Sphere_R^3_1-tl`) | `lorentzSphere`, `unitNormal_lorentzSphere`, `not_isGeneralTypeOn_lorentzSphere`, `not_isCanonicalCoordsOn_comp_lorentzSphere`, `not_satisfiesCMCNatEqOn_lorentzSphere` | `Examples.lean` |
| Examples 5.4–5.5 (`Exmp-Cylnd1_R^3_1-tl`, `Exmp-Cylnd2_R^3_1-tl`) | `cylnd1`, `cylnd2`, `isCanonicalCoordsOn_cylnd1`, `isCanonicalCoordsOn_cylnd2`, `satisfiesCMCNatEqOn_cylnd`, `cylnd1_cylnd2_not_equiv` | `Examples.lean` |
| Example 5.6 (`Exmp-Cone1_R^3_1-tl`) | `cone1`, `cone1_not_canonical`, `cone1CoordInv`, `cone1Canon`, `isCanonicalCoordsOn_cone1Canon`, `satisfiesNatEqOn_cone1Canon` | `Examples.lean` |
