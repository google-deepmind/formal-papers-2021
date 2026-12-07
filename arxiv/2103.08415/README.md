# On new surface-localized transmission eigenmodes (`arXiv:2103.08415v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:
Youjun Deng, Yan Jiang, Hongyu Liu, and Kai Zhang,
*On new surface-localized transmission eigenmodes*, `arXiv:2103.08415v1` (submitted 2021-03-15; `LocalizedTEFs_Final.tex`).

## Scope

All definitions, constructions, lemmas, remarks, and theorems compiled in `LocalizedTEFs_Final.tex` (Section 1.1 setup and Section 2 main results in both two and three dimensions for every constant positive refractive index $\mathbf{n} \neq 1$) are formalized inside `namespace Papers.arxiv_2103_08415` and verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2103_08415.lean`](Papers/arxiv_2103_08415/): Umbrella export module for `Papers.arxiv_2103_08415`.
- [`Papers/arxiv_2103_08415/Defs.lean`](Papers/arxiv_2103_08415/Defs.lean): Unit ball $\Omega$, concentric interior sub-ball $\Omega_\tau$, boundary $\partial\Omega$, exterior normal derivative $\partial/\partial\nu$, interior transmission eigenvalue problem (1.1), Definition 2.1 (surface localization), Remark 2.1 (localizing radius $1-\tau$), Remark 2.2 (duality between $\mathbf{n} > 1$ and $0 < \mathbf{n} < 1$, Equation (2.4)), and Bessel transmission characteristic functions $f_m$ (Equation (2.8)) and $f_{m+1/2}$ (Equation (2.31)).
- [`Papers/arxiv_2103_08415/BesselEstimates.lean`](Papers/arxiv_2103_08415/BesselEstimates.lean): Variable-frequency Sturm–Picone Bessel zero upper bounds, large-order zero asymptotics $j_{\nu,s}/\nu \to 1$ and $j'_{\nu,1}/\nu \to 1$, Lemma 2.1 (Equation (2.9)), Lemma 2.2 (Equation (2.12)), selected transmission wavenumber sequences $k_{l_m}$ (Equation (2.13)) in 2D and 3D, and Lemma 2.3 (Equation (2.14)).
- [`Papers/arxiv_2103_08415/RadialLocalization.lean`](Papers/arxiv_2103_08415/RadialLocalization.lean): Convexity of $r \mapsto r J_\nu(\kappa r)^2$ on $(0,1]$ for $0 < \kappa \le \nu$ (Equation (2.19)), the tangent-triangle lower bound (Figure 1), the Carlini auxiliary function $\varphi(x) = x e^{\sqrt{1-x^2}} / (1 + \sqrt{1-x^2})$, the differential Carlini ratio barrier for $J_\nu(x_1)/J_\nu(x_2)$, and the radial $L^2$ localization limit theorems for external and internal modes.
- [`Papers/arxiv_2103_08415/MainResults.lean`](Papers/arxiv_2103_08415/MainResults.lean): Explicit 2D and 3D transmission eigenfunction pairs $(w_m, v_m)$, spherical-coordinate $L^2$ energy reduction, Theorem 2.2, Theorem 2.3, Theorem 2.4 (3D), and Theorem 2.1 for all $\mathbf{n} > 0$, $\mathbf{n} \neq 1$ in $\mathbb{R}^2$ and $\mathbb{R}^3$.

## Paper-to-Lean Correspondence

| Paper item (`LocalizedTEFs_Final.tex`) | Lean declaration (`Papers.arxiv_2103_08415`) |
|:--- |:--- |
| Equation (1.1), transmission eigenpair/eigenvalue (L201–210) | `IsTransmissionEigenpair`, `IsTransmissionEigenvalue` |
| Definition 2.1 (`def:1`, Equation (2.2), L254–259) | `IsSurfaceLocalizedAt`, `IsSurfaceLocalizedSeq` |
| Theorem 2.1 (`thm:main1`, Equation (2.3), L261–266) | `theorem_2_1`, `theorem_2_1_twoD`, `theorem_2_1_threeD` |
| Remark 2.1 (L268–270) | `localizingRadius`, `IsSurfaceLocalizedSeq.eventually_isSurfaceLocalizedAt` |
| Remark 2.2 (`eq:trans11`, Equation (2.4), L272–284) | `IsTransmissionEigenpair.swap_of_inv`, `exists_surfaceLocalized_of_inv_gt_one` |
| Equations (2.6)–(2.8), 2D modes and characteristic function (L295–305) | `transCharFun2D`, `transEigenfun2D_w`, `transEigenfun2D_v` |
| Lemma 2.1 (`lem:1`, Equation (2.9), L308–313; 3D L694–699) | `lemma_2_1`, `lemma_2_1_threeD` |
| Lemma 2.2 (`lem:2`, Equation (2.12), L339–342; 3D L712–726) | `lemma_2_2`, `lemma_2_2_threeD` |
| Equation (2.13), transmission eigenvalue sequence $k_{l_m}$ (L378–383) | `transWavenumber2D`, `transWavenumber3D` |
| Lemma 2.3 (`lem:3`, Equation (2.14), L385–391; 3D L753–756) | `lemma_2_3`, `lemma_2_3_threeD` |
| Theorem 2.2 (`thm:surloc`, Equations (2.18)–(2.24), Figure 1, L432–579) | `tangentTriangleArea_le_radialBesselIntegral`, `carliniPhi`, `theorem_2_2` |
| Theorem 2.3 (`thm:surloc2`, Equation (2.25), L584–646) | `theorem_2_3` |
| Section 2.2 Theorem (3D result, Equations (2.28)–(2.33), L653–764) | `sphericalBesselMode3D`, `transEigenfun3D_w`, `transEigenfun3D_v`, `theorem_2_4` |

## Source & Attribution

- **Title**: *On new surface-localized transmission eigenmodes*
- **Author(s)**: Youjun Deng, Yan Jiang, Hongyu Liu, Kai Zhang
- **Copyright**: Copyright © 2021 Youjun Deng, Yan Jiang, Hongyu Liu, Kai Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.08415 (`arXiv:2103.08415v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
