# Formalization of `arXiv:2106.04946v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Payel Karmakar, *CR-submanifolds of Some Lorentzian Manifolds and K-manifolds*, `arXiv:2106.04946v1` (*Ganita* 72(1), 2022, 77–95), in Lean 4 inside `namespace Papers.arxiv_2106_04946` strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All well-posed definitions, pseudo-Riemannian and framed submanifold foundations, structural collapse lemmas, sound propositions/lemmas/theorems, sharp repaired characterizations (including `(1.17)`, `(1.26)`, `Theorem 2.1.1`, `Proposition 2.2.3 (Part 2)`, `Theorem 2.3.1` for `s = 1`, `Theorem 2.3.2` under `IsAllXiSplit`, and `Theorem 2.4.2`), and joint non-vacuity witnesses are proved in full, while every literal claim in the source paper that is irreparably false under its stated hypotheses is formally disproved under all standing and properness hypotheses on smooth nondegenerate manifolds and catalogued in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *CR-submanifolds of Some Lorentzian Manifolds and K-manifolds*
- **Author(s)**: Payel Karmakar
- **Copyright**: Copyright © 2021 Payel Karmakar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.04946 (`arXiv:2106.04946v1`); *Ganita* 72(1), 2022, 77–95
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [Papers/arxiv-2106.04946.lean](Papers/arxiv_2106_04946/): root export module importing all eleven paper modules.
- [SubmanifoldDefs.lean](Papers/arxiv_2106_04946/SubmanifoldDefs.lean): pseudo-Riemannian normal space, ambient pullback covariant derivative `ambientCov`, second fundamental form `sff`, shape operator `shapeOp`, normal connection `normalCov`, Gauss equation `(1.35)` (`gauss_equation`), mean curvature `meanCurvature`, and distribution predicates `(1.32)`–`(1.42)`.
- [Defs.lean](Papers/arxiv_2106_04946/Defs.lean): `LorentzianCRSubmanifold`, projectors `projH`/`projV`, operators `tanPhi`/`normPhi`/`tanPhiN`/`normPhiN`, `(1.28)`–`(1.39)`, `(2.14)` decomposition, and `IsXiHorizontal`/`IsXiVertical`.
- [FramedDefs.lean](Papers/arxiv_2106_04946/FramedDefs.lean): `FramedCRSubmanifold` over `FramedMetricPhiStructure s I_N N`, characteristic splitting predicates `IsAllXiHorizontal`, `IsAllXiVert`, `IsAllXiSplit`, `isAllXiSplit_of_le_one`, and `(2.14)` connection identities.
- [LCS.lean](Papers/arxiv_2106_04946/LCS.lean): §1 `(1.10)` (`eq_1_10_rho_eq`), `(1.12)` rank (`finrank_range_φ_eq`), `(1.14)` (`eq_1_14`), `(1.15)` (`eq_1_15`), repaired `(1.17)` (`eq_1_17_repaired`), `(1.19)` refutation (`not_satisfies_eq_1_19`), §2.1 structural collapse lemmas (`finrank_vert_le_one`, `sff_ξ_tan_eq_zero_of_isLCSManifold`, `sff_eq_zero_of_mem_vert`, `phi_apply_of_mem_normalSpace`), `prop_2_1_1`, `prop_2_1_2`, `thm_2_1_2`, `prop_2_1_3_*`, `lemma_2_1_1`, `thm_2_1_3`, `prop_2_1_4`, `thm_2_1_4`, `thm_2_1_5`, `cor_2_1_2`, `thm_2_1_6`, `no_unit_vert_of_xiHorizontal`, `thm_2_1_7`, and `sff_tanPhi_tanPhi_of_foliate_of_isLCSManifold`.
- [LCSExamples.lean](Papers/arxiv_2106_04946/LCSExamples.lean): `warped3IdCR`, `warped3SplitCR`, §1 `(1.17)` disproof (`not_satisfies_eq_1_17`), repaired `Theorem 2.1.1` (`thm_2_1_1_repaired`, `finrank_vert_eq_one_of_ne_bot`, and boundary witness `warped3IdCR_boundary_vert_eq_bot`), `cor_2_1_1_false`, §2.1 `ℝ⁷` LP-cosymplectic comparison `lcs_example_discrepancies`, and non-vacuity witnesses `lcs_witness_warped3IdCR` / `lcs_witness_warped3SplitCR`.
- [LPCosymplectic.lean](Papers/arxiv_2106_04946/LPCosymplectic.lean): §2.2 structural identities (`normalCov_normPhiN`, `shapeOp_normPhiN_sub_tanPhi_shapeOp`), `prop_2_2_1`, `prop_2_2_2`, `prop_2_2_3_part1`, `prop_2_2_3_part2_repaired`, `lem_2_2_1`, `thm_2_2_2_part1`, `thm_2_2_2_part2`, `thm_2_2_2`, `sff_tanPhi_tanPhi_of_foliate_of_isLPCosymplectic`, `prop_2_2_4`, `thm_2_2_4`, `thm_2_2_5`, `IsContactCRProduct`, and `thm_2_2_6`.
- [LPCosymplecticExamples.lean](Papers/arxiv_2106_04946/LPCosymplecticExamples.lean): `lpCosymplectic5`, §1 `(1.5)` disproof (`not_satisfies_eq_1_5_smooth`, `not_satisfies_eq_1_5`), CR-submanifolds `crEx1`, `crEx2`, `crEx3`, refutations `thm_2_2_1_false`, `prop_2_2_3_part2_literal_false`, `thm_2_2_3_false`, `thm_2_2_3_literal_false`, `eq_1_44_lorentzian_false`, and joint non-vacuity witnesses.
- [SManifold.lean](Papers/arxiv_2106_04946/SManifold.lean): `idHorizCR`, `stdSphere3IdCR`, proper `stdSphere3SplitCR`, `cor_2_3_1_false` on `stdSphere3SplitCR`, sharp `s = 1` `FramedCRSubmanifold.thm_2_3_1_of_s_eq_one`, sharp `FramedCRSubmanifold.thm_2_3_2_repaired`, and unconditional `s ≤ 1` (`s = 1`) / `IsAllXiVert` characterizations.
- [SManifoldCounterexample.lean](Papers/arxiv_2106_04946/SManifoldCounterexample.lean): `s = 2` `S`-manifold `SManifold4`, proper `2 + 2` `sManifold4TwoTwoCR` refuting `thm_2_3_1_false` (`sManifold4TwoTwoCR_witness`), proper `3 + 1` `sManifold4CounterexampleCR` refuting `thm_2_3_2_literal_false`, and non-vacuity `sManifold4_nonvacuity`.
- [GKM.lean](Papers/arxiv_2106_04946/GKM.lean): `unrepaired_kenmotsu_phi_eq_zero`, `not_unrepaired_kenmotsu_of_exists_phi_ne_zero`, `covDerivPhi_ξ_eq_zero_of_isKenmotsuSManifold`, `FramedCRSubmanifold.xiHorizontal_vert_eq_bot_of_isDistribLeafTotallyGeodesic_isKenmotsuSManifold`, `FramedCRSubmanifold.thm_2_4_2_repaired`, and specializations `FramedCRSubmanifold.thm_2_4_2_of_isAllXiVert` / `FramedCRSubmanifold.thm_2_4_2_of_le_one` / `FramedCRSubmanifold.thm_2_4_2_of_s_eq_one`.
- [GKMExamples.lean](Papers/arxiv_2106_04946/GKMExamples.lean): local `(c₁, c₂)`-parameterized `GKM7` / `gkm7FramedPhi` (`isKenmotsuSManifold_gkm7FramedPhi`, `not_unrepaired_kenmotsu_gkm7FramedPhi`), repaired orthonormal frame `gkm7Frame`, `gkm_example_discrepancies`, 6D hypersurface `GKM6` with `gkm6HorizCR` and `gkm6VertCR`, disproofs `thm_2_4_1_false` and `thm_2_4_2_literal_false`, and non-vacuity witnesses.

## Shared Mathematical Modules

- Reusable shared foundations live in:
  - `PaperLib.Geometry.Contact.LorentzianParacontact` (`ContactGeometry.LorentzianAlmostParacontactStructure`, `LorentzianAlmostParacontactMetricStructure`, `IsLCSManifold`, `IsLPCosymplectic`, curved `Warped3Space` / `warped3LCS`, flat `minkowski5LPCosymplectic`),
  - `PaperLib.Geometry.Contact.FramedMetric` (`ContactGeometry.FramedPhiStructure`, `FramedMetricPhiStructure`, `IsSManifold`, `IsKenmotsuSManifold`, `stdSphere3FramedPhi`, `KenmotsuS7` / `kenmotsuS7FramedPhi`),
  - `PaperLib.Geometry.PseudoRiemannian.Submanifold` (`PseudoRiemannianGeometry.IsPseudoRiemannianImmersion`, `IsPseudoRiemannianEmbedding`, `pullbackBilin`, `pullback`, `tangentRetract`, `tangentProj`, `normalProj`),
  - built on `TauCeti.Geometry.Manifold.Riemannian` and `Mathlib`.

## Formalization Notes

### Mathematical Errata and Formalization Notes (`arXiv:2106.04946v1`)

This document records statement and construction discrepancies found while formalizing Payel Karmakar, *CR-submanifolds of Some Lorentzian Manifolds and K-manifolds*, `arXiv:2106.04946v1` (*Ganita* 72(1), 2022, 77–95; compiled source `main.tex`), strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All disproofs hold **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with all standing and local hypotheses intact, paired with non-vacuity witnesses on the underlying smooth pseudo-Riemannian or framed metric manifolds. Every sound theorem, proposition, lemma, and corollary in Sections 1 and 2.1–2.4 is formalized directly (and paired with sharp repaired characterizations or vacuity analyses where applicable), so no strictly dependent downstream results are left unformalized.

---

### 1. Ambient Structure Equations (§1)

### 1.1 Lorentzian almost paracontact `(1.5)`, `(1.12)`, `(1.17)`, and `(1.19)` (`main.tex:57, 87, 103, 108–111`, `arXiv:2106.04946v1`)

- **Equation `(1.5)` (`main.tex:57`)**:
  - *Compiled claim*: In a Lorentzian almost paracontact metric manifold, $2\varphi(X, Y) = (\bar\nabla_X \eta)Y + (\bar\nabla_Y \eta)X$.
  - *Discrepancy & refutation*: This relation holds in LP-Sasakian (`\alpha = 1`) manifolds, not in general Lorentzian almost paracontact metric manifolds (e.g., LP-cosymplectic manifolds have $\bar\nabla\eta = 0$ while $\varphi \neq 0$). Disproved in `Papers.arxiv_2106_04946.not_satisfies_eq_1_5` and `Papers.arxiv_2106_04946.not_satisfies_eq_1_5_smooth` (`LPCosymplecticExamples.lean`) on `(E5, lpCosymplectic5)` at $X = Y = e_1$ ($2 g(\varphi e_1, e_1) = 2 \neq 0 = (\bar\nabla_{e_1} \eta)e_1 + (\bar\nabla_{e_1} \eta)e_1$).
- **Equation `(1.12)` (`main.tex:87`)**:
  - *Note*: The paper states $\mathrm{rank}\,\varphi = 2n$ while assuming only $n > 2$ (`main.tex:81`), which strictly matches odd ambient dimension $\dim M = 2n + 1$; in arbitrary dimension, `Papers.arxiv_2106_04946.finrank_range_φ_eq` (`LCS.lean`) proves $\mathrm{rank}\,\varphi = \dim M - 1$ everywhere via `ContactGeometry.LorentzianAlmostParacontactStructure.range_φ`.
- **Equation `(1.17)` (`main.tex:103`)**:
  - *Compiled claim*: $\bar R(X, Y)Z = \varphi R(X, Y)Z + (\alpha^2 - \rho)\{g(Y, Z)\eta(X) - g(X, Z)\eta(Y)\}$.
  - *Discrepancy, refutation & repair*: Literally ill-typed (adds a scalar to a tangent vector and omits the bar on $R$), and even after vector-correcting the scalar term with $\xi$ and writing $\bar R$ on the right, the $+$ sign fails because $\varphi^2 = I + \eta \otimes \xi$ and $\eta(\xi) = -1$ give $\bar R(X, Y)Z = \varphi(\bar R(X, Y)Z) - \eta(\bar R(X, Y)Z)\xi$ where $\eta(\bar R(X, Y)Z) = (\alpha^2 - \rho)(g(Y, Z)\eta(X) - g(X, Z)\eta(Y))$. Disproved on curved `warped3LCS` in `Papers.arxiv_2106_04946.not_satisfies_eq_1_17` (`LCSExamples.lean`) and sharply repaired with a $-$ sign in `Papers.arxiv_2106_04946.eq_1_17_repaired` (`LCS.lean`).
- **Equation `(1.19)` (`main.tex:108–111`)**:
  - *Compiled claim*: For any Lorentzian almost paracontact metric manifold, $(\bar\nabla_X \varphi)Y = g(X, Y)\xi + 2\eta(X)\eta(Y)\xi$.
  - *Discrepancy & refutation*: Comparing with `(1.16)` (`(\bar\nabla_X\varphi)Y = \alpha(g(X,Y)\xi + 2\eta(X)\eta(Y)\xi + \eta(Y)X)`), both $\alpha$ and $\eta(Y)X$ are omitted, and evaluating at $X = Y = \xi$ yields $\eta((\bar\nabla_\xi \varphi)\xi) = 0$ on the left and $g(\xi, \xi)\eta(\xi) + 2\eta(\xi)^3 = -1$ on the right for every nonempty Lorentzian almost paracontact metric manifold. Disproved in `Papers.arxiv_2106_04946.not_satisfies_eq_1_19` (`LCS.lean`).

### 1.2 Kenmotsu `S`-manifold axioms `(1.26)` + `(1.27)` (`main.tex:139–147`, `arXiv:2106.04946v1`)

- **Compiled claim**: A GKM-manifold (Kenmotsu `S`-manifold) satisfies
  $$(\bar\nabla_X \varphi)Y = \sum_{i=1}^s \{g(\varphi X, Y)\xi_i - \eta_i(Y)\varphi^2 X\}, \qquad \bar\nabla_X \xi_i = -\varphi^2 X.$$
- **Mathematical discrepancy**: Evaluating `(1.26)` at $Y = \xi_j$ gives $(\bar\nabla_X \varphi)\xi_j = -\varphi(\bar\nabla_X \xi_j) = \varphi^3 X = -\varphi X$ on the left (using `(1.27)` and $\varphi^3 + \varphi = 0$), whereas the right-hand side evaluates to $-\varphi^2 X$. Thus for every $s \ge 1$, the pair `(1.26)` + `(1.27)` implies $\varphi X = \varphi^2 X$, hence $\varphi X = 0$ everywhere.
- **Formalized refutation & repair**: Triviality is proved in `Papers.arxiv_2106_04946.unrepaired_kenmotsu_phi_eq_zero` and `Papers.arxiv_2106_04946.not_unrepaired_kenmotsu_of_exists_phi_ne_zero` (`GKM.lean`), as well as `Papers.arxiv_2106_04946.not_unrepaired_kenmotsu_gkm7FramedPhi` (`GKMExamples.lean`). Replacing the final term $-\eta_i(Y)\varphi^2 X$ by $-\eta_i(Y)\varphi X$ makes `(1.26)` compatible with `(1.27)` (`ContactGeometry.FramedMetricPhiStructure.IsKenmotsuSManifold`), agrees with classical Kenmotsu manifolds at $s = 1$, and is realized non-trivially on `ContactGeometry.kenmotsuS7FramedPhi` (`FramedMetric.lean`) and the `(c₁, c₂)`-parameterized family `gkm7FramedPhi` (`GKMExamples.lean`).

### 1.3 Second fundamental form sign `(1.44)` on foliate $\xi$-horizontal CR-submanifolds (`main.tex:218–220`, `arXiv:2106.04946v1`)

- **Compiled claim**: In a foliate $\xi$-horizontal contact CR-submanifold, $h(\varphi X, \varphi Y) = h(\varphi^2 X, Y) = -h(X, Y)$.
- **Mathematical discrepancy**: While $-h(X, Y)$ corresponds to almost contact manifolds ($\varphi^2 X = -X + \eta(X)\xi$), in Lorentzian almost paracontact manifolds (`(1.11)`, $\varphi^2 X = X + \eta(X)\xi$) with $h(\xi, \cdot) = 0$ (`(LCS)_n` and LP-cosymplectic), foliate $\xi$-horizontal CR-submanifolds satisfy $h(\varphi X, \varphi Y) = h(\varphi^2 X, Y) = +h(X, Y)$.
- **Formalized refutation & repair**: The literal $-h(X, Y)$ relation for Lorentzian CR-submanifolds is disproved in `Papers.arxiv_2106_04946.eq_1_44_lorentzian_false` (`LPCosymplecticExamples.lean`) via `crEx3` in `lpCosymplectic5`. The positive-sign identity is proved in `Papers.arxiv_2106_04946.sff_tanPhi_tanPhi_of_foliate_of_isLPCosymplectic` (`LPCosymplectic.lean`) and `Papers.arxiv_2106_04946.sff_tanPhi_tanPhi_of_foliate_of_isLCSManifold` (`LCS.lean`).

---

### 2. CR-Submanifolds of `(LCS)_n`-Manifolds (§2.1)

### 2.1 Structural restriction `(LCS)_n` and `Theorem 2.1.1` (repaired, `main.tex:229–243`, `arXiv:2106.04946v1`)

- **Compiled claim**: Let $M$ be a totally umbilical contact CR-submanifold of an `(LCS)_n`-manifold $\tilde M$. Then $\dim D^\perp = 1$.
- **Mathematical discrepancy & repair**: Every vector $v \in D^\perp_x$ satisfies $\varphi(d\iota v) = d\iota(v + \eta_{\tan}(v)\xi_{\tan}) \in T^\perp_x M$, which forces $v + \eta_{\tan}(v)\xi_{\tan} = 0$, so $D^\perp_x \subseteq \mathbb{R}\cdot \xi_{\tan}(x)$ and $\dim D^\perp_x \le 1$ unconditionally (`finrank_vert_le_one` in `LCS.lean`). In the printed proof (`main.tex:231–243`), nonzero non-null $X, Y \in D^\perp$ are chosen, tacitly assuming properness $D^\perp \neq \{0\}$ (and non-nullity), whereas on an invariant submanifold $D^\perp = \{0\}$ one has $\dim D^\perp = 0$. Adding the tacit nontriviality condition $D^\perp_x \neq \bot$ everywhere makes the theorem true without even needing total umbilicity.
- **Formalized repair & boundary witness**: `Papers.arxiv_2106_04946.thm_2_1_1_repaired` and `Papers.arxiv_2106_04946.finrank_vert_eq_one_of_ne_bot` (`LCSExamples.lean`) prove $\dim D^\perp_x = 1$ assuming only $D^\perp_x \neq \bot$ (witnessed non-trivially by `warped3SplitCR` inside curved `warped3LCS` in `lcs_witness_warped3SplitCR`), while `Papers.arxiv_2106_04946.warped3IdCR_boundary_vert_eq_bot` exhibits the totally geodesic invariant boundary case `warped3IdCR` ($D^\perp = \bot$, $\dim D^\perp = 0$) showing that $D^\perp \neq \bot$ is necessary.

### 2.2 `Corollary 2.1.1` (`main.tex:246–254`, `arXiv:2106.04946v1`)

- **Compiled claim**: A contact CR-submanifold of an `(LCS)_n`-manifold reduces to a cosymplectic manifold provided $Z$ becomes the structure vector field $\xi$.
- **Mathematical discrepancy**: Evaluating `(1.16)` at $Z = \xi$ only shows $g((\bar\nabla_\xi \varphi)W, \xi) = 0$ (in fact $(\bar\nabla_\xi \varphi)W = 0$ identically on every `(LCS)_n`-manifold); it does not make $\bar\nabla \varphi = 0$, $\bar\nabla \xi = 0$, $\nabla P = 0$, or $\nabla \xi_{\tan} = 0$, and an `(LCS)_n`-manifold of dimension $\ge 2$ is never LP-cosymplectic (`ContactGeometry.LorentzianAlmostParacontactMetricStructure.IsLPCosymplectic.not_isLCSManifold`).
- **Formalized refutation**: `Papers.arxiv_2106_04946.cor_2_1_1_false` (`LCSExamples.lean`) verifies $(\bar\nabla_\xi \varphi)W = 0$ everywhere on `warped3LCS` and its proper CR-submanifold `warped3SplitCR` ($\dim D = 2$, $\dim D^\perp = 1$), while proving $\neg \bar\nabla\varphi = 0$, $\neg \bar\nabla\xi = 0$, $\neg \nabla P_\varphi = 0$, and $\neg \nabla \xi_{\tan} = 0$.

### 2.3 Vacuity of `Theorem 2.1.7` (`main.tex:439–453`, `arXiv:2106.04946v1`)

- **Compiled claim**: On a $\xi$-horizontal contact CR-product of an `(LCS)_n`-manifold, four identities `(i)`–`(iv)` hold for unit vectors $X \in D$ ($\eta(X) = 0$) and $Z \in D^\perp$.
- **Mathematical note**: Because $\xi \in D$ in an `(LCS)_n`-CR-submanifold forces $D^\perp = \bot$ (`vert_eq_bot_of_ξ_tan_mem_horiz`), no unit vector $Z \in D^\perp$ can exist (`Papers.arxiv_2106_04946.no_unit_vert_of_xiHorizontal`, `LCS.lean`). All four equations `(i)`–`(iv)` hold vacuously and are formalized in `Papers.arxiv_2106_04946.thm_2_1_7`.

### 2.4 Proof-text typos in `Theorem 2.1.2` and `Theorem 2.1.4` (`main.tex:288–382`, `arXiv:2106.04946v1`)

- At `main.tex:288`, `Q\nabla_Y \phi PY` is a typographical slip for `Q\nabla_X \phi PY` (the conclusion of `Theorem 2.1.2` is unaffected and proved in `thm_2_1_2`).
- At `main.tex:301`, `(2.9)` should be `(2.7)` (`h(X, \phi PY)` minus `h(Y, \phi PX)`).
- At `main.tex:382`, `g(h(D, D^\perp), \phi D^\perp) = 0` is a slip for `g(h(D, D), \phi D^\perp) = 0` (the stated theorem `thm_2_1_4` holds as printed at `main.tex:363`).

### 2.5 Example of a CR-submanifold of an `(LCS)_n`-manifold (`main.tex:457–463`, `arXiv:2106.04946v1`)

- **Discrepancies audited in `Papers.arxiv_2106_04946.lcs_example_discrepancies` (`LCSExamples.lean`)**:
  1. **Metric/covector sign**: With $g = -dt^2 + \sum_{i=1}^6 dx_i^2$ and $\xi = \partial_t$, metric compatibility requires $\eta(X) = g(X, \xi) = -dt(X)$, whereas $\eta = dt$ gives $g(\partial_t, \xi) = -1 \neq 1 = \eta(\partial_t)$.
  2. **Structure class (`LP`-cosymplectic vs. `(LCS)_7`)**: With $\eta = -dt$ and the constant diagonal involution $\varphi(\partial_{x_j}) = -\partial_{x_{j+3}}$ ($j = 1, 2, 3$), $\varphi(\partial_{x_1}) = -\partial_{x_4} \neq \partial_{x_1} + \eta(\partial_{x_1})\xi$ and $\bar\nabla\xi = 0$, $\bar\nabla\varphi = 0$. The structure is LP-cosymplectic (`isLPCosymplectic_ex21`), not `(LCS)_7` for any nowhere-vanishing $\alpha$ (`not_isLCSManifold_ex21`).
  3. **Submanifold and distributions**: On the slice $x_1 = x_3 = 0$, $h_3 = \partial_{x_1} + x_4\partial_t$ is not tangent to $M$, $\varphi(h_5) = -\partial_{x_5}$ is tangent (not normal) to $M$, and $\varphi(h_1) = -\partial_{x_1}$ is normal to $M$ (not in $\mathrm{span}\{h_1, h_3\}$). On the literal coordinate tuple `(0, x_2, 0, x_4, x_5, x_6, t)`, even $\xi = \partial_t$ fails to be tangent unless coordinates are ordered $(t, x_1, \dots, x_6)$.
  4. **Valid curved `(LCS)_3` witnesses**: `warped3IdCR` and `warped3SplitCR` inside `warped3LCS` (`-dt^2 + e^{2t}(dx^2 + dy^2)`) provide non-degenerate curved `(LCS)_3` CR-submanifolds (`lcs_witness_warped3IdCR`, `lcs_witness_warped3SplitCR`).

---

### 3. CR-Submanifolds of LP-Cosymplectic Manifolds (§2.2)

### 3.1 `Theorem 2.2.1` (`main.tex:469–482`, `arXiv:2106.04946v1`)

- **Compiled claim**: Any totally umbilical contact CR-submanifold of an LP-cosymplectic manifold has $\dim D^\perp = 1$.
- **Mathematical discrepancy**: Because an LP-cosymplectic manifold satisfies $(\bar\nabla_X \varphi)Y = 0$ rather than `(1.16)`, the ambient tensor $\varphi$ has no concircular constraint forcing $\dim D^\perp \le 1$. Equation `(2.19)` yields $-g(H, \varphi W)\|Z\|^2 = g(Z, W) g(\varphi H, Z)$, which vanishes identically whenever $H = 0$ (totally geodesic submanifolds), imposing no dimension bound on $D^\perp$.
- **Formalized refutation**: `Papers.arxiv_2106_04946.thm_2_2_1_false` (`LPCosymplecticExamples.lean`) constructs the proper totally geodesic CR-submanifold `crEx1` (`(t, x_1, x_2) \mapsto (t, 0, x_1, 0, x_2)`) inside flat `5`-dimensional LP-cosymplectic space `lpCosymplectic5`, with $\dim D = 1$ ($\xi \in D$) and $\dim D^\perp = 2 \neq 1$.

### 3.2 `Proposition 2.2.3` (`main.tex:540–542`, `arXiv:2106.04946v1`)

- **Compiled claim**: Let $M$ be a $D$-umbilic CR-submanifold of an LP-cosymplectic manifold. If $M$ is $\xi$-horizontal (respectively $\xi$-vertical), then $M$ is $D$-totally geodesic (respectively $D^\perp$-totally geodesic).
- **Mathematical discrepancy**: In the $\xi$-vertical branch, $D$-umbilicity constrains $h|_D$ while $\xi \in D^\perp$ only satisfies $h(\xi, \xi) = 0$; this leaves $h|_{D^\perp}$ unconstrained whenever $\dim D^\perp \ge 2$. (By contrast, in §2.1 `Proposition 2.1.3` held only as an artifact of $h(\cdot, D^\perp) = 0$ in `(LCS)_n`.)
- **Formalized refutation & repair**: `Papers.arxiv_2106_04946.prop_2_2_3_part2_literal_false` (`LPCosymplecticExamples.lean`) constructs `crEx2` (`(t, r, \theta) \mapsto (t, r, \sin\theta, \theta, \cos\theta)`) in `lpCosymplectic5`, which is proper, $\xi$-vertical, and $D$-totally geodesic (hence $D$-umbilic), yet satisfies $h(\partial_\theta, \partial_\theta) \neq 0$ (`crEx2_sff_e2_e2_ne_zero`). Replacing $D$-umbilic by $D^\perp$-umbilic in Part 2 gives the true statement proved in `Papers.arxiv_2106_04946.prop_2_2_3_part2_repaired` (alongside `prop_2_2_3_part1` in `LPCosymplectic.lean`).

### 3.3 `Theorem 2.2.3` (`main.tex:548–550`, `arXiv:2106.04946v1`)

- **Compiled claim**: In a mixed totally geodesic CR-submanifold of an LP-cosymplectic manifold, $A_{\varphi N} X = \varphi A_N X$ and $\nabla^\perp_X \varphi N = \varphi \nabla^\perp_X N$ for all $X \in D$ and normal $N$.
- **Mathematical discrepancy**: The tensor $\varphi N = B N + C N$ has both a tangential part $B N \in D^\perp$ and a normal part $C N \in T^\perp M$, so $\bar\nabla_X(\varphi N) = \nabla_X(B N) + h(X, B N) - A_{C N} X + \nabla^\perp_X(C N)$ rather than $-A_{\varphi N} X + \nabla^\perp_X(\varphi N)$ (which only applies if $\varphi N$ is normal, i.e. $B N = 0$). Even in a mixed totally geodesic CR-submanifold ($h(D, D^\perp) = 0$), taking the tangential part of $\bar\nabla_X(\varphi N) = \varphi(\bar\nabla_X N)$ gives the corrected commutator
  $$A_{C N} X - P_\varphi(A_N X) = P(\nabla_X(B N)),$$
  where $B N = P_{\tan}(\varphi N) \in D^\perp$ can have nonvanishing horizontal projection $P(\nabla_X(B N))$.
- **Formalized refutation & repair**: `Papers.arxiv_2106_04946.thm_2_2_3_false` (projected $A_{C N} X = P_\varphi A_N X$) and `Papers.arxiv_2106_04946.thm_2_2_3_literal_false` (literal $d\iota(A_{\varphi N} X) = \varphi(d\iota(A_N X))$) refute both readings on `crEx3` (`(t, u, \theta, \psi) \mapsto (t, e^u\cos\theta, e^u\cos\psi, e^u\sin\theta, e^u\sin\psi)`) in `lpCosymplectic5` with global smooth normal field `crEx3N0 = \varphi(d\iota \partial_u)`, while `Papers.arxiv_2106_04946.shapeOp_normPhiN_sub_tanPhi_shapeOp` and `normalCov_normPhiN` (`LPCosymplectic.lean`) prove the exact corrected identities.

### 3.4 Equation `(2.24)` typo (`main.tex:518`, `arXiv:2106.04946v1`)

- At `main.tex:518`, the normal projection term `Ch(X, Y)` appears from interchanging `X, Y`, matching the symmetric `sff`; the proof in `LPCosymplectic.lean` establishes `thm_2_2_2_part1` directly. Notice `Theorem 2.2.2 (Part 1)` (`h(X, \varphi Y) = h(Y, \varphi X)`) relies only on `sff` symmetry (`h(Y, \varphi X) = h(\varphi X, Y)`); and in `Proposition 2.2.4` (`main.tex:555`), `"Same as Proposition 2.2.4"` refers to `Proposition 2.1.4`.

---

### 4. CR-Submanifolds of S-Manifolds (§2.3)

### 4.1 `Theorem 2.3.1` (`main.tex:606–617`, `arXiv:2106.04946v1`)

- **Compiled claim**: Any totally umbilical contact CR-submanifold of an `S`-manifold satisfies $\dim D^\perp = 1$.
- **Mathematical discrepancy**: For $s = 1$, under nontriviality $D^\perp \neq \{0\}$, any $Z \in D^\perp$ satisfies $h(Z, \xi) = 0 \implies -\varphi Z = \bar\nabla_Z \xi = \nabla_Z \xi + h(Z, \xi) \in TM \cap T^\perp M = \{0\}$ whenever $Z \perp \xi$, forcing $D^\perp = \mathbb{R}\xi$ (`\dim D^\perp = 1`); only the invariant boundary case $D^\perp = \{0\}$ (`stdSphere3IdCR`) gives `dim D^\perp = 0`. However, for $s \ge 2$, the proof in `(2.31)` implicitly takes $s = 1$ ($\dim\,\mathrm{span}\{\xi_1, \dots, \xi_s\} = s$), whereas a proper totally geodesic CR-submanifold can take all $s$ structure vector fields inside $D^\perp$, giving $\dim D^\perp \ge s \ge 2 \neq 1$.
- **Formalized refutation & $s = 1$ proof**: For $s = 1$ with $D^\perp \neq \bot$, the positive statement is proved in `Papers.arxiv_2106_04946.FramedCRSubmanifold.thm_2_3_1_of_s_eq_one` (`SManifold.lean`, with `stdSphere3IdCR_witness` recording the $D^\perp = \bot$ boundary). For $s \ge 2$, `Papers.arxiv_2106_04946.thm_2_3_1_false` (`SManifoldCounterexample.lean`) refutes the theorem under all properness hypotheses ($D \neq \bot$, $D^\perp \neq \bot$, $\varphi \neq 0$, totally geodesic) on the `2 + 2` splitting `sManifold4TwoTwoCR` ($\dim D = 2$, $\dim D^\perp = 2$) inside `SManifold4` (`sManifold4TwoTwoCR_witness`).

### 4.2 `Corollary 2.3.1` (`main.tex:620–628`, `arXiv:2106.04946v1`)

- **Compiled claim**: A contact CR-submanifold of an `S`-manifold reduces to a cosymplectic manifold provided $Z = \xi_\beta$.
- **Mathematical discrepancy**: Although $(\bar\nabla_{\xi_\beta} \varphi)W = 0$ and $\langle(\bar\nabla_{\xi_\beta} \varphi)W, \xi_\beta\rangle = 0$ hold identically on every `S`-manifold (`covDerivPhi_ξ_eq_zero_of_isSManifold`), neither $\bar\nabla\varphi$, $\bar\nabla\xi_\beta$, $\nabla P_\varphi$, nor $\nabla\xi_{\tan}$ vanishes when $\varphi \neq 0$ (indeed $\bar\nabla_X \xi_\beta = -\varphi X \neq 0$).
- **Formalized refutation**: `Papers.arxiv_2106_04946.cor_2_3_1_false` (`SManifold.lean`) exhibits `stdSphere3FramedPhi` and its proper totally geodesic CR-submanifold `stdSphere3SplitCR` ($\dim D = 2$, $\dim D^\perp = 1$) on $S^3$, proving $\langle(\bar\nabla_{\xi_0}\varphi)W, \xi_0\rangle = 0$ everywhere together with $\bar\nabla\varphi \neq 0$, $\bar\nabla\xi_0 \neq 0$, $\nabla P_\varphi \neq 0$, $\nabla\xi_{\tan} \neq 0$, and $\neg \mathrm{IsCosymplectic}$.

### 4.3 `Theorem 2.3.2` for $s \ge 2$ (`main.tex:631–645`, `arXiv:2106.04946v1`)

- **Compiled claim**: In a CR-submanifold of an `S`-manifold, the leaves of $D^\perp$ are totally geodesic in $M$ iff
  $$g(h(W, Y), Q Z) + g(\varphi W, \varphi Z)\sum_{\alpha=1}^s \eta_\alpha(Y) = 0 \qquad \forall Y \in D,\ W, Z \in D^\perp.$$
- **Mathematical discrepancy**: In the printed derivation, substituting $X = W, Y = Z \in D^\perp$ into `(2.32)` omits the terms $\eta_\alpha(Z)\varphi P W$ by assuming $\eta_\alpha(Z) = 0$, which fails when $\xi_\alpha$ is neither in $D$ nor in $D^\perp$ (possible whenever $s \ge 2$, since only $\xi_\alpha \in TM = D \oplus D^\perp$ is assumed). Notice that $s \le 1$ ($s = 1$) never exhibits this failure because $\xi_0$ cannot have nonzero projections on both $D$ and $D^\perp$ (`isAllXiSplit_of_le_one` in `FramedDefs.lean`).
- **Formalized refutation & repair**: `Papers.arxiv_2106_04946.thm_2_3_2_literal_false` (`SManifoldCounterexample.lean`) constructs the proper totally geodesic CR-submanifold `sManifold4CounterexampleCR` ($\dim D = 3$, $\dim D^\perp = 1$) inside the $4$-dimensional $s = 2$ `S`-manifold `SManifold4` where the right-hand side vanishes identically yet $D^\perp$ is not totally geodesic (`sManifold4_nonvacuity`). The sharp repaired theorem under `IsAllXiSplit` (`∀ x α, ξ_tan x α ∈ D_x ∨ ξ_tan x α ∈ D^\perp_x`) is proved in `Papers.arxiv_2106_04946.FramedCRSubmanifold.thm_2_3_2_repaired`, along with the `IsAllXiVert` specialization `FramedCRSubmanifold.thm_2_3_2_of_isAllXiVert` and unconditional $s \le 1$ / $s = 1$ theorem `FramedCRSubmanifold.thm_2_3_2_of_le_one` / `FramedCRSubmanifold.thm_2_3_2_of_s_eq_one` (`SManifold.lean`).

---

### 5. CR-Submanifolds of GKM-Manifolds (§2.4)

### 5.1 `Theorem 2.4.1` (`main.tex:651–660`, `arXiv:2106.04946v1`)

- **Compiled claim**: A contact CR-submanifold of a GKM-manifold reduces to a cosymplectic manifold provided $Z = \xi_j$.
- **Mathematical discrepancy**: On a repaired Kenmotsu `S`-manifold (`ContactGeometry.FramedMetricPhiStructure.IsKenmotsuSManifold`), $(\bar\nabla_{\xi_j} \varphi)W = 0$ holds identically (`covDerivPhi_ξ_eq_zero_of_isKenmotsuSManifold`), yet $\bar\nabla_X \xi_j = -\varphi^2 X \neq 0$ and $\bar\nabla\varphi \neq 0$ whenever $\varphi \neq 0$.
- **Formalized refutation**: `Papers.arxiv_2106_04946.thm_2_4_1_false` (`GKMExamples.lean`) proves this on `(GKM7 0 1 _, gkm7FramedPhi 0 1 _)` ($s = 3$) and its proper totally geodesic hypersurface `gkm6VertCR` ($\langle(\bar\nabla_{\xi_j}\varphi)W, \xi_j\rangle = 0$ everywhere, while $\bar\nabla\varphi \neq 0$, $\bar\nabla\xi \neq 0$, $\nabla P_\varphi \neq 0$, and $\nabla\xi_{\tan} \neq 0$).

### 5.2 `Theorem 2.4.2` (`main.tex:663–677`, `arXiv:2106.04946v1`)

- **Compiled claim**: In a CR-submanifold of a GKM-manifold, the leaves of $D^\perp$ are totally geodesic in $M$ iff
  $$g(h(W, Y), Q Z) + g(\varphi W, Z)\sum_{i=1}^s \eta_i(Y) = 0 \qquad \forall Y \in D,\ W, Z \in D^\perp.$$
- **Mathematical discrepancy**: Even under `IsAllXiSplit` (and repaired `(1.26)`), the identity $g(\nabla_W Z, P Y) = -g(h(W, Y), Q Z)$ holds only for $P Y \in P(D)$; decomposing $Y = Y_0 + \sum_{\xi_\alpha \in D} \eta_\alpha(Y)\xi_\alpha$ leaves the $\xi_\alpha \in D$ components governed by $\bar\nabla_W \xi_\alpha = -\varphi^2 W$, yielding $g(\nabla_W Z, \xi_\alpha) = -g(\varphi W, \varphi Z)$. In particular, the second term $g(\varphi W, Z)\sum_i \eta_i(Y)$ vanishes identically by skew-symmetry of $\varphi$ and normal orthogonality $g(\varphi W, Z) = 0$ ($\varphi D^\perp \subseteq T^\perp M$), missing the genuine obstruction $g(\varphi W, \varphi Z) = 0$ at points where some $\xi_\alpha \in D$. In fact, any `IsAllXiHorizontal` CR-submanifold with totally geodesic $D^\perp$-leaves must satisfy $D^\perp = \bot$ (`FramedCRSubmanifold.xiHorizontal_vert_eq_bot_of_isDistribLeafTotallyGeodesic_isKenmotsuSManifold`).
- **Formalized refutation & repair**: `Papers.arxiv_2106_04946.thm_2_4_2_literal_false` (`GKMExamples.lean`) exhibits the proper totally geodesic `IsAllXiHorizontal` hypersurface `gkm6HorizCR` ($\dim D = 5$, $\dim D^\perp = 1$) in `GKM7 0 1 _`, where the paper's condition holds trivially yet $D^\perp$-leaves are not totally geodesic. The sharp characterization `FramedCRSubmanifold.thm_2_4_2_repaired` (`g(h(W, Y), Q Z) = 0` plus `g(φ W, φ Z) = 0` whenever $\exists \alpha, \xi_\alpha \in D$) and its `IsAllXiVert` (`FramedCRSubmanifold.thm_2_4_2_of_isAllXiVert`) and $s \le 1$ (`FramedCRSubmanifold.thm_2_4_2_of_le_one`, `FramedCRSubmanifold.thm_2_4_2_of_s_eq_one`) specializations are proved in `GKM.lean`.

### 5.3 Example of a GKM-manifold (`main.tex:681–696`, `arXiv:2106.04946v1`)

- **Discrepancies audited in `Papers.arxiv_2106_04946.gkm_example_discrepancies` (`GKMExamples.lean`)**:
  1. **Vector field $e_2$ typo (`main.tex:685`)**: Printed as $e_2 = -f_2 \frac{\partial}{\partial x_2} + f_1 \frac{\partial}{\partial y_1}$, which fails orthogonality to $e_3$ ($g(e_2, e_3) \neq 0$ at $c_1 = c_2 = 1, p = 0$); the intended frame vector is $e_2 = -f_2 \frac{\partial}{\partial x_1} + f_1 \frac{\partial}{\partial y_1}$, verified orthonormal in `orthonormal_gkm7Frame`.
  2. **Metric summation index typo (`main.tex:693`)**: Printed as $\frac{1}{f_1^2 + f_2^2}\sum_{i=1}^s (dx_i^2 + dy_i^2 + dz_1^2) + dz_2^2 + dz_3^2$ with $s = 3$ (which omits $(x_3, y_3)$ on $\mathbb{R}^7$ and multiplies $dz_1^2$ by $3/(f_1^2 + f_2^2) \neq 1$). The intended metric is $\frac{1}{f_1^2 + f_2^2}\bigl(\sum_{i=1}^2 (dx_i^2 + dy_i^2) + dz_1^2\bigr) + dz_2^2 + dz_3^2$ (`gkm7Metric`), under which `(GKM7 c₁ c₂ hc, gkm7FramedPhi c₁ c₂ hc)` is verified to be a non-degenerate Kenmotsu `S`-manifold (`isKenmotsuSManifold_gkm7FramedPhi`).
