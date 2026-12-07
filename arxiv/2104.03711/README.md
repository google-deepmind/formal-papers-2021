# Degree Distributions in AB Random Geometric Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Factual formalization note for Clara Stegehuis and Lotte Weedage, *Degree distributions in AB random
geometric graphs*, `arXiv:2104.03711v1` (`main.tex`).

### 1. Poisson Rate Factor $\lambda_A k d$ in Theorem 1 (`main.tex:241–247`)

- **Source location**: `main.tex`, lines 241–247
  (`arXiv:2104.03711v1`, Section 2.1.1, Theorem 1):
  > *The degree $D_B$ of a randomly chosen $B$-point in the 1-dimensional regular grid is Poisson
  > distributed with parameter $d$, where $d$ is the distance between two consecutive points.*
- **Note**: Under the standing setup of Section 2 (`main.tex:126, 208–217`), type-$A$ points
  follow a homogeneous Poisson point process with intensity $\lambda_A$, each $A$-point connects to
  its $k$ nearest $B$-points, and the degree $D_B$ of a $B$-point counts the $A$-points falling in
  its cumulative $\le k$-th order Voronoi region $X_{\le k}(i) = \sum_{j=1}^k X_j(i)$. On the
  one-dimensional regular grid $B_i = b_0 + i d$ ($d > 0$), each individual $j$-th order Voronoi
  cell ($j \ge 1$) has Lebesgue length $X_j(i) = d$, so the cumulative $\le k$-th order Voronoi
  cell has length $X_{\le k}(i) = k d$. Substituting $x = k d$ into Equation (1)
  (`main.tex:210`) yields a Poisson distribution with parameter
  $\lambda_A k d$ (consistent with the two-dimensional formula $\lambda_A k A_{\mathrm{tot}} / N$ in
  Theorem 2, `main.tex:297`), which coincides with $d$ when
  $\lambda_A k = 1$ (for instance $\lambda_A = 1$ and $k = 1$) but differs whenever
  $\lambda_A k \ne 1$.
- **Lean counterexample on genuine carriers**:
  In `Papers/arxiv_2104_03711/RegularGrid.lean` (`namespace Papers.arxiv_2104_03711`), using the
  canonical homogeneous Poisson random measure `(volume : Measure ℝ).poissonLaw` of unit intensity
  $\lambda_A = 1$ on $\mathbb{R}$, the unit-spacing regular grid `regularGrid1D 0 1` ($d = 1$), and
  $k = 2$ connections:
  - `hasLaw_abDegree_regularGrid1D_unit_two` and
    `not_hasLaw_abDegree_regularGrid1D_poissonMeasure_spacing` prove at site $0$ that the degree has
    law `poissonMeasure 2` and does not have law `poissonMeasure 1`.
  - `hasLaw_abDegree_regularGrid1D_randomSite_unit_two` and
    `not_hasLaw_abDegree_regularGrid1D_randomSite_poissonMeasure_spacing` prove the same for a
    uniformly randomly chosen grid site (`uniformOn ({0, 1} : Set ℤ)`).
- **Amended Lean statements**:
  - `hasLaw_abDegree_regularGrid1D`, `prob_abDegree_regularGrid1D_eq`, and
    `hasLaw_abDegree_regularGrid1D_randomSite` establish $D_B \sim \mathrm{Poisson}(\lambda_A k d)$
    for all $d > 0$, $\lambda_A \ge 0$, and $k \in \mathbb{N}$.
  - `hasLaw_abDegree_regularGrid1D_of_mul_eq_one` recovers the specialization
    $D_B \sim \mathrm{Poisson}(d)$ whenever $\lambda_A k = 1$.

## Source & Attribution

- **Title**: *Degree distributions in AB random geometric graphs*
- **Author(s)**: Clara Stegehuis, Lotte Weedage
- **Copyright**: Copyright © 2021 Clara Stegehuis, Lotte Weedage (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.03711 (`arXiv:2104.03711v1`); DOI: https://doi.org/10.1016/j.physa.2021.126460
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean declarations in `Papers/arxiv_2104_03711/` live in `namespace Papers.arxiv_2104_03711` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero open-conjecture or conditional hypotheses.

- **Formalized analytical content**: Every mathematical definition, lemma, theorem, closed-form
  probability mass, cumulative distribution, moment, coefficient of variation, concentration
  monotonicity/comparison relation, exact Euclidean Palm mean Voronoi area identity, and shadowing
  distance construction in Sections 2 and 3.3 of `arXiv:2104.03711v1`.
- **Empirical simulations outside formal scope**: Numerical Monte Carlo $R$-tree parameter
  estimation (`Table 1`, `Figure 5`) in Section 2.2.2 and empirical simulation / OpenCelliD Enschede
  plots (`Figures 6–10`) in Section 3 are numerical illustrations rather than mathematical theorems;
  every analytical formula compared against those simulations (including the Table 1 concentration
  inequalities $a_k > 2k$) is formalized.
- **Source statement discrepancy**: Theorem 1 (`main.tex:241–247`)
  writes the one-dimensional regular grid Poisson parameter as $d$ rather than $\lambda_A k d$; see
  `## Formalization Notes` for the counterexample at $\lambda_A = 1, d = 1, k = 2$ and the repaired
  theorem.

## Module Structure

| Module | Paper sections | Mathematical contents |
|:--- |:--- |:--- |
| [`VoronoiOrder.lean`](Papers/arxiv_2104_03711/VoronoiOrder.lean) | Section 2 (`main.tex:125–232`, `336–340`, `422–427`, `516–521`) | $k$-th and $\le k$-th order metric Voronoi cells and areas (`voronoiCellOrder`, `voronoiCellLe`, `voronoiAreaOrder`, `voronoiAreaLe`), Borel measurability, isometric equivariance, finite and 1D bi-infinite Voronoi cell formulas, $AB$-graph Poisson and mixed-Poisson degree laws (`abPointCount`, `abDegree`), and coefficients of variation (`coeffOfVariation`). |
| [`RegularGrid.lean`](Papers/arxiv_2104_03711/RegularGrid.lean) | Sections 2 & 2.1 (`main.tex:208–342`) | Exact $k$-nearest site counts off bisectors, end-to-end mixed-Poisson density integral (Eq. (2)), 1D regular grid equal higher-order areas and amended Theorem 1 + counterexample, finite transitive site-set equal-area lemma (Lemma 1, Eqs. (3)–(6)), Theorem 2 (Eq. (7)), and Eqs. (8)–(10), instantiated unconditionally on both the planar hexagonal quotient torus (`PlanarHexTorus`, `planarHexSubdivCosets m`) and the infinite planar hexagonal lattice (`scaledPlanarHexLattice d`). |
| [`PoissonOneDim.lean`](Papers/arxiv_2104_03711/PoissonOneDim.lean) | Section 2.2.1 (`main.tex:344–429`) | Lemma 2 (Eq. (12)), $\mathrm{Erlang}(2, 2\lambda_B)$ cell law, mutual independence of $X_1(i), \dots, X_k(i)$, $\mathrm{Erlang}(2k, 2\lambda_B)$ cumulative area law, Theorem 3 compound Poisson–Erlang degree law (Eqs. (11), (13)) for bi-infinite i.i.d. exponential spacings, and moments and coefficient of variation (Eqs. (14)–(17)). |
| [`PoissonOneDimPalm.lean`](Papers/arxiv_2104_03711/PoissonOneDimPalm.lean) | Section 2.2.1 (`main.tex:385–419`) | Canonical bi-infinite renewal sequence (`biInfiniteRenewalSeq`), joint intended-domain inhabitation (`exists_one_dim_poisson_abDegree_model`), and direct spatial Palm Voronoi area and compound Poisson–Erlang degree theorems (`hasLaw_voronoiAreaLe_palm_one_dim`, `hasLaw_abDegree_palm_one_dim`, `prob_abDegree_palm_one_dim_eq`) on `PointConfig ℝ`. |
| [`PoissonTwoDim.lean`](Papers/arxiv_2104_03711/PoissonTwoDim.lean) | Sections 2.2.2 & 3.3 (`main.tex:430–523`, `555`, `591–595`, `654`) | Exact Slivnyak–Mecke Palm expectations $\mathbb{E}[X_k] = 1/\lambda_B$ and $\mathbb{E}[X_{\le k}] = k/\lambda_B$ on $\mathbb{R}^d$ and $\mathbb{R}^2$, Weaire / Járai-Szabó and one-parameter Gamma area fits and incomplete-gamma CDFs (Eqs. (18)–(22)), compound Poisson–Gamma degree law (Eq. (23)), moments and coefficient of variation (Eqs. (24)–(27)), concentration comparisons across all three models, and higher-order Voronoi cells under mean-$1$ log-normal shadowing (Eq. (28)). |

## Detailed Source-to-Lean Correspondence

All Lean identifiers below live in `namespace Papers.arxiv_2104_03711`.

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Eq. (1) (`209–211`) | `abPointCount`, `hasLaw_abPointCount`, `prob_abPointCount_eq`, `abDegree`, `hasLaw_abDegree`, `prob_abDegree_eq` |
| Eq. (2) (`215–217`) | `hasLaw_abPointCount_prod`, `mixedPoissonMeasure_withDensity_real_singleton`, `prob_abPointCount_prod_of_hasLaw_withDensity`, `ncard_voronoiCellLe_of_finite`, `ncard_voronoiCellLe_range` |
| Definition 1 (`225–227`) | `voronoiCellOrder`, `voronoiAreaOrder`, `voronoiCellOrder_one_eq_openVoronoiCell`, `voronoiAreaOrder_volume_range` |
| Definition 2 (`229–231`) | `voronoiCellLe`, `voronoiAreaLe`, `voronoiCellLe_eq_biUnion_voronoiCellOrder`, `voronoiAreaLe_eq_sum_voronoiAreaOrder`, `voronoiAreaLe_volume_range` |
| Theorem 1 (`241–247`) | `regularGrid1D`, `voronoiAreaOrder_volume_regularGrid1D_eq_succ`, `voronoiAreaLe_volume_regularGrid1D`, `hasLaw_abDegree_regularGrid1D`, `hasLaw_abDegree_regularGrid1D_randomSite`, `hasLaw_abDegree_regularGrid1D_of_mul_eq_one`, `not_hasLaw_abDegree_regularGrid1D_poissonMeasure_spacing` |
| Theorem 2 & Eq. (7) (`296–298`, `327–333`) | `hasLaw_abDegree_uniformOn_of_transitive`, `prob_abDegree_uniformOn_of_transitive`, `hasLaw_abDegree_planarHexSubdivCosets`, `prob_abDegree_planarHexSubdivCosets_eq`, `hasLaw_abDegree_scaledPlanarHexLattice` |
| Lemma 1 & Eqs. (3)–(6) (`302–324`) | `sum_voronoiAreaOrder_eq_univ`, `voronoiAreaOrder_eq_div_ncard`, `voronoiAreaOrder_eq_succ_of_transitive`, `voronoiAreaOrder_planarHexSubdivCosets_eq_succ`, `voronoiAreaOrder_volume_scaledPlanarHexLattice_eq_succ` |
| Eqs. (8)–(10) (`336–341`) | `coeffOfVariation_id_map_cast_poissonMeasure`, `integral_sq_abDegree_uniformOn_of_transitive`, `variance_abDegree_uniformOn_of_transitive`, `coeffOfVariation_abDegree_uniformOn_of_transitive`, `coeffOfVariation_abDegree_planarHexSubdivCosets` |
| Theorem 3 & Eqs. (11), (13) (`385–391`, `412–419`) | `hasLaw_abDegree_one_dim_poisson`, `prob_abDegree_one_dim_poisson_eq`, `hasLaw_abDegree_one_dim_poisson_randomIndex`, `hasLaw_abDegree_palm_one_dim`, `prob_abDegree_palm_one_dim_eq` |
| Lemma 2 & Eq. (12) (`394–409`, `413`) | `identDistrib_voronoiAreaOrder_half_add_exp`, `identDistrib_voronoiAreaOrder_one_two`, `hasLaw_voronoiAreaOrder_one_dim_poisson`, `identDistrib_voronoiAreaOrder_orders`, `iIndepFun_voronoiAreaOrder_Icc`, `hasLaw_voronoiAreaLe_one_dim_poisson`, `hasLaw_voronoiAreaLe_palm_one_dim` |
| Eqs. (14)–(17) (`421–428`) | `integral_abDegree_one_dim_poisson`, `integral_sq_abDegree_one_dim_poisson`, `variance_abDegree_one_dim_poisson`, `coeffOfVariation_abDegree_one_dim_poisson`, `coeffOfVariation_abDegree_one_dim_poisson_strictAnti` |
| Palm Mean Area & Eqs. (18)–(22) (`445–470`) | `integral_voronoiAreaOrder_palm_poissonConfigMeasure`, `integral_voronoiAreaLe_palm_poissonConfigMeasure`, `gammaPDFReal_three_point_five`, `cdf_gammaMeasure_eq_lowerIncompleteGamma_div`, `integral_id_gammaMeasure_eq_natCast_iff`, `fittedVoronoiAreaMeasure`, `gammaPDFReal_fittedVoronoiArea`, `cdf_fittedVoronoiAreaMeasure` |
| Eq. (23) (`510–515`, `555`) | `compoundPoissonGammaMeasure`, `compoundPoissonGammaMeasure_real_singleton`, `integral_poisson_fittedVoronoiArea_eq`, `mixedPoissonMeasure_fittedVoronoiArea_eq_compoundPoissonGamma`, `hasLaw_abPointCount_prod_of_fittedVoronoiArea`, `compoundPoissonGammaMeasure_two_mul_eq` |
| Eqs. (24)–(27) & Comparisons (`516–522`, `654`) | `integral_id_compoundPoissonGammaMeasure`, `integral_sq_compoundPoissonGammaMeasure`, `variance_id_compoundPoissonGammaMeasure`, `coeffOfVariation_compoundPoissonGammaMeasure`, `coeffOfVariation_compoundPoissonGammaMeasure_lt_of_lt`, `coeffOfVariation_poissonMeasure_lt_compoundPoissonGammaMeasure`, `coeffOfVariation_compoundPoissonGammaMeasure_lt_poissonErlang` |
| Eq. (28) Log-Normal Shadowing (`591–595`) | `shadowedDist`, `meanOneLogNormalMeasure`, `integral_id_meanOneLogNormalMeasure`, `shadowedVoronoiCellOrder`, `shadowedVoronoiCellLe`, `hasLaw_abPointCount_shadowedVoronoiCellLe` |
