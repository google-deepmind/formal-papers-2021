# Formalization of `arXiv:2105.03597v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peibiao Zhao, Uday Chand De, Bülent Ünal, and Krishnendu De,
*Sufficient conditions for a pseudosymmetric spacetime to be a perfect fluid spacetime*
(`arXiv:2105.03597v1`, `manuscript.tex`).

All definitions, theorems, counterexamples, and disproofs in `Papers.arxiv_2105_03597` are proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero conjecture axioms.

**Scope summary**: Several main statements in this paper admit counterexamples under the stated hypotheses. Every
core definition, contracted Chaki `(PS)_n` identity, torse-forming identity, and Section 4 viscous
and dust fluid theorem (`Theorem 4.1`, the `n = 4` `Remark` once anisotropic pressure vanishes,
and `Theorem 4.2` proved uniformly across all dimensions including `n = 4`) is formally proved.
Conversely, `Theorem 1.1`, `Theorem 1.2`, and the explicit metric construction in Section 5 do not hold
as stated and are formally refuted under standard Lean axioms under all standing spacetime
hypotheses (together with public joint non-vacuity witnesses). The strictly dependent `Corollary 2.1`
(`manuscript.tex:302-322`) is omitted accordingly; see `## Formalization Notes`.

## Formalization Notes

This note records mathematical discrepancies between the compiled source `manuscript.tex` (`arXiv:2105.03597v1`) and our Lean 4 formalization under standard Lean axioms (`Papers.arxiv_2105_03597`).

### 1. Theorem 1.1 (`manuscript.tex:175-178`)

- **Compiled claim (`arXiv:2105.03597v1`, `manuscript.tex:175-178`, proof `192-290`)**: *Every pseudosymmetric `GRW` spacetime is a perfect fluid spacetime.*
- **Note**: The claim does not hold even for connected, Hausdorff, 4-dimensional, time-oriented, non-locally-symmetric Lorentzian Chaki `(PS)_4` GRW spacetimes (including those admitting a timelike concircular vector field and a unit timelike torse-forming Ricci eigenvector). Take
  $$g_0 = -dx_0^2 + dx_1^2 + (x_1^2 + 1)^2\,dx_2^2 + dx_3^2$$
  on $\mathbb{R}^4$, which is isometric to the warped product $-\mathbb{R} \times_1 ((\mathbb{R} \times_{x_1^2 + 1} \mathbb{R}) \times \mathbb{R})$ with Riemannian fiber metric $dx_1^2 + (x_1^2 + 1)^2 dx_2^2 + dx_3^2$. Its nonzero Ricci frame components are $\mathrm{Ric}(e_1, e_1) = \mathrm{Ric}(e_2, e_2) = -2/(x_1^2 + 1)$ while $\mathrm{Ric}(e_0, e_0) = \mathrm{Ric}(e_3, e_3) = 0$. On the pseudosymmetric side, $g_0$ satisfies Chaki `(PS)_4` with the smooth nonzero exact `1`-form $\eta = -\frac{x_1}{2(x_1^2 + 1)}\,dx_1$ (vanishing only along $x_1 = 0$) and $\nabla \mathrm{Rm} \ne 0$ outside $x_1 = 0$. On the perfect-fluid side, at any point $x$ the Ricci tensor has two distinct eigenvalues (`0` on the indefinite plane `span{e_0, e_3}` and `-2/(x_1^2 + 1)` on the spacelike plane `span{e_1, e_2}`), which cannot match $\alpha g_0 + \beta A^\flat \otimes A^\flat$ for any smooth unit timelike field $A$ (evaluating on $(e_0, e_0)$, $(e_0, e_3)$, $(e_3, e_3)$ forces $\alpha = \beta = 0$, contradicting $\mathrm{Ric}(e_1, e_1) = -2/(x_1^2 + 1) \ne 0$, e.g. $-2$ at $x = 0$). In the paper's proof (`manuscript.tex:192-290`), the primary gap is that the argument conflates the unit timelike GRW torse-forming vector of Theorem B with the Chaki covector of `eq. (1)` (in our counterexample, the two are unrelated). In addition, when contracting `eq. (11)` with $v^l$ (`manuscript.tex:277-285`), a factor of $f$ is omitted on $-f R_{mijk}$ at `manuscript.tex:279` (written as $-R_{mijk}$) while an extra factor of $f$ is introduced in the first RHS term at `manuscript.tex:280`, producing the spurious formula `(2.1a)`.
- **Formal verification**:
  - Concrete counterexamples: `Papers.arxiv_2105_03597.warpedCounterMetric` and `Papers.arxiv_2105_03597.warpedCounterGRWMetric` (`Papers.arxiv_2105_03597.theorem1_counterexample_warped`, `Papers.arxiv_2105_03597.theorem1_counterexample_grwWarpedMetric`).
  - Universal standard-Lean-axioms disproofs: `Papers.arxiv_2105_03597.not_every_pseudosymmetric_grw_is_perfect_fluid`, `Papers.arxiv_2105_03597.not_every_pseudosymmetric_concircular_is_perfect_fluid`, `Papers.arxiv_2105_03597.not_every_pseudosymmetric_torseForming_is_perfect_fluid` (`Papers/arxiv_2105_03597/Refutations.lean`).
  - Joint standing-hypothesis non-vacuity: `Papers.arxiv_2105_03597.standing_hypotheses_nonvacuous_witnesses`.

### 2. Corollary 2.1 (`manuscript.tex:302-322`)

- **Compiled claim (`arXiv:2105.03597v1`, `manuscript.tex:302-322`)**: Derives equation of state `(2.1b)` and a radiation-era conclusion `3p = σ` (`n = 4`, `2φ = 1 - 15f`) from eqs. `(2)`, `(3a)`, and `(2.1a)`.
- **Note**: Directly depends on eq. `(2.1a)` (`manuscript.tex:287-290`) from `Theorem 1.1`, which admits a counterexample, so `eq. (2.1b)` and the `(f, φ)` specialization have no valid geometric foundation. In addition, the algebraic steps at `manuscript.tex:308` (`\kappa \sigma = (n-1)\alpha`, `(n-1)p\kappa = ...`) and `manuscript.tex:317` do not follow from contracting `(\alpha - R/2 - \kappa p) g_{ij} + (\beta - \kappa(p+\sigma)) v_i v_j = 0`. Omitted from formalization.

### 3. Theorem 1.2 (`manuscript.tex:183-186`)

- **Compiled claim (`arXiv:2105.03597v1`, `manuscript.tex:183-186`, proof `332-344`)**: *Every conformally flat `(PS)_n` spacetime is a `GRW` spacetime.*
- **Note**: The proof at `manuscript.tex:335-344` invokes a result of Tarafdar (1995) proved in positive-definite Riemannian signature and assumes $v_p v^p < 0$ so that $\lambda_i = v_i / \sqrt{-v_j v^j}$ is unit timelike. In Lorentzian signature, the Chaki covector $v$ can be null everywhere ($v_p v^p = 0$). Explicitly, the globally smooth conformally flat pp-wave metric
  $$g_{\mathrm{pp}} = \frac{1}{2} e^{4x_0}(x_2^2 + x_3^2)\,dx_0^2 + 2\,dx_0\,dx_1 + dx_2^2 + dx_3^2$$
  on $\mathbb{R}^4$ is connected, Hausdorff, 4-dimensional, time-oriented Lorentzian `(3, 1)`, Weyl conformally flat (`W = 0`), non-locally-symmetric (`\nabla \mathrm{Rm} \ne 0` everywhere), and Chaki `(PS)_4` with the exact everywhere-nonzero null `1`-form $\eta = dx_0$. Its Ricci tensor is $\mathrm{Ric} = -e^{4x_0}\,dx_0 \otimes dx_0$, which has no timelike Ricci eigenvector at any point, and the curvature tensor admits no local timelike concircular vector field on any nonempty open subset $V \subseteq \mathbb{R}^4$. Consequently, neither $(\mathbb{R}^4, g_{\mathrm{pp}})$ nor any nonempty open subset $(V, g_{\mathrm{pp}}|_V)$ is a GRW spacetime or a perfect fluid spacetime.
- **Formal verification**:
  - Concrete counterexample: `Papers.arxiv_2105_03597.conformalWaveMetric` (`Papers.arxiv_2105_03597.theorem2_counterexample_conformal_ppWave`).
  - Universal standard-Lean-axioms disproofs (global, local on every nonempty open subset, and intermediate perfect-fluid claim at `manuscript.tex:342`): `Papers.arxiv_2105_03597.not_every_conformally_flat_ps_is_grw`, `Papers.arxiv_2105_03597.not_every_conformally_flat_ps_is_locally_grw`, `Papers.arxiv_2105_03597.not_every_conformally_flat_ps_is_perfect_fluid` (`Papers/arxiv_2105_03597/Refutations.lean`).
  - Joint standing-hypothesis non-vacuity: `Papers.arxiv_2105_03597.standing_hypotheses_nonvacuous_witnesses`.

### 4. Section 4 Notes (`manuscript.tex:364-430`)

- **Theorem 4.1 (`manuscript.tex:397-400`) and standing Section 4 hypotheses**: Following the paper's derivation in eqs. `(4.1)`–`(4.4)`, our formalization of `Theorem 4.1` (`Papers.arxiv_2105_03597.viscousFluid_isentropic_eq`, `Papers.arxiv_2105_03597.viscousFluid_isentropic_eq'`) and the `Section 4 Remark` lemmas explicitly assumes `IsChakiPseudosymmetricFor g v` (identifying the Chaki covector with the unit timelike fluid velocity `1`-form `v`), nonzero gravitational constant `κ ≠ 0`, dimension `n ≥ 2`, and Einstein's field equations with zero cosmological constant (`SatisfiesEinsteinEq`).
- **Remark (`manuscript.tex:402-404`)**: For `n = 4`, eq. `(4.5)` shows `p = 0`, reducing eq. `(4.1)` to $T_{ij} = \sigma v_i v_j + D_{ij}$. Concluding that the spacetime is filled with dust matter ($T_{ij} = \sigma v_i v_j$) requires the additional condition $D_{ij} = 0$. Formalized cleanly as two theorems: `Papers.arxiv_2105_03597.viscousFluid_pressure_eq_zero_dim_four` (proving `p = 0` and that `T - D` is dust unconditionally) and `Papers.arxiv_2105_03597.viscousFluid_isDustFluid_of_dim_four` (under `D = 0`).
- **Theorem 4.2 (`manuscript.tex:427-430`, proof `416-426`)**: The proof in the paper subtracts eq. `(4.8)` (`((2 - n)/2) R = -\kappa \sigma`) from eq. `(4.9)` (`\kappa \sigma = R`) to deduce `((4 - n)/2) R = 0`, which vanishes identically when `n = 4` and therefore leaves the `4`-dimensional spacetime case unresolved by that contraction alone. In `Papers/arxiv_2105_03597/ViscousDust.lean`, we prove `Theorem 4.2` uniformly for all dimensions including `n = 4` by differentiating `Ric(U, U)` along `U = u^\sharp` (`Papers.arxiv_2105_03597.dustFluid_isVacuum_of_const_scalarCurvature` and the general arbitrary-covector version `Papers.arxiv_2105_03597.dustFluid_isVacuum_of_isChakiPseudosymmetric`).

### 5. Section 5 Example (`manuscript.tex:434-473`)

- **Compiled claim (`arXiv:2105.03597v1`, `manuscript.tex:437-473`)**: Proposes $ds^2 = (dx^1)^2 + (x^1)^2(dx^2)^2 + (x^2)^2(dx^3)^2 - (dx^4)^2$ on $\mathbb{R}^4$ with $1$-form $v = -\frac{2}{3x^1}dx^1 - \frac{1}{3x^2}dx^2$ as a non-trivial example of a pseudosymmetric spacetime with irrotational associated covector.
- **Mathematical discrepancies**:
  1. Along `{x^1 = 0} ∪ {x^2 = 0}` (`{x₀ = 0} ∪ {x₁ = 0}` in 0-indexed coordinates), the ambient coordinate bilinear form `Papers.arxiv_2105_03597.section5AmbientBilin` and $v$ are degenerate / singular (`Papers.arxiv_2105_03597.section5AmbientBilin_not_nondegenerate_of_coord_zero`).
  2. Even when restricted to any nonempty open subset $U \subseteq \{x \in \mathbb{R}^4 \mid x_0 \ne 0 \land x_1 \ne 0\}$ (`Papers.arxiv_2105_03597.section5MetricOn`, `Papers.arxiv_2105_03597.section5Metric`, such as `Papers.arxiv_2105_03597.section5PosDomain`), where the metric is indeed smooth Lorentzian `(3, 1)` and $v$ (`Papers.arxiv_2105_03597.section5Covector`) is smooth and closed (`Papers.arxiv_2105_03597.isClosed_section5Covector`), `manuscript.tex:445-457` checks only the four components $R_{1332,l}$ (`l = 1..4`). Checking the `(l, h, i, j, k) = (1, 0, 2, 2, 0)` component (i.e. $R_{1331,2}$ in 1-indexed notation) gives $\nabla_{\partial_1} \mathrm{Rm}(\partial_0, \partial_2, \partial_2, \partial_0) = -2 x_1 / x_0^2$, which forces $\eta(\partial_0) = -1/x_0$ instead of $-2/(3x_0)$ from $R_{1332,1}$. Thus no covector assignment `η` (smooth or not) satisfies Chaki `(PS)_4` at any point of $U$.
- **Formal verification**:
  - Refutations: `Papers.arxiv_2105_03597.not_isChakiPseudosymmetricFor_section5Covector`, `Papers.arxiv_2105_03597.not_isChakiPseudosymmetricFor_section5MetricOn`, `Papers.arxiv_2105_03597.not_isChakiPseudosymmetric_section5MetricOn`, `Papers.arxiv_2105_03597.not_isChakiPseudosymmetric_section5Metric` (`Papers/arxiv_2105_03597/Section5Example.lean`).
  - Positive existence theorem (`manuscript.tex:435`): `Papers.arxiv_2105_03597.exists_nonLocallySymmetric_isChakiPseudosymmetric_closed_covector` on `conformalWaveMetric` with `η = dx₀`.

## Source & Attribution

- **Title**: *Sufficient conditions for a pseudosymmetric spacetime to be a perfect fluid spacetime*
- **Author(s)**: Peibiao Zhao, Uday Chand De, Bülent Ünal, Krishnendu De
- **Copyright**: Copyright © 2021 Peibiao Zhao, Uday Chand De, Bülent Ünal, Krishnendu De (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.03597 (`arXiv:2105.03597v1`); DOI: https://doi.org/10.1142/S0219887821502170; Int. J. Geom. Methods Mod. Phys. 18, no. 13, (2021), 2150217 (12 pages)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory

- `Papers/arxiv_2105_03597.lean`: root export module.
- `Papers/arxiv_2105_03597/Defs.lean`: compiled definitions (`IsChakiPseudosymmetric`,
  `IsPerfectFluidSpacetime`, `IsGRWSpacetime`, `IsConformallyFlat`,
  `AdmitsTorseFormingRicciEigenvector`, `SatisfiesEinsteinEq`, `IsViscousFluidStressEnergy`,
  `IsDustFluidStressEnergy`), contracted Chaki `(PS)_n` identities (`manuscript.tex:367-369`),
  torse-forming curvature and Ricci identities (`manuscript.tex:213, 217`), and local isometry
  naturality.
- `Papers/arxiv_2105_03597/ViscousDust.lean`: Section 4 formalization (`viscousFluid_energyDensity_eq`,
  `viscousFluid_contracted_einstein_eq`, `viscousFluid_isentropic_eq`,
  `viscousFluid_pressure_eq_zero_dim_four`, `viscousFluid_isDustFluid_of_dim_four`,
  `dustFluid_energyDensity_eq`, `dustFluid_contracted_einstein_eq`,
  `dustFluid_isVacuum_of_const_scalarCurvature`, `dustFluid_isVacuum_of_isChakiPseudosymmetric`, and
  non-vacuity witness `viscous_dust_nonvacuous_witness`).
- `Papers/arxiv_2105_03597/WarpedProductCounterexample.lean`: 4D warped-product GRW counterexample
  `warpedCounterMetric = -dx₀² + dx₁² + (x₁² + 1)² dx₂² + dx₃²` and isometric warped product
  `warpedCounterGRWMetric`.
- `Papers/arxiv_2105_03597/ConformalWave.lean`: 4D conformally flat non-locally-symmetric Chaki
  `(PS)_4` pp-wave `conformalWaveMetric` and exact `1`-form `conformalWaveCovector = dx₀`.
- `Papers/arxiv_2105_03597/Refutations.lean`: formal standard-Lean-axioms refutations of
  `Theorem 1.1` and `Theorem 1.2` together with joint standing-hypothesis non-vacuity witnesses
  (`standing_hypotheses_nonvacuous_witnesses`).
- `Papers/arxiv_2105_03597/Section5Example.lean`: full coordinate, curvature, closedness, and
  pseudosymmetry analysis of Section 5's metric, plus positive existence of a nontrivial closed
  `1`-form `(PS)_4` spacetime.
