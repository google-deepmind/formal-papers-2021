# Formalization of arXiv:2106.09445v1 (`Papers.arxiv_2106_09445`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of the mathematical theory, structure-preserving neural-closure results, realizability bounds, and finite-volume scheme properties from `arXiv:2106.09445v1` (compiled LaTeX source `main.tex` strictly up to `\end{document}`, excluding commented draft blocks).

## Formalization Notes

All entries below apply strictly to compiled LaTeX in `main.tex` (`arXiv:2106.09445v1`, strictly prior to `\end{document}` and excluding `\begin{comment}` blocks and `%`-commented lines). Each note is accompanied by a compiling Lean 4 counterexample on genuine objects satisfying the paper's standing assumptions, together with the corresponding amended theorem.

---

### 1. Componentwise vs. full-vector moment conservation (Eq. (16), line 270)

- **Source location**: `main.tex` (`arXiv:2106.09445v1`), Section 2, lines 236–238 (Eq. (10)) and lines 268–272 (Eq. (16); compare Section 4, line 765, where the simplification is stated for "the chosen moments", plural).
- **Note**: Line 270 states that if a moment basis function $m_i(\mathbf{v})$ is a collision invariant, then the closed moment system satisfies the full vector equation $\partial_t u(t,x) + \nabla_{\mathbf{x}} \cdot \langle \mathbf{v} m f_u \rangle = 0$. In fact, collision invariance of a single component $m_i$ ensures only $\langle m_i Q(f_u) \rangle = 0$ (the $i$-th component of Eq. (10) at line 237 is a local conservation law), whereas non-invariant components $m_j$ generally retain nonvanishing collision sources $\langle m_j Q(f_u) \rangle \ne 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2106_09445.m1_rhs_mbReconstructed_ne_zero` in [MinimalEntropy.lean](Papers/arxiv_2106_09445/MinimalEntropy.lean) (primary minimal-entropy witness) exhibits 1D $M_1$ with $M = [-1, 1]$, monomial basis $m(\mu) = (1, \mu)$, isotropic linear Boltzmann operator $Q(f)(\mu) = \frac{1}{2}\int_{-1}^1 f - f(\mu)$, and the strictly positive Maxwell–Boltzmann $M_1$ reconstructed density $f_u(\mu) = \exp(\mu)$ ($\alpha_0 = (0, 1)$, range in $D = \mathbb{R}_+$): $m_0(\mu) = 1$ is a collision invariant, yet $\langle m_1 Q(f_u) \rangle = -2 e^{-1} \ne 0$.
  - `Papers.arxiv_2106_09445.m1_rhs_ne_zero` in [MinimalEntropy.lean](Papers/arxiv_2106_09445/MinimalEntropy.lean) evaluates the same setup on the linear density $f(\mu) = \mu$, giving $\langle m_1 Q(f) \rangle = -\frac{2}{3} \ne 0$.
- **Amended theorems**: `mn_component_conservation` and `mn_vector_conservation` in [MinimalEntropy.lean](Papers/arxiv_2106_09445/MinimalEntropy.lean) (and `neural_component_conservation`, `neural_vector_conservation`, `icnn_component_conservation`, `icnn_vector_conservation` in [NeuralEntropyClosure.lean](Papers/arxiv_2106_09445/NeuralEntropyClosure.lean)) state conservation componentwise for collision invariants $m_i$ and vector-wise when all components $m_i$ are collision invariants.

---

### 2. Softplus ICNN strict-convexity non-degeneracy hypothesis (Section 3.1, Eqs. (32)–(33), lines 371–380)

- **Source location**: `main.tex` (`arXiv:2106.09445v1`), Section 3.1, Eqs. (32)–(33), lines 371–380, and Table 2.
- **Note**: Section 3.1 states that softplus input-convex neural networks (ICNNs) with non-negative hidden-to-hidden weights $W_k^z \ge 0$ and arbitrary input-skip weights $W_k^x$ are strictly convex (with symmetric positive-definite Hessian) by design. While non-negativity of $W_k^z$ guarantees global convexity (`convexOn_icnnEval`), strict convexity and positive definiteness of the Hessian additionally require a mild weight non-degeneracy hypothesis—for instance, setting all weights to zero yields a constant network, which is convex but not strictly convex.
- **Lean counterexamples**:
  - `Papers.arxiv_2106_09445.zeroIcnn_convex_not_strictConvex` in [InputConvexNet.lean](Papers/arxiv_2106_09445/InputConvexNet.lean) exhibits a softplus ICNN with zero weights whose evaluation is globally convex (`ConvexOn`) yet not strictly convex (`¬ StrictConvexOn`).
  - `Papers.arxiv_2106_09445.negOutWeightIcnn_not_convex` in [InputConvexNet.lean](Papers/arxiv_2106_09445/InputConvexNet.lean) verifies that allowing negative output weights breaks convexity altogether.
- **Amended theorems**: `IsStrictlyConvexIcnn` (requiring `Function.Injective net.firstSkip.mulVec` and `0 < outputSensitivity net 0 j` for every first-layer neuron `j`), `posDef_hessianMatrix_icnnEval`, and `strictConvexOn_icnnEval` in [InputConvexNet.lean](Papers/arxiv_2106_09445/InputConvexNet.lean) establish $C^\infty$ smoothness, strict convexity, and symmetric positive-definite Hessians under this non-degeneracy condition. Moreover, `benchmark_architectures_strictConvex_smooth_posDef` and `benchmark_full_architectures_strictConvex_smooth_posDef` in [InputConvexNet.lean](Papers/arxiv_2106_09445/InputConvexNet.lean) witness `IsStrictlyConvexIcnn` (and hence smoothness, strict convexity, and SPD Hessians) for all concrete Table 2 benchmark architectures (`m1OneDimArch`, `m2OneDimArch`, `m1TwoDimArch`: `10×7`, `15×7`, and `18×8`).

---

### 3. 1D $N = 4$ Kershaw realizability inequality (Eq. (38d), line 520)

- **Source location**: `main.tex` (`arXiv:2106.09445v1`), Section 3.2, Eq. (38d), line 520.
- **Note**: For 1D monomial moments on $[-1, 1]$ normalized by $u_0 = 1$, line 520 writes
  $$
  \frac{(\overline{u}_2^r)^3 - (\overline{u}_3^r)^2 + 2\,\overline{u}_1^r \overline{u}_2^r \overline{u}_3^r}{\overline{u}_2^r - (\overline{u}_1^r)^2}
  \;\ge\; \overline{u}_4^r \;\ge\;
  \overline{u}_2^r - \frac{(\overline{u}_1^r - \overline{u}_3^r)^2}{1 - \overline{u}_2^r},
  $$
  which reverses both inequality signs relative to the true Kershaw (1976) realizability conditions and flips two signs in the Hankel determinant numerator (which should be $(\overline{u}_2^r)^3 + (\overline{u}_3^r)^2 - 2\,\overline{u}_1^r \overline{u}_2^r \overline{u}_3^r$).
- **Lean counterexample**: `Papers.arxiv_2106_09445.kershaw_eq_d_counterexample` in [KershawRealizability.lean](Papers/arxiv_2106_09445/KershawRealizability.lean) evaluates the uniform strictly positive density $g \equiv \frac{1}{2}$ on $[-1, 1]$, producing reduced moments $(u_1, u_2, u_3, u_4) = (0, \frac{1}{3}, 0, \frac{1}{5}) \in \overline{\mathcal{R}}^r$. Both printed inequalities of `sourceKershawEqDCond` fail here ($\frac{1}{9} \not\ge \frac{1}{5}$ and $\frac{1}{5} \not\ge \frac{1}{3}$).
- **Amended theorems**: `IsKershawValid4`, `kershaw_strict_necessary_4`, `kershaw_nonneg_necessary_4`, and `mem_mbReducedRealizableSet_m4_iff` in [KershawRealizability.lean](Papers/arxiv_2106_09445/KershawRealizability.lean) establish the sharp corrected bounds
  $$
  \frac{u_2^3 + u_3^2 - 2 u_1 u_2 u_3}{u_2 - u_1^2} \;<\; u_4 \;<\; u_2 - \frac{(u_1 - u_3)^2}{1 - u_2}
  $$
  (strict necessary and sufficient characterization for interior/positive densities on $[-1, 1]$, and non-strict necessary bounds for nonnegative integrable unit-mass densities).

---

### 4. Convexity of the normalized kinetic entropy density (Eq. (45), lines 598–600)

- **Source location**: `main.tex` (`arXiv:2106.09445v1`), Section 3.3, Eq. (45), lines 596–600.
- **Note**: The source states that $\overline{\eta}(f) = \eta(f / \langle f \rangle)$ is still a strictly convex function (viewed on kinetic densities $f$). As a functional of $f$ on the cone of positive integrable densities, scaling $f \mapsto c f$ ($c > 0$) leaves $\overline{\eta}(f)$ and $\int_M \overline{\eta}(f)\,d\mu$ unchanged, giving a counterexample to strict convexity, and both the pointwise value and the velocity integral fail even plain convexity on the positive cone.
- **Lean counterexamples**: In [NormalizedRealizability.lean](Papers/arxiv_2106_09445/NormalizedRealizability.lean):
  - `Papers.arxiv_2106_09445.normalizedKineticEntropyIntegral_smul` proves degree-0 positive homogeneity, and `not_strictConvexOn_normalizedKineticEntropyIntegral` refutes `StrictConvexOn` on positive integrable functions on $[-1, 1]$ using $f_1 \equiv 1$ and $f_2 \equiv 2$.
  - `Papers.arxiv_2106_09445.not_convexOn_normalizedKineticEntropyPointwise` (evaluated at $v = -1/2$) and `Papers.arxiv_2106_09445.not_convexOn_normalizedKineticEntropyIntegral` refute even plain `ConvexOn` on the cone of positive integrable functions on $[-1, 1]$ using $f_1(v) = \mathbf{1}_{[-1, 0)}(v) + 99\,\mathbf{1}_{[0, 1]}(v)$ and $f_2(v) \equiv 1$.
- **Amended theorems**: `convexOn_normalizedKineticEntropyIntegral_fixedMass`, `normalizedKineticEntropyIntegral_convex_lt_of_not_ae_eq`, and `strictConvexOn_normalizedKineticEntropyIntegral_unitMass` in [NormalizedRealizability.lean](Papers/arxiv_2106_09445/NormalizedRealizability.lean) prove that `normalizedKineticEntropyIntegral` is convex—and strictly convex modulo $\mu$-a.e. equality—when restricted to any fixed-mass slice `fixedMassDensitySlice μ M u₀` ($\langle f \rangle = u_0 > 0$).

---

### 5. Velocity parametrizations in Table 1 (lines 741 & 743)

- **Source location**: `main.tex` (`arXiv:2106.09445v1`), Section 4, Table 1, lines 741 and 743.
- **Note**: The second and third rows of Table 1 print $\sqrt{1 - \mu}$ instead of $\sqrt{1 - \mu^2}$ in the $(\cos\phi, \sin\phi)$ components of the projected 2D unit-disc and 3D unit-sphere velocity parametrizations over $(\mu, \phi) \in [-1, 1] \times [0, 2\pi)$ (and Row 3 also prints $d = 2$ in the dimension column for the 3-component vector in $\mathbb{R}^3$). When $\mu < 0$, $\sqrt{1 - \mu} > 1$ sends points outside the unit disc and unit sphere.
- **Lean counterexample**: `Papers.arxiv_2106_09445.table1_param_norm_gt_one` in [KineticScheme.lean](Papers/arxiv_2106_09445/KineticScheme.lean) evaluates `table1ProjParam` and `table1SphereParam` at $(\mu, \phi) = (-1/2, 0) \in [-1, 1] \times [0, 2\pi)$, giving $\|\mathbf{v}_{\mathrm{proj}}\| = \sqrt{3/2} > 1$ and $\|\mathbf{v}_{\mathrm{sphere}}\| = \sqrt{7/4} > 1$.
- **Amended theorems**: `sphereProjParam` and `sphereParam` (using $\sqrt{1 - \mu^2}$) in [KineticScheme.lean](Papers/arxiv_2106_09445/KineticScheme.lean), together with `sphereParam_norm_eq_one`, `sphereProjParam_norm_le_one`, `sphereProjParam_norm_zero`, and `sphereProjParam_norm_lt_one`.

---

### 6. Finite-volume collision source $A_i^{-1}$ factor (Section 4, Eq. (51), line 771)

- **Source location**: `main.tex` (`arXiv:2106.09445v1`), Section 4, Eq. (51), lines 754, 770–772, 795, and 799.
- **Note**: Line 754 defines $u^i$ as the moment vector averaged over control volume $i$ of area $A_i$. Averaging a cell-constant collision source $\langle m(\mathbf{v}) Q(f_{u,i})\rangle$ over a control volume of area $A_i$ leaves $\langle m(\mathbf{v}) Q(f_{u,i})\rangle$ unscaled ($\frac{1}{A_i}\int_{T_i} \langle m Q(f_{u,i})\rangle\,dx = \langle m Q(f_{u,i})\rangle$), whereas Eq. (51) at line 771 prints an extraneous $A_i^{-1}$ factor:
  $$
  \frac{1}{A_i}\langle m(\mathbf{v}) Q(f_{u,i})\rangle \;\approx\; D(i) = \frac{1}{A_i}\sum_{q=1}^{n_q} w_q m(\mathbf{v}_q) Q_n(f_{u,i}(\mathbf{v}_q)).
  $$
  When $A_i \ne 1$, dividing $D(i)$ by $A_i$ rescales the collision relaxation rate by $A_i^{-1}$, breaking consistency with the kinetic upwind update and violating discrete realizability under the kinetic upwind CFL condition.
- **Lean counterexample**: `Papers.arxiv_2106_09445.fvEulerStepLiteral_not_realizable_under_cfl` in [KineticScheme.lean](Papers/arxiv_2106_09445/KineticScheme.lean) evaluates `fvCollisionTermLiteral` and `fvEulerStepLiteral` on the 4-cell periodic 1D mesh `periodic1DGrid 4 1` ($A_i = 1/4$) with 2-point quadrature `pts = (-1/4, 1/4)`, `w = (1, 1)`, $M_1$ basis `monomialBasis 1`, symmetric positive kernel $B \equiv 2$, step size $\Delta t = 1/6$, and spatially homogeneous positive density $f_i(v) = \frac{1}{2} + \frac{7}{4}v > 0$: the strict kinetic upwind CFL bound ($\frac{5}{6} < 1$) holds everywhere and the repaired `fvEulerStep` stays in `quadRealizableSet`, whereas `fvCollisionTermLiteral` disagrees with `fvCollisionTerm` ($-\frac{7}{2} \ne -\frac{7}{8}$), `fvEulerStepLiteral` disagrees with the moment of `fvUpwindDensityStep`, and `fvEulerStepLiteral` leaves `quadNonnegRealizableSet` ($u_0^{n+1} = 1$, $u_1^{n+1} = -\frac{35}{96}$ with $|-\frac{35}{96}| > \frac{1}{4}$).
- **Amended theorems**: `fvCollisionTerm` and `fvEulerStep` in [KineticScheme.lean](Papers/arxiv_2106_09445/KineticScheme.lean), together with `fvUpwindDensityStep_momentVec_eq_fvEulerStep`, `fvEulerStep_mass_conservation`, `fvUpwindMoment_realizable_of_cfl`, and `fvUpwindStep_entropy_dissipation`.

---

### 7. 2D unit-disc isotropic collision normalization factor (Section 5.4, Eq. (57), line 1073)

- **Source location**: `main.tex` (`arXiv:2106.09445v1`), Section 5.4, Eq. (57), lines 1068–1075.
- **Note**: On the 2D unit velocity disc $\mathbf{V} = \{v \in \mathbb{R}^2 : \|v\|_2 < 1\}$, which has Lebesgue area $\pi$, Eq. (57) at line 1073 writes the linear isotropic collision operator as $Q(f)(v) = \sigma\bigl(\langle \frac{1}{2\pi} f \rangle - f\bigr)$. Because $\int_{\mathbf{V}} 1\,dv = \pi$ rather than $2\pi$, the $(2\pi)^{-1}$ factor fails mass conservation whenever $\sigma \ne 0$. (Note that the 2D periodic benchmark parameters in Table 4, line 945, set $\sigma = 0$.)
- **Lean counterexample**: `Papers.arxiv_2106_09445.twoDimCollisionLiteral_not_mass_conserving` in [NumericalBenchmarks.lean](Papers/arxiv_2106_09445/NumericalBenchmarks.lean) proves that for any $\sigma \ne 0$ and the constant density $f \equiv 1$ on `twoDimDisc`, $\langle Q_{\mathrm{lit}}(1) \rangle = -\sigma\pi/2 \ne 0$.
- **Amended theorems**: `twoDimCollisionNormalized` (using the unit-disc area normalization $\pi^{-1}$) in [NumericalBenchmarks.lean](Papers/arxiv_2106_09445/NumericalBenchmarks.lean), with `twoDimCollisionNormalized_eq_linearBoltzmannOp` and `twoDimCollisionNormalized_mass_conserving` proving mass conservation for all integrable densities on `twoDimDisc`.

## Source & Attribution

- **Title**: *A structure-preserving surrogate model for the closure of the moment system of the Boltzmann equation using convex deep neural networks*
- **Author(s)**: Steffen Schotthöfer, Tianbai Xiao, Martin Frank, Cory D. Hauck
- **Copyright**: Copyright © 2021 Steffen Schotthöfer, Tianbai Xiao, Martin Frank, Cory D. Hauck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.09445 (`arXiv:2106.09445v1`, submitted 2021-06-17); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

- **Formalized mathematical content**: All mathematical definitions, structural theorems, and analytical setups in compiled Sections 1–5 of `arXiv:2106.09445v1`, organized across ten modules under `namespace Papers.arxiv_2106_09445`:
  - Kinetic transport, linear/binary Boltzmann collision operators, collision invariants, local conservation, kinetic entropy dissipation, H-theorem, Maxwell–Boltzmann Legendre duality, and $M_N$ primal–dual existence, uniqueness, smoothness, Hessian positive definiteness, Friedrichs hyperbolicity (in both conservative moment and dual multiplier variables), and H-theorem (Section 2).
  - Dense multi-layer neural networks, MSE and Sobolev closure loss, `Real.softplus` $C^\infty$ strict convexity, Boyd–Vandenberghe convex composition, `Optimization.Ficnn` global convexity, positive-definite Hessians under injective first skip and positive output sensitivity, Friedrichs symmetrizability (`J * H` and `H⁻¹ * J` real diagonalizability and real complex spectra), concrete `10×7`, `15×7`, and `18×8` benchmark architectures (Table 2), invariant range, componentwise conservation, neural entropy–entropy-flux dissipation, symmetric hyperbolicity, and the neural H-theorem (Sections 3.1 & 5.1).
  - Normalized and reduced realizable moment sets, convexity and boundedness, exact 1D Kershaw necessity and sufficiency characterizations for $N = 1, 2, 3, 4$ (with repaired $N = 4$ inequalities), zeroth-multiplier reconstruction, uniform-moment and uniform-multiplier sampling maps, boundary multiplier blowup, inference rescaling (`α_0 + ln u_0`), and fixed-mass convexity of normalized kinetic entropy (Sections 3.2–3.3).
  - Velocity quadrature conservation/dissipation, Table 1 unit-disc/sphere velocity parametrizations (repaired with `√(1 - μ²)`), finite-volume spatial meshes, explicit Euler mass conservation, upwind CFL realizability and Jensen entropy dissipation, the Kusch–Frank projection vs. conservation tradeoff, 1D/2D isotropic collision operators, 1D and 2D periodic meshes (Table 4), interior-realizable 2D periodic $M_1$ initial data, and a joint intended-domain witness connecting the kinetic, neural-closure, and finite-volume layers (Sections 4 & 5.2–5.4).
- **Empirical benchmarks and external background**: Empirical TensorFlow training runs, single-precision validation-loss plots and tables (Table 2, Figs. 1–7), and CPU/GPU runtime measurements (the timing benchmark table in Section 5) are numerical software experiments in the source paper, while general nonlinear binary-collision regularity theory beyond Gaussian Maxwellians and higher-order ($N \ge 5$ 1D or general multi-dimensional) Curto–Fialkow moment characterizations are cited external literature background. Note also that Section 3.3's rescaling identity (Eq. (44)) is derived directly via the exact shifted multiplier `extendMultiplier (alpha0 + Real.log u₀) αr` from line 593.

## Module Overview

| Module | Source sections / items | Main contents |
|:--- |:--- |:--- |
| [FriedrichsHyperbolicity.lean](Papers/arxiv_2106_09445/FriedrichsHyperbolicity.lean) | Section 2, Section 3 | Symmetric positive-definite square roots `posDefSqrt`, Friedrichs symmetrization of `J * H` and `H⁻¹ * J`, real diagonalizability, and real complex spectra |
| [KineticMoments.lean](Papers/arxiv_2106_09445/KineticMoments.lean) | Section 2, Eqs. (1)–(10) & (28)–(31) (lines 134–240, 362–368) | Velocity averaging, linear/binary Boltzmann operators, collision invariants, kinetic H-theorem, `mbEntropy`/`mbDual` Legendre conjugate, `realizableSet`, `mbRealizableSet` |
| [MomentDual.lean](Papers/arxiv_2106_09445/MomentDual.lean) | Section 2, Eqs. (11)–(15) (lines 241–267) | Primal–dual $M_N$ optimization, `mbMinEntropy`, `mbOptimalMultiplier`, strict convexity, $C^1$ gradient, `range (gradient mbDualPotential) = interior mbRealizableSet` |
| [MinimalEntropy.lean](Papers/arxiv_2106_09445/MinimalEntropy.lean) | Section 2, Eqs. (16)–(17) (lines 268–276) | `mbFluxPotential`, `mbMomentFlux`, `mbEntropyFlux`, Hessian inversion, `mbMomentFlux_hyperbolic`, $M_N$ conservation/dissipation/H-theorem, `m1_rhs_mbReconstructed_ne_zero`, `m1_rhs_ne_zero`, `span_image_monomialBasis_Icc` |
| [InputConvexNet.lean](Papers/arxiv_2106_09445/InputConvexNet.lean) | Section 3.1, Eqs. (18)–(22) & (32)–(33); Table 2 | `DenseMlp`, `sobolevClosureLoss`, softplus $C^\infty$ strict convexity, `icnnEval`, `IsStrictlyConvexIcnn`, ICNN Friedrichs symmetrizability, `m1OneDimArch`, `m2OneDimArch`, `m1TwoDimArch` |
| [NeuralEntropyClosure.lean](Papers/arxiv_2106_09445/NeuralEntropyClosure.lean) | Section 3.1, Eqs. (23)–(27) & (32)–(33) (lines 348–381) | `neuralMultiplier`, `neuralMoment`, `neuralMomentFlux`, `neuralEntropyFlux`, `neuralSobolevLoss`, invariant range, conservation, local entropy dissipation, `neuralMomentFlux_hyperbolic_icnn`, `neural_hTheorem` |
| [KershawRealizability.lean](Papers/arxiv_2106_09445/KershawRealizability.lean) | Section 3.2, Eqs. (34)–(38d) (lines 503–524, 561–564) | `mbNormRealizableSet`, `mbReducedRealizableSet` convexity and boundedness, `IsKershawValid1`–`4`, `kershaw_strict_necessary_1`–`4`, `mem_mbReducedRealizableSet_m1_iff`–`m4_iff`, `kershaw_eq_d_counterexample` |
| [NormalizedRealizability.lean](Papers/arxiv_2106_09445/NormalizedRealizability.lean) | Section 3.2, Algorithms 1–2, Eq. (41); Section 3.3, Eqs. (42)–(45) (lines 525–601) | `alpha0Recons`, `algSamplingUniformMap`, `algSamplingUniformAlphaMap`, boundary blowup, `mbOptimalMultiplier_rescaling`, `mbMinEntropy_rescaling`, `neuralRescaledMultiplier`, normalized entropy convexity counterexamples + fixed-mass repair |
| [KineticScheme.lean](Papers/arxiv_2106_09445/KineticScheme.lean) | Section 4, Table 1, Eqs. (46)–(53); Table 4 (lines 722–803, 936–946) | Velocity quadrature conservation/dissipation, Table 1 parametrizations & counterexample, `FVGrid`, `fvCollisionTerm` vs. `fvCollisionTermLiteral` (`fvEulerStepLiteral_not_realizable_under_cfl`), `fvEulerStep` mass conservation, `fvUpwindMoment_realizable_of_cfl`, `fvUpwindStep_entropy_dissipation`, `kuschFrank_projection_breaks_conservation`, `periodic1DGrid100` |
| [NumericalBenchmarks.lean](Papers/arxiv_2106_09445/NumericalBenchmarks.lean) | Section 5, Eqs. (54)–(61), Table 4 (lines 929–1133) | `oneDimIsotropicCollision`, 2D unit-disc normalization counterexample & repair, `periodic2DGrid100`, `periodic2DInitMoment_mem_interior_mbRealizableSet`, `periodic2D_upwind_entropy_dissipation`, `joint_1d_m1_intended_domain_witness` |
