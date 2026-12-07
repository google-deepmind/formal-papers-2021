# Bayesian Optimization over Hybrid Spaces (`arXiv:2106.04682v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, diffusion-kernel constructions, Newton–Girard
recurrence, Gaussian process surrogate posterior, HyBO algorithm structure, universal approximation
theorems, and benchmark domain specifications from Aryan Deshwal, Syrine Belakaria, and Janardhan
Rao Doppa, *"Bayesian Optimization over Hybrid Spaces"* (`arXiv:2106.04682v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

All formalization items below refer strictly to the compiled LaTeX source of
Aryan Deshwal, Syrine Belakaria, and Janardhan Rao Doppa, *"Bayesian Optimization over Hybrid
Spaces"* (`arXiv:2106.04682v1`, `main.tex` and its `\input`ed sections).

1. **Continuous heat-equation prefactor in dimension $D \neq 2$
   (`files/technical_section.tex:18-24`, Section 4.1, Equations (4.1)–(4.2))**:
   - **Source statement (`arXiv:2106.04682v1`)**: Equation (4.1) defines the continuous RBF
     kernel on $\mathbb{R}^D$ as $k(x, x') = \frac{1}{2\pi\sigma^2} e^{-\|x - x'\|^2 / (2\sigma^2)}$,
     and Equation (4.2) states that $k_{x_0}(x, t) = k(x, x')$ with $x' = x_0$ and
     $t = \sigma^2 / 2$ solves the $D$-dimensional heat equation
     $\frac{\partial}{\partial t} k_{x_0}(x, t) = \Delta k_{x_0}(x, t)$ for
     $\Delta = \sum_{i=1}^D \frac{\partial^2}{\partial x_i^2}$.
   - **Mathematical note**: In dimension $D$, the fundamental solution of $\partial_t u = \Delta u$
     is $(4\pi t)^{-D/2} e^{-\|x - x_0\|^2 / (4t)} = (2\pi\sigma^2)^{-D/2} e^{-\|x - x_0\|^2 / (2\sigma^2)}$.
     The fixed prefactor $(2\pi\sigma^2)^{-1} = (4\pi t)^{-1}$ matches $(4\pi t)^{-D/2}$ if and
     only if $D = 2$; in general dimension $D$,
     $\partial_t k_{x_0} - \Delta k_{x_0} = \frac{D - 2}{2t} k_{x_0}$.
   - **Lean witness and amended statement**: On `EuclideanSpace ℝ (Fin 1)` ($D = 1$) at
     $x = x_0 = 0$ and $t = 1/2$,
     `Papers.arxiv_2106_04682.rbfKernel_heat_equation_erratum`
     (`Papers/arxiv_2106_04682/ContinuousDiffusion.lean`) proves
     $\partial_t k_{x_0}(0, 1/2) = -\pi^{-1}$ whereas
     $\Delta k_{x_0}(0, 1/2) = -(2\pi)^{-1}$. The dimension-normalized kernel
     `Papers.arxiv_2106_04682.continuousHeatKernel` solves the heat equation in every finite
     dimension (`Papers.arxiv_2106_04682.hasDerivAt_heatKernel_sub`,
     `Papers.arxiv_2106_04682.hasDerivAt_continuousHeatKernel`) and coincides identically
     with `Papers.arxiv_2106_04682.rbfKernel` in dimension $D = 2$
     (`Papers.arxiv_2106_04682.continuousHeatKernel_eq_rbfKernel_two`,
     `Papers.arxiv_2106_04682.hasDerivAt_rbfKernel_two`).

2. **Missing $1/2$ normalization factor in the 1D binary discrete diffusion kernel
   (`files/technical_section.tex:50-56`, Section 4.2, Equation (4.6))**:
   - **Source statement (`arXiv:2106.04682v1`)**: From $k(V, V) = \exp(-\beta L(G))$
     (Equation (4.4)), Equation (4.6) writes the 1-dimensional binary discrete diffusion kernel on
     $\{0, 1\}$ as $k(x_d, x_d') = 1 - e^{-2\beta}$ for $x_d \neq x_d'$ and $1 + e^{-2\beta}$ for
     $x_d = x_d'$.
   - **Mathematical note**: For the 2-vertex complete graph $K_2$ with Laplacian
     $L(K_2) = \bigl(\begin{smallmatrix} 1 & -1 \\ -1 & 1 \end{smallmatrix}\bigr)$, the matrix
     exponential $\exp(-\beta L(K_2))$ has diagonal entries $\frac{1 + e^{-2\beta}}{2}$ and
     off-diagonal entries $\frac{1 - e^{-2\beta}}{2}$. Equation (4.6) omits the factor $1/2$
     (which cancels out in the normalized ratio $\frac{1 - e^{-2\beta}}{1 + e^{-2\beta}}$ used in
     Equations (4.7)–(4.8)).
   - **Lean witness and amended statement**: On `Bool` ($K_2$), for every $\beta \in \mathbb{R}$,
     `Papers.arxiv_2106_04682.binary_dd_closed_form_erratum`
     (`Papers/arxiv_2106_04682/GraphDiffusion.lean`) proves
     `graphDiffusionMatrix (⊤ : SimpleGraph Bool) β true true = (1 + Real.exp (-2 * β)) / 2` and
     `graphDiffusionMatrix (⊤ : SimpleGraph Bool) β true true ≠ 1 + Real.exp (-2 * β)`. The exact
     closed form with the $1/2$ factor is proved in
     `Papers.arxiv_2106_04682.graphDiffusionMatrix_top_two_apply` (and for arbitrary finite
     category count $C \ge 1$ in `Papers.arxiv_2106_04682.graphDiffusionMatrix_top_apply`).

3. **Weighted versus unweighted terms in the Newton–Girard recurrence
   (`files/technical_section.tex:90-91`, Section 4.3, Equation (4.11), and
   `files/appendix.tex:13-15`, Appendix A.1)**:
   - **Source statement (`arXiv:2106.04682v1`)**: Equation (4.11) writes the recursive formula for
     the $p$-th order additive kernel $\mathcal{K}_p = \theta_p^2 e_p(k_1, \dots, k_{m+n})$ as
     $\mathcal{K}_p = \theta_p^2 \cdot \left(\frac{1}{p} \sum_{j=1}^p (-1)^{j-1} \mathcal{K}_{p-j} S_j\right)$
     with $\mathcal{K}_0 = 1$, and Appendix A.1 writes
     $\mathcal{K}_2 = \theta_2^2 \cdot \frac{1}{2}(\mathcal{K}_1 S_1 - S_2)$ and
     $\mathcal{K}_3 = \theta_3^2 \cdot \frac{1}{3}(\mathcal{K}_2 S_1 - \mathcal{K}_1 S_2 + S_3)$.
   - **Mathematical note**: Newton's identity applies to the unweighted elementary symmetric
     polynomials $e_p = \frac{1}{p} \sum_{j=1}^p (-1)^{j-1} e_{p-j} S_j$ ($e_0 = 1$), where
     $S_j = \sum_{i=1}^{m+n} k_i^j$. Placing the weighted kernels
     $\mathcal{K}_{p-j} = \theta_{p-j}^2 e_{p-j}$ inside the sum introduces spurious factors of
     $\theta_{p-1}^2, \theta_{p-2}^2, \dots$; even when all weights $\theta_p > 0$ are strictly
     positive (for example $\theta_1 = 1/4, \theta_2 = 1$), the recurrence evaluates to a negative
     value on the diagonal and fails positive semidefiniteness.
   - **Lean witness and amended statement**: On `(Fin 2 → Bool) × EuclideanSpace ℝ (Fin 1)` with
     $\beta = (1, 1)$ and $\sigma = ((2\pi)^{-1/2})$,
     `Papers.arxiv_2106_04682.weighted_newton_girard_erratum`
     (`Papers/arxiv_2106_04682/AdditiveKernel.lean`) proves that for strictly positive weights
     $\theta_1 = (1, 2, 1, \dots)$ the literal recurrence evaluates to $33/2 \neq 3$ at $p = 2$,
     and for strictly positive weights $\theta_2 = (1, 1/4, 1, \dots)$ it evaluates to
     $-39/32 < 0$ on the diagonal and fails `Matrix.PosSemidef`. The repaired Newton–Girard
     identities $\mathcal{K}_p = \theta_p^2 \cdot \frac{1}{p} \sum_{j=1}^p (-1)^{j-1} e_{p-j} S_j$
     are proved in `Papers.arxiv_2106_04682.unweightedAdditiveKernel_newtonGirard`,
     `Papers.arxiv_2106_04682.additiveOrderKernel_newtonGirard`, and
     `Papers.arxiv_2106_04682.additiveHybridKernel_three_dim_example`.

4. **Missing $2^{-m}$ normalization factor in the Walsh eigenvector expansion
   (`files/technical_section.tex:148-154`, Section 4.4, Proof of Proposition 2,
   Equations (4.15)–(4.17))**:
   - **Source statement (`arXiv:2106_04682v1`)**: In the proof of Proposition 2, the eigenvectors of
     the hypercube graph Laplacian $L(Q_m)$ are written as $\phi_i[x_d] = (-1)^{w^T x_d}$ and the
     kernel expansion is written as
     $k(x_d, x_d') = \sum_{i=1}^{2^n} (-1)^{w^T x_d} \exp(-\beta \pi_i) (-1)^{w^T x_d'}$ (also
     using $n$ in place of $m$ for the number of discrete variables).
   - **Mathematical note**: On $\{0, 1\}^m$, the Walsh vectors $v_w(x) = (-1)^{w^T x}$ have
     Euclidean norm $\|v_w\|_2 = 2^{m/2}$, so the orthonormal eigenvectors in
     $k(V, V) = \Phi \exp(-\beta \Pi) \Phi^T$ are $\phi_w(x) = 2^{-m/2} (-1)^{w^T x}$, yielding
     $k(x_d, x_d') = 2^{-m} \sum_{w \in \{0, 1\}^m} (-1)^{w^T x_d} \exp(-\beta \pi_w) (-1)^{w^T x_d'}$.
     Omitting $2^{-m}$ scales the kernel by $2^m$.
   - **Lean witness and amended statement**: For every $m \ge 1$, every $\beta \in \mathbb{R}$,
     and every $x \in \mathrm{Fin}\;m \to \mathrm{Bool}$,
     `Papers.arxiv_2106_04682.unnormalized_walsh_diffusion_erratum`
     (`Papers/arxiv_2106_04682/DiscreteDiffusion.lean`) proves that the unnormalized Walsh sum
     equals $2^m \cdot \exp(-\beta L(Q_m))_{x, x} \neq \exp(-\beta L(Q_m))_{x, x}$ (with strictly
     positive diagonal entry). The normalized Walsh expansion is proved in
     `Papers.arxiv_2106_04682.graphDiffusionMatrix_hypercubeGraph_eq_walsh_sum`.

5. **Explicit nondegeneracy hypotheses in Theorem 4.1
   (`files/technical_section.tex:160-175`, Section 4.4, Theorem 4.1)**:
   - **Source statement (`arXiv:2106.04682v1`)**: Theorem 4.1 states that the additive hybrid
     diffusion kernel is universal on $\mathcal{X}_c \times \mathcal{X}_d$ without explicitly
     listing $m + n \ge 1$, $\theta_{m+n} \neq 0$, or $\sigma_j \neq 0$ in the theorem box, though
     its proof relies on the top-order $(m+n)$-th interaction term and well-defined RBF base
     kernels.
   - **Lean witnesses and explicit hypotheses**: In `Papers/arxiv_2106_04682/HybridUniversality.lean`,
     `isUniversalKernel_additiveHybridKernel`, `isUniversalKernel_additiveHybridKernel_bool`,
     `isUniversalKernel_additiveHybridKernel_cont_bool`, and `additiveHybridKernel_isStrictlyPosDef`
     state the three nondegeneracy hypotheses `1 ≤ m + n`, `θ (m + n) ≠ 0`, and `∀ j, σ j ≠ 0`
     explicitly. All three are shown to be sharp (universality fails if any one is dropped) in
     `not_isUniversalKernel_additiveHybridKernel_zero_dim`,
     `not_isUniversalKernel_additiveHybridKernel_zero_top`, and
     `not_isUniversalKernel_additiveHybridKernel_zero_sigma`.

## Source & Attribution

- **Title**: Bayesian Optimization over Hybrid Spaces
- **Authors**: Aryan Deshwal, Syrine Belakaria, and Janardhan Rao Doppa
- **Copyright**: Copyright © 2021 Aryan Deshwal, Syrine Belakaria, and Janardhan Rao Doppa
  (retained under the Creative Commons Attribution 4.0 International license).
- **Source**: `arXiv:2106.04682v1` (<https://arxiv.org/abs/2106.04682>), published in
  *Proceedings of the Thirty-ninth International Conference on Machine Learning (ICML 2021)*;
  staged LaTeX source in `main.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original paper and this adaptation are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2106_04682/*.lean`)
  and its accompanying documentation (`README.md`, `## Formalization Notes`) are an AI-generated
  formalization adapted from the source preprint, translating and formalizing the mathematical
  statements and proofs into Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope & Mathematical Summary

All declarations live strictly in `namespace Papers.arxiv_2106_04682`. Given a hybrid input space
$\mathcal{X} = \mathcal{X}_d \times \mathcal{X}_c$ combining $m$ finite discrete/categorical
variables $\mathcal{X}_d = \prod_{i=1}^m \alpha_i$ and $n$ continuous variables in a compact subset
$\mathcal{X}_c \subseteq \mathbb{R}^n$, the formalization covers all mathematical theory and
domain definitions in `arXiv:2106.04682v1`:

1. **Continuous diffusion (RBF) kernel (`ContinuousDiffusion.lean`)**:
   - Defines `rbfKernel σ x x' = (2πσ²)⁻¹ exp (-‖x - x'‖² / (2σ²))` on any real inner-product space
     `E` and `continuousHeatKernel σ x x' = TauCeti.heatKernel (σ² / 2) (x - x')`.
   - Proves the heat-equation PDE (`hasDerivAt_heatKernel_sub`, `hasDerivAt_continuousHeatKernel`
     in general dimension $D$, and `hasDerivAt_rbfKernel_two` in dimension $D = 2$), positive
     semidefiniteness (`rbfKernel_posSemidef`), strict positive definiteness
     (`rbfKernel_isStrictlyPosDef`), and universal approximation on arbitrary compact subsets
     $\mathcal{X}_c \subseteq \mathbb{R}^n$ for all $\sigma \neq 0$ (Proposition 1,
     `isUniversalKernel_rbfKernel_of_isCompact`, `isUniversalKernel_rbfKernel`,
     `exists_linearCombination_rbfKernel_dist_lt`).
2. **Graph diffusion matrices and Hamming box factorization (`GraphDiffusion.lean`)**:
   - Defines `graphDiffusionMatrix G β = exp (-β • L(G))`, proves its matrix ODEs
     (`hasDerivAt_exp_smul_lapMatrix`, `hasDerivAt_graphDiffusionMatrix`), spectral decomposition
     `Φ * diag(exp (-β π)) * Φᵀ` (`graphDiffusionMatrix_spectral`), and strict positive
     definiteness (`graphDiffusionMatrix_posDef`) on every finite simple graph `G` and every
     `β : ℝ`.
   - Evaluates `exp (-β • L(K_c))` in closed form on complete graphs
     (`graphDiffusionMatrix_top_apply`, `graphDiffusionMatrix_top_two_apply`) and proves Kronecker
     factorization over the Hamming / Cartesian box-product graph `SimpleGraph.piHammingGraph α`
     (`piHammingGraph_eq_piBoxProd`, `graphDiffusionMatrix_piHammingGraph_eq_prod`).
3. **Discrete diffusion kernel, Walsh diagonalization, and discrete universality
   (`DiscreteDiffusion.lean`)**:
   - Defines the normalized multi-coordinate discrete diffusion kernel `discreteDiffusionKernel`
     (with binary specialization `discreteDiffusionKernel_bool_apply`) and proves strict positive
     definiteness (`discreteDiffusionKernel_posDef`) for arbitrary `β : Fin m → ℝ`.
   - Diagonalizes the hypercube Laplacian `SimpleGraph.hypercubeGraph m` in the Walsh–Hadamard
     basis (`lapMatrix_mulVec_walshVec`, `graphDiffusionMatrix_hypercubeGraph_eq_walsh_sum`,
     `graphDiffusionMatrix_hypercubeGraph_rkhs_inner`,
     `span_graphDiffusionMatrix_hypercubeGraph_eq_span_walshVec`) and proves both the exact
     finite-discrete universality characterization (`isUniversalKernel_iff_forall_exists_linearCombination`)
     and discrete universal approximation (Proposition 2, `isUniversalKernel_graphDiffusionMatrix`,
     `isUniversalKernel_discreteDiffusionKernel`, `isUniversalKernel_discreteDiffusionKernel_bool`,
     `exists_coeffs_eq_linearCombination_discreteDiffusionKernel`).
4. **Additive hybrid diffusion kernel and Newton–Girard recurrence (`AdditiveKernel.lean`)**:
   - Constructs coordinate base kernels (`discreteCoordKernel`, `rbfCoordKernel`, `baseKernel`),
     the $p$-th order additive interaction kernels (`unweightedAdditiveKernel`,
     `additiveOrderKernel`), and the full additive hybrid diffusion kernel (`additiveHybridKernel`),
     proving joint continuity, positive semidefiniteness for arbitrary `β : Fin m → ℝ`, the
     Newton–Girard polynomial-time identity (`unweightedAdditiveKernel_newtonGirard`,
     `additiveOrderKernel_newtonGirard`), and the Appendix A.1 3-dimensional running example
     (`additiveHybridKernel_three_dim_example`).
5. **Hybrid universality and strict positive definiteness (`HybridUniversality.lean`)**:
   - Proves tensor-product universality (Lemma 4.2, `isUniversalKernel_tensorProd`), strict
     positive definiteness (`additiveHybridKernel_isStrictlyPosDef`), and universal approximation of
     `additiveHybridKernel` on `(∀ i, α i) × Xc`, `{0, 1}^m × Xc`, and `Xc × {0, 1}^m` for arbitrary
     `β : Fin m → ℝ` and `∀ j, σ j ≠ 0` (Theorem 4.1, `isUniversalKernel_additiveHybridKernel`,
     `isUniversalKernel_additiveHybridKernel_bool`,
     `isUniversalKernel_additiveHybridKernel_cont_bool`), together with a non-vacuous
     intended-domain witness (`hybo_intended_domain_witness`) and sharpness witnesses for
     `1 ≤ m + n`, `θ (m + n) ≠ 0`, and `∀ j, σ j ≠ 0`
     (`not_isUniversalKernel_additiveHybridKernel_zero_dim`,
     `not_isUniversalKernel_additiveHybridKernel_zero_top`,
     `not_isUniversalKernel_additiveHybridKernel_zero_sigma`).
6. **GP surrogate posterior, HyBO loop, and Appendix B.1 benchmarks (`HyBOAlgorithm.lean`)**:
   - Formalizes the Gaussian process Gram matrix (`gpGramMatrix`, `gpGramMatrix_posDef`,
     `gpGramMatrix_posDef_of_isStrictlyPosDef`), posterior mean (`gpPosteriorMean`), posterior
     variance and its nonnegativity (`gpPosteriorVar`, `gpPosteriorVar_nonneg`), marginalized
     acquisition integral (`marginalizedAF`, `marginalizedAF_const`), alternating acquisition step
     (`hyboAlternatingStep`), iterative HyBO dataset trajectory with per-iteration discrete seeds
     `seedDisc : ℕ → Xd` (`hyboRun`), incumbent tracking and monotonicity (`hyboBestValue`,
     `hyboBestPair`, `hyboBestPoint`, `hyboBestValue_mono`), and the six real-world benchmark
     domains and analytical objectives in Appendix B.1.

Standard nondegeneracy assumptions left tacit in the paper ($m + n \ge 1$, $\theta_{m+n} \neq 0$,
$\sigma_j \neq 0$) are stated explicitly in the Lean theorem hypotheses; no sign restriction on
$\beta_i \in \mathbb{R}$ is required. Empirical experiments, CMA-ES / local-search numerical
heuristics, and slice-sampling MCMC simulations in Section 5 and Appendix B.2–C are empirical
evaluations rather than mathematical theorems.

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_2106_04682`.

| Source location | Module | Key Lean declarations |
|:--- |:--- |:--- |
| §2 & Algorithm 1 (`files/related_work.tex:17-43`) | `HyBOAlgorithm.lean` | `gpGramMatrix`, `gpGramMatrix_posDef`, `gpGramMatrix_posDef_of_isStrictlyPosDef`, `gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorVar_nonneg`, `hyboAlternatingStep`, `hyboRun`, `hyboBestValue`, `hyboBestPoint`, `hyboBestValue_mono` |
| §4.1, Eq. (4.1)–(4.2) (`files/technical_section.tex:18-24`) | `ContinuousDiffusion.lean` | `rbfKernel`, `continuousHeatKernel`, `continuousHeatKernel_eq_rbfKernel_two`, `hasDerivAt_heatKernel_sub`, `hasDerivAt_continuousHeatKernel`, `hasDerivAt_rbfKernel_two`, `rbfKernel_posSemidef`, `rbfKernel_isStrictlyPosDef`, `rbfKernel_heat_equation_erratum` |
| §4.2, Eq. (4.3)–(4.6) (`files/technical_section.tex:33-57`) | `GraphDiffusion.lean` | `graphDiffusionMatrix`, `hasDerivAt_exp_smul_lapMatrix`, `hasDerivAt_graphDiffusionMatrix`, `graphDiffusionMatrix_spectral`, `graphDiffusionMatrix_posDef`, `graphDiffusionMatrix_top_apply`, `graphDiffusionMatrix_top_two_apply`, `piHammingGraph_eq_piBoxProd`, `graphDiffusionMatrix_piHammingGraph_eq_prod`, `binary_dd_closed_form_erratum` |
| §4.2, Eq. (4.7)–(4.8) (`files/technical_section.tex:61-66`) | `DiscreteDiffusion.lean` | `discreteDiffusionKernel`, `discreteDiffusionKernel_bool_apply`, `discreteDiffusionKernel_eq_mul_prod_graphDiffusionMatrix`, `discreteDiffusionKernel_posDef` |
| §4.3, Eq. (4.9)–(4.11) (`files/technical_section.tex:80-92`) | `AdditiveKernel.lean` | `discreteCoordKernel`, `rbfCoordKernel`, `baseKernel`, `unweightedAdditiveKernel`, `powerSumKernel`, `additiveOrderKernel`, `additiveHybridKernel`, `unweightedAdditiveKernel_newtonGirard`, `additiveOrderKernel_newtonGirard`, `additiveHybridKernel_posSemidef`, `weighted_newton_girard_erratum` |
| §4.3, Eq. (4.12) (`files/technical_section.tex:103`) | `HyBOAlgorithm.lean` | `marginalizedAF`, `marginalizedAF_def`, `marginalizedAF_const` |
| §4.4, Proposition 1 (`files/technical_section.tex:120-122`) | `ContinuousDiffusion.lean` | `isUniversalKernel_rbfKernel_of_isCompact`, `isUniversalKernel_rbfKernel`, `exists_linearCombination_rbfKernel_dist_lt` |
| §4.4, Proposition 2 & Eq. (4.13)–(4.17) (`files/technical_section.tex:129-156`) | `DiscreteDiffusion.lean` | `lapMatrix_mulVec_walshVec`, `graphDiffusionMatrix_hypercubeGraph_eq_walsh_sum`, `graphDiffusionMatrix_hypercubeGraph_rkhs_inner`, `span_graphDiffusionMatrix_hypercubeGraph_eq_span_walshVec`, `isUniversalKernel_iff_forall_exists_linearCombination`, `isUniversalKernel_graphDiffusionMatrix`, `isUniversalKernel_discreteDiffusionKernel`, `isUniversalKernel_discreteDiffusionKernel_bool`, `exists_coeffs_eq_linearCombination_discreteDiffusionKernel`, `unnormalized_walsh_diffusion_erratum` |
| §4.4, Theorem 4.1 & Lemma 4.2 (`files/technical_section.tex:160-175`) | `HybridUniversality.lean` | `isUniversalKernel_tensorProd`, `additiveHybridKernel_isStrictlyPosDef`, `isUniversalKernel_additiveHybridKernel`, `isUniversalKernel_additiveHybridKernel_bool`, `isUniversalKernel_additiveHybridKernel_cont_bool`, `not_isUniversalKernel_additiveHybridKernel_zero_dim`, `not_isUniversalKernel_additiveHybridKernel_zero_top`, `not_isUniversalKernel_additiveHybridKernel_zero_sigma`, `hybo_intended_domain_witness` |
| Appendix A.1 (`files/appendix.tex:5-17`, 3D running example) | `AdditiveKernel.lean` | `additiveHybridKernel_three_dim_example`, `paperNaiveRecKernel`, `weighted_newton_girard_erratum` |
| Appendix B.1 (`files/appendix.tex:22-87`, Table 4, benchmarks 1–6) | `HyBOAlgorithm.lean` | `pressureVesselDomain`, `pressureVesselObj`, `weldedBeamDomain`, `weldedBeamObj`, `speedReducerDomain`, `speedReducerObj`, `robotPushingDomain`, `environmentalCalibrationDomain`, `hpoDomain` |

## Module Layout

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2106_04682/ContinuousDiffusion.lean` | Continuous RBF diffusion kernel, heat-equation PDE connection, strict positive definiteness, and continuous universality (Proposition 1) |
| `Papers/arxiv_2106_04682/GraphDiffusion.lean` | Graph diffusion matrix, ODEs, spectral form, complete-graph closed form, and Hamming box factorization |
| `Papers/arxiv_2106_04682/DiscreteDiffusion.lean` | Normalized discrete diffusion kernel, Walsh–Hadamard spectral expansion, RKHS inner product, and discrete universality (Proposition 2) |
| `Papers/arxiv_2106_04682/AdditiveKernel.lean` | Coordinate base kernels, additive hybrid diffusion kernel, Newton–Girard recurrence, Appendix A.1 3D example, and weighted-recurrence formalization note witness |
| `Papers/arxiv_2106_04682/HybridUniversality.lean` | Tensor-product universality (Lemma 4.2), hybrid universality (Theorem 4.1), strict positive definiteness, sharpness witnesses, and non-vacuous intended-domain witness |
| `Papers/arxiv_2106_04682/HyBOAlgorithm.lean` | GP Gram system, posterior mean & nonnegative variance, marginalized acquisition, HyBO loop, incumbent tracking, and Appendix B.1 benchmarks |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2106_04682.*`
- `python3 .lake/packages/PaperLib/scripts/pre_commit.py`
- See [Formalization Notes](#formalization-notes) for compiled-source statement discrepancies and Lean witnesses.
