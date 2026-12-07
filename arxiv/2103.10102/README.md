# The Bonnet Theorem for Statistical Manifolds (`arXiv:2103.10102v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Taiji Marugame, *"The Bonnet theorem for statistical manifolds"* (`arXiv:2103.10102v1`, Sections 2–3), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *The Bonnet theorem for statistical manifolds*
- **Author(s)**: Taiji Marugame
- **Copyright**: Copyright © 2021 Taiji Marugame (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.10102 (`arXiv:2103.10102v1`); arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Formalized from `arXiv:2103.10102v1` (submitted and updated `2021-03-18`, `main.tex`).
- **Carriers**: Built on `Mathlib` smooth `C^∞` boundaryless Hausdorff manifolds (`IsManifold I ∞ M`), `Bundle.ContMDiffRiemannianMetric`, `CovariantDerivative`, `Manifold.IsSmoothEmbedding`, `Opens`, `StrongDual`, `EuclideanSpace`, and `Diffeomorph`; `TauCeti` nondegenerate metrics (`TauCeti.Manifold.ContMDiffNondegenerateMetric`), curvature tensors (`CovariantDerivative.curvatureTensor`), covariant tensor derivatives (`CovariantDerivative.derivBilinearTensor`), Frobenius integrability (`TauCeti.IsFrobeniusIntegrableAt`), the Poincaré lemma (`TauCeti.poincareHomotopy`), open tangent equivalences (`TauCeti.Manifold.tangentSpaceOpenEquiv`), and round spheres (`TauCeti.sphereRoundMetric`, `TauCeti.curvatureTensor_sphere`); and `PaperLib` statistical/conjugate/`α`-connections (`PaperLib.Geometry.AffineDifferentialGeometry.ConjugateConnection`: `IsStatisticalConnection`, `conjugateConnection`, `alphaConnection`) and pullback connections (`PaperLib.Geometry.Riemannian.PullbackConnection`: `CovariantDerivative.pullback`).
- **Scope**: Formalizes all definitions and results of Sections 2.1–2.5 and 3.1–3.2 (dually flat structures, affine/dual coordinates, Hesse potentials and Legendre transform, statistical submanifolds and embeddings, Lauritzen's `V × V^*` statistical embeddings, `Theorem 2.2`, `Proposition 2.3`, codimension-1 and codimension-2 equiaffine embeddings `Theorem 1.2`, Gauss–Codazzi–Ricci necessity and equivalence on `TM ⊕ ℝ^r`, and the statistical Bonnet theorem `Theorem 1.1`), along with a concrete realization on the unit round `2`-sphere `S² ⊂ ℝ³`. Three minor typographical discrepancies in `main.tex` are recorded with compiling Lean counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2103_10102/ErrataCounterexamples.lean) and [Formalization Notes](#formalization-notes).

## Source Correspondence

| Paper Reference (`main.tex`) | Mathematical Content | Lean Declaration (`Papers.arxiv_2103_10102`) | Module |
| :--- | :--- | :--- | :--- |
| §2.1 (`117–136`, `(2.1)`) | Statistical structure, dual curvature relation `R_{ijkl} = -R^*_{ijlk}`, `α`-connection duality | `inner_curvatureTensor_eq_neg_conjugate`, `isStatisticalConnection_alphaConnection_and_dual` | [FlatCoordinates.lean](Papers/arxiv_2103_10102/FlatCoordinates.lean) |
| §2.2 (`138–143`) | Flat statistical structures, dual flatness, local Hessian characterization `g = ∇²ψ` | `IsFlatStatisticalStructure`, `IsFlatStatisticalStructure.dual`, `exists_local_hessian_potential`, `isFlatStatisticalStructure_of_local_hessian` | [Defs.lean](Papers/arxiv_2103_10102/Defs.lean), [HessePotential.lean](Papers/arxiv_2103_10102/HessePotential.lean), [FlatCoordinates.lean](Papers/arxiv_2103_10102/FlatCoordinates.lean) |
| §2.2 (`144–159`) | Local affine/dual coordinates `(ξ, η)`, Hesse potentials `(ψ, ψ^*)`, Legendre transform | `exists_local_affine_coordinates_and_hesse_potential` | [HessePotential.lean](Papers/arxiv_2103_10102/HessePotential.lean) |
| §2.3 (`161–168`) | Induced statistical structure on a submanifold and local flat statistical embeddings | `inducedSubmanifoldConnection`, `isStatisticalConnection_inducedSubmanifoldConnection`, `IsStatisticalEmbedding`, `IsLocallyEmbeddableToFlat` | [Connections.lean](Papers/arxiv_2103_10102/Connections.lean), [Defs.lean](Papers/arxiv_2103_10102/Defs.lean) |
| §2.4 (`170–191`, `Definition 2.1`, `(2.2)`) | Lauritzen statistical embeddings `(f, φ) : M → V × V^*` and dualization `(φ, f)` | `IsLauritzenEmbedding`, `IsLauritzenEmbedding.dual`, `IsLocallyLauritzenEmbeddable` | [Defs.lean](Papers/arxiv_2103_10102/Defs.lean) |
| §2.4 `Theorem 2.2` (`195–256`) | Equivalence of local embeddability into an `N`-dim flat statistical manifold and Lauritzen embeddability into `V × V^*` | `isLocallyLauritzenEmbeddable_of_isLocallyEmbeddableToFlat`, `isLocallyEmbeddableToFlat_of_isLocallyLauritzenEmbeddable`, `equivalence` | [LauritzenEquivalence.lean](Papers/arxiv_2103_10102/LauritzenEquivalence.lean) |
| §2.4 `Proposition 2.3` (`258–277`) | Local embeddability of `(g, ∇^{(α)})` into a `2N`-dimensional flat statistical manifold | `alpha` | [LauritzenEquivalence.lean](Papers/arxiv_2103_10102/LauritzenEquivalence.lean) |
| §2.5 `Theorem 1.2` (`282–329`) | Local equiaffine embeddings (`r = 1, 2`) induce local flat statistical embeddings | `IsLocallyCodimOneAffineEmbeddable`, `IsLocallyCodimTwoAffineEmbeddable`, `affine_codim_one`, `affine_codim_two`, `affine` | [Defs.lean](Papers/arxiv_2103_10102/Defs.lean), [AffineEmbedding.lean](Papers/arxiv_2103_10102/AffineEmbedding.lean) |
| §3.1 (`335–455`, `(3.1)`, `(3.2)`, `(3.3)`) | Direct-sum bundle `TM ⊕ ℝ^r`, conjugate connections, curvature equivalence `R_E = 0 ↔ GCR`, dual second Codazzi | `directSumMetric`, `directSumConnection`, `directSumDualConnection`, `directSumMetric_conjugate`, `IsGaussCodazziRicci`, `curvatureTensor_directSumConnection_eq_zero_iff`, `curvatureTensor_directSumDualConnection_eq_zero_iff`, `secondCodazzi_iff_conjugateConnection_derivBilinearTensor` | [DirectSumBundle.lean](Papers/arxiv_2103_10102/DirectSumBundle.lean), [GaussCodazziRicci.lean](Papers/arxiv_2103_10102/GaussCodazziRicci.lean) |
| §3.1 (`338–376`) | Existence of local orthonormal normal frames and Gauss–Codazzi–Ricci necessity for statistical embeddings | `exists_localOrthonormalNormalFrame`, `isGaussCodazziRicci_of_isStatisticalEmbedding`, `isGaussCodazziRicci_of_isStatisticalEmbedding_sub` | [LocalNormalFrame.lean](Papers/arxiv_2103_10102/LocalNormalFrame.lean), [GaussCodazziRicciNecessity.lean](Papers/arxiv_2103_10102/GaussCodazziRicciNecessity.lean) |
| §3.2 `Theorem 1.1` (`456–534`) | Statistical Bonnet theorem (`GCR` implies local embeddability to a flat statistical manifold of dimension `n + r`, generalized to all `r : ℕ`) | `bonnet` | [Bonnet.lean](Papers/arxiv_2103_10102/Bonnet.lean) |
| Realization check | Non-vacuity witness on unit round `2`-sphere `(S², g_round, ∇^{LC})` (`r = 1`) | `sphereRoundMetric_isLocallyEmbeddableToFlat` | [Bonnet.lean](Papers/arxiv_2103_10102/Bonnet.lean) |
| Source discrepancies (`152, 447, 439`) | Lean-verified counterexamples for the three typographical errata in `main.tex` | `erratum1_exp_hesse_potential_counterexample`, `erratum2_firstCodazzi_freeIndex_counterexample`, `erratum3_normalCurvature_index_counterexample` | [ErrataCounterexamples.lean](Papers/arxiv_2103_10102/ErrataCounterexamples.lean), [Formalization Notes](#formalization-notes) |

## Module Architecture

- [OpenRestriction.lean](Papers/arxiv_2103_10102/OpenRestriction.lean): tangent-bundle covariant derivative restrictions to open submanifolds `U : Opens M` and curvature/conjugacy preservation.
- [Connections.lean](Papers/arxiv_2103_10102/Connections.lean): pullback connections, orthogonal tangent projections, induced submanifold statistical connections, and product-bundle connections.
- [Defs.lean](Papers/arxiv_2103_10102/Defs.lean): flat statistical structures, statistical embeddings, Lauritzen embeddings, and codimension-1/2 affine embeddings.
- [FlatBundleFrames.lean](Papers/arxiv_2103_10102/FlatBundleFrames.lean): Frobenius local parallel sections/frames for flat vector-bundle connections, constant pairings, and local closed 1-form primitives.
- [FlatCoordinates.lean](Papers/arxiv_2103_10102/FlatCoordinates.lean): local immersion/diffeomorphism shrinking, open-Hessian flat statistical models `(Ω, ∂²ψ)`, and the local Hessian converse.
- [HessePotential.lean](Papers/arxiv_2103_10102/HessePotential.lean): local affine and dual coordinates `(ξ, η)`, Hesse potentials `(ψ, ψ^*)`, and Legendre transform duality.
- [LauritzenTransport.lean](Papers/arxiv_2103_10102/LauritzenTransport.lean): transport of Lauritzen embeddings across continuous linear equivalences and restriction to nested open subsets.
- [HessianExtension.lean](Papers/arxiv_2103_10102/HessianExtension.lean): local strongly convex Hesse potential extension `ψ' = ψ + C ∑ ρ_a²` along a Lauritzen embedding.
- [LauritzenEquivalence.lean](Papers/arxiv_2103_10102/LauritzenEquivalence.lean): proof of `Theorem 2.2` and `Proposition 2.3`.
- [AffineEmbedding.lean](Papers/arxiv_2103_10102/AffineEmbedding.lean): conormal embeddings and proof of `Theorem 1.2` (`r = 1, 2`).
- [DirectSumBundle.lean](Papers/arxiv_2103_10102/DirectSumBundle.lean): bundle `TM ⊕ ℝ^r`, fiber metric `(3.2)`, conjugate connections `(3.1)`, and `IsGaussCodazziRicci`.
- [GaussCodazziRicci.lean](Papers/arxiv_2103_10102/GaussCodazziRicci.lean): explicit curvature components on `TM ⊕ ℝ^r`, flatness equivalence with `(3.3)`, and alternate dual second Codazzi equation.
- [LocalNormalFrame.lean](Papers/arxiv_2103_10102/LocalNormalFrame.lean): Gram–Schmidt orthonormalization producing smooth local `G`-orthonormal normal frames along statistical embeddings.
- [GaussCodazziRicciNecessity.lean](Papers/arxiv_2103_10102/GaussCodazziRicciNecessity.lean): derivation of `(h, h^*, τ)` and proof that statistical embeddings into flat statistical manifolds satisfy `IsGaussCodazziRicci`.
- [Bonnet.lean](Papers/arxiv_2103_10102/Bonnet.lean): parallel biorthogonal frames, closed 1-forms `θ`, `θ^*`, proof of `Theorem 1.1`, and the round `2`-sphere realization.
- [ErrataCounterexamples.lean](Papers/arxiv_2103_10102/ErrataCounterexamples.lean): compiling Lean 4 counterexamples witnessing the three source discrepancies in `main.tex`.

## Formalization Notes

This document records three minor typographical index and symbol discrepancies identified in Taiji Marugame, *"The Bonnet theorem for statistical manifolds"* (`arXiv:2103.10102v1`, `2021-03-18`, `main.tex`) during formalization. Each discrepancy is localized, does not affect the validity of the paper's main theorems, and has been verified with an explicit compiling Lean 4 counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2103_10102/ErrataCounterexamples.lean) against the formalized definitions in `Papers.arxiv_2103_10102`.

---

### 1. Hesse potential with respect to the dual connection (§2.2, `main.tex:152`)

- **Source text (`arXiv:2103.10102v1`, `main.tex`, lines 148–152)**:
  > The *Legendre transform* of $(\xi^i, \psi)$ is defined by
  > $$\eta_i := \frac{\partial \psi}{\partial \xi^i}, \quad \psi^* := \xi^i \eta_i - \psi.$$
  > Then, $(\eta_1, \dots, \eta_n)$ become affine coordinates for $\nabla^*$, called the *dual coordinates*, and $\psi$ gives a Hesse potential of $g$ with respect to $\nabla^*$.
- **Discrepancy**: The potential $\psi$ appears in place of its Legendre transform $\psi^*$. By the formula immediately following at `main.tex:158`, $g = \frac{\partial^2 \psi^*}{\partial \eta_i \partial \eta_j} d\eta_i \otimes d\eta_j$, so it is $\psi^*$ rather than $\psi$ that gives a Hesse potential of $g$ with respect to $\nabla^*$.
- **Counterexample**: Take the $1$-dimensional Hessian manifold $(U, g, \nabla) = (\mathbb{R}, e^x\,dx^2, \nabla^{\mathrm{flat}})$ with $\psi(x) = e^x$, affine coordinate $\xi(x) = x$, dual coordinate $\eta(x) = \psi'(x) = e^x$, and dual-affine coordinate vector field $Y = \partial/\partial \eta = e^{-x}\,\partial_x$. At $x_0 = 0$, we have $g(Y, Y) = 1$ and $\nabla^*_Y Y = 0$, so the $\nabla^*$-covariant Hessian of $\psi$ evaluates to
  $$(\nabla^*)^2 \psi(Y, Y) = Y(Y(\psi)) - (\nabla^*_Y Y)(\psi) = 0 \neq 1 = g(Y, Y),$$
  whereas for $\psi^*(x) = x e^x - e^x$, we obtain $(\nabla^*)^2 \psi^*(Y, Y) = 1 = g(Y, Y)$. Verified in Lean 4 by `erratum1_exp_hesse_potential_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2103_10102/ErrataCounterexamples.lean)).
- **Formalization resolution**: Formalized using $\psi^*$ in `exists_local_affine_coordinates_and_hesse_potential` ([`HessePotential.lean`](Papers/arxiv_2103_10102/HessePotential.lean)).

---

### 2. First Codazzi equation free index (§3.1, `main.tex:447`, `(3.3)`)

- **Source text (`arXiv:2103.10102v1`, `main.tex`, line 447)**:
  > `\nabla_{[i} h^a_{j]l}-h^b_{k[i}\tau^a_{bj]}=0`
- **Discrepancy**: The index $k$ appears on $h^b_{k[i}$ instead of the free index $l$. From the vanishing of component $(\mathrm{ii})$ of $\boldsymbol{R}_E$ at `main.tex:438` ($-(\nabla_i h^a_{jl} - \nabla_j h^a_{il} + \tau^a_{bi} h^b_{jl} - \tau^a_{bj} h^b_{il})X^l = 0$) and the symmetry $h^b_{jl} = h^b_{lj}$, the first Codazzi equation is
  $$\nabla_{[i} h^a_{j]l} - h^b_{l[i}\tau^a_{bj]} = 0.$$
- **Counterexample**: On $(\mathbb{R}^2, g_{\mathrm{Euc}}, \nabla^{\mathrm{flat}})$ with normal rank $r = 1$, define $h^0 = e^{-x^0} g_{\mathrm{Euc}}$, $h^*_0 = 0$, and $\tau^0{}_0 = dx^0$. Then $\nabla h^0 = -dx^0 \otimes h^0$, $\nabla \tau^0{}_0 = 0$, and $\nabla^{\mathrm{flat}}$ is flat, so all four true Gauss–Codazzi–Ricci equations (`IsGaussCodazziRicci`) hold identically. Evaluating the printed expression $\nabla_{[i} h^0_{j]l} - h^0_{k[i}\tau^0_{0j]}$ at $x_0 = 0$ on $i = l = e_0$ and $j = k = e_1$ yields
  $$\frac{1}{2}\bigl(\nabla_{e_0} h^0_{e_1 e_0} - \nabla_{e_1} h^0_{e_0 e_0} - h^0_{e_1 e_0}\tau^0{}_0(e_1) + h^0_{e_1 e_1}\tau^0{}_0(e_0)\bigr) = \frac{1}{2} \neq 0.$$
  Verified in Lean 4 by `erratum2_firstCodazzi_freeIndex_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2103_10102/ErrataCounterexamples.lean)).
- **Formalization resolution**: Formalized with the free index $l$ in `IsGaussCodazziRicci` ([`DirectSumBundle.lean`](Papers/arxiv_2103_10102/DirectSumBundle.lean)) and `curvatureTensor_directSumConnection_fst_zero` ([`GaussCodazziRicci.lean`](Papers/arxiv_2103_10102/GaussCodazziRicci.lean)).

---

### 3. Normal-component curvature index (§3.1, `main.tex:439`)

- **Source text (`arXiv:2103.10102v1`, `main.tex`, line 439)**:
  > `+\tau^a_{ci}\tau^c_{aj}-\tau^a_{cj}\tau^c_{ai}` in the coefficient of $\lambda^b$ inside component $(\mathrm{ii})$ of $\boldsymbol{R}_E$.
- **Discrepancy**: The second factor in each product carries the index $a$ instead of the free index $b$. Matching the surrounding terms $\nabla_i \tau^a_{bj} - \nabla_j \tau^a_{bi} - h^a_{il} h^*_{bj}{}^l + h^a_{jl} h^*_{bi}{}^l$ on line 439 and the resulting Ricci equation `(3.3)` at line 449, the expression should read
  $$+\tau^a_{ci}\tau^c_{bj}-\tau^a_{cj}\tau^c_{bi}.$$
- **Counterexample**: On $(\mathbb{R}^2, g_{\mathrm{Euc}}, \nabla^{\mathrm{flat}})$ with normal rank $r = 2$, set $h = h^* = 0$, $\tau^0{}_1 = dx^0$, $\tau^1{}_0 = dx^1$, and $\tau^0{}_0 = \tau^1{}_1 = 0$. At $x_0 = 0$ with $i = e_0$, $j = e_1$, and $\lambda = (0, 1)$, the true normal component of $\boldsymbol{R}_E(e_0, e_1)(0, \lambda)$ for $a = 0$ (`curvatureTensor_directSumConnection_zero_snd`) equals $0$, whereas the printed expression in line 439 with index $a = 0$ in place of $b = 1$ evaluates to $\tau^0{}_{1,0}\tau^1{}_{0,1} - \tau^0{}_{1,1}\tau^1{}_{0,0} = 1 \neq 0$. Verified in Lean 4 by `erratum3_normalCurvature_index_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2103_10102/ErrataCounterexamples.lean)).
- **Formalization resolution**: Formalized with the free index $b$ in `curvatureTensor_directSumConnection_zero_snd` ([`GaussCodazziRicci.lean`](Papers/arxiv_2103_10102/GaussCodazziRicci.lean)).
