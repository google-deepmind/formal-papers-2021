# Formalization of *The generalized Ermakov conservative system: A discussion* (`arXiv:2109.06276v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every mathematical definition, construction, equation, theorem, literature
comparison, and orbit quadrature in `arXiv:2109.06276v1` by Antonios Mitsopoulos and Michael
Tsamparlis.

## Formalization Notes

- **Paper**: Antonios Mitsopoulos and Michael Tsamparlis, *"The generalized Ermakov conservative system: A discussion"*, `arXiv:2109.06276v1` (*Eur. Phys. J. Plus* 136, 933 (2021), DOI: `10.1140/epjp/s13360-021-01946-3`).

None.

## Source & Attribution

- **Title**: *The generalized Ermakov conservative system: A discussion*
- **Author(s)**: Antonios Mitsopoulos, Michael Tsamparlis
- **Copyright**: Copyright © 2021 Antonios Mitsopoulos, Michael Tsamparlis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.06276 (`arXiv:2109.06276v1`); DOI: https://doi.org/10.1140/epjp/s13360-021-01946-3; Eur. Phys. J. Plus 136, 933 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version formalized**: `arXiv:2109.06276v1` (*Eur. Phys. J. Plus* **136**, 933 (2021), DOI `10.1140/epjp/s13360-021-01946-3`).
- **Mathematical scope**: Covers Sections 2–4 in full, including the `(f, g)` and `(F, G)` generalized Ermakov systems and Leach's coordinate-time autonomization (Section 2), the conservative integrable subfamily `V(X, Y) = N(Y / X) / X ^ 2` and harmonic-oscillator / Lewis-invariant specialization (Section 3), the Riemannian point Noether theorem for autonomous conservative systems on smooth Riemannian manifolds (Section 4, Theorem 1), classification of the 4d homothetic Lie algebra of the Euclidean plane and derivation of the homothetic first integrals `H, I₂, I₃`, superintegrability, and the Govinder–Leach (1994) syzygy (Subsections 4.1–4.2), gradient Killing symmetries `b₁ ∂_X + b₂ ∂_Y` and polar-coordinate comparisons with Naz (2020) (Subsection 4.3), rotational angular momentum, and explicit polar orbit integration `r(T) ^ 2` and `arctan` angular quadrature together with the `artanh` vs `arctan` comparison for Table 3 of Naz (2020) (Subsection 4.3).
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map

- `Papers/arxiv_2109_06276/GeneralizedErmakov.lean` (`Papers.arxiv_2109_06276.GeneralizedErmakov`) — Sections 2 and 3: `(f, g)` and `(F, G)` 2d generalized Ermakov equations, antiderivative and definite-integral forms of `I₀`, Leach amplitude-time transformation via `ODE.IsHillLinearSolOn`, non-conservativeness of general `(F, G)` systems, integrable potential `V₂₁` and integral `I₁₁`, conservative potential `V(X, Y) = N(Y / X) / X ^ 2` and Hamiltonian `H`, original-coordinate conservative system, and specialization `N(u) = u ^ (-2) / 2` to the 1d oscillator, auxiliary Pinney equation `ODE.IsErmakovSolOn`, and Lewis invariant.
- `Papers/arxiv_2109_06276/PointNoether.lean` (`Papers.arxiv_2109_06276.PointNoether`) — Section 4, Theorem 1: autonomous conservative dynamical systems on smooth finite-dimensional Riemannian manifolds (`RiemannianBundle`, `leviCivitaConnection`, `accelerationWithin`, `mgradient`), chart Christoffel-symbol and flat model-space bridges, first-prolongation point Noether symmetries, general Riemannian Noether conservation, Cases 1–3 for `∂_t`, Killing/homothetic fields, and gradient Killing/homothetic fields, and a curved-manifold great-circle geodesic benchmark on `S²`.
- `Papers/arxiv_2109_06276/HomotheticIntegrals.lean` (`Papers.arxiv_2109_06276.HomotheticIntegrals`) — Section 3 converse potential characterization and Subsections 4.1–4.2: exhaustiveness of `N(Y / X) / X ^ 2 + c₀` among conservative autonomous 2d Ermakov potentials, complete classification of Killing and homothetic vector fields on `EuclideanSpace ℝ (Fin 2)`, point Noether symmetries and conserved integrals `H, I₂, I₃`, functional independence of `(I₀, H, I₂)` via explicit `3 × 3` Jacobian minor determinant, and the Govinder–Leach (1994) syzygy `I₃ = (I₂ ^ 2 + 2 I₀) / (4 H)`.
- `Papers/arxiv_2109_06276/GradientKilling.lean` (`Papers.arxiv_2109_06276.GradientKilling`) — Subsection 4.3: gradient Killing fields `b₁ ∂_X + b₂ ∂_Y`, two-way PDE/ODE characterization of `V₁ = k / (b₁ Y - b₂ X) ^ 2`, Case 2 and Case 3 Noether symmetries and conserved integrals `I₂₁, I₃₁`, polar metric `diag(1, r ^ 2)` and generalized momenta `(r', r ^ 2 θ')`, and specializations to `(b₁, b₂) = (0, 1)` and `(1, 0)` matching Naz (2020).
- `Papers/arxiv_2109_06276/PolarIntegration.lean` (`Papers.arxiv_2109_06276.PolarIntegration`) — Subsection 4.3: non-gradient rotation Killing symmetry `Y ∂_X - X ∂_Y` and rotational invariance characterization, polar representations of `V, I₀, H, I₂`, explicit radial law `r(T) ^ 2` and signed `arctan` angular quadrature, proof that the `artanh` candidate in Table 3 of Naz (2020) fails to differentiate to `√2 / r(T) ^ 2`, and a joint nonlinear Pinney–Ermakov trajectory benchmark.
