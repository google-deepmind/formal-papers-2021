# An Upper Bound for the First Positive Eigenvalue of the Kohn Laplacian on Reinhardt Real Hypersurfaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records two minor typographical/proof-step discrepancies observed in the compiled source `main.tex` (`arXiv:2110.06704v1`) together with compiling counterexamples and amended statements in `Papers/arxiv_2110_06704/Errata.lean`.

### 1. Circle hypersurface defining equation (`main.tex:152`, Theorem 1.2 / `thm:1`)

- **Compiled statement (`arXiv:2110.06704v1`, `main.tex:152`)**:
  > Equality occurs if and only if $\gamma$ is a circle, namely, if and only if
  > $$M := \left\{(\log a|z|)^2 + (\log b|z|)^2 = \frac{\ell^2}{4\pi^2}\right\}$$
  > for some $a, b > 0$.
- **Note**: The second logarithmic term repeats $|z|$ instead of $|w|$. Whenever nonempty, the literal defining set is invariant in the $w$-coordinate and therefore unbounded and non-compact, whereas any closed Reinhardt hypersurface $M = \mathrm{reinhardtHypersurface}\,\gamma$ is compact and nonempty (`isCompact_reinhardtHypersurface`, `nonempty_reinhardtHypersurface`).
- **Counterexample (`Papers/arxiv_2110_06704/Errata.lean`)**:
  - `literalThm1Set_not_bounded` and `literalThm1Set_not_compact` prove that whenever `literalThm1Set a b ell` is nonempty, it is unbounded and not compact (and similarly for `literalThm1SetUnconstrained`).
  - `reinhardtHypersurface_ne_literalThm1Set` proves `reinhardtHypersurface γ ≠ literalThm1Set a b γ.ell` for every generating curve `γ` and every `a, b : ℝ`.
  - `circleGeneratingCurve_one_erratum_witness` instantiates these facts on the concrete unit circle `GeneratingCurve.circleGeneratingCurve 1 one_pos` (`ell = 2π`), explicitly exhibiting `((Real.exp (1 / Real.sqrt 2) : ℂ), w) ∈ literalThm1Set 1 1 γ.ell` for every `w ≠ 0`.
- **Formalized statement**: Replacing the second `|z|` by `|w|` gives `{p : ℂ × ℂ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (Real.log (a * ‖p.1‖)) ^ 2 + (Real.log (b * ‖p.2‖)) ^ 2 = γ.ell ^ 2 / (4 * Real.pi ^ 2)}`, which characterizes circular generating curves in `reinhardtHypersurface_circle_iff` (`ReinhardtHypersurface.lean`) and `firstPosEigenvalue_eq_iff_log_equation` (`FirstEigenvalueBound.lean`).

### 2. Intermediate sector-inclusion step in Lemma 4.2 (`main.tex:493`, proof of `lem:tridiag_matrix`)

- **Compiled proof step (`arXiv:2110.06704v1`, `main.tex:493`)**:
  In the proof of Lemma 4.2 (`lem:tridiag_matrix`), after defining $T := \{z \in \mathbb{C} \mid -\infty < \mathrm{Re}(z) < \mu,\ |\mathrm{Im}(z)| < \delta(1 - \mu^{-1}\mathrm{Re}(z))\}$, $\mu = \min_k \delta_k$, and $\theta_k \in (0, \pi/2)$ with $\tan \theta_k = \delta / \delta_k$, the first bullet claims:
  > The image of $T$ under the map $z \mapsto \delta_k - z$ is contained in the sector $S(\theta_k)$.
- **Note**: The map $z \mapsto \delta_k - z$ indeed maps $T \cap \{z \mid \mathrm{Re}(z) \ge 0\}$ into $S(\theta_k)$, because for $\mathrm{Re}(z) \ge 0$ one has $1 - \mu^{-1}\mathrm{Re}(z) \le 1 - \delta_k^{-1}\mathrm{Re}(z) = \delta_k^{-1}(\delta_k - \mathrm{Re}(z))$. However, when $\delta_k > \mu$ and $\mathrm{Re}(z) < 0$, the opposite inequality holds ($1 - \mu^{-1}\mathrm{Re}(z) > 1 - \delta_k^{-1}\mathrm{Re}(z)$), so points $z \in T$ with $\mathrm{Re}(z) < 0$ can satisfy $|\mathrm{Im}(\delta_k - z)| \ge (\delta / \delta_k)\mathrm{Re}(\delta_k - z)$ and fall outside $S(\theta_k)$.
- **Counterexample (`Papers/arxiv_2110_06704/Errata.lean` and `Papers/arxiv_2110_06704/InceJacobiSpectrum.lean`)**:
  - `tridiag_sector_map_strict_counterexample` constructs the strictly non-diagonal $2 \times 2$ real tridiagonal matrix with `diag = ![1, 4]`, `sup = ![1]`, `sub = ![-1]` (`sup 0 * sub 0 = -1 < 0`), `μ = 1`, `δ = 4/5 ≤ (π/2)(1 + 1/4)⁻¹`, and `z = -4 + 3i ∈ openSectorRegion 1 (4 / 5)`, proving `((diag 1 : ℂ) - z) ∉ openSectorAngle (Real.arctan (((4 : ℝ) / 5) / diag 1))`.
  - `tridiag_sector_map_counterexample_of_re_neg` proves this failure generically whenever `μ < diag k` and `x < 0`.
- **Amended statement & status of Lemma 4.2**:
  - `tridiag_sector_map_of_re_nonneg` (`InceJacobiSpectrum.lean`) and `tridiag_sector_map_repaired_angle` (`Errata.lean`) prove the sharp repaired inclusion under the additional hypothesis `0 ≤ z.re`.
  - Moreover, the conclusion of Lemma 4.2 itself remains **unconditionally true** as stated (`tridiag_no_eigenvalue_in_sector` in `InceJacobiSpectrum.lean`, verified on the counterexample matrix in `tridiag_strict_example_lemma_holds`), proved directly via block splitting at vanishing off-diagonal products and positive diagonal symmetrization weights (`re_eigenvalue_ge_min_diag`, giving $\mathrm{Re}(z) \ge \mu$).

## Source & Attribution

- **Title**: *An upper bound for the first positive eigenvalue of the Kohn Laplacian on Reinhardt real hypersurfaces*
- **Author(s)**: Gian Maria Dall'Ara, Duong Ngoc Son
- **Copyright**: Copyright © 2022 Gian Maria Dall'Ara, Duong Ngoc Son (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.06704 (`arXiv:2110.06704v1`); DOI: https://doi.org/10.1090/proc/16077; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This package formalizes **100%** of the compiled mathematical definitions, propositions, lemmas, theorems, and proof arguments in `main.tex` (`arXiv:2110.06704v1`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. All declarations live strictly inside `namespace Papers.arxiv_2110_06704`.

Specifically, the formalization covers:
1. **Reinhardt hypersurfaces and CR geometry (Sections 1–2)**: closed strictly convex generating curves `γ(s) = (ξ(s), η(s))`, Hopf's Umlaufsatz (`∫₀^ℓ κ(s) ds = 2π`), freeness of the `𝕋²`-action (`M = M* ≃ (ℝ/ℓℤ) × 𝕋²`), smooth embedded 3-submanifold structure in `ℂ²`, the normalized pseudohermitian contact form `θ = η' dx - ξ' dy`, volume `8π³`, Tanaka–Webster connection/torsion/curvature equations, and Webster scalar curvature average `∫_M R θ ∧ dθ = 2π² ∫₀^ℓ κ² ds`.
2. **Kohn Laplacian, Fourier reduction, and self-adjointness (Section 2)**: orthogonal Fourier decomposition `L²(M, dV) = ⊕_{m,l ∈ ℤ} H_{m,l}`, Proposition 2.1 (`□_b` reducing on `H_{m,l}` to `B_{m,l} = (2κ)⁻¹ (-d²/ds² + V_{m,l})`, holomorphic monomial CR kernel `z^m w^l`), Sobolev regularity and essential self-adjointness of `B_{m,l}` and `□_b`, uniform positive spectral gap `(2 ℓ² κ_max)⁻¹ ≤ λ₁(B_{m,l})` and cofinite divergence `λ₁(B_{m,l}) → +∞`, discrete finite-multiplicity spectrum of `□_b` with `0` isolated in `spectrum ℂ (□_b)`, existence/attainment of `firstPosEigenvalue γ`, and Observations 1–2 / `(2.11)`.
3. **Zero-mode variational bound and circle rigidity (Section 3)**: `W^{1,2}(ℝ/ℓℤ, ℝ)` variational formula for `λ₁(B_{0,0})`, Frenet tangent test functions `(p, q)`, and Proposition 3.1 (`λ₁(B_{0,0}) ≤ (4π)⁻¹ ∫₀^ℓ κ² ds`, with equality iff `κ` is constant, iff `γ` is a circle of radius `(2λ₁)⁻¹`).
4. **Circular model and Ince Jacobi matrix spectrum (Section 4)**: reduction of `B_{m,l}` on circular generating curves to the Whittaker–Hill and Ince equations, Fourier parity coexistence between odd and even periodic eigenfunctions, shifted compact resolvent convergence of `ℐ_N(a)` to `ℐ(a)` (Lemma 4.1), tridiagonal sector avoidance (Lemma 4.2), `λ₁(□_b) = c / 2` on circles of curvature `c`, Theorem 1.2 (`e:13`), all equality equivalences (including the repaired logarithmic circle equation), and the Webster scalar curvature average upper bound.

Two minor typographical discrepancies in `arXiv:2110.06704v1` (`main.tex:152` and `main.tex:493`) are documented with compiling genuine-carrier counterexamples and adjusted formulations in `## Formalization Notes` and `Papers/arxiv_2110_06704/Errata.lean`.

## Module Map

- `Papers/arxiv_2110_06704.lean`: root public export module.
- `Papers/arxiv_2110_06704/ReinhardtHypersurface.lean`: `GeneratingCurve`, Hopf Umlaufsatz, `reinhardtHypersurface`, `HasClosedGeneratingCurve`, circle characterization, contact forms, volume, and Webster scalar curvature.
- `Papers/arxiv_2110_06704/KohnLaplacian.lean`: weighted `L²` spaces, `Z1Op`, `Z1BarOp`, `kohnLaplacian`, `modeSchrodinger`, Proposition 2.1, integration by parts, and Fourier decomposition.
- `Papers/arxiv_2110_06704/ModeSchrodingerSobolev.lean`: `modeSchrodingerMinOp`, `modeSchrodingerOp`, Sobolev bootstrap, essential self-adjointness, and compact resolvent.
- `Papers/arxiv_2110_06704/ModeSchrodingerSpectrum.lean`: smooth eigenfunction regularity, 1D kernel `expW`, monotone spectral enumeration `modeSchrodingerEigval`, `modeSchrodingerHilbertBasis`, and Rayleigh–Ritz lemmas.
- `Papers/arxiv_2110_06704/KohnOperator.lean`: `C^∞` embedded 3-submanifold structure, Tanaka–Webster structure equations, holomorphic monomial CR kernel, essential self-adjointness of `kohnLaplacianOp`, and `kohnHilbertBasis`.
- `Papers/arxiv_2110_06704/ModeSpectralGap.lean`: Gauss tangent angle lift, uniform positive spectral gap for `λ₁(B_{m,l})`, cofinite divergence `λ₁(B_{m,l}) → +∞`, and joint sublevel finiteness.
- `Papers/arxiv_2110_06704/KohnSpectrum.lean`: spectrum characterization of `□_b`, finite multiplicity and discreteness of positive eigenvalues, isolation of `0`, `firstPosEigenvalue`, and Observations 1–2 / `(2.11)`.
- `Papers/arxiv_2110_06704/ZeroModeBound.lean`: Section 3 `W^{1,2}` variational characterization, Frenet test functions, Proposition 3.1, and circle rigidity.
- `Papers/arxiv_2110_06704/InceJacobiSpectrum.lean`: Lemma 4.2 tridiagonal sector avoidance, Lemma 4.1 Ince Jacobi eigenvalue convergence, and `Re(E) ≥ 1`.
- `Papers/arxiv_2110_06704/WhittakerHill.lean`: Section 4 Whittaker–Hill and Ince reduction, Fourier parity coexistence, and `λ ≥ c / 2` across all modes on circles.
- `Papers/arxiv_2110_06704/FirstEigenvalueBound.lean`: circular spectrum `λ₁(□_b) = c / 2`, Theorem 1.2 (`thm:1`, `e:13`), equality characterizations, Webster scalar curvature average bound, and intended-domain witnesses.
- `Papers/arxiv_2110_06704/Errata.lean`: compiling counterexamples and adjusted formulations for `main.tex:152` and `main.tex:493`.
