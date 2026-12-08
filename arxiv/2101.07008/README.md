# Hardy and Rellich Inequalities with Bessel Pairs (`arXiv:2101.07008`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and formalization adjustments identified during the Lean 4 formalization of Michael Ruzhansky and Bolys Sabitbek, *"Hardy and Rellich inequalities with Bessel pairs"* (`arXiv:2101.07008`, `main.tex`), together with compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2101_07008/ErrataCounterexamples.lean) and the sharp formulations proved in the main modules.

---

### 1. Domain Separation `r₀ < d(x)` in Section 2 (Theorem 2.2 and Corollary 2.5)

- **Source location**: `arXiv:2101.07008` (`main.tex`), Section 2, Theorem 2.2 ((2.9)–(2.10), lines 296–308) and Corollary 2.5 (`Ω = ℝ^n`, lines 401–413).
- **Note**: Theorem 2.2 requires the Agarwal–Bohner–Li integral condition (2.10) to hold `"for some r₀ > 0"` on `[r₀, ∞)`, without specifying any relation between `r₀` and the values of the quasi-norm `d(x)` on `Ω`. Similarly, Corollary 2.5 takes `Ω = ℝ^n` while assuming (2.10) only on `[r₀, ∞)` for some `r₀ > 0`. Since the Agarwal–Bohner–Li existence theorem (Theorem 2.1, lines 280–294) produces a positive solution `y(r)` to the radial ODE only on `[r₀, ∞)`, the inequality on `Ω` cannot hold in general when `d(x)` takes values below `r₀` (in particular near `0 ∈ ℝ^n`), where `H(d(x))` may be arbitrarily large while `W(d(x)) = 1`.
- **Counterexample**: `Papers.arxiv_2101_07008.erratum_main_thm_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2101_07008/ErrataCounterexamples.lean) constructs on `EuclideanSpace ℝ (Fin 3)` (`p = 2`, `Q = 3`, `A = I_3`, `d(x) = ‖x‖`, `Ω = Metric.ball 0 1`) smooth strictly positive radial weights `W(r) = 1` and `H(r) = M / (1 + r^4)`, a threshold `r₀ > 0` satisfying (2.9)–(2.10), and a smooth compactly supported test function `u : 𝓓^{1}(Ω, ℂ)` for which
  $$\int_{\Omega} W(\lVert x \rVert) \lvert \nabla u(x) \rvert^2 \, dx < \int_{\Omega} H(\lVert x \rVert) \lvert u(x) \rvert^2 \, dx.$$
- **Formalized statement**: `hardy_bessel` in [`HardyBessel.lean`](Papers/arxiv_2101_07008/HardyBessel.lean) (and its subelliptic corollaries in [`SubellipticExamples.lean`](Papers/arxiv_2101_07008/SubellipticExamples.lean) and [`SubellipticGroups.lean`](Papers/arxiv_2101_07008/SubellipticGroups.lean)) imposes `∀ x ∈ Ω, r₀ < d(x)` (and `hardy_bessel_Ici_of_lt` covers `∀ x ∈ Ω, r₀ ≤ d(x)` when the integral hypotheses hold on `[r₀', ∞)` for some `0 < r₀' < r₀`).

---

### 2. Equality Case of the First-Order Picone Identity (Lemma 2.4)

- **Source location**: `arXiv:2101.07008` (`main.tex`), Section 2, Lemma 2.4 (line 331).
- **Note**: Lemma 2.4 is stated for complex-valued functions `u` differentiable `a.e.` in `Ω` and asserts that `L(u, v) = 0` `a.e.` in `Ω` if and only if `u ≥ 0` and `u = c v` `a.e.` in `Ω` for some constant `c` in each connected component of `Ω`. Two edge cases arise:
  1. When `u = c v` with `v > 0` and a complex (or negative real) constant `c ∈ ℂ \ [0, ∞)` (for instance `u = i v` or `u = -v`), we have `|u| = |c| v` and `|∇u|_A = |c| |∇v|_A = |∇|u||_A`, so `L(u, v) = R(u, v) = 0` everywhere even though `u ≥ 0` fails.
  2. When `u` is only assumed differentiable `a.e.` rather than `C^1` (or Sobolev `W^{1,p}_{loc}`), locally constant jump functions such as `u(x) = 1_{x_1 > 0} v(x) + 2 · 1_{x_1 ≤ 0} v(x)` on the connected ball `B(0, 1)` are differentiable `a.e.` and satisfy `L(u, v) = 0` `a.e.`, without being a single constant multiple of `v` `a.e.`.
- **Counterexamples**:
  - `Papers.arxiv_2101_07008.erratum_picone_nonneg_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2101_07008/ErrataCounterexamples.lean) verifies on `EuclideanSpace ℝ (Fin 3)` with `A = I_3`, `p = 2`, `v(x) = 1`, and `u(x) = i` that `L(u, v) = R(u, v) = 0` everywhere while `(u x).im ≠ 0`.
  - `Papers.arxiv_2101_07008.erratum_picone_ae_diff_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2101_07008/ErrataCounterexamples.lean) constructs the step function `u(x) = if 0 < x_0 then 1 else 2` on the connected ball `Metric.ball 0 1 ⊂ ℝ^3`, showing that `u` is differentiable `a.e.` with `L(u, v) = 0` `a.e.`, yet no `c : ℂ` satisfies `u = c v` `a.e.`.
- **Formalized statement**: `piconeFirstR_eq_zero_iff` in [`FirstOrderPicone.lean`](Papers/arxiv_2101_07008/FirstOrderPicone.lean) assumes `u, v` are `C^1` on a connected open set `Ω` with `v > 0` and `A(x)` positive definite on `Ω`, proving that `piconeFirstR A p u v x = 0` for all `x ∈ Ω` if and only if `∃ c : ℂ, ∀ x ∈ Ω, u x = c * (v x : ℂ)`.

---

### 3. Baouendi–Grushin Matrix `A(x)` and Gauge Scaling (Corollary 2.7)

- **Source location**: `arXiv:2101.07008` (`main.tex`), Section 2, equations on lines 454–469 and Corollary 2.7 (lines 470–482).
- **Note**: On lines 454–457, the preprint prints
  $$A(x) = \begin{pmatrix} I_k & 0 \\ 0 & \gamma \lvert \xi \rvert^{\gamma} I_l \end{pmatrix}$$
  while defining the horizontal gradient $\nabla_\gamma = (\nabla_\xi, \gamma |\xi|^\gamma \nabla_\zeta)$, whose squared norm $|\nabla_\gamma f|^2 = |\nabla_\xi f|^2 + \gamma^2 |\xi|^{2\gamma} |\nabla_\zeta f|^2$ corresponds instead to the diagonal block $\gamma^2 |\xi|^{2\gamma} I_l$. Furthermore, with $\nabla_\gamma = (\nabla_\xi, \gamma |\xi|^\gamma \nabla_\zeta)$ and $d_\gamma(x) = (|\xi|^{2\gamma} + |\zeta|^2)^{1/(2\gamma)}$ (line 461), differentiating $|\xi|^{2\gamma}$ produces $\nabla_\xi d_\gamma = d_\gamma^{1 - 2\gamma} |\xi|^{2\gamma - 2} \xi$ (with squared norm $d_\gamma^{2 - 4\gamma} |\xi|^{4\gamma - 2}$ rather than $d_\gamma^{2 - 4\gamma} |\xi|^{4\gamma}$), and differentiating $|\zeta|^2$ produces $\gamma |\xi|^\gamma \nabla_\zeta d_\gamma = |\xi|^\gamma d_\gamma^{1 - 2\gamma} \zeta$; thus $|\nabla_\gamma d_\gamma|^2(x) = d_\gamma^{2 - 4\gamma} (|\xi|^{4\gamma - 2} + |\xi|^{2\gamma} |\zeta|^2)$, which differs from $|\xi|^{2\gamma} d_\gamma^{-2\gamma}(x) = d_\gamma^{2 - 4\gamma} (|\xi|^{4\gamma} + |\xi|^{2\gamma} |\zeta|^2)$ in general (for instance, even at $\gamma = 1$ with $(\xi, \zeta) = (1, 1)$, $|\nabla_1 d_1|^2(1, 1) = 1 \neq 1/2 = |\xi|^2 d_1^{-2}(1, 1)$). The standard homogeneous dilation scaling for $\nabla_\gamma = (\nabla_\xi, (\gamma + 1)|\xi|^\gamma \nabla_\zeta)$ uses $d_\gamma(x) = (|\xi|^{2(\gamma+1)} + |\zeta|^2)^{1/(2(\gamma+1))}$.
- **Counterexamples**:
  - `Papers.arxiv_2101_07008.erratum_bg_matrix_mismatch` in [`ErrataCounterexamples.lean`](Papers/arxiv_2101_07008/ErrataCounterexamples.lean) evaluates both expressions for `k = 1, l = 1, γ = 2` at `x = (1, 1)` and `f(x) = x_1`, showing that the printed matrix quadratic form gives `2` whereas $|\nabla_\gamma f|^2$ gives `4`.
  - `Papers.arxiv_2101_07008.erratum_bg_psi_mismatch` in [`ErrataCounterexamples.lean`](Papers/arxiv_2101_07008/ErrataCounterexamples.lean) evaluates $|\nabla_2 d_2|^2(2, 1) = 80 \cdot 17^{-3/2} \neq 16/17 = |\xi|^4 d_2^{-4}(2, 1)$.
- **Formalized statement**: `baouendiGrushinMatrix`, `baouendiGrushinGauge`, `baouendiGrushinGauge_psi`, and `hardy_bessel_baouendiGrushin` in [`SubellipticExamples.lean`](Papers/arxiv_2101_07008/SubellipticExamples.lean) use the standard `(γ + 1)`-scaled Baouendi–Grushin matrix `diag(I_k, (γ + 1)^2 |ξ|^{2γ} I_l)` and gauge `d_γ(x) = (|ξ|^{2(γ+1)} + |ζ|^2)^{1/(2(γ+1))}`, for which $|\nabla_\gamma d_\gamma|^2(x) = |\xi|^{2\gamma} d_\gamma^{-2\gamma}(x)$ holds identically for all `γ > 0`.

---

### 4. Euclidean Dimension Bound `3 ≤ n` (Corollary 2.5)

- **Source location**: `arXiv:2101.07008` (`main.tex`), Section 2, Corollary 2.5 (lines 401–413).
- **Note**: Corollary 2.5 specializes Theorem 2.2 to `p = 2` and `Q = n` on Euclidean space `ℝ^n` without explicitly stating `n ≥ 3`, whereas Theorem 2.2 requires `p < Q` (so `2 < n`).
- **Formalized statement**: `hardy_bessel_euclidean` in [`SubellipticExamples.lean`](Papers/arxiv_2101_07008/SubellipticExamples.lean) adds the explicit dimension hypothesis `hn : 3 ≤ n` alongside `hr₀_dom : ∀ x ∈ Ω, r₀ < ‖x‖`.

---

### 5. Dimension Bound `2 < Q` in Subelliptic Corollaries (Corollaries 2.7–2.9)

- **Source location**: `arXiv:2101.07008` (`main.tex`), Section 2, Corollary 2.7 (lines 470–482), Corollary 2.8 (lines 504–516), and Corollary 2.9 (lines 541–553).
- **Note**: Applying Theorem 2.2 with `p = 2` requires `2 < Q` for the homogeneous dimension `Q` (while `hardy_bessel_baouendiGrushin` holds across the singular hyperplane `{ξ = 0}` on any open set `Ω ⊆ {x | r₀ < d_γ(x)}` for all `γ > 0`, using coordinate-wise cutoff integration by parts across `{ξ = 0}` in [`BaouendiGrushinRegularity.lean`](Papers/arxiv_2101_07008/BaouendiGrushinRegularity.lean)).
- **Formalized statement**: `hardy_bessel_baouendiGrushin` in [`SubellipticExamples.lean`](Papers/arxiv_2101_07008/SubellipticExamples.lean) adds `hQ : 2 < k + (γ + 1) * l` and `hr₀_dom : ∀ x ∈ Ω, r₀ < baouendiGrushinGauge k l γ x` without assuming `0 < |ξ|^2`; `hardy_bessel_engel` and `hardy_bessel_cartan` in [`SubellipticGroups.lean`](Papers/arxiv_2101_07008/SubellipticGroups.lean) explicitly include `hQ : 2 < Q` alongside `r₀ < d(x)`.

---

### 6. `|Δ |u||^p` / `‖Δ u‖^p` Formulations and `C^2` Flux Regularity in Section 3 (Theorem 3.1, Corollary 3.2, and Corollary 3.4)

- **Source location**: `arXiv:2101.07008` (`main.tex`), Section 3, Theorem 3.1 (lines 559–569), Corollary 3.2 (lines 571–580), and Corollary 3.4 (lines 634–639).
- **Note**: Theorem 3.1 assumes `W ∈ C^2(Ω)` and `v ∈ C^2(Ω)` while applying `Δ` to `W |Δ v|^{p-2} Δ v`, and Theorem 3.1, Corollary 3.2, and Corollary 3.4 state `|Δ |u||^p` (or `|Δ |u||^2`) on the left-hand side for complex-valued `u ∈ C^2_0(Ω)`. While `W |Δ v|^{p-2} Δ v` need not be `C^2` when `Δ v` is only `C^0`, and `|u|` need not be `C^2` at zeros of `u` (with `|Δ |u||^p` potentially having infinite integral when `p ≥ 2` and `{u = 0}` has codimension `2`), the literal `|Δ |u||^p` / `|Δ |u||^2` inequalities hold unconditionally for all `u ∈ C^2_0(Ω)` as extended nonnegative Lebesgue integrals (`∫⁻`), and as Bochner integrals (`∫`) whenever the right-hand side is integrable.
- **Formalized statement**: In [`RellichBessel.lean`](Papers/arxiv_2101_07008/RellichBessel.lean), Theorem 3.1 and Corollary 3.2 add the flux regularity hypothesis `hq_cd : ContDiffOn ℝ 2 (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) Ω` (respectively `ContDiffOn ℝ 2 (fun y ↦ W y * Δ v y) Ω`). Using smooth `ε`-regularization `regMod ε u = √(‖u‖² + ε²)` and the pointwise bound `-|Δ |u|| ≤ Δ (regMod ε u)` (`piconeSecondRegAbs_ge` in [`SecondOrderPicone.lean`](Papers/arxiv_2101_07008/SecondOrderPicone.lean)), `rellich_bessel_lintegral`, `rellich_bessel_sq_lintegral`, and `rellich_classical_lintegral` prove the literal `|Δ |u||^p` / `|Δ |u||^2` inequalities unconditionally for all `u : 𝓓^{2}(Ω, ℂ)` via `∫⁻`. Their Bochner-integral companions `rellich_bessel_abs_of_integrableOn`, `rellich_bessel_sq_abs_of_integrableOn`, and `rellich_classical_abs_of_integrable` require only integrability of the right-hand side (subsuming the `C^2`-modulus variants `rellich_bessel_abs`, `rellich_bessel_sq_abs`, and `rellich_classical_abs`), while `rellich_bessel`, `rellich_bessel_sq`, and `rellich_classical` establish the unconditional Bochner-integral `‖Δ u‖^p` / `‖Δ u‖^2` forms.

---

### 7. `C^2` Regularity and Nonvanishing Guards in the Second-Order Picone Identity (Lemma 3.3)

- **Source location**: `arXiv:2101.07008` (`main.tex`), Section 3, Lemma 3.3 (lines 581–617).
- **Note**: Lemma 3.3 states `L_1(u, v) = R_1(u, v) ≥ 0` for `u, v` twice differentiable `a.e.` without excluding `{u = 0}`. At points where `u x = 0`, `‖u‖` need not be twice differentiable and `‖u‖^{p-2}` is singular for `1 < p < 2`.
- **Formalized statement**: `piconeSecondR_eq_piconeSecondL` and `piconeSecondR_nonneg` in [`SecondOrderPicone.lean`](Papers/arxiv_2101_07008/SecondOrderPicone.lean) require `ContDiffAt ℝ 2 u x`, `ContDiffAt ℝ 2 v x`, and `u x ≠ 0`, while `piconeSecondRegR_ge` and `piconeSecondRegAbs_ge` provide the everywhere-valid `ε`-regularized lower bounds without `u x ≠ 0`.

## Source & Attribution

- **Title**: *Hardy and Rellich inequalities with Bessel pairs*
- **Author(s)**: Michael Ruzhansky, Bolys Sabitbek
- **Copyright**: Copyright © 2021 Michael Ruzhansky, Bolys Sabitbek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07008 (`arXiv:2101.07008v1`); DOI: https://doi.org/10.1017/S0013091524000051; Proceedings of the Edinburgh Mathematical Society 68 (2025) 825-842
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Michael Ruzhansky and Bolys Sabitbek, *"Hardy and Rellich inequalities with Bessel pairs"* (`arXiv:2101.07008`, *Proc. Edinb. Math. Soc.* **68** (2025), 825–842).

All mathematical objects—open domains `TopologicalSpace.Opens`, compactly supported test functions `𝓓^{k}(Ω, ℂ)` and `𝓓^{k}(Ω, ℝ)`, symmetric positive semidefinite matrix fields `Matrix (Fin n) (Fin n) ℝ`, gradients `gradient`, Laplacians `Δ`, and Haar/Lebesgue integrals on `EuclideanSpace ℝ (Fin n)` and finite-dimensional real inner product spaces—are formalized on canonical `Mathlib` and `TauCeti` types inside `namespace Papers.arxiv_2101_07008`.

### Formalized Results

1. **Agarwal–Bohner–Li positive-solution existence criterion** (`AgarwalBohnerLi.lean`):
   - Constructive proof under standard Lean axioms (via monotone Picard iteration and dominated convergence) of the existence of a strictly positive `C^1` solution `y` with `1 ≤ y(r) < 2` and `y'(r) > 0` on `[r₀, ∞)` to the half-linear second-order ODE
     $$(a(r)(y'(r))^{p-1})' + b(r)(y(r))^{p-1} = 0 \qquad (1 < p).$$
2. **First-order matrix-weighted Picone identity** (`FirstOrderPicone.lean`):
   - Pointwise identity `R(u, v) = L(u, v)` and nonnegativity `R(u, v) ≥ 0` for `C^1` functions `u : Ω → ℂ` and `v : Ω → ℝ` with `v > 0` and symmetric positive semidefinite `A(x)`.
   - Connected-domain equality characterization: when `Ω` is open and preconnected and `A(x)` is positive definite on `Ω`, `R(u, v) = 0` on `Ω` if and only if `u = c * v` on `Ω` for a constant `c : ℂ`.
3. **Weighted `L^p` Hardy inequalities with Bessel pairs** (`HardyBessel.lean`, `BaouendiGrushinRegularity.lean`, `SubellipticExamples.lean`, `SubellipticGroups.lean`):
   - Integration by parts (`C^1_0` divergence theorem) for matrix-weighted fluxes `W(x) |∇v|_A^{p-2} A(x) ∇v` against `𝓓^{1}(Ω, ℝ)` test functions, plus coordinate-wise cutoff integration by parts across `{ξ = 0}` for the Baouendi–Grushin operator.
   - PDE-to-ODE reduction linking the radial ODE `(r^{Q-1} W(r) (y'(r))^{p-1})' + r^{Q-1} H(r) (y(r))^{p-1} = 0` to `div(W(d) |∇v|_A^{p-2} A ∇v) + |∇d|_A^p H(d) v^{p-1} = 0` for `v(x) = y(d(x))` and `d(x) = Φ_p(x)^{(p-1)/(p-Q)}`.
   - Weighted `L^p` Bessel-pair Hardy inequality for all `u : 𝓓^{1}(Ω, ℂ)` on domains `Ω` with `r₀ < d(x)` (and `r₀ ≤ d(x)` when the integral hypotheses hold on `[r₀', ∞)` for some `0 < r₀' < r₀`).
   - Weighted `L^2` Bessel-pair Hardy corollaries for the Euclidean Laplacian (`ℝ^n`, `n ≥ 3`), the Heisenberg group $\mathbb{H}^1$ sub-Laplacian $\mathcal{L}_{\mathbb{H}}$, the Baouendi–Grushin operator $\mathcal{L}_\gamma$ on `ℝ^k × ℝ^l`, the Engel group $\mathbb{E}$ sub-Laplacian $\mathcal{L}_{\mathbb{E}}$, and the Cartan group $\mathcal{B}_5$ sub-Laplacian $\mathcal{L}_{\mathcal{B}_5}$.
4. **Second-order Picone identity and weighted `L^p` Rellich inequalities** (`SecondOrderPicone.lean`, `RellichBessel.lean`):
   - Pointwise second-order Picone identity `R₁(u, v) = L₁(u, v) ≥ 0` for `1 < p`, `v > 0`, and `Δ v < 0`, together with its smooth regularized complex-valued extensions `piconeSecondRegR_ge` and `piconeSecondRegAbs_ge` avoiding the zero locus `{u = 0}`.
   - Green's second identity on `𝓓^{2}(Ω, ℝ)` and the weighted `L^p` Rellich inequality with Bessel pairs `(W, H)` for all `u : 𝓓^{2}(Ω, ℂ)` in both literal `|Δ |u||^p` form (`rellich_bessel_lintegral`, `rellich_bessel_abs_of_integrableOn`, `rellich_bessel_abs`) and `‖Δ u‖^p` form (`rellich_bessel`).
   - Corollaries: the `p = 2` Bessel-pair Rellich inequalities (`rellich_bessel_sq_lintegral`, `rellich_bessel_sq_abs_of_integrableOn`, `rellich_bessel_sq_abs`, `rellich_bessel_sq`), the classical `L^2` Rellich inequalities (`rellich_classical_lintegral`, `rellich_classical_abs_of_integrable`, `rellich_classical_abs`, `rellich_classical`) on `E \ {0}` for `dim E ≥ 5`, and the weighted `L^p` Mitidieri and Okazawa Rellich inequalities with optimal constants.

### Statement Discrepancies and Formalization Notes

Seven formalization notes and statement discrepancies in `arXiv:2101.07008` are documented in detail in `## Formalization Notes`, with compiling counterexamples in `ErrataCounterexamples.lean` for the first three:
1. The radial separation condition `r₀ < d(x)` on `Ω` needed when the Agarwal–Bohner–Li integral condition is imposed only on `[r₀, ∞)` (and why `Ω = ℝ^n` with `r₀ > 0` requires restricting to `{x | r₀ < ‖x‖}`).
2. Complex-valued (`u = c v` with `c ∈ ℂ \ [0, ∞)`) and `a.e.`-differentiable step-function cases in the equality characterization of the first-order Picone identity.
3. The `(γ + 1)` scaling factor in the Baouendi–Grushin coefficient matrix `A(x) = diag(I_k, (γ + 1)^2 |ξ|^{2γ} I_l)` and quasi-norm `d_γ(x) = (|ξ|^{2(γ+1)} + |ζ|^2)^{1/(2(γ+1))}`.
4. The Euclidean dimension bound `3 ≤ n` in Corollary 2.5.
5. The homogeneous dimension `2 < Q` hypothesis in Corollaries 2.7–2.9.
6. The `|Δ |u||^p` (`∫⁻` and integrable Bochner) / `‖Δ u‖^p` formulations and `C^2` flux regularity (`hq_cd`) in Theorem 3.1, Corollary 3.2, and Corollary 3.4.
7. The `ContDiffAt ℝ 2` and `u x ≠ 0` guards (and `ε`-regularized `piconeSecondRegR_ge`, `piconeSecondRegAbs_ge`) in Lemma 3.3.

## Module Guide

- [`AgarwalBohnerLi.lean`](Papers/arxiv_2101_07008/AgarwalBohnerLi.lean): Half-linear ODE positive-solution existence theorem (`exists_positive_halfLinear_sol_of_agarwalBohnerLi`) and tail-integral API (`ablPhi`).
- [`FirstOrderPicone.lean`](Papers/arxiv_2101_07008/FirstOrderPicone.lean): First-order `A`-weighted Picone identity (`piconeFirstR_eq_piconeFirstL`, `piconeFirstR_nonneg`, `piconeFirstR_eq_zero_iff`) and `C^1` regularity of `‖u‖ ^ p`.
- [`SecondOrderPicone.lean`](Papers/arxiv_2101_07008/SecondOrderPicone.lean): Second-order Picone identity (`piconeSecondR_eq_piconeSecondL`, `piconeSecondR_nonneg`) and smooth regularized extensions (`piconeSecondRegR_ge`, `piconeSecondRegAbs_ge`, `regModQuotTestFunction`).
- [`HardyBessel.lean`](Papers/arxiv_2101_07008/HardyBessel.lean): Matrix-weighted flux divergence theorem (`setIntegral_inner_gradient_eq_neg_integral_mul_vecDiv`), quasi-norm PDE-to-ODE reduction (`vecDiv_matrixWeightedFlux_comp_quasiNorm`), and weighted `L^p` Hardy inequality (`hardy_bessel`, `hardy_bessel_Ici_of_lt`).
- [`RellichBessel.lean`](Papers/arxiv_2101_07008/RellichBessel.lean): Green's second identity (`integral_laplacian_mul_eq_integral_mul_laplacian`), weighted `L^p` Rellich inequalities (`rellich_bessel_lintegral`, `rellich_bessel_abs_of_integrableOn`, `rellich_bessel_abs`, `rellich_bessel`, `rellich_bessel_sq_lintegral`, `rellich_bessel_sq_abs_of_integrableOn`, `rellich_bessel_sq_abs`, `rellich_bessel_sq`), classical `L^2` Rellich inequalities (`rellich_classical_lintegral`, `rellich_classical_abs_of_integrable`, `rellich_classical_abs`, `rellich_classical`), and Mitidieri–Okazawa inequalities (`rellich_mitidieri`, `rellich_okazawa`).
- [`BaouendiGrushinRegularity.lean`](Papers/arxiv_2101_07008/BaouendiGrushinRegularity.lean): `C^1` regularity across `{ξ = 0}`, coordinate-wise cutoff integration by parts (`setIntegral_inner_gradient_bg_split`), and core Baouendi–Grushin Hardy proof (`hardy_bessel_baouendiGrushin_core`) for all `γ > 0`.
- [`SubellipticExamples.lean`](Papers/arxiv_2101_07008/SubellipticExamples.lean): Weighted `L^2` Bessel-pair Hardy inequalities for Euclidean space (`hardy_bessel_euclidean`), the Heisenberg group $\mathbb{H}^1$ (`hardy_bessel_heisenberg`), and the Baouendi–Grushin operator (`hardy_bessel_baouendiGrushin`).
- [`SubellipticGroups.lean`](Papers/arxiv_2101_07008/SubellipticGroups.lean): Weighted `L^2` Bessel-pair Hardy inequalities for the Engel group $\mathbb{E}$ (`hardy_bessel_engel`) and the Cartan group $\mathcal{B}_5$ (`hardy_bessel_cartan`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2101_07008/ErrataCounterexamples.lean): Compiling counterexamples on genuine canonical carriers for the three source statement discrepancies recorded in `## Formalization Notes`.
