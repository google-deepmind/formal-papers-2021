# Approximate Douglas–Rachford Algorithm for Two-Sets Convex Feasibility Problems (`arXiv:2105.13005v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. Díaz Millán, O. P. Ferreira, and J. Ugon, *"Approximate Douglas-Rachford algorithm for two-sets convex feasibility problems"* (`arXiv:2105.13005v2`, submitted 2021-05-27), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Approximate Douglas-Rachford algorithm for two-sets convex feasibility problems*
- **Author(s)**: R. Díaz Millán, O. P. Ferreira, J. Ugon
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2105.13005 (`arXiv:2105.13005v2`); arXiv math.OC (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

- **Carrier and foundations**: Formalized on finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin n)` (`n : ℕ`) atop reusable Hilbert-space metric projection, relative feasible inexact projection, Conditional Gradient (`CondG`) line-search termination, and Douglas–Rachford feasibility splitting modules (`PaperLib.Optimization.FirstOrder.ConvexProjection` and `PaperLib.Optimization.FirstOrder.DouglasRachford`).
- **Scope notes**:
  - All definitions, algorithms, remarks, lemmas, propositions, theorems, and corollaries across Sections 2–4, together with the exact-parameter rotated-ellipse and half-space problem geometries `(E₁, E₂)`, `(E₁, H₁)`, and `(E₁, H₂)` and convergence applicability claims of Section 5, are formally proved.
  - Statement discrepancies and repairs in Sections 3–5 of `main.tex` (`arXiv:2105.13005v2`) are documented collegially under `## Formalization Notes` below, with compiling Lean counterexamples and repaired theorems in `Papers/arxiv_2105_13005/Errata.lean`.
  - Section 5 empirical runtime and iteration tables (computed in Julia via `BenchmarkTools.jl`) are experimental observations and are not formalized as symbolic theorem statements.

## Formalization Notes

All references below cite compiled lines of `main.tex` (`arXiv:2105.13005v2`, submitted 2021-05-27).

1. **Inner-product argument slip in Definition 1 (Eq. (7), line 153)**:
   - *Source statement*: Definition 1 (Eq. (7), line 153) displays the feasible inexact projection set as
     $$\mathcal{P}_C^\varepsilon(y, v, u) := \bigl\{ y^+ \in C : \langle v - y^+, z - y^+ \rangle \le \varepsilon \|y - v\|^2,\ \forall z \in C \bigr\},$$
     printing `v - y^+` instead of `u - y^+`, whereas Eq. (6) (line 147) and all downstream proofs (Remark 1, Proposition 3, Proposition 4, and Theorem 7) use `u - y^+`.
   - *Counterexamples and sharp repair*: Under the literal `v - y^+` formula (`Papers.arxiv_2105_13005.literalInexactProj`), Remark 1, Proposition 3, and Proposition 4 fail on compact convex Euclidean sets both on `[0, 1] ⊂ ℝ¹` with `ε = 0` (`Papers.arxiv_2105_13005.literalInexactProj_refutes_remark1`, `Papers.arxiv_2105_13005.literalInexactProj_refutes_prop3`, `Papers.arxiv_2105_13005.literalInexactProj_refutes_prop4`) and on the unit disk `Metric.closedBall 0 1 ⊂ ℝ²` with strictly positive `ε = 1 / 8` and distinct anchors `y = (0, 1) ≠ (-1, 0) = v` (`Papers.arxiv_2105_13005.literalInexactProj_refutes_remark1_fin2`, `Papers.arxiv_2105_13005.literalInexactProj_refutes_prop3_fin2`, `Papers.arxiv_2105_13005.literalInexactProj_refutes_prop4_fin2`). Using the intended `u - y^+` inner product from Eq. (6) (`Optimization.inexactProjSet`) restores Remark 1, Proposition 3, Proposition 4, and all downstream results (`Papers.arxiv_2105_13005.repaired_inexactProjSet_witness`, `Papers.arxiv_2105_13005.repaired_remark1`, `Papers.arxiv_2105_13005.repaired_prop3`, `Papers.arxiv_2105_13005.repaired_prop4`, and `Papers/arxiv_2105_13005/InexactOperators.lean`).

2. **Omitted `y ≠ v` guard for finite termination of Algorithm 1 (lines 130 & 144)**:
   - *Source statement*: Step 1 of Algorithm 1 (line 130) takes `ε > 0`, `y ∈ C`, and `v, u ∈ ℝ^n` without requiring `y ≠ v`, while line 144 states that `-s_ℓ^* ≤ ε ‖y - v‖^2` ensures finite termination.
   - *Counterexample and sharp repair*: When `y = v`, the threshold `ε ‖y - v‖^2` vanishes identically for every `ε > 0`. On the closed unit disk `C = Metric.closedBall 0 1 ⊂ ℝ²` with `u = (2, 0)` and `y = v = (0, 1) ∈ C`, an exact-line-search `CondG` trajectory exists and every such trajectory maintains a nonzero second coordinate `w_ℓ 1 ≠ 0` (alternating sign at every step, with `w_1 = (2 / √5, -1 / √5)` on the unit circle), so `-s_ℓ^* > 0 = ε ‖y - v‖^2` for all `ℓ ≥ 0` (`Papers.arxiv_2105_13005.alg1_nonterminating_when_y_eq_v`). Adding `y ≠ v` (which holds automatically at every active step of Algorithm 2 prior to termination `y_A^k = y_B^k`) restores finite termination (`Papers.arxiv_2105_13005.repaired_alg1_finite_termination`, `Papers.arxiv_2105_13005.repaired_alg1_finite_termination_witness`, `Papers.arxiv_2105_13005.alg1_condG_terminates`, `Papers.arxiv_2105_13005.alg2_exists_condG_run`, and `Papers.arxiv_2105_13005.alg2_exists_condG_exact_second_run`).

3. **Standing convexity/closedness assumptions, unused `εbar ≠ 0`, and stopping justification in Section 4 (lines 296, 317, & 350)**:
   - Theorem 7 (line 317) and Corollary 8 (line 350) implicitly assume the standing Section 2 convexity and closedness hypotheses (`Convex ℝ A`, `IsClosed B`, `Convex ℝ B`) and state an unused assumption `εbar ≠ 0` (the proof uses only `εbar < 1`, i.e., `0 < 1 - εbar`). `Papers.arxiv_2105_13005.theorem7_apdr_convergence`, `Papers.arxiv_2105_13005.theorem7_apdr_yB_convergence`, and `Papers.arxiv_2105_13005.corollary8_apdr_exact_second_proj` make the standing convexity/closedness hypotheses explicit and omit `εbar ≠ 0` (strictly generalizing to `εbar = 0`).
   - On line 296, termination `y_B^k = y_A^k ∈ A ∩ B` is attributed to Proposition 2, which concerns exact fixed points of `T_{A,B}`; feasibility follows directly from `y_A^k ∈ A` and `y_B^k ∈ B` (`Papers.arxiv_2105_13005.alg2_stopping_solution`).

4. **Rounded decimal parameters for the tangent ellipse `E₃` in Section 5 (line 388)**:
   - Line 388 specifies `E₃` via rounded three-decimal approximations (`z_1 ≈ (1.788, -0.664)` printed for `z_3`, `M_3 := λ M_2` with `λ ≈ 0.145`, and tangent point `x ≈ (1.393, 1.310)`), where the rounded center `(1.788, -0.664)` itself lies strictly in the interior of `E₁`. The exact-parameter benchmark geometries `(E₁, E₂)`, `(E₁, H₁)`, and `(E₁, H₂)` and their convergence applicability are formally proved in `Papers/arxiv_2105_13005/NumericalExperiments.lean`.

## Module & Section Map

| Source Section (`main.tex`) | Lean Module | Key Results Formalized |
| :--- | :--- | :--- |
| Section 2: Preliminaries | `Papers/arxiv_2105_13005/Preliminaries.lean` | Metric projection characterization (Eq. (2)), variational inequality, Pythagorean bound, and continuity (Lemma 1), exact Douglas–Rachford operator (Eq. (3)), and fixed-point feasibility characterization (Proposition 2). |
| Section 3: Conditional Gradient & Inexact Operators | `Papers/arxiv_2105_13005/InexactOperators.lean` | `CondG` feasibility, quadratic majorization/duality gap, exact line search, stopping validity, and finite termination (Algorithm 1), feasible inexact projection (Definition 1 & Remark 1), perturbed firm nonexpansiveness and distance bound (Propositions 3–4), inexact reflection and perturbed nonexpansiveness (Definition 2 & Proposition 5), and inexact Douglas–Rachford operator with one-step quasi-Fejér descent (Definition 3, Remark 2, & Proposition 6). |
| Section 4: Approximate Douglas–Rachford Algorithm | `Papers/arxiv_2105_13005/ApDRAlgorithm.lean` | Classical Douglas–Rachford iteration (Eq. (14)), Approximate Douglas–Rachford (`ApDR`) sequence characterization, stopping solution, and coupled `CondG` run existence (Algorithm 2), zero-tolerance and exact-projection remarks, global convergence of iterates and shadow sequences (Theorem 7), and exact second-projection convergence (Corollary 8). |
| Section 5: Numerical Experiments | `Papers/arxiv_2105_13005/NumericalExperiments.lean` | Planar rotation/scaling operators `R(θ)` and `D(α, β)`, rotated quadratic sublevel ellipses, first-coordinate support bound for the tangent half-plane `H₂`, exact Douglas–Rachford fixed-point zero-gap criterion, and convergence applicability on `(E₁, E₂)`, `(E₁, H₁)`, and `(E₁, H₂)`. |
| Section 3 Discrepancies & Repairs | `Papers/arxiv_2105_13005/Errata.lean` | Formal counterexamples on `EuclideanSpace ℝ (Fin 1)` and `EuclideanSpace ℝ (Fin 2)` for literal Eq. (7) and Algorithm 1 with `y = v`, alongside repaired theorems and witnesses. |
