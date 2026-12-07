# Adaptive Projected SOR Algorithms for Nonnegative Quadratic Programming (`arXiv:2112.05311v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuto Miyatake and Tomohiro Sogabe, *"Adaptive projected SOR algorithms for nonnegative quadratic programming"* (`arXiv:2112.05311v2`, submitted 2021-12-09, revised 2024-09-09; source `main.tex`).

## Formalization Notes

Source examined: `main.tex` (`arXiv:2112.05311v2`, submitted 2021-12-09, updated 2024-09-09). Unless noted otherwise, all line numbers refer to `main.tex`.

### 1. General `(P1) → (P2)` Conversion for Singular Positive Semidefinite Matrices

- **Source location**: Section 1, problems `(P1)` and `(P2)` (`main.tex`, lines 147–168).
- **Note**: Section 1 states that under the standing assumptions ($A$ symmetric positive semidefinite with positive diagonal entries), `(P1)` is converted to `(P2)` and vice versa. While `(P2)` always converts to `(P1)` via $A = C^\top C$ and $\mathbf{b} = C^\top \mathbf{d}$, the converse fails for singular symmetric positive semidefinite matrices $A$ unless $\mathbf{b} \in \mathrm{range}(A)$. Every `(P2)` objective $V(\mathbf{x}) = \|C\mathbf{x} - \mathbf{d}\|_2^2$ is nonnegative and attains a global minimum on $\mathbf{x} \ge \mathbf{0}$, whereas for
  $$A = \begin{bmatrix} 1 & -1 \\ -1 & 1 \end{bmatrix}, \qquad \mathbf{b} = \begin{bmatrix} 1 \\ 0 \end{bmatrix},$$
  the matrix $A$ is symmetric positive semidefinite with positive diagonal entries, yet $V(t, t) = -t \to -\infty$ as $t \to \infty$, so `(P1)` is unbounded below and cannot be rewritten as any `(P2)` problem.
- **Lean counterexample**: `Papers.arxiv_2112_05311.erratum_p1_to_p2_unbounded_counterexample` in [`ExamplesAndBox.lean`](Papers/arxiv_2112_05311/ExamplesAndBox.lean).
- **Amended statements**: `exists_nls_equiv_nqp_of_posDef` in [`Defs.lean`](Papers/arxiv_2112_05311/Defs.lean) (SPD case) and `exists_nls_equiv_nqp_of_posSemidef_iff` in [`ExamplesAndBox.lean`](Papers/arxiv_2112_05311/ExamplesAndBox.lean) (exact SPSD characterization $\mathbf{b} \in \mathrm{range}(A)$).

### 2. Quantifier Scope in Theorem 2.1

- **Source location**: Section 2, Theorem 2.1 (`main.tex`, lines 271–277).
- **Note**: Theorem 2.1 asserts that for symmetric positive definite $A$, the PSOR iterates converge to $\mathbf{x}^\ast$ "if and only if $\omega \in (0, 2)$," without specifying quantification over right-hand sides $\mathbf{b}$ and initial guesses $\mathbf{x}^{(0)} \ge \mathbf{0}$. For a fixed problem instance, convergence can still hold outside $(0, 2)$: for $A = [1]$, $\mathbf{b} = [0]$, and $\mathbf{x}^{(0)} = [1]$ at $\omega = 2 \notin (0, 2)$, one PSOR sweep gives $\max((1 - 2) \cdot 1, 0) = 0 = \mathbf{x}^\ast$, so the sequence converges immediately to $\mathbf{x}^\ast$. The necessity direction $\omega \in (0, 2)$ holds once convergence is required for all $(\mathbf{b}, \mathbf{x}^{(0)})$ with $\mathbf{x}^{(0)} \ge \mathbf{0}$.
- **Lean counterexample**: `Papers.arxiv_2112_05311.erratum_thm1_fixed_instance_converges_at_two` in [`ExamplesAndBox.lean`](Papers/arxiv_2112_05311/ExamplesAndBox.lean).
- **Formalized statement**: `psorIter_spd_converges_iff_mem_Ioo` in [`Convergence.lean`](Papers/arxiv_2112_05311/Convergence.lean).

### 3. Right-Hand Side Vector and Limit Formula in Remark 1, Example 1

- **Source location**: Section 2, Remark 1 (containing Eq. (3); `main.tex`, lines 298–314).
- **Note**: For the matrix $A = \begin{bmatrix} 2 & -1 \\ -1 & 2 \end{bmatrix}$, the printed right-hand side $\mathbf{b} = [1, 1]^\top$ has unique `(P1)` solution $\mathbf{x}^\ast = [1, 1]^\top$ (since $A [1, 1]^\top = [1, 1]^\top$) rather than $[0, 1]^\top$, and $[1, 1]^\top$ is fixed by the post-projected iteration Eq. (3) for every $\omega \in \mathbb{R}$. To obtain optimal solution $[0, 1]^\top$ one takes $\mathbf{b} = [-2, 2]^\top$, for which Eq. (3) converges to $[0, 2(2 - \omega)/(4 - \omega)]^\top$ for $\omega \in (0, 2)$; the printed limit $[0, 3(2 - \omega)/(4 - \omega)]^\top$ corresponds instead to $\mathbf{b} = [-3, 3]^\top$ (with $\mathbf{x}^\ast = [0, 3/2]^\top$).
- **Lean counterexample**: `Papers.arxiv_2112_05311.erratum_naive_example1_actual_rhs` in [`ExamplesAndBox.lean`](Papers/arxiv_2112_05311/ExamplesAndBox.lean).
- **Amended statements**: `naivePsor_example1_repaired` ($\mathbf{b} = [-2, 2]^\top$) and `naivePsor_example1_three` ($\mathbf{b} = [-3, 3]^\top$) in [`ExamplesAndBox.lean`](Papers/arxiv_2112_05311/ExamplesAndBox.lean).

### 4. Missing Optimal-Solution Nonemptiness Hypothesis in Theorem 2.2

- **Source location**: Section 2, Theorem 2.2 (`main.tex`, lines 340–345).
- **Note**: Theorem 2.2 states that when $A$ is symmetric positive semidefinite, PSOR iterates converge to an element of the optimal solution set $X^\ast$ if and only if $\omega \in (0, 2)$, without assuming $X^\ast \neq \emptyset$. Under the paper's standing assumptions ($A$ symmetric positive semidefinite with positive diagonal entries), `(P1)` is always feasible ($\mathbf{0} \ge \mathbf{0}$), yet $X^\ast$ may be empty when $V$ is unbounded below on the nonnegative orthant. For instance, with
  $$A = \begin{bmatrix} 1 & -1 \\ -1 & 1 \end{bmatrix}, \qquad \mathbf{b} = \begin{bmatrix} 1 \\ 0 \end{bmatrix},$$
  $X^\ast = \emptyset$, and PSOR with $\omega = 1$ and $\mathbf{x}^{(0)} = \mathbf{0}$ generates $\mathbf{x}^{(k)} = [k, k]^\top$, which diverges as $k \to \infty$. Both sufficiency and (universally quantified over $(\mathbf{b}, \mathbf{x}^{(0)})$) necessity require $X^\ast \neq \emptyset$.
- **Lean counterexample**: `Papers.arxiv_2112_05311.erratum_thm2_spsd_empty_solution_diverges` in [`ExamplesAndBox.lean`](Papers/arxiv_2112_05311/ExamplesAndBox.lean).
- **Amended statements**: `psorIter_tendsto_of_posSemidef` and `psorIter_spsd_converges_iff_mem_Ioo` in [`Convergence.lean`](Papers/arxiv_2112_05311/Convergence.lean).

## Source & Attribution

- **Title**: *Adaptive projected SOR algorithms for nonnegative quadratic programming*
- **Author(s)**: Yuto Miyatake, Tomohiro Sogabe
- **Copyright**: Copyright © 2021 Yuto Miyatake, Tomohiro Sogabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.05311 (`arXiv:2112.05311v2`); arXiv math.OC (2021; revised 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, lemmas, propositions, theorems, remarks, and algorithms in Sections 1–3, Appendix A, and Section 4.1 / Appendix B are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms. In addition:

- **SPSD APSOR convergence (Section 3.2 remark)** is proved under the paper's standing assumptions ($A$ symmetric positive semidefinite with strictly positive diagonal entries $A_{ii} > 0$), nonemptiness of the optimal solution set $X^\ast$, and safeguarded parameters $\omega^{(k)} \in [\varepsilon_\omega, M_\omega] \subset (0, 2)$, using the polyhedral Hoffman error bound (`TauCeti.exists_hoffman_bound`) and Farkas duality (`Matrix.exists_mulVec_le_iff_not_exists_dual`).
- **Algorithm 4**: both the arbitrary-horizon frozen schedule (`alg4FreezeSchedule`, guarded by `m + 1 ≤ kFreeze` and `∀ j < kFreeze, ω j ∈ [ε_ω, M_ω]`) and the causal triggered schedule (`alg4TriggeredOmega` / `alg4TriggeredIter`, following the prose mean-slope trigger condition $\overline{s}_m^{(k')} > \overline{s}_m^{(k'-1)}$ at `main.tex`, lines 720–738, rather than the reversed-inequality / loop typos in the pseudocode box at `main.tex`, lines 759–768) are formalized and proved convergent.
- **Section 4.3 (`[0, 1]` box-constrained PSOR, `main.tex`, line 892)**: formalizes box feasibility invariance, componentwise and full-sweep energy dissipation, objective monotonicity, and fixed-point optimality equivalence (`boxPsorStep_eq_self_iff_isMinOn`) for a single PSOR sweep (matching the brief Section 4.3 remark; iterative asymptotic convergence for box PSOR is not proved).
- **Section 4 empirical experiments**: the Julia v1.6 / MATLAB `sprandsym` runtime curves and mandrill image-denoising plots are computational experiments outside the scope of formal proof. Four literal statement discrepancies identified in `main.tex` (`arXiv:2112.05311v2`) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

| Paper Section / Statements | Formalized Content | Lean Module |
|:--- |:--- |:--- |
| Sec. 1–3 (`(P1)`, Algorithm 1, componentwise dissipation, Lemma 1, Algorithm 2, Lemma 2) | `(P1)` objective, coordinatewise SOR/PSOR/APSOR, splitting/LCP/QP bridges, componentwise & full dissipation, `Fin 2` witnesses | [`ProjectedSOR.lean`](Papers/arxiv_2112_05311/ProjectedSOR.lean) |
| Sec. 1–3 (`(P2)`, Sec. 3.1 / Theorem 3.1, Eq. (3), Algorithms 3–5) | `(P2)` & `(P1) ↔ (P2)` SPD conversions, normal SOR, discrete gradients, Itoh–Abe / SOR bridge, naive PSOR, Algorithms 3–5 defs | [`Defs.lean`](Papers/arxiv_2112_05311/Defs.lean) |
| Sec. 2, 3.2 & App. A (Lemma 3, Theorems 2.1, 2.2, and 3.2, Sec. 3.2 SPSD remark) | Mangasarian's lemma, SPD/SPSD convergence of PSOR and APSOR (via `TauCeti.exists_hoffman_bound` & `Matrix.exists_mulVec_le_iff_not_exists_dual`), limit-dependence witness | [`Convergence.lean`](Papers/arxiv_2112_05311/Convergence.lean) |
| Sec. 2 Remark 1 (Eq. (3)), Sec. 3.1 preconditioning, Sec. 4.1 / App. B, Sec. 4.3 | Naive PSOR examples, nonsingular congruences, `(P1) ↔ (P2)` range iff, single-sweep `[0, 1]` box PSOR, 4 formalization notes counterexamples | [`ExamplesAndBox.lean`](Papers/arxiv_2112_05311/ExamplesAndBox.lean) |
| Sec. 3.2–3.3 (Algorithms 3, 4, and 5) | Safeguard enclosures, guarded telescoping slope mean & causal trigger, shifted SPD lemma, SPD/SPSD convergence for Algs. 3–5 | [`AdaptiveAlgs.lean`](Papers/arxiv_2112_05311/AdaptiveAlgs.lean) |
| Root umbrella | Re-exports all paper modules under `Papers.arxiv_2112_05311` | [`Papers/arxiv_2112_05311.lean`](Papers/arxiv_2112_05311/) |
