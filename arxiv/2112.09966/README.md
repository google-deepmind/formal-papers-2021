# An application of a moment problem to completely monotonic functions (`arXiv:2112.09966`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Vladimir Jovanović and Milanka Treml,
> *An application of a moment problem to completely monotonic functions*,
> `arXiv:2112.09966` (`2021-12-18`, staged source `main.tex`).

**Umbrella module**: [`Papers/arxiv_2112_09966.lean`](Papers/arxiv_2112_09966/) (`'Papers.arxiv_2112_09966'`).

## Formalization Notes

Formalization notes on statement discrepancies in the compiled source text of:

> Vladimir Jovanović and Milanka Treml,
> *An application of a moment problem to completely monotonic functions*,
> `arXiv:2112.09966` (`2021-12-18`, `main.tex`).

Each entry cites the exact compiled location in `main.tex`, explains
the mathematical discrepancy under the paper's standing assumptions, records the compiling Lean
counterexample, and gives the corresponding amended formulation.

---

### 1. Typographical `dμ(t) = dμ(t)` Hypothesis in Theorem `\ref{moment}`

1. **Exact compiled source location**:
   `main.tex`, Section 2, Theorem `\ref{moment}`, lines 84–90:
   - Line 85 introduces two complex Borel measures $\mu$ and $\nu$ on $[0, \infty)$.
   - Line 87 prints the hypothesis as:
     > *"$\int_{[0,\infty)} e^{-nt}\, d\mu(t) = \int_{[0,\infty)} e^{-nt}\, d\mu(t), \enspace n = 0, 1, 2\dots$"*

2. **Mathematical explanation**:
   As written, the right-hand side integrates with respect to $\mu$ rather than $\nu$, rendering the
   display a tautology $I(\mu, n) = I(\mu, n)$ that imposes no relation between $\mu$ and $\nu$;
   any pair $\mu \neq \nu$ (for example $\mu = 0$ and $\nu = \delta_0$) satisfies the printed
   statement while violating $\mu = \nu$. The proof (lines 114–121) uses $\int_{[0,\infty)} e^{-nt}\, d\nu(t)$
   on the right-hand side, confirming that $d\nu(t)$ was intended.

3. **Compiling Lean counterexample** (`Papers/arxiv_2112_09966/MomentProblem.lean`):
   - `Papers.arxiv_2112_09966.exists_counterexample_moment_typo`: exhibits `μ = 0` and
     `ν = VectorMeasure.dirac (0 : ℝ≥0) (1 : ℂ)` satisfying the printed identical-measure
     equation for all `n : ℕ` while `μ ≠ ν`.

4. **Repaired Lean theorem** (`Papers/arxiv_2112_09966/MomentProblem.lean`):
   - `Papers.arxiv_2112_09966.complexMeasure_ext_of_forall_integral_exp_neg_natCast_mul_eq`:
     proves `μ = ν` from `∀ n : ℕ, ∫ᵛ t, exp (-n * t) dμ = ∫ᵛ t, exp (-n * t) dν`.

---

### 2. Unrestricted Complex-Measure Change-of-Variables Formula in Remark `\ref{Remark}`

1. **Exact compiled source location**:
   `main.tex`, Section 2, Proposition `\ref{change}` (lines 94–101)
   and Remark `\ref{Remark}` (lines 105–107):
   - Proposition `\ref{change}` states for a positive measure $\mu$, measurable $F : X \to Y$,
     measurable $f : Y \to \mathbb{C}$, and $E \in \mathcal{N}$ that
     $\int_E f(y)\, dF_*\mu(y) = \int_{F^{-1}(E)} f(F(x))\, d\mu(x)$ whenever either side is
     defined.
   - Remark `\ref{Remark}` states without additional hypotheses:
     > *"We notice that the change of variable formula also holds for complex Borel measures."*

2. **Mathematical explanation**:
   Unlike positive measures, a complex Borel measure $\mu$ can undergo cancellation under pushforward
   along a non-injective measurable map $F$, so that its total variation $|F_*\mu|$ can be strictly
   smaller than the pushforward variation $F_*|\mu|$. Consequently, $f$ can be integrable with respect
   to $F_*\mu$ on $E$ while $f \circ F$ is not integrable with respect to $\mu$ (i.e., $|\mu|$) on
   $F^{-1}(E)$: the "either side is defined" equivalence fails in the $F_*\mu \Rightarrow \mu$
   direction. On $X = Y = \mathbb{R}$ with $F(x) = |x|$, $f(y) = e^y$, $E = \mathbb{R}$, and
   $\mu = \delta_0 + \mathrm{sgn}(x) e^{-|x|}\, dx$ (finite total variation
   $|\mu|(\mathbb{R}) = 3$), odd cancellation gives $F_*\mu = \delta_0$, so $\int_{\mathbb{R}} e^y\, d(F_*\mu)(y) = 1$
   is finite and well-defined, whereas $\int_{\mathbb{R}} |f(|x|)|\, d|\mu|(x) \ge \int_0^\infty e^x e^{-x}\, dx = \infty$.

   Remark `\ref{Remark}` holds faithfully once either (a) pullback integrability
   $\mu.\mathrm{IntegrableOn}\,(f \circ F)\,(F^{-1}(E))$ is assumed directly, or (b) $F$ is a
   measurable embedding (such as the homeomorphism $t \mapsto e^{-t}$ from $[0, \infty)$ into $[0, 1]$
   used in Theorem `\ref{moment}`, or bounded $f$ as in lines 113–135).

3. **Compiling Lean counterexample** (`Papers/arxiv_2112_09966/MomentProblem.lean`):
   - `Papers.arxiv_2112_09966.exists_counterexample_complexMeasure_changeOfVariables_map`:
     constructs `μ = VectorMeasure.dirac 0 1 + volume.withDensityᵥ g` on `ℝ`
     (`g x = sgn(x) exp (-|x|)`), `F = abs`, `f y = exp y`, and `E = univ`, proving
     `(μ.map F).IntegrableOn f E` with integral `1` while `¬ μ.IntegrableOn (f ∘ F) (F ⁻¹' E)`
     (totalized RHS `0 ≠ 1`).

4. **Repaired Lean theorems** (`Papers/arxiv_2112_09966/MomentProblem.lean`):
   - `Papers.arxiv_2112_09966.complexMeasure_changeOfVariables_map_of_integrableOn`: assumes
     `μ.IntegrableOn (f ∘ F) (F ⁻¹' E)` and deduces `(μ.map F).IntegrableOn f E` together with
     equality of the complex vector-measure set integrals.
   - `Papers.arxiv_2112_09966.complexMeasure_changeOfVariables_map_of_measurableEmbedding`: assumes
     `MeasurableEmbedding F` and recovers the full equivalence `(μ.map F).IntegrableOn f E ↔
     μ.IntegrableOn (f ∘ F) (F ⁻¹' E)` and equality of set integrals.

## Source & Attribution

- **Title**: *An application of a moment problem to completely monotonic functions*
- **Author(s)**: Vladimir Jovanović, Milanka Treml
- **Copyright**: Copyright © 2021 Vladimir Jovanović, Milanka Treml (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.09966 (`arXiv:2112.09966v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical results in `main.tex`
  inside `namespace Papers.arxiv_2112_09966`:
  - Section 2 (`MomentProblem.lean`): positive-measure pushforward change of variables
    (`\ref{change}`), repaired complex-measure change of variables under pullback integrability or
    measurable embeddings alongside a compiling counterexample to the unrestricted Remark `\ref{Remark}`,
    exponential-moment uniqueness for complex Borel measures on `[0, ∞)` (`\ref{moment}`, together
    with a counterexample to the printed `d\mu = d\mu` typo), and nonnegativity of continuous `L¹`
    Laplace densities whose Laplace transform is completely monotone on `(0, ∞)` (`\ref{main}`).
  - Sections 1 & 3 (`Applications.lean`): trigamma/hyperbolic sine complete monotonicity dichotomy
    for arbitrary `m > 0` (`\psi'(x + 1) - \frac{1}{m}\sinh\frac{m}{x + 1}` is not completely
    monotone on `(0, ∞)`, whereas `\frac{1}{m}\sinh\frac{m}{x} - \psi'(x + 1)` is completely
    monotone on `(0, ∞)`) and the specific `m = 1` and `m = 2` Qi–Agarwal questions.
- **Canonical carriers**: Built directly on `MeasureTheory.Measure`, `MeasureTheory.ComplexMeasure`,
  `CompactlySupportedContinuousMap unitInterval ℝ`, `TauCeti.IsCompletelyMonotoneOnIoi`,
  `TauCeti.RepresentsLaplaceOnIoi`, `TauCeti.hausdorff_bernstein_widder`, `Real.polygamma`, and
  `Real.sinh`.

## Module Architecture

| Module | Lines | Scope (`main.tex`) |
|:--- | ---: |:--- |
| [`Papers/arxiv_2112_09966.lean`](Papers/arxiv_2112_09966/) | — | Pure re-export umbrella for the formalization. |
| [`MomentProblem.lean`](Papers/arxiv_2112_09966/MomentProblem.lean) | 525 | Section 2 (`\ref{change}`, `\ref{Remark}`, `\ref{moment}`, `\ref{main}`): pushforward change of variables, complex-measure uniqueness on `ℝ≥0` via `t ↦ exp (-t)` and Weierstrass polynomial density, Formalization notes 1–2 disproofs and repairs, and Hausdorff–Bernstein–Widder proof of `0 ≤ φ`. |
| [`Applications.lean`](Papers/arxiv_2112_09966/Applications.lean) | 532 | Sections 1 & 3: power-series Laplace kernel `S m t` for `(1/m) sinh (m/r)`, trigamma kernel `t / (1 - e^{-t})`, non-complete-monotonicity for `m > 0` via Proposition `\ref{main}`, complete monotonicity for `m > 0` via positive representing measure on `ℝ≥0`, and `m = 1`, `m = 2` corollaries. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 2, Proposition `\ref{change}` (lines 94–101): positive-measure pushforward change of variables | `MomentProblem.lean` | `Papers.arxiv_2112_09966.changeOfVariables_map` |
| Section 2, Remark `\ref{Remark}` (lines 105–107): complex-measure change of variables (see `## Formalization Notes` §2) | `MomentProblem.lean` | `Papers.arxiv_2112_09966.complexMeasure_changeOfVariables_map_of_integrableOn`, `Papers.arxiv_2112_09966.complexMeasure_changeOfVariables_map_of_measurableEmbedding`, `Papers.arxiv_2112_09966.exists_counterexample_complexMeasure_changeOfVariables_map` |
| Section 2, Theorem `\ref{moment}` (lines 84–90, 109–164): moment uniqueness for complex Borel measures on `[0, ∞)` (see `## Formalization Notes` §1) | `MomentProblem.lean` | `Papers.arxiv_2112_09966.complexMeasure_ext_of_forall_integral_exp_neg_natCast_mul_eq`, `Papers.arxiv_2112_09966.exists_counterexample_moment_typo` |
| Section 2, Proposition `\ref{main}` (lines 165–195): continuous `L¹` function with completely monotone Laplace transform is nonnegative | `MomentProblem.lean` | `Papers.arxiv_2112_09966.nonneg_of_isCompletelyMonotoneOnIoi_laplaceIntegral` |
| Section 3 (lines 203–227): `ψ'(x + 1) - (1/m) sinh (m / (x + 1))` not completely monotone for `m > 0` | `Applications.lean` | `Papers.arxiv_2112_09966.not_isCompletelyMonotoneOnIoi_polygamma_sub_sinh` |
| Section 3 (lines 229–259): `(1/m) sinh (m / x) - ψ'(x + 1)` completely monotone for `m > 0` | `Applications.lean` | `Papers.arxiv_2112_09966.isCompletelyMonotoneOnIoi_sinh_sub_polygamma` |
| Section 1 & Section 3 (lines 74–75, 201–202): Qi–Agarwal questions (`m = 1`, `m = 2`) | `Applications.lean` | `Papers.arxiv_2112_09966.not_isCompletelyMonotoneOnIoi_polygamma_one_add_one_sub_sinh_inv`, `Papers.arxiv_2112_09966.isCompletelyMonotoneOnIoi_half_sinh_two_div_sub_polygamma_one` |
