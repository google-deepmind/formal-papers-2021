# Coupled Asymmetric Oscillators at Resonance (`arXiv:2103.06699v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. Boscaggin, W. Dambrosio, and D. Papini, *Unbounded solutions to a system of coupled asymmetric oscillators at resonance* (`arXiv:2103.06699v1`, `main.tex`).

**Verification scope**: All compiled definitions, lemmas, theorems, remarks, and corollaries of Sections 2–4 are proved in full inside `namespace Papers.arxiv_2103_06699` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero additional axioms. Three minor statement and proof discrepancies in the source preprint are documented, disproved on concrete witnesses, and proved in repaired form under `## Formalization Notes` below; all downstream theorems hold in full.

## Source & Attribution

- **Title**: *Unbounded solutions to a system of coupled asymmetric oscillators at resonance*
- **Author(s)**: Alberto Boscaggin, Walter Dambrosio, Duccio Papini
- **Copyright**: Copyright © 2022 Alberto Boscaggin, Walter Dambrosio, Duccio Papini (published in *Journal of Dynamics and Differential Equations*, 2022; adapted from the `arXiv:2103.06699v1` preprint submitted 11 March 2021, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.06699 (`arXiv:2103.06699v1`, submitted 2021-03-11); DOI: https://doi.org/10.1007/s10884-022-10200-y; *Journal of Dynamics and Differential Equations* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers & Design

- **State spaces**: `EuclideanSpace ℝ (Fin 2)` for angular/radial coordinates and configuration pairs `(x₀, x₁)`, `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` for the four-dimensional phase space `(x, x')`, and `PiLp 2 (fun _ : Fin 2 ↦ AddCircle (2 * Real.pi))` (`TwoTorus`) for the flat two-torus `(ℝ / 2πℤ)²` equipped with its `L²` product group metric.
- **Matrices & derivatives**: `Matrix (Fin 2) (Fin 2) ℝ` with Euclidean `L²` operator norm (`Matrix.Norms.L2Operator`) and standard Mathlib Fréchet derivatives (`fderiv`, `ContDiff ℝ k`, `HasDerivAt`) and Picard–Lindelöf ODE existence/uniqueness infrastructure.
- **Concrete non-vacuity**: All main dynamical hypotheses are instantiated on concrete systems—a diagonal torus drift benchmark in [`DiscreteMapInvariance.lean`](Papers/arxiv_2103_06699/DiscreteMapInvariance.lean), a simple-zero resonance benchmark in `exists_witness_cor_piccolo` ([`SymmetricCorollaries.lean`](Papers/arxiv_2103_06699/SymmetricCorollaries.lean)), an asymmetric zero-resonance-mode system (`n = 1`, `a₀ = 16/25`, `b₀ = 16/9`, `p₀(t) = cos(4t)`, `φ₀ = arctan`) in `exists_witness_cor_coeffnullo` ([`Corollaries.lean`](Papers/arxiv_2103_06699/Corollaries.lean)), and a symmetric linear system (`n = 1`, `p₀(t) = cos(2t)`, `p₁(t) = cos t`, `φ₀ = arctan`, `φ₁ = (1/10) arctan`) in `exists_witness_cor_noJo` ([`SymmetricCorollaries.lean`](Papers/arxiv_2103_06699/SymmetricCorollaries.lean)).

## Module Map

- [`../arxiv_2103_06699.lean`](Papers/arxiv_2103_06699/) — barrel export of all 16 modules.
- [`Defs.lean`](Papers/arxiv_2103_06699/Defs.lean) — Fučík resonance relation (`IsResonantPair`), asymmetric cosine/sine/primitive (`asymmetricCosine`, `asymmetricSine`, `asymmetricCosinePrim`), Fourier cosine coefficients, coupling profiles (`asymmetricLambda`, `asymmetricSigma`, `resolubilitySet`), modified action-angle transformation (`actionAngleToPhase`), resonance functions (`scalarResonanceFun`, `resonanceFun`), and coupled ODE solutions (`IsCoupledAsymmetricOscillatorSol`).
- [`DMatrix.lean`](Papers/arxiv_2103_06699/DMatrix.lean) — planar Jacobians (`planarJacobian`), `𝒟⁺`/`𝒟⁻`-matrices (`IsDPlus`, `IsDMinus`, Definition 3.1), perturbation family `dPerturb` (`(3.1)`), sector `dCone` (`(3.2)`), spectral `2`-norm contraction (`Lemma 3.2`), and `𝒟⁻` unnegated counterexamples.
- [`TwoTorus.lean`](Papers/arxiv_2103_06699/TwoTorus.lean) — `TwoTorus`, covering projection `toTwoTorus`, group metric identities (`(3.14)`), planar `2π`-periodicity (`IsPlanarTwoPiPeriodic`), lifted and projected discrete maps (`(3.13)`), and wedges (`torusWedge`, `coveringWedge`, unnumbered display in Section 3.2).
- [`DiscreteMapInvariance.lean`](Papers/arxiv_2103_06699/DiscreteMapInvariance.lean) — positive wedge invariance and radial divergence (Theorems 3.3 and 3.4), `𝒟⁻` backward-time/preimage duality (Remark 3.5), and concrete diagonal torus benchmark.
- [`AsymmetricCosine.lean`](Papers/arxiv_2103_06699/AsymmetricCosine.lean) — `C²` regularity, piecewise-linear ODE, energy and Wronskian conservation, monotonicity, periodicity, and `[0, 2π]` integrals of `C_i`, `S_i`, `K_i` (Subsection 2.1).
- [`AsymmetricFourier.lean`](Papers/arxiv_2103_06699/AsymmetricFourier.lean) — closed-form Fourier cosine coefficients `c_{h,i}` (`(2.4)`) + `b_i = h²n²` counterexample and repair, pointwise Fourier cosine series (`(2.3)`), cosine resonance orthogonality (`(4.9)`), and symmetric linear Fourier-mode reductions (Remark 4.5, Corollary 4.7).
- [`OscillatorFlow.lean`](Papers/arxiv_2103_06699/OscillatorFlow.lean) — global ODE existence and uniqueness on `ℝ`, `2π`-shift and `t ↦ -t` time-reversal symmetries, oscillator energy coercivity, and Gronwall continuous-time blowup bridges for `t → ±∞`.
- [`ImplicitResonanceZero.lean`](Papers/arxiv_2103_06699/ImplicitResonanceZero.lean) — 2D Implicit Function Theorem persistence of simple zeros into `𝒟±`-zeros (`Corollary 4.3`, Remark 4.4) and coupled `2 × 2` Jacobian `𝒟±`-criteria (`Corollaries 4.6, 4.7`).
- [`ResolubilitySet.lean`](Papers/arxiv_2103_06699/ResolubilitySet.lean) — positivity/negativity set integrals (`(2.5)–(2.11)`), monotonicity and periodicity of `Λ_i`, `Σ_i` (Lemma 2.1), half-line membership and openness of `resolubilitySet` (Lemma 2.2), unique root `Λ₁^* ∈ (0, π)` (`(4.15)`), `C¹` regularity, and Jacobian formulas for `resonanceFun`.
- [`ActionAngleMap.lean`](Papers/arxiv_2103_06699/ActionAngleMap.lean) — action-angle energy identity, covering-wedge injectivity, `C¹` regularity, Jacobian determinant `4 r₀ r₁`, measurability, and infinite Lebesgue measure of `actionAngleToPhase` wedge images.
- [`ActionAngleODE.lean`](Papers/arxiv_2103_06699/ActionAngleODE.lean) — transformed action-angle ODE right-hand side (`actionAngleRHS`, `(2.13)`), differential conjugation, local well-posedness on `[0, 2π]`, and time-`2π` Poincaré flow map (`poincareFlowMap`).
- [`ActionAngleFlow.lean`](Papers/arxiv_2103_06699/ActionAngleFlow.lean) — canonical action-angle flow operator (`actionAngleFlow2Pi`), uniform `O(1 / R)` radial and angular drift bounds (`(2.14)–(2.19)`), asymptotic remainders `poincareRemainderG`, `poincareRemainderF`, and conjugation with `asymptoticDiscreteLift`.
- [`ActionAnglePoincare.lean`](Papers/arxiv_2103_06699/ActionAnglePoincare.lean) — uniform `o(1)` decay (`tendsto_poincareRemainderG`, `tendsto_poincareRemainderF`) of the Poincaré remainders as `min (r₀ 0) (r₀ 1) → +∞` (`(2.20)–(2.24)`).
- [`MainTheorem.lean`](Papers/arxiv_2103_06699/MainTheorem.lean) — Theorem 4.1 (`unbounded_solutions_of_resonance_isDPlus`), Remark 4.2 (`unbounded_solutions_of_resonance_isDMinus`), Corollary 4.3 (`small_coupling_unbounded_solutions_of_simple_zeros`), Remark 4.4 (`dual_small_coupling_of_simple_zeros_deriv_pos`), and Remark 4.5 (`symmetric_small_coupling_of_fourierMode_ne_zero`).
- [`SymmetricCorollaries.lean`](Papers/arxiv_2103_06699/SymmetricCorollaries.lean) — Corollary 4.7 (`symmetric_unbounded_solutions_of_first_fourierMode_zero`, `symmetric_unbounded_solutions_of_second_fourierMode_zero`), symmetric concrete witness (`exists_witness_cor_noJo`), and Corollary 4.3 witness (`exists_witness_cor_piccolo`).
- [`Corollaries.lean`](Papers/arxiv_2103_06699/Corollaries.lean) — Corollary 4.6 (`unbounded_solutions_of_zero_resonance_coeff`), `(4.9)` sharpness (`coeffCi_vanishing_condition_sharp`), and asymmetric concrete witness (`exists_witness_cor_coeffnullo`).

## Main Results Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2103_06699`) |
| :--- | :--- |
| Eqs. `(2.3)–(2.4)` | `hasSum_asymmetricCosine_fourier`, `asymmetricCosineFourierCoeff_ne`, `asymmetricCosineFourierCoeff_eq_a`, `asymmetricCosineFourierCoeff_eq_b`, `isResonantPair_counterexample_coeffCi` |
| Lemma 2.1 | `asymmetricLambda_even`, `asymmetricLambda_periodic_two_pi`, `strictAntiOn_asymmetricLambda_Icc`, `strictMonoOn_asymmetricLambda_neg_Icc` |
| Lemma 2.2 | `sq_mem_resolubilitySet`, `mem_resolubilitySet_sq`, `isOpen_resolubilitySet` |
| Eqs. `(2.12)–(2.25)` | `oscillatorEnergy_actionAngleToPhase`, `poincareFlowMap_actionAngleToPhase_eq_lift`, `tendsto_poincareRemainderG`, `tendsto_poincareRemainderF` |
| Definition 3.1 | `IsDPlus`, `IsDMinus`, `isDPlus_diagonal_iff`, `isDMinus_diagonal_iff` |
| Lemma 3.2 | `exists_l2_opNorm_dPerturb_le_of_isDPlus`, `exists_l2_opNorm_dPerturb_neg_le_of_isDMinus`, `not_exists_l2_opNorm_dPerturb_le_of_isDMinus` |
| Theorem 3.3 | `exists_torusWedge_mapsTo_of_isDPlus`, `exists_torusWedge_mapsTo_and_radial_growth_of_isDPlus` |
| Theorem 3.4 | `exists_torusWedge_mapsTo_and_tendsto_atTop_of_isDPlus` |
| Remark 3.5 | `exists_torusWedge_mapsTo_and_tendsto_atTop_of_isDMinus_neg`, `exists_torusWedge_preimage_subset_and_backward_orbit_of_isDMinus` |
| Theorem 4.1 | `unbounded_solutions_of_resonance_isDPlus` |
| Remark 4.2 | `unbounded_solutions_of_resonance_isDMinus` |
| Corollary 4.3 | `small_coupling_unbounded_solutions_of_simple_zeros`, `exists_witness_cor_piccolo` |
| Remark 4.4 (following Corollary 4.3) | `dual_small_coupling_of_simple_zeros_deriv_pos` |
| Remark 4.5 | `symmetric_small_coupling_of_fourierMode_ne_zero` |
| Corollary 4.6 & Eq. `(4.9)` | `unbounded_solutions_of_zero_resonance_coeff`, `coeffCi_vanishing_condition_sharp`, `exists_witness_cor_coeffnullo` |
| Corollary 4.7 | `symmetric_unbounded_solutions_of_first_fourierMode_zero`, `symmetric_unbounded_solutions_of_second_fourierMode_zero`, `exists_witness_cor_noJo` |

## Formalization Notes

Three local, repairable discrepancies in the compiled source `main.tex` (`arXiv:2103.06699v1`) were identified during formalization; each is disproved on concrete witnesses and proved in repaired form under standard Lean axioms, and all downstream theorems and corollaries in Sections 3 and 4 hold as stated:

1. **Sign of the perturbation matrix in Lemma 3.2 for `𝒟⁻`-matrices (`main.tex:581–600`, Eq. `(3.1)`, `arXiv:2103.06699v1`)**: Equation `(3.1)` defines a single perturbation matrix `B_ε = I + diag(ε₁, ε₂) A` (`dPerturb A ε`), and Lemma 3.2 states `‖B_ε‖₂ ≤ 1 - (a₀ / 2) ‖ε‖` on `C_{ε₀, η}` (`dCone A ε₀ η`) for both `𝒟⁺`- and `𝒟⁻`-matrices. For a `𝒟⁻`-matrix `A`, `a₁₁ > 0` and `a₂₂ > 0`, so `dCone A ε₀ η` is nonempty (`IsDMinus.dCone_nonempty`), whereas `‖B_ε‖₂ ≥ 1 + ε₁ a₁₁ > 1` on `e₀` (`one_lt_l2_opNorm_dPerturb_of_pos`). Disproved in `Papers.arxiv_2103_06699.not_exists_l2_opNorm_dPerturb_le_of_isDMinus` (and on `A = I` in `isDMinus_one`, `not_exists_l2_opNorm_dPerturb_one_le`, [`DMatrix.lean`](Papers/arxiv_2103_06699/DMatrix.lean)). In backward-time applications (Remarks 3.5 and 4.2), time reversal negates the drift (`A ↦ -A`), yielding `dPerturb (-A) ε = I - diag(ε₁, ε₂) A`, for which the contraction bound holds for every `𝒟⁻`-matrix (`exists_l2_opNorm_dPerturb_neg_le_of_isDMinus`).
2. **Fourier coefficient `(2.4)` at `b_i = h² n²` and vanishing condition `(4.9)` (`main.tex:216–224, 1163–1165`, `arXiv:2103.06699v1`)**: For `a_i ≠ b_i` and `h ≥ 1`, Equation `(2.4)` assigns `c_{h,i} = 1 / (2h)` whenever `a_i = h² n²` or `b_i = h² n²`. While `c_{h,i} = 1 / (2h)` holds for `a_i = h² n²` (`asymmetricCosineFourierCoeff_eq_a`), when `a_i ≠ b_i` and `b_i = h² n²` (forcing `h ≥ 2`), direct integration gives `c_{h,i} = (-1)^{h+1} √(a_i / b_i) / (2h) = (-1)^{h+1} / (2h (2h - 1))` (`asymmetricCosineFourierCoeff_eq_b_sqrt`, `asymmetricCosineFourierCoeff_eq_b`, [`AsymmetricFourier.lean`](Papers/arxiv_2103_06699/AsymmetricFourier.lean)), witnessed by the counterexample `n = 1, a = 4/9, b = 4, h = 2` (`Papers.arxiv_2103_06699.isResonantPair_counterexample_coeffCi`, giving `c_{2,1} = -1 / 12 ≠ 1 / 4`). Consequently, Equation `(4.9)` (`√a₁ / n = s / (1 + 2k)` with `s > k`) fails to exclude `b₁ = s² n²` at `k = 1, s = 2` (`c_{2,1} = -1 / 12 ≠ 0`); strengthening to `k ≥ 1` and `s > k + 1` guarantees `c_{s,1} = 0` (`Papers.arxiv_2103_06699.coeffCi_vanishing_condition_sharp`, `asymmetricCosineFourierCoeff_eq_zero_of_sqrt_eq`).
3. **Proof-formula typographical slips in Corollary 4.6 (`main.tex:1288, 1317, 1325`, `arXiv:2103.06699v1`)**: Inside the asymptotic Jacobian calculation, `main.tex:1288` prints `∂₁ L₂(ω^{±,i}_μ)` with sign `(-1)^i` instead of `(-1)^{i+1}`, and `main.tex:1317, 1325` print an extra factor `n` in `π μ c_{r,2} r n` (compare `main.tex:1290`). Both occur only inside the intermediate calculation and do not affect the statement or validity of Corollary 4.6 (`unbounded_solutions_of_zero_resonance_coeff`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2103_06699'
```
