# Formalization of *A Carleman estimate and an energy method for a first-order symmetric hyperbolic system* (`arXiv:2110.12465v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a `sorry`-free Lean 4 formalization of G. Floridia, H. Takase, and M. Yamamoto, *"A Carleman estimate and an energy method for a first-order symmetric hyperbolic system"* (`arXiv:2110.12465v1`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

## Source & Attribution

- **Title**: *A Carleman estimate and an energy method for a first-order symmetric hyperbolic system*
- **Author(s)**: G. Floridia, H. Takase, M. Yamamoto
- **Copyright**: Copyright © 2021 G. Floridia, H. Takase, M. Yamamoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.12465 (`arXiv:2110.12465v1`); DOI: https://doi.org/10.3934/ipi.2022016 (*Inverse Problems and Imaging*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All results are proved for arbitrary spatial dimension `d : ℕ` (`d = 0`, `d = 1`, and `2 ≤ d`) and arbitrary system dimension `N : ℕ` in `namespace Papers.arxiv_2110_12465`, built on canonical shared geometric and Sobolev carriers (`TauCeti.PDE.IsSmoothBoundedDomain`, `TauCeti.PDE.surfaceMeasure`, `TauCeti.PDE.boundaryOutwardUnitNormal`, `TauCeti.W1p`, `PiLp 2`, and `Set.SatisfiesSegmentCondition`, plus the Gronwall lemma from `PaperLib`).

Two literal statement discrepancies in `main.tex` are disproved in [Counterexamples.lean](Papers/arxiv_2110_12465/Counterexamples.lean) and resolved with sharp repairs (see [Formalization Notes](#formalization-notes)):

1. **Theorem 1 / `(1.5)`**: Literal coefficient `1` on `s² ∫_Q |u|² e^{2sφ}` is disproved (`literal_carleman_false`) and replaced by the sharp existence of `c > 0` (`c s² ∫_Q |u|² e^{2sφ}`) in `carleman_estimate_homogeneous`, `carleman_estimate`, and `carleman_estimate_remark`.
2. **Definition `(1.2)` (`∂Ω_+(t)`)**: Literal quantifier `∀ v ∈ ℝ^N` omitting `v ≠ 0` gives `∅` identically (`posBoundary_literal_empty`); formalized with `v ≠ 0` in `posBoundary`.

Non-breaking display typos in intermediate proof lines of `main.tex` (e.g. `∂_k` for `ν_k` in `(2.10)` and `∂_k H⁰`, `u(x, ξ)` in Section 3) are corrected silently in the corresponding Lean proofs; Lemma 1 `(3.1)` holds verbatim for all `t ∈ [0, T]`.

## Module Structure

| Module | Role & Key Declarations |
| :--- | :--- |
| [../arxiv_2110_12465.lean](Papers/arxiv_2110_12465/) | Public root umbrella importing all 15 submodules |
| [Defs.lean](Papers/arxiv_2110_12465/Defs.lean) | `SpaceTime`, `cylOpenSet`, `cylOpen`, `IsC1OnClosure`, `IsLInfMatrixOn`, `H1Cyl`, `hyperbolicOp`, `SatisfiesSystem`, `bdryMatrix`, `posBoundary`, `nonposBoundary`, `carlemanMatrix`, `(1.4)` / `(1.6)–(1.8)`, `latMeasure` |
| [CylGeometry.lean](Papers/arxiv_2110_12465/CylGeometry.lean) | Compactness of `closure Q`, space-time Fubini theorems, `satisfiesSegmentCondition_cylOpenSet`, `denseRange_testFunction_cylOpen` |
| [OneDimGreen.lean](Papers/arxiv_2110_12465/OneDimGreen.lean) | `d = 1` smooth domain frontier geometry and Gauss–Green integration by parts |
| [AllDimGreen.lean](Papers/arxiv_2110_12465/AllDimGreen.lean) | All-dimension (`d = 0, 1, ≥ 2`) `surfaceMeasure`, `gaussGreen_outward`, and measurability of `∂Ω_±(t)` |
| [CylMul.lean](Papers/arxiv_2110_12465/CylMul.lean) | `w1pMulC1L` and `h1CylMulC1` multiplication by `C¹(closure Q)` with smooth mollification |
| [TimeTrace.lean](Papers/arxiv_2110_12465/TimeTrace.lean) | Continuous time-slice trace `timeTraceL` / `h1TimeTrace` for `t ∈ [0, T]`, continuity in `t`, and Leibniz rules |
| [LatTrace.lean](Papers/arxiv_2110_12465/LatTrace.lean) | Continuous lateral trace `latTraceL` / `h1LatTrace` on `(0, T) × ∂Ω` and Leibniz rules |
| [MatrixBounds.lean](Papers/arxiv_2110_12465/MatrixBounds.lean) | Matrix operator-norm bounds, `AEStronglyMeasurable` lemmas, and `L²` inner-product convergence |
| [TimeIBP.lean](Papers/arxiv_2110_12465/TimeIBP.lean) | Pointwise symmetry product rule `pointwise_symm_mul_deriv_identity` (`(2.1)`) and time IBP `time_ibp_h1Cyl` (`(2.11)`) |
| [SpaceIBP.lean](Papers/arxiv_2110_12465/SpaceIBP.lean) | Spatial cylinder integration by parts `space_ibp_h1Cyl` (`(2.10)`) |
| [CarlemanParam.lean](Papers/arxiv_2110_12465/CarlemanParam.lean) | Parameterized Steps I–III (`carleman_homogeneous_param`) and `integrable_exp_weight_norm_sq` |
| [Carleman.lean](Papers/arxiv_2110_12465/Carleman.lean) | Theorem 1 (`carleman_estimate_homogeneous`, `carleman_estimate`) and Remark (`carleman_estimate_remark`) |
| [EnergyEstimate.lean](Papers/arxiv_2110_12465/EnergyEstimate.lean) | Time-slice Fubini (`integral_cylOpenSet_norm_sq_eq_integral_timeTrace`) and Lemma 1 (`energy_estimate_initial`, `(3.1)`) |
| [Observability.lean](Papers/arxiv_2110_12465/Observability.lean) | Theorem 2 (`observability_inequality_sq`, `observability_inequality`) |
| [Counterexamples.lean](Papers/arxiv_2110_12465/Counterexamples.lean) | Disproofs (`posBoundary_literal_empty`, `literal_carleman_false`) and joint non-vacuity witnesses (`carleman_nonvacuous_witness`, `observability_nonvacuous_witness`) |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2110_12465`
- `lake exe axioms --module Papers.arxiv_2110_12465`

## Formalization Notes

This section documents literal statement discrepancies encountered while formalizing G. Floridia, H. Takase, and M. Yamamoto, *"A Carleman estimate and an energy method for a first-order symmetric hyperbolic system"* (`arXiv:2110.12465v1`, DOI `https://doi.org/10.3934/ipi.2022016`), together with the corresponding Lean 4 disproof theorems and sharp repaired statements proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Lower-order `s²` coefficient in Theorem 1 / `(1.5)`

- **Compiled source location**: `main.tex:275–293` (equation `(1.5)`) and proof `main.tex:669–680`.
- **Literal statement vs. proof**: Equation `(1.5)` writes `s² ∫_Q |u|² e^{2sφ} dx dt` with fixed unit coefficient `1` alongside `∃ C > 0, s₀ > 0` while keeping unit coefficient `s` on both the `t = 0, T` terms `s ∫_Ω (H^0 u · u) e^{2sφ} dx` and the nonpositive lateral flux term `s ∫_0^T ∫_{∂Ω_-(t)} |((∑ H^k ν_k) u · u)| e^{2sφ} dS dt`. At the end of Section 2 (`main.tex:669–680`), the proof obtains `½ C₀ s² ∫_Q |u|² e^{2sμφ} dx dt` (`μ > 0`, `C₀ > 0`) and rewrites `μφ` as `φ`, which rescales `s` to `s / μ` rather than eliminating `½ C₀`. For a general system and weight satisfying `(1.4)`, one cannot prescribe unit coefficient `1` simultaneously on the `s²` interior term and the `s` boundary terms.
- **Lean 4 disproof**: [`Papers.arxiv_2110_12465.literal_carleman_false`](Papers/arxiv_2110_12465/Counterexamples.lean) disproves the universal statement with coefficient `1` under all standing and local hypotheses of Theorem 1 on `Ω = ball 0 1 ⊂ ℝ²`, `T = 1`, `N = 2`, `H^0 = !![1, 1/2; 1/2, 1]`, `H^1 = H^2 = 0`, `P = 0`, `φ(x, t) = t / 8` (`δ = 1 / 16`), and constant `u ≡ e₀`, evaluated at `s = s₀`.
- **Formalized repair**: `carleman_estimate_homogeneous`, `carleman_estimate`, and `carleman_estimate_remark` in [Carleman.lean](Papers/arxiv_2110_12465/Carleman.lean) introduce an explicit constant `c > 0` (`c s² ∫_Q |u|² e^{2sφ}`) in `(1.5)`. All downstream arguments in Section 3 (Theorem 2 / `observability_inequality`) work without change with `c > 0`.

### 2. Missing `v ≠ 0` quantifier in the definition of `∂Ω_+(t)` (`(1.2)`)

- **Compiled source location**: `main.tex:244–248` (equation `(1.2)`).
- **Literal statement**: Equation `(1.2)` defines
  `∂Ω_+(t) := { x ∈ ∂Ω ; ((∑_{k=1}^d H^k(x, t) ν_k) v · v) > 0 for all v ∈ ℝ^N }`,
  omitting `v ≠ 0`. Since `v = 0` yields `0 > 0`, the literal set is empty for every `d`, `N`, `Ω`, `H`, and `t`.
- **Lean 4 disproof**: [`Papers.arxiv_2110_12465.posBoundary_literal_empty`](Papers/arxiv_2110_12465/Counterexamples.lean) verifies that this literal set equals `∅` unconditionally.
- **Formalized repair**: [`Papers.arxiv_2110_12465.posBoundary`](Papers/arxiv_2110_12465/Defs.lean) restores the intended positive-definiteness quantifier `∀ v : EuclideanSpace ℝ (Fin N), v ≠ 0 → 0 < ⟪(bdryMatrix Ω H x t).toEuclideanLin v, v⟫_ℝ`, matching the complementary definition of `∂Ω_-(t)` (`(1.3)`) and Lemma 1 (`(3.1)`).
