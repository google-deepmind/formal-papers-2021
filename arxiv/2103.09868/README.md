# Formalization of `arXiv:2103.09868v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bakytzhan Kurmanbek, Yogi Erlangga, and Yerlan Amanbek, *"Inverse properties of a class of seven-diagonal (near) Toeplitz matrices"* (`arXiv:2103.09868v1`).

## Source & Attribution

- **Title**: *Inverse properties of a class of seven-diagonal (near) Toeplitz matrices*
- **Author(s)**: Bakytzhan Kurmanbek, Yogi Erlangga, Yerlan Amanbek
- **Copyright**: Copyright © 2021 Bakytzhan Kurmanbek, Yogi Erlangga, Yerlan Amanbek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.09868 (`arXiv:2103.09868v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, and theorems in `Papers.arxiv_2103_09868` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction & Structural Properties)**: Centrosymmetry (`Matrix.IsCentrosymmetric`), induced matrix operator `p`-norms (`Matrix.lpOpNorm`), symmetric `p ∈ {1, 2, ⊤}` reduction `‖A‖_p ≤ ‖A‖_∞`, general corner-perturbed seven-diagonal matrix `sevenDiagMat n a₀ a₁`, `(3, 3)`-bandedness (`Matrix.IsBanded`) and Toeplitz structure (`Matrix.IsToeplitz`), failure of row diagonal dominance (`n ≥ 7`, `Matrix.IsRowDiagDominant`) and the M-matrix property (`n ≥ 3`, `Matrix.IsMMatrix`), and Banach fixed-point convergence of the discretized nonlinear fourth-order beam iteration `beamFixedPointStep` in `PiLp p`.
- **Section 2 (Preliminaries)**: Sherman–Morrison–Woodbury rank-two inversion and determinant lemmas (via `PaperLib.LinearAlgebra.Matrix.Woodbury`), `2 × 2` capacitance inversion, Chebyshev–Lucas roots `r₁ = 4 + √15` and `r₂ = 4 - √15` and sequences `gamma`, `alpha`, recurrences and ratio bounds `4 ≤ γ_{k+1} / γ_k ≤ 8` (and `7 ≤ γ_{k+1} / γ_k` for `k ≥ 1`), power-weighted moment sums `∑_{k=1}^p k^r γ_k` (`r ∈ {0, 1, 2, 3}`), difference identity `α_k - α_{k-2} = 30 γ_{k-1}`, symmetric positive definiteness and exact entrywise inverse of the tridiagonal matrix `C_n`, and `‖C_n⁻¹‖_p ≤ 1/6` for `p ∈ {1, 2, ⊤}` (see `## Formalization Notes` below regarding `p = 0`).
- **Section 3 (The Toeplitz Case, `a₀ = 56`, `a₁ = -39`)**: Rank-two decomposition `A_n = B_n C_n + U Vᵀ`, symmetric positive definiteness and Hoskins–Ponzo exact inverse of `B_n`, `‖B_n⁻¹‖_∞ ≤ (n + 1)^2 (n + 3)^2 / 384`, closed-form inverse of `D_n = B_n C_n`, capacitance matrix entries `m₁₁, m₁₂` and `det M > 0`, explicit entrywise inverse `A_n⁻¹`, symmetric positive definiteness `A_n.PosDef` and entrywise positivity `A_n⁻¹ > 0`, and the induced `ℓ_p` norm bound `‖A_n⁻¹‖_p ≤ (n + 1)^2 (n + 3)^2 / 2304 + (n + 1)^2 / 432 + (n + 4) / 24` for `p ∈ {1, 2, ⊤}` (together with the sharper bound `(n + 1)^2 (n + 3)^2 / 2304`).
- **Section 4 (The Near-Toeplitz Case, `a₀ = 68`, `a₁ = -40`)**: Rank-two decomposition `Ã_n = B̃_n C_n + 2 U Vᵀ`, symmetric positive definiteness and closed-form entrywise inverse of `B̃_n`, `‖B̃_n⁻¹‖_∞ ≤ (n + 1)^2 ((n + 1)^2 + 8) / 384`, capacitance matrix entries `m̃₁₁, m̃₁₂`, strict row diagonal dominance, and `det M̃ > 0`, explicit entrywise inverse `Ã_n⁻¹`, symmetric positive definiteness `Ã_n.PosDef` and entrywise positivity `Ã_n⁻¹ > 0`, the induced `ℓ_p` norm bound `‖Ã_n⁻¹‖_p ≤ (n + 1)^2 ((n + 1)^2 + 14) / 2304` for `p ∈ {1, 2, ⊤}`, and a joint intended-domain non-vacuity witness at `n = 7`.

Section 5 of the paper presents illustrative log-scale numerical plots (`131.png`, `132.png`) verifying the bounds of Theorems 9 and 13 without formalizable theorem statements, and Section 6 summarizes the conclusions.

## Formalization Notes

All notes below refer to the compiled LaTeX source `seven_diag_man.tex` (`arXiv:2103.09868v1`). Each minor statement or intermediate-display discrepancy is accompanied by a formalized counterexample and repaired statement in `namespace Papers.arxiv_2103_09868.SevenDiagToeplitz`.

1. **Index set `p ∈ {0, 1, ∞}` vs. `p ∈ {1, 2, ∞}` in Lemma 5 (`seven_diag_man.tex:319–321`)**: Lemma 5 states `‖C_n⁻¹‖_p ≤ 1/6` for `p ∈ {0, 1, ∞}`, whereas Sections 1, 3, and 4 (`lines 183, 485, 1071`) concern `p ∈ {1, 2, ∞}`. For `p = 0`, the induced Hamming-support ratio `sup_{x ≠ 0} ‖C_n⁻¹ x‖_0 / ‖x‖_0` equals `n` whenever `n ≥ 1` because every entry of `C_n⁻¹` is strictly positive (`tridiagCMat_inv_pos`), so `l0SupportRatio (tridiagCMat n)⁻¹ = n > 1/6`.
   - Counterexamples: `tridiagCMat_inv_l0SupportRatio_eq`, `not_tridiagCMat_inv_l0SupportRatio_le_one_sixth`, and `not_tridiagCMat_inv_seven_l0SupportRatio_le_one_sixth` (`Papers/arxiv_2103_09868/Preliminaries.lean`).
   - Repaired statement: `tridiagCMat_inv_lpOpNorm_le` proves `Matrix.lpOpNorm p (tridiagCMat n)⁻¹ ≤ 1 / 6` for all `n : ℕ` and `p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)`.

2. **Tridiagonal infinity-norm display in the proof of Lemma 5 (`seven_diag_man.tex:326`)**: The proof display for `T_n = tril(-1, b, -1)` (`b > 2`) writes `‖T_n‖_∞ = 1 / (b - 2) - 2 / r_b^{(n + 1) / 2}`, omitting the inverse superscript (`‖C_n‖_∞ = 10` for `n ≥ 3`), the `1 / (b - 2)` factor on the correction term, and the `+ r_b^{-(n + 1) / 2}` term in the denominator. For odd `n` and `b = 8`, the exact inverse infinity norm is `‖C_n⁻¹‖_∞ = 1 / 6 - 2 / (6 (r₁^{(n + 1) / 2} + r₁^{-(n + 1) / 2}))` (so `(n + 1) / 2` is the correct leading decay exponent, while for even `n` the central row sum involves `γ_{(n+2)/2} + γ_{n/2}`).
   - Counterexamples at `n = 7, b = 8`: `tridiagCMat_lpOpNorm_top_eq_ten`, `tridiagCMat_seven_lpOpNorm_top_ne`, and `tridiagCMat_inv_lpOpNorm_top_seven_ne` (`Papers/arxiv_2103_09868/Preliminaries.lean`).
   - Repaired formula and bound: `sum_tridiagCMat_inv_row` and `sum_abs_tridiagCMat_inv_row_lt` (`Papers/arxiv_2103_09868/Preliminaries.lean`).

3. **Constant factor in the intermediate bound for `π₂` (Section 3.2, `seven_diag_man.tex:623`, proof of Theorem 9)**: The intermediate estimate writes `56(n + 1)^2 / 3456 ≤ (n + 1)^2 / 432`, whereas `56 / 3456 = 7 / 432`, and at `n = 7` one has `π₂ > (7 + 1)^2 / 432`. Because the rank-two perturbation term `-π₂ / (m₁₁ + m₁₂) * g(i)` in `sum_abs_toeplitzSevenDiagMat_inv_row` is strictly negative, Theorem 9 and the sharper bound `(n + 1)^2 (n + 3)^2 / 2304` both hold unconditionally.
   - Counterexample at `n = 7`: `not_piTwo_seven_le_sq_div_432` (`Papers/arxiv_2103_09868/Toeplitz.lean`).
   - Repaired bounds and main theorem: `piTwo_le`, `piTwo_le_seven_mul_sq`, `toeplitzSevenDiagMat_inv_lpOpNorm_le_sharp`, and `toeplitzSevenDiagMat_inv_lpOpNorm_le` (`Papers/arxiv_2103_09868/Toeplitz.lean`).

4. **Intermediate display for `π̃₂` (Section 4.2, `seven_diag_man.tex:952`)**: Line 952 writes `π̃₂ = (1 / (36 γ_{n+1})) * ((1/6)(2n^2 + n + 1)(γ_{n+1} - 1) + n^2 / (2(n^2 + 2n + 3)) - (1/12)(n^2 + 2n + 2) γ_n)`, whereas exact expansion (`piTildeTwo_eq`) gives `(1 / (36 γ_{n+1})) * ((1/6)(2n^2 + n + 1) γ_{n+1} - (1/12)(n^2 + 2n + 2)(γ_n + 1))`. Relative to the exact identity, line 952 drops the `+ 1` inside `(γ_n + 1)` while introducing an erroneous `- 1` in `(γ_{n+1} - 1)` and a spurious `+ n^2 / (2(n^2 + 2n + 3))` term, underestimating `π̃₂` by `(n^2 / 4 - n^2 / (2(n^2 + 2n + 3))) / (36 γ_{n+1}) > 0`. Because `-(n^2 + 2n + 2) / (432 γ_{n+1}) < 0`, the subsequent inequality on line 953 and upper bound on line 962 remain valid.
   - Counterexample at `n = 7`: `piTildeTwo_seven_ne_literal` (`Papers/arxiv_2103_09868/NearToeplitzBounds.lean`).
   - Repaired identity and bound: `piTildeTwo_eq` and `piTildeTwo_le` (`Papers/arxiv_2103_09868/NearToeplitzBounds.lean`).

5. **Subscript typo in the closed form of `g̃(i)` (Section 4.2, `seven_diag_man.tex:1044`)**: Line 1044 prints the final term as `-(γ_i + γ_{n + i - 1}) / (6 γ_{n+1})` instead of `-(γ_i + γ_{n + 1 - i}) / (6 γ_{n+1})` (and line 1054 prints `γ_i + γ_{i + 1}`, while the subsequent derivative on lines 1058–1059 uses the intended `γ_i + γ_{n + 1 - i}`).
   - Counterexample at `n = 7`, `i = ⟨2, _⟩`: `gTildeSeq_seven_ne_literal` (`Papers/arxiv_2103_09868/NearToeplitzBounds.lean`).
   - Repaired closed forms: `gTildeSeq_eq_closed` (`Papers/arxiv_2103_09868/NearToeplitzBounds.lean`).

6. **Numerator coefficients in the expanded display for `m̃₁₁ + m̃₁₂` (Section 4.2, `seven_diag_man.tex:1079`, proof of Theorem 13)**: Line 1079 misprints the numerator of `m̃₁₁ + m̃₁₂`; adding `m̃₁₁` and `m̃₁₂` from lines 743–744 gives `4/3 - (γ_n + 1) / (3 γ_{n+1})`, which still satisfies `m̃₁₁ + m̃₁₂ ≥ 5/4` for all `n ≥ 1`, so Theorem 13 holds unconditionally.
   - Counterexample at `n = 7`: `capMTildeMat_seven_add_ne_literal` (`Papers/arxiv_2103_09868/NearToeplitz.lean`).
   - Repaired identity and lower bound: `capMTildeMat_add_eq` and `five_fourths_le_capMTildeMat_add` (`Papers/arxiv_2103_09868/NearToeplitz.lean`).

## Module Guide

- `Papers/arxiv_2103_09868/Defs.lean`: Core matrix families (`sevenDiagMat`, `toeplitzSevenDiagMat`, `nearToeplitzSevenDiagMat`), characteristic roots and sequences (`r₁`, `r₂`, `gamma`, `alpha`), and rank-two factorization components.
- `Papers/arxiv_2103_09868/Section1Properties.lean`: Centrosymmetry helpers, induced `ℓ_p` norm bridges and `l0SupportRatio`, Section 1 structural properties, nonlinear beam fixed-point iteration, and component-matrix symmetries.
- `Papers/arxiv_2103_09868/WoodburyChebyshev.lean`: Section 2 Sherman–Morrison–Woodbury wrappers, `2 × 2` capacitance inversion, Chebyshev–Lucas recurrences, ratio bounds, D'Ocagne identity, and moment sums.
- `Papers/arxiv_2103_09868/Preliminaries.lean`: `2 × 2` capacitance determinant identities, `C_n` positive definiteness, exact inverse, `ℓ_p` norm bounds, and Section 2 discrepancy witnesses.
- `Papers/arxiv_2103_09868/PentadiagonalFactors.lean`: Rank-two decompositions of `A_n` and `Ã_n` and positive definiteness of `B_n`, `B̃_n`, `D_n`, and `D̃_n`.
- `Papers/arxiv_2103_09868/Pentadiagonal.lean`: Closed-form inverses of `B_n` and `B̃_n`, `ℓ_p` norm bounds, product inverse bounds, corner actions, and first/last-row comparisons.
- `Papers/arxiv_2103_09868/Toeplitz.lean`: Section 3 closed-form `D_n⁻¹`, capacitance matrix `M`, explicit `A_n⁻¹`, positive definiteness, entrywise positivity, and `ℓ_p` norm bounds.
- `Papers/arxiv_2103_09868/NearToeplitz.lean`: Section 4.1 capacitance matrix `M̃`, explicit `Ã_n⁻¹`, positive definiteness, and entrywise positivity.
- `Papers/arxiv_2103_09868/NearToeplitzBounds.lean`: Section 4.2 row-sum decomposition, `ℓ_p` inverse-norm bounds for `Ã_n⁻¹`, and the `n = 7` clamped-beam non-vacuity witness.
