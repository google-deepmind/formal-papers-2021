# Formalization of arXiv:2103.08156 — *The lifespan of classical solutions of semilinear wave equations with spatial weights and compactly supported data in one space dimension*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Theorem-Level Formalization notes (Requiring Hypothesis Repair)

None. Every theorem and proposition statement in `main.tex`
(Theorems 2.1–2.4, Propositions 2.1–2.2, and Propositions 3.1–3.2) is mathematically valid as
stated and is proved in full generality without adding any repair hypotheses.

---

### 2. Proof-Level & Prose Typographical Notes (Non-Counterexample)

The following minor typographical slips inside proofs or introductory prose do not affect the
validity of any theorem statement and are handled cleanly in our Lean proofs:

1. **Direction of small-amplitude lifespan comparison in Section 1** (`main.tex`, lines 201–206):
   Lines 201–202 write that the quantities in `(1.5)` (``) are "larger"
   than those in `(1.6)` (``), whereas for $0 < \varepsilon \ll 1$ the strict
   exponent inequality $\frac{p - 1}{1 - a} < \frac{p(p - 1)}{1 - p a}$ makes the nonzero-mean
   lifespan scale strictly *smaller* than the zero-mean lifespan scale (as stated correctly on line
   129 for $a = -1$). `Papers.arxiv_2103_08156.exists_pos_lifespanNonZeroBound_lt_lifespanZeroBound`
   in `WeightedScales.lean` proves `lifespanNonZeroBound p a c₁ ε < lifespanZeroBound p a c₂ ε`
   for small `ε > 0` across all `a : ℝ`.
2. **Subscript typo in Section 3** (`main.tex`, line 728):
   Line 728 writes `\e_3^{-(p-1)}` in place of `\e_2^{-(p-1)}` in the proof of Theorem 2.2 for
   `a = 0`.
3. **Interior domain `D_Int` in the proof of Proposition 3.1** (`main.tex`, line 789,
   ``):
   Line 789 restricts the reduction of Proposition 3.1 to `(x, t) ∈ D_{Ext} ∪ D_{Ori}`. For
   `(x, t) ∈ D_{Int}` (`R ≤ t - |x|`), the backward light cone still meets the characteristic
   support strip `(s - R)_+ ≤ |y| ≤ s + R` on the subrectangles `[-R, R] × [-R, R]`,
   `[-R, R] × [R, t + |x|]`, and `[R, t - |x|] × [-R, R]`, while only `[R, t - |x|] × [R, t + |x|]`
   vanishes by Huygens' principle. `WeightedEstimates.lean` proves the same `w(|x|, t)⁻¹ D(T)^m`
   bound across all three regions (`D_{Int} ∪ D_{Ext} ∪ D_{Ori}`), establishing Proposition 3.1
   without modification.
4. **Characteristic coordinate in `I_{13}` in the proof of Proposition 3.2** (`main.tex`, lines
   1062 and 1075):
   On `[R, t - x] × [-R, R]` (`x ≥ 0`), one has `y = (α - β) / 2 ≤ 0` and therefore
   `s + |y| = s - y = β` rather than `α`, so `w(-y, s)^{-p}` depends on `β + 3R` rather than
   `α + 3R`. Integrating with respect to `β` yields the exact same bound `C w(x, t)⁻¹ E(T)` for all
   `a ∈ ℝ` (including `a < -1`), proved in `strip2_integral_le` in `WeightedEstimates.lean`.
5. **Minor display typos in Section 4.2** (`main.tex`, lines 1577, 1618, 1628, 1726, 1736, 1777,
   1815, 1825, 1870):
   - Line 1577 ends the inner integral of `J''(x, t)` with `d\alpha` instead of `d\beta`.
   - Lines 1618, 1628, 1726, 1736, 1815, and 1825 cite `proof of Theorem \ref{thm:upper-bound_zero}`
     when referring back to the corresponding case of `Theorem \ref{thm:upper-bound_non-zero}`.
   - Line 1777 omits the exponent `^p` on `\log(2 + t_0)` (restored on line 1781 in `\psi_p(t_0)`),
     and line 1779 writes `K_2` in place of `K_5`.
   - Line 1870 prints `t_0^{1 - a}` on the left-hand side where line 1866 gives `t_0^{1 - p a}`,
     matching Theorem 2.4 (``, line 359) and `UpperBoundZero.lean`.

## Source & Attribution

- **Title**: *The lifespan of classical solutions of semilinear wave equations with spatial weights and compactly supported data in one space dimension*
- **Author(s)**: Shunsuke Kitamura, Katsuaki Morisawa, Hiroyuki Takamura
- **Copyright**: Copyright © 2022 Shunsuke Kitamura, Katsuaki Morisawa, Hiroyuki Takamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.08156 (`arXiv:2103.08156v2`); DOI: https://doi.org/10.1016/j.jde.2021.10.062; Journal of Differential Equations (Rank #69)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Paper**: Shunsuke Kitamura, Katsuaki Morisawa, and Hiroyuki Takamura, *The lifespan of classical solutions of semilinear wave equations with spatial weights and compactly supported data in one space dimension* ([arXiv:2103.08156](https://arxiv.org/abs/2103.08156))
- **Source**: `main.tex`
- **Root module**: `Papers/arxiv_2103_08156.lean` (`Papers.arxiv_2103_08156`)
- **Shared `PaperLib` Infrastructure Built**:
  - `PaperLib.Analysis.Wave.Duhamel1D` & `PaperLib.Analysis.Wave.LightCone1D`
  - `PaperLib.Analysis.Real.LogPowMul`
- **Verification**: Complete formalization of Theorems 2.1–2.4, Propositions 2.1–2.2, and Propositions 3.1–3.2 under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Highlights & Architectural Design

1. **Reusable 1D Wave & Log-Power Infrastructure (`Duhamel1D.lean`, `LightCone1D.lean`, `LogPowMul.lean`)**:
   - Developed the Banach-valued 1D retarded Duhamel wave operator `PDE.waveDuhamel1D` atop `TauCeti.Analysis.PDE.Wave.DAlembert`, including characteristic null-coordinate Fubini transformation, half-open slab $C^1$ regularity with explicit moving-boundary derivatives and non-$C^2$ kink sharpness (`|x - t|`), pure-spatial-$C^1$ classical $C^2$ wave solvability and $C^0 \Rightarrow C^1 \Rightarrow C^2$ semilinear bootstrap, converse Duhamel representation, backward light-cone Volterra unique continuation, and 1D exterior/wake/conditional-Huygens theory.
   - Developed shifted log-power gauges `Real.mulLogPow p s = s * (log (2 + s)) ^ p` and their order-isomorphic inverses `Real.invMulLogPow p`, together with the discrete Kato–Zhou–Takamura superlinear affine-geometric power-recurrence blow-up calculus (`Real.geomAffineSeq`, `Real.false_of_superlinear_geomAffineSeq_bound`) and sub-threshold sharpness witnesses.
2. **Canonical Classical & Integral Formulation (`Defs.lean`, `WeightedScales.lean`, `NullLowerBounds.lean`)**:
   - Modeled classical solutions `IsWeightedWaveClassicalSol` directly on `[0, T) × ℝ` via `ContDiffOn ℝ 2` and `derivWithin` / `deriv` on canonical types, proving exact equivalence with continuous Duhamel integral solutions (`isWeightedWaveClassicalSol_iff_integralSol`), finite speed of propagation (`IsWeightedWaveClassicalSol.eq_zero_of_lt_abs`), and 1D Huygens support confinement (`support_dAlembert_subset_huygens`, `closure_support_dAlembert_subset_huygens`).
   - Formalized weighted $L^\infty$ Hölder interpolation (`holder_weightedSupNorm` in `WeightedScales.lean`), small-amplitude scale separation (`exists_pos_lifespanNonZeroBound_lt_lifespanZeroBound`), and the null-coordinate wake lower bound (`classicalSol_ge_nullIntegral_add_initialStrip` in `NullLowerBounds.lean`).
3. **Complete Lifespan Lower & Upper Bounds Across All Polynomial Weights $a \in \mathbb{R}$**:
   - **Theorem 2.1 (`LowerBoundNonZero.lean`)**: Proved classical existence up to `lifespanNonZeroBound p a c ε` for all $a \in \mathbb{R}$ (including $a < -1$, self-contained without external citations and without requiring $\int_{\mathbb{R}} g \ne 0$).
   - **Propositions 3.1–3.2 & Theorem 2.2 (`WeightedEstimates.lean`, `LowerBoundZero.lean`)**: Proved the uniform linear ($m \in \{0, 1\}$) and nonlinear weighted $L^\infty$ Duhamel estimates across $D_{\mathrm{Int}} \cup D_{\mathrm{Ext}} \cup D_{\mathrm{Ori}}$ and established classical existence up to `lifespanZeroBound p a c ε` under $\int_{\mathbb{R}} g(x)\,dx = 0$.
   - **Theorems 2.3 & 2.4 (`UpperBoundNonZero.lean`, `UpperBoundZero.lean`)**: Proved finite-time blow-up above `lifespanNonZeroBound p a C ε` when $\int_{\mathbb{R}} g(x)\,dx > 0$ and above `lifespanZeroBound p a C ε` when $f \ge 0$ ($f \not\equiv 0$) and $g \equiv 0$, across all $a > 0$, $a = 0$, and $a < 0$ (including $a < -1$).
   - **Two-Sided Synthesis & Smooth Bump Witnesses (`LowerBoundZero.lean`)**: Combined lower and upper bounds into sharp two-sided lifespan theorems (`exists_twoSided_lifespan_nonZero`, `exists_twoSided_lifespan_zero`) with `0 < c₁ < C₂`, instantiated on concrete $C^\infty$ compactly supported bump functions (`exists_smoothBump_twoSided_lifespan_nonZero`, `exists_smoothBump_twoSided_lifespan_zero`).

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2103.08156`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (``, ``, ``, ``, ``) | `Defs.lean`, `WeightedScales.lean`, `LowerBoundZero.lean` | `IsWeightedWaveClassicalSol`, `lifespanNonZeroBound`, `lifespanZeroBound`, `exists_pos_lifespanNonZeroBound_lt_lifespanZeroBound`, `exists_twoSided_lifespan_nonZero`, `exists_twoSided_lifespan_zero` |
| Sec. 2 Theorem 2.1 (``, ``) | `LowerBoundNonZero.lean` | `exists_classicalSol_at_lifespanNonZeroBound`, `exists_classicalSol_lowerBound_nonZero` |
| Sec. 2 Theorem 2.2 (``) | `LowerBoundZero.lean` | `exists_classicalSol_at_lifespanZeroBound`, `exists_classicalSol_lowerBound_zero` |
| Sec. 2 Theorem 2.3 (``) | `UpperBoundNonZero.lean` | `not_exists_classicalSol_upperBound_nonZero_pos`, `not_exists_classicalSol_upperBound_nonZero_zero`, `not_exists_classicalSol_upperBound_nonZero_neg`, `not_exists_classicalSol_upperBound_nonZero` |
| Sec. 2 Theorem 2.4 (``) | `UpperBoundZero.lean` | `not_exists_classicalSol_upperBound_zero_pos`, `not_exists_classicalSol_upperBound_zero_zero`, `not_exists_classicalSol_upperBound_zero_neg`, `not_exists_classicalSol_upperBound_zero` |
| Sec. 2 Preliminaries (``–``, Propositions 2.1 & 2.2) | `Defs.lean` | `IsWeightedWaveClassicalSol.eq_zero_of_lt_abs`, `isWeightedWaveClassicalSol_iff_integralSol`, `dAlembert_eq_zero_of_huygens`, `support_dAlembert_subset_huygens`, `closure_support_dAlembert_subset_huygens`, `interiorDomain`, `exteriorDomain`, `originDomain` |
| Sec. 3 Propositions 3.1 & 3.2 (``, ``) | `WeightedScales.lean`, `WeightedEstimates.lean` | `weightFn`, `weightedSupNorm`, `holder_weightedSupNorm`, `factorD`, `factorE`, `exists_pos_weightedSupNorm_duhamelWeightOp_dAlembert_rpow_le`, `exists_pos_weightedSupNorm_duhamelWeightOp_rpow_le` |
| Sec. 4 Null-Coordinate Blow-Up (``–``) | `NullLowerBounds.lean`, `UpperBoundNonZero.lean`, `UpperBoundZero.lean` | `classicalSol_eq_wake_add_duhamel`, `classicalSol_ge_nullIntegral_add_initialStrip`, `not_exists_classicalSol_upperBound_nonZero`, `not_exists_classicalSol_upperBound_zero` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Analysis/Real/LogPowMul.lean` | 1,429 |
| `PaperLib/Analysis/Wave/Duhamel1D.lean` | 1,450 |
| `PaperLib/Analysis/Wave/LightCone1D.lean` | 656 |
| `Papers/arxiv_2103_08156.lean` | 148 |
| `Papers/arxiv_2103_08156/Defs.lean` | 710 |
| `Papers/arxiv_2103_08156/WeightedScales.lean` | 524 |
| `Papers/arxiv_2103_08156/NullLowerBounds.lean` | 405 |
| `Papers/arxiv_2103_08156/WeightedEstimates.lean` | 1,381 |
| `Papers/arxiv_2103_08156/LowerBoundNonZero.lean` | 748 |
| `Papers/arxiv_2103_08156/LowerBoundZero.lean` | 913 |
| `Papers/arxiv_2103_08156/UpperBoundNonZero.lean` | 763 |
| `Papers/arxiv_2103_08156/UpperBoundZero.lean` | 1,003 |
| **Total** | **10,130** |
