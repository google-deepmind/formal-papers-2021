# Formalization of `arXiv:2102.08916v1`: On Weak Stability of Shock Waves in 2D Compressible Elastodynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuri Trakhinin, *On weak stability of shock waves in 2D compressible
elastodynamics* (`arXiv:2102.08916v1`, 2021-02-17).

## Source & Attribution

- **Title**: *On weak stability of shock waves in 2D compressible elastodynamics*
- **Author(s)**: Yuri Trakhinin
- **Copyright**: Copyright © 2021 Yuri Trakhinin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.08916v1 (`arXiv:2102.08916v1`); arXiv math.AP (2021-02-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope

All definitions and theorems in this formalization are verified **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or imported external theorem
pillars.

The formalization covers all compiled definitions, intermediate derivations, propositions, and
theorems in `main.tex` (`arXiv:2102.08916v1`, up to `\end{document}`):

- **Constraint preservation (Proposition 1.1)**:
  `proposition_1_1_constraint_preservation` proves that for any `C²` piecewise-smooth shock
  solution (`IsSmoothShockSolution`, assuming `C²` extension on open neighborhoods `W± ⊇ Ω̄±`
  together with uniform bounds on the velocity fields `v±` and front derivatives `∂ₜ φ, ∂₂ φ` on
  `[0, T]` to ensure global backward characteristics on `ℝ²`) of the symmetric hyperbolic
  elastodynamics system `(5)` (proved equivalent to `(4)` in
  `satisfiesElastodynamicsPDE_iff_system9`) with non-vanishing mass transfer flux `𝔪 ≠ 0`, the
  divergence constraints `div(ρ F_j) = 0` (`j = 1, 2`) `(2)` and the determinant constraint
  `ρ det F = 1` `(3)` are preserved for all `t ∈ [0, T]` on both sides `Ω⁺(t)` and `Ω⁻(t)`
  (`(10)–(11)`).
- **Linearized problem, scaling bridge, and 1-shock signature (§§2–3)**:
  `satisfiesDimensionlessLax_of_rectilinearShock` derives `(14)` and `(15)` from the steady
  Rankine–Hugoniot relations `(13)` and Lax conditions `(12)`. `linearizedPDE_from_nonlinear_and_scaling`
  and `linearizedBC_from_rh_and_scaling` derive `(16)–(19)` and `(20)–(23)` as the scaled
  first variation of `(8)` and `(7)` around any rectilinear shock background, `linearizedBC_elim_front`
  eliminates the front perturbation `φ` to `(30)`, and `satisfiesLinearizedPDE_iff_matrix71` /
  `satisfiesLinearizedBCNoFront_iff_matrix72` recast the system in symmetric matrix form `(29), (31)`
  satisfying Hersh's 1-shock signature (`linA₀C_posDef`, `linA₁C_isOneShockSignature`).
- **General 1-shock dispersion theory (`PaperLib.Analysis.PDE.HyperbolicDispersion`, Appendix A)**:
  `SymmetricHyperbolic.hersh_unstable_root_count` and `SymmetricHyperbolic.existsUnique_hersh_unstable_root`
  prove Hersh's lemma for general `m × m` symmetric hyperbolic half-space systems with the
  1-shock signature; `SymmetricHyperbolic.oneShock_isBoundedHalfSpaceMode_iff` and
  `SymmetricHyperbolic.oneShock_lopatinskiDet_ne_zero_iff_noBoundedMode` characterize bounded
  half-space modes via the Lopatinski determinant.
- **7 × 7 dispersion factorization and Lopatinski determinant (§3)**:
  `dispMat_det_eq` establishes `(37)`, `lamPlus_unique_dispMat` and
  `lamPlus_isSimple_dispersionPoly` establish uniqueness and simplicity of `λ⁺`, `linBMat_mulVec_uTilde0`
  and `linA₁C_mulVec_uTilde0` construct the boundary nullvector `Ũ₀` and `𝒜₁ Ũ₀`, `lopatinskiMat_det_eq`
  and `lopatinskiMat_det_ne_zero_iff_eq86Poly` reduce `det 𝔏 ≠ 0` to `eq86Poly ≠ 0` on `η ≥ 0`,
  and `lopatinskiMat_det_ne_zero_iff_noBoundedMode` specializes Appendix A to the 7 × 7 problem.
- **Lopatinski conditions and main stability theorem (Definitions 3.1–3.2, Theorem 2.1)**:
  `SatisfiesLopatinskiCondition` (Definition 3.1) and `SatisfiesUniformLopatinskiCondition`
  (Definition 3.2, with boundary limit `tendsto_lamPlus_nhdsWithin_zero` / `limUnder_lamPlus_eq`)
  formalize the spectral stability notions. `theorem_2_1_spectral`, `theorem_2_1_of_lax_conditions`,
  and `theorem_2_1_rectilinear_shock_stability` (Theorem 2.1) establish under `(14)` and `(15)`
  that violent instability never occurs (`η > 0`), uniform stability is equivalent to `(25)`
  (and to `(27)` / `(40)` `K < K₁ + K₂`), and violation of `(25)` yields weak stability.
  Both sufficiency (`eq86Poly_lamPlusZero_ne_zero_of_lt`) and necessity (`weak_stability_root_exists`)
  are proved directly by spectral analysis without appealing to external energy-method references.
- **Corollaries, second transition, and joint non-vacuity**:
  Includes `dDiscrim_pos_of_admissible`, `uniformStabilityCondition_zero_fcal` (Majda's gas-dynamics
  condition `M² (R - 1) < 1`, `(28)`), `isUniformlyStableShock_of_compressive_bound`,
  `isUniformlyStableShock_of_rarefaction`, `isUniformlyStableShock_iff_of_ell0_eq_zero`,
  `deltaMinus_root_exists_of_ge_k3_add_k2`, and explicit non-vacuity witnesses for smooth constraint
  preservation (`proposition_1_1_sample_nonvacuous`), uniform stability (`uniformlyStable_sample_nonvacuous`),
  weak stability (`weaklyStable_sample_nonvacuous`), and non-diagonal shear deformation (`shearSampleShockParams`).

**Boundary note**: Discussion remarks in the paper referring to external variable-coefficient energy
estimates `(26)` and local-in-time nonlinear well-posedness from earlier works, as well as the
open problem of nonlinear structural stability of weakly stable elastic shocks, are background
context rather than theorems proved in the paper.

## Module Inventory

| Module | Contents |
| :--- | :--- |
| [`PaperLib.Analysis.PDE.HyperbolicDispersion`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/HyperbolicDispersion.lean) | Paper-independent `m × m` 1-shock dispersion theory, Hersh's lemma, bounded half-space modes, and Lopatinski determinant characterization (`SymmetricHyperbolic`) |
| [`Papers.arxiv_2102_08916.Defs`](Papers/arxiv_2102_08916/Defs.lean) | States, matrices `(5)`, Rankine–Hugoniot `(7)`, Lax conditions `(12)`, smooth shock solutions, rectilinear shock parameters `(13)`, dimensionless criteria, and `sampleShockParams` |
| [`Papers.arxiv_2102_08916.ConstraintPreservation`](Papers/arxiv_2102_08916/ConstraintPreservation.lean) | `(4) ↔ (5)` equivalence, `(12) + (13) ⇒ (14) ∧ (15)`, and Proposition 1.1 (`proposition_1_1_constraint_preservation`) |
| [`Papers.arxiv_2102_08916.StabilityAlgebra`](Papers/arxiv_2102_08916/StabilityAlgebra.lean) | Equivalences `(25) ↔ (27) ↔ (40)`, `𝒟 > 0`, `(45)–(48)` analysis, `no_violent_instability`, boundary limits `η → 0⁺`, and `weak_stability_root_exists` |
| [`Papers.arxiv_2102_08916.LinearizedSystem`](Papers/arxiv_2102_08916/LinearizedSystem.lean) | Non-degeneracy (`𝔐 > 0`, `det ℱ ≠ 0`), linearized problem `(16)–(23)`, front elimination `(30)`, matrix form `(29), (31)`, and 1-shock signature |
| [`Papers.arxiv_2102_08916.LinearizationBridge`](Papers/arxiv_2102_08916/LinearizationBridge.lean) | First-variation and scaling bridge `(8), (7) ⇝ (16)–(23)` with concrete wave/boundary non-vacuity witnesses |
| [`Papers.arxiv_2102_08916.LopatinskiDeterminant`](Papers/arxiv_2102_08916/LopatinskiDeterminant.lean) | Dispersion factorization `(37)–(38)`, simplicity of `λ⁺`, `Ũ₀`, `𝒜₁ Ũ₀`, `det 𝔏` formula, and Appendix A bounded-mode equivalence |
| [`Papers.arxiv_2102_08916.MainTheorem`](Papers/arxiv_2102_08916/MainTheorem.lean) | Definitions 3.1–3.2, Theorem 2.1, §2 corollaries, second transition `K ≥ K₃ + K₂`, admissible-shock discrepancy witnesses, and joint non-vacuity witnesses |
| [`Papers.arxiv_2102_08916`](Papers/arxiv_2102_08916/) | Top-level paper entry module re-exporting all modules above |

## Formalization Notes

This section records three local formula discrepancies in the compiled preprint `main.tex`
(`arXiv:2102.08916v1`, 2021-02-17, Yuri Trakhinin, *On weak stability of shock waves in 2D
compressible elastodynamics*), together with admissible-shock counterexamples and the verified
identities formalized in Lean 4 under standard Lean axioms.

### 1. Missing `-\mathcal{F}_{12} s` term in the sixth component of `\widetilde{U}_0`

- **Source location**: `main.tex`, §3, lines 432–434 (display formula
  for the 7-vector `\widetilde{U}_0 = (p, v_1, v_2, F_{11}, F_{21}, F_{12}, F_{22})` solving `(34)`).
- **Printed formula**: The sixth component (`0`-based `Fin 7` index `5`, corresponding to `F₁₂`) of
  `\widetilde{U}_0` is printed as
  $$i\Big(\frac{a_0\mathcal{F}_{22}}{R}+\frac{\ell_0\mathcal{F}_{12}}{M^2}\Big)\omega,$$
  omitting the `-\mathcal{F}_{12} s` term that appears by symmetry with the fourth component
  (`0`-based `Fin 7` index `3`, corresponding to `F₁₁`),
  `-\mathcal{F}_{11} s + i(\dots)\omega`, from the boundary relation
  `F_{12} + \mathcal{F}_{12} p - (\mathcal{F}_{22}/R) v_2 = 0` in `(22)`.
- **Mathematical repair**: Restoring `-\mathcal{F}_{12} s` in the sixth component (`0`-based index
  `5`) yields the true kernel vector `uTilde0` (`LopatinskiDeterminant.lean`), verified to satisfy
  `(34)` identically in `linBMat_mulVec_uTilde0` and to span the entire 1-dimensional kernel in
  `linBMat_mulVec_eq_zero_iff`.
- **Counterexample witness**: `uTilde0Printed_erratum_witness` (`MainTheorem.lean`, using
  `uTilde0Printed_mulVec_ne_zero` from `LopatinskiDeterminant.lean`) exhibits the explicit admissible
  non-diagonal rectilinear shock `shearSampleShockParams` (`IsAdmissibleRectilinearShock`,
  `M = 1`, `R = 2`, `ℱ = !![1/2, 1/2; 0, 1]`, `s = 1`, `ω = 0`) for which the printed vector
  `uTilde0Printed` fails `(s 𝔅₀ + i ω 𝔅₂ + 𝔅₃) Ũ₀ = 0`.

### 2. Exponent typo `M - M_1^2` instead of `M^2 - M_1^2` in the third component of `\mathcal{A}_1 \widetilde{U}_0`

- **Source location**: `main.tex`, §3, line 438 (display formula for
  `\mathcal{A}_1 \widetilde{U}_0`).
- **Printed formula**: The third component (`0`-based `Fin 7` index `2`, corresponding to `v_2`)
  inside `\mathcal{A}_1 \widetilde{U}_0` is printed as `i R (M - M_1^2) \omega`.
- **Mathematical repair**: Direct multiplication using `(29)` and the repaired `uTilde0` gives
  `i R (M^2 - M_1^2) \omega` in the third component (`0`-based index `2`), matching the factor
  `R(M^2 - M_1^2)` appearing two lines below in `\det \mathfrak{L}` (line 445). This is formalized
  as `a1UTilde0` and proved equal to `linA₁C M ℱ *ᵥ uTilde0 M R ℱ s w` in `linA₁C_mulVec_uTilde0`
  (`LopatinskiDeterminant.lean`).
- **Counterexample witness**: `a1UTilde0Printed_erratum_witness` (`MainTheorem.lean`, using
  `a1UTilde0Printed_ne` from `LopatinskiDeterminant.lean`) verifies on the admissible shock
  `sampleShockParams` (`IsAdmissibleRectilinearShock`, `M = √3 / 2`, `R = 2`,
  `ℱ = diag(1/2, 1)`, `s = 0`, `ω = 1`) that `a1UTilde0Printed` differs from
  `linA₁C M ℱ *ᵥ uTilde0 M R ℱ s w`.

### 3. Printed threshold `K = K_3 + K_1` / `K \ge K_3 + K_1` instead of `K = K_3 + K_2` / `K \ge K_3 + K_2`

- **Source location**: `main.tex`, §3, lines 565 and 569 (discussion
  of the second transition point associated with `\xi_* = \xi_*^-`).
- **Printed statement**: While line 563 correctly derives the two transition points `K = K_1 + K_2`
  and `K = K_3 + K_2` from `\lambda^2 = (K_2 - K)\omega^2 / \beta^2` (`(50)`) and
  `\delta_* = -\sqrt{K_3}/\beta` (`(56)`), lines 565 and 569 repeatedly print `K = K_3 + K_1` and
  `K \ge K_3 + K_1` as the transition point and emergence condition for the lower hyperbolic branch
  root `(i\xi, i\delta^-)`.
- **Mathematical repair**: Substituting `\delta_* = -\sqrt{K_3}/\beta` into `(50)` (`\omega = 1`)
  gives `K_3 / \beta^2 = (K - K_2) / \beta^2`, hence `K = K_3 + K_2`, and the condition
  `\delta^- \le -\sqrt{K_3}/\beta` yields `K \ge K_3 + K_2`. This sharp existence threshold is
  proved in `deltaMinus_root_exists_of_ge_k3_add_k2` (`MainTheorem.lean`).
- **Counterexample witness**: `printed_k3_add_k1_erratum_witness` (`MainTheorem.lean`) constructs
  the explicit admissible rectilinear 1-shock `k3k1SampleShockParams` (`IsAdmissibleRectilinearShock`,
  `ρ(p) = 1 + (25/24)p`, `M = 5/7`, `R = 49/24`, `ℱ = diag(1/7, 25/7)`) satisfying
  `K = K_3 + K_1 = 674/49 < 1011/49 = K_3 + K_2`, and proves that `(48)` has no root
  `(i\xi, i\delta^-(\xi))` for any `\xi \le \xi_*^-`.

### Minor Editorial Notes

For completeness, the following harmless typographical slips in `main.tex` were handled silently
without altering any mathematical statement:

- `main.tex:240`: reads "the upstream downstream Mach numbers respectively" (missing "and").
- `main.tex:377`: writes `\mathfrak{B}_{\alpha}` (`\alpha = \overline{0,2}`), whereas `(31)` on
  line 375 uses `\mathfrak{B}_0, \mathfrak{B}_2, \mathfrak{B}_3`.
