# Mean Field Game Equations with Underlying Jump-Diffusion Process

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Olga Rozanova and Ilnar Manapov, *"Mean field game equations with
underlying jump-diffusion process"* (`arXiv:2108.00244v1`).

## Formalization Notes

The notes below record discrepancies observed in the compiled text of Olga Rozanova and Ilnar Manapov,
*"Mean field game equations with underlying jump-diffusion process"*, `arXiv:2108.00244v1`
(`Rozanova_Manapov_corr.tex`, lines 1–639 stopping at
`\end{document}`). Each item states the printed display, explains the discrepancy, and points to a
compiling Lean counterexample on genuine intended-domain objects in
[`SourceErrata.lean`](Papers/arxiv_2108_00244/SourceErrata.lean) alongside the amended theorem.

---

### 1. Nonlocal Jump Term Sign and Integration Domain (`Section 1.1`, Eqs. `(2)`–`(4)`)

- **Source location**: `Rozanova_Manapov_corr.tex` line 110 (Eq. `(2)`, generator),
  line 148 (Eq. `(3)`), and line 149 (Eq. `(4)`).
- **Printed statement**: Eq. `(2)` prints the nonlocal integral
  `∫_ℝ (Φ(x - z) - Φ(x)) p(z) dz`, and Eqs. `(3)`–`(4)` restrict the integration interval to `0..x`:
  `∫_0^x Φ(x - z) p(z) dz - Φ(x)` and `∫_0^x m(x - z) p(z) dz - m(x)` (whereas Eq. `(11)`
  at line 240 restores `∫_{-∞}^∞ m(t, x - z) p(z) dz - m`).
- **Note**: Because the underlying SDE `(1)` (`dX_s = α_s ds + δ dW_s + λ dΓ_s`) adds
  positive jumps drawn from `p(z)` in the forward generator `Φ(t, x + z) - Φ(t, x)` integrated
  over `ℝ` (with adjoint KFFP term `∫_ℝ (m(t, x - z) - m(t, x)) p(z) dz`), restricting Eqs. `(3)`
  and `(4)` to `∫_0^x` drops the nonlocal operator at negative `x`, and writing `Φ(x - z) - Φ(x)`
  in Eqs. `(2)`–`(3)` flips the sign of `-2 λ M A` in Eq. `(10)`. Note also that in
  the proof of Theorem 2 (`Rozanova_Manapov_corr.tex` line 301), prose writes `λ / k` in place of
  `λ M` (the special-case mean of an exponential density `k e^{-k z}` for `z ≥ 0` rather than
  general `p`).
- **Counterexample**: [`erratum_eq3_hjb_nonlocal_term`](Papers/arxiv_2108_00244/SourceErrata.lean) shows for `Φ(t, x) = x²`
  and `p = expJumpDensity` at `x = -2` that `∫ z in 0..(-2), (Φ(0, -2 - z) - Φ(0, -2)) p(z) = 0`
  whereas the forward generator integral over `ℝ` equals `-2 ≠ 0`, and that `Φ(x - 1) - Φ(x)`
  vs `Φ(x + 1) - Φ(x)` flips the linear `x`-coefficient by `-4 A x`.
- **Amended formalization**: `hjbGenerator`, `hjbOperator`, `kffpOperator`, `SatisfiesKffpPde`,
  `SatisfiesLinearizedKffpPde`, and `lemma1_hjb_quadratic_reduction` in
  [`HjbRiccati.lean`](Papers/arxiv_2108_00244/HjbRiccati.lean) integrate over `ℝ` with forward shift `Φ(t, x + z)` in HJB
  and adjoint backward shift `m(t, x - z)` in KFFP, matching Eqs. `(10)` and `(11)`.

---

### 2. Characteristic Jump-Term Sign in Fourier KFFP Equations (`Section 2.1`, Eqs. `(13)`–`(14)`)

- **Source location**: `Rozanova_Manapov_corr.tex` line 252 (Eq. `(13)`) and
  lines 264–265 (Eq. `(14)`).
- **Printed statement**: Eq. `(13)` prints `+ (\hat{p}(\omega) - 1) \lambda` inside the LHS of the
  characteristic PDE
  `∂_t mhat - 2 A(t) ω ∂_ω mhat + ((δ² / 2) ω² + i B(t) ω + (phat(ω) - 1) λ) mhat = 0`,
  and Eq. `(14)` prints `+ (\hat{p}(\mathcal{R}) - 1) \lambda` inside the negative integral
  exponent of `\hat{\mathcal{G}}(t, \omega)`.
- **Note**: Taking the Fourier transform of the spatial KFFP jump term
  `-λ (∫_{-∞}^∞ m(t, x - z) p(z) dz - m)` in Eq. `(11)` produces `- (phat(ω) - 1) λ mhat` on the
  LHS of `(13)` and `- (phat(R) - 1) λ` inside the bracket of `(14)` under either standard Fourier
  sign convention (`∫ e^{i ω x} f(x) dx` or `∫ e^{-i ω x} f(x) dx`). With the printed `+` sign,
  differentiating `\hat{\mathcal{G}}(t, \omega)` at `ω = 0` yields first moment
  `∫_0^t e^{2 R(t, η)} (B(η) - λ M) dη`, flipping `+λ M` to `-λ M`.
- **Counterexample**: [`erratum_kffp_char_jump_sign`](Papers/arxiv_2108_00244/SourceErrata.lean) evaluates the printed
  exponent at `A ≡ 0, B ≡ 0, δ = 0, λ = 1, p = expJumpDensity, t = 1` under both Fourier sign
  conventions (`-i ∂_ω G(1, 0)` and `+i ∂_ω G(1, 0)`), obtaining `-1 ≠ +1`, whereas both the
  repaired `fundamentalCharFun` first moment and the compound Poisson process expectation
  `∫ ω, canonExpJump 1 ω` equal `+1`.
- **Amended formalization**: `fundamentalCharExponent`, `fundamentalCharFun`,
  `fundamentalCharFun_pde`, and `hasDerivAt_fundamentalCharFun_zero` in
  [`KffpCharacteristic.lean`](Papers/arxiv_2108_00244/KffpCharacteristic.lean).

---

### 3. Missing Initial-Expectation Transport Factor (`Section 2.1`, Eq. `(15)` / Theorem 1 and Eq. `(17)` / Theorem 2)

- **Source location**: `Rozanova_Manapov_corr.tex` lines 273–275 (Theorem 1, Eq. `(15)`),
  lines 284–287 (proof of Theorem 1), and lines 294–297 (Theorem 2, Eq. `(17)`).
- **Printed statement**: Theorem 1's proof sets `mhat(t, ω) = Ghat(t, ω) mhat₀(ω)` and writes
  `E(t) = ∫_0^t exp (2 ∫_η^t A(τ) dτ) (B(η) + λ M) dη + E(0)`. Theorem 2 repeats the same
  formula for `E(T)` alongside `E''(t) + 2 a E(t) = -b(t)` and `E(0) = x₀` (with the proof step at
  line 301 also writing `λ / k` in place of `λ M`).
- **Note**: Because the KFFP characteristic transport term `-2 A(t) ω ∂_ω mhat` moves
  initial frequencies along characteristics, solving the PDE `(13)` with `mhat(0, ω) = mhat₀(ω)`
  requires evaluating `mhat₀` along the transported frequency:
  `mhat(t, ω) = Ghat(t, ω) mhat₀(ω exp (2 ∫_0^t A(τ) dτ))`. Differentiating at `ω = 0` yields the
  factor `exp (2 ∫_0^t A(τ) dτ)` multiplying `E(0) = x₀`. Without this factor, `E(t)` violates the
  first-order ODE `E' = 2 A E + B + λ M` and the Robin terminal condition `E'(T) = 2 A_T E(T) +
  B_T + λ M` whenever `E(0) ≠ 0` and `∫_0^t A ≠ 0`.
- **Counterexample**: [`erratum_thm1_thm2_missing_initial_transport`](Papers/arxiv_2108_00244/SourceErrata.lean) exhibits two
  disproofs: (1) on the non-degenerate jump-diffusion SDE `canonAffineJumpDiffusion` (`A ≡ 1`,
  `B ≡ 2`, `X₀ = 3`, `T = 1`, `expJumpDensity`), the true expectation at `t = 1` is
  `(9 / 2) e² - 3 / 2 ≠ (3 / 2) e² + 3 / 2`; (2) on `a = 0, b = 0, A_T = -1, B_T = 0, T = 1,
  x₀ = 1` (`A(t) = -1 / (3 - 2 t)`), the exact BVP solution `E(t) = (3 - 2 t) / 3` satisfies
  `E'(1) = -2 / 3 = 2 A_T E(1)` with `E(1) = 1 / 3`, whereas the unscaled formula gives `1`.
- **Amended formalization**: `expectationTrajectory`, `kffpCharSolution`,
  `characteristic_flow_expectation`, `theorem1_jumpDiffusion_expectation`
  ([`KffpCharacteristic.lean`](Papers/arxiv_2108_00244/KffpCharacteristic.lean)), and `theorem2_expectation_ode_and_bvp`
  ([`ExpectationODE.lean`](Papers/arxiv_2108_00244/ExpectationODE.lean)).

---

### 4. Closed-Form `B(t)` and Terminal Expectation `E(T)` for `a > 0` (`Section 2.1`, lines 331–341)

- **Source location**: `Rozanova_Manapov_corr.tex` lines 331 and 337–341 (`a > 0` case of Section
  2.1, Eq. `(18)`).
- **Printed statement**: Prints
  `B(t) = -(b / √(2 a)) tan θ + (b A_T + a B_T) / (√(a (a + 2 A_T²)) cos θ) + (1 - √a / (√(a + 2 A_T²) cos θ)) λ M`
  and prints Eq. `(18)` for `E(T)` as
  `-b / (2 √(a (a + 2 A_T²)) cos θ(0, T)) + ((b A_T + a B_T) / (√(2 a) (a + 2 A_T²))) tan θ(0, T) + (A_T - √(a / 2)) λ M / (a + 2 A_T²)`.
- **Note**: In `B(t)`, matching `B' + 2 A B = -2 λ M A - b` requires `+ (b / √(2 a)) tan θ`,
  `a B_T - b A_T` in the `cos θ` numerator, and `- (1 - √a / (√(a + 2 A_T²) cos θ)) λ M`; at
  `a = 2, b = 2, λ = 0, M = 0, A_T = 0, B_T = 0, T = 0`, the printed `B(t)` has derivative `+2` at
  `t = 0` rather than `-b = -2`. In Eq. `(18)`, compared with the exact value
  `posCaseTerminalExpectation`, the printed display omits `2 a x₀` and writes `-b` instead of `+b`
  in the `1 / cos θ(0, T)` numerator (`(b + 2 a x₀) / (2 √(a (a + 2 A_T²)) cos θ(0, T))`), writes
  `b A_T + a B_T` instead of `-b A_T + a (B_T + λ M)` in the `tan θ(0, T)` numerator (flipping the
  sign of `b A_T` and omitting `a λ M`), and writes `(A_T - √(a / 2)) λ M / (a + 2 A_T²)` in place
  of `-(b + 2 A_T (B_T + λ M)) / (2 (a + 2 A_T²))`; in particular, at `T = 0` with `x₀ = 1, b = 0,
  λ = 0, B_T = 0`, printed Eq. `(18)` evaluates to `0 ≠ 1 = E(0)`.
- **Counterexample**: [`erratum_posCase_B_and_ET`](Papers/arxiv_2108_00244/SourceErrata.lean).
- **Amended formalization**: `posCaseRiccatiB`, `posCaseTerminalExpectation`, `posCaseExpectation`,
  `posCase_solves_riccati_and_B`, and `posCase_terminalExpectation_eq` in
  [`ExpectationODE.lean`](Papers/arxiv_2108_00244/ExpectationODE.lean).

---

### 5. Closed-Form Phase Angle `θ(t, T)`, `A(t)`, `B(t)`, and `E(T)` for `a < 0` (`Section 2.1`, lines 350–357)

- **Source location**: `Rozanova_Manapov_corr.tex` lines 350–357 (`a < 0` case of Section 2.1).
- **Printed statement**: Prints `θ(t, T) = artanh (√(2 / (-a)) A_T) + √(-2 a) (T - t)`, writes
  `-a + 2 A_T²` inside denominators of `B(t)` and `E(T)` alongside sign/coefficient discrepancies on
  the `b`, `B_T`, and `λ M` terms, and omits `x₀` in `E(T)`.
- **Note**: Because `(artanh (√(2 / (-a)) A_T))` has derivative `1` with respect to `A_T`,
  matching the terminal ODE `A' = -a - 2 A² = (-a) sech² θ` requires the minus sign
  `θ(t, T) = artanh (√(2 / (-a)) A_T) - √(-2 a) (T - t)`; the printed `+` sign gives
  `A'(1) = -2 ≠ +2` at `a = -2, A_T = 0, T = 1`. In addition, the normalizing identity for
  `cosh (artanh u)` introduces `-a - 2 A_T²` (not `-a + 2 A_T²`), so at `A_T = 1/2, B_T = 1, T = 0`
  the printed `B(0)` is negative (`-√(3 / 5) ≠ 1 = B_T`).
- **Counterexample**: [`erratum_negCase_angle_B_and_ET`](Papers/arxiv_2108_00244/SourceErrata.lean).
- **Amended formalization**: `negCaseAngle`, `negCaseRiccatiA`, `negCaseRiccatiB`,
  `negCaseTerminalExpectation`, `negCase_solves_riccati_and_B`, and
  `negCase_terminalExpectation_eq` in [`ExpectationODE.lean`](Papers/arxiv_2108_00244/ExpectationODE.lean).

---

### 6. Sign in Feedback Optimal Share and Missing Squares in Reduced Merton HJB PDE (`Section 3`, Eq. `(22)`)

- **Source location**: `Rozanova_Manapov_corr.tex` lines 413–420 (Eq. `(22)`).
- **Printed statement**: Prints `h(t, v) = ((μ - r) ∂_v Φ) / (v σ² ∂²_{vv} Φ)` without the minus
  sign, and prints the reduced HJB PDE as
  `∂_t Φ + r v ∂_v Φ - ((μ - r) ∂_v Φ) / (2 σ² ∂²_{vv} Φ) = 0`, omitting the squares on `(μ - r)`
  and `∂_v Φ`.
- **Note**: Since `∂_v Φ > 0` and `∂²_{vv} Φ < 0`, maximizing `(μ - r) v ∂_v Φ h + (1 / 2)
  σ² v² ∂²_{vv} Φ h²` yields `h_* = -((μ - r) ∂_v Φ) / (v σ² ∂²_{vv} Φ)` and reduced equation
  `∂_t Φ + r v ∂_v Φ - ((μ - r)² (∂_v Φ)²) / (2 σ² ∂²_{vv} Φ) = 0`. Evaluating at the paper's own
  log-utility solution `Φ(t, v) = log v + 2 (1 - t)` (`r = 0, μ = 2, σ = 1, q = 0, T = 1`) at
  `t = 0, v = 1` gives `h_printed = -2 ≠ +2 = h_*` (with generator value `-8 ≠ 0`) and
  `pde_printed = -1 ≠ 0`.
- **Counterexample**: [`erratum_merton_feedback_and_pde`](Papers/arxiv_2108_00244/SourceErrata.lean).
- **Amended formalization**: `merton_pointwise_hjb_optimal` and `merton_explicit_hjb_solution` in
  [`MertonBehavioralMFG.lean`](Papers/arxiv_2108_00244/MertonBehavioralMFG.lean).

---

### 7. Global Existence Boundary Inequalities in Collective MFG (`Section 3`, lines 497–499)

- **Source location**: `Rozanova_Manapov_corr.tex` lines 497–499 (Eqs. `(24)`–`(25)`).
- **Printed statement**: States that solutions to `(24)`–`(25)` exist for all `T > 0` if and only
  if the strict inequalities `β R - γ < 0` and `R < √((γ - β R) / 2)` hold.
- **Note**: Global solutions of the HJB–Riccati system exist for all `T > 0` iff the weak
  inequalities `β R - γ ≤ 0` (`a ≤ 0`) and `R ≤ √((γ - β R) / 2)` hold. Both omitted boundary
  cases—`β R - γ = 0` with `R = 0` (constant equilibrium `A ≡ 0`) and `β R - γ < 0` with
  `R = √((γ - β R) / 2)` (constant equilibrium `A ≡ R`)—admit global solutions for all `T > 0`.
- **Counterexample**: [`erratum_behavioral_mfg_global_existence_boundary`](Papers/arxiv_2108_00244/SourceErrata.lean).
- **Amended formalization**: `riccati_global_existence_iff` and `collectiveMfg_global_existence_iff`
  in [`MertonBehavioralMFG.lean`](Papers/arxiv_2108_00244/MertonBehavioralMFG.lean).

---

### 8. Missing Factor `x` in Expanded Consensus Penalty (`Section 4`, item `2.`, line 522)

- **Source location**: `Rozanova_Manapov_corr.tex` line 522 (Section 4, bold numbered item `2.`).
- **Printed statement**: Expands `g = -γ (x - E(t))²` as `-γ x² + 2 γ E(t) - γ E(t)²`.
- **Note**: The linear term omits the factor `x` (`2 γ E(t) x`), though the immediately
  following coefficients `a = -γ, b₁ = 2 γ, b₂ = b₀ = 0` are exact. At `(γ, E(t), x) = (1, 1, 2)`,
  `-γ (x - E(t))² = -1` whereas `-γ x² + 2 γ E(t) - γ E(t)² = -3`.
- **Counterexample**: [`erratum_section4_consensus_expansion`](Papers/arxiv_2108_00244/SourceErrata.lean).
- **Amended formalization**: `section4_consensus_penalty_linear_expectation` in
  [`MertonBehavioralMFG.lean`](Papers/arxiv_2108_00244/MertonBehavioralMFG.lean).

## Source & Attribution

- **Title**: *Mean field game equations with underlying jump-diffusion process*
- **Author(s)**: Olga Rozanova, Ilnar Manapov
- **Copyright**: Copyright © 2021 Olga Rozanova, Ilnar Manapov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.00244 (`arXiv:2108.00244v1`); DOI: https://doi.org/10.1063/5.0100745; arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled Source & Analytical Scope**: The formalization covers the compiled manuscript
  `Rozanova_Manapov_corr.tex` (lines 1–639, stopping strictly at
  `\end{document}`), including Section 1.1's jump-diffusion SDE, HJB PDE, and spatial KFFP PDE
  (`SatisfiesHjbPde`, `SatisfiesKffpPde`, `SatisfiesLinearizedKffpPde`), Section 2.1's Lemma 1,
  Remark 1, Example 1, Theorem 1, Theorem 2, Corollary 1, and explicit `a > 0` / `a < 0` / `a = 0`
  solutions, Section 3's Merton HARA portfolio problem and collective investor-opinion MFG
  reduction, and Section 4 (bold numbered item `2.`)'s consensus-penalty degeneracy, together with
  non-degenerate intended-domain probability-space, Gaussian pure-diffusion density, and
  parameter-regime witnesses. Matching Section 2.1 and Section 4 (bold numbered item `1.`) of the
  paper, classical spatial KFFP PDE predicates (`Eqs. (4), (11), (25)`), their quadratic drift
  specialization, and an evolving Gaussian pure-diffusion density solution are formalized directly,
  whereas the distributional Dirac initial condition `m₀(x) = δ(x)` (`Eq. (12)`) and general
  jump-diffusion spatial density evolution are analyzed via the Fourier characteristic function
  `mhat(t, ω)` (`Eqs. (13)–(14)`), filtered jump-diffusion SDE expectation (`Theorem 1`), and
  HJB–Riccati ODE global-existence criterion (`collectiveMfg_global_existence_iff`), without
  claiming classical spatial PDE solutions of `(24)`–`(25)` for arbitrary initial densities `m₀`.
  In `ExpectationODE.lean`, `posCaseExpectation_wiener_and_jump_amplitude` specializes jump-amplitude
  monotonicity to `(AT = 0, BT = 0, x₀ = -b / (2 a))` (as destructive interference can reduce
  amplitude for general terminal/initial data), and `negCase*` inherits the paper's `artanh`
  domain `|AT| < √(-a / 2)` while `riccati_global_existence_iff` and
  `collectiveMfg_global_existence_iff` cover all `AT ≤ √(-a / 2)`.
- **Discrepancies Repaired**: Eight sign, characteristic-transport, integration-bound, and
  boundary-inequality discrepancies in `arXiv:2108.00244v1` are documented with sharp repaired
  theorems and compiling counterexamples in `## Formalization Notes` and
  `Papers/arxiv_2108_00244/SourceErrata.lean`.

## Section-to-Module Mapping

| Compiled Source Section | Main Items | Lean Module |
|:--- |:--- |:--- |
| Section 1.1 & Section 2.1 (Eqs. `(2)`–`(11)`) | Jump densities, HJB & spatial KFFP PDEs, Lemma 1, Remark 1, Example 1 | [`Papers/arxiv_2108_00244/HjbRiccati.lean`](Papers/arxiv_2108_00244/HjbRiccati.lean) |
| Section 2.1 (Eqs. `(13)`–`(15)`, Thm. 1) | KFFP characteristic flow, compound Poisson moments, Theorem 1 | [`Papers/arxiv_2108_00244/KffpCharacteristic.lean`](Papers/arxiv_2108_00244/KffpCharacteristic.lean) |
| Section 2.1 (Eqs. `(16)`–`(18)`, Thm. 2, Cor. 1) | Expectation BVP, singularity cancellation, Cor. 1, `a > 0`, `a < 0`, `a = 0` | [`Papers/arxiv_2108_00244/ExpectationODE.lean`](Papers/arxiv_2108_00244/ExpectationODE.lean) |
| Section 3 & Section 4 (item `2.`) | Merton HARA portfolio, Gaussian KFFP witness, collective MFG Riccati regimes, consensus penalty | [`Papers/arxiv_2108_00244/MertonBehavioralMFG.lean`](Papers/arxiv_2108_00244/MertonBehavioralMFG.lean) |
| Sections 1.1 & 2.1 realization | Canonical Brownian + exponential compound Poisson SDE solution (`X₀ = 3`) | [`Papers/arxiv_2108_00244/JumpDiffusionWitness.lean`](Papers/arxiv_2108_00244/JumpDiffusionWitness.lean) |
| Sections 1–4 counterexamples & regimes | Collective MFG regime witnesses & eight formalization notes counterexamples | [`Papers/arxiv_2108_00244/SourceErrata.lean`](Papers/arxiv_2108_00244/SourceErrata.lean) |
