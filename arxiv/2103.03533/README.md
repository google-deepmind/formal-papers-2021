# Formalization of `arXiv:2103.03533`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dirk Hennig, *Existence and congruence of global attractors for damped and
forced integrable and nonintegrable discrete nonlinear Schrödinger equations* (`arXiv:2103.03533v1`,
DOI `10.1007/s10884-021-10104-3`), under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`). All sound definitions and results of Sections I–V are formalized in full (including
sharp repaired statements for Lemmas IV.1 and IV.2), while Theorem VI.1 is formally disproved
under standard Lean axioms (`Papers.arxiv_2103_03533.not_congruence_attractors`; see
`## Formalization Notes`).

## Formalization Notes

Statement and proof-detail discrepancies observed while formalizing Dirk Hennig, *Existence and
congruence of global attractors for damped and forced integrable and nonintegrable discrete nonlinear
Schrödinger equations* (`main.tex`, `arXiv:2103.03533v1`, DOI
`10.1007/s10884-021-10104-3`). All counterexample and disproof theorems below are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section VI, Theorem VI.1 (Eq. (41), `main.tex:941-947`)

- **Compiled claim**: Under hypotheses `(I)–(III)` — namely `(I)` `ψ₀ = φ₀ ∈ B ⊆ B_{R_μ}`,
  `(II)` `(2/δ)‖g‖_{ℓ²} ≤ ‖φ₀‖_{ℓ²} ≤ K_φ ε` (Eq. (12)) with `K_φ ε ≤ R_μ`, and `(III)` the
  hypotheses Eq. (19) (`δ² < 3 ∑ |g_n|^{4/3}`) and Eq. (23)
  (`0 < ‖ψ(0)‖_{ℓ²}² ≤ R_μ² < δ/(4μ)`) — Theorem VI.1 asserts that the restricted dfAL attractor
  `𝒜_μ` and the global dfDNLS attractor `𝒜_γ` satisfy `dist(𝒜_μ, 𝒜_γ) = 0` (Eq. (41)).
- **Mathematical obstruction**:
  1. Even with `μ = γ = 1` (and under the repaired forcing-to-radius condition
     `(4/δ)‖g‖² / (δ - 4μR_μ²) < r² < R_μ²` needed for Section IV), the nonlocal cubic term
     `μ|z_n|²(z_{n+1} + z_{n-1})` and the local cubic term `γ|z_n|²z_n` do not vanish identically on
     nonzero attractors and therefore support distinct invariant sets. For `μ = γ = 1`, `δ = 10`,
     `R_μ = 1`, `r = 3/4`, `r̃ = 1`, and the finitely supported box equilibrium
     `Papers.arxiv_2103_03533.witnessZ` (`640⁻¹` on `[-5000, 5000]`) with forcing
     `Papers.arxiv_2103_03533.witnessG` (`main.tex` equilibrium `alField 1 10 witnessG witnessZ = 0`),
     every standing assumption, repaired Section IV/V condition, and condition `(I)–(III)` holds
     with `B = {singleSite 0 (1/2)}`, `K_φ = 1`, `ε = 1/2`, yet
     `witnessZ ∈ restrictedALAttractor 1 10 1 witnessG` while
     `witnessZ ∉ dnlsAttractor 1 10 witnessG` (the dfDNLS contraction regime forces every attractor
     element to be a dfDNLS equilibrium, whereas `alField` and `dnlsField` differ at site `1` by
     `-i / 640³ ≠ 0`).
  2. In the argument of `main.tex:970-989`, `T_μ(ξ)` and `T_γ(ξ)` depend on the initial set `B`,
     which itself is constrained by `‖φ₀‖ ≤ K_φ ε` as `ε → 0⁺`, so holding `t₀ ≥ max(T_μ, T_γ)`
     fixed while sending `ε → 0⁺` in Theorem III.1 is not justified.
- **Formalization**:
  - `Papers.arxiv_2103_03533.nonvacuous_congruence_hypotheses` (`Congruence.lean`): proves joint
    non-vacuity of all standing, repaired Section IV/V, and Theorem VI.1 `(I)–(III)` hypotheses
    together with `0 < Metric.hausdorffSemidist 𝒜_μ 𝒜_γ`, `0 < Metric.hausdorffDist 𝒜_μ 𝒜_γ`, and
    `𝒜_μ ≠ 𝒜_γ`.
  - `Papers.arxiv_2103_03533.not_congruence_attractors` (`Congruence.lean`): universal disproof
    of Theorem VI.1 under standard Lean axioms.
  - No downstream theorems depend on Theorem VI.1 (it is the final theorem of the paper).

### 2. Section IV, Lemma IV.1 (Eqs. (19)–(20), `main.tex:595-636`)

- **Note**: Lemma IV.1 assumes `δ² < 3 ∑_{n ∈ ℤ} |g_n|^{4/3}` (Eq. (19), `main.tex:600`) and asserts
  that `-2δ‖ψ‖_{ℓ²}² + ‖ψ‖_{ℓ²}⁴ + 3 ∑_{n ∈ ℤ} |g_n|^{4/3} ≤ 0` (Eq. (22)) holds for all
  `‖ψ‖_{ℓ²}² ∈ ℝ₊` (`main.tex:636`) and hence `‖ψ(t)‖_{ℓ²} ≤ ‖ψ(0)‖_{ℓ²}` (Eq. (20), `main.tex:604`)
  for every initial datum `ψ₀`. By completing the square,
  `-2δ x + x² + 3 ∑ |g_n|^{4/3} = (x - δ)² + (3 ∑ |g_n|^{4/3} - δ²) > 0` for all `x ∈ ℝ` whenever
  `δ² < 3 ∑ |g_n|^{4/3}` (`Papers.arxiv_2103_03533.al_forcing_quadratic_pos`), and `‖ψ(t)‖` can
  strictly exceed `‖ψ(0)‖` even for `0 < ‖ψ₀‖² < δ / (4μ)`.
- **Counterexample and formalization**:
  - Disproved in `Congruence.lean` by `Papers.arxiv_2103_03533.not_al_norm_bound_of_forcing_condition`
    and `Papers.arxiv_2103_03533.not_forall_al_norm_bound_of_forcing_condition` (with `μ = δ = 1`,
    `g = singleSite 0 2`, `ψ₀ = singleSite 0 (-i/4)`).
  - Amended in `ALBounds.lean` (`Papers.arxiv_2103_03533.re_inner_alField_nonpos_of_norm_ge`,
    `Papers.arxiv_2103_03533.norm_dfALSemigroup_le_of_norm_ge`,
    `Papers.arxiv_2103_03533.norm_dfALSemigroup_le_of_ball`): `‖S_μ(t) ψ₀‖ ≤ ‖ψ₀‖` holds for all
    `t ≥ 0` under `4 μ ‖ψ₀‖² < δ` and `(2 / δ) ‖g‖ ≤ ‖ψ₀‖`.

### 3. Section IV, Lemma IV.2 (Eqs. (23)–(24), `main.tex:646-713`)

- **Note**: The statement of Lemma IV.2 (`main.tex:646-658`) assumes `δ² < 3 ∑ |g_n|^{4/3}` (Eq. (19))
  and `0 < ‖ψ(0)‖_{ℓ²}² ≤ R_μ² < δ/(4μ)` (Eq. (23)) without assuming that the asymptotic radius
  squared `ρ² = (4/δ) ‖g‖² / (δ - 4μ R_μ²)` satisfies `ρ² < r²` (with `r ≤ R_μ`), and its proof
  (`main.tex:673`) invokes the unmodified Lemma IV.1 to bound `sup_{t ≥ 0} ‖ψ(t)‖_{ℓ∞} ≤ ‖ψ(0)‖_{ℓ²}`.
  When `ρ² > R_μ²`, trajectories starting inside `closedBall 0 R_μ` can escape every ball
  `closedBall 0 r` with `r ≤ R_μ`.
- **Counterexample and formalization**:
  - Disproved without the `alAsymRadiusSq` hypothesis by
    `Papers.arxiv_2103_03533.not_absorbing_le_radius_of_al_forcing_condition` (`Congruence.lean`,
    with `μ = δ = 1`, `R_μ = 1/4`, `g = singleSite 0 10`, `ψ₀ = singleSite 0 (-i/8)`).
  - Proved unconditionally under `0 ≤ μ`, `0 < δ`, `0 < R_μ`, `4 μ R_μ² < δ`, `0 < r ≤ R_μ`, and
    `alAsymRadiusSq μ δ R_μ g < r²` in `ALBounds.lean`
    (`Papers.arxiv_2103_03533.mapsTo_dfALSemigroup_closedBall`,
    `Papers.arxiv_2103_03533.norm_sq_dfALSemigroup_closedBall_le`, and
    `Papers.arxiv_2103_03533.absorbing_closedBall_dfALSemigroup`), using an exit-time argument
    avoiding Lemma IV.1.

### 4. Section I, Inner Product and Shift Norm Formulas (`main.tex:131, 143`)

- `main.tex:131` writes `(Aφ, φ)_{l²} = -‖Bφ‖_{l²} ≤ 0`, omitting the square on `‖Bφ‖_{l²}²`. The
  exact identity is proved as `Papers.arxiv_2103_03533.inner_discreteLaplacian_self` (`Defs.lean`).
- `main.tex:143` (Eq. (6)) writes `‖Δφ‖_{l²} ≤ 2`, omitting the factor `‖φ‖_{l²}`.
  The exact bound `‖neighborSum φ‖ ≤ 2 * ‖φ‖` is proved as
  `Papers.arxiv_2103_03533.norm_neighborSum_le` (`Defs.lean`).

### 5. Section III, Proof-Step Notes in Theorems III.1 and III.2 (`main.tex:409-422, 519-528`)

- **Theorem III.1 proof (`main.tex:409-422`)**: sets `M₂ = 2 - δ` and writes `M₁ / M₂` in the
  Gronwall integral (`main.tex:412`), which vanishes when `δ = 2` and changes sign when `δ > 2`. The
  theorem statement itself holds for every `δ > 0`, and `Papers.arxiv_2103_03533.closeness_l2`
  (`Closeness.lean`) proves it via the regularized rate `α = |2 - δ| + 1 > 0`.
- **Theorem III.2 proof (`main.tex:519-528`)**: writes `(L₁ + M₁) t · ε³`, multiplying the `t = 0`
  `ℓ¹` bound `L₁` by `t` (which would give `0` at `t = 0`); the linear-evolution bound gives
  `(L₁ + M₁ t) · ε³`, so `C_∞ = L₁ + M₁ t₀` satisfies the theorem statement uniformly for
  `t ∈ [0, t₀]` (`Papers.arxiv_2103_03533.closeness_lInf`, `Closeness.lean`).

### 6. Minor Typographic Notes (Sections II, IV, and V)

- `main.tex:191-193` (proof of Lemma II.1): omits the cross-term factor `2` in `|a + b|² ≤ 2(|a|² + |b|²)`
  and `|θ_{n+1} + θ_{n-1}|²`; the statement of Lemma II.1 is true and proved with explicit constant
  `2 + |δ| + (11|μ| + 8|γ|)R²` (`lipschitzOnWith_combinedField_closedBall`, `Defs.lean`).
- `main.tex:252` (proof of Lemma II.2): writes `exp(|λ_n|²) - 1` instead of `exp(λ_n) - 1`; the
  statement of Lemma II.2 is true (`summable_norm_sq_of_summable_log_one_add`, `Defs.lean`).
- `main.tex:309, 855`: missing grouping parentheses around `-δ |φ_n(t)|²` inside the site sum.
- `main.tex:760` (proof of Lemma IV.3): writes `inf_{t ∈ [0, ∞]}` instead of `limsup_{t → ∞}` and
  relies on `‖g‖_{ℓ²} < ∞` to contradict a uniform positive tail lower bound; `asymTail_dfALSemigroup`
  (`ALAttractor.lean`) proves Lemma IV.3 directly using a smoothed spatial cutoff and Gronwall decay
  assuming `alAsymRadiusSq μ δ R_μ g ≤ R_μ²` (the condition from `main.tex:721-722`).
- `main.tex:922, 926` (Theorem V.1): cites Proposition IV.1 instead of Proposition V.1 and writes
  `B_r` instead of `B_{\tilde{r}}` (matching Lemma V.1; proved as `existsUnique_dnlsAttractor` in
  `DNLSAttractor.lean`).

## Source & Attribution

- **Title**: *Existence and congruence of global attractors for damped and forced integrable and
  nonintegrable discrete nonlinear Schrödinger equations*
- **Author(s)**: Dirk Hennig
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2103.03533 (`arXiv:2103.03533v1`); DOI:
  https://doi.org/10.1007/s10884-021-10104-3; *Journal of Dynamics and Differential Equations*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**:
  - Sections I–II (`Defs.lean`, `EnergyBounds.lean`, `WellPosedness.lean`): lattice operators on
    `ℓ²(ℤ; ℂ)` (`lp (fun _ : ℤ ↦ ℂ) 2`), local Lipschitz estimate (Lemma II.1), logarithmic
    `ℓ²` summability criterion (Lemma II.2), global `C¹` well-posedness (Proposition II.1), and
    continuous dynamical semigroups `{S_μ(t)}_{t ≥ 0}` and `{S_γ(t)}_{t ≥ 0}`.
  - Section III (`Closeness.lean`): quantitative `O(ε³)` closeness on `[0, t₀]` in `ℓ²(ℤ; ℂ)`
    (Theorem III.1, `closeness_l2`) and in `ℓ∞(ℤ; ℂ)` (Theorem III.2, `closeness_lInf`).
  - Section IV (`ALBounds.lean`, `ALAttractor.lean`): sharp repaired absorbing-ball and monotone
    norm bounds (`norm_dfALSemigroup_le_of_norm_ge`, `absorbing_closedBall_dfALSemigroup`),
    asymptotic tail decay (Lemma IV.3), asymptotic compactness (Proposition IV.1),
    and existence, localization, connectedness, and uniqueness of the restricted global attractor
    `𝒜_μ` on `Metric.closedBall 0 R_μ` (Theorem IV.1).
  - Section V (`DNLSAttractor.lean`): absorbing ball and ultimate dissipativity
    (Lemma V.1), asymptotic tail decay (Lemma V.2), asymptotic compactness (Proposition V.1),
    and existence and uniqueness of the global attractor `𝒜_γ` in `ℓ²(ℤ; ℂ)` (Theorem V.1).
  - Sections IV and VI counterexamples (`Congruence.lean`): concrete refutations of unmodified
    Lemma IV.1 (`not_al_norm_bound_of_forcing_condition`,
    `not_forall_al_norm_bound_of_forcing_condition`), unguarded Lemma IV.2
    (`not_absorbing_le_radius_of_al_forcing_condition`), and Theorem VI.1 (`not_congruence_attractors`,
    paired with non-vacuity witness `nonvacuous_congruence_hypotheses`).
- **Source notes**: Several statement and proof-detail discrepancies are documented in
  `## Formalization Notes`, including repaired statements for Lemma IV.1 and Lemma IV.2 and a
  formal refutation of Theorem VI.1. Section VII (Outlook, `main.tex:998-1024`) consists strictly
  of informal future-work remarks (higher-dimensional lattices, soliton persistence, discrete
  Ginzburg–Landau equations) and contains no numbered theorems to formalize.

## Module Map

- `Papers/arxiv_2103_03533.lean`: root umbrella module exporting the entire
  `Papers.arxiv_2103_03533` formalization.
- `Papers/arxiv_2103_03533/Defs.lean`: `LatticeL2` (`lp (fun _ : ℤ ↦ ℂ) 2`), linear shift and
  Laplacian operators, combined dfAL/dfDNLS vector fields, local Lipschitz continuity (Lemma II.1),
  and logarithmic `ℓ²` summability (Lemma II.2).
- `Papers/arxiv_2103_03533/EnergyBounds.lean`: radially truncated cutoff vector fields and globally
  Lipschitz flows (`ODE.boundedLipschitzFlow`), dfDNLS energy inequality, and dfAL logarithmic
  Lyapunov growth bound.
- `Papers/arxiv_2103_03533/WellPosedness.lean`: global existence and uniqueness for dfAL and dfDNLS
  (Proposition II.1), continuous semigroups `dfALSemigroup` and `dfDNLSSemigroup`, and the
  uniform-tail compactness criterion `isCompact_closure_of_uniform_tail`.
- `Papers/arxiv_2103_03533/Closeness.lean`: difference vector field, `ℓ²` Gronwall closeness
  (Theorem III.1, `closeness_l2`), `ℓ¹`/`ℓ∞` Fourier kernel variation-of-constants estimate, and
  `ℓ∞` closeness (Theorem III.2, `closeness_lInf`).
- `Papers/arxiv_2103_03533/ALBounds.lean`: inner-product dissipation bounds on
  `Metric.closedBall 0 R_μ`, forward invariance (`mapsTo_dfALSemigroup_closedBall`), repaired
  absorbing-ball theorem (`absorbing_closedBall_dfALSemigroup`, Lemma IV.2), and repaired monotone
  norm bound (`norm_dfALSemigroup_le_of_norm_ge`, `norm_dfALSemigroup_le_of_ball`, Lemma IV.1).
- `Papers/arxiv_2103_03533/ALAttractor.lean`: asymptotic tail-end decay (Lemma IV.3), asymptotic
  compactness (Proposition IV.1), and existence, localization, connectedness, and uniqueness of
  `restrictedALAttractor` (Theorem IV.1).
- `Papers/arxiv_2103_03533/DNLSAttractor.lean`: absorbing ball and `ℓ²` norm non-increase
  (Lemma V.1), asymptotic tail-end decay (Lemma V.2), asymptotic compactness (Proposition V.1),
  and existence and uniqueness of `dnlsAttractor` (Theorem V.1).
- `Papers/arxiv_2103_03533/Congruence.lean`: concrete counterexamples to unmodified Lemma IV.1 and
  unguarded Lemma IV.2, contraction and equilibrium characterization of `dnlsAttractor`, and the
  standard-Lean-axioms disproof (`not_congruence_attractors`) and non-vacuity witness
  (`nonvacuous_congruence_hypotheses`) for Theorem VI.1.
