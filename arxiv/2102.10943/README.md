# Formalization of *On Number of Particles in Coalescing-Fragmentating Wasserstein Dynamics* (`arXiv:2102.10943`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Vitalii Konarovskyi, *On Number of Particles in Coalescing-Fragmentating Wasserstein Dynamics* (`arXiv:2102.10943v2`, submitted 2021-02-22, updated 2021-04-29; `Konarovskyi.tex`), placed entirely inside `namespace Papers.arxiv_2102_10943`.

## Source & Attribution

- **Title**: *On Number of Particles in Coalescing-Fragmentating Wasserstein Dynamics*
- **Author(s)**: Vitalii Konarovskyi
- **Copyright**: Copyright © 2021 Vitalii Konarovskyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.10943v2 (`arXiv:2102.10943v2`, submitted 2021-02-22, updated 2021-04-29); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

Formalization scope relative to `Konarovskyi.tex`:

- **Section 1 & Background**: The Hilbert space `L₂ = L²((0, 1), du)` (`L2Unit`), the closed convex cone `L₂↑` (`InL2Monotone` / `L2Monotone`), uniqueness of the right-continuous representative on `(0, 1)` (Remark 1.1 / `rem_right_continuous_version`), distinct-values cardinality `♯f` (`distinctValuesCount`), orthogonal projection `pr_f` (`projCLM`), cone invariance (`projCLM_mem_inL2Monotone`, Lemma A.2 of `Konarovskyi:CFWDPA:2017`), Equation `(2)` (`hilbertSchmidtEnergy_projCLM`, `isHilbertSchmidt_projCLM_iff`, `hilbertSchmidtNorm_sq_projCLM`, Lemma 6.1 of `Konarovskyi:EJP:2017`), Equation `(1)` (`IsCFWDWeakSolution`), expected integrated particle-count finiteness (`lintegral_distinctValuesCount_lt_top`), and Equation `(3)` (`equ_finiteness_of_sharp_x`) are all proved in full.
- **Section 2 (Auxiliary Statements)**: Equation `(5)` (`lowerSemicontinuous_norm_projCLM_apply`, Lemma A.4 of `Konarovskyi:CFWDPA:2017`), lower semicontinuity of `h ↦ ‖pr_h‖_HS` (`lowerSemicontinuous_hilbertSchmidtEnergy_projCLM`), Lemma 2.1 (`lem_measurability`, `lem_measurability_hsEnergy`, `lem_measurability_hsNorm`), Lemma 2.2 (`lem_closabilityofA`), and Lemma 2.3 (`lem_coalescing_interior`, `lem_coalescing_zero`, `lem_coalescing_one`) are proved in full.
- **Section 3 (Main Theorem 1.1 & Abstract Characterization)**:
  - Part `(i)` (`thm_main_theorem_part1`): proved in full.
  - Part `(ii)` (`thm_main_theorem_part2`, `thm_main_theorem_part2_of_finite_init`): for arbitrary initial datum `g ∈ L₂↑`, almost surely `♯X_t < ∞` simultaneously for all `t > 0` (`thm_main_theorem_part2`), and when `♯g < ∞` as well, it holds simultaneously for all `t ≥ 0` (`thm_main_theorem_part2_of_finite_init`). See `## Formalization Notes` below for the time-zero qualification when `♯g = ∞`.
  - Abstract equivalence (`thm_main_theorem_iff_dense`, `not_dense_infinite_particles_of_finite_potential`): `♯ξ = ∞ ↔ a.s. {t | ♯X_t = ∞} is dense in [0, ∞)`.
  - The two classical stochastic-calculus ingredients invoked in Section 3 (Ikeda–Watanabe Theorem II.7.2' on constancy of continuous martingales over intervals where quadratic variation is flat, and Revuz–Yor Proposition II.3.4 on zero-absorption of nonnegative continuous supermartingales) are proved directly on raw filtrations in `SupermartingaleStopping.lean`.
- **Non-vacuity**: `exists_isCFWDWeakSolution_constL2` constructs a concrete weak solution `(ℱ, P, β, e, X)` to Equation `(1)` for arbitrary constant initial datum `constL2 c₀` and constant potential `constL2 c₁`.

## Formalization Notes

- **Theorem 1.1 `(ii)` at `t = 0` (`thm_main_theorem` `(ii)`, `equ_finiteness_of_number_of_particles`, `Konarovskyi.tex:150-154, 306`, `arXiv:2102.10943v2`)**: In `Konarovskyi.tex:150-154`, Theorem 1.1 `(ii)` states without an explicit finiteness hypothesis on the initial datum `g` that if `♯ξ < ∞`, then `P {♯X_t < ∞, t ∈ [0, ∞)} = 1`, deriving this at `Konarovskyi.tex:306` from forward-in-time coalescence on each constancy interval of `ξ` combined with Equation `(3)` (`equ_finiteness_of_sharp_x`, which gives `♯X_s < ∞` for Lebesgue-almost every `s ∈ [0, ∞)`). Because a weak solution `X` to Equation `(1)` (`Konarovskyi.tex:84-101`) satisfies `X_0 = g` almost surely (`I_0 = 0` and the drift integral over `[0, 0]` vanishes), whenever `♯g = ∞` one has `♯X_0 = ∞` almost surely; forward-in-time coalescence from almost-everywhere times `s ∈ (0, t)` yields `♯X_t < ∞` simultaneously for all `t > 0`, but does not propagate finiteness backward to `t = 0`. Note that Section 1 (`Konarovskyi.tex:97`) assumes only `∫_0^1 g^{2+ε}(u) du < ∞` for some `ε > 0`, which holds for bounded infinite-value initial conditions such as `g(u) = u` on `(0, 1)`.
  - **Counterexample (`Papers.arxiv_2102_10943.finiteness_prob_zero_at_zero_of_infinite_init`)**: for every weak solution `X` satisfying `IsCFWDWeakSolution ℱ P β e g ξ X` with `distinctValuesCount g.1 = ⊤`, `P {ω | ∀ t : ℝ≥0, distinctValuesCount (X t ω).1 ≠ ⊤} = 0 ∧ ¬ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, distinctValuesCount (X t ω).1 ≠ ⊤`.
  - **Bounded initial-condition and potential witness (`Papers.arxiv_2102_10943.exists_infinite_init_and_finite_potential`)**: constructs `g, ξ : L2Monotone` with `g(u) = u` on `(0, 1)` (`|g(u)| ≤ 1`, hence `∫_0^1 |g|^{2+ε} < ∞` for all `ε > 0`, and `distinctValuesCount g.1 = ⊤`) and `ξ = 0` (`distinctValuesCount ξ.1 ≠ ⊤`), satisfying all standing assumptions of Theorem 1.1 `(ii)`. (Existence of a CFWD weak solution for arbitrary `g` with `∫_0^1 g^{2+ε} < ∞` is cited in Section 1 from `Konarovskyi:CFWDPA:2017`; standing non-vacuity of `IsCFWDWeakSolution` itself is witnessed under standard Lean axioms by `Papers.arxiv_2102_10943.exists_isCFWDWeakSolution_constL2`.)
  - **Sharp repair for `t > 0` (`Papers.arxiv_2102_10943.thm_main_theorem_part2`)**: under `IsCFWDWeakSolution ℱ P β e g ξ X` and `distinctValuesCount ξ.1 ≠ ⊤` (for arbitrary `g ∈ L₂↑`), `∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → distinctValuesCount (X t ω).1 ≠ ⊤`.
  - **Sharp repair for `t ∈ [0, ∞)` (`Papers.arxiv_2102_10943.thm_main_theorem_part2_of_finite_init`)**: adding `distinctValuesCount g.1 ≠ ⊤` yields the full `[0, ∞)` conclusion `∀ᵐ ω ∂P, ∀ t : ℝ≥0, distinctValuesCount (X t ω).1 ≠ ⊤`.
- **Lemma 2.3 (`lem:coalescing`, `Konarovskyi.tex:192-215`, `arXiv:2102.10943v2`)**: In `Konarovskyi.tex:192`, Lemma 2.3 assumes that `‖pr_{f_t}‖_HS` is constant on `[a, b]` without explicitly stating that this constant is finite (the proof at line 201 writes `f_t` as a finite sum of `n` steps). When `‖pr_{f_t}‖_HS = +∞` constantly on `[a, b]` (for instance, the constant-in-time path `f_t(u) = u` on `(0, 1)`), no constancy subinterval `[u₁, u₀)` or `[u₀, u₂)` exists. Accordingly, `Papers.arxiv_2102_10943.lem_coalescing_interior`, `Papers.arxiv_2102_10943.lem_coalescing_zero`, and `Papers.arxiv_2102_10943.lem_coalescing_one` include the explicit finite-constant hypothesis `∃ n : ℕ, ∀ t ∈ Set.Icc a b, distinctValuesCount (f t).1 = n`. In addition, following Remark 1.1 (`rem_right_continuous_version`), where `rightContVersion (f t).1` is defined on `(0, 1)`, the boundary cases `u₀ = 0` (`lem_coalescing_zero`) and `u₀ = 1` (`lem_coalescing_one`) state constancy on `(0, u₂)` and `[u₁, 1)`, respectively.

## Module Map

Root export module: `Papers/arxiv-2102.10943.lean` (exports `Papers.arxiv_2102_10943`).

| Module | Contents & Key Declarations | Source Reference |
| :--- | :--- | :--- |
| `MonotoneL2Space.lean` | `unitIntervalMeasure`, `L2Unit`, `InL2Monotone`, `L2Monotone`, `rightContVersion`, `unique_rightContVersion`, `distinctValuesCount`, `testStep` | §1 (`rem_right_continuous_version`), §3 (`h_{u,v}`) |
| `MonotoneProjection.lean` | `projMeas`, `projSubspace`, `projCLM`, `projCLM_mem_inL2Monotone`, `projCLM_testStep_eq_zero_of_constOn`, `isClosed_inL2Monotone` | §1–§3 (`pr_f`, `Konarovskyi:CFWDPA:2017` Lem. A.2) |
| `HilbertSchmidtProj.lean` | `separableSpace_L2Unit`, `hilbertSchmidtEnergy_projCLM`, `isHilbertSchmidt_projCLM_iff`, `hilbertSchmidtNorm_sq_projCLM`, `lowerSemicontinuous_norm_projCLM_apply`, `lowerSemicontinuous_distinctValuesCount` | §1 Eq. `(2)` (`equ_hilber_schimdt_norm`), §2 Eq. `(5)` (`equ_lover_semicontinuity`, `Konarovskyi:CFWDPA:2017` Lem. A.4) |
| `JumpPartition.lean` | `exists_jump_partition_of_distinctValuesCount_eq`, `constOn_gaps_of_strict_jumps`, `exists_jump_in_interval` | §2 (`lem:coalescing` proof), §3 (`♯ξ < ∞` partition) |
| `CoalescingLemma.lean` | `lem_coalescing_interior`, `lem_coalescing_zero`, `lem_coalescing_one` | §2 Lemma 2.3 (`lem:coalescing` `(i)`–`(ii)`) |
| `Auxiliary.lean` | `lem_measurability`, `lem_measurability_hsEnergy`, `lem_measurability_hsNorm`, `lem_closabilityofA`, `stronglyMeasurable_projCLM_apply`, `integrableOn_sub_projCLM`, `IsCFWDWeakSolution`, `IsCFWDWeakSolution.exists_stochasticIntegral_ae_forall` | §1 Eq. `(1)`, §2 Lemmas 2.1–2.2 (`lem:measurability`, `lem:closabilityofA`) |
| `SupermartingaleStopping.lean` | `martingale_ae_forall_eq_of_sq_sub_martingale`, `isCylindricalHSWienerIntegral_martingale_sq_sub_energy`, `supermartingale_ae_forall_eq_zero_of_le_of_nonneg_of_continuous` | §3 (`Ikeda:1989` Thm. II.7.2', `Revuz:1999` Prop. II.3.4) |
| `MainTheoremPart1.lean` | `lintegral_distinctValuesCount_lt_top`, `equ_finiteness_of_sharp_x`, `thm_main_theorem_part1` | §1 Eq. `(3)` (`equ_finiteness_of_sharp_x`), §1 & §3 Theorem 1.1 `(i)` |
| `MainTheorem.lean` | `thm_main_theorem_part2`, `thm_main_theorem_part2_of_finite_init`, `not_dense_infinite_particles_of_finite_potential`, `thm_main_theorem_iff_dense`, `finiteness_prob_zero_at_zero_of_infinite_init`, `exists_infinite_init_and_finite_potential`, `exists_isCFWDWeakSolution_constL2` | Abstract, §1 & §3 Theorem 1.1 `(ii)`, time-zero qualification & non-vacuity |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2102_10943'`
