# Formalization of Wei, Gu, and Huang (`arXiv:2109.08858v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern the compiled LaTeX source `main.tex` (`arXiv:2109.08858v1`). Each statement discrepancy and proof-inequality discrepancy below is shown not to hold as stated via counterexample on genuine Euclidean carriers satisfying all standing paper hypotheses in [`ErrataCounterexamples.lean`](Papers/arxiv_2109_08858/ErrataCounterexamples.lean).

Note on numbering: `main.tex:53–62` declares all theorem-like environments on a shared `[theorem]` counter (`Definition 1`, `A 2–4`, `Theorem 5`–`Corollary 8`, `Lemma 9`–`Lemma 20`), while several `\label` identifiers use standalone names; both are indicated below.

---

### 1. `Lemma 9` (``, `main.tex:725–733`): Wrong variable in strong-convexity term

- **Source statement (`main.tex:730`)**: The displayed inequality writes `\frac{\gamma_s\tau}{2}\|x - x_t\|^2` on the right-hand side.
- **Note**: Comparing with the strong-convexity bound applied at `l_f(\underline{x}_t, x)` in the proof (`main.tex:743`) and its substitution into `Lemma 10` (``, `main.tex:832`), the intended term is `\frac{\gamma_s\tau}{2}\|x - \underline{x}_t\|^2`. With `\|x - x_t\|^2` on the right-hand side, the inequality fails even on one-dimensional quadratics.
- **Counterexample (`lemma1_literal_counterexample` in `ErrataCounterexamples.lean`)**: Take `C = closedBall 0 2 ⊂ ℝ¹` (`D = 4`), `f(z) = ‖z‖² / 2` (`τ = 1`, `L = 1`), `G = e₀`, `x_{t-1} = 0`, `\underline{x}_t = e₀`, `x_t = 0`, `x = 0`, `γ = 1`, `τ = 1`, `η = 0`. Since `CondG` gradient `∇h(0) = 0`, `x_t = 0` is an exact `IsCondGOutput` point, giving LHS `= 1` while the literal RHS evaluates to `7 / 8`.
- **Formalized repair (`FundamentalLemmas.lean`)**: `arcs_lemma1` states and proves the inequality with `γ * τ / 2 * ‖x - xUnder‖ ^ 2`.

---

### 2. `Theorem 7` (``, `main.tex:430`): Zeroth-order step size `γ_s = 1 / (12 d L α_s)`

- **Source statement (`main.tex:430`)**: In the zeroth-order strongly convex branch of `Theorem 7` (``), the step size is stated as `\gamma_s = \frac{1}{12 d L \alpha_s}`.
- **Note**: The supporting appendix results `Theorem 13` (``, `main.tex:1237`), `Theorem 14` (``, `main.tex:1336`), and `Theorem 15` (``, `main.tex:1485`) all specify and use `\gamma_s = \frac{1}{5 L \alpha_s}` (independent of dimension `d`). With the extra `12 d` factor in the denominator, `CondG` stalls at `x₀` whenever `d` is large enough that `3 γ_s ≤ η_{s,t}`, violating the claimed geometric decay `(4 / 5) ^ (S - s₀)`. (In `Lemma 12`, `` at `main.tex:1194, 1198`, a similar stray factor of `d` appears in `4 α_s γ_s d L` and `6 γ_s² μ² L² d`, even though `Lemma 10` and `Lemma 18` only depend linearly on `d` in the additive `12 μ² L² d` variance term.)
- **Counterexample (`theorem2_zo_literal_gamma_counterexample` in `ErrataCounterexamples.lean`)**: On `C = closedBall 0 2 ⊂ ℝ^(10^6)` (`D = 4`), `n = 2`, `f_i(x) = ‖x‖² / 2` (`L = 1, τ = 1`), `μ = 10⁻⁹`, `x⁰ = e₀`, `x̃⁰ = 0`, `S = 35` (`s₀ = 2 < 35`, `n ≥ ς = 5/4`), `CondG` terminates at iteration `0` (`x_t = e₀`) in every step across all `35` epochs under `literalTheorem2ZOSchedule`, giving `𝔼[f(x̃³⁵) - f(x*)] = (1 - 2⁻³⁵)² / 2 ≥ 9 / 32`, strictly exceeding the literal `Theorem 7` RHS (`< 17 / 100`).
- **Formalized repair (`StronglyConvexEpochs.lean`, `StronglyConvexMain.lean`, `StronglyConvexComplexity.lean`)**: `stronglyConvexZOSchedule`, `arcs_theorem2a_zo_thm2`, `arcs_theorem2b_zo_thm2`, `arcs_theorem2c_zo_thm2`, `arcs_theorem2_zo`, and `arcs_coro5_zo` use `γ_s = 1 / (5 * L * α_s)`. For `Lemma 12` (``), `StronglyConvexEpochs.lean` exports the sharp bound `arcs_lemma9_zo_sharp` alongside `arcs_lemma9_zo` and the literal-denominator variant `arcs_lemma9_zo_strict_dim`.

---

### 3. `Lemma 18` (``, `main.tex:1811`): `≠ 0` clause in zeroth-order conditional expectation

- **Source statement (`main.tex:1811`)**: States `\mathbb{E}[\delta_t] = \hat{\nabla}_{coord} f(\underline{x}_t) - \nabla f(\underline{x}_t) \neq 0`.
- **Note**: For quadratic objectives (including the matrix-completion problem in Section 5.1, where the paper explicitly notes at `main.tex:483` that `\hat{\nabla}_{coord} f` equals `\nabla f`), the central finite-difference gradient estimator is exact, so `\mathbb{E}[\delta_t] = 0`.
- **Counterexample (`lemma4_zo_ne_zero_counterexample` in `ErrataCounterexamples.lean`)**: For `n = 2, d = 2, L = 1, μ = 1` and `quadraticFiniteSumObj`, `centralDiffGrad (finiteSumObj f) 1 0 = finiteSumGrad g 0`, so the expectation of `δ_t` equals `0`.
- **Formalized repair (`FundamentalLemmas.lean`)**: `arcsDelta_zo_avg_eq` proves the exact identity without asserting `≠ 0`.

---

### 4. `Theorem 19` (`2 of Hazan & Luo 2016`, `main.tex:1889`): Missing square root and `min D` cap in `D_s`

- **Source statement (`main.tex:1889`)**: In Case (c) (`f` is `τ`-strongly convex), `D_s` is written as `D_s = \frac{L D^2}{\tau 2^{s-1}}`.
- **Note**: Both `Lemma 20` (`3 of Hazan & Luo 2016`, `main.tex:1895`) and the inductive convergence bound `𝔼[f(x̃^S) - f(x*)] ≤ \frac{L D^2}{2^{S+1}}` require `0 ≤ D_s ≤ D` and `𝔼[‖\bar{x}_0 - x*‖²] ≤ D_s²`, which correspond to `D_s² ≤ \frac{L D^2}{\tau 2^{s-1}}` (cf. `D_s = \min\{D, D \sqrt{L / (\tau 2^{s-1})}\}` in Hazan & Luo 2016). Without the square root and `min D` cap, `D_s` has dimension `[length]²` instead of `[length]`, can exceed `D` when `D > 1`, can drop below `‖x₀ - x*‖` when `D < 1`, and causes `η_{s,t} = 2 D_s² / (3 T_s)` to stall `CondG`.
- **Counterexample (`storc_sc_literal_D_s_counterexample` in `ErrataCounterexamples.lean`)**: Establishes all three failures simultaneously under the literal formula `D_s = L D² / (τ 2^{s-1})`:
  1. `D₁ = 16 > 4 = D` at `D = 4, L = 1, τ = 1`.
  2. `‖x₀ - x*‖² = 1/4 > 1/16 = D₁²` on `closedBall 0 (1/4) ⊂ ℝ¹` (`D = 1/2, L = 1, τ = 1`).
  3. On `closedBall 0 50 ⊂ ℝ¹` (`D = 100, L = 1, τ = 1, x₀ = -50 e₀, x* = 50 e₀, S = 1`), `η_{1,t} = 10⁸ / 9` stalls `CondG` deterministically at `x₀`, yielding suboptimality `5000 > 2500 = L D² / 2²`.
- **Formalized repair (`StorcConvergence.lean`)**: `storcD_sc` defines `D_s = min D (D * √(L / (τ * 2 ^ (s - 1))))`, yielding `0 ≤ storcD_sc L τ D s ≤ D` and proving Case (c) in `storc_expected_sub_le_stronglyConvex`.

---

### 5. `Theorem 14` (``, `main.tex:1431`): Intermediate proof inequality `(1 + τ γ_s / 2)^{T_{s₀}} ≥ 5 / 4`

- **Source proof step (`main.tex:1431`)**: In the zeroth-order case under `n ≥ \frac{5 L}{4 τ}` and `γ_s = \frac{2}{5 L}`, the proof writes:
  `(1 + τ γ_s / 2)^{T_{s_0}} ≥ 1 + \frac{τ γ_s}{2} T_{s_0} ≥ 1 + \frac{τ γ_s}{2} \cdot \frac{n}{2} = 1 + \frac{τ n}{5 L} ≥ \frac{5}{4}`.
- **Note**: Substituting `γ_s = \frac{2}{5 L}` into `1 + \frac{τ γ_s}{2} \cdot \frac{n}{2}` yields `1 + \frac{τ n}{10 L}` (a factor of `1/2` is omitted), which fails to reach `5 / 4` when `\frac{5 L}{4 τ} ≤ n < \frac{5 L}{2 τ}`.
- **Counterexample (`theorem2b_zo_gamma_pow_counterexample` in `ErrataCounterexamples.lean`)**: For `n = 3, L = 12, τ = 5`, the hypothesis `n ≥ \frac{5 L}{4 τ} = 3` holds, yet `(1 + τ γ_s / 2)^{T_{s_0}} = (1 + 1 / 12)² = 169 / 144 < 5 / 4`.
- **Formalized proof (`StronglyConvexRegimes.lean`)**: **The theorem statement of `Theorem 14` (``) itself remains true.** `arcs_theorem2b_zo_sharp`, `arcs_theorem2b_zo`, and `arcs_theorem2b_zo_thm2` prove it unconditionally by splitting on whether `5 / 4 ≤ (1 + τ γ_s / 2)^{T_{s_0}}`: using `c = 1 / 2` in `Lemma 12` when `5 / 4 ≤ Γ_{T_{s₀}}`, and `c = 1 / 10` (`1 + 9 τ γ_s / 10`) together with the second-order binomial bound `(1 + r)^T ≥ 1 + T r + T(T-1)r² / 2` (since `n = 1 < 5/4` is excluded by `n ≥ ς` when `L ≥ τ` and `T_{s₀} ≥ 2` holds whenever `n ≥ 2`) on the boundary interval.

---

### Additional Formalization Notes (Proof Adjustments Preserving Stated Results)

- **`Theorem 13` (``, `main.tex:1252, 1292`)**: The proof replaces the average `∑_{t=1}^{T_s} θ_t 𝔼[f(\bar{x}_t) - f(x)]` with the unweighted sum despite `θ_t = Γ_{t-1}`; weighting the inner steps properly by `θ_t = Γ_{t-1}` (and taking `c = 1 / 2` in `arcs_lemma9_zo_sharp` for the zeroth-order branch, yielding `μ² L² d / (4 τ)`) establishes all stated bounds of `Theorem 13` (``), `Theorem 14` (``), and `Theorem 7` (``).
- **Typographical slips in `main.tex` proofs (statements unaffected)**: `main.tex:1343` (`f = f`); `main.tex:1386, 1400–1401` (stray trailing `D_0` factors); `main.tex:1562` (index `s` in place of `s - 1` on the RHS); `main.tex:1910` (`(k+1)^2` for `(t+1)^2`).

## Source & Attribution

- **Title**: *An Accelerated Variance-Reduced Conditional Gradient Sliding Algorithm for First-order and Zeroth-order Optimization*
- **Author(s)**: Xiyuan Wei, Bin Gu, Heng Huang
- **Copyright**: Copyright © 2021 Xiyuan Wei, Bin Gu, Heng Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.08858 (`arXiv:2109.08858v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes 100% of the compiled mathematical definitions, algorithms, lemmas, theorems, and corollaries in `main.tex` (Sections 3–4 and Appendices A–E, all 23 numbered items plus oracles and gradient estimators). Section 5 (`Experiments`, `main.tex:473–684`) reports empirical benchmarks and plots (`figures/mat`, `figures/logi`) for matrix completion and LIBSVM logistic regression and contains no mathematical theorems or proofs, so it is outside formal scope.
- **Canonical Shared Carriers**: Built on `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`), `TauCeti.HasLipschitzGrad` (`PaperLib.Optimization.FirstOrder.Smoothness`), `StrongConvexOn`/`ConvexOn` tangent inequalities (`PaperLib.Optimization.FirstOrder.ConvexGradient`), `TauCeti.finiteSumObj`/`finiteSumGrad`/`katyushaGradEst` (`PaperLib.Optimization.FirstOrder.Katyusha`), `Optimization.IsLinearMinOracle`/`frankWolfeShortStep` (`PaperLib.Optimization.FrankWolfe.LineSearch`), and `NumericalAnalysis.centralDiffGrad` (`PaperLib.NumericalAnalysis.FiniteDifference.GridFlux`). All declarations live inside `namespace Papers.arxiv_2109_08858`.
- **Numbering Note**: In `main.tex:53–62`, all theorem-like environments share a single counter (`Definition 1`, `A 2–4`, `Theorem 5`–`Corollary 8`, `Lemma 9`–`Lemma 20`), whereas several `\label` names and prose references use per-environment numbers (``, ``, ``, ``–``, ``–``). The correspondence table below records both the compiled JMLR number and the `\label` identifier.
- **Source Discrepancies & Non-Vacuity**: Four literal source statements and one intermediate proof inequality in `arXiv:2109.08858v1` do not hold as stated and are amended in the formalization (`arcs_lemma1`, `stronglyConvexZOSchedule`, `arcsDelta_zo_avg_eq`, `storcD_sc`, and `arcs_theorem2b_zo`), with explicit disproofs on genuine Euclidean carriers proved in `ErrataCounterexamples.lean` and documented in `## Formalization Notes`. Standing component convexity (`main.tex:112`) and nonnegativity/positivity assumptions (`0 < n`, `0 < L`, `0 < τ`, bounded diameter `D ≥ 0`) are carried explicitly in `IsConvexSmoothFiniteSum`, `IsStronglyConvexSmoothFiniteSum`, and `HasBoundedDiam`, and the complexity corollaries (`arcs_coro1_fo`, `arcs_coro1_zo`, `arcs_coro5_fo`, `arcs_coro5_zo`) explicitly branch on exact initialization (`D_0 = 0`) versus positive initial scale (`0 < D_0`, guaranteeing strictly positive `CondG` tolerances `η_{s,t}`). Joint non-vacuity witnesses across convex, strongly convex (both large-`n` and small-`n` regimes), and `STORC` settings are established in `nonVacuity_convex`, `nonVacuity_stronglyConvex_largeN`, `nonVacuity_stronglyConvex_smallN`, and `nonVacuity_storc`.

## Module Map

| Module | Role | Key Exports |
|:--- |:--- |:--- |
| [`Papers/arxiv_2109_08858.lean`](Papers/arxiv_2109_08858/) | Paper umbrella export | Public re-export of all 14 modules |
| [`Defs.lean`](Papers/arxiv_2109_08858/Defs.lean) | Preliminaries, assumptions, oracles, Appendix D smoothness/ZO lemmas | `IsConvexSmoothFiniteSum`, `IsStronglyConvexSmoothFiniteSum`, `HasBoundedDiam`, `centralDiffGrad_eq_basis_sum`, `norm_centralDiffGrad_sub_sq_le_quarter`, `avg_norm_grad_sub_sq_le` |
| [`CondG.lean`](Papers/arxiv_2109_08858/CondG.lean) | `CondG` subroutine (`Algorithm 1`) & `O((1 + γτ)D²/η)` LO bound | `condGObj`, `condGGap`, `condGBeta`, `IsCondGOutput`, `condGIter`, `condGStepsBound`, `condGIter_isCondGOutput`, `condGSolve` |
| [`FundamentalLemmas.lean`](Papers/arxiv_2109_08858/FundamentalLemmas.lean) | `ARCS` (`Algorithm 2`), probability tape, oracle counts, Appendix A & D | `ArcsSchedule`, `arcsInner`, `arcsEpoch`, `arcsRun`, `arcsMeasure`, `arcsDelta_*`, `arcs_lemma1`, `arcs_lemma2_fo`, `arcs_lemma2_zo_sharp`, `arcs_lemma2_zo` |
| [`ConvexConvergence.lean`](Papers/arxiv_2109_08858/ConvexConvergence.lean) | Convex schedules, Appendix B `Lemma 11`, convex convergence | `convexFOSchedule`, `convexZOSchedule`, `arcs_lemma8_fo`, `arcs_lemma8_zo`, `arcs_theorem1_fo`, `arcs_theorem1_zo` |
| [`ConvexComplexity.lean`](Papers/arxiv_2109_08858/ConvexComplexity.lean) | Convex `GQO`/`FQO`/`LO` complexity (`Corollary 6`) | `cvx_arcsGQOCalls_*`, `cvx_arcsFQOCalls_eq`, `cvx_arcsLOCalls_*`, `arcs_coro1_fo`, `arcs_coro1_zo` |
| [`StronglyConvexEpochs.lean`](Papers/arxiv_2109_08858/StronglyConvexEpochs.lean) | Appendix C `Lemma 12` and strongly convex schedules | `arcs_lemma9_fo`, `arcs_lemma9_zo_sharp`, `arcs_lemma9_zo`, `stronglyConvexFOSchedule`, `stronglyConvexZOSchedule`, `*_valid` |
| [`StronglyConvexRegimes.lean`](Papers/arxiv_2109_08858/StronglyConvexRegimes.lean) | Warm-up and large-`n` strongly convex convergence | `arcs_theorem2a_fo`, `arcs_theorem2a_zo_thm2`, `arcs_theorem2b_fo`, `arcs_theorem2b_zo_thm2` |
| [`StronglyConvexMain.lean`](Papers/arxiv_2109_08858/StronglyConvexMain.lean) | Small-`n` accelerated & unified three-regime strongly convex rates | `arcs_theorem2c_fo`, `arcs_theorem2c_zo_thm2`, `arcs_theorem2_fo`, `arcs_theorem2_zo` |
| [`StronglyConvexOracleCalls.lean`](Papers/arxiv_2109_08858/StronglyConvexOracleCalls.lean) | Strongly convex `GQO`/`FQO`/`LO` call bounds | `sc_arcsGQOCalls_*`, `sc_arcsFQOCalls_eq`, `sc_arcsLOCalls_*` |
| [`StronglyConvexComplexityBase.lean`](Papers/arxiv_2109_08858/StronglyConvexComplexityBase.lean) | Parameterized stopping-epoch inversion core | `scObjBound`, `sc_coro5_core` |
| [`StronglyConvexComplexity.lean`](Papers/arxiv_2109_08858/StronglyConvexComplexity.lean) | Strongly convex oracle complexity (`Corollary 8`) | `arcs_coro5_fo`, `arcs_coro5_zo` |
| [`Storc.lean`](Papers/arxiv_2109_08858/Storc.lean) | `STORC` algorithm and `Lemma 20` (`3 of Hazan & Luo 2016`) | `storcMinibatchGrad*`, `storcRun`, `storcMeasure`, `storcEpoch_potential_le`, `storcEpoch_sub_le` |
| [`StorcConvergence.lean`](Papers/arxiv_2109_08858/StorcConvergence.lean) | `STORC` parameter schedules & `Theorem 19` (`2 of Hazan & Luo 2016`) | `storcT_opt`, `storcM_opt`, `storcM_lip`, `storcD_sc`, `storc_expected_sub_le_convex_opt`, `storc_expected_sub_le_lipschitz`, `storc_expected_sub_le_stronglyConvex` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2109_08858/ErrataCounterexamples.lean) | Joint non-vacuity witnesses and formalization notes disproofs | `nonVacuity_*`, `lemma1_literal_counterexample`, `theorem2_zo_literal_gamma_counterexample`, `lemma4_zo_ne_zero_counterexample`, `storc_sc_literal_D_s_counterexample`, `theorem2b_zo_gamma_pow_counterexample` |

## Source-to-Lean Correspondence

| Compiled Source Item | `main.tex` Lines | Lean Declarations | Module |
|:--- |:--- |:--- |:--- |
| `Definition 1` (``, smooth/convex/strongly convex) | `210–221` | `hasLipschitzGrad_iff_continuous_and_abs_sub_le`, `convexOn_univ_iff_tangent_le`, `strongConvexOn_univ_iff_sub_norm_sq_convex`, `strongConvexOn_univ_iff_tangent_le`, `strongConvexOn_zero_iff_convexOn` | `Defs.lean` |
| `A 2` (``, ``) | `224–226` | `IsConvexSmoothFiniteSum` | `Defs.lean` |
| `A 3` (``, ``) | `227–229` | `IsStronglyConvexSmoothFiniteSum` | `Defs.lean` |
| `A 4` (``) | `230–232` | `HasBoundedDiam` | `Defs.lean` |
| Oracles (GQO, FQO, LO) & `\eqref{coord_estimator}` | `236–257` | `gradQueryOracle`, `funcQueryOracle`, `IsLinearMaxOracle`, `centralDiffGrad_eq_basis_sum`, `centralDiffGrad_finiteSumObj` | `Defs.lean` |
| `CGS` & `CondG` subproblem (`\eqref{cgs}`, `\eqref{condg_problem}`, `\eqref{cgsH}`) | `261–288` | `condGObj`, `condGGrad`, `cgsObj`, `condGObj_zero_tau_eq_cgsObj`, `IsCgsEpochStep`, `IsCondGOutput.obj_sub_le` | `CondG.lean` |
| `Algorithm 1` (``, `CondG`, `\eqref{condg}`, `\eqref{alpha}`) | `290–309` | `condGGap`, `condGBeta`, `isMinOn_condGBeta`, `IsCondGOutput`, `condGIter`, `condGStepsBound`, `condGIter_isCondGOutput`, `canonicalLinearOracle`, `condGSolve`, `condGSolve_isCondGOutput` | `CondG.lean` |
| `Algorithm 2` (``, `ARCS`) | `313–340` | `ArcsSchedule`, `arcsUnder`, `arcsBar`, `arcsZOGrad`, `arcsInnerStep`, `arcsInner`, `arcsEpoch`, `ArcsTape`, `arcsRun`, `arcsMeasure`, `arcsGQOCalls`, `arcsFQOCalls`, `arcsLOCalls` | `FundamentalLemmas.lean` |
| `Theorem 5` (``, Convex convergence) | `344–377` | `convexFOSchedule`, `convexZOSchedule`, `arcs_theorem1_fo`, `arcs_theorem1_zo` | `ConvexConvergence.lean` |
| `Corollary 6` (``, Convex oracle complexity) | `379–396` | `cvx_arcsGQOCalls_*`, `cvx_arcsFQOCalls_eq`, `cvx_arcsLOCalls_*`, `arcs_coro1_fo`, `arcs_coro1_zo` | `ConvexComplexity.lean` |
| `Theorem 7` (``, Strongly-convex convergence) | `404–444` | `stronglyConvexFOSchedule`, `stronglyConvexZOSchedule`, `arcs_theorem2_fo`, `arcs_theorem2_zo` (repaired ZO `γ_s`) | `StronglyConvexEpochs.lean`, `StronglyConvexMain.lean` |
| `Corollary 8` (`main.tex:446–469`, Strongly-convex oracle complexity) | `446–469` | `sc_arcsGQOCalls_*`, `sc_arcsFQOCalls_eq`, `sc_arcsLOCalls_*`, `sc_coro5_core`, `arcs_coro5_fo`, `arcs_coro5_zo` | `StronglyConvexOracleCalls.lean`, `StronglyConvexComplexityBase.lean`, `StronglyConvexComplexity.lean` |
| `Lemma 9` (``, deterministic subproblem descent) | `725–798` | `arcs_lemma1` (repaired `‖x - xUnder‖^2` RHS; disproof `lemma1_literal_counterexample`) | `FundamentalLemmas.lean`, `ErrataCounterexamples.lean` |
| `Lemma 10` (``, one-step conditional descent) | `800–913` | `arcs_lemma2_fo`, `arcs_lemma2_fo_strict`, `arcs_lemma2_zo_sharp`, `arcs_lemma2_zo` | `FundamentalLemmas.lean` |
| `Lemma 11` (``, convex one-epoch descent) | `916–999` | `cvxLs`, `cvxRs`, `arcs_lemma8_fo`, `arcs_lemma8_zo_sharp`, `arcs_lemma8_zo` | `ConvexConvergence.lean` |
| `Lemma 12` (``, strongly-convex one-step descent) | `1182–1225` | `arcs_lemma9_fo`, `arcs_lemma9_fo_strict`, `arcs_lemma9_zo_sharp`, `arcs_lemma9_zo`, `arcs_lemma9_zo_strict_dim` | `StronglyConvexEpochs.lean` |
| `Theorem 13` (``, warm-up epochs `s ≤ s₀`) | `1227–1324` | `arcs_theorem2a_fo`, `arcs_theorem2a_zo_lyapunov_sharp`, `arcs_theorem2a_zo`, `arcs_theorem2a_zo_thm2` | `StronglyConvexRegimes.lean` |
| `Theorem 14` (``, large-`n` linear convergence) | `1326–1473` | `arcs_theorem2b_fo`, `arcs_theorem2b_zo_sharp`, `arcs_theorem2b_zo`, `arcs_theorem2b_zo_thm2` | `StronglyConvexRegimes.lean` |
| `Theorem 15` (``, small-`n` accelerated convergence) | `1475–1734` | `arcs_theorem2c_fo_gamma`, `arcs_theorem2c_fo`, `arcs_theorem2c_zo_sharp_gamma`, `arcs_theorem2c_zo_sharp`, `arcs_theorem2c_zo`, `arcs_theorem2c_zo_thm2` | `StronglyConvexMain.lean` |
| `Lemma 16` (``, coordinate-wise estimator error) | `1776–1782` | `norm_centralDiffGrad_sub_sq_le_quarter`, `norm_centralDiffGrad_sub_sq_le`, `norm_centralDiffGrad_sub_le` | `Defs.lean` |
| `Lemma 17` (``, component gradient smoothness bound) | `1784–1804` | `avg_norm_grad_sub_sq_le` | `Defs.lean` |
| `Lemma 18` (``, FO & ZO `δ_t` expectation/variance) | `1806–1834` | `arcsDelta_fo_avg_eq_zero`, `arcsDelta_fo_var_le`, `arcsDelta_zo_avg_eq`, `arcsDelta_zo_var_le_sharp`, `arcsDelta_zo_var_le` | `FundamentalLemmas.lean` |
| `Algorithm E.1` (``, `STORC`) | `1842–1861` | `storcMinibatchGrad`, `storcUnder`, `storcInnerStep`, `storcInner`, `storcEpoch`, `StorcTape`, `storcRun`, `storcMeasure` | `Storc.lean` |
| `Theorem 19` (`2 of Hazan & Luo 2016`) | `1882–1891` | `storc_expected_sub_le_convex_opt`, `storc_expected_sub_le_lipschitz`, `storc_expected_sub_le_stronglyConvex` (with repaired `storcD_sc`) | `StorcConvergence.lean` |
| `Lemma 20` (`3 of Hazan & Luo 2016`) | `1894–1935` | `storcEpoch_potential_le`, `storcEpoch_sub_le` | `Storc.lean` |
