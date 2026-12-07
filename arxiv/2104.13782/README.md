# Formalization of `arXiv:2104.13782v5`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Smoothing Proximal Gradient Methods for Nonsmooth Sparsity Constrained Optimization: Optimality Conditions and Global Convergence*
- **Author(s)**: Ganzhao Yuan
- **Copyright**: Copyright © 2023 Ganzhao Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.13782 (`arXiv:2104.13782v5`); arXiv math.OC (2023-12-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes Sections 1–4 and Appendices A–C (`app:sect:useful`, `app:sect:smooth:analysis`, `app:sect:rate`) of `arXiv:2104.13782v5` (`main.tex`, using the shared `[theorem]` counter of `myinit.tex:18-27`) in Lean 4 with zero `sorry`s, using canonical Euclidean, smoothness (`TauCeti.HasLipschitzGrad`, `StrongConvexOn`), spectral (`Matrix.IsHermitian`), measure-theoretic Bochner expectation, and Moreau-envelope (`TauCeti.moreauEnvelope`, `TauCeti.proximalMap`, `TauCeti.subdifferential`) libraries from `Mathlib`, `TauCeti`, and `PaperLib`.

All sound definitions, assumptions (repaired), lemmas, and convergence theorems are proved under standard Lean axioms, alongside non-degenerate inhabitation witnesses (`standingAssumptions_nonempty`, `quadMajorizer_nonempty`, `spgm_iht_joint_witness`, `spgm_bcd_joint_witness`). Specifically, `Lemma 3.1`, `Lemma 3.2` (with repaired local Lipschitzness in Part (b)), `Lemma 4.1` (a)–(f), `Lemma 4.2` (a)–(c), `Theorem 4.4` (`theorem:convergence:iht` (a)–(c)), `Lemma 4.5` (`lemma:iht:bound` (a)–(c)), `Theorem 4.6` (`theorem:IHT:stepsize:constant`, with literal `eq:IHT:constant:x` and an explicit counterexample + sharp repair for `eq:IHT:constant:F`), `Theorem 4.7` (`theorem:IHT:stepsize:diminishing`), `Lemma 4.8` (`lemma:bcd:simple:basic`), `Theorem 4.10` (`theorem:convergence:bcd` (a)–(c)), `Lemma 4.11` (`lemma:condition:constant`), `Lemma 4.12` (`lemma:bcd:bound` Part (a) and a repaired proof of Part (c)), and Appendix A Lemmas `Lemma A.1` (`lemma:relation`) and `Lemma A.2` (`lemma:two:non:negative:sequences`) are formally proved. Several key claims in `arXiv:2104.13782v5` are false as stated under the paper's standing and local hypotheses (`Proposition 3.6`, `Lemma 4.12` Part (b), Appendix `Lemma C.1` (`lemma:BCD:Ht1:Ht`), `Theorem 4.13` (`theorem:DEC:stepsize:constant`), and `Theorem 4.14` (`theorem:DEC:stepsize:diminishing`)); each is formally refuted by explicit `0`-`sorry` counterexamples under standard Lean axioms (`## Formalization Notes`). Section 5 (`sect:exp`), Section 6 (`Conclusions`), and Appendix D (`app:sect:exp`, empirical MATLAB experiments and Figures 1–2) contain only empirical experiments, concluding remarks, and numerical plots, with no additional mathematical theorems or proofs.

## Formalization Notes

### 1. Standing Assumptions `ass:1` and `ass:2` (`main.tex:201-215`, `arXiv:2104.13782v5`)

- **Observation**: Literal `Assumption 2.1` (`ass:1`) asserts `‖∇f(x)‖ ≤ L_f` for all `s`-sparse `x`, while `Assumption 2.2` (`ass:2`) asserts restricted `V_s`-strong convexity (`V_s > 0`) on all `s`-sparse pairs. Whenever `1 ≤ n` and `1 ≤ s`, evaluating `ass:2` on `0` and `t • e₀` yields `V_s t² ≤ 2 |L_f| t`, which fails for large `t`.
- **Lean verification**: `Papers.arxiv_2104_13782.literal_assumptions_inconsistent` proves `HasLiteralAssumptions → False` for all `1 ≤ n`, `1 ≤ s`, `0 < V_s`.
- **Formalization repair**: `HasStandingObjAssumptions` retains convexity and differentiability of `f`, convexity and global `L_h`-Lipschitzness of `h` on `ℝᵐ` (implying `‖v‖ ≤ L_h` for every subgradient `v ∈ ∂h(y)` via `HasStandingObjAssumptions.norm_le_of_mem_subdiff_h`), restricted `(V_s, M_s)` Bregman bounds (`ass:2`), and restricted `A_s`-boundedness of `A` (`ass:3`). `HasQuadMajorizer` packages the self-adjoint matrix `Mtilde` of `eq:inequality:H`, and `HasGlobalObjAssumptions` packages the global smooth/convex case. Trajectory/pointwise gradient bounds `‖gradF x‖ ≤ L_f` are passed explicitly where invoked. `standingAssumptions_nonempty`, `quadMajorizer_nonempty`, `spgm_iht_joint_witness`, and `spgm_bcd_joint_witness` prove joint non-vacuity.

### 2. `Lemma 3.2(b)` Global Lipschitz Statement (`lemma:lip:variable:x`, `main.tex:390`, `arXiv:2104.13782v5`)

- **Observation**: Global Lipschitz continuity of `F(·)` and `G(·; μ)` is incompatible with restricted `V_s`-strong convexity (`V_s > 0`).
- **Lean verification**: `Papers.arxiv_2104_13782.lemma_lip_variable_x_b_global_refuted` proves on `(n = m = s = 2, f(x) = ½‖x‖², h(y) = ‖y‖₁, A = I)` under `HasGlobalObjAssumptions` that neither `smoothedObj f h A 0 · μ` (for any `μ > 0`) nor `reducedObj f h A 0` is globally `LipschitzWith L` for any `L`.
- **Formalization repair**: `lemma_lip_variable_x_b_grad`, `lemma_lip_variable_x_b_subdiff`, and `lemma_lip_variable_x_b_lip_on` prove the pointwise gradient/subgradient `L_F`-bounds and segment `L_F`-Lipschitzness wherever `‖∇f‖ ≤ L_f`.

### 3. `Proposition 3.6` Optimality Hierarchy (`proposition:hierarchy`, `main.tex:450-457`, `arXiv:2104.13782v5`)

- **Observation**: In `v5`, `Definition 3.4` (`def:point:L`) and `Definition 3.5` (`def:point:K`) define Lipschitz and block-`k` stationarity at a fixed smoothing parameter `μ > 0` via the majorizers `Ṁ` and `M̈` of the smoothed penalty problem, whereas `Definition 3.3` (basic stationarity) and global optimality `xBar` are defined for the exact nonsmooth objective `F(x) = f(x) + h(Ax - b)`. For any fixed `μ > 0` and nonsmooth `h`, the smoothed minimizer is shifted away from the exact nonsmooth minimizer, so neither `{\bar{x}} = {\ddot{x}_{[n]}}` nor `{\ddot{x}_{[k]}} ⊆ {\check{x}}` holds.
- **Lean verification**: `Papers.arxiv_2104_13782.IsBlockKStationary.mono` proves `{\ddot{x}_{[k₂]}} ⊆ {\ddot{x}_{[k₁]}}` for `k₁ ≤ k₂ ≤ n`, while `Papers.arxiv_2104_13782.proposition_hierarchy_refuted` disproves the remaining inclusions for every `μ ∈ (0, 1)` on `n = m = s = 3, k = 2` with nonsmooth `h(y) = 2‖y‖₁`, `f(x) = ½‖x - 2·1‖²`, `A = I`, `b = 1`, `Mtilde = I`, `θ = θ₁ = θ₂ = 1`: (1) the global sparse minimizer `xBar = 1` fails both `IsBlockKStationary` (`k = 3`) and `IsLipschitzStationary`; and (2) `xDot = (1 + μ / (1 + μ)) • 1`, `yDot = 0` satisfies `IsBlockKStationary` (`k = 3, 2`) and `IsLipschitzStationary`, yet fails both `IsGlobalSparseMin` and `IsBasicStationary`.
- **Omitted downstream results** (depend on `proposition:hierarchy`): None (subsequent results in Section 4 do not invoke the failed inclusions).

### 4. Algorithm 1 Initialization and Proximal Drift (`algo:main`, `main.tex:257, 818, 907, 1025, 1029`, `arXiv:2104.13782v5`)

- **Observation**: Algorithm 1 specifies inputs `x¹` and `μ¹`, while `Lemma 4.1` (at `t = 1`), `Theorem 4.4` (`(μ⁰)⁻¹` in `main.tex:907-911` vs `(μ¹)⁻¹` in `main.tex:1568-1607`), and `Theorem 4.10` (`(μ¹)⁻¹` in `main.tex:1025-1027` vs `(μ⁰)⁻¹` in `main.tex:1029`) require `0 < μ¹ ≤ μ⁰` and `y¹ = P_{μ⁰}(A x¹ - b)`. Moreover, in the appendix proofs of `Theorem 4.4(c)` (`main.tex:1599`) and `Theorem 4.10(c)` (`main.tex:1882`), `y^{t̄} = P_{μ^{t̄-1}}(A x^{t̄} - b)` differs from `P_{μ^{t̄}}(A x^{t̄} - b)` under diminishing `μ^t`.
- **Formalization treatment**: `IsProxYSeq`, `IsSPGMIHTTraj`, and `IsSPGMBCDProcess` record `μ 0 ≥ μ 1 ≥ … > 0` and `y 1 = moreauProx h (μ 0) (A (x 1) - b)`. Using the proximal parameter-Lipschitz bound (`prox_mu_lip`) and combined telescoping bound (`sum_psi_add_prox_drift_diminishing`) in `TrajectoryBounds.lean`, the exact iteration-complexity statements of `Theorem 4.4(c)` and `Theorem 4.10(c)` hold cleanly without weakening for both constant and diminishing stepsizes (`theorem_convergence_iht_c_{const,diminishing}`, `theorem_convergence_bcd_c_{const,diminishing}`).

### 5. `Theorem 4.6` Constant-Stepsize Objective Bound (`theorem:IHT:stepsize:constant`, `main.tex:953, 1721`, `arXiv:2104.13782v5`)

- **Observation**: In `main.tex:1721`, `Lemma A.2` (`lemma:two:non:negative:sequences`) is applied to `Λ^t = 6 L_F² / H² + (μ̄ L_h² - 2 Δ_F^t) / H + 2 L_F ‖xBar‖ / H` without ensuring `Λ^t ≥ 0`. When `Λ^t < 0`, replacing `(1 - γ^t) / (1 - γ)` by `1 / (1 - γ)` reverses the inequality and breaks the literal objective bound `eq:IHT:constant:F` (`main.tex:953`).
- **Lean verification**: `Papers.arxiv_2104_13782.theorem_iht_stepsize_constant_F_literal_refuted` gives an explicit counterexample at `t = 1` on `n = m = s = 2` (`f(x) = 50 ‖x‖²` with `V_s = 1, M_s = 100`, `h = 0`, `A = 1000 I`, `b = 0`, `xBar = 0`, `x¹ = (0, 1)`, `μ̄ = 1`, `θ = 1`, `L_f = 100`), where `Δ_F^1 = 50 > K₁ γ + D₁ μ̄ + L_F ‖xBar‖`.
- **Formalization repair**: `theorem_iht_stepsize_constant_rec` and `theorem_iht_stepsize_constant_x` prove the exact literal recursive inequality (`main.tex:951`) and iterate bound `eq:IHT:constant:x` (`main.tex:956`) unconditionally, and `theorem_iht_stepsize_constant_F_repaired` proves both the exact sharp unconditional bound `Δ_F^t ≤ K₁ γ^t / (1 - γ^t) + D₁ μ̄ + L_F ‖xBar‖` (preserving the exact geometric convergence rate as `t → ∞`) and the literal `eq:IHT:constant:F` bound whenever `Δ_F^t ≤ 3 L_F² / H + ½ μ̄ L_h² + L_F ‖xBar‖`.

### 6. `Lemma 4.12(b)`, Appendix `Lemma C.1`, `Theorem 4.13`, and `Theorem 4.14` (`main.tex:1076, 1106-1134, 2052-2146`, `arXiv:2104.13782v5`)

- **Observations**:
  1. In `lemma:bcd:bound` (b) (`main.tex:1076, 1962`, and `gamma:1111` at `main.tex:1989`), the pointwise identity `⟪H^t_{BB} (x_B^{t+1} - x_B^t), x_B^{t+1}⟫ = -⟪r_B^t, x_B^{t+1}⟫` (`bcdStep_inner_hessian_eq`) is valid, but applying `Lemma 4.8` (`lemma:bcd:simple:basic`) to replace `E_B[-⟪r_B^t, x_B^{t+1}⟫]` with `-Z_n^k E[⟪r^t, x^{t+1}⟫]` fails because `x^{t+1}` depends on the sampled block `B = B^t`. Splitting `-⟪r_B^t, x_B^{t+1}⟫ = -⟪r_B^t, x_B^t⟫ + ⟪r_B^t, x_B^t - x_B^{t+1}⟫` before taking the conditional block expectation bypasses Part (b) and yields a valid proof of `lemma:bcd:bound` (c) (`lemma_bcd_bound_c`).
  2. In `eq:Ht:Ht1` (`main.tex:2052-2056`, used by `theorem:DEC:stepsize:constant`) and `lemma:BCD:Ht1:Ht` (`main.tex:2118-2120, 2134`, used by `theorem:DEC:stepsize:diminishing`), the proofs equate `E[‖x^{t+1} - xBar‖_{H_*^{t+1}}²]` with `E[‖x^{t+1} - xBar‖_{H_*^t}²]`. This fails because `x^{t+1}` is contracted specifically on the block `B^t` defining `H_*^t`, whereas `H_*^{t+1}` projects onto an independent fresh block `B^{t+1}`. Consequently, the claimed global convergence rates (`γ = 1 - V_s / H_up` and `K₄ / t + D₄ (1 + ln t) / t`) lack any `k / n` slowdown factor, whereas updating `k` out of `n` coordinates per iteration leaves at least `(1 - k / n)^t` of coordinates untouched after `t` steps.
- **Lean verification** (in `SPGMBCDRefutations.lean`, all satisfying `HasGlobalObjAssumptions`, `HasStandingObjAssumptions`, `HasQuadMajorizer`, `IsGlobalSparseMin`, `θ₁ ≥ T₁(ε)`, `θ₂ ≥ T₂(ε)`, `IsSPGMBCDProcess`, and uniform gradient bounds):
  - `Papers.arxiv_2104_13782.lemma_bcd_bound_b_refuted`: counterexample to `Lemma 4.12(b)` on `n = m = s = 4, k = 2` (`2 ≤ k ≤ n - 1`, `f(x) = ½‖x + e₀‖²`, `h = 0`, `A = Mtilde = I`, `μ = 1`, `θ₁ = θ₂ = 1`), where `LHS = 1 / 8 > 1 / 16 = RHS`. (`bcdStep_inner_hessian_eq`, `lemma_bcd_bound_a`, and `lemma_bcd_bound_c` via a repaired proof bypassing Part (b) are proved in full in `SPGMBCD.lean`.)
  - `Papers.arxiv_2104_13782.lemma_bcd_ht1_ht_refuted`: counterexample to Appendix `Lemma C.1` on `n = m = s = 4, k = 2` (`2 ≤ k ≤ n - 1`, `f(x) = ½‖x‖²`, `h = 0`, `A = Mtilde = I`, `μ^t = 2 / (t + 1)`, `η = 2`, `t₀ = 1`, `ε = θ₁ = θ₂ = 1`, `x¹ = 1`), where `LHS = 125 / 32 > 97 / 32 = RHS`.
  - `Papers.arxiv_2104_13782.theorem_dec_stepsize_constant_rec_refuted` (recursive inequality at `t = 1` on `n = m = s = 4, k = 2`, where `LHS = 25 / 8 > 3 = RHS`) and `Papers.arxiv_2104_13782.theorem_dec_stepsize_constant_refuted` (finite-horizon bounds `eq:BCD:constant:F` and `eq:BCD:constant:x` at `t = 45` on `n = m = s = 400, k = 2` with `μ̄ = 1 / 10`, where `Δ_F^45 ≥ 156 > 100 > RHS_F` and `Δ_x^46 ≥ 310 > 200 > RHS_x`).
  - `Papers.arxiv_2104_13782.theorem_dec_stepsize_diminishing_rec_refuted` (recursive inequality at `t = 1` on `n = m = s = 4, k = 2`, where `Φ² - Φ¹ = 1 / 8 > 0 = RHS`) and `Papers.arxiv_2104_13782.theorem_dec_stepsize_diminishing_refuted` (finite-horizon bounds `eq:BCD:diminishing:F` and `eq:BCD:diminishing:x` at `t = 50` on `n = m = s = 1000, k = 2` with `μ^t = 2 / (t + 1)`, where `Δ_F^50 ≥ 451 > 240 ≥ RHS_F` and `Δ_x^51 ≥ 900 > 471 > RHS_x`).
- **Omitted downstream results**: None for `lemma:bcd:bound` (b) (`lemma:bcd:bound` (c) is proved directly without Part (b); `theorem:DEC:stepsize:constant` and `theorem:DEC:stepsize:diminishing` are independently refuted); `Theorem 4.14` (`theorem:DEC:stepsize:diminishing`, `main.tex:1122-1134`) depends on `lemma:BCD:Ht1:Ht` and is independently refuted; `Theorem 4.14` is the final theoretical result in the paper.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2104_13782` (`Papers/arxiv_2104_13782.lean`) | Umbrella re-exporting all seven paper modules |
| `Papers.arxiv_2104_13782.Defs` | Objectives (`primalObj`, `reducedObj`, `penalizedObj`, `penalizedObjReal`, `smoothedObj`, `moreauProx`), `HasLiteralAssumptions`, `literal_assumptions_inconsistent`, repaired `HasStandingObjAssumptions` / `HasQuadMajorizer` / `HasGlobalObjAssumptions`, non-vacuity witnesses (`standingAssumptions_nonempty`, `quadMajorizer_nonempty`), Algorithm 1 majorizers & step/trajectory predicates, and Appendix A `Lemma A.1` (`pythagoras_quadForm`) / `Lemma A.2` (`seq_geom_bound_exact`, `nonneg_seq_geom_bound`) |
| `Papers.arxiv_2104_13782.SmoothAnalysis` | `Lemma 3.1` (`lemma_lip_variable_mu`), `Lemma 3.2` (a)–(c) (`lemma_lip_variable_x_*` + `lemma_lip_variable_x_b_global_refuted`), `Definitions 3.3–3.5` (`IsBasicStationary`, `IsLipschitzStationary`, `IsBlockKStationary`), `IsBlockKStationary.mono`, and `proposition_hierarchy_refuted` |
| `Papers.arxiv_2104_13782.TrajectoryBounds` | `Lemma 4.1` (a)–(f) (`lemma_first_bound_*`), `prox_mu_lip`, `sum_psi_add_prox_drift_diminishing`, `norm_sub_globalSparseMin_le`, and `Lemma 4.2` (a)–(c) (`lemma_bound_negative_l2_*`) |
| `Papers.arxiv_2104_13782.BlockExpectations` | `uniformBlockMeasure`, `uniformTrajMeasure`, `integral_traj_cond_block`, `Lemma 4.8` (`lemma_bcd_simple_basic_*`), block-submatrix eigenvalues (`Vup`, `Vlow`, `Aup`, `Alow`, `Hup`, `Hlow`, `kappa`), `Lemma 4.11` (`lemma_condition_constant`, `lemma_condition_constant_kappa`), and `IsSPGMBCDProcess` |
| `Papers.arxiv_2104_13782.SPGMIHT` | `Definition 4.3` (`IsApproxLipschitzStationary`), `Theorem 4.4` (`theorem_convergence_iht_*`), `Lemma 4.5` (`lemma_iht_bound_*`), `Theorem 4.6` (`theorem_iht_stepsize_constant_{rec,x,F_repaired,F_literal_refuted}`), `Theorem 4.7` (`theorem_iht_stepsize_diminishing_{rec,F,x}`), and `spgm_iht_joint_witness` |
| `Papers.arxiv_2104_13782.SPGMBCD` | `Definition 4.9` (`IsApproxBlockKStationary`), `Theorem 4.10` (`theorem_convergence_bcd_*`), `Lemma 4.12` (a) & repaired (c) (`lemma_bcd_bound_a`, `bcdStep_inner_hessian_eq`, `lemma_bcd_bound_c`), and `spgm_bcd_joint_witness` |
| `Papers.arxiv_2104_13782.SPGMBCDRefutations` | Refutations `lemma_bcd_bound_b_refuted`, `lemma_bcd_ht1_ht_refuted`, `theorem_dec_stepsize_constant_{rec_,}refuted`, and `theorem_dec_stepsize_diminishing_{rec_,}refuted` |

## Source Coverage

| Source Item (`main.tex`, `arXiv:2104.13782v5`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Problem (`eq:main`, `eq:proximal:operator`, `eq:penalty:J`, `G`, `F`) | `primalObj`, `moreauProx`, `penalizedObj`, `penalizedObjReal`, `penalizedSmoothTerm`, `smoothedObj`, `reducedObj` | Formalized |
| `Assumptions 2.1–2.3` (`ass:1`, `ass:2`, `ass:3`, `main.tex:201-223`) | `HasLiteralAssumptions`, `literal_assumptions_inconsistent`, `HasStandingObjAssumptions`, `HasQuadMajorizer`, `HasGlobalObjAssumptions`, `standingAssumptions_nonempty`, `quadMajorizer_nonempty` | Repaired & Proved |
| `Algorithm 1` (`algo:main`, `main.tex:253-304`) | `ihtMajorizer`, `bcdMajorizer`, `penalizedSmoothTerm_le_{iht,bcd}Majorizer`, `IsSPGMIHTStep`, `IsSPGMIHTTraj`, `Block`, `IsSPGMBCDStep`, `IsProxYSeq`, `IsSPGMBCDProcess` | Formalized |
| `Lemma 3.1` (`lemma:lip:variable:mu`, `main.tex:377-381`) | `lemma_lip_variable_mu` | Proved |
| `Lemma 3.2` (a)–(c) (`lemma:lip:variable:x`, `main.tex:383-397`) | `lemma_lip_variable_x_a`, `lemma_lip_variable_x_b_{grad,subdiff,lip_on,global_refuted}`, `lemma_lip_variable_x_c_{sparse,global}` | Proved (`(b)` repaired) |
| `Definition 3.3` (`main.tex:408-412`) | `IsBasicStationary` | Formalized |
| `Definition 3.4` (`def:point:L`, `main.tex:421-433`) | `IsLipschitzStationary` | Formalized |
| `Definition 3.5` (`def:point:K`, `main.tex:436-444`) | `IsBlockKStationary` | Formalized |
| `Proposition 3.6` (`proposition:hierarchy`, `main.tex:450-457`) | `IsBlockKStationary.mono`, `proposition_hierarchy_refuted` | Monotonicity Proved + Remaining Refuted |
| `Lemma 4.1` (a)–(f) (`lemma:first:bound`, `main.tex:818-855`) | `lemma_first_bound_{a,b,c_general,c_const,c_diminishing,d,e,e_ereal,f_const,f_diminishing}` | Proved |
| `Lemma 4.2` (a)–(c) (`lemma:bound:negative:l2`, `main.tex:865-880`) | `norm_sub_globalSparseMin_le`, `lemma_bound_negative_l2_{a,b,c}` | Proved |
| `Definition 4.3` (Approx. Lipschitz Stationary, `main.tex:895-898`) | `proxYArgmin`, `ihtSubprobArgmin`, `IsApproxLipschitzStationary` | Formalized |
| `Theorem 4.4` (a)–(c) (`theorem:convergence:iht`, `main.tex:902-914`) | `theorem_convergence_iht_{a,a_mu0,b_const,b_diminishing,c_const,c_diminishing}` | Proved |
| `Lemma 4.5` (a)–(c) (`lemma:iht:bound`, `main.tex:925-940`) | `lemma_iht_bound_{a,b,c}` | Proved |
| `Theorem 4.6` (`theorem:IHT:stepsize:constant`, `main.tex:950-962`) | `theorem_iht_stepsize_constant_{rec,x,F_repaired,F_literal_refuted}`, `spgm_iht_joint_witness` | Proved (`eq:IHT:constant:F` repaired) |
| `Theorem 4.7` (`theorem:IHT:stepsize:diminishing`, `main.tex:966-978`) | `theorem_iht_stepsize_diminishing_{rec,F,x}`, `spgm_iht_joint_witness` | Proved |
| `Lemma 4.8` (`lemma:bcd:simple:basic`, `main.tex:994-998`) | `lemma_bcd_simple_basic_{inner,inner_integral,norm_sq}` | Proved |
| `Definition 4.9` (Approx. Block-`k` Stationary, `main.tex:1004-1009`) | `bcdSubprobArgmin`, `bcdProxYArgmin`, `bcdStationarityResidual`, `IsApproxBlockKStationary` | Formalized |
| `Theorem 4.10` (a)–(c) (`theorem:convergence:bcd`, `main.tex:1018-1039`) | `theorem_convergence_bcd_{a,b_const,b_diminishing,c_const,c_diminishing}`, `spgm_bcd_joint_witness` | Proved |
| `Lemma 4.11` (`lemma:condition:constant`, `main.tex:1060-1064`) | `lemma_condition_constant`, `lemma_condition_constant_kappa` | Proved |
| `Lemma 4.12` (a)–(c) (`lemma:bcd:bound`, `main.tex:1068-1092`) | `lemma_bcd_bound_a`, `lemma_bcd_bound_b_refuted`, `bcdStep_inner_hessian_eq`, `lemma_bcd_bound_c` | `(a)` Proved, `(b)` Refuted, `(c)` Repaired & Proved |
| `Theorem 4.13` (`theorem:DEC:stepsize:constant`, `main.tex:1106-1117`) | `theorem_dec_stepsize_constant_{rec_,}refuted` | Refuted |
| `Theorem 4.14` (`theorem:DEC:stepsize:diminishing`, `main.tex:1122-1134`) | `theorem_dec_stepsize_diminishing_{rec_,}refuted` | Refuted |
| `Lemma A.1` (`lemma:relation`, `main.tex:1216-1222`) | `pythagoras_quadForm` | Proved |
| `Lemma A.2` (`lemma:two:non:negative:sequences`, `main.tex:1226-1255`) | `seq_geom_bound_exact`, `nonneg_seq_geom_bound` | Proved |
| `Lemma C.1` (`lemma:BCD:Ht1:Ht`, `main.tex:2118-2146`) | `lemma_bcd_ht1_ht_refuted` | Refuted |
