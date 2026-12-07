# Formalization of `arXiv:2110.15578v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of G. Yu. Mehdiyeva, Y. T. Mehraliyev, and E. I. Azizbayov, *Nonlinear inverse problem for identifying a coefficient of the lowest term in hyperbolic equation with nonlocal conditions*, [`arXiv:2110.15578v1`](https://arxiv.org/abs/2110.15578v1) (`math.AP`, 2021-10-29).

## Formalization Notes

Source file: `Mehdiyeva_Mehraliyev_Azizbayov.tex` (`arXiv:2110.15578v1`, 2021-10-29). All counterexamples below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`MainTheorems.lean`](Papers/arxiv_2110_15578/MainTheorems.lean).

### 1. Biorthogonal Dual System `(9)` (`line 172`)

- **Printed statement**: Equation `(9)` (`Mehdiyeva_Mehraliyev_Azizbayov.tex:172`, `arXiv:2110.15578v1`) writes $Y_0(x) = 2$, $Y_{2k-1}(x) = 4\sin\lambda_k x$, and $Y_{2k}(x) = q(1 - q - px)\cos\lambda_k x$ (where $q = \beta / (1 + \beta)$).
- **Discrepancy & repair**: Compared with the primal basis `(8)` ($X_0(x) = px + q$, $X_{2k-1}(x) = (px + q)\cos\lambda_k x$, $X_{2k}(x) = \sin\lambda_k x$), `(9)` swaps $\sin$ and $\cos$ between odd and even indices and substitutes $q$ for $4$ in $Y_{2k}$. The biorthogonal dual basis satisfying $\int_0^1 X_m(x) Y_n(x)\,dx = \delta_{mn}$ is $Y_{2k-1}(x) = 4\cos\lambda_k x$ and $Y_{2k}(x) = 4(1 - q - px)\sin\lambda_k x$ (`Fourier.samarskiiIonkinDual`, proved in `Fourier.integral_samarskiiIonkin_biorthogonal` in [`Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/SamarskiiIonkinSystem/Basic.lean)).
- **Machine-checked counterexample**: `Papers.arxiv_2110_15578.erratum1_printed_dual_not_biorthogonal` proves that the printed formula `samarskiiDualPaper` gives $\int_0^1 X_2(x) Y_1^{\mathrm{paper}}(x)\,dx = 2 \ne 0$ for all $\beta \in \mathbb{R}$, and $\int_0^1 X_2(x) Y_2^{\mathrm{paper}}(x)\,dx = 0 \ne 1$ at $\beta = 0$.

### 2. Strict vs. Non-Strict Inequality in Condition $C_1$ (`line 252` vs. `line 476`)

- **Printed statement**: Condition $C_1$ (`Mehdiyeva_Mehraliyev_Azizbayov.tex:252`, `arXiv:2110.15578v1`) is stated as $\delta_1, \delta_2 \ge 0$ and $1 + \delta_1\delta_2 \ge \delta_1 + \delta_2$ (`CondC1Weak`), whereas line `476` of the same manuscript uses the strict condition $1 + \delta_1\delta_2 > \delta_1 + \delta_2$ (`CondC1`) to ensure $\rho_k(T) \ge 1 - (\delta_1 + \delta_2) + \delta_1\delta_2 > 0$.
- **Discrepancy & repair**: Equality $1 + \delta_1\delta_2 = \delta_1 + \delta_2$ permits $\rho_k(T) = 0$ when $\cos(\lambda_k T) = -1$, making $\rho_k(T)^{-1}$ in `(18)–(20)` and $G_k(t, \tau)$ undefined via division by zero. The formalization uses strict `CondC1` (`1 + δ₁ * δ₂ > δ₁ + δ₂`) throughout Theorems 2 and 3 and Remark 1.
- **Machine-checked counterexample**: `Papers.arxiv_2110_15578.erratum2_condC1Weak_zero_rhoMode` shows `CondC1Weak 1 0`, `¬ CondC1 1 0`, and `rhoMode 1 0 (1 / 2) 0 = 0`.

### 3. Omitted Coupling Factor `-2p` / `|2p|` and `+\delta_1\delta_2` Terms (`lines 321–352, 395–425, 487, 515–521, 551, 583–589, 621, 624, 636–652`)

- **Printed statement**: Equations `(19)` and `(20)` (`lines 321–352, 395–425`, `arXiv:2110.15578v1`) drop the scalar factor $-2p$ (where $p = (1 - \beta)/(1 + \beta)$) multiplying the coupled $u_{2k-1}$ terms derived from `(15)` (`u''_{2k} + \lambda_k^2 u_{2k} = F_{2k} - 2p\lambda_k u_{2k-1}`), and `(25)`, `(29)`, $A_3(T)$, and $B_3(T)$ (`lines 515–521, 583–589, 611, 636–652`) correspondingly omit $|2p|$. Separately, `(23)`, `(27)`, $A_1(T)$, and $B_1(T)$ (`lines 487, 551, 621, 624`) write $1 + 3\delta_1 + 3\delta_2$ instead of $1 + 3\delta_1 + 3\delta_2 + \delta_1\delta_2$ in the upper bound for $|G_0(t, \tau)|$.
- **Discrepancy & repair**: Retaining `-2p` in `(19)–(20)` (`evenModalRHS`) and `|2p|` in `constA3`/`constB3` makes `(19)–(20)` solve `(15)–(16)` and restores validity of the a priori bound `(29)`. Similarly, replacing `1 + 3\delta_1 + 3\delta_2` by `1 + 3\delta_1 + 3\delta_2 + \delta_1\delta_2` in `abs_greenZero_le_corrected`, `constA1`, and `constB1` restores `(23)` and `(27)` for all $\delta_1, \delta_2 \ge 0$.
- **Machine-checked counterexamples**:
  - `Papers.arxiv_2110_15578.erratum3_evenModalRHSPaper_ne_evenModalRHS` witnesses `evenModalRHS = 1/12 ≠ -(1/8) = evenModalRHSPaper` at $T = 1$, $\delta_1 = \delta_2 = 0$, $\beta = 2$, $\varphi = X_1$, $\psi = f = u = a = 0$, $t = 1/4$.
  - `Papers.arxiv_2110_15578.erratum3_printed_constants_lt_exact` witnesses `constB1Paper 1 (1/2) (1/2) < constB1 1 (1/2) (1/2)`, failure of the printed pointwise $|G_0(0, 1)|$ bound under `CondC1 10 10`, and `constB3Paper 1 0 0 < constB3 1 0 0 0`.
  - `Papers.arxiv_2110_15578.erratum3_printed_even_norm_bound_false` refutes the printed norm inequality `(29)` using `constA3Paper`/`constB3Paper` at $T = 1$, $\delta_1 = \delta_2 = 0$, $\beta = -1999/2001$ (`|2p| = 4000`), $\varphi = \psi = f = 0$, $a \equiv 1$, and $u$ supported on the first odd mode.
- **Minor typographical misprints in the same section**: Lemma 1 (`lines 187, 191`) and Lemma 2 (`lines 207, 214`, `(11)`) print $s = \overline{0, i}$ (where $s = i$ exceeds $C^{2i-1}$/$C^{2i}$), $k = 0$ on `line 191` (`v_{-1}`), and $v_{2k-1}$ in place of $v_{2k}$ on the left-hand side of the second estimate in `(11)`, while `(23)` (`line 487`) omits absolute-value bars around $\psi_0$. All of these are repaired cleanly in `lemma1_even_order_estimates`, `lemma2_odd_order_estimates`, and `norm_phiZeroMode_le`.

### 4. Sign of the Modal Sum in `(21)–(22)` (`lines 430, 437`)

- **Printed statement**: Equations `(21)` and `(22)` (`Mehdiyeva_Mehraliyev_Azizbayov.tex:430, 437`, `arXiv:2110.15578v1`) write
  $$a(t) = [h(t)]^{-1}\left\{h''(t) - f\!\left(\frac{1}{2}, t\right) - \frac{1}{2}\sum_{k=1}^\infty (-1)^k \lambda_k^2 u_{2k-1}(t)\right\}.$$
- **Discrepancy & repair**: Since $X_0''(1/2) = 0$, $X_{2k}''(1/2) = -\lambda_k^2\sin(\lambda_k/2) = 0$, and $X_{2k-1}''(1/2) = -\frac{1}{2}(-1)^k \lambda_k^2$, substituting $u_{xx}(1/2, t) = -\frac{1}{2}\sum_{k=1}^\infty (-1)^k \lambda_k^2 u_{2k-1}(t)$ into $h''(t) - u_{xx}(1/2, t) = a(t)h(t) + f(1/2, t)$ (`(7)`) yields `+\frac{1}{2}` in front of the sum (`coeffRecoveryRHS`, proved in `iteratedDerivWithin_two_eval_half` and `FixedPointRegularity.lean`).
- **Machine-checked counterexample**: `Papers.arxiv_2110_15578.erratum4_printed_coeffRecovery_counterexample` establishes `coeffRecoveryRHS ≠ coeffRecoveryRHSPaper` and verifies that the printed `-(1/2)` formula violates `(7)` at $t = 0$ for the concrete $C^2$ mode $u = (0, e_0, 0) \in B_{2,1}^3$ and $h \equiv 1$, $f \equiv 0$.

### 5. Lower Bound on Ball Radius $R$ in Theorems 2 and 3 (`lines 690, 735`)

- **Printed statement**: Theorems 2 and 3 (`Mehdiyeva_Mehraliyev_Azizbayov.tex:690, 735`, `arXiv:2110.15578v1`) state existence and uniqueness in $K_R = \{\|z\|_{E_T^3} \le R \le A(T) + 2\}$ without a positive lower bound on $R$.
- **Discrepancy & repair**: Self-mapping `(35)` only implies $\|\Phi z\|_{E_T^3} \le A(T) + B(T)(A(T) + 2)^2 < A(T) + 1 \le R$ when $A(T) + 1 \le R$ (or in particular $R = A(T) + 2$, as used in the proof on `line 706`). Without a lower bound on $R$, $R = 0$ satisfies $0 \le R \le A(T) + 2$ whenever data is nonzero, yet $K_0 = \{0\}$ contains no solution. Adding the hypothesis `constA T δ₁ δ₂ β φ ψ h f + 1 ≤ R` repairs existence in `theorem2_auxiliary_existsUnique` and `theorem3_classical_existsUnique`, while uniqueness on balls (`theorem2_auxiliary_unique_on_ball`, `theorem3_classical_unique_on_ball`) remains valid for every $R \le A(T) + 2$.
- **Machine-checked counterexample**: `Papers.arxiv_2110_15578.erratum5_small_radius_no_solution` exhibits $\delta_1 = \delta_2 = 1/4$, $\beta = 2$, $\varphi = X_1$, $\psi = 0$, $h \equiv -(2/5)$, $f \equiv 0$, $R = 0$, and $T > 0$ small (via `remark1_small_time`) satisfying **all** hypotheses of Theorems 2 and 3 (`C₁`–`C₅`, `CompatibilityConditions`, `(33)`, and Theorem 3's compatibility smallness bound) together with $0 \le R \le A(T) + 2$, yet proves that `Metric.closedBall (0 : ET3Space T) R` contains neither an `IsAuxiliarySolution` nor an `IsClassicalSolution`.

## Source & Attribution

- **Title**: *Nonlinear inverse problem for identifying a coefficient of the lowest term in hyperbolic equation with nonlocal conditions*
- **Author(s)**: G. Yu. Mehdiyeva, Y. T. Mehraliyev, E. I. Azizbayov
- **Copyright**: Copyright © 2021 G. Yu. Mehdiyeva, Y. T. Mehraliyev, E. I. Azizbayov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.15578 (`arXiv:2110.15578v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All compiled mathematical definitions, conditions, lemmas, remarks, and theorems from `Mehdiyeva_Mehraliyev_Azizbayov.tex` (`arXiv:2110.15578v1`, Sections 1–3) are formalized and proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — zero external megatheorems are used. Section 4 (`Conclusion`) and the acknowledgements contain prose commentary only.

Five local statement and formula discrepancies in the source preprint (biorthogonal dual basis formula `(9)`, weak vs. strict inequality in Condition $C_1$, omitted `-2p`/`|2p|` and `+\delta_1\delta_2` factors in `(19), (20), (23), (25), (27), (29), A_1, B_1, A_3, B_3`, sign of the modal sum in `(21)–(22)`, and missing lower radius bound $A(T) + 1 \le R$ in Theorems 2 and 3) are repaired cleanly in the main statements and documented with machine-checked counterexamples in `## Formalization Notes` and [`MainTheorems.lean`](Papers/arxiv_2110_15578/MainTheorems.lean). A joint non-vacuity and non-degeneracy witness (`theorem3_hypotheses_nonempty`, `nondegenerate_classical_solution_exists`) confirms that all hypotheses of Theorem 3 hold simultaneously for nonzero parameters $\delta_1, \delta_2, \beta \ne 0$, nonzero $\varphi, \psi, f$, and non-constant $h$.

## Source-to-Lean Correspondence

| Source result (`Mehdiyeva_Mehraliyev_Azizbayov.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Domain $D_T$, `(1)–(5)`, Definition 1, auxiliary problem `(1)–(3), (6), (7)`, compatibility (`lines 95–153`) | [`Defs.lean`](Papers/arxiv_2110_15578/Defs.lean) | `rectDomain`, `IsClassicalSolution`, `IsAuxiliarySolution`, `CompatibilityConditions` |
| Spaces $B_{2,T}^3$, $E_T^3$, conditions $C_1$–$C_5$, Green kernels $G_0, G_k$, constants `A`, `B` (`lines 223–681`) | [`Defs.lean`](Papers/arxiv_2110_15578/Defs.lean) | `B2Space3`, `ET3Space`, `CondC1`–`CondC5`, `greenZero`, `greenMode`, `constA`, `constB` |
| Theorem 1 (``, `lines 146–164`) | [`Equivalence.lean`](Papers/arxiv_2110_15578/Equivalence.lean) | `auxiliarySolution_of_classicalSolution`, `classicalSolution_of_auxiliarySolution`, `theorem1_equivalence` |
| Lemmas 1 and 2 (``, ``, `lines 181–219`) | [`ModalReduction.lean`](Papers/arxiv_2110_15578/ModalReduction.lean) | `lemma1_even_order_estimates`, `lemma2_odd_order_estimates`, `condC2_modal_estimates`, `condC3_modal_estimates` |
| Modal BVP reduction `(13)–(19), (21)–(22)` (`lines 283–441`) | [`ModalReduction.lean`](Papers/arxiv_2110_15578/ModalReduction.lean) | `zeroModalRHS`, `oddModalRHS`, `evenModalRHS`, `coeffRecoveryRHS`, `zeroModalSol_iff`, `harmonicModalSol_iff` |
| Lemma 3 & Corollary 1 (``, `lines 447–461`) | [`ModalSystem.lean`](Papers/arxiv_2110_15578/ModalSystem.lean) | `lemma3_modal_system`, `IsModalOperatorSolution`, `isModalOperatorSolution_of_auxiliarySolution`, `corollary1_auxiliary_uniqueness` |
| Coupled homogeneous Green identities & $\rho_1, \rho_2, C_4$ bounds (`lines 318–352, 515–602`) | [`CoupledEstimates.lean`](Papers/arxiv_2110_15578/CoupledEstimates.lean) | `coupledHomOne_eq`, `coupledHomTwo_eq`, `abs_freq_mul_coupledHomOne_le`, `abs_freq_mul_coupledHomTwo_le`, `condC4_spatial_series_eq` |
| Nonlinear operator $\Phi = (\Phi_1, \Phi_2)$ `(20), (22)` & fixed-point equivalence (`lines 463–474, 697–702`) | [`OperatorContraction.lean`](Papers/arxiv_2110_15578/OperatorContraction.lean) | `phiZeroMode`, `phiOddModes`, `phiEvenModes`, `phiOne`, `phiTwo`, `phiOp`, `phiOp_fixedPoint_iff_isModalOperatorSolution` |
| A priori bounds `(27)–(32)`, self-map `(35)`, Lipschitz bound `(36)`, Banach fixed point (`lines 550–714`) | [`Contraction.lean`](Papers/arxiv_2110_15578/Contraction.lean) | `norm_phiOp_le`, `phiOp_mapsTo_closedBall`, `norm_phiOp_sub_le`, `contractingWith_phiOp_restrict`, `modalOperatorSolution_existsUnique_on_ball` |
| $C^2$ regularity reconstruction & PDE `(1)–(3), (6), (7)` verification (`lines 715–719`) | [`FixedPointRegularity.lean`](Papers/arxiv_2110_15578/FixedPointRegularity.lean) | `auxiliarySolution_of_isModalOperatorSolution`, `isAuxiliarySolution_iff_isModalOperatorSolution` |
| Theorem 2 (``, `lines 685–720`) | [`MainTheorems.lean`](Papers/arxiv_2110_15578/MainTheorems.lean) | `theorem2_auxiliary_existsUnique`, `theorem2_auxiliary_unique_on_ball` |
| Remark 1 (`lines 693–695`) | [`MainTheorems.lean`](Papers/arxiv_2110_15578/MainTheorems.lean) | `remark1_small_time` |
| Theorem 3 (``, `lines 723–736`) | [`MainTheorems.lean`](Papers/arxiv_2110_15578/MainTheorems.lean) | `theorem3_classical_existsUnique`, `theorem3_classical_unique_on_ball` |
| Joint non-vacuity & non-degeneracy witness | [`MainTheorems.lean`](Papers/arxiv_2110_15578/MainTheorems.lean) | `theorem3_hypotheses_nonempty`, `nondegenerate_classical_solution_exists` |
| Discrepancy counterexamples | [`MainTheorems.lean`](Papers/arxiv_2110_15578/MainTheorems.lean) | `erratum1_printed_dual_not_biorthogonal`, `erratum2_condC1Weak_zero_rhoMode`, `erratum3_evenModalRHSPaper_ne_evenModalRHS`, `erratum3_printed_constants_lt_exact`, `erratum3_printed_even_norm_bound_false`, `erratum4_printed_coeffRecovery_counterexample`, `erratum5_small_radius_no_solution` |

## Shared Prerequisites Used

- [`PaperLib/Analysis/Fourier/SamarskiiIonkinSystem/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/SamarskiiIonkinSystem/Basic.lean): Samarskii–Ionkin primal basis `{X_n}` and biorthogonal dual basis `{Y_n}`, eigenfrequencies $\lambda_k = 2k\pi$, biorthogonality (`Fourier.integral_samarskiiIonkin_biorthogonal`), completeness (`Fourier.eq_zero_on_Icc_of_forall_samarskiiIonkinCoeff_eq_zero`), midpoint evaluations, and integrals.
- [`PaperLib/Analysis/Fourier/SamarskiiIonkinSystem/BesselDecay.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/SamarskiiIonkinSystem/BesselDecay.lean): Bessel/Sobolev $\ell^2$ weighted coefficient bounds (`Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_le_of_ac_Icc`, `Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_le_of_ac_Icc`, etc.) and $\sum_{k=1}^\infty \lambda_k^{-2} = 1/24$ (`Fourier.tsum_one_div_samarskiiIonkinFreq_succ_sq`).
- [`PaperLib/MeasureTheory/Integral/MovingBoundaryLeibniz.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Integral/MovingBoundaryLeibniz.lean): Leibniz differentiation rule for parameter-dependent moving-boundary integrals.
- `TauCeti.Analysis.Fourier.SineSeries` and `TauCeti.MeasureTheory.Function.{LocallyIntegrable,Lp.Norm}` alongside Mathlib `ContinuousMap`, `lp`, `WithLp`, `intervalIntegral`, `iteratedDerivWithin`, `AbsolutelyContinuousOnInterval`, `MemLp`, and `ContractingWith`.

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2110_15578'
lake exe axioms --module 'Papers.arxiv_2110_15578'
```
