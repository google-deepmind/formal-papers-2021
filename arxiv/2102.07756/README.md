# Timely Transmissions Using Optimized Variable Length Coding

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two mathematical statement discrepancies identified in Section III of
Ahmed Arafa and Richard D. Wesel, *"Timely Transmissions Using Optimized Variable Length Coding"*
(`arXiv:2102.07756v1`, file `AoI_harq_sdo_arXiv.tex`), together with their Lean 4 counterexamples,
discrepancy proofs, and amended statements in `Papers/arxiv-2102.07756/SDO.lean` and
`Papers/arxiv-2102.07756/SDOCounterexamples.lean`.

---

### 1. Section III, Lemma 1 (`AoI_harq_sdo_arXiv.tex:193-217`)

#### Compiled Source Statement

For the zero-wait long-term average Age of Information objective (eq. (12))
$$\rho_0 \triangleq \mathbb{E}[\tau] + \frac{\mathbb{E}[\tau^2]}{2\mathbb{E}[\tau]},$$
Section III introduces the auxiliary optimization problem (eq. (13)) for fixed
$\lambda \ge 0$:
$$p(\lambda) \triangleq \min_{\{N_f\}} \quad (1 - \lambda)\mathbb{E}[\tau] + \frac{1}{2}\mathbb{E}[\tau^2]
  \quad \text{s.t.} \quad N_f > N_{f-1},~N_f \in \mathbb{Z}_{++},~\forall f,$$
with $N_0 \triangleq k$ and fixed terminal cumulative blocklength $N_m$. Lemma 1 (Section III,
`AoI_harq_sdo_arXiv.tex:193-217`) states that if $\{N_f^\lambda\}$ denotes the solution of problem
(13) and $\tau_\lambda$ the corresponding service time, then
$$\rho_0^* = p(\lambda^*) + \lambda^* \quad \text{(eq. (14))}, \quad \text{where} \quad
  \lambda^* \triangleq \arg\min\{p(\lambda) + \lambda : p(\lambda) = \mathbb{E}[\tau_\lambda]\},$$
and the accompanying proof (lines 204–217) asserts that the set
$\{\lambda : p(\lambda) = \mathbb{E}[\tau_\lambda]\}$ is non-empty. The concluding algorithmic summary
at `AoI_harq_sdo_arXiv.tex:312` repeats the claim that solving eq. (13) via Lemma 1 yields
$\rho_0^* = p(\lambda^*) + \lambda^*$.

#### Discrepancy Analysis

For any schedule $N$ with moments $m_1 = \mathbb{E}[\tau] > 0$ and $m_2 = \mathbb{E}[\tau^2]$, the
fixed-point condition $(1 - \lambda) m_1 + \frac{1}{2} m_2 = m_1$ holds if and only if
$\lambda = \frac{m_2}{2 m_1}$, at which value $(1 - \lambda) m_1 + \frac{1}{2} m_2 + \lambda = m_1 + \frac{m_2}{2 m_1} = \rho_0(N)$.
However, because problem (13) weights the first moment by $(1 - \lambda)$ rather than multiplying the
entire fractional equation $\rho_0(N) = \eta$ by $m_1 = \mathbb{E}[\tau]$ (which yields the standard
Dinkelbach objective $m_1^2 + \frac{1}{2} m_2 - \eta m_1$), a schedule $N^{(1)}$ that globally
minimizes $\rho_0(N) = m_1 + \frac{m_2}{2 m_1}$ need not minimize the affine auxiliary objective
$(1 - \lambda) m_1 + \frac{1}{2} m_2$ at its own fixed-point parameter
$\lambda_1 = \frac{m_2(N^{(1)})}{2 m_1(N^{(1)})}$:

- Comparing two schedules with moment pairs $(m_1, v_1)$ and $(m_2, v_2)$ ($m_2 > m_1$) and
  fixed-point parameters $\lambda_i = \frac{v_i}{2 m_i}$, one has $\rho_0(N^{(1)}) < \rho_0(N^{(2)})$
  if and only if $\lambda_1 - \lambda_2 < m_2 - m_1$, whereas $N^{(1)}$ minimizes the auxiliary
  objective (13) at $\lambda_1$ if and only if $\lambda_1 - \lambda_2 \le \frac{m_2 - m_1}{m_2}$,
  and $N^{(2)}$ minimizes the auxiliary objective (13) at $\lambda_2$ if and only if
  $\lambda_1 - \lambda_2 \ge \frac{m_2 - m_1}{m_1}$.
- Since $m_1 = \mathbb{E}[\tau] \ge N_1 + \beta > 1$ for every feasible integer schedule ($k \ge 1$,
  $N_1 \ge k + 1 \ge 2$, $\beta \ge 0$), the interval $(0, m_2 - m_1)$ splits into regimes where:
  1. if $\frac{m_2 - m_1}{m_2} < \lambda_1 - \lambda_2 < \frac{m_2 - m_1}{m_1}$, neither schedule is
     optimal at its own fixed-point parameter, so $\{\lambda : p(\lambda) = \mathbb{E}[\tau_\lambda]\} = \emptyset$; and
  2. if $\frac{m_2 - m_1}{m_1} < \lambda_1 - \lambda_2 < m_2 - m_1$, the unique fixed point of
     problem (13) is $\lambda^* = \lambda_2$ (selecting $N^{(2)}$), which yields
     $p(\lambda^*) + \lambda^* = \rho_0(N^{(2)}) > \rho_0(N^{(1)}) = \rho_0^*$.

#### Lean 4 Counterexamples and Amended Statements

- **Concrete HARQ counterexamples satisfying all standing assumptions
  (`Papers/arxiv-2102.07756/SDOCounterexamples.lean`)**:
  Both conclusions of Lemma 1 (non-emptiness of $\{\lambda : p(\lambda) = \mathbb{E}[\tau_\lambda]\}$
  and $\rho_0^* = p(\lambda^*) + \lambda^*$) are negated under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) on strictly increasing HARQ schedules satisfying all standing
  hypotheses. For $k = 1$, $N_{\max} = 4$, and $\beta = 1$, the fixed-$m = 2$ integer-feasible schedules
  (`isIntFeasibleSchedule_one_four_iff`, `sdoCounterexampleSchedules`) are $N^{(1)} = (2, 4)$ and
  $N^{(2)} = (3, 4)$, and the complete variable-$m$ catalog `allIntSchedules 1 4`
  (`isIntFeasibleSchedule_one_four_varM_iff`) adds $N^{(0)} = (4)$ and $N^{(3)} = (2, 3, 4)$.
  Using the clamped piecewise-linear ACK probability `sdoCounterexampleAckProb p₃` ($P(x) \in [0, 1]$,
  monotone on all $\mathbb{R}$, strictly increasing on $[0, 4]$):
  - **Suboptimal unique fixed point ($p_3 = 13/20$)**: Here $\rho_0(N^{(1)}) = 7$ and
    $\rho_0(N^{(2)}) = \frac{3359}{470}$, so $\rho_0^* = 7$ both for fixed $m = 2$
    (`harqOptZeroWaitAoIOn_sdoCounterexample_eq_seven`) and over all variable-$m$ integer schedules
    (`harqOptZeroWaitAoIOn_varM_sdoCounterexample_eq_seven`). However, the unique
    $\lambda \in \mathbb{R}$ admitting a fixed-point minimizer of problem (13) is
    $\lambda^* = \frac{115}{47}$ (selecting $N^{(2)}$), at which
    $p(\lambda^*) + \lambda^* = \frac{3359}{470} > 7 = \rho_0^*$
    (`Papers.arxiv_2102_07756.harqAuxValueOn_sdoCounterexample_unique_fixed_point_suboptimal`,
    `Papers.arxiv_2102_07756.harqAuxValueOn_varM_sdoCounterexample_unique_fixed_point_suboptimal`).
  - **Empty fixed-point set ($p_3 = 38/59 \in (1/2, 1)$)**: Here $\frac{m_2 - m_1}{m_2} = \frac{25}{556} <
    \lambda_1 - \lambda_2 = \frac{13}{278} < \frac{25}{531} = \frac{m_2 - m_1}{m_1}$, so no
    $\lambda \in \mathbb{R}$ admits a fixed-point minimizer of problem (13) either for fixed
    $m = 2$ (`Papers.arxiv_2102_07756.harqAuxValueOn_sdoCounterexample_no_fixed_point`) or across all
    variable-$m$ schedules in `allIntSchedules 1 4`
    (`Papers.arxiv_2102_07756.harqAuxValueOn_varM_sdoCounterexample_no_fixed_point`).
  - **Standing-hypothesis non-vacuity**: `Papers.arxiv_2102_07756.sdoCounterexample_standing_hypotheses_nonvacuous`
    proves jointly that $0 < k$, $k < N_{\max}$, $\beta \ge 0$, $P(x) \in [0, 1]$ everywhere, $P$ is
    monotone on $\mathbb{R}$ and strictly increasing on $[0, 4]$, `allRealIntSchedules 1 4` is
    non-empty, and every schedule has positive mean service time for both $p_3 = 13/20$ and
    $p_3 = 38/59$.
- **Amended statements (`Papers/arxiv-2102.07756/SDO.lean`)**:
  - `Papers.arxiv_2102_07756.optZeroWaitAoIOn_le_auxValueOn_add`: Every fixed point $p(\lambda) = m_1(s)$
    of problem (13) yields an upper bound $\rho_0^* \le p(\lambda) + \lambda$.
  - `Papers.arxiv_2102_07756.optZeroWaitAoIOn_eq_auxValueOn_add_of_common_minimizer`: When a
    $\rho_0$-minimizer $s^*$ also minimizes the auxiliary objective (13) at
    $\lambda^* = \frac{m_2(s^*)}{2 m_1(s^*)}$, $p(\lambda^*) = m_1(s^*)$ and
    $\rho_0^* = p(\lambda^*) + \lambda^*$.
  - `Papers.arxiv_2102_07756.dinkelbachZeroWaitValueOn_eq_zero_iff`: Under the exact Dinkelbach
    auxiliary value function $\min_{s \in S} ((m_1(s))^2 + \frac{1}{2}m_2(s) - \eta\,m_1(s))$ (bridged
    to `Optimization.dinkelbachVal` via `dinkelbachZeroWaitValueOn_eq_dinkelbachVal`), the root
    condition $p_{\mathrm{Dink}}(\eta) = 0$ holds if and only if $\eta = \rho_0^*$ unconditionally
    for every non-empty finite schedule set with positive mean service times.
- **Downstream results not formalized (depend on Section III, Lemma 1)**: the unamended global
  optimality equality $\rho_0^* = p(\lambda^*) + \lambda^*$ via eq. (13)
  (`AoI_harq_sdo_arXiv.tex:193-217`, eq. (14)) and the concluding algorithmic summary in Section III
  (`AoI_harq_sdo_arXiv.tex:312`) asserting that solving eq. (13) via Lemma 1 unconditionally
  recovers $\rho_0^* = p(\lambda^*) + \lambda^*$.

---

### 2. Section III, Equation (26) (`AoI_harq_sdo_arXiv.tex:273-284`)

#### Compiled Source Statement

Equating the partial derivative of the auxiliary objective $(1 - \lambda)\mathbb{E}[\tau] + \frac{1}{2}\mathbb{E}[\tau^2]$
with respect to $N_f$ ($2 \le f \le m - 1$) to $0$ yields the quadratic root formula (eq. (25))
$$N_{f+1} = -(1 - \lambda) \pm \sqrt{(1 - \lambda)^2 + c(N_f, N_{f-1}, \lambda)} - (f + 1)\beta,$$
where eq. (26) (`AoI_harq_sdo_arXiv.tex:279`) prints
$$c(N_f, N_{f-1}, \lambda) \triangleq
  2(1 - \lambda)\!\left(\frac{P_{\mathrm{ACK}}^{(N_f)} - P_{\mathrm{ACK}}^{(N_{f-1})}}{P_{\mathrm{ACK}}^{\prime(N_f)}}
    + (N_f + f\beta)\right)
  + 2(N_f + f\beta)\!\left(\frac{P_{\mathrm{ACK}}^{(N_f)} - P_{\mathrm{ACK}}^{(N_{f-1})}}{P_{\mathrm{ACK}}^{\prime(N_f)}}
    + \frac{(N_f + f\beta)^2}{2}\right).$$

#### Discrepancy Analysis

From eqs. (17) and (20), with $t_f = N_f + f\beta$ and $t_{f+1} = N_{f+1} + (f + 1)\beta$, the
partial derivative of $(1 - \lambda)\mathbb{E}[\tau] + \frac{1}{2}\mathbb{E}[\tau^2]$ with respect
to $N_f$ ($2 \le f \le m - 1$) is
$$(1 - \lambda)\!\left(P_{\mathrm{ACK}}^{(N_f)} - P_{\mathrm{ACK}}^{(N_{f-1})} + (t_f - t_{f+1}) P_{\mathrm{ACK}}^{\prime(N_f)}\right)
  + t_f\!\left(P_{\mathrm{ACK}}^{(N_f)} - P_{\mathrm{ACK}}^{(N_{f-1})}\right)
  + \frac{1}{2}(t_f^2 - t_{f+1}^2) P_{\mathrm{ACK}}^{\prime(N_f)}.$$
Dividing by $-\frac{1}{2} P_{\mathrm{ACK}}^{\prime(N_f)} \ne 0$ gives the quadratic equation
$t_{f+1}^2 + 2(1 - \lambda) t_{f+1} - c(N_f, N_{f-1}, \lambda) = 0$ whose constant term has
$\frac{N_f + f\beta}{2}$ (matching the initial-stage formula in eq. (22)) rather than
$\frac{(N_f + f\beta)^2}{2}$ inside the second parenthesized factor. Because that factor is already
multiplied on the outside by $2(N_f + f\beta)$, the printed exponent in eq. (26) produces
$(N_f + f\beta)^3$ instead of $(N_f + f\beta)^2$, shifting $c(N_f, N_{f-1}, \lambda)$ by
$(N_f + f\beta)^2(N_f + f\beta - 1) > 0$ for every feasible schedule ($N_f + f\beta > 1$).

#### Lean 4 Discrepancy Proof and Amended Statement (`Papers/arxiv-2102.07756/SDO.lean`)

- **Amended coefficient and stationarity equivalence**:
  `sdoCoeffStep` defines $c(N_f, N_{f-1}, \lambda)$ with $\frac{N_f + f\beta}{2}$ in the second
  term; `harqAuxObjective_deriv_succ_castSucc_eq_zero_iff_quad` and `sdoStepQuad_eq_zero_iff` prove
  that $\frac{\partial}{\partial N_f}((1 - \lambda)\mathbb{E}[\tau] + \frac{1}{2}\mathbb{E}[\tau^2]) = 0$
  holds if and only if $N_{f+1}$ is given by `sdoNextBlocklengthStepPlus` or
  `sdoNextBlocklengthStepMinus`; and `Papers.arxiv_2102_07756.sdoNextBlocklengthStep_eq_of_isMinOn`
  proves this necessary condition for interior `IsMinOn` minimizers.
- **Discrepancy of the printed eq. (26) expression**:
  `Papers.arxiv_2102_07756.sdoCoeffStepPrinted` formalizes the printed formula with
  $\frac{(N_f + f\beta)^2}{2}$, `Papers.arxiv_2102_07756.sdoCoeffStepPrinted_sub_sdoCoeffStep` proves
  that the difference equals $(N_f + f\beta)^2(N_f + f\beta - 1)$, and
  `Papers.arxiv_2102_07756.harqAuxObjective_deriv_succ_castSucc_ne_zero_of_printed_quad` (with
  `not_isMinOn_of_printed_step_quad`) proves that for every stage with $N_f + f\beta > 1$ and
  $P_{\mathrm{ACK}}^{\prime(N_f)} \ne 0$, any $N_{f+1}$ satisfying the quadratic equation with
  `sdoCoeffStepPrinted` yields a strictly non-zero partial derivative and cannot be a local minimizer.

## Source & Attribution

- **Title**: Timely Transmissions Using Optimized Variable Length Coding
- **Authors**: Ahmed Arafa, Richard D. Wesel
- **Copyright**: Copyright © 2021 Ahmed Arafa, Richard D. Wesel (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2102.07756 (`arXiv:2102.07756v1`, submitted 2021-02-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed under `CC BY 4.0` without warranties of any kind, as described in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2102.07756.lean` and `Papers/arxiv-2102.07756/*.lean`) and companion documentation (`Papers/arxiv-2102.07756/README.md`) constitute an AI-generated formalization adapted from `arXiv:2102.07756v1` by translating and formalizing its mathematical definitions, analytical derivations, and theorem statements in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2102.07756v1` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper analyzes a status-updating communication system over a memoryless noisy channel employing variable-length hybrid automatic repeat request (HARQ) with incremental redundancy (IR) and per-attempt decoding/feedback processing delay $\beta \ge 0$, deriving sequential differential optimization (SDO) stationarity equations for the cumulative blocklengths $\{N_f\}_{f=1}^m$ together with Dinkelbach threshold waiting-policy optimization and baseline comparisons against infinite incremental redundancy (IIR) and fixed redundancy (FR) schemes.

**Important scope note on Section III**: Two discrepancies were found in Section III of `arXiv:2102.07756v1`: (1) Section III, Lemma 1 (`AoI_harq_sdo_arXiv.tex:193-217`) does not hold as stated even under all standing assumptions (refuted in Lean 4 for both fixed $m = 2$ and variable $m$, with sharp upper bounds, common-minimizer sufficiency, and exact Dinkelbach equivalence proved instead; see [`## Formalization Notes`](#formalization-notes)); and (2) Section III, Eq. (26) (`AoI_harq_sdo_arXiv.tex:279`) contains a factor-exponent typo $(N_f + f\beta)^2 / 2$ in place of $(N_f + f\beta) / 2$ (both proved discrepant and repaired in `Papers.arxiv_2102_07756.SDO`). All sound analytical definitions, probability decompositions, sawtooth/stationary epoch formulas, derivative and root characterizations, unconditional Dinkelbach waiting-policy existence/uniqueness/positivity/optimality, and baseline dominance results across Sections II–V are proved in Lean 4. Numerical curves and visually inspected parameter behaviors in Section V (Figures 3–6: `p_lmda_tau_lmda_beta10.eps`, `rho_N1_beta_10-15-20.eps`, `IR_N1_beta10.eps`, `aoi_IIR_FR_HARQ_beta.eps`) are empirical numerical plots rather than formal theorems, while all underlying analytical models (eq. (32), fixed-$N_1$/fixed-$m$ partition minimization, IIR, FR without/with replacement, zero-wait optimality, and strict dominance) are formalized.

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Section II (System Model & Service Moments) | `Papers/arxiv-2102.07756/SystemModel.lean` | Cumulative blocklengths $N_f = \sum_{i=1}^f \ell_i$ and IR lengths $\ell_f$ (eq. (1)); real/integer feasibility (`IsFeasibleSchedule`, `IsIntFeasibleSchedule`), finite variable-$m$ catalog `allIntSchedules`, and simultaneous rounding `roundSchedule`; measure-theoretic ACK/NACK event probability decompositions (eq. (3)); stage service times $N_f + (f + 1)\beta$, discrete `PMF` `harqStagePMF`, and moments $\mathbb{E}[\tau]$, $\mathbb{E}[\tau^2]$ with three-part decompositions (eqs. (2), (15), (18)). |
| Section II (AoI Trajectory & Stationary Epochs) | `Papers/arxiv-2102.07756/EpochAoI.lean` | Pushforward law `harqServiceMeasure` on $\mathbb{R}$, Bochner moments, and `ProbabilityTheory.cdf` identity with `harqServiceCDF`; instantaneous AoI $a(t) = t - u(t)$ (eq. (4)), epoch length $L_i = W_i + \tau_i$ (eq. (5)), trapezoid area $Q_i = \tau_{i-1} L_i + \frac{1}{2} L_i^2$ (eq. (6)), sawtooth trajectory integral, and stationary `limsup` ratio (eq. (7), Fig. 2); threshold waiting $W_i = (\gamma - \tau_{i-1})^+$ via `PosPart.posPart` (eq. (8)), stationary i.i.d. $L^2$ and `harqProdMeasure` expectations $\mathbb{E}[L]$ and $\mathbb{E}[Q]$ (eqs. (9)–(10)), and zero-wait objective $\rho_0$ (eq. (12)). |
| Section III (The SDO Approach) | `Papers/arxiv-2102.07756/SDO.lean` | Auxiliary problem $p(\lambda) = \min ((1 - \lambda)\mathbb{E}[\tau] + \frac{1}{2}\mathbb{E}[\tau^2])$ (eq. (13)), fixed-point characterizations, strict antitonicity, amended Lemma 1, and exact bridge to `Optimization.dinkelbachObj` / `Optimization.dinkelbachVal`; `HasDerivAt`/`deriv` partial derivatives of $\mathbb{E}[\tau]$ and $\mathbb{E}[\tau^2]$ (eqs. (16)–(17), (19)–(20)); SDO stationarity quadratics, `IsMinOn` necessary root theorems, sequence-rejection criteria, and Note 2 on eq. (26) (eqs. (21)–(27)). |
| Section III, Lemma 1 (Counterexamples to Lemma 1) | `Papers/arxiv-2102.07756/SDOCounterexamples.lean` | Clamped monotone ACK probability counterexamples ($k = 1$, $N_{\max} = 4$, $\beta = 1$) refuting unamended Lemma 1 for both fixed $m = 2$ and variable-$m$ integer-feasible schedules (`allIntSchedules 1 4`), together with a standing-hypothesis non-vacuity witness. |
| Section IV (Waiting Policy) | `Papers/arxiv-2102.07756/WaitingPolicy.lean` | Right-hand and classical two-sided derivatives of $\mathbb{E}[L](\gamma)$ and $\mathbb{E}[Q](\gamma)$ via `harqServiceCDF` (eq. (29)); Dinkelbach waiting objective and value function $q(\eta) = \min_{\gamma \ge 0} (\mathbb{E}[Q](\gamma) - \eta\,\mathbb{E}[L](\gamma))$ via `Optimization.dinkelbachVal` (eq. (28)) and global attainment at $\gamma = (\eta - \mathbb{E}[\tau])^+$ (eq. (30)); strict antitonicity and continuity of $q$, unconditional existence and uniqueness of `harqOptimalWaitAoI` solving $q(\eta^*) = 0$, strict positivity $\gamma^* > 0$ (eq. (31)), and global `IsMinOn` AoI optimality over $[0, \infty)$. |
| Section V (Case Study & Baselines) | `Papers/arxiv-2102.07756/CaseStudyAndBaselines.lean` | Gaussian tail `ProbabilityTheory.gaussianQ` convolutional-code ACK model (eq. (32)) with `HasDerivAt` and strict monotonicity; fixed-$N_1$ and fixed-$m$ partition optimization and concrete joint witness at $k = 64, N_m = 192, \beta = 10$; IIR baseline dominance (`harqVarMOptZeroWaitAoI_le_iirIntSchedule`); FR without/with replacement bridged to `ProbabilityTheory.geometricMeasure` and `TauCeti.Probability` negative-binomial moments; zero-wait optimality for FR with replacement over arbitrary causal independent $L^2$ and threshold waits; strict AoI dominance of FR with replacement over FR without replacement under zero wait and every nonnegative $L^2$ waiting policy. |

## Verification

To build and verify the formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2102_07756'
lake exe axioms --module 'Papers.arxiv_2102_07756'
```
