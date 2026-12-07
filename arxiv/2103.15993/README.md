# Formalization of `arXiv:2103.15993v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aleksandr Y. Aravkin, Robert Baraldi, and Dominique Orban,
*A Proximal Quasi-Newton Trust-Region Method for Nonsmooth Regularized Optimization*
(`arXiv:2103.15993v3`, DOI `10.1137/21m1409536`).

All definitions, lemmas, propositions, theorems, corollaries, counterexamples, and adjusted formulations
from the compiled mathematical sections (Sections 2–6) are formalized inside
`namespace Papers.arxiv_2103_15993` and proved under standard Lean axioms only (`propext`,
`Classical.choice`, `Quot.sound`). Section 7 (Julia numerical experiments on BPDN and
FitzHugh–Nagumo ODE inverse problems) and Section 8 (discussion) contain no mathematical theorems.

Five discrepancies with formalized counterexamples and adjusted formulations (Theorem 3.4,
Proposition 3.10, Theorem 3.11, eqs. (6.6)–(6.7)/Theorem 6.2, and eq. (6.10)), together with one
minor inequality adjustment in eq. (4.6) and explicit domain/non-stationarity guards, are documented
in [Formalization Notes](#formalization-notes).

## Formalization Notes

The notes below record mathematical discrepancies and minor adjustments relative to the compiled
LaTeX source of Aleksandr Y. Aravkin, Robert Baraldi, and Dominique Orban, *A Proximal Quasi-Newton
Trust-Region Method for Nonsmooth Regularized Optimization* (`arXiv:2103.15993v3`, `tr-nonsmooth.tex`).
All counterexamples and adjusted formulations below are formalized under standard Lean axioms only.

---

### 1. Theorem 3.4 (`thm:deltasucc`, `trustregion.tex:319-339`) under literal Step Assumption 3.1 (`asm:step_nonlip_xi`, `trustregion.tex:203-216`)

- **Compiled statement**: Step Assumption 3.1 (`eq:decrease_nonlipschitz_xi`) requires
  $m_k(0; x_k) - m_k(s_k; x_k) \ge \kappa_{\mathrm{mdc}} \xi(\Delta_k; x_k, \nu_k)$, and
  Theorem 3.4 claims that if $x_k$ is not first-order stationary and
  $\Delta_k \le \Delta_{\mathrm{succ}} = \frac{\kappa_{\mathrm{mdc}}(1 - \eta_2)}{2\kappa_{\mathrm{m}} \alpha \beta^2}$,
  then iteration $k$ is very successful ($\rho_k \ge \eta_2$) and $\Delta_{k+1} \ge \Delta_k$.
- **Note**: In the proof (`trustregion.tex:345-348`), the inequality
  $\xi(\Delta_k; x_k, \nu_k) \ge (f + h)(x_k) - (\varphi + \psi)(s_{k,1}; x_k)$ is reversed: by
  definition $\varphi^{\nu_k}(s; x_k) = f(x_k) + \langle \nabla f(x_k), s \rangle + \frac{1}{2\nu_k}\|s\|^2$
  lies above $\varphi(s; x_k)$ whenever $\nu_k^{-1} \ge L(x_k)$, so the exact first-step identity is
  $m_k(0; x_k) - m_k(s_{k,1}; x_k) \ge \xi(\Delta_k; x_k, \nu_k) + \frac{1}{2}(\nu_k^{-1} - L(x_k))\|s_{k,1}\|^2$.
  For nonconvex $h$, $\xi(\Delta_k; x_k, \nu_k)$ can be arbitrarily smaller than
  $\frac{1}{2}\alpha^{-1}\Delta_k^{-1}\|s_{k,1}\|^2$.
- **Formalized counterexample**: `Papers.arxiv_2103_15993.thm_deltasucc_literal_counterexample`
  (`Papers/arxiv_2103_15993/TrustRegionConv.lean`) constructs a valid infinite execution trace of
  Algorithm 3.1 on $E = \mathbb{R}$ with $f(x) = x^2$, $\varphi(s; x) = x^2 + 2xs$, $L \equiv 1$,
  a $C^1$ piecewise-quadratic regularizer $h$, $\psi(s; x) = h(x + s)$, and
  $\Delta_0 = \Delta_{\mathrm{succ}} = 1/8$ at the non-stationary point $x_0 = 0$, where
  `HasLiteralDecrease` holds yet $\rho_0 < \eta_2$ and $\Delta_1 < \Delta_0$.
- **Formalization**: Replace `eq:decrease_nonlipschitz_xi` by the stronger first-step decrease
  condition $m_k(0; x_k) - m_k(s_k; x_k) \ge \kappa_{\mathrm{mdc}}(m_k(0; x_k) - m_k(s_{k,1}; x_k))$
  (`TRRun.HasRepairedDecrease`), which implies the literal condition (`TRRun.hasLiteralDecrease_of_hasRepairedDecrease`)
  and yields the full proof of Theorem 3.4 (`thm_deltasucc_of_s1_ne_zero`, `thm_deltasucc_repaired`)
  and all downstream trust-region convergence and complexity results.

---

### 2. Proposition 3.10 (`prop:p1`, `trustregion.tex:596-618`)

- **Compiled statement**: Under Problem Assumption 3.1, joint properness and lower semicontinuity
  of $\psi(s; x)$ in $(s, x)$, and locally uniform level-boundedness of
  $\psi(s; x) + \chi(s; \Delta_{\min})$, Proposition 3.10 asserts that:
  (1) $p(\Delta_{\min}; \cdot, \cdot)$ is continuous on $\mathbb{R}^n \times (0, \infty)$,
  $P(\Delta_{\min}; x, \nu)$ is nonempty and compact, and $\xi(\Delta_{\min}; \cdot, \cdot)$ is
  proper and lsc; and
  (2) if $x_k \to \bar{x}$, $\nu_k \to \bar{\nu} > 0$, and $s_k \in P(\Delta_{\min}; x_k, \nu_k)$,
  then $\{s_k\}$ is bounded and every cluster point lies in $P(\Delta_{\min}; \bar{x}, \bar{\nu})$.
- **Note**: In the proof (`trustregion.tex:616-617`), Theorem 1.25 of Rockafellar–Wets
  gives continuity of a Moreau envelope only for a *fixed* function, whereas here the nonsmooth
  function $\psi(\cdot; x) + \chi(\cdot; \Delta_{\min})$ varies with $x$. Without upper
  semicontinuity of $\psi(\bar{s}; \cdot)$ at $\bar{x}$ (or attentive convergence
  $p(\Delta_{\min}; x_k, \nu_k) \to p(\Delta_{\min}; \bar{x}, \bar{\nu})$), $p$ is only lsc in
  $(x, \nu)$, $\xi$ need not be lsc, and unconditioned outer semicontinuity of $P$ fails.
- **Formalized counterexample**: `Papers.arxiv_2103_15993.prop_p1_literal_counterexample`
  (`Papers/arxiv_2103_15993/TrustRegionProps.lean`) takes $E = \mathbb{R}$, $f \equiv 0$,
  $h(y) = \|y\|_0 = \mathbf{1}_{y \neq 0}$, $\psi(s; x) = h(x + s)$, and $\Delta_{\min} = 1$:
  at $(\bar{x}, \bar{\nu}) = (1, 1)$, $p(1; 1, 1) = 1/2$ whereas $p(1; 1 + \delta, 1) = 1$ for
  all $\delta > 0$, so $p$ is discontinuous, $\xi(1; 1, 1) = 1/2 > 0 = \xi(1; 1 + \delta, 1)$ is
  not lsc, and $0 \in P(1; 1 + (k + 1)^{-1}, 1)$ for every $k$ while $0 \notin P(1; 1, 1)$.
- **Formalization**: `Papers.arxiv_2103_15993.prop_p1_repaired` (and its parts
  `prop_p1_repaired_nonempty_compact`, `prop_p1_repaired_lsc`, `prop_p1_repaired_attentive_osc`,
  `prop_p1_repaired_continuous_of_usc`) proves that under the stated hypotheses:
  $P(\Delta_{\min}; x, \nu)$ is nonempty and compact, $p(\Delta_{\min}; \cdot, \cdot)$ is proper
  and lsc on $\mathbb{R}^n \times (0, \infty)$, outer semicontinuity of $P$ holds under the
  attentive condition $p(\Delta_{\min}; x_k, \nu_k) \to p(\Delta_{\min}; \bar{x}, \bar{\nu})$,
  and if there exists $\bar{s} \in P(\Delta_{\min}; \bar{x}, \bar{\nu})$ such that
  $\psi(\bar{s}; \cdot)$ is upper semicontinuous at $\bar{x}$, then $p$ is continuous, $\xi$ is
  lsc, and unconditioned outer semicontinuity of $P$ holds at $(\bar{x}, \bar{\nu})$.

---

### 3. Theorem 3.11 (`thm:conv-lim`, `trustregion.tex:650-671`)

- **Compiled statement**: Under Model Assumptions 3.2 and 3.3 and Step Assumption 3.1, if there are
  infinitely many successful iterations, Theorem 3.11 asserts that either
  $\lim_{k \to \infty} (f(x_k) + h(x_k)) = -\infty$ or
  $\lim_{k \to \infty} \nu_k^{-1} \xi(\Delta_{\min}; x_k, \nu_k)^{1/2} = 0$ along the entire
  sequence $k \in \mathbb{N}$.
- **Note**: The proof (`trustregion.tex:662-670`) assumes that failure of full-sequence
  convergence yields an infinite subset $\mathcal{K} \subset \mathcal{S}$ of *successful*
  iterations with $\nu_k^{-1} \xi(\Delta_{\min}; x_k, \nu_k)^{1/2} \ge \epsilon$. However, when
  $k$ is unsuccessful, $x_{k+1} = x_k$ while $\Delta_k$ shrinks and $\nu_k$ is allowed to vary
  (e.g., $\nu_k = 1/(L(x_k) + \alpha^{-1}\Delta_k^{-1})$ shrinks on unsuccessful steps and grows
  again after successful steps). For nonconvex $h$, $\nu_k^{-1}\xi(\Delta_{\min}; x_k, \nu_k)^{1/2}$
  can therefore stay bounded away from $0$ along unsuccessful iterations while tending to $0$ along
  all successful iterations.
- **Formalized counterexample**: `Papers.arxiv_2103_15993.thm_conv_lim_literal_counterexample`
  (`Papers/arxiv_2103_15993/TrustRegionConv.lean`) constructs a valid infinite trace on
  $E = \mathbb{R}$ with $f \equiv 0$, $\varphi(s; x) = -s^2$, $L \equiv 2$, and a proper, lsc,
  bounded-below regularizer $h$ satisfying `HasRepairedDecrease`, `LipschitzBounded`, infinitely
  many successful (odd) iterations, and $f(x_k) + h(x_k) \ge 0$ for all $k$, yet
  $\nu_{2j}^{-1}\xi(\Delta_{\min}; x_{2j}, \nu_{2j})^{1/2} \ge c > 0$ on all even (unsuccessful)
  iterations, so the full sequence does not converge to $0$.
- **Formalization**: `Papers.arxiv_2103_15993.thm_conv_lim_repaired` proves the exact conclusion
  supported by the proof: either $f(x_k) + h(x_k) \to -\infty$ or the criticality measure
  converges to $0$ along the sequence of successful iterations $\mathcal{S}$. In addition,
  `Papers.arxiv_2103_15993.thm_conv_lim_of_nu_const_on_unsucc` proves full-sequence convergence
  when $\nu_{k+1} = \nu_k$ on unsuccessful iterations. Both theorems and `cor_conv_liminf`
  (`Corollary 3.9`, `trustregion.tex:578-587`) also make explicit the standing non-stationarity
  hypothesis $\forall k,\, x_k \text{ is not first-order stationary}$, which `trustregion.tex:406-412`
  (`eq:deltamin`) uses via Theorem 3.4 to guarantee $\Delta_k \ge \Delta_{\min}$.

---

### 4. Model decrease inequality in Section 4.1 (eq. (4.6), `eq:model_decrease`, `prox-qn.tex:149-151`)

- **Compiled statement**: Equation (4.6) writes
  $m_k(s_{j+1}; x_k) \le m_k(s_j; x_k) \le m_k(s_1; x_k) = m_k^\nu(s_1; x_k)$ with
  $m_k^\nu(s_1; x_k) = \frac{1}{2}\nu^{-1}\|s_1 + \nu\nabla f(x_k)\|_2^2 + (\psi + \chi)(s_1)$.
- **Note**: The expression for $m_k^\nu(s_1; x_k)$ omits the constant
  $f(x_k) - \frac{1}{2}\nu\|\nabla f(x_k)\|^2$ appearing in $p(\Delta_k; x_k, \nu_k)$ (Section 3.2),
  and even with that constant restored, the quadratic term $\frac{1}{2}\langle s_1, B s_1 \rangle$
  in $m_k(s_1; x_k)$ satisfies $\frac{1}{2}\langle s_1, B s_1 \rangle \le \frac{1}{2}\nu_k^{-1}\|s_1\|^2$
  rather than equality whenever $\nu_k^{-1} I - B \succeq 0$. Thus the mathematically true relation
  at $s_1$ is the inequality $m_k(s_1; x_k) \le p(\Delta_k; x_k, \nu_k)$, which is what suffices
  for the sufficient-decrease condition.
- **Formalization**: `Papers.arxiv_2103_15993.model_decrease_pg` (`Papers/arxiv_2103_15993/ProxQN.lean`)
  proves monotonic decrease of $m_k(s_j; x_k)$, trust-region feasibility of all iterates, and the
  mathematically true inequality $m_k(s_1; x_k) \le p(\Delta_k; x_k, \nu_k)$.

---

### 5. Quadratic regularization decrease (eqs. (6.6)–(6.7), `eq:qr-pg1-decrease-m`/`eq:qr-pg1-decrease`, `quadratic-reg.tex:48-59`) and Theorem 6.2 (`thm:sigmasucc`, `quadratic-reg.tex:125-142`)

- **Compiled statement**: Equations (6.6)–(6.7) assert
  $\xi(\sigma; x) = f(x) + h(x) - m(s; x, \sigma) \ge \frac{1}{2}\sigma \|s\|^2$ and
  $f(x) + h(x) - (\varphi(s; x) + \psi(s; x)) \ge \sigma \|s\|^2$, and Theorem 6.2 asserts that
  with $\sigma_{\mathrm{succ}} := \kappa_{\mathrm{m}} / (1 - \eta_2)$, any non-stationary
  iterate $x_k$ with $\sigma_k \ge \sigma_{\mathrm{succ}}$ produces a very successful iteration
  ($\rho_k \ge \eta_2$) and $\sigma_{k+1} \le \sigma_k$.
- **Note**: Because $s \in \arg\min_w (\varphi(w; x) + \psi(w; x) + \frac{1}{2}\sigma\|w\|^2)$
  and $m(0; x, \sigma) = f(x) + h(x)$, comparing $w = s$ against $w = 0$ yields only
  $\xi(\sigma; x) \ge 0$ and the exact identity
  $f(x) + h(x) - (\varphi(s; x) + \psi(s; x)) = \xi(\sigma; x) + \frac{1}{2}\sigma \|s\|^2 \ge \frac{1}{2}\sigma \|s\|^2$,
  which is smaller than the claimed $\sigma \|s\|^2$ by a factor of $2$ (`eq:pg1-decrease-palm`
  already applies to $\varphi + \psi$, not to $m = \varphi + \psi + \frac{1}{2}\sigma \|\cdot\|^2$).
  Consequently, the denominator in the proof of Theorem 6.2 (`quadratic-reg.tex:155`) is
  $\frac{1}{2}\sigma_k \|s_k\|^2$ rather than $\sigma_k \|s_k\|^2$, so $\sigma_{\mathrm{succ}}$ is
  off by a factor of $2$.
- **Formalized counterexample**: `Papers.arxiv_2103_15993.thm_sigmasucc_literal_counterexample`
  (`Papers/arxiv_2103_15993/QuadraticReg.lean`) exhibits a valid infinite execution trace of
  Algorithm 6.1 on $E = \mathbb{R}$ with $f(x) = x^2$, $\varphi = \text{linearModel } f$, a smooth
  coercive polynomial $h$, $\psi(s; x) = h(x + s)$, and $\sigma_0 = \kappa_{\mathrm{m}}/(1 - \eta_2) = 2$
  at the non-stationary point $x_0 = 0$ with $s_0 = 1$, where
  $\xi(\sigma_0; x_0) = 1/10 < 1 = \frac{1}{2}\sigma_0\|s_0\|^2$,
  $f(x_0) + h(x_0) - (\varphi(s_0; x_0) + \psi(s_0; x_0)) = 11/10 < 2 = \sigma_0\|s_0\|^2$,
  and $\rho_0 = 1/11 < 1/2 = \eta_2$ with $\sigma_1 \ge 4 > \sigma_0$.
- **Formalization**: `qr_decrease_repaired` proves the exact factor-$1/2$ decrease identity and
  bound, and `thm_sigmasucc_of_s_ne_zero` / `thm_sigmasucc_repaired` prove Theorem 6.2 with the
  amended threshold $\sigma_{\mathrm{succ}} := 2\kappa_{\mathrm{m}}/(1 - \eta_2)$ (`sigmaSucc`).

---

### 6. Uniform upper bound $\sigma_{\max}$ (eq. (6.10), `eq:sigmamax`, `quadratic-reg.tex:160-166`)

- **Compiled statement**: Equation (6.10) defines
  $\sigma_{\max} := \min(\sigma_0, \gamma_2 \sigma_{\mathrm{succ}})$ and claims
  $\sigma_k \le \sigma_{\max}$ for all $k \in \mathbb{N}$.
- **Note**: Typographical $\min$ instead of $\max$: when $\sigma_0 > \gamma_2 \sigma_{\mathrm{succ}}$
  the bound already fails at $k = 0$, and when $\sigma_0 < \gamma_2 \sigma_{\mathrm{succ}}$ an
  unsuccessful first iteration raises $\sigma_1 \ge \gamma_1 \sigma_0 > \sigma_0 = \min(\sigma_0, \gamma_2 \sigma_{\mathrm{succ}})$.
- **Formalized counterexample**: `Papers.arxiv_2103_15993.eq_sigmamax_literal_counterexample`
  (`Papers/arxiv_2103_15993/QuadraticReg.lean`) exhibits valid execution traces violating
  $\sigma_k \le \min(\sigma_0, \gamma_2 \sigma_{\mathrm{succ}})$ both at $k = 0$ and at $k = 1$.
- **Formalization**: `sigmaMax P σ₀ := max σ₀ (P.γ₂ * sigmaSucc P)` and
  `sigma_le_sigmaMax_repaired` / `sigma_le_sigmaMax_of_not_stationary` prove
  $\sigma_k \le \max(\sigma_0, \gamma_2 \sigma_{\mathrm{succ}})$ for all $k$, supporting
  Theorems 6.3 and 6.4 (`thm_qr_finite`, `thm_qr_complexity_bound`).

---

### 7. Explicit domain and regularity guards

- **Implicit domain conditions made explicit**: Where the paper implicitly assumes finiteness at the
  center point or prox-boundedness below the threshold—specifically $\psi(0; x) < \infty$ in
  Proposition 3.1 (`trustregion.tex:44`, `prop_tr_parametric_*`) and Proposition 3.10
  (`trustregion.tex:599-600`, `prop_p1_repaired`), $h(x) < \infty$ for the real-valued optimality
  measure $\xi$ in Proposition 3.3 (`trustregion.tex:156,170-175`, `prop_xi_critical`) and
  Lemma 6.1 (`quadratic-reg.tex:36,68-72`, `lem_qr_stationary`), and
  $\sigma^{-1} < \nu_{\psi(\cdot; x)}$ from Proposition 2.3 (`quadratic-reg.tex:62-63`, `qr_prop_prox`,
  `lem_qr_stationary`)—these domain guards are stated as explicit hypotheses to avoid extended-real
  subtraction artifacts.

## Source & Attribution

- **Title**: *A Proximal Quasi-Newton Trust-Region Method for Nonsmooth Regularized Optimization*
- **Author(s)**: Aleksandr Y. Aravkin, Robert Baraldi, Dominique Orban
- **Copyright**: Copyright © 2022 Aleksandr Y. Aravkin, Robert Baraldi, Dominique Orban (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.15993v3 (`arXiv:2103.15993v3`); DOI: https://doi.org/10.1137/21m1409536; SIAM Journal on Optimization
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) above are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2103_15993/Defs.lean`: shared definitions built on canonical `Mathlib` and
  `PaperLib.Optimization.VariationalAnalysis` carriers (`IsProperPotential`, `charIndicator`,
  `frechetSubdiff`, `limitingSubdiff`, `highOrderMoreauEnv`, `highOrderProxOp`,
  `IsHighOrderProxBounded`, `highOrderProxThreshold`, `Seminorm`, `LowerSemicontinuous`),
  including `moreauEnv`, `proxMap`, `IsProxBounded`, `proxThreshold`, `IsFirstOrderStationary`,
  `trBall`, `trIndicator`, `trVal`, `trArgmin`, `pgQuadModel`, `pgVal`, `pgArgmin`,
  `optimMeasure`, `TRParams`, `TRRun`, `LipschitzBounded`, `QRParams`, and `QRRun`.
- `Papers/arxiv_2103_15993/Preliminaries.lean`: Section 2 (`preliminaries.tex`) and the
  first-step trust-region proximal-gradient decrease inequality (`descent_lemma`, `prop_prox`,
  `prop_rtrw`, `prop_pg_descent`, `prop_pg_descent_proxBounded`, `decrease_smooth_palm`,
  `pg1_decrease_optimMeasure`, `pg1_decrease_palm`).
- `Papers/arxiv_2103_15993/TrustRegionProps.lean`: Sections 3.1–3.2 and Proposition 3.10
  (`trustregion.tex`): `prop_tr_parametric_*`, `prop_g_delta`, `prop_xi_critical`,
  `prop_p1_literal_counterexample`, and `prop_p1_repaired`.
- `Papers/arxiv_2103_15993/TrustRegionConv.lean`: Sections 3.3–3.4 (`trustregion.tex`):
  `TRRun.hasLiteralDecrease_of_hasRepairedDecrease`, `thm_deltasucc_literal_counterexample`,
  `thm_deltasucc_of_s1_ne_zero`, `thm_deltasucc_repaired`, `thm_tr_finite`,
  `delta_ge_deltaMin_of_s1_ne_zero`, `delta_ge_deltaMin`, `xi_ge_xi_deltaMin`,
  `exists_tr_stopping_iter`, `lem_cmplx_successful`, `lem_cmplx_unsuccessful`,
  `thm_complexity_bound`, `cor_conv_liminf`, `thm_conv_lim_literal_counterexample`,
  `thm_conv_lim_repaired`, `thm_conv_lim_of_nu_const_on_unsucc`, and `cor_limit_point_stationary`.
- `Papers/arxiv_2103_15993/ProxQN.lean`: Section 4 (`prox-qn.tex`): symmetric quadratic model
  calculus, `lambdaMin`, `lem_subdiffs`, `lem_step_bound`, `cor_step_bound`, `cor_step_bound_G`,
  `prox_grad_fixed_point_stationary`, `model_decrease_pg`, `thm_prox_grad_unconstrained`, and
  `thm_prox_grad_unconstrained_G`.
- `Papers/arxiv_2103_15993/ProxOps.lean`: Section 5 (`proxops.tex`): closed-form proximal
  operators for $\ell_\infty$-norm trust regions with separable convex, $\ell_1$, and $\ell_0$
  regularizers (`mem_proxMap_separable_linf_iff`, `proxMap_separable_convex_linf_eq`,
  `proxMap_l1_linf_eq`, `proxMap_l0_linf_candidates`) and dual box-constrained / scalar-root
  characterizations for $\ell_2$-norm trust regions with $\lambda\|\cdot\|_1$
  (`proxMap_l1_l2_of_dual_opt`, `proxMap_l1_l2_case_interior`, `proxMap_l1_l2_case_boundary`,
  `proxMap_l1_l2_of_boundary_root`).
- `Papers/arxiv_2103_15993/QuadraticReg.lean`: Section 6 (`quadratic-reg.tex`): proximal
  representation and monotonicity (`qrModel_eq_complete_square`, `qrVal_eq_moreauEnv_add`,
  `qrArgmin_eq_proxMap`, `qr_prop_prox`, `qrOptimMeasure_antitone_sigma`, `qr_decrease_repaired`),
  `lem_qr_stationary`, `thm_sigmasucc_literal_counterexample`, `thm_sigmasucc_of_s_ne_zero`,
  `thm_sigmasucc_repaired`, `eq_sigmamax_literal_counterexample`, `sigma_le_sigmaMax_repaired`,
  `thm_qr_finite`, `exists_qr_stopping_iter`, `qr_succ_card_le`, `qr_unsucc_card_le`, and
  `thm_qr_complexity_bound`.
