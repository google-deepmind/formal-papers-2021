# Damped Inertial Dynamics with Vanishing Tikhonov Regularization (`arXiv:2108.00203v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Hilbert-space optimization dynamics, Lyapunov convergence rate
analysis, polynomial and inverse-square regularization schedules, nonsmooth Moreau–Yosida
extension, and global Cauchy well-posedness theory for `(TRIGS)`.

## Formalization Notes

The notes below record two statement discrepancies identified during the formalization of
Hedy Attouch, Aïcha Balhag, Zaki Chbani, and Hassan Riahi, *Damped inertial dynamics with
vanishing Tikhonov regularization: strong asymptotic convergence towards the minimum norm
solution*, `arXiv:2108.00203v1` (`ABCR_Strong_Tikhonov_July_30_2021-JDE.tex`).
In each case, the Lean formalization provides both a compiling counterexample satisfying all
standing hypotheses of the preprint and the sharp amended statements, while preserving the paper's
main convergence theorems.

---

### 1. Section 2, Lemma 2 (ii) (lines 534–536 and 553–564; also invoked at lines 605 and 681–685)

#### Statement in `arXiv:2108.00203v1`

Under the standing hypotheses $(\mathcal{H}_0)$ — $f : \mathcal{H} \to \mathbb{R}$ convex and $C^1$
with $\nabla f$ Lipschitz continuous on bounded sets, $\mathrm{argmin}\, f \ne \emptyset$, and
$\varepsilon : [t_0, +\infty) \to (0, +\infty)$ of class $C^1$, nonincreasing, with
$\lim_{t \to +\infty} \varepsilon(t) = 0$ — Lemma 2 (ii) writes the pointwise derivative
$\frac{d}{dt}(x_{\varepsilon(t)})$ for every $t \ge t_0$ and passes $h \to 0$ in difference
quotients to assert

$$\left\|\frac{d}{dt}(x_{\varepsilon(t)})\right\|^2 \le -\frac{\dot{\varepsilon}(t)}{\varepsilon(t)} \left\langle \frac{d}{dt}(x_{\varepsilon(t)}), x_{\varepsilon(t)} \right\rangle \quad \text{and} \quad \left\|\frac{d}{dt}(x_{\varepsilon(t)})\right\| \le -\frac{\dot{\varepsilon}(t)}{\varepsilon(t)} \|x_{\varepsilon(t)}\|$$

without assuming $C^2$ regularity of $f$ or differentiability of $t \mapsto x_{\varepsilon(t)}$.
The proof of Theorem 4 similarly writes $\frac{d}{dt}(x_{\varepsilon(t)})$
at lines 605 and 681–685.

#### Counterexample under $(\mathcal{H}_0)$ and $(\mathcal{H}_1)$

Even in dimension $1$ under all hypotheses of $(\mathcal{H}_0)$ and $(\mathcal{H}_1)$, a $C^1$
convex function with globally Lipschitz gradient can have a piecewise-linear derivative with a
corner, causing $x_{\varepsilon(t)} = (f' + \varepsilon(t)\,\mathrm{id})^{-1}(0)$ to fail to
be differentiable at an interior time $t > t_0$.

In `Papers/arxiv_2108_00203/TikhonovTrajectory.lean`, the piecewise quadratic objective
`Papers.arxiv_2108_00203.kinkConvexFun : ℝ → ℝ`,

$$f(x) = \begin{cases} \frac{1}{2}(x - 1)^2, & x \le \frac{1}{2}, \\ (x - \frac{3}{4})^2 + \frac{1}{16}, & \frac{1}{2} < x \le \frac{3}{4}, \\ \frac{1}{2}(x - \frac{3}{4})^2 + \frac{1}{16}, & x > \frac{3}{4}, \end{cases}$$

paired with the schedule $\varepsilon(t) = 2 / t$ on $[1, +\infty)$, satisfies:

- `IsConvexC1Min kinkConvexFun` and `IsLipschitzOnBounded (gradient kinkConvexFun)` (in fact $f'$
  is globally $2$-Lipschitz);
- `IsTikhonovSchedule (fun t ↦ 2 / t) 1` and
  `IsControlledDecayH1 (3 / 2) 1 8 3 (fun t ↦ 2 / t) 1 1`;
- $x_{\varepsilon(t)} = t / (t + 2)$ for $t \in [1, 2]$ and
  $x_{\varepsilon(t)} = 3t / (4(t + 1))$ for $t \ge 2$;
- at $t = 2$, the left derivative is $1 / 8$ while the right derivative is $1 / 12$, so
  `¬ DifferentiableAt ℝ (trigsTikhonovPoint kinkConvexFun (fun s ↦ 2 / s)) 2`.

This is proved in `Papers.arxiv_2108_00203.lem1_ii_counterexample_not_differentiableAt`.

#### Amended statements and impact on Theorem 4

In `Papers/arxiv_2108_00203/TikhonovTrajectory.lean`:

- **Everywhere difference bound** (`Papers.arxiv_2108_00203.norm_trigsTikhonovPoint_sub_le`): without
  any differentiability assumption on $t \mapsto x_{\varepsilon(t)}$, for all $s, t \ge t_0$,
  $$\|x_{\varepsilon(s)} - x_{\varepsilon(t)}\| \le \frac{|\varepsilon(s) - \varepsilon(t)|}{\varepsilon(t)} \|x_{\varepsilon(s)}\| \le \frac{|\varepsilon(s) - \varepsilon(t)|}{\varepsilon(t)} \|x^*\|.$$
- **Conditional derivative bounds** (`Papers.arxiv_2108_00203.norm_derivWithin_trigsTikhonovPoint_sq_le_inner`,
  `Papers.arxiv_2108_00203.norm_derivWithin_trigsTikhonovPoint_le`): at any $t \ge t_0$ where
  $t \mapsto x_{\varepsilon(t)}$ admits a derivative $w$ within $[t_0, +\infty)$, both inequalities
  of Lemma 2 (ii) hold for $w$.
- **Main Lyapunov theorem preserved verbatim** (`Papers.arxiv_2108_00203.trigs_lyapunov_bound`):
  Theorem 4 (eq. (24)) remains true verbatim under the
  paper's stated assumptions without adding any differentiability hypothesis on
  $t \mapsto x_{\varepsilon(t)}$. The Lean proof freezes the basepoint $x_{\varepsilon(t)}$ in
  the forward difference quotient of $\gamma(s) E(s)$ and integrates the resulting upper right
  Dini derivative bound via `Real.sub_le_intervalIntegral_of_upperRightDini_le`.

---

### 2. Section 3, Remark 5 (after Theorem 5, lines 981–986)

#### Statement in `arXiv:2108.00203v1`

For the boundary inverse-square schedule $\varepsilon(t) = c / t^2$ ($p = 2$, $c > 0$), the remark
at lines 981–986 states that $(\mathcal{H}_1)$ is satisfied when "$c$ is sufficiently small",
yielding $f(x(t)) - \min_{\mathcal{H}} f = \mathcal{O}(1 / t^2)$.

#### Disproof for small $c$

For $\varepsilon(t) = c / t^2$ ($c > 0$, $t \ge t_0 > 0$),

$$\frac{d}{dt}\left(\frac{1}{\sqrt{\varepsilon(t)}}\right) = \frac{d}{dt}\left(\frac{t}{\sqrt{c}}\right) = \frac{1}{\sqrt{c}},$$

which grows as $c \to 0^+$ and decreases as $c \to +\infty$. By contrast, $(\mathcal{H}_1)$
requires

$$\frac{d}{dt}\left(\frac{1}{\sqrt{\varepsilon(t)}}\right) \le \min\!\left(2\lambda - \delta,\; \delta - \frac{a + 1}{a}\lambda\right).$$

Since $a > 1$ implies $\frac{a + 1}{a} > 1$, the right-hand side is strictly bounded above by
$\delta / 3$ for every admissible $(a, c_{\mathrm{aux}}, \lambda)$:
$3 \min(2\lambda - \delta, \delta - \frac{a+1}{a}\lambda) \le (2\lambda - \delta) + 2(\delta - \frac{a+1}{a}\lambda) = \delta - \frac{2}{a}\lambda < \delta$.
Consequently, whenever $0 < c \le 9 / \delta^2$, one has $1 / \sqrt{c} \ge \delta / 3$, so
$(\mathcal{H}_1)$ cannot hold for any choice of parameters $(\lambda, a, c_{\mathrm{aux}}, t_1)$.

This is proved in `Papers/arxiv_2108_00203/ParameterAnalysis.lean` as
`Papers.arxiv_2108_00203.not_isControlledDecayH1_div_sq_of_le`.

#### Amended statements for sufficiently large $c$

Reversing the threshold direction from "$c$ sufficiently small" to "$c$ sufficiently large" restores
both $(\mathcal{H}_1)$ and the $\mathcal{O}(1 / t^2)$ objective-value convergence rate:

- `Papers.arxiv_2108_00203.exists_c0_isControlledDecayH1_div_sq` (`ParameterAnalysis.lean`): for every
  $\delta > 0$ and $t_0 > 0$, there exists $C_0 > 0$ such that for all $c_0 \ge C_0$, there exist
  admissible $(\lambda, a, c)$ witnessing `IsControlledDecayH1 δ lam a c (fun t ↦ c₀ / t ^ 2) t₀ t₀`.
- `Papers.arxiv_2108_00203.exists_c0_trigs_div_sq_value_isBigO` (`PolynomialSchedule.lean`): for every
  $\delta > 0$ and $t_0 > 0$, there exists $C_0 > 0$ such that for every $c_0 \ge C_0$ and every
  `(TRIGS)` trajectory $x$ with $\varepsilon(t) = c_0 / t^2$,
  $f(x(t)) - \inf f = \mathcal{O}(1 / t^2)$ as $t \to +\infty$.

## Source & Attribution

- **Title**: *Damped inertial dynamics with vanishing Tikhonov regularization: strong asymptotic
  convergence towards the minimum norm solution*
- **Authors**: Hedy Attouch, Aïcha Balhag, Zaki Chbani, and Hassan Riahi
- **Copyright**: Copyright © 2021 Hedy Attouch, Aïcha Balhag, Zaki Chbani, and Hassan Riahi
  (retained from the original preprint under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2108.00203 (`arXiv:2108.00203v1`, July 30, 2021); published in
  *Journal of Differential Equations* (2022), DOI https://doi.org/10.1016/j.jde.2021.12.005
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5
  of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2108_00203/*.lean`)
  together with `README.md` are an AI-generated formalization adapted from `arXiv:2108.00203v1`
  (Lean 4 formalization licensed under Apache-2.0). No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Overview & Scope

Consider a real Hilbert space $\mathcal{H}$ and a globally convex, continuously differentiable
objective $f : \mathcal{H} \to \mathbb{R}$ attaining its global minimum with locally Lipschitz
gradient on bounded sets. For a damping parameter $\delta > 0$ and a positive, nonincreasing,
$C^1$ Tikhonov schedule $\varepsilon : [t_0, +\infty) \to (0, +\infty)$ vanishing as
$t \to +\infty$, the Tikhonov-regularized inertial gradient system is

$$\mathrm{(TRIGS)} \qquad \ddot{x}(t) + \delta \sqrt{\varepsilon(t)}\,\dot{x}(t) + \nabla f(x(t)) + \varepsilon(t) x(t) = 0.$$

The paper proves that under controlled-decay conditions on $t \mapsto 1 / \sqrt{\varepsilon(t)}$,
trajectories of `(TRIGS)` simultaneously achieve rapid decay of objective values
$f(x(t)) - \min_{\mathcal{H}} f$ and strong convergence in $\mathcal{H}$ towards the unique
minimum-norm global minimizer $x^* = \mathrm{proj}_{\mathrm{argmin}\, f}(0)$. For
polynomial schedules $\varepsilon(t) = t^{-p}$ ($0 < p < 2$), one obtains
$f(x(t)) - \min_{\mathcal{H}} f = \mathcal{O}(t^{-p})$ and
$\|x(t) - x_{\varepsilon(t)}\|^2 = \mathcal{O}(t^{-(2 - p)/2})$, balancing at the compromise
exponent $p = 2/3$ with simultaneous $\mathcal{O}(t^{-2/3})$ rates. The framework extends to
proper, lower semicontinuous, convex extended-real objectives $\varphi : \mathcal{H} \to (-\infty, +\infty]$
via Moreau–Yosida regularization $\varphi_\theta$.

Every theorem in this formalization is proved in Lean 4 using only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) on arbitrary real Hilbert spaces
`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]` without finite-dimensionality
restrictions, with zero megatheorems and zero conditional or open-conjecture hypotheses.

## Module Architecture & Section Mapping

### Reusable Hilbert-Space Convex Tikhonov Infrastructure

- `PaperLib/Optimization/VariationalAnalysis/ConvexTikhonov.lean`: Global minimizer sets (`ConvexTikhonov.argminSet`),
  minimum-norm projection (`ConvexTikhonov.minNormArgmin`), Banach-space attainment and quadratic growth
  for continuous strongly convex functions (`ConvexTikhonov.strongConvexOn_existsUnique_isMinOn_of_continuous`),
  Moreau–Yosida preservation of minimizers (`ConvexTikhonov.minNormArgmin_coe_moreauEnvelope`), and
  Tikhonov regularized points and values (`ConvexTikhonov.tikhonovPoint`, `ConvexTikhonov.tikhonovValue`).
- `PaperLib/Optimization/VariationalAnalysis/TikhonovTrajectory.lean`: Monotonicity, local Lipschitz
  regularity, orthogonal norm domination, strong Browder–Tikhonov convergence
  (`ConvexTikhonov.tendsto_tikhonovPoint_minNormArgmin`), $C^1$ differentiability of the Tikhonov value
  function (`ConvexTikhonov.hasDerivAt_tikhonovValue`), and conditional derivative bounds along the
  Tikhonov curve.

### Paper Formalization Modules (`Papers/arxiv_2108_00203/`)

| Module | Paper Section(s) | Core Formalized Content |
| --- | --- | --- |
| `HeavyBall.lean` | Section 1 (Theorem 1, eq. (2)) | Polyak heavy ball with friction for $\mu$-strongly convex $C^1$ objectives; exponential value decay and strong convergence to the unique minimizer. |
| `ParameterAnalysis.lean` | Sections 1–3 (eq. (3), $(\mathcal{H}_1)$, Theorem 5) | Tikhonov schedules, controlled decay $(\mathrm{CD})_\lambda$ and $(\mathcal{H}_1)$, integrating factor $\gamma(t)$, and explicit polynomial and inverse-square schedule estimates. |
| `StandingAssumptions.lean` | Sections 1–2 ($(\mathcal{H}_0)$, Lemma 1) | Standing hypotheses, `(TRIGS)` ODE predicate `IsTrigsSol`, regularized objective $\varphi_t$, Tikhonov curve $x_{\varepsilon(t)}$, Lyapunov energy $E(t)$, and preparatory bounds. |
| `AttouchLaszlo.lean` | Section 1 (Theorem 2, eq. (3), eq. (5)) | Attouch–László Lyapunov functional $\mathcal{E}(t)$, dissipative differential inequality, integrated $(\mathrm{CD})_\lambda$ lower bounds (`C / t^2` and `C' / t`), and value rate bound. |
| `TikhonovTrajectory.lean` | Section 2 (Lemma 2, Theorem 4) | Envelope value derivative, everywhere difference and conditional derivative bounds along $x_{\varepsilon(t)}$, non-differentiability counterexample (`kinkConvexFun`), and the main Lyapunov energy bound via upper right Dini derivatives. |
| `PolynomialSchedule.lean` | Sections 1 & 3 (Theorem 3, Theorem 5, Corollary 1) | Convergence rates and strong minimum-norm convergence for $\varepsilon(t) = t^{-p}$ ($0 < p < 2$), compromise exponent $p = 2/3$, and repaired inverse-square schedule $\varepsilon(t) = c_0 / t^2$. |
| `NonsmoothExtension.lean` | Section 4 (Theorem 6, eq. (44)) | Moreau–Yosida regularized dynamics `(TRIGS)_θ` for proper l.s.c. convex $\varphi : H \to \mathrm{EReal}$, global well-posedness, proximal value and step rates, and strong convergence of both $x(t)$ and $\mathrm{prox}_{\theta \varphi}(x(t))$ to $x^*$. |
| `NumericalWitness.lean` | Section 5 | 20-dimensional degenerate convex quadratic benchmark `benchmarkObj` on `EuclideanSpace ℝ (Fin 20)`, failure of strong convexity, closed-form Tikhonov curve, and full-pipeline `(TRIGS)` witnesses. |
| `CauchyWellPosed.lean` | Appendix A.1 (Theorem 7) | Global energy $W(t)$ dissipation, $L^1([t_0, +\infty))$ integrability of $\sqrt{\varepsilon(t)}\|\dot{x}(t)\|^2$, and global existence and uniqueness of `(TRIGS)` trajectories via radial retraction and energy trapping. |

## Summary of Main Formalized Results

1. **Heavy ball for smooth strongly convex objectives** (`Papers.arxiv_2108_00203.heavyBallEnergy_exp_le`,
   `heavyBall_isBigO_exp_neg_sqrt`, `heavyBall_tendsto_isMinOn`): exponential decay
   $f(x(t)) - \inf f = \mathcal{O}(e^{-\sqrt{\mu} t})$ and strong convergence $x(t) \to x^*$.
2. **Attouch–László rate bound and integrated $(\mathrm{CD})_\lambda$ lower bounds**
   (`Papers.arxiv_2108_00203.attouchLaszlo_lyapunov_bound`,
   `IsControlledDecay.inv_sqrt_sub_le`, `IsControlledDecay.exists_inv_sq_le`): value bound
   eq. (4) (Theorem 2) together with $\varepsilon(t) \ge C / t^2$ and
   $\delta\sqrt{\varepsilon(t)} \ge (\delta \sqrt{C}) / t$ for all $t \ge \max(t_1, 1)$.
3. **Main Lyapunov energy estimate without curve differentiability**
   (`Papers.arxiv_2108_00203.trigs_lyapunov_bound`): establishes eq. (24) (Theorem 4) verbatim under
   `IsConvexC1Min f`, `IsControlledDecayH1 δ lam a c ε t₀ t₁`, and `IsTrigsSol f ε δ x x' x'' t₀`
   on any real Hilbert space, avoiding differentiation of $t \mapsto x_{\varepsilon(t)}$ by
   integrating an upper right Dini derivative bound.
4. **Polynomial and compromise convergence rates** (`Papers.arxiv_2108_00203.trigs_rpow_neg_convergence`,
   `trigs_two_thirds_convergence`): for $\varepsilon(t) = t^{-p}$ ($0 < p < 2$),
   $f(x(t)) - \inf f = \mathcal{O}(t^{-p})$, $\|x(t) - x_{\varepsilon(t)}\|^2 = \mathcal{O}(t^{-(2-p)/2})$,
   and $x(t) \to x^*$ strongly in $H$; at $p = 2/3$, both rates equal $\mathcal{O}(t^{-2/3})$.
5. **Boundary inverse-square schedule** (`Papers.arxiv_2108_00203.exists_c0_trigs_div_sq_value_isBigO`):
   for $\varepsilon(t) = c_0 / t^2$ with $c_0$ sufficiently large,
   $f(x(t)) - \inf f = \mathcal{O}(1 / t^2)$.
6. **Nonsmooth Moreau–Yosida extension**
   (`Papers.arxiv_2108_00203.existsUnique_trigsSol_moreauEnvelope`,
   `trigs_moreauEnvelope_rpow_neg_convergence`): for proper l.s.c. convex $\varphi : H \to \mathrm{EReal}$
   with nonempty minimizer set, `(TRIGS)_θ` is globally well-posed and satisfies
   $\varphi(\mathrm{prox}_{\theta\varphi}(x(t))) - \varphi(x^*) = \mathcal{O}(t^{-p})$,
   $\|x(t) - \mathrm{prox}_{\theta\varphi}(x(t))\|^2 = \mathcal{O}(t^{-p})$,
   and strong convergence of $x(t)$ and $\mathrm{prox}_{\theta\varphi}(x(t))$ to $x^*$.
7. **Global Cauchy well-posedness and energy dissipation** (`Papers.arxiv_2108_00203.existsUnique_trigsSol`,
   `antitoneOn_trigsGlobalEnergy`, `integrableOn_sqrt_eps_mul_norm_sq`): existence and uniqueness
   of global $C^2$ trajectories on $[t_0, +\infty)$ for every initial state $(x_0, v_0) \in H \times H$,
   with nonincreasing global energy $W$ and integrable viscous dissipation.

## Non-Vacuity & Benchmark Instantiations

Every main theorem is instantiated on concrete non-degenerate systems confirming joint hypothesis
satisfiability:

- **Arbitrary nontrivial Hilbert spaces**: non-stationary heavy-ball trajectory
  (`exists_nontrivial_heavyBallSol_witness`), non-stationary inverse-square `(TRIGS)` solution
  (`attouchLaszlo_nonstationary_witness`), and non-stationary polynomial-schedule trajectory
  (`exists_nontrivial_trigs_rpow_neg_witness`).
- **20-dimensional degenerate convex quadratic benchmark** (`NumericalWitness.lean`):
  $f(x) = \frac{1}{2} \sum_{i=0}^9 (x_{2i} + x_{2i+1} - 1)^2$ on `EuclideanSpace ℝ (Fin 20)`,
  proved non-strongly-convex (`not_strongConvexOn_benchmarkObj`) with 10-dimensional affine
  minimizer subspace, minimum-norm minimizer $(1/2, \dots, 1/2)$, closed-form Tikhonov curve
  $((2 + \varepsilon(t))^{-1}, \dots, (2 + \varepsilon(t))^{-1})$, and full-pipeline `(TRIGS)`
  witnesses (`benchmarkObj_trigs_joint_witness`, `benchmarkObj_two_thirds_witness`).
- **Nonsmooth witness on `ℝ`** (`NonsmoothExtension.lean`): $\varphi(x) = |x - 1|$ (proved not
  $C^1$ via `not_contDiff_abs_sub_one_real`) instantiated in `(TRIGS)_1` with $p = 1$
  (`exists_trigsSol_moreauEnvelope_abs_sub_one_real`).
