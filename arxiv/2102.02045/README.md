# Variants of the A-HPE and Large-Step A-HPE Algorithms for Strongly Convex Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **M. Marques Alves**, *"Variants of the A-HPE and large-step A-HPE
algorithms for strongly convex problems with applications to accelerated high-order tensor
methods"*, `arXiv:2102.02045v2`.

## Formalization Notes

The notes below record three minor statement discrepancies identified while formalizing
M. Marques Alves, *"Variants of the A-HPE and large-step A-HPE algorithms for strongly convex
problems with applications to accelerated high-order tensor methods"* (`arXiv:2102.02045v2`,
`main.tex`) in Lean 4 under standard Lean axioms. Each item is
accompanied by a compiling counterexample on `EuclideanSpace ℝ (Fin 2)` satisfying the paper's
standing assumptions and a minimal repair aligned with the author's proofs.

---

### 1. Composite Residual Vector Formula in Algorithm 3, Step 2 (`\eqref{eq:alg_nv}`)

- **Source location**: Section 4, Algorithm 3 (``), Step 2, equation
  `\eqref{eq:alg_nv}` (`main.tex`, line 2088), used in
  Proposition 4.3 (``, lines 2169–2192) and Theorem 4.4
  (``, lines 2200–2214).
- **Source statement**: Equation `\eqref{eq:alg_nv}` defines
  $$v^{k+1} = u^{k+1} - \nabla g_{z^k, p}(y^{k+1}) + \nabla g(y^{k+1}), \qquad z^k = P_{\Omega}(\widetilde{x}^k),$$
  where $(u^{k+1}, y^{k+1}, \varepsilon_{k+1})$ is a $\hat{\sigma}$-approximate Tensor solution in
  the sense of Definition 4.1 (``, lines 1909–1925), meaning in particular
  that $u^{k+1} \in \partial_{\varepsilon_{k+1}} f(y^{k+1})$.
- **Note**: Because $u^{k+1}$ already lies in $\partial_{\varepsilon_{k+1}} f(y^{k+1})$
  (rather than representing $u^{k+1} + \nabla g_{z^k, p}(y^{k+1})$), subtracting
  $\nabla g_{z^k, p}(y^{k+1})$ in `\eqref{eq:alg_nv}` departs from Proposition 4.2
  (``, `\eqref{eq:gulliver}`, line 1947), which defines
  $v = u + \nabla g(y)$ (matching Algorithm 4, `\eqref{eq:alg_vn4}`, line 2468) and is cited
  directly in the proof of Proposition 4.3 (lines 2185–2188) to conclude
  $v^{k+1} \in \partial_{\varepsilon_{k+1}} f(y^{k+1}) + \partial g(y^{k+1})$. With
  $-\nabla g_{z^k, p}(y^{k+1})$ retained, on $\mathcal{H} = \mathbb{R}^2$ with $f \equiv 0$,
  $g(z) = \tfrac{1}{2}\|z\|^2$ ($\mu = 1$), $\Omega = \mathbb{R}^2$, $p = 2$, $L_2 = 1$, $M = 2$,
  $\hat{\sigma} = 0$, $\sigma_\ell = \tfrac{1}{4}$, and $\sigma_u = \tfrac{1}{2}$, any valid step-1
  solution at $x^0 \neq 0$ has $u^1 = 0$, $\varepsilon_1 = 0$, and
  $\nabla g_{z^0, 2}(y^1) = \lambda_1^{-1}(x^0 - y^1) \neq 0$, so
  $u^1 - \nabla g_{z^0, 2}(y^1) + \nabla g(y^1) \notin \partial_{\varepsilon_1} f(y^1) + \partial g(y^1) = \{y^1\}$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2102_02045.exists_literal_alg_nv_not_mem_subdifferential`
    (`Papers/arxiv_2102_02045/TensorMethod.lean`).
  - Repair: `Papers.arxiv_2102_02045.IsAccelTensorSeq` defines
    `v (k + 1) = u (k + 1) + gradient (fun w ↦ (g w).toReal) (y (k + 1))` as in Proposition 4.2
    (`\eqref{eq:gulliver}`), under which Proposition 4.3 (`IsAccelTensorSeq.isLargeStepAHPESeq`)
    and Theorem 4.4 (`accelTensor_convergence_a`, `accelTensor_convergence_b`) hold as proved in
    the paper.

---

### 2. Inner Base Prefactor in the Asymptotic Big-O Displays of Theorem 3.3 (and Theorem 4.4)

- **Source location**: Section 3, Theorem 3.3 (``,
  `main.tex`, lines 1778, 1784, 1801, 1806), and inherited by
  Section 4, Theorem 4.4 (``, line 2206).
- **Source statement**: After stating the explicit non-asymptotic upper bounds with denominator
  factor
  $$\left(1 + \frac{2\mu C}{d_0^{\frac{2(p-1)}{p+1}}} k^{\frac{p-1}{p+1}}\right)^k$$
  (and with $k - 1$ in item (b)), Theorem 3.3 writes
  $$= \mathcal{O}\!\left(\frac{1}{k^{k\left(\frac{p-1}{p+1}\right)}}\right) \qquad \text{and} \qquad
    = \mathcal{O}\!\left(\frac{1}{(k-1)^{(k-1)\left(\frac{p-1}{p+1}\right)}}\right).$$
- **Note**: Let $\alpha := 2\mu C / d_0^{\frac{2(p-1)}{p+1}} > 0$ and
  $r := \frac{p-1}{p+1} > 0$. Because $\alpha$ sits inside a base raised to the variable power
  $-k$, the ratio between $(1 + \alpha k^r)^{-k}$ and $k^{-rk}$ is $(\alpha + k^{-r})^{-k}$, which
  is bounded as $k \to \infty$ if and only if $\alpha \ge 1$. When $0 < \alpha < 1$ (for instance
  on $\mathcal{H} = \mathbb{R}^2$ with $f \equiv 0$, $g(z) = \tfrac{1}{2}\|z\|^2$, $\mu = 1$,
  $\sigma = 0$, $p = 2$, $\theta = 1$, $\|x^0\| = 8$, and $\lambda_1 = 1$, where $C = 1$ and
  $\alpha = \tfrac{1}{2} < 1$), the explicit bound expression grows by an exponential factor
  $(1/\alpha)^k = 2^k$ relative to $k^{-k/3}$ and therefore is not
  $\mathcal{O}(1 / k^{k\frac{p-1}{p+1}})$ in the standard real asymptotic sense (`Asymptotics.IsBigO Filter.atTop`).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2102_02045.exists_largeStepAHPE_bound_not_isBigO_literal`
    (`Papers/arxiv_2102_02045/LargeStepAHPE.lean`).
  - Repair: All four explicit non-asymptotic bounds in Theorem 3.3(a)–(b) and Theorem 4.4 hold
    unconditionally (`largeStepAHPE_convergence_a`, `largeStepAHPE_convergence_b`,
    `accelTensor_convergence_a`, `accelTensor_convergence_b`; note that $d_0 > 0$ is proved
    automatically from the large-step condition in `IsLargeStepAHPESeq.initial_dist_pos`). For
    asymptotic rates, we prove both the unconditional superlinear rate
    $\mathcal{O}(1 / (\alpha k^{\frac{p-1}{p+1}})^k)$ (`largeStepAHPE_isBigO_scaled_a`,
    `largeStepAHPE_isBigO_scaled_b`, `accelTensor_isBigO_scaled_a`, `accelTensor_isBigO_scaled_b`)
    and the literal $\mathcal{O}(1 / k^{k\frac{p-1}{p+1}})$ rate under $\alpha \ge 1$
    (`largeStepAHPE_isBigO_literal_of_le`, `accelTensor_isBigO_literal_of_le`).

---

### 3. Singleton-Domain Boundary Case for $\mu \le L$ in Theorem 5.4 (``)

- **Source location**: Section 5, setup lines 2306–2308 and Theorem 5.4
  (``, `\eqref{eq:viola}`, `main.tex`,
  lines 2547–2610).
- **Source statement**: Section 5 assumes $g$ is $\mu$-strongly convex on $\mathcal{H}$ and
  differentiable on $\Omega \supseteq \mathrm{dom}\,f$ with $\nabla g$ being $L$-Lipschitz
  continuous on $\Omega$. The proof of Theorem 5.4 (line 2595) uses $L \ge \mu$ to obtain
  $\alpha > \gamma\sqrt{\mu / L}$ in `\eqref{eq:viola}` and deduce the geometric decay factor
  $(1 - \gamma\sqrt{\mu / L})^{k-1}$.
- **Note**: Whenever $\Omega$ contains at least two distinct points (`Ω.Nontrivial`, such
  as $\Omega = \mathcal{H}$ on any nontrivial space), $\mu \le L$ indeed follows automatically from
  $\mu$-strong convexity of $g$ and $L$-Lipschitz continuity of $\nabla g$ on $\Omega$. However,
  if $\mathrm{dom}\,f = \Omega = \{0\}$ is a singleton in $\mathcal{H} = \mathbb{R}^2$ (for example
  $f = \iota_{\{0\}}$, $g(z) = 2\|z\|^2$ with $\mu = 4$, and $x^0 \neq 0$), then $\nabla g$ is
  vacuously $L$-Lipschitz on $\Omega$ for every $L > 0$. Taking $L = 1 < 4 = \mu$, $\sigma_u = \tfrac{1}{2}$,
  and $\hat{\sigma} = 0$ yields $\gamma\sqrt{\mu / L} = 2/\sqrt{3} > 1 > \alpha$, so
  `1 - γ * √(μ / L) < 0`; at $k = 2$, the RHS of Theorem 5.4(a) is strictly negative while
  $h(y^2) - h(x^*) = 0$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2102_02045.exists_singleton_omega_not_accelPG_convergence`
    (`Papers/arxiv_2102_02045/ProximalGradient.lean`).
  - Repair: `mu_le_lip_of_nontrivial` proves $\mu \le L$ whenever `Ω.Nontrivial`; Theorem 5.4 is
    established both under explicit `μ ≤ L` (`accelPG_convergence_a`, `accelPG_convergence_b`) and
    under `Ω.Nontrivial` (`accelPG_convergence_of_nontrivial_a`,
    `accelPG_convergence_of_nontrivial_b`).

## Source & Attribution

- **Title**: *Variants of the A-HPE and large-step A-HPE algorithms for strongly convex problems with applications to accelerated high-order tensor methods*
- **Author(s)**: M. Marques Alves
- **Copyright**: Copyright © 2021 M. Marques Alves (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.02045 (`arXiv:2102.02045v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, algorithm recurrence, lemma, proposition, corollary, and theorem of
`arXiv:2102.02045v2` (Sections 2–5 and Appendix A) is formalized inside
`namespace Papers.arxiv_2102_02045` and verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved hypotheses.

Whereas the paper works in a finite-dimensional Euclidean vector space $\mathcal{H}$, all results
in this formalization are stated and proved on arbitrary real inner product and Hilbert spaces `H`
(`[NormedAddCommGroup H] [InnerProductSpace ℝ H]`, adding `[CompleteSpace H]` where existence of
minimizers, convex nearest-point projections, or Riesz gradients is used).

### Shared Canonical Carriers

- **Extended-real subdifferentials and $\varepsilon$-subdifferentials**:
  `TauCeti.subdifferential (innerₗ H)` and `TauCeti.epsSubdifferential (innerₗ H)`
  (`PaperLib.Analysis.Convex.BrondstedRockafellar`).
- **Closed convex nearest-point projection $P_\Omega$**:
  `Metric.nearestPointProj Ω` (`PaperLib.Geometry.Euclidean.MedialAxis`).
- **High-order Taylor polynomials and regularized tensor models**:
  `Optimization.highOrderTaylorPoly` and `Optimization.regularizedTaylorModel`
  (`PaperLib.Optimization.HighOrder.Taylor`), bridged to extended-real functionals via
  `tensorModel`.
- **Strong convexity, Fréchet calculus, and asymptotics**:
  `StrongConvexOn`, `gradient`, `iteratedFDeriv`, `LipschitzOnWith`, and `Asymptotics.IsBigO`
  from `Mathlib`.

## Module Map

- `Papers/arxiv_2102_02045.lean` — Top-level umbrella re-exporting all paper modules.
- `Papers/arxiv_2102_02045/AuxiliaryLemmas.lean` — Appendix A constrained product minimization
  over inverse-power sums (Lemma A.1: `prod_one_add_ge_of_sum_inv_rpow_le`,
  `isLeast_prod_one_add_of_sum_inv_rpow_le`), strongly convex proximal-quadratic model
  minimization and exact decomposition (Lemma A.2: `proxQuadModel`, `proxQuadMinimizer`,
  `proxQuadMinVal`, `proxQuadModel_eq_minVal_add_sq`, `ciInf_proxQuadModel`), and scalar
  monotonicity helpers.
- `Papers/arxiv_2102_02045/Defs.lean` — Extended-real $\mu$-strong convexity
  (`IsStronglyConvexEReal`), existence and uniqueness of the composite minimizer
  (`existsUnique_isMinOn_add_of_isStronglyConvexEReal`, `compositeMinimizer`), Hilbert-space
  projection bounds (`nearestPointProj_mem_of_isClosed_convex`, `norm_sub_nearestPointProj_le`),
  and Algorithm 1 step-weight and iterate recurrences (`strongAHPEStepA`, `strongAHPECumA`,
  `strongAHPETildeX`, `strongAHPENextX`, `IsStrongAHPESeq`).
- `Papers/arxiv_2102_02045/StrongAHPE.lean` — Section 2 convergence analysis of strongly convex
  A-HPE: quadratic lower models $\gamma_k, \Gamma_k, \beta_k$ (Lemmas 2.1–2.3), global Lyapunov
  bounds (Proposition 2.4), residual norm bounds (Lemma 2.5), $\mathcal{O}(1/A_k)$ convergence
  (Theorem 2.6), multiplicative growth of $A_k$ (Lemma 2.7, Corollary 2.8), global linear
  convergence under $\lambda_k \ge \underline{\lambda} > 0$ (Theorem 2.9), and non-degenerate
  trajectory witnesses (`exists_nontrivial_isStrongAHPESeq`).
- `Papers/arxiv_2102_02045/LargeStepAHPE.lean` — Section 3 high-order large-step strongly convex
  A-HPE (`IsLargeStepAHPESeq`), automatic positivity of $d_0 = \|x^* - x^0\|$
  (`IsLargeStepAHPESeq.initial_dist_pos`), step-size lower bounds (Lemma 3.1), superlinear growth
  of $A_{k+1}$ (Lemma 3.2), non-asymptotic and `IsBigO` superlinear convergence rates (Theorem 3.3:
  `largeStepAHPE_convergence_a`, `largeStepAHPE_convergence_b`, `largeStepAHPE_isBigO_scaled_a`,
  `largeStepAHPE_isBigO_scaled_b`, `largeStepAHPE_isBigO_literal_of_le`), and non-vacuity
  witnesses (`exists_nontrivial_isLargeStepAHPESeq`).
- `Papers/arxiv_2102_02045/TensorSubproblem.lean` — Section 4 regularized $p$-th order Taylor
  model (`tensorModel`), localized Nesterov gradient error bound
  (`norm_gradient_sub_gradient_tensorModel_le`), $\hat{\sigma}$-approximate tensor subproblem
  solutions (Definition 4.1: `IsApproxTensorSol`, `isApproxTensorSol_zero_iff`), reduction to
  composite HPE relative-error steps (Proposition 4.2: `IsApproxTensorSol.v_mem_and_rel_err`), and
  monotonicity and derivative bounds for the bisection search curve $\tau(\lambda)$
  (`strongAHPETauCurve`, `monotoneOn_strongAHPETauCurve`, `deriv_strongAHPETauCurve_le_inv`).
- `Papers/arxiv_2102_02045/TensorMethod.lean` — Section 4 accelerated inexact $p$-th order tensor
  method (`IsAccelTensorSeq`), embedding into large-step strongly convex A-HPE (Proposition 4.3:
  `IsAccelTensorSeq.isLargeStepAHPESeq`), global superlinear convergence rates (Theorem 4.4:
  `accelTensor_convergence_a`, `accelTensor_convergence_b`), $p = 2$ accelerated inexact
  proximal-Newton specialization (`proximalNewton_convergence_a`, `proximalNewton_convergence_b`),
  and infinite trajectory witnesses for every $p \ge 2$ (`exists_nontrivial_isAccelTensorSeq`).
- `Papers/arxiv_2102_02045/ProximalGradient.lean` — Section 5 $\hat{\sigma}$-approximate
  proximal-gradient solutions (Definition 5.1: `IsApproxPGSol`), HPE reduction (Proposition 5.2:
  `IsApproxPGSol.v_mem_and_rel_err`), accelerated inexact proximal-gradient algorithm with constant
  step size $\lambda$ (`proxGradStepLam`, `IsAccelPGSeq`), embedding into strongly convex A-HPE
  (Proposition 5.3: `IsAccelPGSeq.isStrongAHPESeq`), automatic $\mu \le L$ on nontrivial domains
  (`mu_le_lip_of_nontrivial`), linear convergence in terms of $\sqrt{\mu / L}$ (Theorem 5.4:
  `accelPG_convergence_a`, `accelPG_convergence_b`, `accelPG_convergence_of_nontrivial_a`,
  `accelPG_convergence_of_nontrivial_b`), and non-vacuity witnesses
  (`exists_nontrivial_isAccelPGSeq`).
