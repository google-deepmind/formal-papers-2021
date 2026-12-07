# A Mathematical Justification for Metronomic Chemotherapy in Oncology (`arXiv:2110.07250`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system, with standard axioms) formalization of the analytical
results of:

> Luis A. Fernández, Cecilia Pola, and Judith Sáinz-Pardo,
> *"A mathematical justification for metronomic chemotherapy in oncology"*,
> `arXiv:2110.07250v1` (posted 2021-10-14).

## Formalization Notes

The notes below record a boundary-case statement discrepancy identified while formalizing Luis A.
Fernández, Cecilia Pola, and Judith Sáinz-Pardo, *"A mathematical justification for metronomic
chemotherapy in oncology"* (`FdezSPardoPolaARCHIVE.tex`,
`arXiv:2110.07250v1`, posted 2021-10-14) in Lean 4.

### Section 2.2 — Corollary 2 (lines 611–620)

- **Source statement (`FdezSPardoPolaARCHIVE.tex`, lines 611–620):**
  Assuming $d_{\min} > 0$ and hypothesis (25) ($[N_{\min}, N_{\max}] \cap \mathbb{N} \neq
  \emptyset$), Corollary 2 asserts that a global optimal solution of $(\hat{P}_2)$ is given by
  - (a) $\hat{N} = N_{\max} - 1$ and $\hat{d}_i = d^*$ if $(N_{\max} - 1) d^* \le N_{\max}
    d_{\min}$,
  - (b) $\hat{N} = N_{\max}$ and $\hat{d}_i = d_{\min}$ if $(N_{\max} - 1) d^* \ge N_{\max}
    d_{\min}$,

  where $d^* = \tilde{k}_2 (e^{\tilde{T}_R / (N_{\max} - 1)} - 1)$.

- **Discrepancy:**
  The proof applies Theorem 3 at $N = N_{\max} - 1$, which
  requires $N_{\max} - 1 \in [N_{\min}, N_{\max} - 1]$, i.e., $N_{\min} < N_{\max}$. Hypothesis
  (25) alone only ensures $N_{\min} \le N_{\max}$. When $N_{\min} = N_{\max}$, the range
  $[N_{\min}, N_{\max} - 1]$ is empty and no schedule with $N_{\max} - 1$ doses is feasible. Even
  when $N_{\min} = N_{\max} \ge 2$ (so $N_{\max} - 1 \ge 1$ and $d^*$ is well-defined without
  division by zero), condition (a) can hold strictly while $d^* > d_{\max}$, rendering the pair
  $(N_{\max} - 1, (d^*, \dots, d^*))$ infeasible for $(\hat{P}_2)$.

- **Concrete counterexample (`Papers.arxiv_2110_07250.cor2_nMin_eq_nMax_counterexample` in
  `Papers/arxiv_2110_07250/Synthesis.lean`):**
  Take the positive physiological parameters
  $\xi = 1/100$, $\theta = 1$, $L_0 = 1/4$, $L_* = 1/4$, $T = 6$, $\lambda = 10$, $k_1 = 60$,
  $k_2 = 2/5$, $\sigma = 1/250$, $d_{\min} = 100$, $d_{\max} = 150$. All standing assumptions hold
  ($0 < L_0, L_* < \theta$, $0 < d_{\min} < d_{\max}$), and $\tilde{k}_2 = k_2 / \sigma = 100$,
  $T_R = 0$, $\tilde{T}_R = 1 > 0$. Then
  $$N_{\min} = \left\lceil \frac{1}{\log(5/2)} \right\rceil = 2,
    \qquad
    N_{\max} = \left\lceil \frac{1}{\log 2} \right\rceil = 2,$$
  so `[N_min, N_max] ∩ ℕ = {2} ≠ ∅` ((25) holds) and $N_{\max} - 1 = 1$. Here
  $d^* = 100 (e - 1) \approx 171.83$, so condition (a) holds strictly:
  $(N_{\max} - 1) d^* = 100 (e - 1) < 200 = N_{\max} d_{\min}$. However, $d^* > 150 = d_{\max}$,
  so $(1, (d^*))$ violates the upper dose bound and is infeasible for $(\hat{P}_2)$; the unique
  global optimal solution of $(\hat{P}_2)$ is $(2, (100, 100))$.

- **Amended statement (`Papers.arxiv_2110_07250.palliative_global_optimal` in
  `Papers/arxiv_2110_07250/OptimalTreatment.lean`):**
  For $\tilde{T}_R > 0$:
  - If $N_{\min} < N_{\max}$, the exact dichotomy (a)/(b) of Corollary 2 holds.
  - If $N_{\min} = N_{\max}$, then $(N_{\max}, (d_{\min}, \dots, d_{\min}))$ is globally optimal
    (and uniquely so, since $N \ge N_{\min} = N_{\max}$ for every feasible schedule).

## Source & Attribution

- **Title:** A mathematical justification for metronomic chemotherapy in oncology
- **Authors:** Luis A. Fernández, Cecilia Pola, and Judith Sáinz-Pardo
- **Copyright:** Copyright © 2021 Luis A. Fernández, Cecilia Pola, and Judith Sáinz-Pardo
- **Source:** https://arxiv.org/abs/2110.07250 (`arXiv:2110.07250`, posted 2021-10-14; staged TeX
  source `FdezSPardoPolaARCHIVE.tex`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The original paper is provided under Section 5 of `CC BY 4.0`
  "as-is" and "as-available", without representations or warranties of any kind (see
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 modules (`Papers/arxiv_2110_07250/*.lean`)
  and accompanying documentation (`README.md`)
  are an AI-generated formalization adapted from the preprint `arXiv:2110.07250`, translating the
  mathematical definitions, statements, and proofs into machine-checked Lean 4. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical definitions, theorems, propositions, lemmas, corollaries,
and mathematical remarks in Sections 1, 2, 2.1, and 2.2 of `arXiv:2110.07250`, proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry` or custom axioms:

1. **Tumor Growth Initial-Value Problems and Integral Equivalences (`TumorGrowth.lean`):**
   - Well-posedness in the Sobolev space $W^{1,\infty}(0, T)$ (`TauCeti.W1p volume ⟨Ioo 0 T,
     isOpen_Ioo⟩ ⊤`, for both unbundled `MemLp ρ ⊤` and bundled `Lp ℝ ⊤` therapy inputs) and in
     the Lipschitz space $C^{0,1}[0, T]$ for the Gompertz–Norton–Simon ODE (`Theorem 1`),
     $$L'(t) = \xi L(t) \log\!\left(\frac{\theta}{L(t)}\right)(1 - \rho(t)), \qquad L(0) = L_0,$$
     with unique explicit trajectory
     $$L(t) = \theta \exp\!\left(\log\!\left(\frac{L_0}{\theta}\right)
       \exp\!\left(-\xi \int_0^t (1 - \rho(s))\,ds\right)\right).$$
   - Equivalence of minimizing terminal tumor volume $L(T)$ (`(P_1)`) with maximizing
     $\int_0^T \rho(s)\,ds$, and equivalence of the palliative threshold $L(T) \le L_*$ (`(P_2)`)
     with $\int_0^T \rho(s)\,ds \ge T + T_R$, where
     $T_R = \xi^{-1} \log(\log(L_* / \theta) / \log(L_0 / \theta))$.
   - Extension (`Remark 1(i)`) to the generalized logistic / Richards–Norton–Simon growth law
     $\Psi(L) = (\xi / \gamma) L (1 - (L / \theta)^\gamma)$ ($\gamma > 0$), establishing unique
     solvability in $W^{1,\infty}(0, T)$ and preservation of the terminal monotonicity equivalence.
   - Well-posedness in $W^{1,\infty}(0, T)$ for the Gompertz log-kill ODE
     $L'(t) = \xi L(t) \log(\theta / L(t)) - \rho(t) L(t)$ (`Remark 1(ii)`), together with a
     concrete counterexample showing that two bounded therapies on $[0, 2]$ with equal cumulative
     integral $\int_0^2 \rho_1 = \int_0^2 \rho_2 = 1$ produce strictly different terminal tumor
     volumes $L(2)$.

2. **Impulsive Pharmacokinetics, Emax Integral, and Short Half-Life Limit (`Pharmacokinetics.lean`):**
   - Existence and uniqueness in $\mathcal{D}'(\mathbb{R}, \mathbb{R})$ (`Proposition 1`) of the
     causal solution to the multi-dose impulsive pharmacokinetic Cauchy problem
     $$c'(t) = -\lambda c(t) + \sum_{i=1}^N \sigma d_i \delta(t - t_i), \qquad c = 0 \text{ on } (-\infty, 0),$$
     its explicit piecewise exponential representation on $[0, t_1)$ and $[t_i, t_{i+1})$, the
     Laplace transform identities on $(0, \infty)$, and $L^\infty(0, T)$ regularity of both $c$ and
     the Emax pharmacodynamic response $\rho(t) = k_1 c(t) / (k_2 + c(t))$.
   - Exact closed-form evaluation (`Lemma 1`) of the integrated Emax effect
     $$\int_0^T \frac{k_1 c(s)}{k_2 + c(s)}\,ds = \frac{k_1}{\lambda} \log f_1(N, d)$$
     for strictly increasing administration times $0 \le t_1 < \dots < t_N < T$.
   - Universal upper bound $f_1(N, d) \le \hat{f}_1(N, d) = \prod_{i=1}^N (d_i / \tilde{k}_2 + 1)$
     (strict when $N > 0$ and $d_i > 0$), quantitative lower bound
     $\hat{f}_1(N, d) / (1 + \varepsilon)^N \le f_1(N, d)$ with
     $\varepsilon = d_{\max} e^{-\lambda s} / (\tilde{k}_2 (1 - e^{-\lambda s}))$ under minimum
     inter-dose spacing $s > 0$, and asymptotic convergence $f_1(N, d) \to \hat{f}_1(N, d)$ as
     $\lambda \to +\infty$.

3. **Curative and Palliative Mixed-Integer Optimization (`OptimalTreatment.lean`):**
   - Strict monotonicity of $\varphi_1(x) = (1 / x + 1)^x$ and strict antitonicity of
     $\varphi_2(x) = x (e^{1 / x} - 1)$ on $(0, \infty)$.
   - **Curative approach (`Section 2.1`, `Theorem 2`, `Corollary 1`):** Feasibility equivalence
     $\lceil D / d_{\max} \rceil \le N \le \lfloor D / d_{\min} \rfloor$; unique equal-dose
     maximizer $\hat{d}_i = D / N$ for each fixed feasible $N$; unique global optimal pair
     $(\hat{N}, \hat{d})$ with $\hat{N} = \lfloor D / d_{\min} \rfloor$ across all feasible
     $(N, d)$; and antitonicity of the optimal value with respect to $d_{\min}$.
   - **Palliative approach (`Section 2.2`, `Theorem 3`, `Corollary 2`, `Remark 2`):** Lower bound
     $N \ge N_{\min}$ for every feasible schedule; unique equal-dose minimizer
     $\hat{d}_i = \tilde{k}_2 (e^{\tilde{T}_R / N} - 1)$ for each $N \in [N_{\min}, N_{\max} - 1]$
     and unique minimum-dose minimizer $d_i = d_{\min}$ at $N = N_{\max}$; global optimality across
     all $(N, d)$ comparing $(N_{\max} - 1, d^*)$ and $(N_{\max}, d_{\min})$ when
     $N_{\min} < N_{\max}$ and establishing global optimality of $(N_{\max}, d_{\min})$ when
     $N_{\min} = N_{\max}$, with $d_{\min} < d^* \le \frac{N_{\max}}{N_{\max} - 1} d_{\min}$ in
     branch (a); explicit numerical witnesses realizing both branches (a) and (b) (`Remark 2(i)`);
     global optimality of $(1, d_{\min})$ for $\tilde{T}_R \le 0$ (`Remark 2(ii)`); and
     antitonicity of $N_{\max}$ in $d_{\min}$ (`Remark 2(iii)–(iv)`).

4. **End-to-End Bridges, Formalization note Counterexample, Asymptotics, and TMZ Benchmarks (`Synthesis.lean`):**
   - Direct equivalences linking `gompertzNortonSimonSol` (Theorem 1) through `pkConcentration`
     (Proposition 1) and `integral_emaxEffect_pkConcentration` (Lemma 1) to `exactObj` for both
     $(P_1)$ and $(P_2)$, plus exact-to-approximate palliative feasibility inclusion.
   - Compiling counterexample `cor2_nMin_eq_nMax_counterexample` for the omitted
     $N_{\min} < N_{\max}$ boundary condition in `Corollary 2` (see `## Formalization Notes`).
   - Curative continuous-$d_{\min}$ identity, asymptotic limits $e^{\tilde{T}_R} \to 0$ as
     $L_* \to \theta^-$, $N_{\max} \to +\infty$ as $d_{\min} \to 0^+$, and $\varphi_2(x) \to 1$ as
     $x \to +\infty$ with the universal lower bound $\tilde{T}_R \tilde{k}_2 < \sum_i d_i$.
   - Analytical verification of the Temozolomide (TMZ) parameter values (`Table 1`), the short
     half-life hypothesis bound (`200 exp(-9.242) < 1/50 < 90`), the Table 3 optimal curative dose
     counts (`38, 57, 76, 115`), and a joint non-vacuity witness across the ODE–PK–Emax pipeline.

*Out of formalization scope:* Only the `Table 1` parameter values/bounds and the `Table 3` optimal
curative dose counts $\hat{N} \in \{38, 57, 76, 115\}$ (together with `Corollary 1` optimality at
$d_{\min} = 100$) are formalized. All numerical rows in Tables 2, 4, and 5 (both the analytical
formula evaluations and the MATLAB `fmincon` SQP comparisons), the remaining decimal and schedule
columns of Table 3, Figures 1–2, and the pointer in `Remark 1(iii)` to continuous infusion optimal
control in an external reference (`Fernandez-Pola2019`) are computational, graphical, or
background material outside the formalized analytical scope.

## Module Overview

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2110_07250/TumorGrowth.lean` | Section 1: Gompertz–Norton–Simon, Richards–Norton–Simon, and log-kill $W^{1,\infty}(0, T)$ well-posedness (`Theorem 1`, `Remark 1(i)–(ii)`) and integral reformulations of $(P_1)$ and $(P_2)$ |
| `Papers/arxiv_2110_07250/Pharmacokinetics.lean` | Section 2: Distributional impulsive PK Cauchy problem in $\mathcal{D}'(\mathbb{R}, \mathbb{R})$ (`Proposition 1`), Laplace transforms, closed-form Emax integral (`Lemma 1`), and short half-life bounds / limit |
| `Papers/arxiv_2110_07250/OptimalTreatment.lean` | Sections 2.1–2.2: Exact global solutions of $(\hat{P}_1^N)$, $(\hat{P}_1)$, $(\hat{P}_2^N)$, and $(\hat{P}_2)$ (`Theorem 2`, `Corollary 1`, `Theorem 3`, repaired `Corollary 2`, `Remark 2`) |
| `Papers/arxiv_2110_07250/Synthesis.lean` | End-to-end $(P_1)$/$(P_2)$ bridges, Corollary 2 counterexample, Remark 2(ii)–(iv) limits, and TMZ clinical parameter benchmarks |
| `## Formalization Notes` | Statement discrepancy in `Corollary 2` when $N_{\min} = N_{\max}$ with compiling counterexample and repair |
