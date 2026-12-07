# Attractors of Caputo Fractional Differential Equations with Triangular Vector Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thai Son Doan and Peter E. Kloeden,
*Attractors of Caputo fractional differential equations with triangular vector fields*,
`arXiv:2108.11715v1`.

All declarations live in `namespace Papers.arxiv_2108_11715` and are proved completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records verified mathematical discrepancies in the compiled source
`AttractorFDE_Revision.tex` (`arXiv:2108.11715v1`, Thai Son Doan
and Peter E. Kloeden, *Attractors of Caputo fractional differential equations with triangular
vector fields*), together with formal disproofs under standard Lean axioms and amended statements
in `Papers/arxiv_2108_11715/`.

---

### 1. Boundary indices in Proposition 2.5 (`Heteroclinic`)

- **Location**: `AttractorFDE_Revision.tex:370-382` (`arXiv:2108.11715v1`, Proposition 2.5,
  ``).
- **Source statement**: With $\mathcal{N}(g) = \{x_1 < \dots < x_{2k+1}\}$ and conventions
  $x_0 := -\infty$, $x_{2k+2} := +\infty$, Proposition 2.5 states:
  - (i) for $i = 0, \dots, k - 1$ and $\eta \in (x_{2i}, x_{2i+1})$, $x(t, \eta)$ is a heteroclinic
    trajectory joining the steady states $x_{2i}$ and $x_{2i+1}$ with
    $\lim_{t \to -\infty} x(t, \eta) = x_{2i}$;
  - (ii) for $i = 0, \dots, k$ and $\eta \in (x_{2i+1}, x_{2i+2})$, $x(t, \eta)$ is a heteroclinic
    trajectory joining the steady states $x_{2i+1}$ and $x_{2i+2}$ with
    $\lim_{t \to -\infty} x(t, \eta) = x_{2i+2}$.
- **Note**: At the boundary indices $i = 0$ in (i) and $i = k$ in (ii), $x_0 = -\infty$ and
  $x_{2k+2} = +\infty$ are not steady states of the system, and the backward-time trajectory
  diverges to $\pm\infty$ rather than converging to a steady state. (Moreover, item (i) omits the
  interior interval $(x_{2k}, x_{2k+1})$ when $k \ge 1$.)
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2108_11715.heteroclinic_boundary_counterexample`
  (`Papers/arxiv_2108_11715/ScalarAttractor.lean`) verifies that for the $C^1$ dissipative
  non-degenerate vector field $g(x) = -x$ ($\mathcal{N}(g) = \{0\}$, $k = 0$) and any
  $\alpha \in (0, 1)$, every backward extension $x_{\mathrm{back}}$ satisfying
  $x(-t, x_{\mathrm{back}}(t, \eta)) = \eta$ for $t \le 0$ diverges to $+\infty$ for $\eta = 1$
  and to $-\infty$ for $\eta = -1$ as $t \to -\infty$, and hence has no finite limit in
  $\mathbb{R}$.
- **Formalization**: Restrict Proposition 2.5 to the $2k$ bounded intervals between successive finite
  zeros: $(x_{2j+2}, x_{2j+3})$ for $j = 0, \dots, k - 1$ (`scalar_heteroclinic_left`) and
  $(x_{2j+1}, x_{2j+2})$ for $j = 0, \dots, k - 1$ (`scalar_heteroclinic_right`). Theorem 2.2(iii)
  (`mainTheorem1`) then holds verbatim for every pair of successive zeros of $g$.

---

### 2. Pointwise distance-to-$\mathcal{N}(g)$ bound in the proof of Theorem 2.2

- **Location**: `AttractorFDE_Revision.tex:469-473` (`arXiv:2108.11715v1`, Eq. `\eqref{Estimate1}`
  in the proof of Theorem 2.2, ``).
- **Source statement**: For any $\eta \in \mathbb{R}$, there exists $\gamma > 0$ such that
  $$d(x(t, \eta), \mathcal{N}(g)) \le E_\alpha(-\gamma t^\alpha)\, d(\eta, \mathcal{N}(g))
  \qquad \text{for all } t \ge 0.$$
- **Note**: When $\eta$ starts near an unstable equilibrium and moves toward an adjacent
  stable equilibrium, its distance to $\mathcal{N}(g)$ increases before decaying to $0$, violating
  the bound because $E_\alpha(-\gamma t^\alpha) \le 1$ for all $t \ge 0$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2108_11715.estimate1_counterexample`
  (`Papers/arxiv_2108_11715/ScalarAttractor.lean`) proves that for the $C^1$ dissipative
  non-degenerate cubic $g(x) = x - x^3$ ($\mathcal{N}(g) = \{-1, 0, 1\}$), initial value
  $\eta = 1/4$, and any $\alpha \in (0, 1)$, the trajectory crosses $1/2$ at some $t_0 > 0$, where
  $d(1/2, \mathcal{N}(g)) = 1/2 > 1/4 \ge E_\alpha(-\gamma t_0^\alpha)\, d(1/4, \mathcal{N}(g))$
  for every $\gamma > 0$.
- **Formalization**: Theorem 2.2(ii) (`mainTheorem1`) remains true and is proved directly from
  Proposition 2.4 using the distance to the limiting steady state $x_0 \in \mathcal{N}(g)$:
  $E_\alpha(-L t^\alpha) |\eta - x_0| \le |x(t, \eta) - x_0| \le E_\alpha(-\gamma t^\alpha)
  |\eta - x_0|$ for all $t \ge 0$ (`scalar_pointwise_convergence_left`,
  `scalar_pointwise_convergence_right`, `scalarSol_lower_bound_steady`).

---

### 3. First component of the 2D triangular system in Example 3.2

- **Location**: `AttractorFDE_Revision.tex:569-575` (`arXiv:2108.11715v1`, Example 3.2; cf.
  Figure 2 caption at line 580).
- **Source statement**: The displayed equation writes
  ${}^C D^\alpha_{0+} x(t) = x(t)(1 - x(t))$,
  ${}^C D^\alpha_{0+} y(t) = y(t)(1 - y(t)^2)(1 + x(t)^2)$,
  and concludes that the attractor is $\mathcal{A} = [-1, 1] \times [-1, 1]$.
- **Note**: The literal first component $x(1 - x)$ omits the exponent $2$ that appears in
  Figure 2's caption ($g(x) = x(1 - x^2)$). As written, the system fails the vector dissipativity
  condition (H1) and its first component has zero set $\{0, 1\}$ rather than $\{-1, 0, 1\}$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2108_11715.example32_literal_not_dissipative` and
  `Papers.arxiv_2108_11715.example32_literal_zeroSet_fst`
  (`Papers/arxiv_2108_11715/TriangularAttractor.lean`) show that along $(-R, 0)$ as $R \to \infty$,
  $\langle p, g_{\mathrm{lit}}(p) \rangle = R^2 + R^3$, giving a counterexample to (H1), and that
  $\mathcal{N}(x \mapsto x(1 - x)) = \{0, 1\}$.
- **Formalization**: With the Figure 2 vector field
  $g(x, y) = (x(1 - x^2),\, y(1 - y^2)(1 + x^2))$, `example32_repaired` verifies all hypotheses of
  Theorem 3.1 (`mainTheorem2`), proving that the compact global attractor is
  $[-1, 1] \times [-1, 1]$, the equilibrium set is $\{-1, 0, 1\} \times \{-1, 0, 1\}$, and every
  non-equilibrium solution converges to a steady state at exact algebraic rate $t^{-\alpha}$.

---

### 4. Finite-time blow-up in Example 4.1 (saddle-node bifurcation)

- **Location**: `AttractorFDE_Revision.tex:608-631` (`arXiv:2108.11715v1`, Example 4.1,
  Eq. `\eqref{Bifur_02}`).
- **Source statement**: For ${}^C D^\alpha_{0+} x(t) = \gamma - x(t)^2$, items (i) ($\gamma < 0$)
  and (ii) ($\gamma \ge 0$, $\eta < -\sqrt{\gamma}$) assert that
  $\lim_{t \to \infty} x_\gamma(t, \eta) = -\infty$, using an integral comparison at line 628 that
  omits the singular kernel $(t - s)^{\alpha - 1}$ and assumes solutions exist for all $t \ge 0$.
- **Note**: Because the quadratic drift $-x^2$ grows superlinearly, solutions with
  $\gamma < 0$ (any $\eta \in \mathbb{R}$) or with $\gamma \ge 0$ and $\eta < -\sqrt{\gamma}$
  blow up to $-\infty$ in finite time and cannot exist globally on $[0, \infty)$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2108_11715.saddleNode_no_global_sol_neg` and
  `Papers.arxiv_2108_11715.saddleNode_no_global_sol_lt_neg_sqrt`
  (`Papers/arxiv_2108_11715/Bifurcations.lean`) prove that for every $\alpha \in (0, 1)$, no
  global continuous Volterra solution on $[0, \infty)$ exists in either regime.
- **Formalization**: `Papers.arxiv_2108_11715.saddleNode_finite_time_blowup` proves that in both
  regimes there exist a maximal finite existence time $T_{\max} > 0$ and a continuous Caputo
  Volterra solution on $[0, T_{\max})$ that is unbounded below on $[0, T_{\max})$ and admits no
  continuous extension to any $[0, T)$ with $T > T_{\max}$. In the remaining regime $\gamma \ge 0$,
  $\eta > -\sqrt{\gamma}$, `saddleNode_converges_of_gt_neg_sqrt` proves unique global existence on
  $[0, \infty)$ and $\lim_{t \to \infty} x_\gamma(t, \eta) = \sqrt{\gamma}$ as claimed.

---

### 5. Full-space bounded-metric obstruction for Section 5 (`thmattr`)

- **Location**: `AttractorFDE_Revision.tex:663-698` (`arXiv:2108.11715v1`, Section 5, Fréchet
  metric $\rho$ and Theorem 5.1 ``).
- **Source discussion**: Section 5 endows $\mathfrak{C} = C(\mathbb{R}^+, \mathbb{R}^d)$ with
  the bounded Fréchet metric $\rho(f, h) = \sum_{n=1}^\infty 2^{-n} \rho_n(f, h) \le 1$, defines
  the Caputo shift-integral semigroup $(T_\tau f)(\theta) = f(\tau + \theta) +
  \frac{1}{\Gamma(\alpha)} \int_0^\tau (\tau + \theta - s)^{\alpha - 1} g(x_f(s))\,ds$, states
  Theorem 5.1 for an asymptotically compact semi-dynamical system on $(\mathfrak{C}, \rho)$ with a
  closed bounded positively invariant absorbing set $\mathfrak{B}$, and remarks at line 698 that
  applying Theorem 5.1 to $T_\tau$ requires finding an absorbing set $\mathfrak{B} \subset
  \mathfrak{C}$ and establishing asymptotic compactness of $T_\tau$.
- **Obstruction**: Because $\rho \le 1$, the entire space $\mathfrak{C}$ is metric-bounded, so
  asymptotic compactness (and existence of a compact global attractor) on the full metric space
  $(\mathfrak{C}, \rho)$ requires a compact $K \subset \mathfrak{C}$ uniformly attracting all of
  $\mathfrak{C}$. However, for every $d \ge 1$, $\alpha \in (0, 1)$, globally Lipschitz
  $g : \mathbb{R}^d \to \mathbb{R}^d$, and $\tau \ge 0$, forcings of the form
  $f(r) = \max(r - \tau, 0)\, v$ vanish on $[0, \tau]$ (so $x_f = x_0$ on $[0, \tau]$) while
  producing arbitrary values $(T_\tau f)(1) = v + (T_\tau 0)(1) \in \mathbb{R}^d$. Consequently,
  $T_\tau$ is never asymptotically compact and admits no compact global attractor on the full
  bounded-metric space $(\mathfrak{C}, \rho)$ in any dimension $d \ge 1$.
- **Formal results**: `Papers.arxiv_2108_11715.not_isAsymptoticallyCompact_caputoSemigroupOp`
  and `Papers.arxiv_2108_11715.not_exists_isCompactGlobalAttractor_caputoSemigroupOp`
  (`Papers/arxiv_2108_11715/SemigroupAttractor.lean`) prove this obstruction for all $d \ge 1$,
  $\alpha \in (0, 1)$, and globally Lipschitz $g$. The abstract Theorem 5.1 itself holds
  non-vacuously on $(\mathfrak{C}, \rho)$ (`theorem_thmattr`, witnessed by
  `theorem_thmattr_nonvacuous`), and steady-state invariance of $T_\tau$ on constant functions
  holds unconditionally (`caputoSemigroupOp_constHalfLine_eq_self`), together with fixed-point
  membership in any compact global attractor (`fixedPoint_mem_compactGlobalAttractor`).

## Source & Attribution

- **Title**: *Attractors of Caputo fractional differential equations with triangular vector fields*
- **Author(s)**: Thai Son Doan, Peter E. Kloeden
- **Copyright**: Copyright © 2021 Thai Son Doan, Peter E. Kloeden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.11715 (`arXiv:2108.11715v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Discrepancies

Every compiled theorem, proposition, remark, and worked example in Sections 2–5 of
`AttractorFDE_Revision.tex` (`arXiv:2108.11715v1`) is formalized
on canonical `Mathlib` and `PaperLib` carriers (Riemann-Liouville integrals, Mittag-Leffler
functions, `EuclideanSpace ℝ (Fin d)`, and semigroup attractors), including all cited Volterra
well-posedness, variation-of-constants, non-intersection, and semigroup foundations proved directly
under standard Lean axioms.

Four local discrepancies in the compiled preprint are formally disproved and amended, and
one Section 5 metric-space obstruction is documented, in `## Formalization Notes`:
1. Boundary indices $i = 0$ and $i = k$ in Proposition 2.5 (`heteroclinic_boundary_counterexample`,
   repaired in `scalar_heteroclinic_left` / `scalar_heteroclinic_right` and `mainTheorem1`).
2. Pointwise distance-to-$\mathcal{N}(g)$ inequality Eq. (2.18) in the proof of Theorem 2.2
   (`estimate1_counterexample`; Theorem 2.2 itself holds verbatim via `mainTheorem1`).
3. Missing square in the first displayed equation of Example 3.2
   (`example32_literal_not_dissipative`, `example32_literal_zeroSet_fst`, repaired via Figure 2 in
   `example32_repaired`).
4. Finite-time blow-up in the saddle-node Example 4.1 for $\gamma < 0$ or
   $\eta < -\sqrt{\gamma}$ (`saddleNode_no_global_sol_neg`,
   `saddleNode_no_global_sol_lt_neg_sqrt`, repaired in `saddleNode_finite_time_blowup`).
5. Full-space bounded-metric obstruction in Section 5: on the full Fréchet space
   $(\mathfrak{C}, \rho)$ with bounded metric $\rho \le 1$, the Caputo semigroup $T_\tau$ is never
   asymptotically compact and admits no compact global attractor for any $d \ge 1$
   (`not_isAsymptoticallyCompact_caputoSemigroupOp`,
   `not_exists_isCompactGlobalAttractor_caputoSemigroupOp`), while the abstract Theorem 5.1 holds
   non-vacuously on $(\mathfrak{C}, \rho)$ (`theorem_thmattr`, `theorem_thmattr_nonvacuous`).

## Module Map

- `Papers/arxiv_2108_11715.lean`: Root export umbrella.
- `Papers/arxiv_2108_11715/Defs.lean`: Caputo Volterra integral formulations (`IsCaputoVolterraSol`,
  `IsCaputoVolterraSolOn`, `IsNonAutonomousCaputoSol`, `IsForcingVolterraSol`), dissipativity (H1)
  and non-degeneracy (H2) predicates (`IsDissipativeScalar`, `IsNonDegenerateZeros`,
  `IsDissipativeVec`, `IsProductTriangular`, `IsTriangularNonDegenerate`), algebraic $t^{-\alpha}$
  rate (`HasAlgebraicRate`), and Mittag-Leffler monotonicity, positivity, and two-sided $t^{-\alpha}$
  asymptotic bounds.
- `Papers/arxiv_2108_11715/ZeroStructure.lean`: Remark 2.1 scalar zero-set finiteness, odd
  cardinality, and alternating signs (`exists_odd_enum_zeroSet`); local linear/quadratic comparison
  bounds; and Section 3 product-triangular factorization and sign normalization (`normH`, `normF`,
  `isProductTriangular_norm`, `isDissipativeScalar_normF`, `zeroSetVec_eq_pi`).
- `Papers/arxiv_2108_11715/VolterraTheory.lean`: Bielecki-norm Picard-Lindelöf global existence and
  uniqueness for forcing and non-autonomous Caputo Volterra equations, variation of constants with
  the Prabhakar/Mittag-Leffler kernel, strict non-intersection and barrier principles, scalar
  solution map `scalarSol`, Mittag-Leffler lower bounds, and backward-time flow `scalarSolFull`.
- `Papers/arxiv_2108_11715/ScalarAttractor.lean`: Section 2 scalar attraction (`scalar_proposition`,
  Proposition 2.3), pointwise Mittag-Leffler convergence (`scalar_pointwise_convergence_left`,
  `scalar_pointwise_convergence_right`, Proposition 2.4), heteroclinic orbits and boundary
  counterexample (`scalar_heteroclinic_left`, `scalar_heteroclinic_right`,
  `heteroclinic_boundary_counterexample`, Proposition 2.5), main scalar attractor theorem and
  estimate counterexample (`mainTheorem1`, `estimate1_counterexample`, Theorem 2.2), and Example 2.7
  (`example27_linear`, `example27_cubic`).
- `Papers/arxiv_2108_11715/TriangularAttractor.lean`: Section 3 inductive global well-posedness
  (`triangularSol`), uniform non-autonomous attraction and exact $t^{-\alpha}$ convergence rates,
  compact global attractor box (`triangularAttractor`), Theorem 3.1 (`mainTheorem2`), and Example
  3.2 literal disproof and repaired Figure 2 analysis (`example32_literal_not_dissipative`,
  `example32_repaired`).
- `Papers/arxiv_2108_11715/Bifurcations.lean`: Section 4 saddle-node bifurcation (Example 4.1:
  `saddleNode_no_global_sol_neg`, `saddleNode_no_global_sol_lt_neg_sqrt`,
  `saddleNode_finite_time_blowup`, `saddleNode_converges_of_gt_neg_sqrt`) and pitchfork bifurcation
  (Example 4.2: `pitchfork_neg`, `pitchfork_nonneg`).
- `Papers/arxiv_2108_11715/SemigroupAttractor.lean`: Section 5 Fréchet space
  `HalfLineCont d` ($\mathfrak{C} = C(\mathbb{R}^+, \mathbb{R}^d)$) and equivalence with uniform
  convergence on compacts and the compact-open topology, Caputo semigroup `caputoSemigroupOp`
  ($T_\tau$), evaluation at $0$ on constants (`caputoSemigroupOp_const_eval_zero`), steady-state
  invariance (`caputoSemigroupOp_constHalfLine_eq_self`), fixed-point attractor membership
  (`fixedPoint_mem_compactGlobalAttractor`), full-space obstruction in dimension $d \ge 1$
  (`not_isAsymptoticallyCompact_caputoSemigroupOp`,
  `not_exists_isCompactGlobalAttractor_caputoSemigroupOp`), Theorem 5.1 (`theorem_thmattr`), and
  non-vacuity witness (`theorem_thmattr_nonvacuous`).

## Paper-to-Lean Correspondence

| Paper Result (`AttractorFDE_Revision.tex`) | Lean Declaration (`Papers.arxiv_2108_11715.*`) |
| --- | --- |
| Remark 2.1, Eqs. (2.2)–(2.3) (`L170-179`) | `zeroSet_subset_Icc`, `exists_odd_enum_zeroSet` |
| Theorem 2.2 (`MainTheorem1`, `L187-197`) | `mainTheorem1` (plus `estimate1_counterexample`) |
| Proposition 2.3 (`Scalar_Proposition`, `L210-220`) | `scalar_pointwise_attracts_attractor`, `scalar_proposition` |
| Proposition 2.4 (`PoitwiseConvergence`, `L318-324`) | `scalar_pointwise_convergence_left`, `scalar_pointwise_convergence_right` |
| Proposition 2.5 (`Heteroclinic`, `L370-382`) | `scalar_heteroclinic_left`, `scalar_heteroclinic_right`, `heteroclinic_boundary_counterexample` |
| Example 2.7 (`L505-527`, Figure 1) | `example27_linear`, `example27_cubic` |
| Section 3 factorization (`L532-550`) | `triangular_h_ne_zero`, `isProductTriangular_norm`, `zeroSetVec_eq_pi` |
| Theorem 3.1 (`MainTheorem2`, `L551-564`) | `mainTheorem2` |
| Example 3.2 (`L567-584`, Figure 2) | `example32_literal_not_dissipative`, `example32_literal_zeroSet_fst`, `example32_repaired` |
| Example 4.1 (`Bifur_02`, `L608-631`) | `saddleNode_no_global_sol_neg`, `saddleNode_no_global_sol_lt_neg_sqrt`, `saddleNode_finite_time_blowup`, `saddleNode_converges_of_gt_neg_sqrt` |
| Example 4.2 (`Bifur_03`, `L632-650`) | `pitchfork_neg`, `pitchfork_nonneg` |
| Section 5 semigroup $T_\tau$ (`L663-678`, `L690-696`) | `HalfLineCont`, `halfLineCont_tendsto_iff_compactOpen`, `isContinuousSemigroup_caputoSemigroupOp`, `caputoSemigroupOp_const_eval_zero`, `caputoSemigroupOp_constHalfLine_eq_self`, `fixedPoint_mem_compactGlobalAttractor` |
| Theorem 5.1 (`thmattr`, `L683-689`, `L698`) | `theorem_thmattr`, `theorem_thmattr_nonvacuous`, `not_isAsymptoticallyCompact_caputoSemigroupOp`, `not_exists_isCompactGlobalAttractor_caputoSemigroupOp` |
