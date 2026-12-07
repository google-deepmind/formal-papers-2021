# Social Shaping of Competitive Equilibriums for Resilient Multi-Agent Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2103.12911v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2103_12911`.

## Formalization Notes

This document records minor statement discrepancies identified while formalizing
Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and Guodong Shi,
*"Social Shaping of Competitive Equilibriums for Resilient Multi-Agent Systems"*
(`arXiv:2103.12911v1`, 2021-03-23, `Resilient_Networks.tex`). Each item cites the exact location in
`arXiv:2103.12911v1`, pairs the literal boundary case with a self-contained Lean 4 counterexample
satisfying the standing assumptions of the section, and states the sharp amended theorem proved in
the formalization.

---

### 1. Positive Aggregate Supply (`0 < ∑ i, a i`) in Theorem 1(ii) and Theorem 2(ii)

- **Source location (`arXiv:2103.12911v1`)**: Section 2.1, Theorem 1(ii) (``,
  `Resilient_Networks.tex`, lines 161–168 and proof lines 186–203); Section 2.2, Theorem 2(ii)
  (``, `Resilient_Networks.tex`, lines 269–277 and proof lines 298–305).
- **Observation**: Theorem 1(ii) and Theorem 2(ii) assume only that each $f_i: \mathbb{R}^{\ge 0}
  \to \mathbb{R}$ is concave, without requiring strictly positive aggregate network supply
  $\sum_{i=1}^n a_i > 0$ (contrast Assumption 2(iv) in Section 4). In the proof of Theorem 1(ii)
  (lines 186, 197) and Theorem 2(ii) (line 298), strong duality with dual attainment
  ($\lambda^\ast \in \arg\max_{\lambda \in \mathbb{R}} L^\ast(\lambda)$) is invoked over the
  non-open domain $\mathbb{R}^{\ge 0}$. When $\sum_{i=1}^n a_i = 0$ — either with $a = (0, 0)$ or
  with nonzero balanced endowments $a = (1, -1)$ — the feasible consumption set collapses to
  $\mathbf{x}^\star = \mathbf{0}$. For concave Inada utilities such as $f_i(x_i) = \sqrt{x_i}$ with
  infinite right-hand derivative at $0$, the duality gap is zero ($\sup_\lambda L^\ast(\lambda) =
  0 = p^\ast$), yet no finite price $\lambda^\ast \in \mathbb{R}$ attains the dual optimum or
  supports $\mathbf{x}^\star = \mathbf{0}$ as a competitive equilibrium.
- **Lean counterexamples**:
  - `Papers.arxiv_2103_12911.sqrt_zeroSupply_load_counterexample` and
    `Papers.arxiv_2103_12911.sqrt_nonzeroBalanced_load_counterexample`
    (`Papers/arxiv_2103_12911/StaticExamples.lean`): on `Fin 2` with concave utility
    `Real.sqrt` (`Papers.arxiv_2103_12911.concaveOn_Ici_sqrt`), `x = 0` is a social welfare
    equilibrium for both `a = 0` and `a = ![1, -1]`, while no `lam : ℝ` yields a competitive
    equilibrium.
  - `Papers.arxiv_2103_12911.sqrt_zeroSupply_trade_counterexample` and
    `Papers.arxiv_2103_12911.sqrt_nonzeroBalanced_trade_counterexample`
    (`Papers/arxiv_2103_12911/StaticExamples.lean`): the corresponding MAS-SALTD disproofs at
    `(x = 0, e = a)`.
- **Amended statements**:
  - `Papers.arxiv_2103_12911.exists_staticLoadCompetitiveEquilibrium_of_socialWelfare` and
    `Papers.arxiv_2103_12911.exists_staticTradeCompetitiveEquilibrium_of_socialWelfare`
    (`Papers/arxiv_2103_12911/StaticEquilibrium.lean`) prove Theorem 1(ii) and Theorem 2(ii) for
    arbitrary concave utilities on `[0, ∞)` (without continuity or smoothness hypotheses) whenever
    `0 < ∑ i, a i`.
  - `Papers.arxiv_2103_12911.exists_staticLoadCompetitiveEquilibrium_of_socialWelfare_of_rightSlopeBounded`
    and
    `Papers.arxiv_2103_12911.exists_staticTradeCompetitiveEquilibrium_of_socialWelfare_of_rightSlopeBounded`
    additionally cover the boundary case `∑ i, a i = 0` whenever each `f i` has bounded right
    difference quotients at `0`.

---

### 2. Strict Curvature (`0 < b i`) and Positive Aggregate Capacity (`0 < ∑ i, a i`) in Assumption 1 and Theorem 3(i)–(ii)

- **Source location (`arXiv:2103.12911v1`)**: Section 3.1, Assumption 1 (`Resilient_Networks.tex`,
  line 341); Section 3.2, equation `` (lines 355–358) and Theorem 3(i)–(ii)
  (``, lines 362–368 and proof lines 376–409).
- **Observation**:
  1. Assumption 1 (line 341) allows $b_i \in \mathbb{R}^{\ge 0}$ (including $b_i = 0$), and
     `` (line 356) writes $(k_{\min}, k_{\max}, b_{\min}, b_{\max}) \in
     \mathbb{R}_{\ge 0}^4$ while dividing by $b_{\min}$ and $b_{\max}$. However, the proof of
     Theorem 3(i) (line 376) relies on strict concavity of $f_i(x_i) = -\frac{1}{2} b_i x_i^2 +
     k_i x_i$ and divides by $b_i$ (line 389). When $b_i = 0$, $f_i$ is linear and competitive
     equilibrium allocations need not be unique.
  2. When aggregate network capacity satisfies $C = \sum_{i=1}^n a_i = 0$, even with strictly
     positive parameters $b_i = 4 > 0$, $k_i = 40 > 0$, and $(40, 40, 4, 4) \in \mathscr{S}_\ast$
     for $\lambda^\dag = 42$, the unique optimal allocation $\mathbf{x}^\ast = \mathbf{0}$ lies on
     the boundary $x_i^\ast = 0$ for every agent, so every price $\lambda^\ast \ge 40$ (including
     $\lambda^\ast = 50 > 42 = \lambda^\dag$) forms a competitive equilibrium. (Note also a minor
     display sign reversal $\frac{n k_{\min}}{b_{\max}} \le C$ on line 403 of the proof text where
     `` on line 356 has the intended inequality $\frac{n k_{\min}}{b_{\max}} \ge C$.)
- **Lean counterexamples**:
  - `Papers.arxiv_2103_12911.not_unique_quadraticAllocation_of_zero_curvature`
    (`Papers/arxiv_2103_12911/ShapingExamples.lean`): on `Fin 2` with `a = 1` (`C = 2 > 0`),
    `b = 0`, and `k = 1`, both `![0, 2]` and `![2, 0]` form competitive equilibria at `lam = 1`.
  - `Papers.arxiv_2103_12911.not_unique_and_not_resilient_quadraticPrice_of_zero_capacity`
    (`Papers/arxiv_2103_12911/ShapingExamples.lean`): on `Fin 2` (for both `a = ![1, -1]` and
    `a = 0`, so `C = 0`), with `b = 4`, `k = 40`, and
    `(40, 40, 4, 4) ∈ shapingParameterSet 2 0 42`, both `(40, 0)` and `(50, 0)` are competitive
    equilibria, violating both price uniqueness and `lam ≤ 42`.
- **Amended statements**:
  - `Papers.arxiv_2103_12911.shapingParameterSet` (`Papers/arxiv_2103_12911/SocialShaping.lean`)
    makes denominator positivity `0 < bMin ∧ 0 < bMax` explicit.
  - `Papers.arxiv_2103_12911.existsUnique_quadraticCompetitiveEquilibrium` proves existence and
    uniqueness of `(lam, x)` whenever `0 < ∑ i, a i` and `∀ i, 0 < b i`.
  - `Papers.arxiv_2103_12911.quadraticEquilibriumPrice_bounds_of_mem_shapingParameterSet` and
    `Papers.arxiv_2103_12911.isSociallyResilientEquilibrium_of_mem_shapingParameterSet` prove
    `0 ≤ lam ≤ lamDag` whenever `0 < ∑ i, a i` and
    `(kMin, kMax, bMin, bMax) ∈ shapingParameterSet`.

---

### 3. Partial-Order Direction in Theorem 3(iii)

- **Source location (`arXiv:2103.12911v1`)**: Section 3.2, Theorem 3(iii) (``,
  `Resilient_Networks.tex`, lines 369–374 vs proof lines 411–418).
- **Observation**: With $\mathbf{l} \preceq \mathbf{l}'$ defined componentwise as $l_i \le l_i'$
  (line 352), the statement of Theorem 3(iii) (lines 371–374) writes
  $\mathcal{F}(\mathbf{k}, \mathbf{b}) \le \mathcal{F}(\mathbf{k}', \mathbf{b})$ *"for all socially
  admissible $\mathbf{k}' \preceq \mathbf{k}$"*, whereas the proof of Theorem 3(iii) (lines 415–418)
  states and verifies $\mathcal{F}(\mathbf{k}, \mathbf{b}) \le \mathcal{F}(\mathbf{k}', \mathbf{b})$
  *"for all socially admissible $\mathbf{k} \preceq \mathbf{k}'$"*. Because
  $\mathcal{F}(\mathbf{k}, \mathbf{b}) = (\sum_i k_i / b_i - C) / (\sum_i 1 / b_i)$ has positive
  coefficients $1 / b_i > 0$, $\mathcal{F}(\cdot, \mathbf{b})$ is order-preserving rather than
  order-reversing.
- **Lean counterexample**:
  - `Papers.arxiv_2103_12911.example3_refutes_transposed_antitonicity`
    (`Papers/arxiv_2103_12911/ShapingExamples.lean`): in the three-agent setting of Example 3
    (`C = 18`, `lamDag = 42`, `(40, 50, 4, 6) ∈ shapingParameterSet 3 18 42`, `b = ![4, 5, 6]`),
    taking `k' = ![40, 40, 40] ≤ k = ![50, 50, 50]` yields equilibrium prices `400 / 37` and
    `770 / 37`, so `¬ (quadraticEquilibriumPrice a k b ≤ quadraticEquilibriumPrice a k' b)`.
- **Amended statements**:
  - `Papers.arxiv_2103_12911.quadraticEquilibriumPrice_mono_of_mem_shapingParameterSet` (on
    `shapingParameterSet`) and `Papers.arxiv_2103_12911.quadraticEquilibriumPrice_mono` (for
    general `0 < ∑ i, a i` and `∀ i, 0 < b i`) prove order-preserving monotonicity under
    `k ≤ k'`.

---

### 4. Initial Time Step `t = 0` and Sublevel-Set Nonemptiness in Assumption 2 and Theorem 4(ii)

- **Source location (`arXiv:2103.12911v1`)**: Section 4.2, Assumption 2(iii)–(iv) and Theorem 4(ii)
  (``, `Resilient_Networks.tex`, lines 482, 490–496, and proof lines 534–538).
- **Observation**:
  1. Assumption 2(iv) (line 482) states $\sum_{i=1}^n a_i(t) > 0$ for $t = 1, \dots, T - 1$,
     omitting $t = 0$, whereas the resource-trading constraints in Definitions 5 and 6 (lines 453,
     458, 469–470) and the Slater argument in the proof of Theorem 4(ii) (lines 520–536) apply to
     all steps $t = 0, \dots, T - 1$. If $\sum_{i=1}^n a_i(0) = 0$, Slater's condition can fail at
     $t = 0$ even for smooth linear utilities and quadratic resource costs $h_i(u) = \|u\|^2$.
  2. Assumption 2(iii) (line 482) states that $h_i$ is nonnegative and convex and that
     $\{\mathbf{z} \in \mathbb{R}^m \mid h_i(\mathbf{z}) < b\}$ is a bounded open set for every
     $b > 0$, without explicitly requiring that set to be nonempty (equivalently
     $\inf_{\mathbf{z}} h_i(\mathbf{z}) = 0$, as in Example 4 where $h_i(\mathbf{0}) = 0$). Since
     the empty set is bounded and open in $\mathbb{R}^m$, positively shifted costs such as
     $h_i(u) = u^2 + 10$ satisfy the literal wording while violating strict feasibility when
     $\sum_{i=1}^n a_i(t) = 10 n$.
- **Lean counterexamples**:
  - `Papers.arxiv_2103_12911.not_exists_dynamicCompetitiveEquilibrium_zero_initial_supply`
    (`Papers/arxiv_2103_12911/DynamicExamples.lean`): on `Fin 2` with `m = 1`, `T = 2`,
    `h i z = (z 0) ^ 2`, `a i 0 = 0`, and `a i 1 = 1` (so `∑ i, a i t = 2 > 0` for all
    `t ∈ {1, ..., T - 1}`), a dynamic social welfare equilibrium exists, yet no price vector
    `lam : Fin 2 → ℝ` supports it as a dynamic competitive equilibrium.
  - `Papers.arxiv_2103_12911.not_exists_dynamicCompetitiveEquilibrium_shifted_cost`
    (`Papers/arxiv_2103_12911/DynamicExamples.lean`): on `Fin 2` with `m = 1`, `T = 1`,
    `h i z = (z 0) ^ 2 + 10`, and `a i t = 10` (`∑ i, a i t = 20 > 0` for all `t : Fin 1`),
    `(0, 0)` is a dynamic social welfare equilibrium with no supporting competitive price vector.
- **Amended statements**:
  - `Papers.arxiv_2103_12911.exists_dynamicCompetitiveEquilibrium_of_socialWelfare`,
    `Papers.arxiv_2103_12911.exists_dynamicSocialWelfareEquilibrium`, and
    `Papers.arxiv_2103_12911.exists_dynamicCompetitiveEquilibrium`
    (`Papers/arxiv_2103_12911/DynamicEquilibrium.lean`) prove dynamic equilibrium existence and
    coincidence under `∀ t : Fin T, 0 < ∑ i, a i t` and
    `∀ i, ∀ b > 0, {z | h i z < b}.Nonempty`
    (`Papers.arxiv_2103_12911.isOpen_sublevel_of_convexOn` also proves openness of
    `{z | h i z < b}` automatically from convexity on `ℝ^m`).

## Source & Attribution

- **Title**: *Social Shaping of Competitive Equilibriums for Resilient Multi-Agent Systems*
- **Author(s)**: Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and Guodong Shi
- **Source**: https://arxiv.org/abs/2103.12911 (`arXiv:2103.12911v1`, submitted 2021-03-23)
- **Copyright**: Copyright © 2021 Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and
  Guodong Shi, retained under the source license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties of
  any kind, as set forth in Section 5 of the CC BY 4.0 license.
- **Modifications**: These Lean 4 modules (`Papers/arxiv_2103_12911.lean` and
  `Papers/arxiv_2103_12911/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2103.12911v1`; no endorsement by the original
  authors is implied.

## Scope & Overview

This formalization covers all definitions, theorems, propositions, and numerical benchmark models in
Sections 2–5 of `arXiv:2103.12911v1` under standard Lean axioms (with no external megatheorem
axioms or unproven conjecture hypotheses):

1. **Static Decentralized Resource Allocation (Section 2)**:
   - **MAS-SALD (Definitions 1–2, Theorem 1, Proposition 1)**: agents choose nonnegative consumption
     loads $x_i \ge 0$ and clear surpluses/shortfalls $a_i - x_i$ at a uniform network price
     $\lambda^\ast \in \mathbb{R}$. Competitive and social welfare equilibria coincide for general
     (possibly nonsmooth) concave utilities on $[0, \infty)$ under positive aggregate supply
     $\sum_i a_i > 0$ (proven directly via secant-slope separation), and $\lambda^\ast \ge 0$
     whenever at least one agent has a nondecreasing utility function.
   - **MAS-SALTD (Definitions 3–4, Theorem 2, Proposition 2)**: agents jointly choose loads
     $x_i \ge 0$ and trades $e_i \in \mathbb{R}$ subject to $x_i + e_i \le a_i$ and
     $\sum_i e_i = 0$. Competitive and social welfare equilibria continue to coincide under
     $\sum_i a_i > 0$, and every competitive equilibrium price satisfies $\lambda^\ast \ge 0$.
2. **Social Shaping of Quadratic Equilibria (Section 3)**:
   - **Quadratic Utilities & Shaping Set (Assumption 1, Theorem 3)**: for strictly concave quadratic
     utilities $f_i(x_i) = -\frac{1}{2} b_i x_i^2 + k_i x_i$ ($b_i > 0$) and positive aggregate
     capacity $C = \sum_i a_i > 0$, the competitive equilibrium $(\lambda^\ast, \mathbf{x}^\ast)$
     exists and is unique, inducing the price functional
     $\mathcal{F}(\mathbf{k}, \mathbf{b}) = \lambda^\ast$. Whenever
     $(k_{\min}, k_{\max}, b_{\min}, b_{\max}) \in \mathscr{S}_\ast$, every socially admissible
     utility profile attains the closed-form interior price
     $\lambda^\ast = (\sum_i k_i / b_i - C) / (\sum_i 1 / b_i) \in [0, \lambda^\dag]$, and
     $\mathcal{F}(\cdot, \mathbf{b})$ is order-preserving with respect to componentwise dominance
     $\mathbf{k} \preceq \mathbf{k}'$. Under MAS-SALTD, the unique quadratic equilibrium price is
     $\max(0, \mathcal{F}(\mathbf{k}, \mathbf{b}))$, which is antitone in capacity $C$.
3. **Dynamic Optimal-Control Resource Allocation (Section 4)**:
   - **MAS-DALTD (Definitions 5–6, Assumption 2, Theorem 4)**: agents evolve under discrete-time
     linear state equations $\mathbf{y}_i(t+1) = \mathbf{A}_i \mathbf{y}_i(t) +
     \mathbf{B}_i \mathbf{u}_i(t)$ (`Matrix.controlTrajectory`) with concave stage and terminal
     utilities and convex resource requirements $h_i(\mathbf{u}_i(t))$. Dynamic competitive and
     social welfare equilibria both exist (by Weierstrass compactness) and coincide (via geometric
     Hahn–Banach hyperplane separation under Slater strict feasibility).
4. **Concrete Multi-Agent Benchmarks (Section 5, Examples 1–4)**:
   - **Example 1**: exact rational equilibrium verification for the four-agent nonsmooth
     piecewise-linear utility family $f_i(x_i) = \min(k_i x_i, \beta_i)$ at $\lambda^\ast = 20$
     (within $10^{-3}$ of the rounded decimals reported in Section 5.1), together with monotonicity
     witnessing Proposition 1.
   - **Example 2**: four-agent quadratic benchmark confirming negative MAS-SALD prices at high
     capacity ($C = 30$) versus zero/nonnegative MAS-SALTD prices, strict valuation monotonicity
     between `(PM.1)` and `(PM.2)`, and antitone dependence on capacity $C$ for both MAS-SALD and
     MAS-SALTD.
   - **Example 3**: three-agent quadratic shaping configuration $(40, 50, 4, 6) \in
     \mathscr{S}_\ast$ at $C = 18$ and $\lambda^\dag = 42$, establishing $0 \le \lambda^\ast \le
     770 / 37 < 21 \le 42$ across $[40, 50]^3$ at $\mathbf{b} = (4, 5, 6)$ and $0 \le
     \lambda^\ast \le 24 \le 42$ across $b_i \in [4, 6]$.
   - **Example 4**: three-agent two-dimensional 30-step linear-quadratic dynamic system verifying
     all hypotheses of Theorem 4 and establishing existence of coinciding dynamic social welfare
     and competitive equilibria with nonnegative prices.
   - *Note on numerical plots*: The four CVXPY simulation plot images referenced in Section 5
     (`figs/sald_saltd_price.png`, `figs/k_contour.png`, `figs/b_contour.png`,
     `figs/dynamic_swe_ce_lines.png`, `figs/dynamic_optimal_price_line.png`) are absent from the
     arXiv source archive; all mathematical claims illustrated by those plots are formally proved
     analytically in Lean.

Four minor statement discrepancies in `arXiv:2103.12911v1` (Slater supply positivity at
$\sum_i a_i > 0$, strict curvature $b_i > 0$ in Assumption 1, the transposed $\mathbf{k}' \preceq
\mathbf{k}$ inequality in the statement of Theorem 3(iii), and initial step $t = 0$ plus nonempty
sublevel sets in Assumption 2) are documented with self-contained counterexamples in
[Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section | Lean Module | Principal Declarations (`Papers.arxiv_2103_12911.*`) |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2103_12911.lean` (`Papers.arxiv_2103_12911`) | Re-exports all six paper modules |
| Section 2 (Defs 1–4, Thms 1–2, Props 1–2) | `Papers/arxiv_2103_12911/StaticEquilibrium.lean` | `IsStaticLoadCompetitiveEquilibrium`, `IsStaticLoadSocialWelfareEquilibrium`, `exists_staticLoadCompetitiveEquilibrium_iff_socialWelfare`, `nonneg_price_of_staticLoadCompetitiveEquilibrium_of_monotoneOn`, `IsStaticTradeCompetitiveEquilibrium`, `IsStaticTradeSocialWelfareEquilibrium`, `exists_staticTradeCompetitiveEquilibrium_iff_socialWelfare`, `nonneg_price_of_staticTradeCompetitiveEquilibrium` |
| Section 2 formalization notes & Section 5.1 (Example 1) | `Papers/arxiv_2103_12911/StaticExamples.lean` | `sqrt_zeroSupply_load_counterexample`, `sqrt_nonzeroBalanced_load_counterexample`, `sqrt_zeroSupply_trade_counterexample`, `sqrt_nonzeroBalanced_trade_counterexample`, `monotoneOn_example1Utility`, `isStaticLoadCompetitiveEquilibrium_example1`, `isStaticTradeCompetitiveEquilibrium_example1`, `example1_decimal_approximations` |
| Section 3 (Assumption 1, Thm 3) | `Papers/arxiv_2103_12911/SocialShaping.lean` | `quadraticUtility`, `IsSociallyAdmissible`, `IsSociallyResilientEquilibrium`, `shapingParameterSet`, `existsUnique_quadraticCompetitiveEquilibrium`, `quadraticEquilibriumPrice`, `isSociallyResilientEquilibrium_of_mem_shapingParameterSet`, `quadraticEquilibriumPrice_mono`, `quadraticEquilibriumPrice_mono_of_mem_shapingParameterSet`, `quadraticEquilibriumPrice_anti_supply`, `price_eq_max_zero_of_staticTradeCompetitiveEquilibrium_quadratic`, `max_zero_quadraticEquilibriumPrice_anti_supply` |
| Section 3 formalization notes & Section 5.1 (Examples 2–3) | `Papers/arxiv_2103_12911/ShapingExamples.lean` | `not_unique_quadraticAllocation_of_zero_curvature`, `not_unique_and_not_resilient_quadraticPrice_of_zero_capacity`, `example3_refutes_transposed_antitonicity`, `quadraticEquilibriumPrice_example2_neg`, `staticTradeCompetitiveEquilibrium_example2_price_zero`, `quadraticEquilibriumPrice_example2_anti_supply`, `example3_mem_shapingParameterSet`, `quadraticEquilibriumPrice_example3_bounds` |
| Section 4 (Defs 5–6, Assumption 2, Thm 4) | `Papers/arxiv_2103_12911/DynamicEquilibrium.lean` | `dynamicStateTrajectory`, `IsDynamicCompetitiveEquilibrium`, `IsDynamicSocialWelfareEquilibrium`, `nonneg_price_of_dynamicCompetitiveEquilibrium`, `exists_dynamicCompetitiveEquilibrium_iff_socialWelfare`, `exists_dynamicSocialWelfareEquilibrium`, `exists_dynamicCompetitiveEquilibrium` |
| Section 4 formalization notes & Section 5.2 (Example 4) | `Papers/arxiv_2103_12911/DynamicExamples.lean` | `not_exists_dynamicCompetitiveEquilibrium_zero_initial_supply`, `not_exists_dynamicCompetitiveEquilibrium_shifted_cost`, `exists_example4_dynamicCompetitiveEquilibrium` |
