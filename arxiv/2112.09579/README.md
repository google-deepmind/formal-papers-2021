# Convergence Rates of Two-Time-Scale Gradient Descent-Ascent Dynamics for Solving Nonconvex Min-Max Problems (`arXiv:2112.09579v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Thinh T. Doan**, *"Convergence Rates of Two-Time-Scale Gradient
Descent-Ascent Dynamics for Solving Nonconvex Min-Max Problems"*, `arXiv:2112.09579v1` (posted
2021-12-17).

---

## Source & Attribution

* **Title**: *Convergence Rates of Two-Time-Scale Gradient Descent-Ascent Dynamics for Solving
  Nonconvex Min-Max Problems*
* **Author / Creator**: Thinh T. Doan (Bradley Department of Electrical and Computer Engineering,
  Virginia Tech, USA)
* **Copyright Notice**: Copyright © 2021 Thinh T. Doan (retained under Creative Commons Attribution
  4.0 International)
* **Source Preprint**: https://arxiv.org/abs/2112.09579 (`arXiv:2112.09579v1`, 2021-12-17)
* **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — summary:
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
* **Disclaimer of Warranties**: The source preprint is provided without warranties of any kind per
  Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of `CC BY 4.0`.
* **Adaptation / Modification Notice**: The Lean 4 modules in `Papers/arxiv_2112_09579.lean` and
  `Papers/arxiv_2112_09579/*.lean` together with `README.md` constitute an AI-generated
  formalization adapted from `arXiv:2112.09579v1`. This adaptation generalizes the
  finite-dimensional Euclidean setting $\mathbb{R}^m \times \mathbb{R}^n$ to complete real inner
  product spaces and incorporates the mathematical statement repairs documented under
  `## Formalization Notes` below.
* **Non-Endorsement Notice**: Nothing in this adaptation implies endorsement by the original author.

---

## Formalization Notes

During formalization of `arXiv:2112.09579v1`, five statement and proof discrepancies in the
compiled LaTeX source were identified and repaired (Case 1: each un-repaired claim is refuted on
`EuclideanSpace ℝ (Fin 2)` under the paper's standing hypotheses, and both the sharp repaired
statements and all downstream results are proved under standard Lean axioms):

1. **Envelope Gradient Lipschitz Constant in Lemma 1 (`two-sided-PL.tex:35–37`; invoked in `one-sided-PL.tex:15`, `arXiv:2112.09579v1`)**:
   - *Printed statement*: Under Assumptions 1–3 and the two-sided PŁ condition,
     $\Phi(x) = \max_y f(x, y)$ is differentiable and its gradient $\nabla_x f(x, y^\star(x))$ is
     Lipschitz continuous with constant $L_x + \frac{L_{xy}}{\mu_y}$.
   - *Mathematical divergence & counterexample*: Rescaling $y \mapsto c y$ ($c > 0$) multiplies
     $L_{xy}$ by $c$ and $\mu_y$ by $c^2$ while leaving $\Phi(x)$ unchanged, so the cross-coupling
     term scales as $L_{xy}^2 / \mu_y$ rather than $L_{xy} / \mu_y$. On `EuclideanSpace ℝ (Fin 2)`,
     `Papers.arxiv_2112_09579.exists_twoSidedPL_not_hasLipschitzGrad_printed_lemma1_fin_two` and
     `Papers.arxiv_2112_09579.exists_twoSidedPL_not_lipschitz_gradX_selection_printed_lemma1_fin_two`
     exhibit the smooth quadratic saddle
     $f(x, y) = \frac{1}{2}\|x\|^2 + 4\langle x, y\rangle - \frac{1}{2}\|y\|^2$ satisfying all
     standing hypotheses with $L_x = L_y = L_{xy} = 4$, $\mu_x = \mu_y = 1$, and global min-max
     $(0, 0)$, where $\Phi(x) = \frac{17}{2}\|x\|^2$ has exact gradient Lipschitz constant
     $17 \le 4 + 4^2 / 1 = 20$, refuting $4 + 4 / 1 = 8$ for both `gradient (primalMaxVal f)` and
     every fiberwise maximizer selection `x ↦ gradX f x (yStar x)`.
   - *Repaired statements & dependents*: `Papers.arxiv_2112_09579.hasLipschitzGrad_primalMaxVal_of_twoSidedPL`,
     `Papers.arxiv_2112_09579.hasLipschitzGrad_primalMaxVal_selection_of_twoSidedPL`, and
     `Papers.arxiv_2112_09579.oneSidedPL_hasLipschitzGrad_primalMaxVal` establish the sharp
     constant $L_x + L_{xy}^2 / \mu_y$ (alongside Danskin differentiability in
     `Papers.arxiv_2112_09579.hasGradientAt_primalMaxVal_of_twoSidedPL` and
     `Papers.arxiv_2112_09579.oneSidedPL_hasGradientAt_primalMaxVal`); Lemma 2 and Theorem 1 hold
     as stated because `analysis.tex:8–28` uses quadratic growth and cross-Lipschitzness directly.

2. **Slow Lyapunov Potential Baselines (`one-sided-PL.tex:17`, `strongly_concave.tex:13`, `strongly_convex.tex:14`, `arXiv:2112.09579v1`)**:
   - *Printed definitions*: Subsections 3.2 and 3.3 define $V_1(x, y) = f(x, y) - \min_{x, y} f(x, y)$,
     and Subsection 3.4 defines $V_2(x, y) = \max_{x, y} f(x, y) - f(x, y)$, asserting nonnegativity.
   - *Mathematical divergence & counterexamples*: Under Assumptions 1 and 4, joint lower
     boundedness of $f$ forces $\nabla_y f \equiv 0$
     (`Papers.arxiv_2112_09579.gradY_eq_zero_of_oneSidedPL_of_bddBelow_uncurry`), whereas
     `Papers.arxiv_2112_09579.exists_oneSidedPL_bddBelow_primalMaxVal_not_bddBelow_uncurry_fin_two`
     exhibits a coupled 2D quadratic saddle with finite minimax value and unbounded-below joint
     range. Under Assumption 5 on any nontrivial dual space $E_2$, `Function.uncurry f` is never
     bounded below (`Papers.arxiv_2112_09579.not_bddBelow_uncurry_of_stronglyConcaveY`); dually,
     under Assumption 6 on any nontrivial primal space $E_1$, `Function.uncurry f` is never bounded
     above (`Papers.arxiv_2112_09579.not_bddAbove_uncurry_of_stronglyConvexX`).
   - *Repaired formulation*: Referencing `oneSidedPLV1` and `stronglyConcaveV1` against
     `minimaxVal f` ($\inf_x \sup_y f(x, y)$) under `BddBelow (Set.range (primalMaxVal f))`, and
     referencing `stronglyConvexV2` against `maximinVal f` ($\sup_y \inf_x f(x, y)$) under
     `BddAbove (Set.range (dualMinVal f))`, preserves all trajectory derivatives while guaranteeing
     global nonnegativity of the coupled Lyapunov functions
     (`Papers.arxiv_2112_09579.oneSidedPLLyapunov_nonneg`,
     `Papers.arxiv_2112_09579.stronglyConcaveLyapunov_nonneg`,
     `Papers.arxiv_2112_09579.stronglyConvexLyapunov_nonneg`). Because a single initial point
     $(x_0, y_0)$ may satisfy $f(x_0, y_0) < \Phi^\star$ (or $f(x_0, y_0) > \Psi^\star$) while
     $V(x_0, y_0) \ge 0$, Theorems 3 and 4 use $\max(\cdot, 0)$ under the first radical and recover
     the un-guarded radical whenever $\Phi^\star \le f(x_0, y_0)$
     (`Papers.arxiv_2112_09579.stronglyConcave_sInf_jointGradNorm_le_of_minimaxVal_le`) or
     $f(x_0, y_0) \le \Psi^\star$
     (`Papers.arxiv_2112_09579.stronglyConvex_sInf_jointGradNorm_le_of_le_maximinVal`).

3. **Young-Parameter Alignment in Lemma 3 (`one-sided-PL.tex:26`; `analysis.tex:50–55`) and Regime Condition $\mu_y^2 \le 32 L_{xy}^2$ in Theorem 2 (`one-sided-PL.tex:37–49, 82`, `arXiv:2112.09579v1`)**:
   - *Mathematical divergence & counterexample*: Lemma 3 (`one-sided-PL.tex:26`) writes Young
     parameter $\eta = 1$ ($\frac{\alpha}{2}\|\nabla_x f\|^2 + \frac{L_{xy}^2 \alpha}{\mu_y} V_2$),
     whereas `analysis.tex:50–55` and `one-sided-PL.tex:57` use $\eta = 1/4$
     ($\frac{\alpha}{8}\|\nabla_x f\|^2 + \frac{4 L_{xy}^2 \alpha}{\mu_y} V_2$). Furthermore,
     Theorem 2 (`one-sided-PL.tex:82`) requires $\gamma = \frac{32 L_{xy}^2}{\mu_y^2} \ge 1$, i.e.,
     $\mu_y^2 \le 32 L_{xy}^2$, which is not included in Assumption 4.
     Without $\mu_y^2 \le 32 L_{xy}^2$,
     `Papers.arxiv_2112_09579.exists_oneSidedPL_printed_thm2_false_fin_two` refutes the printed
     bound at $T = 1$ on `EuclideanSpace ℝ (Fin 2)` (even with $0 < V_1(x_0, y_0)$ and genuine
     coupling).
   - *Repaired statements*: `Papers.arxiv_2112_09579.hasDerivAt_oneSidedPLV2_and_le_of_pos`
     establishes the general $\eta > 0$ family (specializing to both $\eta = 1$ in
     `hasDerivAt_oneSidedPLV2_and_le` and $\eta = 1/4$ in `hasDerivAt_oneSidedPLV2_and_le_quarter`);
     `Papers.arxiv_2112_09579.oneSidedPL_sInf_jointGradNorm_le_unconditional` proves an
     unconditional $O(T^{-1/2})$ rate for all $\mu_y, L_{xy} > 0$, and
     `Papers.arxiv_2112_09579.oneSidedPL_sInf_jointGradNorm_le` (with
     `oneSidedPL_sInf_jointGradNorm_gdad_le_eps`) proves the printed constant under
     $\mu_y^2 \le 32 L_{xy}^2$.

4. **First-Order Dissipation without Partial Hessians in Lemma 4 (`strongly_concave.tex:17–23`; `analysis.tex:66–75`) and Regime Condition $\mu_y^2 \le 8 L_{xy}^2$ in Theorem 3 (`strongly_concave.tex:34–46, 71–72`, `arXiv:2112.09579v1`)**:
   - *Mathematical divergence & counterexample*: The proof of Lemma 4 (`analysis.tex:67–75`)
     differentiates $\nabla_y f(x(t), y(t))$ using partial Hessians $\nabla_{yx} f$ and
     $\nabla_{yy} f \preceq -\mu_y I$ not guaranteed by $C^1$ block-Lipschitzness (Assumption 1).
     In addition, Theorem 3 (`strongly_concave.tex:71–72`)
     requires $\frac{4 L_{xy}^2}{\mu_y^2} \ge \frac{1}{2}$, i.e., $\mu_y^2 \le 8 L_{xy}^2$, omitted
     from Assumption 5 and Theorem 3; without it,
     `Papers.arxiv_2112_09579.exists_stronglyConcave_printed_thm3_false_fin_two` refutes the printed
     bound at $T = 1$ on `EuclideanSpace ℝ (Fin 2)` with $0 < V_1(x_0, y_0)$.
   - *Repaired statements*: `Papers.arxiv_2112_09579.eventually_stronglyConcaveV2_sub_le` proves
     the sharp right-hand difference-quotient dissipation bound from $C^1$ regularity alone (with
     classical derivative corollaries `deriv_stronglyConcaveV2_le_of_hasDerivAt` and
     `deriv_stronglyConcaveV2_le_of_contDiff`);
     `Papers.arxiv_2112_09579.stronglyConcave_sInf_jointGradNorm_le_unconditional` proves an
     unconditional $O(T^{-1/2})$ rate, and `Papers.arxiv_2112_09579.stronglyConcave_sInf_jointGradNorm_le`
     (with `stronglyConcave_sInf_jointGradNorm_gdad_le_eps`) proves the sharp bound under
     $\mu_y^2 \le 8 L_{xy}^2$.

5. **First-Order Dissipation in Lemma 5 (`strongly_convex.tex:17–23`; `analysis.tex:82–91`), Potential Index in Theorem 4 (`strongly_convex.tex:47, 86–88`), and Regime Condition $\mu_x^2 \le 8 L_{xy}^2$ in Theorem 4 (`strongly_convex.tex:37–49, 75`, `arXiv:2112.09579v1`)**:
   - *Mathematical divergence & counterexamples*: Like Subsection 4.3, Lemma 5 (`analysis.tex:82–91`)
     uses partial Hessians not guaranteed by Assumption 1. Moreover, in the rate equation of Theorem 4
     (`strongly_convex.tex:47, 86–88`), expanding $V(x(0), y(0)) = V_2(x(0), y(0)) + \frac{\gamma\beta}{\alpha} V_1(x(0), y(0))$
     writes $V_1(x(0), y(0))$ in place of $V_2(x(0), y(0))$ in the first numerator radical, causing
     the entire right-hand side to vanish whenever $\nabla_x f(x(0), y(0)) = 0$ even when
     $\nabla_y f(x(0), y(0)) \neq 0$, refuted under all standing hypotheses (including
     $\mu_x^2 \le 8 L_{xy}^2$) in
     `Papers.arxiv_2112_09579.exists_stronglyConvex_printed_thm4_v1_false_fin_two`. Finally,
     `strongly_convex.tex:75` also requires $\mu_x^2 \le 8 L_{xy}^2$, refuted without it even after
     restoring $V_2$ in
     `Papers.arxiv_2112_09579.exists_stronglyConvex_printed_thm4_regime_false_fin_two`.
   - *Repaired statements*: `Papers.arxiv_2112_09579.eventually_stronglyConvexV1_sub_le` (with
     `deriv_stronglyConvexV1_le_of_hasDerivAt` and `deriv_stronglyConvexV1_le_of_contDiff`) proves
     the $C^1$ dissipation bound;
     `Papers.arxiv_2112_09579.stronglyConvex_sInf_jointGradNorm_le_unconditional` proves an
     unconditional $O(T^{-1/2})$ rate; and
     `Papers.arxiv_2112_09579.stronglyConvex_sInf_jointGradNorm_le` (with
     `stronglyConvex_sInf_jointGradNorm_gdad_le_eps`) proves the sharp $V_2$-restored rate under
     $\mu_x^2 \le 8 L_{xy}^2$.

---

## Scope

* **Coverage**: Covers all mathematical content of `arXiv:2112.09579v1` (Sections 1–5 and Table 1:
  Assumptions 1–6, Definition 1, Lemmas 1–5, and Theorems 1–4).
* **Geometric and analytic generality**: All definitions, ODE flows, Lyapunov potentials, and
  convergence theorems are proved on arbitrary complete real inner product spaces $E_1$ and $E_2$
  equipped with the $\ell^2$ product metric `WithLp 2 (E₁ × E₂)`, specializing directly to
  $\mathbb{R}^m \times \mathbb{R}^n$. Every regime theorem is accompanied by a concrete, genuinely
  coupled two-dimensional non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` verifying joint
  consistency of all hypotheses.
* **Routine formalization conventions**: In Theorems 2–4, division by $\sqrt{T}$ is stated for
  strictly positive horizons $0 < T$ (avoiding real division-by-zero totalization at $T = 0$), and
  minimum gradient norms over compact intervals $[0, T]$ are stated both via `sInf` and via explicit
  attainment (`IsLeast` on `Set.Icc 0 T`). Statement discrepancies requiring mathematical repairs are
  documented with machine-checked counterexamples under `## Formalization Notes` above.

---

## Section-to-Module Mapping

| Compiled Source (`arXiv:2112.09579v1`) | Source Identifiers | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 1 (`intro.tex`) & Section 2 (`GDA.tex`): problem setup, two-time-scale GDAD flow, coupled Lyapunov framework, Assumptions 1–2 | `prob:minmax`, `alg:GDAD`, `def:Lyapunov_V`, `assump:Lipschitz_cont`, `assump:max` | `Papers/arxiv_2112_09579/GradientDescentAscent.lean` | `Papers.arxiv_2112_09579.gradX`, `Papers.arxiv_2112_09579.gradY`, `Papers.arxiv_2112_09579.jointGradNorm`, `Papers.arxiv_2112_09579.primalMaxVal`, `Papers.arxiv_2112_09579.minimaxVal`, `Papers.arxiv_2112_09579.dualMinVal`, `Papers.arxiv_2112_09579.maximinVal`, `Papers.arxiv_2112_09579.HasBlockLipschitzGrad`, `Papers.arxiv_2112_09579.HasNonemptyArgmax`, `Papers.arxiv_2112_09579.IsGlobalMinMax`, `Papers.arxiv_2112_09579.gdadState`, `Papers.arxiv_2112_09579.IsGDADTrajectory`, `Papers.arxiv_2112_09579.coupledLyapunov`, `Papers.arxiv_2112_09579.mul_integral_sq_le_of_eventually_sub_le` |
| Reusable Polyak–Łojasiewicz Danskin envelope theory (supporting Lemmas 1–3) | Supports `lem:Nouiehed_NEURIPS2019`, `two-sided-PL:lem:V12_dot`, `One_sided_PL:lem:V12_dot` | `PaperLib/Optimization/Minimax/PolyakLojasiewiczEnvelope.lean` | `Optimization.exists_isMax_and_quadratic_growth_of_max_pl_sSup`, `Optimization.exists_isMax_nearest_of_max_pl`, `Optimization.hasGradientAt_sSup_range_of_pl`, `Optimization.hasLipschitzGrad_sSup_range_of_pl`, `Optimization.plDanskinSharpness_fin2_witness` |
| Subsection 3.1 (`two-sided-PL.tex`), Subsection 4.1 (`analysis.tex`), & Table 1 Row 1 (`results.tex`): two-sided PŁ min-max dynamics, Assumption 3, Definition 1, Lemmas 1–2, Theorem 1 | `def:two-sided-PL`, `eq:QG`, `assump:global_minmax`, `lem:Nouiehed_NEURIPS2019`, `two-sided-PL:lem:V12_dot`, `def:condition_number`, `thm:PL`, `table:comparison` | `Papers/arxiv_2112_09579/TwoSidedPL.lean` | `Papers.arxiv_2112_09579.SatisfiesTwoSidedPL`, `Papers.arxiv_2112_09579.twoSidedPL_exists_nearest_argmax_quadratic_growth`, `Papers.arxiv_2112_09579.hasGradientAt_primalMaxVal_of_twoSidedPL`, `Papers.arxiv_2112_09579.hasLipschitzGrad_primalMaxVal_of_twoSidedPL`, `Papers.arxiv_2112_09579.hasDerivAt_twoSidedPLV1_and_le`, `Papers.arxiv_2112_09579.hasDerivAt_twoSidedPLV2_and_le`, `Papers.arxiv_2112_09579.twoSidedPL_lyapunov_exp_decay_of_isGDADTrajectory`, `Papers.arxiv_2112_09579.twoSidedPL_lyapunov_gdad_exp_decay`, `Papers.arxiv_2112_09579.twoSidedPL_infDist_argminSet_sq_exp_decay`, `Papers.arxiv_2112_09579.twoSidedPL_infDist_argmaxSet_sq_exp_decay`, `Papers.arxiv_2112_09579.twoSidedPL_lyapunov_gdad_le_eps`, `Papers.arxiv_2112_09579.exists_nonconvex_nonconcave_twoSidedPL_witness_fin_two` |
| Subsection 3.2 (`one-sided-PL.tex`), Subsection 4.2 (`analysis.tex`), & Table 1 Row 2 (`results.tex`): nonconvex–one-sided PŁ dynamics, Assumption 4, Lemma 3, Theorem 2 | `assump:one-sided-PL`, `One_sided_PL:Lyapunov_V1`, `One_sided_PL:lem:V12_dot`, `one_sided_PL:thm`, `table:comparison` | `Papers/arxiv_2112_09579/OneSidedPL.lean` | `Papers.arxiv_2112_09579.SatisfiesOneSidedPL`, `Papers.arxiv_2112_09579.oneSidedPLLyapunov_nonneg`, `Papers.arxiv_2112_09579.hasDerivAt_oneSidedPLV1`, `Papers.arxiv_2112_09579.hasDerivAt_oneSidedPLV2_and_le_of_pos`, `Papers.arxiv_2112_09579.deriv_oneSidedPLV2_le_quarter`, `Papers.arxiv_2112_09579.oneSidedPL_sInf_jointGradNorm_le_unconditional`, `Papers.arxiv_2112_09579.oneSidedPL_sInf_jointGradNorm_le`, `Papers.arxiv_2112_09579.oneSidedPL_sInf_jointGradNorm_gdad_le_eps`, `Papers.arxiv_2112_09579.exists_nonconvex_nonconcave_oneSidedPL_witness_fin_two` |
| Subsection 3.3 (`strongly_concave.tex`), Subsection 4.3 (`analysis.tex`), & Table 1 Row 3 (`results.tex`): nonconvex–strongly concave dynamics, Assumption 5, Lemma 4, Theorem 3 | `assump:stronglyconcave`, `stronglyconcave:Lyapunov:V1`, `stronglyconcave:lem:V12_dot`, `stronglyconcave:thm`, `table:comparison` | `Papers/arxiv_2112_09579/StronglyConcave.lean` | `Papers.arxiv_2112_09579.SatisfiesStronglyConcaveY`, `Papers.arxiv_2112_09579.stronglyConcaveLyapunov_nonneg`, `Papers.arxiv_2112_09579.hasDerivAt_stronglyConcaveV1`, `Papers.arxiv_2112_09579.eventually_stronglyConcaveV2_sub_le`, `Papers.arxiv_2112_09579.deriv_stronglyConcaveV2_le_of_contDiff`, `Papers.arxiv_2112_09579.stronglyConcave_sInf_jointGradNorm_le_unconditional`, `Papers.arxiv_2112_09579.stronglyConcave_sInf_jointGradNorm_le`, `Papers.arxiv_2112_09579.stronglyConcave_sInf_jointGradNorm_gdad_le_eps`, `Papers.arxiv_2112_09579.exists_nonconvex_stronglyConcave_witness_fin_two` |
| Subsection 3.4 (`strongly_convex.tex`), Subsection 4.4 (`analysis.tex`), & Table 1 Row 4 (`results.tex`): strongly convex–nonconcave dynamics, Assumption 6, Lemma 5, Theorem 4 | `assump:stronglyconvex`, `stronglyconvex:Lyapunov:V2`, `stronglyconvex:lem:V12_dot`, `stronglyconvex:thm`, `table:comparison` | `Papers/arxiv_2112_09579/StronglyConvex.lean` | `Papers.arxiv_2112_09579.SatisfiesStronglyConvexX`, `Papers.arxiv_2112_09579.satisfiesStronglyConcaveY_swap_neg`, `Papers.arxiv_2112_09579.stronglyConvexLyapunov_nonneg`, `Papers.arxiv_2112_09579.eventually_stronglyConvexV1_sub_le`, `Papers.arxiv_2112_09579.deriv_stronglyConvexV1_le_of_contDiff`, `Papers.arxiv_2112_09579.hasDerivAt_stronglyConvexV2`, `Papers.arxiv_2112_09579.stronglyConvex_sInf_jointGradNorm_le_unconditional`, `Papers.arxiv_2112_09579.stronglyConvex_sInf_jointGradNorm_le`, `Papers.arxiv_2112_09579.stronglyConvex_sInf_jointGradNorm_gdad_le_eps`, `Papers.arxiv_2112_09579.exists_stronglyConvex_nonconcave_witness_fin_two` |
| Paper umbrella | Full `arXiv:2112.09579v1` | `Papers/arxiv_2112_09579.lean` | Re-exports all five paper modules |

---

## Mathematical Highlights

1. **Global Continuous-Time GDAD Flow on Hilbert Spaces (`GradientDescentAscent.lean`)**:
   Under block-Lipschitz partial gradients (`HasBlockLipschitzGrad Lx Ly Lxy f`), the joint vector
   field `gdadVectorField f α β = (-α ∇_x f, β ∇_y f)` is globally Lipschitz on
   `WithLp 2 (E₁ × E₂)`, generating a unique global $C^1$ trajectory `(gdadX, gdadY)` from every
   initial state `(x₀, y₀)` (`HasBlockLipschitzGrad.isGDADTrajectory_gdad`,
   `HasBlockLipschitzGrad.eq_gdad_of_isGDADTrajectory`).
2. **Exponential Convergence under Two-Sided Polyak–Łojasiewicz Conditions (`TwoSidedPL.lean`)**:
   With condition number $\kappa = L_{xy} / \min\{\mu_x, \mu_y\} \ge 1$ and step sizes
   $\gamma = L_{xy}^2 / \mu_y^2$, $\alpha = \mu^2 / (10 \mu_x L_{xy}^2)$, and
   $\beta = \mu^2 / (\mu_x \mu_y^2)$, the coupled Lyapunov potential contracts exponentially:
   $$V(x(t), y(t)) \le e^{-t / (20\kappa^2)} V(x(0), y(0)) \quad \forall t \ge 0,$$
   along with exponential decay of primal suboptimality and squared metric distances to the
   optimal solution sets (`twoSidedPL_lyapunov_gdad_exp_decay`,
   `twoSidedPL_infDist_argminSet_sq_exp_decay`, `twoSidedPL_infDist_argmaxSet_sq_exp_decay`),
   reaching accuracy $\varepsilon > 0$ in time $O(\kappa^2 \log(1 / \varepsilon))$
   (`twoSidedPL_lyapunov_gdad_le_eps`).
3. **Sublinear $O(T^{-1/2})$ Stationarity Rates without $C^2$ Hessians (`OneSidedPL.lean`,
   `StronglyConcave.lean`, `StronglyConvex.lean`)**:
   For one-sided PŁ, nonconvex–strongly concave, and strongly convex–nonconcave objectives, the
   coupled singular-perturbation Lyapunov potentials yield both unconditional $O(T^{-1/2})$
   stationarity bounds for arbitrary positive parameters and the sharp $O(L_{xy} T^{-1/2})$ /
   $O(L_{xy}^2 \varepsilon^{-2})$ bounds under the explicit step-size compatibility regimes
   documented under `## Formalization Notes` above. In the strongly concave and strongly convex settings,
   trajectory dissipation of the squared partial-gradient norm is established directly from
   first-order block-Lipschitzness and one-sided strong concavity/convexity via right-hand
   difference quotients (`eventually_stronglyConcaveV2_sub_le`,
   `eventually_stronglyConvexV1_sub_le`), avoiding any unassumed second-order Hessian regularity
   while also specializing to classical `deriv` bounds under $C^2$ regularity
   (`deriv_stronglyConcaveV2_le_of_contDiff`, `deriv_stronglyConvexV1_le_of_contDiff`).

---

## Verification

From the repository root, build, lint, and check module-system isolation with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2112_09579
```
