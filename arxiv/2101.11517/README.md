# Formalization of `arXiv:2101.11517`: Investigating Bi-Level Optimization for Learning and Vision from a Unified Perspective: A Survey and Beyond

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section VIII-B, Property (1) & Theorem 1 (`Clean.tex` lines 1556–1598)**:
   Property (1) states a disjunction between uniform lower-level function-value suboptimality
   $\sup_{x \in \mathcal{X}} (f(x, y_T(x)) - \psi(x)) \to 0$ (`HasUniformLLValueApprox`) and
   uniform partial-gradient norm decay
   $\sup_{x \in \mathcal{X}} \lVert \partial_y f(x, y_T(x)) \rVert \to 0$
   (`HasUniformLLGradApprox`). While Theorem 1 holds unconditionally under the value-suboptimality
   branch (`convergence_global_min_of_valueApprox` and `convergence_local_min_of_valueApprox` in
   `Convergence.lean`), the gradient-norm alternative alone does not imply Step 2 of Theorem 1
   (cascading to Steps 4–5, whereas Step 3 `tendsto_unrolled_eval_optimisticValueFn` still holds
   unconditionally from `IsUniformlyBoundedIn` and `HasPointwiseISBApprox`) when $f(x, \cdot)$ is
   nonconvex and admits non-global stationary points. In particular, this failure persists under
   smoothness of $F, f$, the lower-level singleton condition (`IsLLSingleton`), and pointwise
   convergence to `optimisticISBSolSet` (`HasPointwiseISBApprox`), either on a convex compact
   domain $\mathcal{X}$ with discontinuous $y_T$, or with $C^\infty$-smooth iterates $y_T$ on a
   non-convex compact domain $\mathcal{X}$ (whereas combining convexity and compactness of
   $\mathcal{X}$ with continuity of $y_T$ and $\partial_y f$ in 1D recovers convergence via
   `convergence_global_min_fin1_of_continuousOn`).

   - **Counterexamples (`ConvergenceWitnesses.lean`)**: Take $f(x, y) = \frac{1}{4} y^4 - \frac{2}{3} y^3 + \frac{1}{2} y^2$
     on $\mathcal{X} \subseteq \mathbb{R}$ and $F(x, y) = x - 2 y$, for which $y = 0$ is the unique
     global minimizer of $f(x, \cdot)$ while $y = 1$ is a non-global inflection critical point
     ($\partial_y f(x, 1) = 0$). Along $x_T = 1 - \frac{1}{T + 2} \to 1$, choosing $y_T(x_T) = 1$
     and $y_T(x) = 0$ elsewhere on the convex compact domain $\mathcal{X} = [0, 1]$
     (`exists_gradApprox_counterexample_convex_domain`), or using $C^\infty$ bump functions $y_T$
     on the non-convex compact set $\mathcal{X} = \{1\} \cup \{1 - \frac{1}{T+2} : T \in \mathbb{N}\}$
     (`exists_gradApprox_counterexample_smooth_iterates`), satisfies `IsLLSingleton`,
     `HasUniformLLGradApprox`, and `HasPointwiseISBApprox`, yet the global minimizers $x_T$
     converge to $\bar{x} = 1$, which is neither a local nor a global minimizer of
     $\varphi(x) = x$, and $\inf_{x \in \mathcal{X}} \varphi_T(x) = -1 - \frac{1}{T+2} \to -1 \ne \inf_{x \in \mathcal{X}} \varphi(x)$
     (where $\inf_{x \in \mathcal{X}} \varphi(x) = 0$ for $\mathcal{X} = [0, 1]$ and
     $\inf_{x \in \mathcal{X}} \varphi(x) = \frac{1}{2}$ for $\mathcal{X} = \{1\} \cup \{1 - \frac{1}{T+2} : T \in \mathbb{N}\}$, attained at $T = 0$).
   - **Formalized repairs (`ConvergenceRepairs.lean`)**: Theorem 1 holds for the full disjunctive
     assumption `HasUniformLLApprox` when the lower-level objective satisfies any additional
     condition preventing spurious non-global stationary limit clusters:
     1. Differentiable convexity of $f(x, \cdot)$ on an unconstrained Hilbert space
        (`hasUniformLLValueApprox_of_convex`, `convergence_global_min_of_convex`,
        `convergence_local_min_of_convex`).
     2. Uniform Polyak–Łojasiewicz inequality (`TauCeti.IsPolyakLojasiewicz`) for $f(x, \cdot)$
        (`hasUniformLLValueApprox_of_isPolyakLojasiewicz`,
        `convergence_global_min_of_isPolyakLojasiewicz`,
        `convergence_local_min_of_isPolyakLojasiewicz`).
     3. One-dimensional lower-level spaces ($V = \mathbb{R}^1$) on a convex compact domain
        $\mathcal{X}$ with continuous iterates $y_T$ on $\mathcal{X}$ and continuous $\partial_y f$
        (`convergence_global_min_fin1_of_continuousOn`), where the intermediate value theorem along
        segments $[x_m, \bar{x}] \subseteq \mathcal{X}$ forces $\partial_y f(\bar{x}, \cdot)$ to
        vanish on the entire interval between $\tilde{y}$ and $\bar{y}$.

## Source & Attribution

- **Title**: *Investigating Bi-Level Optimization for Learning and Vision from a Unified Perspective: A Survey and Beyond*
- **Author(s)**: Risheng Liu, Jiaxin Gao, Jin Zhang, Deyu Meng, Zhouchen Lin
- **Copyright**: Copyright © 2021 Risheng Liu, Jiaxin Gao, Jin Zhang, Deyu Meng, Zhouchen Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.11517 (`arXiv:2101.11517v3`, submitted 2021-01-27, updated 2021-09-28); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers **100% of the mathematical definitions, formulations, algorithms, derivations, and Theorem 1** in `arXiv:2101.11517` (`Clean.tex`: Sections II, IV, V, VI, VII, VIII-A, VIII-B, and IX) completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved assumptions. Section III surveys machine learning and computer vision task formulations without mathematical proofs, and Section VIII-C tabulates asymptotic time/space operation counts from prior literature.

A statement precision discrepancy in Section VIII-B (Property (1) / Theorem 1) regarding the partial-gradient norm alternative on nonconvex lower-level objectives is documented with compiling counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

- [../arxiv-2101.11517.lean](Papers/arxiv_2101_11517/): umbrella module re-exporting all nine leaf modules under `namespace Papers.arxiv_2101_11517`.
- [Defs.lean](Papers/arxiv_2101_11517/Defs.lean): parametric lower-level value function `llValueFn` and solution set `llSolSet`, optimistic/pessimistic/singleton formulations (`IsLLSingleton`, `optimisticISBSolSet`, `pessimisticISBSolSet`, `optimisticValueFn`, `pessimisticValueFn`, `brValueFn`), single-level reformulation equivalences, Weierstrass attainment on compact domains, partial/total hypergradients (`partialGradX`, `partialGradY`, `hessYY`, `hessYX`, `hessXY`, `directGradX`, `indirectGrad`, `totalHypergrad`), and Hilbert-space chain rule `hasGradientAt_brValueFn`.
- [BeyondSingleton.lean](Papers/arxiv_2101_11517/BeyondSingleton.lean): general upper-level gradient descent (`ulGradStep`, `ulGradTraj`), smooth descent and stationarity convergence (`tendsto_norm_gradient_ulGradTraj_zero`), optimistic and pessimistic Bi-level Descent Aggregation (`optimisticAggGrad`, `pessimisticAggGrad`, `pessimisticAggGrad_eq_optimisticAggGrad_neg`, `hasGradientAt_optimisticAggObj`), and `BVFIM` regularized value functions, relaxed feasible sets, countable-intersection recovery, and log-barrier slack (`regLLValueFn`, `bvfimFeasibleSet`, `bvfimRelaxedValueFn`, `bvfimBarrierObj`, `tendsto_regLLValueFn_llValueFn`).
- [ExplicitGrad.lean](Papers/arxiv_2101_11517/ExplicitGrad.lean): unrolled lower-level dynamical systems (`llGradStep`, `unrollTraj`, `unrolledULObj`), Forward-mode Automatic Differentiation (`stageJacY`, `stageJacX`, `stateTransition`, `fadJac`, `fadGrad`, `fadJac_eq_sum_stateTransition`, `hasFDerivAt_unrollTraj`), Reverse-mode Automatic Differentiation (`radMultiplier`, `radStepGrad`, `radGrad`, `radGrad_eq_fadGrad`), and constrained Lagrangian KKT equivalence (`unrollLagrangian`, `unrollLagrangian_stationary_y_iff`, `gradient_unrollLagrangian_x_eq_radGrad`).
- [ExplicitApprox.lean](Papers/arxiv_2101_11517/ExplicitApprox.lean): Truncated RAD (`tradJac`, `tradGrad`, `radStepGrad_eq_trad`, contractive truncation bound `norm_fadGrad_sub_tradGrad_le`), one-stage RAD (`hasFDerivAt_llGradStep_const`, `hasGradientAt_oneStage_llGradStep`), central finite-difference Hessian-vector products (`centralDiffHVP`, `tendsto_centralDiffHVP_hessXY`, `hessXY_eq_adjoint_hessYX`, `tendsto_centralDiffHVP_adjoint_hessYX`), initialization-based unrolling (`initUnrollTraj`, `hasFDerivAt_initUnrollTraj`, `fderiv_initUnrollTraj_eq_sub_sum`, `fomamlGrad`, `reptileDir`), layer-wise preconditioning (`layerwiseUnrollTraj`), and proxy-based EGBR (`proxyULObj`, `abs_proxyULObj_sub_brValueFn_le`).
- [ImplicitGrad.lean](Papers/arxiv_2101_11517/ImplicitGrad.lean): lower-level Hessian and inverse-Hessian self-adjointness (`inner_hessYY_eq_symm`, `adjoint_hessYY_eq_self`, `adjoint_symm_of_eq_hessYY`), implicit differentiation (`implicitIndirectGrad`, `implicitTotalHypergrad`, `hasFDerivAt_bestResponse_of_stationarity`, `hasGradientAt_brValueFn_implicit`), local Implicit Function Theorem existence (`exists_local_bestResponse_of_invertible_hessYY`), and linear-system hypergradient perturbation stability and convergence (`linSysHypergrad`, `norm_linSysHypergrad_sub_le`, `tendsto_linSysHypergrad`).
- [NeumannSeries.lean](Papers/arxiv_2101_11517/NeumannSeries.lean): Neumann partial sums (`neumannPartialSum`) and Horner recursion (`neumannPartialSum_succ_eq_id_add_comp`), Banach-space inversion (`neumannEquiv`, `coe_neumannEquiv_symm`), geometric operator-norm truncation bounds (`norm_inv_sub_neumannPartialSum_le`), and Neumann hypergradient convergence (`neumannHypergrad`, `norm_neumannHypergrad_sub_le`, `tendsto_neumannHypergrad_totalHypergrad`).
- [Convergence.lean](Papers/arxiv_2101_11517/Convergence.lean): elementary approximation properties (`IsUniformlyBoundedIn`, `HasUniformLLValueApprox`, `HasUniformLLGradApprox`, `HasUniformLLApprox`, `HasPointwiseISBApprox`), all five template steps (`limsup_nhdsWithin_llValueFn_eq_of_valueApprox`, `exists_subseq_mem_llSolSet_of_valueApprox`, `tendsto_unrolled_eval_optimisticValueFn`, `eventually_optimisticValueFn_le_eval_add`, `limsup_sInf_unrolled_le`), and global/local optimality convergence under uniform lower-level value approximation (`convergence_global_min_of_valueApprox`, `convergence_local_min_of_valueApprox`).
- [ConvergenceRepairs.lean](Papers/arxiv_2101_11517/ConvergenceRepairs.lean): sufficient conditions validating the full disjunctive hypothesis `HasUniformLLApprox`—convexity (`convergence_global_min_of_convex`, `convergence_local_min_of_convex`), `TauCeti.IsPolyakLojasiewicz` (`convergence_global_min_of_isPolyakLojasiewicz`, `convergence_local_min_of_isPolyakLojasiewicz`), and one-dimensional convex-domain continuous iterates (`convergence_global_min_fin1_of_continuousOn`).
- [ConvergenceWitnesses.lean](Papers/arxiv_2101_11517/ConvergenceWitnesses.lean): smooth counterexamples demonstrating the nonconvex gap in the gradient-norm alternative (`exists_gradApprox_counterexample_convex_domain`, `exists_gradApprox_counterexample_smooth_iterates`) and a joint two-dimensional non-singleton witness (`exists_nonSingleton_bilevel_witness_fin2`).
