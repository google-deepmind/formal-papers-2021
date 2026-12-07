# Unbalanced Minibatch Optimal Transport; Applications to Domain Adaptation (`arXiv:2103.03606v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, lemmas, and theorems of Kilian
Fatras, Thibault Séjourné, Nicolas Courty, and Rémi Flamary, *Unbalanced minibatch Optimal
Transport; applications to Domain Adaptation* (`arXiv:2103.03606v1`).

All definitions, intermediate lemmas, propositions, theorems, and counterexamples live inside
`namespace Papers.arxiv_2103_03606` and are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms.

## Source & Attribution

- **Title**: *Unbalanced minibatch Optimal Transport; applications to Domain Adaptation*
- **Author(s)**: Kilian Fatras, Thibault Séjourné, Nicolas Courty, Rémi Flamary
- **Copyright**: Copyright © 2021 Kilian Fatras, Thibault Séjourné, Nicolas Courty, Rémi Flamary (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.03606 (`arXiv:2103.03606v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Shared Carriers

- **Formalized mathematical content**: Every mathematical definition, proposition, lemma, and
  theorem in Sections 2–5 and Appendices A–B of `arXiv:2103.03606v1`, including the JUMBOT domain-
  adaptation objective (Eq. (9)), is formalized and proved under standard Lean axioms.
- **Empirical / numerical material**: Section 5 and Appendix C also report empirical gradient-flow
  plots and neural domain-adaptation benchmark tables on USPS, MNIST, MNIST-M, SVHN, Office-Home,
  and VisDA-2017; those empirical benchmark tables and training curves contain no mathematical
  theorems beyond the formalized JUMBOT loss definitions.
- **Canonical upstream carriers reused**:
  - `InformationTheory.klFun`, `InformationTheory.klDiv`, and joint convexity
    `InformationTheory.klDiv_smul_add_smul_le_add` (`Mathlib` and
    `PaperLib.InformationTheory.KullbackLeibler.JointConvexity`).
  - `TauCeti.transportCost`, `TauCeti.IsCoupling`, `TauCeti.DualFeasible`,
    `TauCeti.kantorovichDualValue`, and `TauCeti.IsDualCertificate`
    (`TauCeti.MeasureTheory.OptimalTransport.*`).
  - `MeasureTheory.Measure.support` (`Mathlib.MeasureTheory.Measure.Support`,
    `TauCeti.MeasureTheory.Measure.Support`) and product-measure embeddings
    `TauCeti.measurePreserving_pi_comp_embedding`, `TauCeti.measurePreserving_piCurry`
    (`TauCeti.MeasureTheory.Constructions.Pi`).
  - `ProbabilityTheory.orderedUStatistic` (`PaperLib.Statistics.Resampling.Subsampling`),
    `ProbabilityTheory.HasBoundedDifferences`, and `ProbabilityTheory.HasSubgaussianMGF`
    (`PaperLib.Probability.Concentration.BoundedDifferences`,
    `PaperLib.Statistics.HighDimensional.SubgaussianProcess`).
  - `VariationalAnalysis.clarkeDirDeriv`, `VariationalAnalysis.clarkeSubdiff`,
    `VariationalAnalysis.IsLocallyLipschitzAt`, and `VariationalAnalysis.IsLocallyLipschitzWithAt`
    (`PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus`).
  - `MeasureTheory.aumannIntegral` (`PaperLib.MeasureTheory.Integral.Aumann`).

## Module Map & Source Correspondence

| Module | Compiled Source Coverage | Key Lean Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv-2103.03606/Defs.lean` | Sec. 2 (`related_work.tex`), Sec. 4.1 (`minibatch.tex:19-53`), Sec. 5.2 (`domain_adaptation.tex:60-70`), App. A.1 (`appendix.tex:28-56`) | `IsEntropyGenerator`, `recessionConstant`, `tvGenerator`, `discreteCsiszarDiv`, `uotEnergy`, `uotValue`, `uotOptimalPlanSet`, `unbalancedSinkhornDiv`, `ghPrimalValue`, `expectedMinibatchKernel`, `completeMinibatchKernel`, `incompleteMinibatchKernel`, `expectedMinibatchOT`, `completeMinibatchOT`, `incompleteMinibatchOT`, `minibatchSinkhornKernel`, `averagedMinibatchPlan`, `incompleteMinibatchPlan`, `jumbotGroundCost`, `jumbotObjective` |
| `Papers/arxiv-2103.03606/Robustness.lean` | App. A.2 Props. 1 & 2 (`minibatch.tex:28-30, 55-57`, `appendix.tex:65-97`) | `completeMinibatchKernel_nonneg`, `completeMinibatchKernel_symm`, `integral_completeMinibatchKernel_eq_expectedMinibatchKernel`, `completeMinibatchOT_uotValue_self_pos`, `completeMinibatchOT_self_pos_fin3_witness`, `completeMinibatchOT_self_eq_zero_hinge_counterexample`, `average_lifted_scaledUniformWeight_eq`, `averagedMinibatchPlan_leftMarginal_eq`, `averagedMinibatchPlan_rightMarginal_eq` |
| `Papers/arxiv-2103.03606/OutlierRobustness.lean` | Sec. 3 Lemma 1 (`robust.tex:30-41`), App. B.1.1 Custom Lemmas 1.1 & 1.2 (`appendix.tex:125-195`) | `ghPrimalValue_outlier_le_of_isCompact_support`, `transportCost_outlier_ge_of_cTransform_min`, `exists_transportCost_outlier_ge_of_isCompact`, `exists_transportCost_outlier_ge_of_isCompact_support`, `transportCost_outlier_arbitrary_support_counterexample` |
| `Papers/arxiv-2103.03606/UOTProperties.lean` | Sec. 4.2 Lemma 2 (`minibatch.tex:68-74`), App. B.1.2 Custom Lemmas 2.1 & 2.2 (`appendix.tex:201-252`) | `uotUpperBound`, `sinkhornUpperBound`, `abs_uotValue_le_uotUpperBound`, `abs_unbalancedSinkhornDiv_le_sinkhornUpperBound`, `uotPlanMassBound`, `uotOptimalPlan_totalMass_le`, `nonempty_uotOptimalPlanSet`, `isCompact_uotOptimalPlanSet`, `exists_open_nhds_uotOptimalPlanSet_subset_box` |
| `Papers/arxiv-2103.03606/UOTSelector.lean` | App. B.1.2 Custom Lemmas 3 & 4 (`appendix.tex:275-315`) & measurable plan selection | `convex_uotOptimalPlanSet`, `strictConvexOn_uotEnergy_of_eps_pos`, `existsUnique_mem_uotOptimalPlanSet_of_eps_pos`, `uotOptimalPlan`, `measurable_uotOptimalPlan`, `uotOptimalPlan_mem_uotOptimalPlanSet`, `abs_uotValue_sub_le_uotPlanMassBound_mul_norm`, `isLocallyLipschitzAt_uotValue` |
| `Papers/arxiv-2103.03606/ClarkeRegularity.lean` | Sec. 4.3 (`optimization.tex:23`), App. B.2.2 Prop. 3 (`appendix.tex:438-443`) | `IsClarkeRegularAt`, `isClarkeRegularAt_of_hasStrictFDerivAt`, `isClarkeRegularAt_of_contDiffAt`, `isClarkeRegularAt_of_convexOn_open`, `isClarkeRegularAt_of_convexOn`, `IsClarkeRegularAt.add`, `clarkeSubdiff_eq_of_isClosed_of_convex_of_sSup_eq` |
| `Papers/arxiv-2103.03606/DanskinCalculus.lean` | App. B.1.2 Custom Lemma 4 for $S_\phi^{\tau, \varepsilon}$, App. B.2.2 Custom Lemma 7 (`appendix.tex:477-502`) | `abs_unbalancedSinkhornDiv_sub_le`, `isLocallyLipschitzAt_unbalancedSinkhornDiv`, `isClarkeRegularAt_neg_uotValue_comp`, `clarkeSubdiff_neg_uotValue_comp_eq_closure_convexHull`, `clarkeSubdiff_uotValue_comp_eq_closure_convexHull`, `isClarkeRegularAt_unbalancedSinkhornDiv_comp_of_eps_pos`, `isClarkeRegularAt_neg_unbalancedSinkhornDiv_comp`, `hasStrictFDerivAt_groundCostMatrix_sample`, `isClarkeRegularAt_neg_minibatchSinkhornKernel`, `customLemma7_eq19_sign_counterexample` |
| `Papers/arxiv-2103.03606/ConcentrationKernel.lean` | General two-sample U-statistic, subsampling, and conull support-restriction concentration engine | `hasSubgaussianMGF_completeMinibatchKernel_sub_expected`, `completeMinibatchKernel_concentration_of_ae_mem`, `incompleteMinibatchKernel_sub_complete_of_ae_mem`, `incompleteMinibatchKernel_sub_expected_of_ae_mem`, `incompleteMinibatchPlan_marginal_joint_concentration_bound` |
| `Papers/arxiv-2103.03606/Concentration.lean` | Sec. 4.2 Theorem 1 (`minibatch.tex:80-90`), App. B.2.1 Custom Lemmas 5 & 6 and Custom Theorems 1.1 & 1.2 (`appendix.tex:348-421`) | `completeMinibatchOT_uotValue_concentration_bound`, `incompleteMinibatchOT_uotValue_sub_complete_bound`, `incompleteMinibatchOT_uotValue_sub_expected_bound`, `completeMinibatchSinkhorn_concentration_bound`, `incompleteMinibatchSinkhorn_sub_complete_bound`, `incompleteMinibatchSinkhorn_sub_expected_bound`, `incompleteMinibatchPlan_uotOptimalPlan_marginal_bound`, `theorem1_joint_nonvacuity_witness` |
| `Papers/arxiv-2103.03606/ClarkeExpectation.lean` | Clarke [1990] Theorem 2.7.2 & Remark 2.3.5 (`appendix.tex:520`) | `aumannSubdiffIntegral`, `mem_aumannSubdiffIntegral_iff_bochner`, `isClarkeRegularAt_integral_and_toReal_clarkeDirDeriv_eq`, `clarkeSubdiff_integral_eq_aumannSubdiffIntegral`, `clarkeSubdiff_integral_eq_aumannSubdiffIntegral_of_neg_clarkeRegular`, `clarkeSubdiff_integral_eq_aumannIntegral`, `clarkeSubdiff_integral_eq_aumannIntegral_of_neg_clarkeRegular` |
| `Papers/arxiv-2103.03606/Optimization.lean` | Sec. 4.3 Theorem 2 (`optimization.tex:25-36`), App. B.2.2 Custom Theorem 2 (`appendix.tex:507-521`) | `clarkeSubdiff_expected_uotValue_eq_aumannIntegral`, `clarkeSubdiff_expected_uotValue_eq_singleton_of_eps_pos`, `clarkeSubdiff_expected_unbalancedSinkhornDiv_eq_aumannIntegral`, `isClarkeRegularAt_and_clarkeSubdiff_expected_unbalancedSinkhornDiv_of_eps_pos`, `clarkeSubdiff_expected_minibatchUOT_of_compactSupport`, `clarkeSubdiff_expected_minibatchSinkhorn_of_compactSupport`, `clarkeSubdiff_expected_minibatchUOT_of_sampleLipschitz`, `clarkeSubdiff_expected_minibatchSinkhorn_of_sampleLipschitz`, `customTheorem2_sinkhorn_self_cost_counterexample`, `theorem2_joint_nonvacuity_witness` |

## Source Statement Clarifications

Four statement/proof discrepancies in `arXiv:2103.03606v1` (the strict-minimum-at-$1$ hypothesis
on $\phi$ when $\varepsilon = 0$ in Proposition 1, the $c$-transform minimizer selection of $y^* \in
\mathrm{supp}(\nu)$ in Lemma 1 / Custom Lemma 1.2, the sign convention in Custom Lemma 7 Equation
(44), and the target self-cost integrable Lipschitz envelope for $h = S_\phi^{\tau, \varepsilon}$ in
Custom Theorem 2) are documented with repaired statements and compiling counterexamples in
[Formalization Notes](#formalization-notes).

## Formalization Notes

### Source Statement Notes & Clarifications (`arXiv:2103.03606v1`)

This section records mathematical discrepancies between compiled theorem/lemma statements and their
proofs in Kilian Fatras, Thibault Séjourné, Nicolas Courty, and Rémi Flamary, *Unbalanced minibatch
Optimal Transport; applications to Domain Adaptation* (`arXiv:2103.03606v1`), together with the
corresponding Lean 4 repairs and counterexamples proved under standard Lean axioms inside
`namespace Papers.arxiv_2103_03606`.

---

### 1. Proposition 1: Strict Minimum at $1$ on $\phi$ When $\varepsilon = 0$

- **Compiled source location**: `minibatch.tex:57`, `appendix.tex:65-71` (Proposition 1, standing
  entropy-generator assumptions in `related_work.tex:39` and `appendix.tex:104`) in
  `arXiv:2103.03606v1`.
- **Source statement vs. proof**: The standing hypotheses on the Csiszár entropy generator $\phi$
  (`appendix.tex:104`: convex, nonnegative, lower-semicontinuous, $\phi(1) = 0$) together with
  $\phi'_\infty > 0$ (`related_work.tex:39`) do not forbid $\phi$ from vanishing away from $1$, in
  particular at $0$. When $\varepsilon = 0$ and $\phi(0) = 0$, the zero transport plan $\Pi = 0$
  achieves energy $0$, so $\mathrm{OT}_\phi^{\tau, 0}(\mathbf{u}_m, \mathbf{u}_m, C) = 0$
  identically for every nonnegative cost matrix $C$, violating the non-definiteness claim
  $\bar{h}^m(\mathbf{X}, \mathbf{X}) > 0$ (`minibatch.tex:57`, `appendix.tex:66-70`) unless either
  $\tau > 0$ with strict minimum $\phi(t) = 0 \implies t = 1$ (on $t \ge 0$) or $\varepsilon > 0$.
- **Formalized repair**: `completeMinibatchOT_uotValue_self_pos` (with specializations
  `completeMinibatchOT_uotValue_klFun_self_pos`, `completeMinibatchOT_uotValue_tvGenerator_self_pos`,
  and finite witness `completeMinibatchOT_self_pos_fin3_witness` in
  `Papers/arxiv-2103.03606/Robustness.lean`) proves $\bar{h}^m(X, X) > 0$ for all $1 \le m < n$
  and non-constant $X$ under `(0 < τ ∧ ∀ t ≥ 0, φ t = 0 → t = 1) ∨ 0 < ε`.
- **Counterexample**: `completeMinibatchOT_self_eq_zero_hinge_counterexample`
  (`Papers/arxiv-2103.03606/Robustness.lean`) constructs `hingeGenerator t = max 0 (t - 1)`,
  verifies `IsEntropyGenerator hingeGenerator` and $\phi'_\infty = 1 > 0$, and proves that for
  $X = (0, 1, 2)$, $m = 2$, $c(x, y) = (x - y)^2$, $\tau = 1$, and $\varepsilon = 0$, one has
  $\bar{h}^2(X, X) = 0$.

---

### 2. Lemma 1 & Custom Lemma 1.2: $c$-Transform Minimizer Condition on $y^* \in \mathrm{supp}(\nu)$

- **Compiled source location**: `robust.tex:36-40` (Lemma 1, Eq. (5)) and `appendix.tex:168-195`
  (Custom Lemma 1.2, Eq. (21)) in `arXiv:2103.03606v1`.
- **Source statement vs. proof**: Both Lemma 1 (`robust.tex:36-40`) and Custom Lemma 1.2
  (`appendix.tex:173-181`) introduce $(f, g)$ as optimal Kantorovich dual potentials for
  $\mathrm{W}(\mu, \nu)$ and state the lower bound
  $$\mathrm{W}(\tilde{\mu}, \nu) \ge \zeta \mathrm{W}(\mu, \nu) +
    (1 - \zeta)\left(C(z, y^*) - g(y^*) + \int g \,\mathrm{d}\nu\right)$$
  writing "$y^*$ a point in $\nu$'s support" without specifying how $y^*$ is chosen in
  $\mathrm{supp}(\nu)$. In the proof (`appendix.tex:185-187`), $y^* \in \mathrm{supp}(\nu)$ is
  explicitly selected as a minimizer of the $c$-transform objective $y \mapsto C(z, y) - g(y)$ over
  $\mathrm{supp}(\nu)$:
  $$\tilde{f}(z) = \inf_{y \in \mathrm{supp}(\nu)} \left(\|z - y\|^2 - g(y)\right) =
    \|z - y^*\|^2 - g(y^*).$$
  When $\mathrm{supp}(\nu)$ contains two or more points, choosing an arbitrary non-minimizing
  $y^* \in \mathrm{supp}(\nu)$ need not yield a valid dual extension $\tilde{f}(z) + g(y) \le
  C(z, y)$ for all $y \in \mathrm{supp}(\nu)$, and the inequality can fail strictly.
- **Formalized repair**: `transportCost_outlier_ge_of_cTransform_min`,
  `exists_transportCost_outlier_ge_of_isCompact`, and
  `exists_transportCost_outlier_ge_of_isCompact_support` (`Papers/arxiv-2103.03606/OutlierRobustness.lean`)
  prove the lower bound on `TauCeti.transportCost` whenever $y^* \in \mathrm{supp}(\nu)$ minimizes
  $y \mapsto c(z, y) - g(y)$ on $\mathrm{supp}(\nu)$, and show that such a $y^* \in
  \mathrm{supp}(\nu)$ exists whenever $\mathrm{supp}(\nu)$ is compact and $c(z, \cdot) - g$ is
  continuous on $\mathrm{supp}(\nu)$.
- **Counterexample**: `transportCost_outlier_arbitrary_support_counterexample`
  (`Papers/arxiv-2103.03606/OutlierRobustness.lean`) constructs compactly supported Borel probability
  measures $\mu = \nu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$ on $\mathbb{R}$ with squared
  Euclidean cost $c(x, y) = (x - y)^2$, outlier $z = 4 \notin \mathrm{supp}(\mu) \cup
  \mathrm{supp}(\nu)$, $\zeta = \frac{1}{2}$, optimal dual certificate $f = g = 0$, and the support
  point $y^* = 0 \in \mathrm{supp}(\nu)$, for which $\mathrm{W}(\tilde{\mu}, \nu) \le 3 < 8$ (via
  the coupling $\frac{1}{4}\delta_{(0, 0)} + \frac{1}{4}\delta_{(2, 0)} +
  \frac{1}{2}\delta_{(4, 2)}$).

---

### 3. Custom Lemma 7, Equation (44): Sign Convention in the Danskin Generalized Gradient

- **Compiled source location**: `appendix.tex:477-494` (Custom Lemma 7, Equation (44)) in
  `arXiv:2103.03606v1`.
- **Source statement vs. proof**: Equation (44)
  (`appendix.tex:479-482`) writes a leading minus sign inside the closed convex hull on the
  right-hand side of $\partial_{\theta_i} h(\mathbf{u}, \mathbf{u}, C(\mathbf{X},
  \mathbf{Y}_\theta))$ for $h = \mathrm{OT}_\phi^{\tau, \varepsilon}$:
  $$\partial_{\theta_i} h(\mathbf{u}, \mathbf{u}, C(\mathbf{X}, \mathbf{Y}_\theta)) =
    \overline{\mathrm{co}}\left\{-\langle \Pi, D \rangle \cdot (\nabla_{\theta_i} Y) \;\middle|\;
      \Pi \in \mathrm{Opt}_h(\mathbf{X}, \mathbf{Y}_\theta),\;
      D_{j, k} = \nabla_Y C_{j, k}(\mathbf{X}, \mathbf{Y}_\theta)\right\}.$$
  In the proof (`appendix.tex:489-493`), the authors compute the generalized gradient of the convex
  function $\theta \mapsto -\mathrm{OT}_\phi^{\tau, \varepsilon}(\mathbf{u}, \mathbf{u},
  C(\mathbf{X}, \mathbf{Y}_\theta)) = \max_{\Pi} (-\mathcal{F}(\Pi, C(\mathbf{X},
  \mathbf{Y}_\theta)))$, whose subgradients carry the minus sign $-\langle \Pi, \nabla_\theta C
  \rangle$; by $\partial_C (+h) = -\partial_C (-h)$, the generalized gradient of $+h$ itself omits
  the minus sign.
- **Formalized repair**: `clarkeSubdiff_neg_uotValue_comp_eq_closure_convexHull`,
  `clarkeSubdiff_uotValue_comp_eq_closure_convexHull`, and
  `clarkeSubdiff_neg_uotValue_groundCostMatrix_eq`
  (`Papers/arxiv-2103.03606/DanskinCalculus.lean`) establish both formulas explicitly:
  $-\langle \Pi, C'(\cdot) \rangle$ for $-h \circ C$ and $+\langle \Pi, C'(\cdot) \rangle$ for
  $+h \circ C$.
- **Counterexample**: `customLemma7_eq19_sign_counterexample` (referring to compiled Equation (44))
  (`Papers/arxiv-2103.03606/DanskinCalculus.lean`) instantiates $m = 1$, $\phi = \mathrm{klFun}$,
  $\tau = 1$, $\varepsilon = 1$, $c(x, y) = (x - y)^2$, $X \equiv 0$, and $Y_\theta \equiv \theta$
  at $\theta_0 = 1$, showing that $\partial_C (+h)(\theta_0)$ and the negated closed convex hull in
  Equation (44) are distinct singletons ($2 P^*_{0, 0} > 0$ vs.
  $-2 P^*_{0, 0} < 0$).

---

### 4. Custom Theorem 2: Self-Cost Integrable Lipschitz Envelope for $h = S_\phi^{\tau, \varepsilon}$

- **Compiled source location**: `appendix.tex:507-521` (Custom Theorem 2, Equations (45) and (46))
  in `arXiv:2103.03606v1`.
- **Source statement vs. proof**: Custom Theorem 2 (`appendix.tex:508-516`) covers both
  $h = \mathrm{OT}_\phi^{\tau, \varepsilon}$ and $h = S_\phi^{\tau, \varepsilon}$ under the single
  cross-cost integrable local Lipschitz hypothesis (Eq. (45)):
  $$\|C(\mathbf{X}(\omega), \mathbf{Y}_{\theta_1}(\omega)) -
    C(\mathbf{X}(\omega), \mathbf{Y}_{\theta_2}(\omega))\| \le
    K_U(\omega) \|\theta_1 - \theta_2\|.$$
  However, the unbalanced Sinkhorn divergence $S_\phi^{\tau, \varepsilon}$ (`related_work.tex:60-63`)
  subtracts the target self-interaction term
  $\frac{1}{2} \mathrm{OT}_\phi^{\tau, \varepsilon}(\mathbf{u}, \mathbf{u},
  C(\mathbf{Y}_\theta(\omega), \mathbf{Y}_\theta(\omega)))$, whose $\theta$-variation depends on
  $C(\mathbf{Y}_\theta(\omega), \mathbf{Y}_\theta(\omega))$ rather than solely on the cross-cost
  matrix $C(\mathbf{X}(\omega), \mathbf{Y}_\theta(\omega))$. When $\varepsilon > 0$, bounding only
  the cross-cost Lipschitz constant $K_U(\omega)$ leaves the target self-cost derivative
  uncontrolled across $\omega$, so the pointwise generalized gradient
  $\partial_\theta S_\phi^{\tau, \varepsilon}(\mathbf{u}, \mathbf{u}, \mathbf{X}(\omega),
  \mathbf{Y}_\theta(\omega))$ need not be integrable even when $\mathbf{X}$ and
  $\{\mathbf{Y}_\theta\}$ take values in fixed compact sets and $K_U \equiv 0$.
- **Formalized repair**: `clarkeSubdiff_expected_unbalancedSinkhornDiv_eq_aumannIntegral` and
  `clarkeSubdiff_expected_minibatchSinkhorn_of_compactSupport`
  (`Papers/arxiv-2103.03606/Optimization.lean`) include an integrable Lipschitz envelope $K_{YY}$ on
  the target self-cost matrix $C(\mathbf{Y}_\theta(\omega), \mathbf{Y}_\theta(\omega))$; in addition,
  `clarkeSubdiff_expected_minibatchSinkhorn_of_sampleLipschitz` shows that a sample-level integrable
  Lipschitz envelope $\|\mathbf{Y}_{\theta_1}(\omega) - \mathbf{Y}_{\theta_2}(\omega)\| \le
  L_U(\omega) \|\theta_1 - \theta_2\|$ on convex compact supports automatically implies both the
  cross-cost and self-cost integrable Lipschitz bounds via the Mean Value Theorem.
- **Counterexample**: `customTheorem2_sinkhorn_self_cost_counterexample`
  (`Papers/arxiv-2103.03606/Optimization.lean`) equips $\Omega = \mathbb{N}$ with the geometric
  probability measure $\mu = \sum_{n=0}^\infty 2^{-(n+1)} \delta_n$, $m = 2$, $F = \mathbb{R}^2$,
  squared Euclidean cost $c(p, q) = \|p - q\|_2^2$, $\phi = \mathrm{klFun}$, $\tau = \varepsilon =
  1$, compactly supported source $X_j(n) = (0, 0)$, and target samples on the compact unit circle
  $Y_\theta(n)_0 = (1, 0)$, $Y_\theta(n)_1 = (-\sin(4^n \theta), \cos(4^n \theta))$. Because every
  $Y_\theta(n)_k$ lies at unit distance from $(0, 0)$, the cross-cost matrix $C(X(n), Y_\theta(n))$
  is identically the constant all-ones matrix ($K_U \equiv 0$), yet at $\theta_0 = 0$ the unique
  pointwise Sinkhorn derivative grows as $-(P^*_{0, 1} + P^*_{1, 0}) 4^n$, which is not
  $\mu$-integrable and yields `MeasureTheory.aumannIntegral = ∅` and `aumannSubdiffIntegral = ∅`.
