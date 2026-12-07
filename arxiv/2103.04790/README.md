# Distributionally Robust Joint Chance-Constrained Programming with Wasserstein Metric (`arXiv:2103.04790`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three repairable discrepancies found in compiled statements of Yining Gu and Yanjun Wang, *Distributionally Robust Joint Chance-Constrained Programming with Wasserstein Metric* (`arXiv:2103.04790v5`, `Manuscript.tex`). Each discrepancy is verified by a concrete counterexample on canonical carriers in [`Errata.lean`](Papers/arxiv_2103_04790/Errata.lean) under standard Lean axioms only, and repaired cleanly in the corresponding proof modules so that all downstream results hold.

---

### 1. Lemma 3 — Missing Convexity / Convex-Hull Requirement in Stochastic Minimax Equality

- **Source location**: Section 3, Lemma 3 (`Manuscript.tex:230–234`, `arXiv:2103.04790v5`).
- **Note**: Lemma 3 quotes Theorem 2.1 of Shapiro and Kleywegt (2002) for a "not necessarily convex" weakly compact set $\mathcal{A}$ of probability measures, concluding
  $$\inf_{\boldsymbol{t} \in T} \sup_{\mathbb{P} \in \mathcal{A}} \mathbb{E}_{\mathbb{P}}[\phi(\boldsymbol{t}, \boldsymbol{\xi})] = \sup_{\mathbb{P} \in \mathcal{A}} \inf_{\boldsymbol{t} \in T} \mathbb{E}_{\mathbb{P}}[\phi(\boldsymbol{t}, \boldsymbol{\xi})]$$
  without taking the convex hull $\operatorname{conv}(\mathcal{A})$ on the right-hand side (or assuming $\mathcal{A}$ is convex). Without convexity of $\mathcal{A}$, the right-hand side can be strictly smaller than the left-hand side.
- **Formal counterexample**: `Papers.arxiv_2103_04790.lemma3_nonconvex_counterexample` (`Papers/arxiv_2103_04790/Errata.lean`). Taking $\Xi = [0, 1]$, $T = [-1, 1]$, $V = \mathbb{R}$, $\phi(t, \xi) = t(1 - 2\xi)$, and $\mathcal{A} = \{\delta_0, \delta_1\}$, every stated hypothesis of Lemma 3 holds (including weak compactness of $\mathcal{A}$, continuity/boundedness of $\phi(t, \cdot)$, convexity of $\phi(\cdot, \xi)$, and existence of a minimizer $\bar{t} = 0$), yet
  $$\inf_{t \in T} \sup_{\mathbb{P} \in \mathcal{A}} \mathbb{E}_{\mathbb{P}}[\phi(t, \xi)] = 0 \neq -1 = \sup_{\mathbb{P} \in \mathcal{A}} \inf_{t \in T} \mathbb{E}_{\mathbb{P}}[\phi(t, \xi)].$$
- **Repair & downstream impact**: In the actual paper proof (Proposition 1), Lemma 3 is applied to the 1-Wasserstein ball $\mathcal{P}_W$, which is convex. Both the exact Shapiro–Kleywegt statement with $\operatorname{conv}(\mathcal{A})$ on the right-hand side (`Papers.arxiv_2103_04790.lemma3_stochastic_minimax`) and the convex-$\mathcal{A}$ specialization (`Papers.arxiv_2103_04790.lemma3_stochastic_minimax_convex`) are proved in [`CVaRBasic.lean`](Papers/arxiv_2103_04790/CVaRBasic.lean) (via `PaperLib.Optimization.Minimax.StochasticMinimax`), and Proposition 1 holds without modification.

---

### 2. Corollary 2 — Active-Constraint Condition Needed on All of Compact $S$, Not Merely on $Z_{C_2}$

- **Source location**: Section 3, Corollary 2 (`Manuscript.tex:361–380`, `arXiv:2103.04790v5`).
- **Note**: Corollary 2 assumes that $S \subseteq \mathbb{R}^n$ is compact and that $[T] = T(\boldsymbol{x})$ (every constraint $t \in [T]$ has $\inf_{\boldsymbol{\xi} \in \Xi} f_t(\boldsymbol{x}, \boldsymbol{\xi}) < 0$) for all $\boldsymbol{x} \in Z_{C_2}$, and concludes that there exists a uniform positive upper bound $\boldsymbol{M} \in \mathbb{R}_{++}^T$ such that every $\boldsymbol{x} \in S \cap Z_{C_2}$ admits a feasible scaling vector with $\alpha_t \le M_t$. However, $S \cap Z_{C_2}$ need not be closed inside $S$: a sequence $\boldsymbol{x}_k \in S \cap Z_{C_2}$ can converge to a boundary point $\bar{\boldsymbol{x}} \in S \setminus Z_{C_2}$ where $f_t(\bar{\boldsymbol{x}}, \cdot) \ge 0$ on $\Xi$, causing the minimum required scaling $\alpha_t(\boldsymbol{x}_k)$ to diverge to $+\infty$.
- **Formal counterexample**: `Papers.arxiv_2103_04790.corollary2_counterexample` (`Papers/arxiv_2103_04790/Errata.lean`). Taking $n = m = T = N = 1$, $S = \Xi = [0, 1]$, $\zeta^1 = 0$, $\delta = 1/4$, $\varepsilon = 1/2$, and $f(x, \xi) = x(1 - 2\xi)$, all standing assumptions `(A1)`–`(A3)` and the stated hypotheses of Corollary 2 hold (in particular $Z_{C_2} = (0, \infty)$ and $T(x) = \{0\}$ for all $x \in Z_{C_2}$), yet every feasible witness for $x \in S \cap Z_{C_2} = (0, 1]$ satisfies $\alpha_0 \ge 1 / (2 x_0)$, so no uniform upper bound $M_0$ exists on $S \cap Z_{C_2}$.
- **Repair & downstream impact**: Strengthening the hypothesis to require $[T] = T(\boldsymbol{x})$ for all $\boldsymbol{x} \in S$ (together with continuity of $f_t$ in $\boldsymbol{x}$) makes the continuous upper-bound function attain a finite maximum on the compact set $S$. This sharp amended version is proved as `Papers.arxiv_2103_04790.corollary2_alpha_bounded` in [`CVaRApproximation.lean`](Papers/arxiv_2103_04790/CVaRApproximation.lean) and supplies the bound $M$ in Remark 8 (`Papers.arxiv_2103_04790.remark8_corollary2_provides_M`).

---

### 3. Examples 1 & 2 — Upper-Bound Formula $M_t = \varepsilon / (\delta \gamma_t)$ (and $M_t = \varepsilon / \delta$) Fails When $A^t \boldsymbol{x} + \boldsymbol{a}^t = \boldsymbol{0}$

- **Source location**: Section 3, Example 1 (`Manuscript.tex:603–606`, the unnumbered upper bound derived from eqs. (29a) and (29c) immediately following eq. (32)) and Section 4.2, Example 2 (`Manuscript.tex:700–720`, eq. (39), `arXiv:2103.04790v5`).
- **Note**: In Example 1, the bound $\alpha_t \le \varepsilon / (\delta \gamma)$ is derived from the dual-norm constraint $\alpha_t \|A^t \boldsymbol{x} + \boldsymbol{a}^t\|_* \le \lambda \le \varepsilon / \delta$ using $\gamma = \min\{\|A^t \boldsymbol{x} + \boldsymbol{a}^t\|_* : \boldsymbol{x} \in S,\; A^t \boldsymbol{x} + \boldsymbol{a}^t \neq \boldsymbol{0}\}$. When $A^t \boldsymbol{x} + \boldsymbol{a}^t = \boldsymbol{0}$ (for instance, the all-zero binary decision $\boldsymbol{x} = \boldsymbol{0} \in \{0, 1\}^n$ in Example 2's binary DRMKP, where $A^t \boldsymbol{x} = \boldsymbol{0}$ and $\boldsymbol{a}^t = \boldsymbol{0}$), the dual-norm constraint reduces to $0 \le \lambda$ and imposes no upper bound on $\alpha_t$, while constraints (29a)–(29b) require $1 - s_i \le \alpha_t ((\boldsymbol{b}^t)^\top \boldsymbol{x} + h^t)$ with average slack $\frac{1}{N} \sum_{i=1}^N s_i \le \varepsilon - \lambda \delta \le \varepsilon$, forcing $\alpha_t \ge (1 - \varepsilon) / ((\boldsymbol{b}^t)^\top \boldsymbol{x} + h^t)$ whenever $(\boldsymbol{b}^t)^\top \boldsymbol{x} + h^t > 0$. Consequently, whenever $\varepsilon / (\delta \gamma) < (1 - \varepsilon) / ((\boldsymbol{b}^t)^\top \boldsymbol{x} + h^t)$ (in Example 2, whenever $\varepsilon / \delta < (1 - \varepsilon) / b_t$), imposing $\alpha_t \le \varepsilon / (\delta \gamma)$ excludes such a feasible point $\boldsymbol{x}$ with $A^t \boldsymbol{x} + \boldsymbol{a}^t = \boldsymbol{0}$ from $\hat{Z}_{C_2}$ (and in Example 2 excludes $\boldsymbol{x} = \boldsymbol{0}$ from the MISOCP (39)). (By contrast, when $(1 - \varepsilon) / ((\boldsymbol{b}^t)^\top \boldsymbol{x} + h^t) \le \varepsilon / (\delta \gamma) < 1 / ((\boldsymbol{b}^t)^\top \boldsymbol{x} + h^t)$, taking $\lambda = 0$ and slack $s_i = \varepsilon$ keeps $\boldsymbol{x}$ feasible, e.g., at $b_t = 1$, $\varepsilon = 1/2$, $\delta = 2/3$ in Example 2.)
- **Formal counterexample**: `Papers.arxiv_2103_04790.example1_and_example2_counterexample` (`Papers/arxiv_2103_04790/Errata.lean`). On a two-knapsack binary DRMKP instance ($n = 1$, $T = 2$, $m = 2$, $N = 1$, Euclidean $L^2$ norm, $\Xi = \mathbb{R}^2$, $\zeta^1 = (1, 1)$, $\delta = 1$, $\varepsilon = 1/20$, $b = (1, 1)$), the paper's formula gives $\gamma = 1$ and $M_{\mathrm{stated}} = 1/20$, for which $\boldsymbol{0} \in S \cap Z_{C_2}$ but $\boldsymbol{0} \notin S \cap \hat{Z}_{C_2}$.
- **Repair & downstream impact**:
  - For all points with $A^t \boldsymbol{x} + \boldsymbol{a}^t \neq \boldsymbol{0}$ (in particular, all nonzero binary decisions $\boldsymbol{x} \in \{0, 1\}^n \setminus \{\boldsymbol{0}\}$ in Example 2), the paper's bound $\alpha_t \le \varepsilon / (\delta \gamma_t)$ (respectively $\varepsilon / \delta$) is valid and exact: proved in `Papers.arxiv_2103_04790.example1_upper_bound_nonzero` ([`BinaryAndApplications.lean`](Papers/arxiv_2103_04790/BinaryAndApplications.lean)) and `Papers.arxiv_2103_04790.example2_drmkp_misocp_nonzero_eq` ([`Applications.lean`](Papers/arxiv_2103_04790/Applications.lean)).
  - Replacing the bound by $M_{\mathrm{rep}, t} = \max\bigl(\varepsilon / (\delta \gamma_t),\; \max_{\boldsymbol{x} \in S:\, A^t \boldsymbol{x} + \boldsymbol{a}^t = \boldsymbol{0},\, (\boldsymbol{b}^t)^\top \boldsymbol{x} + h^t > 0} 1 / ((\boldsymbol{b}^t)^\top \boldsymbol{x} + h^t)\bigr)$ — and specifically $M_{\mathrm{rep}, t} = \max(\varepsilon / \delta, 1 / b_t)$ in Example 2 — restores exactness for all $\boldsymbol{x} \in S$ including $\boldsymbol{x} = \boldsymbol{0}$: proved in `Papers.arxiv_2103_04790.example1_repaired_upper_bound`, `Papers.arxiv_2103_04790.example1_repaired_theorem3_exact` ([`BinaryAndApplications.lean`](Papers/arxiv_2103_04790/BinaryAndApplications.lean)), and `Papers.arxiv_2103_04790.example2_drmkp_misocp_repaired_eq` ([`Applications.lean`](Papers/arxiv_2103_04790/Applications.lean)).

## Source & Attribution

- **Title**: *Distributionally Robust Joint Chance-Constrained Programming with Wasserstein Metric*
- **Author(s)**: Yining Gu, Yanjun Wang
- **Copyright**: Copyright © 2021 Yining Gu, Yanjun Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.04790 (`arXiv:2103.04790v5`, submitted 2021-03-08, updated 2022-09-05); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This repository contains a formalization in Lean 4 of all mathematical definitions, lemmas, propositions, corollaries, theorems, remarks, examples, and optimization model reformulations in `Manuscript.tex` (`arXiv:2103.04790v5`), exported via [`Papers/arxiv_2103_04790.lean`](Papers/arxiv_2103_04790/).

- **Axiom profile**: All theorems in `Papers.arxiv_2103_04790` and its supporting `PaperLib` modules are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry` and zero extra axioms.
- **Amended statement discrepancies**: Three compiled statements in `Manuscript.tex` (Lemma 3, Corollary 2, and the scaling upper-bound formula in Examples 1–2) require strengthened hypotheses or corrected bounds as written. For each, `Papers.arxiv_2103_04790.Errata` proves a concrete counterexample on canonical carriers under standard Lean axioms, and the corresponding main modules prove the sharp amended statements together with all downstream results. See `## Formalization Notes` for full details.
- **Numerical benchmarks and plots**: Section 4.1–4.2 numerical simulation tables, solver runtime comparisons, and the empirical reliability plot (`figure11.eps`, not bundled in the arXiv source) are empirical experiments outside the scope of formal proof; every mathematical optimization model and deterministic reformulation in Section 4.1 (DRW LP and SAA MILP) and Section 4.2 (Example 2 binary DRMKP MISOCP) is formally proved in `Papers/arxiv_2103_04790/Applications.lean`.

## Canonical Shared Carriers & Reusable `PaperLib` Modules

The formalization builds on canonical shared definitions from `Mathlib` and `PaperLib`:

- Existing `PaperLib` carriers:
  - `PaperLib.Optimization.ChanceConstrained.Basic` (`ChanceConstrained.IsDRJCCFeasible`)
  - `PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm` (`ChanceConstrained.empiricalWassersteinBall`, `ChanceConstrained.wassersteinAmbiguityBall`)
  - `PaperLib.Optimization.WassersteinDRO.DualNorm` (`Optimization.coordDotFunctional`)
  - `PaperLib.Probability.Decision.RiskMeasure` (`ProbabilityTheory.rockafellarUryasevObj`, `ProbabilityTheory.rvExpectedShortfall`)
- New paper-independent `PaperLib` modules contributed alongside this formalization:
  - `PaperLib.Optimization.WassersteinDRO.WeakCompactness` — tightness and weak compactness (Prokhorov) of empirical 1-Wasserstein ambiguity balls on closed subsets of finite-dimensional normed spaces.
  - `PaperLib.Optimization.Minimax.StochasticMinimax` — Kneser–Fan minimax equality and Shapiro–Kleywegt stochastic minimax equality for weakly compact sets of probability measures.
  - `PaperLib.Optimization.WassersteinDRO.ConcaveDuality` — finite-dimensional Mohajerin Esfahani–Kuhn Wasserstein strong duality and Fenchel–Moreau conjugate duality for concave-in-uncertainty losses.

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2103_04790`:

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2103_04790.lean` | Public umbrella exporting all 9 paper modules. |
| `Papers/arxiv_2103_04790/Defs.lean` | Core definitions: `dualNorm`, `wassersteinBall`, `Z_D`, `G_f`, `activeIdx`, `Z_D_exact`, `cvarObj`, `cvarValue`, `scaledLoss`, `Z_C_alpha`, `Z_C`, `Z_C1`, `Z_C2`, `Z_C2_tilde`, `affineConstraint`, `f_hat`, `G_f_hat`, and `Z_C2_hat`. |
| `Papers/arxiv_2103_04790/Errata.lean` | Counterexamples under standard Lean axioms for Lemma 3 (`lemma3_nonconvex_counterexample`), Corollary 2 (`corollary2_counterexample`), and Examples 1–2 (`example1_and_example2_counterexample`). |
| `Papers/arxiv_2103_04790/ExactReformulation.lean` | Section 1.1 equations (2)–(4), Lemmas 1–2, Theorem 1 (`theorem1_exact_reformulation`), Remark 1, and non-degenerate witness `theorem1_nondegenerate_witness`. |
| `Papers/arxiv_2103_04790/CVaRBasic.lean` | Equation (12), CVaR inner approximation (`Z_C_alpha_subset_Z_D`, `Z_C_subset_Z_D`), Lemmas 3–4, Corollary 1 (`corollary1_alpha_pos`), and Proposition 1 (`proposition1_Z_C_eq_union`). |
| `Papers/arxiv_2103_04790/CVaRApproximation.lean` | Remarks 3–5, Corollary 2 repaired (`corollary2_alpha_bounded`), Theorem 2 (`theorem2_Z_C2_subset_tilde`, `theorem2_convex_Z_C2_tilde`), and witness `cvarApproximation_nondegenerate_witness`. |
| `Papers/arxiv_2103_04790/ConicHelpers.lean` | Block-LMI constructors, polyhedral/ellipsoidal support predicates, quadratic uncertainty constraints, and the ellipsoid S-lemma (`ellipsoid_s_lemma`). |
| `Papers/arxiv_2103_04790/ConicReformulations.lean` | Propositions 2–4 (`proposition2_polyhedral_LMI`, `proposition3_ellipsoidal_LMI`, `proposition4_ellipsoidal_general_LMI`), Remark 6 convexity, Appendix A proofs, and witness `conicReformulations_joint_witness`. |
| `Papers/arxiv_2103_04790/BinaryAndApplications.lean` | Theorem 3 (`theorem3_convex_Z_C2_hat`, `theorem3_binary_eq`, `theorem3_binary_reformulation`), Remarks 7–8, and Example 1 (`example1_Z_C2_univ_eq`, `example1_lower_bound`, `example1_upper_bound_nonzero`, `example1_repaired_upper_bound`, `example1_repaired_theorem3_exact`). |
| `Papers/arxiv_2103_04790/Applications.lean` | Section 4.1 transportation DRW LP and SAA MILP equivalences (`transport_constraint_A1`, `drw_transport_eq_Z_C2_tilde`, `saa_transport_eq_milp`), Section 4.2 Example 2 binary DRMKP MISOCP (`example2_drmkp_misocp_nonzero_eq`, `example2_drmkp_misocp_repaired_eq`), and witness `section4_nondegenerate_witness`. |

## Correspondence with `Manuscript.tex`

| Paper Reference (`Manuscript.tex`) | Lean Declaration(s) (`Papers.arxiv_2103_04790.*`) |
| --- | --- |
| Section 1.1, Eqs. (2)–(4) (lines 68–72) | `violationIndicator`, `mem_Z_D_iff_violation_prob_le`, `mem_Z_D_iff_indicator_integral_le` |
| Section 2, Lemma 1 (lines 114–126) | `lemma1_dual_reformulation`, `lemma1_dual_reformulation_le_iff` |
| Section 2, Lemma 2 (lines 129–145) | `charLtZero`, `lemma2_indicator_eq_max`, `lemma2_indicator_eq_iSup_fin`, `lemma2_neg_constituent_convex` |
| Section 2, Theorem 1 (lines 147–207) | `mem_Z_D_iff_mem_Z_D_exact`, `theorem1_exact_reformulation` |
| Section 2, Remark 1 (lines 208–212) | `remark1_G_f_integrand_concave` |
| Section 3, Eq. (12) & CVaR bound (lines 215–228) | `eq12_Z_D_eq_scaledLoss`, `Z_C_alpha_subset_Z_D`, `Z_C_subset_Z_D` |
| Section 3, Lemma 3 (lines 230–234) | `lemma3_stochastic_minimax`, `lemma3_stochastic_minimax_convex` (counterexample without convexity/convex hull: `lemma3_nonconvex_counterexample`) |
| Section 3, Lemma 4 (lines 237–239) | `lemma4_wassersteinBall_weaklyCompact` |
| Section 3, Proposition 1 (lines 240–322) | `proposition1_Z_C_eq_union` |
| Section 3, Remarks 3–4 (lines 323–326) | `remark3_disjunctive_inf`, `remark4_biconvex_ZC2_fixed_alpha`, `remark4_biconvex_ZC2_fixed_primal` |
| Section 3, Corollary 1 (lines 328–358) | `corollary1_alpha_pos` |
| Section 3, Corollary 2 (lines 361–380) | `corollary2_alpha_bounded` (repaired; counterexample to un-amended statement: `corollary2_counterexample`) |
| Section 3, Theorem 2 (lines 382–445) | `theorem2_Z_C2_subset_tilde`, `theorem2_convex_Z_C2_tilde` |
| Section 3, Remark 5 (lines 446–447) | `remark5_single_constraint_exact` |
| Section 3 & Appendix A, Proposition 2 (lines 451–474, 991–1035) | `proposition2_polyhedral_LMI` |
| Section 3 & Appendix A, Proposition 3 (lines 476–497, 1037–1085) | `proposition3_ellipsoidal_LMI` |
| Section 3 & Appendix A, Proposition 4 (lines 499–518, 1087–1139) | `proposition4_ellipsoidal_general_LMI` |
| Section 3, Remark 6 (lines 519–523) | `Z_C2_polyLMI_convex`, `Z_C2_ellipLMI_convex`, `Z_C2_ellipLMIGeneral_convex` |
| Section 3, Theorem 3 & Remarks 7–8 (lines 524–565) | `mccormick_binary_iff`, `theorem3_convex_Z_C2_hat`, `theorem3_binary_eq`, `theorem3_binary_reformulation`, `remark7_binary_opt_eq`, `remark8_corollary2_provides_M` |
| Section 3, Example 1 (lines 567–606) | `example1_Z_C2_univ_eq`, `example1_lower_bound`, `example1_upper_bound_nonzero`, `example1_repaired_upper_bound`, `example1_repaired_theorem3_exact` (counterexample at `A^t x + a^t = 0`: `example1_and_example2_counterexample`) |
| Section 4.1, Transportation DRW & SAA (lines 609–661) | `transport_constraint_A1`, `drw_transport_eq_Z_C2_tilde`, `saa_transport_eq_milp` |
| Section 4.2, Example 2 Binary DRMKP (lines 689–720) | `example2_drmkp_misocp_nonzero_eq`, `example2_drmkp_misocp_repaired_eq` (counterexample at `x = 0`: `example1_and_example2_counterexample`) |
