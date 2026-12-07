# A Fast Primal-Dual-Active-Jump Method for Minimization in $\mathrm{BV}((0, T); \mathbb{R}^d)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philip Trautmann and Daniel Walter,
*"A fast Primal-Dual-Active-Jump method for minimization in $\mathrm{BV}((0, T); \mathbb{R}^d)$"*
(`arXiv:2106.00633v1`, compiled source `SuperfastBV.tex`).

## Scope

- **Mathematical coverage:** Formalizes every compiled definition, assumption, lemma, proposition,
  theorem, remark, and corollary of Sections 2–5 of `SuperfastBV.tex` (`arXiv:2106.00633v1`),
  including the $C^2$ Hessian criterion for the quadratic dual-growth condition
  (Remark 1), a concrete nondegenerate intended-domain witness verifying joint
  satisfiability of all assumptions (`ConcreteInstance.lean`), and genuine-carrier counterexamples
  for the four discrepancies recorded in `## Formalization Notes`
  (`ErrataRateModel.lean`, `ErrataCounterexamples.lean`).
- **Excluded numerical section:** Section 6 of `SuperfastBV.tex` presents finite-element
  discretizations, Newton-CG implementation details, and numerical experiments without formalizable
  mathematical theorems, propositions, lemmas, or corollaries.

## Source-to-Module Mapping

| Source section (`SuperfastBV.tex`, `arXiv:2106.00633v1`) | Lean module (`namespace Papers.arxiv_2106_00633`) | Key formalized results |
|:--- |:--- |:--- |
| Sections 2–3 (Problem $(\mathcal{P})$, Assumption 1, Proposition 1, eq. (3.1), Proposition 2, eq. (3.2)) | [`Problem.lean`](Papers/arxiv_2106_00633/Problem.lean) | `BVSpace`, `BVMeas`, `obsOp`, `calK`, `bvObjective`, `sparseObjective`, `bvReconstructionIso`, `exists_bvMinimizer`, `isBVMinimizer_iff_sparseMinimizer` |
| Section 3.1 (eq. (3.3), Lemma 3, Theorem 4, Corollary 5, Corollary 6) | [`Optimality.lean`](Papers/arxiv_2106_00633/Optimality.lean) | `auxOdeSol`, `adjointB`, `inner_toLp2_operatorB_eq_adjointB`, `dualCurve`, `dualCurveC0`, `isBVMinimizer_iff_firstOrder`, `derivMeasure_eq_sum_bvDirac_of_finite_maximizers`, `eq_constBV_add_sum_jumpIndicator_of_finite_maximizers`, `obsOp_eq_and_dualCurve_eq_of_isBVMinimizer` |
| Section 4 (Problem $(\mathcal{P}_{\mathcal{A}_k})$, Algorithm 1, Proposition 7, stopping & monotonicity L585–608) | [`Algorithm.lean`](Papers/arxiv_2106_00633/Algorithm.lean) | `ActiveJump`, `ActiveSet`, `subproblemObj`, `IsSubproblemMin`, `exists_isSubproblemMin`, `isSubproblemMin_iff_kkt`, `pruneActiveSet`, `exists_isMaxOn_norm_C0`, `IsPDAJSequence`, `exists_isPDAJSequence`, `isBVMinimizer_of_norm_dualCurve_le`, `isBVMinimizer_of_cand_mem`, `auxObjective_antitone` |
| Section 5.1 (Assumption 2, Lemma 8, Theorem 9, eq. (5.3), eq. (5.4), Proposition 10) | [`SublinearConvergence.lean`](Papers/arxiv_2106_00633/SublinearConvergence.lean) | `HasLipschitzGrad`, `IsLocallyStronglyConvexAt`, `auxResidual`, `primalResidual`, `auxResidual_sub_le_min`, `auxResidual_le_sublevelNormBound_mul_sub`, `auxResidual_le_mul_norm_dualCurve_sub`, `auxResidual_le_sublinear`, `isBVMinimizer_and_strict_of_weakStar_subseq`, `isBVMinimizer_of_strict_subseq`, `exists_strict_cluster_of_isPDAJSequence`, `tendsto_obsOp_and_dualCurveC0`, `tendstoStrictBV_of_unique`, `obsOp_and_dualCurveC0_le_sqrt_primalResidual` |
| Section 5.2 (Assumption 3, Corollary 11, eq. (5.8), Assumption 4, Remark 1) | [`Nondegeneracy.lean`](Papers/arxiv_2106_00633/Nondegeneracy.lean) | `NondegenerateSourceAssump1`, `exists_unique_minimizer_of_nondegenerateSource1`, `coroll_uniqueness_decomp`, `IsIsolatedMaximizers`, `exists_isIsolatedMaximizers`, `NondegenerateSourceAssump2`, `exists_quadGrowth_of_contDiff_two`, `nondegenerateSourceAssump2_of_contDiff_two` |
| Section 5.2 (Lemma 12, Lemma 13) | [`GrowthEstimates.lean`](Papers/arxiv_2106_00633/GrowthEstimates.lean) | `dualCurve_sub_norm_le_of_adjointLInfty`, `quadGrowth_dualPairing`, `calK_bvDirac_sub_bvDirac_norm_le` |
| Section 5.2 (Proposition 15, Corollary 16, Proposition 17, Lemma 18) | [`Localization.lean`](Papers/arxiv_2106_00633/Localization.lean) | `tendstoStrictBV_and_nonempty_of_nonterminating`, `eventually_norm_dualCurve_le_outside_balls`, `localActiveIdx`, `eventually_localActiveIdx_biUnion`, `localizedMeas`, `localizedWeight`, `tendsto_localizedMeas_and_weight` |
| Section 5.2 (Lemma 19, Proposition 20, Lemma 21) | [`LocalEstimates.lean`](Papers/arxiv_2106_00633/LocalEstimates.lean) | `localized_jump_dist_le_sqrt_auxResidual`, `exists_idx_tHat_dist_le_sqrt_primalResidual`, `lumpedMeas`, `lumpedIterate`, `toC0Dual_sub_lumpedMeas` |
| Section 5.2 (Lemma 22, Theorem 23) | [`LinearResidual.lean`](Papers/arxiv_2106_00633/LinearResidual.lean) | `norm_obsOp_le_adjointLInfty_mul_toL1`, `auxResidual_sub_le_lumped`, `auxResidual_sub_le_min_lumped`, `auxResidual_le_linear_of_nondegenerate` |
| Section 5.2 (Lemma 24, eq. (5.17), Lemma 25) | [`IterateEstimates.lean`](Papers/arxiv_2106_00633/IterateEstimates.lean) | `norm_derivMeasure_sub_le_of_localActiveIdx`, `activeConstOffset`, `toL1_sub_norm_le_of_localActiveIdx` |
| Section 5.2 (Theorem 14, Lemma 25, Proposition 26, Theorem 27) | [`LinearIterates.lean`](Papers/arxiv_2106_00633/LinearIterates.lean) | `constOffset_and_weight_le_sqrt_auxResidual`, `toL1_sub_norm_le_unscaled`, `strictDist_iterates_le_linear`, `primalResidual_add_strictDist_le_linear`, `pdaj_finite_termination_or_linear_convergence` |
| Joint non-vacuity witness (Sections 2–5) | [`ConcreteInstance.lean`](Papers/arxiv_2106_00633/ConcreteInstance.lean) | `witK`, `witF`, `witUBar`, `witUBar_isBVMinimizer`, `wit_nondegenerate1`, `wit_isolated`, `wit_nondegenerate2`, `wit_exists_pdaj_sequence` |
| Formalization notes counterexamples (`## Formalization Notes`) | [`ErrataRateModel.lean`](Papers/arxiv_2106_00633/ErrataRateModel.lean), [`ErrataCounterexamples.lean`](Papers/arxiv_2106_00633/ErrataCounterexamples.lean) | `roflinK`, `roflinF`, `roflin_not_isBVMinimizer_of_activeSet`, `upperforres_literal_false_when_strict_interior`, `rate_literal_false_at_one`, `rate_missingL_false_at_two`, `convlocalized_cutoff_impossible`, `prop_convofjumpheights_step_false` |
| Paper entrypoint | [`../arxiv_2106_00633.lean`](Papers/arxiv_2106_00633/) | Public re-export of all modules |

## Canonical Shared Carriers

- Vector-valued bounded variation on $(0, T)$ and strict/weak\* convergence:
  `MeasureTheory.VectorIntervalBV` (`PaperLib.Analysis.BoundedVariation.VectorInterval.Basic`,
  `PaperLib.Analysis.BoundedVariation.VectorInterval.Compactness`).
- Bounded-variation vector Radon measures on $(0, T)$ and duality with $C_0((0, T); \mathbb{R}^d)$:
  `MeasureTheory.VectorMeasure.boundedVariationSubmodule`, `VectorMeasure.bvDirac`,
  `VectorMeasure.toC0Dual`, `VectorMeasure.TendstoWeakStar`
  (`PaperLib.MeasureTheory.Measure.VectorRieszMarkov`).
- Zero-at-infinity continuous functions and zero extensions:
  `ZeroAtInftyContinuousMap` (`C₀`), `ZeroAtInftyContinuousMap.extendZero`
  (`PaperLib.Topology.ContinuousMap.Cocompact.ZeroExtension`).
- First-order descent recurrences and Taylor expansion:
  `Optimization.quad_descent_le_anchored`, `Optimization.linear_descent_le_pow`
  (`PaperLib.Optimization.FirstOrder.DescentRecurrence`),
  `TauCeti.exists_pos_forall_abs_sub_taylorWithinEval_two_le`
  (`TauCeti.Analysis.Calculus.Taylor.Basic`).

## Formalization Notes

The notes below record verified mathematical discrepancies found in the compiled source
`SuperfastBV.tex` (`arXiv:2106.00633v1`, Philip Trautmann and
Daniel Walter, *"A fast Primal-Dual-Active-Jump method for minimization in
$\mathrm{BV}((0, T); \mathbb{R}^d)$"*). Each entry below is accompanied by a compiling
counterexample on canonical carriers satisfying all standing and local assumptions of the paper in
`ErrataCounterexamples.lean` (built on the concrete witness in
`ConcreteInstance.lean` and the 1D ROF+moment model in
`ErrataRateModel.lean`) and by the sharp amended statement proved in the
corresponding paper module.

---

### 1. Residual upper bound eq. (5.3) when $\|p_k\|_{\mathcal{C}} < \beta$ in Theorem 9

- **Source location:** `SuperfastBV.tex` L672 (Theorem 9, equation (5.3)) and proof line L688
  (`arXiv:2106.00633v1`).
- **Compiled statement:** For all $k \ge 1$ and $M_k > 0$ bounding $\|u\|_{\mathrm{BV}}$ on the
  sublevel set $E_{u_k}$, eq. (5.3) states
  $$r_j(u_k) \le \widehat{r}_j(u_k) \le M_k (\|p_k\|_{\mathcal{C}} - \beta).$$
- **Discrepancy:** Line L688 proves the exact inequality
  $\widehat{r}_j(u_k) \le \|\bar{u}'\|_{\mathcal{M}} (\|p_k\|_{\mathcal{C}} - \beta)$ (`auxResidual_le_mul_norm_derivMeasure_sub`)
  and then bounds $\|\bar{u}'\|_{\mathcal{M}} \le M_k$ without requiring
  $\|p_k\|_{\mathcal{C}} - \beta \ge 0$. When $u_k$ is a constant global minimizer ($\bar{u}' = 0$)
  whose dual variable satisfies the strict interior bound $\|p_k\|_{\mathcal{C}} < \beta$ allowed by
  Theorem 4, one has $\widehat{r}_j(u_k) = 0$ while
  $M_k (\|p_k\|_{\mathcal{C}} - \beta) < 0$ for every $M_k > 0$.
- **Counterexample (`ErrataCounterexamples.lean`):**
  `upperforres_literal_false_when_strict_interior` shows on `(witK, quadF 0, β = 1)` starting from
  `ActiveSet.empty 1 1` (trajectory existence in `wit_zeroTarget_exists_pdaj_sequence`) that all
  standing assumptions of Assumption 1 and Assumption 2 (**A1–A2**) hold, the
  step-$1$ iterate is the global minimizer $u_1 = 0$ with uniform sublevel bound
  $\|u\|_{\mathrm{BV}} \le 1$ on $E_{u_1}$, $\|p_1\|_{\mathcal{C}} = 0 < 1 = \beta$, and
  $\widehat{r}_j(u_1) = 0$, so $\widehat{r}_j(u_1) \le M_1 (\|p_1\|_{\mathcal{C}} - \beta)$ fails
  for every $M_1 > 0$.
- **Amended statement (`SublinearConvergence.lean`):**
  `auxResidual_le_mul_sub_of_sublevel` and `auxResidual_le_sublevelNormBound_mul_sub` prove the
  step-$k$ sublevel bound $r_j(u_k) \le \widehat{r}_j(u_k) \le M_k \max(\|p_k\|_{\mathcal{C}} - \beta, 0)$
  unconditionally for all $k \ge 1$, together with the literal bound
  $\widehat{r}_j(u_k) \le M_k (\|p_k\|_{\mathcal{C}} - \beta)$ whenever
  $\beta \le \|p_k\|_{\mathcal{C}}$ (including every pre-termination step and whenever
  $\mathcal{A}_k \neq \emptyset$).

---

### 2. Sublinear convergence bound eq. (5.4) in Theorem 9

- **Source location:** `SuperfastBV.tex` L675–677 (Theorem 9, equation (5.4)) and proof lines
  L694–696 (`arXiv:2106.00633v1`).
- **Compiled statement:** When Algorithm 1 does not terminate finitely, the paper states
  $$\widehat{r}_j(u_k) \le \frac{\widehat{r}_j(u_1)}{1 + q k}, \qquad
    q = \frac{1}{2} \min\!\left\{1,\; \frac{\widehat{r}_j(u_k)}{4 \|K\|_{\mathrm{BV}, Y}^2 M_0^2}\right\}$$
  for all $k \ge 1$.
- **Discrepancy:** Two algebraic slips enter between lines L694 and L696 and in the invocation of
  Dunn's lemma:
  1. **Index shift ($k$ vs. $k - 1$):** At $k = 1$, whenever the algorithm does not terminate
     finitely one has $\widehat{r}_j(u_1) > 0$ and $q > 0$, so
     $\widehat{r}_j(u_1) > \widehat{r}_j(u_1) / (1 + q \cdot 1)$. The recurrence starting at
     $k = 1$ yields denominator $1 + q (k - 1)$ rather than $1 + q k$.
  2. **Dropped Lipschitz constant $L$ (and step-dependent $\widehat{r}_j(u_k)$ vs. initial
     $\widehat{r}_j(u_1)$ in $q$):** In the transition from line L694 to line L695, the factor $L$
     from $\mathrm{Lip}(\nabla F) = L$ in Lemma 8 is omitted from the
     denominator of the second branch of the minimum. Taking $L$ sufficiently large makes the
     one-step decrease arbitrarily small relative to $\widehat{r}_j(u_1)$, falsifying even the
     index-shifted bound $\widehat{r}_j(u_k) \le \widehat{r}_j(u_1) / (1 + q(k - 1))$ at $k = 2$
     (both when $q$ is evaluated with $\widehat{r}_j(u_1)$ and when $q$ is evaluated with
     $\widehat{r}_j(u_2)$). In addition, Dunn's recurrence applies with a step-independent
     constant $q$ (with $\widehat{r}_j(u_1)$ in the numerator, since
     $\widehat{r}_j(u_k) / \widehat{r}_j(u_1) \le 1$).
- **Counterexamples (`ErrataCounterexamples.lean`):** On the 1D
  tracking-plus-moment ROF problem `roflinK : L²((0, 1); ℝ¹) →L[ℝ] L²((0, 1); ℝ¹) ×₂ ℝ`,
  $K u = (u, \langle (1 - 2t) e_0, u \rangle_{L^2})$,
  $F_L(y_1, y_2) = \tfrac{1}{2}\|y_1 - y_d\|_{L^2}^2 + \tfrac{L}{2} y_2^2$ with
  $y_d(t) = 120((t - \tfrac{1}{2})^2 - \tfrac{1}{12}) e_0$ and $\beta = \tfrac{1}{10}$:
  - All assumptions of Assumption 1 and Assumption 2 (**A1–A2**) hold
    (`roflinF_strictConvex`, `roflinF_contDiff`, `roflinF_hasLipschitzGrad`,
    `roflinF_locallyStronglyConvex`, `roflin_bvObjective_radiallyUnbounded`).
  - No finite-jump active-set iterate is a global minimizer
    (`roflin_not_isBVMinimizer_of_activeSet`), so any PDAJ sequence starting from
    `ActiveSet.empty 1 1` (existence in `roflin_exists_pdaj_sequence`) never terminates finitely.
  - `rate_literal_false_at_one`: gives a counterexample to eq. (5.4) at $k = 1$ for every $L > 0$, $M_0 > 0$,
    and $C_K > 0$.
  - `rate_missingL_false_at_two`: for $L = 10^{10}$, verifies the uniform sublevel bound
    $\|u\|_{\mathrm{BV}} \le 500$ on $E_{u_1}$ and $0 < \|K\|_{\mathrm{BV}, Y} \le 2$, and proves
    strict failure at $k = 2$ of the missing-$L$ bound with denominator $1 + q (2 - 1)$ for every
    valid bound $M_0 \in (0, 500]$ (both with $r_1$ and with $r_2$ inside $q$).
- **Amended statement (`SublinearConvergence.lean`):**
  `auxResidual_le_sublinear` proves the sharp $O(1/k)$ rate for all $k \ge 1$ with denominator
  $1 + q (k - 1)$ and constant
  $q = \tfrac{1}{2}\min\{1,\, \widehat{r}_j(u_1) / (L (4 C_{\mathcal{K}} M_0)^2)\}$ restoring the
  factor $L$ (and using $C_{\mathcal{K}} = \|\mathcal{K}_{\mathcal{M}}\| + 1$).

---

### 3. Boundary-cutoff existence and quantifier adjustment in Lemma 18

- **Source location:** `SuperfastBV.tex` L1067, L1071, L1080 (Lemma 18, `arXiv:2106.00633v1`).
- **Compiled statement & proof step:**
  1. Statement line L1067 writes $A^i_k \neq \emptyset$ "for all $k \in \mathbb{N}$", whereas
     Proposition 17 and proof line L1080 only establish the partition $A^i_k$ and nonemptiness
     $A^i_k \neq \emptyset$ for all sufficiently large $k \in \mathbb{N}$ (`∀ᶠ k in atTop`).
  2. Given the isolation radius $R > 0$ from eq. (5.8) (`SuperfastBV.tex` L912–915, where
     $(\bar{t}_i - R, \bar{t}_i + R) \subset (0, T)$ is required as an open subset of $I = (0, T)$),
     proof line L1071 fixes $i \in \{1, \dots, N\}$ and picks a cutoff $\chi \in C_0(I)$ satisfying
     $\chi(t) = 1$ for all $t \in (\bar{t}_i - R, \bar{t}_i + R)$ and $\chi(t) = 0$ on
     $(\bar{t}_j - R, \bar{t}_j + R)$ for $j \ne i$.
- **Discrepancy:** Condition (5.8) (`SuperfastBV.tex` L912–915) only ensures
  $(\bar{t}_i - R, \bar{t}_i + R) \subset (0, T)$, allowing the endpoints $\bar{t}_i \pm R$ to
  coincide with $0$ or $T$. When $\bar{t}_i - R = 0$ (or $\bar{t}_i + R = T$), no function
  $\chi \in C_0((0, T))$ can equal $1$ on the entire open interval $(\bar{t}_i - R, \bar{t}_i + R)$,
  since $\chi(t) \to 0$ as $t \to 0^+$ (or $t \to T^-$).
- **Counterexample (`ErrataCounterexamples.lean`):**
  `convlocalized_cutoff_impossible` shows on the nondegenerate 1D witness `(witK, witF, witUBar)`
  with $T = 1$, $\bar{t}_0 = \tfrac{1}{2}$ that `IsBVMinimizer`, `NondegenerateSourceAssump1`,
  `IsIsolatedMaximizers` with $(\sigma, R) = (1, \tfrac{1}{2})$, and `NondegenerateSourceAssump2`
  with $(R, \theta_0) = (\tfrac{1}{2}, 4)$ all hold, yet no $\chi \in C_0((0, 1); \mathbb{R})$
  satisfies $\chi(t) = 1$ for all $t \in (\bar{t}_0 - \tfrac{1}{2}, \bar{t}_0 + \tfrac{1}{2}) = (0, 1)$.
- **Repair (`Localization.lean`):** `tendsto_localizedMeas_and_weight` formalizes the eventual
  quantifier (`∀ᶠ k in atTop`) matching proof line L1080 and Proposition 17, and repairs the
  cutoff construction without strengthening hypotheses: shrinking the localization radius to
  $R / 2$ yields compactly contained balls
  $[\bar{t}_i - R / 2, \bar{t}_i + R / 2] \subset (\bar{t}_i - R, \bar{t}_i + R) \subset (0, T)$,
  on which a genuine Urysohn cutoff $\chi_i \in C_0((0, T); \mathbb{R})$ exists and equals $1$ on
  all active jumps for large $k$ (`isIsolatedMaximizers_half` and `tendsto_localizedMeas_and_weight`).

---

### 4. Omitted mean-value term in the proof of Proposition 26

- **Source location:** `SuperfastBV.tex` L1349 (proof of Proposition 26, `arXiv:2106.00633v1`).
- **Compiled proof step:** With $u_k = C_k + \sum_{i=1}^N \sum_{j \in A_k^i} \mu_j^k \mathbf{v}_j^k \chi_{t_j^k}$
  and lumped iterate
  $\tilde{u}_k = C_k + \sum_{i=1}^N \bigl(\sum_{j \in A_k^i} \mu_j^k\bigr) \bar{\mathbf{v}}_i \chi_{\bar{t}_i}$,
  line L1349 writes
  $$\|K(\tilde{u}_k - u_k)\|_Y \le \sum_{i=1}^N \sum_{j \in A_k^i} \mu_j^k \|\mathcal{K}(v_j^k - \bar{v}_i, 0)\|_Y.$$
- **Discrepancy:** Since $\mathcal{K}(\mu, c) = K(B(\mu, c))$ and
  $B(\delta_t \mathbf{v}, 0) = \mathbf{v} \chi_t - \frac{T - t}{T} \mathbf{v}$ subtracts the
  mean value of $\mathbf{v} \chi_t$, one actually has
  $$K(\bar{\mathbf{v}}_i \chi_{\bar{t}_i} - \mathbf{v}_j^k \chi_{t_j^k}) =
    \mathcal{K}(\bar{v}_i - v_j^k, 0) +
    K\!\left(\frac{T - \bar{t}_i}{T} \bar{\mathbf{v}}_i - \frac{T - t_j^k}{T} \mathbf{v}_j^k\right),$$
  so the literal inequality drops the constant-offset difference
  $K\!\left(\frac{T - \bar{t}_i}{T} \bar{\mathbf{v}}_i - \frac{T - t_j^k}{T} \mathbf{v}_j^k\right)$.
- **Counterexample (`ErrataCounterexamples.lean`):**
  `prop_convofjumpheights_step_false` evaluates both sides on the nondegenerate witness
  `(witK, witUBar)` for every $\varepsilon \in (0, \tfrac{1}{2})$ with $t = \tfrac{1}{2} - \varepsilon$,
  $u_k = \chi_t e_0$, and $\tilde{u}_k = \chi_{1/2} e_0 = \bar{u}$, showing
  $$\|K(\tilde{u}_k - u_k)\|_Y = \sqrt{\varepsilon^2 + \varepsilon^4} > \varepsilon^2 =
    \|\mathcal{K}(\delta_t e_0 - \delta_{1/2} e_0, 0)\|_Y.$$
- **Repair (`LinearIterates.lean`):** The proposition itself holds verbatim:
  `constOffset_and_weight_le_sqrt_auxResidual` bounds $\|K(\tilde{u}_k - u_k)\|_Y$ via
  $\|\tilde{u}_k - u_k\|_{L^1((0, T); \mathbb{R}^d)}$ and the $L^\infty$-adjoint bound
  `norm_obsOp_le_adjointLInfty_mul_toL1` (retaining the full jump-indicator difference without
  dropping the mean value), yielding the claimed $O(\sqrt{\widehat{r}_j(u_k)})$ estimate.

## Source & Attribution

- **Title**: *A fast Primal-Dual-Active-Jump method for minimization in $\mathrm{BV}((0,T);\mathbb{R}^d)$*
- **Author(s)**: Philip Trautmann, Daniel Walter
- **Copyright**: Copyright © 2021 Philip Trautmann, Daniel Walter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00633 (`arXiv:2106.00633v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
