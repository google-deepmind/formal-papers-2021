# Interpolation Estimator for Infinite Sets of Random Vectors (`arXiv:2111.02141v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anatoli Torokhti, *"Interpolation Estimator for Infinite Sets of Random
Vectors"* (`arXiv:2111.02141v1`, 2021). All definitions, lemmas, theorems, counterexamples, and
amended results are verified with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Overview & Scope

The paper constructs a $p$-th order nonlinear interpolation filter
$$F_{(p)}(y) = \sum_{j=1}^p T_j R_j Q_j(y)$$
for estimating infinite sets of zero-mean random vectors $x \in L^2(\Omega, \mathbb{R}^m)$ from
observed random vectors $y \in L^2(\Omega, \mathbb{R}^n)$ by interpolating the cross-moments
$E_{x_k w_{kk}} = E_{F_{(p)}(y_k) w_{kk}}$ across sample pairs $(x_1, y_1), \dots, (x_p, y_p)$
and orthogonalizing the transformed channels $w_{jk} = R_j Q_j(y_k)$ via sequential matrix
Gram–Schmidt orthogonalization.

Every compiled definition, numbered example (`Example 1`), lemma, theorem, and corollary across
Sections 1–3 of `arXiv:2111.02141v1` (Section 4 is the Conclusion) is formalized on canonical
`Mathlib` and `PaperLib` carriers (`MeasureTheory.Lp (EuclideanSpace ℝ m) 2 μ`, `Matrix m n ℝ`,
`Matrix.pinv`, `CFC.sqrt`, and `ContinuousLinearMap`), together with the parameter-shift choice
(Section 2.4.1(i)), the parameter-space $\varepsilon$-net transfer (Section 2.4.2), and the
discrete-time window-shift and sample-covariance model (Section 3.1). The informal illustrative
Volterra-type integral formulas in Section 2.4.1(ii)–(iii) (which state no theorems and use
informal vector-product notation) and the numerical image-simulation tables and figures in
Section 3 are omitted. Where unamended statements in Sections 2.1 and 2.3 fail under the paper's
standing hypotheses, explicit counterexamples and amended theorems are proved and documented in
`## Formalization Notes`.

## Module Map

### `Papers.arxiv_2111_02141`

- `Papers/arxiv_2111_02141/FilterModel.lean`: `L²` cross-moment bilinear calculus, zero-mean random
  vectors, the $p$-th order interpolation filter $F_{(p)}$, interpolation conditions, stacked
  block-signal normal equations, recognizer discontinuity obstructions, and product-space Tonelli
  identities (Sections 1.2–1.3).
- `Papers/arxiv_2111_02141/FilterDetermination.lean`: mutual orthogonality, Example 1 on $[0, 1]$,
  sequential matrix Gram–Schmidt orthogonalization, disproof and repair of the operator linear
  independence condition, exact Moore–Penrose pseudoinverse parameterization of gain matrices $T_j$,
  block-diagonal decoupling, and unconditional filter existence (Sections 2.1–2.2).
- `Papers/arxiv_2111_02141/ErrorAnalysis.lean`: squared-$L^2$ $\varepsilon$-nets, asymptotic
  optimality relative to the individual Wiener filter $P_p$, exact Pythagorean excess-error
  decomposition, amended Corollary 1, repaired general and zero-slack Theorem 3 error bounds,
  unconditional slack convergence via `CFC.sqrt` continuity, amended Theorem 2 asymptotic
  optimality, and filter order monotonicity (Section 2.3).
- `Papers/arxiv_2111_02141/ChoicesAndApplications.lean`: explicit finite-probability counterexamples
  to unamended Section 2.3 claims, transform operator choices and Lipschitz $\varepsilon$-net
  transfer from compact parameter domains (Section 2.4), and causal window-shift operators and
  maximum-likelihood sample covariance matrices (Section 3).

### Reusable `PaperLib` Modules

- `PaperLib/Probability/Moments/VectorFiltering/CrossMoment.lean`: `L²` cross-moment matrices
  $E_{xy} = \int x(\omega) y(\omega)^\top \, d\mu(\omega)$, left matrix multiplication on
  `Lp (EuclideanSpace ℝ n) 2 μ`, Cauchy–Schwarz Frobenius bounds, positive semi-definiteness of
  $E_{yy}$, Moore–Penrose pseudoinverse and `CFC.sqrt` identities, and discrete empirical measures.
- `PaperLib/Probability/Moments/VectorFiltering/WienerProjection.lean`: mutually orthogonal vector
  tuples, sequential matrix Gram–Schmidt orthogonalization, Wiener filter gain matrices and
  projections $P_p(x)$, exact Pythagorean excess-error identities, optimality among all linear
  combinations, and gain continuity on positive-definite matrices.

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of
Anatoli Torokhti, *"Interpolation Estimator for Infinite Sets of Random Vectors"*
(`arXiv:2111.02141v1`, `interpolation_filter_signal_process_rev.tex`).
Each entry below cites the exact compiled location in `arXiv:2111.02141v1`, gives a compiling
counterexample under the paper's standing assumptions, and points to the amended theorem proved
under standard Lean axioms.

### 1. Section 2.1, Lemma 1: Operator Linear Independence Condition (Eq. (11)) and Eq. (10) Subscript

- **Compiled location:** `interpolation_filter_signal_process_rev.tex`, Section 2.1, Lemma 1,
  displayed condition Eq. (11), and displayed equation Eq. (10).
- **Source statement:** Lemma 1 assumes that for every $k = 1, \dots, p$, the random signals
  $\mathbf{v}_{1k}, \dots, \mathbf{v}_{pk} \in L^2(\Omega, \mathbb{R}^n)$ satisfy the operator
  linear independence condition Eq. (11): for bounded linear operators
  $\mathcal{G}_{1k}, \dots, \mathcal{G}_{pk} : L^2(\Omega, \mathbb{R}^n) \to L^2(\Omega, \mathbb{R}^n)$,
  $$\mathcal{G}_{1k}(\mathbf{v}_{1k}) + \dots + \mathcal{G}_{p-1,k}(\mathbf{v}_{p-1,k}) + \mathcal{G}_{pk}(\mathbf{v}_{pk}) = \boldsymbol{\vartheta} \iff \mathcal{G}_{1k} = \dots = \mathcal{G}_{pk} = 0.$$
  In addition, Eq. (10) writes
  $K_{i\ell} = E_{v_{i\ell} w_{\ell k}} E_{w_{\ell k} w_{\ell k}}^\dagger + M_{i\ell}(I - E_{w_{\ell k} w_{\ell k}} E_{w_{\ell k} w_{\ell k}}^\dagger)$
  with second index $\ell$ instead of $k$ in $E_{v_{i\ell} w_{\ell k}}$.
- **Discrepancy:** Whenever $p \ge 1$ and $\dim L^2(\Omega, \mathbb{R}^n) \ge 2$, no tuple
  $(\mathbf{v}_{1k}, \dots, \mathbf{v}_{pk})$ can satisfy Eq. (11). Indeed, even for $p = 1$, if
  $\mathbf{v}_{1k} = \boldsymbol{\vartheta}$ then $\mathcal{G}_{1k} = I$ violates Eq. (11), while
  if $\mathbf{v}_{1k} \ne \boldsymbol{\vartheta}$ then $\dim L^2(\Omega, \mathbb{R}^n) \ge 2$
  yields a nonzero continuous linear functional $\varphi$ with $\varphi(\mathbf{v}_{1k}) = 0$, so
  the nonzero rank-one operator $\mathcal{G}_{1k}(\mathbf{u}) = \varphi(\mathbf{u}) \mathbf{v}_{1k}$
  (with $\mathcal{G}_{jk} = 0$ for $j \ge 2$) satisfies
  $\sum_{j=1}^p \mathcal{G}_{jk}(\mathbf{v}_{jk}) = \boldsymbol{\vartheta}$ while
  $\mathcal{G}_{1k} \ne 0$. Furthermore, mutual orthogonality of the Gram–Schmidt iterates
  Eq. (12) holds unconditionally without Eq. (11), bounded linear operator realization holds
  columnwise under ordinary $\mathbb{R}$-linear independence of
  $(\mathbf{v}_{1k}, \dots, \mathbf{v}_{pk})$ and uniformly in $k$ under per-channel
  $\mathbb{R}$-linear independence across $k = 1, \dots, p$, and the cross-moment subscript in
  Eq. (10) should be $E_{v_{ik} w_{\ell k}}$.
- **Counterexample & repair:**
  - Disproof (for all $p \ge 1$):
    `Papers.arxiv_2111_02141.not_operatorLinearIndependent_of_rank_ge_two` (for arbitrary spaces
    with $\dim L^2(\mu, \mathbb{R}^n) \ge 2$) and
    `Papers.arxiv_2111_02141.not_exists_operatorLinearIndependent_of_rank_ge_two` (explicit
    witness on `empiricalMeasure 2`) in `Papers/arxiv_2111_02141/FilterDetermination.lean`.
  - Repairs: `Papers.arxiv_2111_02141.gramSchmidtGainMat`,
    `Papers.arxiv_2111_02141.mutuallyOrthogonalSignals_gramSchmidtOrthogonalize`,
    `Papers.arxiv_2111_02141.exists_operators_gramSchmidtOrthogonalize_at`,
    `Papers.arxiv_2111_02141.exists_operators_gramSchmidtOrthogonalize`,
    `Papers.arxiv_2111_02141.exists_interpolationFilter_of_linearIndependent` (the non-degenerate
    $p$-channel construction under per-channel $\mathbb{R}$-linear independence), and
    `Papers.arxiv_2111_02141.exists_interpolationFilter_unconditional` (which establishes
    unconditional filter existence by setting $\mathcal{R}_0 = \mathrm{id}$ and
    $\mathcal{R}_j = 0$ for $j \ge 1$) in
    `Papers/arxiv_2111_02141/FilterDetermination.lean`.

### 2. Section 2.3, Corollary 1 (Eq. (26)): Sample-Point Error Identity When $\mathbf{w}_{jk} \ne \mathbf{w}_{jj}$

- **Compiled location:** `interpolation_filter_signal_process_rev.tex`, Section 2.3, Corollary 1,
  displayed equation Eq. (26).
- **Source statement:** For $K_X = S_X = \{\mathbf{x}_1, \dots, \mathbf{x}_p\}$ and
  $K_Y = S_Y = \{\mathbf{y}_1, \dots, \mathbf{y}_p\}$ and any $k \in \{1, \dots, p\}$,
  Corollary 1 states:
  $$\|\mathbf{x}_k - \mathcal{F}_{(p)}(\mathbf{y}_k)\|_E^2 = \|\mathbf{x}_k - \mathcal{P}_p(\mathbf{y}_k)\|_E^2 + \sum_{j=1}^p \left\|(E_{x_j w_j} - E_{x_k w_j})(E_{w_j w_j}^{1/2})^\dagger\right\|^2,$$
  identifying $\mathbf{w}_j = \mathbf{w}_{jk}$ with $\mathbf{w}_{jj}$ in its proof.
- **Discrepancy:** At input $\mathbf{y}_k$, the $j$-th filter channel evaluates
  $\mathbf{w}_{jk} = \mathcal{R}_j \mathcal{Q}_j(\mathbf{y}_k)$ rather than
  $\mathbf{z}_j = \mathbf{w}_{jj} = \mathcal{R}_j \mathcal{Q}_j(\mathbf{y}_j)$, whereas $T_j$ in
  Eq. (14) is defined from $(\mathbf{x}_j, \mathbf{z}_j)$. Consequently, the $j$-th
  Pythagorean excess term is
  $\|T_j E_{w_{jk} w_{jk}}^{1/2} - E_{x_k w_{jk}}(E_{w_{jk} w_{jk}}^{1/2})^\dagger\|^2$, which
  reduces to $\|(E_{x_j w_{jj}} - E_{x_k w_{jj}})(E_{w_{jj} w_{jj}}^{1/2})^\dagger\|^2$ only when
  $\mathbf{w}_{jk} = \mathbf{w}_{jj}$ for all $j = 1, \dots, p$.
- **Counterexample & repair:**
  - Counterexample on `empiricalMeasure 4`:
    `Papers.arxiv_2111_02141.not_sourceCorollary1_errorFormula` in
    `Papers/arxiv_2111_02141/ChoicesAndApplications.lean`.
  - Repaired exact Pythagorean error decomposition:
    `Papers.arxiv_2111_02141.interpEstimator_error_eq_general` and
    `Papers.arxiv_2111_02141.interpEstimator_error_eq_of_const_transform` in
    `Papers/arxiv_2111_02141/ErrorAnalysis.lean`.

### 3. Section 2.3, Theorem 3 (Eq. (20)): Missing Norm-Squared Factors, $\mathbf{z}_k$ vs. $\mathbf{w}_k$ Mismatch, Spurious $\lambda_E$ Factor, and $\varepsilon$-Net Quantifier Gap

- **Compiled location:** `interpolation_filter_signal_process_rev.tex`, Section 2.3, Theorem 3,
  displayed definitions Eqs. (18)–(19), unnumbered displays defining $D_k$, $C$, $J_0$, $E_k$,
  and displayed inequality Eq. (20), together with Eqs. (21)–(25) and the five unnumbered displays
  in the proof of Theorem 3.
- **Source statement:** For compact sets $K_X, K_Y$ with $\varepsilon_X$-net
  $S_X = \{\mathbf{x}_k\}_{k=1}^p$ and $\varepsilon_Y$-net $S_Y = \{\mathbf{y}_k\}_{k=1}^p$,
  $\mathbf{z}_k := \mathbf{w}_{kk}$, and $\mathbf{w}_k = \mathcal{R}_k \mathcal{Q}_k(\mathbf{y})$,
  Theorem 3 states:
  $$\|\mathbf{x} - \mathcal{F}_{(p)}(\mathbf{y})\|_E^2 \le \|\mathbf{x} - \mathcal{P}_p(\mathbf{y})\|_E^2 + \sum_{k=1}^p \left(\varepsilon_X \|\mathbf{w}_k\|_E^2 E_k + \varepsilon_Y D_k\right) + C,$$
  with $D_k = \lambda_E \lambda_Q \hat{R}_k [\|\mathbf{x}\|_E^2 E_k + \|E_{x_k w_k}\|^2] \|E_{w_k w_k}^{1/2}\|^2$,
  $C = \sum_{k=1}^p \|A_k(I - E_{w_k w_k} E_{w_k w_k}^\dagger)\|^2 \|E_{w_k w_k}^{1/2}\|^2$, and
  $E_k = \|(E_{w_k w_k}^{1/2})^\dagger\|^2$.
- **Discrepancy:** Six discrepancies arise in the derivation (Eqs. (21)–(25) and the subsequent
  unnumbered proof displays) and final bound Eq. (20):
  1. **Missing Cauchy–Schwarz multipliers:** Expanding the squared Frobenius norm of the four-term
     decomposition in Eqs. (23)–(25) omits the Cauchy–Schwarz squared-norm multiplier (`4` in
     general, or `3` when $A_k = 0$).
  2. **$\varepsilon$-net quantifier gap ($\forall k$ vs. $\exists k$):** The first three unnumbered
     proof displays after Eq. (25) apply $\|\mathbf{x}_k - \mathbf{x}\|_E^2 \le \varepsilon_X$ and
     $\|\mathbf{y}_k - \mathbf{y}\|_E^2 \le \varepsilon_Y$ simultaneously for every
     $k = 1, \dots, p$, whereas Definition 3 ($\varepsilon$-net) only guarantees that there exists
     at least one index $k$ satisfying each bound.
  3. **$\mathbf{z}_k$ vs. $\mathbf{w}_k$ substitution in the $\varepsilon_X$ term and $D_k$:**
     The second unnumbered proof display after Eq. (25) bounds
     $\|E_{x_k z_k} - E_{x z_k}\|^2 \le \varepsilon_X \|\mathbf{z}_k\|_E^2$, while Eq. (20)
     replaces $\|\mathbf{z}_k\|_E^2$ by $\|\mathbf{w}_k\|_E^2$ (note that multiplying by
     $\|E_{w_k w_k}^{1/2}\|^2$ in the fourth unnumbered display is unnecessary because
     $E_{w_k w_k}^\dagger E_{w_k w_k}^{1/2} = (E_{w_k w_k}^{1/2})^\dagger$ already has squared
     Frobenius norm $E_k$, and Lean's repaired bound omits $\|E_{w_k w_k}^{1/2}\|^2$ on the
     $\varepsilon_X$ and $\|\mathbf{x}\|_E^2 E_k$ terms). Likewise, the fourth unnumbered display
     and $D_k$ replace $\|E_{x_k z_k}\|^2$ from Eq. (24) with $\|E_{x_k w_k}\|^2$.
  4. **Spurious $\lambda_E$ factor:** The third unnumbered proof display after Eq. (25) inserts a
     spurious factor $\lambda_E$ when bounding $\|\mathbf{z}_k - \mathbf{w}_k\|_E^2$, even though
     $\|\mathbf{z}_k - \mathbf{w}_k\|_E^2 \le \varepsilon_Y \lambda_Q \hat{R}_k$ does not involve
     $\lambda_E$; this spurious $\lambda_E$ propagates into the fourth/fifth unnumbered displays
     and $D_k$.
  5. **Slack projector mismatch:** Eq. (23) and the fourth unnumbered proof display use the slack
     projector $I - E_{z_k z_k} E_{z_k z_k}^\dagger$, whereas the fifth unnumbered display and $C$
     in Eq. (20) replace $\mathbf{z}_k$ by $\mathbf{w}_k$.
  6. **Unstated orthogonality at $\mathbf{y}$:** The Pythagorean splitting in Eqs. (21)–(22)
     requires mutual orthogonality of $\{\mathbf{w}_k\}_{k=1}^p$ at the input $\mathbf{y}$, not
     only at the sample nodes $\mathbf{y}_k$.
- **Counterexamples & repair:**
  - Counterexamples on `empiricalMeasure 4` (zero-slack and nonzero-slack regimes):
    `Papers.arxiv_2111_02141.not_sourceTheorem3_bound` and
    `Papers.arxiv_2111_02141.not_sourceTheorem3_bound_nonzeroSlack` in
    `Papers/arxiv_2111_02141/ChoicesAndApplications.lean`.
  - Repaired upper bounds:
    `Papers.arxiv_2111_02141.interpEstimator_error_le_repaired` and
    `Papers.arxiv_2111_02141.interpEstimator_error_le_zeroSlack` in
    `Papers/arxiv_2111_02141/ErrorAnalysis.lean`.

### 4. Section 2.3, Theorem 2 (Eq. (17)): Unconditional Convergence as $\varepsilon_X, \varepsilon_Y \to 0$

- **Compiled location:** `interpolation_filter_signal_process_rev.tex`, Section 2.3, Theorem 2,
  displayed limit Eq. (17), and proof following Theorem 3.
- **Source statement:** For compact sets $K_X, K_Y$ with $\varepsilon_X$-net
  $S_X = \{\mathbf{x}_k\}_{k=1}^p$ and $\varepsilon_Y$-net $S_Y = \{\mathbf{y}_k\}_{k=1}^p$,
  Theorem 2 states:
  $$\|\mathbf{x} - \mathcal{F}_{(p)}(\mathbf{y})\|_E^2 \to \|\mathbf{x} - \mathcal{P}_p(\mathbf{y})\|_E^2 \quad \text{as} \quad \varepsilon_X, \varepsilon_Y \to 0,$$
  deducing this from Eq. (20) and
  $A_k(I - E_{z_k z_k} E_{z_k z_k}^\dagger) E_{w_k w_k}^{1/2} \to 0$ as $\varepsilon_Y \to 0$ without
  assuming uniform positive definiteness of $E_{w_k w_k}$, continuity of $\mathcal{Q}_k$ at
  $\mathbf{y}$, or convergence of all sample nodes to $(\mathbf{x}, \mathbf{y})$.
- **Discrepancy:** Two obstructions prevent Eq. (17) from holding without additional hypotheses:
  1. **Sample-node gains vs. input-optimal gains on multi-point sets:** Both $\mathcal{P}_p(\mathbf{y})$
     and $\mathcal{F}_{(p)}(\mathbf{y})$ act on the same fixed channels
     $\mathbf{w}_j = \mathcal{R}_j \mathcal{Q}_j(\mathbf{y})$, but $\mathcal{F}_{(p)}$ uses fixed
     sample-node gains $T_j$ calibrated at $(\mathbf{x}_j, \mathbf{y}_j)$ whereas
     $\mathcal{P}_p(\mathbf{y})$ uses the input-optimal gains $E_{x w_j} E_{w_j w_j}^\dagger$.
     For $p \ge 2$ on a finite compact set where $S_X = K_X$ and $S_Y = K_Y$ form exact $0$-nets
     (so $\varepsilon_X = \varepsilon_Y = 0$ identically), the mismatch between sample-node gains and
     input-optimal gains leaves $\|\mathbf{x} - \mathcal{F}_{(p)}(\mathbf{y})\|_E^2$ strictly
     larger than $\|\mathbf{x} - \mathcal{P}_p(\mathbf{y})\|_E^2$. In particular, the Lean witness
     (`not_sourceTheorem2_asymptoticOptimality_multiPoint`) takes $p = 2$ with
     $K_X = S_X = \{0, s_1\}$, $K_Y = S_Y = \{s_0, s_1\}$, $\mathcal{Q}_0 = \mathrm{id}$,
     $\mathcal{Q}_1 = 0$, and $\mathcal{R}_0 = \mathcal{R}_1 = \mathrm{id}$, giving
     $\|\mathbf{s}_1 - \mathcal{P}_2(\mathbf{s}_1)\|_E^2 = 0$ while
     $\|\mathbf{s}_1 - \mathcal{F}_{(2)}(\mathbf{s}_1)\|_E^2 = 1$ identically as
     $\varepsilon_X, \varepsilon_Y \to 0$.
  2. **Singularity of $E_{w_k w_k}$:** Even for $p = 1$ with $\mathcal{Q}_1 = \mathcal{R}_1 = \mathrm{id}$,
     if $\mathbf{y}^{(k)} \to \mathbf{y}$ where $E_{y^{(k)} y^{(k)}}$ is positive definite for
     every $k$ while the limit matrix $E_{y y}$ is singular, the Moore–Penrose pseudoinverse
     $E_{y^{(k)} y^{(k)}}^\dagger$ diverges and $\|\mathbf{x} - \mathcal{F}_{(1)}(\mathbf{y})\|_E^2$
     remains strictly larger than $\|\mathbf{x} - \mathcal{P}_1(\mathbf{y})\|_E^2$ for every $k$.
- **Counterexamples & repair:**
  - Counterexamples on `empiricalMeasure 4`:
    `Papers.arxiv_2111_02141.not_sourceTheorem2_asymptoticOptimality_multiPoint` and
    `Papers.arxiv_2111_02141.not_sourceTheorem2_asymptoticOptimality_singular` in
    `Papers/arxiv_2111_02141/ChoicesAndApplications.lean`.
  - Repaired asymptotic optimality theorem:
    `Papers.arxiv_2111_02141.tendsto_interpEstimator_error_repaired` in
    `Papers/arxiv_2111_02141/ErrorAnalysis.lean`, establishing convergence under sample convergence
    $(\mathbf{x}_{a,k}, \mathbf{y}_{a,k}) \to (\mathbf{x}, \mathbf{y})$, continuity of
    $\mathcal{Q}_k$ at $\mathbf{y}$, and positive definiteness of $E_{w_k w_k}$.

## Source & Attribution

- **Title:** Interpolation Estimator for Infinite Sets of Random Vectors
- **Author:** Anatoli Torokhti
- **Source:** `arXiv:2111.02141v1` (`https://arxiv.org/abs/2111.02141`)
- **Copyright:** Copyright © 2021 Anatoli Torokhti
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  `https://creativecommons.org/licenses/by/4.0/`, legal code at
  `https://creativecommons.org/licenses/by/4.0/legalcode`), provided without warranties
  (see CC BY 4.0 Section 5).
- **Adaptation notice:** This repository contains an adapted work (AI-generated Lean 4
  formalization and accompanying documentation) derived from the source preprint above. No
  endorsement by the original author is implied.
