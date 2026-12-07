# Block Sparse Signal Recovery via Minimizing the Block $q$-Ratio Sparsity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zhiyong Zhou, *"Block sparse signal recovery via minimizing the block
$q$-ratio sparsity"* (`arXiv:2103.07145v1`).

## Source & Attribution

- **Title**: *Block sparse signal recovery via minimizing the block $q$-ratio sparsity*
- **Author(s)**: Zhiyong Zhou
- **Copyright**: Copyright © 2021 Zhiyong Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.07145 (`arXiv:2103.07145v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, exact and stable/robust recovery theorems,
algorithmic reformulations, convex-concave procedure (CCP) ascent guarantees, and concrete toy
example of `arXiv:2103.07145v1` (`Block_sparse_signal_recovery_via_minimizing_block_q-ratio_sparsity.tex`):

- **Axiom profile**: Proved completely in Lean with standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero unproved
  conjecture hypotheses.
- **Section coverage**:
  - **Sections 1–2**: Mixed $\ell_2/\ell_q$-norms (`EuclideanSpace.blockLpNorm`), block $q$-ratio
    sparsity $k_q(z)$ for all $q \in [0, \infty]$ including limit laws as $q \to 0^+$, $q \to 1$,
    and $q \to \infty$, exponent antitonicity, range bounds $1 \le k_q(z) \le \|z\|_{2,0} \le M$,
    the $\ell_2$- and $\ell_{2,\infty}$-constrained $\ell_{2,1}/\ell_{2,q}$ minimization problems
    (`IsL2ConstrainedMin`, `IsL2TopConstrainedMin`), and the five-block noiseless toy example
    (`toyMatrix`, `toyMeas`, `toyParam`, unique global minimality at $t = 0$ for $q = 2$ and
    $q = \infty$).
  - **Section 3 (Noiseless & Constrained Recovery)**: Noiseless null space property
    (`BlockNullSpaceProp`, `isUniqueNoiselessMin_self_iff_blockNullSpaceProp`), kernel $q$-ratio
    sparsity sufficient conditions (Proposition 1: `exact_recovery_of_kernel_qRatioSparsity_gt`,
    `exact_recovery_of_lt_sInf_kernel_qRatioSparsity`), $q$-ratio block constrained minimal singular
    values (`Matrix.bcmsv`) with compact attainment and operator-norm upper bound, exact and
    compressible reconstruction error bounds under $\ell_2$-bounded and $\ell_{2,\infty}$-bounded
    noise (Theorem 1, Corollary 1, Theorem 2), and concrete $225 \times 226$ underdetermined
    compressed-sensing witnesses verifying joint satisfiability of all hypotheses.
  - **Section 3.2 (Unconstrained Recovery & Repaired KKT Analysis)**: Exact and compressible
    reconstruction error bounds for the unconstrained $\ell_{2,1}/\ell_{2,q}$ model (Theorem 3:
    `unconstrained_recovery_exact`; Theorem 4: `unconstrained_recovery_compressible`), a concrete
    $3600 \times 3601$ underdetermined joint witness (`unconstrainedRecovery_underdetermined_witness`),
    and a formal analysis of the intermediate KKT proof equations in Section 3.2 (`Errata.lean` and
    [Formalization Notes](#formalization-notes)), showing why Theorems 3 and 4 hold unconditionally
    as stated while repairing the omitted normalization constraint and Lagrange multiplier in the
    intermediate KKT equations.
  - **Section 4 (Algorithms)**: Equivalent change-of-variable fractional reformulations
    (`IsL2CvmMin`, `IsL2TopCvmMin`) and relaxed maximization reformulations (`IsL2MaxQ`,
    `IsL2TopMaxQ`) with bidirectional global-optimality equivalences, together with first-order
    Taylor/subgradient CCP surrogates (`ccpSurrogate`, `ccpTopSurrogate`) and one-step monotone
    objective ascent theorems for both finite $1 < q < \infty$ and $q = \infty$ under both noise
    models.
  - **Section 5 (Numerical Experiments)**: Empirical MATLAB Monte Carlo simulations on synthetic
    Gaussian and block-coherent random ensembles; contains no mathematical theorems or proofs.

## Module Structure & Source Mapping

| Module | Contents | Source Correspondence (`arXiv:2103.07145v1`) |
| :--- | :--- | :--- |
| `PaperLib.Analysis.Normed.BlockLp.Basic` | Block slices, `blockRestrict`, `blockSupport`, `blockL0Norm`, `blockLpNorm`, Hölder duality, Fréchet gradients, subgradients | Sections 1–2 & 4 (`\lVert \cdot \rVert_{2,q}`, $\nabla \lVert v \rVert_{2,q}$) |
| `PaperLib.Analysis.Normed.BlockLp.QRatioSparsity` | `blockQRatioSparsity`, limits at $0, 1, \infty$, antitonicity, `Matrix.bcmsv`, `IsBestBlockSparseApprox`, underdetermined BCMSV lower bound | Section 2 Definition 1, Section 3 Definition 2 (``), $x^k$ |
| `Papers.arxiv_2103_07145.Defs` | Problem predicates (`IsNoiselessMin`, `IsUniqueNoiselessMin`, `IsL2ConstrainedMin`, `IsL2TopConstrainedMin`, `IsUnconstrainedMin`), `BlockNullSpaceProp`, thresholds $B_q(k, x)$ and $B_{\kappa, q}(k, x)$, shared cone inequality | Equations `(\ref{blocknorm_ratio})`, `(\ref{DS})`, `(\ref{noiseless})`, `(\ref{nsp})`, `(\ref{constrained_model})` |
| `Papers.arxiv_2103_07145.ConstrainedRecovery` | Kernel $q$-ratio sparsity conditions, exact and compressible $\ell_2$ and $\ell_{2,\infty}$ recovery bounds, noiseless uniqueness, $225 \times 226$ underdetermined witnesses | Section 3 Proposition 1 (``), Theorem 1, Corollary 1, Theorem 2 (``–``) |
| `Papers.arxiv_2103_07145.UnconstrainedRecovery` | Radial optimality bound, residual and cone bounds, exact and compressible unconstrained recovery bounds, $3600 \times 3601$ underdetermined witness | Section 3.2 Theorem 3, Theorem 4 (``, ``) |
| `Papers.arxiv_2103_07145.Algorithms` | Change-of-variable and maximization equivalences, CCP surrogates and monotone ascent theorems, $5 \times 6$ toy example | Section 2 toy example (``), Section 4 `(\ref{cvm})`, `(\ref{cvm_DS})`, `(\ref{maxq})`, `(\ref{maxq_DS})`, Algorithm 1 `(\ref{ccp})` |
| `Papers.arxiv_2103_07145.Errata` | $17$-block counterexamples to Section 3.2 intermediate KKT equations and repaired active/zero-block KKT optimality conditions | Section 3.2 Proof of Theorem 3 (`(\ref{constained_modelNew})`, `(\ref{KKT})`) |
| `Papers.arxiv_2103_07145` | Root umbrella module re-exporting all formalization submodules | Full paper umbrella |

## Formalization Notes

All main recovery statements in `arXiv:2103.07145v1`—including Proposition 1, Theorem 1,
Corollary 1, Theorem 2, Theorem 3, and Theorem 4—hold unconditionally as stated. The notes below
document two intermediate proof-step discrepancies in Section 3.2 (Proof of Theorem 3) together with
concrete counterexamples and sharp repairs formalized in `Papers.arxiv_2103_07145.Errata`.

### 1. Omitted Sphere Normalization Constraint in the Reformulated Unconstrained Problem

- **Source location**: `arXiv:2103.07145v1`, Section 3.2 (Unconstrained Model), Proof of Theorem 3,
  eq. `(\ref{constained_modelNew})` (`Block_sparse_signal_recovery_via_minimizing_block_q-ratio_sparsity.tex`,
  lines 383–385).
- **Discrepancy**: Substituting $\alpha = z / \|z\|_{2,q}$ and $\beta = \|z\|_{2,q} \in \mathbb{R}^+$
  into the unconstrained objective $\frac{1}{2}\|y - Az\|_2^2 + \lambda \frac{\|z\|_{2,1}}{\|z\|_{2,q}}$
  requires restricting $\alpha$ to the unit $\ell_{2,q}$-sphere $\{\alpha \in \mathbb{R}^N : \|\alpha\|_{2,q} = 1\}$
  (which is invoked later in the same proof when writing *"since $\lVert \hat{\alpha}\rVert_{2,q} = 1$"*).
  As written in eq. `(\ref{constained_modelNew})`,
  $$\min_{\{\alpha \in \mathbb{R}^N,\, \beta \in \mathbb{R}^+\}} \frac{1}{2}\|y - \beta A\alpha\|_2^2 + \lambda \|\alpha\|_{2,1},$$
  the normalization constraint $\|\alpha\|_{2,q} = 1$ is omitted. Without this constraint, for any
  signal $x$ satisfying $Ax = y$ and any $\lambda > 0$, taking $\alpha(t) = t x$ and $\beta(t) = t^{-1}$
  keeps $\beta(t) A \alpha(t) = y$ constant while sending $\lambda \|\alpha(t)\|_{2,1} = t \lambda \|x\|_{2,1} \to 0$
  as $t \to 0^+$, so the unconstrained auxiliary objective has infimum $0$ and attains no minimum.
- **Lean witness**: `Papers.arxiv_2103_07145.errata_auxObj_tendsto_zero` in
  `Papers/arxiv_2103_07145/Errata.lean`.
- **Repair**: Restrict the minimization in eq. `(\ref{constained_modelNew})` to
  $\{\alpha \in \mathbb{R}^N, \beta \in \mathbb{R}^+ : \|\alpha\|_{2,q} = 1\}$.

### 2. Omitted Constraint Multiplier in the KKT Equation `(\ref{KKT})` and Intermediate Gradient Bounds

- **Source location**: `arXiv:2103.07145v1`, Section 3.2 (Unconstrained Model), Proof of Theorem 3,
  eq. `(\ref{KKT})` and the subsequent KKT norm inequalities
  (`Block_sparse_signal_recovery_via_minimizing_block_q-ratio_sparsity.tex`, lines 424–446).
- **Discrepancy**: Even when the normalization constraint $\|\alpha\|_{2,q} = 1$ is enforced in
  eq. `(\ref{constained_modelNew})`, forming the Lagrangian
  $$\mathcal{L}(\alpha, \beta, \nu) = \frac{1}{2}\|y - \beta A\alpha\|_2^2 + \lambda \|\alpha\|_{2,1} - \nu\bigl(\|\alpha\|_{2,q} - 1\bigr)$$
  and differentiating with respect to $\alpha$ at a minimizer $\hat{x} = \hat{\beta}\hat{\alpha}$
  ($\hat{\beta} = \|\hat{x}\|_{2,q} > 0$, $\|\hat{\alpha}\|_{2,q} = 1$) introduces a Lagrange
  multiplier $\nu$ for the sphere constraint $\|\alpha\|_{2,q} = 1$. Pairing the stationarity
  condition with $\hat{\alpha}$ and using Euler's homogeneity identity together with the radial KKT
  condition $\langle A\hat{\alpha}, \hat{\beta} A\hat{\alpha} - y\rangle = 0$ yields
  $\nu = \lambda \|\hat{\alpha}\|_{2,1}$, so the first-order optimality condition for $1 < q < \infty$
  is
  $$\hat{\beta} A^T(A\hat{x} - y) = -\lambda \left(g - \|\hat{\alpha}\|_{2,1} \nabla \|\hat{\alpha}\|_{2,q}\right), \qquad g \in \partial \|\hat{\alpha}\|_{2,1}.$$
  Equation `(\ref{KKT})` in `arXiv:2103.07145v1` omits the multiplier term $+\lambda \|\hat{\alpha}\|_{2,1} \partial \|\hat{\alpha}\|_{2,q}$,
  writing $\hat{\beta} A^T(A\hat{x} - y) = -\lambda \partial \|\hat{\alpha}\|_{2,1}$. Because of this
  missing term, eq. `(\ref{KKT})` and both intermediate inequalities derived from it in the proof—namely
  $$\hat{\beta}\|A^T(A\hat{x} - y)\|_{2,\infty} \le \lambda \qquad \text{and} \qquad \hat{\beta}\|A^T(A\hat{x} - y)\|_2 \ge \lambda \sqrt{\|\hat{\alpha}\|_{2,0}} \ge \lambda$$
  —do not hold in general at global minimizers satisfying all standing and local hypotheses of Theorem 3:
  1. **Concrete $17$-block counterexample** (`errataMatrix = I_{17}`, $q = 2$, $\lambda = 1/20$,
     $k = 17$, $\kappa = 1/2$, $\varepsilon = 0$, $x = y = (67/125, 53/250, \dots, 53/250)^T$, and
     global minimizer $\hat{x} = (3/5, 1/5, \dots, 1/5)^T$):
     - All hypotheses of Theorem 3 hold (`errata_all_theorem3_hypotheses`, `isUnconstrainedMin_errataMinimizer`).
     - With $\hat{\beta} = \|\hat{x}\|_{2,2} = 1$ and $\hat{\alpha} = \hat{x}$, the KKT equality
       $\hat{\beta} A^T(A\hat{x} - y) = -\lambda g$ fails for every active-block subgradient $g$
       (`errata_kkt_eq_false`).
     - The intermediate upper bound fails: $\hat{\beta}\|A^T(A\hat{x} - y)\|_{2,\infty} = 8/125 > 1/20 = \lambda$
       (`errata_kkt_top_bound_false`).
     - The intermediate lower bound fails: $\hat{\beta}\|A^T(A\hat{x} - y)\|_2 = 2/25 < \sqrt{17}/20 = \lambda \sqrt{\|\hat{\alpha}\|_{2,0}}$
       (`errata_kkt_l2_bound_false`).
  2. **Underdetermined noiseless counterexample** (`unconstrainedRecovery_underdetermined_witness`
     with $3600 \times 3601$ matrix `A`, $\varepsilon = 0$, $\lambda = 1$, and $\hat{x} = x$):
     - $A\hat{x} - y = 0$, so $\hat{\beta}\|A^T(A\hat{x} - y)\|_2 = 0 < 1 = \lambda \le \lambda \sqrt{\|\hat{\alpha}\|_{2,0}}$
       (`errata_noiseless_kkt_l2_bound_false`).
- **Repaired KKT statement and proof of Theorems 3–4**:
  - For any finite $1 < q$ and any global minimizer $\hat{x}$ (`IsUnconstrainedMin A y (ENNReal.ofReal q) lam xHat`),
    with $\hat{\beta} = \|\hat{x}\|_{2,q}$ and $\hat{\alpha} = \hat{\beta}^{-1} \hat{x}$:
    - On every active block $j_0$ ($\hat{x}[j_0] \neq 0$):
      $$\hat{\beta} (A^T(A\hat{x} - y))[j_0] = -\lambda \left(\frac{\hat{\alpha}[j_0]}{\|\hat{\alpha}[j_0]\|_2} - \|\hat{\alpha}\|_{2,1} (\nabla \|\hat{\alpha}\|_{2,q})[j_0]\right)$$
      (`Papers.arxiv_2103_07145.repaired_unconstrained_kkt_of_ne`, verified on `errataMinimizer` in
      `errata_satisfies_repaired_kkt`).
    - On every zero block $j_0$ ($\hat{x}[j_0] = 0$, for $\lambda \ge 0$):
      $$\hat{\beta} \|(A^T(A\hat{x} - y))[j_0]\|_2 \le \lambda$$
      (`Papers.arxiv_2103_07145.repaired_unconstrained_kkt_of_eq`).
  - Moreover, Theorem 3 (`unconstrained_recovery_exact`) and Theorem 4 (`unconstrained_recovery_compressible`)
    do not require eq. `(\ref{KKT})` or the upper bound on $\lambda / \|\hat{x}\|_{2,q}$: comparing
    the unconstrained objective at $\hat{x}$ directly with its value at $x$ yields
    $$\|A\hat{x} - y\|_2 \le \sqrt{\|\varepsilon\|_2^2 + 2 k_q(x)^{1 - 1/q}\lambda},$$
    which together with $\|A(\hat{x} - x)\|_2 \le \|A\hat{x} - y\|_2 + \|\varepsilon\|_2$ and
    $\beta_{q,s}(A) \le \|A\|_2$ (`Matrix.bcmsv_le_opNorm`) proves both Theorem 3 and Theorem 4
    directly (`Papers.arxiv_2103_07145.unconstrained_cone_and_residual`,
    `Papers.arxiv_2103_07145.unconstrained_recovery_exact`,
    `Papers.arxiv_2103_07145.unconstrained_recovery_compressible`).
