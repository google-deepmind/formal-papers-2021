# Formalization of `arXiv:2109.01467`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *Semi-Implicit Neural Solver for Time-dependent Partial Differential Equations*
**Authors:** Suprosanna Shit, Ivan Ezhov, Leon Mächler, Abinav R., Jana Lipkova, Johannes C. Paetzold, Florian Kofler, Marie Piraud, and Bjoern H. Menze (2021)
**Source:** [arXiv:2109.01467](https://arxiv.org/abs/2109.01467) (`arXiv:2109.01467v1`)
**Umbrella module:** `Papers.arxiv_2109_01467` (`Papers/arxiv_2109_01467.lean`)

## Formalization Notes

**Paper:** Suprosanna Shit, Ivan Ezhov, Leon Mächler, Abinav R., Jana Lipkova, Johannes C. Paetzold, Florian Kofler, Marie Piraud, and Bjoern H. Menze, *"Semi-Implicit Neural Solver for Time-dependent Partial Differential Equations"*, `arXiv:2109.01467v1` (2021-09-03), https://arxiv.org/abs/2109.01467.

During the Lean 4 formalization of `arXiv:2109.01467v1`, two statement discrepancies were identified in Section 2.2 and Appendix A (Lemma 4 and Corollary 5), both stemming from a reversed inequality direction in the final step of the proof of Lemma 4. Each item below cites the exact compiled source location in `arXiv:2109.01467v1`, explains the mathematical discrepancy, links to a machine-checked counterexample on a discretized linear diffusion PDE satisfying all standing assumptions of the paper, and records the sharp repaired Lean theorems. Minor typographical and notational points are noted separately at the end.

---

### 1. Lemma 4 — Omitted Norm Condition on the Learned Operators $\mathbb{H}$

1. **Compiled source location (`arXiv:2109.01467v1`)**:
   - Statement (`02_methodology.tex`, lines 100–104):
     > **Lemma 4.** *For a choice of $\Delta x, \Delta t$ and $\theta$, if $L$ is a valid iterator, $L'$ is also a valid iterator.*
   - Proof (`04_appendices.tex`, lines 20–32):
     After deriving the valid spectral-norm decomposition and bound (lines 23–25)
     $$\rho(L') \le \|L'\| = \left\|G \sum_{i=1}^N \Lambda_i (D_i - d_i I - H_i) + G \sum_{i=1}^N (\Lambda_i H_i) L\right\| \le \|G\| \sum_{i=1}^N \|\Lambda_i\|\,\|D_i - d_i I - H_i\| + \|G\| \sum_{i=1}^N \|\Lambda_i\|\,\|H_i\|\,\|L\|,$$
     lines 26–31 assume $\|\Lambda_i\| < \bigl(\sum_j \|D_j - d_j I\|\bigr)^{-1}$ from $\|L\| < 1$ and conclude
     $$\rho(L') < \frac{1}{\sum_{j=1}^N \|D_j - d_j I\|} \sum_{i=1}^N \bigl(\|D_i - d_i I - H_i\| + \|H_i\|\bigr) < 1 \quad \text{[Invoking triangular inequality]}.$$

2. **Mathematical explanation**:
   - In Lemma 4, the linear operators $\mathbb{H} = \{H_i\}_{i=1}^N$ (satisfying $H_i 0 = 0$) are unconstrained in norm, so scaling $H_i$ can make the spectral radius $\rho(L')$ of $L' = L + G \sum_{i=1}^N \Lambda_i H_i (L - I)$ arbitrarily large even when $\|L\| < 1$ and $\|\Lambda_i\| < \bigl(\sum_{j=1}^N \|D_j - d_j I\|\bigr)^{-1}$.
   - Specifically, in lines 28–30 of `04_appendices.tex`, the triangle inequality gives $\|D_i - d_i I\| = \|(D_i - d_i I - H_i) + H_i\| \le \|D_i - d_i I - H_i\| + \|H_i\|$ for every $i$, so whenever $\sum_{j=1}^N \|D_j - d_j I\| > 0$,
     $$\frac{\sum_{i=1}^N \bigl(\|D_i - d_i I - H_i\| + \|H_i\|\bigr)}{\sum_{j=1}^N \|D_j - d_j I\|} \ge 1$$
     for every choice of $\mathbb{H}$ (formalized in `Papers.arxiv_2109_01467.one_le_neuralAdjustedStencilSum_div`). Moreover, $\|L\| < 1$ is implied by $\|\Lambda_i\| < \bigl(\sum_j \|D_j - d_j I\|\bigr)^{-1}$ (Theorem 1), rather than implying it.
   - Concrete counterexample on a 4-node 1D central-difference diffusion grid (`ι = Fin 4`, `N = 1`): take the symmetric Toeplitz second-difference matrix $D_1 = \mathrm{tridiag}(1, -2, 1)$ with central entry $d_1 = -2$ (so $D_1 - d_1 I$ has zero diagonal and $1 \le \|D_1 - d_1 I\|_2 \le 2$), unit diffusivity $A_1 = I$, order $p_1 = 2$, binary Dirichlet boundary mask $G = \mathrm{diag}(0, 1, 1, 0)$ ($\|G\|_2 = 1$), $\Delta x = 1$, $\Delta t = 1$, and $\theta = 1 \in (0, 1]$. Then $I - \theta \Delta t A_1 d_1 / \Delta x^2 = 3 I$ is invertible, $\Lambda_1 = \frac{1}{3} I$ satisfies $\|\Lambda_1\|_2 = \frac{1}{3} < \frac{1}{2} \le \|D_1 - d_1 I\|_2^{-1}$, and $\|L\|_2 \le \frac{2}{3} < 1$, so $\Psi$ is a valid iterator. However, for the linear zero-preserving operator $H_1 = 5 I$, the interior vector $v = (0, 1, -1, 0)^\top$ satisfies $L v = -\frac{1}{3} v$ and $L' v = -\frac{23}{9} v$, so $\rho(L') \ge \frac{23}{9} > 1$ and $\Phi_H$ diverges.

3. **Machine-checked counterexamples** (`Papers/arxiv_2109_01467/Generalization.lean`):
   - `Papers.arxiv_2109_01467.one_le_neuralAdjustedStencilSum_div` (lines 291–299): proves $1 \le \bigl(\sum_i (\|D_i - d_i I - H_i\| + \|H_i\|)\bigr) / \sum_j \|D_j - d_j I\|$ whenever $\sum_j \|D_j - d_j I\| > 0$.
   - `Papers.arxiv_2109_01467.perronRoot_neuralIterMatrix_diffusionToeplitz4_ge` (lines 444–456) and `Papers.arxiv_2109_01467.not_hasValidFixedPoint_neuralIter_diffusionToeplitz4` (lines 460–498): verify all standing PDE and mask properties (`IsToeplitzMatrix`, zero-diagonal symmetric off-diagonal stencil, `IsBinaryMask` with `‖G‖ = 1`, `‖Λ₀‖ < 1 / ‖D₀ - d₀ I‖`, `‖L‖ < 1`, and `HasValidFixedPoint` for $\Psi$) while proving $\rho(L') \ge 23/9 > 1$ and `¬ HasValidFixedPoint` / `¬ IsValidIterator` for $\Phi_H$.

4. **Sharp amended theorems** (`Papers/arxiv_2109_01467/Generalization.lean`):
   - **Contraction-budget criterion** (`Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_norm_budget`, lines 764–774): directly from the valid bound in `04_appendices.tex:23-24`, if $G$ is a binary mask and $\sum_{i=1}^N \|\Lambda_i\|_2 \bigl(\|D_i - d_i I - H_i\|_2 + \|H_i\|_2 \|L\|_2\bigr) < 1$, then $\|L'\|_2 < 1$, $\rho(L') < 1$, and $\Phi_H$ is a valid iterator converging to the unique fixed point $(I - L)^{-1} k$ of $\Psi$. In particular, every relaxation family $H_i = \alpha_i (D_i - d_i I)$ with $\alpha_i \in [0, 2/(1 + \|L\|_2)]$ satisfies this bound whenever $\sum_i \|\Lambda_i\|_2 \|D_i - d_i I\|_2 < 1$ (`Papers.arxiv_2109_01467.isValidIterator_neuralIter_smul_offDiagStencil`, lines 791–807).
   - **$\mathbb{H}$-adjusted step-size criterion** (`Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_lambda_mul_adjusted_lt_one` and `Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_lambda_lt_inv_adjusted`, lines 850–885): replacing $\sum_{j=1}^N \|D_j - d_j I\|_2$ by `neuralAdjustedStencilSum D d H` $= \sum_{j=1}^N (\|D_j - d_j I - H_j\|_2 + \|H_j\|_2)$, the condition $\|\Lambda_i\|_2 < \bigl(\sum_{j=1}^N (\|D_j - d_j I - H_j\|_2 + \|H_j\|_2)\bigr)^{-1}$ implies both $\|L\|_2 < 1$ and $\|L'\|_2 < 1$, ensuring that both $\Psi$ and $\Phi_H$ are valid iterators.

---

### 2. Corollary 5 — Parameter-Transfer Threshold Independent of $\mathbb{H}$

1. **Compiled source location (`arXiv:2109.01467v1`)**:
   - Statement (`02_methodology.tex`, lines 110–113):
     > **Corollary 5.** *For a fixed $\mathbb{D}, G$ and $\mathbb{H}$, and some $u_t', b_{t+\Delta t}', \mathbb{A}, \Delta x', \Delta t',$ and $\theta'$, if $\Phi_H(u)$ is a valid iterator for the PDE problem $(\mathbb{D},\mathbb{A}, G, u_t', b_{t+\Delta t}', \Delta x', \Delta t', \theta')$, then for all $u_t$ and $b_{t+\Delta t}$, the iterator $\Phi_H(u)$ is a valid iterator for the PDE problem $(\mathbb{D},\mathbb{A}, G, u_t, b_{t+\Delta t}, \Delta x, \Delta t, \theta)$, if $\Delta x, \Delta t$ and $\theta$ are chosen such that $\|\Lambda_i\| < \frac{1}{\sum_{j = 1}^{N} \|(D_j - d_j I)\|}, \forall i=1:N$.*
   - Proof (`04_appendices.tex`, lines 34–37): invokes Lemma 4 to claim that the spectral norm of $L'$ is bounded below $1$ whenever $\|\Lambda_i\| < \bigl(\sum_{j=1}^N \|D_j - d_j I\|\bigr)^{-1}$.

2. **Mathematical explanation**:
   - When $(\Delta x, \Delta t, \theta) = (\Delta x', \Delta t', \theta')$, the iteration matrix $L'$ does not depend on $u_t$ or $b_{t+\Delta t}$, so validity for one pair $(u_t', b_{t+\Delta t}')$ indeed implies validity for all $(u_t, b_{t+\Delta t})$ without any extra condition.
   - However, when $(\Delta x, \Delta t, \theta)$ vary, an operator $\mathbb{H}$ that contracts at a smaller training step $\Delta t'$ can amplify modes beyond $1$ at a larger test step $\Delta t$ even when the test step still satisfies the unperturbed semi-implicit bound $\|\Lambda_i\|_2 < \bigl(\sum_{j=1}^N \|D_j - d_j I\|_2\bigr)^{-1}$.
   - Concrete counterexample: on the same 4-node 1D central-difference diffusion PDE (`diffusionToeplitz4`, $d_1 = -2$, $A_1 = I$, $p_1 = 2$, $G = \mathrm{diag}(0, 1, 1, 0)$) with $H_1 = 5 I$:
     - At training parameters $(\Delta x', \Delta t', \theta') = (1, 1/8, 1)$, we have $\Lambda_1' = \frac{1}{10} I$ and $\|L'_{\mathrm{train}}\|_2 \le \frac{4}{5} < 1$, so $\Phi_H$ is a valid iterator for every $(u_t', b_{t+\Delta t}')$.
     - At test parameters $(\Delta x, \Delta t, \theta) = (1, 1, 1)$, we have $\|\Lambda_1\|_2 = \frac{1}{3} < \|D_1 - d_1 I\|_2^{-1}$, yet $\rho(L'_{\mathrm{test}}) \ge \frac{23}{9} > 1$, so $\Phi_H$ is not a valid iterator for any $(u_t, b_{t+\Delta t})$.

3. **Machine-checked counterexample** (`Papers/arxiv_2109_01467/Generalization.lean`):
   - `Papers.arxiv_2109_01467.l2_opNorm_neuralIterMatrix_diffusionToeplitz4_eighth_le` (lines 503–519) and `Papers.arxiv_2109_01467.exists_counterexample_corollary5_diffusionToeplitz4` (lines 524–572): establish $\|L'_{\mathrm{train}}\|_2 \le 4/5 < 1$ and global validity at $(\Delta x', \Delta t', \theta') = (1, 1/8, 1)$ together with $\|\Lambda_1\|_2 < \|D_1 - d_1 I\|_2^{-1}$ and failure of `HasValidFixedPoint` / `IsValidIterator` at $(\Delta x, \Delta t, \theta) = (1, 1, 1)$.

4. **Sharp amended theorems** (`Papers/arxiv_2109_01467/Generalization.lean`):
   - **Unconditional state and boundary generalization** (`Papers.arxiv_2109_01467.hasValidFixedPoint_neuralIter_iff_other_state_boundary` and `Papers.arxiv_2109_01467.isValidIterator_neuralIter_generalize_state_boundary`, lines 900–918): at fixed $(\mathbb{D}, \mathbb{A}, G, \mathbb{H}, \Delta x, \Delta t, \theta)$, validity of $\Phi_H$ for $(u_t', b_{t+\Delta t}')$ transfers unconditionally to every $(u_t, b_{t+\Delta t})$.
   - **Full parameter generalization across $(\mathbb{A}, u_t, b_{t+\Delta t}, \Delta x, \Delta t, \theta)$** (`Papers.arxiv_2109_01467.isValidIterator_neuralIter_generalize_params` and `Papers.arxiv_2109_01467.exists_dt_pos_forall_lt_neuralIter_valid`, lines 922–1008): replacing the denominator by the $(\mathbb{D}, \mathbb{H})$-only quantity $\sum_{j=1}^N (\|D_j - d_j I - H_j\|_2 + \|H_j\|_2)$, $\Phi_H$ is a valid iterator for every $(u_t, b_{t+\Delta t})$, every coefficient field $\mathbb{A}$, and every $(\Delta x, \Delta t, \theta)$ satisfying $\|\Lambda_i\|_2 < \bigl(\sum_{j=1}^N (\|D_j - d_j I - H_j\|_2 + \|H_j\|_2)\bigr)^{-1}$ (which holds on a nonempty open interval $(0, \Delta t_0)$ for every $\Delta x > 0$ and $\theta \in (0, 1]$).

---

### Minor Typographical & Notational Notes

These typographical details in `arXiv:2109.01467v1` do not affect theorem validity once written in standard mathematical notation:

- **Summation lower-index typos in Appendix A** (`04_appendices.tex`, lines 7–9, 12, 26, 28): writes $\sum_{i=i}^N$ and $\sum_{j=i}^N$ where the main text (`02_methodology.tex`, lines 38, 59, 112, and `04_appendices.tex`, line 36) writes $\sum_{i=1}^N$ and $\sum_{j=1}^N$. All Lean declarations sum over `Fin N`.
- **Preimage interval in the proof of Theorem 3** (`04_appendices.tex`, line 17): describes $\{H \mid \|L'(H)\| < 1\}$ as the preimage of $(0, 1 - \zeta)$ rather than $(-\infty, 1)$ (which also covers $\|L'(H)\| = 0$ and arbitrary values arbitrarily close to $1$). Theorem 3 itself holds unconditionally and is proved via preimage of `Set.Iio 1` under the continuous norm map in `Papers.arxiv_2109_01467.convex_and_isOpen_neuralIterMatrix_norm_lt_one`.
- **Unsquared vs. squared norm in Eq. (16)** (`02_methodology.tex`, lines 166–169): line 166 refers to "mean squared loss" while Eq. (16) writes $\frac{1}{T}\sum_{t=1}^T \|\Phi_H^{t,m}(u_0) - u_t^*\|$ without an exponent $2$. Both `Papers.arxiv_2109_01467.rolloutLoss` (unsquared Euclidean norm, matching Eq. 16 literally) and `Papers.arxiv_2109_01467.rolloutMSELoss` (squared Euclidean norm) are formalized in `Papers/arxiv_2109_01467/NonlinearIMEX.lean` and proved to converge to $0$ as $m \to \infty$.

## Source & Attribution

- **Title**: *Semi-Implicit Neural Solver for Time-dependent Partial Differential Equations*
- **Author(s)**: Suprosanna Shit, Ivan Ezhov, Leon Mächler, Abinav R., Jana Lipkova, Johannes C. Paetzold, Florian Kofler, Marie Piraud, and Bjoern H. Menze
- **Source**: [https://arxiv.org/abs/2109.01467](https://arxiv.org/abs/2109.01467) (formalized version: [`arXiv:2109.01467v1`](https://arxiv.org/abs/2109.01467v1), 2021-09-03)
- **Copyright**: Copyright © 2021 Shit and Ezhov et al. (Suprosanna Shit, Ivan Ezhov, Leon Mächler, Abinav R., Jana Lipkova, Johannes C. Paetzold, Florian Kofler, Marie Piraud, and Bjoern H. Menze; retained by the original authors / copyright holders under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2109_01467.lean` and `Papers/arxiv_2109_01467/*.lean`) and accompanying `README.md` is an AI-generated formalization adapted from the source preprint: mathematical definitions, PDE discretizations, lemmas, theorems, and corollaries were translated into Lean 4 declarations with machine-checked proofs (and statement discrepancies documented with counterexamples and repaired statements in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Scope

This directory provides a `sorry`-free Lean 4 formalization of the analytical framework and discretized PDE models of `arXiv:2109.01467v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), built on `Mathlib`'s induced Euclidean matrix spectral norm (`Matrix.Norms.L2Operator`), Fréchet calculus on `EuclideanSpace`, and Kronecker products together with `PaperLib`'s Oldenburger spectral-radius theory (`Matrix.perronRoot`, `Matrix.tendsto_pow_atTop_nhds_zero_tfae`) and circulant matrix theory (`Matrix.rowCirculant`).

- **Covered**: All analytical definitions, equations, and theoretical results in Section 2 (Sections 2.1–2.5: Eqs. 1–16, Theorem 1, Lemma 2, Theorem 3, Lemma 4, and Corollary 5) and Appendix A, together with the discretized 2D advection-diffusion PDE on a $64 \times 64$ mesh (Section 3.1, Eq. 17) and the 3D nonlinear Fisher–Kolmogorov brain-tumor reaction-diffusion IMEX model on a $129 \times 129 \times 129$ voxel volume (Section 3.2, Eqs. 18–23).
- **3D model scope note**: `Papers/arxiv_2109_01467/FisherKolmogorov3D.lean` models the Section 3.2 experimental equations on an isotropic uniform grid (`dx`) with scalar `kappa(x) * Laplacian` and a Dirichlet boundary mask (`interiorMask3D`), rather than anisotropic `(dx, dy, dz)` divergence-form diffusion with diffuse-domain Neumann coupling.
- **Statement discrepancies (`## Formalization Notes`)**: Lemma 4 and Corollary 5 omit a norm condition on the learned linear operators $\mathbb{H} = \{H_i\}_{i=1}^N$ due to a reversed triangle-inequality step in Appendix A (`04_appendices.tex:28-30`). Both unamended statements are refuted on a 4-node 1D central-difference diffusion grid satisfying all standing assumptions of the paper, and sharp repaired validity and parameter-generalization theorems are proved (`## Formalization Notes`).
- **Empirical scope boundary**: Empirical neural-network training curves (Adam optimization), FEniCS finite-element simulation datasets, and CPU runtime ratios in Section 3 are experimental evaluations rather than mathematical theorems.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2109_01467
```

## Module Layout

| File | Scope |
|:--- |:--- |
| `Papers/arxiv_2109_01467/Defs.lean` | Real-matrix spectral radius (`Matrix.perronRoot`) vs. induced Euclidean spectral norm and Oldenburger TFAE (`tendsto_pow_real_tfae`), valid-iterator predicates (`IsValidIterator`, `HasValidFixedPoint`), affine iterator theory (`affineIter`), binary boundary masks (`IsBinaryMask`), Toeplitz / circulant / skew-circulant stencils (`IsToeplitzMatrix`, `skewCirculant`, `offDiagStencil`), $\theta$-semi-implicit discretization and splitting equivalence (Eqs. 2–9), trainable neural iterator $\Phi_H$ and affine form $L' u + k'$ (Eqs. 10–11), and fixed-point preservation (Lemma 2). |
| `Papers/arxiv_2109_01467/Convergence.lean` | Spectral-norm contraction bounds and unconditional small-time-step validity of the semi-implicit solver $\Psi$ (Theorem 1), $H = 0$ and two-step $H_i = D_i - d_i I$ ($\Phi_H = \Psi^2$, Eq. 12) specializations with strict contraction speedup, and convexity and openness of $\{H \mid \|L'(H)\|_2 < 1\}$ both on matrix tuples and via `fderiv` on `EuclideanSpace` (Theorem 3). |
| `Papers/arxiv_2109_01467/Generalization.lean` | Exact decomposition and tight spectral-norm bound for $L'(H)$ (Appendix A, lines 23–25), reversed triangle-inequality proof (`one_le_neuralAdjustedStencilSum_div`), 4-node 1D central-difference diffusion counterexamples to unamended Lemma 4 and Corollary 5, and sharp repaired contraction-budget and $\mathbb{H}$-adjusted step-size validity and parameter-generalization theorems. |
| `Papers/arxiv_2109_01467/DiffuseDomain.lean` | Diffuse-domain Neumann boundary reformulation (Section 2.3, Eqs. 13–14): continuous sharp-interface interior and normal-derivative recovery (pointwise and locally differentiable) and discrete reduction to homogeneous-Dirichlet semi-implicit and neural iterators with transferred validity and parameter generalization. |
| `Papers/arxiv_2109_01467/NonlinearIMEX.lean` | IMEX semi-implicit/explicit scheme for non-stiff nonlinear PDEs $\partial_t u = \mathcal{F}(u) + \mathcal{G}(u)$ (Section 2.4, Eq. 15) and multi-step temporal rollouts $\Phi_H^{t,m}(u_0)$ and training losses $\mathcal{L}$ with asymptotic convergence $\mathcal{L}(H; m) \to 0$ as $m \to \infty$ (Section 2.5, Eq. 16). |
| `Papers/arxiv_2109_01467/AdvectionDiffusion2D.lean` | 1D central first- and second-difference Toeplitz stencils and Kronecker central-difference discretization of the 2D advection-diffusion PDE (Section 3.1, Eq. 17) with joint non-vacuity on the $64 \times 64$ mesh. |
| `Papers/arxiv_2109_01467/FisherKolmogorov3D.lean` | White/gray-matter tissue diffusivity and phase fields, logistic proliferation operator, and 3D isotropic uniform-grid Kronecker Fisher–Kolmogorov tumor-growth IMEX model with Dirichlet boundary mask on the $129 \times 129 \times 129$ voxel volume (Section 3.2, Eqs. 18–23). |
| `Papers/arxiv_2109_01467.lean` | Root umbrella module re-exporting all submodules. |
| `## Formalization Notes` | Documentation of statement discrepancies in Lemma 4 and Corollary 5, counterexamples, adjusted formulations, and minor typographical notes. |

## Paper-to-Lean Correspondence

| Paper item (`arXiv:2109.01467v1`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Valid iterator criterion (`02_methodology.tex:40`, `04_appendices.tex:36`) | `Papers.arxiv_2109_01467.IsValidIterator`, `Papers.arxiv_2109_01467.HasValidFixedPoint`, `Papers.arxiv_2109_01467.isValidIterator_affineIter_iff`, `Papers.arxiv_2109_01467.hasValidFixedPoint_affineIter_iff` | Fixed-point consistency plus global convergence from every $u^0$, proved equivalent to $\rho(T) < 1$ via Oldenburger's theorem. |
| Section 2.1, Eqs. (2)–(4): spatial operator & $\theta$-semi-implicit splitting | `Papers.arxiv_2109_01467.spatialOp`, `Papers.arxiv_2109_01467.semiImplicitDiagMatrix`, `Papers.arxiv_2109_01467.semiImplicitRhsSource`, `Papers.arxiv_2109_01467.semiImplicit_step_iff_split_eq` | Exact equivalence for $\Delta t \neq 0$ over arbitrary finite grids `ι` and operator families `D : Fin N → Matrix ι ι ℝ`. |
| Section 2.1, Eqs. (5)–(9): $\Lambda_i$, $\tilde{c}$, binary mask $G$, and $\Psi(u) = Lu + k$ | `Papers.arxiv_2109_01467.IsBinaryMask`, `Papers.arxiv_2109_01467.semiImplicitLambda`, `Papers.arxiv_2109_01467.semiImplicitTildeC`, `Papers.arxiv_2109_01467.semiImplicitIter`, `Papers.arxiv_2109_01467.semiImplicitIter_fixedPt_iff_pde_and_boundary` | Proves idempotence $G L = L$, boundary projection $(I - G)\Psi(u) = (I - G)b_{t+\Delta t}$, and interior PDE equivalence at fixed points. |
| **Theorem 1** & Appendix A proof | `Papers.arxiv_2109_01467.l2_opNorm_semiImplicitIterMatrix_le`, `Papers.arxiv_2109_01467.isValidIterator_semiImplicitIter_of_lambda_lt_inv_sum`, `Papers.arxiv_2109_01467.exists_dt_pos_forall_lt_semiImplicitIter_valid`, `Papers.arxiv_2109_01467.exists_params_semiImplicitIter_valid` | Proves both the explicit $\|\Lambda_i\|_2 < (\sum_j \|D_j - d_j I\|_2)^{-1}$ sufficient criterion and unconditional existence of valid $(\Delta x, \Delta t, \theta)$. |
| Section 2.2, Eqs. (10)–(11): neural iterator $\Phi_H$ and affine form $L'u + k'$ | `Papers.arxiv_2109_01467.neuralMapIter`, `Papers.arxiv_2109_01467.neuralIterMatrix`, `Papers.arxiv_2109_01467.neuralIterConst`, `Papers.arxiv_2109_01467.neuralIter`, `Papers.arxiv_2109_01467.neuralIter_eq_affineIter` | Both general nonlinear map form ($H_i 0 = 0$) and linear matrix operator form ($L' = L + G \sum_i \Lambda_i H_i (L - I)$). |
| **Lemma 2** | `Papers.arxiv_2109_01467.neuralMapIter_fixedPt_of_semiImplicitIter_fixedPt`, `Papers.arxiv_2109_01467.neuralIter_fixedPt_of_semiImplicitIter_fixedPt`, `Papers.arxiv_2109_01467.isValidIterator_neuralIter_iff_perronRoot_lt_one` | Every fixed point of $\Psi$ is a fixed point of $\Phi_H$ whenever $H_i 0 = 0$; hence $\Phi_H$ is valid for $u^*$ iff $\rho(L') < 1$. |
| Section 2.2, Eq. (12): $H = 0$ and $H_i = D_i - d_i I$ ($\Phi_H = \Psi^2$) | `Papers.arxiv_2109_01467.neuralIter_zero`, `Papers.arxiv_2109_01467.neuralIterMatrix_offDiagStencil`, `Papers.arxiv_2109_01467.neuralIter_offDiagStencil_eq_iterate_two`, `Papers.arxiv_2109_01467.exists_H_neuralIterMatrix_norm_lt` | Proves $\Phi_{D - dI}(u) = \Psi^2(u)$ and strict spectral-norm contraction improvement $\|L'\|_2 \le \|L\|_2^2 < \|L\|_2 < 1$. |
| **Theorem 3** & Appendix A proof | `Papers.arxiv_2109_01467.convexOn_l2_opNorm_neuralIterMatrix`, `Papers.arxiv_2109_01467.convex_and_isOpen_neuralIterMatrix_norm_lt_one`, `Papers.arxiv_2109_01467.convex_and_isOpen_norm_fderiv_neuralIterEuclidean_lt_one` | Proves convexity of $H \mapsto \|L'(H)\|_2$ and convexity + openness of $\{H \mid \|L'(H)\|_2 < 1\}$ (both matrix and Euclidean Fréchet-derivative forms). |
| **Lemma 4** & Appendix A bound | `Papers.arxiv_2109_01467.l2_opNorm_neuralIterMatrix_le`, `Papers.arxiv_2109_01467.not_hasValidFixedPoint_neuralIter_diffusionToeplitz4`, `Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_norm_budget`, `Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_lambda_lt_inv_adjusted` | Counterexample to unamended statement on 4-node 1D diffusion (`## Formalization Notes` §1) alongside exact norm-budget and $\mathbb{H}$-adjusted step-size repairs. |
| **Corollary 5** & Appendix A proof | `Papers.arxiv_2109_01467.exists_counterexample_corollary5_diffusionToeplitz4`, `Papers.arxiv_2109_01467.isValidIterator_neuralIter_generalize_state_boundary`, `Papers.arxiv_2109_01467.isValidIterator_neuralIter_generalize_params`, `Papers.arxiv_2109_01467.exists_dt_pos_forall_lt_neuralIter_valid` | Counterexample to unamended step-transfer threshold (`## Formalization Notes` §2), unconditional $(u_t, b_{t+\Delta t})$ transfer, and full $(\mathbb{A}, u_t, b_{t+\Delta t}, \Delta x, \Delta t, \theta)$ generalization under the $\mathbb{H}$-adjusted threshold. |
| Section 2.3, Eqs. (13)–(14): diffuse-domain Neumann BC | `Papers.arxiv_2109_01467.diffuseDomain_eq_iff_interior`, `Papers.arxiv_2109_01467.diffuseDomain_eq_iff_boundary_neumann`, `Papers.arxiv_2109_01467.diffuseDomainSemiImplicitIter_fixedPt_iff`, `Papers.arxiv_2109_01467.exists_dt_pos_forall_lt_diffuseDomainNeuralIter_valid` | Continuous sharp-interface reduction and discrete conversion to homogeneous-Dirichlet neural solver. |
| Section 2.4, Eq. (15): IMEX scheme for non-stiff nonlinear PDEs | `Papers.arxiv_2109_01467.imex_step_iff_split_eq`, `Papers.arxiv_2109_01467.imexNeuralIter_eq_affineIter`, `Papers.arxiv_2109_01467.isValidIterator_imexNeuralIter_generalize_params` | Preserves $L$ and $L'(H)$ identically for arbitrary explicit nonlinear operators $\mathcal{G}$. |
| Section 2.5, Eq. (16): multi-step rollout $\Phi_H^{t,m}$ & training loss | `Papers.arxiv_2109_01467.multiStepImexNeuralRollout`, `Papers.arxiv_2109_01467.multiStepNeuralRollout`, `Papers.arxiv_2109_01467.rolloutLoss`, `Papers.arxiv_2109_01467.rolloutMSELoss`, `Papers.arxiv_2109_01467.tendsto_multiStepImexNeuralRollout`, `Papers.arxiv_2109_01467.tendsto_rolloutLoss_zero` | Proves $\Phi_H^{t,m}(u_0) \to u_t^*$ and $\mathcal{L}(H; m) \to 0$ as $m \to \infty$ across arbitrary outer horizons $T$. |
| Section 3.1, Eq. (17): 2D advection-diffusion on $64 \times 64$ mesh | `Papers.arxiv_2109_01467.advDiff2DOps`, `Papers.arxiv_2109_01467.advectionDiffusion2D_joint_nonvacuity`, `Papers.arxiv_2109_01467.advectionDiffusion2D_mesh64_witness` | Intended-domain joint non-vacuity witness on `Fin 64 × Fin 64`. |
| Section 3.2, Eqs. (18)–(23): 3D Fisher–Kolmogorov tumor model on $129^3$ voxels | `Papers.arxiv_2109_01467.tumorDiffusivity`, `Papers.arxiv_2109_01467.tissuePhaseField`, `Papers.arxiv_2109_01467.fisherReaction`, `Papers.arxiv_2109_01467.fisherKolmogorov3D_voxel129_nonvacuity` | Intended-domain 3D nonlinear IMEX + multi-step rollout convergence witness on `Fin 129 × Fin 129 × Fin 129` (isotropic uniform grid `dx`, scalar `kappa(x) * Laplacian`, Dirichlet mask). |
