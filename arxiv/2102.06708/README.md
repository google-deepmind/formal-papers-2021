# A Pedagogical Note on the Computation of Relative Entropy of Two $n$-Mode Gaussian States

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of K. R. Parthasarathy,
*"A pedagogical note on the computation of relative entropy of two $n$-mode gaussian states"*,
`arXiv:2102.06708v2` (<https://arxiv.org/abs/2102.06708>). All declarations reside strictly in
`namespace Papers.arxiv_2102_06708`.

---

## Formalization Notes

Five minor discrepancies and two domain/hypothesis clarifications identified in
`arXiv:2102.06708v2` (<https://arxiv.org/abs/2102.06708>) are documented below together with their
compiling Lean 4 witnesses and formal statements inside `namespace Papers.arxiv_2102_06708`. None
of these items affects the paper's main relative-entropy and Petz–Rényi convergence theorems:

1. **Section 2, lines 152 & 164–165 (Eq. 2.15 & Eq. 2.18)**: opposite phase sign vs. Eq. (2.4),
   (2.7), (2.17), and (2.21) (`Papers.arxiv_2102_06708.exists_charFun_eq_2_18_printed_ne` in
   `PhaseSpace.lean`).
2. **Section 3, Theorem 1, Eq. (3.3), line 217**: $A_{22}\mathbf{y}$ misprinted for
   $A_{12}\mathbf{y}$ (`Papers.arxiv_2102_06708.exists_symplectic_eq_3_3_printed_ne` and
   `Papers.arxiv_2102_06708.symplecticAction_fromBlocks` in `SymplecticMetaplectic.lean`).
3. **Section 5, Lemma 2, Eq. (5.4)**: proved both unconditionally in the additive form
   $S(\rho \parallel \sigma) + S_{\mathrm{ext}}(\rho) = \sum_{k=1}^n H(\rho_k, \sigma_k)$
   (`Papers.arxiv_2102_06708.opRelativeEntropy_add_opVonNeumannEntropyEReal_piTensorProdOp`,
   `Papers.arxiv_2102_06708.opRelativeEntropy_add_opVonNeumannEntropyEReal_modeProdOp`, and
   `Papers.arxiv_2102_06708.opRelativeEntropy_add_opVonNeumannEntropyEReal_eq_opCrossEntropy`),
   and in the $-S(\rho) + H(\rho, \sigma)$ subtraction form under `HasFiniteVonNeumannEntropy ρ`
   (`Papers.arxiv_2102_06708.opRelativeEntropy_piTensorProdOp`,
   `Papers.arxiv_2102_06708.opRelativeEntropy_modeProdOp`) to avoid $-\infty + \infty$ in infinite
   dimensions (`Papers.arxiv_2102_06708.exists_isDensityOp_infinite_entropy_opRelativeEntropy_self_eq_zero`),
   while finite-dimensional `Papers.arxiv_2102_06708.relativeEntropy_piKronecker` and
   `Papers.arxiv_2102_06708.opCrossEntropy_piTensorProdOp` hold unconditionally.
4. **Section 5, Eq. (5.17) and Eq. (5.22)**: proved for the full extended source range
   $0 < s_k \le \infty$ (including vacuum normal modes $s_k = \infty$) and finite target range
   $0 < t_k < \infty$ (`Papers.arxiv_2102_06708.opRelativeEntropy_gaussianDensityOp_standardForm_eq`,
   `Papers.arxiv_2102_06708.opRelativeEntropy_gaussianDensityOp_eq_classical_add_quantum`,
   `Papers.arxiv_2102_06708.extendedSrcGaussianRelativeEntropy_eq_classical_add_quantum`, and
   boundary witness `Papers.arxiv_2102_06708.exists_pureMode_gaussian_opRelativeEntropy_eq_classical_add_quantum`),
   restricting only $t_k < \infty$ to avoid indeterminate $\infty \cdot 0$ and $\log 0$ summands
   at $t_k = \infty$ (while Eq. 5.16,
   `Papers.arxiv_2102_06708.opRelativeEntropy_gaussianDensityOp_extendedStandardForm_eq`, covers the
   full extended regime $0 < s_k, t_k \le \infty$).
5. **Section 6, Eq. (6.1), line 505**: stray minus sign $-\frac{1}{\alpha - 1}$ in the
   definition of $S_\alpha(\rho \parallel \sigma)$ for $0 < \alpha < 1$
   (`Papers.arxiv_2102_06708.exists_opPetzRenyiRelativeEntropy_eq_6_1_printed_ne` and
   `Papers.arxiv_2102_06708.exists_matrixPetzRenyiRelativeEntropy_eq_6_1_printed_ne` in
   `PetzRenyi.lean`).
6. **Section 6, Eq. (6.18)–(6.20) (lines 592–594) & Eq. (6.27) (line 635)**: separate L'Hôpital
   limits of cancelling $-\infty / 0^+$ and $+\infty / 0^+$ logarithmic terms
   (`Papers.arxiv_2102_06708.tendsto_inv_one_sub_mul_log_one_sub_exp_atBot`,
   `Papers.arxiv_2102_06708.tendsto_neg_inv_one_sub_mul_log_one_sub_exp_atTop`,
   `Papers.arxiv_2102_06708.tendsto_petzRenyiTermII_atBot`, and
   `Papers.arxiv_2102_06708.petzRenyiTermII_add_petzRenyiTermIV` in `PetzRenyiLimit.lean`).
7. **Section 6, Eq. (6.37) (line 696)**: missing $\frac{1}{2}$ factor in
   $\sum_{k=1}^n t_k\,\mathrm{Tr}\,T_k$
   (`Papers.arxiv_2102_06708.half_trace_diagonal_mul_lt_sum_marginalCov` in
   `PetzRenyiLimit.lean`).

---

### 1. Section 2, Lines 152 and 164–165 (Equations 2.15 and 2.18): Characteristic Exponent and Momentum Mean Sign

#### Source location (`arXiv:2102.06708v2`)

* **Section 2**, `main.tex:152` (**Equation 2.15**, momentum mean) and
  `main.tex:164-165` (**Equation 2.18**), vs. lines 92, 106, 160
  (**Equation 2.17**), and 182 (**Equation 2.21**, `arXiv:2102.06708v2`).

#### Description of discrepancy

With the paper's conventions $a(\mathbf{u})|W(\mathbf{m})\Omega\rangle =
\langle\mathbf{u}\vert\mathbf{m}\rangle |W(\mathbf{m})\Omega\rangle$ (Equation 2.4, line 92) and
$p(\mathbf{u}) = \frac{a(\mathbf{u}) - a^\dagger(\mathbf{u})}{i\sqrt{2}}$ (Equation 2.7, line 102),
in a coherent state $\rho = |W(\mathbf{m})\Omega\rangle\langle W(\mathbf{m})\Omega|$ one has
$\langle p(\mathbf{u})\rangle = \frac{\langle\mathbf{u}\vert\mathbf{m}\rangle -
\langle\mathbf{m}\vert\mathbf{u}\rangle}{i\sqrt{2}}$, and Equations (2.17) (line 160) and (2.21)
(line 182) give

$$\widehat{\rho}(\mathbf{x} + i\mathbf{y}) =
  \exp\left[-2i\left(\mathbf{x}^T\mathrm{Im}\,\mathbf{m} - \mathbf{y}^T\mathrm{Re}\,\mathbf{m}\right)
  - \begin{pmatrix}\mathbf{x}^T & \mathbf{y}^T\end{pmatrix} C
    \begin{pmatrix}\mathbf{x} \\ \mathbf{y}\end{pmatrix}\right].$$

Line 152 prints the opposite sign $\frac{\langle\mathbf{m}\vert\mathbf{u}\rangle -
\langle\mathbf{u}\vert\mathbf{m}\rangle}{i\sqrt{2}}$, and Equation (2.18) (lines 164–165) prints
$+2i\,\mathrm{Im}(\mathbf{x}-i\mathbf{y})^T\mathbf{m} =
+2i(\mathbf{x}^T\mathrm{Im}\,\mathbf{m} - \mathbf{y}^T\mathrm{Re}\,\mathbf{m})$.

#### Lean 4 counterexample and amended statement

In `Papers/arxiv_2102_06708/PhaseSpace.lean`:

* **Witness (`Papers.arxiv_2102_06708.exists_charFun_eq_2_18_printed_ne`)**:
  For $n = 1$, $\rho = \rho(1, \frac{1}{2}I_2)$ (`coherentGaussianState (fun _ ↦ 1)`), and
  $\mathbf{u} = i$, `charFun ρ u` equals $\exp(2i - \tfrac{1}{2})$ (agreeing with
  `inner_coherentState_weylUnitary` and Eq. 2.17, line 160), whereas the printed Eq. (2.18) expression
  evaluates to $\exp(-2i - \tfrac{1}{2}) \ne \exp(2i - \tfrac{1}{2})$, and the printed line-152
  mean expression differs from $\frac{\langle\mathbf{u}\vert\mathbf{m}\rangle -
  \langle\mathbf{m}\vert\mathbf{u}\rangle}{i\sqrt{2}}$.
* **Amended statements**: `Papers.arxiv_2102_06708.charFun_def`,
  `Papers.arxiv_2102_06708.charFun_eq_im_form`,
  `Papers.arxiv_2102_06708.charFun_weylShift` (`PhaseSpace.lean`),
  `Papers.arxiv_2102_06708.inner_coherentState_weylUnitary` (`CoherentStates.lean`), and
  `Papers.arxiv_2102_06708.opCharFun_gaussianDensityOp` (`ThermalOperators.lean`).

---

### 2. Section 3, Theorem 1, Equation (3.3): Real-Part Block Subscript in $L \circ \mathbf{u}$

#### Source location (`arXiv:2102.06708v2`)

* **Section 3**, Theorem 1, `main.tex:217` (Equation 3.3,
  `arXiv:2102.06708v2`).

#### Description of discrepancy

For a symplectic matrix
$L = \begin{pmatrix} A_{11} & A_{12} \\ A_{21} & A_{22} \end{pmatrix} \in \mathrm{Sp}(2n, \mathbb{R})$
and $\mathbf{u} = \mathbf{x} + i\mathbf{y} \in \mathbb{C}^n$, the first line of Equation (3.3)
defines $L \circ \mathbf{u} = (I_n, i I_n) L \binom{\mathbf{x}}{\mathbf{y}}$, whereas the second
line (line 217) prints

$$L \circ \mathbf{u} = (A_{11}\mathbf{x} + A_{22}\mathbf{y}) + i(A_{21}\mathbf{x} + A_{22}\mathbf{y}),$$

with $A_{22}\mathbf{y}$ printed in place of $A_{12}\mathbf{y}$ in the real part.

#### Lean 4 counterexample and amended statement

In `Papers/arxiv_2102_06708/SymplecticMetaplectic.lean`:

* **Counterexample (`Papers.arxiv_2102_06708.exists_symplectic_eq_3_3_printed_ne`)**:
  Taking $n = 1$, the symplectic matrix
  $L = J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in \mathrm{Sp}(2, \mathbb{R})$
  (so $A_{11} = A_{22} = 0$, $A_{12} = 1$, $A_{21} = -1$), $\mathbf{x} = 0$, and $\mathbf{y} = 1$
  ($\mathbf{u} = i$), the first line $(I_1, i I_1) L \binom{\mathbf{x}}{\mathbf{y}}$ equals $1$,
  whereas the printed second line evaluates to $0 \ne 1$.
* **Amended statements**: `Papers.arxiv_2102_06708.symplecticAction_fromBlocks` and
  `Papers.arxiv_2102_06708.symplecticForm_symplecticAction` (`SymplecticMetaplectic.lean`) prove
  $L \circ (\mathbf{x} + i\mathbf{y}) = (A_{11}\mathbf{x} + A_{12}\mathbf{y}) +
  i(A_{21}\mathbf{x} + A_{22}\mathbf{y})$ and invariance of the symplectic form, yielding Theorem 1
  (`Papers.arxiv_2102_06708.metaplecticUnitary_conj_weylUnitary`).

---

### 3. Section 5, Lemma 2, Equation (5.4): Infinite-Dimensional Entropy Splitting

#### Source location (`arXiv:2102.06708v2`)

* **Section 5**, Lemma 2, `main.tex:294-318`, **Equation 5.4** (and proof Equations 5.5–5.7,
  `arXiv:2102.06708v2`).

#### Description of clarification

Lemma 2 splits the relative entropy of an arbitrary state $\rho$ on
$\mathcal{H}_1 \otimes \cdots \otimes \mathcal{H}_n$ with respect to a product state
$\sigma = \sigma_1 \otimes \cdots \otimes \sigma_n$ as
$S(\rho \parallel \sigma) = -S(\rho) - \sum_{k=1}^n \mathrm{Tr}\,\rho_k \log \sigma_k$.
On infinite-dimensional Hilbert tensor products, a density operator $\rho$ can have infinite von
Neumann entropy $S(\rho) = \infty$, in which case $-S(\rho) + H(\rho, \sigma)$ takes the
indeterminate form $-\infty + \infty$ even when $\rho = \sigma$ and $S(\rho \parallel \rho) = 0$.

Two faithful formulations resolve this in `EReal`:

1. **Unconditional additive form** (no `HasFiniteVonNeumannEntropy ρ` hypothesis):
   $S(\rho \parallel \sigma) + S_{\mathrm{ext}}(\rho) = \sum_{k=1}^n H(\rho_k, \sigma_k)$,
   where $S_{\mathrm{ext}}(\rho) \in [0, \infty]$ (`opVonNeumannEntropyEReal`) equals $\top$ when
   $S(\rho) = \infty$ (for which $H(\rho, \sigma) = \top$ unconditionally, so both sides equal $\top$
   when $S(\rho) = \infty$).
2. **Subtraction form** (under `HasFiniteVonNeumannEntropy ρ`, which is automatic in finite
   dimensions and for every $n$-mode Gaussian state):
   $S(\rho \parallel \sigma) = -S(\rho) + \sum_{k=1}^n H(\rho_k, \sigma_k)$.

#### Lean 4 witness and formal statements

In `Papers/arxiv_2102_06708/ProductRelativeEntropy.lean`, `EntropyDecomposition.lean`,
`OperatorEntropy.lean`, and `RelativeEntropy.lean`:

* **Witness (`Papers.arxiv_2102_06708.exists_isDensityOp_infinite_entropy_opRelativeEntropy_self_eq_zero`)**:
  Constructs an infinite-dimensional density operator $\rho$ with $S(\rho) = \top$ and
  $S(\rho \parallel \rho) = 0$, showing why $-S(\rho) + H(\rho, \sigma)$ is indeterminate unless
  either written additively or guarded by finite entropy.
* **Unconditional Lemma 2 & cross-entropy statements**:
  `Papers.arxiv_2102_06708.opRelativeEntropy_add_opVonNeumannEntropyEReal_piTensorProdOp`,
  `Papers.arxiv_2102_06708.opRelativeEntropy_add_opVonNeumannEntropyEReal_modeProdOp`,
  `Papers.arxiv_2102_06708.opRelativeEntropy_add_opVonNeumannEntropyEReal_eq_opCrossEntropy`,
  `Papers.arxiv_2102_06708.opCrossEntropy_piTensorProdOp`,
  `Papers.arxiv_2102_06708.opCrossEntropy_modeProdOp`, and finite-dimensional
  `Papers.arxiv_2102_06708.relativeEntropy_piKronecker`.
* **Subtraction-form statements (under `HasFiniteVonNeumannEntropy ρ`)**:
  `Papers.arxiv_2102_06708.opRelativeEntropy_piTensorProdOp`,
  `Papers.arxiv_2102_06708.opRelativeEntropy_modeProdOp`, and
  `Papers.arxiv_2102_06708.hasFiniteVonNeumannEntropy_gaussianDensityOp`.

---

### 4. Section 5, Equations (5.17) and (5.22): Extended Source ($0 < s_k \le \infty$) and Finite Target ($0 < t_k < \infty$) Domain

#### Source location (`arXiv:2102.06708v2`)

* **Section 5**, `main.tex:446–450` (**Equation 5.17**) and `main.tex:474–477`
  (**Equation 5.22**, `arXiv:2102.06708v2`).

#### Description of clarification

The printed text introduces Equations (5.17) and (5.22) under the extended range
$0 < s_1 \le \cdots \le s_n \le \infty$, $0 < t_1 \le \cdots \le t_n \le \infty$ with
$S(\rho \parallel \sigma) < \infty$. When any source mode is pure/vacuum ($s_k = \infty$) and all
target inverse temperatures are finite ($0 < t_k < \infty$), every summand in Equations (5.17) and
(5.22) remains finite and well-defined with $e^{-s_k} = 0$, $H(0) = 0$,
$H(0 : e^{-t_k}) = -\log(1 - e^{-t_k})$, and $\coth(s_k/2) = 1$. By contrast, when any reference
mode is a vacuum state ($t_k = \infty$), the summands written over all $k = 1, \dots, n$ contain
indeterminate expressions $\frac{t_k}{2}[\mathrm{Tr}\,T_k + 2|(m_\rho)_k|^2 - 1] = \infty \cdot 0$
(when the $k$-th marginal of $\rho'$ is also vacuum) and $\log(e^{-t_k}) = \log 0$ inside
$H(e^{-s_k} : e^{-t_k})$. In Lean, Equations (5.17) and (5.22) are proved directly for the full
valid domain $0 < s_k \le \infty$, $0 < t_k < \infty$ (with specializations to $0 < s_k, t_k < \infty$),
while Equation (5.16) covers the full extended regime $0 < s_k, t_k \le \infty$ by summing only over
modes with $t_k < \infty$ (and returning $\top$ whenever some $t_k = \infty$ has a non-vacuum
marginal of $\rho'$).

#### Lean 4 formal statements and boundary witness

In `Papers/arxiv_2102_06708/RelativeEntropy.lean` and `Papers/arxiv_2102_06708/GaussianEntropyScalar.lean`:

* **Extended regime (Eq. 5.16, $0 < s_k, t_k \le \infty$)**:
  `Papers.arxiv_2102_06708.opRelativeEntropy_gaussianDensityOp_extendedStandardForm_eq` and
  `Papers.arxiv_2102_06708.exists_opRelativeEntropy_gaussianDensityOp_eq`.
* **Extended-source Eq. (5.17) & Eq. (5.22) ($0 < s_k \le \infty$, $0 < t_k < \infty$)**:
  `Papers.arxiv_2102_06708.opRelativeEntropy_gaussianDensityOp_standardForm_eq`,
  `Papers.arxiv_2102_06708.opRelativeEntropy_gaussianDensityOp_eq_classical_add_quantum`, and
  `Papers.arxiv_2102_06708.extendedSrcGaussianRelativeEntropy_eq_classical_add_quantum`.
* **Boundary witness ($s_1 = \infty$, $0 < t_k < \infty$)**:
  `Papers.arxiv_2102_06708.exists_pureMode_gaussian_opRelativeEntropy_eq_classical_add_quantum`.
* **Finite-temperature specializations ($0 < s_k, t_k < \infty$)**:
  `Papers.arxiv_2102_06708.opRelativeEntropy_gaussianDensityOp_finiteStandardForm_eq`,
  `Papers.arxiv_2102_06708.opRelativeEntropy_gaussianDensityOp_finite_eq_classical_add_quantum`, and
  `Papers.arxiv_2102_06708.gaussianRelativeEntropy_eq_classical_add_quantum`.

---

### 5. Section 6, Equation (6.1): Stray Leading Minus Sign in $S_\alpha(\rho \parallel \sigma)$

#### Source location (`arXiv:2102.06708v2`)

* **Section 6**, `main.tex:505` (**Equation 6.1**,
  `arXiv:2102.06708v2`).

#### Description of discrepancy

Equation (6.1) prints the Petz–Rényi relative entropy for $0 < \alpha < 1$ as

$$S_\alpha(\rho \parallel \sigma) = -\frac{1}{\alpha - 1}\log\mathrm{Tr}\,\rho^\alpha\sigma^{1-\alpha}.$$

For $0 < \alpha < 1$, one has $-\frac{1}{\alpha - 1} = \frac{1}{1-\alpha} > 0$, whereas
$\mathrm{Tr}(\rho^\alpha\sigma^{1-\alpha}) \le 1$ (strictly $< 1$ for distinct faithful states),
so the printed right-hand side is nonpositive (and strictly negative for distinct states). Later
computations in the same section—Equations (6.12)–(6.16) and lines 705–708—instead evaluate
$-\frac{1}{1-\alpha}\log\mathrm{Tr}(\rho^\alpha\sigma^{1-\alpha}) =
\frac{1}{\alpha - 1}\log\mathrm{Tr}(\rho^\alpha\sigma^{1-\alpha}) \ge 0$.

#### Lean 4 counterexample and amended statement

In `Papers/arxiv_2102_06708/PetzRenyi.lean` (and `Defs.lean`):

* **Witnesses (`Papers.arxiv_2102_06708.exists_opPetzRenyiRelativeEntropy_eq_6_1_printed_ne` and
  `Papers.arxiv_2102_06708.exists_matrixPetzRenyiRelativeEntropy_eq_6_1_printed_ne`)**:
  The first exhibits two 1-mode Gaussian states $\rho, \sigma$ at $\alpha = \frac{1}{2}$ for which
  the printed Eq. (6.1) expression $-\frac{1}{\alpha - 1}\log\mathrm{Tr}(\rho^\alpha\sigma^{1-\alpha}) < 0$
  while `opPetzRenyiRelativeEntropy (1/2) (gaussianDensityOp ρ) (gaussianDensityOp σ) > 0`. The
  second exhibits two $2 \times 2$ density matrices at $\alpha = \frac{1}{2}$ for which the printed
  Eq. (6.1) trace formula $-\frac{1}{\alpha - 1}\log\mathrm{Tr}(\rho^\alpha\sigma^{1-\alpha}) < 0$
  while `matrixPetzRenyiRelativeEntropy (1/2) ρ σ > 0`.
* **Amended statements**: `Papers.arxiv_2102_06708.matrixPetzRenyiRelativeEntropy` (`Defs.lean`),
  `Papers.arxiv_2102_06708.opPetzRenyiRelativeEntropy` (`PetzRenyi.lean`),
  `Papers.arxiv_2102_06708.gaussianPetzRenyi_eq_inv_sub_one_mul_log_overlap`
  (`PetzRenyiLimit.lean`), `Papers.arxiv_2102_06708.extendedGaussianPetzRenyi_eq_inv_sub_one_mul_log_overlap`
  (`PetzRenyiExtended.lean`), `Papers.arxiv_2102_06708.opPetzRenyiRelativeEntropy_gaussianDensityOp_eq`,
  and `Papers.arxiv_2102_06708.opPetzRenyiRelativeEntropy_gaussianDensityOp_extended_eq`
  (`PetzRenyi.lean`).

---

### 6. Section 6, Equations (6.18)–(6.20) and Equation (6.27): Individual Divergence of Cancelling Logarithmic Terms as $\alpha \to 1^-$

#### Source location (`arXiv:2102.06708v2`)

* **Section 6**, `main.tex:590-595` (**Equations 6.18–6.20**) and `main.tex:634-635`
  (**Equation 6.27**, `arXiv:2102.06708v2`).

#### Description of discrepancy

In Equations (6.18)–(6.20) and (6.27), L'Hôpital's rule is applied separately to the two cancelling
terms $\pm \frac{1}{1-\alpha}\log(1 - e^{-t_k(1-\alpha)})$ in $\mathcal{R}_\alpha^{II}$ and
$\mathcal{R}_\alpha^{IV}$, asserting individual limits $-t_k$ and $+t_k$. For $t_k > 0$, as
$\alpha \to 1^-$, $1 - e^{-t_k(1-\alpha)} \to 0^+$, so these ratios are of the form
$-\infty / 0^+$ and $+\infty / 0^+$ (not $0 / 0$) and diverge to $-\infty$ and $+\infty$
respectively. Because the two terms appear with opposite signs across all finite modes
$t_k < \infty$, they cancel identically for every $\alpha \in (0, 1)$ in
$\mathcal{R}_\alpha^{II} + \mathcal{R}_\alpha^{IV}$, so the combined limit at lines 705–708 holds
as stated (and when $\exists k,\, t_k = \infty$, $\mathcal{R}_\alpha^{IV}$ diverges to $+\infty$
so $S_\alpha(\rho \parallel \sigma) \to +\infty = S(\rho \parallel \sigma)$).

#### Lean 4 counterexample and amended statement

In `Papers/arxiv_2102_06708/PetzRenyiLimit.lean` and `Papers/arxiv_2102_06708/PetzRenyiExtended.lean`:

* **Divergence witnesses
  (`Papers.arxiv_2102_06708.tendsto_inv_one_sub_mul_log_one_sub_exp_atBot`,
  `Papers.arxiv_2102_06708.tendsto_neg_inv_one_sub_mul_log_one_sub_exp_atTop`, and
  `Papers.arxiv_2102_06708.tendsto_petzRenyiTermII_atBot`)**:
  Prove that for $t > 0$, $\frac{1}{1-\alpha}\log(1 - e^{-t(1-\alpha)}) \to -\infty$ (`atBot`),
  its negation diverges to $+\infty$ (`atTop`), and $\mathcal{R}_\alpha^{II} \to -\infty$ for
  $n \ge 1$.
* **Repaired cancellation and combined limit
  (`Papers.arxiv_2102_06708.petzRenyiTermII_add_petzRenyiTermIV`,
  `Papers.arxiv_2102_06708.tendsto_petzRenyiTermII_add_petzRenyiTermIV_nhdsLT_one`,
  `Papers.arxiv_2102_06708.tendsto_gaussianPetzRenyi_nhdsLT_one`,
  `Papers.arxiv_2102_06708.extendedPetzRenyiTermII_add_extendedPetzRenyiTermIV`, and
  `Papers.arxiv_2102_06708.tendsto_extendedGaussianPetzRenyi_nhdsLT_one`)**:
  Prove exact cancellation on $(0, 1)$ and convergence of $\mathcal{R}_\alpha^{II} +
  \mathcal{R}_\alpha^{IV}$ and $S_\alpha(\rho \parallel \sigma)$ as $\alpha \to 1^-$ in both the
  finite-temperature ($t_k < \infty$) and extended ($t_k \le \infty$) regimes.

---

### 7. Section 6, Equation (6.37): Missing $\frac{1}{2}$ Factor in Trace of Marginals

#### Source location (`arXiv:2102.06708v2`)

* **Section 6**, `main.tex:696` (**Equation 6.37**, `arXiv:2102.06708v2`).

#### Description of discrepancy

The second line of Equation (6.37) evaluates
$\frac{1}{2}\mathrm{Tr}\,\mathrm{diag}(t_1,\dots,t_n; t_1,\dots,t_n)C_\rho$ as
$\sum_{k=1}^n t_k\,\mathrm{Tr}\,T_k$, dropping the factor $\frac{1}{2}$. The true value is
$\sum_{k=1}^n \frac{t_k}{2}\,\mathrm{Tr}\,T_k$ (which is in fact the value summed into lines 701
and 706 of `main.tex`).

#### Lean 4 counterexample and amended statement

In `Papers/arxiv_2102_06708/PetzRenyiLimit.lean`:

* **Witness (`Papers.arxiv_2102_06708.half_trace_diagonal_mul_lt_sum_marginalCov`)**:
  For every $n \ge 1$, $t_k > 0$, and $n$-mode Gaussian covariance matrix $C'$, proves both
  $\frac{1}{2}\mathrm{Tr}(\mathrm{diag}(t, t)C') = \sum_{k=1}^n \frac{t_k}{2}\,\mathrm{Tr}\,T_k$
  and the strict inequality
  $\frac{1}{2}\mathrm{Tr}(\mathrm{diag}(t, t)C') < \sum_{k=1}^n t_k\,\mathrm{Tr}\,T_k$.
* **Amended statements**: `Papers.arxiv_2102_06708.trace_diagonal_mul_eq_sum_marginalCov` and
  `Papers.arxiv_2102_06708.tendsto_half_inv_one_sub_mul_log_det_one_add_petzRenyiB_nhdsLT_one`.

## Source & Attribution

* **Title**: *A pedagogical note on the computation of relative entropy of two $n$-mode gaussian states*
* **Author(s)**: K R Parthasarathy (printed as K. R. Parthasarathy; Indian Statistical Institute, Delhi Centre)
* **Copyright**: Copyright © 2021 K R Parthasarathy (retained under CC BY 4.0).
* **Source**: <https://arxiv.org/abs/2102.06708> (`arXiv:2102.06708v2`, submitted `2021-02-12`, updated `2021-05-21`; arXiv quant-ph (2021)).
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of `CC BY 4.0`; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2102_06708/*.lean`) and companion documentation (`README.md`) constitute an AI-generated mathematical formalization adapted from `arXiv:2102.06708v2`, translating the paper's definitions, theorems, lemmas, and proofs into formal Lean 4 code. No endorsement by, or affiliation with, the original author or copyright holder is implied.

---

## Scope & Verification Summary

Every definition, construction, lemma, theorem, observation, and remark across Sections 2–6 of
`arXiv:2102.06708v2`—including the finite-dimensional, finite-entropy subtraction, and
unconditional additive Hilbert-space product formulations of Lemma 2, both the extended-source
($0 < s_k \le \infty$, $0 < t_k < \infty$) and full-extended ($0 < s_k, t_k \le \infty$) Section 5
relative-entropy formulas, and both the finite-temperature ($0 < s_k, t_k < \infty$) and extended
vacuum-mode ($0 < s_k < \infty$, $0 < t_k \le \infty$) regimes of Section 6—is formalized and proved
in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s, zero megatheorems, and zero conjecture axioms.

---

## Module Architecture & Section Correspondence

The formalization is organized into 20 leaf modules under `Papers/arxiv_2102_06708/` in
`namespace Papers.arxiv_2102_06708`:

| Module | Paper Section(s) | Mathematical Content & Main Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 2–6 | Canonical phase space (`canonicalBasis`, `diracInner`, `toRealPhase`, `ofRealPhase`, `symplecticForm`), uncertainty matrix and `GaussianState` (`uncertaintyMatrix`, `IsGaussianCovariance`, `charFun`, `weylShift`, `symplecticAction`, `symplecticConj`), boson Fock space `BosonFockSpace`, `fockBasis`, `vacuumState`, `posOp`, `momOp`, `annihilateOp`, `createOp`, `weylOp`, thermal Fock distributions (`thermalFockProb`, `extendedExpNeg`, `cothHalf`, `thermalDiag`), scalar relative entropy (`shannonBinRelEntropy`, `gaussianRelativeEntropy`, `extendedSrcGaussianRelativeEntropy`, `extendedSrcGaussianRelEntropyClassicalPart`, `extendedSrcGaussianRelEntropyQuantumPart`), and extended Petz–Rényi formulas (`extendedThermalNormProd`, `extendedGaussianPetzRenyi`). |
| `PhaseSpace.lean` | Section 2 | Dirac inner product and symplectic-form identities (`symplecticForm_eq_sum`), symplectic group characterization $L^T J L = J$ (`transpose_mul_symplecticJ_mul_eq_iff_mem_symplecticGroup`, Eq. 2.13), quantum characteristic function properties (`charFun_smul`, `charFun_eq_im_form`, `charFun_injective`, `charFun_weylShift`, Eq. 2.11–2.21), vacuum/coherent states, and Section 2 sign witness (`exists_charFun_eq_2_18_printed_ne`). |
| `WeylOperators.lean` | Section 2 | Schrödinger canonical commutation relations (`posOp_comm`, `momOp_comm`, `posOp_momOp_comm`, `annihilateOp_createOp_comm`, Eq. 2.6–2.10), unitary Weyl displacement operators `weylUnitary` on `BosonFockSpace n`, integrated Weyl CCR (`weylUnitary_comp`, Eq. 2.14), and strong continuity (`continuous_weylUnitary`). |
| `CoherentStates.lean` | Section 2 | Stone generator formula (`hasDerivAt_weylOp_smul`, Eq. 2.1, 2.8, 2.14), `vacuumState` and `coherentState`, coherent-state annihilation eigenvalue equation (`annihilateOp_weylOp_vacuum`, Eq. 2.4), and Fock-space vacuum/coherent characteristic functions (`inner_coherentState_weylUnitary`, Eq. 2.17). |
| `WeylIrreducibility.lean` | Sections 2 & 3 | $L^1$ Fourier uniqueness at $\sqrt{2}$, non-vanishing Hermite–Weyl matrix elements, vacuum cyclicity and coherent-state density (`topologicalClosure_span_range_coherentState`), Schur irreducibility (`weylUnitary_irreducible`), and projective uniqueness up to a unit-modulus scalar (`weylUnitary_intertwine_unique`, Theorem 1). |
| `SymplecticMetaplectic.lean` | Section 3 | Williamson normal form (`exists_williamsonNormalForm`, `williamsonNormalForm_unique`, Eq. 3.1), repaired Eq. (3.3) block symplectic action (`symplecticAction_fromBlocks`), Eq. (3.3) misprint witness (`exists_symplectic_eq_3_3_printed_ne`), $\mathrm{Sp}(2n, \mathbb{R})$ generator decomposition, and metaplectic unitaries (`metaplecticUnitary`, `metaplecticUnitary_conj_weylUnitary`, `metaplecticUnitary_unique`, Theorem 1, Eq. 3.2–3.4). |
| `WignerMoyal.lean` | Sections 2 & 6 | Operator characteristic function `opCharFun`, rank-one and trace-class Moyal $L^2$-isometry (`integral_star_opCharFun_mul_of_mem_traceClass`), trace-class uniqueness (`eq_of_opCharFun_eq_of_mem_traceClass`), and the $2n$-dimensional Gaussian overlap integral (`integral_charFun_mul_charFun_of_mean_zero`, Eq. 6.11). |
| `ThermalStates.lean` | Sections 4–6 | Thermal Fock probabilities (`hasSum_thermalFockProb`, `extendedThermalFockProb`, `prodThermalFockProb`, Eq. 4.1, Remark 3), thermal von Neumann entropy (`thermalVonNeumannEntropy_eq` via `Real.binEntropy`, Eq. 4.2), `cothHalf` bijection (`existsUnique_extendedThermalParam_of_symplecticEigenvalue`), standard Gaussian states (`standardGaussianState`, `extendedStandardGaussianState`), `disentangleGaussian`, `marginalGaussianState`, and `IsDensityOp`. |
| `GaussianOperators.lean` | Sections 4–6 | Unitary conjugation `conjCLM` and preservation of trace-class, trace, positivity, and `IsDensityOp`, eigenvector evaluation of continuous functional calculus (`IsSelfAdjoint.cfc_apply_of_apply_eq_smul`), and Fock-diagonal trace-class operators (`fockDiagOp`, `fockDiagOp_mem_traceClass`, `cfc_fockDiagOp`). |
| `OperatorEntropy.lean` | Sections 4 & 5 | Basis-free infinite-dimensional von Neumann entropy (`opVonNeumannEntropy`, `opVonNeumannEntropyEReal`), cross-entropy (`opCrossEntropy`), Lindblad–Umegaki finite-rank-projection relative entropy (`opRelativeEntropy`), nonnegativity (`opRelativeEntropy_nonneg`), unconditional `opRelativeEntropy_self`, unitary invariance, and eigenbasis series. |
| `ThermalOperators.lean` | Section 4 | Single-mode and $n$-mode thermal density operators (`thermalOp`, `prodThermalOp`, `isDensityOp_prodThermalOp`), Glauber–Sudarshan P-representation (`opCharFun_prodThermalOp`), canonical Fock-space Gaussian density operators (`gaussianDensityOp`, `opCharFun_gaussianDensityOp`), Section 4 structure theorem (`exists_gaussianDensityOp_standardForm`), parameter uniqueness (`gaussianStructureParams_unique`), and Weyl/metaplectic/disentangling conjugation (Eq. 2.17, 2.21, 4.3–4.5, 5.11–5.14). |
| `EntropyDecomposition.lean` | Section 5 | Spectral diagonalization of positive trace-class operators (`exists_eigenbasis_of_isDensityOp`), cross-entropy nonnegativity and infinite-entropy divergence (`opCrossEntropy_nonneg`, `opCrossEntropy_eq_top_of_not_hasFiniteVonNeumannEntropy`), `opRelativeEntropy_eq_neg_entropy_add_opCrossEntropy`, and unconditional `opRelativeEntropy_add_opVonNeumannEntropyEReal_eq_opCrossEntropy`. |
| `ModeMarginals.lean` | Section 5 | Single-mode Fock Hilbert-sum slices, tensor-factor embeddings `modeLiftOp`, partial-trace marginals `modeMarginalOp` (`opCharFun_modeMarginalOp`, Observation 1), and $n$-mode product operators `modeProdOp`. |
| `PiTensorMarginals.lean` | Section 5 | Single-slot unitary factor splittings (`piTensorSingleSlotEquiv`), slot lifts `piTensorLiftOp`, partial-trace marginals `piTensorMarginalOp` (`operatorTrace_comp_piTensorMarginalOp`, `isDensityOp_piTensorMarginalOp`), product Hilbert bases `piHilbertBasis`, and finite tensor product operators `piTensorProdOp` on `UniformSpace.Completion (⨂[ℂ] k : ι, H k)`. |
| `ProductRelativeEntropy.lean` | Section 5 | **Lemma 1** (Eq. 5.1–5.3: `opRelativeEntropy_rankOne_eq_top`, `relativeEntropy_pureProjector_eq_top`), infinite-entropy self-relative-entropy witness, and **Lemma 2** (Eq. 5.4–5.7) on arbitrary Hilbert tensor products (`opCrossEntropy_piTensorProdOp`, `opRelativeEntropy_add_opVonNeumannEntropyEReal_piTensorProdOp`, `opRelativeEntropy_piTensorProdOp`), bridged via `piBosonFockEquiv` to `BosonFockSpace n` (`opCrossEntropy_modeProdOp`, `opRelativeEntropy_add_opVonNeumannEntropyEReal_modeProdOp`, `opRelativeEntropy_modeProdOp`) and finite matrices (`relativeEntropy_piKronecker`). |
| `GaussianEntropyScalar.lean` | Section 5 | **Lemma 3** (Eq. 5.8–5.10: `expectedPhotonNumber_eq_var_add_mean_sq`, `gaussianCrossLogThermal_eq_sub_expectedPhotonNumber`, `hasSum_mul_log_thermalFockProb`), finite-matrix unitary invariance (Eq. 5.15), extended-real relative entropy dichotomy (Observations 2–4, Eq. 5.16, `extendedGaussianRelativeEntropy_coe_right`), and classical/quantum relative entropy split (`extendedSingleModeRelEntropy_eq_classical_add_quantum`, `extendedSrcGaussianRelativeEntropy_eq_classical_add_quantum`, `gaussianRelativeEntropy_eq_classical_add_quantum`, Eq. 5.17–5.22, Remarks 1–3). |
| `RelativeEntropy.lean` | Sections 4 & 5 | Operator Eq. (4.6) (`opVonNeumannEntropy_gaussianDensityOp_standardForm`), operator Lemma 3 (`opCrossEntropy_gaussianDensityOp_thermalOp_coe`, dichotomy at $t_k = \infty$ / non-vacuum), operator Lemma 4 (`opRelativeEntropy_gaussianDensityOp_disentangle`), main relative entropy formulas (`opRelativeEntropy_gaussianDensityOp_extendedStandardForm_eq` Eq. 5.16, `opRelativeEntropy_gaussianDensityOp_standardForm_eq` Eq. 5.17 and `opRelativeEntropy_gaussianDensityOp_eq_classical_add_quantum` Eq. 5.22 for $0 < s_k \le \infty, 0 < t_k < \infty$, plus finite specializations `opRelativeEntropy_gaussianDensityOp_finiteStandardForm_eq` and `opRelativeEntropy_gaussianDensityOp_finite_eq_classical_add_quantum`), and 2-mode witnesses (`exists_twoMode_entangled_opRelativeEntropy_pos`, `exists_pureMode_gaussian_opRelativeEntropy_eq_classical_add_quantum`). |
| `PetzRenyiLimit.lean` | Section 6 | Finite-matrix Petz–Rényi invariance (`matrixPetzRenyiRelativeEntropy_unitary_conj`, Eq. 6.4), four-term decomposition (`gaussianPetzRenyi_eq_inv_sub_one_mul_log_overlap`, Eq. 6.11–6.16), **Lemma 5** (`tendsto_inv_mul_log_det_one_add_smul`, Eq. 6.28–6.34), exact $\mathcal{R}_\alpha^{II} + \mathcal{R}_\alpha^{IV}$ cancellation (`petzRenyiTermII_add_petzRenyiTermIV`), main $\alpha \to 1^-$ convergence theorem (`tendsto_gaussianPetzRenyi_nhdsLT_one`, lines 705–708), and witnesses for Eq. (6.18)–(6.20)/(6.27) and Eq. (6.37). |
| `PetzRenyiExtended.lean` | Section 6 | Extended-temperature ($0 < s_k < \infty$, $0 < t_k \le \infty$, line 548) four-term decomposition (`extendedGaussianPetzRenyi_eq_inv_sub_one_mul_log_overlap`), block cancellation across finite modes (`extendedPetzRenyiTermII_add_extendedPetzRenyiTermIV`), vacuum-marginal impossibility (`marginalCov_symplectic_conj_thermalDiag_ne_half_one`), strict Williamson bound (`one_lt_det_add_half_one_of_isGaussianCovariance`), divergence (`tendsto_extendedGaussianPetzRenyi_atTop_of_exists_top`), and unified `EReal` convergence (`tendsto_extendedGaussianPetzRenyi_nhdsLT_one`). |
| `PetzRenyi.lean` | Section 6 | Hilbert-space operator Petz–Rényi relative entropy `opPetzRenyiRelativeEntropy` (Eq. 6.1, 6.4), fractional-power Fock scaling (`cfc_rpow_gaussianDensityOp_standardForm`, Eq. 6.9–6.10), Wigner–Moyal overlap identities (`operatorTrace_cfc_rpow_gaussianDensityOp_eq_gaussianOverlapTrace`, `operatorTrace_cfc_rpow_gaussianDensityOp_eq_extendedGaussianOverlapTrace`), finite and extended operator convergence (`tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_nhdsLT_one`, `tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_atTop_of_exists_top`, `tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_eq_opRelativeEntropy`, lines 548, 578, 705–708), Eq. (6.1) witnesses (`exists_opPetzRenyiRelativeEntropy_eq_6_1_printed_ne`, `exists_matrixPetzRenyiRelativeEntropy_eq_6_1_printed_ne`), and 2-mode witness `exists_twoMode_entangled_tendsto_opPetzRenyi_pos`. |

---
