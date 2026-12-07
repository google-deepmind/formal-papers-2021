# Generalized Grassmann Algebras and Applications to Stochastic Processes (`arXiv:2103.11449`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Alpay, Paula Cerejeiras, and Uwe Kähler,
*Generalized Grassmann algebras and applications to stochastic processes*
(`arXiv:2103.11449`, DOI `10.1002/mma.7781`, compiled source
`Ternary_March_2.tex`).

## Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, and errata repairs
from Sections 2, 3, and 4 of `Ternary_March_2.tex` are
formalized and proved unconditionally under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms or
megatheorems. Four source discrepancies (each accompanied by a compiling counterexample and
sharp repair) are documented in [Formalization Notes](#formalization-notes).

All paper-specific declarations live inside `namespace Papers.arxiv_2103_11449` and are
exported through the umbrella module [`Papers/arxiv_2103_11449.lean`](Papers/arxiv_2103_11449/).
Paper-independent locally convex and Gaussian measure-theoretic prerequisites were contributed
to `PaperLib` under standard Lean axioms:

- `PaperLib.Analysis.LocallyConvex.SilvaSpace`: compactness, sequential convergence,
  equivalence of weak and strong compactness/sequential convergence, and continuous
  factorization from compact domains for compact inductive limits (Silva spaces).
- `PaperLib.Analysis.Distribution.SchwartzSpace.RealFactorization`: Hermite expansion on
  real Schwartz space $\mathcal{S}(\mathbb{R}, \mathbb{R})$ and $A = T^*T$ factorization of
  continuous symmetric nonnegative operators $\mathcal{S}(\mathbb{R}) \to_L \mathcal{S}'(\mathbb{R})$
  through $L^2(\mathbb{R}, dx)$.
- `PaperLib.Probability.Distributions.SchwartzGaussian`: Borel Gaussian probability measures
  on $\mathcal{S}'(\mathbb{R})$ with characteristic functional $\exp(-\frac{1}{2}\langle As, s\rangle)$,
  centered Gaussian marginals, and covariance $\langle A s_1, s_2\rangle = \langle Ts_1, Ts_2\rangle_2$.

## Module Map

| Module | Paper Section | Key Formalized Results |
| :--- | :--- | :--- |
| `TernaryIndex.lean` | §2 (``, ``) | `omega3`, `TernaryIndex`, `CanAdd`, `Le`, `IsBinary`, `sigma`, base-3 bijection `ternaryIndexNatEquiv` |
| `TernaryGrassmann.lean` | §2 (``, ``, §2.2) | `TernaryGrassmann`, `ternaryForm`, `ternary_rel_cube_zero`, `ternary_rel_omega_cube_one`, `liftAlgHom`, `ternaryAlgQuotEquiv`, `scalarPart`, `soul`, `pseudoConj`, `pseudoConj_pseudoConj`, `scalarPart_mul_pseudoConj` |
| `FiniteTernaryGrassmann.lean` | §2 (``, §2.1) | `FiniteTernaryGrassmann`, blade and $\mathbb{Z}_3$-gradings (`z3GradeDecomposition`, `z3GradeZeroSubalgebra`), `mul_mem_blade_of_mem_blade` (``), `pow_three_eq_zero_of_mem_blade_one` (``), `decomp_last_gen` (``), `comm_last_gen` (``), `pow_three_eq_zero_of_decomp_zero` (``), `tailSqProd`, `projectorAlgHom`, `isUnit_iff_scalarPart_ne_zero` (``) |
| `Completions.lean` | §3 (``, ``) | `InfiniteTernaryGrassmann`, `pNorm`, `pNorm_one_mul_le`, `pNorm_pow_mul_le_left`, `pNorm_pow_mul_le_right`, `TernaryCompletion`, `TernaryBanachAlgebra`, `TernaryFockSpace`, `paperInner_eq_inner_swap`, `pseudoConjCompletion` |
| `KondratievScale.lean` | §3.1 (``–``) | `KondratievWeight`, `weight_zero_eq_one_of_mul` (``), `expBase3Weight`, `WeightedHilbert`, `tendsto_norm_sq_embedLe`, `tendsto_norm_embedLe` (repaired `` + counterexamples), `KondratievTest` ($\mathfrak{S}_1$), `KondratievDual` ($\mathfrak{S}_{-1}$), `kondratievDual_isCompact_iff` (``), `kondratievDual_tendsto_iff` (``), `KondratievTest.strongDualEquiv` |
| `VageInequality.lean` | §3.1 (``, ``) | `vageConst`, `weightedMul`, `weightedMulRight`, `norm_weightedMul_le`, `norm_weightedMulRight_le`, `counterexample_norm_weightedMul_ne_right`, `KondratievDual.instRing`, `KondratievDual.instContinuousMul`, `KondratievDual.instIsTopologicalRing` |
| `FunctionalCalculus.lean` | §3.1 (``–invertibility), §3.2 (``) | `norm_weightedPow_le` (``), `hasSum_powerSeries_kondratievDual_of_step` (``), `exists_step_and_hasSum_powerSeries_kondratievDual` (repaired `` + `counterexample_body_red_sq_condition`), `isUnit_iff_coeff_zero_ne_zero`, `leftMulOp`, `basisMulOp`, `basisMulAdjointOp`, `berezinIntegral`, `leftMulAdjointSeq`, `inner_leftMulOp_one_eq` (``) |
| `SpectralKernel.lean` | §4 (``, ``) | `fourierDiffQuot`, `covarianceKernel`, `covarianceKernel_posSemidef`, `angularFourierLp`, `angularFourierInvLp`, `inDomSm`, `spectralMultiplier` |
| `SpectralMultiplier.lean` | §4 (``) | `intervalIndicatorLp`, `fm`, `inner_fm_eq_inv_two_pi_mul_covarianceKernel`, `xiLp`, `angularFourier_hermiteFunction`, `SpectralDensityBound`, `smHermiteFun`, `exists_smHermiteFun_holder_bounds`, `inner_xiLp_fm_eq_intervalIntegral` |
| `StochasticProcesses.lean` | §4 (``, ``, ``, Thm 4.4, ``) | `fockEmbedding`, `stochasticProcessOp`, `inner_stochasticProcessOp_one_eq`, `spectralProcess`, `exists_hasDerivAt_spectralProcess_step`, `spectralProcessDual_hasTVSDerivAt`, `spectralProcess_expBase3_hasDerivAt`, `exists_hilbert_integral_in_kondratievDual`, `kondratievDual_hilbert_integral_unique`, `schwartzGaussian_process_and_factorization`, `counterexample_gaussian_factor_of_two` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2103_11449'
lake exe axioms --module 'Papers.arxiv_2103_11449'
```

## Source & Attribution

- **Title**: *Generalized Grassmann algebras and applications to stochastic processes*
- **Author(s)**: Daniel Alpay, Paula Cerejeiras, Uwe Kähler
- **Copyright**: Copyright © 2021 Daniel Alpay, Paula Cerejeiras, Uwe Kähler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.11449 (`arXiv:2103.11449v1`); DOI: https://doi.org/10.1002/mma.7781; Wiley Mathematics (CPAM / Math. Nachr. / RSA / J. Graph Theory) (Rank #150)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Discrepancies identified in the compiled LaTeX source
`Ternary_March_2.tex` (`arXiv:2103.11449`,
DOI `10.1002/mma.7781`) of Daniel Alpay, Paula Cerejeiras, and Uwe Kähler,
*Generalized Grassmann algebras and applications to stochastic processes*, together with
mechanized counterexamples and repaired statements proved under standard Lean axioms.

### 1. Missing square root in the definition of $\|\cdot\|_{\mathcal{H}_{-p}}$ and Proposition ``

- **Source location**: Section 3.1, Definition at `Ternary_March_2.tex:568-573` and
  Proposition `` at `Ternary_March_2.tex:584-596` (also reflected in
  the scalar factor $|\alpha_n|^2$ in the proof of Corollary `` at
  `Ternary_March_2.tex:740-741`).
- **Discrepancy**: The definition at lines 568–573 writes
  $\|f\|_{\mathcal{H}_{-p}} := \sum_{\boldsymbol{\nu} \in \mathcal{I}} |f_{\boldsymbol{\nu}}|^2 c_{\boldsymbol{\nu}}^{-2p}$
  without a square root, whereas the proof of Theorem `` (line 627) uses the
  genuine Hilbert norm $\|f\|_{\mathcal{H}_{-p}} = \bigl(\sum_{\boldsymbol{\nu}} |f_{\boldsymbol{\nu}}|^2 c_{\boldsymbol{\nu}}^{-2p}\bigr)^{1/2}$.
  The un-rooted functional fails positive homogeneity ($N(2f) = 4 N(f) \ne 2 N(f)$), and for
  the genuine Hilbert norm Proposition `` yields
  $\lim_{p\to\infty} \|f\|_{\mathcal{H}_{-p}} = |f_{\mathbf{0}}|$, not $|f_{\mathbf{0}}|^2$.
- **Counterexamples**:
  - `Papers.arxiv_2103_11449.counterexample_missing_sqrt_norm`
    (`Papers/arxiv_2103_11449/KondratievScale.lean`): on the canonical base-3 exponential
    weight at $p = 0$ with $f = 2 \mathbf{e}^{\mathbf{0}}$, the un-rooted sum satisfies
    $N(2f) = 4 N(f) \ne \|2\| N(f)$.
  - `Papers.arxiv_2103_11449.counterexample_limit_norm_missing_sqrt`
    (`Papers/arxiv_2103_11449/KondratievScale.lean`): for $f = 2 \mathbf{e}^{\mathbf{0}}$
    on the canonical base-3 exponential weight, $\|f\|_{\mathcal{H}_{-p}} = 2 \ne 4 = |f_{\mathbf{0}}|^2$
    for every $p \in \mathbb{N}$, so $\|f\|_{\mathcal{H}_{-p}}$ does not tend to $|f_{\mathbf{0}}|^2$.
- **Repaired statements**:
  - `Papers.arxiv_2103_11449.tendsto_norm_sq_embedLe`:
    $\lim_{p\to\infty} \|f\|_{\mathcal{H}_{-(p_0+p)}}^2 = |f_{\mathbf{0}}|^2$.
  - `Papers.arxiv_2103_11449.tendsto_norm_embedLe`:
    $\lim_{p\to\infty} \|f\|_{\mathcal{H}_{-(p_0+p)}} = |f_{\mathbf{0}}|$.

### 2. Norm-commutativity step $\|fg\|_{\mathcal{H}_{-p}} = \|gf\|_{\mathcal{H}_{-p}}$ in the proof of Theorem ``

- **Source location**: Section 3.1, closing paragraph of the proof of Theorem ``
  (`Ternary_March_2.tex:681`).
- **Discrepancy**: While both Våge inequalities
  $\|fg\|_{\mathcal{H}_{-p}} \le C_{p-q}\|f\|_{\mathcal{H}_{-q}}\|g\|_{\mathcal{H}_{-p}}$
  and $\|gf\|_{\mathcal{H}_{-p}} \le C_{p-q}\|f\|_{\mathcal{H}_{-q}}\|g\|_{\mathcal{H}_{-p}}$
  hold, the proof deduces the second inequality from the claim
  $f_{\boldsymbol{\nu}} g_{\boldsymbol{\mu}} \sigma(\boldsymbol{\nu},\boldsymbol{\mu})\mathbf{e}^{\boldsymbol{\nu}+\boldsymbol{\mu}} = g_{\boldsymbol{\mu}} f_{\boldsymbol{\nu}} \sigma(\boldsymbol{\mu},\boldsymbol{\nu})\mathbf{e}^{\boldsymbol{\mu}+\boldsymbol{\nu}}$
  and concludes $\|fg\|_{\mathcal{H}_{-p}} = \|gf\|_{\mathcal{H}_{-p}}$. Because
  $\sigma(\boldsymbol{\nu},\boldsymbol{\mu}) \ne \sigma(\boldsymbol{\mu},\boldsymbol{\nu})$
  in general, distinct pairs $(\boldsymbol{\nu}, \boldsymbol{\mu})$ summing to the same
  multi-index interfere differently in $fg$ and $gf$, so $\|fg\|_{\mathcal{H}_{-p}} \ne \|gf\|_{\mathcal{H}_{-p}}$
  in general.
- **Counterexamples**:
  - `Papers.arxiv_2103_11449.counterexample_norm_weightedMul_ne_right` and
    `Papers.arxiv_2103_11449.counterexample_norm_weightedMul_ne_right_expBase3`
    (`Papers/arxiv_2103_11449/VageInequality.lean`): explicit elements $f \in \mathcal{H}_{-q}$,
    $g \in \mathcal{H}_{-p}$ ($q < p$) for every admissible Kondratiev weight (and specifically
    the canonical base-3 exponential weight at $q = 0, p = 1$) with
    $\|fg\|_{\mathcal{H}_{-p}} \ne \|gf\|_{\mathcal{H}_{-p}}$.
- **Repaired proof**:
  - `Papers.arxiv_2103_11449.norm_weightedMulRight_le`
    (`Papers/arxiv_2103_11449/VageInequality.lean`) proves the second Våge inequality directly
    by the same Cauchy–Schwarz argument as `norm_weightedMul_le`, using only
    $|\sigma(\boldsymbol{\mu}, \boldsymbol{\nu})| = 1$.

### 3. Squared-modulus condition $|f_{\mathbf{0}}|^2 < R/C_2$ in the proof of Corollary ``

- **Source location**: Section 3.1, proof of Corollary ``
  (`Ternary_March_2.tex:755-761`).
- **Discrepancy**: Substituting the un-rooted limit from Proposition `` into
  the condition $\|f\|_{\mathcal{H}_{-q}} < R / C_2$ produces the weaker inequality
  $|f_{\mathbf{0}}|^2 < R / C_2$ (line 758), which does not guarantee convergence of the
  power series $F(f)$ in $\mathfrak{S}_{-1}$.
- **Counterexample**:
  - `Papers.arxiv_2103_11449.counterexample_body_red_sq_condition`
    (`Papers/arxiv_2103_11449/FunctionalCalculus.lean`): on the canonical base-3 exponential
    weight with $R = (2 C_2)^{-1}$, $F(\lambda) = \sum_{n=0}^\infty (\lambda / R)^n$, and
    $f = R \cdot 1$, the series converges absolutely for $|\lambda| < R$ and satisfies
    $|f_{\mathbf{0}}|^2 < R / C_2$, yet $\sum_{n=0}^\infty \alpha_n f^n$ diverges in
    $\mathfrak{S}_{-1}$.
- **Repaired statements**:
  - `Papers.arxiv_2103_11449.exists_step_and_hasSum_powerSeries_kondratievDual` and
    `Papers.arxiv_2103_11449.summable_powerSeries_kondratievDual`
    (`Papers/arxiv_2103_11449/FunctionalCalculus.lean`) prove convergence under the sharp
    condition $|f_{\mathbf{0}}| < R / C_2$.

### 4. Factor-of-2 discrepancy in the Gaussian characteristic functional and covariance on $\mathcal{S}'(\mathbb{R})$

- **Source location**: Section 4, case $S = \mathcal{S}(\mathbb{R})$
  (`Ternary_March_2.tex:1041-1059`, equations `(1044)` and `\eqref{wa123}`).
- **Discrepancy**: The text applies the Bochner–Minlos theorem to $\exp(-\langle A s, s\rangle)$
  to obtain a centered Gaussian measure $P_A$ on $\mathcal{S}'(\mathbb{R})$ satisfying
  $\mathbb{E}_{P_A}[e^{-i\langle \cdot, s\rangle}] = e^{-\langle A s, s\rangle}$ and simultaneously
  asserts that $Q_s(\omega) = \langle \omega, s\rangle$ has covariance
  $\mathbb{E}_{P_A}[Q_{s_1} Q_{s_2}] = \langle A s_1, s_2\rangle$. Because a centered real
  Gaussian random variable $Z \sim \mathcal{N}(0, \sigma^2)$ has characteristic function
  $\mathbb{E}[e^{-itZ}] = e^{-\frac{1}{2}\sigma^2 t^2}$, the two equations differ by a
  factor of $2$: characteristic functional $e^{-\langle A s, s\rangle}$ yields covariance
  $2\langle A s_1, s_2\rangle$, whereas covariance $\langle A s_1, s_2\rangle$ corresponds to
  characteristic functional $e^{-\frac{1}{2}\langle A s, s\rangle}$.
- **Counterexample**:
  - `Papers.arxiv_2103_11449.counterexample_gaussian_factor_of_two`
    (`Papers/arxiv_2103_11449/StochasticProcesses.lean`): for the canonical continuous
    symmetric positive operator `A = SchwartzMap.l2CovarianceOp` (with
    $\langle A \xi_0, \xi_0 \rangle = 1$), no Borel probability measure $P$ on
    $\mathcal{S}'(\mathbb{R})$ can simultaneously satisfy
    $\mathbb{E}_P[e^{-i\langle \cdot, s\rangle}] = e^{-\langle A s, s\rangle}$ for all
    $s \in \mathcal{S}(\mathbb{R})$ and $\mathbb{E}_P[Q_{\xi_0}^2] = \langle A \xi_0, \xi_0\rangle$.
- **Repaired statements**:
  - `Papers.arxiv_2103_11449.schwartzGaussian_process_and_factorization`
    (`Papers/arxiv_2103_11449/StochasticProcesses.lean`): for any continuous symmetric positive
    $A : \mathcal{S}(\mathbb{R}) \to_L \mathcal{S}'(\mathbb{R})$, constructs $P_A$ with
    $\mathbb{E}_{P_A}[e^{-i\langle \cdot, s\rangle}] = e^{-\frac{1}{2}\langle As, s\rangle}$
    and covariance $\mathbb{E}_{P_A}[Q_{s_1} Q_{s_2}] = \langle A s_1, s_2\rangle = \langle T s_1, T s_2\rangle_2$,
    matched by the ternary Grassmann process $s \mapsto M_{X(T_{\mathbb{C}} s)}$.
  - `Papers.arxiv_2103_11449.schwartzGaussian_unscaled_charFun_covariance`
    (`Papers/arxiv_2103_11449/StochasticProcesses.lean`): records the dual scaling where
    $\mathbb{E}[e^{-i\langle \cdot, s\rangle}] = e^{-\langle As, s\rangle}$ yields covariance
    $2\langle A s_1, s_2\rangle$.
