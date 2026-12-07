# Formalization of *A variational non-linear constrained model for the inversion of FDEM data* (`arXiv:2107.00384`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

These notes record three statement discrepancies in Section 4 of A. Buccini and P. Díaz de Alba,
*A variational non-linear constrained model for the inversion of FDEM data* (`arXiv:2107.00384`,
`paper.tex`), together with compiling Lean 4 counterexamples on the
paper's domain carriers (`cfg.n = 2`, `cfg.μ₀ = vacuumPermeability`) and sharp amended theorems
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2107_00384`.

---

### 1. Finite-`β` Splitting Consensus, `[GS99]` $C^1$ Smoothness, and Full-Sequence Convergence (`paper.tex:294, 301–308`)

### Source Citation

- **Location**: `paper.tex`, Section 4, Equations (4.1) and (4.2), and Theorem 2 at lines 291–308 (`arXiv:2107.00384`).
- **Verbatim LaTeX** (`paper.tex:294, 301–308`):
  ```latex
  where $\beta>0$ is a fixed parameter. Obviously, if $\beta$ is large enough, the solutions of \eqref{eq:modelnoise} and \eqref{eq:modelnoise_alt} are the same.
  ...
  The convergence of the iterations in \eqref{eq:alt_min} is guaranteed by the results in \cite{GS99}. In particular, it holds the following
  \begin{thm}
  	Let $\mathbf{\Sigma}^{(k)}$ and $\mathbf{\Xi}^{(k)}$ denote the iterates defined in \eqref{eq:alt_min}, then
  	$$
  	(\mathbf{\Sigma}^{(k)},\mathbf{\Xi}^{(k)})\rightarrow(\mathbf{\Sigma}^{*},\mathbf{\Xi}^{*})\quad\mbox{as}\quad k\rightarrow\infty,
  	$$
  	where $(\mathbf{\Sigma}^{*},\mathbf{\Xi}^{*})$ is a stationary point of the functional in \eqref{eq:modelnoise_alt} that depends on the initial guess $\mathbf{\Xi}^{(0)}$. Moreover, if $\beta$ is large enough (possibly $\beta=\infty$), $\mathbf{\Sigma}^{*}=\mathbf{\Xi}^{*}=\widehat\Sigmab$, where $\widehat\Sigmab$ is a stationary point of the functional in \eqref{eq:modelnoise} that depends on $\mathbf{\Xi}^{(0)}$.
  \end{thm}
  ```

### Mathematical Analysis

1. **Quadratic penalties at finite $\beta > 0$**: Consider the quadratic splitting energy
   $$
   J_\beta(\Sigma, \Xi) = \frac{1}{2}\|\mathbf{M}(\Sigma) - \mathbf{B}^\delta\|_F^2
   + \frac{\gamma}{q}\|\mathbf{D}(\Xi)\|_q^q + \frac{\beta}{2}\|\Sigma - \Xi\|_F^2.
   $$
   At any consensus pair $(\Sigma, \Sigma)$ with $\Sigma \ne 0$ and any finite $\beta > 0$,
   radial contraction $\Xi(t) = (1 - t)\Sigma$ preserves the data-misfit term and lowers
   $\frac{\gamma}{q}\|\mathbf{D}(\Xi(t))\|_q^q = (1 - t)^q \frac{\gamma}{q}\|\mathbf{D}(\Sigma)\|_q^q$
   by order $\Omega(t)$ (since the Dirichlet Laplacian $\mathbf{D}$ is injective, so
   $\|\mathbf{D}(\Sigma)\|_q^q > 0$), whereas the quadratic penalty $\frac{\beta}{2}\|t\Sigma\|_F^2 =
   O(t^2)$ vanishes to second order at $t = 0$. Consequently, no nonzero $\Sigma$ can satisfy
   consensus $\Xi^* = \Sigma^*$ at any minimizer of the $\Xi$-subproblem (and in particular at any
   global minimizer or alternating-minimization cluster point) for any finite $\beta > 0$; consensus
   holds only in the limit $\beta \to \infty$ (as parenthetically noted in `possibly \beta = \infty`).
2. **`[GS99]` $C^1$ smoothness for $0 < q \le 1$**: Line 301 cites Grippo–Sciandrone (1999) `[GS99]`,
   which requires continuous differentiability ($C^1$) on the feasible domain. For $0 < q \le 1$,
   $\Xi \mapsto \|\mathbf{D}(\Xi)\|_q^q$ is not Fréchet differentiable at $\Xi = 0$ (vertical
   tangent for $0 < q < 1$, conical kink for $q = 1$).
3. **Non-convergence of the full sequence $(\Sigma^{(k)}, \Xi^{(k)})$**: Even when each subproblem
   is solved to exact global optimality (`IsAltMinSeq`), non-convexity of the nonlinear FDEM
   forward map $\mathbf{M}(\Sigma)$ allows the $\Sigma$-subproblem at $\Xi = 0$ to admit two
   distinct tied global minimizers $\Sigma_A \ne \Sigma_B$ (constructed explicitly on a thin-layer
   $n = 2$ physical survey via intermediate-value balance across the $0$-response branch and a
   large-conductivity branch), while choosing $\gamma$ large enough for $q = 1$ forces
   $\Xi^{(k)} = 0$ for all $k$. Alternating between $\Sigma_A$ and $\Sigma_B$ produces an exact
   `IsAltMinSeq` iterate sequence that oscillates forever without converging as a full sequence.

### Compiling Counterexamples

- **Modules**: `Papers/arxiv-2107.00384/SplittingCounterexamples.lean`,
  `Papers/arxiv-2107.00384/SplittingStationarity.lean`, and
  `Papers/arxiv-2107.00384/SplittingOscillation.lean`.
- **Lean declarations** (`namespace Papers.arxiv_2107_00384`):
  - `xiSubproblem_minimizer_eq_zero_of_eq`: proves for every `cfg : FDEMDevice`, `N`, `q > 0`,
    `γ > 0`, and finite `β > 0` that if `Ξ` minimizes the `Ξ`-subproblem at `S` and `S = Ξ`, then
    `S = 0`.
  - `erratum_splitting_global_min_ne`: exhibits a multi-layer physical `FDEMDevice` (`cfg.n = 2`,
    `cfg.μ₀ = vacuumPermeability`) such that for every `N > 0`, realizable nonzero data
    `Bδ = fdemDataMat cfg S_ref ≠ 0`, every `q ∈ (0, 2]`, and every finite `β > 0`, global
    minimizers `(S*, Ξ*)` of Equation (4.1) exist (`exists_isMin_fdemSplittingObj`), every global minimizer
    satisfies `S* ≠ Ξ*`, and no global minimizer `Shat` of Equation (3.1) yields a consensus minimizer
    `(Shat, Shat)` of Equation (4.1).
  - `erratum_altMin_cluster_ne_of_initial`: proves on a `cfg.n = 2` physical `FDEMDevice` with
    realizable nonzero data for every `N > 0`, `q ∈ (0, 2]`, and every finite `β > 0` that
    alternating-minimization sequences starting from `Ξ₀ = S_ref` admit cluster points, while
    every cluster point `(S*, Ξ*)` satisfies `S* ≠ Ξ*`.
  - `erratum_altMin_not_tendsto`: exhibits a `cfg.n = 2` physical `FDEMDevice` (`cfg.μ₀ =
    vacuumPermeability`) such that for every `N > 0` there exist `Bδ ≠ 0`, `γ > 0`, `q = 1 ∈ (0, 2]`,
    `β > 0`, and an exact `IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq` that has no limit
    `(S*, Ξ*)` as `k → ∞`.
  - `not_differentiableAt_rpowSum_fdemLaplacianVec_zero` and
    `not_differentiableAt_xiSubproblemEnergy_zero`: refute Fréchet differentiability of
    `‖D(Ξ)‖_q^q` and `xiSubproblemEnergy` at `0` for all `n, N > 0`, `γ > 0`, and `0 < q ≤ 1`.

### Amended Statements

- **Modules**: `Papers/arxiv-2107.00384/SplittingAlgorithm.lean` and
  `Papers/arxiv-2107.00384/SplittingStationarity.lean`.
- **Lean declarations** (`namespace Papers.arxiv_2107_00384`):
  - `exists_subseq_tendsto_isAltMinSeq` (`0 < q`): uniform boundedness, existence of convergent
    subsequences of `IsAltMinSeq` iterates, and coordinatewise global minimality for all `0 < q`.
  - `isCoordMin_cluster_isAltMinSeq` (`0 < q`, covering both `0 < q < 1` and `1 ≤ q ≤ 2`): every
    cluster point `(S*, Ξ*)` of `IsAltMinSeq` is a coordinatewise global minimizer of
    `fdemSplittingObj` in both `Σ` and `Ξ`, proved via the energy monotonicity chain
    (`altMinSeq_energy_le_of_le`).
  - `tendsto_frobeniusNormSq_diff_isAltMinSeq_of_one_le` (`1 ≤ q`): by strong convexity of the
    `Ξ`-subproblem, `‖Ξ^{(k+1)} - Ξ^{(k)}‖_F² → 0`.
  - `fderiv_fdemSplittingEnergy_eq_zero_of_isCoordMin` (`1 < q`, interior `S*`): joint Fréchet
    stationarity `fderiv ℝ (fun p ↦ fdemSplittingEnergy ... p.1 p.2) (S*, Ξ*) = 0`.
  - `exists_subseq_tendsto_isMin_fdemNoisyObj_of_splitting`: `β → ∞` limit proving
    `‖S_k - Ξ_k‖_F² → 0` and subsequential recovery of a consensus global minimizer `S*` of Equation (3.1)
    (`fdemNoisyObj`).

---

### 2. TGSVD Ambient Dimension `2n`, Index Range `1..κ + p - 2n`, and Missing `√β` (`paper.tex:381–403, 424–439, 532`)

### Source Citation

- **Location**: `paper.tex`, Section 4.1, Equations (4.8) and (4.9) (lines 381–403), lines 424–442, and Algorithm 1 line 532 (`arXiv:2107.00384`).
- **Verbatim LaTeX** (`paper.tex:381–403, 429–433, 436–442`):
  ```latex
  We introduce a regularization matrix $\widehat{L}\in\R^{p\times 2n}$ ($p\leq 2n$), whose null space approximately contains the sought solution~\cite{rr13}. Under the assumption $\mathcal{N}(\widetilde{J}_l)\cap\mathcal{N}(\widehat{L})=\{\mathbf{0}\}$, problem~\eqref{leastsquaresnew} is replaced by
  \begin{equation}\label{eq:q}
  \min_{\mathbf{q}\in\mathcal{S}} \norm{L\mathbf{q}}_2^2, \qquad
  \mathcal{S} = \{ \mathbf{q}\in\R^{2n} \,:\, \widetilde{J}_l^T\widetilde{J}_l\mathbf{q}=-\widetilde{J}_l^T\widetilde{\mathbf{r}}(\sigmab^{(l)}) \}.
  \end{equation}
  ...
  Under the assumption that $m=2 m_\rho m_h m_\omega<2n$, common in the generality of cases, the truncated GSVD (TGSVD) solution $\mathbf{q}^{(l)}$ (see~\cite{Hansen} for details) can be written as
  \begin{equation}\label{eq:qGSVD}
  \mathbf{q}^{(l)}_{\rm GSVD} = -\sum_{i=p-\ell+1}^p
      \frac{\mathbf{u}_i^T\widetilde{\mathbf{r}}^{(l)}}{c_{i-2n+\kappa}}\, \mathbf{z}_i
      - \sum_{i=p+1}^{2n} (\mathbf{u}_i^T\widetilde{\mathbf{r}}^{(l)})\, \mathbf{z}_i,
  \end{equation}
  where $\ell$ is fixed, $\kappa=\rank(\widetilde{J}_l)$, $\ell=1,\ldots,\kappa+p-2n$ is the regularization parameter, and $\mathbf{r}^{(l)}=\mathbf{r}(\sigmab^{(l)})$.
  ...
  \widehat{\bm{r}}^{(l)}=\widehat{M}(\sigmab_j^{(k,l)})-\begin{bmatrix}
  \bm{b}_j^\delta\\\xib^{(k)}_j
  \end{bmatrix}=\begin{bmatrix}
  M(\sigmab_j^{(k,l)})-\bm{b}_j^\delta\\\sqrt{\beta}(\sigmab_j^{(k,l)}-\xib^{(k)}_j)\end{bmatrix},
  ```

### Mathematical Analysis

1. **Column dimension $n$ vs. $2n$**: Since the magnetic permeability is fixed to $\mu \equiv \mu_0$
   (`paper.tex:172–173`), the 1D conductivity vector $\sigma$ and Gauss–Newton step $\mathbf{q}$
   belong to $\mathbb{R}^n$, and $\widetilde{J}_l \in \mathbb{R}^{2m \times n}$ has $n$ columns
   (unlike joint $(\sigma, \mu)$ inversion in `[ddr17]`, which has $2n$ columns). Writing
   $\widehat{L} \in \mathbb{R}^{p \times 2n}$, $\mathbf{q} \in \mathbb{R}^{2n}$, and sums up to $2n$
   carries over the $2n$ column dimension from joint $(\sigma, \mu)$ inversion.
2. **Empty TGSVD index range over $\mathbb{Z}$**: Because $\widetilde{J}_l$ has $n$ columns
   ($\kappa = \mathrm{rank}(\widetilde{J}_l) \le n$) and standard derivative regularizers satisfy
   $p \le n$, one has $\kappa + p \le 2n$, making the integer range $\ell = 1, \dots, \kappa + p -
   2n$ empty over $\mathbb{Z}$ so the literal sum evaluates to $0$.
3. **Missing $\sqrt{\beta}$ in middle term at line 430**: Because $\widehat{M}(\sigma) =
   [\widetilde{M}(\sigma);\; \sqrt{\beta}\sigma]$, the middle expression at line 430 requires
   $[\widetilde{\mathbf{b}}_j^\delta;\; \sqrt{\beta}\xi_j^{(k)}]$ (matching line 329,
   Equation (4.3), and the right-hand side at line 432).

(Note: For the Armijo–Goldstein step in Equation (4.7), because $\widehat{J}(\sigma^{(l)})
\mathbf{q}^{(l)}_{\mathrm{GSVD}}$ is the orthogonal projection of $-\widehat{\mathbf{r}}^{(l)}$ onto
the retained left generalized singular subspace at every truncation level $\ell$, the directional
descent identity $\|\widehat{J}_l \mathbf{q}_\ell\|_2^2 = -\langle \widehat{J}_l \mathbf{q}_\ell,
\widehat{\mathbf{r}}^{(l)}\rangle$ holds automatically, so a positive step $\alpha_l > 0$ keeping
$\sigma^{(l+1)} \in \mathrm{colConePos}$ always exists whenever $\sigma^{(l)}$ lies in the open
positive orthant `colConePos cfg.n`.)

### Compiling Counterexamples

- **Modules**: `Papers/arxiv-2107.00384/GaussNewton.lean` and
  `Papers/arxiv-2107.00384/TruncatedGSVD.lean`.
- **Lean declarations** (`namespace Papers.arxiv_2107_00384`):
  - `erratum_tgsvd_dimension_mismatch`: proves `2 * n ≠ n` for every `0 < n`.
  - `erratum_tgsvd_index_range_empty`: proves over signed integers `n p κ ℓ : ℤ` that
    `¬ (1 ≤ ℓ ∧ ℓ ≤ κ + p - 2 * n)` whenever `p ≤ n` and `κ ≤ n`.
  - `erratum_tgsvd_empty_sum_vs_true_min`: constructs a concrete `n = 2, p = 2, κ = 2` instance
    `(A, L, r)` with `ker A ∩ ker L = {0}` whose unique `IsNullSpaceMin A L r` solution is
    `![1, 0] ≠ 0`, whereas the sum over `Finset.Icc (1 : ℤ) ((2 : ℤ) + 2 - 2 * 2)` evaluates to
    `0 ≠ ![1, 0]`.
  - `erratum_augmentedResidual_sub_missing_sqrt_beta`: proves `augmentedVec cfg β σ -
    Sum.elim (realStack bδ) ξ ≠ augmentedResidual cfg bδ ξ β σ` whenever `0 ≤ β`, `β ≠ 1`, and
    `ξ ≠ 0`.

### Amended Statements

- **Modules**: `Papers/arxiv-2107.00384/GaussNewton.lean` and
  `Papers/arxiv-2107.00384/TruncatedGSVD.lean`.
- **Lean declarations** (`namespace Papers.arxiv_2107_00384`):
  - `augmentedJacobian_transpose_mul_self_eq`, `posDef_augmentedJacobian_transpose_mul_self`,
    `rank_augmentedJacobian_eq`, and `existsUnique_leastSquares_augmentedJacobian`: prove on the
    `n`-column augmented Jacobian `Ĵ(σ)` that `Ĵᵀ Ĵ = J̃ᵀ J̃ + β I_n` is positive definite of full
    column rank `cfg.n` whenever `β > 0`, yielding a unique least-squares step.
  - `IsNullSpaceMin`, `isNullSpaceMin_iff_normalEq`, `exists_isNullSpaceMin_paigeSaundersGSVD`, and
    `existsUnique_isNullSpaceMin_of_ker_disjoint`: establish the Paige–Saunders GSVD representation
    and uniqueness for Equation (4.8) in column dimension `n` under `ker A ∩ ker L = {0}`.
  - `paigeSaundersTGSVDCoord`, `paigeSaundersTGSVDStep`,
    `isNullSpaceMin_paigeSaundersTGSVDStep_full`,
    `euclidNormSq_mulVec_paigeSaundersTGSVDStep_mono`,
    `euclidNormSq_mulVec_paigeSaundersTGSVDStep_eq_neg_dotProduct`, and
    `exists_paigeSaundersTGSVD_augmentedJacobian`: formalize the repaired `ℝ^n` truncated
    Paige–Saunders GSVD step parameterized by retained generalized singular component count `ℓ : ℕ`,
    recovering the full `IsNullSpaceMin` step at `s_g ≤ ℓ`, monotonicity of the regularization
    seminorm, automatic `ker Ĵ(σ) = {0}` with `r_g + s_g = cfg.n`, and the orthogonal-projection
    descent identity for every `ℓ`.
  - `exists_armijo_pos_step_colConePos`, `exists_armijo_pos_step_normalEq`,
    `exists_armijo_pos_step_paigeSaundersTGSVDStep`, and `exists_gaussNewton_step_witness`: prove
    existence of a positive open-orthant Armijo–Goldstein step `α > 0` on `colConePos cfg.n` for
    any sufficient-descent direction, for the exact normal-equation step, and for **every**
    truncation level `ℓ : ℕ` of `paigeSaundersTGSVDStep`.

---

### 3. Neumann Laplacian Kernel, Coercivity, and Normal-Equation / Algorithm 1 Typos (`paper.tex:449–463, 467, 506, 512, 547–548`)

### Source Citation

- **Location**: `paper.tex`, Section 4.1, Equation (4.11) (lines 449–463), Equation (4.12) (line 467), lines 506 and 512, and Algorithm 1 (lines 547–548) (`arXiv:2107.00384`).
- **Verbatim LaTeX** (`paper.tex:449–463, 504–512, 546–548`):
  ```latex
  To simplify the computations we consider a modified version of the $\mathbf{D}$ operator, namely we impose reflexive boundary conditions to the discretization of the Laplacian.
  ...
  Using the factorization \eqref{eq:fact} we get
  $$
  {C}^T\left({I}+\eta{\Lambda}^T{\Lambda}T\right){C}\xib^{(k,l+1)}=\sigmab^{(k+1)}+\eta {D}^T\mathbf{u}^{(l)}.
  $$
  Thus, we can compute $\xib^{(k,l+1)}$ as
  $$
  \xib^{(k,l+1)}={C}^T\left({I}+\eta\Lambda^T\Lambda\right)^{-1}{C}(\sigmab^{(k+1)}+\eta {D}^T\mathbf{u}^{(l)}),
  $$
  ...
  \widetilde{\mathbf{u}}^{(l)}=D\xib^{(k,l)}\;
   \mathbf{u}^{(l)}=\widetilde{\mathbf{u}}^{(l)}\left(1-\left(\frac{(\widetilde{\mathbf{u}}^{(j)})^2+\varepsilon^2}{\varepsilon^2}\right)^{q/2-1}\right) \;
  \xib^{(k,l+1)}={C}^T\left({I}+\eta\Lambda^T\Lambda\right)^{-1}{C}(\sigmab^{(k+1)}+\eta{D}^T\mathbf{u}^{(j)})
  ```

### Mathematical Analysis

1. **Neumann kernel vs. Section 3 coercivity (`paper.tex:118, 213, 271` vs. `449–463`)**: Section 3
   establishes coercivity (Proposition 3.2) using $\mathsf{rank}(D) = nN$ under zero (Dirichlet)
   boundary conditions. Replacing $D$ by reflexive (Neumann) boundary conditions yields
   $D_{\mathrm{Neu}} = L_N \oplus L_n$, whose kernel contains every constant matrix $c\cdot\mathbf{1}$,
   so $\mathsf{rank}(D_{\mathrm{Neu}}) < nN$. Because passive reflection satisfies
   $\|R_{\omega,0}(\lambda)\| \le 1$, $\mathbf{M}(\Sigma)$ is uniformly bounded across all
   $\Sigma \in \mathbb{R}^{n \times N}$, so substituting $D_{\mathrm{Neu}}$ into Section 3's
   objective (3.2) leaves the energy bounded along $\Sigma_k = k\cdot\mathbf{1} \ge 0$ as
   $\|\Sigma_k\|_F^2 \to \infty$. Inside the $\Xi$-subproblem (4.12), by contrast,
   the proximal term $\frac{1}{2}\|\xi - \sigma^{(k+1)}\|_2^2$ ensures $1$-strong convexity and
   coercivity even for singular $D_{\mathrm{Neu}}$.
2. **Typographical factor `T` at line 506 and index/dimension typos at lines 512, 547–548**: Line 506
   writes $C^T(I + \eta \Lambda^T \Lambda T)C$ with an extra symbol $T$ instead of
   $C^T(I + \eta \Lambda^T \Lambda)C$ (matching line 510); Algorithm 1 lines 547–548 write
   superscript $(j)$ instead of $(l)$ outside the `parfor j` loop; and line 512 refers to an
   $n \times n$ rather than $nN \times nN$ 2D cosine transform.

### Compiling Counterexamples

- **Module**: `Papers/arxiv-2107.00384/SplittingCounterexamples.lean`.
- **Lean declarations** (`namespace Papers.arxiv_2107_00384`):
  - `fdemNeumannLaplacianVec_const`, `not_injective_fdemNeumannLaplacianVec`,
    `not_posDef_neumannLaplacian2D`, and `rank_neumannLaplacian2D_lt`: prove constant matrices lie
    in $\ker(\mathbf{D}_{\mathrm{Neu}})$, giving a counterexample to injectivity, positive definiteness, and rank
    `n * N`.
  - `erratum_neumann_coercivity_fails`, `exists_complexFrobeniusNormSq_fdemDataMat_le`,
    `erratum_neumann_noisyEnergy_bounded_at_infinity`, and `exists_neumann_noncoercive_witness`:
    prove uniform boundedness of `fdemDataMat` and of the Neumann-substituted Section 3 objective
    along `S_k = k · 𝟏 ≥ 0` (`¬ Tendsto ... atTop atTop`).
  - `erratum_normalEq_dct_formula_mismatch`: proves on `Fin 2 × Fin 1` for `η ≠ 0` and forward
    2D DCT-II transform `C = (Matrix.rectDctTwoMatrix2D 2 1)ᵀ` that `Cᵀ * (1 + η • (Λᵀ * Λ)) * C =
    Matrix.rectNeumannNormalOp 2 1 η`, whereas `Cᵀ * (1 + η • (Λᵀ * Λ * T)) * C ≠
    Matrix.rectNeumannNormalOp 2 1 η` whenever `T (1, 0) (1, 0) ≠ 1`.

### Amended Statements

- **Modules**: `PaperLib/NumericalAnalysis/FiniteDifference/RectNeumannLaplacian.lean` and
  `Papers/arxiv-2107.00384/MajorizationMinimization.lean`.
- **Lean declarations**:
  - `Matrix.rectNeumannLaplacian2D_eq_rectDctTwoMatrix2D_mul_diagonal`,
    `Matrix.rectNeumannNormalOp_eq_rectDctTwoMatrix2D_mul_diagonal`,
    `Matrix.posDef_rectNeumannNormalOp`, and
    `Matrix.rectNeumannNormalOp_mulVec_solve`: prove 2D orthonormal DCT-II diagonalization and
    closed-form solution of `(1 + η • (Dᵀ * D)) *ᵥ x = b` for all `m, n : ℕ` and `0 ≤ η`.
  - `Papers.arxiv_2107_00384.strongConvexOn_xiSmoothEnergy_of_one_le`,
    `Papers.arxiv_2107_00384.mmStep`, `Papers.arxiv_2107_00384.mmNeumannStep`,
    `Papers.arxiv_2107_00384.mmNeumannStep_eq_mmStep`,
    `Papers.arxiv_2107_00384.isMin_mmMajorant_neumann_iff`,
    `Papers.arxiv_2107_00384.exists_subseq_tendsto_fderiv_xiSmoothEnergy_mmIter`, and
    `Papers.arxiv_2107_00384.tendsto_isMin_xiSmoothEnergy_mmIter_of_one_le`: establish proximal
    coercivity, exact MM step equivalence with inner loop index `l`, subsequential stationarity
    (`0 < q ≤ 2`), and global convergence (`1 ≤ q ≤ 2`) for arbitrary `D : Matrix ι κ ℝ` including
    `Matrix.rectNeumannLaplacian2D`.

## Source & Attribution

- **Title**: *A variational non-linear constrained model for the inversion of FDEM data*
- **Author(s)**: A Buccini, P Díaz de Alba
- **Copyright**: Copyright © 2021 A Buccini, P Díaz de Alba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.00384 (`arXiv:2107.00384v2`); DOI: https://doi.org/10.1088/1361-6420/ac3c54; Inverse Problems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) above are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, forward-model analysis, regularization theory, splitting and optimization algorithms, statement discrepancies, and amended theorems in Sections 1–4 of `arXiv:2107.00384` (`paper.tex`), verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or open-conjecture hypotheses. All paper declarations reside inside `namespace Papers.arxiv_2107_00384`. Section 5 of `paper.tex` consists solely of empirical MATLAB synthetic and experimental benchmark reconstructions (Figures 1–5 and Table 1), which contain no mathematical theorems.

Key mathematical components:

1. **Reusable Finite-Difference, Spectral, Hankel, and Matrix Prerequisites (`PaperLib`)**:
   - `PaperLib.NumericalAnalysis.FiniteDifference.RectNeumannLaplacian`: two-dimensional Kronecker Neumann Laplacian `Matrix.rectNeumannLaplacian2D`, orthonormal 2D DCT-II eigenvector matrix `Matrix.rectDctTwoMatrix2D`, spectral diagonalization `Matrix.rectNeumannLaplacian2D_eq_rectDctTwoMatrix2D_mul_diagonal`, regularized normal operator `Matrix.rectNeumannNormalOp`, and closed-form solver `Matrix.rectNeumannNormalOp_mulVec_solve`, extending `PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian`.
   - `PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D` and `PaperLib.LinearAlgebra.Matrix.Kronecker`: two-dimensional Dirichlet Laplacian `NumericalAnalysis.dirichletLaplacian2DMatrix`, positive definiteness, and Kronecker-sum vectorization.
   - `PaperLib.Analysis.Fourier.HankelTransform`, `PaperLib.Analysis.Matrix.GeneralizedSVD`, and `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`: Hankel transforms of orders `0` and `1`, Paige–Saunders GSVD, and normal-equation least squares.
2. **Layered-Earth Complex Forward Model & Open-Orthant $C^1$ Calculus**:
   - Models the $n$-layer complex Hankel forward operator `fdemVec` and matrix operator `fdemDataMat` with upward admittance recursion (`surfAdmLayer`), proving passivity (`0 < Re(i ω Y_k(λ))`), uniform boundedness `‖R_{ω,0}(λ)‖ ≤ 1`, dominated Hankel integrability, global continuity, dominated parametric differentiation (`fderiv_fdemVec_eq_mulVec`), continuous Jacobian on `colConePos cfg.n`, explicit two-layer constant-profile formulas (`reflFactorGen_two_const`, `fdemSingleGen_two_const`), and positive imaginary response for conductive profiles (`exists_fdemVec_ne_zero`).
3. **Variational Regularization, Splitting Convergence, Gauss–Newton/TGSVD, and Majorization–Minimization**:
   - Proves global minimizer existence and vanishing-noise regularization convergence (`exists_isMin_fdemNoisyObj`, `exists_subseq_tendsto_isMin_fdemNoisyObj`) on physical `FDEMDevice` instances.
   - Documents three statement discrepancies in Section 4 (`## Formalization Notes`) with compiling counterexamples on multi-layer (`cfg.n = 2`) physical devices and proves sharp amended theorems under standard Lean axioms.

## Module Map (`Papers/arxiv-2107.00384`)

| Module | Scope & Key Declarations |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2107_00384/Defs.lean) | `FDEMDevice`, `MeasIdx`, `vacuumPermeability`, `euclidNormSq`, `complexEuclidNormSq`, `nonnegCone`, `colConePos`, `nonnegMatCone`, `indicatorEReal`, `indicatorNonneg`, `propConst`, `charAdmAir`, `charAdmLayer`, `surfAdmStep`, `surfAdmLayer`, `reflFactorGen`, `fdemSingleGen`, `fdemVec`, `fdemDataMat`. |
| [`ForwardModel.lean`](Papers/arxiv_2107_00384/ForwardModel.lean) | `propConst_re_pos_and_abs_im_le`, `re_I_mul_omega_mul_surfAdmLayer_pos`, `denom_reflFactorGen_ne_zero`, `norm_reflFactorGen_le_one`, `integrableOn_fdemIntegrand`, `continuous_fdemVec`, `continuous_fdemDataMat`, `reflFactorGen_n_one`, `fdemVec_zero`, `reflFactorGen_two_const`, `fdemSingleGen_two_const`, `fdemSingleGen_im_pos_of_small_rho_n_one`, `exists_fdemVec_ne_zero`. |
| [`ForwardJacobian.lean`](Papers/arxiv_2107_00384/ForwardJacobian.lean) | `fdemJacobian`, `differentiableAt_surfAdmLayer_of_pos`, `differentiableAt_reflFactorGen_of_pos`, `continuousOn_fderiv_reflFactorGen_of_pos`, `differentiableAt_fdemVec_of_pos`, `fderiv_fdemVec_eq_mulVec`, `continuousOn_fdemJacobian`, `continuousOn_fderiv_fdemVec`. |
| [`Regularization.lean`](Papers/arxiv_2107_00384/Regularization.lean) | `frobeniusNormSq`, `complexFrobeniusNormSq`, `fdemLaplacianVec`, `rank_dirichletLaplacian2DMatrix_one_one`, `fdemLaplacianVec_injective`, `exists_coercive_const_fdemLaplacianVec`, `rpowSum`, `euclidNormSq_bdd_of_rpowSum_bdd`, `fdemNoisyEnergy`, `fdemNoisyObj`, `lowerSemicontinuous_fdemNoisyObj`, `fdemNoisyEnergy_coercive`, `exists_isMin_fdemNoisyObj`, `exists_feasible_min_rpowSum`, `exists_subseq_tendsto_isMin_fdemNoisyObj`, `exists_reg_convergence_witness`. |
| [`SplittingAlgorithm.lean`](Papers/arxiv_2107_00384/SplittingAlgorithm.lean) | `fdemSplittingEnergy`, `fdemSplittingObj`, `exists_isMin_fdemSplittingObj`, `sigmaSubproblemEnergy`, `sigmaSubproblemObj`, `xiSubproblemEnergy`, `existsUnique_isMin_xiSubproblemEnergy_of_one_le`, `IsAltMinSeq`, `exists_isAltMinSeq`, `altMinSeq_energy_antitone`, `altMinSeq_energy_le_of_le`, `exists_subseq_tendsto_isAltMinSeq`, `tendsto_frobeniusNormSq_diff_isAltMinSeq_of_one_le`, `isCoordMin_cluster_isAltMinSeq`. |
| [`SplittingStationarity.lean`](Papers/arxiv_2107_00384/SplittingStationarity.lean) | `differentiableAt_sigmaSubproblemEnergy_of_pos`, `fderiv_fdemSplittingEnergy_eq_zero_of_isCoordMin`, `exists_subseq_tendsto_isMin_fdemNoisyObj_of_splitting`, `erratum_altMin_cluster_ne_of_initial`, `not_differentiableAt_rpowSum_fdemLaplacianVec_zero`, `not_differentiableAt_xiSubproblemEnergy_zero`, `exists_splitting_altMin_witness`. |
| [`SplittingCounterexamples.lean`](Papers/arxiv_2107_00384/SplittingCounterexamples.lean) | Note 1 (`xiSubproblem_minimizer_eq_zero_of_eq`, `erratum_splitting_global_min_ne`) and Note 3 (`fdemNeumannLaplacianVec`, `fdemNeumannLaplacianVec_const`, `not_injective_fdemNeumannLaplacianVec`, `not_posDef_neumannLaplacian2D`, `rank_neumannLaplacian2D_lt`, `erratum_neumann_coercivity_fails`, `exists_complexFrobeniusNormSq_fdemDataMat_le`, `erratum_neumann_noisyEnergy_bounded_at_infinity`, `exists_neumann_noncoercive_witness`, `erratum_normalEq_dct_formula_mismatch`). |
| [`SplittingOscillation.lean`](Papers/arxiv_2107_00384/SplittingOscillation.lean) | Note 1 full-sequence non-convergence counterexample on a two-layer physical device (`erratum_altMin_not_tendsto`). |
| [`GaussNewton.lean`](Papers/arxiv_2107_00384/GaussNewton.lean) | `realStack`, `fdemRealVec`, `fdemRealResidual`, `fdemRealJacobian`, `augmentedVec`, `augmentedResidual`, `augmentedJacobian`, `augmentedRowDim`, `augmentedRowEquiv`, `augmentedJacobianFin`, `augmentedResidualFin`, `fdem_sigma_subproblem_decoupling`, `fdem_sigma_subproblem_isMin_iff_cols`, `posDef_augmentedJacobian_transpose_mul_self`, `rank_augmentedJacobian_eq`, `existsUnique_leastSquares_augmentedJacobian`, `erratum_augmentedResidual_sub_missing_sqrt_beta`. |
| [`TruncatedGSVD.lean`](Papers/arxiv_2107_00384/TruncatedGSVD.lean) | `IsNullSpaceMin`, `isNullSpaceMin_iff_normalEq`, `exists_isNullSpaceMin_paigeSaundersGSVD`, `existsUnique_isNullSpaceMin_of_ker_disjoint`, `paigeSaundersTGSVDCoord`, `paigeSaundersTGSVDStep`, `isNullSpaceMin_paigeSaundersTGSVDStep_full`, `euclidNormSq_mulVec_paigeSaundersTGSVDStep_mono`, `euclidNormSq_mulVec_paigeSaundersTGSVDStep_eq_neg_dotProduct`, `exists_paigeSaundersTGSVD_augmentedJacobian`, `erratum_tgsvd_dimension_mismatch`, `erratum_tgsvd_index_range_empty`, `erratum_tgsvd_empty_sum_vs_true_min`, `exists_armijo_pos_step_colConePos`, `exists_armijo_pos_step_normalEq`, `exists_armijo_pos_step_paigeSaundersTGSVDStep`, `exists_gaussNewton_step_witness`. |
| [`MajorizationMinimization.lean`](Papers/arxiv_2107_00384/MajorizationMinimization.lean) | `rpowSmooth`, `rpowSmooth_sub_rpowSum_le`, `hasFDerivAt_rpowSmooth`, `xiSimplEnergy`, `xiSmoothEnergy`, `strongConvexOn_xiSmoothEnergy_of_one_le`, `mmFixedAux`, `mmMajorant`, `xiSmoothEnergy_le_mmMajorant`, `mmMajorant_self`, `fderiv_mmMajorant_self`, `not_xiSmoothEnergy_le_mmMajorant_of_two_lt`, `mmMajorant_eq_leastSquares`, `isMin_mmMajorant_iff_normalEq`, `mmStep`, `mmNeumannStep`, `mmNeumannStep_eq_mmStep`, `isMin_mmMajorant_neumann_iff`, `mmIter`, `xiSmoothEnergy_mmIter_antitone`, `exists_subseq_tendsto_fderiv_xiSmoothEnergy_mmIter`, `tendsto_isMin_xiSmoothEnergy_mmIter_of_one_le`, `exists_mm_neumann_witness`. |

## Source-to-Lean Correspondence

| Paper Item (`paper.tex`) | Primary Module(s) | Key Lean Declaration(s) |
|:--- |:--- |:--- |
| Sec. 1, Eqs. (1.1), (1.2), (1.3), $\mathrm{rank}(D) = nN$ (ll. 75–119) | `Defs`, `Regularization` | `fdemDataMat`, `fdemLaplacianVec`, `rank_dirichletLaplacian2DMatrix_one_one`, `fdemLaplacianVec_injective`, `rpowSum` |
| Sec. 2, Eqs. (2.1), (2.2) (ll. 124–174) | `Defs`, `ForwardModel`, `ForwardJacobian` | `FDEMDevice`, `propConst`, `surfAdmLayer`, `reflFactorGen`, `fdemSingleGen`, `fdemVec`, `re_I_mul_omega_mul_surfAdmLayer_pos`, `norm_reflFactorGen_le_one`, `continuous_fdemVec`, `reflFactorGen_two_const`, `fdemSingleGen_two_const`, `exists_fdemVec_ne_zero` |
| Sec. 3, Eqs. (3.1), (3.2) (ll. 175–196) | `Regularization` | `fdemNoisyEnergy`, `fdemNoisyObj`, `lowerSemicontinuous_fdemNoisyObj` |
| Sec. 3, **Lemma 3.1** (ll. 200–206) | `Regularization` | `euclidNormSq_bdd_of_rpowSum_bdd` |
| Sec. 3, **Proposition 3.2** (ll. 209–228) | `Regularization` | `fdemNoisyEnergy_coercive`, `exists_isMin_fdemNoisyObj` |
| Sec. 3, **Theorem 1** (regularization convergence, ll. 230–287) | `Regularization` | `exists_feasible_min_rpowSum`, `exists_subseq_tendsto_isMin_fdemNoisyObj`, `exists_reg_convergence_witness` |
| Sec. 4, Eqs. (4.1), (4.2), **Theorem 2** (ll. 289–308; **Note 1**) | `SplittingAlgorithm`, `SplittingStationarity`, `SplittingCounterexamples`, `SplittingOscillation` | `fdemSplittingObj`, `exists_isMin_fdemSplittingObj`, `IsAltMinSeq`, `exists_isAltMinSeq`, `isCoordMin_cluster_isAltMinSeq`, `fderiv_fdemSplittingEnergy_eq_zero_of_isCoordMin`, `exists_subseq_tendsto_isMin_fdemNoisyObj_of_splitting`, `erratum_splitting_global_min_ne`, `erratum_altMin_cluster_ne_of_initial`, `erratum_altMin_not_tendsto`, `not_differentiableAt_xiSubproblemEnergy_zero` |
| Sec. 4.1, Eqs. (4.3), (4.4), (4.5), (4.6), (4.10) (ll. 312–377, 412–439) | `ForwardJacobian`, `GaussNewton` | `fdem_sigma_subproblem_decoupling`, `fdem_sigma_subproblem_isMin_iff_cols`, `realStack`, `fdemRealJacobian`, `augmentedJacobian`, `rank_augmentedJacobian_eq`, `existsUnique_leastSquares_augmentedJacobian`, `erratum_augmentedResidual_sub_missing_sqrt_beta` |
| Sec. 4.1, Eqs. (4.7), (4.8), (4.9) (ll. 372–410, 424–447; **Note 2**) | `TruncatedGSVD` | `IsNullSpaceMin`, `isNullSpaceMin_iff_normalEq`, `exists_isNullSpaceMin_paigeSaundersGSVD`, `existsUnique_isNullSpaceMin_of_ker_disjoint`, `paigeSaundersTGSVDCoord`, `paigeSaundersTGSVDStep`, `exists_paigeSaundersTGSVD_augmentedJacobian`, `erratum_tgsvd_dimension_mismatch`, `erratum_tgsvd_index_range_empty`, `erratum_tgsvd_empty_sum_vs_true_min`, `exists_armijo_pos_step_colConePos`, `exists_armijo_pos_step_normalEq`, `exists_armijo_pos_step_paigeSaundersTGSVDStep`, `exists_gaussNewton_step_witness` |
| Sec. 4.1, Neumann $D$ & Eq. (4.11) (ll. 449–463, 504–512; **Note 3**) | `RectNeumannLaplacian`, `SplittingCounterexamples` | `Matrix.rectNeumannLaplacian2D_eq_rectDctTwoMatrix2D_mul_diagonal`, `fdemNeumannLaplacianVec_const`, `rank_neumannLaplacian2D_lt`, `erratum_neumann_noisyEnergy_bounded_at_infinity`, `erratum_normalEq_dct_formula_mismatch` |
| Sec. 4.1, Eqs. (4.12), (4.13), MM & **Algorithm 1** (ll. 465–554) | `MajorizationMinimization` | `rpowSmooth`, `xiSimplEnergy`, `xiSmoothEnergy`, `mmMajorant`, `xiSmoothEnergy_le_mmMajorant`, `mmMajorant_self`, `fderiv_mmMajorant_self`, `not_xiSmoothEnergy_le_mmMajorant_of_two_lt`, `mmNeumannStep`, `mmNeumannStep_eq_mmStep`, `isMin_mmMajorant_neumann_iff`, `exists_subseq_tendsto_fderiv_xiSmoothEnergy_mmIter`, `tendsto_isMin_xiSmoothEnergy_mmIter_of_one_le`, `exists_mm_neumann_witness` |

## Verification

```bash
lake build PaperLib.NumericalAnalysis.FiniteDifference.RectNeumannLaplacian
lake exe runLinter --no-build PaperLib.NumericalAnalysis.FiniteDifference.RectNeumannLaplacian
lake exe axioms --module 'Papers.arxiv_2107_00384'
lake exe axioms --module PaperLib.NumericalAnalysis.FiniteDifference.RectNeumannLaplacian
```
