# Formalization of *T-product Tensors—Part I: Inequalities* (`arXiv:2107.06285v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Shih Yu Chang and Yimin Wei, *T-product Tensors—Part I: Inequalities* (`arXiv:2107.06285v2`, `T-Product_I_Inequalities_0810.tex`, 2021-08-10). Every definition, lemma, theorem, and corollary in the compiled source is proved under standard Lean axioms (zero `sorry`s, zero external axioms, zero conjecture hypotheses).

## Formalization Notes

Source file: `T-Product_I_Inequalities_0810.tex` (2021-08-10, Shih Yu Chang and Yimin Wei, *T-product Tensors—Part I: Inequalities*, `arXiv:2107.06285v2`).

All counterexamples below are formally proved under standard Lean axioms in `Papers/arxiv_2107_06285/ErrataCounterexamples.lean`, and every amended statement and downstream theorem is formalized in full across `Papers/arxiv_2107_06285/`.

---

### 1. Frontal-Sum Trace vs. Block-Circulant Spectral Trace (Section 2.1, Theorem 1.1, Theorem 1.4, Lemma 12)

- **Compiled claim**: The trace definition in Section 2.1 defines
  $$\mathrm{Tr}_{\mathrm{lit}}(\mathcal{C}) = \sum_{i=1}^{m} \sum_{k=1}^{p} c_{iik}.$$
  Downstream results treat $\mathrm{Tr}(\mathcal{C})$ as the sum of all $mp$ spectral eigenvalues of $\mathrm{bcirc}(\mathcal{C})$ (used in Theorem 1.1 strict convexity, Theorem 1.4 equality characterization, and Lemma 12 $\lambda_{\max}(e^{t\mathcal{Y}}) \le \mathrm{Tr}(e^{t\mathcal{Y}})$).
- **Note**: For $p \ge 2$, $\sum_{i=1}^m \sum_{k=1}^p c_{iik} = \mathrm{tr}(\widehat{\mathcal{C}}^{(0)})$ equals the trace of the $0$-th Fourier slice alone rather than $\mathrm{tr}(\mathrm{bcirc}(\mathcal{C})) = \sum_{l=0}^{p-1} \mathrm{tr}(\widehat{\mathcal{C}}^{(l)})$. Consequently, $\mathrm{Tr}_{\mathrm{lit}}$ ignores all Fourier slices $l \ge 1$.
- **Formal counterexamples**:
  - `Papers.arxiv_2107_06285.counterexample_frontalSumTrace_lt_lambdaMax_exp`: a TPD tensor $\mathcal{X} \in \mathbb{C}^{1 \times 1 \times 2}$ with Fourier slices $(1)$ and $(3)$ satisfies $\mathrm{Tr}_{\mathrm{lit}}(e^{\mathcal{X}}) = e < e^3 = \lambda_{\max}(e^{\mathcal{X}})$, giving a counterexample to Lemma 12 under the literal frontal-sum trace.
  - `Papers.arxiv_2107_06285.counterexample_frontalSumTrace_not_strictConvex`: for $f(x) = x^2$, distinct Hermitian tensors $\mathcal{C} \neq \mathcal{D} \in \mathbb{C}^{1 \times 1 \times 2}$ agreeing on the $0$-th Fourier slice achieve midpoint equality under $\mathrm{Tr}_{\mathrm{lit}}$, giving a counterexample to strict convexity in Theorem 1.1 and the equality characterization in Theorem 1.4.
- **Formalization**: Both `TTensor.frontalSumTrace` (literal frontal-sum trace) and `TTensor.trace := (bcirc C).trace` are defined in `Defs.lean` and satisfy Lemma 1 (T-product trace properties); all spectral, variational, and tail-bound results are proved for the canonical spectral trace `TTensor.trace`.

---

### 2. Transpose vs. Hermitian Conjugate Transpose over $\mathbb{C}$ (T-SVD in Section 2.2, Corollary 1, and quadratic form $F_{\mathcal{C}}$ in Section 2.3)

- **Compiled claim**: The quadratic form display in Section 2.3 writes $F_{\mathcal{C}}(\mathbf{X}) = \mathcal{X}^{\mathrm{T}} \star \mathcal{C} \star \mathcal{X}$ for a complex Hermitian T-product tensor $\mathcal{C} \in \mathbb{C}^{m \times m \times p}$ and characterizes TPD tensors by $F_{\mathcal{C}}(\mathbf{X}) > \mathbf{0}$ (similarly T-SVD in Section 2.2 and Corollary 1 write $\mathcal{V}^{\mathrm{T}}$ / $\mathcal{U}^{\mathrm{T}}$ in place of $\mathcal{V}^{\mathrm{H}}$ / $\mathcal{U}^{\mathrm{H}}$ for complex unitary tensors).
- **Note**: Over $\mathbb{C}$, the bilinear transpose form $\mathcal{X}^{\mathrm{T}} \star \mathcal{C} \star \mathcal{X}$ is not Hermitian-valued and can be negative even for $\mathcal{C} = \mathcal{I}_{111}$.
- **Formal counterexample**: `Papers.arxiv_2107_06285.counterexample_transpose_quadForm_neg` shows that for the TPD identity tensor $\mathcal{I}_{111}$ and $\mathbf{X} = [i]$, $\mathcal{X}^{\mathrm{T}} \star \mathcal{I}_{111} \star \mathcal{X} = (-1)$.
- **Formalization**: `quadForm` (`Eigenanalysis.lean`), T-SVD, and Corollary 1 (`Spectral.lean`) use the Hermitian conjugate transpose `TTensor.conjTranspose` ($\mathcal{X}^{\mathrm{H}}$), matching the Hermitian inner product and the Rayleigh quotient in Theorem 1.8.

---

### 3. Item (4) of Chansangiam's Equivalence (Lemma 7, Section 2.4)

- **Compiled claim**: For $f : (0, \infty) \to (0, \infty)$, the four conditions (1) $f$ is T-product tensor monotone, (2) $x / f(x)$ is T-product tensor monotone, (3) $f$ is T-product tensor concave, and (4) $1 / f(x)$ is T-product tensor convex are stated to be equivalent.
- **Note**: Condition (4) follows from (3), but is strictly weaker than (1)–(3).
- **Formal counterexample**: `Papers.arxiv_2107_06285.counterexample_cor12_inv_convex_not_monotone` shows that $f(x) = x^{-1}$ is positive on $(0, \infty)$ and satisfies (4) since $1/f(x) = x$ is linear (hence T-product tensor convex), yet $f$ is neither T-product tensor monotone nor T-product tensor concave.
- **Formalization**: `isTTensorMonotoneOn_Ioi_tfae` (`OperatorFunctions.lean`) proves the exact four-way equivalence with (4) replaced by "$1/f(x)$ is T-product tensor antitone" (`IsTTensorAntitoneOn (Set.Ioi 0) (fun x ↦ (f x)⁻¹)`), and `IsTTensorConcaveOn.inv_isTTensorConvexOn` proves the valid one-way implication `(3) ⇒ (4)`.

---

### 4. Perspective Function Lemma (Lemma 10, Section 3.3)

- **Compiled claim**: States "Given $f$ as a convex function" (without requiring T-product tensor / operator convexity, and without requiring $\mathcal{Y}_1, \mathcal{Y}_2$ to be TPD), the perspective map $h(\mathcal{X}, \mathcal{Y}) = f(\mathcal{X} \star \mathcal{Y}^{-1}) \star \mathcal{Y}$ is jointly convex in the TPSD order on commuting pairs.
- **Note**: Ordinary scalar convexity of $f$ is insufficient even when $\mathcal{Y}_1 = \mathcal{Y}_2 = \mathcal{Y} = \mathcal{I}_{221}$ commutes with all $\mathcal{X}_i$.
- **Formal counterexample**: `Papers.arxiv_2107_06285.counterexample_perspective_scalar_convex_fails` shows that for the smooth scalar-convex function $f(x) = x^4$ on $\mathbb{R}$, $\mathcal{Y}_1 = \mathcal{Y}_2 = \mathcal{I}_{221}$, $\mathcal{X}_1 = \mathrm{diag}(1, 3)$, $\mathcal{X}_2 = \bigl(\begin{smallmatrix}4 & 2 \\ 2 & 4\end{smallmatrix}\bigr)$, and $t = \tfrac{1}{2}$, all three pairs commute and are TPD, yet $f(\tfrac{1}{2}\mathcal{X}_1 + \tfrac{1}{2}\mathcal{X}_2) \not\preceq \tfrac{1}{2} f(\mathcal{X}_1) + \tfrac{1}{2} f(\mathcal{X}_2)$ (witnessed by $v = (-4, 5)^{\mathrm{T}}$ with quadratic form $-1881/16 < 0$).
- **Formalization**: `effrosPerspective_jointly_convex` and `perspectiveFunc_jointly_convex` (`LiebConcavity.lean`) prove joint convexity under `IsTTensorConvexOn I f` (as used in the paper's proof) and TPD $\mathcal{Y}_1, \mathcal{Y}_2$.

---

### 5. Eigentuple Laplace Transform Method, Spatial Denominators, and Footnote 3 (Lemma 14 in Section 4.1, Theorem 1.7 in Section 1.2)

- **Compiled claims**:
  1. Lemma 14 asserts for any TPD random tensor $\mathcal{X}$ satisfying the trace inequality in Section 4.1 and any $\mathbf{b} \in \mathbb{R}^p$:
     $$\mathbb{P}(\mathbf{d}_{\max}(\mathcal{X}) \ge \mathbf{b}) \le \inf_{t > 0} \min_{1 \le i \le p} \frac{\mathbb{E}(\mathrm{Tr}(e^{t\mathcal{X}}))}{(e_{\bigodot}^{t\mathbf{b}})_i}.$$
  2. Footnote 3 claims a TPD tensor $\mathcal{X}$ can be scaled so that $\lambda_{\max}(e^{t\mathcal{X}}) = 1$ for $t > 0$.
  3. The proof treats $e_{\bigodot}$ as monotone and nonnegative in spatial coordinates.
- **Discrepancies**:
  1. In spatial coordinates, $(e_{\bigodot}^{t\mathbf{b}})_i$ can be zero or strictly negative for $\mathbf{b} \in \mathbb{R}^p$ (e.g. $\mathbf{b} = (0, -1)^{\mathrm{T}}$ for $p = 2$ gives $(e_{\bigodot}^{t\mathbf{b}})_2 = -\sinh t < 0$), making the literal right-hand side strictly negative while the probability on the left is $1$.
  2. Every TPD tensor has $\lambda_{\max}(\mathcal{X}) > 0$, so $\lambda_{\max}(e^{t\mathcal{X}}) = e^{t \lambda_{\max}(\mathcal{X})} > 1$ for all $t > 0$; it can never equal $1$.
  3. $e_{\bigodot}$ is monotone in the Fourier tube order (`fourierLE`), not in spatial elementwise order (`elementwiseLE`).
- **Formal counterexamples**:
  - `Papers.arxiv_2107_06285.counterexample_eigentuple_laplace_spatial_neg_denom`: TPD $\mathcal{X} = \tfrac{1}{10}\mathcal{I}_{112}$, $t = 1$, $\mathbf{b} = (0, -1)^{\mathrm{T}}$ satisfy the Lemma 14 trace hypothesis and $\mathbf{b} \le \mathbf{d}_{\max}(\mathcal{X})$ elementwise, while $(e_{\bigodot}^{t\mathbf{b}})_2 = -\sinh 1 < 0$ and the spatial ratio is strictly negative.
  - `Papers.arxiv_2107_06285.counterexample_footnote3_tpd_lambdaMax_exp_gt_one`: proves $1 < \lambda_{\max}(e^{t\mathcal{X}})$ for every TPD $\mathcal{X}$ and every $t > 0$.
  - `Papers.arxiv_2107_06285.counterexample_vecExpOdot_not_monotone_elementwise`: $\mathbf{u} = (0, -2)^{\mathrm{T}} \le (0, -1)^{\mathrm{T}} = \mathbf{v}$ elementwise, yet $(e_{\bigodot}^{\mathbf{u}})_1 = \cosh 2 > \cosh 1 = (e_{\bigodot}^{\mathbf{v}})_1$.
- **Formalization**: In `TailBounds.lean`, Lemma 14, Theorem 1.7, Corollary 5, and Corollary 6 are proved in **both** (a) the exact Fourier-coordinate form (using Fourier tube order `fourierLE` and Fourier denominators $(\widehat{e_{\bigodot}^{t\mathbf{b}}})_j = e^{t\widehat{\mathbf{b}}_j} > 0$, which holds unconditionally for all Hermitian $\mathcal{X}$, all real-DFT $\mathbf{b}$, and all $t > 0$ without needing the Lemma 14 trace inequality), and (b) the spatial-denominator form valid whenever $(e_{\bigodot}^{t\mathbf{b}})_j > 0$ for all $j$.

---

### 6. Subspace Class in Courant–Fischer Theorem 1.8 (Theorem 1.8, Sections 1.2 and 5)

- **Compiled claim**: Theorem 1.8 and the concluding display in Section 5 state that for every $\mathbb{C}$-subspace $S_k \subseteq \mathbb{C}^{m \times p}$ of dimension $k \times p$,
  $$\min_{\mathbf{X} \in S_k} (\mathbf{X}^{\mathrm{H}} \star \mathcal{A} \star \mathbf{X}) \mathbin{/_{\bigodot}} (\mathbf{X}^{\mathrm{H}} \star \mathbf{X}) \le \mathbf{d}_k.$$
- **Note**: For $p \ge 2$, an arbitrary $\mathbb{C}$-subspace of dimension $k p$ can allocate unequal dimensions across the $p$ Fourier slices (e.g., dimension $1$ on slice $0$ and dimension $3$ on slice $1$ for $m = 3, p = 2, k = 2$), violating the claimed upper bound $\mathbf{d}_k$ in the Fourier order.
- **Formal counterexample**: `Papers.arxiv_2107_06285.counterexample_courant_fischer_arbitrary_subspace` constructs a TPD tensor $\mathcal{A} \in \mathbb{C}^{3 \times 3 \times 2}$ with Fourier slices $\mathrm{diag}(10, 5, 1)$ (so $\widehat{\mathbf{d}}_2 = (5, 5)$) and a $4$-dimensional $\mathbb{C}$-subspace $S$ containing invertible elements where every invertible $\mathbf{X} \in S$ has $0$-th Fourier Rayleigh mode equal to $10 > 5$.
- **Formalization**: `CourantFischer.lean` proves Theorem 1.8 (`courant_fischer_max_min`, `courant_fischer_min_max`, and DFT coordinate characterizations) over the natural class of Fourier-decomposable (equivalently, circulant-shift-invariant $\mathbb{C}[\mathbb{Z}/p\mathbb{Z}]$-submodule, `IsShiftInvariant`) subspaces of uniform slice dimension $k$ (resp. $m - k + 1$), which matches the paper's own eigenspaces $S_k, T_k = \mathrm{span}\{\mathbf{U}_j^{[l]}\}$ and retains full $\mathbb{C}$-dimension $k p$ (resp. $(m - k + 1) p$).

---

### 7. TPD Domain Guard on $(0, \infty)$ in Klein's Inequality (Theorem 1.4, Sections 1.2 and 3.2)

- **Compiled claim**: Theorem 1.4 states Klein's inequality for all Hermitian T-product tensors $\mathcal{C}, \mathcal{D}$ when $f : (0, \infty) \to \mathbb{R}$ is differentiable and convex.
- **Note**: When $f$ is only defined (or convex) on $(0, \infty)$, the functional calculus expressions $f(\mathcal{C})$, $f(\mathcal{D})$, and $f'(\mathcal{D})$ require the eigenvalues of $\mathcal{C}$ and $\mathcal{D}$ to lie in $(0, \infty)$, i.e., $\mathcal{C}, \mathcal{D}$ must be T-positive definite (TPD).
- **Formalization**: `klein_ttensor_inequality_tpd` and `klein_ttensor_eq_iff_tpd` (`JensenKlein.lean`) formalize the $(0, \infty)$ branch under the explicit TPD domain guards `C.IsTPD` and `D.IsTPD` (instantiating the general interval lemmas `klein_ttensor_inequality_on` and `klein_ttensor_eq_iff_on`).

## Source & Attribution

- **Title**: *T-product Tensors—Part I: Inequalities* (metadata title: *T product Tensors Part I: Inequalities*)
- **Author(s)**: Shih Yu Chang, Yimin Wei
- **Copyright**: Copyright © 2021 Shih Yu Chang, Yimin Wei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.06285 (`arXiv:2107.06285v2`, 2021-08-10); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Highlights

- **Reusable Matrix Foundation**: The paper-independent matrix Golden–Thompson inequality via Hayashi's pinching inequality and Kronecker powers is formalized in `PaperLib.Analysis.Matrix.GoldenThompson` under standard Lean axioms.
- **Amended Statement Discrepancies**: Several local discrepancies in the compiled preprint (frontal-sum vs. block-circulant trace, transpose vs. conjugate transpose over $\mathbb{C}$, item (4) of Chansangiam's equivalence, operator vs. scalar convexity in the perspective lemma, spatial vs. Fourier tube ordering/denominators in the eigentuple Laplace transform method, shift-invariant subspace restriction in Theorem 1.8, and the TPD domain guard on $(0, \infty)$ in Theorem 1.4) are documented with compiling genuine-carrier counterexamples in `Papers.arxiv_2107_06285.ErrataCounterexamples` and in `## Formalization Notes`, and all amended statements and downstream theorems are proved in full.
- **Non-Vacuity**: Joint intended-domain witnesses with non-diagonal, non-commuting TPD and independent random Hermitian `TTensor 2 2 2` tensors are proved in `nonvacuous_courant_fischer_witness` (`CourantFischer.lean`) and `nonvacuous_tail_bounds_witness` (`TailBounds.lean`).

## Module Map

| Module | Paper Section(s) | Main Contents |
| --- | --- | --- |
| `Papers/arxiv_2107_06285/Defs.lean` | §§1.2, 2.1 | Circulant vectors (`circ`, `vecOdot`, `vecDFT`, `vecExpOdot`, `vecDivOdot`), `TTensor`, `bcirc`, `unfold`/`fold`, `tprod`, Hermitian/unitary/TPSD/TPD, standard form (Def. 1), trace (Lemma 1), determinant |
| `Papers/arxiv_2107_06285/Spectral.lean` | §2.2 | Unitary block-DFT diagonalization, `fourierSlice`, T-SVD decomposition, Hermitian spectral decomposition, Corollary 1 |
| `Papers/arxiv_2107_06285/FunctionalCalculus.lean` | §2.2 | Tensor exponential and logarithm (Def. 2), `cfcTensor`, spectral mapping (Lemma 2), `lambdaMax`, `lambdaMin` |
| `Papers/arxiv_2107_06285/Eigenanalysis.lean` | §§2.3, 2.4 | T-quadratic forms, eigentuples, eigenmatrices, `dMax`/`dMin`, Qi–Zhang TPSD/TPD criteria, vector spectral norm, Hermitian dilation |
| `Papers/arxiv_2107_06285/OperatorFunctions.lean` | §2.4 | Operator monotonicity/convexity/concavity, spectrum commutativity (Lemma 5), functional-calculus commutation (Lemma 6), Chansangiam equivalence (Lemma 7), logarithm monotonicity & concavity (Lemma 8) |
| `Papers/arxiv_2107_06285/TraceAnalysis.lean` | §2.4 | Monotonicity of trace functions (Lemma 3), Peierls inequality (Lemma 4), Theorem 1.1, transfer rule, exp/cosh bounds, expectation order & quadratic Jensen, spectral pinching, Theorem 1.2 (Golden–Thompson) |
| `Papers/arxiv_2107_06285/JensenKlein.lean` | §§3.1–3.2 | Block T-product tensors, diagonal unitary averaging (Lemma 9), Theorem 1.3 (Jensen's T-product inequality), Theorem 1.4 (Klein's T-product inequality & strict-convexity equality) |
| `Papers/arxiv_2107_06285/LiebConcavity.lean` | §§3.3–3.4 | Tensor relative entropy (Def. 3), perspective functions (Lemma 10), joint convexity of relative entropy (Lemma 11), variational formula, Theorem 1.5 (Lieb's concavity theorem), Corollary 2, MGF/CGF/cumulants |
| `Papers/arxiv_2107_06285/TailBounds.lean` | §4 | Eigenvalue & eigentuple Laplace transform methods (Lemmas 12 & 14), random-vector Markov inequality (Lemma 13), CGF subadditivity (Lemma 15), Theorems 1.6 & 1.7 (master tail bounds), Corollaries 3–6, non-vacuity witness |
| `Papers/arxiv_2107_06285/CourantFischer.lean` | §5 | Theorem 1.8 (Courant–Fischer theorem for T-product tensors), extreme eigentuple/eigenvalue duality, non-vacuity witness |
| `Papers/arxiv_2107_06285/ErrataCounterexamples.lean` | Formalization Notes | Compiling counterexamples on genuine `TTensor` carriers for all discrepancies in `## Formalization Notes` |

## Theorem-by-Theorem Correspondence

- **Definition 1** (standard form of a real f-diagonal tensor, §2.1): `TTensor.IsFDiagonal`, `TTensor.IsStandardForm`, `TTensor.IsStandardFormElementwise` (`Defs.lean`).
- **Lemma 1** (T-product trace properties, §2.1): `trace_linear`, `trace_transpose`, `trace_tprod_comm` (and `frontalSumTrace_*` counterparts, `Defs.lean`).
- **Corollary 1** (tensor power expression, §2.2): `tprod_pow_spectral_decomp`, `tprod_zpow_spectral_decomp` (`Spectral.lean`).
- **Definition 2** (tensor exponential and logarithm, §2.2): `TTensor.exp`, `TTensor.IsTensorLog`, `TTensor.log` (`FunctionalCalculus.lean`).
- **Lemma 2** (spectral mapping, §2.2): `spectral_mapping_cfcTensor` (`FunctionalCalculus.lean`).
- **Lemma 3** (monotonicity of trace functions, §2.4): `re_trace_cfcTensor_le_of_le`, `monotoneOn_re_trace_cfcTensor` (`TraceAnalysis.lean`).
- **Lemma 4** (Peierls inequality, §2.4): `peierls_inequality`, `peierls_inequality_mat`, `peierls_inequality_eq_of_eigenvector`, `peierls_inequality_eq_iff_of_strictConvexOn` (`TraceAnalysis.lean`).
- **Theorem 1.1** (monotonicity and convexity of T-product trace functions, §§1.2, 2.4): `monotoneOn_re_trace_cfcTensor`, `convexOn_re_trace_cfcTensor`, `strictConvexOn_re_trace_cfcTensor` (`TraceAnalysis.lean`).
- **Lemma 5** (spectrum commutativity, §2.4): `charpoly_bcirc_tprod_comm`, `spectrum_tprod_comm` (`OperatorFunctions.lean`).
- **Lemma 6** (functional-calculus commutation, §2.4): `tprod_cfcTensor_conjTranspose_mul_eq` (`OperatorFunctions.lean`).
- **Lemma 7** (Chansangiam equivalence, §2.4, repaired): `isTTensorMonotoneOn_Ioi_tfae`, `IsTTensorConcaveOn.inv_isTTensorConvexOn` (`OperatorFunctions.lean`).
- **Lemma 8** (logarithm monotonicity and concavity, §2.4): `log_le_log_of_le`, `isTTensorMonotoneOn_log`, `log_concaveOn_tpd`, `isTTensorConcaveOn_log` (`OperatorFunctions.lean`).
- **Theorem 1.2** (Golden–Thompson inequality for T-product tensors, §§1.2, 2.4): `golden_thompson_ttensor`, `golden_thompson_ttensor_complex` (`TraceAnalysis.lean`).
- **Lemma 9** (diagonal pinching average, §3.1): `block_diag_average_eq`, `blockToTTensor_diag_average_eq` (`JensenKlein.lean`).
- **Theorem 1.3** (Jensen's T-product inequality, §§1.2, 3.1): `jensen_ttensor_inequality`, `jensen_ttensor_inequality_concave` (`JensenKlein.lean`).
- **Theorem 1.4** (Klein's T-product inequality, §§1.2, 3.2): `klein_ttensor_inequality`, `klein_ttensor_eq_iff`, `klein_ttensor_inequality_tpd`, `klein_ttensor_eq_iff_tpd` (`JensenKlein.lean`).
- **Definition 3** (relative entropy for tensors, §3.3): `TTensor.relativeEntropy`, `TTensor.relativeEntropyC` (`LiebConcavity.lean`).
- **Lemma 10** (perspective function joint convexity, §3.3, repaired): `perspectiveFunc_jointly_convex`, `effrosPerspective_jointly_convex` (`LiebConcavity.lean`).
- **Lemma 11** (joint convexity of relative entropy, §3.3): `joint_convexity_relativeEntropy`, `convexOn_relativeEntropy` (`LiebConcavity.lean`).
- **Theorem 1.5** (Lieb's concavity theorem for T-product tensors, §§1.2, 3.3): `lieb_concavity_ttensor`, `lieb_concavity_ttensor_apply`, `re_trace_exp_add_log_eq_sSup` (`LiebConcavity.lean`).
- **Corollary 2** (random-tensor Lieb expectation bound, §3.3): `cor_lieb_concavity_expectation`, `cor_lieb_concavity_finset` (`LiebConcavity.lean`).
- **Section 3.4** (tensor MGF, CGF, and cumulants): `TTensor.mgf`, `TTensor.cgf`, `mgf_eq_tsum`, `TTensor.cumulant₁`, `TTensor.cumulant₂`, `hasDerivAt_cgf_zero`, `iteratedDeriv_two_cgf_zero` (`LiebConcavity.lean`).
- **Lemma 12** (Laplace transform method, eigenvalue version, §4.1): `laplace_transform_eigenvalue` (`TailBounds.lean`).
- **Lemma 13** (Markov's inequality for random vectors, §4.1): `markov_random_vector` (`TailBounds.lean`).
- **Lemma 14** (Laplace transform method, eigentuple version, §4.1, repaired): `laplace_transform_eigentuple_fourier`, `laplace_transform_eigentuple_spatial` (`TailBounds.lean`).
- **Lemma 15** (subadditivity of tensor CGFs, §4.2): `subadditivity_tensor_cgfs` (`TailBounds.lean`).
- **Theorem 1.6** (master tail bound, eigenvalue version, §§1.2, 4.2): `master_tail_bound_eigenvalue` (`TailBounds.lean`).
- **Corollary 3** (dominated CGF eigenvalue tail bound, §4.2): `cor_master_tail_bound_eigenvalue_dom` (`TailBounds.lean`).
- **Corollary 4** (average MGF eigenvalue tail bound, §4.2): `cor_master_tail_bound_eigenvalue_avg` (`TailBounds.lean`).
- **Theorem 1.7** (master tail bound, eigentuple version, §§1.2, 4.2, repaired): `master_tail_bound_eigentuple_fourier`, `master_tail_bound_eigentuple_spatial` (`TailBounds.lean`).
- **Corollary 5** (dominated CGF eigentuple tail bound, §4.2, repaired): `cor_master_tail_bound_eigentuple_dom_fourier`, `cor_master_tail_bound_eigentuple_dom_spatial` (`TailBounds.lean`).
- **Corollary 6** (average MGF eigentuple tail bound, §4.2, repaired): `cor_master_tail_bound_eigentuple_avg_fourier`, `cor_master_tail_bound_eigentuple_avg_spatial` (`TailBounds.lean`).
- **Theorem 1.8** (Courant–Fischer theorem under the T-product, §§1.2, 5, repaired): `courant_fischer_max_min`, `courant_fischer_min_max`, `courant_fischer_max_min_vecDFT`, `courant_fischer_min_max_vecDFT` (`CourantFischer.lean`).
- **Extreme Duality** (Section 5): `min_max_eigentuple_duality` (`CourantFischer.lean`).

Section 6 (Conclusion) is a prose summary with no new theorems.
