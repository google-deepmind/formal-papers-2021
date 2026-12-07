# Formalization of `arXiv:2110.00537v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Robust iteration methods for complex systems with an indefinite matrix term*
- **Author(s)**: Owe Axelsson, Maeddeh Pourbagher, Davod Khojasteh Salkuyeh
- **Copyright**: Copyright © 2021 Owe Axelsson, Maeddeh Pourbagher, Davod Khojasteh Salkuyeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.00537v1 (`arXiv:2110.00537v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, algebraic factorizations, spectral norm bounds, unconditional convergence theorems, parameter optimization, and finite-difference test-problem analyses from `OA-MP-DKS.tex` (`arXiv:2110.00537v1`, staged source dated `2021-10-01`), up to the end of the document:

- **Section 1**: Equivalence between `(K + i ω M) u = f` and the two-by-two real block system (Eq. (1)), PRESB block LDU factorization, invertibility and two-solve inverse action via `K + ω M`, `[1/2, 1]` eigenvalue localization for symmetric positive semidefinite `K, M` with `K + ω M` positive definite (including the case where at least one of `K, M` is positive definite), invertibility of `(W₁ - W₂) + i T` (Eq. (2)), and the SNSS two-step splitting and preconditioner identity (Eq. (3)).
- **Section 2**: Splitting and shift-vector identities for Methods I (Eq. (4)), II (Eqs. (6)–(7)), and III (Eq. (8)); similarity transformations to `methodIHat` and `methodIIIHat`; Theorem 1 (and Eq. (5)), the `1 / √2` bound, two-sided and one-sided Method III contraction bounds, exact global minimization at `α₀ = 1/2 + √(1/4 + ‖Ŵ₂‖²)`, the asymptotic `α = ‖Ŵ₂‖` bound `1 - (4 ‖Ŵ₂‖)⁻¹`, unit-disk preconditioned spectrum clustering, and unconditional convergence of all three methods.
- **Section 3**: 2D five-point Dirichlet Laplacian operators (`exLaplacian2D`, `exUnscaledLaplacian2D`), positive definiteness, manufactured exact solutions `(1 + i) e`, exact scaling norm identities/bounds (`‖Ŵ₂‖ ≤ 1/5` and `‖B̂‖ ≤ 1 / √26` in Example 1, `‖Ŵ₂‖ = σ₁ / σ₂` in Example 2, `‖Ŵ₂‖ = 10` in Example 3), adaptive parameter `ex2Alpha` with contraction bounds for both `σ₂ ≤ σ₁` and `σ₁ ≤ σ₂`, and concrete convergence instantiations for all three examples.
- **Outside mathematical formalization scope**: Numerical experiments, iteration counts, residual/error tables, and MATLAB R2018b CPU timings in Tables 1–11 (Section 3, lines 448–947), as well as heuristic/qualitative discussions of inexact inner Chebyshev/GMRES stopping tolerances and Section 4 summary prose, are empirical benchmarks rather than mathematical theorems and are excluded. Commented-out draft passages in `OA-MP-DKS.tex` (`lines 192–196, 253–274, 348–350, 357–390`) are likewise excluded, while the active SNSS formulation in Section 1 is formalized.
- **Formula discrepancies**: Six printed formula discrepancies in Section 2 of `OA-MP-DKS.tex` are documented with compiling `Fin 2` positive-definite counterexamples in [Formalization Notes](#formalization-notes) (`ErrataMethodIAndII.lean`, `ErrataMethodIII.lean`) and proved in their corrected form in the main modules.

## Module Map

| File | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2110_00537/Defs.lean) | System, real-block, PRESB, square-root/scaling, Method I–III, and SNSS definitions |
| [SpectralBounds.lean](Papers/arxiv_2110_00537/SpectralBounds.lean) | Unitary spectral calculus, exact `ℓ²` operator norm formulas, and scalar minimization |
| [SplittingIAndII.lean](Papers/arxiv_2110_00537/SplittingIAndII.lean) | Shifted matrix invertibility, splitting identities, and sweep equivalences for Methods I–II |
| [SplittingIII.lean](Papers/arxiv_2110_00537/SplittingIII.lean) | Method II equivalence at `α = 1`, `methodIIINExact`, splitting, and sweep equivalence |
| [PresbAndSnss.lean](Papers/arxiv_2110_00537/PresbAndSnss.lean) | Real-block equivalence, PRESB factorization/two-solve/spectrum `[1/2, 1]`, and SNSS |
| [ConvergenceIAndII.lean](Papers/arxiv_2110_00537/ConvergenceIAndII.lean) | Similarity transforms, Theorem 1, `1 / √2` bound, clustering, and convergence (Methods I–II) |
| [ConvergenceIII.lean](Papers/arxiv_2110_00537/ConvergenceIII.lean) | Similarity transform, Method III bounds, optimal `α₀`, clustering, and convergence |
| [Examples.lean](Papers/arxiv_2110_00537/Examples.lean) | 2D Dirichlet Laplacians, Examples 1–3, bounds, and convergence |
| [ErrataMethodIAndII.lean](Papers/arxiv_2110_00537/ErrataMethodIAndII.lean) | `Fin 2` counterexamples for Method I proof formula discrepancies (lines 237, 246) |
| [ErrataMethodIII.lean](Papers/arxiv_2110_00537/ErrataMethodIII.lean) | `Fin 2` counterexamples for unscaled `‖B‖` and Method III discrepancies (lines 244–343) |

## Verification

Build and inspect the formalization with:

```bash
lake build --no-ansi -q Papers_arxiv_2110_00537
lake exe axioms --module Papers.arxiv_2110_00537
```

## Formalization Notes

### Formula Discrepancies in `arXiv:2110.00537v1`

This note records typographical and algebraic discrepancies observed while formalizing the compiled LaTeX source `OA-MP-DKS.tex` (`arXiv:2110.00537v1`, dated `2021-10-01`) by Owe Axelsson, Maeddeh Pourbagher, and Davod Khojasteh Salkuyeh. Each item below is backed by a compiling `Fin 2` positive-definite counterexample proved under standard Lean axioms in [ErrataMethodIAndII.lean](Papers/arxiv_2110_00537/ErrataMethodIAndII.lean) or [ErrataMethodIII.lean](Papers/arxiv_2110_00537/ErrataMethodIII.lean), together with the exact statement proved in the main formalization.

1. **Swapped square-root exponents in the Method I similarity transformation (`OA-MP-DKS.tex`, line 237, proof of Theorem 1)**
   - *Compiled statement*: After establishing $W_2 B W_2^{-1} = (I - i T W_2^{-1})^{-1} (I + i T W_1^{-1})^{-1}$, line 237 conjugates by $T^{1/2}$ on the left and $T^{-1/2}$ on the right:
     $$\widehat{B} = T^{1/2} W_2 B W_2^{-1} T^{-1/2} = (I - i \widehat{W}_2^{-1})^{-1}(I + i \widehat{W}_1^{-1})^{-1},$$
     where $\widehat{W}_i = T^{-1/2} W_i T^{-1/2}$.
   - *Discrepancy*: Because $T^{1/2} (T W_i^{-1}) T^{-1/2} = T^{3/2} W_i^{-1} T^{-1/2}$ whereas $T^{-1/2} (T W_i^{-1}) T^{1/2} = (T^{-1/2} W_i T^{-1/2})^{-1} = \widehat{W}_i^{-1}$, the square-root exponents are reversed.
   - *Counterexample & repair*: `Papers.arxiv_2110_00537.erratum_line237_similarity_exponent` constructs $W_1 = I$, $W_2 = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, $T = \mathrm{diag}(1, 4)$ where $T^{1/2} W_2 B W_2^{-1} T^{-1/2} \neq \widehat{B}$. The exact similarity $(T^{-1/2} W_2) B (T^{-1/2} W_2)^{-1} = \widehat{B}$ is proved in `Papers.arxiv_2110_00537.methodIB_similarity_hat` (and for Method II in `methodIIB_similarity_hat`).

2. **Missing outer inverse in the factor-norm identity (`OA-MP-DKS.tex`, line 246, proof of Theorem 1)**
   - *Compiled statement*: Line 246 displays
     $$\|I - i \widehat{W}_i^{-1}\| = \sqrt{1 + \|\widehat{W}_i\|^{-2}}, \qquad i = 1, 2.$$
   - *Discrepancy*: For a Hermitian positive definite matrix $\widehat{W}_i$ with eigenvalues $\mu_j > 0$, $\|I - i \widehat{W}_i^{-1}\| = \max_j \sqrt{1 + \mu_j^{-2}} = \sqrt{1 + \lambda_{\min}(\widehat{W}_i)^{-2}}$, whereas Eq. (5) on line 242 uses the inverse norm $\|(I \mp i \widehat{W}_i^{-1})^{-1}\| = \max_j (1 + \mu_j^{-2})^{-1/2} = (1 + \|\widehat{W}_i\|^{-2})^{-1/2}$.
   - *Counterexample & repair*: `Papers.arxiv_2110_00537.erratum_line246_norm_missing_inv` verifies for $W_2 = \mathrm{diag}(1, 2)$ and $T = I$ that $\|I - i \widehat{W}_2^{-1}\| = \sqrt{2} \neq \sqrt{5/4}$. The exact inverse norms are proved in `l2_opNorm_inv_one_sub_I_smul_inv` and `l2_opNorm_inv_one_add_I_smul_inv`.

3. **Unscaled `‖B‖` notation in norm formulas and bounds (`OA-MP-DKS.tex`, lines 244, 276, 331, 335, and 343)**
   - *Compiled statements*: Line 244 writes $\|\widehat{B}\| = \sqrt{\rho(B^* B)}$ (using unscaled $B$ inside the right-hand side instead of $\widehat{B}$), line 276 writes $\|B\| \leq 1/\sqrt{2}$ when $\|\widehat{W}_i\| \leq 1$, line 331 bounds $\|B\|$ by the Method III product bound, line 335 writes $\|B\|^2 \leq 1 - \frac{2\alpha - 1}{\alpha^2 + \|\widehat{W}_2\|^2}$, and line 343 writes $\|B\| \leq 1/\sqrt{1 + \|\widehat{W}_2\|^{-2}}$ for $\alpha = 1$.
   - *Discrepancy*: While $\rho(B) \leq \|\widehat{B}\|$ holds by similarity invariance of the spectrum, similarity transformations do not preserve the Euclidean operator norm when $W_1, W_2, T$ do not commute; thus $\|B\|$ itself can exceed $1$ even when $\|\widehat{W}_2\| = 1 \leq 1$ and $\|\widehat{B}\| \leq 1/\sqrt{2}$.
   - *Counterexample & repair*: `Papers.arxiv_2110_00537.erratum_line276_and_331_335_343_unscaled_B_norm` constructs positive definite matrices $W_1 = \begin{pmatrix} 1 & 10 \\ 10 & 101 \end{pmatrix}$ and $W_2 = T = \mathrm{diag}(1, 1000)$ with $\|\widehat{W}_2\| = 1$, for which $\|\widehat{B}\| \leq 1/\sqrt{2}$ holds while $1 < \|B\|$ for Method I, Method II, and Method III at $\alpha = 1$ and $\alpha = 2$. The formalization states all operator-norm bounds on `methodIHat` ($\widehat{B}$) and `methodIIIHat` ($\widehat{B}_{\mathrm{III}}$) and transfers them to all eigenvalues and the spectral radius of $B$ (`methodIB_eigenvalue_bound`, `methodIB_eigenvalue_le_inv_sqrt_two`, `methodIIIB_eigenvalue_bound`, `methodIII_one_sided_hat_bound`, `methodIII_bound_at_one`).

4. **Missing inverse exponents and reversed factors in the Method III shift vector (`OA-MP-DKS.tex`, line 320)**
   - *Compiled statement*: Writing Method III (Eq. (8)) as $x^{(k+1)} = B x^{(k)} - g$, line 320 displays
     $$g = (2\alpha - 1) i (\alpha T + i W_2) T^{-1} (\alpha T - i W_1) b.$$
   - *Discrepancy*: Eliminating $x^{(k+1/2)}$ from Eq. (8) gives $g = -M^{-1} b = (2\alpha - 1) i (\alpha T - i W_1)^{-1} T (\alpha T + i W_2)^{-1} b$, with inverses on both shifted factors and reversed factor order.
   - *Counterexample & repair*: `Papers.arxiv_2110_00537.erratum_line320_methodIII_shift` verifies that the formula printed at line 320 differs from the two-half-step sweep at $W_1 = W_2 = T = I$, $\alpha = 2$, $b = (1, 1)^T$, $x = 0$. The exact shift `methodIIIG` and sweep identity `methodIIISweep_eq` are proved in `SplittingIII.lean`.

5. **Swapped imaginary signs in the Method III splitting matrix `N` (`OA-MP-DKS.tex`, line 325)**
   - *Compiled statement*: Line 325 defines
     $$N = \frac{1}{(1 - 2\alpha) i} ((1 - \alpha) T - i W_2) T^{-1} ((1 - \alpha) T + i W_1).$$
   - *Discrepancy*: With these signs on $i W_2$ and $i W_1$, expanding $M - N_{\mathrm{printed}}$ yields $M - N_{\mathrm{printed}} = \frac{1}{2\alpha - 1}(W_1 - W_2) + i T$ (giving the wrong scalar factor on $W_1 - W_2$ for $\alpha \neq 1$, while $i T$ matches and $W_2 T^{-1} W_1$ cancels), and $M^{-1} N_{\mathrm{printed}}$ does not equal $B$ from line 319. The exact remainder is
     $$N_{\mathrm{exact}} = \frac{1}{(1 - 2\alpha) i} ((1 - \alpha) T + i W_2) T^{-1} ((1 - \alpha) T - i W_1).$$
   - *Counterexample & repair*: `Papers.arxiv_2110_00537.erratum_line325_methodIII_splitting` shows $M - N_{\mathrm{printed}} \neq A$ and $M^{-1} N_{\mathrm{printed}} \neq B_{\mathrm{III}}$ for $W_1 = T = I$, $W_2 = 2I$, $\alpha = 2$. The corrected remainder `methodIIINExact`, the splitting identity `methodIIIM_sub_methodIIINExact`, and `methodIIIB_exact_eq` are proved in `SplittingIII.lean`.

6. **Radicand constant and unscaled norm in the optimal Method III parameter (`OA-MP-DKS.tex`, line 337)**
   - *Compiled statement*: Line 337 states that the one-sided bound $1 - \frac{2\alpha - 1}{\alpha^2 + \|\widehat{W}_2\|^2}$ is minimized at $\alpha = \frac{1}{2} + \sqrt{\frac{1}{2} + \|W_2\|^2}$.
   - *Discrepancy*: Differentiating $f(\alpha) = \frac{2\alpha - 1}{\alpha^2 + c^2}$ (with $c = \|\widehat{W}_2\|$) gives $\alpha^2 - \alpha - c^2 = 0$, whose positive root is
     $$\alpha_0 = \frac{1}{2} + \sqrt{\frac{1}{4} + \|\widehat{W}_2\|^2}.$$
     Thus line 337 prints $\frac{1}{2}$ instead of $\frac{1}{4}$ under the radical and unscaled $\|W_2\|$ instead of $\|\widehat{W}_2\|$.
   - *Counterexample & repair*: `Papers.arxiv_2110_00537.erratum_line337_optimal_alpha` exhibits both discrepancies separately: at $W_2 = T = I$ (isolating the $\frac{1}{2}$ vs. $\frac{1}{4}$ radicand) and at $W_2 = T = 4I$ (isolating $\|W_2\|$ vs. $\|\widehat{W}_2\|$). Global optimality of $\alpha_0$ over all $\alpha \in \mathbb{R}$ is proved in `methodIII_minimizer_le` and `methodIII_optimal_alpha`.
