# Formalization of `arXiv:2111.01036`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Bernd Hofmann and Peter Mathé, *"The degree of
ill-posedness of composite linear ill-posed problems with focus on the impact of the non-compact
Hausdorff moment operator"*, `arXiv:2111.01036v2` (ETNA Vol. 57, pp. 1–16, 2022).

## Source & Attribution

- **Title**: *The degree of ill-posedness of composite linear ill-posed problems with focus on the impact of the non-compact Hausdorff moment operator*
- **Author(s)**: Bernd Hofmann, Peter Mathé
- **Copyright**: Copyright © 2021 Bernd Hofmann, Peter Mathé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.01036 (`arXiv:2111.01036`); DOI: https://doi.org/10.1553/etna_vol57s1 (published in *Electronic Transactions on Numerical Analysis*, Vol. 57, pp. 1–16, 2022); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes every compiled definition, construction, lemma, proposition, theorem,
  corollary, and analytical remark in `HM-arxiv.tex` (Sections 1–6
  and Appendix A), including a complete self-contained proof of Chang's kernel-smoothness decay
  theorem (Lemma 3), the exact singular values of $J$ via half-integer cosine/sine
  Hilbert bases, the exact norm $\|B^{(H)}\| = \sqrt{\pi}$ and non-compactness of $B^{(H)}$, and
  all sharp upper/lower bounds.
- **Source discrepancy notes**: Four printed statements/formulas in `HM-arxiv.tex` contain minor
  discrepancies that fail as literally written; each has an explicit standard-Lean-axioms
  counterexample and a sharp repaired theorem proved in full alongside all downstream results (see
  [Formalization Notes](#formalization-notes)).
- **Figures (Figure 1)**: `pics/kernel.eps.png` and `pics/kernelderiv.eps.png` are
  numerical illustrations of the kernel $k(s,t)$ and its partial derivative $k_s(s,t)$ near
  $s = 1$. The underlying mathematical phenomena—continuity of $k$, explicit series formulas for
  $k_s$ and $k_{ss}$, blowup of $k_s(s, 0)$ as $s \to 1^-$, failure of Lipschitz continuity on
  $[0, 1]^2$, $k_{ss} \notin L^2((0, 1)^2)$, and $k \notin C^\infty([0, 1]^2)$—are proved
  analytically in `Papers/arxiv_2111_01036/KernelSmoothness.lean`.

## Indexing Convention

- **Singular values**: `ContinuousLinearMap.singularValue T n` (`n : ℕ`) is **0-indexed**, so
  `T.singularValue n` corresponds to the paper's $(n + 1)$-st singular value $\sigma_{n+1}(T)$.
- **Legendre basis**: `Polynomial.shiftedLegendreLp m` (`m : ℕ`, 0-indexed) corresponds to the
  paper's $L_{m+1}$.
- **Sequence coordinates**: `SeqL2` coordinate `m : ℕ` corresponds to index $j = m + 1$.

## Module Inventory

### Reusable `PaperLib` Foundations
- `PaperLib/Analysis/Approximation/LegendreBasis.lean`: shifted orthonormal Legendre Hilbert
  basis `Polynomial.shiftedLegendreHilbertBasis` on $L^2(0, 1)$, orthogonal projections
  `Polynomial.legendreProjL`, Rodrigues formula, and $H^1$ / $W^{k,2}$ approximation bounds.
- `PaperLib/Analysis/Matrix/HilbertInverse.lean`: finite Hilbert section
  `Matrix.hilbertMatrixEuclidean`, self-adjointness, invertibility, exponential condition bound
  $\|H_n^{-1}\| \le e^{4n}$, and smallest singular value $\sigma_{n-1}(H_n) = \|H_n^{-1}\|^{-1}$.
- `PaperLib/Analysis/Sobolev/IntervalHilbert.lean`: 1D Hilbert structure on
  `TauCeti.Wkp volume (Ioo a b) 2 k`, injectivity, dense non-closed range of `valueL`, and lower
  singular-value bound $\sigma_i(\mathcal{E}^{(k)}) \gtrsim i^{-k}$ via sine modes.

### Paper Modules (`Papers/arxiv_2111_01036/`)
- [Papers/arxiv_2111_01036.lean](Papers/arxiv_2111_01036/): top-level module exporting all ten
  paper modules.
- [Operators.lean](Papers/arxiv_2111_01036/Operators.lean): `L2Unit`, `SeqL2`, `SobolevUnit`, `integrationOp` ($J$),
  exact singular values $\sigma_n(J) = ((n + 1/2)\pi)^{-1}$, `sobolevEmbeddingOp`
  ($\mathcal{E}^{(k)}$) with two-sided $O(n^{-k})$ singular-value bounds, `multiplicationOp`
  ($B^{(M)}$), `hausdorffMomentOp` ($B^{(H)}$) with Schur bound $\|B^{(H)}\| \le \sqrt{\pi}$,
  injectivity, non-closed range, Remark 1 comparison, and Appendix A identity Eq. (40).
- [OperatorSpectralProperties.lean](Papers/arxiv_2111_01036/OperatorSpectralProperties.lean): compactness of $J$ and
  $\mathcal{E}^{(k)}$, exact norm $\|B^{(H)}\| = \sqrt{\pi}$ and non-compactness of $B^{(H)}$,
  exact norm $\|B^{(M)}\| = 1$, non-compactness, non-closed range, and
  $\sigma_n(B^{(M)} \circ J) \le \sigma_n(J)$ for $m(t) = t^\theta$.
- [GeneralOperators.lean](Papers/arxiv_2111_01036/GeneralOperators.lean): Theorem 1, Remark 2, modulus of continuity
  (Remark 3, Eq. (16)), Remark 4 power-concavity iff $p \le 1$, counterexample to the unguarded
  converse, and repaired co-monotone converse.
- [HausdorffLemmaPAQ.lean](Papers/arxiv_2111_01036/HausdorffLemmaPAQ.lean): truncated projections `seqCoordProjOp` ($P_n$),
  Lemma 1 (items (I)–(IV), $n = 2$ counterexample to $+1/2$ exponent, repaired
  $-1/2$ formula), and exponential stability bound (Eq. (23)).
- [HausdorffStability.lean](Papers/arxiv_2111_01036/HausdorffStability.lean): Lemma 2, Theorem 2 (parts (a) and (b)),
  Corollary 1, and Corollary 2.
- [FredholmOperators.lean](Papers/arxiv_2111_01036/FredholmOperators.lean): Fredholm integral operator
  `fredholmIntegralOp` on $L^2(0, 1)$, norm/bilinear bounds, and rank-one non-smooth kernel
  $(s - 1/2)_+(t - 1/2)_+$ with exact $\sigma_0 = 1/24$ refuting $\sigma_1 = 1$.
- [KernelSmoothness.lean](Papers/arxiv_2111_01036/KernelSmoothness.lean): Proposition 1 (Appendix A
  series kernel $k$), triangular kernel $\kappa_\theta$ (Eq. (29)), repaired Proposition 2
  (Eq. (30)) with $\theta = 1$ counterexample, Lipschitz
  continuity and diagonal non-differentiability of $\tilde{k}_\theta$, and boundary singularity
  analysis of $k$ ($k_s$, $k_{ss}$, non-Lipschitz, $k_{ss} \notin L^2$, $k \notin C^\infty$).
- [ChangKernelDecay.lean](Papers/arxiv_2111_01036/ChangKernelDecay.lean): universal shifted Legendre IBP recurrence,
  Lemma 3 (Chang's theorem), $C^\infty$ rapid-decay corollary, and Reade's
  $O((i + 1)^{-2})$ rate for $\widetilde{A}^* \widetilde{A}$.
- [ImprovedDecay.lean](Papers/arxiv_2111_01036/ImprovedDecay.lean): Proposition 3, Lemma 4, Lemma 5, Hilbert–Schmidt
  remainder bound, and Theorem 3: $\sigma_n(B^{(H)} \circ J) = O((n + 1)^{-3/2})$ and
  $\sigma_n(B^{(H)} \circ J)/\sigma_n(J) = O((n + 1)^{-1/2})$.
- [UnitaryDiscussion.lean](Papers/arxiv_2111_01036/UnitaryDiscussion.lean): Section 6
  singular-value invariance under linear isometries and unitary equivalences.

## Source Correspondence

| Source item (`HM-arxiv.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §1 Eq. (4), Eq. (8) | `integrationOp`, `singularValue_integrationOp`, `one_div_pi_mul_le_singularValue_integrationOp`, `singularValue_integrationOp_le_two_div`, `isCompactOperator_integrationOp` | `Operators`, `OperatorSpectralProperties` |
| §1 Eq. (5) | `sobolevEmbeddingOp`, `injective_sobolevEmbeddingOp`, `denseRange_sobolevEmbeddingOp`, `not_isClosed_range_sobolevEmbeddingOp`, `singularValue_sobolevEmbeddingOp_le`, `le_singularValue_sobolevEmbeddingOp`, `isCompactOperator_sobolevEmbeddingOp` | `Operators`, `OperatorSpectralProperties` |
| §1 Eq. (6) | `multiplicationOp`, `norm_multiplicationOp_rpow_eq_one`, `not_isCompactOperator_multiplicationOp_rpow`, `not_isClosed_range_multiplicationOp_rpow` | `Operators`, `OperatorSpectralProperties` |
| §1 Eq. (7), Remark 1 | `hausdorffMomentOp`, `norm_hausdorffMomentOp_le_sqrt_pi`, `norm_hausdorffMomentOp_eq_sqrt_pi`, `injective_hausdorffMomentOp`, `not_isClosed_range_hausdorffMomentOp`, `not_isCompactOperator_hausdorffMomentOp`, `singularValue_comp_integrationOp_le`, `singularValue_hausdorff_comp_integrationOp_le_sqrt_pi`, `singularValue_multiplicationOp_rpow_comp_integrationOp_le` | `Operators`, `OperatorSpectralProperties` |
| §2 Theorem 1 (Eqs. (10)–(12)) | `singularValue_le_of_conditionalStability`, `inv_singularValue_le_of_conditionalStability`, `conditionalStability_of_singularValue_le_of_comonotone`, `counterexample_thm_general_converse` | `GeneralOperators` |
| §2 Remark 2 | `eventually_singularValue_le_of_conditionalStability`, `eventually_inv_singularValue_le_of_conditionalStability` | `GeneralOperators` |
| §2 Remark 3 (Eq. (16)) | `modulusOfContinuity`, `modulusOfContinuity_mono`, `modulusOfContinuity_smul`, `sup_norm_le_of_conditionalStability_ball` | `GeneralOperators` |
| §2 Remark 4 | `concaveOn_rpow_sq_sqrt_iff` | `GeneralOperators` |
| §3 Lemma 1 (I)–(IV), Eq. (23) | `seqCoordProjOp_comp_hausdorffMomentOp_comp_legendreProjL`, `seqTruncProj_comp_hausdorffMomentOp_comp_adjoint`, `norm_legendreProjL_le_div_singularValue`, `singularValue_seqCoordProjOp_comp_hausdorffMomentOp_last`, `counterexample_lemma1_singularValue_two`, `norm_legendreProjL_le_rpow_norm_inv_hilbert_mul`, `norm_legendreProjL_le_exp_two_mul` | `HausdorffLemmaPAQ` |
| §3 Lemma 2 (Eq. (21)) | `norm_sobolevEmbeddingOp_sub_legendreProjL_le`, `norm_w1p_sub_legendreProjL_le_div_two_mul`, `norm_integrationOp_sub_legendreProjL_le_div_two_mul` | `HausdorffStability` |
| §3 Theorem 2 (Eqs. (17)–(18)) | `conditionalStability_hausdorff_comp_sobolevEmbeddingOp`, `modulusOfContinuity_hausdorff_comp_sobolevEmbeddingOp_le`, `conditionalStability_hausdorff_comp_integrationOp`, `modulusOfContinuity_hausdorff_comp_integrationOp_le` | `HausdorffStability` |
| §3 Corollary 1, Corollary 2 (Eq. (25)) | `eventually_singularValue_hausdorff_comp_sobolevEmbeddingOp_bounds`, `eventually_singularValue_hausdorff_comp_integrationOp_bounds` | `HausdorffStability` |
| §4 Lemma 3 (Eqs. (26)–(27)), $C^\infty$ | `chang_singularValue_decay`, `chang_singularValue_decay_of_contDiffOn`, `singularValue_fredholmIntegralOp_rapid_decay_of_contDiffOn` | `ChangKernelDecay` |
| §4 rank-one non-smooth example | `rankOneHalfKernel`, `singularValue_rankOneHalfOp_zero`, `singularValue_rankOneHalfOp_succ`, `counterexample_rankOneHalf_sigma_zero_ne_one` | `FredholmOperators` |
| §4 Proposition 1 (Eq. (28)), App. A Eq. (40) | `hausdorffVolterraKernel`, `adjoint_comp_hausdorffMomentOp_comp_integrationOp_eq_integral`, `hausdorffMomentOp_comp_integrationOp_apply` | `KernelSmoothness`, `Operators` |
| §4 Eq. (29), Proposition 2 (Eq. (30)), Reade $O(i^{-2})$ | `powerVolterraTriangularKernel`, `multiplicationOp_rpow_comp_integrationOp_eq_integral`, `powerVolterraKernel`, `integral_rpow_max_eq_powerVolterraKernel`, `counterexample_pro_multip_formula`, `adjoint_comp_multiplicationOp_comp_integrationOp_eq_integral`, `lipschitzWith_powerVolterraKernel`, `not_differentiableAt_powerVolterraKernel_diag`, `singularValue_adjoint_comp_multiplicationOp_rpow_comp_integrationOp_le` | `KernelSmoothness`, `ChangKernelDecay` |
| §4 Eqs. (31)–(32), Figure 1 | `hausdorffVolterraKernelDerivS`, `hausdorffVolterraKernelDerivSS`, `hasDerivAt_hausdorffVolterraKernel_fst`, `hasDerivAt_hausdorffVolterraKernelDerivS_fst`, `hausdorffVolterraKernelDerivS_eq_integral_add`, `not_lipschitz_hausdorffVolterraKernel`, `not_memLp_hausdorffVolterraKernelDerivSS`, `not_contDiff_hausdorffVolterraKernel` | `KernelSmoothness` |
| §5 Proposition 3 | `tsum_singularValue_sq_tail_le_hilbertSchmidtNorm_sq_of_rank_le`, `tsum_singularValue_sq_tail_le_hilbertSchmidtNorm_sq`, `exists_singularProj_tsum_singularValue_sq_tail_eq` | `ImprovedDecay` |
| §5 Lemma 4 | `rpow_mul_sq_le_of_tsum_tail_le` | `ImprovedDecay` |
| §5 Lemma 5, Eqs. (35)–(36), Eq. (39) | `monomialNormalizedLp`, `inner_hausdorff_comp_integrationOp_legendre_eq`, `hilbertSchmidtNorm_sq_comp_sub_legendreProjOp`, `hilbertSchmidtNorm_sq_comp_sub_legendreProjOp_le` | `ImprovedDecay` |
| §5 Theorem 3 (Eq. (34)) | `singularValue_hausdorff_comp_integrationOp_le`, `singularValue_hausdorff_comp_integrationOp_div_singularValue_integrationOp_le` | `ImprovedDecay` |
| §6 Section 6 | `singularValue_isometry_comp_eq`, `singularValue_isometry_comp_integrationOp_eq`, `singularValue_adjoint_isometry_comp_le`, `singularValue_adjoint_isometry_comp_eq_of_range_subset`, `singularValue_adjoint_isometry_comp_eq` | `UnitaryDiscussion` |

## Formalization Notes

This document records statement and formula discrepancies identified during the Lean 4
formalization of Bernd Hofmann and Peter Mathé, *"The degree of ill-posedness of composite linear
ill-posed problems with focus on the impact of the non-compact Hausdorff moment operator"*,
`arXiv:2111.01036v2` (source file `HM-arxiv.tex`; published in *Electronic Transactions on Numerical
Analysis*, Vol. 57, pp. 1–16, 2022, DOI `10.1553/etna_vol57s1`).

All counterexamples and sharp repaired theorems below are proved formally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream theorems in the paper
follow from the repaired statements.

### Summary of Discrepancies

1. **Theorem 1 (`HM-arxiv.tex`, lines 309–311, proof lines 340–354):
   Missing co-monotonicity condition in the converse implication**
   - **Printed statement**: The converse direction of Theorem 1 states that if $D^* D$ and $A^* A$
     commute and $t \mapsto \Psi^2(\sqrt{t})$ is concave on $(0, \infty)$, then the singular-value
     bound $\sigma_i(D) \le \Psi(\sigma_i(A))$ ($i = 1, 2, \dots$) implies the conditional stability
     estimate $\sup\{\|D x\|_Z : \|A x\|_Y \le \delta,\ \|x\|_X \le 1\} \le \Psi(\delta)$ for
     $0 < \delta \le \|A\|$, arguing that commuting self-adjoint operators share the same
     singular functions $u_1, u_2, \dots$ matching the non-increasing enumerations $\sigma_i(D)$
     and $\sigma_i(A)$.
   - **Discrepancy**: Commutativity of $D^* D$ and $A^* A$ yields a common orthonormal eigenbasis,
     but the two operators need not order that eigenbasis in the same non-increasing sequence of
     singular values. Permuting the first two eigenvalues breaks conditional stability while
     preserving all hypotheses.
   - **Formal counterexample (`Papers.arxiv_2111_01036.counterexample_thm_general_converse`)**:
     In `Papers/arxiv_2111_01036/GeneralOperators.lean`, on the separable infinite-dimensional real
     Hilbert space $X = Y = Z = \ell^2(\mathbb{N}, \mathbb{R})$ with $\Psi(t) = t$, the diagonal
     compact non-closed-range operators $A = \mathrm{diag}(1, \tfrac{1}{2}, \tfrac{1}{3}, \dots)$
     and $D = \mathrm{diag}(\tfrac{1}{2}, 1, \tfrac{1}{3}, \dots)$ satisfy
     $(D^* D)(A^* A) = (A^* A)(D^* D)$, $\|A\| \ge \tfrac{1}{2}$, and
     $\sigma_n(D) = \sigma_n(A) \le \Psi(\sigma_n(A))$ for every $n \in \mathbb{N}$, yet the unit
     vector $x = e_1$ gives $\|A x\| = \tfrac{1}{2}$ and $\|D x\| = 1 > \Psi(\tfrac{1}{2})$.
   - **Repaired theorem
     (`Papers.arxiv_2111_01036.conditionalStability_of_singularValue_le_of_comonotone`)**:
     Assuming a common Hilbert basis $(u_i)_{i \in \mathbb{N}}$ of right singular vectors with
     $\|D u_i\| = \sigma_i(D)$ and $\|A u_i\| = \sigma_i(A)$ simultaneously (alongside $\Psi(0) = 0$,
     monotonicity of $\Psi$, and concavity of $t \mapsto \Psi(\sqrt{t})^2$ on $[0, \infty)$), the
     conditional stability estimate holds for all $\delta > 0$.

2. **Lemma 1, item (IV) (`HM-arxiv.tex`, lines 480–481): Sign of the exponent
   in $\sigma_n(P_n B) = \|H_n^{-1}\|^{-1/2}$**
   - **Printed statement**: Item (IV) states
     $\sigma_n(P_n B) = \|H_n^{-1}\|_{\ell^2_n \to \ell^2_n}^{1/2}$ (with $+1/2$ in the exponent).
   - **Discrepancy**: Because $\sigma_n(P_n B)^2 = \sigma_n(P_n B B^* P_n) = \sigma_n(H_n) =
     \|H_n^{-1}\|^{-1}$ (as derived in the paper's own proof at line 515), the exponent is $-1/2$.
     Note that the norm consequence immediately following Lemma 1 (lines 484–486),
     $\|Q_n x\|_{L^2(0,1)} \le \|H_n^{-1}\|^{1/2} \|P_n B x\|_{\ell^2}$, correctly reflects
     $1 / \sigma_n(P_n B) = \|H_n^{-1}\|^{1/2}$.
   - **Formal counterexample (`Papers.arxiv_2111_01036.counterexample_lemma1_singularValue_two`)**:
     In `Papers/arxiv_2111_01036/HausdorffLemmaPAQ.lean`, at $n = 2$,
     $\sigma_2(P_2 B^{(H)}) = \|H_2^{-1}\|^{-1/2} < 1 < \|H_2^{-1}\|^{1/2}$ (since
     $\|H_2^{-1}\| > 1$), so the stated equality with exponent $+1/2$ does not hold.
   - **Repaired theorems**: `Papers.arxiv_2111_01036.singularValue_seqCoordProjOp_comp_hausdorffMomentOp_last`
     proves $\sigma_{n-1}(P_n B^{(H)}) = \|H_n^{-1}\|^{-1/2}$ for all $n \ge 1$ (0-indexed), and
     `Papers.arxiv_2111_01036.norm_legendreProjL_le_rpow_norm_inv_hilbert_mul` recovers the
     intended stability inequality with exponent $+1/2$.

3. **Section 4 (`HM-arxiv.tex`, lines 740–742): Leading singular value of the
   rank-one non-smooth kernel $k(s, t) = (s - \tfrac{1}{2})_+ (t - \tfrac{1}{2})_+$**
   - **Printed statement**: For the Fredholm integral operator $G_k$ on $L^2(0, 1)$ with rank-one
     kernel $k(s, t) = (s - \tfrac{1}{2})_+ (t - \tfrac{1}{2})_+$, the text states
     $\sigma_1 = 1$ and $\sigma_i = 0$ ($i = 2, 3, \dots$).
   - **Discrepancy**: Writing $\varphi(s) = (s - \tfrac{1}{2})_+$, we have
     $G_k x = \langle \varphi, x \rangle_{L^2(0,1)}\,\varphi$, whose unique nonzero singular value
     is $\|\varphi\|_{L^2(0,1)}^2 = \int_{1/2}^1 (s - \tfrac{1}{2})^2\,ds = \tfrac{1}{24}$, rather
     than $1$. (The qualitative conclusion—arbitrary decay rate due to finite rank—remains valid.)
   - **Formal counterexample (`Papers.arxiv_2111_01036.counterexample_rankOneHalf_sigma_zero_ne_one`)**:
     In `Papers/arxiv_2111_01036/FredholmOperators.lean`, proves
     `((fredholmIntegralOp rankOneHalfKernel memLp_rankOneHalfKernel).singularValue 0 : ℝ) ≠ 1`.
   - **Exact formula**: `Papers.arxiv_2111_01036.singularValue_rankOneHalfOp_zero` establishes
     $\sigma_0(G_k) = \tfrac{1}{24}$ and `Papers.arxiv_2111_01036.singularValue_rankOneHalfOp_succ`
     establishes $\sigma_{i+1}(G_k) = 0$ for all $i \in \mathbb{N}$.

4. **Proposition 2 (`HM-arxiv.tex`, lines 787–792; Eq. (30), lines 789–791):
   Missing denominator under the leading $1$ in $\tilde{k}(s, t)$**
   - **Printed statement**: For $\theta > 0$ and $\widetilde{A} = B^{(M)} \circ J$ with $m(t) = t^\theta$,
     Eq. (30) writes
     $\tilde{k}(s, t) = \int_{\max(s, t)}^1 \tau^{2\theta}\,d\tau = 1 - \frac{\max(s, t)^{2\theta + 1}}{2\theta + 1}$.
   - **Discrepancy**: Integrating $\tau^{2\theta}$ on $[\max(s, t), 1]$ yields
     $\frac{1 - \max(s, t)^{2\theta + 1}}{2\theta + 1}$; the denominator $2\theta + 1$ under the
     leading $1$ was omitted.
   - **Formal counterexample (`Papers.arxiv_2111_01036.counterexample_pro_multip_formula`)**:
     In `Papers/arxiv_2111_01036/KernelSmoothness.lean`, at $\theta = 1$ and $s = t = 0$,
     $\int_0^1 \tau^2\,d\tau = \tfrac{1}{3} \ne 1$.
   - **Repaired theorems**: `Papers.arxiv_2111_01036.integral_rpow_max_eq_powerVolterraKernel`
     and `Papers.arxiv_2111_01036.adjoint_comp_multiplicationOp_comp_integrationOp_eq_integral`
     establish the exact formula $\tilde{k}_\theta(s, t) = \frac{1 - \max(s, t)^{2\theta + 1}}{2\theta + 1}$,
     its Lipschitz continuity (`lipschitzWith_powerVolterraKernel`), and diagonal non-differentiability
     (`not_differentiableAt_powerVolterraKernel_diag`).
