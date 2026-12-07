# On the Partial Sums of Riordan Arrays (`arXiv:2108.13537v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paul Barry's paper *"On the partial sums of Riordan arrays"* (`arXiv:2108.13537v1`), organized under `namespace Papers.arxiv_2108_13537` and exported through [Papers/arxiv_2108_13537.lean](Papers/arxiv_2108_13537/).

## Source & Attribution

- **Title**: *On the partial sums of Riordan arrays*
- **Author(s)**: Paul Barry
- **Copyright**: Copyright © 2021 Paul Barry (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.13537 (`arXiv:2108.13537`, v1, submitted 2021-08-30); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate constructions, propositions, theorems, corollaries, examples, and the Section 8 conjecture from `main.tex` (`\end{document}` at line 1109) are formalized in Lean 4 on canonical shared carriers from Mathlib, TauCeti (`TauCeti.RingTheory.PowerSeries.{Substitution,SubstInv}`), and PaperLib (`PaperLib.Combinatorics.Riordan.*`, `PaperLib.LinearAlgebra.Determinant.LowerHessenberg`, `PaperLib.Combinatorics.Enumerative.StirlingGenerating`).

- **Section 8 Conjecture**: The row-polynomial conjecture for the phyllotaxis array (`main.tex:1036-1038`) is proved unconditionally in `phyllotaxis_conjecture_proved`.
- **Source Discrepancies**: Four compiled mathematical discrepancies (`main.tex:449-452`, `main.tex:657`, `main.tex:709-712`, and `main.tex:1006`) are formally refuted by standard-Lean-axiom counterexamples and sharply repaired in Lean, alongside minor display/terminology clarifications (`main.tex:90, 118, 122`, `main.tex:706`, `main.tex:776-785`); see [Formalization Notes](#formalization-notes) for full details.

## Module Map

| Module | Sections (`main.tex`) | Mathematical Content |
| :--- | :--- | :--- |
| [Papers/arxiv_2108_13537.lean](Papers/arxiv_2108_13537/) | All | Root export umbrella for all seven paper modules. |
| [Papers/arxiv_2108_13537/Defs.lean](Papers/arxiv_2108_13537/Defs.lean) | §§1–2 (`L75–192`) | `sigmaArray`, `sigmaInvArray`, `sigmaTranspose`, `sigmaInvTranspose`, `colPartialSum`, `rowPartialSum`, `rowSum`, `diagonalSum`, `bivariateGF`; Riordan GF identities (`bivariateGF_riordan`, `mk_rowSum_riordan`, `mk_diagonalSum_riordan`, `diagonalSum_pascal_eq_fib`); Pascal partial sums; column partial sum characterization `colPartialSum_eq_sigma_mul`, `rowSum_colPartialSum`, `diagonalSum_colPartialSum`, and `inv_sigma_mul_riordan`. |
| [Papers/arxiv_2108_13537/RowPartialSum.lean](Papers/arxiv_2108_13537/RowPartialSum.lean) | §3 (`L193–463`) | `rowPartialSum_eq_ltMul_sigmaTranspose`, `bivariateGF_rowPartialSum`, Hessenberg preservation, `shiftUpMatrix` (`U`), `vMatrix` (`V`), `negQuotientArray`, `rowPartialSumH` and `rowPartialSumH_dot_rowPartialSum` (Proposition 12), finite `n × n` truncation inverse `rowPartialSumFinInv`, `barryExArray` and Pascal `6 × 6` witnesses, Erratum #1 disproofs and sharp `+ 1` / `+ coeff 0 (D⁻¹).g` repair (`main.tex:449-452`), commutation of row/column partial sums, and equality of diagonal sums. |
| [Papers/arxiv_2108_13537/Hessenberg.lean](Papers/arxiv_2108_13537/Hessenberg.lean) | §4 (`L464–651`) | Zhong's block-plus-rank-one Hessenberg inversion theorem (`zhong_inv_eq_blockMatrix_add_rankOne`, Theorem 17), determinant relation `sum_last_mul_zhongX`, Riordan specialization `zhongRiordanArray` (`zhongSubmatrix_rowPartialSumFinInv_succ`, `inv_zhongSubmatrix_rowPartialSumFinInv_succ`), canonical decompositions (`rowPartialSum_bivariateGF_decomp`, `leadPrincipal_rowPartialSum_eq_zhongDecomp`, `riordan_bivariateGF_decomp`, `riordan_leadPrincipal_eq_decomp`), and `barryExArray` `5 × 5` and `6 × 6` witnesses. |
| [Papers/arxiv_2108_13537/ProductionMatrix.lean](Papers/arxiv_2108_13537/ProductionMatrix.lean) | §5 (`L653–721`) | Production matrices `prodMatrix` (`P_M`) and `prodMatrixInv` (`P_{M⁻¹}`), Riordan shifted-column characterization (`riordan_iff_exists_prodMatrix`), column generating functions (`mk_prodMatrix_col_succ`, `mk_prodMatrixInv_col_succ`, `shift_f_mul_mk_prodMatrixInv_col_zero`), prose col-`0` disproof (`erratum_prodMatrixInv_col0_prose_disproof`), `hessMul`, four-fold Hessenberg product (`fourFoldProd_eq_sub`, `fourFoldProd_submatrix_entries`), and Erratum #2 disproof and sharp `(1, -x)` repair (`erratum2_prodMatrix_prop_disproof`, `prodMatrix_repaired`). |
| [Papers/arxiv_2108_13537/WhitneyNumbers.lean](Papers/arxiv_2108_13537/WhitneyNumbers.lean) | §6 (`L722–773`) | Pascal row partial sum BGF `bivariateGF_rowPartialSum_pascal`, Whitney numbers `whitneyMatrix` (`A004070`) and upper-Hessenberg finite inverses (`leadPrincipal_whitneyMatrix_mul_inv`), Whitney triangle `whitneyTriangle` (`((1-x)⁻¹, x(1+x))`), knight's-move Pascal reflection `knightsMovePascal` (`A052509`), BGFs, and `6 × 6` witnesses. |
| [Papers/arxiv_2108_13537/GeneralizedStirling.lean](Papers/arxiv_2108_13537/GeneralizedStirling.lean) | §7 (`L774–814`) | Scaled binomial arrays `rBinomialArray`, logarithmic series `genStirlingLogSeries`, generalized Stirling exponential Riordan arrays `genStirlingFirstArray` and `genStirlingSecondOne` (`[e^{2x}, 1-e^x]`, `A143494`), production-matrix theorem `genStirlingFirstArray_ltMul_rowPartialSumH`, `6 × 6` witnesses (`A049444`, `A143494`), and characteristic polynomial of principal minors of `H₁` (`det_rowPartialSumH_pascal_sub_X_smul_one`, `charpoly_rowPartialSumH_pascal`). |
| [Papers/arxiv_2108_13537/Phyllotaxis.lean](Papers/arxiv_2108_13537/Phyllotaxis.lean) | §8 (`L815–1050`) | Almost Riordan arrays `AlmostRiordanArray` and group structure, `sigmaTilde`, `phyllotaxisA` and principal inverse theorems, triple and `B * C` factorizations, diagonal sums (signed Fibonacci and `F_n + 1`), `A²` (`phyllotaxisA_sq` and typo witness `phyllotaxisA_sq_typo_ne_int`), matrix `G` generated by `\overline{A}`, unconditional proof of the row-polynomial conjecture (`phyllotaxis_conjecture_proved`), and production array `Q` of `G⁻¹`. |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2108_13537
lake exe axioms --module Papers.arxiv_2108_13537
```

## Formalization Notes

All line citations below refer to `main.tex` in `arXiv:2108.13537v1` (Paul Barry, *"On the partial sums of Riordan arrays"*, submitted 2021-08-30). Every refutation and repaired identity is formally verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Bivariate Generating Function of $H$ (`main.tex:449-452`, Corollary 14)

- **Compiled statement**: For $H = \left((g(x), f(x)) \cdot \left(\frac{1}{1-x}, x\right)^T\right)^{-1} = \overline{\left(\frac{-g(x)}{1-f(x)}, f(x)\right)^{-1}}$, the bivariate generating function is stated as
  $$\frac{1}{x}\left(\frac{1-x}{-g(\bar{f}(x))(1 - y\bar{f}(x))} - 1\right).$$
- **Discrepancy**: By Proposition 12 (`main.tex:336-338`, lines 374–376), the unshifted Riordan array $Q^{-1} = \left(\frac{-g}{1-f}, f\right)^{-1} = \left(\frac{1-x}{-g(\bar{f}(x))}, \bar{f}(x)\right)$ has $(0,0)$ entry $-1/g_0$, which equals $-1$ under the paper's standing normalization $g_0 = 1$ (`main.tex:135`). Deleting row $0$ (multiplying on the left by the shift matrix $U$) removes that $(0,0)$ constant term $-1/g_0$, so one must add $+1/g_0$ (i.e., $+1$ when $g_0 = 1$) rather than subtracting $1$ before dividing by $x$:
  $$\frac{1}{x}\left(\frac{1-x}{-g(\bar{f}(x))(1 - y\bar{f}(x))} + \frac{1}{g_0}\right).$$
- **Lean disproofs** (`Papers/arxiv_2108_13537/RowPartialSum.lean`):
  - `Papers.arxiv_2108_13537.erratum1_standing_hypotheses_witness`: verifies `D.IsNormalized` ($g_0 = 1$) and `coeff 1 D.f = 1` ($f_1 = 1$) for `RiordanArray.pascal ℤ` and `RiordanArray.pascal ℚ`.
  - `Papers.arxiv_2108_13537.erratum1_rowPartialSumH_bgf_disproof_laurent` and `erratum1_not_forall_rowPartialSumH_bgf_laurent`: refute the `- 1` formula over `LaurentSeries ℚ` for normalized Riordan arrays with `f₁ = 1`.
  - `Papers.arxiv_2108_13537.erratum1_rowPartialSumH_bgf_disproof_int` and `erratum1_rowPartialSumH_bgf_disproof_int_laurent`: refute both the cleared-denominator `(ℤ⟦X⟧)⟦X⟧` and `(LaurentSeries ℤ)⟦X⟧` forms on `RiordanArray.pascal ℤ`.
- **Repaired results** (`Papers/arxiv_2108_13537/RowPartialSum.lean`): `rowPartialSumH_bgf_repaired`, `rowPartialSumH_bgf_repaired_of_isNormalized`, `bivariateGF_laurent_rowPartialSumH`, and `bivariateGF_laurent_rowPartialSumH_of_isNormalized` establish the exact `+ coeff 0 (D⁻¹).g` (`+ 1` when normalized) identity.

### 2. Production Matrix of $M \cdot (\Sigma \cdot M \cdot \Sigma^T)^{-1}$ (`main.tex:709-712`, Proposition 24)

- **Compiled statement**: For a Riordan array $M = (g(x), f(x))$, the Hessenberg matrix $M \cdot (\Sigma \cdot M \cdot \Sigma^T)^{-1}$ is stated to be the production matrix of
  $$Q^{-1} = \left(\frac{1}{1-x}\frac{g}{1-f}, \frac{1}{1-x}\frac{f}{1-f}\right)^{-1}.$$
- **Discrepancy**: Even under all standing hypotheses ($g_0 = 1$, $f_1 = 1$, integer entries), the $(0, 1)$ entry of $M \cdot (\Sigma \cdot M \cdot \Sigma^T)^{-1} = \Sigma^{-1} - P_{M^{-1}} \cdot \Sigma^{-1}$ is $-1$, whereas the $(0, 1)$ entry of the production matrix $P_{Q^{-1}}$ of any proper Riordan array $Q^{-1}$ with linear $f$-coefficient $1$ is $+1$. More generally, $M \cdot (\Sigma \cdot M \cdot \Sigma^T)^{-1}$ equals the *negated* production matrix $-P_{Q^{-1}}$, which is the genuine production matrix of $(Q \cdot (1, -x))^{-1}$ (right-multiplying $Q$ by the parity Riordan array $(1, -x)$ negates its $f$-component and hence negates $P_{Q^{-1}}$). Note also that the sketch at `main.tex:718` writes $1, r-2, -r+s+1, t-s, \dots$ for the $A$-sequence of $Q^{-1}$, which is the negation of the column entries $-1, 2-r, r-s-1, s-t, \dots$ appearing in the explicit matrix at `main.tex:700-706`.
- **Lean disproofs** (`Papers/arxiv_2108_13537/ProductionMatrix.lean`):
  - `Papers.arxiv_2108_13537.erratum2_prodMatrix_prop_disproof` and `erratum2_not_forall_prodMatrix_prop`: prove that for `D = RiordanArray.pascal ℤ` (normalized with `f₁ = 1`), the $(0, 1)$ entry of the four-fold product is `-1` (both in the infinite product and in the `6 × 6` truncation) whereas `prodMatrix ((prodArrayD D)⁻¹) 0 1 = 1`.
- **Repaired results** (`Papers/arxiv_2108_13537/ProductionMatrix.lean`): `prodMatrix_repaired` proves `M · (Σ · M · Σᵀ)⁻¹ = Σ⁻¹ - P_{M⁻¹} · Σ⁻¹ = -prodMatrix ((prodArrayD D)⁻¹) = prodMatrix ((prodArrayD D * parityArray R)⁻¹)` for every Riordan array over any commutative ring.

### 3. Column `0` Generating Function of $P_{M^{-1}}$ (`main.tex:657`, Prose)

- **Compiled statement**: In Section 5 (`main.tex:657`), the prose states that the first column of $P_{M^{-1}}$ has generating function $\frac{1}{f(x)}\left(1 - \frac{1}{g(x)}\right)$.
- **Discrepancy**: For a normalized Riordan array $M = (g(x), f(x))$ ($g_0 = 1$), substituting $x \mapsto f(x)$ into $g_{M^{-1}}(x) (1 - x Z_{M^{-1}}(f_{M^{-1}}(x))) = 1$ gives $(1/g(x))(1 - f(x) Z_{M^{-1}}(x)) = 1$, hence $Z_{M^{-1}}(x) = \frac{1 - g(x)}{f(x)}$ (more generally $\frac{1 - g(x)/g_0}{f(x)}$), rather than $\frac{1 - 1/g(x)}{f(x)}$. The paper's own worked example at `main.tex:658-668` has column $0$ equal to $-3, 0, 6, 18, 42, 90, \dots = 3 \cdot 2^n - 6$, which corresponds to $\frac{1 - g(x)}{f(x)}$.
- **Lean disproof & repairs** (`Papers/arxiv_2108_13537/ProductionMatrix.lean`): `erratum_prodMatrixInv_col0_prose_disproof` refutes `(1 - g⁻¹)/f` on `RiordanArray.pascal ℤ`, while `shift_f_mul_mk_prodMatrixInv_col_zero`, `_field`, and `_of_isNormalized` establish the exact formula.

### 4. Sign Typo in $A^2$ Display (`main.tex:1006`)

- **Compiled statement**: Immediately before Proposition 26 at `main.tex:1007`, line 1006 displays
  $$A^2 = \left(\frac{1+x}{(1-x)(1-2x)}, \frac{x}{1+2x}\right).$$
- **Discrepancy**: Both the immediately following Proposition 26 (`main.tex:1007`) and the factorization $B^{-1}\left(\frac{1}{1-2x}, x\right)B^{-1}$ (`main.tex:1006`) yield $(1 + 2x)$ rather than $(1 - 2x)$ in the denominator of the first component: $\left(\frac{1+x}{(1-x)(1+2x)}, \frac{x}{1+2x}\right)$.
- **Lean witness & proofs** (`Papers/arxiv_2108_13537/Phyllotaxis.lean`): `phyllotaxisA_sq_typo_ne_int` witnesses `(1 + X) * invOneSubX ℤ * invOneSubTwoX ℤ ≠ ((phyllotaxisA ℤ) ^ 2).a`, while `phyllotaxisA_sq` and `phyllotaxisA_sq_eq_inv_pascal_mul` prove the exact `(1 + 2x)` formula.

### 5. Additional Terminology and Finite-Truncation Notes

- **Section 1 naming swap (`main.tex:90, 118, 122`)**: Section 1 momentarily swaps the phrases "row partial sum" (applied to $\sum_{i=0}^n$ at `main.tex:90`) and "column partial sum" (applied to $\sum_{i=0}^k$ at `main.tex:118`), whereas Sections 2–8 consistently define `colPartialSum` ($\Sigma \cdot M$, summing down columns) and `rowPartialSum` ($M \cdot \Sigma^T$, summing across rows). Formalized in `Defs.lean` following Sections 2–8.
- **6 × 6 truncation entry in Section 5 (`main.tex:706`)**: For the infinite Hessenberg product $\Sigma^{-1} - P_{M^{-1}} \cdot \Sigma^{-1}$, the $(5, 5)$ entry is $2 - r$ (matching all rows $1 \le i \le 5$), whereas the $6 \times 6$ truncated difference $\Sigma_6^{-1} - (P_{M^{-1}})_6 \Sigma_6^{-1}$ has $(5, 5)$ entry $1 - r$ due to omitting the $(5, 6)$ entry $1$ of $P_{M^{-1}}$. Both identities are verified in `fourFoldProd_submatrix_entries` (`ProductionMatrix.lean`).
- **6 × 6 display vs. $H_1$ in Section 7 (`main.tex:776-785, 813`)**: The displayed $6 \times 6$ matrix at `main.tex:776-785` is the finite truncation inverse `rowPartialSumFinInv (pascal ℤ) 5` (with last row `(-1, 5, -10, 10, -5, 1)`), whose first five rows agree with the infinite Hessenberg matrix `H₁ = rowPartialSumH (pascal ℤ)` (`(-2, 11, -25, 30, -20, 7)` in row $5$) and already generate rows $0..5$ of `A049444`, while the general production identity (`genStirlingFirstArray_ltMul_rowPartialSumH`) and characteristic-polynomial identity (`det_rowPartialSumH_pascal_sub_X_smul_one`, `charpoly_rowPartialSumH_pascal`) use `rowPartialSumH`.
