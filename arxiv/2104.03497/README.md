# Limiting Weak-Type Behaviors and Best Constants for Strong Maximal Operators (`arXiv:2104.03497v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, intermediate lemma, and theorem in Moyan Qin, Huoxiong
Wu, and Qingying Xue, *"The limiting weak type behaviors and The lower bound for a new weak
$L\log L$ type norm of strong maximal operators"* (`arXiv:2104.03497v1`,
`QWX-210408-2.tex`).

## Source & Attribution

- **Title**: *The limiting weak type behaviors and The lower bound for a new weak $L\log L$ type norm of strong maximal operators*
- **Author(s)**: Moyan Qin, Huoxiong Wu, Qingying Xue
- **Copyright**: Copyright © 2021 Moyan Qin, Huoxiong Wu, Qingying Xue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.03497 (`arXiv:2104.03497v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are formally verified with zero `sorry`s under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) using no extra axioms or external theorem postulates. Every
definition and proof uses canonical shared operators and carriers from `PaperLib`
(`MeasureTheory.strongMaximal`, `MeasureTheory.centeredStrongMaximal`,
`MeasureTheory.multilinearStrongMaximal`, `MeasureTheory.jmzPhi`, and the
Jessen–Marcinkiewicz–Zygmund weak-$L(\log^+ L)^{n-1}$ inequality) together with `Mathlib` Lebesgue
integration on `Fin n → ℝ`.

Under the paper's standing Euclidean dimension convention `1 ≤ n`:
- **All `1 ≤ n`**: Lemma 2.1 (`lemma_2_1`), weak-type boundedness and membership in Theorems 1.1
  and 1.2 (`theorem1_memWeakLPhi`, `theorem2_memWeakLPhi`), the $\lambda \to \infty$ vanishing
  limits (`theorem1_part_ii`, `theorem2_part_ii`, `theorem3_eq32`), and the continuous cube
  approximation and level-set sandwich decompositions hold unconditionally for all `1 ≤ n`.
- **Repaired `2 ≤ n` guard and exact `n = 1` behavior (see [Formalization Notes](#formalization-notes))**: the literal
  $\lambda \to 0^+$ formulas and operator-norm lower bounds in **Theorem 1.1(i)**, **Theorem 1.2(i)**,
  **Corollary 1.1**, and **Theorem 3.1 (`eq31`)** differ by a factor of `1 / 2` (and `1 / 4` for
  operator-norm lower bounds) at `n = 1` because $\Phi_1(t) = 2t$ and
  $1 + (\log^+(1/\lambda))^0 = 2$ for `0 < λ < 1`. This formalization proves all literal statements
  under the repaired hypothesis `2 ≤ n`, proves the exact/sharp `n = 1` identities and bounds, and
  commits explicit `n = 1` counterexample theorems under standard Lean axioms.

## Module Architecture

### Paper Modules (`Papers.arxiv_2104_03497`)
- [Defs.lean](Papers/arxiv_2104_03497/Defs.lean): Orlicz profile `phiN`, space `MemLPhi` and modular `lPhiNorm`, weak weight
  `weakLPhiWeight`, weak Orlicz space `MemWeakLPhi` and quasinorm `weakLPhiNorm`, weak endpoint
  bounds `strongMaximal_weak_lPhi_bound` and `centeredStrongMaximal_weak_lPhi_bound`, and operator
  best constants `operatorNormStrongMaximal` and `operatorNormCenteredStrongMaximal`.
- [LevelSetMeasure.lean](Papers/arxiv_2104_03497/LevelSetMeasure.lean): hyperbolic level set `hyperbolicSet`, coefficients
  `hyperbolicCoeff`, volume formula `lemma_2_1`, sign-reflection invariance
  `volume_hyperbolicSet_eq_volume_sign`, and $\lambda \to 0^+$ asymptotic limits.
- [CubeApprox.lean](Papers/arxiv_2104_03497/CubeApprox.lean): tail-cutoff lemma `exists_cube_tail_lt` and continuous cube
  approximation / four-term decomposition `exists_continuous_cube_approx`.
- [LevelSetSandwiches.lean](Papers/arxiv_2104_03497/LevelSetSandwiches.lean): linear and bilinear level-set sandwich
  inclusions (`eq222`, `eq33`) and bilinear error covers (`eq34`, `eq35`, `eq36`).
- [RectangleExtremals.lean](Papers/arxiv_2104_03497/RectangleExtremals.lean): coordinate-box averages `rectAvg`, Claim 1
  (`claim_1_uncentered`), slab-dominating function `slabDomFun`, and Claim 2 (`claim_2`).
- [OrthantAndSlabMeasures.lean](Papers/arxiv_2104_03497/OrthantAndSlabMeasures.lean): sign-reflection symmetries, exact
  orthant formulas on $E'$ (`strongMaximal_f1_on_orthant`, `centeredStrongMaximal_f1_on_orthant`,
  `bilinearStrongMaximal_f1_g1_on_orthant`), exact exterior level-set measures, and boundary-slab
  upper bounds (`eq22s32`, `eq22s33`).
- [LinearMaximal.lean](Papers/arxiv_2104_03497/LinearMaximal.lean): proofs of Theorem 1.1 and Theorem 1.2
  (`theorem1_memWeakLPhi`, `theorem1_part_i`, `theorem1_part_ii`, `theorem2_memWeakLPhi`,
  `theorem2_part_i`, `theorem2_part_ii`), exact `n = 1` limits, and `n = 1` counterexamples.
- [OperatorNormBounds.lean](Papers/arxiv_2104_03497/OperatorNormBounds.lean): $\lambda \to 1^-$ limiting behaviors on the
  Euclidean unit ball `eucBall` and `Metric.ball 0 1`, Corollary 1.1 lower bounds for `2 ≤ n`,
  exact `n = 1` operator-norm formula `operatorNormStrongMaximal_dim_one`, two-sided centered bounds
  `operatorNormCenteredStrongMaximal_dim_one`, and Corollary 1.1 `n = 1` counterexamples.
- [BilinearMaximal.lean](Papers/arxiv_2104_03497/BilinearMaximal.lean): proofs of Theorem 3.1 (`theorem3_eq31`,
  `theorem3_eq31_rpow`, `theorem3_eq32`), exact `n = 1` bilinear limit `theorem3_eq31_dim_one`, and
  `n = 1` counterexample `theorem3_eq31_dim_one_counterexample`.

### Shared Library Dependencies (`PaperLib`)
- `PaperLib.Analysis.StrongMaximal.DyadicGrid`: `IsAxisParallelRect` and `strongMaximal` API.
- `PaperLib.Analysis.StrongMaximal.Centered`: `centeredStrongMaximal`, measurability,
  subadditivity, and comparison `centeredStrongMaximal ≤ strongMaximal ≤ 2^n · centeredStrongMaximal`.
- `PaperLib.Analysis.StrongMaximal.WeakOrlicz`: Jessen–Marcinkiewicz–Zygmund Orlicz profile
  `jmzPhi`, `coordMaximal1D`, `iteratedCoordMaximal`, and `strongMaximal_weak_logPow`.
- `PaperLib.Analysis.StrongMaximal.Multilinear`: `multilinearStrongMaximal`, measurability,
  coordinate-wise subadditivity, and `multilinearStrongMaximal_two_le_mul`.

## Source-to-Lean Correspondence

| Source Item (`QWX-210408-2.tex`) | Lean Declaration(s) in `Papers.arxiv_2104_03497` | Notes |
| :--- | :--- | :--- |
| Definition 1.1 (`L129–132`) | `phiN`, `lPhiNorm`, `MemLPhi`, `weakLPhiWeight`, `weakLPhiNorm`, `MemWeakLPhi` | Exact Orlicz and weak Orlicz spaces |
| Theorem 1.1 (weak type, `L138, 229`) | `strongMaximal_weak_lPhi_bound`, `theorem1_memWeakLPhi` | All `1 ≤ n` |
| Theorem 1.1(i) (`L140`) | `theorem1_part_i` (`2 ≤ n`); `theorem1_part_i_dim_one`, `theorem1_part_i_dim_one_counterexample` (`n = 1`) | Repaired for `2 ≤ n`; see [Formalization Notes](#formalization-notes) |
| Theorem 1.1(ii) (`L141`) | `theorem1_part_ii` | All `1 ≤ n` |
| Theorem 1.2 (weak type, `L149`) | `centeredStrongMaximal_weak_lPhi_bound`, `theorem2_memWeakLPhi` | All `1 ≤ n` |
| Theorem 1.2(i) (`L151`) | `theorem2_part_i` (`2 ≤ n`); `theorem2_part_i_dim_one`, `theorem2_part_i_dim_one_counterexample` (`n = 1`) | Repaired for `2 ≤ n`; see [Formalization Notes](#formalization-notes) |
| Theorem 1.2(ii) (`L152`) | `theorem2_part_ii` | All `1 ≤ n` |
| Corollary 1.1 (`L160–161`) | `corollary1_strongMaximal`, `corollary1_centeredStrongMaximal` (`2 ≤ n`); `operatorNormStrongMaximal_dim_one`, `operatorNormCenteredStrongMaximal_dim_one`, `corollary1_*_dim_one_counterexample` (`n = 1`) | Repaired for `2 ≤ n`; see [Formalization Notes](#formalization-notes) |
| Lemma 2.1 (`L176–180`) | `hyperbolicSet`, `hyperbolicCoeff`, `lemma_2_1` | All `1 ≤ n` |
| Sandwich `(2.3)` (`L270`) | `strongMaximal_levelSet_sdiff_subset`, `strongMaximal_levelSet_subset_union`, `centeredStrongMaximal_levelSet_*` | All `1 ≤ n` |
| Claim 1 (`L303`) | `rectAvg`, `claim_1_uncentered`, `strongMaximal_f1_on_orthant`, `centeredStrongMaximal_f1_on_orthant` | All `1 ≤ n` |
| Claim 2 (`L395`) & Slab Bounds (`L421`) | `slabDomFun`, `claim_2`, `measure_strongMaximal_f1_sdiff_exterior_le`, `measure_centeredStrongMaximal_f1_sdiff_exterior_le` | All `1 ≤ n`; Figure 1 (`E.png`) slab partition |
| Theorem 3.1, `(3.1)` (`L504–505`) | `theorem3_eq31`, `theorem3_eq31_rpow` (`2 ≤ n`); `theorem3_eq31_dim_one`, `theorem3_eq31_dim_one_counterexample` (`n = 1`) | Repaired for `2 ≤ n`; see [Formalization Notes](#formalization-notes) |
| Theorem 3.1, `(3.2)` (`L510`) | `theorem3_eq32` | All `1 ≤ n` |

## Formalization Notes

Formalization notes for the source preprint Moyan Qin, Huoxiong Wu, and Qingying Xue, *"The
limiting weak type behaviors and The lower bound for a new weak $L\log L$ type norm of strong
maximal operators"*, `arXiv:2104.03497v1` (`QWX-210408-2.tex`).

Under the paper's standing Euclidean dimension convention $n \ge 1$ (`1 ≤ n`), all definitions and
all results in the paper are well-posed, and Lemma 2.1, the weak-type membership claims in
Theorems 1.1 and 1.2, Theorem 1.1(ii), Theorem 1.2(ii), and equation `(3.2)` of Theorem 3.1 hold
for all $n \ge 1$. However, the literal `n`-dimensional $\lambda \to 0^+$ limiting statements and operator
lower bounds contain a statement discrepancy at $n = 1$, where the paper's convention
$1 + (\log^+ t)^{1-1} = 1 + (\log^+ t)^0 = 2$ introduces an extra factor of $2$ in both
$\Phi_1(t) = 2t$ and the denominator of the weak weight $\lambda / (1 + (\log^+(1/\lambda))^0) =
\lambda / 2$.

---

### 1. Statement Discrepancies at Dimension $n = 1$

For $n = 1$ and $0 < \lambda < 1$, we have $\log^+(1/\lambda) > 0$, so
$1 + (\log^+(1/\lambda))^{1-1} = 1 + 1 = 2$ without any $0^0$ convention, and
$\Phi_1(|f|) = 2|f|$ (`0^0 = 1`, matching the paper's $n = 1$ check in the proof of Lemma 2.1 at
`QWX-210408-2.tex:183` where $(\log c)^0 = 1$ and $B_{1,1} = 1/0! = 1$). Because the uncentered
one-dimensional maximal operator on compactly supported $f_1 \ge 0$ already satisfies Lemma 2.1
with exterior measure $2 \int f_1 / \lambda - 2(R_\varepsilon + r_\varepsilon)$, multiplying by the
weak weight $\lambda / 2$ cancels the factor of $2$, reducing every $\lambda \to 0^+$ limit by a
factor of $1/2$ and reducing the $L_{\Phi_1} \to L_{\Phi_1}^{1,\infty}$ operator norm by an
additional factor of $1/2$ (for a total factor of $1/4$ relative to the literal $n$-dimensional
formula).

1. **Theorem 1.1(i)** (`QWX-210408-2.tex:140`, `arXiv:2104.03497v1`):
   - **Compiled literal claim**: for all $n \ge 1$ and $f \in L_{\Phi_n}(\mathbb{R}^n)$,
     $$\lim_{\lambda \to 0^+} \frac{\lambda}{1 + (\log^+(1/\lambda))^{n-1}}
       \lvert\{x \in \mathbb{R}^n : \mathcal{M}_n(f)(x) > \lambda\}\rvert
       = \frac{2^n}{(n-1)!} \|f\|_{L^1(\mathbb{R}^n)}.$$
   - **Discrepancy at $n = 1$**: at $n = 1$, the right-hand side evaluates to $2\|f\|_{L^1(\mathbb{R})}$,
     whereas the true limit is $\|f\|_{L^1(\mathbb{R})}$.
   - **Counterexample (`standard Lean axioms`)**:
     `Papers.arxiv_2104_03497.theorem1_part_i_dim_one_counterexample` exhibits
     $f = \mathbf{1}_{[-1, 1]} \in L_{\Phi_1}(\mathbb{R})$ with $\|f\|_{L^1} = 2 > 0$, for which
     the limit equals $2$, refuting the literal value $4$.
   - **Repairs**: `Papers.arxiv_2104_03497.theorem1_part_i` proves the literal formula for all
     `2 ≤ n`, and `Papers.arxiv_2104_03497.theorem1_part_i_dim_one` proves the exact $n = 1$
     limit $\|f\|_{L^1(\mathbb{R})}$.

2. **Theorem 1.2(i)** (`QWX-210408-2.tex:151`, `arXiv:2104.03497v1`):
   - **Compiled literal claim**: for all $n \ge 1$ and $f \in L_{\Phi_n}(\mathbb{R}^n)$,
     $$\lim_{\lambda \to 0^+} \frac{\lambda}{1 + (\log^+(1/\lambda))^{n-1}}
       \lvert\{x \in \mathbb{R}^n : \mathcal{M}_n^c(f)(x) > \lambda\}\rvert
       = \frac{1}{(n-1)!} \|f\|_{L^1(\mathbb{R}^n)}.$$
   - **Discrepancy at $n = 1$**: at $n = 1$, the right-hand side evaluates to $\|f\|_{L^1(\mathbb{R})}$,
     whereas the true limit is $\frac{1}{2}\|f\|_{L^1(\mathbb{R})}$.
   - **Counterexample (`standard Lean axioms`)**:
     `Papers.arxiv_2104_03497.theorem2_part_i_dim_one_counterexample` exhibits
     $f = \mathbf{1}_{[-1, 1]} \in L_{\Phi_1}(\mathbb{R})$ with $\|f\|_{L^1} = 2 > 0$, for which
     the limit equals $1$, refuting the literal value $2$.
   - **Repairs**: `Papers.arxiv_2104_03497.theorem2_part_i` proves the literal formula for all
     `2 ≤ n`, and `Papers.arxiv_2104_03497.theorem2_part_i_dim_one` proves the exact $n = 1$
     limit $\frac{1}{2}\|f\|_{L^1(\mathbb{R})}$.

3. **Corollary 1.1** (`QWX-210408-2.tex:161`, `arXiv:2104.03497v1`):
   - **Compiled literal claim**: for all $n \ge 1$,
     $$\|\mathcal{M}_n\|_{L_{\Phi_n}(\mathbb{R}^n) \to L_{\Phi_n}^{1,\infty}(\mathbb{R}^n)}
       \ge \max\!\left(\frac{2^n}{(n-1)!}, 1\right), \qquad
       \|\mathcal{M}_n^c\|_{L_{\Phi_n}(\mathbb{R}^n) \to L_{\Phi_n}^{1,\infty}(\mathbb{R}^n)} \ge 1.$$
   - **Discrepancy at $n = 1$**: since $\|f\|_{L_{\Phi_1}} = 2\|f\|_{L^1}$ and the 1D
     Hardy–Littlewood weak-$(1,1)$ bound has sharp constant $2$, every $f \in L_{\Phi_1}(\mathbb{R})$
     satisfies $\|\mathcal{M}_1 f\|_{L_{\Phi_1}^{1,\infty}} = \sup_{\lambda > 0} \frac{\lambda}{2}
     |\{\mathcal{M}_1 f > \lambda\}| \le \|f\|_{L^1} = \frac{1}{2}\|f\|_{L_{\Phi_1}}$. Thus
     $\|\mathcal{M}_1\|_{L_{\Phi_1} \to L_{\Phi_1}^{1,\infty}} = \frac{1}{2} < 2$ and
     $\frac{1}{4} \le \|\mathcal{M}_1^c\|_{L_{\Phi_1} \to L_{\Phi_1}^{1,\infty}} \le \frac{1}{2} < 1$.
   - **Counterexamples (`standard Lean axioms`)**:
     `Papers.arxiv_2104_03497.corollary1_strongMaximal_dim_one_counterexample` and
     `Papers.arxiv_2104_03497.corollary1_centeredStrongMaximal_dim_one_counterexample` refute
     both literal inequalities at $n = 1$.
   - **Repairs**: `Papers.arxiv_2104_03497.corollary1_strongMaximal` and
     `Papers.arxiv_2104_03497.corollary1_centeredStrongMaximal` prove both lower bounds for all
     `2 ≤ n`, while `Papers.arxiv_2104_03497.operatorNormStrongMaximal_dim_one` and
     `Papers.arxiv_2104_03497.operatorNormCenteredStrongMaximal_dim_one` establish the exact
     $n = 1$ identity `1 / 2` and the two-sided $n = 1$ bounds `[1 / 4, 1 / 2]`.

4. **Theorem 3.1, equation `(3.1)`** (`QWX-210408-2.tex:504–505`, `arXiv:2104.03497v1`):
   - **Compiled literal claim**: for all $n \ge 1$ and $f, g \in L_{\Phi_n}(\mathbb{R}^n)$,
     $$\lim_{\lambda \to 0^+} \frac{\lambda}{1 + (\log^+(1/\lambda))^{n-1}}
       \lvert\{x \in \mathbb{R}^n : \mathcal{M}_n^{(2)}(f, g)(x) > \lambda^2\}\rvert
       = \frac{2^n}{(n-1)!} \bigl(\|f\|_{L^1(\mathbb{R}^n)} \|g\|_{L^1(\mathbb{R}^n)}\bigr)^{1/2}.$$
   - **Discrepancy at $n = 1$**: at $n = 1$, the right-hand side evaluates to
     $2\bigl(\|f\|_{L^1(\mathbb{R})}\|g\|_{L^1(\mathbb{R})}\bigr)^{1/2}$, whereas the true limit is
     $\bigl(\|f\|_{L^1(\mathbb{R})}\|g\|_{L^1(\mathbb{R})}\bigr)^{1/2}$.
   - **Counterexample (`standard Lean axioms`)**:
     `Papers.arxiv_2104_03497.theorem3_eq31_dim_one_counterexample` exhibits
     $f = g = \mathbf{1}_{[-1, 1]} \in L_{\Phi_1}(\mathbb{R})$ with $\|f\|_{L^1} = \|g\|_{L^1} = 2 > 0$,
     for which the limit equals $2$, refuting the literal value $4$.
   - **Repairs**: `Papers.arxiv_2104_03497.theorem3_eq31` and
     `Papers.arxiv_2104_03497.theorem3_eq31_rpow` prove the literal formula for all `2 ≤ n`, and
     `Papers.arxiv_2104_03497.theorem3_eq31_dim_one` proves the exact $n = 1$ limit
     $(\|f\|_{L^1(\mathbb{R})}\|g\|_{L^1(\mathbb{R})})^{1/2}$.
