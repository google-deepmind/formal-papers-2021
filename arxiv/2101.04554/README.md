# Formalization of `arXiv:2101.04554v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dongfang Li, Hongyu Qin, and Jiwei Zhang, *Sharp pointwise-in-time error
estimate of L1 scheme for nonlinear subdiffusion equations* (`arXiv:2101.04554v1`).

## Scope & Verification

All theorems, lemmas, and corollaries in this formalization are proved in Lean 4 using only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
external megatheorems. All declarations live in `namespace Papers.arxiv_2101_04554` and reuse
canonical upstream definitions `MeasureTheory.caputoDeriv`, `NumericalAnalysis.caputoL1Weight`,
`NumericalAnalysis.caputoL1Diff`, `NumericalAnalysis.caputoL1Residual`, and `Real.mittagLeffler`.

## Module Map

- `Papers/arxiv_2101_04554.lean` — Umbrella module re-exporting all submodules.
- `Papers/arxiv_2101_04554/Defs.lean` — Core definitions: L1 coefficients `l1Coeff`, discrete
  complementary convolutions `compConv`, convolution matrix `convMatrix`, power vectors `powerVec`,
  box domain `boxDomain`, spatial Laplacian `spatialLaplacian`, interior grid `InteriorGrid`,
  central finite difference Laplacian `discreteLaplacian`, `IsSubdiffusionSolution`, and
  `IsFullyDiscreteSolution`.
- `Papers/arxiv_2101_04554/TruncationError.lean` — Sharp pointwise-in-time L1 truncation error
  (`lemma_2_1_lt_one`, `lemma_2_1_gt_one`, `lemma_2_1`) and spatial $O(h^2)$ central difference
  truncation error (`central_diff_error_1d`, `spatial_truncation_error`).
- `Papers/arxiv_2101_04554/ComplementaryConvolution.lean` — Properties of the discrete
  complementary convolution sequence `compConv` (Lemma 3.1: `lemma_3_1_i`, `lemma_3_1_ii`,
  `lemma_3_1_iii` via log-convexity of $a_k$, Kaluza's lemma, and a concave test function) and
  weighted kernel-sum estimates (Lemma 3.2: `lemma_3_2_lt_one`, `lemma_3_2_gt_one`,
  `sum_compConv_mul_rpow_Ico_le`).
- `Papers/arxiv_2101_04554/FractionalGronwall.lean` — Nilpotency and power bounds for the
  convolution matrix $J$ (Lemma 3.3: `lemma_3_3_i`, counterexample `lemma_3_3_ii_literal_false`,
  repaired `lemma_3_3_ii_repaired`, `lemma_3_3_iii`, `lemma_3_3_iv`, `lemma_3_3_v`, `lemma_3_3_vi`,
  `lemma_3_3_vi_literal`) and the refined discrete fractional Grönwall inequality (`lemma_2_2`).
- `Papers/arxiv_2101_04554/MainTheorem.lean` — Existence and uniqueness of the fully discrete
  scheme via Banach contraction (`exists_unique_fullyDiscreteSolution`), discrete maximum principle
  error inequality (`caputoL1Diff_error_norm_le`), sharp pointwise-in-time $\ell^\infty$ error
  estimates (`theorem_2_1_lt_one`, `theorem_2_1_gt_one`, `theorem_2_1`), Remark 2.2 corollaries
  (`remark_2_2_near_zero`, `remark_2_2_away_from_zero`, `remark_2_2_global_max`), and explicit
  non-vacuity witnesses (`nonvacuity_stationary_sine`, `theorem_2_1_nonvacuous_instantiation`).

## Formalization Notes

Source paper: Dongfang Li, Hongyu Qin, and Jiwei Zhang, *Sharp pointwise-in-time error estimate of
L1 scheme for nonlinear subdiffusion equations*, `arXiv:2101.04554v1` (`main.tex`).

### 1. Pointwise regularity in `IsSubdiffusionSolution` (Eq. (1.4), Lemma 2.1, and Theorem 2.1)

Eq. (1.4) of `main.tex` writes the temporal singularity hypothesis with an $L^2(\Omega)$ spatial
norm, whereas the paper's proof of Lemma 2.1 (`main.tex:474-534`) and the maximum-norm analysis of
Theorem 2.1 (`main.tex:342-394`) rely on pointwise-in-$x$ temporal derivative bounds
$|\partial_t^m u(x, t)| \le C_t t^{\sigma - m}$ ($m = 1, 2$) with
$u(x, \cdot) \in C([0, T]) \cap C^2((0, T])$ and uniform spatial $C^4(\overline{\Omega})$ bounds
$|\partial_{x_j}^4 u(x, t)| \le C_x$ needed for the spatial truncation error $R^n = O(h^2)$.
`IsSubdiffusionSolution` formalizes these exact regularity hypotheses, and `lemma_2_1_gt_one`
covers the full range $1 < \sigma \le 2$ (matching eq. (1.4) and Theorem 2.1).

### 2. Non-negativity of $\eta$ and explicit finite horizon in Lemma 2.2 (`lemma_2_2`)

Lemma 2.2 (`main.tex:317`) states $\mu_1, \mu_2 \ge 0$ without explicitly stating $\eta \ge 0$,
and leaves the standing finite time horizon $N\tau \le T$ implicit. Non-negativity of $\eta$ is
required for the conclusion: for instance, at $N = 1$, $y_0 = 1$, $y_1 = 0$, choosing
$\eta = -1 / (\Gamma(2 - \alpha)\tau^\alpha) < 0$ satisfies eq. (2.6) while making the right-hand
side of eq. (2.7) non-positive (so the bound cannot hold for any $C > 0$). `lemma_2_2` makes
$0 \le \eta$ and the finite horizon $N\tau \le T$ explicit, and proves the estimate for
$\tau \le \tau_*$ (slightly generalizing the literal $\tau < \tau_*$).

### 3. Bounded initial step window in Remark 2.2, eq. (2.13) (`remark_2_2_near_zero`)

In Remark 2.2, eq. (2.13) writes $\max_{1 \le n \le N} \|u^n - U^n\|_\infty \lesssim \tau^\sigma + \tau^\alpha h^2$
"when $t_n \to 0$". Taken literally over all $1 \le n \le N$, the spatial term at $n = N$
($t_N = T$) scales as $O(h^2)$ rather than $O(\tau^\alpha h^2)$. `remark_2_2_near_zero` formalizes
the intended near-zero regime by restricting the maximum to a bounded initial step window
$1 \le n \le \min(K, N)$ (so $t_n \le K\tau \to 0$ as $\tau \to 0$). The companion bounds
`remark_2_2_away_from_zero` (eq. (2.14)) and `remark_2_2_global_max` (eq. (2.15)) match the source
verbatim.

### 4. Index convention in Lemma 3.1(i) (`lemma_3_1_i`, `compConv_le_rpow`)

The strict inequality $p_n < (n + 1)^{\alpha - 1}$ in Lemma 3.1(i) fails at $n = 0$ where
$p_0 = 1 = 1^{\alpha - 1}$; `lemma_3_1_i` clarifies $n \ge 1$ (consistent with the side condition
$1 \le k \le n$ in `main.tex:554`), while `compConv_le_rpow` proves the non-strict bound
$p_n \le (n + 1)^{\alpha - 1}$ for all $n \ge 0$.

### 5. Lemma 3.2 ($\gamma > 1$, eq. (3.9), `lemma_3_2_gt_one`)

For $\gamma > 1$, the common prefactor $1 / \Gamma(1 - \gamma)$ in eq. (3.9) vanishes at integer
poles $\gamma = 2, 3, \dots$ and is negative on $(1, 2) \cup (3, 4) \cup \dots$.
`lemma_3_2_gt_one` cancels this prefactor and proves the un-divided sum bound
$\sum_{j=1}^n p_{n-j} j^{-\gamma} \le C n^{\alpha - 1}$, matching the authors' proof at
`main.tex:578-582`. For $\gamma < 1$, `lemma_3_2_lt_one` matches eq. (3.9) verbatim.

### 6. Missing $\Gamma(\alpha)^m$ factor in Lemma 3.3(ii) (`main.tex:611-615`)

- **Compiled claim**: Lemma 3.3(ii) (`main.tex:611-615`, `arXiv:2101.04554v1`) asserts that for
  $0 < \alpha < 1$, $\sigma_2 < 1$, $\lambda > 0$, $\tau > 0$, and every $m \ge 0$,
  $$J^m Z_2 \le \frac{\Gamma(1 - \sigma_2)\,(2 \Gamma(2 - \alpha) \lambda \tau^\alpha)^m}
    {\Gamma(1 - \sigma_2 + m \alpha)}
    \bigl(n^{m\alpha - \sigma_2}, (n - 1)^{m\alpha - \sigma_2}, \dots,
      1^{m\alpha - \sigma_2}\bigr)^T.$$
- **Note**: In the inductive step (`main.tex:641-651`), applying the
  Beta-function integral bound $B(1 - \gamma, \alpha) = \frac{\Gamma(1 - \gamma)\Gamma(\alpha)}
  {\Gamma(1 - \gamma + \alpha)}$ introduces a factor $\Gamma(\alpha)$ at each power of $J$. For
  $0 < \alpha < 1$ we have $\Gamma(\alpha) > 1$ (and $\Gamma(2 - \alpha) < 1$), so dropping
  $\Gamma(\alpha)^m$ makes the literal bound false even at $m = 1$ and $\sigma_2 = 0$: the first
  entry of $J Z_3$ requires $\sum_{k=1}^{n-1} p_k \le n^\alpha / \Gamma(1 + \alpha)$ for all
  $n \ge 1$, contradicting the asymptotic growth
  $\sum_{k=0}^{n-1} p_k \sim n^\alpha / (\Gamma(2 - \alpha)\Gamma(1 + \alpha))$ because
  $\Gamma(2 - \alpha) < 1$.
- **Formal disproof (standard Lean axioms)**:
  `Papers.arxiv_2101_04554.lemma_3_3_ii_literal_false` proves that for every $0 < \alpha < 1$,
  $\lambda > 0$, and $\tau > 0$, there exists $n \ge 1$ for which the literal inequality of
  Lemma 3.3(ii) fails at $m = 1$ and $\sigma_2 = 0$.
- **Adjusted formulation and downstream impact**:
  `Papers.arxiv_2101_04554.lemma_3_3_ii_repaired` proves the exact bound restoring the missing
  factor $\Gamma(\alpha)^m$:
  $$(J^m Z_2)_r \le \frac{\Gamma(1 - \sigma_2)\,
    (2 \Gamma(2 - \alpha) \Gamma(\alpha) \lambda \tau^\alpha)^m}
    {\Gamma(1 - \sigma_2 + m \alpha)} (n - r)^{m\alpha - \sigma_2}.$$
  On any bounded time horizon $n \tau \le T$, the extra factor $\Gamma(\alpha)$ in the
  Mittag-Leffler argument is absorbed into the hidden constant of `≲`, so all downstream results
  — Lemma 3.3(iii)–(vi) (`lemma_3_3_iii`, `lemma_3_3_iv`, `lemma_3_3_v`, `lemma_3_3_vi`,
  `lemma_3_3_vi_literal`), Lemma 2.2 (`lemma_2_2`), Theorem 2.1 (`theorem_2_1`), and Remark 2.2
  (`remark_2_2_near_zero`, `remark_2_2_away_from_zero`, `remark_2_2_global_max`) — hold in full.

### 7. Scope of informal remarks and numerical experiments

Remark 2.1, Remarks 2.3–2.7 (informal discussion of Newton linearization, $C^1$ local Lipschitz
relaxation, and literature comparisons), Section 4 (numerical tables for Examples 1–2), and
Section 5 (conclusions) contain no formal proofs and are out of scope; the three quantitative
bounds of Remark 2.2 (eqs. (2.13)–(2.15)) are proved as corollaries of Theorem 2.1.

## Source & Attribution

- **Title**: *Sharp pointwise-in-time error estimate of L1 scheme for nonlinear subdiffusion equations*
- **Author(s)**: Dongfang Li, Hongyu Qin, Jiwei Zhang
- **Copyright**: Copyright © 2021 Dongfang Li, Hongyu Qin, Jiwei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.04554v1 (`arXiv:2101.04554v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
