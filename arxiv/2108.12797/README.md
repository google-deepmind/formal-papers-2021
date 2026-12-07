# Lattice Paths with Infinitely Many Down Steps — The Negative Boundary Model (`arXiv:2108.12797v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Helmut Prodinger**, *"Lattice paths with infinitely many down steps -- the
negative boundary model"*, `arXiv:2108.12797v1` (2021).

## Formalization Notes

The notes below record minor typographical discrepancies observed in displayed formulas of the
compiled source `main.tex` for **Helmut Prodinger**, *"Lattice paths
with infinitely many down steps -- the negative boundary model"*, `arXiv:2108.12797v1` (2021). Each
numbered item cites the exact location in `arXiv:2108.12797v1`, explains the discrepancy, points to
a compiling counterexample in Lean 4 on genuine mathematical carriers satisfying all standing and
local hypotheses, and gives the corresponding amended theorem.

---

### 1. Unshifted Denominator Factors in the Factored Kernel Display (`Section 2`, line 137)

* **Source location**: `main.tex` (`arXiv:2108.12797v1`), Section 2,
  lines 135–138:
  $$F(z, u) = \frac{\frac{u^t(1 - u) + z F(z, 1)}{u - r_2}}{z(u - r_1)}.$$
* **Note**: On line 124, the kernel polynomial $z - z u + z u^2 + 1 - u$ is factored around
  $u = 1$ as $z(u - 1 - r_1)(u - 1 - r_2)$, and lines 130, 145, and 149 work with the shifted
  factors $u - 1 - r_2$ and $z(u - 1 - r_1)$. In the intermediate display on line 137, the $-1$
  shifts are omitted in both denominator factors ($u - r_2$ and $z(u - r_1)$ in place of
  $u - 1 - r_2$ and $z(u - 1 - r_1)$).
* **Compiling counterexample**:
  * `Papers.arxiv_2108_12797.deutschKernel_printed_denom_counterexample`
    (`Papers/arxiv_2108_12797/KernelMethod.lean`): at $t = 0$, $v = 1/2 \in \mathbb{R}$,
    $z = v / (1 + v + v^2) = 2/7 \in (0, 1/3]$, $r_1 = \mathrm{deutschKernelRoot}_1(z) = 2$,
    $r_2 = \mathrm{deutschKernelRoot}_2(z) = 1/2$, and $u = 0$ (with $z F(z, 1) = r_2$ and all
    printed and shifted denominators nonzero), the printed expression evaluates to $21/4$, whereas
    $F(2/7, 0) = f_0(2/7) = 7/6$.
  * `Papers.arxiv_2108_12797.deutschKernel_printed_denom_laurent_ne`
    (`Papers/arxiv_2108_12797/KernelMethod.lean`): formal series disproof in
    `LaurentSeries (LaurentSeries ℚ)` at $t = 0$.
* **Formalized statement**: `Papers.arxiv_2108_12797.deutschKernel_div_eq`
  (`Papers/arxiv_2108_12797/KernelMethod.lean`), proving
  $$\frac{\frac{u^t(1 - u) + z F_1}{u - 1 - r_2}}{z(u - 1 - r_1)}
    = \frac{u^t(1 - u) + z F_1}{z - z u + z u^2 + 1 - u}$$
  whenever $z(u - 1 - r_1)(u - 1 - r_2) = z - z u + z u^2 + 1 - u$ and $z$, $u - 1 - r_1$,
  $u - 1 - r_2$ are nonzero.

---

### 2. Omitted $u^k$ Factor in the Polynomial Quotient Display (`Section 2`, line 145)

* **Source location**: `main.tex` (`arXiv:2108.12797v1`), Section 2,
  lines 144–146:
  $$\frac{u^t(1 - u) + v(1 + v)^t}{u - 1 - v} = -v \sum_{k=0}^{t-1} (1 + v)^{t - 1 - k} - u^t.$$
* **Note**: Inside the finite sum on the right-hand side, the power $u^k$ is omitted in
  print; the subsequent display on line 153 restores $u^k$, writing
  $v \sum_{k=0}^{t-1} (1 + v)^{t - 1 - k} u^k + u^t$.
* **Compiling counterexample**:
  * `Papers.arxiv_2108_12797.deutschKernel_num_printed_counterexample`
    (`Papers/arxiv_2108_12797/KernelMethod.lean`): at $t = 2$, $u = 0 \in \mathbb{Q}$, and
    $v = 1 \in \mathbb{Q}$ (with $u - 1 - v = -2 \ne 0$), the left-hand side equals $-2$ while the
    printed right-hand side without $u^k$ evaluates to $-3$.
  * `Papers.arxiv_2108_12797.deutschKernel_num_printed_poly_ne`
    (`Papers/arxiv_2108_12797/KernelMethod.lean`): polynomial disproof in `Polynomial ℚ` at
    $t = 2$, $v = 1$.
* **Formalized statement**: `Papers.arxiv_2108_12797.deutschKernel_num_factor` (division-free over any
  commutative ring) and `Papers.arxiv_2108_12797.deutschKernel_num_div` (over any field when
  $u - 1 - v \ne 0$) in `Papers/arxiv_2108_12797/KernelMethod.lean`:
  $$\frac{u^t(1 - u) + v(1 + v)^t}{u - 1 - v}
    = -v \sum_{k=0}^{t-1} (1 + v)^{t - 1 - k} u^k - u^t.$$

---

### 3. Sign of $i$ in the $(1 + v)$ Exponent for Negative Target Heights (`Section 3`, Second Main Theorem, line 325)

* **Source location**: `main.tex` (`arXiv:2108.12797v1`), Section 3,
  lines 322–327 (second numbered `theorem` environment, case $i < 0$):
  $$\frac{(1 + v)^{i - 2}(1 - v^{i + t + 1}) v (1 - v^{h + 1})(1 + v + v^2)}{(1 - v)(1 - v^{h + t + 3})},
    \quad \text{for } i < 0.$$
* **Note**: The negative-boundary strip model on $[-t, h]$ starting at $(0, 0)$ and ending
  at $(n, i)$ is obtained from the nonnegative strip $[0, m - 1]$ starting at $(0, t)$ and ending
  at $(n, j)$ by the vertical shift $m = h + t + 1$ and $i = j - t$ (line 319). Substituting
  $j = i + t$ into the $j < t$ factor $(1 + v)^{t - j - 2}$ of the first theorem (line 310) gives
  $t - j - 2 = -i - 2$, whereas line 325 prints the exponent as $i - 2$.
* **Compiling counterexample**:
  * `Papers.arxiv_2108_12797.deutschNegStripGF_printed_lt_zero_counterexample`
    (`Papers/arxiv_2108_12797/StripGeneratingFunctions.lean`): for $t = 1$, $h = 0$, and $i = -1$
    (satisfying $-t \le i \le h$ and $i < 0$), the substituted generating function
    `(deutschNegStripGF ℚ 1 0 (-1)).subst (deutschSubstSeries ℚ)` coerced into `LaurentSeries ℚ`
    differs from the printed expression with $(1 + v)^{i - 2} = (1 + v)^{-3}$ (their $v^2$
    coefficients are $-1$ and $-3$, respectively, corresponding to `deutschNegStripCount 1 0 (-1) 2 = 0`
    and `deutschNegStripCount 1 0 (-1) 3 = 1`).
* **Formalized statement**: `Papers.arxiv_2108_12797.subst_deutschNegStripGF_lt_zero_units` and
  `Papers.arxiv_2108_12797.coe_subst_deutschNegStripGF_lt_zero`
  (`Papers/arxiv_2108_12797/StripGeneratingFunctions.lean`), proving for all $t, h \in \mathbb{N}$
  and $i \in \mathbb{Z}$ with $-t \le i \le h$ and $i < 0$ that under $z = v / (1 + v + v^2)$ the
  generating function equals
  $$\frac{(1 + v)^{-i - 2}(1 - v^{i + t + 1}) v (1 - v^{h + 1})(1 + v + v^2)}{(1 - v)(1 - v^{h + t + 3})}.$$

---

### Typographical Notation Note

* **`Section 3`, line 217**: In the three-term recurrence
  $(1 + v + v^2)^2 m_{n+2} - (1 + v + v^2)(1 + v)^2 D_{m+1} + v(1 + v)^2 D_m = 0$ for the $m \times m$
  strip determinant $D_m$, the symbol $m_{n+2}$ is a typographical slip for $D_{m+2}$; it is
  formalized directly as `(deutschStripMatrix (m + 2) z).det` in
  `Papers.arxiv_2108_12797.det_deutschStripMatrix_rec_param` (`Papers/arxiv_2108_12797/StripMatrix.lean`).

## Source & Attribution

* **Title**: *Lattice paths with infinitely many down steps -- the negative boundary model*
* **Author**: Helmut Prodinger (Mathematics Department, Stellenbosch University)
* **Source**: `arXiv:2108.12797v1` (29 August 2021), <https://arxiv.org/abs/2108.12797>
* **Copyright**: Copyright © 2021 Helmut Prodinger (retained from the original preprint under its
  source license)
* **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: The original paper is licensed as-is without warranties of any kind
  pursuant to Section 5 of `CC BY 4.0` (<https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Adaptation / Modification Notice**: The Lean 4 modules in `Papers/arxiv_2108_12797/` and the
  accompanying documentation file `README.md` constitute an AI-generated formalization adapted and
  translated into Lean 4 from `arXiv:2108.12797v1` (with formalization code licensed under
  Apache-2.0).
* **Non-Endorsement Notice**: Nothing in this formalization implies any endorsement by, or
  affiliation with, the original author.

## Scope

Every combinatorial construction, linear-algebraic identity, formal power-series generating
function, boundary-removal limit, and theorem of the compiled paper `arXiv:2108.12797v1` is
formalized under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound` only). No
custom axioms, open-conjecture hypotheses, or unproved assumptions are used. Three minor
typographical discrepancies in displayed equations of `arXiv:2108.12797v1` (lines 137, 145, and
325, along with the symbol slip $m_{n+2}$ for $D_{m+2}$ on line 217) are documented with compiling
counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2108_12797`:

| Source section (`arXiv:2108.12797v1`) | Lean 4 module | Principal formalized results |
|:--- |:--- |:--- |
| **Section 1** — Introduction (lines 74–98) | `Papers/arxiv_2108_12797/DeutschPaths.lean` | `DeutschPath` (steps $(1, s_i)$ with $s_i \le 1$, $s_i \ne 0$), `DeutschPath.shift` (vertical translation), `RevDeutschPath` and `DeutschPath.reverseEquiv` (right-to-left path reversal), finite sets and step recurrences for nonnegative half-plane paths (`deutschNonnegCount`), strip paths in $[0, m - 1]$ (`deutschStripCount`), and negative-boundary strip paths in $[-t, h]$ (`deutschNegStripCount`, `deutschNegStripCount_eq_deutschStripCount`). |
| **Sections 2 & 3** — Formal substitution $z = \frac{v}{1 + v + v^2}$ | `Papers/arxiv_2108_12797/PowerSeriesParam.lean` | Canonical units in `PowerSeries R` (`oneAddXUnit`, `oneSubXUnit`, `trinomXUnit`, `oneSubXPowUnit`), the substitution series `deutschSubstSeries R` with `hasSubst_deutschSubstSeries` and `deutschSubst_injective`, `PowerSeries.WithPiTopology` stabilization limits, coercion bridges into `LaurentSeries K`, and the univariate generating functions `deutschNonnegGF`, `deutschStripGF`, and `deutschNegStripGF`. |
| **Section 2** — Generating functions and the kernel method (lines 103–168) | `Papers/arxiv_2108_12797/KernelMethod.lean` | Reversed-path count identity at $j = 0$ (`deutschNonnegCount_zero_eq_ncard_revDeutschPath`), univariate recursion (`deutschNonnegGF_eq_rec`, `deutschNonnegGF_eq_tsum`), bivariate generating functions (`deutschBivarGF`, `deutschBivarSeries`) and total generating function (`deutschTotalNonnegGF`) with functional kernel equations (`deutschBivarGF_kernel_eq`, `deutschBivarSeries_kernel_eq`, `coe_deutschBivarSeries_eq_div`), real radical roots `deutschKernelRoot₁` and `deutschKernelRoot₂` on $(0, 1/3]$ (`deutschKernel_factorization_real`, `deutschKernelRoot₁_param`, `deutschKernelRoot₂_param`), formal kernel cancellation $z F(z, 1) = (1 + v)^t v$ (`deutschSubstSeries_mul_subst_deutschTotalNonnegGF`), repaired rational/polynomial identities (`deutschKernel_div_eq`, `deutschKernel_num_div`, `deutschKernel_inv_factor`), $[u^j] F(z, u)$ convolution formula (`subst_deutschNonnegGF_eq_conv_units`, `coe_subst_deutschNonnegGF_eq_conv_div`), and special cases $t = 0$ and $j = 0, t \ge 1$. |
| **Section 3** — Strip linear system and Cramer determinants (lines 169–280) | `Papers/arxiv_2108_12797/StripMatrix.lean` | $m \times m$ strip matrix `deutschStripMatrix m z`, unitriangular row-difference tridiagonalization (`stripRowDiff`, `deutschTridiagMatrix`), determinant recurrence and closed forms for $D_m$ (`det_deutschStripMatrix_add_two`, `det_deutschStripMatrix_rec_param`, `det_deutschStripMatrix_units`, `det_deutschStripMatrix_div`), explicit unique solution (`deutschStripSolUnits`, `deutschStripSolDiv`), and Cramer determinants $D(m; t, j)$ for $j < t$ and $j \ge t$ (`det_updateCol_deutschStripMatrix_div_lt`, `det_updateCol_deutschStripMatrix_div_ge`). |
| **Section 3** — Strip generating functions, limits, and negative-boundary model (lines 171–211, 266–334) | `Papers/arxiv_2108_12797/StripGeneratingFunctions.lean` | Proof that `deutschStripGF` satisfies the strip matrix system (`deutschStripMatrix_mulVec_deutschStripGF`), rational closed forms on $[0, m - 1]$ (`coe_subst_deutschStripGF_lt`, `coe_subst_deutschStripGF_ge`, `coe_subst_deutschStripGF_eq_cramer_div`), $m \to \infty$ upper-boundary removal limit and simplified half-plane formulas (`coe_subst_deutschNonnegGF_lt`, `coe_subst_deutschNonnegGF_ge`, `tendsto_subst_deutschStripGF_atTop`), repaired negative-boundary strip generating functions on $[-t, h]$ (`coe_subst_deutschNegStripGF_lt_zero`, `coe_subst_deutschNegStripGF_ge_zero`), and $h \to \infty$, $t \to \infty$, and $(t, h) \to \infty$ unconstrained walk limits (`deutschWalkGF`, `coe_subst_deutschWalkGF_lt_zero`, `coe_subst_deutschWalkGF_ge_zero`). |

## Highlights of Main Theorems

1. **Bounded strip $[0, m - 1]$ (`Section 3`, first main theorem)**: For $0 \le t < m$ and
   $0 \le j < m$, substituting $z = v / (1 + v + v^2)$ (`deutschSubstSeries K`) into
   `deutschStripGF K m t j` over any field `K` gives inside `LaurentSeries K`:
   * `Papers.arxiv_2108_12797.coe_subst_deutschStripGF_lt` ($j < t$):
     $$\frac{(1 + v)^{t - j - 2}(1 - v^{j + 1}) v (1 - v^{m - t})(1 + v + v^2)}{(1 - v)(1 - v^{m + 2})},$$
   * `Papers.arxiv_2108_12797.coe_subst_deutschStripGF_ge` ($t \le j < m$):
     $$\frac{v^{j - t}(1 - v^{t + 2})(1 - v^{1 + m - j})(1 + v + v^2)}{(1 - v)(1 + v)^{j - t + 2}(1 - v^{m + 2})}.$$
2. **Negative-boundary strip $[-t, h]$ (`Section 3`, second main theorem, repaired for $i < 0$)**:
   For $t, h \in \mathbb{N}$ and $-t \le i \le h$, substituting $z = v / (1 + v + v^2)$ into
   `deutschNegStripGF K t h i` gives inside `LaurentSeries K`:
   * `Papers.arxiv_2108_12797.coe_subst_deutschNegStripGF_lt_zero` ($i < 0$, with amended exponent $-i - 2$):
     $$\frac{(1 + v)^{-i - 2}(1 - v^{i + t + 1}) v (1 - v^{h + 1})(1 + v + v^2)}{(1 - v)(1 - v^{h + t + 3})},$$
   * `Papers.arxiv_2108_12797.coe_subst_deutschNegStripGF_ge_zero` ($i \ge 0$):
     $$\frac{v^i (1 - v^{t + 2})(1 - v^{2 - i + h})(1 + v + v^2)}{(1 - v)(1 + v)^{i + 2}(1 - v^{h + t + 3})}.$$
