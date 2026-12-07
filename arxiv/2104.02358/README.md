# Formalization of *A dynamical argument for a Ramsey property* (`arXiv:2104.02358v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Enhui Shi and Hui Xu, *"A dynamical argument for a Ramsey property"* (`arXiv:2104.02358v3`, `main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Enhui Shi and Hui Xu, *"A dynamical argument for a Ramsey property"*, `arXiv:2104.02358v3` (`main.tex`).

### 1. Finite-Scale Diameter-Covering Inequality (Section 1, line 150)

- **Source claim**: On line 144, $N(\varepsilon)$ is defined as the minimal number of subsets of *diameter* at most $\varepsilon$ needed to cover a compact metric space $(X, d)$ (`Metric.diamCoveringNumber ε (Set.univ : Set X)`). On line 150, $S(\varepsilon)$ is defined as the cardinality of a maximal $\varepsilon$-separated subset of $X$, and the paper states:
  $$N(\varepsilon) \le S(\varepsilon) \le N(\varepsilon / 2).$$
- **Note**: For covering by subsets of *diameter* at most $\varepsilon$ (rather than closed balls of *radius* $\varepsilon$), the lower bound $N(\varepsilon) \le S(\varepsilon)$ does not hold in general, whether "maximal" means inclusion-maximal or maximum cardinality. Given an inclusion-maximal $\varepsilon$-separated subset $E \subseteq X$, the closed balls $\overline{B}(x, \varepsilon)$ ($x \in E$) cover $X$ and each has diameter at most $2\varepsilon$ (which is sharp in general), yielding the corrected two-sided inequality:
  $$N(2\varepsilon) \le |E| \le S(\varepsilon) \le N(\varepsilon / 2).$$
- **Formalized counterexample under all standing paper assumptions**:
  - In `Papers/arxiv_2104_02358/SeparatedPacking.lean`, we endow the infinite-dimensional torus `UnitAddTorus ℕ` ($\dim(\mathbb{T}^{\mathbb{N}}) = \infty$) with the compatible metric `pentagonCounterexampleMetricSpace`,
    $$d(x, y) = \max\bigl(d_{\mathbb{T}}(x_0, y_0),\; \min(1/4,\; d_{\mathrm{SZ}}(x, y))\bigr),$$
    where $d_{\mathrm{SZ}}$ is Shi–Zhou's product metric (`UnitAddTorus.shiZhouNatMetricSpace`), proving that it induces the standard compact infinite-dimensional product topology (`pentagonCounterexampleMetricSpace_toUniformSpace`, `compactSpace_pentagonCounterexample`, `Topology.coveringDim_unitAddTorus_nat`).
  - At $\varepsilon = 7 / 20 > 0$, every $(7/20)$-separated subset injects by its $0$-th coordinate into `UnitAddCircle` with pairwise distances $\ge 7/20 > 1/3$, forcing $S(7/20) = 2$ (`maxSeparatedCard_pentagonCounterexample`), whereas the regular pentagon on the $0$-th coordinate has chord distances $2/5 > 7/20$, preventing any 2-set cover of diameter $\le 7/20$ and giving $N(7/20) = 3$ (`diamCoveringNumber_pentagonCounterexample`).
  - Theorem `Papers.arxiv_2104_02358.pentagonCounterexample_not_diamCoveringNumber_le_maxSeparatedCard` establishes $S(7/20) < N(7/20)$ and $\lvert E \rvert < N(7/20)$ for every inclusion-maximal $(7/20)$-separated set $E \subseteq \mathbb{T}^{\mathbb{N}}$.
- **Adjusted formulation & downstream impact**:
  - Theorems `Papers.arxiv_2104_02358.diamCoveringNumber_two_mul_le_ncard_of_maximal_isSeparatedBy` and `Papers.arxiv_2104_02358.diamCoveringNumber_two_mul_le_maxSeparatedCard_and_le_half` prove $N(2\varepsilon) \le |E| \le S(\varepsilon) \le N(\varepsilon / 2)$ for every compact pseudometric space $(X, d)$ and $\varepsilon > 0$.
  - Equations (1.2) and (1.3) for lower box dimension (`lowerBoxDim_univ_eq_liminf_maxSeparatedCard` and `lowerBoxDim_univ_eq_liminf_maxSeparatedCard_one_div_nat` in `Papers/arxiv_2104_02358/BoxDimension.lean`) remain completely true because replacing $\varepsilon$ by $2\varepsilon$ leaves the logarithmic `liminf` unchanged (`lowerBoxDim_univ_eq_liminf_of_diamCoveringNumber_sandwich`).

### 2. General Greenwood–Gleason Upper Bound (Section 3, line 215)

- **Source claim**: On line 215, the paper recalls Corollary 3 of Greenwood and Gleason, stating that for positive integers $g$ and $k$, the multicolor Ramsey number $R_g(k)$ satisfies $R_g(k) \le g^{gk}$.
- **Note**: For $g = 1$, every $1$-coloring of $K_k$ is monochromatic, so $R_1(k) = k$, which exceeds $1^{1 \cdot k} = 1$ for all $k \ge 2$. Thus the general upper bound $R_g(k) \le g^{gk}$ requires $2 \le g$.
- **Adjusted formulation & downstream impact**:
  - Theorem `Papers.arxiv_2104_02358.symmetricMulticolorRamsey_le_pow` proves $R_g(k) \le g^{gk}$ under the explicit hypothesis $2 \le g$, and `Papers.arxiv_2104_02358.symmetricMulticolorRamsey_one_two` witnesses sharpness ($R_1(2) = 2 > 1^{1 \cdot 2}$).
  - Equation (3.1) itself applies the bound with $g = (2n + 1)^2$ ($n \ge 1$), where $g \ge 9 \ge 2$ holds automatically (`Papers.arxiv_2104_02358.symmetricMulticolorRamsey_sq_odd_rpow_bounds`), so all downstream inequalities in Section 3 are unaffected.

### 3. Super-Exponential Growth from Super-Polynomiality at Logarithmic Scale (Section 3, Eq. (3.4), lines 235–243)

- **Source claim**: On lines 235–243, the paper states that if $q(\log n)$ is a super-polynomial, then for any $A \ge 0$, $\liminf_{n \to \infty} q(n) / A^n = \infty$, arguing via $\liminf_{n \to \infty} q(n) / e^{mn} = \liminf_{n \to \infty} q(\log(e^n)) / (e^n)^m = \infty$.
- **Note**: Two small technical adjustments are needed in a formal proof:
  1. The parameter $A$ must satisfy $A > 0$ rather than $A \ge 0$ so that $A^n \neq 0$.
  2. Since $e^n$ is not an integer for $n \ge 1$, super-polynomiality of the integer-indexed sequence $k \mapsto q(\log k)$ cannot be applied directly at $k = e^n$ without a monotonicity assumption relating $q(n) = q(\log(e^n))$ to integer arguments $k = \lfloor e^n \rfloor$ or $\lceil e^n \rceil$ (or using the discrete hypothesis from Theorem 2.1 on $k \mapsto q(\lfloor \log k \rfloor + 1)$).
- **Adjusted formulation & downstream impact**:
  - In `Papers/arxiv_2104_02358/SuperPolynomial.lean`, we formalize both the discrete version matching Theorem 2.1 (`Papers.arxiv_2104_02358.liminf_div_pow_eq_top_of_isSuperPolynomial_log_floor` and `liminf_abs_div_pow_eq_top_of_isSuperPolynomial_log_floor`, requiring no monotonicity on $q$) and a real-domain version (`Papers.arxiv_2104_02358.liminf_div_pow_eq_top_of_monotoneOn_isSuperPolynomial_log`) for $q : \mathbb{R} \to \mathbb{R}$ assuming `MonotoneOn q (Set.Ici 0)` together with super-polynomiality of $n \mapsto q(\log n)$, both for $A > 0$.

## Source & Attribution

- **Title**: *A dynamical argument for a Ramsey property*
- **Author(s)**: Enhui Shi, Hui Xu
- **Copyright**: Copyright © 2021 Enhui Shi, Hui Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.02358 (`arXiv:2104.02358v3`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Unconditional results**: Theorem 1.1, Equations (1.1)–(1.3) (with the factor-of-2 correction to the finite-scale covering inequality noted in `## Formalization Notes`), Lemma 1.2 (Meyerovitch–Tsukamoto adapted metric), Lemma 1.3, Theorem 2.1 (instantiated with Shi–Zhou's continuous expansive $\mathbb{Z}^2$-action on $\mathbb{T}^{\mathbb{N}}$), the Greenwood–Gleason and Lefmann–Rödl / Abbott classical Ramsey bounds (Eq. (3.1)), subsequence extraction, and the Section 3 super-exponential comparison (Eqs. (3.2)–(3.4)).
- **Open problem (Question 3.1)**: Question 3.1 of Section 3 is formalized as the open predicate `Dynamics.ShiXuQuadraticExpansiveQuestion : Prop` (in `PaperLib.Dynamics.Topological.ShiXuConjecture`) and passed as an explicit hypothesis to `Papers.arxiv_2104_02358.exists_ramsey_gt_two_rpow_of_shiXuQuadraticExpansiveQuestion`.
- **Minor notation & domain conventions**:
  - Line 141 (`IsSuperPolynomial`): polynomial denominators are restricted to `g ≠ 0` so division by zero does not occur (`1 / 0 = 0` in Lean).
  - Line 150 (`Metric.IsSeparatedBy`): the source typo $x, y \in X$ in the definition of an $\varepsilon$-separated subset $E \subseteq X$ is formalized as distinct $x, y \in E$.
  - Theorem 2.1 (line 195): formalized both with `q : ℕ → ℕ` (`1 ≤ q n`) and with positive-integer-valued `q : ℕ → ℝ` (`∀ n, ∃ m ≥ 1, q n = m`).
  - Line 215 (Eq. (3.1)): the non-asymptotic bound `(2 : ℝ) ^ (g * k / 9) < R_g(k)` is stated for `g ≥ 2` and `k ≥ 3` (matching $R_g(1) = 1$, $R_g(2) = 2$), and the general upper bound `R_g(k) ≤ g^(g * k)` is stated for `2 ≤ g` (see `## Formalization Notes`).
  - Line 235 (Eq. (3.4)): `A > 0` replaces `A ≥ 0` in `q(n) / A^n` so the denominator is nonzero, with discrete and monotone real-domain formulations (see `## Formalization Notes`).

## Module Map

### `Papers/arxiv_2104_02358/`

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2104_02358.lean` | Root umbrella re-exporting all six paper modules |
| `RamseyBounds.lean` | `oppositeRamsey`, `symmetricMulticolorRamsey`, Galois duality, Theorem 1.1 (`r(p, q) → ∞`), Greenwood–Gleason $g^{gk}$ upper bound, and Abbott / Lefmann–Rödl $2^{gk/9}$ lower bound |
| `SuperPolynomial.lean` | `IsSuperPolynomial`, monomial/polynomial characterizations, and exponential / quadratic-exponential divergence lemmas (`q(n) / A^n → ∞`, `q(n) / A^{n^2} → ∞`) |
| `SeparatedPacking.lean` | Compact diameter covering APIs, `separatedPackingNumber`, `maxSeparatedCard`, maximal separated `Finset` attainment, sharp sandwich $N(2\varepsilon) \le \lvert E \rvert \le S(\varepsilon) \le N(\varepsilon / 2)$, and `UnitAddTorus ℕ` pentagon counterexample |
| `BoxDimension.lean` | Lower box-counting dimension via `diamCoveringNumber` and `maxSeparatedCard` (Eqs. (1.1)–(1.3)), Lemma 1.3 (`S(1/n)` super-polynomial), and scale-change super-polynomiality at $\alpha^{-(\lfloor \log n \rfloor + 1)}$ and $\alpha^{-(\lfloor \sqrt{\log n} \rfloor + 1)^2}$ |
| `RamseyComparison.lean` | Pigeonhole subsequence extraction along finite `limsup`, Ramsey sandwich, explicit `2^(4^m)` and `2^(4^(m^2))` witnesses, and domination over $2^{C(2n+1)^2(r+1)}$ |
| `MainTheorem.lean` | Box-coloring opposite-Ramsey bound, general $\mathbb{Z}^k$-action theorem, unconditional Theorem 2.1 and Section 3 sandwich on `UnitAddTorus ℕ`, and conditional quadratic box-separation domination under Question 3.1 |

### Upstream Shared Prerequisites (`PaperLib/`)

- `PaperLib.Combinatorics.Ramsey.DiagonalBounds`: multicolor clique Ramsey numbers `SimpleGraph.multicolorCliqueRamsey`, `IsEdgeRamsey`, `TopEdgeLabeling`, Greenwood–Gleason multinomial bound, and two-color Erdős lower bound.
- `PaperLib.Dynamics.Semigroup.BoxDimension`: `Metric.diamCoveringNumber` and `Metric.HasDiamCover`.
- `PaperLib.Topology.MetricSpace.SeparatedSet`: `Metric.IsSeparatedBy`.
- `PaperLib.Topology.MetricSpace.LowerBoxDimension`: `Metric.lowerBoxDim` and `Metric.dimH_le_lowerBoxDim`.
- `PaperLib.Topology.Dimension.HausdorffDimension`: Szpilrajn's Hausdorff-dimension inequality, Pontryagin–Schnirelmann comparison `Topology.toENNReal_unbotD_coveringDim_le_lowerBoxDim_univ`, and `Topology.coveringDim_unitAddTorus_nat` ($\dim(\mathbb{T}^{\mathbb{N}}) = \infty$).
- `PaperLib.Dynamics.Topological.ExpansiveActionExt`: group-action expansivity `Dynamics.IsExpansiveAddAction`, Meyerovitch–Tsukamoto adapted metric `Dynamics.IsExpansiveAddAction.exists_compatible_metric_max_ge` (Lemma 1.2), and Shi–Zhou's continuous expansive $\mathbb{Z}^2$-action `UnitAddTorus.exists_expansive_z2_addAction_nat`.
- `PaperLib.Dynamics.Topological.ShiXuConjecture`: `Dynamics.HasQuadraticBoxSeparation` and `Dynamics.ShiXuQuadraticExpansiveQuestion`.

## Source-to-Lean Correspondence

| Paper Location | Statement / Formula | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1, line 129 | Opposite-Ramsey number $r(p, q)$ | `Papers.arxiv_2104_02358.oppositeRamsey`, `le_oppositeRamsey_iff`, `exists_monochromatic_finset_card_eq_oppositeRamsey` |
| Theorem 1.1 (lines 134–136) | $\liminf_{q \to \infty} r(p, q) = \infty$ | `Papers.arxiv_2104_02358.tendsto_oppositeRamsey_atTop`, `liminf_oppositeRamsey_eq_top` |
| Section 1, line 141 | Super-polynomial definition | `Papers.arxiv_2104_02358.IsSuperPolynomial`, `isSuperPolynomial_iff_pow` |
| Eqs. (1.1)–(1.3) (lines 144–160) | $\underline{\dim}_B(X, d)$ via $N(\varepsilon)$, $S(\varepsilon)$, $S(1/n)$ | `Papers.arxiv_2104_02358.lowerBoxDim_univ_eq_liminf_diamCoveringNumber`, `lowerBoxDim_univ_eq_liminf_maxSeparatedCard`, `lowerBoxDim_univ_eq_liminf_maxSeparatedCard_one_div_nat` |
| Line 150 (corrected) | $N(2\varepsilon) \le S(\varepsilon) \le N(\varepsilon/2)$ (sharp); counterexample to $N(\varepsilon) \le S(\varepsilon)$ | `Papers.arxiv_2104_02358.diamCoveringNumber_two_mul_le_maxSeparatedCard_and_le_half`, `pentagonCounterexample_not_diamCoveringNumber_le_maxSeparatedCard` |
| Line 162 | $\dim(X) \le \underline{\dim}_B(X, d)$ | `Papers.arxiv_2104_02358.toENNReal_unbotD_coveringDim_le_lowerBoxDim_of_compatible_metric` |
| Lemma 1.2 (lines 169–172) | Meyerovitch–Tsukamoto adapted metric (`[MT19, Lemma 4.4]`) | `Dynamics.IsExpansiveAddAction.exists_compatible_metric_max_ge` |
| Lemma 1.3 & Eq. (1.4) (lines 178–187) | $\dim X = \infty \implies S(1/n)$ super-polynomial | `Papers.arxiv_2104_02358.liminf_log_maxSeparatedCard_one_div_eq_top_of_coveringDim_eq_top`, `isSuperPolynomial_maxSeparatedCard_one_div_of_coveringDim_eq_top` |
| Abstract & Theorem 2.1 (lines 110–113, 194–209) | $q([\log n] + 1)$ super-polynomial and $\limsup_{n\to\infty} r((2n+1)^2, q(n)) < \infty$ | `Papers.arxiv_2104_02358.exists_pos_superPolynomial_log_floor_limsup_oppositeRamsey_lt_top`, `exists_real_superPolynomial_log_floor_limsup_oppositeRamsey_lt_top` |
| Section 3, Eq. (3.1) (lines 213–218) | Classical Ramsey number $R_g(k)$ and bounds | `Papers.arxiv_2104_02358.symmetricMulticolorRamsey`, `symmetricMulticolorRamsey_sq_odd_rpow_bounds` |
| Section 3, Eqs. (3.2)–(3.3) (lines 219–232) | Subsequence $r((2n_i+1)^2, q(n_i)) = r$ and sandwich $R(r) \le q(n_i) \le R(r+1)$ | `Papers.arxiv_2104_02358.exists_strictMono_ramsey_sandwich_of_isExpansiveAddAction`, `exists_superPolynomial_log_floor_and_strictMono_ramsey_sandwich` |
| Section 3, Eq. (3.4) (lines 235–243) | $\liminf_{n\to\infty} q(n)/A^n = \infty$ | `Papers.arxiv_2104_02358.liminf_div_pow_eq_top_of_isSuperPolynomial_log_floor`, `liminf_div_pow_eq_top_of_monotoneOn_isSuperPolynomial_log` |
| Section 3, Question 3.1 (lines 245–250) | Quadratic box-separation question and $2^{\Omega((2n+1)^2(r+1))}$ domination | `Dynamics.ShiXuQuadraticExpansiveQuestion`, `Papers.arxiv_2104_02358.exists_ramsey_domination_of_hasQuadraticBoxSeparation`, `exists_ramsey_gt_two_rpow_of_shiXuQuadraticExpansiveQuestion` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2104_02358
lake exe axioms --module Papers.arxiv_2104_02358
```
