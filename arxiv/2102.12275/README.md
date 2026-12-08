# Formalization of *Domains with radical-polynomial X-ray transform* (`arXiv:2102.12275v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing Mark Agranovsky's *"Domains with radical-polynomial X-ray transform"* (`arXiv:2102.12275v1`, source file `CHORDS-proc1.tex`). Every counterexample below is formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`ErrataWitnesses.lean`](Papers/arxiv_2102_12275/ErrataWitnesses.lean).

### 1. Ellipsoid Sectional-Volume Polynomial Degrees (Section 1, `CHORDS-proc1.tex:138`)

- **Compiled source claim**: Section 1 states that if $\partial K \subset \mathbb{R}^n$ is an ellipsoid, then the sectional volume $A_K(\xi, t)$ is a polynomial in $t$ of degree $\frac{n - 1}{2}$ when $n$ is odd, and the square root of a polynomial of degree $n - 1$ when $n$ is even.
- **Note**: For an affine ellipsoid, the $(n - 1)$-dimensional cross-section in direction $\xi$ scales as $(1 - s^2)^{(n - 1)/2}$ in normalized offset $s \in [-1, 1]$. Thus $A_K(\xi, t)$ is a polynomial of degree $n - 1$ in $t$ when $n$ is odd (not $\frac{n - 1}{2}$, which counts degree in $t^2$), and $A_K(\xi, t)^2$ is a polynomial of degree $2(n - 1)$ in $t$ when $n$ is even (not $n - 1$).
- **Counterexamples**:
  - `Papers.arxiv_2102_12275.erratum_ellipsoid_sectional_degree_two` (`ErrataWitnesses.lean`): on the closed unit disk $K = \overline{B}(0, 1) \subset \mathbb{R}^2$ ($n = 2$) with $\xi = e_0$, we have $A_K(\xi, t)^2 = 4(1 - t^2)$ for $|t| \le 1$, so the unique polynomial representing $A_K(\xi, t)^2$ has degree $2 \ne 2 - 1 = 1$.
  - `Papers.arxiv_2102_12275.erratum_ellipsoid_sectional_degree_three` (`ErrataWitnesses.lean`): on the closed unit ball $K = \overline{B}(0, 1) \subset \mathbb{R}^3$ ($n = 3$) with $\xi = e_0$, we have $A_K(\xi, t) = \pi(1 - t^2)$ for $|t| \le 1$, so the unique polynomial representing $A_K(\xi, t)$ on $\{t \mid A_K(\xi, t) \ne 0\}$ has degree $2 \ne (3 - 1)/2 = 1$.
- **Formalization**: Proved in general dimension $n$ in `Papers.arxiv_2102_12275.Prerequisites.Analysis.RadonTransform.RadicalPolynomial` (`MeasureTheory.sectionalVolume_closedBall_zero_one_odd` with degree $n - 1$, and `MeasureTheory.sq_sectionalVolume_closedBall_zero_one` with degree $2(n - 1)$).

### 2. Omitted Constant Term $j = 0$ in Theorem 2.1 (Section 2, `CHORDS-proc1.tex:180`)

- **Compiled source claim**: Theorem 2.1 writes the polynomial representing $\mu_{L,\xi}(t)^m$ for small $t$ as
  $$P_{L,\xi}(t) = \sum_{j=1}^N a_j(L, \xi)\, t^j,$$
  starting the summation at $j = 1$ and hence forcing $P_{L,\xi}(0) = 0$.
- **Note**: For any line $L$ intersecting $\mathrm{int}(K)$, the unshifted chord length $\mu_{L,\xi}(0)$ is strictly positive, so $P_{L,\xi}(0) = \mu_{L,\xi}(0)^m > 0$ and the $j = 0$ constant term cannot vanish.
- **Counterexample**: `Papers.arxiv_2102_12275.erratum_theorem_main2_missing_constant_term` (`ErrataWitnesses.lean`) verifies that the closed unit disk $K = \overline{B}(0, 1) \subset \mathbb{R}^2$ satisfies `IsConvexBody K`, `IsSmoothSemiAlgebraicBoundary K`, and `HasRadicalPolynomialChords K 2`, while for $p_0 = 0$, $v = e_0$, $\xi = e_1$, the chord length at $t = 0$ is $2$, making $\mu_{L,\xi}(0)^m = 2^m > 0$ for every $m \ge 1$ and precluding any representing polynomial with `P.coeff 0 = 0`.
- **Formalization**: `HasRadicalPolynomialChords` in `Defs.lean` and `theorem_main2` / `theorem_main2_two` allow arbitrary polynomials $P \in \mathbb{R}[t]$ (starting from $j = 0$).

### 3. Unboundedness of $F^a(t)/t$ at $t = 0$ in Lemma 5.1 (Section 5, `CHORDS-proc1.tex:396-399`)

- **Compiled source claim**: Under the hypotheses of Lemma 4.1 and the non-asymptoticity condition $\alpha_0 B_j - \beta_0 A_j \ne 0$, Lemma 5.1 asserts that $F^a(t)/t$ and $F^b(t)/t$ are bounded for all $t \in U$.
- **Note**: Nothing in Lemma 4.1 or Lemma 5.1 prevents $0 \in \overline{U}$ (in particular $t_0 = 0 \in U$). When $0 \in U$ and a branch point $F^a(0)$ is nonzero, $\|F^a(t)/t\| \to \infty$ as $t \to 0$.
- **Counterexample**: `Papers.arxiv_2102_12275.erratum_lemma_growth_unbounded_at_zero` (`ErrataWitnesses.lean`) instantiates $K = \overline{B}(0, 1) \subset \mathbb{R}^2$ with $Q(x_0, x_1) = x_0^2 + x_1^2 - 1$, $\xi_0 = e_1$, $t_0 = 0$, $a = (-1, 0)$, $b = (1, 0)$, $T = i\,[0, \infty)$, $U = \{t \in \mathbb{C} \mid -1 < \mathrm{Re}\,t < 1\}$, and $F^a(t) = (-(1 - t^2)^{1/2}, t)$, $F^b(t) = ((1 - t^2)^{1/2}, t)$. Every hypothesis of Lemma 4.1 and Lemma 5.1 holds (including $0 \in U$ and $Q_2(\xi_0^\perp) = 1 \ne 0$), yet $\|F^a(\varepsilon)_0 / \varepsilon\|$ is unbounded as $\varepsilon \to 0^+$.
- **Formalization**: Proved in two corrected forms in `DegreeUpperBound.lean`: `lemma_growth_asymptotic` (boundedness on $\{t \in U \mid 1 \le \|t\|\}$, which suffices for `lemma_above`) and `lemma_growth_of_notMem_closure_zero` (global boundedness on $U$ under the additional guard $0 \notin \overline{U}$).

### 4. Missing Square on $C(\xi)$ in the Moment Factor $G(\xi)$ (Section 7, `CHORDS-proc1.tex:523-525`)

- **Compiled source claim**: After substituting $s = C(\xi)\,v$ into
  $M_k(\xi) = d(\xi) \int_{-C(\xi)}^{C(\xi)} (C(\xi)^2 - s^2)^{1/2} (s + B(\xi))^k\,ds$,
  line 523 writes $M_k(\xi) = G(\xi) \int_{-1}^1 (1 - v^2)^{1/2} (C(\xi) v + B(\xi))^k\,dv$ with line 525 defining $G(\xi) = d(\xi)\,C(\xi)$.
- **Note**: Pulling $C(\xi)$ out of $(C(\xi)^2 - C(\xi)^2 v^2)^{1/2}$ contributes one factor of $C(\xi)$ and the change-of-variables differential $ds = C(\xi)\,dv$ contributes a second factor of $C(\xi)$, so the true prefactor is $G(\xi) = d(\xi)\,C(\xi)^2$.
- **Counterexample**: `Papers.arxiv_2102_12275.erratum_moment_factor_missing_square` (`ErrataWitnesses.lean`) takes the closed disk $K = \overline{B}(0, 2) \subset \mathbb{R}^2$ and $\xi = e_0$, where $\rho_+(\xi) = 2$, $\rho_-(\xi) = -2$, $C(\xi) = 2$, and $d = 2$, showing $\int_{\mathbb{R}} A_K(\xi, t)\,dt = (d\,C(\xi)^2)\,\alpha_0 = 8\alpha_0 \ne (d\,C(\xi))\,\alpha_0 = 4\alpha_0$.
- **Formalization**: `integral_indicator_Ioo_sqrt_mul_pow` and `moment_identities_of_radicalPolynomialChords` in `TwoDimMainTheorem.lean` use the exact factor $d(\xi)\,C(\xi)^2$; since $G(\xi) = \mathrm{area}(K) / \alpha_0$ remains a positive constant independent of $\xi$, the remainder of Section 7 proceeds unchanged.

### 5. Missing Convexity Assumption in Remark 1.2 (`CHORDS-proc1.tex:139-142`)

- **Compiled source claim**: Conjecture 1.1 (`CHORDS-proc1.tex:135-137`) assumes only that $K \subset \mathbb{R}^n$ is a compact body with $C^\infty$ boundary $\partial K$ (without assuming convexity). Immediately following Conjecture 1.1, Remark 1.2 (`CHORDS-proc1.tex:139-142`) asserts that the analogous characterization for $k$-dimensional affine cross-sections ($1 \le k \le n - 1$) *"immediately follows by applying Conjecture to intersections of $K$ with $k + 1$-dimensional affine hyperplanes."*
- **Note**: Without convexity of $K$, $(k + 1)$-dimensional affine hyperplane intersections $K \cap H$ through interior points of a compact connected $C^\infty$ body $K = \overline{\mathrm{int}(K)}$ need not inherit either connectedness or $C^\infty$ boundary regularity (at tangent/nodal slices), so the hypotheses of Conjecture 1.1 in dimension $k + 1$ do not hold for arbitrary $(k + 1)$-dimensional slices of non-convex smooth compact bodies.
- **Counterexample**: `Papers.arxiv_2102_12275.erratum_remark_k_sections_nonconvex_torus` (`ErrataWitnesses.lean`) verifies that the smooth solid torus
  $$K = \{x \in \mathbb{R}^3 \mid (\|x\|^2 + 3)^2 - 16(x_0^2 + x_1^2) \le 0\} = \{(\sqrt{x_0^2 + x_1^2} - 2)^2 + x_2^2 \le 1\}$$
  is compact, connected, satisfies $\mathrm{int}(K) \ne \emptyset$, $\overline{\mathrm{int}(K)} = K$, and $C^\infty$ boundary regularity (`EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞) (interior K)`, indeed real-analytic $C^\omega$ regularity `HasSmoothBoundary ⊤ (interior K)`), yet is non-convex (`¬ Convex ℝ K`) and admits $2$-dimensional affine sections through interior points that fail both connectedness and boundary smoothness:
  1. through $p_0 = (2, 0, 0) \in \mathrm{int}(K)$ parallel to $\{x_1 = 0\}$, the slice is a disjoint pair of closed disks (`¬ IsConnected`);
  2. through $p_1 = (1, \sqrt{3}, 0) \in \mathrm{int}(K)$ parallel to $\{x_0 = 0\}$, the tangent slice has a self-intersecting nodal figure-eight frontier at $(1, 0, 0)$ where any local defining function has vanishing gradient (`¬ EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞) (interior ...)`, failing even $C^1$ local defining functions).
- **Formalization**: `Papers.arxiv_2102_12275.remark_k_sections` in [`MainTheorem.lean`](Papers/arxiv_2102_12275/MainTheorem.lean) states and proves Remark 1.2 conditionally on `Papers.arxiv_2102_12275.RadicalPolynomialSectionalConjecture (k + 1)` (Conjecture 1.1 with genuine $C^\infty$ boundary regularity `EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞)`) under the repaired domain hypothesis `Convex.IsConvexBody K`, under which every $(k + 1)$-dimensional slice through $p \in \mathrm{int}(K)$ is a convex body intersecting $\partial K$ transversally and inheriting $C^\infty$ boundary regularity.

## Source & Attribution

- **Title**: *Domains with radical-polynomial X-ray transform*
- **Author(s)**: Mark Agranovsky
- **Copyright**: Copyright © 2021 Mark Agranovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.12275 (`arXiv:2102.12275v1`); arXiv math.MG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2102_12275.RadicalPolynomialSectionalConjecture (k + 1)` (Conjecture 1.1 of `arXiv:2102.12275v1`, `CHORDS-proc1.tex:135-137`) enters as an explicit `Prop` hypothesis `(hConj : ...)` on `Papers.arxiv_2102_12275.remark_k_sections`.

## Scope

Every theorem in this formalization is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

1. **Main Theorem (`theorem_main2`, Theorem 2.1) and Core Argument (Sections 2–7)**: Proved unconditionally under standard Lean axioms across `n ≥ 2` (`theorem_main2` and planar case `theorem_main2_two`). The statement slightly generalizes the compiled statement in `CHORDS-proc1.tex` by omitting the redundant $C^\infty$ smoothness assumption (implied by smooth semi-algebraicity) and allowing general polynomials $P_{L,\xi}(t) \in \mathbb{R}[t]$ including a constant $j = 0$ term (see `## Formalization Notes`).
2. **Conjecture and Remark 1.2 (`remark_k_sections`)**: The open conjecture from Section 1 (`CHORDS-proc1.tex:135-137`) is formalized faithfully with genuine $C^\infty$ boundary regularity (`EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞) (interior K)`, i.e., order `∞` in Mathlib's `WithTop ℕ∞`, distinct from the real-analytic order `⊤ = ω` used in `MeasureTheory.RadicalPolynomialSectionalConjecture` in `Papers.arxiv_2102_12275.Prerequisites.Analysis.RadonTransform.RadicalPolynomial`) as `Papers.arxiv_2102_12275.RadicalPolynomialSectionalConjecture` in [`MainTheorem.lean`](Papers/arxiv_2102_12275/MainTheorem.lean), together with the non-vacuity witness `closedBall_zero_one_satisfies_radicalPolynomialSectionalConjecture`. `remark_k_sections` proves Remark 1.2 conditionally on `Papers.arxiv_2102_12275.RadicalPolynomialSectionalConjecture (k + 1)` for $1 \le k \le n - 1$ under the repaired domain hypothesis that $K$ is convex (`Convex.IsConvexBody K`) with $C^\infty$ boundary (`EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞) (interior K)`). As documented in [Formalization Notes](#formalization-notes) §5, without convexity a smooth compact connected body can admit $(k + 1)$-dimensional slices through interior points that fail connectedness or boundary smoothness.
3. **Ellipsoid Sectional Volumes & Chords**: Section 1 claims about ellipsoids (polynomial integrability in odd dimensions, radical-polynomial Radon transforms of order $2$ in all dimensions, and radical-polynomial chords of order $2$) are proved unconditionally in `Papers.arxiv_2102_12275.Prerequisites.Analysis.RadonTransform.RadicalPolynomial` and `Papers/arxiv_2102_12275/TwoDimMainTheorem.lean`, with exact polynomial degrees documented in `## Formalization Notes`. Background historical remarks (Newton's lemma on ovals and the previously published polynomially integrable characterization) are motivating prose rather than theorems proved in this paper.
4. **Source Discrepancies**: Five mathematical misstatements in `arXiv:2102.12275v1` (`CHORDS-proc1.tex`), along with formal Lean counterexample witnesses and repairs, are documented in [Formalization Notes](#formalization-notes).

## Module Map

### `Papers/arxiv_2102_12275/` (`namespace Papers.arxiv_2102_12275`)

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2102_12275/Defs.lean) | Support endpoints `rhoPos`/`rhoNeg`, `chordLength`, `planarChordLength`, horizontal slice endpoints `chordLeft`/`chordRight`, half-space areas `solidVolumePos`/`solidVolumeNeg` and Abel derivative identities (Equation (1.2)), `IsSmoothSemiAlgebraicBoundary`, `HasRadicalPolynomialChords`, global interval gluing, and 2D ball/square witnesses. |
| [`AnalyticContinuation.lean`](Papers/arxiv_2102_12275/AnalyticContinuation.lean) | Complexification (`toComplexVec`, `complexCurve`, `complexLine`, `complexDot`), automatic transversality, analytic branch lifting (`lemma_path`, Lemma 4.1, matching `CC2.png`), and analytic continuation identity (`lemma_ext`, Lemma 4.2, Equation (4.4)). |
| [`CurvatureAsymptotics.lean`](Papers/arxiv_2102_12275/CurvatureAsymptotics.lean) | Polynomial gradient `gradQ` and curvature polynomial `curvaturePoly`, $Q \nmid H_Q$ via implicit $C^2$ boundary graphs, finiteness of non-Morse points and exceptional directions, $\sqrt{t}$ chord asymptotics, and continuity on $S^1$. |
| [`DegreeUpperBound.lean`](Papers/arxiv_2102_12275/DegreeUpperBound.lean) | Top homogeneous component `leadingHomog`, finiteness of asymptotic directions, Cauchy root bounds, asymptotic and $0$-avoiding growth bounds (Lemma 5.1), and $\deg_t P \le m$ (`lemma_above`, Lemma 5.2). |
| [`DegreeLowerBound.lean`](Papers/arxiv_2102_12275/DegreeLowerBound.lean) | Evenness of $m$ (`even_of_hasRadicalPolynomialChords`) and global degree/root factorization (`lemma_below`, Lemma 6.1). |
| [`TwoDimMainTheorem.lean`](Papers/arxiv_2102_12275/TwoDimMainTheorem.lean) | Identification with 2D sectional volume, closed form (Equation (7.1)), moment calculations (Equations (7.2)–(7.4)), positive-definite second-moment operator, spectral square root, planar main theorem (`theorem_main2_two`), and order-$2$ radical chords of general ellipsoids. |
| [`MainTheorem.lean`](Papers/arxiv_2102_12275/MainTheorem.lean) | Radial gradient transversality, 2D frontier connectedness, 2D algebraic section irreducibility over $\mathbb{C}$, arbitrary-dimension main theorem (`theorem_main2`, Theorem 2.1), $C^\infty$ Conjecture 1.1 (`RadicalPolynomialSectionalConjecture`), conditional $k$-section remark (`remark_k_sections`, Remark 1.2), and higher-dimensional witnesses. |
| [`ErrataWitnesses.lean`](Papers/arxiv_2102_12275/ErrataWitnesses.lean) | Formal Lean counterexamples under standard Lean axioms for the five discrepancies documented in `## Formalization Notes`. |

Root barrel module: [`Papers/arxiv_2102_12275.lean`](Papers/arxiv_2102_12275/).

### Supporting `PaperLib` Modules

- `PaperLib.Geometry.Convex.EllipsoidSections`: affine sections and the Brunn–Jordan–von Neumann characterization of ellipsoids via 2D affine sections (`Convex.isEllipsoid_of_forall_twoDim_affine_section`).
- `Papers.arxiv_2102_12275.Prerequisites.Analysis.RadonTransform.RadicalPolynomial`: hyperplane sectional volume (`MeasureTheory.sectionalVolume`), polynomial moment identity, `MeasureTheory.IsPolynomiallyIntegrable`, `MeasureTheory.HasRadicalPolynomialRadonTransform`, `MeasureTheory.RadicalPolynomialSectionalConjecture` (the real-analytic $C^\omega$ analogue), and ellipsoid sectional profiles.

## Building

```bash
lake build
```
