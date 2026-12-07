# Orlicz Version of the Mixed Width Integrals (`arXiv:2103.09751v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the convex-geometric and Orlicz–Brunn–Minkowski theory in Chang-Jian Zhao's
preprint *Orlicz version of the mixed width integrals* (`arXiv:2103.09751v1`), proved in Lean with
standard axioms.

## Formalization Notes

The notes below record statement discrepancies in the compiled LaTeX source (`main.tex`) of
Chang-Jian Zhao (`Chnag-Jian Zhao` in arXiv metadata), *Orlicz version of the mixed width
integrals*, `arXiv:2103.09751v1` (https://arxiv.org/abs/2103.09751). Each item cites the compiled
source location in `arXiv:2103.09751v1`, explains the mathematical discrepancy, points to a
compiling Lean 4 counterexample on origin-interior convex bodies satisfying the paper's standing
assumptions, and states the sharp amended theorem proved under standard Lean axioms.

---

### 1. Spherical Extrema $r_K \le R_K$ and Boundary Equality at $i = n - 1$ in Eq. (2.5)

- **Source location (`arXiv:2103.09751v1`)**:
  - `main.tex`, Section 2, line 195 (following eq. (2.2)): states $0 < r_{K_i} < R_{K_i}$.
  - `main.tex`, Section 2.1, lines 220–223, eq. (2.5): states that for $K, L \in \mathcal{K}^n$
    and $0 \le i < n$, $A_i(K, L)^{n - i} \le A_i(K)^{n - i - 1} A_i(L)$, with equality if and
    only if $K$ and $L$ have similar width.
- **Mathematical note**:
  1. On any constant-width body such as the Euclidean unit ball $B = \overline{B}(0, 1) \in
     \mathcal{K}^n$ ($n \ge 1$), $b(B, u) = 1$ for all $u \in S^{n - 1}$, so $r_B = R_B = 1$ rather
     than $r_B < R_B$.
  2. In eq. (2.5), the inequality holds for all $0 \le i < n$, and equality characterizes similar
     width for $0 \le i < n - 1$ (as in Lutwak, *Israel J. Math.* 28 (1977), 249–253). At the
     boundary index $i = n - 1$ ($n \ge 2$), $n - i = 1$ and $n - i - 1 = 0$, so
     $A_{n - 1}(K, L) = \frac{1}{n} \int_{S^{n - 1}} b(L, u) \, dS(u) = A_{n - 1}(L)$ and both
     sides of eq. (2.5) equal $A_{n - 1}(L)$ for every pair $K, L \in \mathcal{K}^n$, regardless of
     whether $K$ and $L$ have similar width.
- **Lean counterexamples (`Papers.arxiv_2103_09751`)**:
  - `minHalfWidth_closedBall_eq_maxHalfWidth` (`WidthIntegrals.lean`): proves
    `minHalfWidth (Metric.closedBall 0 1) = maxHalfWidth (Metric.closedBall 0 1)` for all $n > 0$.
  - `exists_counterexample_eq_2_5_boundary` (`WidthIntegrals.lean`): in $\mathbb{R}^2$ ($n = 2$,
    $i = 1$), $K = [-1, 1] \times [-2, 2] \in \mathcal{K}^2$ and $L = \overline{B}(0, 1) \in
    \mathcal{K}^2$ satisfy $A_1(K, L)^{2 - 1} = A_1(K)^{2 - 1 - 1} A_1(L)$ while failing
    `HaveSimilarWidth K L`.
- **Amended Lean statements**:
  - `minHalfWidth_pos` and `minHalfWidth_le_maxHalfWidth` (`WidthIntegrals.lean`): prove
    $0 < r_K \le R_K$ for all $K \in \mathcal{K}^n$ ($n > 0$).
  - `ithMixedWidthIntegral_pow_le` ($0 \le i < n$) and `ithMixedWidthIntegral_pow_eq_iff`
    ($i + 1 < n$, `WidthIntegrals.lean`).

---

### 2. $L_p$-Width Addition, Variational Formula, and Equality Condition in Proposition 2.3

- **Source location (`arXiv:2103.09751v1`)**:
  - `main.tex`, Section 2.2, lines 227–235, eq. (2.6) and unnumbered variational formula: defines
    $K +_p L \in \mathcal{K}^n$ ($p \ge 1$) by $b(K +_p L, u)^{-p} = b(K, u)^{-p} + b(L, u)^{-p}$
    and writes $-\frac{np}{n - i} \lim_{\varepsilon \to 0^+}
    \frac{A_i(K +_p \varepsilon \cdot L) - A_i(L)}{\varepsilon} = A_{-p, i}(K, L)$.
  - `main.tex`, Section 2.2, lines 251–255, Proposition 2.3, eq. (2.9): states
    $A_i(K +_p L)^{-p / (n - i)} \ge A_i(K)^{-p / (n - i)} + A_i(L)^{-p / (n - i)}$ for
    $K, L \in \mathcal{K}^n$, with equality if and only if $K$ and $L$ are dilates.
- **Mathematical note**:
  1. For any convex body $Q \in \mathcal{K}^n$, $x \mapsto b(Q, x) = h(\frac{1}{2}(Q - Q), x)$ must
     be sublinear (convex and positively $1$-homogeneous) on $\mathbb{R}^n$. For $p \ge 1$ and
     $n \ge 2$, the harmonic $p$-mean $(b(K, x)^{-p} + b(L, x)^{-p})^{-1 / p}$ is superadditive in
     $(b(K, x), b(L, x))$ and need not satisfy the triangle inequality on $\mathbb{R}^n$, so no
     convex body $Q \in \mathcal{K}^n$ realizing eq. (2.6) exists in general.
  2. Even when a realizing body $Q \in \mathcal{K}^n$ exists, eq. (2.9) depends on $K$ and $L$ only
     through their half-widths $b(K, \cdot)$ and $b(L, \cdot)$, which are translation-invariant.
     Equality holds if and only if $K$ and $L$ have similar width (matching Corollary 6.3 in
     Section 6), rather than if and only if $K$ and $L$ are dilates.
  3. In the variational limit on lines 233–235, as $\varepsilon \to 0^+$ the perturbed profile
     $(b(K, u)^{-p} + \varepsilon b(L, u)^{-p})^{-1 / p}$ converges to $b(K, u)$ (baseline
     $A_i(K)$ rather than $A_i(L)$), and differentiating the $(n - i)$-th power yields the prefactor
     $-\frac{p}{n - i}$ (without the extra factor of $n$, which is already incorporated in
     $A_i = \frac{1}{n} \int_{S^{n - 1}} (\cdots) \, dS$).
- **Lean counterexamples (`Papers.arxiv_2103_09751`)**:
  - `not_exists_isOriginConvexBody_lpWidth_finTwo` (`LpWidthIntegrals.lean`): in $\mathbb{R}^2$ with
    $p = 1$, the origin-symmetric rectangles $K = [-1, 1] \times [-10, 10] \in \mathcal{K}^2$ and
    $L = [-10, 10] \times [-1, 1] \in \mathcal{K}^2$ admit no $Q \in \mathcal{K}^2$ satisfying
    $b(Q, u)^{-1} = b(K, u)^{-1} + b(L, u)^{-1}$ on $S^1$.
  - `exists_counterexample_prop_2_3_not_dilates_finTwo` and
    `exists_counterexample_prop_2_3_not_dilates` (`LpWidthIntegrals.lean`): in $\mathbb{R}^2$ with
    $p = 1$ and $i = 0$, $K = (\frac{1}{2}, 0) +ᵥ \overline{B}(0, 2) \in \mathcal{K}^2$,
    $L = \overline{B}(0, 2) \in \mathcal{K}^2$, and $Q = \overline{B}(0, 1) \in \mathcal{K}^2$
    satisfy eq. (2.6) and attain equality in eq. (2.9) while neither $K$ nor $L$ is a positive
    dilate of the other (and similarly on $\mathbb{R}^1$ with $K = [-1, 3]$, $L = [-2, 2]$,
    $Q = [-1, 1]$).
  - `exists_counterexample_lpWidth_variational_finTwo` and
    `exists_counterexample_lpWidth_variational_baseline_finTwo` (`LpWidthIntegrals.lean`): in
    $\mathbb{R}^2$ with $i = 0$ and $p = 1$, even when $Q(\varepsilon) \in \mathcal{K}^2$ exists,
    taking $K = L = \overline{B}(0, 1)$ and $Q(\varepsilon) = \overline{B}(0, (1 + \varepsilon)^{-1})$
    makes the printed $-\frac{2 \cdot 1}{2 - 0}$ difference quotient converge to
    $2 A_{-1, 0}(B, B) \ne A_{-1, 0}(B, B)$, while taking $K = \overline{B}(0, 1)$,
    $L = \overline{B}(0, 2)$, and $Q'(\varepsilon) = \overline{B}(0, (1 + \varepsilon / 2)^{-1})$
    causes $\frac{A_0(Q'(\varepsilon)) - A_0(L)}{\varepsilon}$ to diverge as $\varepsilon \to 0^+$.
- **Amended Lean statements**:
  - `profileWidthIntegral_lpWidthProfile_rpow_ge` and
    `profileWidthIntegral_lpWidthProfile_rpow_eq_iff` (`LpWidthIntegrals.lean`): unconditional
    profile inequality and `HaveSimilarWidth` equality characterization for all $K, L \in
    \mathcal{K}^n$.
  - `widthIntegral_rpow_ge_of_halfWidth_rpow_neg_eq` and
    `widthIntegral_rpow_eq_iff_of_halfWidth_rpow_neg_eq` (`LpWidthIntegrals.lean`): convex-body
    form whenever $Q \in \mathcal{K}^n$ realizes eq. (2.6).
  - `tendsto_lpWidthPerturb_profileWidthIntegral` (`LpWidthIntegrals.lean`): proves
    $-\frac{p}{n - i} \lim_{\varepsilon \to 0^+} \frac{A_i(w_\varepsilon) - A_i(K)}{\varepsilon} =
    A_{-p, i}(K, L)$.

---

### 3. Normalization of $\Phi_m$, Identity Property in Lemma 3.2, and Realizability in Lemma 4.1

- **Source location (`arXiv:2103.09751v1`)**:
  - `main.tex`, Section 3, lines 274–277 & 296–328 (Definition of $\Phi_m$, Definition 3.1,
    Lemma 3.2): defines $\Phi_m$ as convex functions $\varphi : [0, \infty)^m \to (0, \infty)$
    strictly decreasing in each variable with $\varphi(0) = \infty$ and $\varphi(e_j) = 1$, treats
    separable sums $\sum_{j = 1}^m \varphi_j(x_j)$ ($\varphi_j \in \Phi$) as a special case, and
    states in Lemma 3.2 that $+_\varphi : (\mathcal{K}^n)^m \to \mathcal{K}^n$ has the identity
    property.
  - `main.tex`, Section 4, lines 443–481, Lemma 4.1: states $K +_\varphi \varepsilon \cdot L \in
    \mathcal{K}^n$ for $K, L \in \mathcal{K}^n$ (while concluding $\in \mathcal{S}^n$ on line 480).
- **Mathematical note**:
  1. For $m \ge 2$, a function strictly decreasing in each variable on $[0, \infty)^m \setminus \{0\}$
     cannot satisfy both $\varphi(e_1) = 1$ and the diagonal identity condition
     $\varphi(1, \dots, 1) = 1$ (since $e_1 < (1, \dots, 1)$ in coordinates $j \ge 2$); moreover,
     for separable sums $\sum_{j = 1}^m \varphi_j(x_j)$ with $\varphi_j(0) = \infty$, evaluating at
     $e_1$ diverges, and evaluating $+_\varphi(K, \dots, K)$ yields
     $\frac{b(K, u)}{\varphi_0^{-1}(1 / m)} \ne b(K, u)$ (consistent with Lemma 3.5). Defining
     `MemPhiMulti` on $(0, \infty)^m$ via convexity, coordinatewise monotonicity, positivity,
     $\lim_{t \to \infty} \varphi(x / t) = \infty$, and $\exists t > 0, \varphi(x / t) < 1$
     (without requiring $\lim_{t \to 0^+} \varphi(x / t) = 0$) simultaneously encompasses every
     function satisfying Section 3's literal $\Phi_m$ conditions on $[0, \infty)^m \setminus \{0\}$
     for $m \ge 2$ (`memPhiMulti_of_coord_unit_one`, including positive-ray-limit examples such as
     `exists_coord_unit_one_memPhiMulti_ray_limit_pos`), separable sums $\sum_{j = 1}^m \varphi_j(x_j)$
     (`memPhiMulti_sum`), and normalized combinations satisfying $\varphi(1, \dots, 1) = 1$.
  2. As in Section 2.2, the perturbation profile $b(K +_\varphi \varepsilon \cdot L, \cdot)$ is
     strictly positive, even, and continuous on $S^{n - 1}$ — hence always defines an
     origin-symmetric star body in $\mathcal{S}^n$ (`isStarBody_orliczWidthPerturbStarBody`,
     matching line 480) — but need not be sublinear on $\mathbb{R}^n$ when $n \ge 2$, so a
     realizing convex body in $\mathcal{K}^n$ need not exist.
- **Lean counterexamples (`Papers.arxiv_2103_09751`)**:
  - `not_exists_strictAnti_coord_unit_one_and_diag_one` (`OrliczFunctions.lean`) and
    `orliczWidthSumProfile_const_ne_halfWidth` (`OrliczAddition.lean`): refute simultaneous
    coordinatewise strict antitonicity with $\varphi(e_1) = \varphi(1, \dots, 1) = 1$ and show
    unnormalized separable sums scale $b(K, u)$ by $(\varphi_0^{-1}(1 / m))^{-1} \ne 1$ for $m \ge 2$.
  - `not_exists_isOriginConvexBody_orliczWidthPerturb_finTwo` (`OrliczAddition.lean`): for every
    strictly convex $\varphi_1 \in \Phi$, every $\varphi_2 \in \Phi$, and every $\varepsilon > 0$,
    $K = [-1, 1] \times [-2, 2] \in \mathcal{K}^2$ and $L = [-2, 2] \times [-1, 1] \in \mathcal{K}^2$
    admit no realizing $Q \in \mathcal{K}^2$.
- **Amended Lean statements**:
  - `memPhiMulti_of_coord_unit_one` (`OrliczFunctions.lean`),
    `orliczWidthProfile_const_of_apply_one` (`OrliczAddition.lean`), and
    `orliczWidthSumProfile_const_eq_div_phiInv` (`OrliczAddition.lean`).
  - `continuous_orliczWidthPerturbProfile` and `isStarBody_orliczWidthPerturbStarBody`
    (`OrliczAddition.lean`), together with both profile-level and realizing-body formulations of
    Sections 3, 4, and 6 (`OrliczAddition.lean`, `OrliczBrunnMinkowski.lean`).

---

### 4. Orthogonal $\mathrm{O}(n)$-Invariance vs. $\mathrm{SL}(n)$-Invariance in Lemma 4.8

- **Source location (`arXiv:2103.09751v1`)**:
  - `main.tex`, Section 4, lines 579–598, Lemma 4.8, eq. (4.8): states that for $\varphi \in \Phi$,
    $0 \le i < n$, $K, L \in \mathcal{K}^n$, and $A \in \mathrm{SL}(n)$,
    $A_{\varphi, i}(A K, A L) = A_{\varphi, i}(K, L)$.
- **Mathematical note**:
  - While the $1$-homogeneous Orlicz width combination transforms by the adjoint pullback
    $W_\varphi(A K_1, \dots, A K_m)(x) = W_\varphi(K_1, \dots, K_m)(A^t x)$ for every
    $A \in \mathrm{GL}(n)$ (Lemmas 3.3 and 4.7), integrating over the Euclidean unit sphere
    $S^{n - 1}$ with respect to spherical surface measure $dS$ is invariant under orthogonal
    transformations $U \in \mathrm{O}(n)$ (`LinearIsometryEquiv`) rather than general
    volume-preserving transformations $A \in \mathrm{SL}(n)$: even for $K = L = \overline{B}(0, 1)
    \subset \mathbb{R}^2$, $i = 0$, and $A = \mathrm{diag}(2, 1/2) \in \mathrm{SL}(2)$,
    $A_{\varphi, 0}(A B, A B) = A_0(A B) = \frac{17}{8} A_0(B) \ne A_0(B) = A_{\varphi, 0}(B, B)$.
    (Note also a minor typographical omission of $\varepsilon$ on lines 572–574 of Lemma 4.7's
    display.)
- **Lean counterexample (`Papers.arxiv_2103_09751`)**:
  - `exists_sl2_orliczMixedWidthIntegral_ne` (`OrliczAddition.lean`): exhibits
    $A = \mathrm{diag}(2, 1/2) \in \mathrm{SL}(2, \mathbb{R})$ (`LinearMap.det A.toLinearMap = 1`)
    and $B = \overline{B}(0, 1) \in \mathcal{K}^2$ such that for every $\varphi \in \Phi$,
    `orliczMixedWidthIntegral φ 0 (A '' B) (A '' B) = (17 / 8) * orliczMixedWidthIntegral φ 0 B B`
    and hence `orliczMixedWidthIntegral φ 0 (A '' B) (A '' B) ≠ orliczMixedWidthIntegral φ 0 B B`.
- **Amended Lean statements**:
  - `orliczMixedWidthIntegral_image_linearIsometryEquiv` (`OrliczAddition.lean`): proves
    $A_{\varphi, i}(U(K), U(L)) = A_{\varphi, i}(K, L)$ for all orthogonal equivalences
    $U : \mathbb{R}^n \simeq_{\ell i} \mathbb{R}^n$.
  - `orliczWidthPerturbExt_image_linearEquiv` and `halfWidth_image_eq_orliczWidthPerturbProfile`
    (`OrliczAddition.lean`): prove full $\mathrm{GL}(n)$ (hence $\mathrm{SL}(n)$) covariance of the
    perturbed width profile in Lemma 4.7.

---

### 5. Central-Symmetral Uniqueness and Boundary Strict Convexity in Corollaries 5.6 and 5.7

- **Source location (`arXiv:2103.09751v1`)**:
  - `main.tex`, Section 5, lines 685–731, Corollary 5.6 (eqs. 5.6–5.7) and Corollary 5.7: state
    that for $K, L \in \mathcal{M} \subset \mathcal{K}^n$, $0 \le i < n$, and $\varphi \in \Phi$
    (or $p \ge 1$), equality of $A_{\varphi, i}(Q, K) = A_{\varphi, i}(Q, L)$ or
    $A_{\varphi, i}(K, Q) / A_i(K) = A_{\varphi, i}(L, Q) / A_i(L)$ (respectively the $A_{-p, i}$
    identities) for all $Q \in \mathcal{M}$ implies $K = L$.
- **Mathematical note**:
  1. Because $A_i$ and $A_{\varphi, i}$ (and $A_{-p, i}$) depend on each convex body solely through
     its half-width $b(\cdot, u) = h(\frac{1}{2}(\cdot - \cdot), u)$, non-origin-symmetric bodies
     sharing the same central symmetral (such as $K$ and $-K$, or translated balls/intervals
     containing $0$ in their interior) satisfy all hypotheses of Corollaries 5.6 and 5.7 for every
     $Q \in \mathcal{K}^n$ while $K \ne L$. Uniqueness holds for the central symmetrals
     $\frac{1}{2}(K - K) = \frac{1}{2}(L - L)$, and yields $K = L$ when $K, L$ are origin-symmetric
     ($-K = K$, $-L = L$).
  2. In Corollary 5.6, when $0 \le i < n - 1$, strict antitonicity of $\varphi \in \Phi$ together
     with the strict Hölder equality case of eq. (2.5) forces equal half-widths without assuming
     strict convexity of $\varphi$. At the boundary index $i = n - 1$ ($n \ge 2$), however, an
     Orlicz function $\varphi \in \Phi$ that is affine on an interval containing the width ratios of
     $K$ and $L$ reduces $A_{\varphi, n - 1}(Q, K)$ to an affine combination of $A_{n - 1}(Q)$ and
     $A_{n - 1}(K)$, so two distinct origin-symmetric bodies of equal mean width satisfy both
     eqs. (5.6) and (5.7); assuming `StrictConvexOn` on $(0, \infty)$ restores uniqueness at
     $i = n - 1$ (and holds automatically for $\varphi(t) = t^{-p}$ in Corollary 5.7).
- **Lean counterexamples (`Papers.arxiv_2103_09751`)**:
  - `exists_counterexample_cor_5_6_non_symmetric_finTwo`,
    `exists_counterexample_cor_5_7_non_symmetric_finTwo`,
    `exists_counterexample_cor_5_6_non_symmetric`, and
    `exists_counterexample_cor_5_7_non_symmetric` (`OrliczMinkowski.lean`): on $\mathbb{R}^2$
    ($n = 2$, $i = 0 < 2 - 1$, $p = 1$, $\varphi(t) = t^{-1}$), the off-center disk
    $K = (\frac{1}{2}, 0) +ᵥ \overline{B}(0, 2) \in \mathcal{K}^2$ and $L = -K \in \mathcal{K}^2$
    satisfy all Orlicz and $L_p$ mixed width integral equalities across every $Q \subseteq
    \mathbb{R}^2$ while $K \ne L$ (and similarly on $\mathbb{R}^1$ with $K = [-1, 3]$ and
    $L = [-3, 1]$).
  - `exists_counterexample_cor_5_6_non_strict_convex` (`OrliczMinkowski.lean`): on $\mathbb{R}^2$
    ($n = 2$, $i = 1$), using $\varphi(t) = \max((5 - t) / 4, (9 t)^{-1}) \in \Phi$, the
    origin-symmetric bodies $K = \overline{B}(0, 1) \in \mathcal{K}^2$ and a rescaled square
    $L = a [-1, 1]^2 \in \mathcal{K}^2$ with $A_1(L) = A_1(K)$ satisfy both eqs. (5.6) and (5.7) on
    $\mathcal{M} = \{K, L\}$, yet fail `HaveSimilarWidth K L` and satisfy $K \ne L$.
- **Amended Lean statements**:
  - `centralSymmetral_eq_of_orliczMixedWidthIntegral_disj` and
    `eq_of_orliczMixedWidthIntegral_disj_of_symm` ($i + 1 < n$, arbitrary $\varphi \in \Phi$), plus
    `centralSymmetral_eq_of_orliczMixedWidthIntegral_disj_of_strictConvexOn` and
    `eq_of_orliczMixedWidthIntegral_disj_of_strictConvexOn_of_symm` ($i < n$, strictly convex
    $\varphi \in \Phi$, `OrliczMinkowski.lean`).
  - `centralSymmetral_eq_of_lpMixedWidthIntegral_disj`,
    `centralSymmetral_eq_of_lpMixedWidthIntegral_eq_right`,
    `eq_of_lpMixedWidthIntegral_disj_of_symm`, and
    `eq_of_lpMixedWidthIntegral_eq_right_of_symm` ($i < n$, $p \ge 1$, `OrliczMinkowski.lean`).

## Source & Attribution

- **Title**: *Orlicz version of the mixed width integrals*
- **Author(s)**: Chnag-Jian Zhao (`Chang-Jian Zhao` in the manuscript header)
- **Copyright**: Copyright © 2021 Chnag-Jian Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.09751 (`arXiv:2103.09751v1`); arXiv `math.MG` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

- **Axiomatic foundation**: Verified under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.
- **Namespace**: All paper-specific definitions, lemmas, theorems, and counterexamples reside in
  `namespace Papers.arxiv_2103_09751` across the seven leaf modules under `Papers/arxiv_2103_09751/`.
- **Geometric carriers**: Origin-interior convex bodies $\mathcal{K}^n$ are modeled directly as
  subsets of `EuclideanSpace ℝ (Fin n)` satisfying `Convex.IsOriginConvexBody`, with support
  functions `Convex.supportFun`, directional half-widths `halfWidth`, central symmetrals
  `centralSymmetral`, star bodies `Convex.IsStarBody`, and spherical surface integration against
  `(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere` on `Metric.sphere 0 1`.
- **Scope and statement repairs**: Every numbered definition, lemma, proposition, theorem, and
  corollary of `arXiv:2103.09751v1` (Sections 1–6) is formalized. Because harmonic $L_p$-width
  addition (eq. 2.6) and Orlicz width addition (Definition 3.1) define positive even continuous
  spherical profiles (hence star bodies in $\mathcal{S}^n$) that are not sublinear on $\mathbb{R}^n$
  in general for $n \ge 2$ — and because half-width determines a convex body only up to central
  symmetrization — Sections 2.2, 3, 4, and 6 provide both unconditional spherical-profile /
  star-body theorems on all of $\mathcal{K}^n$ and convex-body specializations whenever an origin
  convex body realizes the width profile. Similarly, Lemma 4.8 is established for orthogonal
  transformations $\mathrm{O}(n)$ and refuted on $\mathrm{SL}(2)$, and Corollaries 5.6–5.7
  establish central-symmetral uniqueness (and equality on origin-symmetric convex bodies). Full
  details and compiling counterexamples are given in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2103.09751v1`) | Lean Module | Mathematical Contents |
|:--- |:--- |:--- |
| Section 5 (Lemma 5.2) & Section 6 (bivariate Jensen) | `Papers/arxiv_2103_09751/StrictJensen.lean` | Probability-space univariate and positive-orthant Jensen inequalities with strict-convexity a.e.-constancy characterizations (`jensen_inequality`, `jensen_eq_iff_ae_const`, `jensen_orthant_inequality`, `jensen_orthant_eq_iff_ae_const`) and spherical full-support uniqueness (`eq_of_ae_toSphere_eq`). |
| Section 1 (eqs. 1.1–1.4) & Section 2.1 (eqs. 2.1–2.5) | `Papers/arxiv_2103_09751/WidthIntegrals.lean` | Firey $L_p$-addition identities, `halfWidth`, `centralSymmetral`, $\mathrm{GL}(n)$ adjoint transformation, `minHalfWidth`/`maxHalfWidth`, `HaveSimilarWidth`, Lutwak's `mixedWidthIntegral`, `widthIntegral`, `ithMixedWidthIntegral`, `widthProbMeasure`, Minkowski's inequality (`ithMixedWidthIntegral_pow_le`, `ithMixedWidthIntegral_pow_eq_iff`), and $i = n - 1$ boundary counterexample. |
| Section 2.2 (Def. 2.1, Props. 2.2–2.3, eqs. 2.6–2.9) | `Papers/arxiv_2103_09751/LpWidthIntegrals.lean` | $L_p$-mixed width integrals `lpMixedWidthIntegral`, reverse Minkowski inequality (`lpMixedWidthIntegral_rpow_ge`, `lpMixedWidthIntegral_rpow_eq_iff`), harmonic width profile `lpWidthProfile`, Brunn–Minkowski inequalities, variational limit (`tendsto_lpWidthPerturb_profileWidthIntegral`), and planar/1D realization, dilation, and variational counterexamples. |
| Section 1 (lines 124–135) & Sections 3–4 (analytic foundations) | `Papers/arxiv_2103_09751/OrliczFunctions.lean` | Univariate and multivariate Orlicz classes `MemPhi` and `MemPhiMulti` (encompassing Section 3's $\Phi_m$ via `memPhiMulti_of_coord_unit_one` as well as separable sums), inverse `phiInv`, right derivative `rightDeriv`, ray root `orliczRayRoot`, perturbation root `orliczPerturbRoot` uniform limits and derivatives, and $\Phi_m$ normalization counterexamples. |
| Section 3 (Defs. 3.1, 3.7, Lemmas 3.2–3.6) & Section 4 (Lemmas 4.1–4.4, Def. 4.5, Lemmas 4.6–4.8) | `Papers/arxiv_2103_09751/OrliczAddition.lean` | `orliczWidthExt`, `orliczWidthProfile`, `orliczWidthStarBody`, monotonicity, $\mathrm{GL}(n)$ covariance, sandwich bounds, Hausdorff continuity, perturbation right derivatives, `orliczMixedWidthIntegral`, integral variational formulas, $\mathrm{O}(n)$-invariance, and $\mathcal{K}^2$ / $\mathrm{SL}(2)$ counterexamples. |
| Section 5 (Def. 5.1, Lemma 5.3, Theorem 5.4, Cors. 5.5–5.7) | `Papers/arxiv_2103_09751/OrliczMinkowski.lean` | Normalized inequality (`normalized_orliczMixedWidthIntegral_ge`), Orlicz width Minkowski inequality (`orliczMixedWidthIntegral_ge`, `orliczMixedWidthIntegral_eq_iff`), $L_p$ corollaries, central-symmetral and origin-symmetric uniqueness theorems, and planar/1D non-symmetric and non-strict-convex counterexamples. |
| Section 6 (Lemma 6.1, Theorem 6.2, Cors. 6.3–6.4) | `Papers/arxiv_2103_09751/OrliczBrunnMinkowski.lean` | Width-integral decomposition, general $\Phi_2$ Orlicz width Brunn–Minkowski inequality (`orliczWidthBrunnMinkowski_le_one`, `orliczWidthBrunnMinkowski_eq_one_iff`), $L_p$ and $i = 0$ corollaries, variational derivation of the Orlicz width Minkowski inequality, and planar strict-inequality benchmarks (`nonvacuous_strict_orlicz_width_inequalities_finTwo`). |

## Key Formalized Results

- **Orlicz First-Order Variational Formula** (`hasDerivWithinAt_profileWidthIntegral_orliczWidthPerturb`,
  `tendsto_orliczWidthPerturb_profileWidthIntegral`):
  $$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0^+} A_i(w_\varepsilon)
    = \frac{n - i}{(\varphi_1)'_r(1)} A_{\varphi_2, i}(K, L).$$
- **Orlicz Width Minkowski Inequality** (`orliczMixedWidthIntegral_ge`, `orliczMixedWidthIntegral_eq_iff`):
  For $K, L \in \mathcal{K}^n$, $0 \le i < n$, and $\varphi \in \Phi$,
  $$A_{\varphi, i}(K, L) \ge A_i(K) \, \varphi\!\left(\left(\frac{A_i(L)}{A_i(K)}\right)^{1 / (n - i)}\right),$$
  with equality under strict convexity of $\varphi$ if and only if $K$ and $L$ have similar width.
- **Orlicz Width Brunn–Minkowski Inequality** (`orliczWidthBrunnMinkowski_le_one`,
  `orliczWidthBrunnMinkowski_eq_one_iff`):
  For $K, L \in \mathcal{K}^n$, $0 \le i < n$, and $\varphi \in \Phi_2$,
  $$\varphi\!\left(\left(\frac{A_i(K)}{A_i(w_\varphi(K, L))}\right)^{1 / (n - i)},
    \left(\frac{A_i(L)}{A_i(w_\varphi(K, L))}\right)^{1 / (n - i)}\right) \le 1,$$
  with equality under strict convexity of $\varphi$ on $(0, \infty)^2$ if and only if $K$ and $L$
  have similar width.
