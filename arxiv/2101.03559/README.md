# `arXiv:2101.03559` — Multipoint Julia Theorems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `0`-`sorry` Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> **Marco Abate**, *Multipoint Julia theorems*, Rendiconti Lincei - Matematica e Applicazioni,
> 2021, DOI: `10.4171/rlm/950`, `arXiv:2101.03559`.

---

## Formalization Notes

While formalizing Marco Abate, *Multipoint Julia theorems* (`arXiv:2101.03559`,
DOI `10.4171/rlm/950`), we identified five mathematical statement discrepancies in the compiled
source (`main.tex`), each witnessed by a compiling counterexample
theorem on genuine `Metric.ball (0 : ℂ) 1` / `Metric.sphere (0 : ℂ) 1` carriers and repaired in
full generality, together with one minor subscript-order typo in a display equation.

---

### 1. Degree-`0` Blaschke Products and Self-Mapping of the Open Unit Disc (Definition 2.1, Lemma 2.2)

- **Source location**: `main.tex:277-291`
  (Definition 2.1 and Lemma 2.2).
- **Verbatim source statement**:
  > A (finite) \emph{Blaschke product} $B\in\Hol(\D,\D)$ is a holomorphic self-map of~$\D$
  > continuous up to the boundary with $B(\de\D)\subseteq\de\D$. ... We shall denote by
  > $\mathcal{B}_d$ the set of Blaschke products of degree~$d\ge 1$, and by $\mathcal{B}_0$ the
  > set of constant functions of modulus~1.
  >
  > **Lemma 2.2.** A function $B\in\Hol(\D,\D)$ is a Blaschke product of degree $d\ge 0$ if and
  > only if there are $\theta\in\R$ and $a_1,\ldots, a_d\in\D$ such that
  > $B(z)=e^{i\theta}\prod_{j=1}^d\frac{z-a_j}{1-\bar{a_j}z}$.
- **Note**:
  For $d = 0$, the empty product $B(z) = e^{i\theta}$ has $|B(z)| = 1$ everywhere on $\D$, so its
  image lies on $\partial\D$ rather than in $\D$; thus $B \notin \Hol(\D, \D)$ (by the open
  mapping / maximum modulus principle, no holomorphic self-map of $\D$ can have boundary values
  of modulus $1$ and degree $0$).
- **Compiling counterexample**:
  `Papers.arxiv_2101_03559.blaschkeOfDegree_zero_not_mapsTo_ball`
  (`Papers/arxiv-2101.03559/BlaschkeFactorization.lean`), showing that the constant function
  $z \mapsto 1$ satisfies `IsBlaschkeOfDegree (fun _ ↦ 1) 0` and is holomorphic on
  `Metric.ball (0 : ℂ) 1` yet fails `Set.MapsTo (fun _ ↦ 1) (Metric.ball 0 1) (Metric.ball 0 1)`.
- **Amended formalization**:
  `IsClosedDiscBlaschke` and `IsBlaschkeOfDegree` (`Papers/arxiv-2101.03559/BlaschkeFactorization.lean`)
  require continuity on `Metric.closedBall (0 : ℂ) 1`, holomorphicity on `Metric.ball (0 : ℂ) 1`,
  and boundary values in `Metric.sphere (0 : ℂ) 1`, which characterizes `e^{iθ} ∏_{j=1}^d ...`
  for all $d \ge 0$ (`isBlaschkeOfDegree_iff_exists_blaschkeProduct`) and implies
  `Set.MapsTo B (Metric.ball 0 1) (Metric.ball 0 1)` precisely for $d \ge 1$
  (`IsBlaschkeOfDegree.mapsTo_ball`).

---

### 2. Boundary-Pole Cancellation in the Cayley-Sum Blaschke Lemma (Lemma 2.3)

- **Source location**: `main.tex:324-331`
  (Lemma 2.3).
- **Verbatim source statement**:
  > Let $\sigma_1,\ldots,\sigma_n\in\de\D$ be distinct points, $a_1,\ldots,a_n\in\R^+$ and
  > $B\in\mathcal{B}_d$ for some $n\ge 1$ and~$d\ge 0$. If $B\not\equiv 1$ define $h\colon\D\to\C$
  > by $\frac{1+h(z)}{1-h(z)}=\sum_{j=1}^n a_j\frac{\sigma_j+z}{\sigma_j-z}+\frac{1+B(z)}{1-B(z)}$.
  > Then $h\in\mathcal{B}_{n+d}$.
- **Note**:
  When $B$ has nontangential boundary value $B(\sigma_j) = 1$ at $k \ge 1$ of the poles $\sigma_j$,
  the linear factor $(\sigma_j - z)$ cancels between $1 - B(z)$ and the denominator of
  $\sum_{j=1}^n a_j \frac{\sigma_j + z}{\sigma_j - z}$ (as observed in the proof at line 362,
  "also when $B(\sigma_j)=1$"). Consequently $h$ is a finite Blaschke product of exact degree
  $n + d - k$ rather than $n + d$.
- **Compiling counterexample**:
  `Papers.arxiv_2101_03559.cayley_sum_blaschke_counterexample`
  (`Papers/arxiv-2101.03559/BlaschkeDecomp.lean`), taking $n = 1$, $d = 1$, $\sigma_1 = 1$,
  $a_1 = 1$, and $B(z) = z$ (which satisfies $B(1) = 1$): the Cayley sum yields
  $h(z) = (1 + 3z)/(3 + z)$, which has `IsBlaschkeOfDegree h 1` and
  `¬ IsBlaschkeOfDegree h (1 + 1)`.
- **Amended formalization**:
  `isBlaschkeOfDegree_cayley_sum` and `isBlaschkeOfDegree_cayley_sum_sub`
  (`Papers/arxiv-2101.03559/BlaschkeDecomp.lean`) prove the exact degree formula
  $\deg(h) = n + d - \#\{j : B(\sigma_j) = 1\}$, and `blaschkeOfDegree_add_of_cayley_sum`
  recovers $\deg(h) = n + d$ under the sharp non-cancellation condition $B(\sigma_j) \ne 1$ for
  all $j$.

---

### 3. Inverted Unimodular Factor in $\gamma^*(z, w)$ for Disc Automorphisms

- **Source location**: `main.tex:386-392` (Section 2.2).
- **Verbatim source statement**:
  > In particular, if $\gamma\in\Aut(\D)$ is given by $\gamma(z)=e^{i\theta}\frac{z-a}{1-\bar{a}z}$
  > then it is easy to check that $\gamma^*(z,w)= e^{i\theta}\frac{1-\bar{a}w}{1-a\bar{w}}$.
- **Note**:
  Direct algebraic simplification of
  $\frac{\gamma(z) - \gamma(w)}{1 - \overline{\gamma(w)}\gamma(z)} \big/ \frac{z - w}{1 - \overline{w}z}$
  yields the conjugate-inverted unimodular factor
  $\gamma^*(z, w) = e^{i\theta} \frac{1 - a\overline{w}}{1 - \overline{a}w}$, which is the
  reciprocal of the printed ratio whenever $\operatorname{Im}(a\overline{w}) \ne 0$.
- **Compiling counterexample**:
  `Papers.arxiv_2101_03559.hypDiffQuot_blaschkeProduct_singleton_counterexample`
  (`Papers/arxiv-2101.03559/HyperbolicQuotient.lean`), evaluating at $e^{i\theta} = 1$, $a = i/2$,
  and $z = w = 1/2$, where $\gamma^*(1/2, 1/2) = (4 - i)/(4 + i)$ differs in imaginary part from
  $(1 - \overline{a}w)/(1 - a\overline{w}) = (4 + i)/(4 - i)$.
- **Amended formalization**:
  `hypDiffQuot_blaschkeProduct_singleton` (`Papers/arxiv-2101.03559/HyperbolicQuotient.lean`)
  proves the exact formula
  `hypDiffQuot (Complex.blaschkeProduct u {a}) z w = u * (1 - a * starRingEnd ℂ w) / (1 - starRingEnd ℂ a * w)`.

---

### 4. Spurious $\overline{f(\sigma)}$ Factors and Strict-Inequality Locus in Mercer's Disc Formula (Remark 3.8)

- **Source location**: `main.tex:792-805`
  (Remark 3.8).
- **Verbatim source statement**:
  > Then for all $z\in\D$ we have $|f(z)-c_w(z)|<r_w(z)$, where
  > $c_w(z)=\overline{f(\sigma)}f^*(\sigma,w)\phi_{w}(z)\frac{1-|f(w)|^2}{\bigl(1-\overline{f(w)}f^*(\sigma,w)\phi_{w}(z)\bigr)^2}\frac{\hat\beta}{\hat\beta L+\Lambda}+\overline{f(\sigma)}\phi_{f(w)}\bigl(f^*(\sigma,w)\phi_{w}(z)\bigr)$.
- **Note**:
  1. The printed center $c_w(z)$ includes two spurious factors of $\overline{f(\sigma)}$ (arising
     from normalizing $f(\sigma) = 1$ in the horocycle-image computation). When $f(\sigma) \ne 1$,
     the disk is rotated away from $f(z)$.
  2. Strict inequality $|f(z) - c_w(z)| < r_w(z)$ cannot hold at $z = w$ (where $\phi_w(w) = 0$
     gives $r_w(w) = 0$, so $|f(w) - c_w(w)| = 0 \not< 0$), nor when $f \in \mathcal{B}_1 \cup \mathcal{B}_2$
     (where the 2-point Julia inequality is an equality).
- **Compiling counterexample**:
  `Papers.arxiv_2101_03559.mercer_printed_center_counterexample`
  (`Papers/arxiv-2101.03559/TwoPointJulia.lean`), showing for $f(z) = -z^3$, $\sigma = 1$,
  $w = 1/2$, and $z = 49/100 \ne w$ (where $f(1) = -1 \ne 1$) that `mercerRadius f 1 w w = 0`
  and `¬ ‖f z - cPrinted‖ ≤ mercerRadius f 1 w z`.
- **Amended formalization**:
  `mercerCenter` and `mercerRadius` (`Papers/arxiv-2101.03559/TwoPointJulia.lean`) omit the
  two spurious $\overline{f(\sigma)}$ factors; `norm_sub_mercerCenter_le` proves
  `|f(z) - mercerCenter f σ w z| ≤ mercerRadius f σ w z` for all $z \in \D$, and
  `norm_sub_mercerCenter_lt` proves strict inequality whenever $z \ne w$ and $f$ is not a
  Blaschke product of degree $\le 2$.

---

### 5. Missing Factor of `2` in $(\Delta_0 f)''(0)$ (`Section 4`)

- **Source location**: `main.tex:1289-1291` (Section 4).
- **Verbatim source statement**:
  > $(\Delta_{0}f)''(0)=\frac{1}{1-|f(0)|^2}\biggl[\frac{1}{3}f'''(0)+2\overline{f(0)}f^h(0)f''(0)+\overline{f(0)}^2f^h(0)^2f'(0)\biggr]\;.$
- **Note**:
  Differentiating $(\Delta_0 f)(z) = \frac{f(z) - f(0)}{z (1 - \overline{f(0)} f(z))}$ twice at
  $z = 0$ produces a coefficient of $2$ on the third bracketed term as well:
  $(\Delta_0 f)''(0) = \frac{1}{1 - |f(0)|^2}\left[\frac{1}{3}f'''(0) + 2\overline{f(0)} f^h(0) f''(0) + 2\overline{f(0)}^2 f^h(0)^2 f'(0)\right]$.
- **Compiling counterexample**:
  `Papers.arxiv_2101_03559.iteratedDeriv_two_hypDiffQuot_zero_counterexample`
  (`Papers/arxiv-2101.03559/IteratedQuotientJet.lean`), showing for $f(z) = (1 + z)/2$ that
  `iteratedDeriv 2 (fun z ↦ hypDiffQuot f z 0) 0 = 4 / 27`, whereas the printed un-doubled
  formula evaluates to `2 / 27`.
- **Amended formalization**:
  `iteratedDeriv_two_hypDiffQuot_zero_zero` and `hypDeriv_iterHypDiffQuot_two_zero_zero`
  (`Papers/arxiv-2101.03559/IteratedQuotientJet.lean`) prove the exact second-order formula with
  the factor $2\overline{f(0)}^2 f^h(0)^2 f'(0)$ and the resulting expression for
  $(\Delta_{0,0} f)^h(0)$.

---

### Minor Typographical Note

- In Section 4 (`main.tex:975`), the left-hand side of the recursive
  boundary dilation display prints $\beta_{\Delta_{w_1,\ldots,w_k} f}(\sigma)$ with reversed
  subscript order instead of $\beta_{\Delta_{w_k,\ldots,w_1} f}(\sigma)$, whereas the surrounding
  text and right-hand side (lines 972, 976, 980, 982) use $\Delta_{w_k,\ldots,w_1} f$. The
  consistent ordering is formalized in `boundaryDilationVal_iterHypDiffQuot_cons` and
  `boundaryDilationVal_iterHypDiffQuotTuple_succ_castSucc` (`Papers/arxiv-2101.03559/MultipointJulia.lean`).

## Source & Attribution

- **Title**: *Multipoint Julia theorems*
- **Author(s)**: Marco Abate
- **Copyright**: Copyright © 2021 Marco Abate (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03559 (`arXiv:2101.03559v1`); DOI: https://doi.org/10.4171/rlm/950; Rendiconti Lincei - Matematica e Applicazioni
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Foundations

- **Formalized scope**: Every definition, lemma, proposition, theorem, corollary, and remark
  with mathematical content in the compiled LaTeX source `main.tex`
  (Sections 1–4, lines 66–1826, up to `\end{document}`) is formalized and proved in `Papers/arxiv-2101.03559/`.
- **Axioms**: Every declaration in `Papers.arxiv_2101_03559` depends solely on the standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external
  megatheorems.
- **Canonical carriers**: Built directly on `Metric.ball (0 : ℂ) 1`, `Metric.sphere (0 : ℂ) 1`,
  `OnePoint ℂ`, `Complex.horocycleRegion` (`PaperLib.Analysis.Complex.WolffDenjoy`),
  `Complex.stolzRegion`, `Complex.HasNontangentialLimit`, `Complex.lowerDilationLim`, and
  `Complex.julia_caratheodory_eq` (`PaperLib.Analysis.Complex.AngularDerivative`),
  `Complex.blaschkeFactor` and `Complex.blaschkeProduct`
  (`PaperLib.Dynamics.Complex.BlaschkeProduct`), and `TauCeti.hyperbolicDist` plus the
  Schwarz–Pick and disc-automorphism modules (`TauCeti.Analysis.Complex.Conformal.*`).
- **Formalization notes**: Five compiled statement discrepancies (and one subscript-order typo) in
  `arXiv:2101.03559` are documented with compiling genuine-carrier counterexamples and sharp
  amended theorems in `## Formalization Notes`.

---

## Module Architecture (`10` Leaf Modules + Re-Export Umbrella)

- Umbrella: `Papers/arxiv-2101.03559.lean`
1. `BlaschkeFactorization.lean`: unit-disc automorphisms `IsDiscAut`, finite Blaschke products
   `IsClosedDiscBlaschke` / `IsBlaschkeOfDegree` / `IsFiniteBlaschke`, zero-multiplicity counting
   `discZeroCount`, unimodular nontangential boundary limits, elementary Blaschke factorization
   (Definition 2.1, Lemma 2.2, Eq. (7)), right composition
   with automorphisms, multiplication additivity, and Note 1 (`blaschkeOfDegree_zero_not_mapsTo_ball`).
2. `BlaschkePolynomial.lean`: numerator and denominator polynomials `blaschkeNum` and
   `blaschkeDen`, reciprocal-conjugate reflection `conjReflect`, degree preservation under left
   composition with disc automorphisms (Lemma 2.2), and the `≤ d` bound on
   nontangential boundary `1`-fibers.
3. `BlaschkeDecomp.lean`: Cayley-sum rational inner construction `cayleySumBlaschke`, exact
   cancellation-aware degree theorem `isBlaschkeOfDegree_cayley_sum` (`d + S.card = n + d - T.card`),
   non-cancelling `n + d` specialization (Lemma 2.3), and Note 2 (`cayley_sum_blaschke_counterexample`).
4. `ClassicalJulia.lean`: horocycle Euclidean geometry (Definition 2.6), boundary dilation
   coefficient `boundaryDilation` / `boundaryDilationVal` (Definition 2.7, Remark 2.8),
   liminf formula (Proposition 2.9), lower bound and rotation rigidity (Lemma 2.10),
   Stolz regions and extended `OnePoint ℂ` nontangential limits (Definition 2.13,
   Definition 2.14), classical Julia lemma with equality rigidity (Theorem 1.3,
   Theorem 2.11), radial limit formulas (Corollary 2.12), and the
   Julia–Wolff–Carathéodory theorem (Theorem 2.15).
5. `HyperbolicQuotient.lean`: classical Schwarz–Pick contraction and rigidity (Eq. (1)),
   hyperbolic derivative `hypDeriv` and hyperbolic difference quotient `hypDiffQuot`, Note 3
   (`hypDiffQuot_blaschkeProduct_singleton_counterexample`), Blaschke degree reduction
   (Proposition 2.5), iterated hyperbolic difference quotients `iterHypDiffQuot` /
   `iterHypDiffQuotTuple` (Definition 4.1), Beardon–Minda 3-point Schwarz–Pick lemma
   (Theorem 1.1), and Baribeau–Rivard–Wegert multipoint Schwarz–Pick lemma (Theorem 1.2).
6. `BoundaryCayley.lean`: Cayley transform real-part identities, inverse Cayley map, partial-fraction
   Cayley identity for finite Blaschke products, and the master multipoint boundary-`1`
   Herglotz–Cayley inequality and Blaschke-degree rigidity theorem (Eq. (29),
   Eq. (53)).
7. `IteratedQuotientJet.lean`: Taylor-jet evaluations of `hypDiffQuot` and `iterHypDiffQuot`
   at `0` and at a multiplicity-`k` interior fixed point `z₀` (Eq. (27),
   Eq. (41), Eq. (46), Eq. (49)), plus Note 5
   (`iteratedDeriv_two_hypDiffQuot_zero_counterexample`).
8. `TwoPointJulia.lean`: boundary nontangential limits `hypDiffQuotBoundary`
   (Lemma 3.1, Definition 3.2, Remark 3.3), boundary dilation
   formula `hypBoundaryDilationVal` (Proposition 1.4, Proposition 3.4, Definition 3.5),
   Osserman's bound (Corollary 3.6), the 2-point Julia lemma (Theorem 3.7),
   Mercer's Euclidean disc form and Note 4 (Remark 3.8,
   `mercer_printed_center_counterexample`), 2-point Julia–Wolff–Carathéodory (Corollary 3.9),
   and the origin-fixing 2-point Julia corollary (Corollary 3.10).
9. `MultipointJulia.lean`: recursive boundary dilation and limit formulas for `iterHypDiffQuot`,
   the multipoint Julia lemma (Theorem 1.5, Theorem 4.2), multipoint boundary
   dilation lower bounds (Theorem 1.6, Theorem 4.3, Remark 4.4),
   norm-only and Mercer 2018 bounds (Corollary 4.5, Remark 4.6),
   origin-centered finite and infinite series bounds (Corollary 1.7, Corollary 4.7,
   Remark 4.8, Corollary 4.9), and explicit `k = 1, 2, 3` higher-derivative bounds.
10. `CowenPommerenke.lean`: classical Cowen–Pommerenke inequality (Theorem 1.8,
    Proposition 3.11), origin-fixing 3-point Julia proposition (Proposition 4.10), order-`k`
    origin-vanishing multipoint Julia proposition (Proposition 4.11), general multiplicity-`k`
    interior fixed-point Cowen–Pommerenke theorem (Theorem 1.9, Theorem 4.12),
    `k = 1` reduction (Remark 4.14), origin specialization (Corollary 1.10,
    Corollary 4.13), and intended-domain non-vacuity witnesses (`nonvacuous_cowen_pommerenke_multipoint_equality`,
    `nonvacuous_cowen_pommerenke_multipoint_strict`).

---

## Source Correspondence Table (`main.tex`)

| Source item (`main.tex`) | Lines | Lean declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Eq. (1) (Strict Schwarz–Pick) | `74–77` | `hyperbolicDist_map_le`, `exists_hyperbolicDist_map_eq_iff_isDiscAut`, `forall_hyperbolicDist_map_eq_iff_isDiscAut`, `hyperbolicDist_map_lt_of_not_isDiscAut` | `HyperbolicQuotient.lean` |
| Theorem 1.1 (Beardon–Minda, 2004) | `95–102` | `three_point_schwarz_pick`, `three_point_schwarz_pick_eq_exists_iff`, `three_point_schwarz_pick_eq_forall_iff` | `HyperbolicQuotient.lean` |
| Theorem 1.2 (Baribeau–Rivard–Wegert, 2009) | `116–123` | `multipoint_schwarz_pick`, `multipoint_schwarz_pick_eq_exists_iff`, `multipoint_schwarz_pick_eq_forall_iff` | `HyperbolicQuotient.lean` |
| Theorem 1.3 & Eq. (2) (Julia, 1920) | `127–141` | `julia_lemma_existsUnique`, `julia_ineq_nontangentialVal`, `julia_eq_at_one_iff_forall`, `julia_eq_iff_bijOn` | `ClassicalJulia.lean` |
| Proposition 1.4 | `156–163` | `boundaryDilationVal_hypDiffQuot_eq`, `exists_boundaryDilation_hypDiffQuot_lt_top_iff`, `forall_boundaryDilation_hypDiffQuot_lt_top_iff` | `TwoPointJulia.lean` |
| Theorem 1.5 & Eq. (3) | `167–176` | `multipoint_julia`, `multipoint_julia_eq_exists_iff`, `multipoint_julia_eq_forall_iff`, `multipoint_julia_eq_exists_iff_forall` | `MultipointJulia.lean` |
| Theorem 1.6 & Eq. (5) | `185–193` | `multipoint_dilation_lower_bound`, `multipoint_dilation_lower_bound_eq_exists_iff`, `multipoint_dilation_lower_bound_eq_forall_iff`, `multipoint_dilation_lower_bound_eq_exists_iff_forall` | `MultipointJulia.lean` |
| Corollary 1.7 | `197–205` | `multipoint_dilation_origin_left_le`, `multipoint_dilation_origin_right_le`, `multipoint_dilation_origin_le`, `multipoint_dilation_origin_eq_iff` | `MultipointJulia.lean` |
| Theorem 1.8 & Eq. (6) (Cowen–Pommerenke, 1982) | `216–224` | `cowen_pommerenke`, `cowen_pommerenke_eq_iff` | `CowenPommerenke.lean` |
| Theorem 1.9 | `229–243` | `cowen_pommerenke_multipoint`, `cowen_pommerenke_multipoint_eq_iff` | `CowenPommerenke.lean` |
| Corollary 1.10 | `248–260` | `cowen_pommerenke_multipoint_zero`, `cowen_pommerenke_multipoint_zero_eq_iff` | `CowenPommerenke.lean` |
| Definition 2.1 (Blaschke products) | `277–281` | `IsClosedDiscBlaschke`, `discZeroCount`, `IsBlaschkeOfDegree`, `IsFiniteBlaschke`, `finite_zeros_of_isClosedDiscBlaschke`, `blaschkeOfDegree_zero_not_mapsTo_ball` | `BlaschkeFactorization.lean` |
| Lemma 2.2 & Eq. (7) | `283–315` | `isBlaschkeOfDegree_iff_exists_blaschkeProduct`, `isBlaschkeOfDegree_iff_exists_fin_prod`, `isBlaschkeOfDegree_one_iff_isDiscAut`, `IsBlaschkeOfDegree.comp_isDiscAut`, `IsDiscAut.comp_isBlaschkeOfDegree` | `BlaschkeFactorization.lean`, `BlaschkePolynomial.lean` |
| Lemma 2.3 | `324–365` | `cayleySumBlaschke`, `isBlaschkeOfDegree_cayley_sum`, `isBlaschkeOfDegree_cayley_sum_sub`, `blaschkeOfDegree_add_of_cayley_sum`, `cayley_sum_blaschke_counterexample` | `BlaschkeDecomp.lean` |
| Definition 2.4 & Section 2.2 (`hypDeriv`, `hypDiffQuot`) | `369–393` | `hypDeriv`, `hypDiffQuot`, `blaschkeFactor_mul_hypDiffQuot`, `analyticOnNhd_hypDiffQuot`, `norm_hypDiffQuot_le_one`, `hypDiffQuot_blaschkeProduct_singleton`, `hypDiffQuot_blaschkeProduct_singleton_counterexample` | `HyperbolicQuotient.lean` |
| Proposition 2.5 & Eq. (8) | `395–411` | `isBlaschkeOfDegree_iff_forall_hypDiffQuot`, `isBlaschkeOfDegree_iff_exists_hypDiffQuot` | `HyperbolicQuotient.lean` |
| Definition 2.6 & Eq. (9) | `440–452` | `horocycleRegion_eq_euclidean_ball` (on `Complex.horocycleRegion`) | `ClassicalJulia.lean` |
| Definition 2.7, Eq. (10), Eq. (11) | `454–467` | `boundaryDilationPair`, `boundaryDilation`, `boundaryDilationVal` | `ClassicalJulia.lean` |
| Remark 2.8 | `469–482` | `mapsTo_horocycleRegion_of_boundaryDilationPair_eq`, `eq_of_boundaryDilationPair_lt_top` | `ClassicalJulia.lean` |
| Proposition 2.9 | `486–493` | `boundaryDilation_eq_lowerDilationLim`, `boundaryDilation_eq_liminf` | `ClassicalJulia.lean` |
| Lemma 2.10, Eq. (12), Eq. (13) | `497–510` | `le_dilation_quotient`, `le_boundaryDilation`, `dilation_quotient_eq_at_one_iff_forall`, `dilation_quotient_eq_iff_rotation`, `forall_dilation_quotient_eq_iff_rotation` | `ClassicalJulia.lean` |
| Theorem 2.11, Eq. (14), Eq. (15) | `514–534` | `existsUnique_boundaryDilationPair_lt_top`, `julia_lemma_existsUnique`, `julia_ineq_nontangentialVal`, `julia_horocycle_mapsTo`, `julia_eq_at_one_iff_forall`, `julia_eq_iff_bijOn` | `ClassicalJulia.lean` |
| Corollary 2.12 | `538–571` | `tendsto_radial_dilation_eq_boundaryDilation`, `tendsto_radial_sq_dilation_eq_boundaryDilation`, `tendsto_radial_dilation_eq_boundaryDilationVal`, `tendsto_radial_sq_dilation_eq_boundaryDilationVal` | `ClassicalJulia.lean` |
| Definition 2.13 & Definition 2.14 | `590–610` | `stolzRegion_eq_empty_of_le_one`, `stolzRegion_nonempty_of_one_lt`, `HasExtendedNontangentialLimit`, `nontangentialVal` | `ClassicalJulia.lean` |
| Theorem 2.15, Eq. (18), Eq. (19) (JWC) | `619–633` | `julia_wolff_caratheodory_of_lt_top`, `julia_wolff_caratheodory_of_eq_top`, `julia_wolff_caratheodory_of_hasNontangentialLimit_div` | `ClassicalJulia.lean` |
| Lemma 3.1, Definition 3.2, Remark 3.3 | `640–673` | `hasNontangentialLimit_hypDiffQuot`, `hypDiffQuotBoundary`, `hypDiffQuotBoundary_mem_sphere`, `hasNontangentialLimit_hypDiffQuot_snd`, `hasNontangentialLimit_hypDiffQuotBoundary` | `TwoPointJulia.lean` |
| Proposition 3.4 & Definition 3.5 | `675–726` | `lowerDilationLim_hypDiffQuot_eq`, `liminf_hypDiffQuot_eq`, `boundaryDilation_hypDiffQuot_eq`, `boundaryDilationVal_hypDiffQuot_eq`, `hypBoundaryDilationVal`, `hypBoundaryDilation` | `TwoPointJulia.lean` |
| Corollary 3.6 & Eq. (21) | `730–762` | `boundaryDilationVal_mul_ge_of_ne_zero`, `osserman_boundaryDilationVal_ge` | `TwoPointJulia.lean` |
| Theorem 3.7 & Eq. (23) | `770–790` | `two_point_julia`, `two_point_julia_eq_exists_iff`, `two_point_julia_eq_forall_iff` | `TwoPointJulia.lean` |
| Remark 3.8 (Mercer Euclidean disc) | `792–811` | `mercerCenter`, `mercerRadius`, `norm_sub_mercerCenter_le`, `norm_sub_mercerCenter_lt`, `mercer_printed_center_counterexample` | `TwoPointJulia.lean` |
| Corollary 3.9 | `815–826` | `two_point_jwc_quotient`, `two_point_jwc_deriv` | `TwoPointJulia.lean` |
| Corollary 3.10, Eq. (24)–Eq. (26), Eq. (27) | `830–862` | `two_point_julia_zero_ne`, `two_point_julia_zero_deriv`, `two_point_julia_zero_fixed`, `two_point_julia_zero_eq_exists_iff`, `two_point_julia_zero_eq_forall_iff` | `TwoPointJulia.lean` |
| Proposition 3.11, Eq. (28), Eq. (29) | `870–952` | `cowen_pommerenke_zero_re`, `cowen_pommerenke_zero_norm`, `cowen_pommerenke`, `cowen_pommerenke_eq_iff` | `CowenPommerenke.lean` |
| Definition 4.1 & recursive formulas | `963–983` | `iterHypDiffQuot`, `iterHypDiffQuotTuple`, `boundaryDilation_iterHypDiffQuot_lt_top`, `boundaryDilationVal_iterHypDiffQuot_cons`, `nontangentialVal_iterHypDiffQuot_cons` | `HyperbolicQuotient.lean`, `MultipointJulia.lean` |
| Theorem 4.2 & Eq. (33) | `986–1006` | `multipoint_julia`, `multipoint_julia_eq_exists_iff`, `multipoint_julia_eq_forall_iff`, `multipoint_julia_eq_exists_iff_forall` | `MultipointJulia.lean` |
| Theorem 4.3 & Remark 4.4 | `1012–1129` | `multipoint_dilation_lower_bound`, `multipoint_dilation_lower_bound_eq_exists_iff`, `multipoint_dilation_lower_bound_eq_forall_iff`, `multipoint_dilation_lower_bound_strictMono` | `MultipointJulia.lean` |
| Corollary 4.5 & Remark 4.6 | `1133–1154` | `multipoint_dilation_lower_bound_norm`, `multipoint_dilation_lower_bound_norm_eq_iff`, `mercer_2018_bound` | `MultipointJulia.lean` |
| Corollary 4.7 & Remark 4.8 | `1156–1179` | `multipoint_dilation_origin_left_le`, `multipoint_dilation_origin_right_le`, `multipoint_dilation_origin_le`, `multipoint_dilation_origin_eq_iff` | `MultipointJulia.lean` |
| Corollary 4.9 & small-`k` formulas (Eq. (39), Eq. (40), Eq. (41)) | `1181–1291` | `summable_multipoint_dilation_sharp_series`, `multipoint_dilation_tsum_le`, `multipoint_dilation_origin_tsum_le`, `iteratedDeriv_two_hypDiffQuot_zero_zero`, `dilation_lower_bound_deg_one`, `dilation_lower_bound_deg_two_origin`, `dilation_lower_bound_deg_three_origin_norm` | `IteratedQuotientJet.lean`, `MultipointJulia.lean` |
| Proposition 4.10, Eq. (42), Eq. (43) | `1452–1498` | `three_point_julia_zero_ne`, `three_point_julia_zero_deriv`, `three_point_julia_zero_eq_exists_iff`, `three_point_julia_zero_eq_forall_iff` | `CowenPommerenke.lean` |
| Proposition 4.11, Eq. (44), Eq. (45), Eq. (46) | `1512–1541` | `multipoint_julia_zero_ne`, `multipoint_julia_zero_deriv`, `multipoint_julia_zero_eq_exists_iff`, `multipoint_julia_zero_eq_forall_iff` | `CowenPommerenke.lean` |
| Theorem 4.12, Eq. (47), Eq. (48), Eq. (49)–Eq. (53) | `1632–1795` | `iterHypDiffQuot_replicate_apply_self`, `cowen_pommerenke_multipoint_re`, `cowen_pommerenke_multipoint`, `cowen_pommerenke_multipoint_eq_iff` | `IteratedQuotientJet.lean`, `CowenPommerenke.lean` |
| Corollary 4.13 & Remark 4.14 | `1797–1826` | `cowen_pommerenke_multipoint_zero`, `cowen_pommerenke_multipoint_zero_eq_iff`, `fixedPt_boundary_condition_one` | `CowenPommerenke.lean` |
