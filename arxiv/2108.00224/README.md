# Clairaut's Theorem on Rotational Surfaces in Pseudo-Euclidean 4-Space with Index 2 (`arXiv:2108.00224`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fatma Almaz and Mihriban Alyamaç Külahcı, *The Clairaut's theorem on rotational surfaces in pseudo Euclidean 4-space with index 2* (`arXiv:2108.00224`).

All definitions, intermediate constructions, theorem statements, proofs, non-vacuity witnesses, and formalization notes counterexamples live inside `namespace Papers.arxiv_2108_00224` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The notes below record statement discrepancies and typographical issues identified in `main.tex` (`arXiv:2108.00224v5`, submitted 2021-07-31, updated 2023-07-04, `LastRevised` 2023-01-21) during Lean 4 formalization, together with the amended statements and explicit formal counterexamples verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All counterexamples below are constructed on genuine `Mathlib`/`TauCeti`/`PaperLib` carriers satisfying the standing smoothness, regularity, and nondegeneracy hypotheses of the source preprint.

---

### 1. Section 2, Theorem 1 (`main.tex`, lines 285--293): Classical Clairaut's Theorem

- **Note**: The converse statement omits the constant-speed (e.g. unit-speed) parametrization requirement on $\xi$. Without constant speed, any non-affine strictly monotone reparametrization of a meridian has $\rho \sin \theta \equiv 0$ constant, strictly positive speed, and no subinterval contained in a parallel, yet is not a geodesic. In addition, the forward angle relation $\rho \sin\theta = \mathrm{const}$ requires nonzero velocity so the angle $\theta$ is well-defined (whereas the angular momentum $r(u)^2 \dot{v}$ is constant along all geodesics).
- **Counterexample**: `Papers.arxiv_2108_00224.classicalClairaut_converse_false_without_constantSpeed` (`ClassicalClairaut.lean`, re-exported as `classicalClairaut_converse_erratum` in `ErrataWitnesses.lean`), using the $C^\infty$ regular curve $t \mapsto (t^2, 0)$ on $(1/2, 1)$ on the unit 2-sphere.
- **Amended formalization**: `classicalClairaut_angularMomentum_const`, `classicalClairaut_forward` (requiring nonzero velocity), and `classicalClairaut_converse` (including constant speed `c₀` and the no-parallel-subinterval condition).

---

### 2. Section 2, Theorem 3 (`main.tex`, lines 317--454): Rotational Surfaces $S_{14}, S_{23}, S_{56}$

#### 2.1 Theorem 3(1) — Hyperbolic surface $S_{14}$ (`main.tex`, lines 339--354)

- **Note**: Writing $A_1 = \sqrt{f_4^2 \dot{\alpha}^2 - f_1^2 \dot{x}^2}$ and $B_1 = \sqrt{-f_1'^2 + f_4'^2}$, the printed Gaussian curvature $K$ and mean curvature vector $H$ omit powers of $A_1$ and $B_1$ (printing denominators $A_1^2, B_1^2$ in $K$ instead of $A_1^4 B_1^2, A_1^2 B_1^4$, and $2A_1, 2B_1$ in $H$ instead of $2A_1^3, 2A_1^2 B_1, 2B_1^3$), print $\ddot{x}\dot{\alpha} + \dot{x}\ddot{\alpha}$ instead of $-(\ddot{x}\dot{\alpha} - \dot{x}\ddot{\alpha})$ on $e_3$, place the term $(f_4' f_1 \dot{x}^2 - f_1' f_4 \dot{\alpha}^2)$ on $e_3$ instead of $e_4$, and reverse the sign of $(f_1' f_4'' - f_1'' f_4')$ on $e_4$.
- **Counterexample**: `Papers.arxiv_2108_00224.s14_curvature_paper_erratum` (`ErrataWitnesses.lean`), comparing the printed expressions `s14KPaper` and `s14HPaper` against the exact Gauss-equation curvature and mean curvature vector on an explicit $C^\infty$ nondegenerate surface.
- **Amended formalization**: `s14GaussianCurvature_eq` and `s14MeanCurvVec_eq` (`RotationalSurface14.lean`).

#### 2.2 Theorem 3(2) — Hyperbolic surface $S_{23}$ (`main.tex`, lines 380--406)

- **Discrepancies**:
  1. The printed normal vectors $e_3$ and $e_4$ (`s23E3Paper`, `s23E4Paper`) are not orthogonal to the tangent vectors $\partial_t S_{23}$ and $\partial_s S_{23}$ in $E_2^4$: their inner products equal $2 f_1 f_2 \dot{y}\dot{z} / A_2$ and $-2 f_1' f_2' / B_2$, respectively (`e24Inner_coordPartial0_s23E3Paper`, `e24Inner_coordPartial1_s23E4Paper`). Negating coordinates $0$ and $3$ yields an adapted pseudo-orthonormal frame (`s23Frame`).
  2. Writing $A_2 = \sqrt{f_2^2 \dot{z}^2 + f_1^2 \dot{y}^2}$ and $B_2 = \sqrt{f_1'^2 + f_2'^2}$, the printed $K$ and $H$ omit powers of $A_2, B_2$, print $+$ instead of $-$ in $(f_1 f_2' - f_1' f_2)$, $(f_1'' f_2' - f_1' f_2'')$, and $(\dot{y}\ddot{z} - \ddot{y}\dot{z})$, and reverse overall signs.
- **Counterexamples**: `s23_paper_normal_erratum_witness` (`RotationalSurface23.lean`, re-exported as `s23_paper_normal_erratum`) and `s23_curvature_paper_erratum` (`ErrataWitnesses.lean`, comparing `s23KPaper`, `s23HPaper` with the exact curvatures).
- **Amended formalization**: `isPseudoOrthonormalFrame_s23Frame`, `s23GaussianCurvature_eq`, and `s23MeanCurvVec_eq` (`RotationalSurface23.lean`).

#### 2.3 Theorem 3(3) — Elliptic surface $S_{56}$ (`main.tex`, lines 425--444)

- **Note**: Writing $A_3 = \sqrt{f_4^2 \dot{\theta}^2 - f_2^2 \dot{\beta}^2}$ and $B_3 = \sqrt{f_4'^2 - f_2'^2}$, the printed $K$ and $H$ omit powers of $A_3, B_3$, negate the first term of $K$, include a spurious square on $(f_4' f_2 \dot{\beta}^2 - f_2' f_4 \dot{\theta}^2)$ in the second term of $K$, and reverse the sign of $(f_4' f_2 \dot{\beta}^2 - f_2' f_4 \dot{\theta}^2)$ in $H$.
- **Counterexample**: `Papers.arxiv_2108_00224.s56_curvature_paper_erratum` (`ErrataWitnesses.lean`), comparing `s56KPaper` and `s56HPaper` against the exact curvatures.
- **Amended formalization**: `s56GaussianCurvature_eq` and `s56MeanCurvVec_eq` (`RotationalSurfaces.lean`).

---

### 3. Section 3.1 (`main.tex`, lines 462--720): Hyperbolic Surface $\Upsilon^1$ (Theorems 4 and 5)

1. **$t$-coordinate Euler--Lagrange equation (`main.tex`, lines 544--545, 602--603, 623--624)**:
   - **Note**: The right-hand side omits the factor $2$ on $f_4' f_4 \dot{\alpha}^2$, and line 602 prints $+2\ddot{t}$ instead of $-2\ddot{t}$ on the left-hand side. The exact Euler--Lagrange equation for $L = f_1^2 \dot{x}^2 - f_4^2 \dot{\alpha}^2 - \dot{t}^2$ is $\frac{d}{ds}(-2\dot{t}) = 2 f_1' f_1 \dot{x}^2 - 2 f_4' f_4 \dot{\alpha}^2$.
   - **Counterexample**: `upsilon1_el_erratum` (`ErrataWitnesses.lean`), evaluated on an explicit unit-speed timelike geodesic on $(f_1, f_4) = (\sinh, \cosh)$.
   - **Amended formalization**: `upsilon1_isPseudoGeodesicCurveOn_iff_eulerLagrange` (`Upsilon1.lean`).

2. **Timelike Clairaut angle parametrization `(3.4)` (`main.tex`, lines 575--586)**:
   - **Note**: Because the tangent frame $(N_x, N_\alpha, N_t)$ has signature $(+, -, -)$, the ansatz $(f_1 \dot{x}, f_4 \dot{\alpha}, \dot{t}) = (\cos\varphi_1, \cosh\theta_1 \sin\varphi_1, \sinh\theta_1 \sin\varphi_1)$ gives metric norm-squared $\cos^2\varphi_1 - \cosh(2\theta_1)\sin^2\varphi_1 \neq -1$ in general, and fails to represent genuine unit timelike tangent vectors such as $(\dot{x}, \dot{\alpha}, \dot{t}) = (1, 1, 0)$ at $t = \mathrm{arsinh} 2$ on $(f_1, f_4) = (\sinh, \cosh)$.
   - **Counterexamples**: `paper_eq_3_4_not_unit_timelike` (`Upsilon1.lean`) and `upsilon1_eq_3_4_unrepresentable_witness` (`ErrataWitnesses.lean`, bundled in `upsilon1_angle_ansatz_errata`).
   - **Amended formalization**: `IsUpsilon1TimelikeAngles` with $(c\sinh\varphi_1, c\cosh\varphi_1\cos\theta_1, c\cosh\varphi_1\sin\theta_1)$ satisfies $L = -c^2$ identically (`IsUpsilon1TimelikeAngles.lagrangian_eq`) and covers every $(+, -, -)$ timelike vector (`exists_upsilon1TimelikeAngles`, `exists_upsilon1TimelikeAngles_on`), with Branch 2 counterpart `IsUpsilon1AltTimelikeAngles`.

3. **Theorem 4 converse (`main.tex`, lines 656--668) and heuristic coordinate integrations (`main.tex`, lines 608--610, 641, 650)**:
   - **Note**: The converse requires constant Lagrangian speed $L = c_0$ in addition to having no open subinterval on which $t$ is constant; without constant speed, a non-affine reparametrization of a meridian is not a geodesic. (The intermediate displays on lines 608--610, 641, 650 also treat $f_1, f_4$ as constants and refer to $x, \alpha$ as constant instead of $2 f_1^2 \dot{x}, -2 f_4^2 \dot{\alpha}$.)
   - **Counterexample**: `upsilon1_converse_false_without_constantSpeed` (`ErrataWitnesses.lean`).
   - **Amended formalization**: `upsilon1_clairaut_forward`, `upsilon1_clairaut_forward_angles`, `upsilon1_clairaut_converse`, `upsilon1_clairaut_converse_angles`, and Branch 2 counterparts `upsilon1Alt_clairaut_*` (`Upsilon1.lean`).

4. **Theorem 5 general geodesic equations (`main.tex`, lines 702--703, 706--720)**:
   - **Note**: Both printed $dt/dx$ and $dt/d\alpha$ formulas omit the $\pm$ sign from taking a square root (so they fail whenever $\dot{t}/\dot{x} < 0$ or $\dot{t}/\dot{\alpha} < 0$). In addition, the printed $dt/d\alpha$ formula contains three algebraic slips: $f_2$ in place of $f_4$, $\tanh^2\theta_1$ in place of $\mathrm{sech}^2\theta_1 - 1$, and $\mathrm{sech}^2\varphi_1$ in place of $\mathrm{sech}^2\theta_1$, causing even the squared formula to fail after substituting $f_4$ for $f_2$.
   - **Counterexample**: `upsilon1_thm5_geodesic_erratum` (`GeodesicODEErrata.lean`), evaluated on the unit-speed timelike geodesic $\gamma(s) = (-\tfrac{1}{2}\log(3 - 2s), s, \sqrt{3 - 2s})$ over the unit-speed timelike profile $(f_1, f_4) = (t, 1)$ (`f₄'² - f₁'² = -1`, $L = -1$) with explicit reparametrizations $t(x) = e^{-x}$ and $t(\alpha) = \sqrt{3 - 2\alpha}$, simultaneously refuting the omitted $\pm$ sign in $dt/dx$ and both the squared magnitude and sign of $dt/d\alpha$.
   - **Amended formalization**: `upsilon1_geodesic_ode_paperParams` and `upsilon1_geodesic_ode_timelike` (`GeodesicODEs.lean`), proved directly for geodesics of `upsilon1Metric` (both coordinate derivative ratios and chain-rule local reparametrizations).

---

### 4. Section 3.2 (`main.tex`, lines 722--944): Hyperbolic Surface $\Upsilon^2$ (Theorems 6 and 7)

1. **$t$-coordinate Euler--Lagrange equation and metric typography (`main.tex`, lines 740--747, 755, 774, 800--801, 844--845)**:
   - **Note**: Lines 800 and 844 print $\frac{d}{ds}(2\dot{t}) = 2 f_1' f_1 \dot{y}^2 + 2 f_2' f_2 \dot{z}^2$ (and $\ddot{t} = \dots$) with the opposite sign on the LHS (lines 860--861 have the right sign $\frac{d}{ds}(-\dot{t})$). In addition, line 755 prints $\sinh x$ for $\sinh z$, line 774 prints $-f_4'^2$ for $-f_2'^2$, and the Branch 2 profile $(0, 0, f_3(t), f_4(t))$ lies in the spacelike $(\vartheta, \eta)$-plane ($f_3'^2 + f_4'^2 = 1$), giving $\Upsilon^2$ induced signature $(-, -, +)$ (faithfully handled by `upsilon2AltMetric` and `IsUpsilon2AltTimelikeAngles`).
   - **Counterexample**: `upsilon2_el_sign_erratum` (`Upsilon2.lean`), verified on an explicit regular strictly timelike geodesic over the unit-speed profile $f_1(t) = t, f_2(t) = 1$.
   - **Amended formalization**: `upsilon2_isPseudoGeodesicCurveOn_iff_eulerLagrange` (`Upsilon2.lean`).

2. **Timelike Clairaut angle parametrization `(3.13)` (`main.tex`, lines 837--839)**:
   - **Note**: Setting $\dot{t} = \cosh\varphi_2 \ge 1$ covers future-directed timelike vectors ($\dot{t} > 0$) but cannot represent past-directed unit timelike vectors such as $(0, 0, -1)$.
   - **Counterexample**: `upsilon2_eq_3_13_past_directed_erratum` (`Upsilon2.lean`).
   - **Amended formalization**: `IsUpsilon2TimelikeAngles` introduces the causal time-orientation sign $\sigma \in \{-1, 1\}$ with $\dot{t} = \sigma c \cosh\varphi_2$, proved universal over all timelike vectors in `exists_upsilon2TimelikeAngles` and `exists_upsilon2TimelikeAngles_on` (`Upsilon2.lean`), with Branch 2 counterpart `IsUpsilon2AltTimelikeAngles`.

3. **Theorem 6 converse (`main.tex`, lines 892--905)**:
   - **Note**: The converse omits the constant-speed hypothesis $L = c_0$ in addition to having no constant-$t$ open subinterval. (Heuristic coordinate integrations on lines 850--853, 877, 886 treat $f_1, f_2$ as constants.)
   - **Counterexample**: `upsilon2_converse_false_without_constantSpeed` (`Upsilon2.lean`), verified with unit-speed profile, regularity, and strict timelikeness.
   - **Amended formalization**: `upsilon2_clairaut_forward`, `upsilon2_clairaut_converse`, `upsilon2_clairaut_converse_angles`, and Branch 2 counterparts `upsilon2Alt_clairaut_*` (`Upsilon2.lean`).

4. **Theorem 7 general geodesic equations (`main.tex`, lines 919--944)**:
   - **Note**: Lines 919, 921, and 940 print $dt/dx$ in place of $dt/dy$; line 926 prints $f_4^2$ in place of $f_2^2$; and the positive-square-root forms omit the $\pm$ sign (equivalently the time-orientation factor $\sigma \in \{-1, 1\}$), so both printed RHS expressions have the opposite sign on past-directed timelike geodesics with $\dot{y}, \dot{z} > 0$ and $\dot{t} < 0$.
   - **Counterexample**: `upsilon2_thm7_geodesic_erratum` (`GeodesicODEErrata.lean`), evaluated on a past-directed unit-speed timelike geodesic ($\sigma = -1$, $L = -1$) over the unit-speed profile $(f_1, f_2) = (t, 1)$ with explicit reparametrizations $t(y) = (\sinh y)^{-1}$ and $t(z) = \sqrt{(\frac{5}{4}(3 - \frac{4}{3}z))^2 - 1}$, giving a counterexample to both printed $dt/dy$ and $dt/dz$ formulas simultaneously.
   - **Amended formalization**: `upsilon2_geodesic_ode` and signed `upsilon2_geodesic_ode_timelike` (`GeodesicODEs.lean`), proved directly for geodesics of `upsilon2Metric`.

---

### 5. Section 3.3 (`main.tex`, lines 946--1166): Elliptic Surface $\Upsilon^3$ (Theorems 8 and 9)

1. **$t$-coordinate Euler--Lagrange equation (`main.tex`, lines 1023--1024, 1069--1070)**:
   - **Note**: Line 1023 prints $\frac{d}{ds}(2\dot{t})$ instead of $\frac{d}{ds}(-2\dot{t})$, and line 1069 prints $-\ddot{t} = f_2' f_2 \dot{\beta}^2 + f_4' f_4 \dot{\theta}^2$ instead of $-\ddot{t} = -f_2' f_2 \dot{\beta}^2 + f_4' f_4 \dot{\theta}^2$. The exact equation for $L = -f_2^2 \dot{\beta}^2 + f_4^2 \dot{\theta}^2 - \dot{t}^2$ is $\frac{d}{ds}(-2\dot{t}) = -2 f_2' f_2 \dot{\beta}^2 + 2 f_4' f_4 \dot{\theta}^2$.
   - **Counterexample**: `upsilon3_el_sign_erratum` (`Upsilon3.lean`), verified on an explicit regular unit-speed timelike geodesic over the unit-speed timelike profile $f_2(t) = \sqrt{2}\,t, f_4(t) = t$ (`-(f₂'²) + f₄'² = -1`).
   - **Amended formalization**: `upsilon3_isPseudoGeodesicCurveOn_iff_eulerLagrange` (`Upsilon3.lean`).

2. **Timelike Clairaut angle parametrization `(3.22)` (`main.tex`, lines 1062--1064)**:
   - **Note**: Setting $(f_2 \dot{\beta}, f_4 \dot{\theta}, \dot{t}) = (\sin\varphi_3 \cosh\theta_3, \sinh\theta_3 \sin\varphi_3, \cos\varphi_3)$ satisfies $-f_2^2 \dot{\beta}^2 + f_4^2 \dot{\theta}^2 - \dot{t}^2 = -1$ whenever defined, but forces $|\dot{t}| \le 1$ (and $f_2 \dot{\beta} = 0$ when $|\dot{t}| = 1$). Hence it omits unit timelike vectors with $|\dot{t}| > 1$ (e.g. $(0, 1, \sqrt{2})$) and boundary vectors such as $(1, 1, 1)$.
   - **Counterexamples**: `upsilon3_eq_3_22_fast_t_erratum` and `upsilon3_eq_3_22_null_v2_erratum`, with exact representability characterization `exists_upsilon3PaperAngles_iff` (`Upsilon3.lean`).
   - **Amended formalization**: `IsUpsilon3TimelikeAngles` uses the universal $(-, +, -)$ parametrization $(c\cosh\varphi_3\sin\theta_3, c\sinh\varphi_3, c\cosh\varphi_3\cos\theta_3)$ proved to cover all timelike vectors in `exists_upsilon3TimelikeAngles`; the restricted `(3.22)` parametrization is also formalized as `IsUpsilon3PaperAngles`.

3. **Theorem 8 converse (`main.tex`, lines 1107--1120)**:
   - **Note**: The converse omits the constant-speed hypothesis $L = c_0$ in addition to having no constant-$t$ open subinterval. (Heuristic integrations on lines 1074--1076, 1095, 1102 treat $f_2, f_4$ as constants.)
   - **Counterexample**: `upsilon3_converse_false_without_constantSpeed` (`Upsilon3.lean`), verified with unit-speed timelike profile, regularity, and strict timelikeness.
   - **Amended formalization**: `upsilon3_clairaut_forward`, `upsilon3_clairaut_forward_angles`, `upsilon3_clairaut_forward_paperAngles`, `upsilon3_clairaut_converse`, `upsilon3_clairaut_converse_angles`, `upsilon3_clairaut_converse_paperAngles`, and Branch 2 counterparts `upsilon3Alt_clairaut_*` (`Upsilon3.lean`).

4. **Theorem 9 general geodesic equations (`main.tex`, lines 1137--1140, 1149--1166)**:
   - **Note**: From $(dt/d\beta)^2 \frac{\sin^2\varphi_3 \cosh^2\theta_3}{f_2^2} = -\sin^2\varphi_3 - L$, lines 1139, 1151, and 1161--1164 write $i\sqrt{L + \sin^2\varphi_3}$ instead of $\pm\sqrt{-L - \sin^2\varphi_3}$. This has two concrete mathematical discrepancies whenever $\cos\varphi_3 \neq 0$ along a unit-speed timelike geodesic ($L = -1$):
     1. Over $\mathbb{R}$, the radicand $L + \sin^2\varphi_3 = -\cos^2\varphi_3 < 0$ is strictly negative, so no real square root exists (the nonnegative real radicand is $-L - \sin^2\varphi_3 = \cos^2\varphi_3 \ge 0$).
     2. Even when evaluated in $\mathbb{C}$ using the principal complex square root $(L + \sin^2\varphi_3)^{1/2} = i\,|\cos\varphi_3|$, multiplying by $i$ gives $i \cdot i\,|\cos\varphi_3| = -|\cos\varphi_3| \in \mathbb{R}$, producing the **opposite sign** to the positive slopes $dt/d\beta > 0$ and $dt/d\theta > 0$ (missing the $\pm$ branch).
   - **Counterexample**: `upsilon3_thm9_geodesic_erratum` (`GeodesicODEErrata.lean`), evaluated without any real-square-root totalization on the unit-speed timelike geodesic $\gamma(s) = (\arctan s, \arctan s, \sqrt{s^2 + 1})$ over $(f_2, f_4) = (\sqrt{2}\,t, t)$ (`-(f₂'²) + f₄'² = -1`, $L = -1$, `IsUpsilon3PaperAngles`) with reparametrizations $t(\beta) = (\cos\beta)^{-1}$ and $t(\theta) = (\cos\theta)^{-1}$, proving both that $L + \sin^2\varphi_3 = -1/5 < 0$ has no real square root and that both complex principal-branch formulas evaluate to $-(dt/d\beta)$ and $-(dt/d\theta)$ instead of the positive slopes $dt/d\beta = dt/d\theta = \sqrt{5}/4$.
   - **Amended formalization**: `upsilon3_geodesic_ode_paperParams`, `upsilon3_geodesic_ode_paperAngles`, and `upsilon3_geodesic_ode_timelike` (`GeodesicODEs.lean`), proved directly for geodesics of `upsilon3Metric`.

---

### 6. Section 2, Theorem 2 (`main.tex`, lines 295--315): Killing Vector Fields on $E_2^4$

- **Discrepancies**:
  1. **Omitted constant translation Killing fields**: Theorem 2 writes the general Killing vector field of $E_2^4$ solely as the 6-parameter linear $\mathfrak{so}(2, 2)$ family $W(\xi, \varrho, \vartheta, \eta) = \text{killingField24}(a,b,c,d,e,f)$, omitting the 4-dimensional subspace of constant translations $v \in \mathbb{R}^4$ (the full Killing Lie algebra of flat $E_2^4$ is the 10-dimensional Poincaré algebra $\mathfrak{iso}(2, 2) = \mathfrak{so}(2, 2) \ltimes \mathbb{R}^4$). The 6-parameter linear form holds precisely under the additional origin-fixing condition $W(0) = 0$.
  2. **Unduly restricted parameter domain $\mathbb{R}_0^+$**: Theorem 2 restricts $a, b, c, d, e, f \in \mathbb{R}_0^+$, whereas $\mathfrak{so}(2, 2)$ is a real vector space and every $(a, b, c, d, e, f) \in \mathbb{R}^6$ yields a Killing vector field.
- **Counterexamples**: `killingField24_translation_erratum` (exhibiting the constant translation field $x \mapsto (1, 0, 0, 0)$ as a smooth Killing field of `e24Metric` outside the linear family) and `killingField24_negative_param_erratum` (showing `killingField24 (-1) 0 0 0 0 0` is a smooth Killing field not realizable with nonnegative parameters) in `KillingClassification.lean`.
- **Amended formalization**: `e24Metric_leviCivitaConnection_eq_fderiv`, the full smooth affine classification `exists_killingField24_add_const_of_isPseudoKillingField`, and the origin-fixing 6-parameter corollary `exists_killingField24_of_isPseudoKillingField_zero` (`KillingClassification.lean`), together with `isPseudoKillingField_killingField24` for all $(a, b, c, d, e, f) \in \mathbb{R}^6$ (`Preliminaries.lean`).

## Source & Attribution

- **Title**: *The Clairaut's theorem on rotational surfaces in pseudo Euclidean 4-space with index 2*
- **Author(s)**: Fatma Almaz, Mihriban Alyamaç Külahcı
- **Copyright**: Copyright © 2021 Fatma Almaz, Mihriban Alyamaç Külahcı (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.00224 (`arXiv:2108.00224`); arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Source text**: `main.tex` (`arXiv:2108.00224v5`, submitted 2021-07-31, updated 2023-07-04, `LastRevised` 2023-01-21; single compiled LaTeX file, lines 1--1263).
- **Axioms**: Strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture assumptions.
- **Canonical mathematical carriers**:
  - Neutral pseudo-Euclidean space $E_2^4$ built on `PseudoEuclidean.signedBilinForm` / `signedInner`, `PseudoEuclidean.IsPseudoOrthonormalFrame`, `PseudoEuclidean.IsUnitNormalAt`, `PseudoEuclidean.coordPartial`, and smooth nondegenerate metrics `TauCeti.Manifold.ContMDiffNondegenerateMetric`.
  - One-parameter isometric flows and Killing vector fields via `ContMDiffNondegenerateMetric.PseudoIsom`, `flowGenerator`, and `IsPseudoKillingField`.
  - Geodesics on pseudo-Riemannian domains via `ContMDiffNondegenerateMetric.IsPseudoGeodesicCurveOn`, and on classical Euclidean surfaces of revolution via `EuclideanSpace ℝ (Fin 3)`, `TauCeti.inducedRiemannianMetric`, `TauCeti.WithMetric`, and `TauCeti.Manifold.IsGeodesicCurveOn`.
- **Statement discrepancies**: Every discrepancy found in `main.tex` is documented in `## Formalization Notes` with explicit compiling counterexamples on genuine carriers and the amended theorems proved in Lean 4.

## Module Overview

| Module | Contents | Source correspondence (`main.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2108_00224.lean` | Top-level export module | Full paper |
| `Papers/arxiv_2108_00224/Preliminaries.lean` | $E_2^4$ metric, cross product, quadrics $S_2^3, H_1^3, H^3$, 1-parameter isometric flows, 6D Killing algebra (`killingField24`), diagonal metrics, and geodesic Euler--Lagrange equivalence | Section 2, `(2.1)`--`(2.2)`, Definitions 1--3 (`(2.4)`), Theorem 2 (lines 110--283, 295--315) |
| `Papers/arxiv_2108_00224/KillingClassification.lean` | Flat Levi-Civita derivative identification, full smooth-to-affine Killing field classification on $E_2^4$, origin-fixing corollary, and counterexamples to omitted translations and `ℝ₀⁺` restriction | Section 2, Theorem 2 (lines 295--315) |
| `Papers/arxiv_2108_00224/ClassicalClairaut.lean` | Classical Clairaut's theorem in $E^3$ (forward and converse), tilted great-circle witness on $S^2$, and constant-speed necessity counterexample | Section 2, Theorem 1 (lines 285--293) |
| `Papers/arxiv_2108_00224/RotationalSurfacesCore.lean` | Six Killing generators $\Omega_1,\dots,\Omega_6$, general rotational maps $S_{14}, S_{23}, S_{56}$, and shared moving-frame curvature framework | Section 2, Theorem 3 (lines 317--454) |
| `Papers/arxiv_2108_00224/RotationalSurface14.lean` | Planar hyperbolic rotational surface $S_{14}$, adapted frame, Gauss-equation Gaussian curvature, mean curvature vector, and non-vacuity witness | Section 2, Theorem 3(1) (lines 323--363) |
| `Papers/arxiv_2108_00224/RotationalSurface23.lean` | Planar hyperbolic rotational surface $S_{23}$, orthogonality counterexample for printed normals, repaired adapted frame, $K$, $H$, and witness | Section 2, Theorem 3(2) (lines 364--407) |
| `Papers/arxiv_2108_00224/RotationalSurfaces.lean` | Planar elliptic rotational surface $S_{56}$, adapted frame, $K$, $H$, and witness (plus re-exports of $S_{14}, S_{23}$) | Section 2, Theorem 3(3) (lines 408--454) |
| `Papers/arxiv_2108_00224/Upsilon1.lean` | Hyperbolic rotational hypersurface $\Upsilon^1$ (both profile branches), pullback metric, frame, Euler--Lagrange system, universal $(+,-,-)$ timelike Clairaut angles, forward/converse Clairaut theorems, and geodesic witness | Section 3.1, `(3.1)`--`(3.8)`, Theorem 4 (lines 462--668) |
| `Papers/arxiv_2108_00224/Upsilon2.lean` | Hyperbolic rotational hypersurface $\Upsilon^2$ (both profile branches), pullback metric, frame, Euler--Lagrange system, causal $(+,+,-)$ timelike Clairaut angles, forward/converse Clairaut theorems, formalization notes, and geodesic witness | Section 3.2, `(3.10)`--`(3.17)`, Theorem 6 (lines 722--905) |
| `Papers/arxiv_2108_00224/Upsilon3Core.lean` | Elliptic rotational hypersurface $\Upsilon^3$ (both profile branches): parametrizations, weights, normals, pseudo-orthonormal frames, and pullback metrics | Section 3.3, `(3.19)`--`(3.20)` (lines 946--1045) |
| `Papers/arxiv_2108_00224/Upsilon3.lean` | $\Upsilon^3$ Euler--Lagrange system, universal $(-,+,-)$ timelike angles and restricted `(3.22)` angles, forward/converse Clairaut theorems, formalization notes, and geodesic witness | Section 3.3, `(3.20)`--`(3.26)`, Theorem 8 (lines 946--1120) |
| `Papers/arxiv_2108_00224/GeodesicODEs.lean` | Curve-level general geodesic differential equations on $\Upsilon^1$, $\Upsilon^2$, and $\Upsilon^3$ directly for geodesics of `upsilon{1,2,3}Metric` (both coordinate derivative ratios and chain-rule local reparametrizations) | Sections 3.1--3.3, `(3.9)`, `(3.18)`, `(3.27)`, Theorems 5, 7, 9 (lines 670--720, 907--944, 1122--1166) |
| `Papers/arxiv_2108_00224/GeodesicODEErrata.lean` | Genuine unit-speed timelike geodesic counterexamples for the printed ODE formalization notes in Theorems 5, 7, and 9 | Sections 3.1--3.3, Theorems 5, 7, 9 formalization notes |
| `Papers/arxiv_2108_00224/ErrataWitnesses.lean` | Standalone genuine-carrier counterexamples for printed curvature formulas of Theorem 3 ($S_{14}, S_{23}, S_{56}$) and Section 3.1 ($\Upsilon^1$), plus unified summary | Section 2 and Section 3.1 formalization notes |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2108_00224
```
