# The Schwarzian Derivative and Euler–Lagrange Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wojciech Kryński, *The Schwarzian derivative and Euler–Lagrange equations*
(`arXiv:2112.08712v1`). All declarations live inside `namespace Papers.arxiv_2112_08712` and are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems or conditional conjecture hypotheses.

## Formalization Notes

The notes below record minor typographical and normalization discrepancies in the compiled TeX source
`main.tex` of Wojciech Kryński, *The Schwarzian derivative and
Euler–Lagrange equations* (`arXiv:2112.08712v1`), along with the corresponding formalized repairs
and smooth regular counterexample witnesses inside `namespace Papers.arxiv_2112_08712`.

### 1. Möbius Nondegeneracy Determinant in Proposition 2.3 (`main.tex:148`)

- **Compiled text (`main.tex:138–149`, )**: Line 148 states the parameter
  nondegeneracy condition for the fractional-linear families `\eqref{eq_solution}` as
  $AB - CD \ne 0$.
- **Mathematical note**: For a Möbius transformation $t \mapsto \frac{A f(t) + B}{C f(t) + D}$, the
  derivative numerator is proportional to the $2 \times 2$ determinant $AD - BC$, rather than
  $AB - CD$. For $(A, B, C, D) = (2, 2, 1, 1)$ on $[0, 1]$, one has $AB - CD = 3 \ne 0$ and
  $t + 1 \ne 0$, yet $\frac{2t + 2}{t + 1} = 2$ has vanishing derivative everywhere
  (`printedLine148_det_counterexample_const` in `GeneralSolution.lean`). Conversely, the smooth
  regular solution $u(t) = t$ ($u' = 1$, $S(u) = 0$) admits no representation $\frac{At + B}{Ct + D}$
  on $[0, 1]$ with $AB - CD \ne 0$ (`printedLine148_det_counterexample_id_omitted` in
  `GeneralSolution.lean`).
- **Formalized statement**: `general_solution_eulerLagrange4_classification` and
  `general_solution_eulerLagrange4_trichotomy` (`GeneralSolution.lean`) use $AD - BC \ne 0$.

### 2. Sturm–Liouville Frequency Normalization in Proposition 2.3 (`main.tex:143, 145, 157`)

- **Compiled text (`main.tex:140–159`, `\eqref{eq_solution}`)**: For $c > 0$, line 143 writes
  $u(t) = \frac{A e^{2\sqrt{c}\,t} + B}{C e^{2\sqrt{c}\,t} + D}$ for $S(u) = -c < 0$, line 145
  writes $u(t) = \frac{A \tan(\sqrt{c}\,t) + B}{C \tan(\sqrt{c}\,t) + D}$ for $S(u) = c > 0$, and
  line 157 writes the reduced linear ODE for $S(u) = c$ as $\psi'' = -c \psi$.
- **Mathematical note**: If $\psi_1, \psi_2$ are linearly independent solutions of $\psi'' = -k \psi$,
  then $u = \psi_1 / \psi_2$ satisfies $S(u) = 2k$ (`schwarzian_div_of_secondOrder_linear` in
  `GeneralSolution.lean`), so solving $S(u) = \kappa$ corresponds to $\psi'' = -(\kappa / 2)\psi$
  (`exists_secondOrder_linear_pair_of_const_schwarzian`). Consequently, at $c = 1$,
  $u(t) = e^{2t}$ has $S(u) = -2 \ne -1$ and $u(t) = \tan t$ has $S(u) = 2 \ne 1$
  (`printedLine143_145_schwarzian_scale_counterexample` in `GeneralSolution.lean`). In addition,
  for $S(u) > 0$ on open intervals containing zeros of $\cos(\omega t)$ (such as $u(t) = -\cot t$
  near $t = \pi / 2$), writing the ratio in homogeneous trigonometric form
  $\frac{A \sin(\omega t) + B \cos(\omega t)}{C \sin(\omega t) + D \cos(\omega t)}$
  (`moebiusTrigCurve`) avoids coordinate poles of $\tan(\omega t)$.
- **Formalized statement**: `GeneralSolution.lean` proves both the exact $S(u) = \mp c$
  normalizations (exponent $\sqrt{2c}\,t$ and frequency $\sqrt{c / 2}$, with `moebiusTrigCurve`
  reducing to `moebiusTanCurve` wherever $\cos(\sqrt{c / 2}\,t) \ne 0$) and the $2\sqrt{c'}$ /
  $\sqrt{c'}$ normalizations (`general_solution_eulerLagrange4_of_schwarzian_neg_two_mul`,
  `general_solution_eulerLagrange4_of_schwarzian_pos_two_mul`) with $S(u) = \mp 2c'$.

### 3. Jet Right-Hand Side Exponent and Partial-Derivative Subscript in §2.3 (`main.tex:169, 173, 183`)

- **Compiled text (`main.tex:168–185`, `\eqref{eq_EL4a}`)**: Line 169 writes $u'''' = F(u', u'', u'')$,
  line 173 writes $F(p, q, r) = -3 \frac{r^3}{p^2} + 4 \frac{q r}{p}$, and line 183 writes
  $\frac{7}{20} F_3 \frac{d^2}{dt^2} F_r$ in the display for $W_0$.
- **Mathematical note**: Multiplying Equation `\eqref{eq_EL4}` (`main.tex:106`,
  $\frac{u''''}{u'} = -3 \frac{(u'')^3}{(u')^3} + 4 \frac{u''' u''}{(u')^2}$) by $u' = p$ gives
  $F(p, q, r) = -3 \frac{q^3}{p^2} + 4 \frac{q r}{p}$ (with $q = u''$ rather than $r = u'''$ in the
  cubic numerator, and $F_r$ for the $r$-partial derivative in $W_0$). On the smooth zero-Schwarzian
  curve $u(t) = (t + 1)^{-1}$ on $[0, 1]$, one has $u''''(0) = 24 = F(j^3 u(0))$, whereas the
  printed expression $-3 r^3 / p^2 + 4 q r / p$ evaluates to $696 \ne 24$
  (`inv_add_one_eulerLagrange_ne_printedLine173` in `Wunschmann.lean`). Likewise, on the smooth
  everywhere-regular curve $u(t) = t + t^3 / 6$ at $t = 0$, the Wünschmann invariants of
  $-3 r^3 / p^2 + 4 q r / p$ evaluate to $W_1 = 1359 / 8 \ne 0$ and
  $W_0 = -769941 / 1600 \ne -\frac{36}{100} S(u)(0)^2$
  (`printedLine173JetRHS_wunschmann_counterexample` in `Wunschmann.lean`).
- **Formalized statement**: `eulerLagrangeJetRHS` and `wunschmannW0` (`Wunschmann.lean`) use
  $F(p, q, r) = -3 q^3 / p^2 + 4 q r / p$ and $F_r$, establishing
  `iteratedDeriv_four_eq_eulerLagrangeJetRHS_iff`, `wunschmannW1_eulerLagrangeJetRHS`, and
  `wunschmannW0_eulerLagrangeJetRHS`.

### 4. Top Vertical Fiber Generator $\partial_r$ vs. $\partial_q$ in the Proof of Theorem 2.4 (`main.tex:210`)

- **Compiled text (`main.tex:210`)**: In describing the canonical field of curves in the projective
  tangent bundle $P(T\mathcal{M})$ of the fourth-order ODE solution space
  $\mathcal{M} = J^3(\mathbb{R}, \mathbb{R}) / X_F$, line 210 writes $\pi_*(\mathrm{span}(\partial_q))$.
- **Mathematical note**: On $J^3(\mathbb{R}, \mathbb{R})$ with coordinates $(t, u, p, q, r) =
  (t, u, u', u'', u''')$, the vertical fiber of the projection $J^3(\mathbb{R}, \mathbb{R}) \to
  J^2(\mathbb{R}, \mathbb{R})$ is spanned by the top-derivative coordinate vector $\partial_r$, whose
  image $\pi_*(\mathrm{span}(\partial_r))$ consists of linearized solutions satisfying
  $v(t) = v'(t) = v''(t) = 0$ and therefore dualizes to the osculating hyperplanes of the linearized
  solution curves on line 226. By contrast, at $u(t) = t$ ($S(u) = 0$), projecting $\partial_q$
  yields the quadratic family $\tau \mapsto \frac{1}{2}(\tau - t)^2$, which lies inside a fixed
  three-dimensional subspace (a proper projective plane in $\mathbb{P}(T_{\mathrm{id}}\mathcal{M})$),
  fails $4$-general position, and cannot be mapped onto the degree-3 rational normal curve by any
  linear isomorphism (`partialQ_projCurve_not_equiv_rationalNormalCurve` in
  `ProjectiveClassification.lean`).
- **Formalized statement**: `fundamentalProjCurve` (`ProjectiveCurves.lean`) projects `jetVecR`
  ($\partial_r$), yielding the osculating-duality theorem
  `mapEquiv_mk_eq_fundamentalProjCurve_iff_osculating` and all three branches of Theorem 2.4 in
  `wunschmann_and_projective_tangent_curves_classification` (`ProjectiveClassification.lean`).

### 5. Factor of $(u')^{-1}$ in the First Variation and Endpoint Condition for $\mathcal{I}_S$ (`main.tex:256, 263, 276`)

- **Compiled text (`main.tex:253–277`, , `\eqref{eq_aa}`, `\eqref{eq_cc}`)**: Theorem
  2.5 (`line 256`) writes the endpoint condition as $(D_u^2(v) + S(u)v)|_{t_0}^{t_1} = 0$, while
  Equations `\eqref{eq_aa}` (`line 263`) and `\eqref{eq_cc}` (`line 276`) write the interior integral
  of $\delta_v \mathcal{I}_S[u]$ as $\int_{t_0}^{t_1} S(u) D_u(v)\,dt$.
- **Mathematical note**: Substituting Equation `\eqref{eq_var3}` (`line 116`, whose integrand factor
  is $(u')^{-1} v' - u''(u')^{-2} v = (u')^{-1} D_u(v)$) into
  $\mathcal{I}_S = (u'' / u')|_{t_0}^{t_1} - \frac{1}{2}\mathcal{I}_L$ yields
  $\delta_v \mathcal{I}_S[u] = \int_{t_0}^{t_1} S(u)(u')^{-1} D_u(v)\,dt + B|_{t_0}^{t_1}$ where
  $B = (u')^{-1}(D_u^2(v) + S(u)v)$ as derived on lines 267–271 and used on line 274 ($B|_{t_0}^{t_1}
  = 0$). When $u'(t_1) \ne u'(t_0)$, the factor $(u')^{-1}$ in $B|_{t_0}^{t_1} = 0$ does not cancel:
  on $[0, 1]$, the smooth zero-Schwarzian curve $u(t) = (t + 1)^{-1}$ and variation
  $v(t) = t + t^2 / 3$ satisfy $(D_u^2(v) + S(u)v)|_0^1 = 0$ while $\delta_v \mathcal{I}_S[u] = -14
  \ne 0$ (`printedLine256_endpoint_counterexample` in `ExtendedVariations.lean`; when
  $u'(t_1) = u'(t_0) \ne 0$, the two endpoint conditions coincide by
  `hasZeroSchwarzianBoundaryDiff_iff_printed_of_deriv_eq`). Similarly, on $[0, 1]$, $u(t) = e^{2t}$
  and $v(t) = t^3(1 - t)^3$ satisfy $B|_0^1 = 0$ and $\delta_v \mathcal{I}_S[u] = 0$, whereas
  $\int_0^1 S(u) D_u(v)\,dt + B|_0^1 = 1 / 35 \ne 0$
  (`printedLine263_integrand_counterexample` in `ExtendedVariations.lean`).
- **Formalized statement**: `firstVariation_schwarzianFunctional_eq` and
  `schwarzian_eq_zero_iff_isCriticalPoint_schwarzianFunctional` (`ExtendedVariations.lean`) include
  the $(u')^{-1}$ factor in the integrand and the boundary condition
  `HasZeroSchwarzianBoundaryDiff` ($B|_{t_0}^{t_1} = 0$).

## Source & Attribution

- **Title**: *The Schwarzian derivative and Euler--Lagrange equations*
- **Author(s)**: Wojciech Kryński
- **Copyright**: Copyright © 2021 Wojciech Kryński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.08712 (`arXiv:2112.08712v1`); DOI: https://doi.org/10.1016/j.geomphys.2022.104665 (*Journal of Geometry and Physics*, 182 (2022), 104665)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2112.08712v1`). No endorsement by or affiliation with the original author or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, theorems, and proof arguments in
`main.tex` (`arXiv:2112.08712v1`)
on canonical shared carriers (`Dynamics.schwarzian`, `Manifold.JetAt`, `Projectivization`,
`Projectivization.mapEquiv`, `Projectivization.rationalNormalCurve`, and `intervalIntegral`):

1. **Variational framework and fourth-order Euler–Lagrange equation (§§2.1–2.2, Theorem 2.1)**:
   first and family variations (`firstVariation`, `familyVariation`), critical points
   (`IsCriticalPoint`), first-order endpoint-fixing variations (`IsFirstOrderFixedOn`), the
   second-order Lagrangian $L(u, u', u'') = (u'' / u')^2$ (`secondOrderLagrangian`) and functional
   $\mathcal{I}_L$ (`lagrangianFunctional`), affine postcomposition invariance, all three
   integration-by-parts identities with boundary forms $B_0, B_1, B_2$, equivalence between
   criticality of $\mathcal{I}_L$ and the fourth-order Euler–Lagrange equation
   `SatisfiesEulerLagrange4At` (`eulerLagrange4_iff_isCriticalPoint_lagrangianFunctional`), and
   criticality of solutions to $S(u) = 0$.
2. **First integrals and general Möbius solutions (§2.2, Propositions 2.2 and 2.3)**:
   constancy of the Schwarzian derivative $S(u)$ (`schwarzian_is_first_integral`,
   `schwarzian_is_first_integral_Icc`) and the Mercator integral
   $C(u) = (u')^{-1}(u''' / u' - (u'' / u')^2)$ (`mercatorIntegral_is_first_integral`,
   `mercatorIntegral_is_first_integral_Icc`), functional independence on $\exp$ and $\tan$
   (`firstIntegrals_exp_tan_witness`), the bidirectional Sturm–Liouville / Hill reduction
   $\psi'' = -(S(u)/2)\psi$ (`schwarzian_div_of_secondOrder_linear`,
   `exists_secondOrder_linear_pair_of_const_schwarzian`), and the complete classification and
   trichotomy of $C^4$ regular solutions on open convex intervals into exponential,
   fractional-linear, and trigonometric/tangent Möbius families with $AD - BC \ne 0$
   (`general_solution_eulerLagrange4_classification`,
   `general_solution_eulerLagrange4_trichotomy`).
3. **Contact geometry, Wünschmann invariants, and projective tangent curves (§2.3, Theorem 2.4)**:
   the 3-jet space `Jet3` (bridged to `Manifold.JetAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 3` via `totalJet3Equiv`),
   Cartan total derivative $X_F$ (`totalDerivVec`, `totalDeriv3`), Bryant / Dunajski–Tod generalized
   Wünschmann invariants (`wunschmannW1`, `wunschmannW0`), identities $W_1 = 0$ and
   $W_0 = -\frac{36}{100} S(u)^2$ (`wunschmannW1_eulerLagrangeJetRHS`,
   `wunschmannW0_eulerLagrangeJetRHS`), simultaneous vanishing $W_1 = W_0 = 0 \iff S(u) = 0$
   (`wunschmann_both_eq_zero_iff_schwarzian_eq_zero`), linearized fourth-order ODE and gauge
   reduction $v = u' \eta$ (`satisfiesLinearizedEL4At_mul_deriv_iff`), explicit linearizations at
   $\exp$, $\tan$, and $\mathrm{id}$, the four-dimensional tangent solution space
   `LinearizedSolSpace` (`finrank_linearizedSolSpace`), quotient tangent map
   $\pi_* \colon T_{j^3 u(t)} J^3 / \mathbb{R} X_F \simeq_{\mathbb{R}} T_u \mathcal{M}$
   (`quotientTangentEquiv`), osculating-hyperplane projective duality
   (`mapEquiv_mk_eq_fundamentalProjCurve_iff_osculating`), and projective equivalence of the
   canonical curve `fundamentalProjCurve` in $\mathbb{P}(T_u \mathcal{M})$ to
   $t \mapsto [e^{-t} : t : -e^t : 1]$ ($S(u) < 0$),
   $t \mapsto [t - \sin t : \cos t : t + \sin t : 1]$ ($S(u) > 0$), and the degree-3 rational
   normal curve `Projectivization.rationalNormalCurve ℝ 3` ($S(u) = 0$)
   (`wunschmann_and_projective_tangent_curves_classification`,
   `projective_tangent_curve_trichotomy`).
4. **Extended variations and variational characterization of $S(u) = 0$ (§2.4, Theorem 2.5)**:
   the pre-Schwarzian divergence identity $S(u) = (u'' / u')' - \frac{1}{2} L$
   (`schwarzian_eq_deriv_div_sub_half_secondOrderLagrangian`), the Schwarzian functional
   $\mathcal{I}_S$ (`schwarzianFunctional`), equivalence with $\mathcal{I}_L$ under second-order
   fixed endpoints (`eulerLagrange4_iff_isCriticalPoint_schwarzianFunctional_secondOrderFixed`),
   first variation $\delta_v \mathcal{I}_S[u] = \int_{t_0}^{t_1} S(u)(u')^{-1} D_u(v)\,dt +
   B|_{t_0}^{t_1}$ with $B = (u')^{-1}(D_u^2(v) + S(u)v)$
   (`firstVariation_schwarzianFunctional_eq`), smooth glued-parabola and polynomial antiderivative
   approximations (`exists_smooth_parabola_perturbation`,
   `exists_smooth_admissible_variation_approx`), and the characterization of $S(u) = 0$ as
   criticality of $\mathcal{I}_S$ subject to $B|_{t_0}^{t_1} = 0$
   (`schwarzian_eq_zero_iff_isCriticalPoint_schwarzianFunctional`,
   `schwarzian_eq_zero_iff_isCriticalPoint_schwarzianFunctional_smooth`).

Statement discrepancies in the compiled preprint (`arXiv:2112.08712v1`) together with their
formalized repairs and counterexamples are documented in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2112_08712/Wunschmann.lean` | §2.3 (Theorem 2.4 part 1, Remark) | 3-jet space, total derivative $X_F$, Wünschmann invariants $W_1 = 0$ and $W_0 = -\frac{36}{100} S(u)^2$ |
| `Papers/arxiv_2112_08712/EulerLagrange.lean` | §§2.1–2.2 (Theorem 2.1, Proposition 2.2) | Variational setup, $\mathcal{I}_L$, boundary forms $B_0, B_1, B_2$, fourth-order Euler–Lagrange equation, first integrals $S(u), C(u)$ |
| `Papers/arxiv_2112_08712/GeneralSolution.lean` | §2.2 (Proposition 2.3) | Sturm–Liouville reduction and complete Möbius classification of fourth-order solutions |
| `Papers/arxiv_2112_08712/LinearizedEquation.lean` | §2.3 (Proof of Theorem 2.4) | Inverse Möbius reduction, $C^\infty$ bootstrap, linearized ODEs at $\exp, \tan, \mathrm{id}$, 4D tangent space $T_u \mathcal{M}$ |
| `Papers/arxiv_2112_08712/ProjectiveCurves.lean` | §2.3 (Proof of Theorem 2.4) | Manifold 3-jet bridge, quotient projection $\pi_*$, `fundamentalProjCurve`, osculating projective duality |
| `Papers/arxiv_2112_08712/ProjectiveClassification.lean` | §2.3 (Theorem 2.4 part 2) | Projective equivalence classification in $\mathbb{P}(T_u \mathcal{M})$ for $S(u) < 0$, $S(u) > 0$, $S(u) = 0$ |
| `Papers/arxiv_2112_08712/ExtendedVariations.lean` | §2.4 (Theorem 2.5) | Functional $\mathcal{I}_S$, boundary operator $B$, glued-parabola approximation, variational characterization of $S(u) = 0$ |
| `Papers/arxiv_2112_08712.lean` | Umbrella | Re-exports all modules of `Papers.arxiv_2112_08712` |
