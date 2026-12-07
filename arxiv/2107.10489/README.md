# On a discrete composition of the fractional integral and Caputo derivative (`arXiv:2107.10489`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Łukasz Płociniczak, *On a discrete composition of the
fractional integral and Caputo derivative*, *Communications in Nonlinear Science and Numerical
Simulation* **108** (2022), 106234 (`arXiv:2107.10489`; `main.tex`).

## Formalization Notes

Source file: `main.tex` (Łukasz Płociniczak, *On a discrete
composition of the fractional integral and Caputo derivative*, *Commun. Nonlinear Sci. Numer. Simul.*
**108** (2022), 106234, `arXiv:2107.10489`).

Every statement discrepancy below is accompanied by a compiling Lean counterexample constructed on
the paper's canonical real-analytic kernels and spaces, together with a amended statement proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 1 (Eq. (9)): Continuity Alone and Kernel Endpoint Non-Differentiability

1. **Source location (`main.tex`, Section 2, lines 82–89)**:
   > For $f \in C([0, m])$ we have
   > $$\sum_{k=1}^m f(k) = \int_1^m f(x)\,dx + \frac{1}{2}\bigl(f(1) + f(m)\bigr) + \int_1^m f'(x) P_1(x)\,dx,$$
   > where $P_1(x) = B_1(x - \lfloor x \rfloor)$ is the periodized Bernoulli polynomial
   > $B_1(x) = x - \frac{1}{2}$.

2. **Mathematical explanation**:
   - Continuity of $f$ on $[0, m]$ does not ensure differentiability, integrability of $f'$, or
     equality in the Euler–Maclaurin formula. Even if $f$ is continuous on $[0, 2]$ and
     differentiable almost everywhere with $f'(x) = 0$ a.e. (so $f' \in L^1([1, 2])$), the singular
     Cantor–Lebesgue staircase $f(x) = C(4(x - 1))$ satisfies $f(1) = 0$, $f(2) = 1$,
     $\sum_{k=1}^2 f(k) = 1$, and $\frac{1}{2}(f(1) + f(2)) = \frac{1}{2}$, while
     $f(x) = 1$ on $[5/4, 2]$ gives $\int_1^2 f(x)\,dx \ge \frac{3}{4}$ and the remainder integral
     vanishes, so $1 < \frac{5}{4} \le \text{RHS}$.
   - Moreover, when the paper applies Eq. (9) in Eq. (16) (`main.tex:139`) to
     its rescaled kernel $f(x) = \mathrm{emKernel}_\alpha(m, x)$ (`main.tex:131-135`), the kernel is
     not differentiable at the endpoints $x = 1$ and $x = m$: at $\alpha = 1/2$ and $m = 2$,
     the right difference quotients at $x = 1$ are bounded above by
     $3 - \frac{1}{4}\sqrt{t/2}/t \to -\infty$ (more precisely diverging like
     $-\frac{1 - 1/\sqrt{2}}{\sqrt{2t}}$). What actually holds is continuity on $[1, m]$,
     differentiability everywhere on the open interior $(1, m)$, and interval integrability of $f'$
     on $[1, m]$.

3. **Compiling Lean counterexamples (`Papers/arxiv_2107_10489/Errata.lean`)**:
   - `Papers.arxiv_2107_10489.DiscreteFractional.eulerMaclaurin_continuousOn_counterexample`: exhibits
     `fun x ↦ TauCeti.cantorFunction (4 * (x - 1))` on $[0, 2]$ with `ContinuousOn f (Icc 0 2)`,
     `∀ᵐ x, HasDerivAt f 0 x`, and inequality in Eq. (9) on $[1, 2]$.
   - `Papers.arxiv_2107_10489.DiscreteFractional.not_differentiableAt_emKernel_one`: proves
     `¬ DifferentiableAt ℝ (emKernel (1 / 2) 2) 1`.

4. **Amended theorems (`IntegrableEulerMaclaurin.lean`, `Papers/arxiv_2107_10489/MainIntegral.lean`)**:
   - `Asymptotics.sum_Icc_one_eq_integral_first_order_of_continuousOn`: proves the first-order
     Euler–Maclaurin identity on $[1, m]$ ($m \ge 1$) under `ContinuousOn f (Icc 1 m)`,
     `∀ x ∈ Ioo 1 m, HasDerivAt f (f' x) x`, and `IntervalIntegrable f' volume 1 m`.
   - `Papers.arxiv_2107_10489.DiscreteFractional.kernelConvSum_eq_eulerMaclaurin`: applies this interior-$L^1$ theorem to
     `emKernel α m` for all $\alpha \in (0, 1)$ and $m \ge 1$.

---

### 2. Non-Monotonicity of the Scaled Kernel Sequence (`main.tex:154`)

1. **Source location (`main.tex`, Section 2, line 154)**:
   > By inspection we can see that the integrand converges to
   > $\alpha(1 - \alpha) (1 - y)^{\alpha - 1} y^{-\alpha}$ as $m \to \infty$ (each expression in
   > parenthesis converges to its derivative), hence, by the Lebesgue Monotone Convergence Theorem
   > and the definition of Euler beta function we conclude that ...

2. **Mathematical explanation**:
   - For the rescaled integrand $g_m(y) := m^2 \mathrm{scaledEMKernel}_\alpha(m, y)$ (extended by
     $0$ outside $[1/m, 1]$), the sequence $m \mapsto g_m(y)$ is neither pointwise increasing nor
     pointwise decreasing in $m$, even at $\alpha = 1/2$ and interior points $y \in (1/4, 1)$ for
     $m \ge 4$:
     - At $\alpha = 1/2$ and $y = 1/2$, rationalizing the square-root differences gives
       $$g_m(1/2) = \frac{1}{\bigl(\sqrt{1/2 + 1/m} + \sqrt{1/2}\bigr)\bigl(\sqrt{1/2} + \sqrt{1/2 - 1/m}\bigr)},$$
       whose denominator equals $\frac{1}{2} + \sqrt{1/2}\bigl(\sqrt{1/2 + 1/m} + \sqrt{1/2 - 1/m}\bigr) + \sqrt{1/4 - 1/m^2}$,
       which is strictly increasing in $m \ge 2$ (by concavity of $\sqrt{\cdot}$). Thus
       $g_{m_2}(1/2) < g_{m_1}(1/2)$ for every $2 \le m_1 < m_2$.
     - At $\alpha = 1/2$ and $y = 3/4$, direct comparison yields
       $$g_4(3/4) = \frac{1}{(\sqrt{1/2} + 1/2)(\sqrt{3/4} + \sqrt{1/2})} < \frac{1}{(\sqrt{9/20} + 1/2)(\sqrt{3/4} + \sqrt{11/20})} = g_5(3/4).$$
   - Hence the Lebesgue Monotone Convergence Theorem cannot be applied in either direction.

3. **Compiling Lean counterexamples (`Papers/arxiv_2107_10489/Errata.lean`)**:
   - `Papers.arxiv_2107_10489.DiscreteFractional.scaledEMKernel_sq_antitone_half_half`: proves
     `(m₂ : ℝ) ^ 2 * scaledEMKernel (1 / 2) m₂ (1 / 2) < (m₁ : ℝ) ^ 2 * scaledEMKernel (1 / 2) m₁ (1 / 2)`
     for all $2 \le m_1 < m_2$.
   - `Papers.arxiv_2107_10489.DiscreteFractional.scaledEMKernel_sq_gt_at_three_quarters`: proves
     `(4 : ℝ) ^ 2 * scaledEMKernel (1 / 2) 4 (3 / 4) < (5 : ℝ) ^ 2 * scaledEMKernel (1 / 2) 5 (3 / 4)`.

4. **Amended theorems (`Papers/arxiv_2107_10489/MainIntegral.lean`)**:
   - `Papers.arxiv_2107_10489.DiscreteFractional.abs_mul_integral_emKernel_sub_gamma_le` and
     `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_mul_integral_emKernel`: prove the quantitative
     $O(m^{-\alpha} + m^{-(1-\alpha)})$ bound and limit
     $m \int_1^m f(x)\,dx \to \Gamma(1+\alpha)\Gamma(2-\alpha)$ directly via mean-value estimates
     on $[1/m, 1/2]$ and $\alpha \leftrightarrow 1 - \alpha$ symmetry on $[1/2, 1]$.

---

### 3. Order of the Two-Term Taylor Residual for $K_0$ (`main.tex:165`)

1. **Source location (`main.tex`, Section 2, line 165)**:
   > Because $1/m > 0$, the integrand in $K_0$ does not have any singularities we can safely expand
   > for $1/m \to 0$
   > $$K_0 = \alpha(1-\alpha)\int_{1/m}^{1/2} (1-y)^{\alpha-1} y^{-\alpha}\,dy + \frac{\alpha(1-\alpha)}{2m}\int_{1/m}^{1/2} (1-y)^{\alpha-2} y^{-\alpha-1}(\alpha - y)\,dy + O\!\left(\frac{1}{m^2}\right).$$

2. **Mathematical explanation**:
   - Although the integrand is nonsingular on $[1/m, 1/2]$ for fixed $m$, the expansion variable
     $t = 1/(my)$ equals $1$ at the lower endpoint $y = 1/m$, so the two-term Taylor approximation
     is not uniform in $m$ near $y = 1/m$. Rescaling $u = m y \in [1, m/2]$ in the second difference
     $m(\sqrt{y} - \sqrt{y - 1/m})$ at $\alpha = 1/2$ extracts a contribution from $u = O(1)$ of
     exact order $m^{-1/2}$: writing
     $$F(u) := \frac{2}{3} u^{3/2} - \frac{2}{3}(u - 1)^{3/2} - u^{1/2} + \frac{1}{4} u^{-1/2}$$
     for the antiderivative of $\sqrt{u} - \sqrt{u - 1} - \frac{1}{2} u^{-1/2} - \frac{1}{8} u^{-3/2}$,
     one has $F(1) = \frac{2}{3} - 0 - 1 + \frac{1}{4} = -\frac{1}{12}$ and $F(m/2) = O(m^{-3/2})$,
     giving
     $$m^{1/2}\bigl(K_0(1/2, m) - T_1(1/2, m) - T_2(1/2, m)\bigr) \longrightarrow \frac{1}{2}\bigl(0 - F(1)\bigr) = \frac{1}{2} \cdot \frac{1}{12} = \frac{1}{24} \ne 0$$
     as $m \to \infty$. Thus the remainder at $\alpha = 1/2$ is $\Theta(m^{-1/2})$, not $O(m^{-2})$.

3. **Compiling Lean counterexample (`Papers/arxiv_2107_10489/LeftHalfErratum.lean`)**:
   - `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_sqrt_leftHalfKernel_sub_taylor`: proves
     `Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (1 / 2 : ℝ) * (leftHalfKernel (1 / 2) m - leftHalfTaylor1 (1 / 2) m - leftHalfTaylor2 (1 / 2) m)) atTop (𝓝 (1 / 24 : ℝ))`.
   - `Papers.arxiv_2107_10489.DiscreteFractional.not_leftHalfKernel_sub_taylor_O_inv_sq`: proves that no $C \in \mathbb{R}$
     and $N \in \mathbb{N}$ satisfy $|K_0(1/2, m) - T_1(1/2, m) - T_2(1/2, m)| \le C / m^2$ for
     all $m \ge N$.

4. **Amended estimate (`Papers/arxiv_2107_10489/MainIntegral.lean`)**:
   - `Papers.arxiv_2107_10489.DiscreteFractional.abs_half_scaledEMKernel_sub_beta_le`: proves directly (without expanding to
     $O(m^{-2})$) that $\bigl|K_0(\alpha, m) - \alpha(1 - \alpha)\int_0^{1/2} (1 - y)^{\alpha - 1} y^{-\alpha}\,dy\bigr| \le \mathrm{halfKernelConst}(\alpha)\, m^{-(1 - \alpha)}$, which suffices for the paper's $O(m^{-\min(\alpha, 1-\alpha)})$ theorem.

---

### 4. Omitted $(1 - \alpha)$ Factor in the $K_1$ Expressions (`main.tex:190, 196`)

1. **Source location (`main.tex`, Section 2, lines 188–197)**:
   > \begin{split}
   > K_1 &= \alpha m \int_0^{1/m} \left(\int_{1/2}^1 (1+z-y)^{\alpha-1} y^{-\alpha}\,dy\right)\left(1 + O\!\left(\frac{1}{m}\right)\right)dz \\
   > &= \alpha m \int_0^{1/m} \left(\int_{1/(2(1+z))}^{1/(1+z)} (1-u)^{\alpha-1} u^{-\alpha}\,du\right)\left(1 + O\!\left(\frac{1}{m}\right)\right)dz,
   > \end{split}
   > ...
   > $$K_1 = \alpha \int_{1/2}^1 (1 - u)^{\alpha - 1} u^{-\alpha}\,du + O\!\left(\frac{1}{m^\alpha}\right), \quad m \to \infty.$$

2. **Mathematical explanation**:
   - Line 186 correctly writes $m(y^{1-\alpha} - (y - 1/m)^{1-\alpha}) = (1 - \alpha) y^{-\alpha} + O(1/m)$,
     but lines 190–191 and 196 omit the factor $(1 - \alpha)$ when substituting this into $K_1$.
     Writing $I(\alpha) := \int_{1/2}^1 (1 - y)^{\alpha - 1} y^{-\alpha}\,dy > 0$, the printed
     expression without $(1 - \alpha)$ converges to $\alpha I(\alpha)$, whereas the true limit of
     $K_1(\alpha, m)$ is $\alpha(1 - \alpha) I(\alpha)$ (so that $K_0 + K_1 \to \alpha(1 - \alpha) \int_0^1 (1 - y)^{\alpha - 1} y^{-\alpha}\,dy = \Gamma(1 + \alpha)\Gamma(2 - \alpha)$). Since $\alpha \in (0, 1)$, $\alpha(1 - \alpha) I(\alpha) \ne \alpha I(\alpha)$.

3. **Compiling Lean counterexamples (`Papers/arxiv_2107_10489/Errata.lean`)**:
   - `Papers.arxiv_2107_10489.DiscreteFractional.not_tendsto_rightHalfKernel_without_one_sub`: proves for all
     $\alpha \in (0, 1)$ that `rightHalfKernel α` does not converge to
     `α * ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α)`.
   - `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_printedRightHalfApprox`: proves for all $\alpha \in (0, 1)$ that the
     printed expression `printedRightHalfApprox α` of line 190 converges to the missing-$(1-\alpha)$
     limit `α * ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α)`.

4. **Amended theorem (`Papers/arxiv_2107_10489/MainIntegral.lean`)**:
   - `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_half_scaledEMKernel_right`: proves
     `Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * ∫ y in (1 / 2 : ℝ)..1, scaledEMKernel α m y) atTop (𝓝 (α * (1 - α) * ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α)))`
     for all $\alpha \in (0, 1)$.

---

### 5. Sign of the Second Remainder Derivative Integral (`main.tex:208`)

1. **Source location (`main.tex`, Section 2, lines 206–209)**:
   > \begin{split}
   > m \int_1^m f'(x) P_1(x)\,dx &= -\alpha m \int_{1/m}^1 \bigl((1-y+1/m)^{\alpha-1} - (1-y)^{\alpha-1}\bigr)\bigl(y^{1-\alpha} - (y-1/m)^{1-\alpha}\bigr) P_1(my)\,dy \\
   > &\quad - (1-\alpha) m \int_{1/m}^1 \bigl((1-y+1/m)^\alpha - (1-y)^\alpha\bigr)\bigl(y^{-\alpha} - (y-1/m)^{-\alpha}\bigr) P_1(my)\,dy.
   > \end{split}

2. **Mathematical explanation**:
   - Differentiating the second factor of $f(x) = \bigl((1 - x/m + 1/m)^\alpha - (1 - x/m)^\alpha\bigr)\bigl((x/m)^{1-\alpha} - (x/m - 1/m)^{1-\alpha}\bigr)$ with respect to $x$ produces $+\frac{1-\alpha}{m}\bigl((x/m)^{-\alpha} - (x/m - 1/m)^{-\alpha}\bigr)$ with a **$+$** sign (not $-$).
   - Under the printed minus sign, the reflection substitution $y \mapsto 1 + 1/m - y$ sends
     $P_1(my) \mapsto -P_1(my)$ a.e. and swaps the two integrals, so at $\alpha = 1/2$ the printed
     expression vanishes identically for every $m \ge 1$. In contrast, for the true integral at
     $\alpha = 1/2, m = 2$, $f'(x) P_1(x) \ge 0$ everywhere on $(1, 2)$ and is strictly positive on
     $[5/4, 11/8]$, so $2 \int_1^2 f'(x) P_1(x)\,dx > 0$.

3. **Compiling Lean counterexamples (`Papers/arxiv_2107_10489/Errata.lean`)**:
   - `Papers.arxiv_2107_10489.DiscreteFractional.printedEMDerivRemainder_half_eq_zero`: proves
     `printedEMDerivRemainder (1 / 2) m = 0` for every $m \ge 1$.
   - `Papers.arxiv_2107_10489.DiscreteFractional.mul_integral_emKernelDeriv_half_two_pos`: proves
     `0 < (2 : ℝ) * ∫ x in (1 : ℝ)..2, emKernelDeriv (1 / 2) 2 x * periodicBernoulli 1 x`.
   - `Papers.arxiv_2107_10489.DiscreteFractional.printedEMDerivRemainder_ne_half_two`: concludes that the true remainder
     integral at $\alpha = 1/2, m = 2$ disagrees with `printedEMDerivRemainder (1 / 2) 2`.

4. **Amended identity and bound (`Papers/arxiv_2107_10489/Errata.lean`, `Papers/arxiv_2107_10489/KernelAsymptotics.lean`)**:
   - `Papers.arxiv_2107_10489.DiscreteFractional.mul_integral_emKernelDeriv_mul_periodicBernoulli_eq`: proves the exact
     decomposition of $m \int_1^m P_1(x) f'(x)\,dx$ with the corrected $+(1 - \alpha)$ sign for all
     $\alpha \in (0, 1)$ and $m \ge 1$.
   - `Papers.arxiv_2107_10489.DiscreteFractional.abs_mul_integral_periodicBernoulli_emKernelDeriv_le`: proves the
     quantitative $O(m^{-\alpha} + m^{-(1-\alpha)})$ bound for $m \int_1^m P_1(x) f'(x)\,dx$.

## Source & Attribution

- **Title**: *On a discrete composition of the fractional integral and Caputo derivative*
- **Author(s)**: Łukasz Płociniczak
- **Copyright**: Copyright © 2021 Łukasz Płociniczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.10489 (`arXiv:2107.10489v3`); DOI: https://doi.org/10.1016/j.cnsns.2021.106234; Communications in Nonlinear Science and Numerical Simulation 108 (2022), 106234
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: covers all compiled mathematical results in Sections 1 and 2 of
  `main.tex`, including the continuous composition identity,
  uniform-mesh fractional integral $J^\alpha$ and L1 Caputo derivative $\delta^\alpha$,
  summation-interchange decomposition, interior-$L^1$ Euler–Maclaurin analysis of the convolution
  kernel sum $S_m$, quantitative $O(h^{\min(\alpha, 1-\alpha)})$ remainder estimate, and
  convergence/error bounds for the paper's benchmark functions (`t^3`, `\sin t`, `|t - 1/2|`,
  and `\sqrt{t}`), together with formal counterexamples and repairs for five statement
  discrepancies in the manuscript proof.
- **Explicit regularity conventions**:
  - In Theorem 2 (Eqs. (10)–(11)), the paper states
    $y \in C^1(0, T)$ while writing $I^1 y'(t) = y(t) - y(0)$ and integrating $|y'(s)|$ over
    $[0, t]$. The Lean theorems (`discrete_composition_remainder_le`,
    `discrete_composition_remainder`, `discrete_composition_tendsto`) make continuity on $[0, T)$
    (specifically at $s = 0$) and interval integrability of $y'$ on $[0, t]$ explicit, and deduce
    integrability of $(t - s)^{-\beta}|y'(s)|$ on $[0, t]$ directly from them. A $C^1([0, t])$
    specialization (`discrete_composition_remainder_of_contDiffOn`) and a general piecewise-$L^1$
    integral form (`discrete_composition_remainder_of_eq_integral`, covering non-smooth
    $|t - 1/2|$) are also provided (see also `## Formalization Notes` for the five proof-level
    discrepancies in the manuscript).
  - Background asymptotic formulas for continuous quadrature errors $Q_n, R_n$ (lines 62 and 76,
    citing external work) are non-theorems quoted for context and are not part of the proofs in
    `main.tex`.

## Reusable Components

- [`PaperLib/Analysis/Asymptotics/IntegrableEulerMaclaurin.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Asymptotics/IntegrableEulerMaclaurin.lean):
  interior-$L^1$ Abel summation by parts, interval integrability of $\widetilde{B}_n(x) g(x)$,
  first-order Euler–Maclaurin summation on $[a, b]$ and $[1, m]$ for functions continuous on
  $[a, b]$ and differentiable on $(a, b)$ with $L^1$ derivative, sharp $L^1$ remainder bounds, the
  singular-endpoint $\sqrt{x - 1}$ benchmark, and a Cantor–Lebesgue sharpness witness.
- [`PaperLib/Analysis/SpecialFunctions/RiemannLiouville.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/RiemannLiouville.lean):
  left-sided Riemann–Liouville fractional integral $I^\alpha$ and Caputo derivative $D^\alpha$.

## Section-to-Module Mapping

| Source section (`main.tex`) | Module | Key declarations (`Papers.arxiv_2107_10489.DiscreteFractional.*`) | Mathematical summary |
|:--- |:--- |:--- |:--- |
| Section 1, Eq. (3) (`lines 40–52`) | `Defs.lean` | `continuous_composition` | Continuous composition $I^\alpha D^\alpha y(t) = I^\alpha I^{1-\alpha} y'(t) = I^1 y'(t) = y(t) - y(0)$ for $y \in C^1([0, t])$. |
| Section 2, Eq. (6), Eq. (7), Eq. (13) (`lines 56–73, 106–125`) | `Defs.lean` | `gridPoint`, `fracWeight`, `discreteFracIntegral`, `discreteCaputoDeriv`, `kernelConvSum`, `discreteFracIntegral_discreteCaputoDeriv_eq`, `discreteFracIntegral_discreteCaputoDeriv_sub_eq` | Uniform mesh $t_i = ih$, L1 weights $b_j(\beta)$, discrete operators $J^\alpha, \delta^\alpha$, kernel convolution sum $S_m$, and exact summation interchange. |
| Section 2, Eq. (15) (`lines 126–135, 152`) | `Defs.lean` | `emKernel`, `scaledEMKernel`, `scaledEMKernel_symm`, `kernelConvSum_eq_mul_sum_emKernel`, `mul_integral_emKernel_eq`, `integral_scaledEMKernel_symm` | Rescaled Euler–Maclaurin kernels, $\alpha \leftrightarrow 1 - \alpha$ reflection symmetry, and $y = x/m$ change of variables. |
| Section 2, Theorem 1 (Eq. (9)) (`lines 82–89`) | `IntegrableEulerMaclaurin.lean`, `MainIntegral.lean`, `Errata.lean` | `Asymptotics.sum_Icc_one_eq_integral_first_order_of_continuousOn`, `kernelConvSum_eq_eulerMaclaurin`, `eulerMaclaurin_continuousOn_counterexample`, `not_differentiableAt_emKernel_one` | Interior-$L^1$ Euler–Maclaurin repair, application to `emKernel`, Cantor staircase counterexample, and endpoint non-differentiability witness. |
| Section 2, Eq. (16), Eq. (17), Eq. (20), Eq. (28) (`lines 136–202`) | `MainIntegral.lean` | `emKernelDeriv`, `intervalIntegrable_emKernelDeriv`, `emKernel_boundary_avg_eq`, `abs_emKernel_boundary_avg_le`, `alpha_mul_one_sub_alpha_mul_beta_eq`, `abs_half_scaledEMKernel_sub_beta_le`, `tendsto_half_scaledEMKernel_right`, `abs_mul_integral_emKernel_sub_gamma_le`, `tendsto_mul_integral_emKernel` | Boundary average bound, Euler Beta identity, quantitative $O(m^{-(1-\alpha)})$ left half-integral bound, right half-integral limit, and $O(m^{-\alpha} + m^{-(1-\alpha)})$ main integral asymptotic. |
| Section 2, remainder bound & kernel rate (`lines 203–215`) | `KernelAsymptotics.lean` | `emDerivRemainderConst`, `abs_mul_integral_periodicBernoulli_emKernelDeriv_le`, `kernelAsymConst`, `abs_kernelConvSum_sub_gamma_le`, `abs_kernelConvSum_div_gamma_sub_one_le`, `tendsto_kernelConvSum` | $O(m^{-\alpha} + m^{-(1-\alpha)})$ bound for $m \int_1^m P_1(x) f'(x)\,dx$ and $S_m = \Gamma(1+\alpha)\Gamma(2-\alpha) + O(m^{-\min(\alpha,1-\alpha)})$. |
| Section 2, Theorem 2 (Eq. (10), Eq. (11)) (`lines 92–104, 215–224`) | `Composition.lean` | `discreteCompositionConst`, `discrete_composition_remainder_of_eq_integral`, `discrete_composition_remainder_le`, `discrete_composition_remainder`, `discrete_composition_remainder_of_contDiffOn`, `discrete_composition_tendsto` | Quantitative $O(h^{\min(\alpha,1-\alpha)})$ remainder estimate and convergence $J^\alpha \delta^\alpha y_n - (y_n - y_0) \to 0$. |
| Section 2, numerical benchmarks (Eq. (32), Eq. (33)) (`lines 225–245`) | `Composition.lean` | `fIntError_three_quarters_le`, `tendsto_fIntError_three_quarters`, `discreteCompositionResidue_cube_le`, `discreteCompositionResidue_sin_le`, `discreteCompositionResidue_abs_sub_half_le`, `discreteCompositionResidue_sqrt_le`, `tendsto_discreteCompositionResidue_benchmarks` | Verified convergence and rates for `fIntError` at $\alpha = 3/4$ and `discreteCompositionResidue` on $s^3$, $\sin s$, $|s - 1/2|$, and $\sqrt{s}$. |
| Section 2, statement discrepancies (`lines 82–89, 154, 165, 190, 196, 208`) | `LeftHalfErratum.lean`, `Errata.lean` | `scaledEMKernel_sq_antitone_half_half`, `scaledEMKernel_sq_gt_at_three_quarters`, `tendsto_sqrt_leftHalfKernel_sub_taylor`, `not_leftHalfKernel_sub_taylor_O_inv_sq`, `not_tendsto_rightHalfKernel_without_one_sub`, `tendsto_printedRightHalfApprox`, `printedEMDerivRemainder_half_eq_zero`, `mul_integral_emKernelDeriv_half_two_pos`, `printedEMDerivRemainder_ne_half_two`, `mul_integral_emKernelDeriv_mul_periodicBernoulli_eq` | Formal counterexamples and amended statements for the five manuscript discrepancies detailed in `## Formalization Notes`. |
