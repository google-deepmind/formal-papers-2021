# Energy Balance for Nonholonomic Nonlinear Systems (`arXiv:2107.04595v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Federico Talamucci, *"Energy balance for nonholonomic nonlinear systems"* (`arXiv:2107.04595v1`, `main.tex` compiled lines 1–1185; there are no figures in the source).

All 15 leaf modules and every theorem in the umbrella module `Papers.arxiv_2107_04595` compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatizations or custom axioms. Minor printed discrepancies in the source preprint are amended in the main theorems and refuted on genuine `HolonomicSystem` witnesses in [`ErrataCoefficients.lean`](Papers/arxiv_2107_04595/ErrataCoefficients.lean), [`Errata.lean`](Papers/arxiv_2107_04595/Errata.lean), and `## Formalization Notes`.

## Formalization Notes

Mathematical discrepancies identified in Federico Talamucci, *"Energy balance for nonholonomic nonlinear systems"* (`arXiv:2107.04595v1`, `main.tex` compiled lines 1–1185), together with their repairs and formal `0`-`sorry` counterexamples in [`ErrataCoefficients.lean`](Papers/arxiv_2107_04595/ErrataCoefficients.lean) and [`Errata.lean`](Papers/arxiv_2107_04595/Errata.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Counterexamples to Unamended Printed Statements

1. **Double sum wrapping linear terms in `C_i^r`** (`main.tex:258-259`, unnumbered display, `arXiv:2107.04595v1`)
   - *Discrepancy*: The linear $\partial\alpha_\nu/\partial\dot{q}_r$ and $\partial\alpha_\nu/\partial\dot{q}_i$ terms are placed inside the double sum $\sum_{\nu,\mu=1}^k$, multiplying them by $k$ whenever $k \ge 2$ and violating `C_i^r = X_i^{(M)} · X_r` (`Proposition 1`).
   - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_coeffC_double_sum` (`shearedParticle3DSystem` with $k = 2$, yielding $5 \neq 7$; [`ErrataCoefficients.lean`](Papers/arxiv_2107_04595/ErrataCoefficients.lean)). Amended in `coeffC` (`NewtonianEquations.lean`) by separating $\sum_{\nu=1}^k$ from $\sum_{\nu,\mu=1}^k$.

2. **Double sum wrapping `2 \eta_{r,m+\mu}` in `E_i^r`** (`main.tex:263-268`, unnumbered display, `arXiv:2107.04595v1`)
   - *Discrepancy*: The mixed rheonomic term $2\eta_{r,m+\mu}$ in $E_i^r$ is placed inside $\sum_{\nu,\mu=1}^k$, multiplying it by $k$ whenever $k \ge 2$.
   - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_coeffE_double_sum` (regular rheonomic 3D particle `X(q,t) = (q_0, t q_0 + q_1, q_2)` with $k = 2$ and `shearedLinearAlpha` along $(s, s, 0)$ at $t = 0$, yielding $4 \neq 2$; [`ErrataCoefficients.lean`](Papers/arxiv_2107_04595/ErrataCoefficients.lean)). Amended in `coeffE` (`NewtonianEquations.lean`) by indexing the outer sum only over $\mu$.

3. **Triple sum wrapping `g_{m+\nu,m+p} \partial\alpha_\nu/\partial t` and `\zeta_{m+p}` in `G_i`** (`main.tex:270-281`, unnumbered display, `arXiv:2107.04595v1`)
   - *Discrepancy*: Inside the $(\partial\alpha_p/\partial\dot{q}_i)$ coefficient of $G_i$, the terms $g_{m+\nu,m+p}\,\partial\alpha_\nu/\partial t$ and $\zeta_{m+p}$ are enclosed inside the triple sum $\sum_{\nu,\mu,p=1}^k$, scaling them by spurious powers of $k$ whenever $k \ge 2$.
   - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_coeffG_triple_sum` (regular rheonomic 3D particle `X(q,t) = (q_0, q_1, q_2 + t^2/2)` with $k = 2$ and $\alpha_0 = 0, \alpha_1 = \dot{q}_0 + t$ along $(s, 0, s + s^2/2)$ at $t = 0$, yielding $6 \neq 2$; [`ErrataCoefficients.lean`](Papers/arxiv_2107_04595/ErrataCoefficients.lean)). Amended in `coeffG` (`NewtonianEquations.lean`).

4. **Missing outer `\partial\alpha_\nu/\partial\dot{q}_i` factor in Cartesian `G_i`** (`main.tex:337-338`, Remark 1, Eq. (9), `arXiv:2107.04595v1`)
   - *Discrepancy*: For Cartesian systems, the displayed $G_i$ omits the outer factor $\partial\alpha_\nu/\partial\dot{q}_i$ present in the unnumbered display (`main.tex:274`).
   - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_coeffG_cartesian` (`cartesian3DSystem` with $\dot{q}_2 = q_2 \dot{q}_0$ at $i = 1$, yielding $0 \neq 1$; [`ErrataCoefficients.lean`](Papers/arxiv_2107_04595/ErrataCoefficients.lean)). Amended in `coeffG_cartesian` (`NewtonianEquations.lean`).

5. **Missing time derivative `\partial\alpha_\nu/\partial t` in Cartesian `G_i`** (`main.tex:337-338`, Remark 1, Eq. (9), `arXiv:2107.04595v1`)
   - *Discrepancy*: For rheonomic Cartesian constraints, Remark 1 also omits the $\partial\alpha_\nu/\partial t$ contribution from the unnumbered display (`main.tex:281`).
   - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_coeffG_cartesian_partialT` (`cartesian3DSystem` with $\dot{q}_2 = \dot{q}_0 + t$ along $(s, 0, s + s^2/2)$ at $t = 0$, yielding $1 \neq 0$; [`ErrataCoefficients.lean`](Papers/arxiv_2107_04595/ErrataCoefficients.lean)). Amended in `coeffG_cartesian` (`NewtonianEquations.lean`).

6. **Sign of second component of `G` in Example 1** (`main.tex:390`, Example 1, `arXiv:2107.04595v1`)
   - *Discrepancy*: For the nonholonomic pendulum, the overall minus sign in $G = -M_2 \frac{\dot{q}_3^2}{q_4} \Psi^2 \bigl(\Phi, \frac{\dot{q}_1}{\dot{q}_2}\Phi, \Psi\bigr)$ makes the middle component negative instead of positive (`ex1_coeffG_1` has $+M_2 \frac{\dot{q}_3^2}{q_4}\Psi^2 \frac{\dot{q}_1}{\dot{q}_2}\Phi$ because $\partial\alpha_1/\partial\dot{q}_2 = -\frac{\dot{q}_3}{q_4}\frac{q_1\dot{q}_1}{\dot{q}_2^2}$ and $\partial\alpha_1/\partial q_4 = -\frac{\dot{q}_3 \Psi}{q_4}$ contribute two minus signs).
   - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_ex1_coeffG_snd` (`ex4System 1 1` at `((![1, 2, 1, 1], ![1, 1, 1]), 0)`, yielding $+4 \neq -4$; [`ErrataCoefficients.lean`](Papers/arxiv_2107_04595/ErrataCoefficients.lean)). Amended in `ex1_coeffG_1` (`ExamplesEquations.lean`).

7. **Omitted `\partial a_{\nu,i}/\partial t` in displayed rheonomic linear Voronec equations** (`main.tex:459-465`, Eq. (15), `arXiv:2107.04595v1`)
   - *Discrepancy*: Although Eq. (16) (`main.tex:471`) writes $B_i^\nu = \sum_r \beta_{ir}^\nu \dot{q}_r + \partial a_{\nu,i}/\partial t$, the displayed linear Voronec Eq. (15) prints only the $\beta_{ir}^\nu \dot{q}_r$ sum and drops $(\partial a_{\nu,i}/\partial t)(\partial T/\partial\dot{q}_{m+\nu})$.
   - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_voronec_linear_omits_partialT` (`singleParticle3DSystem 1` under $\dot{q}_2 = t \dot{q}_0$ and potential $U(q) = q_2$ along $q(s) = (s, 0, s^2/2)$ at $t = 1$, yielding $2 \neq 1$; [`Errata.lean`](Papers/arxiv_2107_04595/Errata.lean)). Amended in `voronec_linear_eq` (`VoronecEquations.lean`).

8. **Mass and velocity-exponent slips in `C` for Example 2** (`main.tex:586, 588`, Example 2, `arXiv:2107.04595v1`)
   - *Discrepancy*: $C_3^3$ prints $M_1 + M_2(\dot{q}_1/\dot{q}_2)^2$ instead of $M_2 + M_2(\dot{q}_1/\dot{q}_2)^2$ (`g_{3,3} = M_2`, also repeated at `main.tex:606`), and $C_1^3 = C_3^1$ prints $M_2 \dot{q}_1 \dot{q}_3^2/\dot{q}_2^2$ with a spurious square on $\dot{q}_3$.
   - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_ex2_coeffC` (`ex2System 1 2` at `((0, ![1, 1, 2]), 0)`, giving $C_3^3 = 4 \neq 3$ and $C_1^3 = 4 \neq 8$; [`ErrataCoefficients.lean`](Papers/arxiv_2107_04595/ErrataCoefficients.lean)). Amended in `ex2_coeffC_22`, `ex2_coeffC_02`, and `ex2_coeffC_20` (`ExamplesPerpendicular.lean`).

9. **Sign of `\dot{q}_1 \ddot{q}_3` in Eq. (23) and missing factor `2` in `B_2^1` for Example 2** (`main.tex:602-603, 616, 630`, Example 2, `arXiv:2107.04595v1`)
   - *Discrepancy*: Differentiating $\partial\alpha_1/\partial\dot{q}_2 = \dot{q}_1\dot{q}_3/\dot{q}_2^2$ yields $B_2^1 = (\dot{q}_1\ddot{q}_3 + \dot{q}_3\ddot{q}_1)/\dot{q}_2^2 - 2(\dot{q}_1\dot{q}_3/\dot{q}_2^3)\ddot{q}_2$ (`2` is omitted in `main.tex:616, 630`), and the second row of Eq. (23) (`main.tex:602-603`) prints $(\dot{q}_3\ddot{q}_1 - \dot{q}_1\ddot{q}_3)$ instead of $(\dot{q}_3\ddot{q}_1 + \dot{q}_1\ddot{q}_3)$.
   - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_ex2_vnl2_and_coeffB` (`ex2System 1 1` along $q(s) = (s, s, s^2/2 + s, -(s^2/2 + s))$ at $t = 0$, giving $B_2^1 = -2 \neq -1$ and $1 \neq -1$; [`ErrataCoefficients.lean`](Papers/arxiv_2107_04595/ErrataCoefficients.lean)). Amended in `ex2_coeffB_1`, `ex2_projected_newton_iff_vnl2`, and `ex2_projected_newton_iff_voronec` (`ExamplesPerpendicular.lean`).

10. **Missing factor `2` in row 2 of Eq. (24) for Example 2** (`main.tex:628-630`, Example 2, `arXiv:2107.04595v1`)
    - *Discrepancy*: Substituting $B_2^1$ into the second Voronec row gives $-2(\dot{q}_1 \dot{q}_3 / \dot{q}_2) \ddot{q}_2$, whereas `main.tex:630` omits the factor `2` (inherited from `main.tex:616`).
    - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_ex2_vnl_row2` (`ex2System 1 1` along $q(s) = (s, s^2/2 + s, s, -\log(s + 1))$ on $(-1/2, \infty)$ at $t = 0$, yielding $3 \neq 2$; [`ErrataCoefficients.lean`](Papers/arxiv_2107_04595/ErrataCoefficients.lean)). Amended in `ex2_projected_newton_iff_voronec` (`ExamplesPerpendicular.lean`).

11. **Extra mass factor inside `C_i^i` in Example 3** (`main.tex:651`, Example 3, Eq. (25), `arXiv:2107.04595v1`)
    - *Discrepancy*: $C_i^i$ prints $M\bigl(1 + \frac{M \dot{q}_i^2}{C^2 - \dot{q}_1^2 - \dot{q}_2^2}\bigr)$ with a spurious second factor $M$ inside the numerator (as confirmed by Eq. (25), `main.tex:660, 665`).
    - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_ex3_coeffC` (`singleParticle3DSystem 2` with $C = 2$ at `((0, ![1, 0]), 0)`, giving $8/3 \neq 10/3$; [`ErrataCoefficients.lean`](Papers/arxiv_2107_04595/ErrataCoefficients.lean)). Amended in `ex3_coeffC_00` and `ex3_coeffC_11` (`ExamplesPerpendicular.lean`).

12. **Omitted dependent-coordinate potential derivative in Corollary 1** (`main.tex:818-830`, Corollary 1, Eq. (36), `arXiv:2107.04595v1`)
    - *Discrepancy*: Assumptions (17) and (27) alone do not imply $\partial U/\partial q_{m+\mu} = 0$: a constant active force along a dependent coordinate satisfies $\mathcal{F} = \mathcal{F}(q_1,\dots,q_m,\dot{q},t)$ while having $U = q_{m+\mu}$ and $\partial\mathcal{L}^*/\partial q_{m+\mu} = \partial U/\partial q_{m+\mu} \neq 0$, leaving $-\sum_\nu (\bar\alpha_\nu - \alpha_\nu)(\partial U/\partial q_{m+\nu})$ nonzero.
    - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_chaplygin_energy_balance` (`singleParticle3DSystem 1` under $\dot{q}_2 = \sqrt{1 - \dot{q}_0^2 - \dot{q}_1^2}$ and $U(q) = q_2$ along $q(s) = (0, 0, s)$, giving $-1 \neq 0$; [`Errata.lean`](Papers/arxiv_2107_04595/Errata.lean)). Amended in `energy_balance_chaplygin` (`EnergyBalance.lean`) by explicitly requiring `hUq : ∀ μ, partialQ U (Fin.natAdd m μ) (q t, t) = 0`.

13. **Spurious `+(1/2) M_2` term in first integral of Example 4** (`main.tex:864`, Example 4, `arXiv:2107.04595v1`)
    - *Discrepancy*: Applying Eq. (37) to Example 4 produces $\frac{1}{2}M_1(\dot{q}_1^2 + \dot{q}_2^2) + \frac{1}{2}M_2\dot{q}_3^2(1 + \dots) - U$, without the stray additive constant $+\frac{1}{2}M_2$.
    - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_ex4_extra_mass_term` (`ex4System 1 1` at `((![1, 2, 1, 1], ![1, 1, 1]), 0)`; [`Errata.lean`](Papers/arxiv_2107_04595/Errata.lean)). Amended in `ex4Energy` and `ex4_systemEnergy` (`ExamplesEnergy.lean`).

14. **Missing minus sign on right-hand side of Example 6** (`main.tex:904`, Example 6, `arXiv:2107.04595v1`)
    - *Discrepancy*: Rearranging $-dU/dt - (\bar\alpha_1 - \alpha_1)(\partial U/\partial q_3) - M\alpha_1\bar{B}_1 = 0$ (`main.tex:894-895`) with $-M\alpha_1\bar{B}_1 = +\frac{M}{2}\frac{C^2}{C^2 - \dot{q}_1^2 - \dot{q}_2^2}\frac{d}{dt}(\dot{q}_1^2 + \dot{q}_2^2)$ requires a minus sign when moved to the right-hand side.
    - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_ex6_rhs_sign` (`singleParticle3DSystem 1` along $q(s) = (1 - \cos s, 0, \sin s)$ at $t = \pi/4$, yielding $-1 \neq 1$; [`Errata.lean`](Papers/arxiv_2107_04595/Errata.lean)). Amended in `ex6_energy_balance` (`ExamplesVelocityNorm.lean`).

15. **Gravity potential discrepancy in Example 8** (`main.tex:998-1000`, Example 8, `arXiv:2107.04595v1`)
    - *Discrepancy*: Under upward vertical gravity $U_{\mathrm{amb}} = -M_1 g y_1 - M_2 g y_2$, restricting to $y_{1,2} = q_y \pm \ell \sin\theta$ yields $U = -(M_1 + M_2) g q_y - (M_1 - M_2) g \ell \sin\theta$, whereas the printed `-(M_1 + M_2 g) q_3` omits $g$ on $M_1$ and drops the unequal-mass $-(M_1 - M_2) g \ell \sin\theta$ term.
    - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_ex8_potential` (`ex8System 2 1 1` with $g = 2$, yielding $-6 \neq -4$ at $(\theta, q_x, q_y) = (0, 0, 1)$ and $-2 \neq 0$ at $(\pi/2, 0, 0)$; [`Errata.lean`](Papers/arxiv_2107_04595/Errata.lean)). Amended in `ex8Potential` and `ex8Energy` (`ExamplesSpecial.lean`).

16. **Spurious `\dot{c}_\nu` in linear affine energy balance (Eq. (45))** (`main.tex:1096-1102`, Eq. (45), `arXiv:2107.04595v1`)
    - *Discrepancy*: Because $\bar\alpha_\nu = \alpha_\nu - c_\nu(t)$ is independent of $c_\nu$, $\bar{B}_\nu$ has no $\dot{c}_\nu$ term (from `main.tex:731`), so subtracting $\dot{c}_\nu (\partial T/\partial\dot{q}_{m+\nu})$ in Eq. (45) is false whenever $\dot{c}_\nu \neq 0$.
    - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_affine_energy_balance_cdot` (`singleParticle3DSystem 1` under $\dot{q}_2 = t$ along $q(s) = (0, 0, s^2/2)$ at $t = 1$; [`Errata.lean`](Papers/arxiv_2107_04595/Errata.lean)). Amended in `barB_affineConstraint` and `energy_balance_affine` (`SpecialConstraints.lean`).

17. **Omitted `\sum_\nu` and `c_\mu \partial a_{\nu,j}/\partial q_{m+\mu}` coupling in Eq. (45)** (`main.tex:1096-1102`, Eq. (45), `arXiv:2107.04595v1`)
    - *Discrepancy*: Eq. (45) drops $\sum_\nu$ before $c_\nu \partial\mathcal{L}^*/\partial q_{m+\nu}$ and omits $\sum_\mu c_\mu \sum_j (\partial a_{\nu,j}/\partial q_{m+\mu}) \dot{q}_j$ in $\bar{B}_\nu$, which arises from $\alpha_\mu \partial\bar\alpha_\nu/\partial q_{m+\mu} - \bar\alpha_\mu \partial\alpha_\nu/\partial q_{m+\mu} = c_\mu \partial a_\nu/\partial q_{m+\mu}$ (`main.tex:725-726`).
    - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_affine_energy_balance` (`singleParticle3DSystem 1` under $\dot{q}_2 = q_2 \dot{q}_0 + 1$ and $U = 2 q_0$ along $q(s) = (s, 0, 2 e^s - 1)$ at $t = 0$; [`Errata.lean`](Papers/arxiv_2107_04595/Errata.lean)). Amended in `energy_balance_affine` (`SpecialConstraints.lean`).

18. **Omitted `+ c^2` and swapped `a^2 q_1^2 \leftrightarrow b^2 q_2^2` in `\mathcal{L}^*` for Example 11** (`main.tex:1109`, Example 11, `arXiv:2107.04595v1`)
    - *Discrepancy*: Squaring $\dot{q}_3 = a q_1 \dot{q}_2 + b q_2 \dot{q}_1 + c$ inside $\frac{1}{2} M \dot{q}_3^2$ yields $(1 + b^2 q_2^2)\dot{q}_1^2 + (1 + a^2 q_1^2)\dot{q}_2^2 + \dots + c^2$, whereas `main.tex:1109` omits $+c^2$ and swaps $a^2 q_1^2$ with $b^2 q_2^2$ on $\dot{q}_1^2, \dot{q}_2^2$.
    - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_ex11_lagrangian` (`singleParticle3DSystem 1` refuting both `+ c²` via $a = b = 0, c = 1$ at `((0, 0), 0)`, `1/2 ≠ 0`, and the swap via $a = 1, b = 0, c = 0$ at `((![1, 0, 0], ![1, 0]), 0)`, `1/2 ≠ 1`; [`Errata.lean`](Papers/arxiv_2107_04595/Errata.lean)). Amended in `ex11_constrainedLagrangian` (`ExamplesSpecial.lean`).

19. **Omitted `+ V(q_1, q_2)` in conserved energy of Example 11** (`main.tex:1113`, Example 11, `arXiv:2107.04595v1`)
    - *Discrepancy*: Since $\mathcal{L}^* = T^* - V$, the Legendre energy integral $\sum_i \dot{q}_i (\partial\mathcal{L}^*/\partial\dot{q}_i) - \mathcal{L}^*$ contains $+V(q_1, q_2)$, which is dropped in `main.tex:1113`.
    - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_ex11_energy_not_conserved` (`singleParticle3DSystem 1` with $a = b = 0, c = 1, V(x,y) = x^2/2$ along $(\sin s, 0, s)$, giving $1 \neq 1/2$ between $t = 0$ and $t = \pi/2$; [`Errata.lean`](Papers/arxiv_2107_04595/Errata.lean)). Amended in `ex11Energy`, `ex11_systemEnergy`, and `ex11_energy_conserved` (`ExamplesSpecial.lean`).

20. **Reversed sign before affine quadratic term in conserved energy of Example 11** (`main.tex:1113`, Example 11, `arXiv:2107.04595v1`)
    - *Discrepancy*: In Eq. (37), $\bar\alpha_1 \alpha_1 - \frac{1}{2} \alpha_1^2 = +\frac{1}{2} (a q_1\dot{q}_2 + b q_2\dot{q}_1 - c)(a q_1\dot{q}_2 + b q_2\dot{q}_1 + c)$, whereas `main.tex:1113` prints a minus sign, failing conservation even when $V = 0$.
    - *Formal witness & repair*: `Papers.arxiv_2107_04595.counterexample_ex11_free_sign` (`singleParticle3DSystem 1` with $a = 1, b = 0, c = 1, V = 0$ along $(s, \log(s + \sqrt{1+s^2}), \sqrt{1+s^2} + s)$ on $(-1/2, \infty)$, giving $3/2 \neq 1$ between $t = 0$ and $t = 1$; [`Errata.lean`](Papers/arxiv_2107_04595/Errata.lean)). Amended in `ex11Energy` (`ExamplesSpecial.lean`).

### Typographical and Notation Notes

* `main.tex:292-293` (Eq. (8)): $\zeta_i$ prints an unbound index $j$ in $\partial\mathbf{X}/\partial q_j$ (should be $q_i$; `rheonomicZeta` uses $i$).
* `main.tex:336` (Remark 1, Eq. (9)): $E_i^r$ prints unbound $\mu$ in $\partial\alpha_\mu/\partial\dot{q}_i$ (should be $\nu$; `coeffE_cartesian` uses $\nu$).
* `main.tex:346, 376` (Example 1): `main.tex:346` prints $\dot{y}_1\dot{y}_1$ for $y_1\dot{y}_1$, and `main.tex:376` writes $m_2$ for $M_2$.
* `main.tex:509-510` (Eq. (18)): the underbrace prints $-\alpha_\nu$ instead of $-\partial\alpha_\nu/\partial q_i$ as written in line 508.
* `main.tex:576, 604, 608` (Example 2): `main.tex:576` prints $q_2 = y_2$ for $q_2 = y_1$; rows 2–3 of Eq. (23) repeat $\mathcal{F}^{(q_1)}$ for $\mathcal{F}^{(q_2)}$ and $\mathcal{F}^{(q_3)}$ (corrected in Eq. (24) at `main.tex:631, 635`).
* `main.tex:648, 666, 671, 674` (Example 3): `main.tex:648, 671, 674` write $m$ for $M$, and `main.tex:666` prints $\mathcal{F}^{(q_1)}$ for $\mathcal{F}^{(q_2)}$.
* `main.tex:856, 872, 880, 882` (Examples 4–5): minor typesetting slips (`\overline{\bar\alpha}_1`, $\dot{x}_N\dot{y}_N$ for $\dot{x}_N\dot{y}_1$, $\nu = 1,\dots,m$ for $k$, and missing $\dot{q}_1$/$\dot{q}_1^2$ in the cancelled middle addend).
* `main.tex:996` (Example 8): swaps $q_1 \leftrightarrow q_3$ in $x_1, y_1, x_2, y_2$ relative to $\dot{q}_3 = \dot{q}_2\tan q_1$ and $T^*$, and writes $-\ell\sin q_3$ in $x_2$ (`ex8System` uses $q_0 = \theta$ and $(q_1, q_2) = (x_{\mathrm{mid}}, y_{\mathrm{mid}})$).
* `main.tex:1017` (Example 9): $\alpha_{2,1} = \alpha_{2,2} = 0$ is a typo for $\alpha_{1,2} = \alpha_{2,1} = 0$.

## Source & Attribution

- **Title**: *Energy balance for nonholonomic nonlinear systems*
- **Author(s)**: Federico Talamucci
- **Copyright**: Copyright © 2021 Federico Talamucci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.04595 (`arXiv:2107.04595v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- **Mathlib**: `EuclideanSpace ℝ (Fin 3)` (`Mathlib.Analysis.InnerProductSpace.PiL2`), `Matrix.PosDef` (`Mathlib.LinearAlgebra.Matrix.PosDef`), `ContDiffAt.implicitFunction` (`Mathlib.Analysis.Calculus.ImplicitContDiff`), Fréchet symmetry (`Mathlib.Analysis.Calculus.FDeriv.Symmetric`), and real calculus for trigonometric, square-root, and logarithmic trajectories.
- **PaperLib**: `PaperLib.Geometry.LorentzFinslerMetricsSymplectic.EulerHomogeneity` (`LorentzFinsler.IsPosCone`, `LorentzFinsler.isPosCone_univ`, `LorentzFinsler.IsPosHomogeneousOn`, `IsPosCone.isPosHomogeneousOn_iff_fderiv_apply_self_real`) for the Lemma 1 Euler homogeneity characterization of $\bar\alpha_\nu = \alpha_\nu$.

## Module Map

| File | Contents |
| --- | --- |
| [`Papers/arxiv_2107_04595.lean`](Papers/arxiv_2107_04595/) | Root umbrella re-exporting all 15 modules |
| [`PhaseSpace.lean`](Papers/arxiv_2107_04595/PhaseSpace.lean) | `ConfigTime`, `PhaseTime`, `liftVel`, trajectory velocities, partial derivatives (`partialQ`, `partialT`, `phasePartialQ`, `phasePartialV`, `phasePartialT`) |
| [`PhaseCalculus.lean`](Papers/arxiv_2107_04595/PhaseCalculus.lean) | Clairaut symmetry, total-time chain rules, `restrictToConstraints`, implicit-to-explicit reduction (`ContDiffAt.implicitFunction`), `restrictedKinetic`, `constrainedLagrangian`, `systemEnergy`, `depMomentum`, `coeffB`, `barAlpha`, `barB`, `linearConstraint`, `affineConstraint` |
| [`HolonomicSystem.lean`](Papers/arxiv_2107_04595/HolonomicSystem.lean) | `ParticleSpace`, `HolonomicSystem`, regularity (`IsRegularAt`), concrete 3D/planar systems, Newton–d'Alembert virtual displacements, mass metric `metricG`, `christoffelXi`, `rheonomicEta`, `rheonomicZeta`, `linearB`, `scalarC`, `kineticEnergy`, `T*` expansion (Eq. (21)) |
| [`EnergyIdentities.lean`](Papers/arxiv_2107_04595/EnergyIdentities.lean) | `restrictedPotential`, unconstrained holonomic balance, `barAlpha`/`barB` power contractions, Legendre differentiation, and explicit `systemEnergy` expansion (Eq. (37)) |
| [`NewtonianEquations.lean`](Papers/arxiv_2107_04595/NewtonianEquations.lean) | Newtonian second-order coefficients (`coeffC`, `coeffD`, `coeffE`, `coeffG`), symmetry and positive definiteness of `coeffC` (Prop. 1), scleronomic vanishing, equivalence with projected Newton–d'Alembert equations (Eq. (7)), Cartesian reductions (Remark 1) |
| [`EnergyBalance.lean`](Papers/arxiv_2107_04595/EnergyBalance.lean) | Main nonlinear nonholonomic energy balance (Prop. 2, Eq. (29)), conservation on preconnected open intervals, repaired Čaplygin energy balance (Cor. 1, Eq. (36)) |
| [`VoronecEquations.lean`](Papers/arxiv_2107_04595/VoronecEquations.lean) | Euler–Lagrange momentum identity, nonlinear Voronec equations (Eq. (12)), equivalence with Newton–d'Alembert and Eq. (7), end-to-end `energy_balance_of_newton_dalembert`, Gibbs–Appell acceleration energy `accelEnergy`, linear Voronec and Čaplygin specializations |
| [`SpecialConstraints.lean`](Papers/arxiv_2107_04595/SpecialConstraints.lean) | Euler homogeneity Lemma 1, simplified balance (Prop. 3, Eq. (39), Remark 2), linear constraints & Jacobi integral (Cor. 2, Eqs. (40)–(41)), homogeneous quadratic ratios (Eqs. (42)–(43)) & 3D two-particle forms, repaired affine balance (Eq. (45)) |
| [`ExamplesEnergy.lean`](Papers/arxiv_2107_04595/ExamplesEnergy.lean) | Diagonal Cartesian helpers, nonholonomic pendulum (Ex. 4), and $N$ planar particles with parallel velocities (Ex. 5) |
| [`ExamplesVelocityNorm.lean`](Papers/arxiv_2107_04595/ExamplesVelocityNorm.lean) | Constant-speed 3D particle (Ex. 6, amended sign) and two 3D particles with equal velocity norms (Ex. 7) |
| [`ExamplesEquations.lean`](Papers/arxiv_2107_04595/ExamplesEquations.lean) | Nonholonomic pendulum explicit constraint equivalence and `coeffC`/`coeffD`/`coeffE`/`coeffG` (Ex. 1) |
| [`ExamplesPerpendicular.lean`](Papers/arxiv_2107_04595/ExamplesPerpendicular.lean) | Two planar perpendicular-velocity particles (Ex. 2) and constant-speed particle equations of motion and Voronec–Eq. (7) cancellation (Ex. 3) |
| [`ExamplesSpecial.lean`](Papers/arxiv_2107_04595/ExamplesSpecial.lean) | Rigid-rod skate (Ex. 8), joining-line orthogonal planar particles (Ex. 9), coupled perpendicular/joining-line equivalence (Ex. 10), and 3D particle with affine constraint (Ex. 11) |
| [`ErrataCoefficients.lean`](Papers/arxiv_2107_04595/ErrataCoefficients.lean) | 10 genuine-carrier counterexamples refuting unamended Section 2 coefficient and equation formulas (`coeffC`, `coeffE`, `coeffG`, Ex. 1–3) under standard Lean axioms |
| [`Errata.lean`](Papers/arxiv_2107_04595/Errata.lean) | 10 genuine-carrier counterexamples refuting unamended linear Voronec, Čaplygin, affine, and Section 3–4 example formulas (Ex. 4, 6, 8, 11) under standard Lean axioms |

## Paper-to-Lean Correspondence

- **Section 2 — Constraint reduction & Newtonian equations (`main.tex:187–341`)**:
  - Implicit-to-explicit reduction (Eq. (1) → Eq. (2)): `exists_explicit_constraints_of_det_ne_zero` (`PhaseCalculus.lean`).
  - Projected Newton–d'Alembert equations (Eqs. (4)–(6)): `newton_dalembert_iff_projected` (`HolonomicSystem.lean`).
  - Explicit second-order equations (Eq. (7)), Proposition 1 (`coeffC` positive definite), and Remark 1 Cartesian reductions (Eq. (9)): `projected_newton_iff_vnl2`, `coeffC_posDef`, `coeffC_det_pos`, `coeffC_cartesian_diag`, `coeffE_cartesian`, `coeffG_cartesian` (`NewtonianEquations.lean`).
- **Section 2.1–2.2 — Voronec, Gibbs–Appell, and Čaplygin equations (`main.tex:396–565`)**:
  - Nonlinear Voronec equivalence and Gibbs–Appell identity: `projected_newton_iff_voronec`, `voronec_iff_vnl2`, `partialAccel_accelEnergy_eq` (`VoronecEquations.lean`).
  - Quadratic-affine $T^*$ (Eq. (21)): `restrictedKineticEnergy_eq_tmobile` (`HolonomicSystem.lean`).
  - Linear Voronec (Eqs. (15)–(16)) and nonlinear/linear Čaplygin specializations (Eqs. (18), (20)): `voronec_linear_eq`, `voronec_linear_stationary_eq`, `chaplygin_nonlinear_eq`, `chaplygin_linear_eq` (`VoronecEquations.lean`).
  - Section 2 worked examples: Example 1 (`ExamplesEquations.lean`), Examples 2–3 (`ExamplesPerpendicular.lean`).
- **Section 3 — Energy balance (`main.tex:681–918`)**:
  - Proposition 2 (Eqs. (29)–(31)): `energy_balance_voronec`, `energy_balance_voronec_system`, `energy_conserved_voronec` (`EnergyBalance.lean`), and end-to-end `energy_balance_of_newton_dalembert` (`VoronecEquations.lean`).
  - Corollary 1 (Eq. (36), repaired with $\partial U/\partial q_{m+\mu} = 0$): `energy_balance_chaplygin` (`EnergyBalance.lean`).
  - Explicit mechanical energy (Eq. (37)): `systemEnergy_kineticEnergy_eq_explicit` (`EnergyIdentities.lean`).
  - Section 3 worked examples: Examples 4–5 (`ExamplesEnergy.lean`), Examples 6–7 (`ExamplesVelocityNorm.lean`).
- **Section 4 — Special classes of constraints (`main.tex:920–1119`)**:
  - Lemma 1 & Proposition 3 (Eq. (39)) & Remark 2: `barAlpha_eq_iff_isPosHomogeneousOn`, `barAlpha_eq_iff_isPosHomogeneous`, `energy_balance_of_barAlpha_eq`, `energy_conserved_of_barAlpha_eq` (`SpecialConstraints.lean`).
  - Linear constraints (Eq. (40)) & Corollary 2 Jacobi integral (Eq. (41)): `energy_balance_linear`, `energy_conserved_linear_stationary`, `systemEnergy_linear_stationary_eq` (`SpecialConstraints.lean`).
  - Homogeneous quadratic ratios (Eqs. (42)–(43)) and 3D two-particle quadratic forms: `homQuad_constraint_iff`, `quadRatioConstraint_posHomogeneous`, `energy_balance_quadRatio`, `energy_conserved_quadRatio`, `twoParticleParallelConstraint₁`, `twoParticleParallelConstraint₂`, `twoParticleOrthoConstraint`, `twoParticleEqualNormConstraint` (`SpecialConstraints.lean`).
  - Linear affine constraints (Eq. (44), repaired Eq. (45)): `barB_affineConstraint`, `energy_balance_affine`, `energy_conserved_affine_stationary` (`SpecialConstraints.lean`).
  - Section 4 worked examples: Examples 8–11 (`ExamplesSpecial.lean`).
