# Phase Mixing for Solutions to 1D Transport Equation in a Confining Potential

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sanchit Chaturvedi and Jonathan Luk, *Phase mixing for solutions to 1D
transport equation in a confining potential* (`arXiv:2109.12402v2`,
`Glassey.VP.210924.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on statement conventions, signs, and intermediate proof identities in Sanchit Chaturvedi and
Jonathan Luk, *Phase mixing for solutions to 1D transport equation in a confining potential*
(`arXiv:2109.12402v2`, `Glassey.VP.210924.tex`).

1. **Spatial Supremum Domain in Theorem 1.1 (`Glassey.VP.210924.tex`, lines 238, 241, and 532)**
   - *Source statement*: Theorem 1.1 states
     $\sup_{x \in \mathbb{R}} |\partial_t \varphi|(t, x) \le C \langle t \rangle^{-2} \|f_0\|_{C^2}$
     where $\varphi$ is normalized at the origin by $\partial_{xx}^2 \varphi(t, x) =
     \int_{\mathbb{R}} f(t, x, v)\,dv$ and $\varphi(t, 0) = \partial_x \varphi(t, 0) = 0$
     (Eq. (1.2)).
   - *Discrepancy*: By Lemma 5.1,
     $\partial_t \varphi(t, x') = -\int_0^{x'}\!\int_{\mathbb{R}} v f(t, y, v)\,dv\,dy +
     x' \int_{\mathbb{R}} v f(t, 0, v)\,dv$. While Proposition 5.7 bounds the first integral
     uniformly in $x' \in \mathbb{R}$ and Proposition 5.3 bounds
     $|\int_{\mathbb{R}} v f(t, 0, v)\,dv| \lesssim \langle t \rangle^{-2} \|f_0\|_{C^2}$,
     integrating the $x = 0$ velocity moment over $y \in [0, x']$ introduces a factor of $x'$
     (omitted at line 532). Whenever $\int_{\mathbb{R}} v f(t_0, 0, v)\,dv \ne 0$,
     $|\partial_t \varphi(t_0, x')|$ grows linearly as $|x'| \to \infty$, so
     $\sup_{x \in \mathbb{R}} |\partial_t \varphi(t_0, x)|$ is unbounded over non-compact
     $x \in \mathbb{R}$.
   - *Formalization and counterexample*:
     `Papers.arxiv_2109_12402.thm_main_unbounded_in_x` constructs a smooth nonnegative initial
     datum $f_0$ supported in $\mathcal{E}_{1/10}(1/4)$ and its exact linear transport evolution
     $f$ such that at a positive time $t_0 > 0$, $|\partial_t \varphi(t_0, x')|$ exceeds any
     prescribed bound $M > 0$ for sufficiently large $x' > 0$.
     `Papers.arxiv_2109_12402.thm_main_pointwise` establishes the global pointwise bound
     $|\partial_t \varphi(t, x)| \le C(1 + |x|)(1 + t^2)^{-1}\|f_0\|_{C^2}$, and
     `Papers.arxiv_2109_12402.thm_main_on_Icc` / `Papers.arxiv_2109_12402.thm_main` prove the
     uniform supremum bound $\sup_{x \in [-R, R]} |\partial_t \varphi(t, x)| \le
     C(1 + t^2)^{-1}\|f_0\|_{C^2}$ on every compact spatial interval $[-R, R]$, including the
     spatial support $[-\sqrt{2 c_s^{-1}}, \sqrt{2 c_s^{-1}}]$ of $f$.

2. **Overall Sign in Lemma 5.1 (`Glassey.VP.210924.tex`, lines 519–530)**
   - *Source statement*: Lemma 5.1 states
     $\varphi_t(x') = \int_0^{x'}\!\int_{\mathbb{R}} v [f(y, v) - f(0, v)]\,dv\,dy$ and writes
     $\rho_t = \int_{\mathbb{R}} v \partial_x f\,dv$ on line 524.
   - *Discrepancy*: From Eq. (1.1) ($\partial_t f + v \partial_x f - \Phi'(x)\partial_v f = 0$),
     integrating in $v$ gives $\partial_t \int_{\mathbb{R}} f\,dv = -\int_{\mathbb{R}}
     v \partial_x f\,dv$. Integrating twice in $x$ from $0$ yields
     $\partial_t \varphi(t, x') = -\int_0^{x'}\!\int_{\mathbb{R}} v [f(t, y, v) - f(t, 0, v)]\,dv\,dy$,
     carrying an overall minus sign opposite to line 521.
   - *Formalization and counterexample*:
     `Papers.arxiv_2109_12402.deriv_time_poissonPotential` proves the exact signed identity, and
     `Papers.arxiv_2109_12402.lem_phi_t_sign_discrepancy_at_zero` verifies at $t = 0$, $x' = 2$,
     $\varepsilon = 1/10$ for the smooth compactly supported datum `firstQuadrantBump` that
     $\partial_t \varphi(0, 2) < 0$ while the unsigned integral is strictly positive.

3. **Set Union vs. Intersection in Lemma 5.2 (`Glassey.VP.210924.tex`, lines 537–541)**
   - *Source statement*: Lines 538 and 541 describe the level set $\{x = 0\}$ in action-angle
     coordinates via $\{Q = \pi/2\} \cap \{Q = -\pi/2\} \cup \{(x, v) = (0, 0)\}$.
   - *Discrepancy*: The sets $\{Q = \pi/2\}$ and $\{Q = -\pi/2\}$ are disjoint; the true level-set
     identity uses their union $\{Q = \pi/2\} \cup \{Q = -\pi/2\}$.
   - *Formalization and counterexample*:
     `Papers.arxiv_2109_12402.lem_Q_at_pi_2_inter_empty` proves the intersection is empty, and
     `Papers.arxiv_2109_12402.lem_Q_at_pi_2` formalizes the union characterization.

4. **Jacobian Factor in Lemma 5.5 and Proposition 5.7 (`Glassey.VP.210924.tex`, lines 605 and
   643–661)**
   - *Source statement*: Line 605 writes $dv\,dx = c(K)\,dQ\,dK$, and lines 643–661 accordingly
     write $c(K)\sqrt{2K} S(Q, K)$ in the action-angle integrals.
   - *Discrepancy*: Since $\det \frac{\partial(Q, K)}{\partial(x, v)} = c(K)$ (Section 3.2,
     line 434), the inverse map $(Q, K) \mapsto (x, v)$ has Jacobian determinant $c(K)^{-1}$, so
     $dv\,dx = c(K)^{-1}\,dQ\,dK$. Under the true factor $c(K)^{-1}$,
     $c(K)^{-1}\sqrt{2K} S(Q, K) = -\partial_Q x_\varepsilon(Q, K)$, allowing the inner
     $Q$-integral in Proposition 5.7 to evaluate in closed form to $\min(x', x_\varepsilon(|Q'|, K))$.
   - *Formalization and counterexample*:
     `Papers.arxiv_2109_12402.lem_jacobian_integral` proves the 2D Lebesgue change of variables
     with weight $c_\varepsilon(K)^{-1}$, and `Papers.arxiv_2109_12402.lem_jacobian_discrepancy`
     verifies on $S = \{0 < H_1 < 1\}$ that $\mathrm{Area}(S) = \iint c_1(K)^{-1}\,dQ\,dK <
     2\pi < \iint c_1(K)\,dQ\,dK$.

5. **Square Root in Cutoff Angle and Missing Absolute Value / Decay Prefactor in Proposition 5.7
   (`Glassey.VP.210924.tex`, lines 632, 652, 663, and 689)**
   - *Source statement*: Lines 652 and 663 define the cutoff angle $\mathfrak{Q}_K$ and transition
     energy $\mathfrak{H}_{Q'}$ via $\arccos(\Phi(x') / H)$ and $\arccos(\Phi(x') /
     \mathfrak{H}_{Q'})$; line 632 omits absolute value bars around
     $\int_0^{x'}\!\int_{\mathbb{R}} v f(t, y, v)\,dv\,dy$; and line 689 omits both the $t^{-2}$
     prefactor and absolute value bars in $T_1 + T_2 \lesssim \sum_{\ell \le 2} \sup_K
     \|Y^\ell \bar{g}\|_{L^2_Q}$.
   - *Discrepancy*: Along an energy surface $H = \frac{v^2}{2} + \Phi_\varepsilon(x)$ with
     $v = \sqrt{2H}\sin\chi$, one has $\Phi_\varepsilon(x) = H \cos^2 \chi$, so
     $\Phi_\varepsilon(x) = \Phi_\varepsilon(x')$ corresponds to
     $\chi = \arccos(\sqrt{\Phi_\varepsilon(x') / H})$ rather than $\arccos(\Phi_\varepsilon(x') / H)$.
   - *Formalization and counterexample*:
     `Papers.arxiv_2109_12402.cutoff_angle_sq_discrepancy` verifies at $\varepsilon = 0$, $H = 4$,
     $x' = 2$ ($\Phi_0(x') = 2$) that $\Phi_0(x_0(\arccos(\sqrt{\Phi_0(x')/H}), H)) = 2$ while
     $\Phi_0(x_0(\arccos(\Phi_0(x')/H), H)) = 1 \ne 2$, and `Papers.arxiv_2109_12402.prop_bulk_term`
     formalizes the full signed/absolute-value $O((1 + t^2)^{-1})$ bound.

6. **Intermediate Integration-by-Parts Identities in Propositions 5.3 and 5.7
   (`Glassey.VP.210924.tex`, lines 584 and 686)**
   - *Source proof steps*: Line 584 expands $\partial_Q^2 \bar{f} = (t c'(K))^{-2}(Y + \partial_K)^2
     \bar{f}$ as $(|c'(K)|^2 t^2)^{-1}(Y^2 \bar{f} + 2\partial_K Y \bar{f} + \partial_K^2 \bar{f})$,
     omitting the commutator $[\partial_K, Y]\bar{f} = t c''(K)\partial_Q \bar{f}$ (which adds
     $-\frac{c''(K)}{c'(K)}(Y\bar{f} + \partial_K \bar{f})$ inside the parentheses). Line 686
     asserts that no boundary term arises on the second integration by parts in $K$ across
     $K = \mathfrak{H}_{Q'}$, overlooking the jump in $\partial_K \min(x', x_\varepsilon(|Q'|, K))$
     at $K = \mathfrak{H}_{Q'}$ (which carries the $t^{-2}$ factor and multiplies $\bar{g}$ rather
     than $\partial_Q \bar{g}$).
   - *Formalization*: Both final $O((1 + t^2)^{-1})$ bounds remain valid and are proved in
     `Papers.arxiv_2109_12402.prop_term_x_zero` and `Papers.arxiv_2109_12402.prop_bulk_term` via
     step-by-step integration by parts (`Papers.arxiv_2109_12402.abs_integral_pi_div_two_sub_le_inv_sq`
     and `Papers.arxiv_2109_12402.abs_integral_min_mul_deriv_Q_le_inv_sq`).

7. **Section 3 Angular-Speed Factor and Lemma 4.3 Domain Guard (`Glassey.VP.210924.tex`,
   Eq. (3.1)–Eq. (3.2), lines 376–438, and Lemma 4.3, lines 467–507)**
   - *Source statement*: Section 3 writes $a(\chi, H) = \sqrt{2}(1 + 2\varepsilon x^2) /
     \sqrt{1 + \varepsilon x^2}$ in Eq. (3.2) (dropping a factor of $1/\sqrt{2}$ from
     $\partial_x \chi$ and $\partial_v \chi$ in Eq. (3.1)), and Lemma 4.3 states
     $\inf_{K \in [c_s, c_s^{-1}]} |c'(K)| \ge \delta$ for $c_s < +\infty$ and sufficiently small
     $\varepsilon > 0$.
   - *Formalization*: With $\chi = \arcsin(v / \sqrt{2H})$ and $\Phi_\varepsilon(x) = H - v^2 / 2$,
     one has $\sqrt{2H}\cos\chi = \mathrm{sgn}(x)\sqrt{2\Phi_\varepsilon(x)}$, giving the true
     angular speed $a_\varepsilon(\chi, H) = (1 + 2\varepsilon x^2) / \sqrt{1 + \varepsilon x^2}$
     (`Papers.arxiv_2109_12402.angularSpeed`). At $\varepsilon = 0$, the true frequency is
     $c_0(H) = 1$ whereas the source formula gives $\sqrt{2}$
     (`Papers.arxiv_2109_12402.section3_eps_zero_paper_speed_discrepancy`). In Lemma 4.3,
     `Papers.arxiv_2109_12402.deriv_frequency_pos_on` holds for every $\varepsilon > 0$ and
     $c_s > 0$ without requiring small $\varepsilon$, and `Papers.arxiv_2109_12402.lem_c_prime_bound`
     includes the explicit domain guard $0 < c_s \le 1$ so that $[c_s, c_s^{-1}]$ is nonempty when
     taking `sInf`.

## Source & Attribution

- **Title**: *Phase mixing for solutions to 1D transport equation in a confining potential*
- **Author(s)**: Sanchit Chaturvedi, Jonathan Luk
- **Copyright**: Copyright © 2022 Sanchit Chaturvedi, Jonathan Luk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.12402 (`arXiv:2109.12402v2`); DOI: https://doi.org/10.3934/krm.2022002; Kinetic and Related Models
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, action-angle coordinate constructions, commuting vector
field identities, intermediate lemmas, propositions, and the main quantitative phase-mixing theorem
from `arXiv:2109.12402v2` (`Glassey.VP.210924.tex`), proved under standard Lean axioms:

- **Confining Potential, Linear Transport, and Vlasov--Poisson System (Sections 1–2)**:
  For $\varepsilon > 0$, $\Phi_\varepsilon(x) = \frac{x^2}{2} + \frac{\varepsilon x^4}{2}$,
  Hamiltonian $H_\varepsilon(x, v) = \frac{v^2}{2} + \Phi_\varepsilon(x)$, compact energy shells
  $\mathcal{E}_\varepsilon(c_s) = \{c_s \le H_\varepsilon(x, v) \le c_s^{-1}\}$, the 1D linear
  transport PDE $\partial_t f + v \partial_x f - \Phi_\varepsilon'(x)\partial_v f = 0$, the
  nonlinear 1D Vlasov--Poisson system in Poisson-bracket form $\partial_t f + \{H_\varepsilon +
  \varphi, f\} = 0$, and the normalized Poisson potential
  $\varphi(t, x) = \int_0^x \int_0^y \int_{\mathbb{R}} f(t, z, v)\,dv\,dz\,dy$ solving
  $\partial_{xx}^2 \varphi(t, x) = \int_{\mathbb{R}} f(t, x, v)\,dv$ with
  $\varphi(t, 0) = \partial_x \varphi(t, 0) = 0$.
- **Action-Angle Variables (Section 3)**:
  Smooth spatial rectification $x \mapsto \mathrm{sign}(x)\sqrt{2\Phi_\varepsilon(x)}$ and its
  global smooth inverse, intermediate $(\chi, H)$ coordinates, angular speed
  $a_\varepsilon(\chi, H) = (1 + 2\varepsilon x^2) / \sqrt{1 + \varepsilon x^2}$,
  period integral $T_\varepsilon(H)$ and frequency $c_\varepsilon(H) = 2\pi / T_\varepsilon(H)$,
  canonical angle coordinate $Q_\varepsilon(\chi, H) = c_\varepsilon(H) \int_0^\chi
  a_\varepsilon(\eta, H)^{-1}\,d\eta$, global inverse $\chi_\varepsilon(Q, K)$, forward and inverse
  coordinate maps $(Q, K) \leftrightarrow (x, v)$, and the 2D Lebesgue Jacobian formula
  $dv\,dx = c_\varepsilon(K)^{-1}\,dQ\,dK$.
- **Commuting Vector Field and Frequency Monotonicity (Section 4)**:
  Exact commutation $[\partial_t - c_\varepsilon(K)\partial_Q,\, Y] = 0$ for
  $Y = t c_\varepsilon'(K)\partial_Q - \partial_K$ (Lemma 4.1), global characteristic flow and
  well-posedness of the linear transport equation, uniform $L^\infty$ bounds on $Y^\ell \bar{f}$
  for $\ell \le 2$ (Lemma 4.2), and uniform strict positivity $\inf_{K \in [c_s, c_s^{-1}]}
  c_\varepsilon'(K) \ge \delta > 0$ (Lemma 4.3).
- **Quantitative Phase Mixing for $\partial_t \varphi$ (Section 5 & Theorem 1.1)**:
  Exact representation $\partial_t \varphi(t, x') = -\int_0^{x'}\!\int_{\mathbb{R}} v
  [f(t, y, v) - f(t, 0, v)]\,dv\,dy$ (Lemma 5.1), $\{x = 0\}$ level-set characterization
  $\{Q = \pi/2\} \cup \{Q = -\pi/2\}$ (Lemma 5.2), $2\pi$-periodic Poincaré inequalities and
  mean-zero periodic antiderivatives (Lemma 5.6), $O((1 + t^2)^{-1})$ decay of the $x = 0$
  velocity moment (Proposition 5.3) and bulk velocity-weighted integral (Proposition 5.7), and
  the main phase-mixing theorem (Theorem 1.1) yielding
  $|\partial_t \varphi(t, x)| \le C (1 + |x|)(1 + t^2)^{-1}\|f_0\|_{C^2}$ globally in $x$ and
  $\sup_{x \in [-R, R]} |\partial_t \varphi(t, x)| \le C (1 + t^2)^{-1}\|f_0\|_{C^2}$ on every
  compact spatial interval $[-R, R]$ (in particular across the spatial support
  $[-\sqrt{2 c_s^{-1}}, \sqrt{2 c_s^{-1}}]$ of $f$). See `## Formalization Notes` for mathematical
  notes on signs, Jacobian orientation, and spatial domain conventions in the preprint.

## Module Map

- `Papers.arxiv_2109_12402` (`Papers/arxiv_2109_12402.lean`): root import aggregator exporting all
  formalized modules.
- `Papers.arxiv_2109_12402.Potential`: confining potential, Hamiltonian, energy shells, $C^2$
  norms, linear transport and Vlasov--Poisson equations, Poisson potential, Lemma 5.1, and smooth
  compactly supported bump witnesses.
- `Papers.arxiv_2109_12402.PeriodicAntiderivative`: $2\pi$-periodic Wirtinger/Poincaré
  inequalities, canonical mean-zero periodic antiderivatives (Lemma 5.6), Fourier/Parseval bounds,
  and commutation with $Y$.
- `Papers.arxiv_2109_12402.PhaseAngle`: spatial rectification, $(\chi, H)$ coordinates, angular
  speed, period and frequency functions, uniform lower bound on $c_\varepsilon'$ (Lemma 4.3), and
  angle coordinate $Q_\varepsilon(\chi, H)$.
- `Papers.arxiv_2109_12402.CommutingField`: action-angle transport operator, commutation with $Y$
  (Lemma 4.1), characteristic invariance, and abstract origin-integral decay.
- `Papers.arxiv_2109_12402.ActionAngle`: global inverse $\chi_\varepsilon(Q, K)$, coordinate
  diffeomorphism $(Q, K) \leftrightarrow (x, v)$, $\{x = 0\}$ level sets (Lemma 5.2), 2D Jacobian
  change of variables (Lemma 5.5), and small-$\varepsilon$ energy monotonicity.
- `Papers.arxiv_2109_12402.TransportFlow`: action-angle pullback PDE, global characteristic flow,
  existence, uniqueness, nonnegativity, and support preservation for linear transport, and uniform
  $L^\infty$ bounds on $Y^\ell \bar{f}$ (Lemma 4.2).
- `Papers.arxiv_2109_12402.BulkReduction`: $(y, v)$-box $L^\infty$ estimate, closed-form inner
  $Q$-integral evaluation $\min(x', x_\varepsilon(|Q'|, K))$, and action-angle Fubini reduction.
- `Papers.arxiv_2109_12402.BulkEstimate`: support and $L^\infty$ preservation under parametric
  periodic antiderivatives and two-step integration by parts bulk decay estimate.
- `Papers.arxiv_2109_12402.OriginDecay`: action-angle reduction and $O((1 + t^2)^{-1})$ decay
  estimate for $\int_{\mathbb{R}} v f(t, 0, v)\,dv$ (Proposition 5.3).
- `Papers.arxiv_2109_12402.BulkDecay`: phase-space parity identity and $O((1 + t^2)^{-1})$ decay
  estimate for $\int_0^{x'}\!\int_{\mathbb{R}} v f(t, y, v)\,dv\,dy$ (Proposition 5.7).
- `Papers.arxiv_2109_12402.PhaseMixing`: main quantitative phase-mixing theorem (Theorem 1.1),
  well-posedness and uniqueness synthesis, non-vacuity witness, and spatial-supremum
  counterexample.
