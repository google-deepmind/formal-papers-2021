# Formalization of `arXiv:2101.03922`: Dirac Hamiltonian in a Supersymmetric Framework

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Bijan Bagchi and Rahul Ghosh, *Dirac
Hamiltonian in a supersymmetric framework*, covering all mathematical sections (Sections 2–5,
Eqs. (2.1)–(5.23)) of `main.tex`.

## Scope

- **Namespace isolation**: All definitions, lemmas, and theorems live inside
  `namespace Papers.arxiv_2101_03922` and are re-exported by
  [`Papers/arxiv_2101_03922.lean`](Papers/arxiv_2101_03922/).
- **Mathematical scope**:
  - Sections 1, 6, 7, and 8 are introductory, concluding, acknowledgment, and data-availability
    prose containing no formal statements.
  - Sections 2, 3, 4, 5.1, 5.2, and 5.3 (Eqs. (2.1)–(5.23)) are formalized in full on canonical
    `Mathlib` and `PaperLib` carriers (Pauli matrices, $L^2$ spaces, physicists' Hermite
    polynomials and harmonic oscillator eigenfunctions, Kummer confluent hypergeometric functions
    `Complex.kummerM`, generalized Laguerre polynomials, and interval/Lebesgue integrals).
  - In Section 5.3, beyond the algebraic SUSY matching and the Dorignac-to-Urabe potential limit
    (Eqs. (5.17)–(5.23)), the formalization also proves the full classical-period isochronicity
    theorems showing that both the scaled isotonic potential $V(x; 1, \beta)$ and Urabe's
    potential $V(x; \zeta)$ have energy-independent period $T(E) = 2\pi/\omega$.
  - Eleven mathematical or typographical discrepancies in the source text are documented in
    `## Formalization Notes`, each accompanied by a compiling Lean counterexample theorem and a
    proved amended statement.

## Section-to-Module Map

| Source section | Equations (`main.tex`) | Lean module | Key formalized results |
|:--- |:--- |:--- |:--- |
| Section 2 | Eqs. (2.1)–(2.10) (L81–123) | [`SQMOperators.lean`](Papers/arxiv_2101_03922/SQMOperators.lean) | Pauli ladder matrices $\sigma_\pm$, $N = 2$ supercharges $Q, Q^\dagger$, nilpotency $Q^2 = (Q^\dagger)^2 = 0$, commutators $[Q, \mathcal{H}] = [Q^\dagger, \mathcal{H}] = 0$, diagonal SUSY Hamiltonian $\mathcal{H} = \mathrm{diag}(\mathcal{H}_+, \mathcal{H}_-)$, partner potentials $V_\pm$, Note 1 counterexample (`erratum_sqmMinus_double_minus`). |
| Section 2 | Eqs. (2.11)–(2.12) (L124–135) | [`SQMSpectrum.lean`](Papers/arxiv_2101_03922/SQMSpectrum.lean) | Unbroken SUSY ground state $\psi_0^+$, forward uniqueness and non-degeneracy of $\ker \mathcal{L}$, mutual $L^2(\mathbb{R})$ exclusion between $\ker \mathcal{L}$ and $\ker \mathcal{L}^\dagger$, annihilation $\mathcal{L}\psi_0^+ = 0$ and $\mathcal{H}|0\rangle = 0$, bilateral coercivity $L^2(\mathbb{R})$ normalizability, intertwining $\mathcal{L}\mathcal{H}_+ = \mathcal{H}_-\mathcal{L}$ and $\mathcal{H}_+\mathcal{L}^\dagger = \mathcal{L}^\dagger\mathcal{H}_-$, isospectrality & double degeneracy, harmonic oscillator witnesses, Note 2 counterexample (`erratum_sqm_groundState_not_memLp`). |
| Section 3 | Eqs. (3.1)–(3.17) (L137–217) | [`Dirac1D.lean`](Papers/arxiv_2101_03922/Dirac1D.lean) | General 1D Dirac Hamiltonian $H_D$, cyclic representations $H_D^{(2)}, H_D^{(3)}$, phase gauge elimination of $U(x)$, quadratic quasi-Hamiltonian $\mathcal{K} = H_D^2 + 2\gamma H_D + (\delta - m_0^2 c^4)I_2$ and all four matrix entries $\mathcal{K}_{ij}$, perfect-square reduction $\mathcal{K}' = (H_D + \gamma)^2$, constant-scalar diagonal SQM form. |
| Section 4 | Eqs. (4.1)–(4.10) (L218–257) | [`PlanarDirac.lean`](Papers/arxiv_2101_03922/PlanarDirac.lean) | Planar zero-mass Dirac Hamiltonian $H_P$ with minimal electromagnetic coupling, Landau gauge reduction $\vec{A} = (0, A_y(x), 0)$, planar quasi-Hamiltonian $\mathcal{K} = H_P^2 + 2\gamma H_P + \delta$ and explicit entries $\mathcal{K}_{11}, \mathcal{K}_{12}, \mathcal{K}_{21}, \mathcal{K}_{22}$, constant-scalar diagonalization, vanishing-scalar shift $\mathcal{K} = H_P^2 - C^2/4$. |
| Section 4 | Eqs. (4.11)–(4.15) (L258–280) | [`PlanarDiracSeparated.lean`](Papers/arxiv_2101_03922/PlanarDiracSeparated.lean) | Separated spinor $\Psi(x,y) = e^{iky}(\psi^+(x), i\psi^-(x))^{\mathsf{T}}$, exact equivalence between $H_P\Psi = E\Psi$, radial matrix form, and coupled first-order equations, disentangled second-order SQM Schrödinger equations with squared eigenvalue $(Ec/v_F)^2$, identification with $\mathcal{K}_{11}, \mathcal{K}_{22}$, Formalization notes 3–4 counterexamples (`erratum_planarDirac_matrix_eq_factor_I`, `erratum_planarDirac_disentangled_sq`). |
| Section 5.1 | Eqs. (5.1)–(5.3) (L283–299) | [`LinearHarmonic.lean`](Papers/arxiv_2101_03922/LinearHarmonic.lean) | Linear vector potential $A_y(x) = \lambda x + \mu$, superpotential $W(x) = \frac{\omega}{2}x + \kappa$, harmonic oscillator Hamiltonian $H_{ho}$, Hermite-polynomial eigenfunctions on `Real.harmonicOscillatorEigenfun`, $L^2(\mathbb{R})$ orthonormality, exact spectrum $\mathcal{E}_n = \hbar\omega n$ (and $\omega n$ at $\hbar = 1$), Note 5 counterexample (`erratum_linearHarmonic_eigenvalue_hbar`). |
| Section 5.2 | Eqs. (5.4)–(5.8), (5.10)–(5.12) (L300–342) | [`SingularIsochronous.lean`](Papers/arxiv_2101_03922/SingularIsochronous.lean) | Singular vector potential $A_y(x) = px + q/x + r$, superpotential $W(x) = k + lx + z/x + t$, singular isochronous pair $V_\pm(x) = (2z \mp 1) + x^2 + (z^2 \pm z)/x^2$, Flügge confluent hypergeometric solutions via `Complex.kummerM`, ODE verification, Laguerre polynomial termination, $L^2(0,\infty)$ normalizability and large-$x$ divergence, Formalization notes 6–7 counterexamples. |
| Section 5.2 | Eqs. (5.9), (5.13)–(5.16) (L325–358) | [`SingularSpectrum.lean`](Papers/arxiv_2101_03922/SingularSpectrum.lean) | Singular isochronous Schrödinger operator, general-$\hbar$ and $\hbar = 1$ repaired two-branch spectra and $L^2(0,\infty)$ eigenfunction theorems, isospectrality for $\beta \ge 1/2$, $\beta = 0$ and $\beta = -1$ specializations, Rayleigh-quotient spectral lower bound, Formalization notes 8–10 counterexamples. |
| Section 5.3 | Eqs. (5.17)–(5.23) (L359–393) | [`IsotonicUrabe.lean`](Papers/arxiv_2101_03922/IsotonicUrabe.lean) | Shifted isotonic superpotential $W(x) = r(\eta x + 1) - s/(\eta x + 1)$, partner potentials $V_\pm$ and exact matching to $V_{\mathrm{isotonic}}$, uniqueness of $(r, s, \Lambda)$, extended vector potential, scaled isotonic potential $V(x; 1, \beta)$, Urabe's potential $V(x; \zeta)$, Dorignac two-parameter interpolation and $m \to 0$ limit, classical-period isochronicity $T(E) = 2\pi/\omega$, Note 11 counterexample (`erratum_isotonicPartnerPot_denominator`). |

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX
source `main.tex` of Bijan Bagchi and Rahul Ghosh, *Dirac
Hamiltonian in a supersymmetric framework* (`arXiv:2101.03922`, Journal of Mathematical Physics,
2021, DOI `10.1063/5.0043854`).

Each entry cites the exact equation and line number in `main.tex`, states the discrepancy, points
to a compiling Lean 4 counterexample theorem in `namespace Papers.arxiv_2101_03922`, and
identifies the corresponding amended theorem proved under standard Lean axioms.

---

### 1. Section 2, Eq. (2.9) (`main.tex`, line 117): Double minus sign in $\mathcal{H}_-$

- **Source statement**: Line 117 prints
  $$\mathcal{H}_- = \mathcal{L}\mathcal{L}^\dagger = --\frac{\hbar^2}{2m}\partial^2 + V^{(-)}(x) - \Lambda.$$
- **Note**: The duplicated minus sign `--` reads literally as $+\frac{\hbar^2}{2m}\partial^2$,
  which disagrees with the factorized operator $\mathcal{L}\mathcal{L}^\dagger$ defined from
  Eq. (2.5) and with Eq. (2.8)/(2.10), where the kinetic term is $-\frac{\hbar^2}{2m}\partial^2$.
- **Lean counterexample**: `Papers.arxiv_2101_03922.erratum_sqmMinus_double_minus`
  (`SQMOperators.lean`), evaluated on $m = 1$, $\hbar = \sqrt{2}$, $W \equiv 0$, $\Lambda = 0$,
  $\psi(x) = x^2$ at $x = 0$.
- **Formalized statement**: `Papers.arxiv_2101_03922.sqmMinusOp_eq_sqmSchrodingerOp`
  proves $\mathcal{L}\mathcal{L}^\dagger \psi = -\frac{\hbar^2}{2m}\psi'' + (V_- - \Lambda)\psi$.

---

### 2. Section 2 (`main.tex`, line 128): One-sided ground-state normalizability criterion

- **Source statement**: Line 128 states that normalizability of the unbroken SUSY ground state
  $\psi_0^+(x) \propto \exp\!\left(-\frac{\sqrt{2m}}{\hbar}\int^x W(t)\,dt\right)$ "is assured if
  the superpotential is so chosen that $\int^x W(t)\,dt$ remains positive as $x \to \infty$."
- **Note**: Positivity (or even divergence to $+\infty$) of $\int_0^x W(t)\,dt$ solely as
  $x \to +\infty$ does not ensure $\psi_0^+ \in L^2(\mathbb{R})$, because $\psi_0^+$ can grow
  exponentially as $x \to -\infty$. For instance, with the constant superpotential $W \equiv 1$
  ($m = 1/2$, $\hbar = 1$), $\int_0^x W(t)\,dt = x \to +\infty$ as $x \to +\infty$, yet
  $\psi_0^+(x) = e^{-x} \notin L^2(\mathbb{R})$.
- **Lean counterexample**: `Papers.arxiv_2101_03922.erratum_sqm_groundState_not_memLp`
  (`SQMSpectrum.lean`).
- **Formalized statement**: `Papers.arxiv_2101_03922.memLp_sqmGroundState_of_bilateral_coercive`
  establishes $\psi_0^+ \in L^2(\mathbb{R})$ under bilateral linear coercivity
  $\int_{x_0}^x W(t)\,dt \ge c |x| - M$ ($c > 0$) on $\mathbb{R}$, instantiated on the harmonic
  oscillator $W(x) = \alpha x$ in `harmonicGroundState_witness`.

---

### 3. Section 4, Eq. (4.12) (`main.tex`, lines 266–268): Spurious factor $i$ in the radial matrix equation

- **Source statement**: Lines 266–268 write the separated planar Dirac eigenvalue equation as
  $$\begin{bmatrix} 0 & c\hbar\partial + c\hbar k + eA_y(x) \\ -c\hbar\partial + c\hbar k + eA_y(x) & 0 \end{bmatrix} \begin{bmatrix} \psi^+(x) \\ i\psi^-(x) \end{bmatrix} = \frac{Ec}{v_F} \begin{bmatrix} \psi^+(x) \\ i\psi^-(x) \end{bmatrix}.$$
- **Note**: In deriving the real-coefficient matrix from Eq. (4.2) applied to
  $\Psi(x,y) = e^{iky}(\psi^+(x), i\psi^-(x))^{\mathsf{T}}$, the factor $i$ from the lower
  component has already been absorbed into the operator entries (and cancelled from the second
  row). Keeping $i\psi^-(x)$ inside the column spinor in Eq. (4.12) introduces an inconsistent
  factor of $i$ in the first component and $-i$ in the second relative to both Eq. (4.2) and the
  immediately following coupled equations Eqs. (4.13)–(4.14).
- **Lean counterexample**: `Papers.arxiv_2101_03922.erratum_planarDirac_matrix_eq_factor_I`
  (`PlanarDiracSeparated.lean`), verified on the exact $n = 1$ Landau-level eigenstate
  $A_y(x) = x$, $\psi^+(x) = e^{-x^2/2}$, $\psi^-(x) = \sqrt{2}\,x e^{-x^2/2}$, $E = \sqrt{2}$
  ($c = \hbar = e = v_F = 1$, $k = 0$).
- **Amended statements**: `Papers.arxiv_2101_03922.planarDirac_eigenvalue_iff_coupled` and
  `Papers.arxiv_2101_03922.planarRadialMatrixOp_eigenvalue_iff_coupled` prove exact equivalence
  of $H_P \Psi = E\Psi$, the radial matrix equation acting on $(\psi^+, \psi^-)^{\mathsf{T}}$,
  and Eqs. (4.13)–(4.14).

---

### 4. Section 4, Eq. (4.15) (`main.tex`, lines 277–279): Missing square in $\mathcal{E}'_0$

- **Source statement**: Lines 277–279 give the disentangled second-order equations
  $$\big[-c^2\hbar^2\partial^2 + (c\hbar k + eA_y(x))^2 \pm ec\hbar\partial A_y(x) - \mathcal{E}'_0\big]\psi^\pm(x) = 0$$
  with $\mathcal{E}'_0 = \frac{Ec}{v_F}$.
- **Note**: Composing the two first-order operators in Eqs. (4.13)–(4.14), each carrying
  eigenvalue $\frac{Ec}{v_F}$, yields the squared eigenvalue $\mathcal{E}'_0 = \left(\frac{Ec}{v_F}\right)^2$
  rather than $\frac{Ec}{v_F}$.
- **Lean counterexample**: `Papers.arxiv_2101_03922.erratum_planarDirac_disentangled_sq`
  (`PlanarDiracSeparated.lean`), verified on the same $n = 1$ Landau-level eigenstate where
  $\left(\frac{Ec}{v_F}\right)^2 = 2 \neq \sqrt{2} = \frac{Ec}{v_F}$.
- **Formalized statement**: `Papers.arxiv_2101_03922.planarCoupled_implies_schrodinger_sq`
  proves the disentangled second-order equations with eigenvalue $\left(\frac{Ec}{v_F}\right)^2$.

---

### 5. Section 5.1 (`main.tex`, lines 296–298): Omitted $\hbar$ factor in harmonic oscillator eigenvalues

- **Source statement**: Eq. (5.3) (line 296) defines
  $$H_{ho} = -\hbar^2\partial^2 + \frac{\omega^2}{4}\left(x + \frac{2\kappa}{\omega}\right)^2 - \frac{\hbar\omega}{2},$$
  and line 298 states that "$H_{ho}$ holds the eigenvalues $\mathcal{E}_n = \omega n$."
- **Note**: With $\hbar$ retained explicitly in Eq. (5.3), the eigenvalues of $H_{ho}$ are
  $\mathcal{E}_n = \hbar\omega n$; the printed expression $\omega n$ corresponds to the natural-unit
  specialization $\hbar = 1$.
- **Lean counterexample**: `Papers.arxiv_2101_03922.erratum_linearHarmonic_eigenvalue_hbar`
  (`LinearHarmonic.lean`), showing at $\hbar = 2$, $\omega = 1$, $\kappa = 0$, $n = 1$ that the
  first excited eigenfunction satisfies $H_{ho}\psi_1 = 2\psi_1 \neq 1 \cdot \psi_1$.
- **Amended statements**: `Papers.arxiv_2101_03922.linearHarmonicOp_eigenfun` proves
  $H_{ho}\psi_n = \hbar\omega n\,\psi_n$ for all $\hbar, \omega > 0$, and
  `linearHarmonicOp_eigenfun_hbar_one` recovers $\mathcal{E}_n = \omega n$ at $\hbar = 1$.

---

### 6. Section 5.2, Eq. (5.6) (`main.tex`, line 312): Sign reversal in the first display of $V_\pm$

- **Source statement**: Line 312 writes
  $$V_\pm = \Big[k + \Big(lx + \frac{z}{x} + t\Big)\Big]^2 \pm \frac{d}{dx}\Big[k + \Big(lx + \frac{z}{x} + t\Big)\Big],$$
  immediately followed on line 313 by the expansion
  $$V_\pm = (k^2 + t^2 + 2lz + 2kt \mp l) + 2lx(k+t) + \frac{2z}{x}(k+t) + (lx)^2 + \frac{1}{x^2}(z^2 \pm z).$$
- **Note**: Because $W'(x) = l - z/x^2$, the expansion on line 313 (and all subsequent
  equations Eqs. (5.7)–(5.9), matching Eq. (2.10)) equals $W(x)^2 \mp W'(x)$, whereas line 312
  prints $W(x)^2 \pm W'(x)$.
- **Lean counterexample**: `Papers.arxiv_2101_03922.erratum_singularPartnerPot_sign`
  (`SingularIsochronous.lean`), showing for any $k, t \in \mathbb{R}$ (with $l = z = 1$, $x = 2$)
  that $W(x)^2 \pm W'(x) \neq V_\pm(x)$.
- **Formalized statement**: `Papers.arxiv_2101_03922.sqmPartnerPot_singularSuperpot` proves
  $V_\pm(x) = W(x)^2 \mp W'(x)$ equals the exact expanded form of line 313.

---

### 7. Section 5.2, Eq. (5.10) (`main.tex`, line 332): Omitted $y$ factor in Flügge's ODE

- **Source statement**: Line 332 prints the comparison differential equation as
  $$y'' - \frac{a^2 x^4 + b x^2 + c}{x^2} = 0.$$
- **Note**: The potential term omits the factor $y(x)$, turning the linear homogeneous
  Flügge equation $y'' - \frac{a^2 x^4 + bx^2 + c}{x^2} y = 0$ into an inhomogeneous equation not
  satisfied by either $y \equiv 0$ or the confluent hypergeometric solutions of Eq. (5.11).
- **Lean counterexample**: `Papers.arxiv_2101_03922.erratum_flugge_ode_missing_y`
  (`SingularIsochronous.lean`), checked at $a = 1$, $b = -3$, $c = 0$, $x = 1$ on both $y \equiv 0$
  and $y(x) = x e^{-x^2/2}$.
- **Formalized statement**: `Papers.arxiv_2101_03922.fluggeSolution_ode` proves that the confluent
  hypergeometric solutions satisfy the homogeneous equation
  $y''(x) - \frac{a^2 x^4 + bx^2 + c}{x^2} y(x) = 0$ for all $x > 0$.

---

### 8. Section 5.2, Eqs. (5.9) & (5.13) (`main.tex`, lines 328 & 346): Unstated $\hbar = 1$ specialization in the Flügge parameter identification

- **Source statement**: Eq. (5.9) (line 328) writes
  $$-\hbar^2\partial^2\psi^q(x) + \Big[(2\beta - q - \mathcal{E}) + x^2 + \frac{1}{x^2}(\beta^2 + q\beta)\Big]\psi^q(x) = 0,$$
  and Eq. (5.13) (line 346) matches this to Flügge's ODE using
  $$a = 1, \quad b = 2\beta - q - \mathcal{E}, \quad c = \beta^2 + q\beta.$$
- **Note**: Dividing Eq. (5.9) by $-\hbar^2$ yields Flügge parameters
  $a = 1/\hbar$, $b = (2\beta - q - \mathcal{E})/\hbar^2$, and $c = (\beta^2 + q\beta)/\hbar^2$,
  which specialize to Eq. (5.13) only when $\hbar = 1$. For $\hbar \neq 1$ (e.g. $\hbar = 2$),
  the $a = 1$ Flügge state fails to satisfy Eq. (5.9) with the $\hbar = 1$ eigenvalue.
- **Lean counterexample**: `Papers.arxiv_2101_03922.erratum_singularSchrodingerOp_hbar_one`
  (`SingularSpectrum.lean`), showing at $\beta = 0$, $q = +1$, $n = 0$ that the $a = 1$ Flügge
  state solves Eq. (5.9) at $\hbar = 1$ ($E_1 = 2$) but fails at $\hbar = 2$ (where the general-$\hbar$
  Flügge state with $a = 1/2$ solves Eq. (5.9) with eigenvalue $E_2 = 5$).
- **Amended statements**: `Papers.arxiv_2101_03922.singularIsoEnergyHbar`,
  `singularIsoEnergyHbar_iff_quantization`, `singularSchrodingerOp_eigenfun_hbar`, and
  `singularSchrodingerOp_eigenfun_regular_hbar` establish the exact general-$\hbar$ spectrum
  $\mathcal{E}_{q,\pm}(\hbar, \beta, n) = 4\hbar n + 2(\beta + \hbar) - q \pm \sqrt{\hbar^2 + 4(\beta^2 + q\beta)}$
  for all $\hbar > 0$ with $-\hbar^2/4 \le \beta^2 + q\beta$, reducing to `singularIsoEnergy` at
  $\hbar = 1$.

---

### 9. Section 5.2, Eq. (5.14) (`main.tex`, line 350): Sign and branch coupling in the singular isochronous spectrum

- **Source statement**: Line 350 prints the eigenvalue formula
  $$\mathcal{E} = 4n + 2(\beta + 1) - q\Big(\sqrt{1 + 4(\beta^2 + q\beta)} - 1\Big).$$
- **Note**: Solving the Flügge quantization condition Eq. (5.12),
  $\frac{b}{4a} + \frac{1}{2}\left(1 \pm \sqrt{\frac{1}{4} + c}\right) = -n$, with Eq. (5.13)
  ($a = 1$, $b = 2\beta - q - \mathcal{E}$, $c = \beta^2 + q\beta$) gives the two-branch formula
  $$\mathcal{E}_{q,\sigma}(\beta, n) = 4n + 2(\beta + 1) - q + \sigma\sqrt{1 + 4(\beta^2 + q\beta)}, \qquad q \in \{+1, -1\},\ \sigma \in \{+1, -1\}.$$
  By contrast, Eq. (5.14) expands to $4n + 2(\beta + 1) + q - q\sqrt{1 + 4(\beta^2 + q\beta)}$,
  reversing the sign of $-q$ and forcing $\sigma = -q$. Consequently, at $\beta = 0, q = +1, n = 0$,
  Eq. (5.14) gives $2$ rather than the paper's own $\mathcal{E}_+ = 4n = 0$ (line 353), and at
  $\beta = 1, q = +1, n = 0$, Eq. (5.14) gives $2$, which satisfies Eq. (5.12) for neither sign
  branch (the two quantization branches give $6$ and $0$).
- **Lean counterexample**: `Papers.arxiv_2101_03922.erratum_singularIsoEnergy_eq514`
  (`SingularSpectrum.lean`).
- **Amended statements**: `Papers.arxiv_2101_03922.singularIsoEnergy`,
  `singularIsoEnergy_iff_quantization`, `singularSchrodingerOp_eigenfun`, and
  `singularSchrodingerOp_eigenfun_regular`.

---

### 10. Section 5.2, Eq. (5.16) (`main.tex`, line 356): $\beta = -1$ partner spectrum for $V_-$

- **Source statement**: Line 356 writes at $z = \beta = -1$
  $$V_-(x) = x^2 + \frac{2}{x^2} - 1 \Longrightarrow \mathcal{E}_- = 4n.$$
- **Note**: On $(0, \infty)$, the potential $V_-(x) = x^2 + 2/x^2 - 1$ satisfies the strict
  pointwise lower bound $V_-(x) \ge 2\sqrt{2} - 1 > 0$, so every regular eigenstate on $(0, \infty)$
  has energy $E \ge 2\sqrt{2} - 1 > 0$; in particular $\mathcal{E}_- = 0$ (the $n = 0$ level of
  $\mathcal{E}_- = 4n$) cannot occur. Moreover, substituting $\beta = -1$, $q = -1$ into the
  repaired quantization condition gives $\mathcal{E}_{-,+}(-1, n) = 4n + 4$ on the regular
  $L^2(0, \infty)$ branch (with ground state $x^2 e^{-x^2/2}$ at $E = 4$) and
  $\mathcal{E}_{-,-}(-1, n) = 4n - 2$ on the non-$L^2$ singular branch, neither of which equals $4n$.
- **Lean counterexample**: `Papers.arxiv_2101_03922.erratum_singularIso_beta_neg_one_minus`
  (`SingularSpectrum.lean`), combining the pointwise bound $V_-(x) \ge 2\sqrt{2} - 1 > 0$,
  non-vanishing of both Flügge branches, and a direct Rayleigh-quotient spectral lower bound via
  integration by parts on $(0, \infty)$.
- **Amended statements**: `Papers.arxiv_2101_03922.singularIso_beta_neg_one` and
  `fluggeSolution_beta_neg_one_minus_ground`.

---

### 11. Section 5.3, Eq. (5.18) (`main.tex`, line 366): Missing denominator square in isotonic $V_\pm$

- **Source statement**: Line 366 prints
  $$V_\pm = r^2(\eta x + 1)^2 + \frac{1}{(\eta x + 1)}(s^2 \mp s\eta) - r(2s \pm \eta).$$
- **Note**: For $W(x) = r(\eta x + 1) - \frac{s}{\eta x + 1}$ (Eq. (5.17)),
  $W'(x) = r\eta + \frac{s\eta}{(\eta x + 1)^2}$, so $W(x)^2 \mp W'(x)$ has denominator
  $(\eta x + 1)^2$ rather than $(\eta x + 1)$ in the singular term (as required for the matching
  to Eq. (5.19)–(5.20)).
- **Lean counterexample**: `Papers.arxiv_2101_03922.erratum_isotonicPartnerPot_denominator`
  (`IsotonicUrabe.lean`), verified at $r = 1$, $s = 2$, $\eta = 1$, $x = 1$ for both partner signs.
- **Formalized statement**: `Papers.arxiv_2101_03922.sqmPartnerPot_isotonicSuperpot` proves the
  exact identity with denominator $(\eta x + 1)^2$.

## Source & Attribution

- **Title**: *Dirac Hamiltonian in a supersymmetric framework*
- **Author(s)**: Bijan Bagchi, Rahul Ghosh
- **Copyright**: Copyright © 2021 Bijan Bagchi, Rahul Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03922 (`arXiv:2101.03922v3`); DOI: https://doi.org/10.1063/5.0043854; Journal of Mathematical Physics (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
