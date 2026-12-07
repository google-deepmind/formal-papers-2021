# Khavinson Conjecture for Hyperbolic Harmonic Functions on the Unit Ball (`arXiv:2103.00638v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Khavinson conjecture for hyperbolic harmonic functions on the unit ball*
by Adel Khalfallah, Fathi Haggui, and Miodrag Mateljević (`arXiv:2103.00638v1`).

## Formalization Notes

The notes below record statement discrepancies encountered in the compiled LaTeX source
`main.tex` of Adel Khalfallah, Fathi Haggui, and Miodrag
Mateljević, *Khavinson conjecture for hyperbolic harmonic functions on the unit ball*
(`arXiv:2103.00638v1`), together with the repaired Lean 4 statements and compiling counterexamples
on the paper's canonical Euclidean and spherical-measure carriers. None of these discrepancies
affect Section 2 or the proof of Main Theorem 1 / Conjecture 1.

---

### 1. Subsection 3.1 (`main.tex`, lines 564 and 570, equation `(3.4.)`) — Gamma argument in the denominator of $\mathcal{C}_\infty(x; \ell)$

#### Compiled source statement
In Subsection 3.1 (`Case p = \infty`, lines 562–571 of `main.tex`), after deriving the volume-ratio
identity
$$\mathcal{C}_\infty(x; \ell)
  = \frac{4(n - 1)}{n} \frac{V(\mathbb{B}^{n-1})}{V(\mathbb{B}^n)} \frac{1}{1 - |x|^2}$$
on line 563, line 564 simplifies this to
$$\frac{2(n - 1)\,\Gamma\!\left(\frac{n}{2}\right)}{\sqrt{\pi}\,\Gamma\!\left(\frac{n}{2} + 1\right)}
  \frac{1}{1 - |x|^2},$$
and equation `(3.4.)` (line 570) states the resulting sharp gradient inequality with the same
constant:
$$|\nabla u(x)|
  \le \frac{2(n - 1)\,\Gamma\!\left(\frac{n}{2}\right)}{\sqrt{\pi}\,\Gamma\!\left(\frac{n}{2} + 1\right)}
  \frac{1}{1 - |x|^2}\,\|\phi\|_\infty.$$

#### Note
Using $V(\mathbb{B}^d) = \pi^{d / 2} / \Gamma(d / 2 + 1)$ (`main.tex`, line 412),
$$\frac{4(n - 1)}{n} \frac{V(\mathbb{B}^{n-1})}{V(\mathbb{B}^n)}
  = \frac{4(n - 1)}{n} \frac{\pi^{(n-1)/2}\,\Gamma\!\left(\frac{n}{2} + 1\right)}
      {\pi^{n/2}\,\Gamma\!\left(\frac{n - 1}{2} + 1\right)}
  = \frac{2(n - 1)\,\Gamma\!\left(\frac{n}{2}\right)}{\sqrt{\pi}\,\Gamma\!\left(\frac{n + 1}{2}\right)},$$
since $\Gamma(\frac{n}{2} + 1) = \frac{n}{2}\Gamma(\frac{n}{2})$ and
$\frac{n - 1}{2} + 1 = \frac{n + 1}{2}$. Writing $\Gamma(\frac{n}{2} + 1)$ instead of
$\Gamma(\frac{n + 1}{2})$ in the denominator understates the sharp constant for every $n \ge 2$.

#### Compiling counterexample and amended statements
- **Counterexample**: `Papers.arxiv_2103_00638.erratum_case_top_gamma_counterexample`
  (`Papers/arxiv_2103_00638/KhavinsonProblem.lean`): for $n = 3$ at the nonzero interior point
  $x = \frac{1}{2} e_0 \in \mathbb{B}^3 \setminus \{0\}$, pulling back the hemisphere sign function
  $\phi(\zeta) = \mathbf{1}_{\zeta_0 \ge 0} - \mathbf{1}_{\zeta_0 < 0}$ along the boundary Möbius
  involution $\varphi_x|_{\mathbb{S}^2}$ yields $\psi = \phi \circ \varphi_x|_{\mathbb{S}^2} \in
  L^\infty(\mathbb{S}^2, \sigma)$ with $\|\psi\|_{L^\infty(\sigma)} = 1$, $u = \mathcal{P}_h[\psi]$
  hyperbolic harmonic on $\mathbb{B}^3$, and $\|\nabla u(x)\| = 8 / 3$, strictly exceeding the
  printed right-hand side
  $\frac{2(3 - 1)\Gamma(3 / 2)}{\sqrt{\pi}\,\Gamma(5 / 2)} \frac{1}{1 - \|x\|^2}
    = \frac{32}{9\sqrt{\pi}} < \frac{8}{3}$.
- **Amended theorems**:
  - `Papers.arxiv_2103_00638.khavinsonDirectionalConst_top_eq_gamma`
  - `Papers.arxiv_2103_00638.khavinsonConst_top_eq_gamma`
  - `Papers.arxiv_2103_00638.norm_gradient_hyperbolicPoissonIntegral_le_top`
  (alongside the exact volume-ratio formula
  `Papers.arxiv_2103_00638.khavinsonDirectionalConst_top_eq_vol` matching line 563).

---

### 2. Subsection 3.4 (`main.tex`, Lemma 6(2) at line 712, proof line 724, and lines 745, 755, 768–769) — Factor of $1 / 2$ in the even spherical moment and tangential ${}_2F_1$ evaluation

#### Compiled source statement
In Subsection 3.4 (`Case p > n`), Lemma 6(2) (`main.tex`, line 712) states that for $p \in \mathbb{N}$,
$q > 0$, and $n \ge 3$,
$$\int_{\mathbb{S}^{n-1}} \eta_1^{2p} |\eta_2|^q \, d\sigma(\eta)
  = \frac{n - 2}{\pi}\,\mathrm{B}\!\left(\frac{n}{2} - 1, p + \frac{q}{2} + 1\right)
    \mathrm{B}\!\left(p + \frac{1}{2}, \frac{q + 1}{2}\right),$$
its proof (line 724) writes
$\frac{n - 2}{\pi}\,\Gamma(\frac{n - 2}{2})\,\Gamma(\frac{q}{2} + 1)\,\frac{\Gamma(p + 1/2)}{\Gamma(p + (q + n)/2)}$,
and lines 745, 755, and 768–769 carry the prefactor $\frac{n - 2}{\pi}$ (respectively
$\frac{n - 2}{\sqrt{\pi}}$ after multiplying by $\Gamma(1/2) = \sqrt{\pi}$) into the ${}_2F_1$
formulas for $\mathcal{K}_p(x; \ell_{\pi / 2})$:
$$\mathcal{K}_p(x; \ell_{\pi / 2})
  = \frac{n - 2}{\sqrt{\pi}}
    \frac{\Gamma\!\left(\frac{n - 2}{2}\right)\Gamma\!\left(\frac{q + 1}{2}\right)}
      {\Gamma\!\left(\frac{q + n}{2}\right)}\,
    {}_2F_1\!\left((n - 1)(1 - q), \frac{n}{2} + q\left(\frac{1}{2} - n\right);
      \frac{q + n}{2}; |x|^2\right).$$

#### Note
In the polar slice reduction on line 719,
$$\int_{\mathbb{S}^{n-1}} \eta_1^{2p} |\eta_2|^q \, d\sigma(\eta)
  = \frac{n - 2}{2\pi}
    \left(\int_0^1 (1 - r^2)^{\frac{n - 4}{2}} r^{2p + q + 1}\,dr\right)
    \left(\int_0^{2\pi} \cos^{2p}\theta\,|\sin\theta|^q\,d\theta\right),$$
the substitution $u = r^2$ ($du = 2r\,dr$) gives
$\int_0^1 (1 - r^2)^{(n-4)/2} r^{2p + q + 1}\,dr = \frac{1}{2}\,\mathrm{B}(\frac{n}{2} - 1, p + \frac{q}{2} + 1)$,
while $\int_0^{2\pi} \cos^{2p}\theta\,|\sin\theta|^q\,d\theta = 2\,\mathrm{B}(p + \frac{1}{2}, \frac{q + 1}{2})$.
The factors $\frac{1}{2}$ and $2$ cancel, so the prefactor remains $\frac{n - 2}{2\pi}$ rather than
$\frac{n - 2}{\pi}$, and the prefactor in $\mathcal{K}_p(x; \ell_{\pi / 2})$ is
$\frac{n - 2}{2\sqrt{\pi}}$ rather than $\frac{n - 2}{\sqrt{\pi}}$. In addition, expanding the two
Beta factors on line 723 cancels $\Gamma(p + \frac{q}{2} + 1)$ and retains $\Gamma(\frac{q + 1}{2})$
(as already used on line 745) rather than $\Gamma(\frac{q}{2} + 1)$.

#### Compiling counterexamples and amended statements
- **Counterexamples**:
  - `Papers.arxiv_2103_00638.erratum_lemma6_counterexample`
    (`Papers/arxiv_2103_00638/ExplicitKernelValues.lean`): for $n = 3$, $k = 1 \ge 1$, and $q = 1$,
    $\int_{\mathbb{S}^2} \eta_0^2 |\eta_1|\,d\sigma(\eta) = \frac{1}{8}$, whereas the printed
    Beta expression with $\frac{n - 2}{\pi}$ evaluates to $\frac{1}{4} \ne \frac{1}{8}$.
  - `Papers.arxiv_2103_00638.erratum_case_gt_dim_counterexample`
    (`Papers/arxiv_2103_00638/ExplicitKernelValues.lean`): for $n = 3$, $p = 4 > 3$ ($q = 4 / 3$),
    the nonzero interior point $x = \frac{1}{2} e_0 \in \mathbb{B}^3 \setminus \{0\}$, and
    tangential unit vector $t = e_1 \in \mathbb{S}^2$ ($\langle t, x\rangle = 0$), we have
    $0 < \mathcal{K}_4(x; t)$ and the printed expression on lines 768–769 evaluates to
    $2\,\mathcal{K}_4(x; t) \ne \mathcal{K}_4(x; t)$.
- **Amended theorems**:
  - `Papers.arxiv_2103_00638.integral_sphere_coord0_even_mul_abs_coord1_rpow_beta`
  - `Papers.arxiv_2103_00638.integral_sphere_coord0_even_mul_abs_coord1_rpow_gamma`
  - `Papers.arxiv_2103_00638.khavinsonIntegral_tangential_eq_hypergeometric_2F1_u`
  - `Papers.arxiv_2103_00638.khavinsonIntegral_tangential_eq_hypergeometric_2F1`
  - `Papers.arxiv_2103_00638.khavinsonConst_of_gt_dim`

---

### 3. Subsection 3.4, Remark 3.1 (`main.tex`, line 730) — Missing $1 / \pi$ normalization factor on $\mathbb{S}^1$

#### Compiled source statement
Remark 3.1 (`main.tex`, lines 728–731) states that for $n = 2$,
$$\int_{\mathbb{S}^1} \eta_1^{2p} |\eta_2|^q \, d\sigma(\eta)
  = \mathrm{B}\!\left(p + \frac{1}{2}, \frac{q + 1}{2}\right).$$

#### Note
Throughout the paper (`main.tex`, lines 316–317 and 414), $\sigma$ is the normalized probability
measure on $\mathbb{S}^{n-1}$ ($\int_{\mathbb{S}^{n-1}} d\sigma = 1$). On $\mathbb{S}^1$,
$d\sigma(\cos\theta, \sin\theta) = \frac{d\theta}{2\pi}$, whereas
$\int_0^{2\pi} \cos^{2p}\theta\,|\sin\theta|^q\,d\theta = 2\,\mathrm{B}(p + \frac{1}{2}, \frac{q + 1}{2})$.
Dividing by $2\pi$ yields $\frac{1}{\pi}\,\mathrm{B}(p + \frac{1}{2}, \frac{q + 1}{2})$.

#### Compiling counterexample and amended statement
- **Counterexample**: `Papers.arxiv_2103_00638.erratum_remark_circle_counterexample`
  (`Papers/arxiv_2103_00638/ExplicitKernelValues.lean`): for $n = 2$, $k = 1 \ge 1$, and $q = 1$,
  $\int_{\mathbb{S}^1} \eta_0^2 |\eta_1|\,d\sigma(\eta) = \frac{2}{3\pi}$, whereas
  $\mathrm{B}(\frac{3}{2}, 1) = \frac{2}{3} \ne \frac{2}{3\pi}$.
- **Formalized statement**:
  `Papers.arxiv_2103_00638.integral_circle_coord0_even_mul_abs_coord1_rpow`.

## Source & Attribution

- **Title**: *Khavinson conjecture for hyperbolic harmonic functions on the unit ball*
- **Author(s)**: Adel Khalfallah, Fathi Haggui, Miodrag Mateljević
- **Copyright**: Copyright © 2021 Adel Khalfallah, Fathi Haggui, Miodrag Mateljević (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.00638 (`arXiv:2103.00638v1`); arXiv math.CV (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, lemma, theorem, corollary, conjecture resolution, and explicit constant
evaluation in Sections 1–3 of `main.tex` (`arXiv:2103.00638v1`) is
formalized in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with no custom axioms, no external megatheorems, and no conditional preprint or conjecture
hypotheses. In particular:

- **Hyperbolic harmonic analysis on $\mathbb{B}^n$**: the hyperbolic Laplace–Beltrami operator
  $\Delta_h$ (`Real.hyperbolicLaplacian`), hyperbolic harmonic functions
  (`Real.IsHyperbolicHarmonic`), planar equivalence with Euclidean harmonicity, Ahlfors–Stoll
  Möbius automorphisms $\varphi_a$ (`Real.unitBallMobius`), the invariant Poisson kernel
  $\mathcal{P}_h(x, \zeta)$ (`Real.hyperbolicPoissonKernel`), its unit mass on $\mathbb{S}^{n-1}$,
  and the invariant Poisson integral $\mathcal{P}_h[\phi]$ (`Real.hyperbolicPoissonIntegral`) with
  $C^2$ regularity, $\Delta_h$-harmonicity, and Möbius gradient representation are proved from
  first principles in `PaperLib/Analysis/HyperbolicHarmonic/`.
- **Lemmas 1 and 2 (cited from Chen–Kalaj–Melentijević, `arXiv:2009.09548`)**: proved directly
  from the optimal `sInf` definitions of $\mathcal{C}_p(x; \ell)$ and $\mathcal{C}_p(x)$ via the
  Möbius boundary change-of-variables formula, Hölder's inequality, and explicit extremal boundary
  functions (`khavinsonDirectionalConst_eq_integral`, `khavinsonDirectionalConst_linearIsometryEquiv`).
- **Slice integration and hypergeometric identities (Theorem A, Corollary B, Lemma 5, and Kummer's
  quadratic transformation)**: proved in `PaperLib/MeasureTheory/Integral/CodimSphereSlice.lean`
  and `PaperLib/Analysis/SpecialFunctions/Hypergeometric/Quadratic.lean`.
- **Main Theorem 1 and Conjecture 1 (`khavinson_theorem`, `khavinson_conjecture`)**: for $n \ge 3$,
  $p \in (1, \infty]$, and $x \in \mathbb{B}^n \setminus \{0\}$, $\ell \mapsto \mathcal{C}_p(x; \ell)$
  attains its maximum on $\mathbb{S}^{n-1}$ at the radial direction $n_x = x / \|x\|$ and its
  minimum at any tangential unit vector $t \perp x$ when $1 < p < n$, reverses its maximum and
  minimum when $p > n$, and is constant on $\mathbb{S}^{n-1}$ when $p \in \{n, \infty\}$.
- **Section 3 closed-form and hypergeometric evaluations**: explicit formulas for
  $\mathcal{K}_p(x; \ell)$ and $\mathcal{C}_p(x)$ across $p = \infty$, $p = n$, $1 < p < n$
  (via ${}_3F_2$), and $p > n$ (via ${}_2F_1$ and Kummer's quadratic transformation). The cited
  Burgeth origin bound `(3.5.)` and its Möbius pullback derivation are formalized for invariant
  Poisson integrals $u = \mathcal{P}_h[\phi]$ with $|\phi| \le 1$ $\sigma$-a.e. (matching the
  standing Poisson-integral setting of Sections 2–3, `norm_gradient_hyperbolicPoissonIntegral_zero_le_burgeth`
  and `norm_gradient_hyperbolicPoissonIntegral_le_burgeth`), alongside the general pullback identity
  `norm_gradient_eq_div_norm_gradient_comp_unitBallMobius_zero` for arbitrary differentiable
  functions $u$. See `## Formalization Notes` for three constant/Gamma-argument discrepancies in
  Subsections 3.1 and 3.4 of `arXiv:2103.00638v1` and their compiling counterexamples.

## Module Architecture

### Paper Modules (`namespace Papers.arxiv_2103_00638`)

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2103_00638.lean` | Top-level umbrella re-exporting all paper modules |
| `Papers/arxiv_2103_00638/PeriodicKernel.lean` | Periodic kernel integral $\mathcal{I}_{a,b}(\gamma)$, folded derivative formula, monotonicity (Lemma 4), and angular kernel $\mathcal{J}_q(r, \rho; \gamma)$ (Corollary 2.1) |
| `Papers/arxiv_2103_00638/KhavinsonIntegral.lean` | Conjugate exponent API on $(1, \infty]$, directional integral $\mathcal{K}_p(x; \ell)$, orthogonal alignment, polar slice reduction (Lemma 3), and sphere extrema (Corollary 2.2) |
| `Papers/arxiv_2103_00638/ExplicitKernelValues.lean` | Explicit $\mathcal{K}_p$ evaluations for $p = \infty$, $p = n$, $1 < p < n$ (${}_3F_2$), and $p > n$ (Lemma 6, Remark 3.1, and Kummer-transformed ${}_2F_1$), plus Subsection 3.4 counterexamples |
| `Papers/arxiv_2103_00638/KhavinsonProblem.lean` | Optimal gradient constants $\mathcal{C}_p(x; \ell)$ and $\mathcal{C}_p(x)$, Lemmas 1–2, Main Theorem 1, Conjecture 1, Section 3 $\mathcal{C}_p(x)$ formulas, Burgeth origin bound, Subsection 3.1 counterexample, and $\mathbb{R}^3$ witness |

### Shared `PaperLib` Prerequisites

| Module | Contents |
|:--- |:--- |
| `PaperLib/MeasureTheory/Integral/CodimSphereSlice.lean` | Codimension-$m$ sphere slice integration (Theorem A) and coordinate/polar marginals (Corollary B) |
| `PaperLib/Analysis/SpecialFunctions/Hypergeometric/Quadratic.lean` | Gauss hypergeometric ODE uniqueness, Kummer's quadratic ${}_2F_1$ transformation, Pochhammer duplication, and symmetric Beta–${}_3F_2$ integrals (Lemma 5) |
| `PaperLib/Analysis/HyperbolicHarmonic/Mobius.lean` | Ahlfors–Stoll unit-ball Möbius automorphisms, conformality, Jacobian determinant, and gyration law |
| `PaperLib/Analysis/HyperbolicHarmonic/PoissonKernel.lean` | Hyperbolic Laplacian $\Delta_h$, hyperbolic harmonicity, invariant Poisson kernel $\mathcal{P}_h$, and Möbius boundary measure pushforward |
| `PaperLib/Analysis/HyperbolicHarmonic/PoissonIntegral.lean` | Invariant Poisson integral $\mathcal{P}_h[\phi]$, $C^2$ regularity, $\Delta_h$-harmonicity, and Möbius gradient representation |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2103_00638'
lake exe axioms --module 'Papers.arxiv_2103_00638'
```
