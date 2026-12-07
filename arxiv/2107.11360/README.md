# Laughlin States Change Under Large Geometry Deformations and Imaginary Time Hamiltonian Dynamics

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Gabriel Matos, Bruno Mera, José M. Mourão,
Paulo D. Mourão, and João P. Nunes, *Laughlin States Change Under Large Geometry Deformations and
Imaginary Time Hamiltonian Dynamics* (`arXiv:2107.11360`, Communications in Mathematical Physics,
2022). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Laughlin States Change Under Large Geometry Deformations and Imaginary Time Hamiltonian Dynamics*
- **Author(s)**: Gabriel Matos, Bruno Mera, José M. Mourão, Paulo D. Mourão, João P. Nunes
- **Copyright**: Copyright © 2022 Gabriel Matos, Bruno Mera, José M. Mourão, Paulo D. Mourão, João P. Nunes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11360 (`arXiv:2107.11360v2`); DOI: https://doi.org/10.1007/s00220-022-04590-9; Communications in Mathematical Physics (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All declarations reside in `namespace Papers.arxiv_2107_11360` and are re-exported by
`Papers/arxiv_2107_11360.lean`. The formalization covers the entire compiled analytical development
of `M4N.tex` (Sections 1–6) under standard Lean axioms:

- **Toric Kähler surfaces & Mabuchi geodesics (Sections 2.1–2.2, 3.1–3.2)**: Delzant interval
  characterization, action-angle coordinates on $\mathrm{int}(P) \times (\mathbb{R}/2\pi\mathbb{Z})$,
  symplectic area and Planck integrality, half-form moment polytopes $[-1/2, N - 1/2]$ (sphere) and
  $[-1/2, \infty)$ (plane), Guillemin canonical potentials, imaginary-time Mabuchi deformations
  $g_s = g + \frac{s}{2} x^2$, $S^1$-orbit circumference collapse, repaired Abreu scalar curvature
  formulas, Gauss–Bonnet total curvature, $s \to \infty$ boundary curvature concentration, and
  strict/strong convexity of $g_P$.
- **Geometric quantization & Proposition 1 (Sections 2.3, 3.1–3.3)**: toric line bundle transition
  cocycles and half-form divisor regularity, pre-quantum Cauchy–Riemann operator and holomorphicity
  of the monomial basis $\sigma_s^m$, prequantum and quantum operators $Q_{\mathrm{pre}}(H)$ and
  $Q(H)$, imaginary-time semigroup ODEs, Proposition 1 (``) giving
  $U_s^{\mathrm{pre}}(\sigma_0^m) = \sigma_s^m$, $U_s(\sigma_0^m) = e^{-s m^2 / 2} \sigma_s^m$,
  distributional Bohr–Sommerfeld convergence $\sqrt{2\pi} e^{g(m)} \delta_m$ for sections and
  $\sqrt{\pi} e^{2 g(m)} \delta_m$ for squared norms and $L^2$ norms on both the sphere and the
  plane, and exponential $L^2$-norm divergence of $U_s^{\mathrm{pre}}$ for $m \ge 1$.
- **Many-fermion Slater determinants & marginal densities (Sections 4.1–4.2, 5.1)**: $n$-fermion
  toric Slater determinants, alternant and Vandermonde factorizations, multi-angle rotational $L^2$
  orthogonality, Pythagoras norm expansion, first-principles 1-particle marginal densities, total
  particle-number conservation $\int_P \rho_s(x)\,dx = N_e$, and closed-form Slater superposition
  density formulas.
- **Laughlin states, large-$s$ density asymptotics & prequantum collapse (Sections 4.2, 5.2–5.3)**:
  concrete sphere and plane IQHE and $\nu = 1/m$ Laughlin states, exact Vandermonde-power and
  alternant expansions, Dunne decompositions and explicit GCST evolutions for $N_e = 2, 3$ at
  $\nu = 1/3$, $N$-particle IQHE distributional limit, large-$s$ distributional limits of the
  GCST-evolved density profile $\rho_s(x)$ and IQHE Bohr–Sommerfeld uniformity, exact closed forms
  and certified rational bounds for the $N_e = 2, 3$ peak ratios $R_{0,1}, R_{1,2}$ on the sphere
  and plane, the sphere–plane squaring identity and super-exponential large-$N_e$ dominance of the
  uniform state $\lambda^m$ over the maximally bunched state $\lambda^M$ (via Dyson's constant term
  theorem and strict Karamata majorization), and prequantum-only collapse of
  $U_s^{\mathrm{pre}}(\Psi_{\mathrm{Laughlin}})$ to the unique maximum-$|\lambda|^2$ Slater
  determinant $\lambda^m$ with explicit GCST-versus-prequantum contrasts at $N_e = 2, 3$.

The numerical plots in Figures 1–8 of `M4N.tex` (visualizing finite-$s$ profiles and weight ratios)
are replaced by exact analytical formulas, distributional limit theorems, and certified rational
enclosures; minor formula discrepancies identified in the compiled LaTeX source are documented with
Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Source section (`M4N.tex`) | Lean module | Key formalized results |
| :--- | :--- | :--- |
| Secs. 2.1–2.2, 3.1–3.2 | `Papers/arxiv_2107_11360/DeformedSurfaces.lean` | Action-angle coordinates, Delzant polytopes, deformed sphere/plane potentials, repaired Hessians & Abreu curvatures, curvature concentration, strict/strong convexity, exact $\exp(2 g_P(m))$ |
| Secs. 2.3, 3.1–3.3 (Prop. 1) | `Papers/arxiv_2107_11360/GeometricQuantization.lean` | $S^1$-orbit collapse, action-angle $J$ similarity, toric divisors & cocycles, pre-quantum $\bar\partial$ & holomorphicity, $Q_{\mathrm{pre}}(H)$, $Q(H)$, Proposition 1 GCST & prequantum limits, half-form $L^2$-norm asymptotics & divergence |
| Secs. 4.1–4.2, 5.1 | `Papers/arxiv_2107_11360/SlaterMarginals.lean` | Toric Slater determinants, alternant/Vandermonde factorizations, multi-angle $L^2$ orthogonality, repaired Pythagoras norm & 1-particle marginal density, particle-number conservation |
| Secs. 4.2, 5.2–5.3 | `Papers/arxiv_2107_11360/LaughlinCoeffs.lean` | Laughlin Slater coefficients $a_\mu^{1/m}$, unique alternant expansion, exact Dunne expansions for $N_e = 2, 3$ ($\nu = 1/3$), geometric state factors $S(\mu)$, asymptotic weights & peak ratios |
| Sec. 5.3 | `Papers/arxiv_2107_11360/PeakAsymptotics.lean` | Exact & certified rational peak ratios $R_{0,1}, R_{1,2}$ ($N_e = 2, 3$, sphere & plane), $\lambda^m$ vs. $\lambda^M$ extremality, sphere–plane squaring law, large-$N_e$ super-exponential dominance |
| Secs. 4.1–4.2, 5.1–5.3 | `Papers/arxiv_2107_11360/LaughlinEvolution.lean` | Concrete IQHE & Laughlin states, $N$-particle IQHE limit, finite-$s$ $\rho_s(x)$, large-$s$ distributional limit of $\rho_s(x)$, IQHE uniformity, prequantum collapse to $\lambda^m$, GCST vs. prequantum contrasts |

## Reusable Library Dependencies

In addition to `Mathlib` and `TauCeti`, this formalization builds on four general library modules
in `PaperLib`:

- `PaperLib.Geometry.Toric.SymplecticPotentials` (1D Guillemin–Abreu–Mabuchi potentials,
  Legendre–Kähler duality, Abreu curvature boundary pairing, shifted Delzant intervals)
- `PaperLib.MeasureTheory.Integral.GaussianLocalization` (1D Laplace–Gaussian Dirac
  localization on intervals and half-lines with integrable boundary tails)
- `PaperLib.Combinatorics.SymmetricFunction.AlternantExpansion` (antisymmetric multivariate
  polynomials, unique alternant basis expansion, strict Karamata majorization, extremal exponents)
- `PaperLib.Combinatorics.SymmetricFunction.OddVandermondeBunched` (maximally bunched
  coefficients of odd Vandermonde powers and cubic Laughlin specialization via Dyson's constant
  term theorem)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2107_11360'
```

## Formalization Notes

All items below refer to the compiled LaTeX source `M4N.tex`
(`arXiv:2107.11360`, DOI `10.1007/s00220-022-04590-9`). Each entry records a statement discrepancy
identified during formalization, cites the compiling Lean counterexample on the paper's actual
objects, and identifies the corresponding repaired Lean theorem in `namespace Papers.arxiv_2107_11360`.

---

### 1. Omitted $-x$ in the deformed sphere holomorphic coordinate (`M4N.tex`, Sec. 3.1, line 446, `\eqref{wsESFERA}`)

- **Source statement**: After establishing $w = \sqrt{\frac{x - a}{N + a - x}}\, e^{i\theta}$ in
  `\eqref{ws}` (line 440) and $y_s = y + s x$ in `\eqref{ysESFERA}` (line 444), `\eqref{wsESFERA}`
  prints
  $$w_s = \sqrt{\frac{x - a}{N + a}}\, e^{sx + i\theta},$$
  omitting the $-x$ term in the denominator.
- **Discrepancy**: For every $x \in (a, a + N)$ with $x \neq 0$ and every $s \in \mathbb{R}$,
  $\exp(g_s'(x)) = \sqrt{\frac{x - a}{N + a - x}}\, e^{sx} \neq \sqrt{\frac{x - a}{N + a}}\, e^{sx}$.
- **Lean counterexample**: `erratum_deformedSpherePotentialGen_coord_modulus_ne` and concrete witness
  `erratum_deformedSpherePotential_coord_modulus_witness` (`DeformedSurfaces.lean`).
- **Repaired theorem**: `exp_deriv_deformedSpherePotentialGen` (`DeformedSurfaces.lean`).

---

### 2. Omitted numerator factor $N$ in the sphere Hessian and Abreu scalar curvature (`M4N.tex`, Sec. 3.1, lines 447–464, `\eqref{eq23b}`, `\eqref{eq24b}`, `\eqref{roundsphere}`)

- **Source statement**: For $g_P(x) = \frac{1}{2}\bigl((x - a)\log(x - a) + (N + a - x)\log(N + a - x)\bigr)$
  on $P = [a, a + N]$ (`\eqref{eqq22aa}`, line 435), differentiating twice yields
  $$g_P''(x) = \frac{1}{2}\left(\frac{1}{x - a} + \frac{1}{N + a - x}\right)
    = \frac{N}{2(x - a)(N + a - x)}.$$
  Equations `\eqref{eq23b}`, `\eqref{eq24b}`, and `\eqref{roundsphere}` print $1$ in place of $N$
  in the numerator, which at $s = 0$ yields constant scalar curvature $4$ rather than $4 / N$
  (note that the total integrated scalar curvature $\int_a^{a+N} \mathrm{Sc}(x)\,dx = 4$ is
  independent of $N$ precisely because $\mathrm{Sc}(x) = 4 / N$ on an interval of length $N$).
- **Discrepancy**: For every $N \neq 1$, $x \in (a, a + N)$, and $s \in \mathbb{R}$, the printed
  Hessian disagrees with $g_s''(x)$, and for every $N \ge 2$ the $s = 0$ scalar curvature satisfies
  $\mathrm{Sc}(x) = 4 / N \neq 4$.
- **Lean counterexamples**: `erratum_deformedSpherePotentialGen_hessian_ne`,
  `erratum_deformedSpherePotential_hessian_witness`,
  `erratum_spherePotential_scalarCurvature_ne_four`, and
  `erratum_spherePotential_scalarCurvature_witness` (`DeformedSurfaces.lean`).
- **Repaired theorems**: `deriv_deriv_deformedSpherePotentialGen`,
  `abreuScalarCurvature1D_deformedSpherePotentialGen`,
  `abreuScalarCurvature1D_spherePotential`,
  `intervalIntegral_abreuScalarCurvature1D_deformedSpherePotential`, and
  `tendsto_intervalIntegral_abreuScalarCurvature1D_deformedSpherePotential`
  (`DeformedSurfaces.lean`).

---

### 3. Half-form norm exponent in the proof of Proposition 1 (`M4N.tex`, Sec. 3.3, lines 677–679 vs. Sec. 3.1, line 523 and Sec. 5.2, lines 883, 887)

- **Source statement**: Equation `\eqref{halfformherm}` (line 523) and Section 5.2 (lines 863, 883,
  887) use the consistent Kähler half-form Hermitian norm squared
  $\|\sqrt{dz_s}\|^2 = \|dz_s\| = \sqrt{g_s''}$ (so $\|\sqrt{dz_s}\| = (g_s'')^{1/4}$), which yields
  $\|\sigma_s^m(x)\|^2 = \sqrt{g_s''(x)}\, e^{-2\kappa_s(x)} |w_s|^{2m} \sim \sqrt{\pi}\, e^{s m^2} e^{2 g_P(m)} \delta_m$.
  In the proof of Proposition 1 (lines 677–679), however, the text writes
  $\|\sqrt{dz_s}\| = \sqrt{g_s''}$ and deduces
  $\lim_{s\to\infty} \|U_s(\sigma_0^m)\| = \sqrt{2\pi}\, e^{g(m)} \delta_m$.
- **Discrepancy**: Substituting $\|\sqrt{dz_s}\| = \sqrt{g_s''}$ into the squared $L^2$ norm puts a
  factor of $g_s'' \sim s$ inside the Gaussian integral instead of $\sqrt{g_s''} \sim \sqrt{s}$, so
  the squared $L^2$ norm of $U_s(\sigma_0^m)$ diverges to $+\infty$ rather than converging to
  $\sqrt{\pi}\, e^{2 g(m)}$ (lines 883, 887). Conversely, under the consistent Hermitian norm
  $\|\sqrt{dz_s}\| = (g_s'')^{1/4}$, the unsquared $L^1$ norm integral
  $\int_P \|U_s(\sigma_0^m)\|\,dx \to 0$ as $s \to \infty$, while Proposition 1's conclusion
  `\eqref{finallimit}` remains valid as the distributional limit of the half-form section itself
  (since $\sqrt{dz_s} = \sqrt{g_s''}\, \sqrt{dx + i (g_s'')^{-1} d\theta}$ carries the coordinate
  Jacobian factor $\sqrt{g_s''} \sim \sqrt{s}$ relative to $\sqrt{dx}$).
- **Lean counterexample**: `erratum_halfFormNorm_sq_diverges` and
  `tendsto_integral_norm_sphereGCSTOrbitalProfile_zero` (`GeometricQuantization.lean`).
- **Repaired theorems**: `tendsto_integral_sphereGCSTSectionCoeff_mul`,
  `tendsto_integral_planeGCSTSectionCoeff_mul` (Proposition 1 section limits), and
  `tendsto_integral_norm_sq_sphereGCSTOrbitalProfile_mul`,
  `tendsto_integral_norm_sq_planeGCSTOrbitalProfile_mul` (Section 5.2 squared-norm limits)
  (`GeometricQuantization.lean`).

---

### 4. Omitted squares on $L^2$ norms in the Slater norm and marginal density formulas (`M4N.tex`, Sec. 5.1, lines 849–868, `\eqref{densityfraquinha}`, `\eqref{densityfortezinha}`)

- **Source statement**: After correctly writing $f_s^{\lambda} = \prod_{i=1}^{N_e} \|\sigma_s^{\lambda_i}\|_{L^2}^2$
  in line 836, lines 841, 845, 849 (`\eqref{densityfraquinha}`), 855, 859 (`\eqref{densityfortezinha}`),
  and 867 drop the exponent $2$ on $\|\Psi_s^{\lambda}\|_{L^2}^2$, $\|\sigma_s^{\lambda_i}\|_{L^2}^2$,
  and $\|\sigma_s^{\lambda_j}\|_{L^2}^2$ (and line 859/867 prints $\prod_{i=1}^{N}$ instead of
  $\prod_{i=1}^{N_e}$ in the numerator).
- **Discrepancy**: Whenever $\|\sigma_s^{\lambda_i}\|_{L^2} \neq 1$, omitting the squares yields
  both the wrong many-body $L^2$ norm squared and a marginal density that fails to integrate to
  $N_e$ (scaling wrongly with the orbital norm).
- **Lean counterexamples**: `erratum_manyBodyNormSq_unsquared_ne` and
  `erratum_toricMarginalDensity_unsquared_ne` (`SlaterMarginals.lean`).
- **Repaired theorems**: `manyBodyNormSq_toricSlaterSuperposition`,
  `exteriorManyBodyInner_toricSlaterSuperposition_self`,
  `toricMarginalDensity_toricSlaterSuperposition`, `integral_toricMarginalDensity`
  (`SlaterMarginals.lean`), and `laughlinDensitySphere_eq`, `laughlinDensityPlane_eq`,
  `integral_laughlinDensitySphere`, `integral_laughlinDensityPlane` (`LaughlinEvolution.lean`).

---

### 5. Typographical slips in display equations (formalized with standard intended expressions)

For completeness, we note the following minor typographical slips in `M4N.tex` that are immediately
resolved by surrounding equations in the paper and formalized in their intended forms:
- Line 487: prints $a = \lambda_1^L$ while lines 481 and 486 define $P_L = [-\lambda_1^L, \lambda_2^L]$
  and line 488 sets $a = -1/2, \lambda_2^L = N - 1/2$ (so $a = -\lambda_1^L$; formalized in
  `halfForm_divisor_sphere_iff`).
- Lines 766 and 776: print $(w_{0,j} - w_{0,j})^m$ and $(w_{s,j} - w_{s,j})^m$ instead of
  $(w_{0,j} - w_{0,i})^m$ and $(w_{s,j} - w_{s,i})^m$ (formalized in
  `laughlinStateSphere_eq_vandermonde_pow` and `laughlinStatePlane_eq_vandermonde_pow`).
- Line 891 (`\eqref{limitdensityfortezinha}`): prints $\lim_{x \to \infty}$ instead of
  $\lim_{s \to \infty}$ and $e^{2 g_p(\lambda_i)}$ without the sum over $i = 1, \dots, N_e$
  (the sum $\exp(2 \sum_{i=1}^{N_e} g_P(\lambda_i))$ appears explicitly in `\eqref{limitratio}`,
  line 906; formalized in `tendsto_integral_laughlinDensitySphere_mul_sum` and
  `tendsto_integral_laughlinDensityPlane_mul_sum`).
- Line 894: prints $\lambda = (0, 1, \dots, N)$ instead of $(0, 1, \dots, N - 1)$ (while line 898
  correctly writes $\{0, \dots, N - 1\}$; formalized in `iqheTuple` and
  `tendsto_integral_iqheDensitySphere_mul`).
