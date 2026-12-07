# Mobility Spaces and Geodesics for the $n$-Sphere (`arXiv:2102.02692v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of J. P. Fatelo and N. Martins-Ferreira, *Mobility spaces and geodesics for the n-sphere* (`arXiv:2102.02692v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Underdamped Harmonic Oscillator Domain (Section 4.3(2c))

- **Source location**: `arXiv:2102.02692v1`, Section 4.3(2c), `main.tex` lines 496–498.
- **Statement in source**: For the underdamped harmonic oscillator with $f(t) = e^{\alpha t}\sin(\beta t)$ and $g(t) = e^{\alpha t}\cos(\beta t)$ ($\beta \neq 0$), the text proposes restricting $s$ and $t$ to $I = [0, \pi[$ in order to apply Theorem 3.2.
- **Note**: Theorem 3.2 requires the non-vanishing determinant condition $f(s)g(t) \neq f(t)g(s)$ (Equation `(22)`) for all distinct $s, t \in I$. Here
  $$f(s)g(t) - f(t)g(s) = e^{\alpha(s + t)} \sin(\beta(s - t)),$$
  which vanishes on distinct points of $[0, \pi)$ whenever $|\beta| > 1$ (for example, at $\beta = 2$, $s = 0$, $t = \pi/2 \in [0, \pi)$). The condition holds for all distinct $s, t \in [0, L)$ precisely when $L \le \pi / |\beta|$.
- **Formalized statement**: In [`PhysicsExamples.lean`](Papers/arxiv_2102_02692/PhysicsExamples.lean), `mobiSpaceUnderdamping` replaces $I = [0, \pi)$ with the scaled interval $I = [0, \pi / |\beta|)$ (`Set.Ico (0 : ℝ) (Real.pi / |β|)`), `underdamping_det` proves Equation `(22)` on this interval for every $\beta \neq 0$, and `not_affine_underdamping` proves non-affineness for every $\alpha \in \mathbb{R}$ and $\beta \neq 0$.

### 2. Non-Degeneracy, Continuity, and Closure Hypotheses in Unique-Geodesic Mobi Spaces (Section 7, Proposition 7.1)

- **Source location**: `arXiv:2102.02692v1`, Section 7, Proposition 7.1 (Equations `(38)`–`(45)`), `main.tex` lines 978–1083.
- **Statement in source**: Proposition 7.1 assumes real functions $f, g$ satisfying Equations `(39)`–`(43)` "for some number $\alpha$", an interval $I$ containing $0$ on which $g$ is injective and $f(a) = 0 \iff a = 0$, and a "subspace" $X \subseteq \{x \in V \mid \langle x, x\rangle = -\alpha^2\}$ with $\theta : X \times X \to I$ satisfying $\langle x, y\rangle = -\alpha^2 g(\theta(x, y))$ and $\theta(x, y) = 0 \iff y = x$.
- **Note**:
  1. Although the preceding text introduces $\alpha$ as non-zero, the statement of Proposition 7.1 omits $\alpha \neq 0$ (i.e., $\alpha^2 \neq 0$), which is needed both in the proof (when dividing by $-\alpha^2$) and for $\langle x, y\rangle = -\alpha^2 g(\theta(x, y))$ to determine $g(\theta(x, y))$.
  2. The quadric $\{x \in V \mid \langle x, x\rangle = -\alpha^2\}$ does not contain $0$ and is not a linear subspace of $V$. Moreover, the intended applications—one sheet $H^n$ of the two-sheeted hyperboloid and open hemispheres of $S^n$—are closed under **non-negative** linear combinations $u x + v y$ ($u, v \ge 0$) satisfying $\langle u x + v y, u x + v y\rangle = -\alpha^2$, whereas arbitrary linear combinations can leave $H^n$ (onto the opposite sheet) or leave an open hemisphere, and an arbitrary subset of the quadric need not be closed under `q`. To guarantee non-negativity of the coefficients $f(\Omega(1 - t)) / f(\Omega)$ and $f(\Omega t) / f(\Omega)$ in Equation `(45)` without imposing an orientation convention ($f \ge 0$ vs. $f \le 0$), one uses continuity of $f$ on the interval $I$ containing $0$ (satisfied by every function in Equation `(38)`).
- **Formalized statement**: In [`SlerpMobi.lean`](Papers/arxiv_2102_02692/SlerpMobi.lean), `slerpMobiOp` and `mobiSpaceOfUniqueGeodesic` formalize Proposition 7.1 with explicit hypotheses `hαSq : αSq ≠ 0`, `hI_conv : Convex ℝ I`, `hI_zero : (0 : ℝ) ∈ I`, `hf_cont : ContinuousOn f I`, and `hX_comb` (closure of $X$ under non-negative combinations $u x + v y$ satisfying $\langle u x + v y, u x + v y\rangle = -\alpha^2$). Both intended applications—$H^n$ (`mobiSpaceHyperbolic`) and open hemispheres of $S^n$ (`mobiSpaceOpenHemisphere`, matching `Metric.slerp` via `mobiSpaceOpenHemisphere_q_eq_slerp`)—satisfy these hypotheses and are proved in [`SlerpMobi.lean`](Papers/arxiv_2102_02692/SlerpMobi.lean).

### 3. Pole Values in the Third Spherical-Coordinate Example on $S^2$ (Section 7, Example 3)

- **Source location**: `arXiv:2102.02692v1`, Section 7, `main.tex` lines 1209–1223 (third example of an antipodal-midpoint direction map $v : S^2 \to S^2$).
- **Statement in source**: Representing points of $S^2 \subset \mathbb{R}^3$ as $(\sin\varphi\cos\theta, \sin\varphi\sin\theta, \cos\varphi)$ with $(\theta, \varphi) \in ([0, 2\pi[ \times ]0, \pi[) \cup \{(0, 0)\} \cup \{(0, \pi)\}$ (polar angle $\varphi \in [0, \pi]$ and azimuthal angle $\theta \in [0, 2\pi)$), the paper defines
  $$v(\sin\varphi\cos\theta, \sin\varphi\sin\theta, \cos\varphi) = \begin{cases} (-\sin\theta, \cos\theta, 0) & \text{if } \varphi \in [0, \pi/2[ \text{ or } (\varphi = \pi/2, \theta \in [0, \pi[), \\ (\sin\theta, -\cos\theta, 0) & \text{if } \varphi \in ]\pi/2, \pi] \text{ or } (\varphi = \pi/2, \theta \in [\pi, 2\pi[), \end{cases}$$
  and assigns $\theta = 0$ at both poles $(0, 0, 1)$ ($(\theta, \varphi) = (0, 0)$) and $(0, 0, -1)$ ($(\theta, \varphi) = (0, \pi)$) in order to connect them through the positive $y$-axis.
- **Note**: At the north pole $(0, 0, 1)$, where $(\theta, \varphi) = (0, 0)$ falls in the $\varphi \in [0, \pi/2[$ branch, the formula gives $v(0, 0, 1) = (0, 1, 0)$, whereas at the south pole $(0, 0, -1)$, where $(\theta, \varphi) = (0, \pi)$ falls in the sign-reversed $\varphi \in ]\pi/2, \pi]$ branch, the formula gives $v(0, 0, -1) = (0, -1, 0) \neq v(0, 0, 1)$. Consequently, the map fails the parity condition $v(-x) = v(x)$ required by Proposition 7.2, and the resulting ternary operation `slerpAntipodalOp` violates axiom `(X5)` (`space_homo`) on the antipodal pole pair $x = (0, 0, 1)$, $y = (0, 0, -1)$ at $(a, b, c) = (1, 1/2, 0)$.
- **Formalized counterexample**: In [`SphereDirections.lean`](Papers/arxiv_2102_02692/SphereDirections.lean), `sphereTwoEquatorialDirPaper` formalizes the literal two-branch formula, `not_even_sphereTwoEquatorialDirPaper` proves `¬ ∀ x, sphereTwoEquatorialDirPaper (-x) = sphereTwoEquatorialDirPaper x` (refuted at `northPoleTwo = (0, 0, 1)`), and `not_space_homo_sphereTwoEquatorialDirPaper` proves that `slerpAntipodalOp sphereTwoEquatorialDirPaper` violates axiom `(X5)` (`space_homo`) at `(northPoleTwo, -northPoleTwo)` with `(a, b, c) = (1, 1/2, 0)`.
- **Formalized statement**: Defining $v$ at both poles by the common value $v(0, 0, \pm 1) = (0, 1, 0)$ (connecting them through the positive $y$-axis as stated in the text) and using the two equatorial branches away from the poles restores $v(-x) = v(x)$ and $\langle v(x), x \rangle = 0$ everywhere on $S^2$. This is formalized in `sphereTwoEquatorialDir` and `mobiSpaceSphereTwoEquatorial` in [`SphereDirections.lean`](Papers/arxiv_2102_02692/SphereDirections.lean).

## Source & Attribution

- **Title**: *Mobility spaces and geodesics for the n-sphere*
- **Author(s)**: J. P. Fatelo, N. Martins-Ferreira
- **Copyright**: Copyright © 2021 J. P. Fatelo, N. Martins-Ferreira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.02692v1 (`arXiv:2102.02692v1`); arXiv math.GT (2021-02-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every definition, proposition, theorem, example, and counterexample in Sections 1–7 of `arXiv:2102.02692v1` is formalized inside `namespace Papers.arxiv_2102_02692` on canonical Mathlib and PaperLib carriers (`unitInterval`, `EuclideanSpace ℝ (Fin n)`, `Metric.sphere`, `Metric.openHemisphere`, `Metric.slerp`, `Real.arcosh`, `Convex`):

- **Mobi algebras & spaces (Sections 2–3)**: Axioms `(A1)`–`(A8)` and `(X1)`–`(X5)` together with the affineness law (Equation `(18)`), derived operations (`compl`, `mobiMul`, `midpointOp`, `mobiCirc`), algebraic identities (Equations `(5)`–`(17)`), Proposition 3.1 (`(Y1)`–`(Y10)`), mediality in affine mobi spaces, non-examples showing failure of `(X2)`, `(X3)`, and `(X5)`, and Theorem 3.2 (extra-dimension construction on `V × I`).
- **Examples & affineness tests (Section 4)**: Real vector spaces and convex subsets, equivalence transport (`PosReal` under `log` and `x ↦ x⁻¹`), extra-dimension spaces (`s²`, `1/s`, `s³`, general injective `f`), physical motion spaces (projectile motion in a uniform field, critically damped, overdamped, and underdamped harmonic oscillators on `[0, π / |β|)`), the lozenge `[0, 1]`-mobi space, and explicit proofs of non-affineness for the overdamped and underdamped harmonic oscillators and the quadratic and cubic extra-dimension spaces.
- **Modules over mobi algebras (Section 5, Theorems 5.1–5.2 & Propositions 5.3–5.4)**: Equivalence between pointed affine `A`-mobi spaces and left `R`-modules over the induced ring `R` on `A`, together with the linear equivalence from the projectile motion space to `ℝⁿ × ℝ` (`EuclideanSpace ℝ (Fin n) × ℝ`).
- **Product construction (Section 6, Propositions 6.1 & 6.2)**: General unique-solvability product mobi space on `X × Y` and its linear Cramér-rule specialization.
- **SLERP, hyperbolic space, and the $n$-sphere (Section 7, Propositions 7.1 & 7.2)**: Abstract unique-geodesic construction for trigonometric/hyperbolic pairs (Equations `(38)`–`(45)`), hyperbolic $n$-space $H^n$, open hemispheres of $S^n$, and global `[0, 1]`-mobi space structures on the full $n$-sphere $S^n$ parameterized by an even orthogonal direction map $v : S^n \to S^n$ (with the hypotheses and pole-value notes documented in `## Formalization Notes`).

## Section-to-Module Map

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Section 2 (Defs. 2.1–2.2) | [`MobiAlgebra.lean`](Papers/arxiv_2102_02692/MobiAlgebra.lean) | `MobiAlgebra`, `compl`, `mobiMul`, `midpointOp`, `mobiCirc`, `midpointOp_medial`, `instMobiAlgebraUnitInterval` |
| Section 3 (Def. 3.1, Prop. 3.1) | [`MobiSpace.lean`](Papers/arxiv_2102_02692/MobiSpace.lean) | `MobiSpace`, `AffineMobiSpace`, `instAffineMobiSpaceSelf`, `affine_midpoint_medial`, `not_mobiSpace_cos_sin`, `not_mobiSpace_quadratic` |
| Section 3 (Thm. 3.2) & Section 6 (Props. 6.1–6.2) | [`ProductConstruction.lean`](Papers/arxiv_2102_02692/ProductConstruction.lean) | `instAffineMobiSpaceRealModule`, `affineMobiSpaceConvexSet`, `HasUniqueTwoPointSolve`, `prodOfUniqueSolve`, `prodOfLinear`, `extraDim` |
| Section 5 (Thms. 5.1–5.2, Props. 5.3–5.4) | [`Modules.lean`](Papers/arxiv_2102_02692/Modules.lean) | `ringOfMobiAlgebra`, `moduleOfAffineMobiSpace`, `module_to_mobi_to_module`, `mobi_to_module_to_mobi`, `affineMobiSpaceProjectileReal`, `projectileAddGroup_add_eq`, `projectileModule_smul_eq`, `projectile_module_to_mobi`, `projectileEquiv`, `projectileEquiv_intertwines_derived` |
| Subsections 4.3 & 4.5 | [`PhysicsExamples.lean`](Papers/arxiv_2102_02692/PhysicsExamples.lean) | `affineMobiSpaceProjectile`, `affineMobiSpaceCriticalDamping`, `mobiSpaceOverdamping`, `not_affine_overdamping`, `mobiSpaceUnderdamping`, `not_affine_underdamping` |
| Subsections 4.1, 4.2, 4.4, 4.5 | [`Examples.lean`](Papers/arxiv_2102_02692/Examples.lean) | `MobiSpace.equiv`, `AffineMobiSpace.equiv`, `affineMobiSpacePosRealLog`, `affineMobiSpacePosRealInv`, `mobiSpaceInjective`, `mobiSpaceQuadraticExtraDim`, `not_affine_quadraticExtraDim`, `affineMobiSpaceReciprocalExtraDim`, `mobiSpaceCubicExtraDim`, `not_affine_cubicExtraDim`, `Lozenge`, `affineMobiSpaceUnitIntervalLozenge` |
| Section 7 (Prop. 7.1) | [`SlerpMobi.lean`](Papers/arxiv_2102_02692/SlerpMobi.lean) | `TrigHyperbolicPair`, `slerpMobiOp`, `mobiSpaceOfUniqueGeodesic`, `HyperbolicSpace`, `mobiSpaceHyperbolic`, `mobiSpaceOpenHemisphere`, `mobiSpaceOpenHemisphere_q_eq_slerp` |
| Section 7 (Prop. 7.2) | [`SphereDirections.lean`](Papers/arxiv_2102_02692/SphereDirections.lean) | `slerpAntipodalOp`, `mobiSpaceSphereAntipodal`, `circleAntipodalDir`, `mobiSpaceCircleAntipodal`, `sphereTwoNorthPoleDir`, `mobiSpaceSphereTwoNorthPole`, `sphereTwoEquatorialDirPaper`, `not_even_sphereTwoEquatorialDirPaper`, `not_space_homo_sphereTwoEquatorialDirPaper`, `sphereTwoEquatorialDir`, `mobiSpaceSphereTwoEquatorial` |
