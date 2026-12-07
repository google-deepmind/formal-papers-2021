# An Extension of the Geometric Modulus Principle to Holomorphic and Harmonic Functions (`arXiv:2102.07842`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matt Hohertz's paper extending Kalantari's Geometric Modulus Principle from nonconstant polynomials to nonconstant holomorphic and harmonic functions and deriving classical maximum principles and zero-set properties as corollaries.

## Formalization Notes

See `## Formalization Notes` for full details on two minor statement discrepancies in `GeoMod-2021Mar.tex`:
1. **Boundary rays in Theorem II (and Theorem III)**: Unlike nonconstant polynomials — where every sector boundary ray is an argument of ascent or descent (`Papers.arxiv_2102_07842.isModulusAscentArg_or_isModulusDescentArg_polynomial`) — a nonconstant holomorphic function can have constant modulus along a boundary ray (for example $p(z) = e^{iz}$ at $z_0 = 0$, $\theta = 0$; `Papers.arxiv_2102_07842.not_isModulusAscentArg_or_descentArg_exp_I_mul_zero` and `Papers.arxiv_2102_07842.not_forall_isModulusAscentArg_or_isModulusDescentArg_of_analytic`, and $u(z) = -\mathrm{Im}(z)$; `Papers.arxiv_2102_07842.not_isRealAscentArg_or_descentArg_neg_im_zero`). Along a general ray, $p$ satisfies the sharp trichotomy of ascent, descent, or locally constant modulus (`Papers.arxiv_2102_07842.isModulusAscentArg_or_isModulusDescentArg_or_eventually_norm_eq`).
2. **Codomain in Theorem VI**: Line 213 writes $u : \Omega \to \mathbb{C}$ where $u : \Omega \to \mathbb{R}$ is intended; complex-valued harmonic functions include holomorphic maps with isolated zeros (`Papers.arxiv_2102_07842.isolated_zero_complex_harmonicOnNhd_id`), whereas every zero of a nonconstant real-valued harmonic function on an open connected domain is non-isolated (`Papers.arxiv_2102_07842.exists_mem_puncturedBall_eq_zero_of_harmonicOnNhd`).

Formalized source: Matt Hohertz, *"An extension of the Geometric Modulus Principle to holomorphic and harmonic functions"*, `arXiv:2102.07842` (staged source `GeoMod-2021Mar.tex`, https://arxiv.org/abs/2102.07842; Roman theorem numbering per `\theoremnumbering{Roman}` in `MRHStyle.sty`).

---

### 1. Sector Boundary Rays in the Extended Geometric Modulus Principle (Theorem II, ``, lines 100–105; cf. Theorem III, ``, lines 174–180)

### Source statement
Theorem I (``, `GeoMod-2021Mar.tex`, lines 54–63) states Kalantari's Geometric Modulus Principle for a nonconstant polynomial $p(z)$, ending on line 60 with:
> *"A boundary point between two sectors is either an argument of ascent or an argument of descent."*

Its proof (lines 84–86) argues:
> *"On the other hand, $F_\theta(t)$ is real analytic and not identically zero, so if $F_\theta^{(k)}(0) = 0$ then there exists $m > k$ such that $F_\theta^{(m)}(0) \neq 0$. The sign of this derivative determines whether $\theta$ is an argument of ascent or descent."*

Theorem II (``, lines 100–105) then states:
> *"In Theorem \ref{thm:gmp}, the requirement that $p(z)$ be a non-constant polynomial may be relaxed to a requirement that $p(z)$ be non-constant and holomorphic near $z_0$."*

Similarly, Theorem III (``, lines 174–180) writes that for $u = \mathrm{Re}(f)$, $C_a(u, z_0)$ and $C_d(u, z_0)$ *"partition the unit circle into $2k$ alternating sectors of angle $\frac{\pi}{k}$"*.

### Note
For a real-analytic function $F_\theta(t) = |p(z_0 + t e^{i\theta})|^2$ to possess some positive-order derivative $F_\theta^{(m)}(0) \neq 0$ ($m \ge 1$), $F_\theta$ must be **nonconstant** near $t = 0$, rather than merely not identically zero.

- **Polynomials (Theorem I)**: When $p$ is a polynomial of degree $n \ge 1$, $|p(z_0 + t e^{i\theta})| \to +\infty$ as $t \to +\infty$, so $F_\theta$ is never constant on $\mathbb{R}$ and therefore cannot be locally constant at $t = 0$. Every assertion of Theorem I — including the boundary-ray dichotomy and the exact set partition $C_a(p, z_0) \cup C_d(p, z_0) = [0, 2\pi)$ — holds unconditionally (`Papers.arxiv_2102_07842.geometric_modulus_principle_polynomial`, `Papers.arxiv_2102_07842.isModulusAscentArg_or_isModulusDescentArg_polynomial`).
- **General holomorphic and harmonic functions (Theorems II and III)**: A nonconstant holomorphic function $p$ with $p(z_0) \neq 0$ can have constant modulus $|p(z_0 + t e^{i\theta})| = |p(z_0)| > 0$ along a boundary ray. Specifically, let $p(z) = e^{iz}$ on $\mathbb{C}$ and $z_0 = 0$. Then $p$ is entire and nonconstant, $p(0) = 1 \neq 0$, $k = 1$, and $\overline{p(0)} p'(0) = i = 1 \cdot e^{i\pi/2}$ ($\alpha = \frac{\pi}{2}$), so $\theta = 0$ is a boundary angle between the adjacent open sectors $(-\pi, 0)$ and $(0, \pi)$. Along $\theta = 0$, however, $|p(0 + t e^{i\cdot 0})| = |e^{it}| = 1 = |p(0)|$ for all $t \in \mathbb{R}$, so $\theta = 0$ belongs to neither $C_a(p, 0) = (\pi, 2\pi)$ nor $C_d(p, 0) = (0, \pi)$, and $C_a(p, 0) \cup C_d(p, 0) = (0, \pi) \cup (\pi, 2\pi) \neq [0, 2\pi)$. Equivalently, for $f(z) = iz$ and $u(z) = \mathrm{Re}(iz) = -\mathrm{Im}(z)$ at $z_0 = 0$, the boundary rays $\theta = 0, \pi$ lie on the level line $\{u = 0\}$, so $C_a(u, 0) \cup C_d(u, 0) = [0, 2\pi) \setminus \{0, \pi\}$.

### Verified Lean counterexamples and amended statements
- **Counterexamples**: `Papers.arxiv_2102_07842.not_isModulusAscentArg_or_descentArg_exp_I_mul_zero` and `Papers.arxiv_2102_07842.not_forall_isModulusAscentArg_or_isModulusDescentArg_of_analytic` (`Papers/arxiv_2102_07842/Holomorphic.lean`), and `Papers.arxiv_2102_07842.not_isRealAscentArg_or_descentArg_neg_im_zero` (`Papers/arxiv_2102_07842/Harmonic.lean`).
- **Sharp amended statements**: All interior-sector assertions, the $p(z_0) = 0$ case $C_a(p, z_0) = [0, 2\pi)$, and the nonemptiness of the cones used in Section 3 hold unconditionally (`Papers.arxiv_2102_07842.extended_geometric_modulus_principle`, `Papers.arxiv_2102_07842.harmonic_geometric_modulus_principle`). Along an arbitrary ray $\theta$, a holomorphic function near $z_0$ satisfies the sharp trichotomy that $\theta$ is an argument of ascent, an argument of descent, or $|p(z_0 + t e^{i\theta})| = |p(z_0)|$ for all sufficiently small $t > 0$ (`Papers.arxiv_2102_07842.isModulusAscentArg_or_isModulusDescentArg_or_eventually_norm_eq`, `Papers.arxiv_2102_07842.isModulusAscentArg_or_isModulusDescentArg_iff_not_eventuallyEq_radialModulusSq`; harmonic counterpart `Papers.arxiv_2102_07842.isRealAscentArg_or_isRealDescentArg_or_eventually_eq_of_eventuallyEq`).

---

### 2. Codomain Typography in the Non-Isolated Zeros Corollary (Theorem VI, Section 3, lines 212–217)

### Source statement
In Section 3 (`GeoMod-2021Mar.tex`, lines 211–217), following the sentence *"Another straightforward corollary of Theorem \ref{thm:hgmp} is that the zeros of non-constant harmonic functions are never isolated, in contrast to the holomorphic case"*, Theorem VI states on line 213:
> *"If the non-constant harmonic function $u:\Omega\rightarrow\C$ has a zero at $z = z_0$, then it also has a zero in every punctured disc $\{z : 0 < |z - z_0| < t\}$."*

### Note
Line 213 writes the codomain of $u$ as $\mathbb{C}$ (`u : \Omega \rightarrow \C`) rather than $\mathbb{R}$ (`u : \Omega \rightarrow \R`, as in Section 2's standing setup and Theorem V on line 205). Every holomorphic function $\Omega \to \mathbb{C}$ is harmonic as a map into $\mathbb{C}$, and nonconstant holomorphic functions have isolated zeros: in particular, $u(z) = z$ on $\Omega = \mathbb{C}$ is harmonic, nonconstant, and satisfies $u(0) = 0$, yet has no zeros in $\{z : 0 < |z - 0| < 1\}$. Both the motivating contrast with holomorphic functions (line 211) and the proof's appeal to the cones $C_a(u, z_0)$, $C_d(u, z_0)$ of Theorem III and the real level curve $\{z \in \Omega : u(z) = 0\}$ (lines 214–216) confirm that real-valued harmonic functions $u : \Omega \to \mathbb{R}$ are intended.

### Verified Lean counterexample and amended statement
- **Counterexample**: `Papers.arxiv_2102_07842.isolated_zero_complex_harmonicOnNhd_id` (`Papers/arxiv_2102_07842/Corollaries.lean`) verifies that `id : ℂ → ℂ` satisfies `InnerProductSpace.HarmonicOnNhd id Set.univ`, is nonconstant, and vanishes at `0` with no zero in `{z : ℂ | 0 < ‖z - 0‖ ∧ ‖z - 0‖ < 1}`.
- **Sharp amended statement**: `Papers.arxiv_2102_07842.exists_mem_puncturedBall_eq_zero_of_harmonicOnNhd` and `Papers.arxiv_2102_07842.exists_punctured_disc_zero_of_harmonicOnNhd` (`Papers/arxiv_2102_07842/Corollaries.lean`) prove that for every open connected $\Omega \subseteq \mathbb{C}$, every real-valued harmonic function $u : \mathbb{C} \to \mathbb{R}$ (`InnerProductSpace.HarmonicOnNhd u Ω`) that is nonconstant on $\Omega$ and vanishes at $z_0 \in \Omega$, and every $t > 0$, there exists $z \in \Omega$ with $0 < \|z - z_0\| < t$ and $u(z) = 0$.

## Source & Attribution

- **Title**: An extension of the Geometric Modulus Principle to holomorphic and harmonic functions
- **Author**: Matt Hohertz (Department of Mathematics, Rutgers University)
- **Copyright**: Copyright © 2021 Matt Hohertz (retained under the Creative Commons Attribution 4.0 International License)
- **Source**: https://arxiv.org/abs/2102.07842 (`arXiv:2102.07842v5`, staged TeX source `GeoMod-2021Mar.tex`, initial submission 2021-02-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, canonical URL: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" without warranties or representations of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 Legal Code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2102_07842/`, the umbrella module `Papers/arxiv_2102_07842.lean`, and the accompanying documentation files `README.md` are an AI-generated formalization adapted and translated from the source preprint into machine-checked Lean 4 definitions, theorem statements, and proofs. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

All compiled definitions, lemmas, theorems, and the worked lemniscate example of `arXiv:2102.07842` (`GeoMod-2021Mar.tex`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems and no unproved conjecture hypotheses:

- **Introduction**: Definitions of arguments and cones of modulus ascent and descent (`Papers.arxiv_2102_07842.IsModulusAscentArg`, `Papers.arxiv_2102_07842.IsModulusDescentArg`, `Papers.arxiv_2102_07842.modulusAscentCone`, `Papers.arxiv_2102_07842.modulusDescentCone`), the squared radial modulus derivative identity for nonconstant polynomials (Lemma 1, `Papers.arxiv_2102_07842.iteratedDeriv_radialModulusSq_polynomial_zero`), and Kalantari's Geometric Modulus Principle for nonconstant polynomials including the boundary-ray dichotomy and disjoint partition of $[0, 2\pi)$ (Theorem I, `Papers.arxiv_2102_07842.geometric_modulus_principle_polynomial`).
- **Section 1 (Extension to holomorphic functions)**: Extension of the radial squared-modulus $k$-th derivative formula to nonconstant holomorphic germs (Lemma 2, `Papers.arxiv_2102_07842.iteratedDeriv_radialModulusSq_zero`), the Extended Geometric Modulus Principle (Theorem II, `Papers.arxiv_2102_07842.extended_geometric_modulus_principle`) together with the sharp ray trichotomy (`Papers.arxiv_2102_07842.isModulusAscentArg_or_isModulusDescentArg_or_eventually_norm_eq`), and the explicit cubic rational lemniscate example $f(z) = (1 - e^{i\pi/4} z^3)^{-1}$ at $z_0 = 0$ (`Papers.arxiv_2102_07842.lemniscateExampleFun`, `Papers.arxiv_2102_07842.modulusAscentCone_lemniscateExampleFun_zero`).
- **Section 2 (Extension to harmonic functions)**: Real-valued ascent and descent cones (`Papers.arxiv_2102_07842.realAscentCone`, `Papers.arxiv_2102_07842.realDescentCone`), equality of the ascent and descent cones of $u = \mathrm{Re}(f)$ and $e^f$ (Lemma 3, `Papers.arxiv_2102_07842.realAscentCone_eq_modulusAscentCone_exp`, `Papers.arxiv_2102_07842.realDescentCone_eq_modulusDescentCone_exp`), the higher-order Leibniz recurrence for $(e^f)^{(k)}$ (Lemma 4, `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp`), preservation of the order and phase of the first nonvanishing derivative under exponentiation (Lemma 5, `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp_first_nonzero`, `Papers.arxiv_2102_07842.firstNonzeroDerivOrder_exp_comp`), and the Geometric Modulus Principle for harmonic functions (Theorem III, `Papers.arxiv_2102_07842.harmonic_geometric_modulus_principle`, `Papers.arxiv_2102_07842.harmonic_geometric_modulus_principle_of_exists_iteratedDeriv_ne_zero`, `Papers.arxiv_2102_07842.nonempty_realAscentCone_of_harmonicOnNhd`, `Papers.arxiv_2102_07842.nonempty_realDescentCone_of_harmonicOnNhd`).
- **Section 3 (Corollaries)**: Direct proofs via ascent and descent cones of the Maximum Modulus Principle for holomorphic functions (Theorem IV, `Papers.arxiv_2102_07842.eq_const_of_differentiableOn_of_eventually_norm_le`), the Maximum Principle for real-valued harmonic functions (Theorem V, `Papers.arxiv_2102_07842.eq_const_of_harmonicOnNhd_of_isLocalExtrOn`), and the non-isolation of zeros of nonconstant real-valued harmonic functions (Theorem VI, `Papers.arxiv_2102_07842.exists_mem_puncturedBall_eq_zero_of_harmonicOnNhd`).

## Section-to-Module Mapping

| Paper Section / Result (`GeoMod-2021Mar.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Introduction & Section 2: Cones, derivative order, sector geometry | `Papers/arxiv_2102_07842/Defs.lean` | `Papers.arxiv_2102_07842.IsModulusAscentArg`, `Papers.arxiv_2102_07842.modulusAscentCone`, `Papers.arxiv_2102_07842.IsRealAscentArg`, `Papers.arxiv_2102_07842.realAscentCone`, `Papers.arxiv_2102_07842.firstNonzeroDerivOrder`, `Papers.arxiv_2102_07842.radialModulusSq`, `Papers.arxiv_2102_07842.InAscentSector`, `Papers.arxiv_2102_07842.InDescentSector`, `Papers.arxiv_2102_07842.IsSectorBoundary` |
| Introduction (Theorem I, Lemma 1) & Section 1 (Lemma 2, Theorem II, Example) | `Papers/arxiv_2102_07842/Holomorphic.lean` | `Papers.arxiv_2102_07842.iteratedDeriv_radialModulusSq_polynomial_zero`, `Papers.arxiv_2102_07842.geometric_modulus_principle_polynomial`, `Papers.arxiv_2102_07842.iteratedDeriv_radialModulusSq_zero`, `Papers.arxiv_2102_07842.extended_geometric_modulus_principle`, `Papers.arxiv_2102_07842.modulusAscentCone_lemniscateExampleFun_zero` |
| Section 2: Lemmas 3, 4, and 5 ($u = \mathrm{Re}(f)$ vs. $e^f$ and $(e^f)^{(k)}$) | `Papers/arxiv_2102_07842/Exponential.lean` | `Papers.arxiv_2102_07842.realAscentCone_eq_modulusAscentCone_exp`, `Papers.arxiv_2102_07842.realDescentCone_eq_modulusDescentCone_exp`, `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp`, `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp_first_nonzero`, `Papers.arxiv_2102_07842.firstNonzeroDerivOrder_exp_comp` |
| Section 2: Theorem III (Geometric Modulus Principle for harmonic functions) | `Papers/arxiv_2102_07842/Harmonic.lean` | `Papers.arxiv_2102_07842.harmonic_geometric_modulus_principle`, `Papers.arxiv_2102_07842.harmonic_geometric_modulus_principle_of_exists_iteratedDeriv_ne_zero`, `Papers.arxiv_2102_07842.nonempty_realAscentCone_of_harmonicOnNhd`, `Papers.arxiv_2102_07842.nonempty_realDescentCone_of_harmonicOnNhd` |
| Section 3: Theorems IV, V, and VI (Maximum Principles & non-isolated zeros) | `Papers/arxiv_2102_07842/Corollaries.lean` | `Papers.arxiv_2102_07842.eq_const_of_differentiableOn_of_eventually_norm_le`, `Papers.arxiv_2102_07842.eq_const_of_harmonicOnNhd_of_isLocalExtrOn`, `Papers.arxiv_2102_07842.exists_mem_puncturedBall_eq_zero_of_harmonicOnNhd`, `Papers.arxiv_2102_07842.saddle_harmonic_puncturedBall_zero_witness` |
| Paper Umbrella | `Papers/arxiv_2102_07842.lean` | Re-exports all five modules above |
