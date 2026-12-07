# ccc-Autoevolutes (`arXiv:2102.00832v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hermann Karcher and Ekkehard-H. Tjaden, *ccc-Autoevolutes* (`arXiv:2102.00832v2`, `autoevolute3.tex`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *ccc-Autoevolutes*
- **Author(s)**: Hermann Karcher, Ekkehard-H. Tjaden
- **Copyright**: Copyright © 2021 Hermann Karcher, Ekkehard-H. Tjaden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.00832 (`arXiv:2102.00832v2`); arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, differential-geometric identities, symmetry-closure theorems, canal-surface geodesic characterizations, higher-dimensional odd-harmonic Fourier velocity families, and unconditional existence results compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.

- **Formalized results**:
  1. Evolutes $\tilde{c}(s) = c(s) + \kappa^{-1} N(s)$, osculating circles, evolute velocity and Frenet frame laws, $\tilde{\kappa} = \kappa$, $\tilde{\tau}(s)\tau(s) = \kappa^2$ (for both positive and negative torsion via $|\tau(s)|\mathrm{sign}(\tau(s)) = \tau(s)$), involutivity $\tilde{\tilde{c}} = c$, and an explicit constant-curvature helix whose evolute is not congruent to itself.
  2. Midpoint curves $m(s) = \frac{1}{2}(c(s) + \tilde{c}(s))$, enveloping canal surfaces of spheres of radius $(2\kappa)^{-1}$, sphere-envelope tangency, normal orthogonality along $c$ and $\tilde{c}$, and both extrinsic and intrinsic (`covariantAccel` / Christoffel-symbol) geodesic equations for $c$ and $\tilde{c}$.
  3. Tjaden's modified Frenet ODE system, global $C^\infty$ integration via `TauCeti.dysonSeriesLeft`, Frenet frame/curvature/torsion recovery ($\tau(t) = \kappa / v(t)^2$), `IsAutoevoluteVelocity`, algebraic and exponential velocity ansätze for `fourierProfile` and arbitrary finite odd-harmonic series `oddFourierSeries`, proper $\mathrm{SO}(3)$ half-period congruences for $c$, $\tilde{c}$, and $m$, and $180^\circ$ symmetry-normal reflections.
  4. Intrinsic `IsCccAutoevolute` definition, rigid-motion invariance, planar-circle negative benchmark (`not_isCccAutoevolute_planarCircle`), unified `halfPeriodMap`, quarter-symmetry rotation `quarterSymmetryRot`, and global dihedral factorizations.
  5. Symmetry-normal lines $L_n$, neighbouring-to-global coplanarity equivalence, automatic concurrency of coplanar symmetry normals (both non-parallel and bounded/periodic cases), rational-angle dihedral closure, odd-$n$/even-$k$ `ccc`-autoevolutes, and odd-$k$ congruent-evolute companions.
  6. Unconditional analytic existence (`exists_isCccAutoevolute_odd_even`, `exists_congruent_evolute_odd_quarter`, `exists_congruent_evolute_two_one`) for all odd $n \ge 3$ and even $0 < k < n$ (and for `Odd k`, $0 < k < n$ congruent evolutes) using the smooth $C^\infty$ odd-harmonic velocity profile `smoothedExpVelocity`, Lyapunov frame stability, exact limiting helices, and the two-dimensional Poincaré–Miranda theorem, together with concrete canal-surface geodesic witnesses.
- **Numerical and visual illustrations**: The source preprint also includes 3D-XplorMath visualizations (Figures 1–4), qualitative descriptions of $(n, k)$-torus knot types, inward/outward loops, and canal-surface self-intersections, and a numerical 2-parameter root-finding procedure for fixed two-harmonic $(a, b_3)$ ansätze. While this formalization focuses on the analytical and differential-geometric results rather than ambient knot-isotopy classification, loop counts, or numerical solver convergence for fixed two-harmonic truncations, unconditional analytic existence is proved for the smooth $C^\infty$ `smoothedExpVelocity` family.

## Formalization Notes

- **Concurrency of coplanar symmetry normals (2-parameter closure problem, part (a))**: The source preprint states that once the symmetry normals $L_n = c(t_n^*) + \mathbb{R} N(t_n^*)$ lie in a common plane, they automatically intersect in a single point. When adjacent symmetry normals are coplanar and parallel (yet distinct), however, they do not intersect; for example, on the unit-speed circular helix with $\kappa = 1/\sqrt{2}$ and constant velocity $v \equiv 1$, all symmetry normals $L_n$ are coplanar while $L_0 \cap L_1 = \emptyset$. In `DihedralClosure.lean`, this statement is formalized in two complementary forms without weakening the closed-curve results: `existsUnique_mem_symmetryNormalLine_of_coplanar` adds the non-parallelism hypothesis `cross3 N₀ N₁ ≠ 0` (which is automatically satisfied whenever part (b) imposes a non-zero rational intersection angle), while `nonempty_iInter_symmetryNormalLine_of_isBounded` and `nonempty_iInter_symmetryNormalLine_of_periodic` recover concurrency unconditionally for bounded or periodic curves.
- **Evolute regularity and canal-surface immersion (`frenetTorsion c t ≠ 0`)**: For Equations (4)–(10) in `EvoluteCanal.lean` (evolute Frenet frame, $\tilde{\kappa} = \kappa$, $\tilde{\tau}(s)\tau(s) = \kappa^2$, and involutivity $\tilde{\tilde{c}} = c$) as well as for the immersion and unit-normal alignment of the enveloping canal surface along the evolute curve $\theta = \pi$ in `CanalSurface.lean`, the formalization makes explicit the standing regularity hypothesis `frenetTorsion c t ≠ 0`, which ensures $\|\tilde{c}'(t)\| = |\tau(t)|/\kappa > 0$. Both signs of $\tau$ are handled uniformly via $|\tau(t)| \operatorname{sign}(\tau(t)) = \tau(t)$.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2102_00832.lean](Papers/arxiv_2102_00832/) | Root export module importing all submodules below |
| [EvoluteCanal.lean](Papers/arxiv_2102_00832/EvoluteCanal.lean) | Evolute $\tilde{c}$, osculating circles, $\tilde{\kappa} = \kappa$, $\tilde{\tau}\tau = \kappa^2$, involutivity, helix witness |
| [CanalSurface.lean](Papers/arxiv_2102_00832/CanalSurface.lean) | Midpoint curve $m$, enveloping canal surface, normal orthogonality, intrinsic/extrinsic geodesics |
| [ModifiedFrenet.lean](Papers/arxiv_2102_00832/ModifiedFrenet.lean) | Modified Frenet ODE, `IsAutoevoluteVelocity`, `algVelocity`/`expVelocity`, half-period & symmetry rotations |
| [SymmetryClosure.lean](Papers/arxiv_2102_00832/SymmetryClosure.lean) | `IsCccAutoevolute`, `planarCircle` benchmark, unified `halfPeriodMap`, `quarterSymmetryRot`, factorizations |
| [DihedralClosure.lean](Papers/arxiv_2102_00832/DihedralClosure.lean) | Symmetry-normal lines, coplanarity/concurrency, rational-angle closure, odd-$n$/even-$k$ `ccc`-autoevolutes |
| [Existence.lean](Papers/arxiv_2102_00832/Existence.lean) | `smoothedExpVelocity`, two-interval Lyapunov bounds, closed-form limiting helix and shooting formulas |
| [ShootingExistence.lean](Papers/arxiv_2102_00832/ShootingExistence.lean) | Parametric continuity, uniform bounds, Poincaré–Miranda existence (`exists_isCccAutoevolute_odd_even`) |
| [CongruentEvolutes.lean](Papers/arxiv_2102_00832/CongruentEvolutes.lean) | Arbitrary odd-harmonic `oddFourierSeries`, odd-$k$ congruent evolutes, canal-surface geodesic witnesses |
