# Geometric Pumping and Dephasing at Topological Phase Transition (`arXiv:2107.05560`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, derivations, propositions, and theorems of
B. Q. Song, J. D. H. Smith, L. Luo, and J. Wang, *"Geometric pumping and dephasing at topological
phase transition"* (`arXiv:2107.05560v3`, *Phys. Rev. B* **105**, 035101 (2022)).

## Formalization Notes

Source: B. Q. Song, J. D. H. Smith, L. Luo, and J. Wang, *"Geometric pumping and dephasing at
topological phase transition"*, `arXiv:2107.05560v3` (`arXiv:2107.05560`, *Phys. Rev. B* **105**,
035101 (2022), compiled from `Ad_Pump_8.tex`).

All core numbered theorems of the paper (Theorems 1.1, 1.2, 2.1, and 2.2) hold as stated under
standard Lean axioms. During formalization, the following minor formula and prose discrepancies in
intermediate equations and commentary of `Ad_Pump_8.tex` were identified, verified via explicit
counterexamples on the paper's parameter domains, and paired with exact amended statements.

---

### 1. 1D Cesàro Average `p_n` vs. Single-Cycle Occupation Probability (`Ad_Pump_8.tex`, line 192)

- **Compiled statement**: Following Eq. (3) (line 192), the text states: *"For 1D, `\Phi` is the
  variable and `\Theta = \pi` or `0`, and `p_n` is integer for arbitrary `\Phi`."*
- **Analysis and counterexample**: By Eq. (2), `p_n` (`Papers.arxiv_2107_05560.pumpingRate`) is
  the `n`-cycle Cesàro average `(1 / n) \sum_{j=1}^n |\langle n_1 | \mathcal{U}^j | \varphi(0)\rangle|^2`.
  At `\Theta = \pi` and `n = 2`, the `j = 1` summand equals `1` while the `j = 2` summand equals
  `0` (two-cycle return `evolOpMat_pi_two_cycles_return`), so `p_2(\pi, \Omega, \Phi) = 1 / 2`,
  which is not an integer (`pumpingRate_pi_theta_two` and `pumpingRate_pi_theta_two_not_int` in
  `PumpingAsymptotics.lean` and `PhaseGeometry.lean`).
- **Formalized statement**: For `\Theta \in \{0, \pi\}`, every *individual* `j`-th cycle occupation
  probability `\|(\mathcal{U}^j)_{1,0}\|^2` takes integer values in `\{0, 1\}` for arbitrary `\Phi`
  and `\Omega` (`normSq_evolOpMat_pow_one_zero_mem_of_theta_mem` in `PhaseGeometry.lean`).

---

### 2. Angle Factor in the Euler-Angle Haar Density (`Ad_Pump_8.tex`, lines 197 and 397)

- **Compiled statement**: Line 197 writes the `SU(2)` Haar density in loop coordinates as
  `m(\Theta, \Omega, \Phi) = 2 \sin(2\Theta)\, d\Phi\, d\Theta\, d\Omega`, and Appendix B
  (line 397) writes `m(\phi, \theta, \psi) = \sin(2\theta)\, d\phi\, d\theta\, d\psi` for the
  Euler-angle matrix `R(\phi, \theta, \psi)` of Eq. (16).
- **Analysis and counterexample**: Because Eq. (16) parameterizes `SU(2)` using half-angles
  `\cos(\theta/2)` and `\sin(\theta/2)` over `\theta = \Theta \in [0, \pi]` (corresponding to Hopf
  angle `\alpha = \theta/2 \in [0, \pi/2]`), the factor `\sin(2\alpha)` equals `\sin\theta` rather
  than `\sin(2\theta)`. On `[0, \pi]`, `2\sin(2\Theta)` takes negative values on `(\pi/2, \pi)`
  (for example `2\sin(2 \cdot 3\pi/4) = -2 < 0`) and integrates to `0` over `[0, \pi]`
  (`haarDensity_source_neg_witness` in `PhaseGeometry.lean`).
- **Formalized statement**: Replacing `\sin(2\Theta)` by `\sin\Theta` gives the nonnegative
  normalized density `(1 / (8\pi^2)) \sin\Theta` on `[0, \pi] \times [0, 2\pi] \times [-\pi, \pi]`
  (`eulerHaarDensity_nonneg` and `integral_eulerHaarDensity_eq_one` in `PhaseGeometry.lean`). In
  addition, measure-zero stability is proved both directly for the canonical Haar probability
  measure `MeasureTheory.Measure.haarProbMeasure TauCeti.SU2` (`su2_haarProbMeasure_su2StableSet`)
  and for the weighted density `2|\sin(2\Theta)|`
  (`phaseMeasure3D_withDensity_sin_two_theta_stableSet3D` in `StabilityDensityMeasure.lean`).

---

### 3. Cesàro Convergence and Continuity of `p_\infty` at Stable Points (`Ad_Pump_8.tex`, lines 262–263, 306, and 595)

- **Compiled statement**: After Definition 2 (lines 262–263), the text states that `p_\infty`
  diverges at a stable point of order `N` because choosing the subsequence `n = m N` makes
  `p_\infty = 0`, concluding that Eq. (6) converges only at unstable points and (line 306) that the
  curves `\Phi \mapsto p_\infty(\Theta, \Phi)` are discontinuous everywhere for `\Theta \in (0, \pi)`
  (see also Endnote `[26]`, `\bibitem{Note}`, line 595).
- **Analysis and counterexamples**: At a stable point of order `N`, it is the *unaveraged*
  single-cycle transition probability `\|(\mathcal{U}^n)_{1,0}\|^2` that is `N`-periodic in `n` and
  vanishes along `n = m N` (`normSq_evolOpMat_pow_period_of_isStablePointOfOrder` and
  `normSq_evolOpMat_pow_mul_of_isStablePointOfOrder` in `PhaseGeometry.lean`). Because Eq. (2)
  defines `p_n` as the Cesàro mean over all cycles `1 \le j \le n`, `p_{m N}` averages `m` complete
  periods and equals `p_\infty(\Theta, \Phi) > 0` for `\Theta \in (0, \pi)` rather than `0`:
  concretely, `p_{2m}(\pi/2, 0, \pi/2) = 1 / 4 = p_\infty(\pi/2, \pi/2)` at order `N = 2`
  (`pumpingRate_even_stable_pi_div_two`) and `p_{3m}(\pi/2, 0, \pi/4) = 1 / 3 =
  p_\infty(\pi/2, \pi/4)` at order `N = 3` (`pumpingRate_mul_three_stable_pi_div_four` in
  `PumpingAsymptotics.lean`).
- **Formalized statement**: `pumpingRate n Θ Ω Φ` converges unconditionally as `n \to \infty` to
  `pInf Θ Φ` (Eq. (6)) for *every* `(\Theta, \Omega, \Phi) \in \mathbb{R}^3`
  (`pumpingRate_tendsto_pInf`), `\Phi \mapsto \mathrm{pInf}(\Theta, \Phi)` is continuous on
  `\mathbb{R}` for every `\Theta \in (0, \pi)` (`continuous_pInf_right`), and Endnote `[26]`'s
  open-strip neighborhood statement near `\Theta = \pi` also holds (`unstable_full_measure_near_pi`
  and `tendsto_pGeom_pi` in `BandModel.lean`).

---

### 4. Euler-Angle Identification in Appendix C, Eq. (18) (`Ad_Pump_8.tex`, line 429)

- **Compiled statement**: Comparing `R(\phi, \theta, \psi)` (Eq. (16)) with `\mathcal{U}` (Eq. (3)),
  Eq. (18) states `\phi = 2\Phi + \Omega - \pi/2`, `\theta = \Theta`, `\psi = -\Omega + \pi/2`.
- **Analysis and counterexample**: Substituting Eq. (18) into Eq. (16) gives off-diagonal entry
  `R(\phi, \theta, \psi)_{0,1} = +\sin(\Theta/2) e^{-i(\Omega + \Phi)}` instead of
  `\mathcal{U}_{0,1} = -\sin(\Theta/2) e^{-i(\Omega - \Phi)}`, which disagrees for every
  `\Omega \in \mathbb{R}` at `(\Theta, \Phi) = (\pi/2, \pi/4)` (`evolOpMat_ne_eulerMat_source` in
  `EulerAxisAngle.lean`).
- **Formalized statement**: Setting `\phi = \Omega + \pi/2`, `\theta = \Theta`, and
  `\psi = 2\Phi - \Omega - \pi/2` satisfies `\mathcal{U}(\Theta, \Omega, \Phi) =
  R(\phi, \theta, \psi)` identically for all `(\Theta, \Omega, \Phi) \in \mathbb{R}^3`
  (`evolOpMat_eq_eulerMat` in `EulerAxisAngle.lean`), preserving `(\phi + \psi)/2 = \Phi` and
  `\theta = \Theta` so all downstream formulas in Eqs. (6), (19), and (20) remain unchanged.

---

### 5. Boundary `\Theta = 0` in Appendix C, Eq. (20) and Slice vs. Planar Cardinality (`Ad_Pump_8.tex`, lines 312, 445–449, and 526)

- **Compiled statement**: Eq. (20) characterizes the 2D stable set as
  `A = \{(\Theta, \Phi) \mid \cos(\Theta/2)\cos(\Phi) = \cos(\delta/2),\ \delta/\pi \in \mathbb{Q}\}`,
  followed by the remark (lines 312, 449, and 526) that `A` itself is countable and has the same
  cardinality as `\mathbb{Q}` (with its curves in Fig. 3(b) indexed by rational angles).
- **Analysis and counterexamples**:
  1. On the open strip `\Theta \in (0, \pi)`, Eq. (20) holds literally
     (`isStablePoint_iff_rational_pi_of_Ioo`). On the boundary `\Theta = 0`, however, every point
     `(0, \Phi)` is stable of order `1` (Theorem 2.1(a)), whereas at `(0, \arccos(1/3)) \in
     [0, \pi] \times [-\pi/2, \pi/2]` one has `\cos(0)\cos(\Phi) = 1/3 \ne \cos(\delta/2)` for all
     `\delta/\pi \in \mathbb{Q}` by Niven's theorem (`eq20_counterexample_theta_zero` in
     `StabilityDensityMeasure.lean`).
  2. As a subset of the 2D phase plane `phaseDomain2D = [0, \pi] \times [-\pi/2, \pi/2]` (and even
     inside its open interior `(0, \pi) \times (-\pi/2, \pi/2)`), `A` is uncountable of continuum
     cardinality `\mathfrak{c} \ne \#\mathbb{Q}`: for example, the order-`3` stable level curve
     `\Theta \in (0, 2\pi/3) \mapsto (\Theta, \arccos(1 / (2 \cos(\Theta/2))))` injects an open
     interval of cardinality `\mathfrak{c}` into `A \cap (0, \pi) \times (-\pi/2, \pi/2)`
     (`cardinal_stableSet2D_inter_interior`, `cardinal_stableSet2D_inter_phaseDomain2D`,
     `cardinal_stableSet2D_inter_phaseDomain2D_ne_mk_rat`, and
     `not_countable_stableSet2D_inter_phaseDomain2D` in `PhaseGeometry.lean`).
- **Amended statements**:
  1. For `\Theta \in [0, \pi]` and `\Phi \in \mathbb{R}`, `(\Theta, \Phi)` is stable if and only
     if `\Theta = 0`, `\Theta = \pi`, or `\cos(\Theta/2)\cos(\Phi) = \cos(\delta/2)` with
     `\delta/\pi \in \mathbb{Q}` (`isStablePoint_iff_eq20` in `StabilityDensityMeasure.lean`).
  2. The **family of rational-angle level-set values**
     `\{\cos(\Theta/2)\cos(\Phi) \mid (\Theta, \Phi) \in [0, \pi] \times [-\pi/2, \pi/2],\ \Theta \in (0, \pi),\ (\Theta, \Phi) \in A\}`
     has cardinality `\#\mathbb{Q} = \aleph_0` (`countable_cos_prod_stable` in
     `StabilityDensityMeasure.lean` and `cardinal_cos_prod_stable_eq_mk_rat` in
     `PhaseGeometry.lean`), and for every fixed `\Theta \in (0, \pi)` the 1D stable slice
     `\{\Phi \in [-\pi/2, \pi/2] \mid (\Theta, \Phi) \in A\}` has cardinality `\#\mathbb{Q} = \aleph_0`
     (`cardinal_stableSlice_phi_eq_mk_rat`), while both its 1D unstable slice and the planar 2D
     unstable set `unstableSet2D ∩ phaseDomain2D` have continuum cardinality `\mathfrak{c}`
     (`cardinal_unstableSlice_phi` and `cardinal_unstableSet2D_inter_phaseDomain2D` in
     `PhaseGeometry.lean`).

---

### 6. Azimuthal Phase in Appendix D, Eq. (26) and Stability Order at `\Theta = \pi` (`Ad_Pump_8.tex`, lines 502 and 509)

- **Compiled statement**: Eq. (26) writes `(\mathcal{U}^n)_{1,2} = i^{n+1} F_n(\tilde{\lambda})
  e^{i\Phi}\sin(\Theta/2)`, and line 509 states that for `\Theta = 0` or `\pi`, `\sin(\Theta/2) = 0`.
- **Analysis and counterexamples**: At `n = 1` and `(\Theta, \Omega, \Phi) = (\pi/2, \pi/2, 0)`,
  omitting the azimuthal factor `e^{-i\Omega}` from Eq. (3) yields a nonzero mismatch
  (`evolOpMat_pow_zero_one_ne_source` in `PhaseGeometry.lean`). Likewise, at `\Theta = \pi`,
  `\sin(\pi/2) = 1 \ne 0` and `(\pi, \Omega, \Phi)` is not stable of order `1`
  (`not_isStablePointOfOrder_one_pi` in `PhaseGeometry.lean`).
- **Amended statements**: Including the azimuthal factor gives the exact off-diagonal formulas
  `evolOpMat_pow_zero_one` and `evolOpMat_pow_one_zero` in `SpinModel.lean` (whose vanishing and
  squared modulus are independent of `\Omega`), while at `\Theta = \pi` stability holds at order `2`
  via `\cos(\pi/2) = 0` and `F_2(0) = 0` (`isStablePointOfOrder_theta_pi` in
  `StabilityDensityMeasure.lean`), leaving Theorem 2.1(a) intact.

## Source & Attribution

- **Title**: *Geometric pumping and dephasing at topological phase transition*
- **Author(s)**: B. Q. Song, J. D. H. Smith, L. Luo, J. Wang
- **Copyright**: Copyright © 2021 B. Q. Song, J. D. H. Smith, L. Luo, J. Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.05560 (`arXiv:2107.05560v3`, `arXiv:2107.05560`); DOI: https://doi.org/10.1103/PhysRevB.105.035101; Phys. Rev. B 105, 035101 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations across `Papers/arxiv_2107_05560/` and the companion Fibonacci polynomial root
module `PaperLib.NumberTheory.FibonacciPolynomial.Roots` are proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and
no conditional conjecture hypotheses.

Every mathematical definition, operator derivation, ergodic and number-theoretic theorem, measure
calculation, and two-band tight-binding calculation in the compiled manuscript (`Ad_Pump_8.tex`,
Section 2, Table I, Endnotes, and Appendices A–D) is formalized on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers (`TauCeti.SU2`, `TauCeti.pauli`, `TauCeti.Contour.windingNumber`,
`MeasureTheory.Measure.haarProbMeasure`, `Ergodic`, `Polynomial.fibonacciPoly`, `Real.binEntropy`,
and `Metric.hausdorffDist`). Qualitative experimental discussion of ultrafast pump-probe detection
in $\mathrm{ZrTe}_5$ (`A_{1g}`/`B_{1u}` phonon modes) and numerical plot curves in Figures 2(b),
3, and 4 are non-theorem prose and illustrations outside mathematical theorem scope; minor
intermediate formula/prose discrepancies and their repaired Lean theorems are documented in
`## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2107_05560.lean`](Papers/arxiv_2107_05560/): top-level umbrella module re-exporting
  all paper modules in `namespace Papers.arxiv_2107_05560`.
- [`Papers/arxiv_2107_05560/MPFErgodic.lean`](Papers/arxiv_2107_05560/MPFErgodic.lean): probability-space ergodicity
  (Definition 1), compact-group rotation ergodicity iff dense integer powers and induced
  commutativity, non-commutativity of `TauCeti.SU2` and non-ergodicity of left rotations on `SU(2)`
  (Theorem 1.1), Birkhoff's pointwise ergodic theorem (Theorem 1.2), Haar probability measure
  preservation under continuous surjective endomorphisms and translations, hitting characterization
  of ergodicity, and Poincaré recurrence (Appendix B).
- [`Papers/arxiv_2107_05560/SpinModel.lean`](Papers/arxiv_2107_05560/SpinModel.lean): 1D spin-1/2 Zeeman Hamiltonian,
  gap-closing criterion, `Z₂` index, exact Schrödinger solution (Eq. (1)), axis-angle `SU(2)`
  rotations `rotMat`/`rotSU2`, time-reversal conjugation and piecewise loop evolution factorization
  `evolOpMat`/`evolOp` (Eq. (3) and Appendix A, Eqs. (8)–(14)), and Cayley–Hamilton / Fibonacci
  polynomial power identities (Appendix D, Eqs. (21)–(26)).
- [`Papers/arxiv_2107_05560/EulerAxisAngle.lean`](Papers/arxiv_2107_05560/EulerAxisAngle.lean): Euler-angle `SU(2)`
  matrices `eulerMat`/`eulerSU2`, Euler-angle and axis-angle bridges for `evolOpMat`, and uniform
  spin-trajectory integral formulas (Appendix C, Eqs. (16)–(19)).
- [`Papers/arxiv_2107_05560/PumpingAsymptotics.lean`](Papers/arxiv_2107_05560/PumpingAsymptotics.lean): `n`-cycle Cesàro
  pumping rate `pumpingRate` and discrete symmetries (Eq. (2)), fixed-axis circle subgroup
  `fixedAxisSubgroup` and ergodicity iff `\delta/\pi` is irrational (Eq. (15)), Kronecker–Weyl
  trajectory limit and unconditional Cesàro convergence to `pInf` (Eq. (6)), and phase-averaged
  geometric pumping `pGeom = (1 / 2) \sin(\Theta / 2)` on `[0, \pi]` with universal ceiling `1 / 2`
  (Eq. (7)).
- [`Papers/arxiv_2107_05560/StabilityDensityMeasure.lean`](Papers/arxiv_2107_05560/StabilityDensityMeasure.lean): `N`-th
  order stability and instability predicates and sets (Definition 2), rational-angle curve
  characterizations (Eq. (20)), boundary stability and 1D slice countability/density of both stable
  and unstable points (Theorem 2.1), and 1D, 2D, 3D Lebesgue and `TauCeti.SU2` Haar measure-zero
  theorems (Theorem 2.2).
- [`Papers/arxiv_2107_05560/BandModel.lean`](Papers/arxiv_2107_05560/BandModel.lean): two-band spinless
  Su–Schrieffer–Heeger (SSH) Bloch vector, circle contour, and Pauli Hamiltonian, Brillouin-zone
  winding number quantization in `\{0, 1\}` for `|v| \ne |w|`, driven topological phase transition
  winding flip, open-strip full-measure asymptotics near `\Theta = \pi` and `\Theta = 0`, and
  chiral and particle-hole symmetries (including `SU(2)` mode propagator invariance).
- [`Papers/arxiv_2107_05560/PhaseGeometry.lean`](Papers/arxiv_2107_05560/PhaseGeometry.lean): 1D `Z₂`-flip gap-closing and
  two-cycle return, matrix ODE proof of Schrödinger propagator unitarity and time-reversal
  invariance (Appendix A, Eqs. (10)–(11)), classical Liouville vs. damped phase-space divergence
  (Table I), two-level binary entropy bound `S \le \ln 2`, spherical spin-rotation polarization,
  periodic single-cycle probabilities at stable points, normalized Hopf/Euler Haar density,
  quantitative Hausdorff convergence of finite-degree Fibonacci root sets to `2i[-1, 1]`
  (Appendix D), and 2D open-rectangle robustness and planar/slice cardinalities.
- `PaperLib.NumberTheory.FibonacciPolynomial.Roots`: complex root multiset of Fibonacci
  polynomials via Chebyshev polynomials of the second kind, root localization on `2i[-1, 1]`, and
  countability and density of the root set and its complement.
