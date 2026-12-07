# Formalization of `arxiv-2108.00711`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *Existence of ground state solutions to some Nonlinear Schrödinger equations on lattice graphs*  
**Authors**: Bobo Hua and Wendi Xu (`arXiv:2108.00711`, DOI `10.1007/s00526-023-02470-1`)  
**Source**: `NLS.tex`  
**Umbrella**: `Papers/arxiv_2108_00711.lean` (`Papers.arxiv_2108_00711`)

## Formalization Notes

Audited against `NLS.tex` (Bobo Hua and Wendi Xu, *Existence of
ground state solutions to some Nonlinear Schrödinger equations on lattice graphs*).

### 1. Converse Palais–Smale Transfer in Proposition 3.7(i) (`\label{prop5}`)

1. **Exact source location**: `NLS.tex`, Section 3, Proposition 3.7(i)
   (`\label{prop5}`, line 312) and Appendix proof (lines 729–731):
   > *"If $\{u_{n}\}$ is a bounded Palais-Smale sequence for $\Phi$, then $\{m^{-1}(u_{n})\}$ is a
   > Palais-Smale sequence for $\Psi$."*
2. **Mathematical explanation of the counterexample**: By Proposition 3.4 (`\label{prop3}`, line 289),
   $m : S \to \mathcal{N}$ is a homeomorphism from the unit sphere $S$ onto the Nehari manifold
   $\mathcal{N}$ with inverse $m^{-1}(u) = u / \|u\|$ defined on $\mathcal{N}$ (and the Appendix
   proof at line 729 implicitly assumes $u_n \in \mathcal{N}$ by writing $\delta \le \|u_n\| \le C$
   and applying `(\ref{*})`, which uses $\Phi'(u_n) u_n = 0$ at line 721). If $\{u_n\}$ is an
   arbitrary bounded nonzero Palais–Smale sequence in $H^1 \setminus \{0\}$ not constrained to
   $\mathcal{N}$ and $m^{-1}(u_n)$ is read via the radial projection $u_n / \|u_n\| \in S$, then for
   any non-critical direction $w_0 \in S$ ($\Psi'(w_0) \neq 0$), the sequence
   $u_n := (n + 1)^{-1} w_0 \to 0$ is a bounded nonzero $(PS)_0$-sequence for $\Phi$ (since
   $\Phi(0) = 0$ and $\Phi'(0) = 0$), whereas $w_n := u_n / \|u_n\| = w_0$ is constant on $S$ with
   $\|\Psi'(w_n)\| = \|\Psi'(w_0)\| > 0 \not\to 0$.
3. **Compiling Lean counterexamples satisfying all remaining original hypotheses**:
   - `Papers.arxiv_2108_00711.exists_bounded_palaisSmale_not_spherePalaisSmale` in
     `Papers/arxiv_2108_00711/NehariManifold.lean` (on `EuclideanSpace ℝ (Fin 2)` with the
     anisotropic quartic Szulkin–Weth potential `anisotropicQuarticI`);
   - `Papers.arxiv_2108_00711.exists_bounded_palaisSmale_not_spherePalaisSmale_completeGraph_fin2` in
     `Papers/arxiv_2108_00711/BoundedPotentialGroundState.lean` (directly on the graph Sobolev space
     `WeightedSobolevH1 (SimpleGraph.completeGraph (Fin 2)) (fun _ ↦ 1)` with bounded degree $1$,
     uniformly positive bounded potential $P \equiv 1$, and superquadratic Nehari nonlinearity
     `anisotropicK2Cubic`).
4. **Sharp amended theorems**:
   - `Papers.arxiv_2108_00711.isSpherePalaisSmaleSeqAt_nehariHomeo_symm` and
     `Papers.arxiv_2108_00711.isSpherePalaisSmaleSeq_nehariHomeo_symm` in
     `Papers/arxiv_2108_00711/NehariManifold.lean` (proving the converse Palais–Smale transfer for
     all bounded Palais–Smale sequences $u : \mathbb{N} \to \mathcal{N}$, alongside the
     unconditional forward transfers `isPalaisSmaleSeqAt_nehariHomeo_of_sphere` and
     `isPalaisSmaleSeq_nehariHomeo_of_sphere`).

### 2. Positive Period Convention $T > 0$ in Theorem 1.1 (`\label{thm1}`)

1. **Exact source location**: `NLS.tex`, Section 1, line 116
   (*"For $T \in \mathbb{N}$, a function $g$ on $\mathbb{Z}^N$ is called $T$-periodic if
   $g(x + T e_i) = g(x)$"*), Theorem 1.1(i) (`\label{thm1}`, line 132), and Section 4 proof line 361
   (*"where $\Omega = [0, T)^N \cap \mathbb{Z}^N$ is a bounded domain in $\mathbb{Z}^N$"*).
2. **Mathematical explanation of the counterexample**: The paper uses the positive-integer convention
   $\mathbb{N} = \{1, 2, \dots\}$, as relied upon at line 361 where Euclidean division translates any
   $y_n \in \mathbb{Z}^N$ into the nonempty fundamental cube $\Omega = [0, T)^N \cap \mathbb{Z}^N$.
   Under Lean's convention `0 ∈ ℕ`, $0$-periodicity $g(x + 0 \cdot e_i) = g(x)$ holds vacuously for
   **every** function on $\mathbb{Z}^N$. Taking $N = 1$, $T = 0$, the bounded strictly positive
   potential hill $P_0(x) = 1 + (\|x\|_1 + 1)^{-1} \in (1, 2]$, and $f(x, u) = u^3$, every
   hypothesis of Theorem 1.1 is satisfied at $T = 0$, yet $\inf_{\mathcal{N}_{P_0}} \Phi_{P_0}$
   equals the constant-potential threshold $c_1$ while $\Phi_{P_0}(u) > c_1$ for every
   $u \in \mathcal{N}_{P_0}$, so no ground-state solution exists in $H^1(\mathbb{Z}^1)$.
3. **Compiling Lean counterexample satisfying all remaining original hypotheses at $T = 0$**:
   - `Papers.arxiv_2108_00711.not_exists_groundStateSolution_intLatticeHillPotential` and
     `Papers.arxiv_2108_00711.exists_zero_periodic_without_groundStateSolution` in
     `Papers/arxiv_2108_00711/PeriodicGroundState.lean`.
4. **Sharp amended theorem**:
   - `Papers.arxiv_2108_00711.exists_groundStateSolution_intLattice_periodic` in
     `Papers/arxiv_2108_00711/PeriodicGroundState.lean`, proving ground-state existence for all
     dimensions $d \in \mathbb{N}$ (including $d = 0$) and all positive periods `0 < T`.

### 3. Proof-Level Clarifications (No Theorem-Hypothesis Repairs Needed)

- **Section 2 (`NLS.tex` line 198)**: The displayed formula for $\|u\|_p$ ($1 \le p < \infty$) omits
  the outer $1/p$ exponent; the proofs at lines 339, 352, and 543 use the standard $\ell^p$ norm,
  modeled directly via Mathlib's `lp (fun _ : V ↦ ℝ) p`.
- **Proposition 3.5 (`\label{prop4}`, Appendix lines 618–628)**: Differentiating
  $t \mapsto s_{w+tz}(w+tz)$ via the chain rule would require $C^1$ regularity of $w \mapsto s_w$
  ($C^2$ regularity of $I$, which fails when $u \mapsto f(x, u)$ is merely continuous).
  `Papers.arxiv_2108_00711.hasFDerivAt_reducedFunctionalHat` proves the exact $C^1$ statement purely
  from $C^1$ regularity of $I$ via Szulkin–Weth's ray-maximization Mean Value Theorem sandwich.
- **Section 5 (`\label{thm2}`, `\label{thm3}`, lines 453–455 & 481–483)**: The informal proof splits
  on $V \equiv V_\infty$ versus $V < V_\infty$ somewhere and asserts $\Phi_\infty(s u) > \Phi(s u)$
  for an arbitrary limit minimizer $u \in \mathcal{N}_\infty$, and implicitly assumes connectedness
  when propagating $V(\tau_n^{-1} y) \to V_\infty$. In
  `Papers.arxiv_2108_00711.exists_nehari_minimizer_of_isQuasiTransitiveAction_of_potentialWell`,
  the full result is proved unconditionally on arbitrary nonempty locally finite quasi-transitive
  graphs (without connectedness or vertex-transitivity hypotheses) by splitting directly on
  $c = c_\infty$ versus $c < c_\infty$ and cutting off cofinite-escaped weak limits via
  `sobolevRestrictComp`.

## Source & Attribution

- **Title**: *Existence of ground state solutions to some Nonlinear Schr\"{o}dinger equations on lattice graphs*
- **Author(s)**: Bobo Hua, Wendi Xu
- **Copyright**: Copyright © 2021 Bobo Hua, Wendi Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.00711 (`arXiv:2108.00711v1`, DOI `10.1007/s00526-023-02470-1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Dependencies

This formalization establishes the complete variational theory and ground-state existence theorems of
Hua and Xu for the discrete nonlinear Schrödinger equation
$$-\Delta u + P(x) u = f(x, u), \qquad u \in H^1(G),$$
on $d$-dimensional integer lattice graphs $\mathbb{Z}^d$ (`SimpleGraph.intLatticeGraph d`) and
general locally finite quasi-transitive simple graphs (`SimpleGraph V` with `[G.LocallyFinite]`),
built with `0` `sorry`s and standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) on
shared library infrastructure:

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.LocallyFinite`, `SimpleGraph.HasBoundedDegree`,
  `lp (fun _ : V ↦ ℝ) p`, `InnerProductSpace`, `fderiv`, `ContDiff`, `intervalIntegral`, `WeakSpace`.
- **`TauCeti`**: `TauCeti.nehariManifold`, `TauCeti.nehariInfimum`, `TauCeti.IsPalaisSmaleSeqAt`,
  Ekeland's variational principle (`TauCeti.IsApproxMinOn.exists_ekeland`), and weak-sequential
  compactness of closed balls in uniformly convex Banach spaces
  (`TauCeti.isCompact_toWeakSpace_closedBall`, `TauCeti.isSeqCompact_toWeakSpace_of_isCompact`).
- **`PaperLib`**: `SimpleGraph.intLatticeGraph`, `SimpleGraph.intLatticeTranslateIso`,
  `Combinatorics.Grid.intL1Norm`, `Combinatorics.Grid.intLInfNorm`
  (`PaperLib.Combinatorics.Grid.IntLattice`), coordinatewise $T$-periodicity
  `Combinatorics.Grid.IsLatticePeriodic`, fundamental cubes `Combinatorics.Grid.latticeFundamentalCube`,
  and cofinite norm-limit equivalences `Combinatorics.Grid.cofinite_eq_comap_intL1Norm`
  (`PaperLib.Combinatorics.Grid.Periodic`), plus `SimpleGraph.IsQuasiTransitive`,
  `SimpleGraph.IsQuasiTransitiveAction`, and `SimpleGraph.finsetRootedWalkLength`
  (`PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays`).

## Module Map & Source Correspondence

| Module | Lines | Source Coverage (`NLS.tex`) | Key Declarations |
|:--- | ---: |:--- |:--- |
| `Sobolev.lean` | 923 | Sec. 1 (lines 98–115), Sec. 2 (`\label{bdd geo}`, `\label{equiv}`, Prop. 2.1, lines 164–245), Sec. 4 (lines 351–361) | `combLaplacian`, `dirichletForm`, `gradNorm`, `SobolevH1`, `denseRange_ofFinsupp`, `sobolevEquivLp2`, `sobolevToLp`, `isWeakCcSolution_iff_isPointwiseSolution`, `exists_le_abs_of_le_tsum_rpow` |
| `Nonlinearity.lean` | 1,204 | Sec. 1 (`\label{g.c.}`, `\label{thm1}`, `\label{thm2}`), Sec. 3 & Appendix (`\label{lem1}`, `\label{prop1}`) | `primitiveF`, `nehariDensity`, `IsNehariNonlinearity`, `IsAutonomousNehariNonlinearity`, `l2Nemytskii`, `hasFDerivAt_l2Nemytskii`, `contDiff_l2Nemytskii`, `tsum_nehariDensity_le_of_tendsto`, `powerNonlinearity` |
| `NehariManifold.lean` | 1,496 | Sec. 3 & Appendix (`\label{prop2}`–`\label{prop5}`, Cor. 3.6), Sec. 4 Ekeland step | `actionFunctional`, `IsSzulkinWethFunctional`, `nehariScale`, `nehariHomeo`, `hasFDerivAt_reducedFunctionalHat`, `sphereDeriv`, `exists_sphere_and_nehari_palaisSmaleSeq_nehariInfimum`, `exists_bounded_palaisSmale_not_spherePalaisSmale` |
| `QuasiTransitiveTools.lean` | 749 | Sec. 1 (`\label{thm1}`, `\label{thm3}`), Secs. 4–5 (lines 361–367, 457–503) | `intLatticePeriodSubgroup`, `isQuasiTransitiveAction_intLatticePeriodSubgroup`, `isQuasiTransitive_intLatticeGraph`, `cofinite_eq_comap_dist_of_connected`, `sobolevRestrictComp`, `biInfiniteCombGraph` |
| `VariationalFunctional.lean` | 1,496 | Sec. 2 (`\label{bdd ptt}`, Prop. 2.1), Sec. 3 (`\label{lem1}`, `\label{prop1}`), Secs. 4–5 | `IsBoundedPositivePotential`, `IsWeakSolution`, `isWeakSolution_iff_isPointwiseSolution`, `IsGroundStateSolution`, `WeightedSobolevH1`, `schrodingerFunctional`, `instIsSzulkinWethFunctionalSchrodingerNemytskii`, `weightedSobolevPullback` |
| `PeriodicGroundState.lean` | 804 | Theorem 1.1 (`\label{thm1}`), Theorem 1.4 (`\label{thm3}` $\Gamma$-invariant part), Sec. 4 | `exists_norm_le_of_mem_nehariManifold_of_functional_le`, `exists_groundStateSolution_of_isQuasiTransitiveAction`, `exists_groundStateSolution_of_subgroup_aut`, `exists_groundStateSolution_intLattice_periodic`, `not_exists_groundStateSolution_intLatticeHillPotential` |
| `BoundedPotentialGroundState.lean` | 1,047 | Theorem 1.2 (`\label{thm2}`), Theorem 1.4 (`\label{thm3}` potential-well part), Prop. 3.7(i) (`\label{prop5}`), Sec. 5 | `IsBoundedPotentialWellAt`, `IsBoundedPotentialWell`, `exists_groundStateSolution_of_subgroup_aut_of_potentialWell`, `exists_groundStateSolution_intLattice_potentialWell`, `exists_groundStateSolution_intLatticeWellPotential`, `exists_bounded_palaisSmale_not_spherePalaisSmale_completeGraph_fin2` |

## Verification

All declarations build cleanly with zero `sorry`s and depend only on standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`):

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2108_00711
```
