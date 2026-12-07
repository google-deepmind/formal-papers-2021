# Integrability of Pfaffian Forms on $\mathbb{R}^n$ (`arXiv:2110.08337v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of Pedro F. da Silva Júnior, *"On the Integrability of Pfaffian Forms on ${\mathbb R}^{n}$"* (`arXiv:2110.08337v3`).

## Formalization Notes

The notes below record a discrepancy between the paper's parenthetical definition of "non-singular" and the stronger pointwise non-singularity hypothesis required by Theorems 1–5 in `arXiv:2110.08337v3` (*"On the Integrability of Pfaffian Forms on ${\mathbb R}^{n}$"*, Pedro F. da Silva Júnior).

### 1. Pointwise Non-Singularity vs. Not Identically Null (`main.tex:78`)

In Section 1 (`main.tex`, line 78, preceding Definition 1.2 at lines 80–85), the preprint states:

> *"for the discussion of integrability we will also assume that the studied pfaffian forms are always non-singular in $B$; i.e., not identically null on all $B$."*

This parenthetical gloss (`IsNotIdenticallyNullOn ω B`: $\exists x \in B,\, \omega_x \neq 0$) is strictly weaker than standard pointwise non-singularity (`IsNonsingularOn ω B`: $\forall x \in B,\, \omega_x \neq 0$). Throughout the paper's subsequent proofs, however, pointwise non-vanishing is implicitly invoked whenever dividing by component functions or constructing non-singular ODE/plaque coordinates:

- In Section 2.1 (`main.tex:139-143`), Eq. (3) divides by $F_2(x_1,x_2)$ and assumes $F_1, F_2$ are "always non-null on $B$".
- In the proof of Theorem 4 (`main.tex:506`), Eq. (46) uses $F_k(f_l(t))^{-1} \neq 0$.
- In the proof of Theorem 5 (`main.tex:532-546`), Eqs. (48)–(50) divide by $F_n(x_1,\dots,x_n)$.

If `non-singular` is interpreted literally as `IsNotIdenticallyNullOn ω B`, Theorems 1, 2, 3, and 4 fail on open sets containing an isolated zero of $\omega$.

#### Verified Counterexamples Under `IsNotIdenticallyNullOn`

All four counterexamples below are formalized and verified in Lean 4 on `Set.univ`:

1. **Theorem 1 (`main.tex:145-146`) — 2 variables**:
   On $B = \mathbb{R}^2$, $\omega = -x_2\,dx_1 + x_1\,dx_2$ (in Lean's 0-indexed coordinates, `-x 1 * dx_0 + x 0 * dx_1`, defined as `planarRotationForm2`) is smooth and satisfies `IsNotIdenticallyNullOn ω Set.univ`, yet admits no integrating factor pair $(\mu, \psi)$ on any open neighborhood $M$ of the origin: $\omega = \mu\,d\psi$ forces $\partial_1\psi(0) = \partial_2\psi(0) = 0$ (since $\mu(0) \neq 0$), so Schwarz's equality of mixed second partial derivatives yields $-1 = \mu(0)\,\partial_{21}\psi(0) = \mu(0)\,\partial_{12}\psi(0) = +1$.
   - Formal proof: `counterexample_two_vars_notIdenticallyNull` in [`TwoThreeVars.lean`](Papers/arxiv_2110_08337/TwoThreeVars.lean).

2. **Theorem 2 (`main.tex:189-190`) — 3 variables**:
   On $B = \mathbb{R}^3$, $\omega = -x_2\,dx_1 + x_1\,dx_2 + 0\,dx_3$ (`-x 1 * dx_0 + x 0 * dx_1 + 0 * dx_2`) is smooth, satisfies `IsNotIdenticallyNullOn ω Set.univ`, and satisfies $\mathbf{F}\cdot(\nabla\times\mathbf{F}) = 0$ identically on $\mathbb{R}^3$, yet is not locally integrable around $(0,0,0)$.
   - Formal proof: `counterexample_three_vars_notIdenticallyNull` in [`TwoThreeVars.lean`](Papers/arxiv_2110_08337/TwoThreeVars.lean).

3. **Theorem 3 (`main.tex:317-318`) — Clairaut sufficiency**:
   On $B = \mathbb{R}^2$, $\omega = -x_2\,dx_1 + x_1\,dx_2$ (`planarRotationForm`) is smooth, satisfies `IsNotIdenticallyNullOn ω Set.univ`, and satisfies $\mathfrak{R}_{ijk} = 0$ everywhere on $\mathbb{R}^2$, yet fails local integrability at $(0,0)$.
   - Formal proof: `counterexample_clairaut_sufficiency_notIdenticallyNull` in [`ClairautFrobenius.lean`](Papers/arxiv_2110_08337/ClairautFrobenius.lean).

4. **Theorem 4 (`main.tex:376-377`) — Carathéodory's Theorem**:
   On $B = \mathbb{R}^2$, $\omega = x_2\,dx_1 + 2x_1\,dx_2$ (`x 1 * dx_0 + 2 * x 0 * dx_1`, defined as `caratheodorySkewForm`) is smooth and satisfies `IsNotIdenticallyNullOn ω Set.univ`. Since $x_2\,\omega = d(x_1 x_2^2)$, the function $x_1 x_2^2$ is constant along every horizontal solution curve of $\omega = 0$, so `HasAmbientCaratheodoryInaccessibilityOn ω Set.univ` holds everywhere on $\mathbb{R}^2$. Nevertheless, $\omega$ is not locally integrable around $(0,0)$ because any local integrating factor $(\mu, \psi)$ satisfies $1 = \mu(0)\,\partial_{21}\psi(0) = \mu(0)\,\partial_{12}\psi(0) = 2$ by Schwarz's theorem.
   - Formal proof: `counterexample_caratheodory_notIdenticallyNull` in [`Caratheodory.lean`](Papers/arxiv_2110_08337/Caratheodory.lean).

#### Formalization Treatment

Throughout this formalization, both predicates (`IsNonsingularOn` and `IsNotIdenticallyNullOn`) are defined in [`Defs.lean`](Papers/arxiv_2110_08337/Defs.lean), and Theorems 1–5 are proved under the standard pointwise non-singularity assumption `IsNonsingularOn ω B` (`∀ x ∈ B, ω x ≠ 0`).

## Source & Attribution

- **Title**: *On the Integrability of Pfaffian Forms on ${\mathbb R}^{n}$*
- **Author(s)**: Pedro F. da Silva Júnior
- **Copyright**: Copyright © 2021 Pedro F. da Silva Júnior (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.08337 (`arXiv:2110.08337v3`); arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All mathematical definitions, lemmas, and theorems in Sections 1–3 of `arXiv:2110.08337v3` (Definitions 1.1–1.4, 2.1, 3.1; Lemmas 1–2; Theorems 1–5; Equations (1)–(52)) are formalized faithfully inside `namespace Papers.arxiv_2110_08337`. Section 4 (`Applications and concluding remarks`, `main.tex:568-591`) contains informal commentary on Classical Thermodynamics and Analytical Mechanics with no numbered theorems.
- **Standing non-singularity clarification**: As documented in `## Formalization Notes`, `main.tex:78` parenthetically glosses "non-singular in $B$" as "not identically null on all $B$" (`IsNotIdenticallyNullOn`), whereas Theorems 1–5 require pointwise non-vanishing (`IsNonsingularOn`, used in the proofs at `main.tex:143, 506, 536`). Theorems 1–5 are proved under `IsNonsingularOn`, accompanied by compiling counterexamples refuting the weakened `IsNotIdenticallyNullOn` formulation of Theorems 1–4.

## Canonical Shared Carriers

The formalization operates directly on shared `Mathlib` and `TauCeti` types:

- Ambient $n$-space: `EuclideanSpace ℝ (Fin n)` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- Smooth $1$-forms and exact differentials: `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ`, `TauCeti.differentialOneForm` (`TauCeti.Analysis.Calculus.DifferentialForm.Exact`), and `extDeriv` (`TauCeti.Analysis.Calculus.DifferentialForm.Basic`)
- $3$-dimensional curl: `crossProduct` (`Mathlib.LinearAlgebra.CrossProduct`)
- Local ODE and Frobenius charts: `ODE.exists_contDiffOn_picard_solution` (`TauCeti.Analysis.ODE.SmoothParameter`) and `TauCeti.exists_frobenius_flat_coordinate` (`TauCeti.Analysis.ODE.Frobenius`)
- Baire category, Lebesgue differentiation, and Vitali covering: `BaireSpace.of_completelyPseudoMetrizable`, `interior_iUnion_of_isClosed`, `Monotone.ae_differentiableAt`, and `Vitali.exists_disjoint_covering_ae`

## Module Map & Source Correspondence

| Module | Source items (`arXiv:2110.08337v3`) | Principal Lean declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2110_08337.lean`](Papers/arxiv_2110_08337/) | Umbrella export | Re-exports all seven modules |
| [`Defs.lean`](Papers/arxiv_2110_08337/Defs.lean) | Defs 1.1, 1.2, 2.1, 3.1; Lemma 1 formula | `IsPfaffianFormOn`, `IsNonsingularOn`, `IsNotIdenticallyNullOn`, `IsIntegratingFactorOn`, `IsIntegrableOn`, `IsLocallyIntegrableOn`, `clairautTerm`, `surroundingLine`, `IsGloballyIntegrableAEOn` |
| [`PfaffCurves.lean`](Papers/arxiv_2110_08337/PfaffCurves.lean) | Defs 1.3, 1.4; Thm 4 predicates | `IsPfaffSolutionCurve`, `IsPfaffReachable`, `IsExactPfaffEquationOn`, `IsIntegrablePfaffEquationOn`, `integrable_constant_on_pfaffSolution`, `HasCaratheodoryInaccessibilityOn`, `HasAmbientCaratheodoryInaccessibilityOn` |
| [`ClairautFrobenius.lean`](Papers/arxiv_2110_08337/ClairautFrobenius.lean) | Lemma 1, Lemma 2, Theorem 3 | `clairautTerm_eq_zero_of_isLocallyIntegrableOn`, `pullbackPfaffianForm`, `forall_clairautTerm_pullback_eq_zero_iff`, `locallyIntegrableOn_iff_clairautTerm_eq_zero`, `counterexample_clairaut_sufficiency_notIdenticallyNull` |
| [`TwoThreeVars.lean`](Papers/arxiv_2110_08337/TwoThreeVars.lean) | Theorem 1, Eqs. (29)–(30), Theorem 2 | `twoVarODESlope`, `locallyIntegrableOn_fin_two`, `integrableOn_pullback_two_var_form`, `curl3D`, `inner_pfaffianVectorField_curl3D_eq_zero_of_isLocallyIntegrableOn`, `locallyIntegrableOn_fin_three_iff`, `counterexample_two_vars_notIdenticallyNull`, `counterexample_three_vars_notIdenticallyNull` |
| [`BuchdahlVariation.lean`](Papers/arxiv_2110_08337/BuchdahlVariation.lean) | Proof of Theorem 4, Eqs. (31)–(46) | `buchdahl_first_variation_at`, `buchdahlIntegratingFactor`, `deriv_buchdahlIntegratingFactor`, `buchdahl_variation_formula`, `exists_ball_pfaffReachable_of_clairautTerm_ne_zero` |
| [`Caratheodory.lean`](Papers/arxiv_2110_08337/Caratheodory.lean) | Theorem 4 (Carathéodory's Theorem) | `clairautTerm_mul_pfaffianComponent_eq`, `locallyIntegrableOn_iff_hasAmbientCaratheodoryInaccessibilityOn`, `locallyIntegrableOn_iff_hasLocalCaratheodoryInaccessibilityOn`, `locallyIntegrableOn_iff_hasCaratheodoryInaccessibilityOn`, `counterexample_caratheodory_notIdenticallyNull` |
| [`GlobalIntegrability.lean`](Papers/arxiv_2110_08337/GlobalIntegrability.lean) | Def 3.1, Eqs. (48)–(52), Theorem 5 | `iUnion_surroundingLine_not_mem_nhds`, `oneForm_pullback_along_leaf_family_ae`, `isGloballyIntegrableAEOn_of_isLocallyIntegrableOn`, `isLocallyIntegrableOn_of_surroundingLine`, `isGloballyIntegrableAEOn_of_surroundingLine`, `isGloballyIntegrableAEOn_of_surroundingLine_local`, `global_inexact_three_vars_witness` |
