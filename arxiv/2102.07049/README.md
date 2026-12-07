# Eigenstates of C\*-Algebras (`arXiv:2102.07049`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Luther Rinehart's paper *Eigenstates of C\*-Algebras*.

## Formalization Notes

### Source Statement & Proof Notes (`arXiv:2102.07049`)

All references below are to the compiled text of
`main.tex` (`arXiv:2102.07049v1`).

### 1. Theorem 8 (lines 93–103): Non-vanishing hypothesis $E(p) \neq 0$ for the projected state $pE$

- **Source statement and proof**: Theorem 8 states:
  > Let $p$ be a self-adjoint projection and $E$ a state. Let $pE$ be the state given by
  > $pE(x) = \frac{E(pxp)}{E(p)}$. The following are equivalent: (1) $pE = E$, (2) $E$ is an
  > eigenstate of $p$ with eigenvalue $1$, (3) $E(p) = 1$.
  In the proof of $(1) \Rightarrow (2)$, the text also states:
  > $\forall y \in A,\ pE(yp) = E(pypp)/E(p) = E(pyp)/E(p) = pE(y)$, so $pE$ is an eigenstate of
  > $p$ with eigenvalue $1$.
- **Note**: For an arbitrary star projection $p$ and state $E \in S(A)$, $E(p)$ can vanish
  even when $p \neq 0$ and $p \neq 1$. When $E(p) = 0$, the quotient $E(pxp)/E(p)$ has zero
  denominator and fails to define a state (nor an eigenstate of $p$).
- **Formal counterexample (`Examples.lean`)**:
  `Papers.arxiv_2102_07049.erratum_thm8_projState_not_state` constructs the rank-one star
  projection `projE0` (`projE0 ≠ 0`, `projE0 ≠ 1`) in $\mathcal{B}(\mathbb{C}^2)$
  (`Papers.arxiv_2102_07049.B2`) and the pure vector state `stateE1`
  (`stateE1 ∈ TauCeti.stateSpace B2`) satisfying `stateE1 projE0 = 0` and
  `projState projE0 stateE1 ∉ TauCeti.stateSpace B2`.
- **Amended formalization (`Projections.lean`)**: Under the explicit hypothesis `hEp : E p ≠ 0`,
  `Papers.arxiv_2102_07049.projState_mem_stateSpace` proves
  `projState p E ∈ TauCeti.stateSpace A` and `Papers.arxiv_2102_07049.projState_isEigenstate_one`
  proves `IsEigenstate (projState p E) p 1`. Moreover, using totalized division (`· / 0 = 0`),
  `Papers.arxiv_2102_07049.projState_eq_self_tfae` proves the three-way equivalence `(1) ↔ (2)
  ↔ (3)` for every state `E` (without needing `E p ≠ 0`, since `projState p E = E` forces `E p ≠
  0` via `E 1 = 1`), and `Papers.arxiv_2102_07049.isEigenstate_one_iff_apply_eq_one` establishes
  `(2) ↔ (3)` for every state `E`.

### 2. Proof of Theorem 5 (``, line 65): Sign in spectral shift

- **Source proof step**: In the proof of Theorem 5 (``), line 65 asserts that
  for $y \in J = A(x - \lambda)$,
  > $0 \in \sigma(y) \Rightarrow 1 \in \sigma(y - 1) \Rightarrow 1 \le \|y - 1\|$.
- **Note**: By spectral mapping for translation by $-1$, $0 \in \sigma(y)$ implies
  $-1 \in \sigma(y - 1)$ (equivalently $1 \in \sigma(1 - y)$), whereas $1$ need not lie in
  $\sigma(y - 1)$.
- **Formal counterexample (`Examples.lean`)**:
  `Papers.arxiv_2102_07049.erratum_thm5_proof_one_notMem_spectrum` exhibits `x = projE0`,
  `λ = 0`, and `y = projE0 ∈ leftIdealGen (x - 0)` in $\mathcal{B}(\mathbb{C}^2)$ with
  `(0 : ℂ) ∈ spectrum ℂ y` and `(1 : ℂ) ∉ spectrum ℂ (y - 1)` (since
  $1 - (y - 1) = 2 - \mathrm{projE0}$ is invertible with inverse
  $\frac{1}{2} + \frac{1}{2}\mathrm{projE0}$), while `(-1 : ℂ) ∈ spectrum ℂ (y - 1)`.
- **Amended formalization (`FunctionalCalculus.lean`)**:
  `Papers.arxiv_2102_07049.neg_one_mem_spectrum_sub_one_of_zero_mem` proves
  `(0 : ℂ) ∈ spectrum ℂ y → (-1 : ℂ) ∈ spectrum ℂ (y - 1)`, and
  `Papers.arxiv_2102_07049.one_le_norm_sub_one_of_zero_mem_spectrum` deduces `1 ≤ ‖y - 1‖`,
  preserving the proof and statement of
  `Papers.arxiv_2102_07049.exists_isEigenstate_of_mem_spectrum`.

## Source & Attribution

- **Title**: Eigenstates of C\*-Algebras
- **Author**: Luther Rinehart
- **Copyright**: Copyright © 2021 Luther Rinehart (retained under the source license; no separate
  copyright notice is printed in `main.tex`).
- **Source**: [https://arxiv.org/abs/2102.07049](https://arxiv.org/abs/2102.07049)
  (`arXiv:2102.07049`, submitted 2021-02-13, `math.OA`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal text: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided
  as-is, without warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2102_07049.lean`,
  the modules under `Papers/arxiv_2102_07049/`, and `README.md`) is an AI-generated
  adapted work translating and formalizing the mathematical definitions, statements, and proofs
  of the source preprint into Lean 4. No endorsement by or affiliation with the original author or
  copyright holder is implied.

## Scope & Notes

- Every compiled definition and theorem in `main.tex`
  (`arXiv:2102.07049v1`) is formalized `sorry`-free under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2102_07049`.
- Built directly over Mathlib's `CStarAlgebra`, continuous functional calculus, projections, and
  Hahn–Banach libraries together with `TauCeti.Analysis.CStarAlgebra.StateSpace`
  (`TauCeti.stateSpace`).
- Two minor source notes are recorded in [Formalization Notes](#formalization-notes) with explicit counterexamples on
  $\mathcal{B}(\mathbb{C}^2)$: Theorem 8 requires $E(p) \neq 0$ for the Lüders projection state
  $pE(x) = E(pxp)/E(p)$ to be a well-defined state (while the three-way equivalence
  `Papers.arxiv_2102_07049.projState_eq_self_tfae` holds unconditionally for all states `E`),
  and line 65 in the proof of Theorem 5 replaces $1 \in \sigma(y - 1)$ with $-1 \in \sigma(y - 1)$
  (leaving Theorem 5 itself intact).
- In Theorem 3, the standard conditions for a vector state of a unital $C^*$-algebra — a unital
  $*$-representation $\pi \colon A \to \mathcal{B}(H)$ (`A →⋆ₐ[ℂ] (H →L[ℂ] H)`) and a unit
  vector $v \in H$ (`‖v‖ = 1`) — are stated explicitly.

## Module Structure

- [Papers/arxiv_2102_07049.lean](Papers/arxiv_2102_07049/): top-level umbrella module exporting
  all four submodules.
- [Basic.lean](Papers/arxiv_2102_07049/Basic.lean): Definition 1 (`IsEigenstate`, `IsEigenvalue`), Theorem 1
  (`IsEigenstate.mem_spectrum`, `IsEigenvalue.mem_spectrum`), Theorem 2
  (`isEigenstate_iff_map_star_mul_self_eq_zero`), Theorem 3 (`vectorState`,
  `vectorState_mem_stateSpace`, `isEigenstate_vectorState_iff`), and Theorem 6
  (`linearIndependent_of_isEigenstate`, `linearIndependent_set_of_isEigenstate`).
- [FunctionalCalculus.lean](Papers/arxiv_2102_07049/FunctionalCalculus.lean): Theorem 4
  (`isEigenstate_continuousFunctionalCalculus`, `isEigenstate_cfcHom`, `isEigenstate_cfc`),
  Theorem 5 (`exists_isEigenstate_of_mem_spectrum`, `isEigenvalue_of_mem_spectrum`), Definition 2
  (`IsOrthogonalFunctional`), and Theorem 7 (`isOrthogonalFunctional_of_isEigenstate`,
  `norm_toStrongDual_sub_eq_of_isEigenstate`).
- [Projections.lean](Papers/arxiv_2102_07049/Projections.lean): Theorem 8 (`projState`, `projState_mem_stateSpace`,
  `projState_isEigenstate_one`, `isEigenstate_one_iff_apply_eq_one`, `projState_eq_self_tfae`,
  `projState_eq_self_iff_isEigenstate`, `projState_eq_self_iff_apply_eq_one`).
- [Examples.lean](Papers/arxiv_2102_07049/Examples.lean): joint non-vacuity witness on $\mathcal{B}(\mathbb{C}^2)$
  (`joint_nonvacuity_witness_B2`) and formal counterexamples (`erratum_thm8_projState_not_state`,
  `erratum_thm5_proof_one_notMem_spectrum`).
- [Formalization Notes](#formalization-notes): detailed statement and proof-step discrepancy notes with verified
  amended statements.

## Result Correspondence

| Source (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Definition 1 (lines 24–26) | `Papers.arxiv_2102_07049.IsEigenstate`, `Papers.arxiv_2102_07049.IsEigenvalue` |
| Theorem 1 (lines 27–32) | `Papers.arxiv_2102_07049.IsEigenstate.mem_spectrum`, `Papers.arxiv_2102_07049.IsEigenvalue.mem_spectrum` |
| Theorem 2 (``, lines 33–41) | `Papers.arxiv_2102_07049.isEigenstate_iff_map_star_mul_self_eq_zero` |
| Theorem 3 (lines 43–50) | `Papers.arxiv_2102_07049.vectorState`, `Papers.arxiv_2102_07049.vectorState_mem_stateSpace`, `Papers.arxiv_2102_07049.isEigenstate_vectorState_iff` |
| Theorem 4 (lines 52–59) | `Papers.arxiv_2102_07049.isEigenstate_continuousFunctionalCalculus`, `Papers.arxiv_2102_07049.isEigenstate_cfcHom`, `Papers.arxiv_2102_07049.isEigenstate_cfc` |
| Theorem 5 (``, lines 61–69) | `Papers.arxiv_2102_07049.exists_isEigenstate_of_mem_spectrum`, `Papers.arxiv_2102_07049.isEigenvalue_of_mem_spectrum` |
| Theorem 6 (lines 70–82) | `Papers.arxiv_2102_07049.linearIndependent_of_isEigenstate`, `Papers.arxiv_2102_07049.linearIndependent_set_of_isEigenstate` |
| Definition 2 (lines 83–85) | `Papers.arxiv_2102_07049.IsOrthogonalFunctional` |
| Theorem 7 (lines 86–91) | `Papers.arxiv_2102_07049.isOrthogonalFunctional_of_isEigenstate`, `Papers.arxiv_2102_07049.norm_toStrongDual_sub_eq_of_isEigenstate` |
| Theorem 8 (lines 93–111) | `Papers.arxiv_2102_07049.projState`, `Papers.arxiv_2102_07049.projState_mem_stateSpace`, `Papers.arxiv_2102_07049.projState_isEigenstate_one`, `Papers.arxiv_2102_07049.isEigenstate_one_iff_apply_eq_one`, `Papers.arxiv_2102_07049.projState_eq_self_tfae` |
