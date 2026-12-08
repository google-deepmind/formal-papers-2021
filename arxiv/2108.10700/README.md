# Scalar actions in Lean's mathlib (`arXiv:2108.10700v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eric Wieser's paper *Scalar actions in Lean's mathlib*.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Eric Wieser, *Scalar actions in Lean's mathlib* (`arXiv:2108.10700v1`, `main.tex`).

### 1. Right-action notation order in mixed right-left associativity (§6.1, `main.tex` lines 467–468)

- **Source location**: `arXiv:2108.10700v1`, Section 6.1 (*Right actions*), `main.tex`, lines 466–468.
- **Note**: Line 467 introduces temporary inline notation writing `a •> b` for `a • b` and `a <• b` for `op a • b`, and states the mixed right-left associativity equation
  ```text
  (a <• b) •> c = a •> (b •> c)
  ```
  intended to apply to `[monoid M] (a b c : M)`, `[monoid M] (a c : M) (S : submonoid M) (b : S)`, and `[monoid M] (a b : M) (c : ι → M)` on line 468.

  Because `op a • b = b * a` (`op_smul_eq_mul`, `main.tex` line 456), setting `a <• b := MulOpposite.op a • b` reduces the left-hand side `(a <• b) •> c` on a monoid `M` to `(b * a) * c`, while the right-hand side `a •> (b •> c)` evaluates to `a * (b * c)`. Consequently, for a general monoid `M`, the literal identity holds for all `a, b, c : M` if and only if `M` is commutative. Moreover, in the second example with `b : S` for a general submonoid `S : Submonoid M`, `MulOpposite.op a • b` requires `Mᵐᵒᵖ` to act on `S`, which does not hold unless `S` is closed under right multiplication by arbitrary elements of `M`.

- **Formalized counterexamples** ([DiamondsRightActions.lean](Papers/arxiv_2108_10700/DiamondsRightActions.lean)):
  - `Papers.arxiv_2108_10700.forall_literalRightSMul_assoc_iff_comm`: proves `(∀ a b c : M, literalRightSMul a b • c = a • (b • c)) ↔ ∀ a b : M, a * b = b * a` for any `[Monoid M]`.
  - `Papers.arxiv_2108_10700.exists_perm_literalRightSMul_assoc_ne`: explicit counterexample on `Equiv.Perm (Fin 3)` (using `Equiv.swap 0 1`, `Equiv.swap 1 2`, and `1`).
  - `Papers.arxiv_2108_10700.exists_matrix_literalRightSMul_assoc_ne`: explicit counterexample on `Matrix (Fin 2) (Fin 2) ℤ`.

- **Repaired formalization** ([DiamondsRightActions.lean](Papers/arxiv_2108_10700/DiamondsRightActions.lean)):
  Reversing the argument order of the right-action notation to `a <• b := MulOpposite.op b • a` (which agrees with Mathlib's `RightActions` convention and evaluates to `a * b` on a monoid) yields `(a <• b) •> c = (a * b) * c = a * (b * c) = a •> (b •> c)` and places `S` as the acting monoid `Sᵐᵒᵖ` on `M` rather than the target. Under this convention, `IsRightLeftScalarTower` is defined and instantiated across all three non-commutative families (`instIsRightLeftScalarTowerSelf`, `instIsRightLeftScalarTowerSubmonoid`, and `instIsRightLeftScalarTowerPi`), with a joint non-commutative witness on `Matrix (Fin 2) (Fin 2) ℤ` and `upperTriangularMatrixSubmonoid` (`upperTriangularMatrixSubmonoid_noncomm_proper_witness`).

## Source & Attribution

- **Title**: *Scalar actions in Lean's mathlib*
- **Author(s)**: Eric Wieser (`efw27@cam.ac.uk`, Cambridge University Engineering Department)
- **Copyright**: Copyright © 2021 by the paper's authors ("Copyright (c) by the paper's authors. Use permitted under Creative Commons License Attribution 4.0 International (CC BY 4.0).", as stated in the workshop style notice; Copyright © 2021 Eric Wieser retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.10700 (`arXiv:2108.10700`, staged source `arXiv:2108.10700v1`, 2021-08-10); Workshop Papers of the 14th Conference on Intelligent Computer Mathematics (CICM 2021) / Proceedings of the FMM 2021 Workshop, Timisoara, Romania, July 26–31, 2021.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all mathematical constructions, typeclass hierarchies, diagrams, examples, counterexamples, and future-work proposals across Sections 1–6 and Figures 1–2 of `main.tex` (with `main-dot2tex-fig1.tex` and `main-dot2tex-fig2.tex`).
- **Note**: In Section 6.1, the paper's inline macro `a <• b := op a • b` causes `(a <• b) •> c = a •> (b •> c)` to fail on non-commutative monoids. Both the literal-macro counterexamples and the repaired formalization using `a <• b := MulOpposite.op b • a` are proved; see `## Formalization Notes`.
- **Figure 2 caption note**: The prose caption of Figure 2 (`main.tex` line 283) omits `ι →` and writes `module ℕ (A →+ B)`, whereas the sink node of Figure 2 (`main-dot2tex-fig2.tex` line 5) and `main.tex` line 425 both use `module ℕ (ι → A →+ B)`. Both the two-path diamond on `Module ℕ (A →+ B)` and the three-path diamond on `Module ℕ (ι → A →+ B)` are formalized.

## Module Structure

All declarations live in `namespace Papers.arxiv_2108_10700` and are re-exported by [Papers/arxiv_2108_10700.lean](Papers/arxiv_2108_10700/).

| Source Location | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| §1.1 (Typeclasses), §1.2 (`has_scalar`), Fig. 1 (Hierarchy), §2.1 (Left multiplication), §2.2 (Repeated addition and subtraction) | [ActionHierarchy.lean](Papers/arxiv_2108_10700/ActionHierarchy.lean) | `mul_assoc₂`, `Opposite` (`Mul`/`One`/`Semigroup`/`Monoid`, `Opposite.mulEquivMulOpposite`, non-commutative witnesses on `Equiv.Perm (Fin 3)` and `Matrix (Fin 2) (Fin 2) ℤ`), definitional commutation across all 9 scalar-action edges, 6 multiplicative edges, and 6 left-multiplication edges of Figure 1, 5 strict hierarchy separations, primitive-recursive `recNatSMul`, `ℕ`/`ℤ`-module uniqueness, and `Algebra ℕ α` / `Algebra ℤ α` characterizations. |
| §3 (Derived actions), §3.1 (More complex derived actions), §4 (Algebras and not-quite-algebras) | [DerivedAlgebras.lean](Papers/arxiv_2108_10700/DerivedAlgebras.lean) | Direct vs. chained `Pi` actions (`Fin 3 → ℝ`, matrices `ι₁ → ι₂ → R`, vectors of matrices `ι₀ → ι₁ → ι₂ → R`), derived actions on `Set`, `Prod`, `Polynomial`, and `AddMonoidHom`, obstructions on bare `SMul` and non-commutative `LinearMap`, `IsScalarTower`/`SMulCommClass` solutions for `LinearMap` and `Submodule` (with `Matrix (Fin 2) (Fin 2) ℤ` witness), bijection `algebraEquivModuleTowerComm`, non-unital `2 M₂(ℤ)` and `MonoidAlgebra.liftMagma` adjunction, and monoid `R' →* Submonoid.center A` actions (`ℤˣ` on `2 × 2` matrices). |
| §5 (Diamonds), Fig. 2 (Diamonds in typeclass search), §6.1–6.2 (Future work) | [DiamondsRightActions.lean](Papers/arxiv_2108_10700/DiamondsRightActions.lean) | Red/green/blue Figure 2 paths (`Module ℕ (A →+ B)` and `Module ℕ (ι → A →+ B)`), definitional `rfl` agreement via `AddCommMonoid.toNatModule`, `Subsingleton`/`Unique` for `Module ℕ M` and `Module ℤ M`, opposite right actions across the hierarchy, `Subbimodule` lattice and `subbimoduleOrderIsoTwoSidedIdeal`, strict separation from left ideals, §6.1 `literalRightSMul` characterization & counterexamples, repaired `IsRightLeftScalarTower` across `(M, M, M)`, `(M, S, M)`, `(M, N, ι → α)`, and `ℕ`/`ℤ`/`ℚ`-algebra alignment (`CharZero` sharpness on `ZMod 2`). |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2108_10700
```

## Related formalizations

- **Original Lean formalization (Eric Wieser)** — Original Lean formalization described in arXiv:2108.10700; this Lean 4 package is an independent AI-generated formalization from the paper.
