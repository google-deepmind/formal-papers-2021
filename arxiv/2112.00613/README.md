# Formalization of *Polynomial in Non-Commutative Algebra* (`arXiv:2112.00613v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line and label references below refer to the compiled English source of Aleks Kleyn,
*Polynomial in Non-Commutative Algebra*, `arXiv:2112.00613v1` (`Monomial.English.tex` expanding
`Abstract.Monomial.English.tex`, `Preface.Monomial.English.tex`, `Text.Monomial.English.tex`,
`Stmt.Module.English.tex`, and `Stmt.2021.11.26.English.tex` with their paired `.Eq.tex` files).
Each mathematical discrepancy below is paired with a compiling counterexample in
`Papers/arxiv_2112_00613/Errata.lean` (or `Division.lean`).

### 1. Tensor Representation of Homogeneous Polynomials over General Algebras (Section 2, Theorem 2.3)

- **Source location**: `Preface.Monomial.English.tex`, lines 83–99 (Section *Polynomial*, second
  theorem).
- **Note**: The theorem states that for any `$D$`-algebra `$A$` and any homogeneous
  polynomial `$p : A \to A$` of power `$n$`, there exists a tensor `$p' \in A^{(n+1)\otimes}$`
  such that `$p(x) = p' \circ x^n$`, invoking the preceding representation theorem stated for the
  real quaternion algebra `$\mathbb{H}$`. Over an arbitrary `$D$`-algebra this fails when the
  sandwich map `$A \otimes_D A^{\mathrm{op}} \to \mathrm{End}_D(A)$` is not surjective.
- **Counterexample**: Take `$D = \mathbb{R}$`, `$A = \mathbb{C}$`, `$n = 1$`, and
  `$p(z) = \bar{z}$`. Complex conjugation is `$\mathbb{R}$`-linear (hence a homogeneous polynomial
  of degree `$1$`), whereas every tensor in `$\mathbb{C} \otimes_{\mathbb{R}} \mathbb{C}$`
  induces a `$\mathbb{C}$`-linear map on `$\mathbb{C}$`. Formalized in
  `erratum_homogPoly_complex_conj_isHomogeneous` and
  `erratum_homogPoly_complex_conj_not_tensor` (`Errata.lean`).
- **Repair adopted**: Formalized in `exists_tensor_of_isHomogeneousPoly` for arbitrary
  finite-dimensional central simple `$K$`-algebras and specialized to `$\mathbb{H}$` in
  `quat_exists_tensor_of_isHomogeneousPoly` (`Representation.lean`).

### 2. Tensor-Algebra Inverse Coordinate Equation (Section 4, Theorem `nonsingular tensor`)

- **Source location**: `Preface.Monomial.English.tex`, lines 197–209 (`\labelTheorem{nonsingular tensor}`),
  Equation `linear equation in associative algebra, root` (`Preface.Monomial.Eq.tex`, lines 42–46).
- **Note**: For any finite-dimensional unital associative `$F$`-algebra `$A$` and any
  nonsingular tensor `$a \in A \otimes_F A^{\mathrm{op}}$`, the inverse linear transformation
  `$\Phi(a)^{-1} \in \mathrm{End}_F(A)$` is indeed represented by a tensor
  `$c \in A \otimes_F A^{\mathrm{op}}$` (by Cayley–Hamilton, formalized in
  `exists_inverse_mulLeftRight`). However, the stronger tensor-algebra inverse identity
  `$\delta^r_0 \delta^s_0 = a^{ij} c^{pq} C^r_{ip} C^s_{qj}$` (i.e. `$a \cdot c = 1 \otimes 1$`
  in `$A \otimes_F A^{\mathrm{op}}$`) implicitly requires `$e_0 = 1_A$` and invertibility of `$a$`
  inside `$A \otimes_F A^{\mathrm{op}}$` (automatic when `$\Phi : A \otimes_F A^{\mathrm{op}} \to \mathrm{End}_F(A)$`
  is injective, as for central simple algebras including `$\mathbb{H}$`).
- **Counterexample**: Over `$F = \mathbb{R}$`, `$A = \mathbb{C}$`, the tensor
  `$a = \tfrac{1}{2}(1 \otimes 1^{\mathrm{op}} - i \otimes i^{\mathrm{op}}) \in \mathbb{C} \otimes_{\mathbb{R}} \mathbb{C}^{\mathrm{op}}$`
  induces the identity map on `$\mathbb{C}$` (hence is nonsingular with determinant `$1$`), yet
  satisfies `$(1 \otimes 1^{\mathrm{op}} + i \otimes i^{\mathrm{op}}) \cdot a = 0$` and therefore
  admits no inverse `$c$` with `$a \cdot c = 1$`. Formalized in
  `erratum_nonsingular_complex_isNonsingular` and
  `erratum_nonsingular_complex_not_tensor_unit` (`Errata.lean`).
- **Repair adopted**: Both the general operator-inverse representation
  (`exists_inverse_mulLeftRight`) and the exact tensor-inverse coordinate identity under
  injectivity of `AlgHom.mulLeftRight` and `$e_{i_0} = 1$` (`existsUnique_tensor_inv_of_injective`,
  `tensor_mul_eq_one_coords`) are proved in `Representation.lean`.

### 3. Singular Linear Equations: Kernel vs. Range and Infinite Base Field (Section 4)

- **Source location**: `Preface.Monomial.English.tex`, lines 230–246 (Section *Linear Equation*,
  second theorem), Equation `b in ker a` (`Preface.Monomial.Eq.tex`, lines 89–92).
- **Note**: For a singular tensor `$a \in A^{2\otimes}$`, the theorem writes that
  `$a \circ x = b$` has a solution only when `$b \in \ker a$`, and in that case has infinitely many
  solutions. Two refinements are needed:
  1. Solvability is characterized by `$b \in \mathrm{im}\, a$` (the range of the linear map
     `$x \mapsto a \circ x$`), not `$b \in \ker a$`.
  2. Infinitude of the solution set requires the base field `$F$` to be infinite (as in
     `$F = \mathbb{R}$`).
- **Counterexamples**:
  1. Using the paper's own immediately following example `$a = i \otimes 1 - 1 \otimes i$` on
     `$\mathbb{H}$`: `$1 \in \ker a$` yet `$a \circ x = 1$` has no solution, whereas
     `$k \notin \ker a$` yet `$a \circ x = k$` has infinitely many solutions. Formalized in
     `erratum_singular_ker_no_solution` and `erratum_singular_not_ker_has_solution` (`Errata.lean`).
  2. Over `$F = \mathbb{F}_2$` (`ZMod 2`) with `$A = \mathbb{F}_2$` and `$a = 0$`, `$a$` is
     singular and `$0 \in \mathrm{im}\, a$`, but the solution set has cardinality `$2$` (finite).
     Formalized in `erratum_singular_finite_field_finite_sols` (`Errata.lean`).
- **Repair adopted**: Formalized in `exists_sol_iff_mem_range` and
  `infinite_sols_of_singular` (with `[Infinite F]`) in `Representation.lean`.

### 4. Bilinear Factorization Tensor-Slot Placement (Section 10, Examples `select factor in the tensor` and `factorization as bilinear map`)

- **Source location**: `Stmt.2021.11.26.English.tex`, lines 322–366; `Stmt.2021.11.26.Eq.tex`,
  lines 105–133 (Equations `q1+q2 5 x,2` and `r= 8`).
- **Note**: In Equation `q1+q2 5 x,2`, the term `$-(x - j) \otimes j$` is absorbed into the
  first tensor slot as `$((-1 \otimes j) \circ (x - j)) \otimes 1$`, cancelling `$+1 \otimes j$`
  inside the inner factor and dropping `$-1 \otimes 1 \otimes j$` in Equation `r= 8`. Because `$j$`
  does not commute with `$x - k$` in `$\mathbb{H}$`, `$-(x - j)(x - k)j \neq -(x - j)j(x - k)$`;
  the printed right-hand side of Equation `r= 8` evaluates to `$(x - j)(x - k)^2$` rather than
  `$r(x) = (x - j)(x - k)(x - j - k)$`.
- **Counterexample**: At `$x = 0$`, `$r(0) = j - k$`, whereas the right-hand side of Equation
  `r= 8` evaluates to `$j \neq j - k$`, and the step in Equation `q1+q2 5 x,2` likewise fails on
  `$x - k$`. Formalized in `ex103_source_formula_counterexample` (`Division.lean`) and
  `erratum_ex102_tensor_step_false` (`Errata.lean`).
- **Repair adopted**: Keeping `$-(1 \otimes 1 \otimes j)$` in the third tensor slot yields the
  exact bilinear representation
  `$r(x) = (-1 \otimes 1 \otimes j - j \otimes 1 \otimes 1 - 1 \otimes k \otimes 1 + 1 \otimes j \otimes 1 + x \otimes 1 \otimes 1) \circ (x - j, x - k)$`,
  proved identically for all `$x \in \mathbb{H}$` in `ex103_bilinear_factorization` (`Division.lean`).

### 5. Minor Typographical and Citation-Context Notes

- **Section 2, Remark `monomial of power k`** (`Stmt.Module.Eq.tex`, Equation `ax^2bxcx^3d`): the
  first parenthesization omits the trailing factor `$d$` (`$ax(xbxcx^3)$` instead of
  `$ax(xbxcx^3d)$`); formalized with `$d$` restored in `monomial_regroup_example` (`Division.lean`).
- **Section 3, Definition `polynomial*polynomial`** (`Stmt.Module.Eq.tex`, Equation
  `polynomial*polynomial, 1`): the second tensor's upper index is printed as `$b_n$` instead of
  `$b_m$`; formalized with arbitrary independent degrees `$n, m$` in `tensorPolyMul` (`Basic.lean`).
- **Section 5, Example `polynomial p*r(x)`** (`Stmt.2021.11.26.English.tex`, lines 99–143): the
  text fixes `$h = R(i) = i - j$` in `$\tilde{x} = h x h^{-1}$` and verifies that the resulting
  function `$P_1(x) = L(\tilde{x})R(x)$` differs from `$(L * R)(x) = x^2 - (i + j)x + k$` at
  `$x = i + j$` (`$P_1(i + j) = 2 + k \neq k = P(i + j)$`); this inequality is true as stated and
  formalized in `example_leftSided_P_ne_P1` (`Roots.lean`). For completeness,
  `leftSided_cauchy_prod_eval` also proves the `$x$`-dependent conjugation identity with
  `$h = R(x) = x - j$` (`$x \neq j$`), which matches `$(L * R)(x)$` identically.
- **Section 9, Examples `r=x2-jx-xi-k p=x-i` and `r=x2-ix-xj+k p=x-i`**
  (`Stmt.2021.11.26.Eq.tex`, lines 40–47 and 420–426): the TeX macro bodies of Equations
  `s0=s-.p. 1` and `s0=s-.p. 2` are swapped between the two examples (and the first line of
  Equation `s1=r-.p. 3j` prints `$(x - i)$` where `$(x - j)$` is used on the next line). Both
  examples' final factorizations are correct and formalized with their matching intermediate steps
  in `ex91_division_steps`, `ex92_division_steps`, and `ex94_division_steps` (`Division.lean`).
- **Section 9, Remark `r=x2-ix-jx-k 1`** (`Stmt.2021.11.26.English.tex`, line 212): the prose
  reads "matrix is not singular" where the preceding sentence ("has non-trivial kernel") requires
  the matrix to be singular (`$\det = 0$`); formalized accurately in
  `ex93_root_ne_i_ker_and_det_zero` (`Division.lean`).

## Source & Attribution

- **Title**: *Polynomial in Non-Commutative Algebra*
- **Author(s)**: Aleks Kleyn
- **Copyright**: Copyright © 2021 Aleks Kleyn (retained by the author under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2112.00613 (`arXiv:2112.00613v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the English text of Aleks Kleyn's
`arXiv:2112.00613v1` (*Polynomial in Non-Commutative Algebra*, compiled from
`Monomial.English.tex`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms.

All definitions and theorems are stated on canonical `Mathlib` and `TauCeti` carriers—including
`Quaternion ℝ` (`ℍ[ℝ]`), `TauCeti.DivisionOctonionReal` (`CayleyDickson ℍ[ℝ]`), `TensorPower`,
`MultilinearMap`, `DirectSum`, `AlgHom.mulLeftRight`, and `TauCeti.Algebra.tensorOpAlgEquivEnd`—and
exported inside `namespace Papers.arxiv_2112_00613` through `Papers/arxiv_2112_00613.lean`.

A few source statements require additional standard hypotheses or minor corrections to hold as
formulated; every such refinement is documented with compiling counterexamples in
`## Formalization Notes` and `Papers/arxiv_2112_00613/Errata.lean`.

## Module Structure

| Module | Source sections | Main contents |
|:--- |:--- |:--- |
| `Basic.lean` | Sections 1–3 (`Linear Map`, `Polynomial`, `Operations with Polynomials`) | Interleaved products, canonical `tensorEvalMulti : (⨂[R]^(n + 1) A) →ₗ[R] MultilinearMap`, permutation action `tensorPermAction`, `IsHomogeneousPoly` and `HomogeneousPoly`, monomials and recursive factorization `p_k(x) = p_{k-1}(x) * x * a_k`, direct-sum tensor polynomials `TensorPoly`, bilinear contraction product `tensorPolyMul`, and `(a * b) ∘ x^{n+m} = (a ∘ x^n)(b ∘ x^m)`. |
| `Representation.lean` | Sections 1–2, 4, 10 (`Linear Map`, `Polynomial`, `Linear Equation`, `More Questions`) | Isomorphism `ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ ≃ₐ[ℝ] Module.End ℝ ℍ[ℝ]` and left action on `Module.End`, inductive isomorphism `(⨂[K]^(n + 1) A) ≃ₗ[K] MultilinearMap` for finite-dimensional central simple algebras (specialized to `ℍ[ℝ]`), tensor representation of homogeneous polynomials, structure constants and matrix representation of `a ∘ x = b`, nonsingular tensors, inverse tensors via Cayley–Hamilton and coordinate identities, unique/infinite solution characterization, and nonsingular linear divisor reduction `p₁ ∘ x + p₀ = p₁ ∘ (x + p₁⁻¹ ∘ p₀)`. |
| `Roots.lean` | Sections 4–7 (`Linear Equation`, `Left-sided Polynomial`, `Square Root`, `Polynomial with Given Roots`) | Matrix and root sets of `p₁(x) = ix - xi - 1` (empty) and `p_k(x) = ix - xi - k` (infinite affine plane `C₁ + C₂ i + (1/2) j`), Ore `α`-derivations, right-sided linear polynomial root trichotomy over division rings, left-sided Cauchy product example, complete quaternion square-root trichotomy for `x² = a`, explicit formula `√a = ±(1 + a)/√2` for `a² + 1 = 0`, non-uniqueness of quadratic polynomials `(x - x₁)(x - x₂)` vs `(x - x₂)(x - x₁)`, and non-representability of `x² + 1` as `a₁ ∘ (x - i)(x - j) + a₂ ∘ (x - j)(x - i)`. |
| `Division.lean` | Sections 8–10 (`Division with Remainder`, `Examples of Division of Polynomials`, `More Questions`) | Left, right, and tensor divisibility and division with remainder; quotient terms `QuotientTerm R A i = (⨂[R]^(i + 1) A) ⊗[R] A`; constructive standard division algorithm for `r(x)` divided by `x - a` over arbitrary associative `R`-algebras; remainder theorem `s₀ = r(a)`; and all worked quaternionic division, matrix, and bilinear factorization examples. |
| `OctonionDivision.lean` | Section 11 (`Division of Polynomials in Non-associative Algebra`) | Parenthesized linear maps `(a ⊗) b` and `a (⊗ b)` on non-associative algebras, explicit non-associativity separation on `TauCeti.DivisionOctonionReal`, step-by-step octonionic division of `((x - j)(x - k))(x - jl)` by `x - k` and extraction of `x - j`, and the exact parenthesized bilinear representation in `(x - j, x - k)`. |
| `Errata.lean` | Companion to `## Formalization Notes` | Compiling counterexamples on `ℂ`, `ℍ[ℝ]`, and `ZMod 2` witnessing the statement discrepancies recorded in `## Formalization Notes`. |
