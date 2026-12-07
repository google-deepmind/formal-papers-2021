# Formalization of *A bottom-up approach to Hilbert's Basis Theorem* (`arXiv:2110.08958`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Marc Maliar's *A bottom-up approach to Hilbert's Basis Theorem* (`arXiv:2110.08958`).

## Formalization Notes

The notes below record minor mathematical discrepancies observed while formalizing Marc Maliar's *A bottom-up approach to Hilbert's Basis Theorem* (`arXiv:2110.08958`, `main.tex`).

### 1. Nonemptiness Condition in Irreducibility of Algebraic Sets (Section 3.4 & Section 3.5)

- **Source location**: `main.tex`, Section 3.4 (Definition 3.14, lines 443–445) and Section 3.5 (Proposition 3.18, lines 471–478).
- **Note**: Definition 3.14 defines an algebraic set $X \subset k^n$ to be *irreducible* if there do not exist proper subsets $X_1, X_2 \subsetneq X$ with $X_1 \cup X_2 = X$ (implicitly taking $X_1, X_2$ to be algebraic subsets, as in the proofs in Sections 3.4–3.5), without requiring $X \neq \emptyset$. Proposition 3.18 then asserts that an algebraic set $X \subset k^n$ is irreducible if and only if $I(X)$ is a prime ideal. For $X = \emptyset \subseteq k^n$ (an algebraic set by Proposition 3.5), there exist no proper subsets $X_1, X_2 \subsetneq \emptyset$, so $X = \emptyset$ satisfies the literal union-indecomposability condition vacuously. However, $I(\emptyset) = k[X_1, \dots, X_n]$ is the whole polynomial ring, which is excluded from being prime by Definition 2.11(2) ($I \neq R$). The proof of Proposition 3.18 implicitly uses $I(X) \neq k[X_1, \dots, X_n]$ when selecting $f_1, f_2 \notin I(X)$.
- **Formal verification & repair**:
  - `Papers.arxiv_2110_08958.empty_set_naive_irreducible_not_prime` (`Papers/arxiv_2110_08958/ErrataExamples.lean`) verifies on $\emptyset \subseteq \mathbb{R}^1$ that union-indecomposability holds vacuously while `vanishingIdeal ∅ = ⊤` is not prime.
  - `Papers.arxiv_2110_08958.IsIrreducibleAlgebraicSet` (`Papers/arxiv_2110_08958/VarietiesAndBasis.lean`) includes `X.Nonempty` (matching standard convention), under which `Papers.arxiv_2110_08958.isIrreducibleAlgebraicSet_iff_vanishingIdeal_isPrime` holds unconditionally for every algebraic set $X \subseteq k^n$.

### 2. Typographical Formula for Polynomial Multiplication (Section 3.2)

- **Source location**: `main.tex`, Section 3.2 (Definition 3.2, lines 315–317).
- **Note**: In the displayed definition of multiplication in $k[X_1, \dots, X_n]$, the source writes $\{\sum_\alpha^A \Pi_\beta^A (a_\alpha * b_\alpha) X^{\alpha * \beta}\}$ with componentwise exponent product $X^{\alpha * \beta} = X_1^{\alpha_1 * \beta_1} \dots X_n^{\alpha_n * \beta_n}$, rather than the Cauchy convolution $\sum_{\alpha,\beta} a_\alpha b_\beta X^{\alpha + \beta}$ with componentwise exponent sum $\alpha_i + \beta_i$. Under componentwise exponent multiplication, $X_1^1 \cdot X_1^1 = X_1^{1 \cdot 1} = X_1$, which disagrees with standard polynomial multiplication $X_1 \cdot X_1 = X_1^2$ used throughout the remainder of Section 3.
- **Formal verification & repair**:
  - `Papers.arxiv_2110_08958.componentwise_exponent_mul_counterexample` (`Papers/arxiv_2110_08958/ErrataExamples.lean`) verifies on `Fin 1 →₀ ℕ` and `MvPolynomial (Fin 1) ℝ` that `α * α = α` for `α = Finsupp.single 0 1`, whereas standard polynomial multiplication yields `X 0 * X 0 ≠ X 0`.
  - All formalizations in `Papers/arxiv_2110_08958/VarietiesAndBasis.lean` use Mathlib's standard multivariate polynomial ring `MvPolynomial (Fin n) k`, under which all propositions and theorems in Section 3 hold as stated.

## Source & Attribution

- **Title**: *A bottom-up approach to Hilbert's Basis Theorem*
- **Author(s)**: Marc Maliar
- **Copyright**: Copyright © 2021 Marc Maliar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.08958 (`arXiv:2110.08958v1`); arXiv math.AG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, propositions, corollaries, theorems, and worked examples across Sections 2 and 3 of `arXiv:2110.08958` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or `sorry`s. In addition to the proved results in the paper, Hilbert's Nullstellensatz (stated without proof at the end of Section 3.5) is also proved unconditionally (`hilberts_nullstellensatz`).

Two minor statement discrepancies in `arXiv:2110.08958`—the missing nonemptiness hypothesis in the definition of an irreducible algebraic set in Section 3.4 and a typographical exponent-multiplication formula in Section 3.2—are documented with compiling counterexamples in `## Formalization Notes` and [`ErrataExamples.lean`](Papers/arxiv_2110_08958/ErrataExamples.lean).

## Module Overview

- [`RingsAndIdeals.lean`](Papers/arxiv_2110_08958/RingsAndIdeals.lean): Section 2 (*Rings and ideals*) — trivial-ring characterization (`subsingleton_iff_one_eq_zero`), field characterization (`isField_iff_exists_mul_inv`, `isField_iff_two_ideals`), ideals from subsets (`idealOfSubset`), principal ideal structure of `ℤ` (`int_ideal_eq_principal`), unit-membership criterion (`one_mem_ideal_iff_eq_top`), kernel characterization of ideals and prime ideals (`ideal_iff_exists_ringHom_ker`, `isPrime_iff_exists_domain_ker`), prime ideals of `ℤ` (`int_ideal_isPrime_iff`), and equivalence of finite generation, ACC, and the maximal condition (`noetherian_tfae`).
- [`VarietiesAndBasis.lean`](Papers/arxiv_2110_08958/VarietiesAndBasis.lean): Section 3 (*Algebraic varieties and the polynomial ring*) — plane curves and infinitude of the real nodal cubic $y^2 - x^2(x + 1) = 0$ (`planeCurve`, `planeCurve_nodalCubic_infinite`), affine varieties and vanishing ideals (`affineVariety`, `IsAlgebraicSet`, `vanishingIdeal`), Galois-connection properties (`affineVariety_vanishingIdeal_eq_iff`, `affineVariety_mul_singleton`, `affineVariety_span_pair`), closure under finite unions and arbitrary intersections (`isAlgebraicSet_biUnion_finset`, `isAlgebraicSet_iInter`), Hilbert's Basis Theorem (`hilbert_basis_polynomial`, `mvPolynomial_fin_isNoetherianRing`), finite hypersurface intersection (`isAlgebraicSet_eq_iInter_finset_hypersurfaces`), descending chain condition and irredundant irreducible decomposition (`algebraicSet_dcc`, `algebraicSet_irredundant_irreducible_union`), non-Noetherianness of $k[X_1, X_2, \dots]$ (`mvPolynomial_nat_not_isNoetherianRing`), bijection between irreducible algebraic sets and prime ideals (`isIrreducibleAlgebraicSet_iff_vanishingIdeal_isPrime`), radical examples over $\mathbb{R}$ and $\mathbb{C}$, and Hilbert's Nullstellensatz (`hilberts_nullstellensatz`).
- [`ErrataExamples.lean`](Papers/arxiv_2110_08958/ErrataExamples.lean): Compiling counterexamples verifying the source discrepancies described in `## Formalization Notes`.
