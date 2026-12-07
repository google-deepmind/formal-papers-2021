# Observations on cycles in a variant of the Collatz Graph

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Q Le and Edward Smith, *Observations on cycles in a variant of the Collatz Graph* (`arXiv:2109.01180v4`).

## Formalization Notes

1. **Section 3, Corollary 1, Corollary 2, and Observation 1 (`arXiv:2109.01180v4`, lines 364–435)**:
   - **Compiled statement in source**:
     - Corollary 1: *"All primes are atoms and all atoms are primes in $S_k$."*
     - Corollary 2: *"$S_k$ is a unique factorisation monoid (UFM)."*
     - Observation 1: *"There exists a prime decomposition for satisfying tuples, unique up to equivalence."*
   - **Note**: In the cancellative commutative quotient monoid $S_k / {\simeq}$ (`CircuitMonoid k`), every prime element is indeed an atom (`isMonoidPrime_implies_irreducible`), every non-unit element decomposes into finitely many atoms (`exists_irreducible_factorization`), and factorizations into prime elements are unique up to permutation (`unique_prime_factorization`). However, the converse implication—that every atom (irreducible element) is prime—and the uniqueness of factorizations into atoms fail for $k = 1$. Specifically, the proof of Corollary 1 assumes that if an atom $X$ divides $Y \cdot Z$ (i.e., $X \cdot W \simeq Y \cdot Z$), then $X$ must split into $Y$ and $Z$, whereas $X \cdot W$ and $Y \cdot Z$ need only share the same multiset of directed edges and vertices in the Loosened Collatz graph without $X$ being a contiguous prefix or suffix of $Y$ or $Z$.
   - **Lean counterexample (`Papers/arxiv_2109_01180/CircuitMonoid.lean`)**: For $k = 1$, define the four tuples in $S_1^*$:
     - $\beta_1 = [2]$ (`ceBeta1Tuple`, orbit $1 \to 4 \to 2 \to 1$),
     - $\alpha_1 = [0, 0, 3, 4]$ (`ceAlpha1Tuple`, orbit $1 \to 4 \to 13 \to 40 \to 20 \to 10 \to 5 \to 16 \to 8 \to 4 \to 2 \to 1$),
     - $\alpha_2 = [1, 0, 1, 1, 2, 3, 4]$ (`ceAlpha2Tuple`, orbit $1 \to 4 \to 2 \to 7 \to 22 \to 11 \to 34 \to 17 \to 52 \to 26 \to 13 \to 40 \to 20 \to 10 \to 5 \to 16 \to 8 \to 4 \to 2 \to 1$),
     - $\beta_2 = [0, 0, 3, 3, 0, 1, 1, 2, 3, 4]$ (`ceBeta2Tuple`, orbit $1 \to 4 \to 13 \to 40 \to 20 \to 10 \to 5 \to 16 \to 8 \to 4 \to 2 \to 7 \to 22 \to 11 \to 34 \to 17 \to 52 \to 26 \to 13 \to 40 \to 20 \to 10 \to 5 \to 16 \to 8 \to 4 \to 2 \to 1$).

     Each of $[\beta_1], [\alpha_1], [\alpha_2], [\beta_2]$ visits the edge $(1, 4)$ only at its initial step and is therefore an atom (`ceBeta1_irreducible`, `ceAlpha1_irreducible`, `ceAlpha2_irreducible`, `ceBeta2_irreducible`), and they have distinct arc counts ($3, 11, 19, 27$). Yet $\alpha_1 \cdot \alpha_2$ and $\beta_1 \cdot \beta_2$ traverse the exact same multiset of $30$ directed edges and $30$ vertices, giving $[\alpha_1] \cdot [\alpha_2] = [\beta_1] \cdot [\beta_2]$ in `CircuitMonoid 1` (`ce_alpha_mul_eq_beta_mul`). Consequently, $[\beta_1] = [[2]]$ divides $[\alpha_1] \cdot [\alpha_2]$ without dividing $[\alpha_1]$ or $[\alpha_2]$, so $[\beta_1]$ is an atom that is not prime (`ceBeta1_not_prime`), and $[\alpha_1] \cdot [\alpha_2]$ admits two distinct factorizations into atoms (`ce_atomic_factorizations_not_perm`).
   - **Formalized statement**: Every prime in $S_k / {\simeq}$ is an atom (`isMonoidPrime_implies_irreducible`), every element of $S_k^*$ factors into finitely many atoms (`exists_irreducible_factorization`), and factorizations into prime elements (when they exist) are unique up to permutation (`unique_prime_factorization`).

2. **Section 4, Unnumbered Diagonal Rotation Conjecture (`arXiv:2109.01180v4`, line 467)**:
   - **Compiled statement in source**: *"We also conjecture that this object is invariant under some rotation about the line $x_1 = x_2 = \dots = x_n$, where $x_i$ corresponds to the $i$th axis."*
   - **Note**: In `Papers/arxiv_2109_01180/HigherDimGeometry.lean`, this conjecture is formalized as `DiagonalRotationInvarianceConjecture` and proved in `diagonalRotationInvarianceConjecture_holds` under the dimension guard $3 \le n$ (using the squared cyclic coordinate shift in $\mathrm{SO}(n)$, which fixes the main diagonal and preserves the dual polygon via `dualPolygonObject_mapIsometry_cyclicShift`). The hypothesis $3 \le n$ is sharp: LCF-satisfying tuples exist in dimensions $n = 1$ (e.g., $[2]$) and $n = 2$ (e.g., $[2, 2]$), where no non-identity proper rotation ($\det = 1$) fixes the main diagonal (in $n = 2$, the cyclic coordinate swap is a reflection with $\det = -1$).
   - **Formalized statement**: `DiagonalRotationInvarianceConjecture` and its proof `diagonalRotationInvarianceConjecture_holds` for all $3 \le n$.

## Source & Attribution

- **Title**: *Observations on cycles in a variant of the Collatz Graph*
- **Author(s)**: Q Le, Edward Smith
- **Copyright**: Copyright © 2021 Q Le, Edward Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.01180 (`arXiv:2109.01180v4`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical definitions, lemmas, propositions, theorems, corollaries, observations, and open conjectures across Sections 1–4 of `arXiv:2109.01180v4`:
  - Section 1 & Section 2.1: Loosened Collatz graph relations $L(n)$ and $l(n)$, the Loosened Collatz Function $F_L(Y)$, Lemma 1, Theorem 1, Conjecture 1 (formalized as an explicit `Prop` predicate `LoosenedCollatzCycleConjecture`), and concrete cycle examples.
  - Section 2.2 & Section 2.3: Left cyclic rotation $R$, Theorem 2, Conjecture 2 (`ZeroEntryConjecture`), conditional consequence for classical Collatz cycles, and Theorem 3.
  - Section 3: Tuple monoid $S_k$, Lemma 1 (compiled as a second Lemma 1 in `main.tex`; formalized as `lemma2_lcf_append`), circuit multiset equivalence $\simeq$, Theorem 4 (`CancelCommMonoid`), characterization of atoms $A(S_k)$, verified directions of Corollary 1, Corollary 2, and Observation 1, plus a formal counterexample in $S_1$ for the converse claims (see `## Formalization Notes`).
  - Section 4: Embedding of $n$-tuples into $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), Observation 1 (compiled as a second Observation 1 in `main.tex`; formalized as `observation2_dualPolygonEdgeLength_eq`), Theorem 5, Conjecture 3 (`GeometricZeroAxisConjecture`), its equivalence with Conjecture 2, and rotational symmetry about the main diagonal (`DiagonalRotationInvarianceConjecture`, proved for $3 \le n$ in `diagonalRotationInvarianceConjecture_holds`).

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2109_01180/LoosenedCollatz.lean`](Papers/arxiv_2109_01180/LoosenedCollatz.lean) | Section 1, Section 2.1 | `loosenedGraphNeighbors`, `loosenedInverseNeighbors`, `loosenedCollatzFunction`, `SatisfiesLCF`, `miniCycleLemma` (Section 2.1 Lemma 1), `thm1_lcf_iff_circuit` (Theorem 1), `LoosenedCollatzCycleConjecture` (Conjecture 1) |
| [`Papers/arxiv_2109_01180/RotationsAndUniqueness.lean`](Papers/arxiv_2109_01180/RotationsAndUniqueness.lean) | Section 2.2, Section 2.3 | `rotateLeft`, `thm2_satisfiesLCF_iff_forall_rotateLeft` (Theorem 2), `ZeroEntryConjecture` (Conjecture 2), `zeroEntryConjecture_implies_all_pos_eq_replicate_two`, `thm3_unique_cycle_representation` (Theorem 3) |
| [`Papers/arxiv_2109_01180/CircuitMonoid.lean`](Papers/arxiv_2109_01180/CircuitMonoid.lean) | Section 3 | `TupleSet`, `lemma2_lcf_append` (Section 3 Lemma 1), `CircuitEquiv`, `CircuitMonoid`, `instCancelCommMonoidCircuitMonoid` (Theorem 4), `irreducible_mk_iff_forall_rotateLeft_ne`, `isMonoidPrime_implies_irreducible` (Corollary 1), `exists_irreducible_factorization`, `unique_prime_factorization` (Corollary 2 & Section 3 Observation 1), `ceBeta1_not_prime`, `ce_atomic_factorizations_not_perm` |
| [`Papers/arxiv_2109_01180/HigherDimGeometry.lean`](Papers/arxiv_2109_01180/HigherDimGeometry.lean) | Section 4 | `tupleToEuclidean`, `cyclicShiftLinearIsometry`, `observation2_dualPolygonEdgeLength_eq` (Section 4 Observation 1), `DualPolygonObject`, `thm5_dualPolygon_wellDefined_of_rotateLeft`, `thm5_dualPolygon_injective` (Theorem 5), `GeometricZeroAxisConjecture` (Conjecture 3), `zeroEntryConjecture_iff_geometricZeroAxisConjecture`, `DiagonalRotationInvarianceConjecture`, `diagonalRotationInvarianceConjecture_holds` |
