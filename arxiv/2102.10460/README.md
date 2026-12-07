# Decompositions of Matrices into Potent and Square-Zero Matrices (`arXiv:2102.10460v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Danchev, Esther García, and Miguel Gómez Lozano,
*"Decompositions of Matrices into Potent and Square-Zero Matrices"* (`arXiv:2102.10460v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero extra axioms.

## Source & Attribution

- **Title**: *Decompositions of Matrices into Potent and Square-Zero Matrices*
- **Author(s)**: Peter Danchev, Esther García, Miguel Gómez Lozano
- **Copyright**: Copyright © 2021 Peter Danchev, Esther García, Miguel Gómez Lozano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.10460v1 (`arXiv:2102.10460v1`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, the worked
parametric $8 \times 8$ example over $\mathbb{Z}_4$, both sharpness counterexamples, and the
closing open conjecture from Sections 1–2 of `arXiv:2102.10460v1` (compiled `main.tex`, stopping at
`\end{document}`). All paper-specific declarations reside in `namespace Papers.arxiv_2102_10460`
and are re-exported by `Papers/arxiv-2102.10460.lean`:

1. **Potent and Square-Zero Elements and Lifting Lemmas (`Basic.lean`)** — Section 1 and Section 2
   (Lemma 2.1, Lemma 2.3, Lemma 2.4, Lemma 2.5, Proposition 2.10):
   - Definitions and algebraic APIs for $m$-potent elements (`IsMPotent`), potent elements
     (`IsPotent`), square-zero elements (`IsSquareZero`), and potent-plus-square-zero sums
     (`IsPotentAddSquareZero`), including finite indexed-product closure (`IsPotent.pi`,
     `isPotentAddSquareZero_pi_iff`).
   - Lemma 2.1: periodicity $A^{m-1} = I_n$ and $A^m = A$ ($m \ge 2$) for
     any invertible matrix $A \in \mathbb{M}_n(R)$ over a finite commutative ring
     (`exists_pow_eq_one_of_isUnit_matrix`, `exists_pow_eq_one_of_isUnit_matrix_fin`).
   - Lemma 2.3 and Lemma 2.4: lifting
     idempotents and von Neumann regular square-zero elements modulo nilpotent two-sided ideals in
     arbitrary rings (`exists_isIdempotentElem_mk_eq_of_isNilpotent`,
     `exists_isSquareZero_mk_eq_of_isVonNeumannRegularElem`).
   - Lemma 2.5: prime-exponent corner periodicity $P^{(k-1)p} = E$,
     $P^{(k-1)p+1} = P$, and invertibility of $P$ in the corner ring $ESE$ over finite commutative
     local rings with $M^2 = 0$ and $k \ge 2$ (`exists_prime_pow_mul_eq_idem_of_mem_maximalIdeal`,
     `exists_prime_pow_mul_eq_idem_of_finite`, `exists_prime_pow_mul_eq_idem_fin_of_finite`,
     together with counterexamples `not_exists_prime_pow_eq_of_tsze_rat` and
     `not_isUnit_compress_zero_zmod_two`; see `## Formalization Notes`).
   - Proposition 2.10: lifting potent elements modulo nilpotent two-sided
     ideals of index $n$ in finite rings (`exists_isPotent_mk_eq_of_pow_eq_bot`,
     `exists_isPotent_mk_eq_of_isNilpotent`).

2. **Finite-Field Primary Rational Canonical Form Decomposition (`FieldDecomposition.lean`)** —
   Section 2 (Proposition 2.2):
   - Von Neumann regularity of every square matrix over an arbitrary field
     (`isVonNeumannRegularElem_matrix_of_field`) and corner-unit / strong regularity properties of
     potent elements (`IsMPotent.isUnit_compress`, `IsMPotent.exists_commute_innerInverse`).
   - Proposition 2.2: via the primary rational canonical form over a finite
     field $\mathbb{F}$, every matrix $A \in \mathbb{M}_n(\mathbb{F})$ decomposes as $A = P + N$
     with $k \ge 2$, $N^2 = 0$, $P^k = P$, and idempotent $E = P^{k-1}$ satisfying
     $PE = EP = P$ and $EN = NE = N$ (`exists_potent_sqZero_decomp_of_finite_field`,
     `exists_potent_sqZero_decomp_fin_of_finite_field`).

3. **Main Theorem and Prime-Power Corollaries (`MainDecomposition.lean`)** — Section 2
   (Theorem 2.6, Corollary 2.7, and Corollary 2.11):
   - Theorem 2.6: every matrix $A \in \mathbb{M}_n(R)$ over a finite commutative
     ring $R$ whose Jacobson radical has square zero (`Ring.jacobson R ^ 2 = ⊥`) decomposes as
     $A = P + N$ with $P$ potent and $N$ nilpotent satisfying $N^2 = 0$, proved via local Peirce
     lifting (`isPotentAddSquareZero_matrix_of_isLocalRing`) and Artinian local-product
     decomposition (`exists_potent_add_sqZero_matrix_of_jacobson_sq_eq_bot`,
     `exists_potent_add_sqZero_of_jacobson_sq_eq_bot`).
   - Corollary 2.7: specialization to $\mathbb{M}_n(\mathbb{Z}_{p^2})$ for every
     $n \in \mathbb{N}$ and prime $p$ (`jacobson_sq_zmod_prime_sq_eq_bot`,
     `exists_potent_add_sqZero_zmod_prime_sq`).
   - Corollary 2.11 (`main.tex` lines 476–489): for every $n, r \in \mathbb{N}$ and prime $p$,
     every matrix $A \in \mathbb{M}_n(\mathbb{Z}_{p^r})$ decomposes as $A = P + N$ with $P$ potent
     and $N^2 \in \mathbb{M}_n(p^2 \mathbb{Z}_{p^r})$ (`exists_potent_add_sq_mem_span_prime_sq`,
     together with `span_prime_sq_matrix_zmod_prime_sq_eq_bot` at $r = 2$).

4. **Worked $\mathbb{M}_8(\mathbb{Z}_4)$ Example, Sharpness Exhibits, and Open Conjecture
   (`ExamplesAndSharpness.lean`)** — Section 2 (Example 2.8, Remark 2.9, and Conjecture):
   - Example 2.8: explicit Peirce decomposition of the parametric $8 \times 8$ family
     $\bar{A} + 2B \in \mathbb{M}_8(\mathbb{Z}_4)$ into a $43$-potent matrix and a square-zero
     matrix (`examplePotentPart_pow_43`, `isSquareZero_exampleSqZeroPart`,
     `isPotentAddSquareZero_exampleMatrix`), matching the displayed $8 \times 8$ matrices where the
     boxed perturbation entries sit at 1-indexed position $(4, 6)$ (`(3, 5)` in `Fin 8`; see
     `## Formalization Notes`).
   - Remark 2.9: sharpness counterexamples showing that neither
     $2 I_n \in \mathbb{M}_n(\mathbb{Z}_8)$ (`not_isPotentAddSquareZero_two_mul_one_zmod_eight`),
     nor $(x^2 + x + 1 + I) I_n \in \mathbb{M}_n(\mathbb{Z}_4[x]/((x^2 + x + 1)^3))$ over the
     characteristic-$4$ finite commutative ring `CharFourCubeZeroRing`
     (`charP_charFourCubeZeroRing`, `ringJacobson_sq_ne_bot_charFourCubeZeroRing`,
     `not_isPotentAddSquareZero_scalar_charFourCubeZeroRing`), nor (for any prime $p$)
     $(x + (x^3)) I_n \in \mathbb{M}_n(\mathbb{Z}_{p^2}[x]/(x^3))$ over the characteristic-$p^2$
     finite commutative ring `PrimeSqCubeZeroRing p`
     (`exists_finite_commRing_charP_prime_sq_not_isPotentAddSquareZero`) admits a
     potent-plus-square-zero decomposition for any $n \ge 1$.
   - Closing Conjecture (`PotentNilpotentBoundConjecture`): statement as a `Prop` predicate that
     for all $m, n \ge 2$ and primes $p$, every matrix in $\mathbb{M}_n(\mathbb{Z}_{p^m})$ is a
     sum of a potent matrix and a nilpotent matrix of order at most $m$
     (`IsPotentAddNilpotentOrderLE`), settled at $m = 2$ (`potentNilpotentBoundConjecture_two`)
     and shown sharp at $(m, p) = (3, 2)$ (`sharpness_potentNilpotentBound_three_two`).

## Section-to-Module Mapping

| Paper section / item | Lean module |
| :--- | :--- |
| Section 1 (definitions) & Section 2 (Lemma 2.1, Lemma 2.3, Lemma 2.4, Lemma 2.5, Proposition 2.10) | `Papers/arxiv-2102.10460/Basic.lean` |
| Section 2 (Proposition 2.2, primary rational canonical form over finite fields) | `Papers/arxiv-2102.10460/FieldDecomposition.lean` |
| Section 2 (Theorem 2.6, Corollary 2.7, prime-power $\mathbb{Z}_{p^r}$ corollary) | `Papers/arxiv-2102.10460/MainDecomposition.lean` |
| Section 2 (Example 2.8, Remark 2.9, closing Conjecture) | `Papers/arxiv-2102.10460/ExamplesAndSharpness.lean` |
| Paper umbrella re-export | `Papers/arxiv-2102.10460.lean` |

## Formalization Notes

### Lemma 2.5 (`main.tex:213-219`, `arXiv:2102.10460v1`)

The compiled statement of Lemma 2.5 (`main.tex:213-214`) is formulated for a unital commutative
local ring $R$ with unique maximal ideal $M$ satisfying $M^2 = 0$, $S = \mathbb{M}_n(R)$, an
idempotent $E \in S$, $P = EPE$, and $k \in \mathbb{N}$ such that
$\overline{P}^{k-1} = \overline{E} \in S / \mathrm{rad}(S)$, concluding that there exists a prime
$p > 1$ with $P^{(k-1)p} = E$, $P^{(k-1)p+1} = P$, and $P$ invertible in $ESE$. Two side conditions
used in the argument (`main.tex:217`) need to be stated explicitly for the lemma to hold:

1. **Positive residue characteristic / finiteness of $R$**: Line 217 uses that $R/M$ is a finite
   field of prime characteristic $p$ so that $p \cdot 1 \in M$ and $pM \subseteq M^2 = 0$. Without
   a finiteness or positive-residue-characteristic hypothesis, the conclusion fails over the
   characteristic-zero dual numbers $R = \mathbb{Q}[\varepsilon]/(\varepsilon^2)$
   (`TrivSqZeroExt ℚ ℚ`), where $M = (\varepsilon)$ satisfies $M^2 = 0$, $n = 1$, $E = 1$,
   $P = 1 + \varepsilon$, and $k = 2$ satisfy all stated hypotheses while
   $P^{(2-1)p} = 1 + p\varepsilon \neq 1 = E$ for every prime $p$. Formalized as the standard-axiom
   counterexample `Papers.arxiv_2102_10460.not_exists_prime_pow_eq_of_tsze_rat` in
   `Papers/arxiv-2102.10460/Basic.lean` (using `isLocalRing_trivSqZeroExt_rat` and
   `maximalIdeal_sq_trivSqZeroExt_rat`).
2. **Exponent condition $k \ge 2$ for corner invertibility**: When $k = 1$, $\overline{P}^{1-1} =
   \overline{1}$ holds trivially; taking $R = \mathbb{F}_2$ (`ZMod 2`), $n = 1$, $E = 1$, $P = 0$,
   and $k = 1$ satisfies $M^2 = 0$, $E^2 = E$, $P = EPE$, and $\overline{P}^{1-1} = \overline{E}$,
   yet $P = 0$ is not invertible in $ESE \cong \mathbb{F}_2$. Formalized as the standard-axiom
   counterexample `Papers.arxiv_2102_10460.not_isUnit_compress_zero_zmod_two` in
   `Papers/arxiv-2102.10460/Basic.lean`.

**Sharp repaired formalizations** (`Papers/arxiv-2102.10460/Basic.lean`):
- `Papers.arxiv_2102_10460.exists_prime_pow_mul_eq_idem_of_mem_maximalIdeal` (assuming $2 \le k$
  and a prime $p$ with $(p : R) \in M$, without requiring $R$ to be finite);
- `Papers.arxiv_2102_10460.exists_prime_pow_mul_eq_idem_of_finite` and
  `Papers.arxiv_2102_10460.exists_prime_pow_mul_eq_idem_fin_of_finite` (assuming `[Finite R]`
  and $2 \le k$).

All downstream applications in Theorem 2.6 invoke Lemma 2.5 on finite local
summands of a finite commutative ring with $k \ge 2$ supplied by Proposition 2.2,
so Theorem 2.6, Corollary 2.7, and Corollary 2.11 hold without modification.

### Example 2.8 (`main.tex:264-425`, `arXiv:2102.10460v1`)

In Example 2.8, the inline subscripts $e_{4,7}$ (`main.tex:319, 333, 335`) refer to the boxed
perturbation entries $1$ and $3$ in the displayed $8 \times 8$ matrices (`main.tex:311, 325, 368, 398`),
which sit at 1-indexed position $(4, 6)$ (the top-right entry of the second $3 \times 3$ diagonal
block, `(3, 5)` in `Fin 8`). Using `(3, 5)` in `exampleHatP` and `exampleHatN` yields
$\hat{P}^{42} = E$, $P^{43} = P$, and $N^2 = 0$ for all $B \in \mathbb{M}_8(\mathbb{Z}_4)$.
