# Formalization of `arXiv:2102.08379v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bhawesh Mishra, *Polynomials Consisting of Quadratic Factors with Roots
Modulo Any Positive Integer* (`arXiv:2102.08379v1`, *The American Mathematical Monthly* 129(2),
2022, 178–182).

## Formalization Notes

Statement discrepancies and formalization notes for Bhawesh Mishra, *Polynomials Consisting of
Quadratic Factors with Roots Modulo Any Positive Integer*, `arXiv:2102.08379v1` (compiled source:
`Intersective_2.tex`), relative to the paper's stated assumptions.

### 1. Missing Congruence-Modulo-8 Condition in Corollary 1 (`Intersective_2.tex:169-175`)

- **Compiled statement**: Corollary 1 states that for distinct odd primes $p$ and $q$, the
  polynomial $f(x) = (x^2 - p)(x^2 - q)(x^2 - pq)$ has roots modulo every positive integer if and
  only if $\left(\frac{p}{q}\right) = \left(\frac{q}{p}\right) = +1$. In the proof
  (`Intersective_2.tex:174`), it is asserted that "one of $p$ or $q$ or $pq$ has to be of the form
  $(8m + 1)$ for $0 \neq m \in \mathbb{Z}$."
- **Note**: When one prime is $\equiv 5 \pmod 8$ and the other is $\equiv 3$
  or $7 \pmod 8$, one can still have $\left(\frac{p}{q}\right) = \left(\frac{q}{p}\right) = +1$
  while none of $p$, $q$, or $pq$ is $\equiv 1 \pmod 8$. By Theorem 1 (Condition 2), such a
  polynomial fails to have roots modulo sufficiently high powers of $2$ (already failing modulo
  $32$).
- **Compiling counterexample**: `Papers.arxiv_2102_08379.corollary1_counterexample_three_thirteen`
  and `Papers.arxiv_2102_08379.corollary1_literal_counterexample` (`Corollaries.lean`) exhibit
  $p = 3$ and $q = 13$: both are distinct odd primes with
  $\left(\frac{3}{13}\right) = \left(\frac{13}{3}\right) = +1$, yet
  $(x^2 - 3)(x^2 - 13)(x^2 - 39) \equiv 0 \pmod{32}$ has no integer solution.
- **Formalization**: `Papers.arxiv_2102_08379.corollary1` (and `corollary1_iff_mod_eight`)
  establishes the full equivalence by restoring Condition 2 of Theorem 1: at least one of $p$,
  $q$, or $pq$ is of the form $8m + 1$ with $m \neq 0$ (equivalently,
  $p \equiv 1 \pmod 8 \lor q \equiv 1 \pmod 8 \lor pq \equiv 1 \pmod 8$). Note that under the
  additional hypothesis $p \equiv q \equiv 1 \pmod 4$ considered immediately afterwards in
  `Intersective_2.tex:177` (and formalized in
  `Papers.arxiv_2102_08379.corollary1_mod_four_eq_one`), this modulo-$8$ condition holds
  automatically.

### 2. Omitted Distinctness Assumption $c \neq d$ in Corollary 2 (`Intersective_2.tex:179-192`)

- **Compiled statement**: Corollary 2 states "Let $c$ and $d$ be two square-free integers not
  equal to $1$, $c_1 = \frac{c}{\gcd(c,d)}$, and $d_1 = \frac{d}{\gcd(c,d)}$", and its proof
  (`Intersective_2.tex:191`) applies Theorem 1 to $a_1 = c$, $a_2 = d$, and $a_3 = c_1 d_1$.
- **Note**: Without the distinctness assumption $c \neq d$, setting $c = d$
  yields $c_1 d_1 = 1$, which violates Theorem 1's standing hypotheses that the $a_i$ are distinct
  and none equals $1$, and makes the literal equivalence fail.
- **Compiling counterexample**: `Papers.arxiv_2102_08379.corollary2_equal_counterexample`
  (`Corollaries.lean`) verifies at $c = d = 3$ that $3$ is square-free and $\neq 1$, and
  $(x^2 - 3)^2(x^2 - 1)$ has roots modulo every positive integer (via $x = 1$), whereas none of
  $3$, $3$, or $c_1 d_1 = 1$ has the form $8m + 1$ with $m \neq 0$.
- **Formalization**: `Papers.arxiv_2102_08379.corollary2` adds the distinctness hypothesis
  `c ≠ d`, from which `Squarefree (c₁ * d₁)` and `c₁ * d₁ ≠ 1` follow and Theorem 1 applies
  cleanly.

## Source & Attribution

- **Title**: *Polynomials Consisting of Quadratic Factors with Roots Modulo Any Positive Integer*
- **Author(s)**: Bhawesh Mishra
- **Copyright**: Copyright © 2021 Bhawesh Mishra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.08379 (`arXiv:2102.08379v1`); DOI:
  https://doi.org/10.1080/00029890.2022.2005408; The American Mathematical Monthly. 2022. 129(2).
  178-182
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, main characterization theorems, corollaries, concrete
examples, and formalization notes counterexamples in this formalization are proved completely without `sorry`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom
axioms or external conjectures.

Notes on statement precision relative to `arXiv:2102.08379v1` (`Intersective_2.tex`):

- **Theorem 1** (`theorem1`): slightly generalized relative to the paper's prose by omitting the
  redundant hypothesis that the entries `a i` are pairwise distinct (neither necessity nor
  sufficiency uses distinctness once each `a i` is square-free and `≠ 1`; the intended-domain
  witness `theorem1_nonvacuous` additionally verifies `Function.Injective a`).
- **Lemma 3** (`lemma3_prod_not_solvable_pow_mul`): includes `0 < n`, matching the positive-integer
  convention (`ℕ = ℤ_{≥ 1}`) used in the paper's proof.
- **Corollaries 1 and 2**: see `## Formalization Notes` for two statement discrepancies in Section 5
  (the missing `8 * m + 1` condition in Corollary 1, witnessed at `p = 3, q = 13`, and the omitted
  `c ≠ d` assumption in Corollary 2, witnessed at `c = d = 3`) together with their compiling
  counterexamples and sharp amended formulations.

## Module Map

### Paper Modules (`Papers/arxiv-2102.08379/`)

- [Papers/arxiv-2102.08379.lean](Papers/arxiv_2102_08379/): top-level import umbrella for the
  formalization (`Papers.arxiv_2102_08379`).
- [Defs.lean](Papers/arxiv_2102_08379/Defs.lean): `quadFactorPoly`, `HasRootModPos`, `HasRationalRoot`,
  `Theorem1ConditionOne`, `Theorem1ConditionTwo`, and `no_rational_root_of_squarefree_ne_one`.
- [Lemmas.lean](Papers/arxiv_2102_08379/Lemmas.lean): CRT prime-power reduction (`hasRootModPos_iff_prime_pow`), Section 2
  quadratic-residue criteria modulo odd prime powers and `2^e`, and Section 3 Lemmas 1–3.
- [MainTheorem.lean](Papers/arxiv_2102_08379/MainTheorem.lean): `theorem1_necessity`, `theorem1_sufficiency`, `theorem1`,
  `theorem1_no_rational_root`, and joint non-vacuity witness `theorem1_nonvacuous`.
- [Corollaries.lean](Papers/arxiv_2102_08379/Corollaries.lean): `corollary1_counterexample_three_thirteen`,
  `corollary1_literal_counterexample`, repaired `corollary1` and `corollary1_iff_mod_eight`,
  `corollary1_mod_four_eq_one`, `corollary2_equal_counterexample`, repaired `corollary2`, and
  Section 5 Examples 1–3 (`example1_roots_and_no_rational_root`,
  `example2_roots_and_no_rational_root`, `example3_roots_and_no_rational_root`).
- `## Formalization Notes`: detailed documentation of the statement discrepancies and repairs.

### Reusable Mathematical Infrastructure (`PaperLib/`)

- [PrimePowerSquares.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/LegendreSymbol/PrimePowerSquares.lean):
  Hensel lifting for squares modulo odd prime powers, dyadic square characterizations modulo
  `2^e`, non-square criteria for square-free integers modulo `8` and `p^2`, CRT root reduction
  for integer polynomials, and prime-power valuation obstruction for polynomial products.
- [QuadraticCovering.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/LegendreSymbol/QuadraticCovering.lean):
  Filaseta–Richman characterization of finite sets of nonzero integers containing a quadratic
  residue modulo every prime not dividing their product, via `ZMod 2` linear algebra, quadratic
  reciprocity, Chinese Remainder Theorem, and Dirichlet's theorem on primes in arithmetic
  progressions.
