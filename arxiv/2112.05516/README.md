# Algebraic Properties of Subquasigroups and Construction of Cryptographically Suitable Finite Quasigroups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2112.05516` (`2021-12-10`), proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record six statement discrepancies identified while formalizing the compiled LaTeX source
`ConstructionOfCryptographicallySuitableQuasigroups.tex`
(`arXiv:2112.05516`, posted `2021-12-10`). Each item below is accompanied by a formal disproof on
a genuine mathematical carrier in `Papers/arxiv-2112.05516/Errata.lean`.

### 1. Properness Hypothesis in Wall's Cardinality Bound (Proposition 3.2)

- **Source location**: Section 3, Proposition 3.2 (lines 365–367):
  *"Let $W$ be a subquasigroup in $Q$. Then $|W| \le \frac{|Q|}{2}$."*
- **Note**: The statement omits the properness hypothesis $W \neq Q$ (`W ≠ ⊤`). For any
  nonempty finite quasigroup $Q$, the full quasigroup $W = Q$ is itself a subquasigroup with
  $|W| = |Q| > |Q| / 2$.
- **Formalization & Counterexample**:
  - Amended statements: `Papers.arxiv_2112_05516.wall_bound_two_mul` and
    `Papers.arxiv_2112_05516.wall_bound_ncard_le_half` in
    `Papers/arxiv-2112.05516/Subquasigroups.lean` (requiring `W ≠ ⊤`).
  - Counterexample: `Papers.arxiv_2112_05516.wall_bound_false_without_proper` in
    `Papers/arxiv-2112.05516/Errata.lean`, evaluating `W = ⊤` on `Quasigroup.SimpleQuasigroup4`.

### 2. Nonempty-Run Completeness of Algorithm 1

- **Source location**: Section 3, lines 439 and Algorithm 1 (lines
  539–580), which describes the procedure as finding *"all possible proper subquasigroups of a
  given quasigroup"*.
- **Note**: When Algorithm 1 returns $\mathcal{L} = \emptyset$, $Q$ indeed has no nonempty
  proper subquasigroups (proved in
  `Papers.arxiv_2112_05516.no_proper_subquasigroup_of_findSubquasigroupsAlgo_eq_empty`). However,
  when $\mathcal{L} \neq \emptyset$, the inner loop inserts every element $j \in S$ into $\Sigma$
  while restricting candidate orbits to subsets of $S$ (excluding earlier elements of $\Sigma'$).
  Consequently, a proper subquasigroup $W$ whose elements enter $\Sigma$ during disjoint inner
  scans (for example, one element $x$ entering $\Sigma$ from an earlier block $S_1$ and another
  element $y$ entering $\Sigma$ from a later block $S_2$, with neither block containing both $x$
  and $y$) is never visited in the outer loop and cannot be recovered in any inner loop.
- **Formalization & Counterexample**:
  - Empty-output soundness and candidate soundness:
    `Papers.arxiv_2112_05516.mem_findSubquasigroupsAlgo_isSubquasigroup` and
    `Papers.arxiv_2112_05516.no_proper_subquasigroup_of_findSubquasigroupsAlgo_eq_empty` in
    `Papers/arxiv-2112.05516/Subquasigroups.lean`.
  - Counterexample: `Papers.arxiv_2112_05516.findSubquasigroupsAlgo_incomplete_order8` in
    `Papers/arxiv-2112.05516/Errata.lean` constructs the order-$8$ quasigroup
    `Papers.arxiv_2112_05516.algoIncompleteQuasigroup8` on `Fin 8` (blockwise shifted addition
    `(x + y + 1) mod 4`), for which `findSubquasigroupsAlgo` returns a nonempty collection
    containing `{0, 1, 2, 3}` while omitting the proper subquasigroup `{3, 7}` (since `3` enters
    $\Sigma$ during $i = 0$'s inner scan on $S = \{1, 2, 3\}$ and `7` enters $\Sigma$ during
    $i = 4$'s inner scan on $S = \{5, 6, 7\}$).

### 3. Non-Latin-Square Table in Section 3 Order-5 Diagonal Example (Example 2)

- **Source location**: Section 3, Example 2 (lines 595–615).
- **Note**: In the displayed $5 \times 5$ multiplication table on $\{1, 2, 3, 4, 5\}$,
  column $4$ contains two occurrences of $2$ (in rows $2$ and $3$) and column $5$ contains two
  occurrences of $1$ (in rows $2$ and $5$), so the table is not a Latin square and does not define
  a quasigroup.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2112_05516.section3_order5_table_not_quasigroup` in
    `Papers/arxiv-2112.05516/Errata.lean` proves that columns $3$ and $4$ (`0`-indexed) of
    `section3Order5Table` fail injectivity and that no `Quasigroup (Fin 5)` instance realizes the
    table.

### 4. Sufficiency Hypothesis in Theorem 4.2

- **Source location**: Section 4, Theorem 4.2 (lines 711–715 and proof
  lines 792–802): *"The quasigroup $(Q, *)$ from (5) is affine if and only if
  $m d^{-1} \in \{1, p, \dots, p^{r-1}\} \bmod (q - 1)$"*.
- **Note**: In the proof of sufficiency (lines 797–801), the map $\pi(x) = x^d$ is a
  quasigroup isomorphism onto $x \ast' y = \alpha x^{p^l} + \beta y + c$ rather than an additive
  automorphism of $(\mathbb{F}_q, +)$ when $d$ is not itself congruent to a power of $p$ modulo
  $q - 1$. In fact, $(Q, *)$ is affine if and only if *both* $m$ and $d$ are congruent to powers of
  $p$ modulo $q - 1$; hence $m d^{-1} \equiv p^l \pmod{q - 1}$ is necessary in general and
  sufficient when $d$ is a power of $p$ modulo $q - 1$ (in particular when $d = 1$).
- **Formalization & Counterexample**:
  - Amended statements: `Papers.arxiv_2112_05516.PowerMulQ.isTQuasigroup_imp_pow_p_mul`,
    `Papers.arxiv_2112_05516.PowerMulQ.isTQuasigroup_iff`,
    `Papers.arxiv_2112_05516.PowerMulQ.isTQuasigroup_iff_of_d_pow_p`, and
    `Papers.arxiv_2112_05516.PowerMulQ.isTQuasigroup_iff_of_d_eq_one` in
    `Papers/arxiv-2112.05516/FiniteFieldConstruction.lean`.
  - Counterexample: `Papers.arxiv_2112_05516.sqpc4_sufficiency_counterexample` in
    `Papers/arxiv-2112.05516/Errata.lean` shows that over $\mathbb{F}_5 = \mathbb{Z}/5\mathbb{Z}$
    ($p = 5, r = 1$), $m = d = 3$ satisfies $\gcd(m, 4) = \gcd(d, 4) = 1$ and
    $m \equiv d \cdot 5^0 \pmod 4$, yet `PowerMulQ (ZMod 5) 1 2 1 3 3` is not a T-quasigroup.

### 5. Exponent Condition $d = 1$ in Theorems 4.3 and 4.5 and Lemma 4.7

- **Source location**: Section 4, Theorems 4.3 (lines 811–824) and 4.5 (lines 830–896), and
  Lemma 4.7 / Equation (8) (lines 859–881), stated for general coprime exponents $0 < m, d < q - 1$
  whenever $\beta$ generates $\mathbb{F}_q^*$.
- **Note**:
  1. In Theorem 4.3, $f(y) = \beta y^d$ need not act transitively on $\mathbb{F}_q^*$
     when $d > 1$, and $(Q, *)$ need not be simple.
  2. In Lemma 4.7 (lines 866–867), the identity $L_x^*(y) = L_{x^d}^{\odot}(y^d)$ does not
     iterate as $(L_x^*)^k(y) = (L_{x^d}^{\odot})^k(y^d)$ when $d > 1$, so neither (8) nor
     two-generation (Theorem 4.5) holds for general $d > 1$.
  All three statements hold for $d = 1$ (used in Corollary 4.8 and Algorithm 3), and simplicity
  holds whenever $y \mapsto \beta y^d$ acts transitively on $\mathbb{F}_q^*$.
- **Formalization & Counterexample**:
  - Amended statements: `Papers.arxiv_2112_05516.PowerMulQ.isSimple_of_pow_transitive` and
    `Papers.arxiv_2112_05516.PowerMulQ.isSimple_of_d_eq_one` in
    `Papers/arxiv-2112.05516/FiniteFieldConstruction.lean`, together with
    `Papers.arxiv_2112_05516.PowerMulQ.subquasigroup_mem_eq_zero_of_ne_top` and
    `Papers.arxiv_2112_05516.PowerMulQ.subquasigroupClosure_pair_eq_top` in
    `Papers/arxiv-2112.05516/CryptoConstruction.lean`.
  - Counterexample: `Papers.arxiv_2112_05516.powerMulQ_d_gt_one_counterexample` in
    `Papers/arxiv-2112.05516/Errata.lean` constructs `PowerMulQ F4 F4.a F4.a 1 2 2` over
    $\mathbb{F}_4$ ($x * y = a x^2 + a y^2 + 1$), where $\beta = a$ generates $\mathbb{F}_4^*$ and
    $m = d = 2$ are coprime to $3$, yet $\{1, a\}$ is a proper subquasigroup of order $2$ (so the
    quasigroup is neither simple nor $2$-generated) and (8) fails at $(x, y) = (1, a)$.

### 6. Left-Circulant Matrix First Row in Section 4, Example 5

- **Source location**: Section 4, Example 5 (lines 1009–1039), for
  $c = a^2$, $m = 5$, and $\beta = a$ over $\mathbb{F}_{2^3}$.
- **Note**: For $m = 5$ and $c / (1 - \beta) = a^2 / (1 - a) = a^2 + 1$, the trinomial
  $X^5 - X + (a^2 + 1)$ has coefficient vector $(a^2 + 1, 1, 0, 0, 0, 1, 0)$ (with $1$ in the
  $X^5$ position, index $5$). The displayed matrix on lines 1029–1037 prints
  $(a^2 + 1, 1, 0, 1, 0, 0, 0)$ (repeating the $m = 3$ pattern from Example 4). Both matrices have
  rank $6$, and the unique root in $\mathbb{F}_8$ is indeed $a$ (whereas $X^3 - X + a^2 + 1$ has
  root $a^2 + a + 1$).
- **Formalization & Counterexample**:
  - `Papers.arxiv_2112_05516.exConst2_properties` in
    `Papers/arxiv-2112.05516/CryptoConstruction.lean` and
    `Papers.arxiv_2112_05516.exConst2_matrix_row0_discrepancy` in
    `Papers/arxiv-2112.05516/Errata.lean` verify the exact $8 \times 8$ multiplication table, the
    true first row `(a ^ 2 + 1, 1, 0, 0, 0, 1, 0)`, the rank $6$, and the unique nonempty proper
    subquasigroup `{⟨a⟩}`.

## Source & Attribution

- **Title**: *Algebraic Properties of Subquasigroups and Construction of Cryptographically Suitable Finite Quasigroups*
- **Author(s)**: V. A. Artamonov, Sucheta Chakrabarti, Sharwan K. Tiwari, V. T. Markov
- **Copyright**: Copyright © 2021 V. A. Artamonov, Sucheta Chakrabarti, Sharwan K. Tiwari, V. T. Markov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.05516v1 (`arXiv:2112.05516v1`, posted `2021-12-10`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2112_05516` and are exported by
`Papers/arxiv-2112.05516.lean`:

- **`Papers/arxiv-2112.05516/Preliminaries.lean`** (Section 2):
  Equational variety identities (`IsQuasigroupIdentities`), Latin square representation, isotopies
  (`IsIsotope` and equivalence with `Quasigroup.Isotopism`), multiplication and inner multiplication
  groups (`multGroup`, `innerMultGroup`), affine finite quasigroups (`IsAffineQuasigroup`),
  congruence lattice isomorphism (`quasigroupCongruenceOrderIso`), and the Artamonov /
  Hagemann–Herrmann polynomial completeness theorem
  (`isPolynomiallyComplete_iff_isSimple_and_not_isTQuasigroup`).
- **`Papers/arxiv-2112.05516/Subquasigroups.lean`** (Section 3):
  Finite multiplicative closure (`subquasigroup_of_finite_mul_mem`, Proposition 3.1), block Latin
  square decomposition (Equation (4)), Wall's bound for proper subquasigroups
  (`wall_bound_two_mul`, `wall_bound_ncard_le_half`, Proposition 3.2), order-$4$ simplicity
  characterization (`order_four_exists_subquasigroup_iff_not_isSimple`, Proposition 3.3),
  orbit-union recognition (`isSubquasigroup_iff_forall_union_orbits`, Theorem 3.4), concrete
  order-$8$ example (`Example1Q`, Example 1), orbit-based search algorithm
  (`findSubquasigroupsAlgo`, Algorithm 1) and empty-output soundness
  (`no_proper_subquasigroup_of_findSubquasigroupsAlgo_eq_empty`), diagonal-square stabilization
  criterion (`no_proper_subquasigroup_iff_diagSq_gen`, `Example3Order8`), and single-element
  subquasigroup closure (`genSubquasigroupAlgo`, Algorithm 2).
- **`Papers/arxiv-2112.05516/FiniteFieldConstruction.lean`** (Section 4, Part 1):
  Finite-field power-affine quasigroups `PowerMulQ K α β c m d` (Equation (5)), isotopy to
  `(m = 1, d = 1)` (`PowerMulQ.isotopic_one_one`, `PowerMulQ.isTQuasigroup_one_one`), sharp
  affine characterization (`PowerMulQ.isTQuasigroup_iff`, `PowerMulQ.isTQuasigroup_iff_of_d_eq_one`,
  Theorem 4.2), $2$-transitivity and simplicity (`PowerMulQ.isSimple_of_pow_transitive`,
  `PowerMulQ.isSimple_of_d_eq_one`, Theorem 4.3), and unconditional simplicity/polynomial
  completeness (`PowerMulQ.isSimple_of_not_pow_p_mul`, `PowerMulQ.isPolynomiallyComplete`,
  `PowerMulQ.isPolynomiallyComplete_of_d_eq_one`, Corollary 4.4, plus the non-transitive
  witness `PowerMulQ.zmod7_non_transitive_isSimple_and_isPolynomiallyComplete`).
- **`Papers/arxiv-2112.05516/CryptoConstruction.lean`** (Section 4, Part 2):
  Two-generation for `d = 1` (`PowerMulQ.leftMulPerm_pow_val`,
  `PowerMulQ.subquasigroup_mem_eq_zero_of_ne_top`,
  `PowerMulQ.subquasigroupClosure_pair_eq_top`, Theorem 4.5, Lemma 4.6, Lemma 4.7),
  existence of subquasigroup-free polynomially complete quasigroups
  (`PowerMulQ.exists_crypto_constant_complete`, Corollary 4.8), König–Radoš rank criterion
  (`PowerMulQ.card_roots_eq_sub_rank_leftCirculant`,
  `PowerMulQ.no_nonempty_proper_subquasigroup_iff_rank_eq`,
  `PowerMulQ.card_proper_subquasigroup_eq_sub_rank_leftCirculant`), construction algorithm
  (`findCryptoConstant`, `findCryptoConstant_isSome`, `findCryptoConstant_spec`, Algorithm 3),
  full multiplication-table and rank verifications over $\mathbb{F}_8$ (`F8`, `exConst1Q`,
  `exConst2Q`, Examples 4 and 5), isotopy invariance across `(c, m)` (`isotopic_varying_c_m`),
  Kepka's isotopy theorem (`kepka_isotopic_no_proper_subquasigroup`), and the exact $|K|^2$ count of
  associative triples (`PowerMulQ.card_associative_triples`).
- **`Papers/arxiv-2112.05516/Errata.lean`**:
  Formal disproofs on genuine carriers for the six compiled-source discrepancies cataloged in
  `## Formalization Notes`.

### Supporting Reusable Library Modules

General algebraic, universal-algebraic, and linear-algebraic foundations extracted for reuse:

- `PaperLib/Algebra/Loop/Subquasigroup.lean`: subquasigroup lattices, finite multiplicative
  closure, Wall's bound, multiplication groups, Latin square isotopy, congruences, Phillips–Smith
  two-transitivity simplicity, and order-$4$ simplicity characterization.
- `PaperLib/Algebra/Loop/KepkaIsotopy.lean`: Kepka's isotopy theorem for countable quasigroups
  of order at least $3$ and the $3$-element witness `Quasigroup.KepkaFin3`.
- `PaperLib/Algebra/Universal/MaltsevCompleteness.lean`: $n$-ary polynomial operations,
  Herrmann's completeness theorem for finite simple non-abelian Mal'cev algebras, equivalence of
  abelianness and T-quasigroups, and Artamonov / Hagemann–Herrmann polynomial completeness.
- `PaperLib/LinearAlgebra/Matrix/KoenigRados.lean`: left-circulant matrices, modular polynomial
  coefficient folding modulo $X^n - 1$, and the König–Radoš finite-field root-counting theorem.

## Verification Scope

All theorems in `Papers.arxiv_2112_05516` and the supporting `PaperLib` modules are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.
Where the compiled source omits a required hypothesis (`W ≠ ⊤` in Wall's bound, `d` being a power
of `p` mod `q - 1` in Theorem 4.2, or `d = 1` / transitivity of $y \mapsto \beta y^d$ in
Theorem 4.3, Lemma 4.7, or Theorem 4.5), the main formalization proves
the amended theorems and `Papers/arxiv-2112.05516/Errata.lean` establishes formal counterexamples to
the unmodified statements; see `## Formalization Notes`.
