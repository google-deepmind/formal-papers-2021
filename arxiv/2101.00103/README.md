# On the Structure of the Generalized Group of Units (`arXiv:2101.00103v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Structure of the Generalized Group of Units* by Therrar Kadri and
Mohammad El-Hindi (`arXiv:2101.00103v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Therrar Kadri and
Mohammad El-Hindi, *On the Structure of the Generalized Group of Units* (`arXiv:2101.00103v1`,
`phk8.tex`, submitted December 31, 2020) in Lean 4. Routine standing conventions from the paper
(such as finite nonzero moduli `n ≥ 1`, positive prime-power exponents `α ≥ 1`, and positive
iteration depth `k ≥ 1`, together with the convention of El-Kassar–Chehade and Kadri–El-Hindi that
a boolean ring satisfies `1 ≠ 0` while `{0}` denotes the trivial ring) are formalized directly as
typeclasses or explicit bounds and are not listed as discrepancies below.

---

### 1. Typographical Modulus `ℤ_{p-2}` in Section 3, Corollary 2(2)

- **Source location**: `phk8.tex`, lines 727–730 (`arXiv:2101.00103v1`), Corollary 2,
  item 2.
- **Printed statement**: For an odd prime $p$ and $\alpha = k > 0$,
  $$U^k(\mathbb{Z}_{p^k}) \approx U^{k-1}(\mathbb{Z}_{p-1}) \times U^{k-2}(\mathbb{Z}_{p-2}) \times \cdots \times U(\mathbb{Z}_{p-1}) \times \mathbb{Z}_{p-1}.$$
- **Note**: Combining Theorem 7(2) with Lemma 5 (,
  $U^j(\mathbb{Z}_p) \approx U^{j-1}(\mathbb{Z}_{p-1})$) yields $U^{k-2}(\mathbb{Z}_{p-1})$ rather
  than $U^{k-2}(\mathbb{Z}_{p-2})$ in the second factor (matching how the authors themselves apply
  Corollary 2 in lines 791 and 877). At $p = 7$ and $\alpha = k = 3$, the ring
  $U^3(\mathbb{Z}_{7^3}) \cong \mathbb{Z}_2 \times \mathbb{Z}_6$ has cardinality $12$, whereas
  $U^2(\mathbb{Z}_6) \times U^1(\mathbb{Z}_5) \times \mathbb{Z}_6 \cong \{0\} \times \mathbb{Z}_4 \times \mathbb{Z}_6$
  has cardinality $24$.
- **Lean counterexample**:
  `Papers.arxiv_2101_00103.not_nonempty_generalizedUnits_three_zmod_seven_cubed_pred_two`
  (`Papers/arxiv_2101_00103/PrimePowerDecomposition.lean`).
- **Amended Lean theorems**:
  `Papers.arxiv_2101_00103.generalizedUnits_zmod_odd_prime_pow_pred_diag` and
  `Papers.arxiv_2101_00103.generalizedUnits_zmod_odd_prime_pow_pred_of_eq`
  (`Papers/arxiv_2101_00103/PrimePowerDecomposition.lean`).

---

### 2. Threshold `k ≥ 2` in Section 3, Corollaries 3 and 4 (`n = 5^α` and `n = 7^α`)

- **Source location**: `phk8.tex`, lines 743–758 (Corollary 3) and lines 817–833
  (Corollary 4) (`arXiv:2101.00103v1`).
- **Printed statements**:
  - For $n = 5^\alpha$: $U^k(\mathbb{Z}_{5^\alpha}) \approx \mathbb{Z}_2 \times \mathbb{Z}_4 \times \mathbb{Z}_{5^{\alpha-k}}$ if $\alpha > k$, and $\mathbb{Z}_2 \times \mathbb{Z}_4$ if $\alpha = k$.
  - For $n = 7^\alpha$: $U^k(\mathbb{Z}_{7^\alpha}) \approx \mathbb{Z}_2 \times \mathbb{Z}_6 \times \mathbb{Z}_{7^{\alpha-k}}$ if $\alpha > k$, and $\mathbb{Z}_2 \times \mathbb{Z}_6$ if $\alpha = k$.
- **Note**: In both proofs (`phk8.tex` lines 778, 790–796, and 866–880), the leading
  $\mathbb{Z}_2$ factor comes from $U^1(\mathbb{Z}_{p-1})$ inside the prefix
  $U^{k-1}(\mathbb{Z}_{p-1}) \times \cdots \times U^1(\mathbb{Z}_{p-1})$, which is nonempty only
  when $k \ge 2$. At $k = 1$ (with $\alpha \ge 1$), Lemma 1(3) gives
  $U^1(\mathbb{Z}_5) \cong \mathbb{Z}_4$ (cardinality $4 \ne 8$),
  $U^1(\mathbb{Z}_{5^2}) \cong \mathbb{Z}_4 \times \mathbb{Z}_5$ (cardinality $20 \ne 40$),
  $U^1(\mathbb{Z}_7) \cong \mathbb{Z}_6$ (cardinality $6 \ne 12$), and
  $U^1(\mathbb{Z}_{7^2}) \cong \mathbb{Z}_6 \times \mathbb{Z}_7$ (cardinality $42 \ne 84$).
  (Additionally, in the proof of Corollary 3 on line 807, the concluding inline expression for
  $\alpha < k - 1$ prints $\mathbb{Z}_2$ where the statement on line 754 has $\{0\}$.)
- **Lean counterexamples**:
  `Papers.arxiv_2101_00103.not_nonempty_generalizedUnits_one_zmod_five_ringEquiv_two_prod_four`,
  `Papers.arxiv_2101_00103.not_nonempty_generalizedUnits_one_zmod_five_sq_ringEquiv`,
  `Papers.arxiv_2101_00103.not_nonempty_generalizedUnits_one_zmod_seven_ringEquiv_two_prod_six`,
  and `Papers.arxiv_2101_00103.not_nonempty_generalizedUnits_one_zmod_seven_sq_ringEquiv`
  (`Papers/arxiv_2101_00103/PrimePowerDecomposition.lean`).
- **Amended Lean theorems**:
  `Papers.arxiv_2101_00103.generalizedUnits_zmod_five_pow_of_gt`,
  `Papers.arxiv_2101_00103.generalizedUnits_zmod_five_pow_diag`,
  `Papers.arxiv_2101_00103.generalizedUnits_zmod_seven_pow_of_gt`, and
  `Papers.arxiv_2101_00103.generalizedUnits_zmod_seven_pow_diag` (for $k \ge 2$), paired with the
  $k = 1$ evaluations `generalizedUnits_one_zmod_five_ringEquiv`,
  `generalizedUnits_one_zmod_five_pow_of_gt`, `generalizedUnits_one_zmod_seven_ringEquiv`, and
  `generalizedUnits_one_zmod_seven_pow_of_gt`
  (`Papers/arxiv_2101_00103/PrimePowerDecomposition.lean`).

---

### 3. Boolean/Trivial Guard on the `"Moreover"` Isomorphisms in Section 4, Theorems 9 and 11 (, )

- **Source location**: `phk8.tex`, lines 1023–1033 (Theorem 9, ) and lines
  1121–1127 (Theorem 11, ) (`arXiv:2101.00103v1`).
- **Printed statements**:
  - Theorem 9: *"Let $p$ be an odd prime different from $3$. Then
    $U^k(\mathbb{Z}_{p^\alpha})$ is boolean ring if and only if $\alpha < k$ and
    $U^{k-\alpha+1}(\mathbb{Z}_p)$ is a boolean ring. Moreover,
    $U^k(\mathbb{Z}_{p^\alpha}) \approx U^{k-\alpha+1}(\mathbb{Z}_p)$."*
  - Theorem 11: *"Let $p$ be an odd prime and let $k > 0, \alpha > 0$ and $t > 0$.
    Then $U^k(\mathbb{Z}_{p^\alpha})$ is a boolean ring if and only if
    $U^{k+t}(\mathbb{Z}_{p^{\alpha+t}})$ is boolean ring. Moreover,
    $U^k(\mathbb{Z}_{p^\alpha}) \approx U^{k+t}(\mathbb{Z}_{p^{\alpha+t}})$."*
- **Note**: Both equivalence statements hold unconditionally for all odd primes $p$ ($p \ne 3$
  in Theorem 9) and $\alpha \ge 1$. However, as reflected in their proofs (`phk8.tex` lines
  1036–1063 and 1130–1176), the concluding *"Moreover"* isomorphisms hold under the assumption that
  the generalized unit rings in question are boolean (or trivial), because that assumption forces
  the higher factors $U^{k-\alpha+2}(\mathbb{Z}_p), \dots, U^k(\mathbb{Z}_p)$ (respectively
  $U^{k+1}(\mathbb{Z}_p), \dots, U^{k+t}(\mathbb{Z}_p)$) to vanish. Without the boolean/trivial
  condition:
  - In Theorem 9, taking $p = 11 \ne 3$, $\alpha = 2$, and $k = 3$ ($\alpha < k$) gives
    $U^3(\mathbb{Z}_{11^2}) \cong U^3(\mathbb{Z}_{11}) \times U^2(\mathbb{Z}_{11}) \cong \mathbb{Z}_2 \times \mathbb{Z}_4$
    (cardinality $8$), whereas $U^{3-2+1}(\mathbb{Z}_{11}) = U^2(\mathbb{Z}_{11}) \cong \mathbb{Z}_4$
    has cardinality $4$.
  - In Theorem 11, taking $p = 5$, $k = 1$, $\alpha = 1$, and $t = 1$ gives
    $|U^1(\mathbb{Z}_5)| = 4 \ne 8 = |U^2(\mathbb{Z}_{5^2})|$; and taking $p = 11 \ne 3$, $k = 2$,
    $\alpha = 1 < k$, and $t = 1$ gives $|U^2(\mathbb{Z}_{11})| = 4 \ne 8 = |U^3(\mathbb{Z}_{11^2})|$.
    (Note that Corollary 5 on lines 1181–1195 still holds unconditionally for all odd primes $p$ and
    $\alpha \ge 1$, following from Theorem 11's boolean equivalence and Theorem 10's triviality
    criterion.)
- **Lean counterexamples**:
  `Papers.arxiv_2101_00103.not_nonempty_generalizedUnits_three_zmod_eleven_sq_ringEquiv_two`,
  `Papers.arxiv_2101_00103.not_nonempty_generalizedUnits_one_zmod_five_ringEquiv_two_sq`, and
  `Papers.arxiv_2101_00103.not_nonempty_generalizedUnits_two_zmod_eleven_ringEquiv_three_sq`
  (`Papers/arxiv_2101_00103/BooleanTrivial.lean`).
- **Amended Lean theorems**:
  Unconditional equivalences `isBooleanRing_generalizedUnits_zmod_odd_prime_pow_iff` and
  `isBooleanRing_generalizedUnits_zmod_odd_prime_pow_add_iff`, together with guarded isomorphisms
  `generalizedUnits_zmod_odd_prime_pow_ringEquiv_of_isBooleanRing`,
  `generalizedUnits_zmod_odd_prime_pow_ringEquiv_of_lt_of_isBooleanRing`,
  `generalizedUnits_zmod_odd_prime_pow_add_ringEquiv_of_isBooleanRing`, and
  `generalizedUnits_zmod_odd_prime_pow_add_ringEquiv_of_subsingleton`
  (`Papers/arxiv_2101_00103/BooleanTrivial.lean`).

---

### 4. Figure 1 Labels in Section 5 (`pt.eps` and `uk.eps`)

- **Source location**: `phk8.tex`, lines 1520–1536 (Figure 1, ,
  , ), together with the embedded graphics files `pt.eps`
  and `uk.eps`.
- **Printed diagrams**:
  - In `pt.eps` (*Pratt Tree of $269$*), node `67` has three children labeled `2`, `5` (with
    child `2`), and `11` (with children `2`, `5`, and grandchild `2` under `5`).
  - In `uk.eps` (*Decomposition of $U^k(\mathbb{Z}_{269^\alpha})$*), the root
    $U^k(\mathbb{Z}_{269^\alpha})$ branches directly to $U^{k-1}(\mathbb{Z}_{2^2})$ and
    $U^{k-1}(\mathbb{Z}_{67})$, and the bottom-right leaf under $U^{k-3}(\mathbb{Z}_5)$ is
    labeled $U^{k-4}(\mathbb{Z}_2)$.
- **Note**:
  - In `pt.eps`, because $67 - 1 = 66 = 2 \times 3 \times 11$ (as written in Step 2, `phk8.tex`
    line 1347, and shown as $U^{k-2}(\mathbb{Z}_3)$ in `uk.eps`), the middle child of `67` is `3`
    rather than `5` (`5` does not divide `66`).
  - In `uk.eps`, the direct single-step branch to $U^{k-1}(\mathbb{Z}_{2^2})$ and
    $U^{k-1}(\mathbb{Z}_{67})$ matches the $\alpha = 1$ ring $U^k(\mathbb{Z}_{269})$, whereas for
    $\alpha \ge 2$ additional factors arise from Theorem 7 / Corollary 2 (at $k = 3, \alpha = 2$,
    $|U^3(\mathbb{Z}_{269^2})| = 2640 \ne 20 = |U^2(\mathbb{Z}_{2^2}) \times U^2(\mathbb{Z}_{67})|$);
    furthermore, since $5 - 1 = 2^2$ (`phk8.tex` line 1481), the bottom-right leaf under
    $U^{k-3}(\mathbb{Z}_5)$ is $U^{k-4}(\mathbb{Z}_{2^2})$ rather than $U^{k-4}(\mathbb{Z}_2)$
    (at $k = 4$, $|U^1(\mathbb{Z}_5)| = 4 \ne 2 = |U^0(\mathbb{Z}_2)|$, and at $k = 5$,
    $|U^2(\mathbb{Z}_5)| = 2 \ne 1 = |U^1(\mathbb{Z}_2)|$).
- **Lean counterexamples**:
  `Papers.arxiv_2101_00103.not_five_dvd_67_sub_one_and_not_mem_levelPrimes_two`,
  `Papers.arxiv_2101_00103.not_nonempty_generalizedUnits_one_zmod_five_ringEquiv_zero_zmod_two`,
  `Papers.arxiv_2101_00103.not_nonempty_generalizedUnits_two_zmod_five_ringEquiv_one_zmod_two`, and
  `Papers.arxiv_2101_00103.not_nonempty_generalizedUnits_three_zmod_269_sq_step_one`
  (`Papers/arxiv_2101_00103/PrattTreeExample.lean`).
- **Amended Lean theorems**:
  `Papers.arxiv_2101_00103.prattTree_269_level_two`,
  `Papers.arxiv_2101_00103.generalizedUnits_zmod_five_step_ringEquiv`, and
  `Papers.arxiv_2101_00103.generalizedUnits_zmod_269_fig_tree_ringEquiv`
  (`Papers/arxiv_2101_00103/PrattTreeExample.lean`).

---

### Minor Exposition Notes

- **Section 2, lines 217–221 (`phk8.tex`)**: Following the cases $a \in \{2, 3\}$ and $p_i^{\alpha_i} = 3^1$,
  the prose notes *"Then $U(\mathbb{Z}_n)$ is a boolean, when $n = 2^2, 2^3, 2^2 \times 3$ or
  $2^3 \times 3$."* This condition is sufficient
  (`isBooleanRing_unitRing_zmod_of_mem_four_eight_twelve_twentyFour`); when $a \in \{0, 1\}$ and
  $3^1 \parallel n$, the moduli $n = 3$ and $n = 6$ also yield $U(\mathbb{Z}_n) \cong \mathbb{Z}_2$,
  giving the complete boolean modulus set $\{3, 4, 6, 8, 12, 24\}$ (`isBooleanRing_unitRing_zmod_iff`),
  which complements $\{1, 2\}$ among the divisors of $24$ in Theorem 3 (`phk8.tex` lines 306–309).

## Source & Attribution

- **Title**: *On the Structure of the Generalized Group of Units*
- **Author(s)**: Therrar Kadri, Mohammad El-Hindi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2101.00103 (`arXiv:2101.00103v1`, `arXiv:2101.00103`); arXiv math.GR (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $R$ be a finite commutative ring with identity. By the structure theorem for finite abelian
groups, the unit group $U(R) = R^\times$ is isomorphic to a finite product of cyclic residue groups
$\prod_i \mathbb{Z}_{n_i}$ ($n_i \ge 1$), endowing $U(R)$ with a commutative ring structure
(`UnitRing R`) that is uniquely determined up to ring isomorphism
(`zmod_pi_ringEquiv_of_addEquiv`). Iterating this construction defines the $k$-th generalized group
of units $U^k(R)$ (`GeneralizedUnits k R`), with $U^0(R) = R$ and $U^{k+1}(R) \cong U(U^k(R))$.

Every definition, lemma, proposition, theorem, corollary, worked example, and Figure 1 diagram in
Sections 1–5 of `arXiv:2101.00103v1` (`phk8.tex`, `uk.eps`, `pt.eps`) is formalized inside
`namespace Papers.arxiv_2101_00103` under standard Lean axioms, with zero additional axioms:

- **Statement and figure notes**: Three statement discrepancies in `phk8.tex` (a printed
  $\mathbb{Z}_{p-2}$ factor in Corollary 2(2), the $k \ge 2$ threshold in Corollaries 3 and 4, and
  the boolean/trivial guard on the concluding *"Moreover"* isomorphisms in Theorems 9 and 11) and
  the misprinted diagram labels in Figure 1 (`pt.eps` child `5` under `67`, and `uk.eps`
  bottom-right leaf $U^{k-4}(\mathbb{Z}_2)$ and $\alpha = 1$ branch) are documented in
  `## Formalization Notes` alongside compiling counterexamples and amended theorems.

## Section-to-Module Mapping

| Paper Section (`phk8.tex`) | Lean Module | Highlights |
|:--- |:--- |:--- |
| Sections 1 & 2 (`lines 64–342`) | `Papers/arxiv_2101_00103/Foundations.lean` | Ring transport (`exists_commRing_of_mulEquiv_multiplicative`), primary ring invariance (`zmod_pi_ringEquiv_of_addEquiv`), `UnitRing`, `GeneralizedUnits`, product/CRT splitting (`generalizedUnits_pi_of_ringEquiv`, `generalizedUnits_zmod_primeFactors_ringEquiv`), finite stabilization (`exists_isBooleanRing_and_subsingleton_succ_generalizedUnits`), prime-power `U(ℤ_n)` formulas, worked example `ZMod 338`, and `n ∣ 24` / `n ∣ 131040` triviality characterizations. |
| Section 3 (`lines 344–913`) | `Papers/arxiv_2101_00103/PrimePowerDecomposition.lean` | Dyadic shift laws and closed-form decomposition of $U^k(\mathbb{Z}_{2^\alpha})$, odd-prime shift $U^k(\mathbb{Z}_p) \cong U^{k-1}(\mathbb{Z}_{p-1})$, $t$-step and three-regime decompositions of $U^k(\mathbb{Z}_{p^\alpha})$, worked example $U^8(\mathbb{Z}_{47^6}) \cong \mathbb{Z}_2 \times \mathbb{Z}_4 \times \mathbb{Z}_2 \times \mathbb{Z}_5$, $\mathbb{Z}_{p-1}$ reduction, and explicit formulas for $3^\alpha$, $5^\alpha$, and $7^\alpha$. |
| Section 4 (`lines 915–1280`) | `Papers/arxiv_2101_00103/BooleanTrivial.lean` | Boolean and trivial criteria for $2^\alpha$ and $3^\alpha$, necessary bound $\alpha < k$ for odd primes, reductions to $U^{k-\alpha+1}(\mathbb{Z}_p)$, worked example $U^9(\mathbb{Z}_{23^6}) \cong \mathbb{Z}_2$, shift invariance under $(k, \alpha) \mapsto (k + t, \alpha + t)$, prime-exponent monotonicity, and divisor heredity for $m \mid n$. |
| Section 5 (`lines 1282–1332, 1490–1501`) | `Papers/arxiv_2101_00103/PrattTree.lean` | Pratt prime steps and chains (`IsPrattStep`, `IsPrattChain`), Lucas–Pratt primality over `(p - 1).primeFactors`, computable Lucas–Pratt tree `PrattTree` / `prattTree`, and general dyadic-and-cyclic decomposition of $U^k(\mathbb{Z}_n)$ over `prattPrimeSet n` with exact prime-support equivalence (`mem_prattPrimeSet_iff_exists_dvd_natCard_generalizedUnits`). |
| Section 5 (`lines 1333–1489`, Figure 1) | `Papers/arxiv_2101_00103/PrattTreeExample.lean` | Worked example $p = 269$ ($U^k(\mathbb{Z}_{269^\alpha})$), Figure 1 (`uk.eps` and `pt.eps`) tree decomposition, and Figure 1 formalization notes counterexamples. |
| Umbrella | `Papers/arxiv_2101_00103.lean` | Re-exports all five modules under `Papers.arxiv_2101_00103`. |
