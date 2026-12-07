# A Game of Primes (`arXiv:2111.01374v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raghavendra N. Bhat, *"A Game of Primes"* (`arXiv:2111.01374v5`). Note that Theorem 4.4(1) (`main.tex:264`) is negated by an `8 × 8` counterexample ([Formalization Notes](#formalization-notes)), while all sound definitions, theorems, repairs, and computational verifications are formalized below.

## Scope

All definitions, propositions, theorems, concrete grid computations, and formalization notes counterexamples in this formalization are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Unconditional results (standard Lean axioms)**:
  - Section 1 (Rules 1–11): GOPM and NGOPM grids, boustrophedon (`snakeIndex`) numbering, Moore 8-neighborhood, boundary and corner cells, single-day transition `step`, multi-day evolution `state`, and immortality.
  - Section 2: Complete evolution of the `3 × 3` NGOPM grid on Days `0–5`, preperiod `3`, minimal cycle period `2`, and immortality of all four corners.
  - Section 3: Axiom 3.1 (eventual periodicity within at most $2^{n^2}$ days, minimal cycle period `cyclePeriod`, preperiod `cyclePreperiod`, and `activeCycleLength`) and Axiom 3.2 (day-1 start condition `∃ c, 3 ≤ G.primeNeighborCount c`).
  - Section 4: Theorem 4.1 (`≤ 2` predecessors in `occurredStates`), Theorem 4.2 (even cycle length from `≥ 4` prime neighbors), Theorem 4.3 (immortality of corner cells with `≥ 1` prime neighbor), middle-column prime-quadruple characterization, verification of `IsPrimeQuadrupleCenter` and off-middle-column status for all 24 prime `(p, x)` entries in the Section 4 table, universal checkerboard parity (`Even ((ngopm n).val c) ↔ Odd (c.1.val + c.2.val)`), exact odd-prime PNT density (`2 / Real.log x`), cell-level Cramér day-1 excitation probability `4 p^3 (1 - p) + p^4` for Theorem 4.4(2), and adjusted formulations/counterexamples for Section 4 (`## Formalization Notes`).
  - Section 5: Trajectory and cycle invariance under prime-preserving substitutions (`state_eq_of_prime_iff`), equivalence of the `5 × 5` grids starting at `51, 261, 1281, 14541, 75981` with explicit Days `0–3`, and exact cycle lengths for `ngopm n` (`n ∈ {1, 2, 3, 4, 5, 7}`) proving non-monotonicity (`¬ Monotone` and `¬ Antitone`) of `activeCycleLength` and `cyclePeriod` for Conjecture 5.2 (larger empirical table values for `n ∈ {6, 8, 9, 10, 12, 17, 19}` are empirical outputs not kernel-evaluated).
  - Section 6: Modulo-7 solfège note assignment (`Do, Re, Mi, Fa, So, La, Ti`), fundamental frequencies (`240, 270, 288, 320, 360, 405, 432` Hz), residue examples `17 ↦ Fa` and `28 ↦ Do`, and the `Fa, Ti, La, Re, La` trajectory of `ngopm 3` settling into the `Re–La` period-`2` cycle for `t ≥ 3`.
- **Conditional results (explicit open-conjecture hypotheses)**:
  - Section 4: Infinitude of prime NGOPM dimensions with even cycle length (`infinite_even_cycleLength_prime_dim_of_dickson`, `infinite_even_cycleLength_of_primeKTuples`) is proved conditionally on explicit hypotheses `PrimeTuples.DicksonConjecture` and `PrimeTuples.PrimeKTuplesConjecture`.
  - Section 5: Conjecture 5.1 (`Conjecture5_1`) is formalized as a `Prop` definition and proved conditionally on `PrimeTuples.PrimeKTuplesConjecture` (`PrimeKTuplesConjecture.conjecture5_1`), together with fixed-`gap = 1` reproduction for `51..75` (`PrimeKTuplesConjecture.infinite_fiveByFive_fiftyOne_starts`).
- Section 7 (`Future work`) contains informal modeling remarks (spread of fake news and traffic flow) and no mathematical claims.

## Module Map

- [`Papers/arxiv_2111_01374.lean`](Papers/arxiv_2111_01374/) — Umbrella module re-exporting all submodules below.
- [`Papers/arxiv_2111_01374/Defs.lean`](Papers/arxiv_2111_01374/Defs.lean) — Core GOPM/NGOPM definitions, boustrophedon indexing, Moore neighborhoods, boundary/corner predicates, transition rule, and immortality (Section 1).
- [`Papers/arxiv_2111_01374/Dynamics.lean`](Papers/arxiv_2111_01374/Dynamics.lean) — Eventual periodicity, Axiom 3.1, Axiom 3.2, Theorems 4.1–4.3, and the computable `ℕ`-bitmask transition bridge (Sections 3–4).
- [`Papers/arxiv_2111_01374/PrimeParity.lean`](Papers/arxiv_2111_01374/PrimeParity.lean) — Middle-column prime quadruples, table verification, conditional infinitude under Dickson's and prime $k$-tuples conjectures, checkerboard parity, odd-prime PNT density, cell-level Cramér day-1 formula, and Section 4 formalization notes witnesses (Section 4).
- [`Papers/arxiv_2111_01374/ExamplesAndMusic.lean`](Papers/arxiv_2111_01374/ExamplesAndMusic.lean) — `3 × 3` NGOPM example, prime-mask invariance, `5 × 5` starting-value equivalences, Conjectures 5.1–5.2, and musical solfège encoding (Sections 2, 5, 6).

## Formalization Notes

1. **Section 4 (`main.tex`, lines 183–196, 204–250, and 255): Small-prime edge cases, off-middle-column table entries, and row-21 dimension typo**
   - **Source statement**: In Section 4 (`main.tex:255`), the boldface claim states: *"Every prime number $p$, has a number $x$, such that $p+1 \le x \le p^2-p-1$ such that $x+1, x-1, x+p$ and $x-p$ are all primes"* (while the preceding sentence notes *"except for 2 and 3"* and the search script at `main.tex:184` begins at `x = k + 2`). In the accompanying table (`main.tex:204–250`), `24` prime pairs `(p, x)` from `5 X 5 | 12` through `101 X 101 | 138` are listed under the caption *"The first few prime dimensions which contain an element $x$ with four prime neighbors"* (`main.tex:253`), following the middle-column mechanism $\{x - 1, x + 1, x - k, x + k\}$ (`main.tex:166`), and row 21 (`main.tex:244`) prints `83 X 89 | 150`.
   - **Note**:
     - For $p = 2$, the interval $[3, 1]$ is empty; for $p = 3$, the interval $[4, 5]$ contains only $x = 4$ (where $x - 3 = 1$ is not prime) and $x = 5$ (where $x - 1 = 4$ is not prime).
     - Because the search script (`main.tex:183–196`) checks `x - 1, x + 1, x - k, x + k` for primality without enforcing the middle-column congruence `(x - 1) % k = (k - 1) / 2`, **all 24** table entries `(p, x)` (`main.tex:204–250`) sit off the middle column of `ngopm p`, so `{x - p, x + p}` are not vertical Moore neighbors of `x`.
     - In `ngopm 5`, $12$ sits at cell `(2, 1)` off the middle column (`2 * 1 + 1 ≠ 5`), has neither `7` nor `17` as a Moore neighbor, and has only `3` prime neighbors (`11, 13, 19`); the unique middle-column cell in `ngopm 5` with a prime quadruple is `(3, 2)` carrying $x = 18$ (`17, 19, 13, 23`).
     - In `ngopm 7`, $12$ sits at `(1, 2)` off the middle column (`col = 3`), and no middle-column cell in `ngopm 7` admits a prime quadruple.
     - Row 21 (`83 X 89 | 150`) is a typographical slip for the prime dimension `83 X 83` with $x = 150$ (`149, 151, 67, 233` are all prime).
   - **Formal counterexamples & repair**:
     - Counterexamples: `not_exists_primeQuadrupleCenter_two`, `not_exists_primeQuadrupleCenter_three`, `primeQuadrupleCenter_table_not_middleColumn`, `dim5_val12_not_middleColumn`, and `dim7_no_middleColumn_quad` in [`Papers/arxiv_2111_01374/PrimeParity.lean`](Papers/arxiv_2111_01374/PrimeParity.lean).
     - Repair: Restricting to odd dimensions $k \ge 3$ and interior middle-column cells (`IsMiddleColumnCell k c`), `middle_column_of_quad_prime_neighbors` and `even_cycleLength_of_mid_col_quad_primes` prove equivalence with $k + 2 \le x \le k^2 - k - 1$ and even cycle length, `primeQuadrupleCenter_table_verified` verifies `IsPrimeQuadrupleCenter p x` for all 24 prime pairs `(p, x)` with $p \in [5, 101]$ (correcting row 21 to `(83, 150)`), and `infinite_even_cycleLength_prime_dim_of_dickson` establishes conditional infinitude via the admissible middle-column 5-tuple `(24m + 5, 84m + 17, 84m + 19, 60m + 13, 108m + 23)`.

2. **Section 4 (`main.tex`, Theorem 4.4(1) and proof, lines 264 and 268, `arXiv:2111.01374v5`): Neighbor parity count in even-dimensional grids**
   - **Source statement**: Theorem 4.4(1) (`main.tex:264`) states that in an even-dimensional NGOPM grid, a randomly chosen non-boundary odd number $o$ without `2` as a Moore neighbor has zero probability of becoming excited on day `1`, argued in the proof (`main.tex:268`) from the assertion that in an even-dimensional grid an odd interior number has only `2` odd neighbors while an even interior number can have up to `6` odd neighbors.
   - **Note**: Because the grid is filled in boustrophedon (snake-like) order, the parity of `(ngopm n).val c` satisfies `Even ((ngopm n).val c) ↔ Odd (c.1.val + c.2.val)` for **every** dimension $n$ (whether $n$ is even or odd). Consequently, every non-boundary cell in `ngopm n` has exactly `4` odd and `4` even Moore neighbors regardless of the parity of $n$. In `ngopm 8` (`Even 8`), cell `(1, 3)` holds the non-boundary odd number `13`, does not have `2` as any of its eight Moore neighbors, and has `3` odd prime neighbors (`3, 5, 19`), so it becomes excited on day `1`, yielding a strictly positive uniform day-1 excitation probability over such cells rather than `0`.
   - **Formal counterexamples & repair**:
     - Counterexamples (proved under standard Lean axioms): `Papers.arxiv_2111_01374.theorem_4_4_part1_counterexample_dim8` and `Papers.arxiv_2111_01374.theorem_4_4_part1_dim8_positive_fraction` in [`Papers/arxiv_2111_01374/PrimeParity.lean`](Papers/arxiv_2111_01374/PrimeParity.lean).
     - Repair: `ngopm_val_even_iff`, `ngopm_val_odd_iff`, `Papers.arxiv_2111_01374.card_odd_mooreNeighbors_of_not_isBoundaryCell`, and `Papers.arxiv_2111_01374.card_even_mooreNeighbors_of_not_isBoundaryCell` in [`Papers/arxiv_2111_01374/PrimeParity.lean`](Papers/arxiv_2111_01374/PrimeParity.lean) establish the universal checkerboard parity law and the exact `4`-odd / `4`-even interior neighbor split for all dimensions $n$.
     - Downstream results not formalized (depending on Theorem 4.4(1)): None (Theorem 4.4(1) has no downstream dependents).

## Source & Attribution

- **Title**: *A Game of Primes*
- **Author(s)**: Raghavendra N Bhat
- **Copyright**: Copyright © 2021 Raghavendra Bhat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.01374 (`arXiv:2111.01374v5`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
