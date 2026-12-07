# On Perfectness of Annihilating-Ideal Graph of $\mathbb{Z}_n$ (`arXiv:2108.12260`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manideepa Saha, Sucharita Biswas, and Angsuman Das,
*"On Perfectness of Annihilating-Ideal Graph of $\mathbb{Z}_n$"*.

## Source & Attribution

- **Title**: On Perfectness of Annihilating-Ideal Graph of $\mathbb{Z}_n$
- **Authors**: Manideepa Saha, Sucharita Biswas, Angsuman Das
- **Copyright**: Copyright © 2021 Manideepa Saha, Sucharita Biswas, and Angsuman Das (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2108.12260](https://arxiv.org/abs/2108.12260) (`arXiv:2108.12260v1`, staged source dated 2021-08-26; DOI: `10.22049/cco.2021.27382.1252`; journal: `arXiv math.CO (2021)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated formalization adapted from the source preprint `main.tex`, translating and formalizing its mathematical definitions, statements, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every definition, proposition, lemma, and theorem in `arXiv:2108.12260v1`, isolated inside `namespace Papers.arxiv_2108_12260` and built directly on Mathlib's `Ideal`, `Submodule.annihilator`, `ZMod`, and `SimpleGraph` APIs together with `SimpleGraph.IsPerfect`, `PaperLib.SimpleGraph.HasOddHole`, and `PaperLib.SimpleGraph.IsBerge`.

## Axioms

- All ring-ideal and divisor-graph characterizations (`Defs.lean`), all induced $5$-cycle non-perfectness proofs (`NonPerfectCases.lean`), and all odd-hole / odd-antihole exclusions (`FourPrimes.lean`, `ThreePrimes.lean`, `TwoAndOnePrimes.lean`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- The sufficiency direction proving perfection (`G.IsPerfect`) from odd-hole and odd-antihole exclusion (`PaperLib.SimpleGraph.IsBerge G`) relies on the Strong Perfect Graph Theorem (Chudnovsky–Robertson–Seymour–Thomas, 2006, cited as Theorem 1.2 in the paper), imported via `PaperLib.SimpleGraph.IsBerge.isPerfect` (`PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite` in `PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph`).

## Formalization Notes

- In the paper's notation $\mathbb{Z}_n$ and $\alpha_i \in \mathbb{N}$, $n \ge 2$ and $\alpha_i \ge 1$ are standard standing assumptions; `isPerfect_annihilatingIdealGraph_zmod_iff` states Theorem 1.1 explicitly for `2 ≤ n` with `1 ≤ αᵢ`, and `isPerfect_annihilatingIdealGraph_zmod_iff_all` provides the biconditional for all `n : ℕ` (including `n ≤ 1`, where $\mathbb{AG}(\mathbb{Z}_n)$ is empty and hence perfect).

## Module Structure

All paper declarations live inside `namespace Papers.arxiv_2108_12260`.

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2108_12260/Defs.lean` | `annihilatingIdeals`, `annihilatingIdealGraph`, `ZMod` ideal classification, `annihilatingDivisorGraph`, and `annihilatingIdealGraphIso` |
| `Papers/arxiv_2108_12260/CycleHelpers.lean` | Rotational/reflection symmetries of `cycleGraph`, embedding navigation, and `Nat.factorization` divisor helpers |
| `Papers/arxiv_2108_12260/NonPerfectCases.lean` | Explicit $5$-cycle obstructions for $k \ge 5$, four primes with $\alpha_i > 1$, and three primes with two exponents $> 1$ |
| `Papers/arxiv_2108_12260/FourPrimes.lean` | Odd-hole / odd-antihole exclusion and perfection for $n = p_1 p_2 p_3 p_4$ |
| `Papers/arxiv_2108_12260/ThreePrimes.lean` | Odd-hole / odd-antihole exclusion and perfection for $n = p^\alpha q r$ |
| `Papers/arxiv_2108_12260/TwoAndOnePrimes.lean` | Odd-hole / odd-antihole exclusion and perfection for $n = p^\alpha q^\beta$ and $n = p^\alpha$ |
| `Papers/arxiv_2108_12260/MainTheorem.lean` | Four-prime iff, Theorem 1.1 (`isPerfect_annihilatingIdealGraph_zmod_iff`), all-`ℕ` form, and concrete witnesses |

## Statement Correspondence

All declarations below are in `namespace Papers.arxiv_2108_12260` unless qualified otherwise:

| Source Location | Lean Declaration(s) |
|:--- |:--- |
| Definition 1.1 (Section 1) | `annihilatingIdeals`, `annihilatingIdealGraph`, `ringEquivAnnihilatingIdealGraphIso` |
| Theorem 1.1 (Section 1; proved in Section 2) | `isPerfect_annihilatingIdealGraph_zmod_iff`, `isPerfect_annihilatingIdealGraph_zmod_iff_all` |
| Proposition 1.1 (Section 1) | `zmod_mem_annihilatingIdeals_iff`, `zmod_annihilatingIdealGraph_adj_span_iff`, `annihilatingIdealGraphIso` |
| Theorem 1.2 (Strong Perfect Graph Theorem, Section 1) | `PaperLib.SimpleGraph.isPerfect_iff_isBerge` (`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph`) |
| Lemma 2.1 (Section 2) | `not_isPerfect_annihilatingIdealGraph_of_five_le_primes`, `not_isPerfect_annihilatingIdealGraph_of_five_le_card_primeFactors` |
| Lemma 2.2 (Section 2) | `not_isPerfect_annihilatingIdealGraph_of_four_primes_exists_gt_one`, `not_isPerfect_annihilatingIdealGraph_four_primes_exists_gt_one`, `isPerfect_annihilatingIdealGraph_prod_four_primes`, `isPerfect_annihilatingIdealGraph_four_primes`, `isPerfect_annihilatingIdealGraph_of_four_primes_iff`, `isPerfect_annihilatingIdealGraph_four_primes_iff` |
| Lemma 2.3 (Section 2) | `not_isPerfect_annihilatingIdealGraph_of_three_primes_two_gt_one`, `not_isPerfect_annihilatingIdealGraph_three_primes_two_gt_one` |
| Lemma 2.4 (Section 2) | `isEmpty_cycleGraph_annihilatingIdealGraph_three_primes_one_pow`, `not_hasOddHole_annihilatingIdealGraph_three_primes_one_pow` |
| Lemma 2.5 and perfection corollary (Section 2) | `isEmpty_cycleGraph_compl_annihilatingIdealGraph_three_primes_one_pow`, `not_hasOddHole_compl_annihilatingIdealGraph_three_primes_one_pow`, `isPerfect_annihilatingIdealGraph_three_primes_one_pow` |
| Lemma 2.6 (Section 2) | `isEmpty_cycleGraph_annihilatingIdealGraph_two_primes`, `not_hasOddHole_annihilatingIdealGraph_two_primes` |
| Lemma 2.7 and perfection corollary (Section 2) | `isEmpty_cycleGraph_compl_annihilatingIdealGraph_two_primes`, `not_hasOddHole_compl_annihilatingIdealGraph_two_primes`, `isPerfect_annihilatingIdealGraph_two_primes` |
| Lemma 2.8 (Section 2) | `not_hasOddHole_annihilatingIdealGraph_prime_pow`, `not_hasOddHole_compl_annihilatingIdealGraph_prime_pow`, `isPerfect_annihilatingIdealGraph_prime_pow` |
