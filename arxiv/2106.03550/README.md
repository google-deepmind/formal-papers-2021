# A Combinatorial Theorem of Schur Implies Infinitude of Primes (`arXiv:2106.03550`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Labib Haddad, *A combinatorial theorem of Schur implies infinitude of primes* (`arXiv:2106.03550`, dated `2021-06-04`), inside `namespace Papers.arxiv_2106_03550`.

## Formalization Notes

Source inspected: `main.tex` (`arXiv:2106.03550`, dated `2021-06-04`).

None.

All mathematical statements and proof steps in the compiled source `main.tex` hold verbatim as stated without repair hypotheses.

## Source & Attribution

- **Title**: A combinatorial theorem of Schur implies infinitude of primes
- **Author**: Labib Haddad (120 rue de Charonne, 75011 Paris, France)
- **Source**: `arXiv:2106.03550v1` ([https://arxiv.org/abs/2106.03550](https://arxiv.org/abs/2106.03550)), `arXiv math.NT (2021)`, publication date `2021-06-04`, compiled source `main.tex`
- **Copyright**: Copyright © 2021 Labib Haddad (retained by the author under the license)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization ([`Papers/arxiv_2106_03550.lean`](Papers/arxiv_2106_03550/), [`Schur.lean`](Papers/arxiv_2106_03550/Schur.lean), [`InfinitudeOfPrimes.lean`](Papers/arxiv_2106_03550/InfinitudeOfPrimes.lean), `README.md`) is an AI-generated adaptation derived from `main.tex`.
- **Non-Endorsement**: No endorsement of this formalization by Labib Haddad or the licensor is implied.

## Scope & Proof Fidelity

All statements and proof steps in `main.tex` are formalized inside `namespace Papers.arxiv_2106_03550` without `sorry`:

- *Theorem of Schur* and *Schur's lemma* are formalized unconditionally using `PaperLib.Combinatorics.Ramsey.Folkman` (`Combinatorics.exists_folkman_bound_fin`, `Combinatorics.hasMonoFiniteSums_two_iff`), covering both arbitrary $t$-colorings and surjective $t$-colorings (`schurTheorem`, `schurTheorem_surjective`), with `schurLemma` deduced directly from `schurTheorem`.
- The quartic-root and mantissa decomposition $m = u(m)^4 M(m)$ proves existence of prime-power representations by elementary strong induction (`exists_prodPow_eq_of_prime_dvd_mem`, `exists_prodPow_eq_of_forall_prime_mem`) without invoking uniqueness of prime factorization, matching Haddad's remark on Elsholtz [1].
- Fermat's infinite descent for $z^4 - y^4 = x^2$ is derived directly from `Int.not_pow_four_sub_pow_four_eq_sq` in `PaperLib.NumberTheory.EulerBrick.PythagoreanProduct`.
- `Papers.arxiv_2106_03550.primes_infinite` establishes `{p : ℕ | p.Prime}.Infinite` through Haddad's contradiction without calling `Nat.exists_infinite_primes` or `Nat.infinite_setOf_prime`.

## Module Correspondence

| Source Section (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2106_03550.*`) |
|:--- |:--- |:--- |
| Section 1: *The theorem of Schur* (lines 100–116) | [`Schur.lean`](Papers/arxiv_2106_03550/Schur.lean) | `schurTheorem_nat`, `schurTheorem`, `schurTheorem_surjective`, `exists_surjective_coloring_icc`, `schurLemma`, `schurLemma_cover`, `schurTheorem_two_nine`, `not_schurTheorem_two_eight` |
| Section 2: *If the primes were finite in number* & concluding remark (lines 120–153) | [`InfinitudeOfPrimes.lean`](Papers/arxiv_2106_03550/InfinitudeOfPrimes.lean) | `prodPow`, `exists_prodPow_eq_of_prime_dvd_mem`, `exists_prodPow_eq_of_forall_prime_mem`, `quarticPart`, `mantissaPart`, `quarticPart_pow_four_mul_mantissaPart`, `exists_quartic_mantissa_decomp_of_prime_dvd_mem`, `mantissaFinset`, `card_mantissaFinset_le`, `not_pow_four_sub_pow_four_eq_sq_int`, `not_pow_four_sub_pow_four_eq_sq_nat`, `false_of_finite_prime_family`, `false_of_finite_primes`, `primes_infinite`, `exists_prime_gt`, `finite_primes_equiv_not`, `prodPow_two_three_48`, `prodPow_two_four_32_alt₁`, `prodPow_two_four_32_alt₂` |
| Umbrella export | [`../arxiv-2106.03550.lean`](Papers/arxiv_2106_03550/) | Re-exports `Schur` and `InfinitudeOfPrimes` |
