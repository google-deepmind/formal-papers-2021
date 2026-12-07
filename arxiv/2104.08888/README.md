# Existence Theorem of Finite Krasner Hyperfields (`arXiv:2104.08888v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of *Existence theorem of finite Krasner hyperfields* (`arXiv:2104.08888v1`), proving all formalizable definitions, examples, existence results, and non-uniqueness results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Existence theorem of finite Krasner hyperfields*
- **Author(s)**: Surdive Atamewoue Tsafack, Ogadoa Amassayoga, Babatunde O. Onasanya, and Yuming Feng
- **Copyright**: Copyright © 2021 Surdive Atamewoue Tsafack, Ogadoa Amassayoga, Babatunde O. Onasanya, and Yuming Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.08888 (`arXiv:2104.08888v1`); arXiv math.RA (2021), TeX source `The_Existence_theorem_of_finite_Krasner_hyperfields2.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2104_08888.lean`, `Papers/arxiv_2104_08888/*.lean`) and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, and theorems in Sections 2 and 3 of `The_Existence_theorem_of_finite_Krasner_hyperfields2.tex` (`arXiv:2104.08888v1`) are formalized (`Definitions 2.1–2.8`, `Remark 2.5`, `Examples 2.9–2.11`, `Theorem 3.1`, and `Remark 3.2`). Because the paper's proposed product construction `F × K` yields a commutative unital Krasner hyperring with zero divisors rather than a hyperfield (see `## Formalization Notes`), `Theorem 3.1` is proved both via Massouros's weak hyperfield on `WithZero (Multiplicative (ZMod (n - 1)))` and via Krasner multiplicative quotients `(ℤ/pℤ) / N` using Dirichlet's theorem on primes in arithmetic progressions (`p ≡ 1 [MOD (n - 1)]`). For `Remark 3.2`, non-uniqueness up to isomorphism (`KrasnerEquiv`) is established for every integer `n ≥ 2` alongside explicit order-`2`, order-`3`, and order-`5` non-isomorphism witnesses.

## Formalization Notes

Two minor source discrepancies in `The_Existence_theorem_of_finite_Krasner_hyperfields2.tex` (`arXiv:2104.08888v1`) were identified during formalization and resolved with explicit Lean counterexamples and repaired constructions:

1. **Clause specification in `Example 2.11` (`The_Existence_theorem_of_finite_Krasner_hyperfields2.tex:177–181`, ``, `arXiv:2104.08888v1`)**:
   - *Source statement*: For a field `(F, +, ·)`, the hyperoperation `⊕` on `F` is written with three clauses: (1) `a ⊕ b = {a, b, a + b}` for `a ≠ b` and `a, b ∈ F*`; (2) `a ⊕ 0 = 0 ⊕ a = {a}` for all `a ∈ F`; and (3) `a ⊕ a' = F` for all `a ∈ F`, where `a' = -a`.
   - *Resolution*: Whenever `char(F) ≠ 2`, any `a ∈ F*` satisfies `a = a` and `a ≠ -a`, leaving `a ⊕ a` uncovered by the literal condition `a ≠ b` (instead of Massouros's standard condition `b ≠ -a`, under which `a ⊕ a = {a, a + a}`). Moreover, clause (3) instantiated at `a = 0` yields `0 ⊕ 0 = F`, conflicting with clause (2) (`0 ⊕ 0 = {0}`) whenever `|F| > 1` (Massouros's opposite clause applies to `a ∈ F*`).
   - *Lean formalization*: `Papers.arxiv_2104_08888.example_2_11_literal_clauses_inconsistent`, `Papers.arxiv_2104_08888.example_2_11_literal_clauses_gap`, `Papers.arxiv_2104_08888.example_2_11_self_sum_unspecified_rat`, `Papers.arxiv_2104_08888.example_2_11_self_sum_unspecified_zmod3`, and `Papers.arxiv_2104_08888.example_2_11_zero_clause_conflict` formalize the literal-clause discrepancies, while `Papers.arxiv_2104_08888.massourosHyperfield` and `Papers.arxiv_2104_08888.massourosHyperfield_isKrasnerHyperfield` establish the full `KrasnerHyperfield` structure on `MassourosHyperfield F`.

2. **Nonzero multiplication in the product construction of `Theorem 3.1` (`The_Existence_theorem_of_finite_Krasner_hyperfields2.tex:269`, `arXiv:2104.08888v1`)**:
   - *Source statement*: In the proof of `Theorem 3.1` (`lines 191–270`), the Cartesian product `(F × K, ⊕, ·, (0_F, 0_K), (1_F, 1_K))` of two finite fields is shown in steps `(i)–(vii)` and distributivity (`lines 201–268`) to be a commutative unital Krasner hyperring, and `line 269` concludes that `((F × K) \ {(0_F, 0_K)}, ·, (1_F, 1_K))` is a group because `(F \ {0_F}, ·_F, 1_F)` and `(K \ {0_K}, ·_K, 1_K)` are groups.
   - *Resolution*: For any two nontrivial Krasner hyperrings (including any two fields `F` and `K`), `(1_F, 0_K)` and `(0_F, 1_K)` both lie in `(F × K) \ {(0_F, 0_K)}` yet multiply to `(0_F, 0_K)`, so `(F × K) \ {(0_F, 0_K)}` is not closed under multiplication and `F × K` is never a Krasner hyperfield. The statement of `Theorem 3.1` itself (*existence of finite Krasner hyperfields of every integer order `n ≥ 2`*) holds unconditionally and is proved constructively via `WeakHyperfield` and `KrasnerQuotient`.
   - *Lean formalization*: `Papers.arxiv_2104_08888.prod_isCommKrasnerHyperring` and `Papers.arxiv_2104_08888.prod_fields_isCommKrasnerHyperring` verify steps `(i)–(vii)` and distributivity on `KrasnerProd`; `Papers.arxiv_2104_08888.prod_not_mul_closed_ne_zero`, `Papers.arxiv_2104_08888.prod_not_krasnerHyperfield`, and `Papers.arxiv_2104_08888.prod_zmod2_zmod3_counterexample` formalize the `line 269` zero-divisor obstruction; and `Papers.arxiv_2104_08888.exists_finite_krasnerHyperfield`, `Papers.arxiv_2104_08888.exists_finite_isKrasnerHyperfield`, and `Papers.arxiv_2104_08888.exists_finite_krasnerQuotient` prove `Theorem 3.1` for every `n ≥ 2`.

3. **Verification of `Example 2.10` (`The_Existence_theorem_of_finite_Krasner_hyperfields2.tex:150–175`, `arXiv:2104.08888v1`)**:
   - The 5-element tables on `{0, 1, a, b, c}` satisfy every Krasner hyperfield axiom (`Papers.arxiv_2104_08888.FiveElt.instKrasnerHyperfield`, `Papers.arxiv_2104_08888.FiveElt.isKrasnerHyperfield`).

## Module & Section Mapping

| Source section / item | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section 2 (`Definitions 2.1–2.8`, `Example 2.10` carrier) | `Papers/arxiv_2104_08888/Defs.lean` | `IsHypergroupoid`, `IsSemihypergroup`, `IsQuasihypergroup`, `IsHypergroup`, `IsCanonicalHypergroup`, `IsBilaterallyAbsorbing`, `IsKrasnerHyperring`, `IsCommKrasnerHyperring`, `IsKrasnerHyperfield`, `FiveElt` |
| Section 2 (`Definitions 2.1–2.8`, `Remark 2.5`) | `Papers/arxiv_2104_08888/Preliminaries.lean` | `isHypergroup_iff_isMartyHypergroup`, `addCanonicalHypergroup_iff`, `addGroup_discreteHyper_opposite_eq_neg`, `addCommGroup_toAddCanonicalHypergroup_discrete`, `mulZeroClass_zero_isBilaterallyAbsorbing`, `ring_zero_isBilaterallyAbsorbing`, `nonUnitalKrasnerHyperring_iff`, `commKrasnerHyperring_iff`, `krasnerHyperfield_iff`, `preliminaries_defs_nonvacuous` |
| Section 2 (`Example 2.9`: Krasner quotient hyperfields `F / G`) | `Papers/arxiv_2104_08888/Examples.lean` | `quotientKrasnerHyperfield`, `quotientKrasnerHyperfield_isKrasnerHyperfield`, `quotientKrasnerHyperfield_hadd_mk`, `quotientKrasnerHyperfield_hadd_eq_image`, `quotientKrasnerHyperfield_mul_mk`, `quotientKrasnerHyperfield_rat_units_card` |
| Section 2 (`Example 2.10`: explicit `5`-element hyperfield) | `Papers/arxiv_2104_08888/Examples.lean` | `FiveElt.instKrasnerHyperfield`, `FiveElt.isKrasnerHyperfield`, `FiveElt.card_eq`, `FiveElt.hadd_one_b`, `FiveElt.hadd_a_c`, `FiveElt.a_pow_four`, `FiveElt.hadd_self_of_ne_zero` |
| Section 2 (`Example 2.11`: Massouros hyperfields & clause witnesses) | `Papers/arxiv_2104_08888/Examples.lean` | `massourosHyperfield`, `massourosHyperfield_isKrasnerHyperfield`, `example_2_11_self_sum_unspecified_rat`, `example_2_11_self_sum_unspecified_zmod3`, `example_2_11_zero_clause_conflict`, `example_2_11_literal_clauses_inconsistent`, `example_2_11_literal_clauses_gap` |
| Section 3 (`Theorem 3.1`: finite Krasner hyperfields of order `n ≥ 2`) | `Papers/arxiv_2104_08888/Existence.lean` | `exists_finite_krasnerHyperfield`, `exists_finite_isKrasnerHyperfield`, `exists_finite_krasnerQuotient` |
| Section 3 (proof of `Theorem 3.1`: product hyperring & `line 269` witness) | `Papers/arxiv_2104_08888/Existence.lean` | `prodCommKrasnerHyperring`, `prod_hadd_formula`, `prod_isCommKrasnerHyperring`, `prod_fields_isCommKrasnerHyperring`, `prod_not_mul_closed_ne_zero`, `prod_not_krasnerHyperfield`, `prod_zmod2_zmod3_counterexample` |
| Section 3 (`Remark 3.2`: non-uniqueness for `n ≥ 2` & order `2, 3, 5` separation) | `Papers/arxiv_2104_08888/Existence.lean` | `exists_nonIso_same_card`, `discrete_zmod2_not_iso_weakHyperfield`, `discrete_zmod3_not_iso_weakHyperfield`, `fiveElt_not_iso_zmod5`, `fiveElt_not_iso_weakHyperfield`, `fiveElt_not_iso_fullNonzeroHyperfield` |
| Umbrella re-export | `Papers/arxiv_2104_08888.lean` | Re-exports `Defs`, `Preliminaries`, `Examples`, and `Existence` |

## File Inventory

- `Papers/arxiv_2104_08888.lean` — Top-level umbrella module
- `Papers/arxiv_2104_08888/Defs.lean` — Section 2 hyperstructure predicates and `FiveElt` table carrier
- `Papers/arxiv_2104_08888/Preliminaries.lean` — Section 2 typeclass equivalences, `Remark 2.5`, and joint non-vacuity
- `Papers/arxiv_2104_08888/Examples.lean` — Section 2 (`Examples 2.9–2.11`) and literal-clause witnesses
- `Papers/arxiv_2104_08888/Existence.lean` — Section 3 `Theorem 3.1`, product hyperring analysis, and `Remark 3.2`
- `Papers/arxiv_2104_08888/README.md` — Overview, attribution, axioms, and formalization notes
- `Papers/arxiv_2104_08888/formalization.yaml` — Package metadata (`v0.4`)
