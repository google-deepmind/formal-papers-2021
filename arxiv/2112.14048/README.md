# Monads for Measurable Queries in Probabilistic Databases (`arXiv:2112.14048`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Swaraj Dash and Sam Staton, *Monads for Measurable Queries in Probabilistic Databases* (`arXiv:2112.14048`, MFPS 2021, DOI `10.4204/EPTCS.351.3`). All definitions, lemmas, propositions, theorems, and probabilistic database constructions in the compiled paper (`main.tex`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Monads for Measurable Queries in Probabilistic Databases*
- **Author(s)**: Swaraj Dash, Sam Staton
- **Copyright**: Copyright © 2021 Swaraj Dash, Sam Staton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.14048 (`arXiv:2112.14048v1`); DOI: https://doi.org/10.4204/EPTCS.351.3
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2112_14048` and build directly on Mathlib's `MeasurableSpace`, `StandardBorelSpace`, `Measure`, `ProbabilityMeasure`, `Multiset`, `CategoryTheory.Monad`, and distribution libraries (`gaussianReal`, `poissonMeasure`, `bernoulliMeasure`), together with TauCeti's measurability and Borel-space APIs for `ProbabilityMeasure`.

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2112_14048.Preliminaries` | Borel sets on `ℝ` (Def. 1), standard Borel characterization and closure under isomorphisms, retracts, countable coproducts, binary sums, and probability measures (Def. 4, Sec. 2.1, 2.3), category `StdBorel`, `StrongMonad` (Def. 5), and monad comprehensions (Sec. 2.2.1). |
| `Papers.arxiv_2112_14048.Bag` | Measurable space `(BX, Σ_{BX})` of finite bags (Def. 6), coproduct decomposition `BX ≃ᵐ ⨄_n B_n X`, measurable quotient and sorted-tuple section (Lemma 1) + Macchi–Moyal quotient `σ`-algebra characterization, `StandardBorelSpace (Bag X)` (Prop. 1), commutative step functions and measurable `fold_f` (Defs. 7–8, Thm. 1). |
| `Papers.arxiv_2112_14048.BagMonad` | Measurability of single-element insertion `add` (Prop. 2), disjoint union `⊎` as `fold_add`, free measurable commutative monoid `(BX, ⊎, ∅)` (Thm. 2), and the strong bag monad `(B, η, μ)` on `StdBorel` (Thm. 3). |
| `Papers.arxiv_2112_14048.BALG` | All ten primitive BALG operations (`singleton`, `flatten`, `map`, `product`, `project`, `select`, `dunion`, `difference`, `powerbag`, `dedup`), derived operations (`powerset`, `union`, `intersect`), grouping and aggregation (`group`, `group'`, `size`, `the`, Def. 9), and measurability of arbitrary nested BALG queries (Thm. 4). |
| `Papers.arxiv_2112_14048.GiryDistributive` | Giry strong monad `P` on `StdBorel` (Sec. 2.3), distributive law `distr : B(P(X)) → P(B(X))` via `fold` with full Beck coherence axioms, composite strong monad `P ∘ B` (Sec. 5.1), and lifted commutative monoid `⊎_P` (Sec. 5.3). |
| `Papers.arxiv_2112_14048.ProbDBExamples` | Probabilistic database examples: movie query (Sec. 1.2), `addNoise` (Sec. 5.2), `B(1) ≅ ℕ`, Poisson/Bernoulli bag kernels, `addRemove` (Sec. 5.3), non-recursive GDatalog alarm program (Sec. 5.4), and non-vacuity witnesses. |
| `Papers.arxiv_2112_14048` | Root export module re-exporting all six submodules. |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2112_14048` |
| :--- | :--- |
| Sec. 1.2 (`main.tex:66-109`): Movie schema & high-grossing actors query | `MovieFact`, `highGrossingActors`, `measurable_highGrossingActors`, `probHighGrossingActors`, `measurable_probHighGrossingActors` |
| Def. 1 (`main.tex:157-161`): Borel sets on `ℝ` | `borel_real_eq_generateFrom_Ioo` |
| Defs. 2–3 (`main.tex:163-181`): `σ`-algebra, measure, probability measure, measurable function | Canonical Mathlib `MeasurableSpace`, `Measure`, `ProbabilityMeasure`, `Measurable` |
| Def. 4 (`main.tex:183-204`): Standard Borel spaces & closure properties | `standardBorelSpace_iff_real_or_countable_discrete`, `standardBorelSpace_of_measurableEquiv`, `standardBorelSpace_of_retract`, `standardBorelSpace_sigma`, `standardBorelSpace_sum`, `measurable_eq_bool` |
| Def. 5 & Sec. 2.2.1 (`main.tex:207-246`): Strong monads, Kleisli bind, monad comprehensions | `StdBorel`, `StrongMonad`, `StrongMonad.bind`, `StrongMonad.bind_unit_left`, `StrongMonad.bind_unit_right`, `StrongMonad.bind_assoc`, `StrongMonad.CompTelescope`, `StrongMonad.comprehend`, `StrongMonad.measurable_comprehend` |
| Sec. 2.3 (`main.tex:249-259`): Giry monad `P` on measurable and standard Borel spaces | `standardBorelSpace_probabilityMeasure`, `measurableSpace_probabilityMeasure_eq_generateFrom_le`, `giryUnit`, `giryMap`, `giryJoin`, `giryBind`, `giryStrength`, `giryDoubleStrength`, `giryMonad` |
| Def. 6 (`main.tex:273-286`, ): Bag space `(BX, Σ_{BX})` & `BX = ⨄_n B_n X` | `Bag`, `Bag.genSet`, `Bag.instMeasurableSpace`, `Bag.measurableSpace_eq_iSup`, `BagN`, `bagEquivSigmaBagN` |
| Lemma 1 (`main.tex:287-307`, ): Quotient `X^n → B_n X` and measurable section | `bagQuotient`, `measurable_bagQuotient`, `bagSection`, `measurable_bagSection`, `bagQuotient_bagSection`, `exists_measurable_section_bagQuotient`, `measurableSpace_bagN_eq_map`, `sortTuple` |
| Prop. 1 (`main.tex:309-313`): `(BX, Σ_{BX})` is standard Borel | `instStandardBorelSpaceBagN`, `instStandardBorelSpaceBag` |
| Defs. 7–8 (`main.tex:336-355`): Commutative functions and `fold_f` | `IsCommutative`, `ofold`, `bagFoldN`, `bagFold` |
| Thm. 1 (`main.tex:356-371`, ): Measurability of `fold_f` | `measurable_ofold`, `measurable_bagFoldN`, `measurable_bagFold` |
| Prop. 2 (`main.tex:382-405`, ): Measurability of `add` | `bagAdd`, `isCommutative_bagAdd`, `preimage_bagAdd_genSet_zero`, `preimage_bagAdd_genSet_succ`, `measurable_bagAdd` |
| Thm. 2 (`main.tex:416-426`, ): Free commutative monoid `(BX, ⊎, ∅)` | `bagUnion`, `measurable_bagUnion`, `monAcc`, `bagLift`, `measurable_bagLift`, `bagLift_unique`, `bag_free_comm_monoid` |
| Thm. 3 (`main.tex:438-464`, ): Strong bag monad `(B, η, μ)` | `bagUnit`, `bagMap`, `bagBind`, `bagJoin`, `bagStrength`, `bagMonad` |
| Sec. 4.1 (`main.tex:515-665`): Minimal & derived BALG query operations | `balgSingleton`, `balgFlatten`, `balgMap`, `balgProduct`, `balgSchemaProduct`, `balgProject`, `balgSelect`, `balgDunion`, `remAcc`, `bagRemove`, `balgDifference`, `powerAcc`, `balgPowerbag`, `dedupAcc`, `balgDedup`, `balgPowerset`, `balgUnion`, `balgIntersect`, `example_balgDifference`, `example_balgPowerbag` |
| Thm. 4 (`main.tex:666-668`, ): Measurability of BALG queries | `BalgQuery`, `BalgQuery.denote`, `measurable_balgQuery` |
| Def. 9 & Sec. 4.2 (`main.tex:670-735`): Grouping and aggregation | `balgGroup`, `measurable_balgGroup`, `balgGroup'`, `measurable_balgGroup'`, `bagSize`, `measurable_bagSize`, `bagThe`, `bagThe_of_forall_eq`, `measurable_bagThe`, `actorMovieCount`, `actorMovieCountByGroup'` |
| Sec. 5.1 (`main.tex:746-764`): Distributive law `distr : B(P(X)) → P(B(X))` and monad `P ∘ B` | `distrAcc`, `measurable_distrAcc`, `isCommutative_distrAcc`, `distr`, `measurable_distr`, `distr_naturality`, `distr_bagUnit`, `distr_giryUnit`, `distr_bagJoin`, `distr_giryJoin`, `distr_strength`, `probBagMonad` |
| Sec. 5.2 (`main.tex:765-783`): Randomizing attributes (`addNoise`) | `normalKernel`, `measurable_normalKernel`, `addNoise`, `measurable_addNoise`, `addNoise_eq_comprehension` |
| Sec. 5.3 (`main.tex:784-808`): Lifted `⊎`, `B(1) ≅ ℕ`, Poisson/Bernoulli, `addRemove` | `probBagUnion`, `measurable_probBagUnion`, `bagPUnitEquivNat`, `poissonBagKernel`, `bernoulliBagKernel`, `addRemove`, `measurable_addRemove` |
| Sec. 5.4 (`main.tex:809-858`): Non-recursive GDatalog alarm program | `GDatalogSchema`, `standardBorelSpace_gdatalogSchema`, `gdatalogAlarm`, `measurable_gdatalogAlarm` |

## Design Notes

- **Generalizations**: Lemma 1 (`exists_measurable_section_bagQuotient`) is proved without requiring `X` to be non-empty, and Theorem 1 (`measurable_bagFold`) and Theorem 2 (`bag_free_comm_monoid`) are proved for arbitrary measurable target spaces `Y`.
- **Self-contained quotient `σ`-algebra and Beck coherence proofs**: Both the Macchi–Moyal quotient `σ`-algebra characterization (`measurableSpace_bagN_eq_map`, `main.tex:303`) and the full Beck distributive-law coherence axioms (`distr_naturality`, `distr_bagUnit`, `distr_giryUnit`, `distr_bagJoin`, `distr_giryJoin`, `distr_strength`) yielding `probBagMonad` (`main.tex:763`) are proved directly under standard Lean axioms.
