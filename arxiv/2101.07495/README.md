# Tameness and the Power of Programs over Monoids in DA (`arXiv:2101.07495`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, verified under standard Lean axioms, of **Nathan Grosshans, Pierre McKenzie, and Luc Segoufin**, *"Tameness and the power of programs over monoids in DA"* (`arXiv:2101.07495`; *Logical Methods in Computer Science*, Volume 18, Issue 3, August 2, 2022, `doi:10.46298/lmcs-18(3:14)2022`).

All compiled definitions, lemmas, propositions, theorems, claims, and open-conjecture statements of `arXiv:2101.07495` are formalized in `namespace Papers.arxiv_2101_07495` (exported via `Papers/arxiv_2101_07495.lean`) on top of canonical `Mathlib`, `Cslib`, `CslibFrontier`, and `PaperLib` carriers. Theorem, proposition, lemma, definition, conjecture, and claim numbers below follow the published LMCS shared section-counter numbering. Two minor boundary conditions in Proposition 3.4 ($\mathbf{V} \neq \mathbf{I}$) and Claim 5.4 ($n > 0 \lor l = 0$) are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes); all main theorems (including Proposition 3.2, Proposition 3.5, Theorem 4.1, Proposition 5.5, and Proposition 5.6) hold as stated.

## Source & Attribution

- **Title**: *Tameness and the power of programs over monoids in DA*
- **Author(s)**: Nathan Grosshans, Pierre McKenzie, Luc Segoufin
- **Copyright**: Copyright © 2022 Nathan Grosshans, Pierre McKenzie, Luc Segoufin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07495 (`arXiv:2101.07495v5`); DOI: https://doi.org/10.46298/lmcs-18(3:14)2022; Logical Methods in Computer Science, Volume 18, Issue 3 (August 2, 2022) lmcs:7110
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Shared `PaperLib` Foundations (`PaperLib/Computability/Automata/`)

- `PaperLib.Computability.Automata.GreensRelations`: positive semigroup powers `PaperLib.Semigroup.powSucc`, universal idempotent exponent `PaperLib.Semigroup.idempotentPower`, local corner monoids `PaperLib.Semigroup.Corner`, semigroup/monoid division (`PaperLib.SemigroupDivides`, `PaperLib.MonoidDivides`), Green's relations (`LeR`, `LeL`, `LeJ`, `EqR`, `EqL`, `EqJ`, `EqH`), and equational classes `IsAperiodic`, `IsDA`, `IsJTrivial`.
- `PaperLib.Computability.Automata.MonoidVariety`: varieties (pseudovarieties) of finite monoids `PaperLib.MonoidVariety` and finite semigroups `PaperLib.SemigroupVariety`, complete lattice structures, `trivial`/`all`/`aperiodic`/`da`/`jTrivial`/`comm`, and the local semigroup variety operator `MonoidVariety.localSemigroupVariety` ($\mathbf{LV}$).
- `PaperLib.Computability.Automata.EilenbergVariety`: syntactic semigroups `PaperLib.SyntacticSemigroup`, two-sided quotients `PaperLib.Language.twoSidedQuotient`, and Eilenberg syntactic division criteria (`syntacticMonoid_divides_of_recognizes`, `syntacticMonoid_prod_divides`, `syntacticSemigroup_divides_syntacticMonoid`).

### Paper Modules (`Papers/arxiv_2101_07495/`)

- `Defs.lean`: core definitions of `SemigroupWithOne` ($S^1$), `Stamp`, `stabilityIndex`, `stableMonoid`, `stableStamp`, `SemigroupProgram`, `ProgVariety` ($\mathcal{P}(\mathbf{V})$), `ProgLengthBound` ($\mathcal{P}(\mathbf{V}, f(n))$), `ProgSemigroupVariety` ($\mathcal{P}(\mathbf{W})$), `QuasiLang` ($\mathcal{L}(\mathbf{QV})$), `ModWreathLang` ($\mathcal{L}(\mathbf{V} * \mathbf{Mod})$), `DelayWreathLang` ($\mathcal{L}(\mathbf{V} * \mathbf{D})$), `delaySemigroupVariety` ($\mathbf{V} * \mathbf{D}$), `IsLocal`, `IsPVariety` (Definition 3.1), `IsPSemigroupVariety`, `IsSpVariety` (Definition 3.3), `Stamp.IsEssentially` (Definition 3.7), `EssentiallyLang` ($\mathcal{L}(\mathbf{EV})$), `IsTame` (Definition 3.9), `QuasiEssentiallyLang` ($\mathcal{L}(\mathbf{QEV})$), and `LocalityTamenessConjecture` (Conjecture 3.12).
- `SpVarieties.lean`: Lemma 2.1 (`lemma_simple_closure_P`: closure properties of $\mathcal{P}(\mathbf{V})$), `IsSpVariety.isPVariety`, Proposition 3.4 (`not_prog_inter_reg_subset_quasi_trivial` and `prog_inter_reg_subset_quasi_of_isSpVariety`), and `ne_trivial_of_isLocal`.
- `Locality.lean`: Dartois–Paperman equivalence `quasiLang_eq_modWreathLang_of_isLocal` ($\mathcal{L}(\mathbf{QV}) = \mathcal{L}(\mathbf{V} * \mathbf{Mod})$ for local $\mathbf{V}$) and Proposition 3.5 (`prog_inter_reg_eq_quasi_of_isLocal_isSpVariety`).
- `DelayWreath.lean`, `SemigroupProgClosure.lean`, `DelayVarieties.lean`: Straubing's delay-wreath syntactic theorem and Proposition 3.2 (`prop_pv`: when $\mathbf{V} * \mathbf{D}$ is a `p`-variety of semigroups, $\mathcal{P}(\mathbf{V} * \mathbf{D}) \cap \mathsf{Reg} = \mathcal{L}(\mathbf{V} * \mathbf{D} * \mathbf{Mod})$).
- `Tameness.lean`: Proposition 3.8 (`essentially_subset_prog`: $\mathcal{L}(\mathbf{EV}) \subseteq \mathcal{P}(\mathbf{V})$ for non-trivial $\mathbf{V}$), Proposition 3.10 (`isTame_of_isSpVariety`: every `sp`-variety is tame), and Proposition 3.11 (`isTame_iff_prog_inter_reg_subset_quasi_essentially`: $\mathbf{V}$ is tame iff $\mathcal{P}(\mathbf{V}) \cap \mathsf{Reg} \subseteq \mathcal{L}(\mathbf{QEV})$).
- `JNotTame.lean`: Proposition 3.13 (`not_isTame_jTrivial`) and Proposition 3.6 (`not_isSpVariety_jTrivial`).
- `CommutativeTame.lean`: `not_isSpVariety_comm`, Lemma 3.14 (`isEssentially_comm_of_idempotent_swap`), Lemma 3.15 (`lemma_ecom`), and `isTame_comm`.
- `MaskLowerBound.lean`: Lemmas 4.4–4.5 (`greens_relations_link_R`, `greens_relations_link_L`, `greens_relations_da_R`, `greens_relations_da_L`) and Lemma 4.6 (`lemma_R`).
- `WitnessDA.lean`: Proposition 4.2 (`prop_main_PDA`, `not_mem_progVariety_da_langCAB`, `not_mem_progVariety_da_langBAB`, `not_mem_progVariety_da_langModA`).
- `SpVarietyDA.lean`: Lemma 4.3 (`da_witness_languages_non_membership`), `isSpVariety_da`, and `isTame_da`.
- `ParametrizationDA.lean`, `CharacterizationDA.lean`: strongly unambiguous monomials `IsSUM` ($\mathsf{SUM}_k$), `IsSUL` ($\mathsf{SUL}_k$), Lemmas 5.1–5.2 (`lemma_sup_k_closure_quotients`, `lemma_sup_k_closure_preimage`), varieties `daParamVariety` ($\mathbf{DA}_k$), `mem_varietyLang_da_iff_exists_isSUL`, and `contains_da_iff_exists_daParamVariety` ($\bigcup_{k \in \mathbb{N}} \mathbf{DA}_k = \mathbf{DA}$).
- `LocalDelayWreath.lean`, `LocallyDACategory.lean`, `LocallyDAPathLanguage.lean`, `CaseDA.lean`: Almeida's locality theorem for $\mathbf{DA}$ (`isLocal_da`), **Theorem 4.1** (`thm_da`: $\mathcal{P}(\mathbf{DA}) \cap \mathsf{Reg} = \mathcal{L}(\mathbf{QDA})$), and non-vacuity witness `thm_da_nonvacuous_witness`.
- `HierarchyBounds.lean`: Proposition 5.3 (`prop_upper_bound`), Claim 5.4 (`not_claim_monoid_fixed_at_zero`, `claim_monoid_fixed`, `claim_monoid_fixed_all_n`), and Proposition 5.5 (`strict_hierarchy_da`, `strict_hierarchy_daParamVariety`).
- `HierarchyCollapse.lean`: Lemma 5.7 (`program_compression_unambiguous_monomial`), Proposition 5.6 (`prop_collapse`), and `mem_progLengthBound_of_daParamVariety`.

## Main Results Summary

| Paper label | Lean declaration (`Papers.arxiv_2101_07495`) | Statement summary |
| :--- | :--- | :--- |
| Lemma 2.1 | `lemma_simple_closure_P` | Closure of `ProgVariety _ V` under Boolean operations, quotients, and `lm`-morphism preimages |
| Proposition 3.2 | `prop_pv` | `IsPSemigroupVariety (delaySemigroupVariety V) → P(V * D) ∩ Reg = L(V * D * Mod)` |
| Proposition 3.4 | `prog_inter_reg_subset_quasi_of_isSpVariety` | For `V ≠ MonoidVariety.trivial`, `IsSpVariety V → P(V) ∩ Reg ⊆ L(QV)` |
| Proposition 3.5 | `prog_inter_reg_eq_quasi_of_isLocal_isSpVariety` | `IsLocal V → IsSpVariety V → P(V) ∩ Reg = L(QV)` |
| Proposition 3.6 | `not_isSpVariety_jTrivial` | `¬ IsSpVariety MonoidVariety.jTrivial` |
| Proposition 3.8 | `essentially_subset_prog` | For `V ≠ MonoidVariety.trivial`, `EssentiallyLang α V ⊆ ProgVariety α V` |
| Proposition 3.10 | `isTame_of_isSpVariety` | `IsSpVariety V → IsTame V` |
| Proposition 3.11 | `isTame_iff_prog_inter_reg_subset_quasi_essentially` | `IsTame V ↔ ∀ (α : Type) [Finite α], ProgVariety α V ∩ {L \| L.IsRegular} ⊆ QuasiEssentiallyLang α V` |
| Conjecture 3.12 | `LocalityTamenessConjecture` | Open conjecture `IsLocal V → IsTame V → P(V) ∩ Reg = L(QEV)` |
| Proposition 3.13 | `not_isTame_jTrivial` | `¬ IsTame MonoidVariety.jTrivial` |
| Lemma 3.14 | `isEssentially_comm_of_idempotent_swap` | Stable stamps satisfying `φ(e x y f) = φ(e y x f)` for idempotent `φ(e), φ(f)` are essentially-`Com` |
| Lemma 3.15 & §3.4 | `lemma_ecom`, `isTame_comm`, `not_isSpVariety_comm` | `IsTame MonoidVariety.comm` (and `¬ IsSpVariety MonoidVariety.comm`) |
| **Theorem 4.1** | `thm_da` | `ProgVariety α MonoidVariety.da ∩ {L \| L.IsRegular} = QuasiLang α MonoidVariety.da` |
| Proposition 4.2 | `prop_main_PDA` | Witness languages `(c + ab)*`, `(b + ab)*`, `b* ((a b*)^k)*` (`k ≥ 2`) cannot belong to `P(DA)` |
| Lemma 4.3 | `da_witness_languages_non_membership` | Finite non-`DA` semigroup word problems reduce to one of the three witness languages |
| Lemmas 4.4–4.5 | `greens_relations_link_R`, `greens_relations_link_L`, `greens_relations_da_R`, `greens_relations_da_L` | Green's relations stability in finite monoids and in `DA` |
| Lemma 4.6 | `lemma_R` | Safe-completion mask existence on long words over `DA` programs |
| Lemmas 5.1–5.2 & §5.1 | `lemma_sup_k_closure_quotients`, `lemma_sup_k_closure_preimage`, `contains_da_iff_exists_daParamVariety` | Closure of `SUM_k` and `MonoidVariety.da.Contains M ↔ ∃ k, (daParamVariety k).Contains M` |
| Proposition 5.3 | `prop_upper_bound` | `K_{n, S_n}` decided over `M_k ∈ DA_k` in length `≤ 4 * n ^ k` |
| Claim 5.4 | `claim_monoid_fixed` | Recognizable slices over size-`i` monoids bounded by `i^(i^2) * 2^i * (n * i^2)^l` (`0 < n ∨ l = 0`) |
| Proposition 5.5 | `strict_hierarchy_da`, `strict_hierarchy_daParamVariety` | `P(DA, n^k) ⊂ P(DA, n^(k+1))` and `P(DA_k, n^d) ⊂ P(DA_k, n^(d+1))` for `d ≤ max (k - 1) 0` |
| Proposition 5.6 | `prop_collapse` | Programs over `M ∈ DA_k` compress to subprograms of length `O(n^{max k 1})` |
| Lemma 5.7 | `program_compression_unambiguous_monomial` | Program compression against `SUM_k` languages to `O(n^{max k 1})` instructions |

## Formalization Notes

1. **Proposition 3.4 (`arXiv:2101.07495`, Section 3.1)**: The statement writes *"Let $\mathbf{V}$ be an sp-variety of monoids. Then $\mathcal{P}(\mathbf{V}) \cap \mathsf{Reg} \subseteq \mathcal{L}(\mathbf{QV})$."* At the trivial variety $\mathbf{V} = \mathbf{I}$ (`MonoidVariety.trivial`), $\mathbf{I}$ satisfies Definition 3.3 (`Papers.arxiv_2101_07495.isSpVariety_trivial`) because every `0`-input slice and every constant slice is decided by the empty program over the one-element monoid, whereas the regular language $\{\varepsilon\}$ over a two-letter alphabet belongs to $\mathcal{P}(\mathbf{I}) \cap \mathsf{Reg}$ (decided on length $0$ by acceptance and on lengths $n \ge 1$ by rejection) while its syntactic monoid has two elements with stability index $1$, placing $\{\varepsilon\} \notin \mathcal{L}(\mathbf{QI})$. This boundary case is recorded in `Papers.arxiv_2101_07495.not_prog_inter_reg_subset_quasi_trivial`, and the sharp statement for non-trivial `sp`-varieties (`V ≠ MonoidVariety.trivial`) is proved in `Papers.arxiv_2101_07495.prog_inter_reg_subset_quasi_of_isSpVariety` (non-vacuously inhabited by $\mathbf{DA}$ via `Papers.arxiv_2101_07495.isSpVariety_da` and `Papers.arxiv_2101_07495.isLocal_da`). Because every local variety of monoids is automatically non-trivial (`Papers.arxiv_2101_07495.ne_trivial_of_isLocal`), Proposition 3.5 (`Papers.arxiv_2101_07495.prog_inter_reg_eq_quasi_of_isLocal_isSpVariety`) and Theorem 4.1 (`Papers.arxiv_2101_07495.thm_da`) hold without any added hypothesis.

2. **Claim 5.4 (`arXiv:2101.07495`, Section 5.2)**: The claim writes *"For all $i \in \mathbb{N}_{>0}$ and $n \in \mathbb{N}$, the number of languages in $\{0, 1\}^n$ recognized by programs over a monoid of size $i$ ... with at most $l \in \mathbb{N}$ instructions, is bounded by $i^{i^2} 2^i \cdot (n \cdot i^2)^l$."* In the proof, programs with fewer than $l$ instructions are padded to exact length $l$ using identity instructions $(v, 1_M, 1_M)$, which requires at least one input position $v \in \{1, \dots, n\}$ ($n \ge 1$). When $n = 0$ and $l \ge 1$ (for example $i = 1, n = 0, l = 1$), the $0$-instruction program over the trivial monoid recognizes both slices $\emptyset$ and $\{\varepsilon\}$ in $\{0, 1\}^0$, whereas $i^{i^2} 2^i \cdot (0 \cdot i^2)^l = 0$; this boundary counterexample is proved in `Papers.arxiv_2101_07495.not_claim_monoid_fixed_at_zero` (with non-vacuous positive-$n$ domain inhabited for all $i \ge 1, n \ge 1$). We prove both the sharp domain-guarded bound `Papers.arxiv_2101_07495.claim_monoid_fixed` (for `0 < n ∨ l = 0`) and the all-$(n, l)$ bound `Papers.arxiv_2101_07495.claim_monoid_fixed_all_n` (with $\max(n, 1)$), from which Proposition 5.5 (`Papers.arxiv_2101_07495.strict_hierarchy_da` and `Papers.arxiv_2101_07495.strict_hierarchy_daParamVariety`) follows unconditionally.
