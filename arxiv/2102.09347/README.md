# On Typical Hesitant Fuzzy Languages and Automata (`arXiv:2102.09347v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Typical Hesitant Fuzzy Languages and Automata*
- **Author(s)**: Valdigleis S. Costa, Benjamín C. Bedregal, Regivan H. N. Santiago
- **Copyright**: Copyright © 2021 Valdigleis S. Costa, Benjamín C. Bedregal, Regivan H. N. Santiago (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.09347 (`arXiv:2102.09347v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, propositions, theorems, corollaries, and remarks of Valdigleis S. Costa, Benjamín C. Bedregal, and Regivan H. N. Santiago, *On Typical Hesitant Fuzzy Languages and Automata* (`arXiv:2102.09347v1`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with counterexamples and sharp repairs for three statements in the source preprint documented under [Formalization Notes](#formalization-notes).

### Upstream Library Reuse

- `Mathlib.Computability.DFA`, `Mathlib.Computability.NFA`, `Mathlib.Computability.RegularExpressions`, `Mathlib.Topology.UnitInterval`: canonical finite automata, regular languages, and the unit interval `[0, 1]`.
- `Cslib.Computability.Languages.RegularLanguage`: Kleene equivalence (`Cslib.Language.IsRegular.iff_regex`) for regular languages.
- `TauCeti.Computability.DFAO`: deterministic finite automata with output (`TauCeti.DFAO`), realizing Crisp Deterministic Typical Hesitant Fuzzy Automata (`CDTHFA`) directly and providing `toDFA`, `prod`, `mapOutput`, and `reindex`.

### Module Layout

| Module | Scope |
| :--- | :--- |
| `Papers.arxiv_2102_09347.THFE` | Section 2.2: `THFE` ($\mathbb{H}$), `⊗`, `⊔`, `(H1)`–`(H3)`, partial order `⊑`, `[0, 1]` embedding, `(R1)`–`(R3)`, Proposition 2, Theorem 4, Remark 3, `THFS`, `THFL`. |
| `Papers.arxiv_2102_09347.Automata` | Section 2.1 (Theorem 1, Remark 1, Theorem 2), Section 2.2 (`NTHFA`, `RegularTHFL`, Remark 5), and Section 4 model definitions (`CNTHFA`, `CDTHFA`). |
| `Papers.arxiv_2102_09347.Characterization` | Section 3: binary/finite $\mathbb{H}$-union closure (Theorem 5, Corollary 1), finiteness/regularity characterization (Theorem 6), non-regular THFL (Corollary 2, Figure 1), uncountability of $\mathbb{T}_{\mathcal{R}}$ (Theorem 7). |
| `Papers.arxiv_2102_09347.CrispAutomata` | Section 4: `CNTHFA`–`NTHFA` equivalence (Theorem 8, Theorem 9 disproof + repairs, Corollary 3), determinization (Theorem 10, Theorem 11), binary/finite $\mathbb{H}$-intersection closure (Theorem 12, Corollary 4), and joint non-vacuity witness. |

## Formalization Notes

All observations below concern compiled statements in the source manuscript `main.tex` (`arXiv:2102.09347v1`). Each statement discrepancy is accompanied by a compiling counterexample theorem and sharp repair(s) proved strictly under standard Lean axioms.

1. **Distributivity property `(H3)` (`main.tex:204`, citing Costa–Bedregal 2019)**:
   The source states that `⊗` distributes over `⊔` and `⊔` distributes over `⊗` on $\mathbb{H}$. Neither distributivity holds for general non-degenerate elements of $\mathbb{H}$: taking $X = \{0, 1\}$, $Y = \{1/3\}$, and $Z = \{2/3\}$ yields $X \otimes (Y \sqcup Z) = \{0, 2/3\} \neq \{0, 1/3, 2/3\} = (X \otimes Y) \sqcup (X \otimes Z)$ and $X \sqcup (Y \otimes Z) = \{1/3, 1\} \neq \{1/3, 2/3, 1\} = (X \sqcup Y) \otimes (X \sqcup Z)$.
   - Disproofs: `Papers.arxiv_2102_09347.THFE.not_infComb_distrib_supComb`, `Papers.arxiv_2102_09347.THFE.not_supComb_distrib_infComb`.
   - Sharp repairs (for degenerate singletons $X = \{x\} \in \mathbb{H}_1$): `Papers.arxiv_2102_09347.THFE.singleton_infComb_sup`, `Papers.arxiv_2102_09347.THFE.singleton_sup_infComb`.
   - None of the downstream automata results require `(H3)`.

2. **Monotonicity property `(R2)` (`main.tex:255`) and Proposition 2 (`main.tex:259`)**:
   The source states that $X \sqsubseteq Y$ implies $(X \otimes Z) \sqsubseteq (Y \otimes Z)$. This fails in general on $\mathbb{H}$: for $X = \{0, 1/2\}$, $Y = \{1\}$, and $Z = \{0, 1\}$, we have $X \sqsubseteq Y$ while $(X \otimes Z) \sqcup (Y \otimes Z) = \{0, 1/2, 1\} \neq \{0, 1\} = Y \otimes Z$.
   - Disproof: `Papers.arxiv_2102_09347.THFE.not_infComb_mono_left`.
   - Sharp repairs: `Papers.arxiv_2102_09347.THFE.infComb_le_infComb_of_minElem_le` (when $\min Y \le \min Z$) and `Papers.arxiv_2102_09347.THFE.infComb_le_infComb_singleton` (for any degenerate $Z = \{z\} \in \mathbb{H}_1$).
   - Proposition 2 ($X \sqsubseteq Y \implies X \sqsubseteq X \otimes Y \land X \sqsubseteq X \sqcup Y$) remains unconditionally true and is proved directly via the elementwise characterization of `⊑` (`Papers.arxiv_2102_09347.THFE.le_infComb_of_le`, `Papers.arxiv_2102_09347.THFE.le_infComb_and_sup_of_le`).

3. **Proof method for Theorem 6 (`main.tex:390-445`)**:
   The statement of Theorem 6 holds as stated (`Papers.arxiv_2102_09347.mem_regularTHFL_iff`). In the forward direction `(i) ⇒ (ii)`, the threshold-NFA equivalence steps at `main.tex:417-418` rely on `(R2)` and join-primality of elements in $(\mathbb{H}, \sqsubseteq)$, neither of which holds in general on $\mathbb{H}$. Our formalization establishes `(i) ⇒ (ii)` unconditionally by constructing the finite-state deterministic value-space automaton `Papers.arxiv_2102_09347.NTHFA.toCDTHFA` over the finite pool of membership degrees appearing in the NTHFA transitions, and follows the source construction directly for `(ii) ⇒ (i)`.

4. **State-count bound in Theorem 9 (`main.tex:529-545`)**:
   Theorem 9 asserts that for every NTHFA $\mathcal{M}$ there exists an equivalent CNTHFA $\mathcal{N}$ having *one more state* than $\mathcal{M}$. The proof at `main.tex:534` invokes Theorem 6(ii) to assume without loss of generality that $\mathcal{M}$ has `{0}`/`{1}`-valued transitions, which in general changes the state set and can increase the state count. As a result, the unguarded `+1`-state bound does not hold for arbitrary NTHFAs: over every non-empty alphabet $\alpha$, there is a 2-state NTHFA $\mathcal{M}$ whose language takes `{1}` on the empty word together with three pairwise distinct non-`{0}`, non-`{1}` values on `[a]`, `[a, a]`, `[a, a, a]` none of which is the `⊔` of the other two, ruling out any equivalent 3-state CNTHFA.
   - Disproof of the unguarded `+1`-state bound: `Papers.arxiv_2102_09347.exists_nthfa_no_cnthfa_card_add_one`.
   - Sharp repair A (preserving the exact `|Q| + 1` bound under the proof's crisp-transition assumption `NTHFA.IsCrispTrans` from `main.tex:534`): `Papers.arxiv_2102_09347.nthfa_to_cnthfa_card_add_one_of_isCrispTrans`.
   - Sharp repair B (unrestricted equivalence for arbitrary finite-state NTHFAs over finite alphabets): `Papers.arxiv_2102_09347.nthfa_to_cnthfa`.
   - All downstream results (Corollary 3, Theorem 11, Theorem 12, Corollary 4) depend only on the unrestricted equivalence and are formalized unconditionally.

5. **Minor typographical conventions in the source text**:
   - In Definition 13 (`main.tex:294`), the final-state THFS is written $\mathcal{F} : Q \to [0,1]$ although it is immediately described as "the THFS on $Q$ of final states" and used throughout with codomain $\mathbb{H}$ (`main.tex:310, 315, 340, 407, 430, 493, 509, 542, 560, 616`); we formalize `final : Q → THFE`.
   - In Definition 5 (`main.tex:157`, citing Hopcroft et al.), the NFA acceptance condition `= ∅` is a typographical slip for `≠ ∅`; we reuse `Mathlib.Computability.NFA.accepts`.
   - In Eq. (13) (`main.tex:344`), the fourth branch condition `q = p_0` means `q = q_0` (matching the proof at `main.tex:371`); we use `none` (`q_0`) in `NTHFA.union`.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2102_09347.*`) |
| :--- | :--- |
| Def. 1, Eq. (1)–(2), Def. 2 (L114–125) | `DFA`, `DFA.evalFrom`, `DFA.accepts` (`Mathlib`) |
| Thm. 1 (L135) | `regular_iff_dfa` |
| Rem. 1 (L139) | `countable_isRegular` |
| Def. 4, Eq. (3)–(4), Def. 5 (L145–156) | `NFA`, `NFA.evalFrom`, `NFA.accepts` (`Mathlib`) |
| Thm. 2 (L163) | `regular_iff_nfa` |
| Def. 6 (L171), $\mathbb{H}_1$ (L179) | `THFE`, `THFE.IsDegenerate`, `THFE.Degenerate`, `THFS` |
| Def. 7 (L181), Def. 8 (L189) | `THFE.infComb`, `THFE.supComb` |
| Properties `(H1)`–`(H3)` (L201–205) | `THFE.infComb_*`, `THFE.supComb_*`, `THFE.not_infComb_distrib_supComb`, `THFE.not_supComb_distrib_infComb`, `THFE.singleton_infComb_sup`, `THFE.singleton_sup_infComb` |
| Def. 9, Eq. (7) (L209) | `THFE.bigSup`, `Finset.sup` |
| Rem. 3 (L216) | `THFE.GeneratedBy`, `THFE.finite_generatedBy` |
| Def. 10 (L222), Prop. 1 (L226) | `SemilatticeSup THFE`, `THFE.le_iff_sup_eq` |
| Thm. 3 (L241) | `THFE.singleton_le_singleton_iff`, `THFE.singletonOrderEmbedding` |
| Properties `(R1)`–`(R3)` (L253–257) | `THFE.sup_le_sup_right_thfe`, `THFE.not_infComb_mono_left`, `THFE.infComb_le_infComb_of_minElem_le`, `THFE.infComb_le_infComb_singleton`, `THFE.zero_le_and_le_one` |
| Prop. 2 (L259) | `THFE.le_infComb_of_le`, `THFE.le_infComb_and_sup_of_le` |
| Rem. 4 (L267) | `THFE.le_sup_left_thfe` |
| Thm. 4 (L271) | `THFE.le_finset_sup` |
| Def. 11 (L279), Def. 12 (L287) | `rangeTHFS`, `cutTHFS`, `cutLanguage`, `THFL` |
| Def. 13 (L293), Def. 14 / Eq. (9) (L297), Def. 15 (L307) | `NTHFA`, `NTHFA.evalTrans`, `NTHFA.language`, `RegularTHFL` |
| Rem. 5 (L314) | `NTHFA.language_nil` |
| Def. 16 / Eq. (11) (L322), Thm. 5 (L330), Cor. 1 (L380) | `thflUnion`, `thflFinUnion`, `union_mem_regularTHFL`, `finUnion_mem_regularTHFL` |
| Thm. 6 (L390) | `mem_regularTHFL_iff` |
| Cor. 2 (L449), Fig. 1 (L463) | `nonRegularTHFL`, `exists_not_mem_regularTHFL`, `regularTHFL_ssubset_univ` |
| Thm. 7 (L482) | `not_countable_regularTHFL` |
| Def. 17 (L502), Def. 18 (L506) | `CNTHFA`, `CNTHFA.eval`, `CNTHFA.language` |
| Thm. 8 (L515) | `cnthfa_to_nthfa` |
| Thm. 9 (L529) | `exists_nthfa_no_cnthfa_card_add_one`, `nthfa_to_cnthfa_card_add_one_of_isCrispTrans`, `nthfa_to_cnthfa` |
| Cor. 3 (L549) | `mem_regularTHFL_iff_cnthfa` |
| Def. 19 (L557) | `CDTHFA`, `CDTHFA.language` |
| Thm. 10 (L564) | `cdthfa_to_cnthfa` |
| Thm. 11 (L572) | `CNTHFA.toCDTHFA`, `mem_regularTHFL_imp_cdthfa`, `mem_regularTHFL_iff_cdthfa` |
| Def. 20 (L598), Thm. 12 (L605), Cor. 4 (L635) | `thflInter`, `thflFinInter`, `CDTHFA.inter`, `inter_mem_regularTHFL`, `finInter_exists_cdthfa` |
| Joint non-vacuity witness | `exists_nondegenerate_crisp_nthfa_witness` |
