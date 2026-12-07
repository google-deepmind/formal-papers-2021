# Automorphisms of the Lattice of Classical Modal Logics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Author**: Adrian Soncodi
- **Title**: *Automorphisms of the Lattice of Classical Modal Logics*
- **Preprint**: `arXiv:2103.12709v1` (https://arxiv.org/abs/2103.12709)
- **Publication**: *Studia Logica*, vol. 104, November 2015, DOI: https://doi.org/10.1007/s11225-015-9638-8

## Scope

Every definition, construction, table, lemma, proposition, theorem, corollary, and Section 6
mathematical remark in `arXiv:2103.12709v1` is formalized inside
`namespace Papers.arxiv_2103_12709` on canonical shared modal-logic carriers and verified solely
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero unproved conjecture hypotheses. (For the proof-sketched normal-DNF
$\mathbf{K}[1, 2]$ preview of CMM-meet collapse deferred at the end of §3 to the author's companion
paper on $\mathrm{NExt}\mathbf{K}$, strict meet collapse in $\mathbf{E}\llbracket v, d \rrbracket$
is witnessed directly in `ContextCMM 0 2` via `ContextCMM.exists_val_inf_lt`.)

Two Section 6 concluding remarks in `arXiv:2103.12709v1` require mathematical qualification (whether
the four $1$-world coatoms exhaust all coatoms of $\mathrm{CExt}\mathbf{E}$, and the Table 2 index
$\varrho_{12}$ vs. $\varrho_6$ for the negated-target Kripke semantics); for both items,
`Papers/arxiv_2103_12709/CoatomsAndTransforms.lean` proves concrete semantic counterexamples on
genuine carriers together with the sharp amended theorems, documented in `## Formalization Notes`.

## Shared Prerequisite Modules (`PaperLib`)

- `PaperLib/Logic/Modal/ScottMontague.lean` — Scott–Montague neighborhood models, truth sets
  `ModalFormula.smTruthSet`, satisfaction `ModalFormula.SmSatisfies`, augmented Kripke-to-neighborhood
  functor `SetRel.toNbhd`, variable lists `varList`, simultaneous substitution `bindVar`,
  propositional tautologies `IsPropTautology`, and neighborhood bounded morphisms.
- `PaperLib/Logic/Modal/ClassicalLogic.lean` — Complete coatomic lattice
  `ModalLogic.ClassicalModalLogic K` ($\mathrm{CExt}\mathbf{E}$, ordered by set inclusion with
  $\bot = \mathbf{E}$ and $\top = \mathbf{F}$), Hilbert-style derivability `Derivable`, extension
  closure `extend`, neighborhood-frame logics `ofNbhdFrame`, minimal normal modal logic `normalK K`,
  and canonical neighborhood-model completeness of $\mathbf{E}$ (`mem_bot_iff_smValid`).

## Paper Module Map (`Papers/arxiv_2103_12709/`)

| Module | Contents & Main Paper Results |
|:--- |:--- |
| `DCFMinterms.lean` | Bounded context predicate `InContext v d φ`, recursive disjunctive canonical form (DCF) minterms `DCFMinterm v d` of double-exponential cardinality, minmatrix formulas `dcfMinmatrixFormula`, semantic minterm evaluation `evalMinterm`, ancestry `parent`/`ancestor`, and level promotion `dcfPromote`/`dcfPromoteIter` (§2). |
| `ModalContexts.lean` | Recursive DCF conversion `dcfOf`, graded Scott–Montague neighborhood model establishing canonical uniqueness of DCF representations (**Theorem 1**, `dcfOf_eq_iff_equiv`), and the finite Lindenbaum–Tarski Boolean algebra `ModalContextE v d` ($\mathbf{E}[v, d]$) of cardinality $2^{|\mathrm{DCFMinterm}\ v\ d|}$ with equations (1)–(2) (§2). |
| `UniformReplacements.lean` | Level-1 uniform replacements `UniformReplacement` ($\mathcal{R}(1)$), recursive operator `UniformReplacement.applyFormula` ($\varphi * \rho$), properties `(UR-1)`–`(UR-10)`, **Lemmas 7–10** (`equiv_bot_applyFormula`, `equiv_bot_applyFormula_bindVar`, `equiv_bot_applyFormula_one`, `equiv_bot_applyFormula_mul`), and dual neighborhood action `transformNbhd` (§4). |
| `PrimeURTables.lean` | Context-`(0, 1)` modal atoms `E01Atom` ($\mathrm{W}, \mathrm{D}, \mathrm{C}, \mathrm{V}$), $|\mathcal{R}(1)| = 256$ (`card_uniformReplacement`), prime uniform replacements `PrimeUR` ($\mathcal{R}_p(1)$) of cardinality $24$ (`card_primeUR`), **Theorem 11** (`PrimeUR.mulEquivPermFin4 : PrimeUR ≃* Equiv.Perm (Fin 4)`), **Tables 2 & 3**, and equation (5) (`PrimeUR.equiv_bot_primeUR_complemental_pair`) (§4). |
| `CharacteristicMinmatrices.lean` | Characteristic minmatrices `cmm v d S` (${}_v^d\llbracket\mathbf{S}\rrbracket$), complete lattice `ContextCMM v d` ($\mathbf{E}\llbracket v, d \rrbracket$), **Theorem 2(a)–(b)** (`ContextCMM.val_sup`, `ContextCMM.val_inf_le`) with strictness witness `ContextCMM.exists_val_inf_lt` in `ContextCMM 0 2`, equivalence between finite axiomatizability and $\mathbf{E}[v, d]$-system realizability (`exists_cmm_logicOf_eq_extend_finset`), and level-0 uniform substitutions `LevelZeroSubst v` of cardinality $2^{v \cdot 2^v}$ (§§2–3). |
| `PrimeOrbits.lean` | Prime substitutions `PrimeSubst v`, **Theorem 3** (`PrimeSubst.mulEquivPermFin : PrimeSubst v ≃* Equiv.Perm (Fin (2 ^ v))`, `card_primeSubst`), **Theorem 4** (`DCFMinterm.primeSubstEquiv`, `ModalContextE.primeSubstOrderIso`), minmatrix collapse/immunity, prime orbits `PrimeOrbit v d`, **Theorem 5** (`ModalContextE.IsCMM.primeOrbit_subset_or_disjoint`), **Corollary 6** (`ModalContextE.IsCMM.toFinset_eq_biUnion_primeOrbits`), **Figure 1** (`ContextCMM.orderIsoModalContext01`, `card_contextCMM_zero_one = 16`, `cmm_verum_lt_cmm_logicOf_V`), and normal $\mathbf{K}$/$\mathbf{D}$ as $\mathbf{E}[2, 1]$ systems with $|{}_2^1\llbracket\mathbf{K}\rrbracket| = 64$ (`cmm_logicOf_normalK_two_one`, `card_toFinset_cmm_normalK_two_one`) (§3). |
| `ContextAutomorphisms.lean` | Right monoid action `ModalContextE.applyUR` of $\mathcal{R}(1)$ on $\mathbf{E}[v, d]$, semantic minterm preimages `DCFMinterm.preimageUR`, non-prime minterm partitions, **Theorem 12(a)** (`DCFMinterm.primeUREquiv`), and **Corollary 13** (`ModalContextE.primeUROrderIso`) (§4). |
| `LogicAutomorphisms.lean` | Left-hand–right-hand (LH-RH) proof transformation `PrimeUR.mapLogic`, **Theorem 15(a)** (`PrimeUR.logicOrderIso : ClassicalModalLogic K ≃o ClassicalModalLogic K`), faithfulness across every variable type `K`, **Theorem 15(b)** (`autSubgroupMulEquivPermFin4 : autSubgroup K ≃* Equiv.Perm (Fin 4)`, `card_autSubgroup`), and non-rigidity `Nontrivial (ClassicalModalLogic K ≃o ClassicalModalLogic K)` (§5). |
| `LatticeAutomorphisms.lean` | Commutation of URs and level-0 substitutions, **Theorem 12(b)** (`PrimeOrbit.primeUREquiv`, `PrimeOrbit.card_val_primeUREquiv`), non-prime UR orbit partitions (`PrimeOrbit.toFinset_ofFinset_val_applyUR`, `PrimeOrbit.disjoint_urOrbitSet_of_ne`, `PrimeOrbit.biUnion_univ_urOrbitSet`), **Theorem 14** (`ContextCMM.primeUROrderIso`), exhaustion `card_contextCMM_zero_one_orderIso` ($|\mathrm{Aut}(\mathbf{E}\llbracket 0, 1 \rrbracket)| = 24$), and Section 5 context CMM families `cmmFamily` (`cmmFamily_injective`, `cmmFamily_mapLogic`) (§§4–5). |
| `CoatomsAndTransforms.lean` | Extended uniform replacements `ExtendedUR` ($|\mathrm{ExtendedUR}| = 2^{32}$) and unit group `ExtendedURˣ` of order $24 \cdot 2^4 \cdot 3^4 = 31{,}104$ (`ExtendedUR.card_units`), Soncodi's pair `soncodiChi`/`soncodiChiInv`, the four $1$-world coatoms `logicWw`, `logicDd`, `logicCc`, `logicVv` and their $1$-world frame characterization, **Makinson's Theorem** (`makinson_normal_le_logicDd_or_logicVv`, `setOf_normalK_le_and_isCoatom`), the $2$-world counterexample `exists_isCoatom_notMem_four_coatoms`, non-normality and distinctness of all $24$ transforms $\mathbf{K}_\varrho$ (`not_isNormal_mapLogic_normalK`, `mapLogic_normalK_injective`), and modified Kripke semantics for $\mathbf{K}_{\varrho_{18}}$, $\mathbf{K}_{\varrho_{12}}$, and $\mathbf{K}_{\varrho_6}$ (§6). |

## Formalization Notes

All numbered lemmas, theorems, corollaries, and tables of Adrian Soncodi, *"Automorphisms of the
Lattice of Classical Modal Logics"* (`arXiv:2103.12709v1`,
`ModLogicE-arx-3.tex`, §§1–5) hold exactly as stated. Two informal
concluding remarks in Section 6 (*Final Remarks*) require mathematical qualification; both are
accompanied in `Papers/arxiv_2103_12709/CoatomsAndTransforms.lean` by compiling counterexamples on
canonical carriers together with their sharp amended statements.

---

### 1. Coatoms of $\mathrm{CExt}\mathbf{E}$ vs. $1$-World Coatoms (Section 6, `ModLogicE-arx-3.tex` lines 1846–1852)

- **Source statement**: Section 6 (`ModLogicE-arx-3.tex`, lines 1846–1850) remarks that
  $\mathrm{CExt}\mathbf{E}$ has *precisely* $4$ coatoms, namely the systems determined by
  $\mathrm{W}_w = \Diamond p$, $\mathrm{D}_d = \Diamond p \leftrightarrow p$,
  $\mathrm{C}_c = \Diamond p \leftrightarrow {!}p$, and $\mathrm{V}_v = {!}\Diamond p$, comparing
  this with Makinson's theorem that $\mathrm{NExt}\mathbf{K}$ has $2$ coatoms ($\mathbf{Triv}$ and
  $\mathbf{Ver}$).
- **Mathematical qualification**: Every one of the four systems `logicWw`, `logicDd`, `logicCc`, and
  `logicVv` is indeed a coatom of `ClassicalModalLogic ℕ`, and they form a single $4$-element
  $\mathcal{A}_p(1)$-orbit exhausting all logics of nonempty $1$-world neighborhood frames. However,
  consistent classical modal logics without normal iterativity need not embed into any $1$-world
  neighborhood frame (cf. David Lewis, *"Intensional logics without iterative axioms"*, *Journal of
  Philosophical Logic* 3 (1974), 455–466, Theorem 3): on the $2$-world neighborhood frame
  `lewisNbhd : Bool → Set (Set Bool)` (`lewisNbhd true = {X | X ≠ ∅}`,
  `lewisNbhd false = {X | X ≠ Set.univ}`), the variable-free formula
  `lewisFormula = (◇⊤ ∨ ◇⊥) ∧ ¬◇◇⊤` is valid (`lewisFormula_mem_ofNbhdFrame_lewisNbhd`), whereas
  `¬lewisFormula` belongs to all four of `logicWw`, `logicDd`, `logicCc`, and `logicVv`
  (`lewisFormula_neg_mem_inf_four_coatoms`). Extending `ofNbhdFrame lewisNbhd` by Lindenbaum's
  coatom lemma yields a fifth coatom outside `{logicWw, logicDd, logicCc, logicVv}`.
- **Formalized counterexample & adjusted formulations** (`CoatomsAndTransforms.lean`):
  - Counterexample: `Papers.arxiv_2103_12709.exists_isCoatom_notMem_four_coatoms`.
  - Four coatoms & $\mathcal{A}_p(1)$-orbit: `isCoatom_logicWw`, `isCoatom_logicDd`,
    `isCoatom_logicCc`, `isCoatom_logicVv`, `oneWorldCoatom_injective`, and
    `orbit_logicVv_eq_four_coatoms`.
  - Sharp $1$-world repair: `ofNbhdFrame_mem_four_coatoms_of_subsingleton` (the four systems are
    precisely the logics of nonempty `Subsingleton` neighborhood frames).
  - Makinson's theorem for normal extensions of $\mathbf{K}$ (lines 1850–1852):
    `makinson_normal_le_logicDd_or_logicVv` and `setOf_normalK_le_and_isCoatom`
    (`{M : ClassicalModalLogic ℕ | normalK ℕ ≤ M ∧ IsCoatom M} = {logicDd, logicVv}`).

---

### 2. Table 2 Index in the Modified Kripke Semantics of $\mathbf{K}_{\varrho_{12}}$ vs. $\mathbf{K}_{\varrho_6}$ (Section 6, `ModLogicE-arx-3.tex` lines 1867–1870)

- **Source statement**: Section 6 (`ModLogicE-arx-3.tex`, lines 1867–1870) writes that the semantics
  for $\mathbf{K}_{\varrho_6}$ can be modified on Kripke frames so that $\Diamond p$ evaluates to
  $1$ at world $w$ iff $w$ sees at least one world where $p$ evaluates to $0$ (instead of $1$).
- **Mathematical qualification**: In Table 2 (`ModLogicE-arx-3.tex`, lines 1316 and 1324),
  $\varrho_6(e) = {!}\Diamond e$ negates the outer modality, whereas $\varrho_{12}(e) = \Diamond{!}e$
  negates the inner argument. Under $\varrho_6$, the $\mathbf{K}$-theorem $\neg\Diamond\bot$
  transforms to $\Diamond\bot \in \mathbf{K}_{\varrho_6}$, which fails at the unique world of the
  empty Kripke frame `(Unit, ∅)` under the negated-target witness clause
  `∃ u, (w, u) ∈ R ∧ ¬Sat u φ`. The negated-target witness Kripke semantics stated on lines
  1867–1870 characterizes $\mathbf{K}_{\varrho_{12}}$, while $\mathbf{K}_{\varrho_6}$ is
  characterized by the negated-modality Kripke clause `¬∃ u, (w, u) ∈ R ∧ Sat u φ`.
- **Formalized counterexample & adjusted formulations** (`CoatomsAndTransforms.lean`):
  - Counterexample for $\mathbf{K}_{\varrho_6}$ under negated-target semantics:
    `Papers.arxiv_2103_12709.bot_dia_mem_mapLogic_table2PrimeUR_6_normalK` paired with
    `Papers.arxiv_2103_12709.not_satisfiesNegTargetDia_empty_bot_dia`.
  - Sharp Kripke characterization of $\mathbf{K}_{\varrho_{12}}$ (and extensions):
    `satisfiesNegTargetDia_iff_satisfies_applyFormula_table2UR_12` and
    `mem_mapLogic_table2PrimeUR_12_ofNbhdFrame_toNbhd_iff`.
  - Sharp Kripke characterization of $\mathbf{K}_{\varrho_6}$ (and extensions):
    `satisfiesNegModalityDia_iff_satisfies_applyFormula_table2UR_6` and
    `mem_mapLogic_table2PrimeUR_6_ofNbhdFrame_toNbhd_iff` (alongside
    `mem_mapLogic_table2PrimeUR_18_ofNbhdFrame_toNbhd_iff` for $\mathbf{K}_{\varrho_{18}}$ on lines
    1864–1867).

## Source & Attribution

- **Title**: *Automorphisms of the Lattice of Classical Modal Logics*
- **Author(s)**: Adrian Soncodi
- **Copyright**: Copyright © 2021 Adrian Soncodi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.12709 (`arXiv:2103.12709v1`); DOI: https://doi.org/10.1007/s11225-015-9638-8; Published in *Studia Logica*, vol. 104, November 2015
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
