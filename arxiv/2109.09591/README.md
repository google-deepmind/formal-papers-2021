# Hypersequent Calculi for Intermediate Predicate Logics (`arXiv:2109.09591v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Takuma Imamura, Shuya Matsumoto, and Shin Quawai,
*Hypersequent Calculi for Intermediate Predicate Logics* (`arXiv:2109.09591v1`, RIMS Kokyuroku 2193
(2021) 81–89), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s, zero megatheorems, and zero conjecture assumptions.

## Formalization Notes

All formalizations target `proc.tex` (`arXiv:2109.09591v1`, RIMS
Kokyuroku 2193 (2021) 81–89). Every theorem, proposition, fact, and corollary in the paper is
mathematically sound once three minor typographical rule slips in the displayed inference tables
are given their standard formulations; each discrepancy below is paired with a compiling
counterexample on canonical carriers:

1. **Internal left-exchange rule $(\mathrm{ie\text{-}L})$ in Table 1 (`proc.tex`, line 184, `arXiv:2109.09591v1`)**:
   - *Displayed schema*:
     $$\frac{\Gamma_1, \varphi, \psi, \Gamma_2 \Rightarrow \Delta \mid G}{\Gamma_1, \psi, \psi, \Gamma_2 \Rightarrow \Delta \mid G}$$
   - *Statement discrepancy & counterexample*: The printed conclusion repeats $\psi, \psi$ rather
     than swapping $\varphi$ and $\psi$ to $\Gamma_1, \psi, \varphi, \Gamma_2 \Rightarrow \Delta
     \mid G$ (compare $(\mathrm{ie\text{-}R})$ immediately to its right on line 184). Taken
     literally with $\Gamma_1 = []$, $\varphi = \bot$, $\psi = \top$, $\Gamma_2 = []$, and
     $\Delta = [\bot]$, the premise $[\bot, \top] \Rightarrow [\bot]$ is $\mathbf{INT}$- and
     $\mathbf{CL}$-valid, whereas the printed conclusion $[\top, \top] \Rightarrow [\bot]$
     evaluates to $\bot$ in $\mathrm{Bool}$ (`Papers.arxiv_2109_09591.errata_ieL_literal_unsound`
     in `Papers/arxiv_2109_09591/Propositional.lean`).
   - *Resolution*: Formalized with the standard exchange conclusion `Γ₁ ++ ψ :: φ :: Γ₂` in
     `IntFormula.PropHyperDeriv.ieL`, `Papers.arxiv_2109_09591.FOHyperDeriv.ieL`, and
     `Papers.arxiv_2109_09591.FOSeqDeriv.ieL`.

2. **Left conjunction rule $(\land_i\text{-L})$ context in Table 1 (`proc.tex`, line 196, `arXiv:2109.09591v1`)**:
   - *Displayed schema*:
     $$\frac{\varphi_i, \Gamma \Rightarrow \Delta \mid G}{\varphi_1 \land \varphi_2 \Rightarrow \Delta \mid G}$$
   - *Statement discrepancy & counterexample*: The side antecedent $\Gamma$ is omitted from the
     printed conclusion $\varphi_1 \land \varphi_2, \Gamma \Rightarrow \Delta \mid G$. Taken
     literally with $\varphi_1 = \varphi_2 = \top$, $\Gamma = [\bot]$, and $\Delta = [\bot]$, the
     premise $[\top, \bot] \Rightarrow [\bot]$ is derivable in $\mathbf{HLJ}$ and $\mathbf{HLK}$
     from $(\mathrm{Bot})$ and $(\mathrm{iw\text{-}L})$, whereas the printed conclusion
     $[\top \land \top] \Rightarrow [\bot]$ evaluates to $\bot$ in $\mathrm{Bool}$, contradicting
     Fact 1.1(1) and Fact 1.2(1) (`Papers.arxiv_2109_09591.errata_andL_literal_unsound` in
     `Papers/arxiv_2109_09591/Propositional.lean`).
   - *Resolution*: Formalized with $\Gamma$ preserved (`φ₁.and φ₂ :: Γ`) in
     `IntFormula.PropHyperDeriv.andL₁`/`andL₂`, `Papers.arxiv_2109_09591.FOHyperDeriv.andL₁`/
     `andL₂`, and `Papers.arxiv_2109_09591.FOSeqDeriv.andL₁`/`andL₂`.

3. **Eigenvariable side conditions on $(\exists\text{-L}_{\mathrm{m}})$, $(\forall\text{-R}_{\mathrm{mm}})$, and $(\forall\text{-R}_{\mathrm{sm}})$ (`proc.tex`, lines 337, 625, and 629, `arXiv:2109.09591v1`)**:
   - *Displayed schemas*: The displayed rules
     $$\frac{\varphi, \Gamma \Rightarrow \Delta \mid G}{\exists x \varphi, \Gamma \Rightarrow \Delta \mid G}\;(\exists\text{-L}_{\mathrm{m}}), \qquad \frac{\Gamma \Rightarrow \Delta, \varphi \mid G}{\Gamma \Rightarrow \Delta, \forall x \varphi \mid G}\;(\forall\text{-R}_{\mathrm{mm}}), \qquad \frac{\Gamma \Rightarrow \Delta, \varphi}{\Gamma \Rightarrow \Delta, \forall x \varphi}\;(\forall\text{-R}_{\mathrm{sm}})$$
     omit repeating the eigenvariable freshness side condition ("where $x$ does not freely occur in
     the lower hypersequent/sequent"), which is stated explicitly for $(\forall\text{-R}_{\mathrm{ms}})$
     on line 307 and used in the soundness argument on lines 339–345.
   - *Statement discrepancy & counterexample*: Without $x \notin \mathrm{FV}(\Gamma, \Delta, G)$
     (respectively $x \notin \mathrm{FV}(\Gamma, \Delta)$), the derivable identity $[Q(x)]
     \Rightarrow [Q(x)]$ yields $[\exists x Q(x)] \Rightarrow [Q(x)]$ under
     $(\exists\text{-L}_{\mathrm{m}})$ and $[Q(x)] \Rightarrow [\forall x Q(x)]$ under
     $(\forall\text{-R}_{\mathrm{mm}})$/$(\forall\text{-R}_{\mathrm{sm}})$, both of whose open
     interpretations and universal closures fail in $\forall\mathbf{GD}$ on a single-world
     two-element ($\mathrm{Bool}$) constant-domain Kripke model
     (`Papers.arxiv_2109_09591.errata_quantifier_unrestricted_unsound` in
     `Papers/arxiv_2109_09591/StrongSoundness.lean`).
   - *Resolution*: Formalized with the standard eigenvariable freshness side conditions in
     `Papers.arxiv_2109_09591.FOHyperDeriv.exLM`, `FOHyperDeriv.allRMm`, `FOHyperDeriv.allRSm`,
     and `Papers.arxiv_2109_09591.FOSeqDeriv.allRSm`.

## Source & Attribution

- **Title**: *Hypersequent Calculi for Intermediate Predicate Logics*
- **Author(s)**: Takuma Imamura, Shuya Matsumoto, Shin Quawai
- **Copyright**: Copyright © 2021 Takuma Imamura, Shuya Matsumoto, Shin Quawai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.09591 (`arXiv:2109.09591v1`); RIMS Kokyuroku 2193 (2021) 81-89
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Canonical Carriers

The formalization is built on canonical, universe-polymorphic propositional and first-order
intuitionistic logic carriers in `PaperLib` (and `Mathlib.ModelTheory.Syntax` /
`Mathlib.ModelTheory.Semantics`):

- `PaperLib.Logic.Intuitionistic.Hypersequent`: propositional hypersequents (`IntFormula.Sequent`,
  `IntFormula.Hypersequent`), Avron's hypersequent calculi `HLK`, `HLJ`, `HLJ'`, and communication
  `(com)`, `GDProvable`, and algebraic / upward-linear Kripke soundness and completeness.
- `PaperLib.Logic.Intuitionistic.Predicate.Syntax`: first-order intuitionistic bounded formulas
  (`FirstOrder.Language.IntBoundedFormula`, `IntFormula`, `IntSentence`), variable abstraction
  (`abstractVar`), substitution (`substLast`, `substIdx`), universal closures (`alls`,
  `univCloseList`), and intermediate predicate schemas (`cdFormula`, `frobeniusFormula`,
  `dummettFormula`, `gdmFormula`).
- `PaperLib.Logic.Intuitionistic.Predicate.Hilbert`: Hilbert deduction
  (`IntBoundedFormula.Provable`), `.alls`-closed schema families (`linSchemas`, `cdSchemas`,
  `gdmSchemas`, `dneSchemas`), deductive provability predicates (`IntFOProvable`, `LinFOProvable`,
  `GdFOProvable`, `ClFOProvable`), and deduction / generalization metatheorems.
- `PaperLib.Logic.Intuitionistic.Predicate.Kripke`: expanding-domain and constant-domain Kripke
  models (`IntKripkeCarrier`, `IsIntKripke`, `IsConstantDomain`), persistent forcing (`Forces`),
  upward-linear, constant-domain, and symmetric-frame soundness, and countermodel separations
  (`cdCounterCarrier`, `forkCounterCarrier`, `dneCounterCarrier`).

All paper-specific declarations live strictly inside `namespace Papers.arxiv_2109_09591` across
seven modules re-exported by `Papers/arxiv_2109_09591.lean`:

- `Papers/arxiv_2109_09591/Defs.lean`: first-order sequents (`FOSequent`), hypersequents
  (`FOHypersequent`), formula interpretations (`FOSequent.toFormula`, `FOHypersequent.toFormula`),
  parametric derivation system (`FOHyperRules`, `FOHyperDeriv`, `FOHyperProves`,
  `FOHyperDerivFrom`), and all rule configurations (`forallHlkBaseRules`, `forallHlkRules`,
  `forallHljRules` through `forallHlj'AllRMmExLMComRules`).
- `Papers/arxiv_2109_09591/Propositional.lean`: Section 1–3 propositional calculi and theorems
  (Facts 1.1, 1.2, 1.3; right- and left-splitting calculi `HLJ' + (rs)` and `HLJ' + (ls)`, Theorems
  2.1(1), 2.3(1), 2.4, 2.6(1), Corollaries 2.2(1), 2.5(1); Remark 3.5 propositional strong
  soundness and counterexamples; Table 1 discrepancy counterexamples `errata_ieL_literal_unsound`
  and `errata_andL_literal_unsound`).
- `Papers/arxiv_2109_09591/RuleBridges.lean`: Hilbert-calculus soundness bridges for `(com)`,
  `(rs)` (`rsFormula`, `provable_rsFormula_of_lin`), `(ls)`, and quantifier rules `(∀-R_ss)`,
  `(∃-L_s)`, `(∀-R_ms)`, `(∃-L_m)`, `(∀-R_mm)`, `(∀-R_sm)`, `(∀-L)`, and `(∃-R)`.
- `Papers/arxiv_2109_09591/FirstOrderSoundness.lean`: soundness of all first-order hypersequent
  calculi (`foHyperDeriv_sound`, `foHyperProves_sound`, `foHyperProves_sound_univCloseList`),
  covering Fact 1.4(1–2), Fact 1.5(1–2), Section 1 `(∃-L_m) + (com)` soundness, Remark 1.7 Frobenius
  provability, Theorems 2.3(2) & 2.6(2), Theorem 3.2(1–2), Section 4 `(∀-R_mm)` / `(∀-R_sm)`
  soundness, and classical `∀HLK` soundness.
- `Papers/arxiv_2109_09591/SeqDefs.lean`: Gentzen/Maehara first-order sequent calculus (`FOSeqRules`,
  `forallLkBaseRules`, `forallLkRules`, `forallLjRules`, `forallLj'Rules`, `forallLj'AllRSmRules`,
  `FOSeqDeriv`, `FOSeqProves`), complexity measures (`steps`, `weight`, `formulaCount`, `symSize`),
  weakening/permutation admissibility, and embedding into `FOHyperDeriv`.
- `Papers/arxiv_2109_09591/FirstOrderCompleteness.lean`: explicit hypersequent derivations (`CD` in
  `∀HLJ + (∀-R_ms) + (com)` and `∀HLJ' + (∀-R_ms) + (rs)`, Frobenius in `∀HLJ + (∃-L_m) + (com)`
  and `∀HLJ`, `LIN` and `GDM` in predicate calculi), completeness of `∀HLJ`/`∀HLJ'` (Fact 1.4(3)),
  `+(∀-R_ms)+(∃-L_m)` (Section 1.2), `+(∀-R_ms)+(com)` (Fact 1.5(3)), `+(∀-R_ms)+(rs)` (Corollary
  2.2(2)), `+(∀-R_ms)+(ls)` (Corollary 2.5(2)), `+(com)` (Theorem 3.1), universe-polymorphic
  non-derivability/non-admissibility of `(∀-R_ms)` (Corollary 3.3), Section 4 completeness with
  `(∀-R_mm)`/`(∀-R_sm)`, and the global-to-local variable conversion correspondence
  (`sec4_global_to_local_iff_cd`).
- `Papers/arxiv_2109_09591/StrongSoundness.lean`: constructive step-, formula-count-, and
  symbol-size-nonincreasing proof extraction (`foHyperDeriv_extract_foSeqDeriv`), Theorem 3.4 strong
  soundness of `∀HLJ + (∀-R_ms) + (∃-L_m)` and `∀HLJ' + (∀-R_ms) + (∃-L_m)`
  (`thm_3_4_strong_soundness`), Remark 3.5 strong soundness for `∀HLK`, `∀HLJ`, and `∀HLJ'` and
  one-world Kripke countermodels (`rem_3_5_fo_strong_soundness`, `rem_3_5_fo_not_strong_sound`,
  `errata_quantifier_unrestricted_unsound`), and Section 4 equivalence between
  `∀HLJ' + (∀-R_mm) + (∃-L_m)` and `∀LJ' + (∀-R_sm)` (`sec4_proves_iff_seq`,
  `sec4_strong_soundness_allRMm_exLM`).

## Theorem Correspondence

| Source Reference (`proc.tex`) | Statement Summary | Lean Declaration (`Papers.arxiv_2109_09591`) | Module | Hypotheses | Conjectures | Axioms |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Fact 1.1 (`line 204`) | Soundness and completeness of `HLK` wrt `CL` | `fact_1_1_hlk` | `Propositional.lean` | none | none | standard Lean axioms |
| Fact 1.2 (`line 223`) | Soundness and completeness of `HLJ` and `HLJ'` wrt `INT` | `fact_1_2_hlj` | `Propositional.lean` | none | none | standard Lean axioms |
| Fact 1.3 (`cor:HLJ+com-is-GD`, `line 246`) | Soundness and completeness of `HLJ + (com)` and `HLJ' + (com)` wrt `GD` | `fact_1_3_hlj_com` | `Propositional.lean` | none | none | standard Lean axioms |
| Fact 1.4 (`fact:HLJ1-is-INT1`, `line 288`) | Soundness and completeness of `∀HLJ` and `∀HLJ'` wrt `∀INT` | `fact_1_4_sound`, `fact_1_4_complete` | `FirstOrderSoundness.lean`, `FirstOrderCompleteness.lean` | `[Infinite α]` on completeness (fresh eigenvariable supply) | none | standard Lean axioms |
| Fact 1.5 (`fact:HLJ1+com-is-GD1`, `line 315`) | Soundness and completeness of `∀HLJ + (∀-R_ms) + (com)` and `∀HLJ' + (∀-R_ms) + (com)` wrt `∀GD` | `fact_1_5_sound`, `deriv_cd_allRMs_com_fresh`, `deriv_cd_allRMs_com`, `fact_1_5_complete` | `FirstOrderSoundness.lean`, `FirstOrderCompleteness.lean` | `[Infinite α]` on completeness (or explicit fresh `x ∉ FV(φ, ψ)`) | none | standard Lean axioms |
| Sec. 1 `(∃-L_m) + (com)` (`line 346`) | Soundness of `∀HLJ' + (∃-L_m) + (com)` wrt `∀GD` | `sec1_exLM_com_sound` | `FirstOrderSoundness.lean` | none | none | standard Lean axioms |
| Remark 1.7 (`line 352`) | Derivation of Frobenius law in `∀HLJ + (∃-L_m) + (com)` and its `∀INT`-provability | `rem_1_7_deriv_frobenius_exLM_com_fresh`, `rem_1_7_deriv_frobenius_exLM_com`, `rem_1_7_frobenius_hlj`, `rem_1_7_frobenius_int_valid` | `FirstOrderCompleteness.lean`, `FirstOrderSoundness.lean` | `[Infinite α]` (or explicit fresh `x ∉ FV(φ, ψ)`) for Gentzen derivations | none | standard Lean axioms |
| Sec. 1.2 Summary (`line 384`) | Completeness of `∀HLJ + (∀-R_ms) + (∃-L_m)` and `∀HLJ' + (∀-R_ms) + (∃-L_m)` wrt `∀INT` | `sec1_allRMs_exLM_complete` | `FirstOrderCompleteness.lean` | `[Infinite α]` | none | standard Lean axioms |
| Theorem 2.1 (`line 401`) | `HLJ' + (rs) ⊢ ⇒ LIN` and `∀HLJ' + (∀-R_ms) + (rs) ⊢ ⇒ CD` | `thm_2_1_prop_rs`, `thm_2_1_fo_rs_cd_fresh`, `thm_2_1_fo_rs_cd` | `Propositional.lean`, `FirstOrderCompleteness.lean` | `[Infinite α]` (or explicit fresh `x ∉ FV(φ, ψ)`) in part 2 | none | standard Lean axioms |
| Corollary 2.2 (`line 419`) | Completeness of `HLJ' + (rs)` wrt `GD` and `∀HLJ' + (∀-R_ms) + (rs)` wrt `∀GD` | `cor_2_2_prop_rs`, `cor_2_2_fo_rs_complete` | `Propositional.lean`, `FirstOrderCompleteness.lean` | `[Infinite α]` in part 2 | none | standard Lean axioms |
| Theorem 2.3 (`line 426`) | Soundness of `HLJ' + (rs)` wrt `GD` and `∀HLJ' + (∀-R_ms) + (rs)` wrt `∀GD` | `thm_2_3_prop_rs`, `thm_2_3_fo_rs_sound` | `Propositional.lean`, `FirstOrderSoundness.lean` | none | none | standard Lean axioms |
| Theorem 2.4 (`line 451`) | `HLJ' + (ls)` proves generalized De Morgan's law `GDM` | `thm_2_4_prop_ls`, `deriv_gdm_ls` | `Propositional.lean`, `FirstOrderCompleteness.lean` | none | none | standard Lean axioms |
| Corollary 2.5 (`line 460`) | Completeness of `HLJ' + (ls)` wrt `GD` and `∀HLJ' + (∀-R_ms) + (ls)` wrt `∀INT + LIN` | `cor_2_5_prop_ls`, `cor_2_5_fo_ls_complete` | `Propositional.lean`, `FirstOrderCompleteness.lean` | `[Infinite α]` in part 2 | none | standard Lean axioms |
| Theorem 2.6 (`line 470`) | Soundness of `HLJ' + (ls)` wrt `GD` and `∀HLJ' + (∀-R_ms) + (ls)` wrt `∀GD` | `thm_2_6_prop_ls`, `thm_2_6_fo_ls_sound` | `Propositional.lean`, `FirstOrderSoundness.lean` | none | none | standard Lean axioms |
| Theorem 3.1 (`line 495`) | Completeness of `∀HLJ + (com)` and `∀HLJ' + (com)` wrt `∀INT + LIN` | `thm_3_1_com_complete` | `FirstOrderCompleteness.lean` | `[Infinite α]` | none | standard Lean axioms |
| Theorem 3.2 (`line 504`) | Soundness of `∀HLJ + (com)` and `∀HLJ' + (com)` wrt `∀INT + LIN` | `thm_3_2_com_sound` | `FirstOrderSoundness.lean` | none | none | standard Lean axioms |
| Corollary 3.3 (`line 518`) | `(∀-R_ms)` is not derivable in `∀HLJ` or `∀HLJ'` (and not admissible with `(com)`) | `cor_3_3_allRMs_not_derivable_instance`, `cor_3_3_allRMs_not_derivable`, `cor_3_3_allRMs_not_admissible_with_com` | `FirstOrderCompleteness.lean` | `[Nonempty α]` | none | standard Lean axioms |
| Theorem 3.4 (`thm:strong-soundness`, `line 530`) | Strong soundness of `∀HLJ + (∀-R_ms) + (∃-L_m)` and `∀HLJ' + (∀-R_ms) + (∃-L_m)` via proof extraction to `∀LJ`/`∀LJ'` | `foHyperDeriv_extract_foSeqDeriv`, `thm_3_4_extract_single`, `thm_3_4_extract_multi`, `thm_3_4_strong_soundness` | `StrongSoundness.lean` | none | none | standard Lean axioms |
| Remark 3.5 (`line 608`) | Strong soundness holds for `HLK`/`HLJ`/`HLJ'`/`∀HLK`/`∀HLJ`/`∀HLJ'`, and fails with `(com)`, `(rs)`, or `(ls)` | `rem_3_5_prop_strong_soundness`, `rem_3_5_prop_not_strong_sound`, `rem_3_5_fo_strong_soundness`, `rem_3_5_fo_not_strong_sound` | `Propositional.lean`, `StrongSoundness.lean` | `p ≠ q` (propositional counterexample) | none | standard Lean axioms |
| Sec. 4 `(∀-R_mm)` & `(∀-R_sm)` (`lines 621–636`) | Soundness, completeness, and proof extraction equivalence between `∀HLJ' + (∀-R_mm) + (∃-L_m)` and `∀LJ' + (∀-R_sm)` for `∀INT + CD` | `sec4_allRMm_exLM_sound`, `sec4_allRSm_sound`, `sec4_allRSm_complete`, `sec4_allRMm_exLM_complete`, `sec4_proves_iff_seq`, `sec4_strong_soundness_allRMm_exLM` | `FirstOrderSoundness.lean`, `FirstOrderCompleteness.lean`, `StrongSoundness.lean` | `[Infinite α]` on completeness | none | standard Lean axioms |
| Sec. 4 Global-to-Local Conversion (`lines 644–661`) | Equivalence of global-to-local translation rule on `⇒ φ \| ⇒ ψ(x)` (`x ∉ FV(φ)`) with `CD` | `FOHypersequent.toGlobalFormula`, `FOHypersequent.toLocalFormula`, `sec4_global_to_local_iff_cd` | `FirstOrderCompleteness.lean` | `[DecidableEq α]`, `x ∉ φ.freeVarFinset` | none | standard Lean axioms |

## Open Problems in the Source Paper

The source paper states five open problems for future research (not asserted as proved theorems):

- **Problem 1.6** (`proc.tex` line 348): Does $\forall\mathbf{HLJ}' + (\exists\text{-L}_{\mathrm{m}}) + (\mathrm{com}) \vdash \Rightarrow \mathbf{CD}$?
- **Problem 2.7** (`proc.tex` line 485): Decide the exact deductive strength of $\forall\mathbf{HLJ}' + (\forall\text{-R}_{\mathrm{ms}}) + (\mathrm{ls})$ between $\forall\mathbf{INT} + \mathbf{LIN}$ and $\forall\mathbf{GD}$.
- **Problem 4.1** (`proc.tex` line 637): Find a well-behaved hypersequent calculus for $\forall\mathbf{INT} + \mathbf{CD}$ where $\mathbf{CD}$ is formulated as a structural rule, with cut elimination and Craig interpolation.
- **Problem 4.2** (`proc.tex` line 679): Develop hypersequent calculi with explicit global and local variables (`share` / `unshare` rules).
- **Problem 4.3** (`proc.tex` line 693): Develop a dependently typed hyper-lambda calculus corresponding to $\forall\mathbf{INT} + \mathbf{CD}$.
