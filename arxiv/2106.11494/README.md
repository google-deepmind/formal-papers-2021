# Language-based Decisions (`arXiv:2106.11494v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 (`v4.36.0`) formalization of *Language-based Decisions* by Adam Bjorndahl
and Joseph Y. Halpern.

## Source & Attribution

- **Title**: Language-based Decisions
- **Authors**: Adam Bjorndahl and Joseph Y. Halpern
- **Source**: [`https://arxiv.org/abs/2106.11494`](https://arxiv.org/abs/2106.11494) (`arXiv:2106.11494v1`),
  published in *Proceedings of TARK 2021*, EPTCS 335, 2021, pp. 55–67,
  DOI [`10.4204/EPTCS.335.5`](https://doi.org/10.4204/EPTCS.335.5)
- **Copyright**: Copyright © 2021 the authors (Adam Bjorndahl and Joseph Y. Halpern), retained under
  the source license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical
  URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/),
  full legal code [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0 at
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2106_11494/`,
  `Papers/arxiv_2106_11494.lean`, and accompanying `README.md`) is an AI-generated
  adaptation translating the definitions, axioms, lemmas, and representation theorem of the
  preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope & Prerequisites

- **Scope**: Formalizes all mathematical definitions, decision-theoretic axioms, Lemmas 1–6, and
  Theorem 1 (language-based SEU representation theorem) of the compiled paper
  (`language-based_decisions.tex`, `arXiv:2106.11494v1`,
  lines 1–1223 up to `\end{document}`), together with unconditional non-degenerate joint-hypothesis
  witnesses and the non-singleton-class quotient-order counterexample and sharp repair.
- **Reusable mathematical prerequisites**:
  - `PaperLib.Logic.Propositional.Basic`: classical propositional formulas (`PropFormula`),
    Boolean and set-valued semantics, tautologies, semantic entailment, theory equivalence, and
    atomic disjunctive normal form over finite variable types (`atomFormula`, `compatibleAtoms`,
    `semEquiv_disjList_compatibleAtoms`).
  - `PaperLib.Order.Extension.AdditiveUtility`: Scott–Kraft / Blume–Easley–Halpern additive
    state-dependent utility representation theorem (`SatisfiesCancellationAlong`,
    `exists_rat_additiveUtility_along`, `exists_additiveUtility_along_iff`) via rational
    Fourier–Motzkin duality, together with finite preorder linear extensions with pinned minimal
    elements (`exists_isLinearOrder_refining_with_least`,
    `exists_isLinearOrder_prod_fst_with_fiber_least`).
  - `PaperLib.Probability.ProbabilityMassFunction.Basic`: finite probability distributions
    (`IsProbDist`).

## Formalization Notes

1. **Quotient well-order condition for language-based well-orders (`language-based_decisions.tex:484-490`, `arXiv:2106.11494v1`)**:
   In Section 2.1, the paper writes that a family of well-orders
   $\leq \; = \{\leq_\omega : \omega \in \Omega\}$ is *language-based* if the relations
   $\leqq_\omega$ on $\Omega / {\equiv}$ given by
   $[\omega_1] \leqq_\omega [\omega_2] \iff \omega_1 \leq_\omega \omega_2$ are well-defined
   well-orders with $\omega \equiv \omega' \implies \leqq_\omega \; = \; \leqq_{\omega'}$. Whenever
   $\Omega$ contains two distinct theory-equivalent states $\omega_1 \neq \omega_2$ (such as in
   the canonical model $\Omega = 2^\Phi \times 2^\Phi$ of Section 3.3 for $|\Phi| \ge 1$), well-definedness
   across identical classes $[\omega_1] = [\omega_2]$ would force both $\omega_1 \leq_\omega \omega_2$
   and $\omega_2 \leq_\omega \omega_1$, contradicting antisymmetry of $\leq_\omega$
   (`Papers.arxiv_2106_11494.not_exists_quotientRel_iff_of_theoryEquiv_ne` in `Models.lean`, and
   the concrete 5-state representation witness `Papers.arxiv_2106_11494.witness_nonSingleton_languageBasedSEURep`
   in `Witnesses.lean`). As confirmed by the paper's prose explanation (lines 504–512:
   $\equiv$-classes are $\leq_\omega$-convex intervals) and by its canonical construction in Section 3.3
   (lines 952–964), the intended requirement is that $\leqq_\omega$ matches $\leq_\omega$ on
   *distinct* equivalence classes ($[\omega_1] \neq [\omega_2] \implies ([\omega_1] \leqq_\omega
   [\omega_2] \iff \omega_1 \leq_\omega \omega_2)$), equivalently $[\omega_1] \leqq_\omega
   [\omega_2] \iff (\omega_1 \equiv \omega_2 \lor \omega_1 \leq_\omega \omega_2)$. This sharp
   formulation is formalized as `Papers.arxiv_2106_11494.IsLanguageBased` and proved equivalent to
   convexity of $\equiv$-classes plus class-invariance across distinct classes in
   `Papers.arxiv_2106_11494.isLanguageBased_iff`.
2. **Action grammar subscript (`language-based_decisions.tex:402`, `arXiv:2106.11494v1`)**:
   In Section 2, the recursive clause "$\alpha, \beta \in \mathcal{A}_{\mathcal{L}}$" is a minor
   typographical slip for $\alpha, \beta \in \mathcal{A}_F$, formalized in
   `Papers.arxiv_2106_11494.Action` (`Defs.lean`).
3. **Explicit standing assumptions and canonical centering**:
   Standing assumptions stated in prose in Sections 2.1 and 3.2–3.3—every $\varphi \in F$ is
   satisfiable (`hSat`, lines 405–407 and 422–424), $\top \in F$ (`hTop`, line 782), and $F$ contains
   all atoms and pairwise disjunctions of atoms (`hAtoms`, `hDisj`, lines 869–872)—are passed
   explicitly as parameters. In the canonical model of Section 3.3 (lines 958–968), the canonical
   selection function $c((W, W'), \varphi) = (\min_\leq(W, \varphi), W)$ satisfies exact centering on
   the diagonal $\{(W, W) \mid W \subseteq \Phi\}$ and centering up to theory equivalence everywhere
   (`canonicalSelection_select_diag_of_mem`, `canonicalSelection_theoryEquiv_of_mem`); taking a
   diagonal-supported probability measure (`diagonalProb` in
   `exists_languageBasedSEURep_with_languageBasedOrder`) ensures centering on the entire support of $\pi$.
4. **Explicit transitivity hypothesis on $\succeq$ in Lemma 4 (second clause) and Lemma 5 (Section 3.2 and Appendix A)**:
   The first clause of Lemma 4 (that each $\sqsubseteq_W$ is a total preorder extendable to a
   well-order $\leq_W$ on atoms) holds verbatim from **(SSC)** and **(Trans)**
   (`atomPreorder_isPreferenceRel`, `exists_wellOrder_extending_atomPreorder`). For the second
   clause of Lemma 4 (that $\varphi_W$ can be chosen $\leq_W$-minimal under **(Cent)**) and for
   Lemma 5 ($\mathrm{do}(\varphi) \sim_W \mathrm{do}(\varphi_{\min_\leq(W,\varphi)})$), the proofs
   in Appendix A appeal implicitly to transitivity of $\sim$ and $\sim_W$, respectively. In the
   ambient setting of Theorem 1, transitivity of $\succeq$ (and hence of $\sim$ and $\sim_W$) is
   supplied by **(Canc)** (`SatisfiesCanc.trans`). Because neither conclusion follows without
   transitivity of $\succeq$, the formalized lemmas
   (`exists_wellOrder_extending_atomPreorder_with_least`,
   `exists_wellOrder_extending_atomPreorder_with_least_of_canc`, `condIndiff_do_minAtom`,
   `condIndiff_do_minAtom_of_canc`, and `exists_wellOrder_extending_atomPreorder_and_minAtom` in
   `Axioms.lean`) take an explicit transitivity hypothesis on `R` (or `(Canc)`), matching the
   proofs in Appendix A.

## Section-to-Module Mapping

| Module | Source section (`language-based_decisions.tex`, `v1`) | Main Lean declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2106_11494/Defs.lean) | Section 2, Section 2.1, Section 3, Section 3.1, Section 3.2 | `BasicModel`, `Action`, `Action.ifThen`, `SelectionFunction`, `IsCentered`, `IsWellOrderRel`, `SelectionFunction.InducedBy`, `IsCenteredOrder`, `IsLanguageBased`, `evalAction`, `StrictPref`, `Indiff`, `expectedUtility`, `IsLanguageBasedSEURep`, `HasLanguageBasedSEURep`, `actionProfile`, `SatisfiesCanc`, `CondPref`, `CondStrictPref`, `CondIndiff`, `SatisfiesCent`, `SatisfiesSSC`, `atomPreorder`, `SatisfiesTrans` |
| [`Models.lean`](Papers/arxiv_2106_11494/Models.lean) | Section 2, Section 2.1, Section 3 (Eq. (1)), Section 3.2 and Appendix A (Lemmas 1–2) | `isTautology_iff_forall_isValidIn`, `SelectionFunction.isRich`, `isLanguageBased_iff`, `isLanguageBased_iff_monotone_quotient`, `not_all_pairs_congr_of_theoryEquiv_ne`, `not_exists_quotientRel_iff_of_theoryEquiv_ne`, `SelectionFunction.InducedBy.theoryEquiv_select`, `evalAction_ifThen_do_eq_id_and_doTop`, `IsLanguageBasedSEURep.satisfiesCent`, `exists_index_evalAction_do_eq_of_semEquiv_disjList`, `IsLanguageBasedSEURep.satisfiesSSC` |
| [`Axioms.lean`](Papers/arxiv_2106_11494/Axioms.lean) | Section 3.1, Section 3.2 and Appendix A (Lemmas 3–5) | `evalAction_eq_select_actionProfile`, `SatisfiesCanc.refl`, `SatisfiesCanc.trans`, `SatisfiesCanc.independence`, `SatisfiesCanc.indiff_of_actionProfile_eq`, `IsLanguageBasedSEURep.satisfiesCanc`, `SatisfiesCanc.condPref_iff_forall_ifThenElse`, `satisfiesSSC_iff_forall_fin_of_satisfiable`, `atomPreorder_total`, `atomPreorder_isPreferenceRel`, `exists_wellOrder_extending_atomPreorder_with_least`, `minAtom`, `condIndiff_do_minAtom` |
| [`Representation.lean`](Papers/arxiv_2106_11494/Representation.lean) | Section 3.3 (Theorem 1, Eqs. (2)–(3)), Section 3.3 and Appendix A (Lemma 6) | `inducedActPref`, `exists_stateDependentUtility`, `canonicalModel`, `canonicalOrder`, `canonicalOrder_isLanguageBased`, `canonicalSelection`, `canonicalSelection_select_eq`, `canonicalUtility`, `canonicalUtility_wellDefined`, `canonicalSEURep_of_axioms`, `exists_languageBasedSEURep`, `exists_languageBasedSEURep_with_languageBasedOrder` |
| [`Witnesses.lean`](Papers/arxiv_2106_11494/Witnesses.lean) | Non-vacuity and Section 2.1 quotient-order counterexample | `witness_nonSingleton_languageBasedSEURep`, `witness_joint_nonvacuity_representation`, `witness_isWellOrderRel_not_isLanguageBased` |
| [`../arxiv_2106_11494.lean`](Papers/arxiv_2106_11494/) | Full compiled paper | Umbrella export of `Defs`, `Models`, `Axioms`, `Representation`, and `Witnesses` |
