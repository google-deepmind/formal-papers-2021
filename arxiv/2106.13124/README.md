# Moore Machines Duality (`arXiv:2106.13124v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jacques Peyrière's paper *Moore machines duality*
(`arXiv:2106.13124v1`, `MooreMachines.tex`, including figures
`proDual.pdf`, `dual.pdf`, and `bidual.pdf`), built directly on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers inside `namespace Papers.arxiv_2106_13124`.

## Source & Attribution

- **Title**: *Moore machines duality*
- **Author(s)**: Jacques Peyrière
- **Copyright**: Copyright © 2021 Jacques Peyrière (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.13124 (`arXiv:2106.13124v1`, 2021-06-24); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical definitions, constructions, equations, worked examples
  (including the three state-transition diagrams `proDual.pdf`, `dual.pdf`, and `bidual.pdf`),
  uniqueness and minimality theorems, and substitution-to-automaton bridges in Sections 2, 3, and 4
  of `MooreMachines.tex` are formalized. Section 1 consists solely of historical introduction and
  carries no separate theorems beyond Sections 2–4.
- **Statement Discrepancies and Repairs**: Section 2.2's unpointed isomorphism condition and three
  Section 4 claims require hypotheses or adjustments noted in [Formalization Notes](#formalization-notes). For each,
  this formalization commits a counterexample theorem under standard Lean axioms together with the
  repaired theorem proving the intended mathematical conclusion in full.
- **Canonical Upstream Carriers**: Moore machines use `TauCeti.DFAO` (`TauCeti.Computability.DFAO`)
  with `DFAO.reachable`, `DFAO.restrictReachable`, `DFAO.prod`, `DFAO.mapOutput`, `DFAO.reverse`,
  and `DFAO.reindex`; words use `FreeMonoid` (`Mathlib.Algebra.FreeMonoid.Basic`); substitutions
  and automatic sequences use `WordMorphism` (`PaperLib.Combinatorics.Words.Morphic`),
  `TauCeti.UniformMorphism` (`PaperLib.Computability.AutomaticSequence.UniformMorphism`),
  `TauCeti.IsAutomatic`, and `TauCeti.paddedDigitsWord`
  (`PaperLib.Computability.AutomaticSequence.Basic`).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Actions.lean`](Papers/arxiv_2106_13124/Actions.lean) | Sections 2.1–2.3 (`MooreMachines.tex:72–159`) | `mirror`, `rightAct`, `leftAct`, `rightOutput`, `leftOutput`, `IsRightReachable`, `IsLeftReachable`, `MooreEquiv`, `MooreIso`, `UnpointedMooreIso`, `funcLeftAct`, `funcRightAct` |
| [`Duality.lean`](Papers/arxiv_2106_13124/Duality.lean) | Sections 2.3–2.4 (`MooreMachines.tex:161–247`) | `RightDualState`, `rightDual`, `LeftDualState`, `leftDual`, `rightDual_iso_leftDual`, `rightDual_mooreIso_tauCetiReverse`, `BidualState`, `bidual`, `mooreEquiv_bidual`, `tauMap`, `tauDualMap`, `bidual_card_le`, `bidual_card_eq_iff`, `bidual_iso_bidual_bidual`, `not_injective_tauDualMap_of_not_reachable` |
| [`MinimalMachine.lean`](Papers/arxiv_2106_13124/MinimalMachine.lean) | Sections 2.5 & 3 (`MooreMachines.tex:248–383`, `proDual.pdf`, `dual.pdf`, `bidual.pdf`) | `IsHappy`, `stackStep`, `runDualStack`, `stackDualMachine`, `stackDualIsoRightDual`, `stackBidualMachine`, `stackBidualIsoBidual`, `exampleM`, `exampleDual`, `exampleBidual`, `exampleM_dual_table`, `exampleM_stack_trace`, `exampleRightDualIso`, `exampleBidualIso`, `prodMachine`, `prodMachine_fst_eq_snd`, `mooreIso_of_mooreEquiv_of_iso_bidual`, `mooreIso_of_mooreEquiv_of_unpointedIso_bidual`, `minimal_card_le`, `minimal_card_eq_iff` |
| [`ConstSubstitutions.lean`](Papers/arxiv_2106_13124/ConstSubstitutions.lean) | Section 4 general & constant-length (`MooreMachines.tex:384–433`) | `wordMorphismEquivFreeMonoidEnd`, `maxSubLen`, `subProjectedSeq`, `constLenUniformMorphism`, `constLenMachine`, `isProlongable_of_constLen_of_step_zero`, `subProjectedSeq_eq_constLenMachine_compute`, `isAutomatic_subProjectedSeq`, `baseDigitsLSB`, `getElem_iterWord_eq_leftAct_baseDigitsLSB`, `bidualUniformMorphism`, `bidualWordMorphism`, `bidual_constLenMachine_card_le`, `sub_iterWord_bidual_eq`, `subProjectedSeq_bidualWordMorphism_eq_of_isProlongable`, `threeStateSub`, `threeStateMachine_bidual_card_lt` |
| [`NonConstSubstitutions.lean`](Papers/arxiv_2106_13124/NonConstSubstitutions.lean) | Section 4 non-constant-length (`MooreMachines.tex:434–474`) | `IsInsertionPadding`, `appendPad`, `paddedDFAO`, `paddedDFAOOption`, `acceptedLang`, `acceptedLangNonempty`, `path_ne_none_of_mem_acceptedLang`, `phiWeight`, `acceptedLangLen`, `sliceEnum`, `leftAct_sliceEnum_eq`, `reducedLang`, `reducedWordAt`, `leftAct_reducedWordAt_eq`, `BidualReducedState`, `bidualReduced_card_le`, `bidualSub`, `iterWord_bidualSub_map_output`, `fixedPoint_bidualSub_comp_output` |

## Source Correspondence

- **Definition 1 & Sections 2.1–2.2 (`Actions.lean`)**: `TauCeti.DFAO α Q Δ` models the 6-tuple
  $(Q, \Sigma, \Delta, \delta, \lambda, \init)$ (with `[Finite ...]` added where finiteness is used).
  Left/right word actions satisfy $w \cdot \mathscr M = \mathscr M \cdot \overline{w}$
  (`leftOutput_eq_rightOutput_mirror`). Reachability restriction `M.restrictReachable` is bridged
  via `isRightReachable_restrictReachable` and `mooreEquiv_restrictReachable`. Both pointed
  (`MooreIso`) and unpointed (`UnpointedMooreIso`) machine isomorphisms are formalized.
- **Sections 2.3–2.4 (`Duality.lean`)**: Function actions satisfy $(vw)\cdot f = v \cdot (w \cdot f)$
  (`funcLeftAct_mul`) and $f \cdot (vw) = (f \cdot v) \cdot w$ (`funcRightAct_mul`). The duals satisfy
  $w \cdot \mathscr M_\star = \mathscr M \cdot w$ (`leftOutput_rightDual`) and
  ${}_\star \mathscr M \cdot w = w \cdot \mathscr M$ (`rightOutput_leftDual`), and
  `rightDual_mooreIso_tauCetiReverse` relates `rightDual M` to `M.reverse.restrictReachable`.
  The bidual satisfies $\mathscr M^\natural \equiv \mathscr M$ (`mooreEquiv_bidual`),
  $\lambda_\star \cdot w = \tau_{\init \cdot w}$ (`rightAct_bidual_start_val`),
  $\mathrm{card}\, Q^\natural \le \mathrm{card}\, Q$ (`bidual_card_le`), equality iff
  $\mathscr M$ is reachable and $\tau$ is injective (`bidual_card_eq_iff`,
  `bidual_card_eq_iff_injective_tauMap`), and idempotence
  `bidual_iso_bidual_bidual`.
- **Sections 2.5 & 3 (`MinimalMachine.lean`)**: `stackDualMachine`, `stackLeftDualMachine`, and
  `stackBidualMachine` implement and verify the stack closure algorithm. The worked example matches
  the tables and state-transition figures `proDual.pdf` (`exampleM`), `dual.pdf` (`exampleDual`),
  and `bidual.pdf` (`exampleBidual`), proving the 9-column and 5-column tables and reducing from 3
  states to 2 (`example_bidual_strictly_smaller`). Section 3 formalizes `prodMachine`, proves
  $\mathscr B_1 = \mathscr B_2$ (`prodMachine_fst_eq_snd`), derives uniqueness up to pointed
  isomorphism even from unpointed self-bidual isomorphisms
  (`mooreIso_of_mooreEquiv_of_iso_bidual`, `mooreIso_of_mooreEquiv_of_unpointedIso_bidual`), and
  establishes global state-count minimality (`minimal_card_le`, `minimal_card_eq_iff`).
- **Section 4 (`ConstSubstitutions.lean`, `NonConstSubstitutions.lean`)**: Formalizes general
  substitution schemes, constant-length substitutions via `TauCeti.UniformMorphism`, the base-`q`
  equation $\sigma^k(a)_n = n_0 \cdots n_{k-1} \cdot a$
  (`getElem_iterWord_eq_leftAct_baseDigitsLSB`, `getElem_iterWord_eq_leftAct_digits`),
  automaticity (`isAutomatic_subProjectedSeq`), and constant-length bidual reduction
  (`subProjectedSeq_bidualWordMorphism_eq_of_isProlongable`, plus the concrete 3-to-2 example
  `threeStateMachine_bidual_card_lt`). For non-constant-length substitutions, `NonConstSubstitutions.lean`
  formalizes padded automata (`appendPad`, `IsInsertionPadding`, `paddedDFAO`, `paddedDFAOOption`),
  explicit counterexamples for the unguarded $\varphi$-ordering and arbitrary $\lambda(\omega)$
  claims, and three complete repairs (`sliceEnum`, `reducedWordAt`, and `bidualSub`).

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing
Jacques Peyrière, *Moore machines duality* (`arXiv:2106.13124v1`,
`MooreMachines.tex`). Every counterexample and repaired theorem
below builds under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Initial-State Condition in Machine Isomorphism (Section 2.2)

- **Source location**: `MooreMachines.tex:138` (`arXiv:2106.13124v1`, lines 138–142).
- **Statement discrepancy**: A bijection $\xi : Q \to Q'$ is said to define an isomorphism of
  Moore machines $\mathscr M$ and $\mathscr M'$ when $\delta'(\xi(a), j) = \xi(\delta(a), j)$ and
  $\lambda'(\xi(a)) = \lambda(a)$ for all $a \in Q$ and $j \in \Sigma$, without requiring
  $\xi(\init) = \init'$.
- **Formal counterexample**: Without $\xi(\init) = \init'$, two unpointed-isomorphic Moore
  machines—even when both satisfy the standing reachability assumption—need not be behaviorally
  equivalent; see
  `Papers.arxiv_2106_13124.UnpointedMooreIso.exists_unpointedMooreIso_not_mooreEquiv`, which
  exhibits two right-reachable 2-state machines related by the identity state bijection
  (`UnpointedMooreIso`) that produce different outputs already on the empty word.
- **Formal repair**: We provide both the pointed isomorphism
  `Papers.arxiv_2106_13124.MooreIso` (including `map_start : equiv M₁.start = M₂.start`) and the
  literal unpointed structure `Papers.arxiv_2106_13124.UnpointedMooreIso`. In Section 3.2,
  `Papers.arxiv_2106_13124.mooreIso_of_unpointedMooreIso_bidual` proves that any unpointed
  isomorphism $\mathscr M \simeq \mathscr M^\natural$ automatically satisfies
  $\xi(\init) = \init^\natural$, so Section 3.2 uniqueness
  (`Papers.arxiv_2106_13124.mooreIso_of_mooreEquiv_of_unpointedIso_bidual`) holds in full even
  when the self-biduality assumption uses `UnpointedMooreIso`, yielding a pointed `MooreIso`
  between $\mathscr M_1$ and $\mathscr M_2$.

### 2. Convergence Hypothesis $\delta(\init, 0) = \init$ for General Substitutions (Section 4)

- **Source location**: `MooreMachines.tex:406` (`arXiv:2106.13124v1`, lines 406–408).
- **Statement discrepancy**: The paper states that when $\delta(\init, 0) = \init$ (equivalently,
  $\sigma(\init)$ begins with $\init$), the sequence $(\sigma^n(\init))_{n \ge 0}$ has a limit
  $\sigma^\infty(\init)$ in $Q^{\mathbb N}$.
- **Formal counterexamples**:
  - `Papers.arxiv_2106_13124.constLen_one_not_prolongable_witness`: the identity substitution of
    constant length $q = 1$ satisfies $[\mathrm{false}] \prec_+ \sigma(\mathrm{false})$, yet
    $|\sigma^n(\mathrm{false})| = 1$ for all $n$.
  - `Papers.arxiv_2106_13124.erasing_not_prolongable_witness`: the non-uniform erasing
    substitution $\mathrm{false} \mapsto [\mathrm{false}, \mathrm{true}]$,
    $\mathrm{true} \mapsto []$ satisfies $[\mathrm{false}] \prec_+ \sigma(\mathrm{false})$ with
    $|\sigma(\mathrm{false})| = 2$, yet $|\sigma^n(\mathrm{false})| = 2$ for all $n \ge 1$.
- **Formal repair**: Infinite fixed-point statements require prolongability (`WordMorphism.IsProlongable`),
  meaning both $[\init] \prec_+ \sigma(\init)$ and $\lim_{n \to \infty} |\sigma^n(\init)| = \infty$.
  For constant-length substitutions of length $q \ge 2$,
  `Papers.arxiv_2106_13124.isProlongable_of_constLen_of_step_zero` proves that $\delta(\init, 0) = \init$
  implies `WordMorphism.IsProlongable σ i`, under which
  `Papers.arxiv_2106_13124.subProjectedSeq_bidualWordMorphism_eq_of_isProlongable` and
  `Papers.arxiv_2106_13124.isAutomatic_subProjectedSeq` hold.

### 3. Well-Order $\varphi$ on $\mathscr L'$ and the Indexing Formula $\psi(j) \cdot \init$ (Section 4)

- **Source location**: `MooreMachines.tex:454` (`arXiv:2106.13124v1`, lines 454–463 and 469–473).
- **Statement discrepancy**: On $\mathscr L' = \mathscr L \setminus \{\epsilon\}$, the paper defines
  $\varphi(w) = \sum_{0 \le j < |w|} w_j q^j$, claims that $v \prec w \iff \varphi(v) < \varphi(w)$
  is a well-order defining the $n$-th word $\psi(n)$, asserts
  $(\sigma^k(\init))_j = \psi(j) \cdot \init$ for $0 \le j < |\sigma^k(\init)|$, and remarks that
  the same analysis continues to hold for general insertion paddings (inserting $\omega$'s in
  arbitrary positions rather than appending them).
- **Formal counterexamples**:
  - *Append padding with $\delta(\init, 0) = \init$ (`MooreMachines.tex:454–463`)*: For the
    Fibonacci substitution with append padding, both $[0]$ and $[0, 0]$ belong to $\mathscr L'$
    and satisfy $\varphi([0]) = \varphi([0, 0]) = 0$
    (`Papers.arxiv_2106_13124.fibonacci_phiWeight_not_injective`), so $\varphi$ is not injective
    and $v \prec w \iff \varphi(v) < \varphi(w)$ is not a total order on $\mathscr L'$. For a
    non-prolongable 2-state substitution, $[0]$ and $[0, 0]$ tie at $\varphi = 0$ while evaluating
    to distinct states, and no map $\psi : \mathbb N \to \Sigma^*$ satisfies
    $(\sigma^k(\mathrm{false}))_0 = \psi(0) \cdot \mathrm{false}$ for both $k = 1$ and $k = 2$
    (`Papers.arxiv_2106_13124.swap_nonprolongable_phiWeight_counterexample`).
  - *General insertion padding (`MooreMachines.tex:469–473`)*: Even when insertion padding
    eliminates `0`-transitions so that $\varphi$ *is* strictly injective on $\mathscr L'$ and
    defines a unique $\varphi$-increasing enumeration $\psi$, ordering $\mathscr L'$ across all word
    lengths by $\varphi$ need not match the index order of $\sigma^k(\init)$:
    - `Papers.arxiv_2106_13124.insertionPadding_psi_counterexample` (Fibonacci with $q = 3$
      front-insertion padding): $\varphi$ is injective on $\mathscr L'$, yet every
      $\varphi$-monotone bijection $\psi : \mathbb N \to \mathscr L'$ satisfies
      $(\psi\,3) \cdot \mathrm{false} = \mathrm{true} \ne \mathrm{false} = (\sigma^3(\mathrm{false}))_3$.
    - `Papers.arxiv_2106_13124.maxSubLen_insertionPadding_psi_counterexample` (a prolongable
      2-state substitution attaining literal $q = \max_{a \in Q} |\sigma(a)| = 3$): $\varphi$ is
      injective on $\mathscr L'$, yet every $\varphi$-monotone bijection $\psi$ satisfies
      $(\psi\,5) \cdot \mathrm{false} = \mathrm{true} \ne \mathrm{false} = (\sigma^3(\mathrm{false}))_5$.
- **Formal repairs**:
  - *Fixed-length slices (valid for arbitrary insertion paddings)*: Restricting to words of fixed
    length $k$, `Papers.arxiv_2106_13124.acceptedLangLen`, $\varphi$ is strictly injective
    (`Papers.arxiv_2106_13124.phiWeight_injOn_acceptedLangLen`) and defines an order-preserving
    bijection `Papers.arxiv_2106_13124.sliceEnum` onto `Fin (σ.iterWord i k).length` such that
    `Papers.arxiv_2106_13124.leftAct_sliceEnum_eq` proves
    $\mathrm{some}\,(\sigma^k(\init)_j) = \mathrm{sliceEnum}_k(j) \cdot \init$ for every
    insertion padding.
  - *Reduced accepted language (append padding when $\sigma(\init)_0 = \init$)*: Restricting to
    accepted words with no trailing `0`, `Papers.arxiv_2106_13124.reducedLang`, makes $\varphi$
    injective (`Papers.arxiv_2106_13124.phiWeight_injOn_reducedLang`); ordering by $\varphi$ via
    `Papers.arxiv_2106_13124.reducedWordAt` restores the global formula in
    `Papers.arxiv_2106_13124.leftAct_reducedWordAt_eq` and yields an increasing bijection when
    $\sigma$ is prolongable (`Papers.arxiv_2106_13124.bijective_reducedWordAt_of_isProlongable`).

### 4. Arbitrary Choice of $\lambda(\omega) \in \Delta$ and Non-Constant-Length Bidual Substitution (Section 4)

- **Source location**: `MooreMachines.tex:448` (`arXiv:2106.13124v1`, lines 447–449 and 465–467).
- **Statement discrepancy**: The paper states that $\lambda(\omega)$ may be defined arbitrarily in
  $\Delta$ and that the bidual of the resulting left machine defines a substitution on a smaller
  alphabet equivalent to the original substitution.
- **Formal counterexample**: `Papers.arxiv_2106_13124.erasing_output_collapse_counterexample`
  exhibits a prolongable 3-state substitution with $\sigma(1) = [1]$ where setting
  $\lambda(\omega) = 1 = \lambda(1)$ forces `tauMap M (some 1) = tauMap M none`, collapsing an
  active state into the sink $\omega$. Consequently, neither the uniform $3$-letter bidual
  substitution nor deleting the sink state `tauMap M none` recovers the projected iterates of
  $\sigma$.
- **Formal repair**: Assign the sink state a distinguished output symbol outside $\Delta$ by
  working over `Option Δ` (`Papers.arxiv_2106_13124.paddedDFAOOption`, sending `some a ↦ some (out a)`
  and `none ↦ none`). Then `Papers.arxiv_2106_13124.tauMap_paddedDFAOOption_some_ne_none` separates
  every state `some a` from `none`, the reduced bidual alphabet
  `Papers.arxiv_2106_13124.BidualReducedState` satisfies
  `Nat.card (BidualReducedState M') ≤ Nat.card Q`
  (`Papers.arxiv_2106_13124.bidualReduced_card_le`), and dropping `none`-output transitions yields
  the non-constant-length substitution `Papers.arxiv_2106_13124.bidualSub`, whose finite iterates
  (`Papers.arxiv_2106_13124.iterWord_bidualSub_map_output`) and projected fixed point
  (`Papers.arxiv_2106_13124.fixedPoint_bidualSub_comp_output`) reproduce the original
  substitution exactly for any insertion padding.
