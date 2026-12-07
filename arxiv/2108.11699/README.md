# P$\rho$Log: A System for Rule-Based Programming (`arXiv:2108.11699v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Besik Dundua, *"P$\rho$Log: a system for rule-based programming"* (`arXiv:2108.11699v2`, DOI: `10.35011/risc.21-16`).

## Formalization Notes

The notes below record two minor illustrative example discrepancies in Besik Dundua, *"P$\rho$Log: a system for rule-based programming"* (`arXiv:2108.11699v2`), together with their machine-checked Lean 4 counterexamples and repaired characterizations.

### 1. Context-Function Matching Example in Section 2 (`main.tex`, p. 2, l. 102)

- **Source location (`arXiv:2108.11699v2`)**: Section 2 (*"The P$\rho$Log language"*), page 2, line 102:
  > *"Similarly, the term `c_X(f_Y(a))` matches the term `f(a,g(a))` with the matchers `{c_X` $\mapsto$ `f(hole,g(a)), f_Y` $\mapsto$ `f}` and `{c_X` $\mapsto$ `f(a,g(hole)), f_Y` $\mapsto$ `g}`."*
- **Note**:
  Under the definition of context application in Section 2 (p. 2, l. 96: replacing `hole` in `C` with the argument term `t`), applying a substitution $\sigma$ to the term $\mathtt{c\_X(f\_Y(a))}$ replaces the single `hole` of $\sigma(\mathtt{c\_X})$ by the compound term $\sigma(\mathtt{f\_Y})(\mathtt{a})$ rather than by the constant $\mathtt{a}$:
  - For $\sigma_1 = \{\mathtt{c\_X} \mapsto \mathtt{f(hole, g(a))},\ \mathtt{f\_Y} \mapsto \mathtt{f}\}$, replacing `hole` in $\mathtt{f(hole, g(a))}$ by $\mathtt{f(a)}$ yields $\mathtt{f(f(a), g(a))} \neq \mathtt{f(a, g(a))}$.
  - For $\sigma_2 = \{\mathtt{c\_X} \mapsto \mathtt{f(a, g(hole))},\ \mathtt{f\_Y} \mapsto \mathtt{g}\}$, replacing `hole` in $\mathtt{f(a, g(hole))}$ by $\mathtt{g(a)}$ yields $\mathtt{f(a, g(g(a)))} \neq \mathtt{f(a, g(a))}$.
  In $\mathtt{f(a, g(a))}$, the only unary subterm of the form $h(\mathtt{a})$ is $\mathtt{g(a)}$ at the second argument position (with context $\mathtt{f(a, hole)}$ and function symbol $h = \mathtt{g}$), whereas the two contexts $\mathtt{f(hole, g(a))}$ and $\mathtt{f(a, g(hole))}$ are the two context decompositions around the constant occurrences of $\mathtt{a}$ (matching the pattern $\mathtt{c\_X(a)}$).
- **Lean 4 evaluation and repaired characterizations (`Papers/arxiv_2108_11699/Language.lean`)**:
  - `Papers.arxiv_2108_11699.RhoLog.applyTerm_matcherCtx₁_patCtxMatch` and `Papers.arxiv_2108_11699.RhoLog.applyTerm_matcherCtx₂_patCtxMatch`: verify that $\sigma_1(\mathtt{c\_X(f\_Y(a))}) = \mathtt{f(f(a), g(a))}$ and $\sigma_2(\mathtt{c\_X(f\_Y(a))}) = \mathtt{f(a, g(g(a)))}$.
  - `Papers.arxiv_2108_11699.RhoLog.isTermMatcher_matcherCtxActual` and `Papers.arxiv_2108_11699.RhoLog.applyCtx_symApp_eq_targetCtxMatch_iff`: prove that for any single-hole context $C$ (`C.IsContext`) and symbol $h$, $C[h(\mathtt{a})] = \mathtt{f(a, g(a))}$ holds if and only if $C = \mathtt{f(a, hole)}$ and $h = \mathtt{g}$.
  - `Papers.arxiv_2108_11699.RhoLog.isTermMatcher_matcherCtx₁_patCtxConstMatch`, `Papers.arxiv_2108_11699.RhoLog.isTermMatcher_matcherCtx₂_patCtxConstMatch`, and `Papers.arxiv_2108_11699.RhoLog.applyCtx_symConst_eq_targetCtxMatch_iff`: prove that for the pattern $\mathtt{c\_X(a)}$, $C[\mathtt{a}] = \mathtt{f(a, g(a))}$ holds for a single-hole context $C$ if and only if $C = \mathtt{f(hole, g(a))}$ or $C = \mathtt{f(a, g(hole))}$.

### 2. Approximation Degree in Example 3 Query 3 (`main.tex`, p. 6, ll. 235–240)

- **Source location (`arXiv:2108.11699v2`)**: Section 4 (*"Examples"*), Example 3 (*"Using proximity"*), page 6, lines 235–240:
  > *"Due to nontransitivity of proximity relations and the fact that matching finds the first proximal pair (from the left), the order of sequence elements affects the answer. For instance, if we put `a` at the end, we get*
  > ```
  > ?(merge_all_proximals:: (b,d,b,c,a) ==> s_Ans, 0.5, Degree, Result).
  > Degree = 0.6,
  > Result = [s_Ans --> (d,c,a)];
  > false.
  > ```
  > *"*
- **Note**:
  In Example 3, the proximity relation on $\{\mathtt{a}, \mathtt{b}, \mathtt{c}, \mathtt{d}\}$ has $R(\mathtt{a}, \mathtt{b}) = 0.6$, $R(\mathtt{b}, \mathtt{c}) = 0.8$, and $R(x, x) = 1.0$ for every symbol $x$. For the clause
  `merge_proximals :: (s_X, i_X, s_Y, i_Y, s_Z) ==> (s_X, s_Y, i_Y, s_Z) :- prox :: i_X ==> i_Y`
  evaluated on `(b, d, b, c, a)` at threshold $\lambda = 0.5$:
  1. Under **strict leftmost-pair matching** (minimizing the prefix `s_X` first and the middle segment `s_Y` second), the first element $\mathtt{i\_X} = \mathtt{b}$ (with $\mathtt{s\_X} = \mathtt{eps}$) pairs with its first $0.5$-proximal successor $\mathtt{i\_Y} = \mathtt{b}$ at index 3 (with $\mathtt{s\_Y} = \mathtt{d}$ and $\mathtt{s\_Z} = (\mathtt{c}, \mathtt{a})$) at proximity degree $R(\mathtt{b}, \mathtt{b}) = 1.0 \ge 0.5$, reducing `(b, d, b, c, a)` to `(d, b, c, a)`. In the second step on `(d, b, c, a)`, $\mathtt{i\_X} = \mathtt{b}$ pairs with its first $0.5$-proximal successor $\mathtt{i\_Y} = \mathtt{c}$ (with $\mathtt{s\_Y} = \mathtt{eps}$ and $\mathtt{s\_Z} = \mathtt{a}$) at degree $R(\mathtt{b}, \mathtt{c}) = 0.8 \ge 0.5$, yielding the normal form `(d, c, a)` with accumulated degree $\min(1.0, 0.8) = 0.8 \neq 0.6$.
  2. Under **border-pair matching** (minimizing the leading prefix `s_X` first and the trailing suffix `s_Z` second), the first element $\mathtt{i\_X} = \mathtt{b}$ pairs with the rightmost $0.5$-proximal element $\mathtt{i\_Y} = \mathtt{a}$ (with $\mathtt{s\_Z} = \mathtt{eps}$) at degree $R(\mathtt{b}, \mathtt{a}) = 0.6$, and in the second step on `(d, b, c, a)` the remaining $\mathtt{b}$ again pairs with $\mathtt{a}$ at degree $0.6$, yielding `(d, c, a)` with accumulated degree $\min(0.6, 0.6) = 0.6$ and reproducing all four transcripts of lines 224–245 verbatim.
- **Lean 4 evaluation and repaired characterizations (`Papers/arxiv_2108_11699/Proximity.lean`)**:
  - `Papers.arxiv_2108_11699.RhoLog.mergeAllLeftmost_bdbca_degHalf` and `Papers.arxiv_2108_11699.RhoLog.mergeAllLeftmost_bdbca_degHalf_snd_ne`: prove that under strict leftmost-pair selection (`Papers.arxiv_2108_11699.RhoLog.mergeAllLeftmost`), `[b, d, b, c, a]` at threshold `1/2` evaluates to `([d, c, a], 4/5)` with accumulated degree $4/5 \neq 3/5$.
  - `Papers.arxiv_2108_11699.RhoLog.mergeAllBorder_abdbc_degHalf`, `Papers.arxiv_2108_11699.RhoLog.mergeAllBorder_abdbc_degSevenTenths`, `Papers.arxiv_2108_11699.RhoLog.mergeAllBorder_bdbca_degHalf`, and `Papers.arxiv_2108_11699.RhoLog.mergeAllBorder_bdbca_degSevenTenths`: prove that border-pair selection (`Papers.arxiv_2108_11699.RhoLog.mergeAllBorder`) reproduces all four query outputs and degrees in Example 3, including `([d, c, a], 3/5)` on `[b, d, b, c, a]` at threshold `1/2`.
  - `Papers.arxiv_2108_11699.RhoLog.hasNormalForm_bdbca_degHalf_iff` and `Papers.arxiv_2108_11699.RhoLog.mergeProxPath_bdbca_degHalf_iff`: prove that every nondeterministic reduction of `[b, d, b, c, a]` to normal form at threshold `1/2` terminates at `[d, c, a]`, and that a graded derivation path achieves degree $d$ if and only if $d = 3/5$ (`0.6`) or $d = 4/5$ (`0.8`).

## Source & Attribution

- **Title**: P$\rho$Log: a system for rule-based programming
- **Author**: Besik Dundua (Kutaisi International University; Ilia Vekua Institute of Applied Mathematics, Ivane Javakhishvili Tbilisi State University)
- **Copyright**: Copyright © 2021 Besik Dundua, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2108.11699 (`arXiv:2108.11699v2`, published in *RISC Report Series* 21-16, 2021-08-26, DOI: https://doi.org/10.35011/risc.21-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided on an "as-is" and "as-available" basis without warranties or representations of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2108_11699/` (`Papers/arxiv_2108_11699.lean`, `Papers/arxiv_2108_11699/Language.lean`, `Papers/arxiv_2108_11699/Proximity.lean`, `Papers/arxiv_2108_11699/Strategies.lean`) together with `Papers/arxiv_2108_11699/README.md` constitute an AI-generated formalization adapted from `arXiv:2108.11699v2` by translating its mathematical definitions, operational semantics, rewriting strategies, and examples into machine-checked Lean 4 declarations and proofs. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope & Verification

All definitions, theorems, and concrete example evaluations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms. All paper declarations reside in `namespace Papers.arxiv_2108_11699.RhoLog`:

- **Unranked terms, contexts, sequences, substitutions, matching, and $\rho$-clauses** (`Papers/arxiv_2108_11699/Language.lean`):
  Formalizes unranked terms `Term`, sequence items `SeqItem`, raw binary sequence expressions `RawSeq`, flattening `RawSeq.flatten`, and the free-monoid equivalence `RawSeqEquiv` (`rawSeqEquiv_iff_flatten_eq`); hole counting (`Term.holeCount`, `seqHoleCount`), hole-free terms/sequences (`Term.IsHoleFree`, `IsHoleFreeSeq`), contexts (`Term.IsContext`), and context application (`Term.applyCtx`) with the multiplicative hole-count law `Term.holeCount_applyCtx`; four-sorted cofinite-support substitutions `Subst` and their actions `Subst.applyTerm` and `Subst.applySeq` preserving hole counts (`Subst.holeCount_applyTerm`) and distributing over context application (`Subst.applyTerm_applyCtx`); ground expressions (`Term.IsGround`, `IsGroundSeq`), matching problems (`IsSeqMatcher`, `IsTermMatcher`), $\rho$-atoms (`RhoAtom`), well-constrained regular constraint lists (`IsWellConstrained`), well-modedness (`RhoAtom.IsWellModed`), $\rho$-literals (`RhoLiteral`), $\rho$-clauses (`RhoClause`), leftmost operational query resolution (`resolveSelectedAtom`), and Example 2 contextual term rewriting (`RewriteStep`, `Term.preorderDecomps`, `rewriteStepLeftmostOuter`).
- **Fuzzy proximity relations and approximate duplicate merging** (`Papers/arxiv_2108_11699/Proximity.lean`):
  Formalizes unit-interval fuzzy proximity relations (`IsProximityRel`), crisp equality proximity (`crispProx`), threshold $\lambda$-cuts (`proxCut`) connected to `FuzzySet.LFuzzySet.weakCut`, reduction of degree-`1` proximity `proxCut R 1` to crisp equality (`IsProximityRel.proxCut_one_iff`), Gödel minimum sequence proximity lifting (`listProx`, `IsProximityRel.listProx`), one-step approximate duplicate deletion (`MergeProxStep`), strong normalization (`isTerminating_mergeProxStep`), pairwise normal-form characterization (`isNormalForm_mergeProxStep_iff`), right-retaining crisp deduplication and global confluence at threshold `1` (`dedupRight`, `IsProximityRel.isConfluent_mergeProxStep_one`), minimum-graded derivations (`MergeProxPath`), deterministic leftmost (`mergeAllLeftmost`) and border (`mergeAllBorder`) normal-form evaluators, and the complete Example 3 analysis on `ProxSym`.
- **Predefined strategy combinators and bubble sort** (`Papers/arxiv_2108_11699/Strategies.lean`):
  Formalizes backtracking sequence strategies (`SeqStrategy`), relational semantics (`SeqStrategy.Rel`), failure (`SeqStrategy.Fails`), identity (`stratId`), sequence proximity (`stratProxRel`) with `IsProximityRel.stratProxRel_one_iff` identifying `prox(1)` and `id`, binary and variadic sequential composition (`stratSeq`, `stratCompose`), nondeterministic choice (`stratChoice`), committed first-non-failing selection (`stratFirstAll`, `stratFirstOne`), normal-form iteration (`stratNfDet`, `stratNfOfStep`), coordinatewise sequence mapping (`stratMap`), and Example 1 adjacent-inversion sorting (`SwapStep`, `inversionCount`, `SwapStep.inversionCount_eq`, `isTerminating_swapStep`, `hasNormalForm_swapStep_iff`, `isConfluent_swapStep`, `bubbleSortStrat`, `bubbleSortStrat_example`).

## Section-to-Module Mapping

| Source section (`arXiv:2108.11699v2`) | Lean 4 module | Key declarations (in `Papers.arxiv_2108_11699.RhoLog`) |
|:--- |:--- |:--- |
| Section 1: *Brief overview* (pp. 1–2) | `Papers/arxiv_2108_11699.lean` | Architectural overview and exports |
| Section 2: *The P$\rho$Log language* (p. 2) | `Papers/arxiv_2108_11699/Language.lean` | `FHead`, `Term`, `SeqItem`, `RawSeq`, `RawSeqEquiv`, `rawSeqEquiv_iff_flatten_eq`, `Term.holeCount`, `Term.IsHoleFree`, `Term.IsContext`, `IsHoleFreeSeq`, `Term.applyCtx`, `Term.holeCount_applyCtx`, `Subst`, `Subst.applyTerm`, `Subst.applySeq`, `Subst.applyTerm_applyCtx`, `Subst.holeCount_applyTerm`, `Term.IsGround`, `IsGroundSeq`, `IsSeqMatcher`, `IsTermMatcher`, `isSeqMatcher_patSeqMatch_targetSeqMatch_iff`, `applyCtx_symApp_eq_targetCtxMatch_iff`, `applyCtx_symConst_eq_targetCtxMatch_iff`, `ConstrainedVar`, `IsWellConstrained`, `RhoAtom`, `RhoLiteral`, `RhoClause` |
| Section 3: *Inference and strategies* (pp. 3–4) | `Papers/arxiv_2108_11699/Language.lean`, `Papers/arxiv_2108_11699/Proximity.lean`, `Papers/arxiv_2108_11699/Strategies.lean` | `RhoAtom.IsWellModed`, `RhoClause.MatchesGoal`, `resolveSelectedAtom`, `IsProximityRel`, `crispProx`, `proxCut`, `listProx`, `SeqStrategy`, `stratId`, `stratProxRel`, `IsProximityRel.stratProxRel_one_iff`, `stratSeq`, `stratCompose`, `stratChoice`, `stratFirstAll`, `stratFirstOne`, `stratNfDet`, `stratNfOfStep`, `stratMap` |
| Section 4, Example 1: *Sorting* (p. 4) | `Papers/arxiv_2108_11699/Strategies.lean` | `SwapStep`, `isNormalForm_swapStep_iff_isChain`, `isNormalForm_swapStep_iff_pairwise`, `inversionCount`, `SwapStep.inversionCount_eq`, `isTerminating_swapStep`, `hasNormalForm_swapStep_mergeSort`, `hasNormalForm_swapStep_iff`, `isConfluent_swapStep`, `swapStepLeftmost`, `nfSwapLeftmost`, `bubbleSortStrat`, `bubbleSortStrat_eq_mergeSort`, `bubbleSortStrat_example` |
| Section 4, Example 2: *Rewriting* (p. 5) | `Papers/arxiv_2108_11699/Language.lean` | `RewriteStep`, `Term.preorderDecomps`, `Term.mem_preorderDecomps`, `rewriteStepLeftmostOuter`, `rewriteStep_of_rewriteStepLeftmostOuter_eq_some`, `rewriteStepLeftmostOuter_stepAtoB_fg_a_a` |
| Section 4, Example 3: *Using proximity* (pp. 5–6) | `Papers/arxiv_2108_11699/Proximity.lean` | `MergeProxStep`, `isTerminating_mergeProxStep`, `isNormalForm_mergeProxStep_iff`, `dedupRight`, `IsProximityRel.isConfluent_mergeProxStep_one`, `MergeProxPath`, `mergeStepLeftmost`, `mergeAllLeftmost`, `mergeStepBorder`, `mergeAllBorder`, `ProxSym`, `exampleProxSym`, `isProximityRel_exampleProxSym`, `not_isMinTransitive_exampleProxSym`, `not_isConfluent_mergeProxStep_exampleProxSym_degHalf`, `mergeAllLeftmost_bdbca_degHalf`, `mergeAllBorder_bdbca_degHalf`, `hasNormalForm_bdbca_degHalf_iff`, `mergeProxPath_bdbca_degHalf_iff` |
