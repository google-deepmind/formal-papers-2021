# Lean 4 Formalization of `arXiv:2102.08351v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Learning Symbolic Expressions: Mixed-Integer Formulations, Cuts, and Heuristics*
- **Author(s)**: Jongeun Kim, Sven Leyffer, Prasanna Balaprakash
- **Copyright**: Copyright © 2021 Jongeun Kim, Sven Leyffer, Prasanna Balaprakash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.08351 (`arXiv:2102.08351v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying documentation (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes all mathematical definitions, formulations, cutting-plane theorems,
evaluation-soundness guarantees, expression-tree counting bounds, algorithm invariants, and
illustrative figures/examples in `arXiv:2102.08351v2` (`main.tex`),
proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with
no external axioms or `sorry`s.

- **Paper modules (`Papers/arxiv_2102_08351/*.lean`, exported via `Papers/arxiv_2102_08351.lean`)**:
  all declarations live strictly inside `namespace Papers.arxiv_2102_08351`.
  1. [TreesAndOperators.lean](Papers/arxiv_2102_08351/TreesAndOperators.lean): expression operators/operands (`ExprOp`),
     1-based heap-indexed full binary trees (`FullHeapTree`), recursive symbolic expressions
     (`SymExpr`), domain validity, and the Section 1.2 counting lower bound $(B d)^{2^D} / B$.
  2. [TreeDefiningCuts.lean](Papers/arxiv_2102_08351/TreeDefiningCuts.lean): Cozad--Sahinidis `(A.1a)`--`(A.1f)` vs. improved
     `(2.3a)`--`(2.3b)`, Lemma 2.1, and Figure 2 witnesses.
  3. [TreeExtraction.lean](Papers/arxiv_2102_08351/TreeExtraction.lean): active node sets (`activeNodeSet`), operator lookup
     (`assignedOp`), connected rooted-subtree structure, and symbolic expression extraction
     (`extractSymExpr`).
  4. [RedundancyCuts.lean](Papers/arxiv_2102_08351/RedundancyCuts.lean): associativity cuts `(2.8a)`--`(2.8b)`, right-constant
     cut `(2.8c)`, Cozad--Sahinidis cuts `(A.12a)`--`(A.12f)`, and Lemma 2.4.
  5. [AssociativityWitnesses.lean](Papers/arxiv_2102_08351/AssociativityWitnesses.lean): Lemma 2.4 `B = ∅` sharpness theorem
     and Figures 3--4 associativity witnesses (`A - (B - C)` vs. `A + (C - B)` and `A / (B / C)`
     vs. `A * (C / B)`).
  6. [ImplicationAndSymmetryCuts.lean](Papers/arxiv_2102_08351/ImplicationAndSymmetryCuts.lean): variable sign subsets,
     depth-1 implication cuts `(2.12a)`--`(2.12c)`, depth-2 cut `(2.13)` analysis, Example 2.5 relaxation
     witness, and symmetry-breaking constraints `(2.14)`.
  7. [ValueConstraints.lean](Papers/arxiv_2102_08351/ValueConstraints.lean): box bounds `(2.1b)`--`(2.1c)`, MSE `(2.2)` and
     regularized objectives, Appendix A.2 operator value constraints (in `(A.2a)`--`(A.11c)`) with principal
     square-root guard, Appendix A.2 `(A.11a)` parenthesization dominance (`log_ub_typo_dominates`),
     and paper-level Lemma 2.2.
  8. [MultiChoiceValueBounds.lean](Papers/arxiv_2102_08351/MultiChoiceValueBounds.lean): improved variable bounds `(2.4a)`--`(2.4b)`
     vs. `(A.2a)`--`(A.3b)`, Lemma 2.3, and full MINLP feasible sets.
  9. [MinlpSoundness.lean](Papers/arxiv_2102_08351/MinlpSoundness.lean): exact subtree evaluation soundness and converse
     Big-$M$ completeness (`minlp_eval_soundness`, `minlp_value_constrs_iff_eval_eq`), Table 3
     formulation hierarchy (`Imp-N/R/S/F` vs. `Coz-N/F`), and Figure 1 pendulum witness.
  10. [HeuristicsAndAlgorithms.lean](Papers/arxiv_2102_08351/HeuristicsAndAlgorithms.lean): Section 3 motivating rational
      approximation, linear tree distance `(3.1)` and `k`-neighborhoods `(3.2)` (`treeDist`, metric
      laws on binary assignments, Figure 7 distance-3 witness), `β`-level ancestor fixing, subtree
      zero-extension initialization, and well-founded `Improve`/`STreCH` invariants (Algorithms 3.1--3.3).
- **Supporting reusable optimization library (`PaperLib/`)**:
  - [../../PaperLib/Optimization/BigM/MultiChoiceMerge.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/BigM/MultiChoiceMerge.lean):
    general finite-type upper and lower multi-choice Big-$M$ merging, binary equivalence on SOS1
    selectors, strict LP relaxation tightening (`|K| ≥ 2`), and non-vacuity/sharpness witnesses,
    reusing `Optimization.IsSos1` and `Optimization.IsBinary` from
    `PaperLib.Optimization.BigM.Sos1McCormick`.

## Formalization Notes

- Section 4 reports empirical numerical comparisons (SCIP vs. BARON and
  AI Feynman on 71 Feynman formulas); its mathematical structure—Table 3's formulation hierarchy
  (`SatisfiesImpN`, `SatisfiesImpR`, `SatisfiesImpS`, `SatisfiesCozN`, `SatisfiesCozF`) and the
  positive-variable equivalence omitting implication cuts
  (`impR_and_impS_iff_improvedMINLP_of_pos_data`)—is formally verified in
  [MinlpSoundness.lean](Papers/arxiv_2102_08351/MinlpSoundness.lean).
- Appendix A.2 `(A.11a)` prints $\exp(v_{\mathrm{up}} - v_{\mathrm{lo}})$ instead of
  $\exp(v_{\mathrm{up}}) - v_{\mathrm{lo}}$; [`log_ub_typo_dominates`](Papers/arxiv_2102_08351/ValueConstraints.lean) proves
  that the printed bound dominates the intended expression whenever $v_{\mathrm{lo}} \le 0 \le
  v_{\mathrm{up}}$, so `(A.11a)` remains a valid looser Big-$M$ constraint.
- Six mathematical statement adjustments observed while formalizing `arXiv:2102.08351v2` (in
  Lemma 2.1's proof, Lemma 2.2, Lemma 2.3 and `(A.2a)`--`(A.2b)`, `(A.9a)`--`(A.9c)`,
  Lemma 2.4, and Eq. `(2.13)`) are detailed below, each with an explicit compiling counterexample
  and a verified repaired formulation in `Papers/arxiv_2102_08351/`:

1. **Lemma 2.1 proof witness and Figure 2(b) (`main.tex` lines 640--665, 696--701)**
   - *Discrepancy*: The proof constructs a separating point $y \in T \setminus S$ on
     $\mathcal{N} = \{1, \dots, 7\}$ by setting $y_1^{x_1} = y_2^{x_2} = y_7^{x_3} = 1$ (and Figure
     2(b) similarly places $x_2$ at node $2$). At $n = 1 \notin \mathcal{T}$, Cozad--Sahinidis
     constraint `(A.1e)` requires
     $\sum_{o \in \mathcal{U} \cup \mathcal{L}} y_1^o \le 1 - \sum_{o \in \mathcal{O}} y_2^o$, which
     becomes $1 \le 1 - 1 = 0$, so the literal witness is not Cozad-feasible.
   - *Counterexample & repair*: [`fig2_literal_violates_cozad18e`](Papers/arxiv_2102_08351/TreeDefiningCuts.lean) verifies
     the `(A.1e)` violation on the literal witness. Moving $x_2$ to node $4$ ($y_1^{x_1} = y_4^{x_2}
     = y_7^{x_3} = 1$, [`fig2_repaired_tree_witness`](Papers/arxiv_2102_08351/TreeDefiningCuts.lean)) yields a valid
     separating point on $\mathcal{N} = \{1, \dots, 7\}$. More generally, whenever $d \ge 1$ and
     $1 \in \mathcal{N} \setminus \mathcal{T}$, placing an independent variable only at node $2$
     with root $1$ left empty ($y_2^{x_0} = 1$ and $y_n^o = 0$ otherwise) gives a valid separating
     point in $T \setminus S$ ([`improvedTree_ssubset_cozadTree`](Papers/arxiv_2102_08351/TreeDefiningCuts.lean)), while
     for $\mathcal{N} = \{1\}$ the two binary sets coincide
     ([`improvedTree_eq_cozadTree_of_no_nonterminals`](Papers/arxiv_2102_08351/TreeDefiningCuts.lean)).

2. **Lemma 2.2 and Appendix B proof (`main.tex` lines 758--774, 2033--2049)**
   - *Discrepancy*: Lemma 2.2 claims strict continuous-relaxation inclusion `(2.6b)`, $S_C \subsetneq T_C$, for
     all $k \in [m]$ and an unspecified function $f : \mathbb{R} \to \mathbb{R}$. When $k = 1$, $S$
     and $T$ both reduce to the single inequality $f(x) \le w_1 y_1 + M(1 - y_1)$ (and the Appendix B
     gap sum $\sum_{i \in [k] : i \ne j} (M - w_i) / m$ is empty and equals $0$), so $S_C = T_C$.
     Even for $2 \le k \le m$, if $f$ never attains a value exceeding $\min_{i \in [k]} w_i$ (e.g.,
     constant $f \equiv 0 < w_i$), then $S_C = T_C = \mathbb{R} \times \mathcal{F}_C$.
   - *Counterexamples & repair*: Proved in [`lemma_multichoice_k_one_counterexample`](Papers/arxiv_2102_08351/ValueConstraints.lean)
     and [`lemma_multichoice_const_f_counterexample`](Papers/arxiv_2102_08351/ValueConstraints.lean). Assuming $2 \le k \le
     m$, $w_i < M$, and surjective $f$ yields strict inclusion `(2.6b)` in
     [`lemma_multichoice_relax_ssubset`](Papers/arxiv_2102_08351/ValueConstraints.lean) (and in full generality in
     [`Optimization.multiChoiceBigM_relax_set_ssubset`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/BigM/MultiChoiceMerge.lean)).

3. **Appendix A.2 `(A.2a)`--`(A.2b)` and Lemma 2.3 (`main.tex` lines 783--807, 1852--1857)**
   - *Discrepancy*: Appendix A.2 prints `(A.2a)`--`(A.2b)` with $1 - \sum_{o \in \mathcal{O}} y_n^o$ in
     place of $1 - y_n^{\mathrm{none}} = \sum_{o \in \mathcal{O}} y_n^o$. On any active node
     ($\sum_{o \in \mathcal{O}} y_n^o = 1$), the printed formulas force $v_{i,n} = 0$, breaking
     equivalence with `(2.4a)`--`(2.4b)` whenever $x_{i,j} \ne 0$. Furthermore, strict relaxation inclusion
     `(2.7b)` implicitly requires $d \ge 1$ and interior input values: when $d = 0$, the
     improved and Cozad value-bound sets coincide identically.
   - *Counterexamples & repair*: [`literalCozadVarBounds_refutes_lemma23`](Papers/arxiv_2102_08351/MultiChoiceValueBounds.lean)
     and [`varBounds_relax_eq_of_d_zero`](Papers/arxiv_2102_08351/MultiChoiceValueBounds.lean). Restoring $\sum_{o \in
     \mathcal{O}} y_n^o$ in `(A.2a)`--`(A.2b)` (`SatisfiesCozadVarBounds`, matching Section 2.4.2
     lines 736--740 and line 801) and requiring $d \ge 1$, $n_{\mathrm{data}} \ge 1$,
     $v_{\mathrm{lo}} \le x_{i,j} \le v_{\mathrm{up}}$, $v_{\mathrm{lo}} < 0 < v_{\mathrm{up}}$,
     and an interior entry $x_{i_0, j} \in (v_{\mathrm{lo}}, v_{\mathrm{up}})$ recovers binary box
     equivalence `(2.7a)` ([`varBounds_binary_box_set_eq`](Papers/arxiv_2102_08351/MultiChoiceValueBounds.lean)) and strict
     relaxation inclusion `(2.7b)` ([`varBounds_ssubset_cozadVarBounds_relax`](Papers/arxiv_2102_08351/MultiChoiceValueBounds.lean)).

4. **Appendix A.2 `(A.9a)`--`(A.9c)` (`main.tex` lines 1911--1916)**
   - *Discrepancy*: Constraints `(A.9a)`--`(A.9c)` enforce $v_{i,n}^2 = v_{i,2n+1}$ and $v_{i,2n+1} \ge
     \epsilon$ when $y_n^{\sqrt{}} = 1$, without ruling out the negative square root when
     $v_{\mathrm{lo}} < 0$. Consequently, setting $v_{i,n} = -\sqrt{v_{i,2n+1}}$ remains feasible for
     every literal MINLP constraint while disagreeing with the principal square root $\sqrt{v_{i,2n+1}}$.
   - *Counterexample & repair*: [`literal_sqrt_neg_branch_counterexample`](Papers/arxiv_2102_08351/MinlpSoundness.lean)
     exhibits a complete feasible `SatisfiesLiteralImprovedMINLP` witness with $v_{0,1} = -2 \ne 2$.
     Adding the linear principal-branch guard $v_{\mathrm{lo}} (1 - y_n^{\sqrt{}}) \le v_{i,n}$
     ([`SatisfiesPrincipalSqrtBound`](Papers/arxiv_2102_08351/ValueConstraints.lean)) restores exactness in
     [`minlp_eval_soundness`](Papers/arxiv_2102_08351/MinlpSoundness.lean).

5. **Lemma 2.4 cross-reference and edge cases (`main.tex` lines 956--995)**
   - *Discrepancy*: The statement and proof of Lemma 2.4 cite `(A.12b)`--`(A.12d)` (which include
     the double-constant cut `(A.12d)`, $y_{2n}^{\mathrm{cst}} + y_{2n+1}^{\mathrm{cst}} \le 1$)
     in place of `(A.12a)`--`(A.12c)`. In addition, strict relaxation tightening `(2.10b)` is not
     unconditional: if $\mathcal{B} = \emptyset$, telescoping `(2.3a)`--`(2.3b)` with `(A.1b)`
     forces $y_n^{\mathrm{cst}} = 0$ everywhere; if $\mathcal{P} \subseteq \{+, *\}$,
     `(A.12a)`--`(A.12c)` are vacuous; and even for $\mathcal{P} = \{+, \sqrt{}\}$ on the depth-1
     complete tree $\mathcal{N} = \{1, 2, 3\}$ (`completeTree 1`), the two relaxations collapse to
     equality.
   - *Counterexamples & repair*: [`redundancy_no_binOp_eq_witness`](Papers/arxiv_2102_08351/AssociativityWitnesses.lean) and
     [`redundancy_add_mul_only_eq_witness`](Papers/arxiv_2102_08351/AssociativityWitnesses.lean) witness the edge-case
     equalities. Replacing `(A.12b)`--`(A.12d)` with `(A.12a)`--`(A.12c)`
     (`SatisfiesCozadRightCstCuts`) recovers binary equivalence `(2.10a)`
     ([`rightCstCut_binary_set_eq`](Papers/arxiv_2102_08351/RedundancyCuts.lean)), and adding the non-vacuity guards
     $d \ge 1$, $1 \in \mathcal{N} \setminus \mathcal{T}$, and either
     $(- \in \mathcal{P} \lor / \in \mathcal{P})$ or
     $((+ \in \mathcal{P} \lor * \in \mathcal{P}) \land \mathcal{U} \ne \emptyset \land (2 \in \mathcal{N} \setminus \mathcal{T} \lor 3 \in \mathcal{N} \setminus \mathcal{T}))$
     yields strict relaxation inclusion `(2.10b)`
     ([`rightCstCut_ssubset_cozadRightCstCuts_relax`](Papers/arxiv_2102_08351/RedundancyCuts.lean)).

6. **Section 2.4.4 depth-2 implication cut `(2.13)` (`main.tex` lines 1091--1099)**
   - *Discrepancy*: Cut `(2.13)` bans $\sqrt{x_j x_k}$ whenever $j \in \mathcal{X}_{\mathrm{posi}}$ and
     $k \in \mathcal{X}_{\mathrm{nega}}$. Because membership in $\mathcal{X}_{\mathrm{posi}}$ and
     $\mathcal{X}_{\mathrm{nega}}$ is quantified independently over data points $i$, on
     $x = ((1, 1), (-1, -1))$ both $j = 0$ and $k = 1$ belong to both sets while
     $x_{i,0} x_{i,1} = 1 > 0$ at every data point $i$, so literal `(2.13)` excludes the valid tree
     $\sqrt{x_0 x_1}$.
   - *Counterexample & repair*: Proved in [`depth2_literal_counterexample`](Papers/arxiv_2102_08351/ImplicationAndSymmetryCuts.lean)
     and repaired via a common-data-point condition $\exists i, x_{i,j} x_{i,k} < \epsilon$ in
     [`SatisfiesSoundDepth2Cut`](Papers/arxiv_2102_08351/ImplicationAndSymmetryCuts.lean) and
     [`soundDepth2Cut_valid_of_binary`](Papers/arxiv_2102_08351/ImplicationAndSymmetryCuts.lean).

## Verification

All modules in `Papers.arxiv_2102_08351` compile cleanly in Lean 4 with zero `sorry`s and rely
strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
