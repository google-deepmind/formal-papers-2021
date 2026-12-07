# Actions and Semi-Direct Products in Categories of Groups with Action (`arXiv:2111.13542v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization (using only standard Lean axioms) of Tamar Datuashvili and Tunçar Şahan, *Actions and semi-direct products in categories of groups with action* (`arXiv:2111.13542v1`).

## Formalization Notes

All section, theorem, and equation references below follow the compiled numbering of
Tamar Datuashvili and Tunçar Şahan, *Actions and semi-direct products in categories of groups
with action* (`arXiv:2111.13542v1`, published in *Hacettepe Journal of Mathematics and
Statistics*, 52(1), 103–113, 2023, DOI `10.15672/hujms.1028848`).

### 1. Theorem 3.2, implication (3) $\Rightarrow$ (1)

- **Source location**: Section 3, Theorem 3.2 (statement and proof of `(3) ⇒ (1)`).
- **Description of discrepancy**:
  In Theorem 3.2, conditions `(1)` and `(2)` are equivalent as stated, and `(2) ⇒ (3)` holds as
  stated. However, the converse `(3) ⇒ (1)` does not follow from
  $B \ltimes A \in \mathbf{Gr}^\bullet$ alone. In the proof of `(3) ⇒ (1)`, the calculations
  $$
    (0_B, a)^{(b, 0_A)} = (0_B^b, (a^{0_A})^b + (0_B^{0_A})^b) = (0_B, a^b)
  $$
  and
  $$
    (b, 0_A)^{(0_B, a)} - (b, 0_A) = (b^{0_B}, (0_A^a)^{0_B} + (b^a)^{0_B}) - (b, 0_A) = (0_B, b^a)
  $$
  use the zero-preservation identities $0_B^{0_A} = 0_A$, $0_A^b = 0_A$, $0_A^{0_B} = 0_A$, and
  $a^{0_B} = a$, which do not follow from $B \ltimes A \in \mathbf{Gr}^\bullet$ alone because the
  semidirect action $(b, a)^{(b', a')} = (b^{b'}, (a^{a'})^{b'} + (b^{a'})^{b'})$ only constrains
  the sum $(a^{a'})^{b'} + (b^{a'})^{b'}$ and allows compensating translations in $A$.
  In fact, whenever $B \ltimes A \in \mathbf{Gr}^\bullet$, the canonical split extension
  $0 \to A \to B \ltimes A \rightleftarrows B \to 0$ exists in $\mathbf{Gr}^\bullet$, and its
  derived action triple equals
  $$
    b \cdot_S a = b \cdot a, \qquad
    a^{\triangleright_S b} = a^b - 0_A^b, \qquad
    b^{\circ_S a} = 0_A^{0_B} + b^a + 0_A^{0_B}
  $$
  (`Papers.arxiv_2111_13542.ActionTriple.IsSemidirectGwa.derivedTriple_toSplitExtension_formulas`),
  which coincides with the given triple $\beta$ if and only if $0_A^b = 0_A$ for all $b \in B$
  (`Papers.arxiv_2111_13542.ActionTriple.IsSemidirectGwa.derivedTriple_toSplitExtension_eq_iff`).
- **Lean counterexamples on genuine objects of $\mathbf{Gr}^\bullet$**:
  1. Let $A = B = \mathbb{Z}/2\mathbb{Z}$ with the trivial self-action (`WithTrivialSelfAct (ZMod 2)`,
     an object of $\mathbf{rGr}^\bullet \subseteq \mathbf{Gr}^\bullet$), and define
     $b \cdot a := a$, $a^b := a + b$, and $b^a := 0$
     (`Papers.arxiv_2111_13542.ActionTriple.counterexampleZMod2Triple`). Then the semidirect
     action is
     $$
       (b, a)^{(b', a')} = \bigl(b,\; (a + b') + (0 + b')\bigr) = (b, a),
     $$
     so $B \ltimes A = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ with the trivial
     self-action belongs to $\mathbf{rGr}^\bullet \subseteq \mathbf{Gr}^\bullet$
     (`counterexampleZMod2Triple_isSemidirectGwa`). Moreover, $a^{0_B} = a$, $0_B^a = 0_A$, and
     $b^{0_A} = 0_A$ all hold, yet $0_A^1 = 1 \neq 0$, so $\beta$ fails `(1_A)` and is not a
     derived action (`counterexampleZMod2Triple_not_isDerived`).
  2. In characteristic zero, let $A = B = \mathbb{Z}$ with the trivial self-action
     (`WithTrivialSelfAct ℤ`), and define $b \cdot a := a$, $a^b := a + 1$, and $b^a := -2$
     (`Papers.arxiv_2111_13542.ActionTriple.counterexampleIntTriple`). Then
     $(b, a)^{(b', a')} = (b, (a + 1) + (-2 + 1)) = (b, a)$, so
     $B \ltimes A \in \mathbf{rGr}^\bullet \subseteq \mathbf{Gr}^\bullet$
     (`counterexampleIntTriple_isSemidirectGwa`), while $\beta$ fails all four zero identities and
     is not a derived action (`counterexampleIntTriple_not_isDerived`).
- **Sharp amended statement**:
  For all $A, B \in \mathbf{Gr}^\bullet$ and any action triple $\beta$ of $B$ on $A$, the following
  are equivalent (`Papers.arxiv_2111_13542.ActionTriple.isDerived_tfae`):
  1. $\beta$ is a triple of derived actions of $B$ on $A$ in $\mathbf{Gr}^\bullet$;
  2. $\beta$ satisfies the group action conditions for $\beta_+$, $(1_A)$–$(4_A)$, $(1_B)$–$(4_B)$,
     and $a^{0_B} = a$;
  3. $B \ltimes A \in \mathbf{Gr}^\bullet$ and $0_A^b = 0_A$ for all $b \in B$.
  (Equivalently, `(1) ↔ (2)` holds unconditionally as `isDerived_iff_satisfiesDerivedConds`, and
  `(2) → (3)` holds unconditionally as `SatisfiesDerivedConds.isSemidirectGwa`.)

### 2. Theorem 4.2, implication (3) $\Rightarrow$ (1)

- **Source location**: Section 4, Theorem 4.2 (statement, Eq. (4.1), and proof of `(3) ⇒ (1)`,
  which appeals to the proof of Theorem 3.2).
- **Description of discrepancy**:
  In Theorem 4.2, conditions `(1)` and `(2)` are equivalent as stated
  (`isReducedDerived_iff_satisfiesReducedDerivedConds`) and `(2) ⇒ (3)` holds as stated
  (`SatisfiesReducedDerivedConds.isSemidirectReducedGwa`). For the exact same reason as in
  Theorem 3.2, `(3) ⇒ (1)` requires the additional zero-preservation condition $0_A^b = 0_A$ for
  all $b \in B$.
- **Lean counterexamples on genuine objects of $\mathbf{rGr}^\bullet$**:
  Both `counterexampleZMod2Triple` (on $\mathbb{Z}/2\mathbb{Z}$) and `counterexampleIntTriple`
  (on $\mathbb{Z}$) have $A, B \in \mathbf{rGr}^\bullet$ and $B \ltimes A \in \mathbf{rGr}^\bullet$
  (`counterexampleZMod2Triple_isSemidirectReducedGwa`,
  `counterexampleIntTriple_isSemidirectReducedGwa`), while failing `(1)` and `(2)`
  (`counterexampleZMod2Triple_not_isReducedDerived`,
  `counterexampleIntTriple_not_isReducedDerived`).
- **Sharp amended statement**:
  For all $A, B \in \mathbf{rGr}^\bullet$ and any action triple $\beta$ of $B$ on $A$, the
  following are equivalent (`Papers.arxiv_2111_13542.ActionTriple.isReducedDerived_tfae`):
  1. $\beta$ is a triple of derived actions of $B$ on $A$ in $\mathbf{rGr}^\bullet$;
  2. $\beta$ satisfies condition `(2)` of Theorem 3.2 together with the ten equations in
     Eq. (4.1) of Theorem 4.2;
  3. $B \ltimes A \in \mathbf{rGr}^\bullet$ and $0_A^b = 0_A$ for all $b \in B$.

### Minor typographical notes (no effect on formal statements)

- Section 2, definition of $\varepsilon$: writes
  $\varepsilon(g' + g'', g) = \varepsilon(g' + g) + \varepsilon(g'' + g)$ with `+` instead of `,`
  (for $\varepsilon(g', g) + \varepsilon(g'', g)$).
- Section 3, proof of Theorem 3.2, `(2) ⇒ (3)`: writes
  ${0_B}^a = {0_B + 0_B}^a = {0_B}^a + 0_B \cdot ({0_B}^b)$ with superscript $b$ instead of $a$.
- Section 3, proof of Theorem 3.2, verification of `(b)`: omits the outer parentheses around
  $b \cdot ((a')^{a''})$ in $(b \cdot ((a')^{a''}))^{b''} = b^{b''} \cdot ((a')^{a''})^{b''}$.
- Section 4, remark following Lemma 4.3: remarks that the naive self-action with
  $a^{\circ a'} = a^{a'}$ fails $(2_A)$ and $(1_B)$ and is not a derived action. On the trivial
  group $A = \{0\}$ it coincides with the derived self-action, and on an abelian group $A$ (in
  particular on every $A \in \mathbf{rGr}^\bullet$) condition $(2_A)$ holds automatically while
  $(1_B)$ still fails whenever $A$ is nontrivial. The formalization states this precisely via
  `naiveSelfAction_not_cond1B`, `naiveSelfAction_not_cond2A_of_noncomm`,
  `naiveSelfAction_not_isDerived`, and `naiveSelfAction_not_isReducedDerived`.

## Source & Attribution

- **Title**: Actions and semi-direct products in categories of groups with action
- **Authors**: Tamar Datuashvili and Tunçar Şahan
- **Copyright**: Copyright © 2021 the authors (original work licensed under CC BY 4.0)
- **Source**: [arXiv:2111.13542v1](https://arxiv.org/abs/2111.13542) (`arXiv:2111.13542v1`), published in *Hacettepe Journal of Mathematics and Statistics*, 52(1), 103–113, 2023, DOI: [10.15672/hujms.1028848](https://doi.org/10.15672/hujms.1028848)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Per Section 5 of CC BY 4.0 ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)), the original work and this adaptation are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated formalization adapted from the source preprint (translating definitions, theorems, and proofs into Lean 4 and adding formal counterexamples and repaired statements in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2111_13542.lean`](Papers/arxiv_2111_13542/) (`Papers.arxiv_2111_13542`).
- Paper namespace: `Papers.arxiv_2111_13542`.
- Reused theory in `PaperLib.GroupTheory.GroupAction.GroupWithAction`:
  - `PaperLib.GroupTheory.GroupAction.GroupWithAction.Basic`: groups with action (`GroupWithAction`), dual self-actions (`GroupWithAction.dualAct`), homomorphisms (`GroupWithActionHom`), ideals (`GroupWithActionIdeal`), quotients (`GroupWithActionIdeal.Quotient`), `WithTrivialSelfAct`, `WithConjSelfAct`, and `GrpWithActionCat`.
  - `PaperLib.GroupTheory.GroupAction.GroupWithAction.Reduced`: reduced groups with action (`IsReducedGroupWithAction`), unconditional additive commutativity (`IsReducedGroupWithAction.add_comm`), stabilizer ideals (`GroupWithAction.stabilizer`), `ReducedGrpWithActionCat`, `SignZMod3x2`, and non-reduced witnesses on $S_3$.
  - `PaperLib.GroupTheory.GroupAction.GroupWithAction.DerivedAction`: split extensions (`GroupWithAction.SplitExtension`) and bundled derived actions (`GroupWithAction.DerivedAction`) in $\mathbf{rGr}^\bullet$.

| Module | Source section (`arXiv:2111.13542v1`) | Key Lean declarations (`Papers.arxiv_2111_13542.*`) |
|:--- |:--- |:--- |
| [`GeneralActions.lean`](Papers/arxiv_2111_13542/GeneralActions.lean) | Section 2 (Definition 2.1) & Section 3 (Eqs. (3.1)–(3.6), Proposition 3.1, Theorem 3.2) | `act_sub_self_mem_iff`, `ActionTriple`, `GeneralSplitExtension`, `GeneralSplitExtension.derivedTriple`, `ActionTriple.IsDerived`, `ActionTriple.SatisfiesDerivedConds`, `ActionTriple.derivedTriple_satisfiesDerivedConds`, `ActionTriple.derivedTriple_zero_laws`, `ActionTriple.SemidirectProd`, `ActionTriple.IsSemidirectGwa`, `ActionTriple.isDerived_iff_satisfiesDerivedConds`, `ActionTriple.isDerived_tfae`, `ActionTriple.counterexampleZMod2Triple`, `ActionTriple.counterexampleIntTriple` |
| [`ReducedActions.lean`](Papers/arxiv_2111_13542/ReducedActions.lean) | Section 4 (Example 4.1, Theorem 4.2, Eq. (4.1)) | `FreeGroupWithAction`, `ReducedQuotient`, `freeReducedGroupWithAction`, `instIsReducedGroupWithActionFreeReduced`, `reducedQuotientLift`, `ActionTriple.IsReducedDerived`, `ActionTriple.SatisfiesReducedTenConds`, `ActionTriple.SatisfiesReducedDerivedConds`, `ActionTriple.IsSemidirectReducedGwa`, `ActionTriple.isReducedDerived_iff_satisfiesReducedDerivedConds`, `ActionTriple.isReducedDerived_tfae`, `ActionTriple.satisfiesReducedDerivedConds_iff_exists_derivedAction` |
| [`Examples.lean`](Papers/arxiv_2111_13542/Examples.lean) | Section 4 (Lemma 4.3, non-example remark, Corollary 4.4) | `ActionTriple.selfAction`, `ActionTriple.selfAction_isDerived`, `ActionTriple.selfAction_isReducedDerived`, `ActionTriple.naiveSelfAction`, `ActionTriple.naiveSelfAction_not_cond1B`, `ActionTriple.naiveSelfAction_not_cond2A_of_noncomm`, `ActionTriple.naiveSelfAction_not_isDerived`, `ActionTriple.idealAction`, `ActionTriple.idealAction_isDerived`, `ActionTriple.idealAction_isReducedDerived`, `ActionTriple.witness_nonabelian_selfAction_perm_fin3`, `ActionTriple.witness_reduced_selfAction_and_idealAction_signZMod3x2` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers
lake exe axioms --module Papers.arxiv_2111_13542
```
