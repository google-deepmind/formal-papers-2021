# Selectors of Discrete Coarse Spaces (`arXiv:2101.07199v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor Protasov, *Selectors of discrete coarse spaces*
(`arXiv:2101.07199v3`, submitted 2020-12-30).

> **Important scope note (refuted implication in Theorem 1):** In `arXiv:2101.07199v3`, the
> implications `(i) ⇒ (ii)`, `(ii) ⇔ (iii)`, and `(i) ⇒ (iii)` of **Theorem 1** (`main.tex:199-214`)
> are true and proved, whereas the converse implications **`(iii) ⇒ (i)` and `(ii) ⇒ (i)` are
> mathematically false** as stated (refuted on $\omega_1^{\mathrm{op}} \oplus \omega_2$ under
> standard Lean axioms; the paper's explicit selector formula also fails macro-uniformity on
> $\mathbb{Z}$). All other results in the paper — **Corollary 2**, **Corollary 3**, **Remark 4**,
> **Theorem 5**, **Remark 6**, and **Section 3 Comments 1–2** — are mathematically true and fully
> proved under standard Lean axioms, using a sharp sufficient condition
> (`HasBoundedExtrIntervalBase`) for selectors in Corollary 3 and Remark 4. See
> [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Selectors of discrete coarse spaces*
- **Author(s)**: Igor Protasov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2101.07199 (`arXiv:2101.07199v3`); arXiv math.GN (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2101_07199`, built on canonical shared
carriers (`CoarseSpace`, `CoarseSpace.Hyperballean`, `CoarseSpace.ofBornology`,
`CoarseSpace.ofPseudoMetricSpace`, `CoarseSpace.ofMulAction`, `Bornology`, `orderBornology`,
`TopologicalSpace.Closeds`, `EuclideanSpace`):

| Module | Source items (`main.tex`) | Key declarations |
| --- | --- | --- |
| [`Papers/arxiv_2101_07199.lean`](Papers/arxiv_2101_07199/) | Umbrella export | Re-exports all 5 submodules |
| [`Defs.lean`](Papers/arxiv_2101_07199/Defs.lean) | Section 1 (`140–159`), Section 2 (`167–194`), Theorem 1 `(i) ⇒ (ii)` (`221`) | `IsDiscreteCoarseSpace`, `isDiscreteCoarseSpace_iff_eq_ofBornology`, `IsRightWellOrdered`, `IsLeftWellOrdered`, `IsBoundedLinearOrder`, `intervalBornology`, `isBounded_univ_intervalBornology_iff`, `HasIntervalBase`, `HasLinearlyOrderedBase`, `IsAntiordinalPlusOrdinal`, `HasBoundedExtrIntervalBase`, `hasSelector_pairFamily_of_hasSelector_boundedFamily` |
| [`Theorem1.lean`](Papers/arxiv_2101_07199/Theorem1.lean) | Theorem 1 (`199–340`), Corollary 2 (`348–355`) | `exists_linearOrder_isAntiordinalPlusOrdinal_of_hasSelector_pairFamily`, `hasIntervalBase_of_hasSelector_pairFamily`, `hasSelector_pairFamily_of_hasIntervalBase`, `hasSelector_pairFamily_iff_hasIntervalBase`, `corollary2_of_hasSelector_boundedFamily`, `hasIntervalBase_of_hasSelector_boundedFamily`, `hasSelector_boundedFamily_of_hasBoundedExtrIntervalBase` |
| [`Counterexample.lean`](Papers/arxiv_2101_07199/Counterexample.lean) | Remark 4 (`378–388`), Theorem 1 refutation (`199–214, 322–340`) | `Remark4Space`, `remark4_not_hasLinearlyOrderedBase`, `hasBoundedExtrIntervalBase_remark4Space`, `CounterexampleSpace`, `counterexampleSpace_standing_hypotheses`, `not_hasSelector_boundedFamily_counterexampleSpace`, `theorem1_iii_imp_i_false`, `theorem1_ii_imp_i_false`, `paperSelectorFormulaInt_not_isSelector` |
| [`GeneralCoarseSpaces.lean`](Papers/arxiv_2101_07199/GeneralCoarseSpaces.lean) | Theorem 5 (`392–418`), Remark 6 (`422–444`), Section 3 Comment 1 (`457–473`) | `theorem5_isSelector_ofBornology_of_isSelector`, `theorem5_hasSelector_ofBornology_of_hasSelector`, `dist_intProd_eq_max`, `remark6_intProd_not_hasSelector_pairFamily`, `uniformPairFamily`, `IsUniformSelector`, `HasUniformSelector`, `InscribedPolygons`, `countable_inscribedPolygons`, `discreteTopology_inscribedPolygons`, `comment1_inscribedPolygons_not_hasUniformPairSelector` |
| [`Applications.lean`](Papers/arxiv_2101_07199/Applications.lean) | Corollary 3 (`358–375`), Remark 4 complement, Remark 6 (`422–444`), Section 3 Comment 2 (`481–491`) | `hasBoundedExtrIntervalBase_of_hasLinearlyOrderedBase`, `corollary3_hasSelector_of_hasLinearlyOrderedBase`, `remark4_hasSelector_boundedFamily`, `metric_discreteCoarseSpace_hasSelector`, `remark6_converse_of_theorem5_false`, `finitaryGroupCoarseSpace`, `isBase_finitaryGroupCoarseSpace`, `toBornology_finitaryGroupCoarseSpace_eq_cofinite`, `countable_of_hasIntervalBase_cofinite`, `comment2_countable_of_hasSelector_pairFamily_finitaryGroup` |

## Scope

All theorems and counterexamples in `Papers.arxiv_2101_07199` are proved under standard Lean
axioms. Section 3 Problems 1 and 2 (`main.tex:495-508`) are open research questions rather than
proved claims.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source
`main.tex` of Igor Protasov, *Selectors of discrete coarse spaces*
(`arXiv:2101.07199v3`, submitted 2020-12-30).

### 1. Theorem 1 `(iii) ⇒ (i)` and `(ii) ⇒ (i)` (`main.tex:199-214, 322-340`)

**Compiled claim.** Theorem 1 (`main.tex:199-214`) asserts that for every bornology $\mathcal{B}$
on a set $X$ and its discrete coarse space $X_{\mathcal{B}}$, the following three conditions are
equivalent:

- `(i)` $X_{\mathcal{B}}$ admits a selector $s : \mathcal{B} \setminus \{\emptyset\} \to X$;
- `(ii)` $X_{\mathcal{B}}$ admits a 2-selector $f : [X]^2 \to X$;
- `(iii)` $\mathcal{B}$ has an interval base $\mathcal{B} = \mathcal{B}_{\le}$ for some linear
  order $\le$ on $X$.

The implications `(i) ⇒ (ii)` (`main.tex:221`), `(ii) ⇒ (iii)` (`main.tex:224-318`), `(iii) ⇒ (ii)`
(`main.tex:322-323`), and `(i) ⇒ (iii)` are all true and proved in
`Papers/arxiv_2101_07199/Defs.lean` and `Papers/arxiv_2101_07199/Theorem1.lean`. However, the
implications `(iii) ⇒ (i)` and `(ii) ⇒ (i)` are **false** as stated, and the proof given in
`main.tex:322-340` fails even on $\mathbb{Z}$.

### 1a. Failure of the proposed selector formula on $\mathbb{Z}$ (`main.tex:326-340`)

In `main.tex:326-339`, given the decomposition $X = X_l \cup X_r$ into an antiordinal $X_l$ and an
ordinal $X_r$ (note also the minor terminology swap in `main.tex:328`, which writes "$X_l$ is
right well-ordered and $X_r$ is left well-ordered" instead of "$X_l$ is left well-ordered and $X_r$
is right well-ordered"), the paper defines
$$s(Y) = \begin{cases} \max(Y \cap X_l) & \text{if } Y \cap X_l \neq \emptyset, \\ \min(Y \cap X_r) & \text{otherwise.} \end{cases}$$
On $(\mathbb{Z}, \le)$ with $X_l = \{x \in \mathbb{Z} : x \le 0\}$,
$X_r = \{x \in \mathbb{Z} : 1 \le x\}$, and interval bornology $\mathcal{B}_{\le}$, consider the
bounded interval $B = [-1, 1]$ and, for any $k \le -2$, the nonempty bounded sets
$Y_k = \{k, -1\}$ and $Z_k = \{k, 1\}$. Then
$Y_k \setminus B = \{k\} = Z_k \setminus B$ and both $Y_k$ and $Z_k$ meet $B$, so
$(Y_k, Z_k) \in E_B^\flat$. Yet $s(Y_k) = -1 \in B$ whereas $s(Z_k) = k \notin B$, contradicting
`main.tex:338-339` ("If $s(Y) \in [a, b]$ then $s(Z) \in [a, b]$"). As $k \to -\infty$, the pairs
$(s(Y_k), s(Z_k)) = (-1, k)$ cannot be contained in any discrete entourage $E_C$ with
$C \in \mathcal{B}_{\le}$, so $s$ is not macro-uniform.

- **Formalized disproof (standard Lean axioms):**
  `Papers.arxiv_2101_07199.paperSelectorFormulaInt_not_isSelector`
  in `Papers/arxiv_2101_07199/Counterexample.lean`.

### 1b. Counterexample to Theorem 1 `(iii) ⇒ (i)` and `(ii) ⇒ (i)` on $\omega_1^{\mathrm{op}} \oplus \omega_2$

While $(\mathbb{Z}, \mathcal{B}_{\le})$ does admit a different selector ($Y \mapsto \min Y$), no
selector exists in general. Let
$$X = \omega_1^{\mathrm{op}} \oplus \omega_2$$
be the ordinal sum of the antiordinal of $\omega_1$ and the ordinal $\omega_2$, equipped with its
interval bornology $\mathcal{B} = \mathcal{B}_{\le}$ and discrete coarse space $X_{\mathcal{B}}$.
Then:

1. $X$ is nonempty, $\mathcal{B}$ is unbounded, $X_{\mathcal{B}}$ is connected and discrete,
   $(X, \le)$ is the ordinal sum of an antiordinal and an ordinal, $\mathcal{B}$ has an interval
   base, and $X_{\mathcal{B}}$ admits a 2-selector (mapping $\{x, y\}$ to $\min(x, y)$).
2. $X_{\mathcal{B}}$ admits **no** coarse selector $s : \mathcal{B} \setminus \{\emptyset\} \to X$.
   Indeed, assuming a selector $s$ exists, using $\mathrm{cf}(\omega_2) = \aleph_2 > \aleph_0$ and
   $\mathrm{cf}(\omega_1) = \aleph_1 > \aleph_0$ one constructs bounded countable tail sets
   $U_\delta \subset (\delta, \tau(\delta)]_R$ with $s(U_\delta \cup \{0_R\}) = 0_R$ for all
   $\delta < \omega_2$, and similarly $T \subset [-\sigma, -\gamma^*)_L$ with
   $s(T \cup \{0_L\}) = 0_L$ for any $\gamma^* < \omega_1$. Since
   $|\omega_1| = \aleph_1 < \aleph_2 = \mathrm{cf}(\omega_2)$, the left bound of the output box
   for $E_{[0_L, \tau(\delta)]}$ takes a constant value $\gamma^*$ on a cofinal subset of
   $\omega_2$. Choosing $T$ past $\gamma^*$ and then choosing $\delta$ past the right bound of
   the output box for $E_{[-\sigma, 0_R]}$, macro-uniformity of $s$ on the pair
   $(T \cup \{0_L\}, T \cup U_\delta)$ forces $s(T \cup U_\delta) \in U_\delta$, whereas
   macro-uniformity on $(T \cup U_\delta, U_\delta \cup \{0_R\})$ forces $s(T \cup U_\delta)$ to
   lie to the left of $\delta$, a contradiction.

- **Formalized refutations and non-vacuity (standard Lean axioms):**
  - `Papers.arxiv_2101_07199.counterexampleSpace_standing_hypotheses`
  - `Papers.arxiv_2101_07199.not_hasSelector_boundedFamily_counterexampleSpace`
  - `Papers.arxiv_2101_07199.theorem1_iii_imp_i_false`
  - `Papers.arxiv_2101_07199.theorem1_ii_imp_i_false`
  in `Papers/arxiv_2101_07199/Counterexample.lean`.

### 1c. Sharp sufficient condition and downstream impact

Whenever $\mathcal{B} = \mathcal{B}_{\le}$ for a linear order $\le$ on $X$ in which every
nonempty $\mathcal{B}$-bounded set has a least element (or every nonempty $\mathcal{B}$-bounded
set has a greatest element) — formalized as `Papers.arxiv_2101_07199.HasBoundedExtrIntervalBase`
— taking the least (or greatest) element of each $Y \in \mathcal{B} \setminus \{\emptyset\}$
yields a genuine macro-uniform selector on $X_{\mathcal{B}}$
(`Papers.arxiv_2101_07199.hasSelector_boundedFamily_of_hasBoundedExtrIntervalBase`).

All downstream results in `arXiv:2101.07199v3` remain mathematically true without the refuted
implication `(iii) ⇒ (i)`:

- **Corollary 2** (`main.tex:348-355`) uses only `(i) ⇒ (ii) ⇒ (iii)` (`Theorem1.lean`).
- **Corollary 3** (`main.tex:358-375`) constructs a right well-ordered linear order on $X$, which
  satisfies `HasBoundedExtrIntervalBase`, so $X_{\mathcal{B}}$ genuinely admits a selector
  (`Applications.lean`).
- **Remark 4** (`main.tex:378-388`) is independent, and $\omega^{\mathrm{op}} \oplus \omega_1$
  also satisfies `HasBoundedExtrIntervalBase` (hence admits a selector).
- **Theorem 5** (`main.tex:392-418`), **Remark 6** (`main.tex:422-444`), and **Section 3 Comments
  1–2** (`main.tex:457-491`) are unaffected and proved in full.
