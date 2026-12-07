# Formalization of *On certain semigroups of transformations with an invariant set* (`arXiv:2107.00726`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mosarof Sarkar and Shubh N. Singh, *On certain semigroups of
transformations with an invariant set* (*Asian-European Journal of Mathematics* 2022,
`arXiv:2107.00726`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) from `main.tex`. All paper-level declarations are
contained in `namespace Papers.arxiv_2107_00726`.

## Source & Attribution

- **Title**: *On certain semigroups of transformations with an invariant set*
- **Author(s)**: Mosarof Sarkar, Shubh N. Singh
- **Copyright**: Copyright © 2021–2022 Mosarof Sarkar, Shubh N. Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.00726 (`arXiv:2107.00726v1`; *Asian-European Journal of
  Mathematics* 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2107_00726.lean`,
  `Papers/arxiv_2107_00726/*.lean`, and the supporting semigroup modules
  `PaperLib/GroupTheory/Semigroup/{PreInverse,SurjectiveTransformation,InvariantTransformation,InvariantGreen}.lean`)
  and companion `README.md` are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope & Mathematical Notes

All formalizable compiled results across Sections 1–5 of `main.tex`
(regularity and unit-regularity of $\overline{\Omega}(X, Y)$, $\overline{S}(X, Y)$, and
$\mathrm{Fix}(X, Y)$, Green's relations and the $\mathcal{D} = \mathcal{J}$ finiteness dichotomy
on $\overline{\Omega}(X, Y)$, the explicit counterexample on $\mathbb{N}$ separating $\mathcal{J}$
and $\mathcal{D}$, and the ideal and kernel classification of $\overline{\Omega}(X, Y)$) are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Self-maps are modeled as elements of the opposite endomorphism monoid `(Function.End X)ᵐᵒᵖ` so
  that monoid multiplication `(α * β).unop x = β.unop (α.unop x)` matches the paper's diagram-order
  (left-to-right) composition convention verbatim.
- Several theorems hold in slightly greater generality than stated in the prose (for example without
  requiring `[Nonempty X]` or `Y.Nonempty`, without cardinal upper bounds $s \le \lvert Y \rvert$
  and $t \le \lvert X \setminus Y \rvert$ in $J(s, t)$, without `[Infinite A]` on the
  sub-multiplicativity of $n(\alpha)$, without `F.Nonempty` on $F = J(F)$, and without
  `[Infinite X]` on the ideal characterization of $\Omega(X)$). These unnecessary assumptions are
  omitted where the proof does not depend on them, while `Y.Infinite` and `[Infinite X]` are kept
  on nonemptiness and kernel theorems where they are mathematically essential.

## Module Structure

- `Papers/arxiv_2107_00726.lean`: top-level module re-exporting all paper modules.
- `Papers/arxiv_2107_00726/Regularity.lean` (Sections 1–3): inclusion chain and finite-$Y$ collapse,
  transversal-image lemma (``), regularity $\mathrm{reg}(\overline{\Omega}(X, Y))
  = \overline{S}(X, Y)$ (``, ``), pre-inverse stability
  (``), and regularity of $\mathrm{Fix}(X, Y)$ (Proposition 3.12).
- `Papers/arxiv_2107_00726/UnitRegularity.lean` (Section 3): elementwise and global unit-regularity
  criteria and finiteness characterizations for $\overline{S}(X, Y)$, $\overline{\Omega}(X, Y)$,
  and $\mathrm{Fix}(X, Y)$ (``, ``,
  ``, ``, ``, Theorem 3.9,
  Proposition 3.13) and intended-domain witnesses on $\mathbb{N}$.
- `Papers/arxiv_2107_00726/Green.lean` (Section 4): characterizations of $\le_{\mathcal{L}}$,
  $\mathcal{L}$, $\le_{\mathcal{R}}$, $\mathcal{R}$, $\mathcal{H}$, and $\mathcal{D}$ on
  $\overline{\Omega}(X, Y)$ (``, ``,
  ``, ``, ``,
  ``, ``).
- `Papers/arxiv_2107_00726/GreenDichotomy.lean` (Section 4): characterizations of $\le_{\mathcal{J}}$
  and $\mathcal{J}$ on $\overline{\Omega}(X, Y)$ (``,
  ``), Example 4.11 on $\mathbb{N}$ separating $\mathcal{J}$ from
  $\mathcal{D}$, and the $\mathcal{D} = \mathcal{J}$ finiteness dichotomy (Theorem 4.12,
  ``, Corollary 4.13).
- `Papers/arxiv_2107_00726/Ideals.lean` (Section 5): non-full fiber count $n(\alpha)$ and
  sub-multiplicativity (``), cardinal ideals $J(s, t)$ (``) and
  $\mathcal{J}$-class saturation, partition-generated ideals $J(F)$ (``,
  ``, ``, ``), and kernel theorems for
  $\overline{\Omega}(X, Y)$ (``) and $\Omega(X)$.

## Formalization Notes

None. All compiled definitions, lemmas, propositions, theorems, corollaries, and examples in
`main.tex` (*On certain semigroups of transformations with an
invariant set*, Mosarof Sarkar and Shubh N. Singh, *Asian-European Journal of Mathematics* 2022,
`arXiv:2107.00726`) formalize faithfully without mathematical discrepancies.
