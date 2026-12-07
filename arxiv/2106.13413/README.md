# Is the free locally convex space $L(X)$ nuclear? (`arXiv:2106.13413`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Arkady Leiderman and Vladimir Uspenskij, *"Is the free locally convex space $L(X)$ nuclear?"*, `arXiv:2106.13413v3` (2021-09-12).

## Source & Attribution

- **Title**: *Is the free locally convex space $L(X)$ nuclear?*
- **Author(s)**: Arkady Leiderman, Vladimir Uspenskij
- **Copyright**: Copyright © 2021 Arkady Leiderman, Vladimir Uspenskij (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.13413v3 (`arXiv:2106.13413v3`, revised 2021-09-12); arXiv math.GN, math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, facts, propositions, theorems, corollaries, and examples across Sections 1–4 of `arXiv:2106.13413v3` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms. Section 5 of the paper consists solely of open research problems (Problems 5.1–5.7) rather than proved claims.

## Module Structure

- [`Papers/arxiv_2106_13413/Defs.lean`](Papers/arxiv_2106_13413/Defs.lean): Topological and locally convex predicates (`NonTrivialConvergentSeq`, `IsProjectivelyCountable`, `IsPSpace`, `IsCellularLindelof`, `IsQSPseudocompact`) and equivalences with Definitions 1.2, 1.3, and 4.1.
- [`Papers/arxiv_2106_13413/NuclearMultiHilbert.lean`](Papers/arxiv_2106_13413/NuclearMultiHilbert.lean): Section 2 — Proposition 2.1, Theorem 2.2, Lemma 2.3, Lemma 2.4, Fact 2.5, Corollary 2.6, Theorem 2.7, Theorem 2.8, Proposition 2.9, and Corollary 2.10.
- [`Papers/arxiv_2106_13413/SchwartzMultiReflexive.lean`](Papers/arxiv_2106_13413/SchwartzMultiReflexive.lean): Section 3 — Lemma 3.2, Theorem 3.3, Lemma 3.4, Theorem 3.5, Theorem 3.6, Theorem 3.7 (including the $k_\omega$-space generalization), Lemma 3.8, Fact 3.9, Theorem 3.10, Corollary 3.11, Fact 3.12, Theorem 3.13, Corollary 3.14, and Example 3.15.
- [`Papers/arxiv_2106_13413/SchwartzFreeAbelian.lean`](Papers/arxiv_2106_13413/SchwartzFreeAbelian.lean): Section 4 — Lemma 4.2, Theorem 4.3, Fact 4.4, Fact 4.5, Corollary 4.6, Theorem 4.7, Corollary 4.8, and Example 4.9.

## Formalization Notes

None.
