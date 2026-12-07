# Domain Range Semigroups and Finite Representations (`arXiv:2106.02709`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jaš Šemrl, *"Domain Range Semigroups and Finite Representations"* (`arXiv:2106.02709`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Domain Range Semigroups and Finite Representations*
- **Author(s)**: Jaš Šemrl
- **Copyright**: Copyright © 2021 Jaš Šemrl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.02709 (`arXiv:2106.02709v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies the representation class $R(\mathrm{D}, \mathrm{R}, *)$ of algebras of binary relations closed under domain $\mathrm{D}$, range $\mathrm{R}$, and demonic composition $*$, and proves two main results:

1. **Non-finite axiomatisability** (Sections 3–5): $R(\mathrm{D}, \mathrm{R}, *)$ is elementary (axiomatised by a countable first-order theory $\Sigma = \{\sigma_n \mid n < \omega\}$ encoding finite representation games $\Gamma_n(\mathcal{S})$), yet it cannot be axiomatised by any finite first-order theory in the signature $\{\mathrm{D}, \mathrm{R}, *\}$. This is established via a family of finite structures $\mathcal{S}_n$ ($n \ge 1$) that fail representability due to a cyclic demonic-refinement chain while admitting an $n$-round winning strategy for Eloise in $\Gamma_n(\mathcal{S}_n)$.
2. **Finite representation property for converse-containing reducts** (Section 6): for every signature $\{\mathrm{D}, \mathrm{R}, \smile, ;\} \subseteq \tau \subseteq \{0, 1, \mathrm{D}, \mathrm{R}, \le, 1', \smile, ;\}$, every finite representable $\tau$-structure admits a representation over a finite base set.

Section 7 of the preprint poses three open problems (`main.tex:622-632`), which are open questions rather than claimed theorems.

## Main Results

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Lemma 1 (`lem:winStrat`, L218–221) | `Papers.arxiv_2106_02709.representable_iff_hasWinningStrategyOmega` | A countable `{D, R, *}`-structure is representable iff Eloise has a winning strategy in `Γ(S)`. |
| Lemma 2 (`lem:sigma`, L227–230) | `Papers.arxiv_2106_02709.sigmaSentence_realize_iff`, `Papers.arxiv_2106_02709.representable_iff_models_sigmaTheory`, `Papers.arxiv_2106_02709.exists_game_sentences` | First-order sentences `σ_n` characterize winning strategies in `Γ_n(S)`, and `Σ = {σ_n}` axiomatises `R(D, R, *)` for arbitrary structures. |
| Lemma (Section 4, L285–286) | `Papers.arxiv_2106_02709.demonicRefines_sound`, `Papers.arxiv_2106_02709.demonicRefinesStep_sound`, `Papers.arxiv_2106_02709.not_representable_of_demonicRefines_cycle` | Syntactic demonic refinement `s ≼ t` implies relational demonic refinement under every representation; cycles between distinct elements obstruct representability. |
| Lemma 4 (`lem:nonrep`, L368–371) | `Papers.arxiv_2106_02709.sn_not_representable` | For every `1 ≤ n`, `S_n` is not `{D, R, *}`-representable (repaired boundary `n ≥ 1`; see Formalization Notes). |
| Lemma 5 (`lem:ws`, L377–380) | `Papers.arxiv_2106_02709.sn_hasWinningStrategyFin` | For every `n : ℕ`, Eloise has a winning strategy in the `n`-round game `Γ_n(S_n)` (on the completed composition table; see Formalization Notes). |
| Theorem (Section 5, L475–477) | `Papers.arxiv_2106_02709.not_finitely_axiomatisable_nonempty`, `Papers.arxiv_2106_02709.not_finitely_axiomatisable` | `R(D, R, *)` cannot be axiomatised by any finite first-order theory in `{D, R, *}` (in any universe `Type u`). |
| Proposition 1 (`prop:simclass`, L515–518) | `Papers.arxiv_2106_02709.hasFRP_of_coreOps_subset` | Every signature `{D, R, ⌣, ;} ⊆ τ ⊆ {0, 1, D, R, ≤, 1', ⌣, ;}` has the finite representation property. |

## Module Structure

- `Papers/arxiv_2106_02709.lean` — root module re-exporting all submodules.
- `Papers/arxiv_2106_02709/Defs.lean` — relational operations (`relDom`, `relRan`, `relDComp`, `relDRefines`), the first-order signature `drLang`, `{D, R, *}`-representations (`DRRepresentation`), and representability (`DRRepresentable`).
- `Papers/arxiv_2106_02709/DemonicRefinement.lean` — inductive syntactic demonic refinement (`DemonicRefines`), soundness under representations, and cycle obstruction.
- `Papers/arxiv_2106_02709/Networks.lean` — labelled networks, consistency, moves, and finite/infinite representation games `Γ_n(S)` and `Γ(S)`.
- `Papers/arxiv_2106_02709/Games.lean` — fair-scheduled limit construction and Lemma 1 (`lem:winStrat`).
- `Papers/arxiv_2106_02709/GameFormulas.lean` — first-order game formulas `σ_n`, Downward Löwenheim–Skolem and compactness lift to uncountable structures, and Lemma 2 (`lem:sigma`).
- `Papers/arxiv_2106_02709/FiniteRepProperty.lean` — closed-set finite representation construction (including the finite product handling of `1 ∈ τ`) and Proposition 1 (`prop:simclass`).
- `Papers/arxiv_2106_02709/SnStructure.lean` — the finite structures `Sn n`, cyclic indexing, Lemma 4 (`lem:nonrep`), and the two formalization-note counterexamples (`sn_zero_representable`, `SnLiteral`, `not_hasWinningStrategy_snLiteral`).
- `Papers/arxiv_2106_02709/SnClusters.lean` — cluster-state network representation (`ClusterState`), closure invariants (`ClusterState.Valid`), cyclic slack (`ClusterState.abSlack`), and cluster-preserving extensions.
- `Papers/arxiv_2106_02709/SnGameStrategy.lean` — Eloise's one-step response strategy and survival theorem (`ClusterState.canSurvive_of_valid_abSlack`).
- `Papers/arxiv_2106_02709/NonFinitelyAxiomatisable.lean` — initialization states, Lemma 5 (`lem:ws`), Theorem 1 (`not_finitely_axiomatisable_nonempty`, `not_finitely_axiomatisable`), and non-vacuity witnesses.

## Formalization Notes

Two small discrepancies in the definition and boundary quantification of $\mathcal{S}_n$ in Section 5 of `arXiv:2106.02709` required clarification during formalization; both are accompanied by compiling counterexamples and sharp repairs under standard Lean axioms.

1. **`n = 0` boundary of Lemma `lem:nonrep` (`main.tex:309, 368-375`, `arXiv:2106.02709`).**
   Section 5 defines $\mathcal{S}_n$ for all $n < \omega$ (`main.tex:309`, with $N = 2n + 1$) and states Lemma `lem:nonrep` (`main.tex:368-371`) without explicitly restricting to $n \ge 1$, although its proof (`main.tex:374`) selects distinct indices $i \ne j < N$. For $n = 0$ ($N = 1$), there is only a single index $i = 0$ and $\mathcal{S}_0$ is representable: `Papers.arxiv_2106_02709.sn_zero_representable` constructs an explicit faithful $\{\mathrm{D}, \mathrm{R}, *\}$-representation of `Sn 0` over `Fin 9`. The repaired statement `Papers.arxiv_2106_02709.sn_not_representable` adds the sharp hypothesis `1 ≤ n`, which suffices for the compactness argument of Theorem 1 (`main.tex:475-481`).

2. **Element listing and composition table of $\mathcal{S}_n$ (`main.tex:311, 317, 324-337`, `arXiv:2106.02709`).**
   The carrier listing at `main.tex:311` omits $cd_i$ (which is used throughout `main.tex:317, 324, 332-333, 353, 390-434`), `main.tex:317` omits $\mathrm{D}(cd_i) = m_i$ (depicted as a loop at $m_i$ in Fig. 3), and the non-zero composition list at `main.tex:324-337` omits three associative products:
   $$d_i * cdb_i = db_i, \qquad cd_i * cdb_i = cdb_i, \qquad acd_i * cd_i = acd_i.$$
   Under the literal reading of `main.tex:324-337` where omitted products evaluate to $0$ (formalized as `Papers.arxiv_2106_02709.SnLiteral n`), Eloise does not have a winning strategy in $\Gamma_n(\mathcal{S}_n^{\mathrm{lit}})$ once $n \ge 4$: `Papers.arxiv_2106_02709.not_hasWinningStrategy_snLiteral` proves `¬ HasWinningStrategyFin (SnLiteral n) 4` for every `n : ℕ` (with corollary `Papers.arxiv_2106_02709.not_hasWinningStrategy_snLiteral_self` for `4 ≤ n`) by initiating $(acd_0, 0)$ and exploiting $acd_0 * cd_0 = 0$. Restoring $cd_i$, $\mathrm{D}(cd_i) = m_i$, and the three associative products yields `Papers.arxiv_2106_02709.Sn n`, on which Lemma 4 (`sn_not_representable`), Lemma 5 (`sn_hasWinningStrategyFin`), and Theorem 1 (`not_finitely_axiomatisable`) hold in full.
