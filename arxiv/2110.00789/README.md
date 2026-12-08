# Kernels and Small Quasi-Kernels in Digraphs (`arXiv:2110.00789`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2110.00789` (*Kernels and Small Quasi-Kernels in Digraphs* by Allan
van Hulst, submitted `2021-10-02`, `small_qkernel.tex`).

## Formalization Notes

The notes below record a proof-step discrepancy identified while formalizing **Allan van Hulst**,
*"Kernels and Small Quasi-Kernels in Digraphs"* (`arXiv:2110.00789`, submitted `2021-10-02`,
`small_qkernel.tex`). Every formal theorem, lemma, and definition statement in `arXiv:2110.00789` is
mathematically sound and holds under the paper's standing assumptions; the note below concerns the
choice of vertex in the inductive step of Theorem 1.

---

### 1. Unjustified Existential Assumption on `u ∈ S` in the Inductive Step of Theorem 1

- **Source location (`arXiv:2110.00789`)**:
  - Proof of Theorem 1 (``, `small_qkernel.tex`, lines 216–217).
- **Proof-step discrepancy**:
  In the proof of Theorem 1, for an inward-dominated quasi-kernel $K \subseteq V(D)$, the author
  defines
  \[
    S = \{u \in K \mid u \text{ does not have an \textsc{epon} with regard to } K\}
  \]
  and proceeds by strong induction on $|S|$. In the inductive step (lines 216–217), the text
  writes:
  > *"Assume that $|S|>0$ and assume that there exists a vertex $u\in S$ such that $u$ does not
  > have an \textsc{epon} with regard to $S$ in $D$."*

  When $S$ is a proper nonempty subset of $K$, such a vertex $u \in S$ lacking an external private
  out-neighbor (\textsc{epon}) with regard to $S$ need not exist, even when $D$ is finite, loopless,
  and source-free and $K$ is a kernel of $D$. Specifically, a vertex $u \in S$ may have an
  out-neighbor $v \notin K$ whose only other in-neighbors in $K$ lie in $K \setminus S$; then $v$
  is not an \textsc{epon} of $u$ with regard to $K$, yet $v$ becomes an \textsc{epon} of $u$ with
  regard to $S$.
- **Lean counterexample**:
  `Papers.arxiv_2110_00789.errata_nonEponSet_all_have_epon_in_self` in
  `Papers/arxiv_2110_00789/MainTheorem.lean` constructs an explicit 7-vertex digraph
  `errataCounterexampleDigraph : Digraph (Fin 7)` and kernel $K = \{0, 1, 2\}$ (with arcs
  $0 \to 3, 4$; $1 \to 3, 5$; $2 \to 4, 5, 6$; and $3 \to 0, 4 \to 1, 5 \to 2$), verifying under standard
  Lean axioms that:
  - `errataCounterexampleDigraph` is finite, loopless, and source-free;
  - $K = \{0, 1, 2\}$ is a kernel (and hence an inward-dominated quasi-kernel by Lemma 1);
  - $S = \mathrm{nonEponSet}(D, K) = \{0, 1\}$ has cardinality $|S| = 2 > 0$;
  - yet every $u \in S$ has an \textsc{epon} with regard to $S$ ($4$ for $0$, and $5$ for $1$).
- **Amended proof**:
  Items (1)–(3) of the inductive step (`small_qkernel.tex`, lines 229–267) depend only on $u \in S$
  (that $u$ has no \textsc{epon} with regard to $K$) and never use the assumption that $u$ has no
  \textsc{epon} with regard to $S$. Dropping the extra condition on $u$ and picking an arbitrary
  $u \in S$ (which exists directly from $|S| > 0$) establishes premises (1)–(3) for $K \setminus \{u\}$
  (`nonEponSet_sdiff_singleton_ssubset`, `IsInwardDominated.isOutQuasiKernel_sdiff_singleton`, and
  `IsInwardDominated.isInwardDominated_sdiff_singleton`) and proves Theorem 1 unconditionally
  (`exists_isOutQuasiKernel_ncard_le_of_exists_isOutKernel`).

## Source & Attribution

- **Title**: *Kernels and Small Quasi-Kernels in Digraphs*
- **Author**: Allan van Hulst
- **Copyright**: Copyright © 2021 Allan van Hulst ("The author. Released under the CC BY license
  (International 4.0).")
- **Source**: https://arxiv.org/abs/2110.00789 (`arXiv:2110.00789v1`, submitted `2021-10-02`,
  `small_qkernel.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical URL: https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The source preprint is provided as-is without warranties of any
  kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2110_00789.lean` and
  `Papers/arxiv_2110_00789/*.lean`) and companion documentation (`README.md`) are an
  AI-generated mathematical formalization adapted from the source preprint `arXiv:2110.00789` by
  translating its definitions, statements, and proofs into Lean 4.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by or
  affiliation with the original author or copyright holder.

## Mathematical Scope

Every formal definition, conjecture, supporting lemma, and main theorem in `small_qkernel.tex` is
formalized in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry` declarations and zero external megatheorem axioms:

- **Kernels, quasi-kernels, external private out-neighbors, inward domination, and the
  Erdős–Székely Conjecture (`Defs.lean`)**:
  Formalizes kernels (`IsOutKernel`) and quasi-kernels (`IsOutQuasiKernel`) in the source paper's
  outgoing-reachability convention together with exact equivalences to `Digraph.IsKernelSet`,
  `Digraph.IsQuasiKernel`, and `Digraph.SmallQuasiKernelConjecture` under arc reversal, as well as
  external private out-neighbors (`IsEpon`, `HasEpon`, `nonEponSet`) and inward-dominated
  quasi-kernels (`IsInwardDominated`).
- **Supporting lemmas, main theorem, and concrete witnesses (`MainTheorem.lean`)**:
  Proves Lemma 1 (`IsOutKernel.isInwardDominated`), Lemma 2 (`HasEpon.mono`), Lemma 3
  (`ncard_le_of_total_injective_rel`, `ncard_le_half_of_forall_hasEpon`,
  `ncard_le_half_real_of_forall_hasEpon`), and Theorem 1
  (`exists_isOutQuasiKernel_ncard_le_of_isInwardDominated`,
  `exists_isOutQuasiKernel_ncard_le_of_exists_isOutKernel`,
  `exists_isOutQuasiKernel_ncard_le_real_of_exists_isOutKernel`), showing that every finite
  source-free digraph having a kernel possesses a quasi-kernel of size at most $|V(D)|/2$ (dropping
  the paper's redundant standing looplessness assumption outside the kernel). Also includes
  concrete finite witnesses (`cycTournamentFinThree_no_kernel`, `noEponExample_witness`,
  `withEponExample_witness`) and a machine-checked counterexample to the extra existential
  assumption in the inductive step of Theorem 1 (`errata_nonEponSet_all_have_epon_in_self`).

## Section-to-Module Mapping

| Source item (`small_qkernel.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Standing definitions (lines 38–50) | `Papers.arxiv_2110_00789.Defs` | `IsOutKernel`, `isOutKernel_iff_reverse_isKernelSet`, `IsOutQuasiKernel`, `isOutQuasiKernel_iff_reverse_isQuasiKernel`, `IsOutKernel.isOutQuasiKernel` |
| Conjecture 1 (``, lines 60–63) | `Papers.arxiv_2110_00789.Defs` | `ErdosSzekelyConjecture`, `ErdosSzekelyConjectureReal`, `erdosSzekelyConjecture_iff_real`, `erdosSzekelyConjecture_iff_smallQuasiKernelConjecture` |
| Definition 1 (``, lines 97–103) | `Papers.arxiv_2110_00789.Defs` | `IsEpon`, `HasEpon`, `nonEponSet` |
| Definition 2 (``, lines 109–114) | `Papers.arxiv_2110_00789.Defs` | `IsInwardDominated` |
| Lemma 1 (``, lines 132–143) | `Papers.arxiv_2110_00789.MainTheorem` | `IsOutKernel.isInwardDominated` |
| Lemma 2 (``, lines 145–157) | `Papers.arxiv_2110_00789.MainTheorem` | `HasEpon.mono`, `nonEponSet_subset_of_subset` |
| Lemma 3 (``, lines 159–188) | `Papers.arxiv_2110_00789.MainTheorem` | `ncard_le_of_total_injective_rel`, `ncard_le_half_of_forall_hasEpon`, `ncard_le_half_real_of_forall_hasEpon` |
| Theorem 1 (``, lines 194–268) | `Papers.arxiv_2110_00789.MainTheorem` | `nonEponSet_sdiff_singleton_ssubset`, `IsInwardDominated.isOutQuasiKernel_sdiff_singleton`, `IsInwardDominated.isInwardDominated_sdiff_singleton`, `exists_isOutQuasiKernel_ncard_le_of_isInwardDominated`, `exists_isOutQuasiKernel_ncard_le_of_exists_isOutKernel`, `exists_isOutQuasiKernel_ncard_le_real_of_exists_isOutKernel` |
| Examples & Figure 1 (``) | `Papers.arxiv_2110_00789.MainTheorem` | `cycTournamentFinThree_no_kernel`, `noEponExample_witness`, `withEponExample_witness`, `errata_nonEponSet_all_have_epon_in_self` |
| Umbrella export | `Papers.arxiv_2110_00789` | Re-exports `Defs` and `MainTheorem` |

## Related formalizations

- **Companion Coq formalization (Allan van Hulst)** — Authors' companion Coq formalization described in arXiv:2110.00789 (no separate public repository URL); this Lean 4 package is an independent AI-generated formalization from the paper.
