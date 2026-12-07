# Independence, infinite dimension, and operators (`arXiv:2107.11834v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Orbit Index in the Proof of Proposition 5.1 (Section 5, line 363)

- **Source location**: `article.tex` (`arXiv:2107.11834v5`, submitted 2021-07-25, revised 2023-06-19), Section 5, proof of Proposition 5.1, line 363.
- **Note**: In the second half of the forward direction ($\Rightarrow$), the proof fixes $a \in I$ minimizing $|I \setminus Orb_\phi(a)|$, chooses for each $b \in I$ a pair $(m(b), n(b)) \in \mathbb{N}^2$ minimizing $m(b) + n(b)$ subject to $\phi^{m(b)}(b) = \phi^{n(b)}(a)$, sets $e_i = a_{n(i) - m(i)}$ for a linearly independent sequence $(a_k)_{k \in \mathbb{N}}$, and then argues that $Orb_\phi(a) = I$ by writing:
  > otherwise, $\exists b \in I \setminus Orb_\phi(a)$, and so $e_b = a_{n(b)-m(b)} = e_{\phi^{n(b)}(a)}$ with $b \neq \phi^{n(b)}(a)$, contradicting the independence of $(e_i)_{i \in I}$.

  For every $k \in \mathbb{N}$, the minimal pair for $\phi^k(a)$ is $(m(\phi^k(a)), n(\phi^k(a))) = (0, k)$ (since $a, \phi(a), \phi^2(a), \dots$ are pairwise distinct by Lemma 5.1), so $e_{\phi^k(a)} = a_k$. Consequently $e_{\phi^{n(b)}(a)} = a_{n(b)}$, whereas $e_b = a_{n(b) - m(b)}$. Whenever $b \notin Orb_\phi(a)$, we have $m(b) \ge 1$ (since $m(b) = 0$ implies $b = \phi^{n(b)}(a) \in Orb_\phi(a)$), so $n(b) - m(b) < n(b)$ and $e_b \neq e_{\phi^{n(b)}(a)}$ by injectivity of $(a_k)_{k \in \mathbb{N}}$. The matching orbit element is instead $j = \phi^{n(b) - m(b)}(a)$, which satisfies $e_j = a_{n(b) - m(b)} = e_b$ and $j \in Orb_\phi(a)$ (hence $b \neq j$).
- **Counterexample**: Formalized in `errata_prop5_1_index_discrepancy` (`Papers/arxiv_2107_11834/Errata.lean`), taking $I = \mathrm{Option}\,\mathbb{N}$, $\phi(\mathrm{none}) = \mathrm{some}\,1$, $\phi(\mathrm{some}\,n) = \mathrm{some}\,(n + 1)$, $E = \mathbb{N} \to_0 K$, $a_k = \delta_k$, $a = \mathrm{some}\,0$, and $b = \mathrm{none} \notin Orb_\phi(a)$. Here $a = \mathrm{some}\,0$ minimizes $|I \setminus Orb_\phi(x)| = 1$, $(m(b), n(b)) = (1, 1)$, and $e_b = a_0 \neq a_1 = e_{\phi^{n(b)}(a)}$, whereas $j = \phi^{n(b) - m(b)}(a) = \mathrm{some}\,0$ satisfies $e_j = e_b$ and $b \neq j$.
- **Amended proof**: Formalized in `forall_shiftIndependenceProp_iff_exists_forwardOrbit_eq_univ` (`Papers/arxiv_2107_11834/CountableExtensions.lean`) using $j = \phi^{[n(b) - m(b)]}(a)$.

### 2. Quantifier Scope and Domain in Proposition 6.1 (Section 6, condition 4)

- **Source location**: `article.tex` (`arXiv:2107.11834v5`), Section 6, Proposition 6.1, condition 4 (line 384) and proof (line 437).
- **Note**: In Proposition 6.1, condition 2 specifies $T(I^*, j) \in L(\operatorname{span}(e_k)_{k \in G(I^*)}, E)$ for each $(I^*, j) \in \mathcal{P}_{\omega,*}(I) \times J$, whereas condition 4 is written as $\forall i \in I : \dim\operatorname{span}\{T(I^*, j) e_i\}_{j \in J} = \infty$, leaving $I^*$ unbound and quantifying $i \in I$ outside the domain $\operatorname{span}(e_k)_{k \in G(I^*)}$ of $T(I^*, j)$. In the proof of Proposition 6.1 (and in Examples 6.1 and 6.2), condition 4 is applied only for a given $I^* \in \mathcal{P}_{\omega,*}(I)$ and $i = u(I^*) \in I^* \subseteq G(I^*)$. In the Lean formalization (`linearIndependent_of_rel_span_induction` in `Papers/arxiv_2107_11834/Generalization.lean`), condition 4 binds `∀ s : { s : Finset I // s.Nonempty }` (corresponding to $I^* \in \mathcal{P}_{\omega,*}(I)$) and restricts $i$ to `(G s).1` so that $T(I^*, j) e_i$ is well-typed without weakening the theorem or its applications. In addition, the displayed sum in the proof of Proposition 6.1 (`article.tex`, line 437) contains a minor typographic slip writing $T(I^*, j'') f_{i''}$ where $T(I^*, j'') e_{i''}$ is intended.

## Source & Attribution

- **Title**: *Independence, infinite dimension, and operators*
- **Author(s)**: Nizar El Idrissi, Samir Kabbaj
- **Copyright**: Copyright © 2021 Nizar El Idrissi, Samir Kabbaj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11834 (`arXiv:2107.11834v5`, submitted 2021-07-25, revised 2023-06-19); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, corollaries, and examples from the compiled LaTeX source (`article.tex`, `arXiv:2107.11834v5`, submitted 2021-07-25, revised 2023-06-19). All proofs are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`) only, with no extra axioms or imported megatheorems.

## Module Structure

| Module | Source Section | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2107_11834/OrderTheory.lean` | Section 3 | `IsOrderProjection`, `le_projection_iterate` (Lemma 3.1), `double_le_projection_iterate` (Lemma 3.2), `seq_le_projection_iterate` (Lemma 3.3) |
| `Papers/arxiv_2107_11834/Orbits.lean` | Sections 2, 5, 6 | `forwardOrbit`, `injective_iterate_of_infinite_forwardOrbit` (Lemma 5.1), `exists_iterate_eq_of_infinite_of_cofinite` (Lemma 5.2), `exists_forwardOrbit_eq_univ_iff_conj_succ` (Lemma 5.3), `cofinite_forwardOrbit_iterate` & `cofinite_forwardOrbit_of_iterate_eq` (Lemma 6.1), `forall_cofinite_forwardOrbit_of_eq_univ` (Corollary 6.1), `exists_almost_invariant_finset_of_forwardOrbit_eq_univ` (Lemma 6.2) |
| `Papers/arxiv_2107_11834/ModelTheory.lean` | Abstract, Section 1, Section 4 | `mem_substructureClosure_range_of_mem_initial` (Proposition 4.1), `forall_notMem_substructureClosure_of_forall_exists_ge` (Corollary 4.1), `vectorSpaceLanguage` & `mem_vectorSpaceClosure_iff_mem_span` (Example 4.1), `linearIndependent_of_shift_of_infinite_rank` (Proposition 1.1), `linearIndependent_iff_infinite_rank_of_shift` (Abstract / Section 1), `linearIndependent_iterate_of_infinite_rank` (Corollary 4.2) |
| `Papers/arxiv_2107_11834/CountableExtensions.lean` | Section 5 | `shiftIndependenceProp`, `forall_shiftIndependenceProp_iff_exists_forwardOrbit_eq_univ` (Proposition 5.1) |
| `Papers/arxiv_2107_11834/Generalization.lean` | Section 6 | `relPow` (Definition 6.1), `linearIndependent_of_rel_span_induction` (Proposition 6.1), `linearIndependent_of_shift_of_infinite_rank_via_rel` (Example 6.1), `linearIndependent_of_full_orbit_shift_of_infinite_rank` (Example 6.2) |
| `Papers/arxiv_2107_11834/Errata.lean` | Section 5 & Section 6 | `errata_prop5_1_index_discrepancy` (counterexample to the proof step in Proposition 5.1), `intendedDomain_rel_span_induction_witness` (joint non-vacuity witness) |
