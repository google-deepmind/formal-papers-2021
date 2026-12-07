# Deterministic Algorithms for the Hidden Subgroup Problem (`arXiv:2104.14436v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ashwin Nayak, *"Deterministic Algorithms for the Hidden Subgroup Problem"* (`arXiv:2104.14436v3`).

## Source & Attribution

- **Title**: *Deterministic Algorithms for the Hidden Subgroup Problem*
- **Author**: Ashwin Nayak (Department of Combinatorics and Optimization, and Institute for Quantum Computing, University of Waterloo)
- **Copyright**: Copyright © 2021–2022 Ashwin Nayak (retained under the source license; the preprint carries no separate institutional copyright notice).
- **Source**: `arXiv:2104.14436v3` (submitted `2021-04-29`, revised `2022-06-10`; published in *Quantum Information and Computation*, Vol. 22, No. 9&10 (2022), pp. 755–769; DOI `10.26421/QIC22.9-10-3`), [https://arxiv.org/abs/2104.14436](https://arxiv.org/abs/2104.14436)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal text: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original preprint is licensed as-is and as-available without representations or warranties of any kind; this Lean 4 formalization is likewise provided without warranties.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2104_14436/` and `Papers/arxiv_2104_14436.lean` (together with `README.md`) are an AI-generated adaptation translating and formalizing the mathematical definitions, algorithms, statements, and proofs of the source preprint into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Formalization Notes

None.

## Scope

This formalization covers **every** definition, lemma, theorem, corollary, and deterministic query algorithm in the compiled source of `arXiv:2104.14436v3` (`main.tex`), including:

- **Section 1 & Section 2 (The Simon Problem)**: Formalization of black-box Simon and Hidden Subgroup oracles (`QueryComplexity.HidesSimonElement`, `QueryComplexity.HidesSubgroup`), the explicit deterministic query algorithm `Papers.arxiv_2104_14436.simonAlgorithm` making $2^{\lfloor k/2 \rfloor} + 2^{\lceil k/2 \rceil}$ queries to decide whether $f : \mathbb{Z}_2^k \to S$ is injective or hides a nonzero element $s$ (and recover $s$), the matching query lower bound $q$ where $\binom{q}{2} \ge 2^k - 1$, and the bound $q \ge 2^{(k+1)/2}$ for $k \ge 2$ (`Papers.arxiv_2104_14436.thm_simon_det`).
- **Section 3 (The Abelian Hidden Subgroup Problem)**: Subset generating pairs $S_1 S_2 = G$ (`Subgroup.IsGeneratingPair`), explicit divisor-based generating pairs for cyclic groups $\mathbb{Z}_n$ (`AddSubgroup.exists_isGeneratingPair_zmod`) and odd prime-power products $\mathbb{Z}_{p^k} \times \mathbb{Z}_{p^l}$ (`AddSubgroup.exists_isGeneratingPair_zmod_prime_pow_prod`), closure under direct products (`Subgroup.IsGeneratingPair.prod`), the $2\sqrt{n}$ generating-pair existence theorem for arbitrary finite abelian groups (`Subgroup.exists_isGeneratingPair_finite_comm`), and the deterministic $\mathrm{O}(\sqrt{n})$ query algorithm `Papers.arxiv_2104_14436.abelianHSPAlg` that decides injectivity and recovers all elements of $H$ (`Papers.arxiv_2104_14436.cor_ahsp`).
- **Section 4 (The General Hidden Subgroup Problem)**: Existence of $\lceil \sqrt{n \ln n} \rceil$-size generating pairs for arbitrary finite groups of order $n > 1$ (`Subgroup.exists_isGeneratingPair_finite`), the deterministic $2\lceil \sqrt{n \ln n} \rceil$-query algorithm `Papers.arxiv_2104_14436.generalHSPAlg` that solves the Hidden Subgroup Problem and recovers all elements of $H$ (`Papers.arxiv_2104_14436.cor_non_abelian_hsp`), and the coset-transversal specialization (`Papers.arxiv_2104_14436.cosetTransversalHSPAlg`).
- **Section 5 (Subgroup-Dependent Query Complexity)**: The subgroup-product pigeonhole dichotomy (`Papers.arxiv_2104_14436.lem_pigeon_hole`), Algorithm 1 (`Papers.arxiv_2104_14436.findCollision`), and Theorem 5.2 (`Papers.arxiv_2104_14436.thm_fc`, `Papers.arxiv_2104_14436.thm_fc_abelian`, `Papers.arxiv_2104_14436.thm_fc_non_abelian`, `Papers.arxiv_2104_14436.thm_fc_non_abelian_subgroup`, `Papers.arxiv_2104_14436.thm_fc_clt`) proving $\mathrm{O}(\sqrt{n/m})$ query complexity for abelian groups, $\mathrm{O}(\sqrt{n \ln n})$ for general non-abelian groups, and $\mathrm{O}(\sqrt{(\kappa n/m)\ln(\kappa n/m)})$ when $G$ has a subgroup of order $n_1 \in [n/m, \kappa n/m]$ (including converse Lagrange theorem groups).
- **Section 6 (Finding the Hidden Subgroup)**: Algorithm 2 (`Papers.arxiv_2104_14436.findAbelianSubgroup`) and Theorem 6.1 (`Papers.arxiv_2104_14436.thm_abelian_find_hs`) recovering the full hidden subgroup $H$ in any finite abelian group in $\mathrm{O}((\log m)\sqrt{n/m})$ queries; Algorithm 3 (`Papers.arxiv_2104_14436.findNewCollision`) and Theorem 6.2 (`Papers.arxiv_2104_14436.thm_fnc`); Algorithm 4 (`Papers.arxiv_2104_14436.findSubgroup`) and Theorem 6.3 (`Papers.arxiv_2104_14436.thm_find_hs`) recovering $H$ whenever $G$ admits a subgroup of order $n/m$ intersecting $H$ trivially; and corollaries for semidirect and Zappa–Szép (bicrossed) products (`Papers.arxiv_2104_14436.thm_find_hs_of_isComplement'`, `Papers.arxiv_2104_14436.thm_find_hs_of_zappaSzepProduct`, `Papers.arxiv_2104_14436.thm_find_hs_of_semidirectProduct`, `Papers.arxiv_2104_14436.thm_find_hs_of_semidirectProduct_inr`).

All modules are `sorry`-free and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Architecture

| Module | Source Section | Contents |
| :--- | :--- | :--- |
| `PaperLib.GroupTheory.SubsetProduct.GeneratingPair` | Sections 3, 4, 5 | `Subgroup.IsGeneratingPair`, direct-product and coset-transversal constructions, explicit generating pairs for $\mathbb{Z}_n$ and $\mathbb{Z}_{p^k} \times \mathbb{Z}_{p^l}$, $2\sqrt{n}$ abelian bound, $\lceil\sqrt{n \ln n}\rceil$ non-abelian bound, subgroup product dichotomy, and CLT groups |
| `PaperLib.Computability.QueryComplexity.HiddenSubgroup` | Sections 1, 2, 3, 6 | `QueryComplexity.HidesSubgroup`, `QueryComplexity.HidesSimonElement`, quotient-group oracle reductions, batch set-query primitives (`OracleAlg.queryFinset`), query pullback (`OracleAlg.comapQuery`), and queried-finset agreement (`OracleAlg.queriedFinset`) |
| `Papers.arxiv_2104_14436.Simon` | Section 2 | `Papers.arxiv_2104_14436.simonAlgorithm`, exact query count $2^{\lfloor k/2 \rfloor} + 2^{\lceil k/2 \rceil}$, correctness on injective and Simon-hiding oracles, deterministic query lower bound, and `Papers.arxiv_2104_14436.thm_simon_det` |
| `Papers.arxiv_2104_14436.GeneratingPairHSP` | Sections 3 & 4 | `Papers.arxiv_2104_14436.generatingPairHSPAlg`, `Papers.arxiv_2104_14436.abelianHSPAlg`, `Papers.arxiv_2104_14436.generalHSPAlg`, `Papers.arxiv_2104_14436.cor_ahsp`, `Papers.arxiv_2104_14436.cor_non_abelian_hsp`, and coset-transversal specialization |
| `Papers.arxiv_2104_14436.FindCollision` | Sections 5 & 6 | `Papers.arxiv_2104_14436.lem_pigeon_hole`, `Papers.arxiv_2104_14436.InScaleWindow`, `Papers.arxiv_2104_14436.findCollision`, `Papers.arxiv_2104_14436.findNewCollision`, `Papers.arxiv_2104_14436.thm_fnc`, and `Papers.arxiv_2104_14436.thm_fc` |
| `Papers.arxiv_2104_14436.FindSubgroup` | Section 6 | `Papers.arxiv_2104_14436.findAbelianSubgroup`, `Papers.arxiv_2104_14436.thm_abelian_find_hs`, `Papers.arxiv_2104_14436.findSubgroup`, `Papers.arxiv_2104_14436.thm_find_hs`, semidirect and Zappa–Szép product corollaries, and concrete witnesses |
| `Papers.arxiv_2104_14436` | Umbrella | Re-exports all paper modules (`Simon`, `GeneratingPairHSP`, `FindCollision`, `FindSubgroup`) |
