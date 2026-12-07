# `arxiv-2105.07954` — A Block-Theoretic Proof of Thompson's $A \times B$-Lemma

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of:

> Radha Kessar and Markus Linckelmann, *A block theoretic proof of Thompson's $A \times B$-Lemma*,
> *Archiv der Mathematik* **117** (2021), 499–500, DOI `10.1007/s00013-021-01638-5`
> (`arXiv:2105.07954v1`).

All paper-specific declarations reside in namespace `Papers.arxiv_2105_07954` and build directly
on `MonoidAlgebra.principalBlockIdempotent`, `MonoidAlgebra.brauerRestrict`,
`MonoidAlgebra.brauerRestrict_principalBlockIdempotent` (Brauer's Third Main Theorem), and
`TauCeti.irreducibleCharacters`. Every definition, intermediate claim, and main theorem in the
compiled source (`main.tex`, lines 190–264) is formalized under
standard Lean axioms without external `megatheorem` axioms or conditional hypotheses.

## Source & Attribution

- **Title**: *A block theoretic proof of Thompson's $A\times B$-Lemma*
- **Author(s)**: Radha Kessar, Markus Linckelmann
- **Copyright**: Copyright © 2021 Radha Kessar, Markus Linckelmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07954 (`arXiv:2105.07954v1`); arXiv math.GR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2105_07954.lean` | Pure re-export umbrella for all three leaf modules. |
| `Papers/arxiv_2105_07954/UniqueBlock.lean` | Unique-block characterizations (`principalBlockIdempotent F G = 1` iff every block idempotent equals `1`), centralizer unique-block inheritance from Brauer's Third Main Theorem, Brauer restriction nonvanishing on normal $p$-subgroups, unique block of $F[G]$ for self-centralizing normal $p$-subgroups $C_G(N) \le N$, block-idempotent bijection between $F[R \times A]$ and $F[A]$ for a finite $p$-group $R$, block count $|\mathrm{Bl}(k[R \times A])| = |\mathrm{Irr}_K(A)| = |\mathrm{ConjClasses}(A)|$ for a finite $p'$-group $A$, triviality of $A$ when $k[R \times A]$ has a unique block, and concrete $S_3$ / $C_3 \times C_2$ witnesses at $p = 3$. |
| `Papers/arxiv_2105_07954/SemidirectSetup.lean` | Finiteness transfer from `Function.Injective ι`, ambient semidirect product $G = P \rtimes_\iota (A \times B)$, normal subgroup $S = P \rtimes B$ and its characterization as the unique Sylow $p$-subgroup of $G$, faithful conjugation of $A$ on $S$ and $C_G(S) \le S$, direct-product subgroup $Q = C_P(B) \times B \le S$, self-centralizing inclusion $C_S(Q) \le Q$, explicit group isomorphism $C_G(Q) \simeq* C_S(Q) \times A$ when $A$ fixes $C_P(B)$ pointwise, commuting-subgroups homomorphism $A \times B \to* \mathrm{MulAut}\;P$, and a non-vacuity witness on $(\mathbb{Z}/3\mathbb{Z})^2$. |
| `Papers/arxiv_2105_07954/ThompsonLemma.lean` | Unique block of $F[P \rtimes_\iota (A \times B)]$ and $F[C_G(Q)]$, equality of the block count of $k[C_G(Q)]$ with $|\mathrm{Irr}_K(A)|$, the block-theoretic proof of Thompson's $A \times B$-Lemma in both product-embedding form (`thompson_a_prod_b_lemma`) and commuting automorphism-subgroups form (`thompson_a_mul_b_lemma`), and concrete non-degenerate domain inhabitation and hypothesis-sharpness witnesses on $(\mathbb{Z}/3\mathbb{Z})^2$ at $p = 3$. |

## Source Correspondence Table

| Source item (`main.tex`, `arXiv:2105.07954v1`) | Lean declaration(s) (`Papers.arxiv_2105_07954.*`) | Notes |
|:--- |:--- |:--- |
| Introductory setup: Brauer's Third Main Theorem (`lines 200–206`) | `MonoidAlgebra.brauerRestrict_principalBlockIdempotent` (`PaperLib.RepresentationTheory.BrauerBlock.BrauerThirdMain`) | $\mathrm{Br}_Q(b_0(G)) = b_0(C_G(Q))$ for any prime $p$, field $F$ of characteristic $p$, finite group $G$, and $p$-subgroup $Q \le G$. |
| Introductory consequence: unique block passes to $kC_G(Q)$ (`lines 207–208`) | `principalBlockIdempotent_eq_one_iff_forall_isBlockIdempotent`, `principalBlockIdempotent_centralizer_eq_one_of_eq_one`, `isBlockIdempotent_centralizer_eq_one_of_unique_block` | Proved over any field $F$ of prime characteristic $p$ (generalizing algebraically closed $k$). |
| **Theorem**: Thompson's $A \times B$-Lemma (`lines 211–214`) | `thompson_a_prod_b_lemma`, `thompson_a_mul_b_lemma` | Both injective action $\iota : A \times B \to* \mathrm{MulAut}\;P$ (`Subsingleton A`) and commuting subgroups $A, B \le \mathrm{MulAut}\;P$ (`A = ⊥`), proved via `AlgebraicClosure (ZMod p)`. |
| Proof: $G = P \rtimes (A \times B)$, unique normal Sylow $p$-subgroup $S = P \rtimes B$, faithful action of $A$ on $S$, and $C_G(S) \le S$ (`lines 217–220`) | `sylowSubgroup`, `instNormalSylowSubgroup`, `sylowSubgroupMulEquiv`, `isPGroup_sylowSubgroup`, `not_dvd_index_sylowSubgroup`, `eq_sylowSubgroup_of_sylow`, `autActionOnSylow_injective`, `centralizer_sylowSubgroup_le` | Finiteness of $A$, $B$, and $G$ deduced directly from `[Finite P]` and `Function.Injective ι`. |
| Proof: $kG$ has a unique block (`lines 220–221`, `[LiBookII, Corollary 6.2.9]`) | `brauerRestrict_ne_zero_of_normal_isPGroup`, `isBlockIdempotent_eq_one_of_normal_isPGroup_centralizer_le`, `isBlockIdempotent_semidirect_eq_one`, `principalBlockIdempotent_semidirect_eq_one` | General theorem for any normal $p$-subgroup $N \trianglelefteq G$ with $C_G(N) \le N$, instantiated at $S = P \rtimes B$. |
| Proof: $Q = C_P(B) \times B \le S$, $A \le C_G(Q)$, and $kC_G(Q)$ has a unique block (`lines 223–225`) | `fixedByB`, `centralizerProdSubgroup`, `centralizerProdSubgroupMulEquiv`, `isPGroup_centralizerProdSubgroup`, `coprimeSubgroup_le_centralizer`, `isBlockIdempotent_centralizerProdSubgroup_eq_one` | Explicit direct-product isomorphism $Q \simeq* C_P(B) \times B$ and Brauer Third Main Theorem specialization. |
| Proof: $Q$ is self-centralizing in $S$ ($C_S(Q) \le Q$) and $C_G(Q) = C_S(Q) \times A$ (`lines 226–234`) | `sylowSubgroup_inf_centralizer_le`, `centralizerQMulEquiv`, `isPGroup_sylowSubgroup_inf_centralizer` | Explicit direct-product group isomorphism $C_G(Q) \simeq* C_S(Q) \times A$. |
| Proof: $kC_G(Q)$ has $|\mathrm{Irr}(A)|$ blocks, forcing $A = 1$ (`lines 234–236`) | `centralIdempotentsProdOrderIso`, `blockIdempotentProdEquiv`, `natCard_isBlockIdempotent_prod_eq_card_conjClasses`, `natCard_isBlockIdempotent_prod_eq_card_irreducibleCharacters`, `natCard_isBlockIdempotent_centralizerProdSubgroup_eq_card_irreducibleCharacters`, `subsingleton_of_unique_block_prod` | Bijection of blocks of $k[R \times A]$ with ordinary irreducible characters `TauCeti.irreducibleCharacters K A` and `ConjClasses A`. |
