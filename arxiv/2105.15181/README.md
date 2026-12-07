# Extending Higher Bruhat Orders to Non-Longest Words in $S_n$ (`arXiv:2105.15181v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Hothem, *Extending Higher Bruhat Orders to non-longest words in $S_n$* (`arXiv:2105.15181v1`).

## Source & Attribution

- **Title**: *Extending higher Bruhat orders to non-longest words in $S_n$*
- **Author(s)**: Daniel Hothem
- **Copyright**: Copyright © 2021 Daniel Hothem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.15181 (`arXiv:2105.15181`, version `v1`, 2021-05-31); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Proof verification**: Every definition, lemma, theorem, corollary, algorithm specification, and counterexample is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s (`#print axioms`). Both Manin–Schechtman's structure theorem and Ziegler's single-step inclusion isomorphism are proved constructively from standard Lean axioms rather than axiomatized.
- **Formalized coverage**: All compiled definitions, lemmas, propositions, theorems, corollaries, worked examples, TikZ diagrams/flowcharts, Ben Elias's $n = 9, k = 5$ counterexample, affine type A definitions and obstructions (§6.2), and Appendix A algorithms (`BruhatIntro.tex`, `MSthm.tex`, `AdmOrders.tex`, `GenBruhat.tex`, `BruhatConclusion.tex`, `BruhatAppendix.tex`) are formalized in `Papers.arxiv_2105_15181` atop shared higher Bruhat foundations in `PaperLib/Combinatorics/CoxeterPoset/HigherBruhat/`.
- **Open questions and non-theorem remarks**: Questions explicitly marked open or informal in the paper—Bott–Samuelson idempotents for non-longest words (§1.2), computational type B experiments (§1.2), higher Bruhat orders for arbitrary realizable $k$-sets with $k > 2$ (§5), and the conjectured source/sink property for affine type A inversion sets (`BruhatConclusion.tex`, lines 121–125)—are outside the theorem statements of the paper, while all rigorous definitions and proven/counterexample statements in those sections are formalized.
- **Statement discrepancies**: See [Formalization Notes](#formalization-notes) for minor typographical and missing-hypothesis discrepancies identified in `arXiv:2105.15181v1`, together with compiling Lean counterexamples and repaired formal statements.

## Module Map

### Shared Higher Bruhat Theory (`PaperLib`)
- `PaperLib.Combinatorics.CoxeterPoset.HigherBruhat.Orders` — Finite-set linear orders, lexicographic packets, admissible $k$-orders, inversion sets, elementary equivalence, packet flips, and the Manin–Schechtman order `HigherBruhatOrder V k`.
- `PaperLib.Combinatorics.CoxeterPoset.HigherBruhat.Realizable` — Packet prefix/suffix/full/empty partitions (`prefixPackets`, `suffixPackets`, `fullPackets`, `emptyPackets`), realizable $k$-sets, convexity equivalence, packet segmentations, forbidden segmentations, and the single-step inclusion order.
- `PaperLib.Combinatorics.CoxeterPoset.HigherBruhat.Ziegler` — Prefix characterization of admissibility, two-prefix commutation lemmas, Ziegler's order isomorphism `zieglerOrderIso`, and the full Manin–Schechtman bijection `maninSchechtmanMaxChainEquiv`.

### Paper Formalization (`Papers.arxiv_2105_15181`)
- `Papers/arxiv_2105_15181.lean` — Root export umbrella for `Papers.arxiv_2105_15181`.
- `Papers/arxiv_2105_15181/Section2.lean` — §2.1–2.4: shared-packet criterion, `permEquivAdmOne`, weak left Bruhat isomorphism `higherBruhatOneOrderIsoLeftWeak`, positional permutations and `ElemEquivSeq`, packet flips, `maninSchechtman_theorem`, `admTwoEquivReducedWordLongest`, and `higherBruhatFlipGraph`.
- `Papers/arxiv_2105_15181/Section2Realizable.lean` — §2.4–2.6: reversal involution `rRev`, realizable complements, subset packet partitions (`packet_partitions_of_subset`), convexity `IsTripleConvex`, `ziegler_isomorphism_theorem`, `admissible_iff_prefixes_realizable`, `realizable_tfae`, `zequiv_partthree_counterexample`, and `singleStepLE_tfae`.
- `Papers/arxiv_2105_15181/Section2RexGraph.lean` — §2.4: isomorphism `higherBruhatTwoFlipGraphIsoCommGraph` between the flip graph of $B(n, 2)$ and the reduced-expression graph of $w_0 \in S_n$.
- `Papers/arxiv_2105_15181/RexExamples.lean` — §2 worked examples (`ex:2pack`, `ex:lexord`, `ex:adm`, `ex:SnInv`, `ex:Inv`, `ex:stutst`, `ex:S4Cor`, `ex:equiv`, `ex:S4Flip`, `ex:FlipREx`, `ex:N(r)`, `ex:PreSuf`, `ex:InvReal`), $S_4$ reduced-expression and $B(4, 2)$ graphs (`fig:stutst`, `fig:S4rex`, `fig:B42`), and §2 errata counterexamples.
- `Papers/arxiv_2105_15181/PathOrders.lean` — §3.1: saturated paths `PathToSet` and `PathFromSet`, path inversion sets, concatenation, and the $B(4, 2)$ worked path example.
- `Papers/arxiv_2105_15181/AdmOrderDefs.lean` — §3.2: admissible $J$-orders `AdmOrderOn`, prefix restrictions, `invSetOn`, `flippablePacketsOn`, and `packetFlipOn`.
- `Papers/arxiv_2105_15181/AdmOrderQuotient.lean` — §3.1–3.2: elementary equivalence on `AdmOrderOn`, `SecondBruhatOrder`, packet segmentations, and realizability of `invSetOn` (`invSetOn_isRealizable`).
- `Papers/arxiv_2105_15181/PathFlips.lean` — §3.1: packet flips and Manin–Schechtman partial order `PathBruhatOrder` on saturated paths.
- `Papers/arxiv_2105_15181/SecondBruhat.lean` — §3.2–3.3: `admOrderOnEquivPathToSet`, `secondBruhatOrderIsoPathBruhatOrder`, lifting corollary, generalized Ziegler isomorphisms `pathZieglerOrderIso` and `secondBruhatZieglerOrderIso`, path extension lemma, and `secondBruhat_source_sink`.
- `Papers/arxiv_2105_15181/HigherBruhatRecursion.lean` — §4: uniqueness of admissible $J_s$-orders, disjointness `fullPackets_inter_suffixPackets_suffix_eq_empty`, recursive bounds `lowerBruhatSet` ($L^i$) and `upperBruhatSet` ($M^i$), and `subset_mem_bruhatDiff_sub`.
- `Papers/arxiv_2105_15181/ThirdBruhat.lean` — §4.1: `ThirdBruhatOrder` ($B_3(J)$), extension orders $\mathcal{O}^{\rho_s}_{S \cup F} = \mathcal{A}_{S \le F}$, choice independence, inversion-set characterization, unique minimum `rMinThird`, and the commutative construction flowchart.
- `Papers/arxiv_2105_15181/HigherBruhatSets.lean` — §4.2 & §5: forbidden segmentations `no_bad_segmentation_LpMF` and `no_bad_segmentation_K0MF`, realizability of $L^i$ and $M^i$, `suffix_union_upperBruhatSet_isRealizable`, and Ben Elias's $n = 9, k = 5$ counterexample (`elias_suffix_union_not_isRealizable`, `elias_no_realizable_two_set`).
- `Papers/arxiv_2105_15181/HigherBruhatWord.lean` — §4.2 & §1: `GenHigherBruhatOrder` ($B_i(J)$), Ziegler interval isomorphism, `rMinGen` / `rMaxGen` extrema, rankedness, maximal-chain surjection, `dgh_higher_bruhat_theorem`, `WordHigherBruhatOrder` for non-longest permutations $w \in S_n$, and joint non-vacuity checks (`nonlongest_word_s4_nonvacuous`).
- `Papers/arxiv_2105_15181/AffinePeriodic.lean` — §6.2: $C(\mathbb{Z}, k)$, $N$-periodic permutations $\Sigma_N \cong \Sigma_{N, 0} \rtimes \mathbb{Z}$, and Coxeter homomorphisms from $W^{\mathrm{aff}}_{N-1}$.
- `Papers/arxiv_2105_15181/AffinePackets.lean` — §6.2: quotient $\tilde{C}(N, k)$, affine inversions, degenerate locus $Y_k$, translation-invariant affine packets, and the $N = 3$ non-total-orderability obstruction.
- `Papers/arxiv_2105_15181/AffineBruhat.lean` — §6.2: affine realizability, `AffAdmOrder`, quotient `AffAdmOrderQ`, affine packet flips, and an $N = 4$ non-vacuity witness.
- `Papers/arxiv_2105_15181/Algorithms.lean` — Appendix A: verified executable algorithms `moveDown`, `bubbleUp` (`bubbleWorks`), `comeTogether`, `findFlip`, and `findFlipOrders` (`findFlipOrders_spec`).

## Formalization Notes

During formalization of Daniel Hothem, *Extending Higher Bruhat Orders to non-longest words in $S_n$* (`arXiv:2105.15181v1`), the following minor statement discrepancies were identified in the compiled preprint and resolved in Lean 4 with compiling counterexamples on canonical carriers.

### 1. Permutation Inversion Inequality (`DGH:rmk:InvAgree`, `MSthm.tex:120-124`)

- **Compiled statement**: Remark `DGH:rmk:InvAgree` writes $\mathrm{Inv}(w) \coloneqq \{(x, y) \in I_n \mid x < y \text{ and } w(x) < w(y)\}$ while asserting agreement $\mathrm{Inv}(w) = \mathrm{Inv}(\iota(w))$ with Definition `DGH:def:Snbij` ($\iota(w) : w^{-1}(1) < \cdots < w^{-1}(n)$).
- **Discrepancy**: With $x < y$ and $w(x) < w(y)$, the identity permutation $w = 1$ gives all pairs instead of $\emptyset$, reversing the intended inversion condition $w(y) < w(x)$ (as used implicitly in Example `DGH:ex:SnInv` at `MSthm.tex:129`).
- **Counterexample & repair**: `invAgree_display_counterexample` (`RexExamples.lean`) exhibits $w = 1 \in S_2$ with $0 < 1$ and $w(0) < w(1)$ while $\{0, 1\} \notin \mathrm{Inv}(\iota(w)) = \emptyset$; `mem_invSet_permToAdmOne_iff` (`Section2.lean`) proves the repaired equivalence $\{i, j\} \in \mathrm{Inv}(\iota(w)) \iff w(j) < w(i)$ for $i < j$.

### 2. Swapped Guards in Packet-Flip Inversion Formula (`DGH:eqn:flipinv`, `MSthm.tex:381-384`)

- **Compiled statement**: Lemma `DGH:lem:AdmFlip` (`DGH:eqn:flipinv`) writes $\mathrm{Inv}(p_X(\rho)) = \mathrm{Inv}(\rho) \cup \{X\}$ if $X \in \mathrm{Inv}(\rho)$ and $\mathrm{Inv}(\rho) \setminus \{X\}$ if $X \notin \mathrm{Inv}(\rho)$.
- **Discrepancy**: The two condition guards are swapped: flipping an inverted packet ($X \in \mathrm{Inv}(\rho)$) removes $X$, whereas flipping a non-inverted packet ($X \notin \mathrm{Inv}(\rho)$) adds $X$.
- **Counterexample & repair**: `flipinv_display_guard_counterexample` (`RexExamples.lean`) verifies both swapped branches fail on `AdmOrder.lex Finset.univ 2` and `AdmOrder.anti Finset.univ 2` over `Fin 3`; `admFlip_invSet`, `admFlip_invSet_of_notMem`, and `admFlip_invSet_of_mem` (`Section2.lean`) prove the symmetric-difference and guarded forms.

### 3. Complement Suffix-Packet Notation (`DGH:rmk:comp`, `MSthm.tex:549-551`)

- **Compiled statement**: Remark `DGH:rmk:comp` prints $(J^c)_s = J_p, (J^c)_s = J_s$ (writing $(J^c)_s$ twice and omitting $(J^c)_p$).
- **Discrepancy**: Literally $(J^c)_s = J_p$ holds while $(J^c)_s = J_s$ fails whenever $J_p \neq J_s$; the second identity should read $(J^c)_p = J_s$.
- **Counterexample & repair**: `compl_packets_typo_counterexample` (`RexExamples.lean`) exhibits the realizable $2$-set $J = \{\{0, 1\}\}$ on `Fin 3`, where $(J^c)_s \neq J_s$; `isRealizable_sdiff_and_packets` (`Section2Realizable.lean`) proves the four-part duality swapping `(prefixPackets, suffixPackets)` and `(fullPackets, emptyPackets)`.

### 4. Empty-Packet Subset Partition (`DGH:lem:ABpart`, `MSthm.tex:565`)

- **Compiled statement**: Lemma `DGH:lem:ABpart` lists $A_\emptyset = A_\emptyset \cap B_\emptyset$ for realizable $k$-sets $A \subset B$.
- **Discrepancy**: An empty packet of $A$ need not remain empty in the larger set $B$; instead $A_\emptyset$ partitions across all four packet classes of $B$ (and similarly $A_\emptyset$ can intersect $B_p$, $B_s$, $B_F$, as well as $B_\emptyset$).
- **Counterexample & repair**: `abpart_emptyPackets_left_counterexample` (`RexExamples.lean`) takes $A = \emptyset \subset B = C(3, 2)$ on `Fin 3`, where $\{0, 1, 2\} \in A_\emptyset$ but $\{0, 1, 2\} \notin B_\emptyset$; `emptyPackets_left_eq_four_part` (`Section2Realizable.lean`) proves the exact four-way partition $A_\emptyset = (A_\emptyset \cap B_p) \cup (A_\emptyset \cap B_s) \cup (A_\emptyset \cap B_\emptyset) \cup (A_\emptyset \cap B_F)$.

### 5. Missing Realizability Hypothesis in `DGH:lem:Zequiv` (`MSthm.tex:635-646`)

- **Compiled statement**: Lemma `DGH:lem:Zequiv` states equivalence for arbitrary $J \subseteq C(n, k)$ ($k > 1$) between (1) $J$ is realizable, (2) $J$ is a prefix of some $\rho \in A(n, k)$, and (3) there exists $\rho \in A(n, k)$ with $J_s \subseteq \mathrm{Inv}(\rho)$ and $J_p \subseteq \mathrm{Inv}(\rho)^c$.
- **Discrepancy**: Condition (3) alone does not imply (1) or (2) when $J$ fails realizability (since a packet $P_X$ whose intersection with $J$ is neither a prefix nor a suffix contributes to neither $J_s$ nor $J_p$).
- **Counterexample & repair**: `zequiv_partthree_counterexample` (`Section2Realizable.lean`) exhibits $J = \{\{0, 1\}, \{1, 2\}\} \subseteq C(3, 2)$ on `Fin 3` ($J_s = J_p = \emptyset$, satisfied by `AdmOrder.lex`, yet $J$ is not realizable); `realizable_tfae` (`Section2Realizable.lean`) proves the equivalence using global packet separation in place of the literal `(J_s, J_p)` condition on unassumed $J$.

### 6. Degenerate Affine Locus Equality Bound (`DGH:def:Yk`, `BruhatConclusion.tex:85-87`)

- **Compiled statement**: Definition `DGH:def:Yk` asserts that $Y_k = \tilde{C}(N, k)$ for $k \ge N$.
- **Discrepancy**: At $k = N$, $N$ integers with pairwise distinct residues modulo $N$ represent an element of $\tilde{C}(N, N) \setminus Y_N$; equality holds for $k > N$ (when $N \ge 1$).
- **Counterexample & repair**: `Ico_notMem_affineDegenerate` and `affineDegenerate_ne_univ_self` (`AffinePackets.lean`) prove that `[0, 1, ..., N - 1]` lies outside $Y_N$ for every $N$, and `affineDegenerate_eq_univ` proves $Y_k = \tilde{C}(N, k)$ for $0 < N < k$.

### Minor Formalization & Typographical Notes

- `MSthm.tex:128` (`DGH:ex:SnInv`): prints $\rho_{\mathrm{anti}}$ for the order $2 < 3 < 1$ on $C(3, 1)$, whereas antilexicographic order is $3 < 2 < 1$ (`ex_sn_inv_s3_ts`, `RexExamples.lean`).
- `MSthm.tex:449, 453` (`DGH:thm:MSthm`): writes $m \coloneqq \binom{n}{k}$ where maximal chains in $B(n, k)$ have length $\binom{n}{k + 1}$ (`maninSchechtman_theorem`, `Section2.lean`), and writes $r' = r_1$ in place of $r = r_1$.
- `GenBruhat.tex:24, 257, 292-293`: prints `x \in J_s` in the set comprehension for $\mathcal{A}_{S \le F}$ (for `s \in J_s`, formalized in `ThirdBruhat.lean`), `M^i_F` for `M^i_p` on line 257 (`no_bad_segmentation_LpMF`, `HigherBruhatSets.lean`), and swaps `(odd l)`/`(even l)` labels on lines 292–293 relative to the proof on line 295 (`no_bad_segmentation_K0MF`, `HigherBruhatSets.lean`).
- `BruhatConclusion.tex:43, 46, 125`: refers to a permutation of $\mathbb{Z}$ as a "permutation of $S_n$" (`PeriodicPerm`, `AffinePeriodic.lean`) and writes $W_N^{\mathrm{aff}}$ / $\tilde{A}_N$ for $W^{\mathrm{aff}}_{N-1}$.
- `BruhatAppendix.tex:58` (`DGH:alg:Come`): prints termination guard `endPos - (curPos - pointer + 1) == len(packet)` instead of `endPos - (curPos - pointer) + 1 == len(packet)` (`comeTogether`, `Algorithms.lean`).
