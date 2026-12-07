# KL-Randomness and Effective Dimension Under Strong Reducibility (`arXiv:2104.13511`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *KL-randomness and effective dimension under strong reducibility*
(`arXiv:2104.13511`) by Bjørn Kjos-Hanssen and David J. Webb, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib`
computability carriers.

## Formalization Notes

The notes below record statement discrepancies and minor proof-exposition notes observed while
formalizing `main.tex` (`arXiv:2104.13511`, Bjørn Kjos-Hanssen and
David J. Webb, *KL-randomness and effective dimension under strong reducibility*, Computability in
Europe, LNCS 2021). Every amended theorem statement is proved on canonical carriers in
`Papers/arxiv_2104_13511/`, and every statement repair below is accompanied by a compiling
counterexample in `Papers/arxiv_2104_13511/SourceCounterexamples.lean`.

---

### 1. Sequence Lemma (``, `main.tex:341-353`)

- **Compiled source (`arXiv:2104.13511`, `main.tex:341-347`)**:
  Lets $\mathfrak{B}$ be a class of infinite sets downward closed under finite-to-one reducibility
  and $N = \{n_k \mid k \in \omega\} \in \mathfrak{B}$, concluding
  (1) $\lim_{k \to \infty} K(X \upharpoonright n_k)/n_k = 1 \implies \dim_{si\mathfrak{B}}(X) = 1$
  and
  (2) $\lim_{k \to \infty} K(X \upharpoonright n_k)/n_k = 0 \implies \dim_{is\mathfrak{B}}(X) = 0$.
- **Observation**:
  In the proof (`main.tex:351-352`), the tail sets $N_m = \{n_k \mid k \ge m\}$ are asserted to
  belong to $\mathfrak{B}$ by downward finite-to-one closure. When $N \neq \omega$, $N \setminus F$
  reduces finite-to-one to $N$ by mapping elements of a finite set $F$ to an element outside $N$
  (`Papers.arxiv_2104_13511.isFiniteRemovalClosed_of_finiteToOne`). When $N = \omega$, however,
  every function $f : \omega \to \omega$ has $f^{-1}(\omega) = \omega$, so no proper subset of
  $\omega$ is finite-to-one reducible to $\omega$. In particular, the singleton class
  $\mathfrak{B} = \{\omega\}$ is a class of infinite sets downward closed under finite-to-one
  reducibility, yet neither (1) nor (2) holds for $N = \omega \in \{\omega\}$.
- **Counterexamples**:
  `Papers.arxiv_2104_13511.counterexample_sequence_lemma_si_singleton_univ` and
  `Papers.arxiv_2104_13511.counterexample_sequence_lemma_is_singleton_univ`.
- **Formalized statement**:
  `Papers.arxiv_2104_13511.sequence_lemma_si` (`sequence_lemma_si_of_seq`) and
  `Papers.arxiv_2104_13511.sequence_lemma_is` (`sequence_lemma_is_of_seq`) assume
  `IsFiniteRemovalClosed ℬ`, which holds for all infinite arithmetical classes
  $\Delta^0_n(Z), \Sigma^0_n(Z), \Pi^0_n(Z)$ (`isFiniteRemovalClosed_infiniteDeltaClass`,
  `isFiniteRemovalClosed_infiniteSigmaClass`, `isFiniteRemovalClosed_infinitePiClass`) and for any
  `Set.IsFiniteToOneDownwardClosed ℬ` closed under cofinite subsets when `Set.univ ∈ ℬ`
  (`isFiniteRemovalClosed_of_finiteToOne`).

---

### 2. Double Segment Lemma (``, `main.tex:357-395`)

- **Compiled source (`arXiv:2104.13511`, `main.tex:357-360`)**:
  For a $\mathfrak{B}$-immune set $X_0$, sets $X = X_0 \oplus X_0$, $s_k = 2^{k^2}$, and
  $k_n = \max\{\text{odd } k \mid s_k \le n\}$, and states:
  (1) if $B(n) = A(n - s_{k_n}) \cdot 1_X(k_n)$, then $\dim_{si\mathfrak{B}}(B) = 0$;
  (2) if $B(n) = R(n - s_{k_n}) \cdot 1_{\overline{X}}(k_n)$ for Martin-Löf random $R$, then
  $\dim_{is\mathfrak{B}}(B) = 1$.
- **Observations**:
  1. *Odd-only $k_n$ and $X_0 \oplus X_0$ in (1)*: With $k_n = \max\{\text{odd } k \mid s_k \le n\}$,
     $k_n$ takes only odd values $2j + 1$, so $k_n \in X_0 \oplus X_0 \iff j \in X_0$ never queries
     even positions of $X_0 \oplus X_0$ (`main.tex:377-379` treats $k_n - 1$ as the preceding
     segment index, whereas the preceding odd index is $k_n - 2$, and moreover invokes immunity of
     $\overline{X_0}$ rather than $X_0$). Consequently, each bit of $X_0$ controls only a single
     block $[s_{2j+1}, s_{2j+3})$ rather than a doubled pair of consecutive blocks. Taking $X_0$ to
     be a $\Delta^0_1$-immune set whose complement contains no two consecutive integers (constructed
     via a $\{2, 3\}$-step walk along a weakly $2$-generic real) and $A = R$ Martin-Löf random,
     every sample point $n = 2 s_{2j+1}$ has either $[s_{2j+1}, 2 s_{2j+1})$ or
     $[s_{2j-1}, s_{2j+1})$ as a random slice, yielding $\dim_{si\Delta^0_1}(B) \ge 1/4 > 0$.
  2. *Shifted random slices in (2) (and `main.tex:415`)*: Defining
     $B(n) = R(n - s_{k_n}) \cdot 1_{\overline{X}}(k_n)$ reuses the *same* initial prefix of $R$ at
     the start of every active block. Along the computable set $N = \{2 s_{2j+3} \mid j \ge M\}$,
     knowing $B \upharpoonright s_{2j+2}$ (or $B \upharpoonright s_{2j+1}$), two selector bits, and
     the single prefix $R \upharpoonright s_{2j+3}$ suffices to reconstruct
     $B \upharpoonright (2 s_{2j+3})$ across both $[s_{2j+2}, s_{2j+3})$ and
     $[s_{2j+3}, 2 s_{2j+3})$, forcing $K(B \upharpoonright 2 s_{2j+3}) \le s_{2j+3} + o(s_{2j+3})$
     and hence $\dim_{is\Delta^0_1}(B) \le 3/4 < 1$ for *every* selector $X$ and *every* real $R$.
  3. *Forward computable-bound image closure*: In `main.tex:379`, $\{\lfloor k_n / 2 \rfloor \mid
     n \in N'\}$ is a forward image of $N' \in \mathfrak{B}$ under a finite-to-one computable map
     with computable fiber bound ($n < s_{2m+2}$ whenever $\lfloor k_n / 2 \rfloor = m$), rather
     than a preimage reduction; all infinite arithmetical classes $\Delta^0_n(Z), \Sigma^0_n(Z),
     \Pi^0_n(Z)$ satisfy this closure (`IsComputableBoundImageClosed`).
- **Counterexamples**:
  `Papers.arxiv_2104_13511.counterexample_literal_double_segment_si`,
  `Papers.arxiv_2104_13511.counterexample_shifted_double_segment_is`, and
  `Papers.arxiv_2104_13511.counterexample_literal_shifted_double_segment_is`.
- **Formalized statements**:
  - `Papers.arxiv_2104_13511.double_segment_lemma_si` uses all-index $k_n = \max\{k \mid s_k \le n\}$
    (`segIndex blockScale n`) with $X = \{2j \mid j \in X_0\}$, so every $j \in X_0$ activates
    $[s_{2j}, s_{2j+1})$ while every $j \notin X_0$ forces *two* consecutive zero blocks
    $[s_{2j}, s_{2j+1})$ and $[s_{2j+1}, s_{2j+2})$ (and `X_0`-immunity directly yields infinitely
    many $n \in N$ with $\lfloor k_n / 2 \rfloor \notin X_0$).
  - `Papers.arxiv_2104_13511.double_segment_lemma_is` uses the unshifted construction
    $B(n) = R(n) \cdot 1_{\overline{X}}(k_n)$ (`unshiftedSegSeq blockScale (fun k ↦ k ∉ X) R`)
    with $X = \{2j \mid j \in X_0\}$, so two consecutive active blocks copy disjoint, contiguous
    bits $R[s_{k-1}, n)$, giving $K(B \upharpoonright n) \ge n - 4 s_{k-1} - O(1)$ and
    $\dim_{is\mathfrak{B}}(B) = 1$.

---

### 3. Theorem `` at $n = 0$ and `main.tex:416` Class Order

- **Compiled source (`arXiv:2104.13511`, `main.tex:400-402` and `main.tex:416`)**:
  - Theorem `\ref{pidelsepsi}` (`main.tex:400-402`) quantifies over "all natural $n$", asserting the
    existence of $A$ with $\dim_{si\Pi^0_n}(A) = 1$ and $\dim_{si\Delta^0_n}(A) = 0$ (whereas the
    companion theorems on lines 416, 427, and 435 restrict to $n \ge 1$).
  - The unlabelled theorem at `main.tex:416` states that for all $n \ge 1$ there exists $B$ with
    $\dim_{is\Pi^0_n}(B) = 1$ and $\dim_{is\Delta^0_n}(B) = 0$.
- **Observations**:
  1. At $n = 0$, $\Pi^0_0 = \Delta^0_0$, so $\dim_{si\Pi^0_0}(A) = \dim_{si\Delta^0_0}(A)$ for every
     $A \in 2^\omega$.
  2. For every $n \in \mathbb{N}$ and $B \in 2^\omega$, $\Delta^0_n \subseteq \Pi^0_n$ implies
     $\dim_{is\Pi^0_n}(B) \le \dim_{is\Delta^0_n}(B)$ because $\dim_{is\mathfrak{B}}$ takes an
     infimum over $N \in \mathfrak{B}$ (`dimIS_anti`). Using the construction of Theorem
     `\ref{pidelsepsi}` with indicator $1_{\overline{S}}$ (repaired to unshifted `unshiftedSegSeq`),
     the right endpoints of $0$-blocks form an infinite $\Pi^0_n$ set along which relative
     complexity tends to $0$ ($\dim_{is\Pi^0_n}(B) = 0$), while $\Delta^0_n$-immunity of $S_0$ gives
     $\dim_{is\Delta^0_n}(B) = 1$.
- **Counterexamples**:
  `Papers.arxiv_2104_13511.counterexample_pi_delta_si_zero` and
  `Papers.arxiv_2104_13511.counterexample_pi_delta_is_literal_order`.
- **Formalized statements**:
  `Papers.arxiv_2104_13511.pi_delta_si_separation` adds `1 ≤ n`, and
  `Papers.arxiv_2104_13511.pi_delta_is_separation` proves
  `dimIS (Set.infiniteDeltaClass ∅ n) B = 1 ∧ dimIS (Set.infinitePiClass ∅ n) B = 0` for `1 ≤ n`.

---

### 4. Minor Proof-Exposition Notes (Theorem Statements Unchanged)

- **Claim 3 of Theorem `\ref{incomp}` (`main.tex:291`)**: Displays $K(\sigma \upharpoonright m)/m$
  in place of $K(A \upharpoonright m)/m$; formalized as `incomp_claim3` (`dimCP A = 0`).
- **Second Embedding Theorem heading (`main.tex:456`)**: The theorem title repeats
  `$si$-$\Delta^0_1$ Embedding Theorem` for the $is$-dimension theorem; formalized as
  `is_delta_one_embedding`.
- **Proof details of Theorem `\ref{tt}` (`main.tex:468-516`)**: The theorem statement
  `Papers.arxiv_2104_13511.wtt_nonreduction` requires no statement change. In the proof, we
  incorporate $n + 1$ into the monotone use bound $g(n) = \max(\{n + 1\} \cup \{f(i) \mid i \le n\})$
  (`wttDomBound`, ensuring $g(\lambda_k) \ge \lambda_k$ on line 475 even if $f$ is small), use
  all-index `segIndex (wttScale f) n` with $S = \{3j \mid j \in S_0\}$ so each $j \notin S_0$ gives
  three consecutive $0$-segments and right endpoints $\{\ell_{3j+1} \mid j \in S_0\}$ witness
  $\dim_{si\Delta^0_1(A)}(X) = 1$, and include the $2 \log_2 n$ prefix-coding overhead from
  `prefixComplexity_prefixWord_evalTotalSeq_le_two_log_of_zero_pad` on line 508.

## Source & Attribution

- **Title**: *KL-randomness and effective dimension under strong reducibility*
- **Author(s)**: Bjørn Kjos-Hanssen, David J. Webb
- **Copyright**: Copyright © 2021 Bjørn Kjos-Hanssen, David J. Webb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.13511 (`arXiv:2104.13511v2`); Lectures Notes in Computer Science, Computability in Europe, 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Coverage**: Formalizes the Abstract, Sections 1–3, Figure 1, and final Remark of
  `main.tex` (`arXiv:2104.13511`), including:
  1. Merkle et al.'s splitting theorem for Kolmogorov–Loveland random sequences (`merkle_klr_split`)
     and the solution to Miyabe's problem showing $\mathrm{MLR} \le_s \mathrm{KLR}$ via a
     truth-table Medvedev reduction with exact linear use bound $\varphi(n) = 2n$
     (`exists_truthTableReduction_MLR_KLR`, `truthTableMedvedevReducible_MLR_KLR`,
     `medvedevReducible_MLR_KLR`, `truthTableMedvedevEquivalent_MLR_KLR`,
     `medvedevEquivalent_MLR_KLR`).
  2. Effective Hausdorff (`dimH`), packing (`dimP`), complex packing (`dimCP`), inescapable
     (`dimI`), and general class-relativized (`dimSI`, `dimIS`) dimensions via prefix-free
     Kolmogorov complexity $K(A \upharpoonright n)/n$, fundamental inequalities
     $0 \le \dim_H(A) \le \dim_{cp}(A), \dim_i(A) \le \dim_p(A) \le 1$, and Schnorr's theorem
     (`schnorr_theorem`).
  3. Opposite-direction incomparability of complex packing and inescapable dimensions
     (`incomparability_cp_i`, Claims 1–4) using fast-growing segment alternation ($s_k = 2^{k^2}$)
     and weakly $2$-generic reals.
  4. Collapse of $\Sigma^0_n$ and $\Delta^0_n$ dimensions for both `dimIS` and `dimSI`
     (`dimIS_sigma_eq_dimIS_delta`, `dimSI_sigma_eq_dimSI_delta`, plus relativized forms), the
     Sequence Lemma, the Double Segment Lemma, Lemma `\ref{piim}` (existence of $\Pi^0_n$-immune
     infinite $\Delta^0_{n+1}$ sets via cohesive sets), and separations between $\Pi^0_n$,
     $\Delta^0_n$, and $\Delta^0_{n+1}$ dimensions.
  5. The Immunity Lemma (`immunity_lemma`), order embeddings of Turing degrees into
     $\dim_{si\Delta^0_1(\cdot)}$ and $\dim_{is\Delta^0_1(\cdot)}$ (`si_delta_one_embedding`,
     `is_delta_one_embedding`), weak truth-table non-reduction (`wtt_nonreduction`), the Turing
     degree order-embeddings into weak truth-table and truth-table Medvedev degrees
     (`WttMedvedevReducible`, `wttMedvedevReducible_dimSIDeltaOneProblem_iff`,
     `truthTableMedvedevReducible_dimSIDeltaOneProblem_iff`), the final-remark squaring-repetition
     wtt-equivalence collapsing all dimensions to $0$ (`sqRepeat`, `exists_wttEquiv_dimP_eq_zero`),
     and the full truth-table Medvedev diagram of Figure 1 (`figure1_diagram`, with non-vacuity
     witness `exists_not_turingReducible`).
- **Statement repairs**: Four statement discrepancies in Section 3 (finite-removal closure on
  $N = \omega$ in Lemma `\ref{seqlem}`, all-index block doubling and unshifted random blocks in
  Lemma `\ref{dslem}`, $n \ge 1$ in Theorem `\ref{pidelsepsi}`, and the reversed $\Pi^0_n$/$\Delta^0_n$
  order in `main.tex:416`) are documented in `## Formalization Notes` and paired with
  compiling counterexamples in `Papers/arxiv_2104_13511/SourceCounterexamples.lean`.

## Module Structure

### Paper Formalization (`Papers/arxiv_2104_13511/`)

- `Papers/arxiv_2104_13511.lean` — Top-level entrypoint re-exporting all modules in
  `namespace Papers.arxiv_2104_13511`.
- `Papers/arxiv_2104_13511/Defs.lean` — `prefixComplexityRatio`, `dimH`, `dimP`, `dimSI`, `dimIS`,
  `dimCP`, `dimI`, dimension inequalities (`\ref{iineq}`), Schnorr's theorem (`\ref{sch}`), and
  finite-slice complexity bounds.
- `Papers/arxiv_2104_13511/KLRMedvedev.lean` — `MLR`, `KLR`, Theorem `\ref{Merkle}`
  (`merkle_klr_split`), and Theorem `\ref{bjoern}` (`exists_truthTableReduction_MLR_KLR` with exact
  use bound `φ(n) = 2 * n`, `medvedevReducible_MLR_KLR`, `truthTableMedvedevReducible_MLR_KLR`).
- `Papers/arxiv_2104_13511/Incomparability.lean` — `segIndex`, `segSeq`, `blockScale`,
  `altRandomSeq`, Claims 1–4 (`incomp_claim1`–`incomp_claim4`), and Theorem `\ref{incomp}`
  (`incomparability_cp_i`).
- `Papers/arxiv_2104_13511/DoubleSegment.lean` — `IsFiniteRemovalClosed`,
  `IsComputableBoundImageClosed`, Sequence Lemma (`\ref{seqlem}`), `unshiftedSegSeq`, Double
  Segment Lemma (`\ref{dslem}`), and shared separation theorems.
- `Papers/arxiv_2104_13511/DimensionHierarchy.lean` — $\Sigma^0_n = \Delta^0_n$ dimension collapse
  (`main.tex:317-318`, `\ref{sigeqdelsi}`), Lemma `\ref{piim}` (`exists_delta_succ_pi_immune`), and
  hierarchy separations (`\ref{pidelsepsi}`, `main.tex:416`, `\ref{pidelsepsin+1}`,
  `\ref{pidelsepisn+1}`).
- `Papers/arxiv_2104_13511/EmbeddingWtt.lean` — Immunity Lemma (`\ref{immlem}`), Turing-degree
  embeddings (`\ref{delembedding}`, `main.tex:456`), weak truth-table reducibility (`wttReducible_iff`),
  Theorem `\ref{tt}` (`wtt_nonreduction`), wtt/tt-Medvedev Turing-degree order-embeddings
  (`WttMedvedevReducible`, `wttMedvedevReducible_dimSIDeltaOneProblem_iff`,
  `truthTableMedvedevReducible_dimSIDeltaOneProblem_iff`), non-vacuity witness
  (`exists_not_turingReducible`), final-remark squaring-repetition wtt-equivalence
  (`sqRepeat`, `exists_wttEquiv_dimP_eq_zero`), and Figure 1 (`figure1_diagram`).
- `Papers/arxiv_2104_13511/SourceCounterexamples.lean` — Counterexamples on canonical carriers for
  each statement repair in `## Formalization Notes`.

### Shared Library Prerequisites (`PaperLib/Computability/`)

- `PaperLib/Computability/AlgorithmicRandomness/KolmogorovLoveland.lean` — Partial computable
  nonmonotonic (Kolmogorov–Loveland) betting strategies, `IsKolmogorovLovelandRandom`, and
  `MLR ⊆ KLR`.
- `PaperLib/Computability/AlgorithmicRandomness/KolmogorovLovelandSplitting.lean` — Merkle,
  Miller, Nies, Reimann, and Stephan's theorem that at least one half of a KL-random join is
  Martin-Löf random.
- `PaperLib/Computability/AlgorithmicRandomness/WeakGenericity.lean` — Dense sets of strings,
  weak $n$-genericity (`IsWeaklyGeneric`), Baire-category existence (`exists_isWeaklyGeneric`), and
  prefix-complexity stage approximations.
- `PaperLib/Computability/Simple/Cohesive.lean` — Finite-to-one reducibility, infinite
  arithmetical pointclasses, class immunity, cohesive sets, Post's relativized simple set, and
  relativized Friedberg–Muchnik/Jockusch–Soare cohesive set construction.
- `PaperLib/Computability/TuringDegree/Medvedev.lean` — Medvedev, Muchnik, truth-table Medvedev,
  and weak truth-table reducibilities via `Nat.Partrec.Code`, plus prefix-complexity upper bounds
  under bounded-use oracle reductions.

## Theorem Correspondence Summary

| Source item (`main.tex`) | Declaration in `Papers.arxiv_2104_13511` |
|:--- |:--- |
| Abstract (`main.tex:78-80`) | `truthTableMedvedevEquivalent_MLR_KLR`, `wttMedvedevReducible_dimSIDeltaOneProblem_iff`, `truthTableMedvedevReducible_dimSIDeltaOneProblem_iff` |
| Figure 1 (`\ref{fig:my_label}`) | `figure1_diagram`, `not_truthTableMedvedevReducible_dimSI_one_of_not_turingReducible`, `exists_not_turingReducible` |
| Theorem `\ref{Merkle}` | `merkle_klr_split`, `muchnikReducible_MLR_KLR` |
| Theorem `\ref{bjoern}` & use $\varphi(n) = 2n$ | `medvedevReducible_MLR_KLR`, `truthTableMedvedevReducible_MLR_KLR`, `exists_truthTableReduction_MLR_KLR` |
| Definitions `\ref{Hausdorff}` (`\ref{packing}`), `\ref{cp}`, `\ref{ines}` | `dimH`, `dimP`, `dimCP`, `dimI` |
| Freer–Kjos-Hanssen inequality & Theorem `\ref{iineq}` | `dimH_le_dimCP_le_dimP`, `dimH_le_dimI_le_dimP` |
| Theorem `\ref{incomp}` & Claims 1–4 | `incomparability_cp_i`, `incomp_claim1`, `incomp_claim2`, `incomp_claim3`, `incomp_claim4` |
| Theorem `\ref{sch}` | `schnorr_theorem` |
| Definition (`main.tex:306-312`) | `dimIS`, `dimSI` |
| Theorem (`main.tex:317-318`) & Theorem `\ref{sigeqdelsi}` | `dimIS_sigma_eq_dimIS_delta`, `dimSI_sigma_eq_dimSI_delta` |
| Lemma `\ref{seqlem}` (repaired) | `sequence_lemma_si`, `sequence_lemma_is`, `sequence_lemma_si_of_seq`, `sequence_lemma_is_of_seq` |
| Lemma `\ref{dslem}` (repaired) | `double_segment_lemma_si`, `double_segment_lemma_is` |
| Theorem `\ref{pidelsepsi}` ($n \ge 1$) & `main.tex:416` (repaired) | `pi_delta_si_separation`, `pi_delta_is_separation` |
| Lemma `\ref{piim}` | `exists_delta_succ_pi_immune` |
| Theorems `\ref{pidelsepsin+1}` & `\ref{pidelsepisn+1}` | `delta_succ_pi_si_separation`, `pi_delta_succ_is_separation` |
| Lemma `\ref{immlem}` | `immunity_lemma` |
| Theorem `\ref{delembedding}` & `main.tex:456` | `si_delta_one_embedding`, `is_delta_one_embedding` |
| Definition (`main.tex:462`) & Theorem `\ref{tt}` | `wttReducible_iff`, `wtt_nonreduction`, `not_wttMedvedevReducible_dimSI_one_of_not_turingReducible` |
| Final Remark (`main.tex:517-524`) | `sqRepeat`, `exists_wttEquiv_dimP_eq_zero` |
