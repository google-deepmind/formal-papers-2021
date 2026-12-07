# On Converse Results for Secure Index Coding (`arXiv:2105.07211v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled definitions, lemmas, propositions, theorems, examples, and
proofs of `arXiv:2105.07211v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external axiom pillars or conditional hypotheses.

## Formalization Notes

The notes below record five statement discrepancies observed while formalizing the compiled
LaTeX source of Yucheng Liu, Lawrence Ong, Parastoo Sadeghi, Neda Aboutorab, and Arman
Sharififar, *"On Converse Results for Secure Index Coding"*, `arXiv:2105.07211v1` (2021),
together with the corresponding sharp formulations in `Model.lean`, `SBACBound.lean`, and
`SecurityLowerBound.lean` and the compiling counterexamples formalized in `Errata.lean`.

---

### 1. Aggregation Over Chains in Theorem 1 (`eq:thm:sbac:result:C`, `main_results.tex` lines 836–839)

- **Compiled statement (`arXiv:2105.07211v1`, `main_results.tex:836–839`)**:
  After showing that every secure basic acyclic chain $Ch$ yields an upper bound
  $C \le C_{\mathrm{S\text{-}BAC}}(Ch)$ (`eq:thm:sbac:result`), Theorem 1 defines
  $$
  C_{\mathrm{S\text{-}BAC}} \doteq \max_{Ch} C_{\mathrm{S\text{-}BAC}}(Ch)
  $$
  in equation (28) (`eq:thm:sbac:result:C`).
- **Observation**:
  Because each valid chain $Ch$ independently upper-bounds $C$, the tightest upper bound over
  all chains is $\min_{Ch} C_{\mathrm{S\text{-}BAC}}(Ch)$ rather than $\max_{Ch}$. Indeed, both
  Appendix A (`appendices.tex:120–123`, writing
  $C_{\mathrm{S\text{-}BAC}} \le \frac{1}{1 + 1 + h(\{i_1, i_2\})}$ for a specific chain) and
  Example 1 (`main_results.tex:1011–1015`, concluding $C_{\mathrm{S\text{-}BAC}} = \frac{2}{7}$)
  use the minimum over chains. On Example 1 (`main_results.tex:1011–1015`), the paper concludes
  $C_{\mathrm{S\text{-}BAC}} = \frac{2}{7} < \frac{1}{3} = C_{\mathrm{S\text{-}MAIS}}$, whereas
  the valid two-vertex chain $6 \leftrightarrow 3$ (0-indexed `[5, 2]`) satisfies
  $C_{\mathrm{S\text{-}BAC}}(6 \leftrightarrow 3) \ge \frac{1}{3} > \frac{2}{7} = C$, so under
  $\max_{Ch}$ we instead have $\max_{Ch} C_{\mathrm{S\text{-}BAC}}(Ch) \ge \frac{1}{3} > C$.
- **Formalization & Counterexample**:
  `cSBAC` in `SBACBound.lean` takes the infimum (`sInf`) of `sbacChainBound P chain` over valid
  chains (defaulting to `1` when no chain exists), and `example1Problem_cSBAC_eq` in
  `Example1.lean` proves `cSBAC example1Problem = 2 / 7`. In `Errata.lean`, `cSBACMax` formalizes
  the supremum over chains and `example1Problem_one_third_le_sbacChainBound_52`,
  `example1Problem_sbacChainBound_012_lt_52`, `example1Problem_not_cSBACMax_le_symmetricCapacity`,
  and `example1Problem_not_cSBACMax_lt_cSMAIS` verify on `example1Problem`
  (`symmetricCapacity example1Problem = 2 / 7`, `cSMAIS example1Problem = 1 / 3`) that the valid
  chain `[5, 2]` satisfies `1 / 3 ≤ sbacChainBound example1Problem [5, 2] ≤ cSBACMax example1Problem`,
  refuting $C_{\mathrm{S\text{-}BAC}} = \frac{2}{7} < C_{\mathrm{S\text{-}MAIS}}$ under $\max_{Ch}$.

---

### 2. Requested-Message Condition on Internal Chain Vertices in Theorem 1 (`thm:sbac`, `main_results.tex` lines 808–835, 875–890)

- **Compiled statement (`arXiv:2105.07211v1`, `main_results.tex:808–835`)**:
  Theorem 1 states that messages $I = \{i_1, i_2, \ldots, i_{m+1}\}$ form a secure basic
  acyclic chain whenever there exists $S - \{i_1, i_{m+1}\}$ with
  $h_{\mathrm{MAIS}}(\emptyset, S) = 2$, without requiring intermediate vertices
  $i_2, \ldots, i_m$ to be requested by at least one party.
- **Observation**:
  In the multiple-groupcast model (`main_results.tex:192–195`), a message need not appear in
  $\bigcup_{r \in [m]} W_r$. While the endpoints $i_1, i_{m+1}$ only enter through
  $g(\{i_1, i_{m+1}\}) = g(S) \ge 2 R$ via `gRel P S {i_1, i_{m+1}}` and $h_{\mathrm{MAIS}}(\emptyset, S) = 2$
  (where the acyclic subset $S$ contains requested messages), the telescoping proof step
  (`main_results.tex:875–889`) applies submodularity
  $g(\{i_1, i_2\}) + g(\{i_2, i_3\}) \ge g(\{i_2\}) + g(\{i_1, i_3\})$ together with equation (8)
  (`eq:Ri`) to lower-bound $g(\{i_k\}) \ge R$ for every internal vertex $i_k$ ($2 \le k \le m$).
  Equation (8) applies to a singleton $\{j\}$ only when $j \in W_r$ for some party $r$; an
  unrequested internal message $j$ need not be transmitted at all, so $g(\{j\})$ can equal $0$
  while $R > 0$.
- **Formalization & Counterexample**:
  `IsSBACChain` in `SBACBound.lean` requires requestedness precisely on the internal chain
  vertices (`∀ i ∈ chain.dropLast.tail, ∃ r : Fin m, i ∈ P.req r`, equivalently
  `0 < k < chain.length - 1`), leaving endpoints $i_1, i_{m+1}$ unrestricted. In `Errata.lean`,
  `IsLiteralSBACChain` omits this internal-vertex condition, and
  `errataUnrequestedNodeProblem : SecureIndexCodingProblem 3 3`
  ($(\{0\}\mid\emptyset, \emptyset), (\{2\}\mid\emptyset, \emptyset), (\emptyset\mid\emptyset, \{1\})$,
  where internal message `1` is unrequested) is feasible with exact symmetric capacity
  `symmetricCapacity errataUnrequestedNodeProblem = 1 / 2` (achieved by the valid unit-bit code
  `errataUnrequestedNodeCode` broadcasting $(X_0, X_2)$), whereas the duplicate-free chain
  `[0, 1, 2]` satisfies `IsLiteralSBACChain` with `sbacChainBound ≤ 2 / 5 < 1 / 2`
  (`errataUnrequestedNodeProblem_not_symmetricCapacity_le_sbacChainBound`).

---

### 3. Requested-Message Condition in Proposition 4 (`prop:sbac:better:than:smais`, `main_results.tex` lines 949–951; `appendices.tex` lines 81–125)

- **Compiled statement (`arXiv:2105.07211v1`, `main_results.tex:949–951`)**:
  Proposition 4 states that $C \le C_{\mathrm{S\text{-}BAC}} \le C_{\mathrm{S\text{-}MAIS}}$ for
  feasible secure index coding problems.
- **Observation**:
  In Appendix A (`appendices.tex:81–116`), the proof assumes that for the terminal $g$-subset
  $N_{\ell_k}$ of an optimal S-MAIS chain, an optimal acyclic subset
  $S = \{i_1, \ldots, i_s\} \in N_{\ell_k}$ satisfies $s \ge 2$ so that
  $Ch : i_1 \leftrightarrow i_2$ has $h_{\mathrm{MAIS}}(\emptyset, \{i_1, i_2\}) = 2$. When
  $s \in \{0, 1\}$ and an earlier step along the S-MAIS chain contributes
  $h_{\mathrm{MAIS}}(S'_{j+1}, S_j) \ge 1$, constructing a two-element acyclic endpoint pair
  requires $S'_{j+1}$ to contain a requested message (which holds whenever every message in $[n]$
  is requested by at least one party). In the multiple-groupcast model (`main_results.tex:192–195`),
  an unrequested message can act as a one-time pad inside a security block so that
  $C = C_{\mathrm{S\text{-}MAIS}} = 1 / 2$ while every unconditional acyclic subset of $[n]$ has
  cardinality at most $1$ and no S-BAC chain exists.
- **Formalization & Counterexample**:
  `cSBAC_le_cSMAIS` in `SBACBound.lean` proves `cSBAC P ≤ cSMAIS P` (covering all terminal
  cardinalities $s \ge 0$ in the `gSubsets` chain case as well as the omitted $N_\gamma$
  remainder case noted at `appendices.tex:70`) under `(hfeas : IsFeasible P)` and
  `(hreq : ∀ i : Fin n, ∃ r : Fin m, i ∈ P.req r)`. In `Errata.lean`,
  `errataUnrequestedSMAISProblem : SecureIndexCodingProblem 4 4` exhibits a feasible four-message,
  four-party problem with legitimate receivers (and message `0` unrequested) on which the linear
  one-time-pad code $(X_0 \oplus X_2, X_1 \oplus X_3)$ achieves
  `symmetricCapacity = cSMAIS = 1 / 2` (`errataUnrequestedSMAISProblem_cSMAIS_eq_half`), whereas
  every acyclic subset has cardinality at most `1`, neither `IsSBACChain` nor `IsLiteralSBACChain`
  admits any chain, and `cSBAC = 1 > 1 / 2 = cSMAIS`
  (`errataUnrequestedSMAISProblem_cSMAIS_lt_cSBAC`).

---

### 4. Positive-Rate Condition in Theorem 2 (`thm:converse:upper`, `main_results.tex` lines 1057–1060, 1102)

- **Compiled statement (`arXiv:2105.07211v1`, `main_results.tex:1057–1060`)**:
  Theorem 2 states that if $S = \{i_1, \ldots, i_k\} \subseteq [n]$ satisfies $i_\ell \in P_{j_\ell}$
  and $\{i_1, \ldots, i_{\ell-1}\} \subseteq \overline{A_{j_\ell}}$ for all $\ell \in [k]$, then
  *"for any securely achievable rate $R$, we have $R \ge \frac{1}{n - |S|}$, and subsequently,
  we have $C \ge \frac{1}{n - |S|}$."* (Note also that the Section IV heading calls this an
  "upper bound on $C$", whereas Section I line 59 and Remark 2 line 1113 describe it as a
  lower bound on $C$.)
- **Observation**:
  By Remark 1 (`main_results.tex:267–268`), the zero-length code $t_1 = \cdots = t_n = 0$,
  $M = 1$ always securely achieves symmetric rate $R = 0$. The final display of the proof
  (`main_results.tex:1102`, rewriting $R = \frac{t}{\log M} \ge \frac{t}{\log 2^{(n - |S|) t}} =
  \frac{1}{n - |S|}$) cancels $t$ in numerator and denominator, which requires $t > 0$
  (equivalently $R > 0$; the capacity inequality $C \ge \frac{1}{n - |S|}$ then follows under
  the standing feasibility assumption $C > 0$ at `main_results.tex:299`).
- **Formalization & Counterexamples**:
  `codeRate_ge_inv_sub_of_security_chain` in `SecurityLowerBound.lean` includes `(hRpos : 0 < R)`
  (and `symmetricCapacity_ge_inv_sub_of_security_chain` uses `(hfeas : IsFeasible P)`), proving
  both `k < n` and `(1 : ℝ) / ((n - k : ℕ) : ℝ) ≤ R` (respectively `≤ symmetricCapacity P`).
  In `Errata.lean`, `errataZeroRateProblem_zero_rate_counterexample` and
  `toyExampleProblem_zero_rate_counterexample` verify on feasible instances (including Figure 1's
  `toyExampleProblem`, where `IsFeasible toyExampleProblem` holds and every message is requested)
  that $R = 0$ is securely achievable and violates $\frac{1}{n - |S|} \le R$.

---

### 5. Requested-Message Condition on `2 ≤ M` in Remark 1 (`rmk:R:does:not:imply:smaller:R'`, `main_results.tex` line 269)

- **Compiled statement (`arXiv:2105.07211v1`, `main_results.tex:269`)**:
  Remark 1 states: *"For any valid index code with $t_i > 0$ for some $i \in [n]$, we always
  have $M \ge 2$ as $M = 1$ violates the decoding requirement in (5)."*
- **Observation**:
  In the multiple-groupcast model (`main_results.tex:192–195`), a message $i_0$ need not belong
  to $\bigcup_{j \in [m]} W_j$. When $i_0$ is unrequested, setting $t_{i_0} = 1$ and
  $t_k = 0$ for all requested messages $k$ with $M = 1$ satisfies every decoding constraint (5)
  and every security constraint (6) vacuously. Thus $2 \le M$ requires $t_{i_0} > 0$ for some
  message $i_0$ requested by at least one party ($\exists j \in [m],\, i_0 \in W_j$).
- **Formalization & Counterexample**:
  `two_le_M_of_valid` in `Model.lean` assumes `(hpos : ∃ i₀ j, i₀ ∈ P.req j ∧ 0 < c.t i₀)`. In
  `Errata.lean`, `errataUnrequestedPositiveTProblem : SecureIndexCodingProblem 2 1`
  ($(\{0\} \mid \emptyset, \emptyset)$, feasible with a legitimate receiver, where message `1` is
  unrequested) and `errataUnrequestedPositiveT_valid_M_eq_one` exhibit a valid secure index code
  with `t = ![0, 1]` (`0 < c.t 1`) and `c.M = 1`.

## Source & Attribution

- **Title**: *On Converse Results for Secure Index Coding*
- **Author(s)**: Yucheng Liu, Lawrence Ong, Parastoo Sadeghi, Neda Aboutorab, Arman Sharififar
- **Copyright**: Copyright © 2021 Yucheng Liu, Lawrence Ong, Parastoo Sadeghi, Neda Aboutorab, Arman Sharififar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07211 (`arXiv:2105.07211v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Carrier Overview

All declarations live inside `namespace Papers.arxiv_2105_07211` and are stated directly on
canonical probability and Shannon-entropy carriers (`PMF.uniformFintype`,
`InformationTheory.shannonEntropyRVReal`, `InformationTheory.condEntropyRVReal`,
`InformationTheory.condMutualInfoRVReal`, and `InformationTheory.IsPolymatroidRank`):

- **Multiple-groupcast weak-security index coding (`Model.lean`, `UniformCodes.lean`)**:
  - `SecureIndexCodingProblem n m` models side information `side`, requested messages `req`,
    prohibited messages `prohib`, and interfering messages `interf` across `m` parties and `n`
    independent uniformly distributed binary messages in `MsgSpace t` under `unifMsgMeasure t`.
  - `SecureIndexCode P` models surjective deterministic encoders `enc : MsgSpace t → Fin M`,
    with zero-error decoding and zero-mutual-information weak security (`IsValidSecureCode`)
    proved equivalent to existence of deterministic per-party decoders
    (`isValidSecureCode_iff_decoders`).
  - `IsAchievableRateTuple`, `IsSymmAchievable`, `symmetricCapacity`, and `IsFeasible` formalize
    securely achievable rate tuples and symmetric secure capacity $C(P)$, together with
    Remark 1 (`M_eq_one_of_t_eq_zero`, `isSymmAchievable_zero`, `two_le_M_of_valid`).
  - `UniformCodes.lean` constructs uniform-preimage binary block and unit-bit secure index codes
    (`uniformBitCode`, `uniformBitVecCode`, `unitBitCode`) and formalizes the four-message,
    four-party problem and rate-$1/2$ linear code $(X_0 \oplus X_3, X_1 \oplus X_2)$ from Figure 1
    (`toyExampleProblem`, `toyExampleCode`, `toyExampleProblem_isFeasible`).

- **Secure polymatroidal (S-PM) converse bound and $g$-partition (`PolymatroidBound.lean`)**:
  - `IsSPMFunction` and Proposition 1 (`spmSetFun`, `isSPMFunction_spmSetFun`,
    `exists_isSPMFunction_of_isAchievableRateTuple`) prove that
    $g(S) = (\log M)^{-1} H(Y \mid X_{S^c})$ satisfies the normalized polymatroid rank,
    decoding-rate, and security-invariance axioms for every valid secure index code.
  - Definition 1 (`gBlock`, `gCovered`, `gPartitionRemainder`, `gSubsetRel`, `gRel`,
    `gSubsets`, `gPartition`) constructs the canonical $g$-partition of $2^{[n]}$, proves pairwise
    disjointness, coverage, and uniqueness (`gPartition_pairwiseDisjoint`, `biUnion_gPartition`,
    `mem_gSubsets_iff_gSubsetRel`), and establishes Lemma 1 (`g_eq_on_gBlock`,
    `g_eq_of_gSubsetRel`, `g_eq_of_gRel`).

- **Acyclic sets, MAIS, S-MAIS, and $g$-chain inequalities (`AcyclicBounds.lean`, `SMAISBound.lean`)**:
  - Definition 2 (`IsAcyclicSeqWrt`, `IsAcyclicWrt`, `IsAcyclic`), the MAIS function `hMAIS`,
    Proposition 2 (the MAIS capacity upper bound: `cMAIS`, `rate_le_cMAIS`,
    `symmetricCapacity_le_cMAIS`), Lemma 2 (`g_ge_add_mul_hMAIS`, `hMAIS_eq_zero_of_gRel`),
    Lemma 3 (`hStep`, `IsGChain`, `chainHeight`, `g_chain_ineq`), and secure chain height
    (`hSecure`, `g_add_mul_hSecure_le_one`, `le_hSecure_of_isGChain_of_isFeasible`,
    `hSecure_eq_sSup_of_isFeasible`).
  - Proposition 3 (`smaisInit`, `smaisStep`, `smaisVal`, `smaisMax`, `cSMAIS`, `rate_le_cSMAIS`,
    `symmetricCapacity_le_cSMAIS`), fixed-point stabilization on feasible problems
    (`smaisStep_eq_self_of_isFeasible`, `smaisIter_eq_smaisVal_of_isFeasible`), and simple-chain
    decomposition of S-MAIS maximizers (`SMAISChain`, `exists_nodup_smaisChain_of_isFeasible`,
    `smaisVal_eq_remainder_or_chain`).

- **Secure basic acyclic chain (S-BAC) bound and Example 1 (`SBACBound.lean`, `Example1.lean`)**:
  - Theorem 1 (`IsSBACChain`, `sbacEdgeHeightSum`, `sbacChainBound`, `cSBAC`,
    `exists_isSBACChain_eq_cSBAC`, `rate_le_sbacChainBound`, `symmetricCapacity_le_sbacChainBound`,
    `rate_le_cSBAC`, `symmetricCapacity_le_cSBAC`), taking the infimum over valid duplicate-free
    chains whose internal vertices are requested (defaulting to the trivial capacity upper bound
    `1` when no chain exists; see `## Formalization Notes`).
  - Proposition 4 (`cSBAC_le_cSMAIS`), proving $C_{\mathrm{S\text{-}BAC}} \le C_{\mathrm{S\text{-}MAIS}}$
    across both the `gSubsets` chain case of Appendix A (for all terminal cardinalities $s \ge 0$)
    and the omitted remainder case $C_{\mathrm{S\text{-}MAIS}} = 1 / \rho_\gamma$.
  - Complete verification of the ten-message, ten-party Example 1 (`example1Problem`,
    `example1Code`), proving `symmetricCapacity example1Problem = 2 / 7`
    (`example1Problem_symmetricCapacity_eq`), `cSBAC example1Problem = 2 / 7`
    (`example1Problem_cSBAC_eq`), `hSecure example1Problem {0, 1} = 2` and
    `hSecure example1Problem {1, 2} = 2`, `cSMAIS example1Problem = 1 / 3`
    (`example1Problem_cSMAIS_eq`), and `cSBAC example1Problem < cSMAIS example1Problem`
    (`example1Problem_cSBAC_lt_cSMAIS`).

- **Information-theoretic security lower bound (`SecurityLowerBound.lean`)**:
  - Operational decodable sets `decodingSet`, enlarged side information `enlargedSide`,
    combinatorial `decodingClosure` (`decodingClosure_subset_enlargedSide`), and exclusion of
    prohibited messages (`disjoint_decodingSet_prohib`).
  - Theorem 2 (`M_le_two_pow_sub_mul_of_chain`, `codeRate_ge_inv_sub_of_security_chain`,
    `symmetricCapacity_ge_inv_sub_of_security_chain`), proving $M \le 2^{(n - |S|) t}$ via
    fiberwise conditional Shannon entropy maximization and deducing $R \ge \frac{1}{n - |S|}$
    for positive achievable symmetric rates and $C(P) \ge \frac{1}{n - |S|}$ for feasible
    problems, together with exact capacity `symmetricCapacity toyExampleProblem = 1 / 2`
    (`toyExampleProblem_symmetricCapacity_eq_half`) and downward non-monotonicity of positive
    achievable symmetric rates (`toyExampleProblem_not_isSymmAchievable_of_pos_lt_half`,
    `not_forall_isSymmAchievable_of_lt`, Remark 1).

- **Statement discrepancies and counterexamples (`Errata.lean`, `## Formalization Notes`)**:
  - Compiling counterexamples on `SecureIndexCodingProblem` and `SecureIndexCode` carriers for
    five statement discrepancies in `arXiv:2105.07211v1` (see `## Formalization Notes`).

## Module Map

| File | Compiled source coverage (`arXiv:2105.07211v1`) |
|:--- |:--- |
| `Papers/arxiv_2105_07211.lean` | Top-level export module |
| `Papers/arxiv_2105_07211/Model.lean` | `main_results.tex` §II-A, Remark 1 |
| `Papers/arxiv_2105_07211/UniformCodes.lean` | `main_results.tex` §II-A, Figure 1 |
| `Papers/arxiv_2105_07211/PolymatroidBound.lean` | `main_results.tex` §II-B: Proposition 1, Definition 1, Lemma 1 |
| `Papers/arxiv_2105_07211/AcyclicBounds.lean` | `main_results.tex` §II-B & §III: Definition 2, Proposition 2 (MAIS bound), Lemmas 2–3 |
| `Papers/arxiv_2105_07211/SMAISBound.lean` | `main_results.tex` §II-B: Proposition 3 (S-MAIS bound & chain decomposition) |
| `Papers/arxiv_2105_07211/SBACBound.lean` | `main_results.tex` §III & `appendices.tex` Appendix A: Theorem 1, Proposition 4 |
| `Papers/arxiv_2105_07211/Example1.lean` | `main_results.tex` §III: Example 1 (exact capacity, S-BAC, S-MAIS, strict separation) |
| `Papers/arxiv_2105_07211/SecurityLowerBound.lean` | `main_results.tex` §II-A (Figure 1, Remark 1) & §IV: $D_i$, $\overline{A_i}$, Theorem 2 |
| `Papers/arxiv_2105_07211/Errata.lean` | Explicit counterexamples accompanying `## Formalization Notes` |
