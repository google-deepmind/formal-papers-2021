# On $k$-dprime Divisor Function Graph (`arXiv:2111.02183v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of
all definitions, examples, remarks, lemmas, theorems, and corollaries in `arXiv:2111.02183v2`
(`CLSUResearch.tex`).

## Formalization Notes

The notes below record statement discrepancies identified in compiled `CLSUResearch.tex` of
John Rafael M. Antalan, Jerwin G. De Leon, and Regine P. Dominguez, *On $k$-dprime Divisor
Function Graph* (`arXiv:2111.02183v2`, submitted 2021-11-03; single arXiv version `v1`). Every
substantive discrepancy below is paired with a compiling counterexample theorem in
`Papers/arxiv_2111_02183/ErrataCounterexamples.lean` evaluated on a genuine $k$-dprime divisor
function graph $G_{D(n)}$ (`IsKDPrime k n`).

---

### 1. Diameter Corollary Requires $k \ge 2$ (`CLSUResearch.tex`, lines 365–367)

- **Source statement (`arXiv:2111.02183v2`, Section 2, Corollary at lines 365–367)**:
  > Let $\Gamma_k$ denote the $k$-dprime divisor function graph. The diameter of $\Gamma_k$
  > denoted by $\mathrm{diam}(\Gamma_k)$ is $2$.
- **Note**: For $k = 0$ ($n = 1$), $\Gamma_0$ has a single vertex $\{1\}$ and diameter $0$.
  For $k = 1$ ($n = p$ prime, e.g., $n = 2$), $\Gamma_1 \cong K_2$ has two adjacent vertices
  $\{1, p\}$ and no non-adjacent pair, so $\mathrm{diam}(\Gamma_1) = 1$. Distance $2$ is attained
  if and only if $n$ has at least two distinct prime divisors ($k \ge 2$).
- **Formalized repair (`Papers/arxiv_2111_02183/EdgesAndDistances.lean`)**:
  - `diam_divisorFunctionGraph_of_two_le`: proves `(divisorFunctionGraph n).diam = 2` under
    `2 ≤ k` and `IsKDPrime k n`.
  - `diam_divisorFunctionGraph_zero`, `diam_divisorFunctionGraph_one`, and
    `diam_divisorFunctionGraph_eq`: prove the full dichotomy (`0` for $k = 0$, `1` for $k = 1$,
    and `2` for $k \ge 2$).
- **Counterexamples (`Papers/arxiv_2111_02183/ErrataCounterexamples.lean`)**:
  - `diam_divisorFunctionGraph_one_ne_two`: `IsKDPrime 0 1 ∧ (divisorFunctionGraph 1).diam ≠ 2`.
  - `diam_divisorFunctionGraph_two_ne_two`: `IsKDPrime 1 2 ∧ (divisorFunctionGraph 2).diam ≠ 2`.

---

### 2. Second and Third $R$-Indices of $\Gamma_3$ (`CLSUResearch.tex`, lines 642, 646, 722–723, 731–732)

- **Source statement (`arXiv:2111.02183v2`, Section 4, first theorem, lines 642 & 646)**:
  With $s = 7 \cdot 4^6 + 31 = 28703$ and $t = 7^2 \cdot 4^5 + 34 = 50210$, the paper states
  $R^2(\Gamma_3) = s^2 + 12st + 15t^2$ and $R^3(\Gamma_3) = 14s + 42t$.
- **Note**: In $\Gamma_3$, each of the six vertices of degree $4$ (the three primes $p_i$
  and three semiprimes $p_i p_j$) is adjacent to both degree-$7$ vertices ($1$ and $n$) and
  therefore to $4 - 2 = 2$ other degree-$4$ vertices (as correctly counted in the Randić-index
  proof on line 690), giving $\frac{1}{2} \cdot 6 \cdot 2 = 6$ edges between degree-$4$ vertices.
  Lines 722 and 731 instead substitute $5$ degree-$4$ neighbors per degree-$4$ vertex (writing
  $3t(2s + 5t)$ and $3[2(t + s) + 5(t + t)]$), which would give each $n_1, n_2$ vertex degree
  $2 + 5 = 7$ rather than $4$. The exact values on $\Gamma_3$ are:
  - $R^2(\Gamma_3) = s^2 + 12st + 6t^2 = 33\,244\,258\,369$,
  - $R^3(\Gamma_3) = 14s + 24t = 1\,606\,882$.
- **Formalized repair (`Papers/arxiv_2111_02183/LowOrderIndices.lean`)**:
  `secondRIndex_divisorFunctionGraph_three` and `thirdRIndex_divisorFunctionGraph_three`.
- **Counterexamples (`Papers/arxiv_2111_02183/ErrataCounterexamples.lean`)**:
  `secondRIndex_divisorFunctionGraph_thirty_ne_paper` and
  `thirdRIndex_divisorFunctionGraph_thirty_ne_paper` (on $G_{D(30)}$).

---

### 3. Degree Distance, Gutman, Second Zagreb, and $R$-Indices of $\Gamma_4$ (`CLSUResearch.tex`, lines 746, 750, 758–769, 776, 826)

- **Source statement (`arXiv:2111.02183v2`, Section 4, second theorem, lines 737–783 & 823–826)**:
  For $\Gamma_4$, the paper states:
  - $DD(\Gamma_4) = 3712$ (line 746),
  - $\mathrm{Gut}(\Gamma_4) = 10557$ (line 750; while the proof on line 826 writes $= 3712$),
  - $R^1(\Gamma_4) = 2s^2 + 8t^2 + 6w^2$, $R^2(\Gamma_4) = s^2 + 16st + 6sw + 15t^2 + 24tw$,
    $R^3(\Gamma_4) = 24s + 70t + 30w$ "where $s = 31 \cdot 16^{10} \cdot 10^{20} + 391$,
    $t = 31^2 \cdot 16^9 \cdot 10^{20} + 406$" (lines 758–769, omitting $w$),
  - $M_2(\Gamma_4) = 3993$ (line 776).
- **Note**:
  1. **Degree distance index $DD(\Gamma_4)$**: Since $\mathrm{diam}(\Gamma_4) = 2$, $|V| = 16$,
     $|E| = 65$, and $M_1(\Gamma_4) = 2 \cdot 15^2 + 8 \cdot 8^2 + 6 \cdot 6^2 = 1178$, one has
     $DD(\Gamma_4) = 4(|V| - 1)|E| - M_1(\Gamma_4) = 4 \cdot 15 \cdot 65 - 1178 = 2722$ (not
     $3712$).
  2. **Second Zagreb index $M_2(\Gamma_4)$**: Counting edges between $\omega$-layers of degrees
     $(15, 8, 6, 8, 15)$ yields $1$ edge $\{15, 15\}$, $16$ edges $\{15, 8\}$, $12$ edges
     $\{15, 6\}$, $12$ edges $\{8, 8\}$, and $24$ edges $\{8, 6\}$ (total $65$ edges), so
     $M_2(\Gamma_4) = 1 \cdot 225 + 16 \cdot 120 + 12 \cdot 90 + 12 \cdot 64 + 24 \cdot 48 = 5145$
     (not $3993$).
  3. **Gutman index $\mathrm{Gut}(\Gamma_4)$**: On lines 823–825 of the proof, the five printed
     $\omega$-layer terms are $15(15 + 64 + 36) = 1725$, $32(30 + 24 + 64 + 18 + 36) = 5504$,
     $36(30 + 32 + 64 + 60) = 6696$, $32(30 + 24 + 64 + 18 + 36) = 5504$, and
     $15(15 + 64 + 36) = 1725$ (in layer $2$, the sixth degree-$6$ vertex is $n_2$ itself at
     distance $0$). Once the misplaced closing bracket `\biggr]` on line 824 is moved to the end
     of line 825 so all five layer terms lie inside $\frac{1}{2}[\cdots]$ (matching lines 815–816),
     they sum to $\frac{1}{2}(1725 + 5504 + 6696 + 5504 + 1725) = \frac{21154}{2} = 10577$,
     matching the exact identity $\mathrm{Gut}(\Gamma_4) = 4|E|^2 - M_1(\Gamma_4) - M_2(\Gamma_4)
     = 4 \cdot 65^2 - 1178 - 5145 = 10577$. Thus line 750 ($10557$) has a single-digit
     transcription slip ($5$ for $7$ in the tens place) and line 826 ($3712$) pasted the stated
     $DD(\Gamma_4)$ figure.
  4. **Layer $R$-degrees and $R^1, R^2, R^3$ of $\Gamma_4$**: Line 769 pasted the $\Gamma_5$
     parameters $s, t$ from line 862 and omitted $w$. In $\Gamma_4$, the degree sum is
     $2 \cdot 65 = 130$ and the degree product is $15^2 \cdot 8^8 \cdot 6^6$, giving layer
     $R$-degrees
     $s = 15 \cdot 8^8 \cdot 6^6 + 115$, $t = 15^2 \cdot 8^7 \cdot 6^6 + 122$, and
     $w = 15^2 \cdot 8^8 \cdot 6^5 + 124$. With these true $(s, t, w)$, $R^1(\Gamma_4) =
     2s^2 + 8t^2 + 6w^2$ holds as printed, whereas the edge-type counts $(1, 16, 12, 12, 24, 0)$
     for $(\{s,s\}, \{s,t\}, \{s,w\}, \{t,t\}, \{t,w\}, \{w,w\})$ give
     $R^2(\Gamma_4) = s^2 + 16st + 12sw + 12t^2 + 24tw$ and
     $R^3(\Gamma_4) = \sum_{v \in V(\Gamma_4)} \deg(v)\,r(v) = 30s + 64t + 36w$.
- **Formalized repair (`Papers/arxiv_2111_02183/LowOrderIndices.lean`)**:
  `degreeDistanceIndex_divisorFunctionGraph_four`, `secondZagrebIndex_divisorFunctionGraph_four`,
  `gutmanIndex_divisorFunctionGraph_four`, `rDegree_layer_four`,
  `firstRIndex_divisorFunctionGraph_four`, `secondRIndex_divisorFunctionGraph_four`, and
  `thirdRIndex_divisorFunctionGraph_four`.
- **Counterexamples (`Papers/arxiv_2111_02183/ErrataCounterexamples.lean`)**:
  `degreeDistanceIndex_divisorFunctionGraph_210_ne_paper`,
  `gutmanIndex_divisorFunctionGraph_210_ne_paper`,
  `rIndices_divisorFunctionGraph_210_ne_paper`,
  `rIndices_divisorFunctionGraph_210_ne_paper_forall_w`, and
  `secondZagrebIndex_divisorFunctionGraph_210_ne_paper` (on $G_{D(210)}$).

---

### 4. Second and Third $R$-Indices and Mostar Index of $\Gamma_5$ (`CLSUResearch.tex`, lines 855, 859, 869, 873)

- **Source statement (`arXiv:2111.02183v2`, Section 4, third theorem, lines 831–876)**:
  With $s = 31 \cdot 16^{10} \cdot 10^{20} + 391$, $t = 31^2 \cdot 16^9 \cdot 10^{20} + 406$, and
  $w = 31^2 \cdot 16^{10} \cdot 10^{19} + 412$, the paper writes:
  - $R^2(\Gamma_5) = s^2 + 20st + 30sw + 20t^2 + 100tw + 30w^2$ (line 855),
  - $R^3(\Gamma_5) = 52s + 160t + 190w$ (line 859),
  - $M_2(\Gamma_4) = 47401$ (line 869, inside the $\Gamma_5$ theorem),
  - $Mo(\Gamma_5) = 1720$ (line 873).
- **Note**:
  1. **$R^2(\Gamma_5)$ and $R^3(\Gamma_5)$**: Each of the two degree-$31$ vertices ($1$ and $n$)
     is adjacent to all $\binom{5}{2} + \binom{5}{3} = 20$ vertices of degree $10$ ($R$-degree
     $w$), yielding $2 \cdot 20 = 40$ edges of type $\{s, w\}$ rather than $30$ (the printed total
     $1 + 20 + 30 + 20 + 100 + 30 = 201$ omits $10$ of the $3^5 - 2^5 = 211$ edges). Restoring
     those $10$ $\{s, w\}$-edges adds $10sw$ to $R^2(\Gamma_5)$ and $10(s + w)$ to
     $R^3(\Gamma_5)$, giving $R^2(\Gamma_5) = s^2 + 20st + 40sw + 20t^2 + 100tw + 30w^2$ and
     $R^3(\Gamma_5) = 62s + 160t + 200w$ (equivalently $\sum_v \deg(v)\,r(v) =
     2 \cdot 31s + 10 \cdot 16t + 20 \cdot 10w$).
  2. **Mostar index $Mo(\Gamma_5)$**: Since $\mathrm{diam}(\Gamma_5) = 2$, every edge $uv$
     satisfies $|n_u - n_v| = |\deg(u) - \deg(v)|$. Summing over the edge-type counts
     $(1, 20, 40, 20, 100, 30)$ for degree pairs
     $(\{31,31\}, \{31,16\}, \{31,10\}, \{16,16\}, \{16,10\}, \{10,10\})$ gives
     $Mo(\Gamma_5) = 20(31 - 16) + 40(31 - 10) + 100(16 - 10) = 300 + 840 + 600 = 1740$ (not
     $1720$).
  3. **Notation note (`line 869` & `line 676`)**: Line 869 prints the subscript $\Gamma_4$ in
     ${M_2}(\Gamma_4) = 47401$ inside the $\Gamma_5$ theorem (while line 884 of its proof writes
     ${M_2}(\Gamma_5) = \cdots = 47401$); formalized on $\Gamma_5$ as
     `secondZagrebIndex_divisorFunctionGraph_five` and refuted literally for $\Gamma_4$ by
     `secondZagrebIndex_divisorFunctionGraph_210_ne_47401`. Similarly, Definition 4.2 (line 676)
     calls $R^3(G)$ "the first $R$ index of $G$" in prose after defining $R^1(G)$ and $R^2(G)$
     (whereas line 611 labels $R^3(G)$ "Third R-index"); formalized as `thirdRIndex`.
- **Formalized repair (`Papers/arxiv_2111_02183/LowOrderIndices.lean`)**:
  `secondRIndex_divisorFunctionGraph_five`, `thirdRIndex_divisorFunctionGraph_five`,
  `secondZagrebIndex_divisorFunctionGraph_five`, and `mostarIndex_divisorFunctionGraph_five`.
- **Counterexamples (`Papers/arxiv_2111_02183/ErrataCounterexamples.lean`)**:
  `secondRIndex_divisorFunctionGraph_2310_ne_paper`,
  `thirdRIndex_divisorFunctionGraph_2310_ne_paper`,
  `mostarIndex_divisorFunctionGraph_2310_ne_paper`, and
  `secondZagrebIndex_divisorFunctionGraph_210_ne_47401`.

## Source & Attribution

- **Title**: *On $k$-dprime Divisor Function Graph*
- **Author(s)**: John Rafael M. Antalan, Jerwin G. De Leon, Regine P. Dominguez
- **Copyright**: Copyright © 2021 John Rafael M. Antalan, Jerwin G. De Leon, Regine P. Dominguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02183 (`arXiv:2111.02183v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical carriers**: The divisor function graph $G_{D(n)}$ (`divisorFunctionGraph n`) is
  defined directly as a `SimpleGraph ↥n.divisors`, with $k$-dprime integers (`IsKDPrime k n`)
  characterized via `Squarefree n` and `ArithmeticFunction.cardDistinctFactors n = k` ($\omega(n) =
  k$), and connected to Boolean subset comparability graphs via
  `Nat.unitaryDivisorsEquivPowersetPrimeFactors`. Topological indices reuse canonical `SimpleGraph`
  definitions (`wienerIndex`, `transmission`, `distanceMatrix`, `firstZagrebIndex`,
  `secondZagrebIndex`, `degreeTopologicalIndex` with `randicWeight` — the canonical Randić-index
  form compatible with `PaperLib.Combinatorics.SimpleGraph.WienerIndex`, as co-importing
  `PaperLib.Combinatorics.TopologicalIndex.Randic` alongside `WienerIndex` is rejected by Lean's
  module loader due to duplicate `SimpleGraph.card_edgeFinset_completeBipartiteGraph` — together
  with `hyperWienerIndex`, `hararyIndex`, `degreeDistanceIndex`, `gutmanIndex`, `harmonicIndex`,
  `balabanIndex`, and `mostarIndex`).
- **Statement discrepancies**: The diameter corollary (`diam(Γ_k) = 2`, which requires $k \ge 2$)
  and several arithmetic/typographical discrepancies in Section 4 ($\Gamma_3, \Gamma_4, \Gamma_5$)
  are documented in `## Formalization Notes` alongside machine-checked counterexamples in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2111_02183/ErrataCounterexamples.lean).

## Module & Theorem Map

| Module | Source section (`CLSUResearch.tex`) | Principal Lean declarations (`namespace Papers.arxiv_2111_02183`) |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2111_02183/Basic.lean) | Section 2 (lines 192–278): Definition of $\Gamma_k$, Example 2.2, Order & Degree Theorems, Layer-count Remark | `divisorFunctionGraph`, `IsKDPrime`, `isKDPrime_iff_exists_fin_primes`, `divisorFunctionGraphIsoPowerset`, `divisorFunctionGraphIsoFinPowerset`, `divisorFunctionGraphIsoOfIsKDPrime`, `card_divisors_of_isKDPrime`, `card_divisors_cardDistinctFactors_eq_choose`, `degree_divisorFunctionGraph_eq`, `degree_divisorFunctionGraph_of_isKDPrime`, `degree_counts_of_isKDPrime_{three,four,five}` |
| [`EdgesAndDistances.lean`](Papers/arxiv_2111_02183/EdgesAndDistances.lean) | Section 2 (lines 280–368): Edge-recurrence Lemma, Size Theorem, Distance Lemma, Diameter Corollary | `card_edgeFinset_divisorFunctionGraph_mul_prime`, `card_edgeFinset_divisorFunctionGraph_succ`, `card_edgeFinset_divisorFunctionGraph`, `connected_divisorFunctionGraph`, `dist_divisorFunctionGraph_eq`, `diam_divisorFunctionGraph_of_two_le`, `diam_divisorFunctionGraph_eq`, `transmission_divisorFunctionGraph_formula` |
| [`DistanceIndices.lean`](Papers/arxiv_2111_02183/DistanceIndices.lean) | Section 3 (lines 369–573): $\mathbf{D}^2/\mathbf{D}^{-1}$ matrices, Example 3.1, Matrix-sum Remark, $W$, $WW$, $H$, and $M_1$ Theorems | `sqDistanceMatrix`, `reciprocalDistanceMatrix`, `distanceMatrix_divisorFunctionGraph_three_primes`, `divisorFunctionGraph_thirty_distance_example`, `wienerIndex_divisorFunctionGraph`, `hyperWienerIndex_divisorFunctionGraph`, `hararyIndex_divisorFunctionGraph`, `firstZagrebIndex_divisorFunctionGraph` |
| [`LayerSums.lean`](Papers/arxiv_2111_02183/LayerSums.lean) | Section 4 (lines 574–677): Definition of $S_v, M_v, r(v)$ and $R^1, R^2, R^3$; $\omega$-layer sum/product reductions | `sumDegreeComplement`, `mulDegreeComplement`, `rDegree`, `firstRIndex`, `secondRIndex`, `thirdRIndex`, `sum_omega_divisorFunctionGraph`, `prod_omega_divisorFunctionGraph`, `sum_edgeFinset_omega_divisorFunctionGraph`, `*_divisorFunctionGraph_eq_layerSum` |
| [`LowOrderIndices.lean`](Papers/arxiv_2111_02183/LowOrderIndices.lean) | Section 4 (lines 618–914): Exact evaluations of $J, DD, \mathrm{Gut}, Hm, R^1, R^2, R^3, R, M_2, Mo$ on $\Gamma_3, \Gamma_4, \Gamma_5$ | `gamma3_indices_theorem`, `gamma4_indices_theorem`, `gamma5_indices_theorem`, `divisorFunctionGraph_thirty_indices`, `divisorFunctionGraph_210_indices`, `divisorFunctionGraph_2310_indices` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2111_02183/ErrataCounterexamples.lean) | Counterexamples on $G_{D(1)}, G_{D(2)}, G_{D(30)}, G_{D(210)}, G_{D(2310)}$ | `diam_divisorFunctionGraph_{one,two}_ne_two`, `secondRIndex_divisorFunctionGraph_thirty_ne_paper`, `thirdRIndex_divisorFunctionGraph_thirty_ne_paper`, `degreeDistanceIndex_divisorFunctionGraph_210_ne_paper`, `gutmanIndex_divisorFunctionGraph_210_ne_paper`, `rIndices_divisorFunctionGraph_210_ne_paper`, `secondZagrebIndex_divisorFunctionGraph_210_ne_paper`, `secondRIndex_divisorFunctionGraph_2310_ne_paper`, `thirdRIndex_divisorFunctionGraph_2310_ne_paper`, `mostarIndex_divisorFunctionGraph_2310_ne_paper` |
