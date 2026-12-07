# Stanley--Elder--Fine Theorems for Colored Partitions (`arXiv:2102.03486`, revised 2021-03-04)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Hartosh Singh Bal and Gaurav Bhatnagar, *Stanley--Elder--Fine theorems for
colored partitions* (`main.tex`, `arXiv:2102.03486`, submitted
2021-02-05, updated 2021-03-04). Every formal theorem, formula, remark, and concrete example across
Sections 1–6 is formalized directly on the canonical `Nat.Partition`,
`Combinatorics.ColoredPartition`, `PlanePartition`, and `Nat.Partition.overpartitions` types.

## Source & Attribution

- **Title**: *Stanley--Elder--Fine theorems for colored partitions*
- **Authors**: Hartosh Singh Bal, Gaurav Bhatnagar
- **Source**: <https://arxiv.org/abs/2102.03486> (`arXiv:2102.03486v2`, submitted 2021-02-05,
  updated 2021-03-04; staged `main.tex` reflects the post-`v1`
  2021-03-04 revision, without an explicit `vN` tag in offline metadata)
- **Copyright**: Copyright © 2021 Hartosh Singh Bal and Gaurav Bhatnagar (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legalcode:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules in `Papers/arxiv_2102_03486/` and
  `Papers/arxiv_2102_03486.lean`, together with this `README.md`, constitute an AI-generated
  mathematical formalization adapted from the source preprint `arXiv:2102.03486` (2021-03-04
  revision). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Shared Foundations

- **Scope**: Covers Sections 1–6 (`main.tex` lines 255–777; Section 7 closing credits is purely
  bibliographical prose). One minor formula discrepancy in `\eqref{freq-odd-h-b}` (`main.tex`
  line 513) is documented with compiling Lean counterexamples and repaired statements under
  `## Formalization Notes` below.
- **Shared mathematical foundations**: Built on `Mathlib` integer partitions (`Nat.Partition`,
  `Nat.Partition.odds`, `Nat.Partition.distincts`, Glaisher/Euler ODD=DISTINCT) and formal power
  series, plus `PaperLib` modules `PaperLib.Combinatorics.Enumerative.ColoredPartition`
  (`Combinatorics.ColoredPartition`, `weightedPartitionCount`, `PlanePartition`, generating series
  products), `PaperLib.Combinatorics.Overpartition.Basic` (`Nat.Partition.overpartitions`,
  `Nat.Partition.overpartitionCount`), and
  `PaperLib.Combinatorics.Overpartition.GeneratingSeries`.
- **Root module and namespace**: `Papers/arxiv_2102_03486.lean` (`Papers.arxiv_2102_03486`). All
  declarations across all modules lie inside `namespace Papers.arxiv_2102_03486`.

## Section-to-Module Map (`Papers/arxiv_2102_03486/`)

| Module | Source Coverage | Key Results |
| :--- | :--- | :--- |
| [`Frequency.lean`](Papers/arxiv_2102_03486/Frequency.lean) | §1–§2 (`lines 255–428`, ``, ``, ``, ``, ``, ``, ``) | Ordinary frequencies `ordFreq`, `ordTotalFreq`, `ordAtLeast`, `ordTotalAtLeast`, weight sum `ordFreq_sum_mul_eq_weight`, partition example `examplePartition16`, ordinary Stanley--Elder--Fine theorem `stanleyElderFine_ordinary`; general $\alpha$-colored frequencies `coloredPartFreq`, `coloredSizeFreq`, `coloredTotalPartFreq`, `coloredTotalFreq`, binomial identity `succ_mul_choose_pred`, recurrences `coloredTotalFreq_rec` and `coloredTotalFreq_eq_mul_sum`. |
| [`ColoredAtLeast.lean`](Papers/arxiv_2102_03486/ColoredAtLeast.lean) | §3 (`lines 438–467`, general $\alpha$-colored $g_k$ and $G_k$) | General $\alpha$-colored at-least-$k$ counts `coloredAtLeast`, `coloredTotalAtLeast`, insertion-erasure bijection `coloredPartitionInsertRepEquiv`, and master identity `coloredTotalAtLeast_eq_sum`. |
| [`BColored.lean`](Papers/arxiv_2102_03486/BColored.lean) | §3 (``, `lines 429–496`, ``, Theorem ``, $H_3(30)$ examples, Andrews--Merca theorem, ``) | Constant-$b$ colored counts `bColoredCount`, `bColoredTotalFreq`, `bColoredTotalAtLeast`, $b$-colored Stanley--Elder--Fine theorem `stanleyElderFine_bColored` and $b = 1$ bridge `stanleyElderFine_bColored_one`; divisible-part sums `ordDivSum`, `ordTotalDivSum`, `coloredDivSum`, `coloredTotalDivSum`, `bColoredTotalDivSum`; Andrews--Merca identities `andrewsMerca_bColored_add`, `andrewsMerca_bColored`, `intCast_andrewsMerca_bColored`, `andrewsMerca_ordinary`; concrete `n = 30` and `n = 4` witnesses. |
| [`OddDistinctCount.lean`](Papers/arxiv_2102_03486/OddDistinctCount.lean) | §4 (``, `lines 497–501`, product identity, $b$-colored ODD=DISTINCT) | $b$-colored odd-part and distinct-part partition counts (`oddColorBounds`, `bOddCount`, `IsDistinctColored`, `distinctColoredPartitions`, `bDistinctCount`), $b = 1$ equivalences (`bOddOneEquiv`, `distinctColoredOneEquiv`), formal infinite product `tprod_one_add_X_pow_eq_tprod_inv_one_sub_X_pow_odd`, and $b$-colored ODD=DISTINCT `bDistinctCount_eq_bOddCount`. |
| [`OddDistinctFreq.lean`](Papers/arxiv_2102_03486/OddDistinctFreq.lean) | §4 (``, `lines 502–567`, ``, ``, ``, ``, ``, Theorem ``) | Odd-part and distinct-part frequency/at-least functions `bOddTotalFreq`, `bOddTotalAtLeast`, `bDistinctPartFreq`, `bDistinctTotalFreq`; Stanley--Elder--Fine theorems `stanleyElderFine_bOdd`, `stanleyElderFine_bDistinct`, `stanleyElderFine_ordOdd`, `stanleyElderFine_ordDistinct`; example `3₁+3₂+5₂`, oddness sharpness witness `not_stanleyElderFine_bOdd_even`, and missing-$b$ counterexamples `bOddTotalFreq_eq_sum_missing_b_counterexample` and `bOddTotalFreq_ne_sum_of_two_le`. |
| [`KColors.lean`](Papers/arxiv_2102_03486/KColors.lean) | §5 (``, `lines 568–596`, generating product, $k$ colors of $k$ theorem) | Colored partitions with $\alpha(k) = k$ (`kColoredCount`), plane-partition bridge `kColoredCount_eq_card_planePartition`, generating series `powerSeries_kColoredCount_eq_planePartition` and `tprod_powerSeries_kColoredCount`, `kColoredTotalFreq`, `kColoredTotalAtLeast`, Stanley--Elder--Fine theorem `stanleyElderFine_kColored` ($F_k(n) = k(G_k(n) - G_k(n-k))$), additive and ring-cast forms, and `n = 1, 2, 3` evaluation witnesses. |
| [`OverpartitionDefs.lean`](Papers/arxiv_2102_03486/OverpartitionDefs.lean) | §6 (``, `lines 597–640`) | $(r, s)$-colored overpartitions `ColoredOverpartition` and odd-overlined partitions `ColoredOddOverlined`, extensionality, sigma decompositions, and `Fintype` instances. |
| [`OverpartitionEquiv.lean`](Papers/arxiv_2102_03486/OverpartitionEquiv.lean) | §6 (``, `lines 597–640`, Table 1 ``) | Color-splitting equivalences (`coloredPartitionNodupEquiv`, `coloredPartitionOddEquiv`), equinumerosity `card_coloredOverpartition_eq_coloredOddOverlined`, `(1, 1)` bridges to `Nat.Partition.overpartitions`, Table 1 decompositions, and generating series infinite products. |
| [`OverpartitionAncillary.lean`](Papers/arxiv_2102_03486/OverpartitionAncillary.lean) | §6 (``, `lines 677–766`, ``, ``, ``) | Overpartition frequencies `overlineTotalOrdFreq`, `overlineTotalDistFreq`, `overlineTotalFreq`, `overlineTotalAtLeast`; ancillary counts `overlinePartCount`, `overlineUnoverlinedOccurCount`, `overlineOverlinedOnlyOccurCount`, `overlineOccurCount`, `overlineThriceCount`; alternating sums `int_overlineOccurCount_eq_sum` and `int_overlineThriceCount_eq_sum`. |
| [`Overpartition.lean`](Papers/arxiv_2102_03486/Overpartition.lean) | §6 (``, `lines 662–672`, first theorem) | Mixed Stanley--Elder--Fine theorems `stanleyElderFine_overpart_ord`, `stanleyElderFine_oddOverlined_ord`, `stanleyElderFine_overpart_dist`, `stanleyElderFine_oddOverlined_odd`, `(1, 1)` frequency bridges, and `n = 4` / `(2, 2)` witnesses. |
| [`ShiftColor.lean`](Papers/arxiv_2102_03486/ShiftColor.lean) | §6 (``, `lines 673–675`, `(k + b)`-color remark) | `(k + b)`-colored partitions (`shiftColorId*`, `shiftColorConst*`, `coloredTotalFreq_add_const_eq_mix`, `coloredTotalFreq_add_const_eq_mul_sub`) and `shiftColor_one_one_two_witness`. |
| [`OverpartitionExtension.lean`](Papers/arxiv_2102_03486/OverpartitionExtension.lean) | §6 (``, `lines 677–777`, ``, second theorem) | Explicit sum formulas `overlineTotalOrdFreq_eq_sum`, `int_overlineTotalDistFreq_eq_sum`, `overlineTotalFreq_one_eq_two_mul_sum`, second overpartition theorem `stanleyElderFine_overpartition_one_add` and `stanleyElderFine_overpartition_one` ($\overline{F}_1(n) = \overline{G}_1(n) - \overline{G}_3(n)$), plus `3+2+2+\overline{2}+1+\overline{1}` and `n = 3` witnesses. |

## Formalization Notes

1. **Missing factor $b$ in `\eqref{freq-odd-h-b}` (`main.tex:513`, `arXiv:2102.03486`, 2021-03-04 revision)** (Case 1 — repaired):
   For $b$-colored partitions into odd parts, `\eqref{freq-odd-h-a}` (`main.tex:507`) states the
   recurrence $F_k^o(n) = F_k^o(n - k) + b h(n - k)$ when $k$ is odd, where $h(m)$ is the number of
   $b$-colored odd-part partitions of $m$. Iterating this recurrence gives
   $F_k^o(n) = b\bigl(h(n - k) + h(n - 2k) + h(n - 3k) + \cdots\bigr)$ when $k$ is odd, whereas
   `\eqref{freq-odd-h-b}` (`main.tex:513`) omits the leading factor $b$ and prints
   $h(n - k) + h(n - 2k) + h(n - 3k) + \cdots$. Whenever $b \ge 2$, $k$ is odd, and $n \ge k$, the
   printed expression is strictly smaller than $F_k^o(n)$ (for example at $b = 2, k = 1, n = 1$,
   where $F_1^o(1) = 2 \ne 1 = h(0)$). Both downstream theorems in Section 4 (`main.tex:521–525`
   and Theorem `` at `main.tex:561–564`) hold as stated.
   - **Counterexamples (`OddDistinctFreq.lean`)**:
     `Papers.arxiv_2102_03486.bOddTotalFreq_eq_sum_missing_b_counterexample` (concrete `b = 2, k = 1, n = 1`)
     and `Papers.arxiv_2102_03486.bOddTotalFreq_ne_sum_of_two_le` (for all `b ≥ 2`, `Odd k`, `k ≤ n`).
   - **Repaired theorems (`OddDistinctFreq.lean`)**:
     `Papers.arxiv_2102_03486.bOddTotalFreq_eq_mul_sum` and
     `Papers.arxiv_2102_03486.bOddTotalFreq_eq_ite_mul_sum`.

2. **Minor typographical slips in intermediate proof displays and prose (`main.tex`, `arXiv:2102.03486`, 2021-03-04 revision)**:
   In each case below, the formal theorem statements hold as printed:
   - `main.tex:408` (`\eqref{recurrence-partitions}`): prints `F_k(n-k)+b_k h(n-k)` omitting `F_k(n) =` (`coloredTotalFreq_rec`).
   - `main.tex:507` (`\eqref{freq-odd-h-a}`): prints $F^o(n - k)$ without the subscript $k$ for $F_k^o(n - k)$ (`bOddTotalFreq_rec`).
   - `main.tex:541`: prints $G_k^o + G_k^o(n - k) = F_k^o(n)$ omitting $(n)$ on the first term $G_k^o(n)$ (`stanleyElderFine_bOdd`).
   - `main.tex:557`: prints $h(n - k) - F_{k_c}(n)$ instead of $h(n - k) - F_{k_c}^d(n - k)$ in the derivation of `\eqref{F-distinct-h-a}` (`bDistinctPartFreq_rec`).
   - `main.tex:679`: prints $F_d(k)$ in the prose introduction for $F_k^d(n)$.
   - `main.tex:681,686`: informally describes $\overline{F}_1(n) = F_1(n) + F_1^d(n)$ in prose as "the number of overpartitions of $n$ with $1$ or $\overline{1}$ as a part", whereas line 680 defines the total multiplicity of $1$ and $\overline{1}$ across all overpartitions of $n$ (at $n = 3$, total multiplicity is $\overline{F}_1(3) = 10 = 12 - 2 = \overline{G}_1(3) - \overline{G}_3(3)$ in `overpartition_one_three_values`, whereas the overpartition count is $\overline{O}_1(3) = 6 \ne 10$). Both line 680 and the theorem at lines 688–691 hold for the total frequency `overlineTotalFreq 1 n`.
   - `main.tex:695,697`: prints $+\overline{p}(n - 2)$ twice in $F_1(n)$ and $-\overline{p}(n - 2) + \overline{p}(n - 2)$ in $F_1^d(n)$; `\eqref{F1-overpartitions}` at line 701 (`overlineTotalFreq_one_eq_two_mul_sum`) holds as printed.
   - `main.tex:729`: prints $O_1(n) = p(n - 1)$ without the overline on $\overline{p}(n - 1)$ (`overlineUnoverlinedOccurCount_eq_overpartitionCount_sub`).
   - `main.tex:731`: omits the coefficient $2$ on $-\overline{p}(n - 4)$ in $O_{\overline{1}}(n)$ (`int_overlineOverlinedOnlyOccurCount_eq_sum`); `\eqref{O-m}` at line 744 (`int_overlineOccurCount_eq_sum`) has the intended coefficients.
   - `main.tex:738,743` (`\eqref{O-m}`): print $\overline{O}_1((n)$ and $\overline{O}_m((n)$ with a doubled opening parenthesis.
   - `main.tex:752`: skips $-\overline{p}(n - 6)$ between $-\overline{p}(n - 5)$ and $-\overline{p}(n - 7)$ in $\overline{T}_1(n)$; `\eqref{T-m}` at line 764 (`int_overlineThriceCount_eq_sum`) prints the intended alternating series.
