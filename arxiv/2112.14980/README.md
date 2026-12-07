# Efficiently Enumerating Scaled Copies of Point Set Patterns (`arXiv:2112.14980v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aya Bernstine and Yehonatan Mizrahi, *"Efficiently Enumerating Scaled
Copies of Point Set Patterns"* (`arXiv:2112.14980v1`). Every theorem and proposition in the source
paper (`main.tex`) is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry` and zero megatheorems.

## Source & Attribution

- **Title**: *Efficiently Enumerating Scaled Copies of Point Set Patterns*
- **Author(s)**: Aya Bernstine, Yehonatan Mizrahi
- **Copyright**: Copyright © 2021 Aya Bernstine, Yehonatan Mizrahi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.14980 (`arXiv:2112.14980v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_2112_14980` under `Papers/arxiv_2112_14980/`.

| Paper item (`main.tex`) | Lean declaration | Module | Summary |
| :--- | :--- | :--- | :--- |
| Theorem 2.1 (van Kreveld & de Berg, 1990; `main.tex:148–150`) | `Papers.arxiv_2112_14980.vanKreveld_deBerg_hypercube_theta` | `Combinatorics.lean` | Maximum number of $2^d$-point axis-parallel full-dimensional hypercubes in an $n$-point set in $\mathbb{R}^d$ is $\Theta_d(n^{1+1/d})$ (proved via `card_hypercubesIn_le_rpow` and `exists_pointSet_hypercubesIn_ge`). |
| Intro Theorem 1 (`main.tex:82–84`) & Theorem 2.2 (`main.tex:180–182`) | `Papers.arxiv_2112_14980.theorem_axis_parallel_squares_enumeration` | `WordRAM/Squares.lean` | Deterministic Word-RAM `StreamingEnumerator` listing all axis-parallel squares in a planar $n$-point integer set without duplicates in $O(n\sqrt{n})$ time and $O(n)$ space. |
| Proposition 3.1 (`main.tex:241–243`) | `Papers.arxiv_2112_14980.proposition_axis_parallel_hypercubes_enumeration` | `WordRAM/GeneralPattern.lean` | Deterministic Word-RAM `StreamingEnumerator` listing all $d$-dimensional axis-parallel full-dimensional hypercubes ($d \ge 1$) without duplicates in $O_d(n\lfloor n^{1/d}\rfloor + 1) = O_d(n^{1+1/d})$ time and $O_d(n)$ space. |
| Intro Theorem 2 (`main.tex:99–101`) & Theorem 3.2 (`main.tex:294–296`) | `Papers.arxiv_2112_14980.theorem_scaled_copies_enumeration` | `WordRAM/GeneralPattern.lean` | Deterministic Word-RAM `StreamingEnumerator` listing all positively scaled copies of any fixed full-dimensional pattern $Q \subset \mathbb{R}^d$ ($d \ge 1$) without duplicates in $O_Q(n\lfloor n^{1/d}\rfloor + 1) = O_Q(n^{1+1/d})$ time and $O_Q(n)$ space (`d = 1` rational in `theorem_scaled_copies_1d`, `d ≥ 2` rational in `theorem_scaled_copies_d2`). |

### Unconditional Non-Degenerate Witnesses

`Papers/arxiv_2112_14980/Witnesses.lean` instantiates every headline theorem on concrete,
non-degenerate integer point sets with non-empty copy sets:

- `Papers.arxiv_2112_14980.witness_vanKreveld_deBerg_hypercube_theta`: $d = 2$ unit square (`card = 4`, `(hypercubesIn P).card = 1`).
- `Papers.arxiv_2112_14980.witness_theorem_axis_parallel_squares_enumeration`: $d = 2$ unit square emitted by the certified Word-RAM square enumerator.
- `Papers.arxiv_2112_14980.witness_proposition_axis_parallel_hypercubes_enumeration`: $d = 3$ unit cube (`P.length = 8`) emitted by the certified Word-RAM hypercube enumerator.
- `Papers.arxiv_2112_14980.witness_theorem_scaled_copies_1d`: $d = 1$ asymmetric pattern $Q = \{0, 1, 3\}$ with scaled copy $\{1, 3, 7\} = 2 \cdot Q + 1$.
- `Papers.arxiv_2112_14980.witness_theorem_scaled_copies_2d_triangle`: $d = 2$ right triangle $Q = \{(0, 0), (1, 0), (0, 1)\}$ with scaled copy $\{(1, 2), (3, 2), (1, 4)\} = 2 \cdot Q + (1, 2)$.
- `Papers.arxiv_2112_14980.witness_theorem_scaled_copies_irrational_1d`: $d = 1$ irrational pattern $Q = \{0, \sqrt{2}, 3\sqrt{2}\}$ with scaled copy $\{1, 3, 7\} = \sqrt{2} \cdot Q + 1$.

## Module Organization

- `Geometry.lean`: Euclidean point-set embeddings (`embedInt`, `embedRat`), scaled copies, axis-parallel hypercubes/squares, algebraic label characterizations (`square_right_query_iff`, `square_left_query_iff`, `hypercube_query_iff`), integer affine frames (`PatternFrame`, `exists_patternFrame`), homothety equivalence/emptiness bridges (`IsScaledCopy.{symm,trans,card_eq,isFullDimensional}`, `scaledCopiesIn_eq_empty_of_not_rat`), and the Step 8 witness (`amplified_scaled_copies_step8_drops_triangle`).
- `Combinatorics.lean`: integer $d$-th roots (`intRoot`), Theorem 2.1 (`vanKreveld_deBerg_hypercube_theta`), and nested-flat heavy/light counting bounds (`flatThresh`, `nestedFlat_pairs_le`).
- `WordRAM/Streaming.lean`: deterministic, width-blind `StreamingEnumerator` built directly on `Cslib.WordRAM` (`Code .standard r`, `ExecBounded`, `Data.init`, `outputList`) with compilation theorem `StreamingEnumerator.ofRealizesBounded`.
- `WordRAM/{Primitives,RadixMatch,SignedArith,MergeSort,Compress,PointEncoding,RunMark,BatchLookup}.lean`: certified zero-allocation Word-RAM subroutines (binary-search `intRootProg`, stable counting sort, multi-key radix sort and linear adjacency matching, signed integer encoding and linear combinations, bottom-up merge sort, coordinate rank compression, row-major point serialization, run-end/short-column marking, and batched 2-key lookup).
- `WordRAM/{SquaresPrep,SquaresEmit,SquaresGeom,SquaresProg,SquaresStage1,Squares}.lean`: complete certified Word-RAM implementation and proof of Intro Theorem 1 / Theorem 2.2 (`theorem_axis_parallel_squares_enumeration`).
- `WordRAM/{LookupD,GeneralPattern1DGeom,GeneralPattern1DProg,GeneralPattern1DSweep,GeneralPattern1D}.lean`: certified $d$-key batched lookup and $d = 1$ scaled-copy enumerator (`theorem_scaled_copies_1d`).
- `WordRAM/{FlatRuns,HeavyPairs,GeneralPatternGeom,GeneralPatternStages,GeneralPatternLookups,GeneralPatternLookups2,GeneralPatternPrecomp,GeneralPatternEmit,GeneralPatternProg,GeneralPatternStageSetup,GeneralPatternBatch,GeneralPattern}.lean`: certified $d \ge 2$ nested-flat heavy/light enumerator, proving `theorem_scaled_copies_d2`, `theorem_scaled_copies_enumeration`, and `proposition_axis_parallel_hypercubes_enumeration`.
- `Witnesses.lean`: unconditional non-degenerate joint-hypothesis witnesses for all headline theorems.

## Upstream Dependencies

- **Mathlib**: `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`), `affineSpan` (`Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic`), matrix adjugates and determinants (`Mathlib.LinearAlgebra.Matrix.Adjugate`), and real powers (`Mathlib.Analysis.SpecialFunctions.Pow.Real`).
- **Cslib / CslibFrontier**: standard Word-RAM machine semantics, frontier-bounded execution, list output, signed integer word encoding, stable counting sort indexing, and `RealizesBounded` compilation tactics (`CslibFrontier.Computability.WordRAM.{BoundedExec,ListOutput,RegisterCopy,Signed.Encoding}`, `CslibFrontier.Computability.WordRAM.Realization.*`, `CslibFrontier.Algorithms.Sorting.Counting`, `CslibFrontier.Tactic.{FinIndex,Realize}`).

## Formalization Notes

1. **Step 8 of `Amplified-Scaled-Copies-Listing` (`main.tex:319`, `arXiv:2112.14980v1`)**:
   In the proof sketch of Theorem 3.2 (`main.tex:305–320`), Step 8 deletes all points lying on short columns (or short axis-parallel lines of the current direction, of size at most $n^{1/d}$) before advancing to the next direction. For general full-dimensional patterns $Q$ that are not closed under axis-parallel chords — such as the right triangle $Q = \{(1, 1), (1, 2), (2, 1)\}$ — a valid scaled copy can have its vertical edge on a long column while its third vertex lies alone on a short column; deleting all short-column points after the first stage therefore drops that copy before subsequent stages run. The public theorem `Papers.arxiv_2112_14980.amplified_scaled_copies_step8_drops_triangle` (`Geometry.lean`, proved under standard Lean axioms) certifies an explicit 16-point planar set $P$ containing $Q$ in which every short column has size $1$ (so no short-column pair exists in Stage 1) yet deleting short columns removes $(2, 1) \in Q$.

   Theorem 3.2 itself remains completely true. In our formalization (`WordRAM/GeneralPatternStages.lean` through `WordRAM/GeneralPattern.lean`), `theorem_scaled_copies_enumeration` keeps the full point set $P$ intact across all $d$ stages and classifies each scaled copy by the unique largest stage $k \in \{1, \dots, d\}$ for which its transformed anchor point lies in a heavy $k$-flat (of size $\ge T_k = (\lfloor n^{1/d}\rfloor + 1)^{k-1}$) within a light $(k+1)$-flat (of size $< T_{k+1}$). Every copy is found at that unique stage via a pair $(u, w)$ whose endpoints determine the affine scale $\delta > 0$, using $O_Q(n \lfloor n^{1/d}\rfloor)$ candidate pairs, batched $d$-key radix lookups on precomputed compressed linear-functional labels, and $O_Q(n)$ working memory.

2. **Word-RAM Arithmetic and General-Pattern Convention**:
   Consistent with the paper's Word-RAM footnote (`main.tex:70`, citing Fredman–Willard), the algorithmic results (`theorem_axis_parallel_squares_enumeration`, `proposition_axis_parallel_hypercubes_enumeration`, and `theorem_scaled_copies_enumeration`) are formalized on deterministic, width-blind `Cslib.WordRAM` machines (`Code .standard r`) over distinct integer-coordinate input point sets $P \subset \mathbb{Z}^d$ with word width $w$ satisfying `Fits w (Cw * (P.length + maxCoordMag P + 1))`. `theorem_scaled_copies_enumeration` holds for any fixed full-dimensional pattern $Q \subset \mathbb{R}^d$: when $Q$ is homothetic to a rational pattern $Q_0 \subset \mathbb{Q}^d$ it delegates to the certified `Pattern1D` / `PatternSetup` enumerator on $Q_0$, and otherwise no scaled copy of $Q$ exists in $\mathbb{Z}^d$ so the constant-time empty enumerator halts immediately with `[]`. Running times are certified with explicit integer-root bounds `Ctime * (P.length * intRoot d P.length + 1)` (where `intRoot d n = ⌊n^(1/d)⌋ ≤ n^(1/d)`, matching $O_Q(n^{1+1/d})$) and space bounds `Cspace * (P.length + 1)` words of peak memory frontier.
