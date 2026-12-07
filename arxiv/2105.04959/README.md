# Sumsets and Fixed Points of Substitutions (`arXiv:2105.04959v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **F. Michel Dekking**, *Sumsets and fixed points of substitutions*, `arXiv:2105.04959v1` (`arXiv:2105.04959`).

## Formalization Notes

The notes below record four minor boundary, indexing, and typographic discrepancies encountered while formalizing F. Michel Dekking, *Sumsets and fixed points of substitutions*, `arXiv:2105.04959v1` (`arXiv:2105.04959`, `Sumsets-fixed-points.tex`). Each item is accompanied by a verified counterexample witness and a sharp amended statement on canonical carriers in `namespace Papers.arxiv_2105_04959`.

### 1. Boundary value `0` in `B + B` for the Thue–Morse sequence (Section 4, Theorem 3, ``)

- **Source location**: `Sumsets-fixed-points.tex`, lines 537–542 (`arXiv:2105.04959v1`).
- **Source statement**: With `t = t_0 t_1 \dots = 01101001\dots` indexed from `0`, `A` the set of `0`-positions of `t`, and `B` the set of `1`-positions of `t`, line 540 states
  $$B + B = \mathbb{N}_0 \setminus \{2^{2n+1} - 1,\; n \ge 0\}.$$
- **Note**: Under the Section 4 convention `\mathbb{N}_0 = \{0, 1, 2, \dots\}`, `0` belongs to `\mathbb{N}_0 \setminus \{2^{2n+1} - 1 : n \ge 0\}` because `2^{2n+1} - 1 \ge 1` for all `n \ge 0`. However, since `t_0 = 0`, every `b \in B` satisfies `b \ge 1`, so every element of `B + B` is at least `2` and `0 \notin B + B`. Equivalently, in the diagonal decomposition on line 556 (`d(2^{2n}) \in \{a, d\}^*`), for `n = 0` one has `d(1) = a`, which contains `a = (0, 0)` (giving `0 \in A + A`) and does not contain `d = (1, 1)` (whereas `d(2^{2n})` contains both `a` and `d` for every `n \ge 1`). Note that Theorem 2 of Rajasekaran, Shallit, and Smith (*Theor. Comput. Systems* 64 (2020), 542–567, cited on line 125) likewise excludes `0` from `B + B`.
- **Counterexample and amended theorem**:
  - Disproof of the literal display: `Papers.arxiv_2105_04959.th_TM_BB_unrepaired_false` in `Papers/arxiv_2105_04959/ThueMorse.lean`.
  - Adjusted formulation: `Papers.arxiv_2105_04959.th_TM_BB` proves
    `thueMorseB + thueMorseB = Set.univ \ ({0} ∪ {k : ℕ | ∃ n : ℕ, k = 2 ^ (2 * n + 1) - 1})`.

### 2. Upper-diagonal index convention on `d^+_i` in the proof of Theorem 3 (Section 4)

- **Source location**: `Sumsets-fixed-points.tex`, lines 577 and 609–621 (`arXiv:2105.04959v1`).
- **Source step**: Line 577 indexes the upper diagonals `d^+_1, \dots, d^+_{2^n - 1}` of a `2^n \times 2^n` block `\tau^n(s)` starting from the main diagonal (so `d^+_i` has length `2^n - i`; e.g., at `n = 3`, `\tau^3(a)` has red upper diagonals `d^+_6` and `d^+_7` of lengths `2` and `1`). In the inductive invariant for `n \ge 4` on line 615, property 3) writes `i \in \{2^N, N \ge 2\}` for both `d_i` and `d^+_i`.
- **Indexing discrepancy**: Because `d^+_i` is indexed outward from the main diagonal rather than inward from the upper-right corner, the upper diagonals of power-of-two length `2^N` (`2 \le N < n`) satisfy `2^n - i = 2^N`, i.e., `i = 2^n - 2^N`. At `n = 4`, the cases `N = 2` (`16 - 4 = 12 \in \{11, \dots, 15\}`) and `N = 3` (`16 - 8 = 8 = 2^3`) agree with `\{2^4 - 5, \dots, 2^4 - 1\} \cup \{2^N : N \ge 2\}`, whereas at `n = 5` (`2^5 = 32`) the upper diagonal `d^+_{24}` of `\tau^5(a)` has length `32 - 24 = 8 = 2^3` and contains no symbol `a`, even though `24 \notin \{27, \dots, 31\} \cup \{2^N : N \ge 2\}`.
- **Counterexample and repaired invariant**:
  - Witness at `n = 5, i = 24`: `Papers.arxiv_2105_04959.not_symA_mem_tauBlockUpperDiag_five_24` in `Papers/arxiv_2105_04959/ThueMorse.lean`.
  - Sharp inductive invariant for all `n \ge 4`: `Papers.arxiv_2105_04959.tauBlockUpperDiag_meets_target` (with `2^n - i \notin \{1, 2, 3, 4, 5\}` and `\neg \exists N \ge 2,\; 2^n - i = 2^N`).

### 3. Boundary value `1` in `A + A` for the von Neumann word (Section 5, Theorem 4, ``)

- **Source location**: `Sumsets-fixed-points.tex`, lines 697–701 (`arXiv:2105.04959v1`).
- **Source statement**: For the 1-indexed von Neumann word `u = 1101100110110\dots` with `0`-position set `A = \{3, 6, 7, 10, 13, \dots\}` and `1`-position set `B = \{1, 2, 4, 5, 8, 9, \dots\}`, lines 699–700 state
  $$A + A = \mathbb{N} \setminus \{2, 3, 4, 5, 7, 8, 11, 15\}, \qquad B + B = \mathbb{N} \setminus \{1\}.$$
- **Note**: Throughout the paper, `\mathbb{N}` denotes `\{1, 2, 3, \dots\}` (contrasted with `\mathbb{N}_0 = \{0, 1, 2, \dots\}` in Section 4, and used in Section 3 line 279 `A + A = \mathbb{N} \setminus \{1, 3\}` as well as on line 700 `B + B = \mathbb{N} \setminus \{1\}`). Since every element of `A` is at least `3` (`\min(A + A) = 6`), `1 \notin A + A`, whereas `1 \in \mathbb{N} \setminus \{2, 3, 4, 5, 7, 8, 11, 15\}` (applying Theorem 1 restricts directly to `n \ge 2`, leaving `1` unlisted among the excluded positive integers).
- **Counterexample and amended theorem**:
  - Disproof of the literal display on `\{n : \mathbb{N} \mid 1 \le n\}`: `Papers.arxiv_2105_04959.th_vN_AA_unrepaired_false` in `Papers/arxiv_2105_04959/VonNeumann.lean`.
  - Adjusted formulation: `Papers.arxiv_2105_04959.th_vN_AA` proves
    `vonNeumannA + vonNeumannA = {n : ℕ | 1 ≤ n} \ {1, 2, 3, 4, 5, 7, 8, 11, 15}`
    (and `Papers.arxiv_2105_04959.th_vN_AA_ge_two` gives the equivalent `{n : ℕ | 2 ≤ n} \ {2, 3, 4, 5, 7, 8, 11, 15}` formulation).

### 4. Typographic listing of `6 ∈ B` in Theorem 3 (Section 4, ``)

- **Source location**: `Sumsets-fixed-points.tex`, line 538 (`arXiv:2105.04959v1`).
- **Source statement**: Line 538 writes `A = 0, 3, 5, 6, 9, 10, \dots` for the `0`-positions and `B = 1, 2, 4, 6, 7, 8, \dots` for the `1`-positions of `t = 01101001\dots` (in contrast to Section 4's opening on line 342, which lists `B = 1, 2, 4, 7, \dots`).
- **Note**: Because `t_6 = 0` (`6 = 3 \cdot 2` has even binary digit sum `2`), the index `6` belongs to `A` rather than `B`.
- **Counterexample and canonical statement**:
  - Formal witness: `Papers.arxiv_2105_04959.six_mem_thueMorseA_notMem_thueMorseB` in `Papers/arxiv_2105_04959/ThueMorse.lean` proves `6 ∈ thueMorseA ∧ 6 ∉ thueMorseB`.
  - Using the true `0`- and `1`-position fibers `thueMorseA` and `thueMorseB` of `TauCeti.thueMorse`, `th_TM_AA`, `th_TM_BB`, `th_TM_AB`, and `th_TM` formalize the exact sumsets of `A` and `B`.

## Source & Attribution

- **Title**: *Sumsets and fixed points of substitutions*
- **Author(s)**: F. Michel Dekking
- **Copyright**: Copyright © 2022 F. Michel Dekking (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.04959 (`arXiv:2105.04959v1` / `arXiv:2105.04959`); DOI: https://doi.org/10.1090/bproc/132; *Proceedings of the American Mathematical Society, Series B* 9 (2022), 443–451
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, example, lemma, proposition, theorem, remark, and diagram-based case analysis in `arXiv:2105.04959v1` (Sections 1–6) is formalized inside `namespace Papers.arxiv_2105_04959` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conditional hypotheses.

Four minor boundary, indexing, and typographic discrepancies in `arXiv:2105.04959v1` (`0 ∉ B + B` in Section 4 Theorem 3 line 540, `6 ∉ B` vs line 538 `B = 1, 2, 4, 6, 7, 8, ...`, the upper-diagonal length convention `2^n - i = 2^N` on line 615, and `1 ∉ A + A` under `\mathbb{N} = \{1, 2, \dots\}` in Section 5 Theorem 4 line 699) are documented with formal counterexample witnesses and adjusted formulations in `## Formalization Notes`.

## Shared Foundations Used

- `PaperLib.Combinatorics.Words.Morphic` (imported via `WordSubstitution`): canonical word morphisms `WordMorphism α`, finite expansion `WordMorphism.expand`, composition powers `WordMorphism.pow`, letter iterates `WordMorphism.iterWord`, prolongability `WordMorphism.IsProlongable`, infinite fixed points `WordMorphism.fixedPoint`, `WordMorphism.ofUniformMorphism`, `WordMorphism.fibonacci`, and `InfiniteWord.IsMorphic`.
- `PaperLib.Combinatorics.Words.WordSubstitution`: length and iterate semigroup laws on `WordMorphism`, block-offset index decompositions `WordMorphism.blockOffset`, non-erasing prolongability and positive-power invariance, fixed-point self-similarity and factor closure/reduction, 0-based and 1-based letter-position fibers (`List.fiberPos₀`, `List.fiberPos₁`), and 2D antidiagonal words (`List.diagWord₀`, `List.diagWord₁`).
- `PaperLib.Combinatorics.Words.FibonacciBeatty` and `PaperLib.NumberTheory.Beatty.Basic`: discrepancy bounds and exact correspondence between `List.fibonacciWord` and the complementary golden-ratio Beatty sequences `Beatty.natSeq Real.goldenRatio` and `Beatty.natSeq (Real.goldenRatio ^ 2)`.
- `PaperLib.Computability.AutomaticSequence.ThueMorse`: canonical 0-indexed Thue–Morse sequence `TauCeti.thueMorse` and uniform morphism `TauCeti.thueMorseMorphism`.

## Module Structure & Main Results

| Module | Source Section | Key Formalized Results (`namespace Papers.arxiv_2105_04959`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2105_04959/GeneralProduct.lean` | Section 2 (``) | `prodArray`, `directProdGrid`, `directProdIter`, `fibProdGrid` (`2×2`–`1×1` example on `WordMorphism.fibonacci`), `th_diag` (``), `th_diag_remark_BB`, `th_diag_remark_AB`, `th_diag_of_isProlongable` |
| `Papers/arxiv_2105_04959/Fibonacci.lean` | Section 3 (``) | `fibonacci_fixedPoint_eq`, `fibBeattyA_eq_fiberPos₁`, `fibBeattyB_eq_fiberPos₁`, finite 2D iterates `φ^2..φ^4`, initial diagonals `d_2..d_6`, left-border `φ^3` block crossing, `th_fib_sumset` (`A + A = {n ≥ 1} \ {1, 3}`), `fib_sumset_remark` (`a ∈ {1, 3, 4}`) |
| `Papers/arxiv_2105_04959/ThueMorse.lean` | Section 4 (``) | `thueMorseSubst_eq_ofUniformMorphism`, `thueMorseSubst_fixedPoint_eq` (`= TauCeti.thueMorse`), `six_mem_thueMorseA_notMem_thueMorseB`, `thueMorseProdGrid` (`τ`), `prop_diag` (``: `d_{2n} = σ(d_n)` and `d_{2n+1} = β(d_{2n+2})`), 12-pair propagation & `d_4` witness, `τ^n` square induction (`n ≥ 4`), `th_TM_AA`, `th_TM_BB` (+ `th_TM_BB_unrepaired_false`), `th_TM_AB`, `th_TM` (``) |
| `Papers/arxiv_2105_04959/VonNeumann.lean` | Section 5 (``) | `vonNeumannSubst`, `vonNeumannProdGrid` (`ψ`), `lem_words` (``: `010, 111, 101101 ∉ L_ν`), `lem_wordscases` (``), `vonNeumann_prefixTree_cases` (Figure 4), 15-column left-border crossing (Figures 5–6), `th_vN_AA` (+ `th_vN_AA_unrepaired_false`), `th_vN_BB`, `th_vN` (``) |
| `Papers/arxiv_2105_04959/SumOfSquares.lean` | Section 6 (``) | `morphicSeq` (`isMorphic_morphicSeq`, sumset-diagonal bridges), Cobham's morphism `sqSubst` (`0 ↦ 01, 1 ↦ 221, 2 ↦ 2`) & coding `sqCoding`, non-primitivity `not_primitive_sqSubst`, polynomial length `n^2 + 1`, `sqMorphic_fiberPos₀_true` (`{n^2 | n ≥ 1}`), `isMorphic_sqMorphic`, `sqProdGrid` (`μ`), Figure 7 `μ^4(00)` (`17×17`), `sumOfTwoSquares_eq_diagWord₀` |
| `Papers/arxiv_2105_04959.lean` | Umbrella | Re-exports all five section modules |
