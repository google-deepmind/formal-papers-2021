# Minimal Presentation of `PSL(2, ℤ)` Using Continuant Matrices with Integer Coefficients

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Minimal Presentation of $PSL(2,\mathbb{Z})$ Using Continuant Matrices with Integer Coefficients*
- **Author(s)**: Christian H. A. Streib
- **Copyright**: Copyright © 2021 Christian H. A. Streib (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01274 (`arXiv:2104.01274v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled sections of `arXiv:2104.01274v1` (`Paper.tex` together with
its `\input`ed files `Abstract.tex`, `00_Introduction.tex`, `01_Continuants.tex`,
`03_Continuedfractions.tex`, `04_Presentation.tex`, `06_Minimality.tex`, and `07_Conjugacy.tex`;
the un-`\input`ed draft files `99_Appendix.tex` and `99_AppendixB.tex` are excluded from the
compiled source).

All theorems, lemmas, corollaries, and worked examples are proved in Lean 4 under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) on Mathlib's `Matrix`, `SpecialLinearGroup`
(`SL(2, R)`), `ProjectiveSpecialLinearGroup` (`PSL(2, R)`, with `2 × 2` helpers from `TauCeti`),
`ModularGroup`, and `GenContFract`, with all declarations isolated inside
`namespace Papers.arxiv_2104_01274`.

Six statement discrepancies identified in `arXiv:2104.01274v1`—most notably the conjugacy
`M(3, …, 3) ~ M(-3, …, -3)` for all `n ≥ 2` (affecting Theorem 5.10(i), Lemma 5.12(iv), and
Corollary 5.13) and the length-1 reductions `M(2, 3) ~ M(-4)` and `M(-2, -3) ~ M(4)` (affecting
Lemma 5.12(iv) and Corollary 5.13)—are documented with compiling counterexamples and sharp repaired
theorems in [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Source section (`arXiv:2104.01274v1`) | Lean module | Main results |
| :--- | :--- | :--- |
| §2.1–2.2 (`01_Continuants.tex`) | `Continuants.lean` | Elementary & list continuant matrices `M(c)` in `Matrix`, `SL(2, R)`, `PSL(2, R)`; quiddity cycles (``); basic identities (``); cyclic invariance (``); surgery & inverse surgery (``, ``). |
| §2.3 (`03_Continuedfractions.tex`) | `ContinuedFractions.lean` | Even-length standard continued fraction bijection (``); negative continued fractions & Hirzebruch–Jung formula (``, ``); negative Euclidean algorithm (``, repaired for `0 < c`). |
| §3 (`04_Presentation.tex`) | `Presentation.lean` | Ceiling lemma (``); existence & uniqueness of NCF continuant presentations `M(q₁, …, qₖ, m, 0)` in `PSL(2, ℤ)` (``); sharp positivity criteria; Examples 3.3–3.4; positive-entry corollaries (``). |
| Supporting engine | `WordNormalForm.lean` | Reduced & cyclically reduced `{S, P}` word normal forms for `PSL(2, ℤ) ≅ C₂ * C₃` and master conjugacy invariant `conjClassSP` (`isConj_iff_conjClassSP_equiv`). |
| §4.1–4.3 (`06_Minimality.tex`) | `MinimalityPowers.lean` | Example 4.1 (``); powers of `M(±2)` (Lemma 4.2, ``); extended surgeries (``); surgery normalization & completeness (``, ``); `(±2, ±3, …, ±3, ±2)` reductions (``); length-non-increasing canonical reduction and endpoint shifting. |
| Supporting engine | `StrongPureWord.lean` | Run-length encoding on `P`-syllables (`rle`, cyclic rotation invariance) and continuant injectivity on strongly pure sequences (`eq_of_isStrongPureSeq_of_continuant_eq`). |
| §4.4 (`06_Minimality.tex`) | `Minimality.lean` | Existence & uniqueness of canonical minimal presentations (``); complete minimality criteria & interior `±2`-flip equivalence (``); confluence identities; Example 4.10(a)–(e). |
| §5.1 (`07_Conjugacy.tex`) | `LengthTwoSyllables.lean` | Proper & pure sequences/matrices (``); Example 5.2; complete `{S, P}` conjugacy table for lengths 1 and 2; length-2-to-length-1 conjugacy characterization. |
| Supporting engine | `ProperSyllables.lean` | Exact cyclic `P`-syllable classification for pure sequences (`isConj_continuant_iff_of_isPureSeq`), including `M(3, …, 3) ~ M(-3, …, -3)`, and syllable lower bounds separating pure length `≥ 3` from lengths `1` and `2`. |
| §5.5 (`07_Conjugacy.tex`) | `LengthTwoConjugacy.lean` | Conjugacy-class minimality (`IsMinimalForConjClass`); Lemma 5.12 (``), sharp repaired Lemma 5.12(iv) and Corollary 5.13 with counterexamples; Example 5.14(a)–(d) (``). |
| §5.2–5.4 (`07_Conjugacy.tex`) | `Conjugacy.lean` | Cyclic conjugation (``, ``); non-proper reduction (``, ``); Example 5.7(a)–(e) (``); conjugacy-class minimality of proper presentations (``, ``); sharp repaired Theorem 5.10(i)–(iii) with counterexample; Example 5.11. |
| Umbrella entry point | `../arxiv-2104.01274.lean` | Re-exports all modules of `Papers.arxiv_2104_01274`. |

## Formalization Notes

The items below record statement discrepancies identified in the compiled LaTeX source of
Christian H. A. Streib, *Minimal Presentation of $PSL(2,\mathbb{Z})$ Using Continuant Matrices
with Integer Coefficients* (`arXiv:2104.01274v1`). Each entry cites the exact compiled location,
provides a compiling Lean 4 counterexample on the paper's canonical objects (`ℚ`, `ℤ`, `SL(2, ℤ)`,
`PSL(2, ℤ)`), and points to the sharp repaired theorem proved in this formalization.

All declarations below reside in `namespace Papers.arxiv_2104_01274`.

---

### 1. Initial Coefficient of Even-Length Standard Continued Fractions (`01_ordner/03_Continuedfractions.tex`, line 10)

- **Source statement (`arXiv:2104.01274v1`)**: In the discussion of Theorem 2.9 (``),
  after noting that an even-length standard continued fraction $q = [a_1, \dots, a_{2m}]$ satisfies
  $q \in (a_1, a_1 + 1]$, the text writes $a_1 = \lfloor q \rfloor$.
- **Discrepancy**: Because the interval $(a_1, a_1 + 1]$ is half-open on the left and closed on the
  right, every integer $q \in \mathbb{Z}$ satisfies $q = a_1 + 1$, giving
  $a_1 = \lceil q \rceil - 1 = q - 1$ rather than $\lfloor q \rfloor = q$.
- **Lean counterexample**: `Rat.head_evenContFract_int_ne_floor`
  (`Papers/arxiv_2104_01274/ContinuedFractions.lean`).
- **Sharp repaired theorem**: `Rat.head_eq_ceil_sub_one_of_isEvenContFractSeq`
  (`a₁ = ⌈q⌉ - 1` for all `q : ℚ`).

---

### 2. Sign Hypothesis in the Negative Euclidean Algorithm (`01_ordner/03_Continuedfractions.tex`, line 33)

- **Source statement (`arXiv:2104.01274v1`)**: Lemma 2.11 (``) states that for
  coprime integers $a$ and $c \neq 0$, there exist unique $q_1, \dots, q_k$ and
  $r_1, \dots, r_{k-1}$ with $q_2, \dots, q_k \ge 2$ and $0 < r_i < r_{i-1}$ for
  $1 \le i \le k - 1$ (setting $r_0 = c$) satisfying the negative Euclidean equations.
- **Discrepancy**: The strict chain condition $0 < r_1 < r_0 = c$ requires $0 < c$ whenever
  $k \ge 2$, and for $k = 1$ the equation $a = q_1 c$ fails whenever $c \le -2$ and
  $\gcd(a, c) = 1$. For instance, $a = 1$ and $c = -2$ are coprime with $c \neq 0$, yet admit no
  negative Euclidean chain.
- **Lean counterexample**: `Rat.not_exists_isNegEuclidChain_one_neg_two` and
  `Rat.not_exists_isNegEuclidChain_of_le_neg_two`
  (`Papers/arxiv_2104_01274/ContinuedFractions.lean`).
- **Sharp repaired theorem**: `Rat.existsUnique_isNegEuclidChain_of_isCoprime` (assuming `0 < c`).

---

### 3. Positivity Criterion for `(q₁, …, qₖ, m + 1, 1, 1)` (`01_ordner/04_Presentation.tex`, line 38)

- **Source statement (`arXiv:2104.01274v1`)**: The closing remark of Theorem 3.2
  (``) states that all coefficients in $(q_1, \dots, q_k, m + 1, 1, 1)$ (where
  $m = \lceil d / c \rceil$ for $c \neq 0$) are positive if and only if $\lceil d / c \rceil > 0$
  and $\lceil a / c \rceil > 0$, i.e., if and only if all non-zero entries of $A$ have the same
  sign.
- **Discrepancy**: Since the sequence contains $m + 1$ rather than $m$, positivity of all entries
  requires $0 \le \lceil d / c \rceil$ (equivalently $-1 < d / c$) rather than
  $0 < \lceil d / c \rceil$. For $A = \begin{pmatrix} 3 & -2 \\ 2 & -1 \end{pmatrix} \in SL(2, \mathbb{Z})$,
  the presentation sequence is $(2, 2, 1, 1, 1)$ with all coefficients strictly positive, whereas
  $\lceil -1 / 2 \rceil = 0$ and the entries of $\pm A$ have mixed signs.
- **Lean counterexample**: `Matrix.ProjectiveSpecialLinearGroup.pos_firstSeq_counterexample`
  (`Papers/arxiv_2104_01274/Presentation.lean`).
- **Sharp repaired theorems**: `Matrix.ProjectiveSpecialLinearGroup.forall_pos_firstSeq_iff` and
  `Matrix.ProjectiveSpecialLinearGroup.forall_pos_firstSeq_iff_ceil`.

---

### 4. Sign-Flip Conjugacy Between `(3, …, 3)` and `(-3, …, -3)` for Pure Presentations of Length `n ≥ 3` (`01_ordner/07_Conjugacy.tex`, line 294)

- **Source statement (`arXiv:2104.01274v1`)**: Theorem 5.10(i) states that if $A \in PSL(2, \mathbb{Z})$
  is proper and $M(a_1, \dots, a_n)$ ($n \ge 3$) is a pure presentation of $A$, then
  $M(a_1, \dots, a_n)$ and its cyclic permutations are all pure minimal presentations of matrices
  in the conjugacy class of $A$.
- **Discrepancy**: For $B = \begin{pmatrix} -1 & 1 \\ 1 & -2 \end{pmatrix} \in SL(2, \mathbb{Z})$,
  one has $B M(3) B^{-1} = -M(-3)$ in $SL(2, \mathbb{Z})$, hence $B M(3)^n B^{-1} = M(-3)^n$ in
  $PSL(2, \mathbb{Z})$ for every $n \ge 1$. For every $n \ge 3$, both $(3, \dots, 3)$ and
  $(-3, \dots, -3)$ ($n$ entries) are pure minimal presentations representing conjugate elements of
  $PSL(2, \mathbb{Z})$, yet they are not cyclic permutations of each other.
- **Lean counterexample**:
  `Matrix.ProjectiveSpecialLinearGroup.counterexample_pure_conj_replicate_three`
  (`Papers/arxiv_2104_01274/Conjugacy.lean`).
- **Sharp repaired theorems**:
  `Matrix.ProjectiveSpecialLinearGroup.theorem_conj_pure_classification` (showing that the pure
  presentations in the conjugacy class are precisely the cyclic permutations of $a$, together with
  the negated constant sequence when $a = (3, \dots, 3)$ or $(-3, \dots, -3)$) and
  `Matrix.ProjectiveSpecialLinearGroup.theorem_conj_pure_unique_of_ne_replicate_three`.

---

### 5. Length-Two Conjugacy-Class Minimality and Uniqueness (`01_ordner/07_Conjugacy.tex`, lines 327 and 361)

- **Source statements (`arXiv:2104.01274v1`)**: Lemma 5.12(iv) (``) and Corollary
  5.13 state that:
  1. a length-2 presentation $M(a_1, a_2)$ is minimal (for its conjugacy class) if and only if
     $|a_1| \neq 1$ and $|a_2| \neq 1$; and
  2. for $|a_1|, |a_2| > 2$ (and generally whenever entries equal to $-2$ are disallowed), the
     length-2 minimal presentation is unique up to switching the two entries.
- **Discrepancies**:
  1. The four pairs $(2, 3)$, $(3, 2)$, $(-2, -3)$, and $(-3, -2)$ contain no entry of absolute
     value $1$, yet reduce to length $1$ under conjugation in $PSL(2, \mathbb{Z})$:
     $M(2, 3) \sim M(-4)$ and $M(-2, -3) \sim M(4)$ (via Lemma 5.12(ii) and (iii), since
     $M(3, 2) \sim M(-2, 1) \sim M(-4)$).
  2. The pair $(3, 3)$ satisfies $|a_1|, |a_2| > 2$ and contains no $\pm 2$, yet $M(3, 3)$ and
     $M(-3, -3)$ are conjugate in $PSL(2, \mathbb{Z})$ via
     $B = \begin{pmatrix} -1 & 1 \\ 1 & -2 \end{pmatrix}$ without being swaps of each other.
- **Lean counterexamples**:
  `Matrix.ProjectiveSpecialLinearGroup.counterexample_dimtwo_two_three`,
  `Matrix.ProjectiveSpecialLinearGroup.counterexample_dimtwo_neg_two_neg_three`, and
  `Matrix.ProjectiveSpecialLinearGroup.counterexample_dimtwo_three_three`
  (`Papers/arxiv_2104_01274/LengthTwoConjugacy.lean`).
- **Sharp repaired theorems**:
  `Matrix.ProjectiveSpecialLinearGroup.isMinimalForConjClass_pair_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.isConj_continuant_pair_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.isConj_continuant_pair_gt_two_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.isConj_continuant_pair_three_three_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.isConj_pair_unique_of_ne_two`, and
  `Matrix.ProjectiveSpecialLinearGroup.isConj_pair_unique_of_ne_neg_two`.

---

### 6. Sign Typo in Worked Example 5.7(d) (`01_ordner/07_Conjugacy.tex`, line 163)

- **Source statement (`arXiv:2104.01274v1`)**: Example 5.7(d) (``) applies
  operation `(eqn:powertwo)` with $k = 1$ to $M(3, -2, 4, -3, -3, -3, -5)$ and writes the
  resulting presentation as $M(4, 2, 5, -3, -3, -3, 5)$.
- **Discrepancy**: Replacing the subsequence $(3, -2, 4)$ by $(4, 2, 5)$ leaves the remaining
  entries unchanged, yielding $M(4, 2, 5, -3, -3, -3, -5)$ with final entry $-5$ rather than $5$;
  in $PSL(2, \mathbb{Z})$, $M(3, -2, 4, -3, -3, -3, -5) \neq M(4, 2, 5, -3, -3, -3, 5)$.
- **Lean verification**: `Matrix.ProjectiveSpecialLinearGroup.example_dimhigh_d`
  (`Papers/arxiv_2104_01274/Conjugacy.lean`).
