# Non-Archimedean Second Main Theorem Sharing Small Functions (`arXiv:2111.08917v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Non-Archimedean second main theorem sharing small functions* (`arXiv:2111.08917v2`) by Ta Thi Hoai An and Nguyen Viet Phuong.

## Formalization Notes

Source: Ta Thi Hoai An and Nguyen Viet Phuong, *Non-Archimedean second main theorem sharing small functions*, `arXiv:2111.08917v2` (`main.tex`).

Two hypotheses omitted in the compiled source statements are made explicit in the formalization so that all formalized results hold unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); each omission is accompanied by a compiling counterexample on genuine complete algebraically closed non-Archimedean fields in `Papers/arxiv_2111_08917/Counterexamples.lean`.

### 1. Characteristic-Zero Requirement (Theorem 5, Lemmas 2–4, Theorems 1–3, Corollary 1)

- **Source location**: `main.tex`, Section 1 (line 82) and Section 2 (line 116) state: *"Let $\mathbf{K}$ be an algebraically closed field of arbitrary characteristic, complete with respect to a non-Archimedean absolute value $|.|.$"* No characteristic hypothesis appears in Theorem 5 (lines 151–152), Lemma 2 (lines 161–162), Theorem 1 (lines 92–94), Lemma 3 (lines 291–295), Theorem 2 (lines 97–100), Lemma 4 (lines 416–419), Theorem 3 (lines 103–106), or Corollary 1 (lines 110–111).
- **Note**: In positive characteristic, Frobenius powers $z \mapsto z^{p^m}$ have identically vanishing derivative while raising zero and pole multiplicities to powers of $p$, so neither the Second Fundamental Theorem (Theorem 5) nor the downstream small-function results extend without a characteristic-zero hypothesis. Specifically, over the characteristic-$2$ complete algebraically closed ultrametric field `K₂ := RatFunc.InftyComplex (ZMod 2)` using five distinct roots $c_1, \dots, c_5 \in \mathbb{F}_8 \subset K_2$ of $X^8 - X$:
  1. For $g(z) = z^8$ and $a_j = c_j$, $g - c_j = (z - c_j)^8$ has a single zero of multiplicity $8$ at $c_j$, so $\sum_{j=1}^5 \overline{N}(r, 1/(g - c_j)) = 5 \log r + O(1)$ while $T(r, g) = 8 \log r$ ($r \ge 1$), violating both $(5 - 2) T(r, g) \le 5 \log r - \log r + O(1)$ (Theorem 5) and $2 T(r, g) \le 5 \log r + S(r, g)$ (Lemma 2, Theorem 1).
  2. Taking $f(z) = z$ and $g(z) = z^8$ gives $f \neq g$ with identical reduced target zero sets $\overline{E}(c_j, \infty, f) = \overline{E}(c_j, \infty, g)$ (and $\overline{E}(c_j, k_j, f) = \overline{E}(c_j, k_j, g)$ for $k_j = \infty$) for all $j = 1, \dots, 5$, disproving Corollary 1, Theorem 2, Theorem 3, and Lemma 3 (with $I = \{1, 2, 3, 4\}$).
  3. Taking $g_4(z) = z^4$, $a_j = c_j^4$, and $k = 3$ gives $\sum_{j=1}^5 \overline{N}_{(4}(r, 1/(g_4 - c_j^4)) = 5 \log r + O(1) > 4 \log r = \frac{3 \cdot 5}{5 \cdot 3} T(r, g_4)$, disproving Lemma 4.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2111_08917.counterexample_char2_second_fundamental_theorem`
  - `Papers.arxiv_2111_08917.counterexample_char2_lemma1`
  - `Papers.arxiv_2111_08917.counterexample_char2_theorem1`
  - `Papers.arxiv_2111_08917.counterexample_char2_lemma2`
  - `Papers.arxiv_2111_08917.counterexample_char2_theorem2`
  - `Papers.arxiv_2111_08917.counterexample_char2_theorem3`
  - `Papers.arxiv_2111_08917.counterexample_char2_corollary1`
  - `Papers.arxiv_2111_08917.counterexample_char2_lemma3`
- **Formalization**: Every theorem from Section 2 (Theorem 5) onward includes `[CharZero K]`.

### 2. Lower Bound $q \ge 5$ in Lemma 4

- **Source location**: `main.tex`, Section 5, Lemma 4 (lines 416–419) states: *"Let $f$ be a nonconstant meromorphic function on $\mathbf{K}.$ Let $a_1,\dots,a_q$ be $q$ distinct small functions with respect to $f.$ Let $k$ be a positive integer or $+\infty.$ Then $\sum_{i=1}^q\overline{N}_{(k+1}(r,\frac{1}{f-a_i})\leq \frac{3q}{5k}T(r,f)+S(r,f).$"*
- **Note**: The proof (line 431) applies Theorem 1, which requires $q \ge 5$. When $q < 5$, the inequality fails even in characteristic zero: over `PadicComplex 2` ($\mathbb{C}_2$), take $q = 1$, $k = 2$, $f(z) = z^3$, and $a_1 = 0$. Then $T(r, f) = 3 \log r$ and $\overline{N}_{(3}(r, 1/f) = \log r$ for $r \ge 1$, whereas $\frac{3 \cdot 1}{5 \cdot 2} T(r, f) = \frac{9}{10} \log r$, leaving a positive gap $\frac{1}{10} \log r \not\le S(r, f)$.
- **Counterexample in Lean**: `Papers.arxiv_2111_08917.counterexample_lemma3_small_q`.
- **Formalization**: `Papers.arxiv_2111_08917.lemma3` includes the explicit hypothesis `5 ≤ q`.

## Source & Attribution

- **Title**: *Non-Archimedean second main theorem sharing small functions*
- **Author(s)**: Ta Thi Hoai An, Nguyen Viet Phuong
- **Copyright**: Copyright © 2021 Ta Thi Hoai An, Nguyen Viet Phuong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.08917 (`arXiv:2111.08917v2`, submitted 2021-11-17, updated 2021-12-25); arXiv math.CV, math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, and corollaries from Sections 1–5 of `main.tex` are formalized inside `namespace Papers.arxiv_2111_08917` on top of the reusable `NonarchimedeanNevanlinna` framework (`PaperLib.Analysis.NonarchimedeanNevanlinna.*`), and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

Two omitted hypotheses discovered during formalization (`[CharZero K]` from Theorem 5 onward, and `5 ≤ q` in Lemma 4) are made explicit in the Lean statements and witnessed by formal counterexamples; see `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers.arxiv_2111_08917`)

- `Papers/arxiv_2111_08917/Preliminaries.lean`: Section 2 Logarithmic Derivative Lemma (`logarithmic_derivative_lemma`, Lemma 1), First Main Theorem (`first_main_theorem_paper`, Theorem 4), constant-target Second Fundamental Theorem (`second_fundamental_theorem`, `second_fundamental_theorem_withTop`, Theorem 5), and Möbius target normalization (`mobiusTarget`, `mobiusFun`) with characteristic and valence invariance.
- `Papers/arxiv_2111_08917/DeterminantAuxiliary.lean`: Section 3 auxiliary 3×3 determinant `smtDet` (3.1), logarithmic-derivative factorization (`smtDet_eq_factor`, (3.2)), row reduction (`smtDet_row_reduce`, (3.7)), and nonvanishing (`smtDet_ne_zero`).
- `Papers/arxiv_2111_08917/SecondMainTheoremSmall.lean`: Section 3 five-small-function bound (`lemma1`, Lemma 2) and general `q ≥ 5` small-function Second Main Theorem (`theorem1`, Theorem 1).
- `Papers/arxiv_2111_08917/UniquenessGeneral.lean`: Section 4 auxiliary function (`lm2T`, `lm2Q`), four-subset sharing bound (`lemma2`, Lemma 3), combined sharing inequality (`sharing_reducedValence_bound`), and general-truncation uniqueness theorem (`theorem2`, Theorem 2).
- `Papers/arxiv_2111_08917/UniquenessUniform.lean`: Section 5 high-multiplicity counting bound (`lemma3`, Lemma 4), uniform-truncation uniqueness theorem (`theorem3`, Theorem 3), five-small-function uniqueness corollary (`corollary1`, Corollary 1), and non-vacuity witnesses over `ℂ_[2]` (`PadicComplex 2`).
- `Papers/arxiv_2111_08917/Counterexamples.lean`: formal disproofs over `RatFunc.InftyComplex (ZMod 2)` and `PadicComplex 2` for the omitted hypotheses documented in `## Formalization Notes`.

### Supporting Foundation (`PaperLib.Analysis.NonarchimedeanNevanlinna`)

- `PaperLib/Analysis/NonarchimedeanNevanlinna/Basic.lean`: non-Archimedean meromorphic functions `MeromorphicFun K` (`FractionRing (PowerSeries.IsEntire.subring K)`), Gauss norms, and entire-function order.
- `PaperLib/Analysis/NonarchimedeanNevanlinna/Coprime.lean`: Weierstrass/factorization-based coprime entire quotients for `MeromorphicFun K` and Gauss-norm multiplicativity.
- `PaperLib/Analysis/NonarchimedeanNevanlinna/Order.lean`: local divisor orders `divOrder`, zero/pole orders `zeroOrder`/`poleOrder`, and non-Archimedean valuation properties.
- `PaperLib/Analysis/NonarchimedeanNevanlinna/Derivative.lean`: formal derivatives on `PowerSeries.IsEntire.subring K` and `MeromorphicFun K`, and the non-Archimedean Logarithmic Derivative Lemma.
- `PaperLib/Analysis/NonarchimedeanNevanlinna/Counting.lean`: Jensen/Poisson–Jensen formula, counting/valence functions, weighted valences, and truncated target zero sets `targetZeroSet` and valences.
- `PaperLib/Analysis/NonarchimedeanNevanlinna/Characteristic.lean`: proximity, Nevanlinna characteristic `characteristic`, First Main Theorem, small error terms `IsSmallError`, and small target functions `IsSmallFun`.
- `PaperLib/Analysis/NonarchimedeanNevanlinna/ValueDistribution.lean`: constant-target Second Main Theorem (`second_main_theorem_finite`, `second_main_theorem_withTop`) in characteristic zero.

## Main Paper Theorems

| Source Reference | Lean Declaration | Module |
|---|---|---|
| Section 2, Lemma 1 (LDL) | `Papers.arxiv_2111_08917.logarithmic_derivative_lemma` | `Preliminaries` |
| Section 2, Theorem 4 (FMT) | `Papers.arxiv_2111_08917.first_main_theorem_paper` | `Preliminaries` |
| Section 2, Theorem 5 | `Papers.arxiv_2111_08917.second_fundamental_theorem` | `Preliminaries` |
| Section 3, Lemma 2 | `Papers.arxiv_2111_08917.lemma1` | `SecondMainTheoremSmall` |
| Section 1 & 3, Theorem 1 | `Papers.arxiv_2111_08917.theorem1` | `SecondMainTheoremSmall` |
| Section 4, Lemma 3 | `Papers.arxiv_2111_08917.lemma2` | `UniquenessGeneral` |
| Section 1 & 4, Theorem 2 | `Papers.arxiv_2111_08917.theorem2` | `UniquenessGeneral` |
| Section 5, Lemma 4 | `Papers.arxiv_2111_08917.lemma3` | `UniquenessUniform` |
| Section 1 & 5, Theorem 3 | `Papers.arxiv_2111_08917.theorem3` | `UniquenessUniform` |
| Section 1, Corollary 1 | `Papers.arxiv_2111_08917.corollary1` | `UniquenessUniform` |
