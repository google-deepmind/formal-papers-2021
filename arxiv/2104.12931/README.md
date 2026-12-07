# Formalization of *Some operator inequalities via convexity* (`arXiv:2104.12931v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of *Some operator inequalities via convexity* by Hamid Reza Moradi, Shigeru Furuichi, and Mohammad Sababheh (`arXiv:2104.12931v1`, submitted 2021-04-26).

## Scope

- All definitions, lemmas, propositions, theorems, corollaries, and remarks in `main.tex` are formalized inside `namespace Papers.arxiv_2104_12931` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (bounded operators on complex Hilbert spaces, `C*`-algebra continuous functional calculus, numerical radius, complex matrices with Loewner order, accretive and sectorial matrices, and the Dunford holomorphic functional calculus).
- Every proof is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized theorems or conjectures.
- **Formalization note (Theorem 2.7)**: The unconditioned statement of Theorem 2.7 (`main.tex:428–446`) omits the ordering hypothesis $A \le B$ needed for convexity of $t \mapsto \ln_t x$ (for $B \le A$, the function is concave and both inequalities reverse). Both the counterexample (`theorem_2_7_counterexample`) and the sharp amended statements (`theorem_2_7_of_le` for $A \le B$ and `theorem_2_7_of_ge` for $B \le A$) are formally proved and documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

This document records verified discrepancies in the compiled LaTeX source `main.tex` of *Some operator inequalities via convexity* by Hamid Reza Moradi, Shigeru Furuichi, and Mohammad Sababheh (`arXiv:2104.12931v1`).

### 1. Theorem 2.7 (`main.tex:428–446`, `arXiv:2104.12931v1`) — Missing Order Hypothesis $A \le B$

- **Compiled statement (`main.tex:428–436`)**: For $0 < t \le 1$ and positive operators $A, B \ge 0$ (strictly positive in the definition of $T_t(A \mid B)$ and $S(A \mid B)$ on `main.tex:100–108`), the paper states
  $$2r\left(\frac{B - A + S(A \mid B)}{2} - 2(A \sharp B - A)\right)
    \le (1 - t) S(A \mid B) + t(B - A) - T_t(A \mid B)
    \le 2R\left(\frac{B - A + S(A \mid B)}{2} - 2(A \sharp B - A)\right),$$
  where $r = \min\{t, 1 - t\}$ and $R = \max\{t, 1 - t\}$.
- **Cause**: The proof (`main.tex:437–446`) applies Lemma 1.1 (which requires convexity of $t \mapsto f(t)$) to $f(t) = \ln_t x$ for arbitrary $x > 0$. However, by Lemma 2.1 (`main.tex:394–407`), $t \mapsto \ln_t x$ is convex only for $x \ge 1$ and is **concave** for $0 < x \le 1$. Consequently, the scalar inequality holds as written for $x \ge 1$ and reverses for $0 < x \le 1$, so the operator inequality requires $A \le B$ (equivalently $\mathrm{sp}(A^{-1/2} B A^{-1/2}) \subseteq [1, \infty)$) and reverses when $B \le A$ (equivalently $\mathrm{sp}(A^{-1/2} B A^{-1/2}) \subseteq (0, 1]$).
- **Formal counterexample (under standard Lean axioms)**: `Papers.arxiv_2104_12931.theorem_2_7_counterexample` (`Papers/arxiv_2104_12931/TsallisEntropy.lean`) proves that on any nontrivial complex Hilbert space $E$, taking strictly positive operators $A = 16 \cdot 1$, $B = 1$, and $t = 1/4 \in (0, 1]$ violates both inequalities strictly:
  - $2r \left(\frac{B - A + S(A \mid B)}{2} - 2(A \sharp B - A)\right) = \left(\frac{33}{4} - 16 \log 2\right) \cdot 1$,
  - $(1 - t) S(A \mid B) + t(B - A) - T_t(A \mid B) = \left(\frac{113}{4} - 48 \log 2\right) \cdot 1$,
  - $2R \left(\frac{B - A + S(A \mid B)}{2} - 2(A \sharp B - A)\right) = \left(\frac{99}{4} - 48 \log 2\right) \cdot 1$,
  and numerically $99/4 - 48 \log 2 < 113/4 - 48 \log 2 < 33/4 - 16 \log 2$.
- **Sharp formal repairs**:
  - `Papers.arxiv_2104_12931.theorem_2_7_of_le` proves the stated two-sided inequality under the sharp hypothesis $0 < A \le B$.
  - `Papers.arxiv_2104_12931.theorem_2_7_of_ge` proves the reversed two-sided inequality under $0 < B \le A$.
  - No downstream result in the paper depends on Theorem 2.7 (Theorem 2.8 relies on Proposition 1.1).

## Source & Attribution

- **Title**: *Some Operator Inequalities via Convexity*
- **Author(s)**: Hamid Reza Moradi, Shigeru Furuichi, Mohammad Sababheh
- **Copyright**: Copyright © 2021 Hamid Reza Moradi, Shigeru Furuichi, Mohammad Sababheh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12931 (`arXiv:2104.12931v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2104_12931.lean` — Umbrella module re-exporting all submodules.
- `Papers/arxiv_2104_12931/ConvexityAndMeans.lean` — Section 1 (Introduction): Dragomir's two-sided convexity refinements (Lemma 1.1 and multiplicative log-convex versions), Kubo–Ando operator means and Uhlmann interpolational paths, the Kaur–Singh–Aujla vector-state inequality, Proposition 1.1, and Remark 1.1 (multiplicative refinements of McCarthy's inequalities).
- `Papers/arxiv_2104_12931/AccretiveHarmonic.lean` — Subsection 2.1 (part 1): Cartesian inverse identities, Mathias's convexity theorem for $C \mapsto (\Re(C^{-1}))^{-1}$, accretive and sectorial weighted harmonic mean inequalities, Theorem 2.3, and a concrete non-commuting non-Hermitian $2 \times 2$ sectorial witness.
- `Papers/arxiv_2104_12931/AccretiveMeansAndConcavity.lean` — Subsection 2.1 (part 2): Bochner-integral representations of accretive matrix means and normalized operator-monotone / matrix-concave functions, agreement with the continuous functional calculus on positive definite matrices and with the Dunford holomorphic functional calculus on strictly accretive matrices, the Bedrani–Kittaneh–Sababheh inequalities, accretive interpolational paths, Theorems 2.1 and 2.2, Remark 2.1, Corollary 2.1, Theorem 2.4, Theorem 2.5 (Hermite–Hadamard inequality for accretive matrices), and a concrete $2 \times 2$ witness.
- `Papers/arxiv_2104_12931/NumericalRadius.lean` — Subsection 2.2: Multiplicative convexity of $s \mapsto \mathrm{Re}\langle P^s x, x \rangle$ for arbitrary positive bounded operators $P \ge 0$, Theorem 2.6 (refinement of the El-Haddad–Kittaneh numerical radius power inequality), Remark 2.2 (general $p \ge 1$ and Kittaneh's inequality at $t = 1/2, p = 1$), and a non-normal Jordan shift witness showing exact sharpness and strict refinement.
- `Papers/arxiv_2104_12931/TsallisEntropy.lean` — Subsection 2.3: The $t$-logarithmic function $\ln_t x$, Tsallis relative operator entropy $T_t(A \mid B)$ and relative operator entropy $S(A \mid B)$ with limit $\lim_{t \to 0^+} T_t(A \mid B) = S(A \mid B)$, Lemma 2.1, Proposition 2.1, Theorem 2.7 (counterexample and adjusted formulations for $A \le B$ and $B \le A$), and Theorem 2.8.

## Result Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2104_12931` | Module |
|:--- |:--- |:--- |
| Lemma 1.1 (`main.tex:116–126`) | `lemma_1_1_lower`, `lemma_1_1_upper`, `lemma_1_1`, `lemma_1_1_log_convex_lower`, `lemma_1_1_log_convex_upper` | `ConvexityAndMeans.lean` |
| Proposition 1.1 (`main.tex:144–164`) | `proposition_1_1_convex`, `proposition_1_1_log_convex`, `proposition_1_1` | `ConvexityAndMeans.lean` |
| Remark 1.1 (`main.tex:165–172`) | `remark_1_1_log_convex`, `remark_1_1_mccarthy_lower`, `remark_1_1_mccarthy_upper`, `remark_1_1` | `ConvexityAndMeans.lean` |
| Theorem 2.1 (`main.tex:177–196`) | `theorem_2_1` | `AccretiveMeansAndConcavity.lean` |
| Theorem 2.2 (`main.tex:199–213`) | `theorem_2_2` | `AccretiveMeansAndConcavity.lean` |
| Remark 2.1 (`main.tex:217–221`) | `remark_2_1` | `AccretiveMeansAndConcavity.lean` |
| Theorem 2.3 (`main.tex:227–267`) | `theorem_2_3`, `theorem_2_3_mid_posDef`, `theorem_2_3_mid_continuousOn` | `AccretiveHarmonic.lean` |
| Corollary 2.1 (`main.tex:269–278`) | `corollary_2_1` | `AccretiveMeansAndConcavity.lean` |
| Theorem 2.4 (`main.tex:281–305`) | `theorem_2_4` | `AccretiveMeansAndConcavity.lean` |
| Theorem 2.5 (`main.tex:309–327`) | `theorem_2_5` | `AccretiveMeansAndConcavity.lean` |
| Theorem 2.6 (`main.tex:340–377`) | `theorem_2_6`, `theorem_2_6_refines_el_haddad_kittaneh`, `el_haddad_kittaneh_bound` | `NumericalRadius.lean` |
| Remark 2.2 (`main.tex:378–382`) | `remark_2_2_pow`, `remark_2_2` | `NumericalRadius.lean` |
| Lemma 2.1 (`main.tex:394–407`) | `lemma_2_1_convex`, `lemma_2_1_concave`, `lemma_2_1` | `TsallisEntropy.lean` |
| Proposition 2.1 (`main.tex:410–424`) | `proposition_2_1_le`, `proposition_2_1_ge`, `proposition_2_1` | `TsallisEntropy.lean` |
| Theorem 2.7 (`main.tex:428–446`) | `theorem_2_7_counterexample`, `theorem_2_7_of_le`, `theorem_2_7_of_ge` (see `## Formalization Notes`) | `TsallisEntropy.lean` |
| Theorem 2.8 (`main.tex:451–461`) | `theorem_2_8`, `relativeOperatorEntropy_le_tsallis` | `TsallisEntropy.lean` |
