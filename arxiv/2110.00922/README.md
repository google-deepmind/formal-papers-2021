# Generalized Cline's Formula and Jacobson's Lemma in a Ring (`arXiv:2110.00922v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

One concrete example in Section 3 of Huanyin Chen and Marjan Sheibani, *"Generalized Cline's formula and Jacobson's lemma in a ring"* (`arXiv:2110.00922v1`), contains incorrect matrix arithmetic in the printed preprint (`main.tex`), the printed proof of Corollary 3.2 contains an intermediate typo while its theorem statement remains true, and Corollary 2.4 contains a one-letter typographical slip in its displayed formula. All three items are documented with compiling witnesses or proofs in `Papers/arxiv_2110_00922/ClineFormula.lean`.

### 1. Printed Matrices and Drazin Inverse in Example 3.4 (`main.tex`, Section 3, lines 280–309)

- **Printed statement**: Example 3.4 chooses $a = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, $b = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$, $c = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ in $M_2(\mathbb{C})$, stating that $a(ca)^2 = 0 = (ab)^2 a$ and $(ac)^D = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$.
- **Note**: Direct matrix multiplication gives $ca = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$ and $a(ca)^2 = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} \neq 0 = (ab)^2 a$, as well as $ac = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$, which is idempotent and therefore satisfies $(ac)^D = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$.
- **Counterexample and corrected witness (`Papers/arxiv_2110_00922/ClineFormula.lean`)**:
  - `example34Printed_three_elem_sq_ne` and `example34Printed_drazinInverse_mul_left` verify the true values for the printed matrices `example34PrintedA`–`example34PrintedC`.
  - `example34WitnessA` ($E_{01}$), `example34WitnessB` ($E_{10}$), and `example34WitnessC` ($E_{00} - E_{10}$) in $M_2(\mathbb{C})$ satisfy $a(ca)^2 = (ab)^2 a$ (`example34Witness_three_elem_sq_eq`) while separating it from $aca = aba$ (`example34Witness_mul_middle_ne`).

### 2. Proof-Step Note for Corollary 3.2 (`main.tex`, Section 3, lines 244–252)

- **Printed proof step**: Under $a(ca)^2 = (ab)^2 a$ in a complex Banach algebra $\mathcal{A}$, the statement $(ba)^d = b[(ac)^d]^2 a$ is true and proved unconditionally in `gDrazinInverse_eq_of_three_elem_sq_relation`. In the middle of the printed proof (`main.tex`, lines 249–250), the authors write $(ba)^d = b[(ab)^d]^2 a = b[a((ca)^d)^2 c]^2 a = b[(ac)^d]^2 a$, where applying Theorem 3.1 to $a(ca)^2 = a(ba)^2$ actually gives $(ab)^d = a((ca)^d)^2 b$ (ending in $b$ rather than $c$). For the $M_3(\mathbb{C})$ triple `cor32StepWitnessA` ($E_{01}$), `cor32StepWitnessB` ($E_{10} + E_{12}$), and `cor32StepWitnessC` ($E_{10}$), `cor32StepWitness_sq_eq` checks $a(ca)^2 = (ab)^2 a$, while `cor32StepWitness_ab_gDrazinInverse_ne` verifies $(ab)^d = E_{00} + E_{02} \neq E_{00} = a((ca)^d)^2 c$ at entry $(0, 2)$.

### 3. Displayed Formula Typo in Corollary 2.4 (`main.tex`, Section 2, line 209)

- **Printed statement**: Under $aba = aca$, Corollary 2.4 prints $(ba)^d = b((ab)^d)^2 a$ (standard Cline's formula, which also holds unconditionally and is proved as `gDrazinInverse_mul_comm`) instead of the intended specialization of Corollary 2.3, $(ba)^d = b((ac)^d)^2 a$.
- **Formalization (`Papers/arxiv_2110_00922/ClineFormula.lean`)**: `gDrazinInverse_eq_of_mul_eq` proves the intended formula $(ba)^d = b((ac)^d)^2 a$ directly from Corollary 2.3.

## Source & Attribution

- **Title**: *Generalized Cline's formula and Jacobson's lemma in a ring*
- **Author(s)**: Huanyin Chen, Marjan Sheibani
- **Copyright**: Copyright © 2021 Huanyin Chen, Marjan Sheibani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.00922 (`arXiv:2110.00922v1`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete Lean 4 formalization, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of every definition, lemma, theorem, corollary, spectral remark, and concrete matrix example in Huanyin Chen and Marjan Sheibani, *"Generalized Cline's formula and Jacobson's lemma in a ring"* (`arXiv:2110.00922v1`).

All declarations live in the namespace `Papers.arxiv_2110_00922` and build directly on canonical carriers (`IsDrazinInvertible`, `IsGroupInvertible`, `drazinInverse`, `drazinSpectralIdempotent`, `drazinSpectrum`, `IsQuasinilpotent`, `IsIdempotentElem`) from `PaperLib` and `Mathlib`. Every theorem is verified on non-degenerate complex matrix witnesses (`example34WitnessA`–`example34WitnessC`, `cor32StepWitnessA`–`cor32StepWitnessC`, `witnessNonzeroA`–`witnessNonzeroD`, `witnessA`–`witnessD`), and the statement discrepancy in Example 3.4 of the preprint (together with the intermediate proof-step note on Corollary 3.2 and the formula typo in Corollary 2.4) is documented in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2110_00922/Defs.lean` | Section 1 (`main.tex`, lines 50–86) & Banach bridges | `commutant`, `bicommutant`, `IsRingQuasinilpotent`, `IsGDrazinInverseOf`, `IsGDrazinInvertible`, `gDrazinInverse`, `gDrazinSpectralIdempotent`, algebraic Drazin/group bridges, Koliha's complex Banach algebra characterization, and Mosić's square theorem (`isGDrazinInvertible_sq_iff`) |
| `Papers/arxiv_2110_00922/ClineFormula.lean` | Sections 2–3 (`main.tex`, lines 91–309) | Lemma 2.1 (`isRingQuasinilpotent_of_cubic_relations`), Theorem 2.2 (`isGDrazinInvertible_iff_of_cubic_relations`, `gDrazinInverse_eq_of_cubic_relations`), Corollaries 2.3–2.5, Theorem 3.1 (`isGDrazinInvertible_iff_of_sq_relations`, `gDrazinInverse_eq_of_sq_relations`), Corollaries 3.2–3.3, Example 3.4 witnesses, and Corollary 3.2 step witness |
| `Papers/arxiv_2110_00922/JacobsonLemma.lean` | Section 4 (`main.tex`, lines 315–468) | Unit criterion `isUnit_one_sub_mul_gDrazinSpectralIdempotent_poly`, Theorem 4.1 (`isGDrazinInvertible_one_sub_iff_of_cubic_relations`, `gDrazinInverse_one_sub_eq_of_cubic_relations`), Corollary 4.2 (two-step specialization), Zhuang–Chen–Cui's formula `gDrazinInverse_one_sub_mul_comm`, and Corollary 4.3 (three-element cubic specialization) |
| `Papers/arxiv_2110_00922/DrazinJacobson.lean` | Section 4 (`main.tex`, lines 470–506) | Theorem 4.4 (`isDrazinInvertible_one_sub_iff_of_cubic_relations`, `drazinInverse_one_sub_eq_of_cubic_relations`), Corollary 4.5 (`isGroupInvertible_one_sub_iff_of_cubic_relations`, `groupInverse_one_sub_eq_of_cubic_relations`), Remark 4.6 (`drazinSpectrum_sub_singleton_zero_eq_of_cubic_relations`), and non-degenerate $M_3(\mathbb{C})$ witness |
