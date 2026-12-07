# Boomerang Uniformity of a Class of Power Maps

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Boomerang uniformity of a class of power maps*
- **Author(s)**: Sartaj Ul Hasan, Mohit Pal, Pantelimon Stanica
- **Copyright**: Copyright © 2021 Sartaj Ul Hasan, Mohit Pal, Pantelimon Stanica (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.04284 (`arXiv:2105.04284v3`); DOI: https://doi.org/10.1007/s10623-021-00944-x; Designs, Codes and Cryptography, 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Boundary case $n = 1$ ($q = 2$) in Theorem 3.8 (`main.tex:406–408`, `arXiv:2105.04284v3`)**:
   - **Compiled statement (`arXiv:2105.04284v3`, Section 3, Theorem 3.8)**: *"Let $f$ be an arbitrary APN function over $\mathbb{F}_q$. Then the boomerang uniformity of $f$ is $2$."* Under the paper's standing setting $q = 2^n$ for a positive integer $n \ge 1$ (`main.tex:71`), an APN function is defined (`main.tex:78`) by $\Delta_f = \max\{\Delta_f(a, b) \mid a, b \in \mathbb{F}_q, a \neq 0\} = 2$.
   - **Boundary discrepancy at $n = 1$**: For $n = 1$ ($q = 2$, $\mathbb{F}_2 = \{0, 1\}$), the constant function $f(x) = 0$ satisfies $\Delta_f(1, 0) = 2$ and $\Delta_f(1, 1) = 0$, so $\Delta_f = 2$ (hence $f$ satisfies the definition of an APN function). However, $\mathbb{F}_2^* = \{1\}$, and at $(a, b) = (1, 1)$ the system $f(x) + f(y) = 1$, $f(x + 1) + f(y + 1) = 1$ has no solutions, yielding $\mathcal{B}_f = \mathcal{B}_f(1, 1) = 0 \neq 2$.
   - **Formalization, Refutation & Sharp Repair**: In `Papers/arxiv_2105_04284/APNProperties.lean`, `Papers.arxiv_2105_04284.theorem_P2_disproof` refutes the unrestricted universal claim over all $\mathbb{F}_{2^n}$ ($n \ge 1$) under standard Lean axioms, backed by `Papers.arxiv_2105_04284.counterexample_theorem_P2_gf2` ($f = 0$ on `GaloisField 2 1` satisfies `IsAPN f` while `boomerangUniformity f = 0`) and the standing-hypothesis non-vacuity witness `Papers.arxiv_2105_04284.theorem_P2_standing_nonvacuity`. Furthermore, `Papers.arxiv_2105_04284.boomerangUniformity_le_two_of_isAPN` proves $\mathcal{B}_f \le 2$ for every APN function over $\mathbb{F}_{2^n}$ ($n \ge 1$), and `Papers.arxiv_2105_04284.boomerangUniformity_eq_two_of_isAPN` / `Papers.arxiv_2105_04284.boomerangUniformity_eq_two_of_isAPN_dim` prove the sharp repair $\mathcal{B}_f = 2$ under the non-degenerate dimension hypothesis $n \ge 2$ (equivalently $\lvert \mathbb{F}_q \rvert \ge 4$). There are no broken downstream dependents in `arXiv:2105.04284v3` (Remark 3.9 at `main.tex:448–450` concerns $x^{15}$ over $\mathbb{F}_{2^8}$, where $n = 8 \ge 2$, formalized in `Papers.arxiv_2105_04284.example_gf256_pow_fifteen`).

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, remarks, concrete examples, and sound theorems in Sections 1–4 of `arXiv:2105.04284v3`, built on the canonical shared finite-field differential and boomerang uniformity carriers in `PaperLib.FieldTheory.Finite.DifferentialUniformity` and `PaperLib.FieldTheory.Finite.BoomerangUniformity`. As detailed in `## Formalization Notes`, **Theorem 3.8 (`main.tex:406–408`)** does not hold at the $n = 1$ ($q = 2$) boundary of the paper's standing hypothesis $q = 2^n$ ($n \ge 1$, `main.tex:71`), and is formalized via both an explicit universal refutation (`Papers.arxiv_2105_04284.theorem_P2_disproof` and `Papers.arxiv_2105_04284.counterexample_theorem_P2_gf2`), the unrestricted upper bound $\mathcal{B}_f \le 2$ (`Papers.arxiv_2105_04284.boomerangUniformity_le_two_of_isAPN`), and the sharp repaired theorem $\mathcal{B}_f = 2$ for all $n \ge 2$, i.e. $\lvert \mathbb{F}_q \rvert \ge 4$ (`Papers.arxiv_2105_04284.boomerangUniformity_eq_two_of_isAPN` and `Papers.arxiv_2105_04284.boomerangUniformity_eq_two_of_isAPN_dim`).

- **Section 1 & Section 2 (`Papers/arxiv_2105_04284/Defs.lean`, `Papers/arxiv_2105_04284/DifferentialUniformity.lean`)**:
  - Directional derivative $D_\varepsilon f(x) = f(x + \varepsilon) + f(x)$ (char $2$), Difference Distribution Table (DDT) entries $\Delta_f(a, b)$, differential uniformity $\Delta_f$ (including parity $\text{Even}\,\Delta_f$ in characteristic $2$), PN/APN predicates, Boomerang Connectivity Table (BCT) entries $\mathcal{B}_f(a, b)$ (including equivalence with the inverse-map permutation formula), boomerang uniformity $\mathcal{B}_f$, and locally-APN functions (Definition 2.1).
  - Power-map scaling identities $\Delta_{x^d}(a, b) = \Delta_{x^d}(1, b / a^d)$ and $\mathcal{B}_{x^d}(a, b) = \mathcal{B}_{x^d}(1, b / a^d)$ for $a \in \mathbb{F}_q^*$.
  - Exact DDT analysis of $f(x) = x^{2^m - 1}$ over $\mathbb{F}_{2^{2m}}$ ($m \ge 1$, Lemma 2.2): $\Delta_f(1, 0) = 2^m - 2$, $\Delta_f(1, 1) = 2$ for $m$ even and $4$ for $m$ odd, $\Delta_f(1, b) \le 2$ for $b \in \mathbb{F}_{2^{2m}} \setminus \mathbb{F}_2$ (so $f$ is locally-APN), and $\Delta_f = 2^m - 2$ for all $m \ge 2$.
- **Section 3 (`Papers/arxiv_2105_04284/BoomerangEven.lean`, `Papers/arxiv_2105_04284/BoomerangOdd.lean`, `Papers/arxiv_2105_04284/APNProperties.lean`)**:
  - Boomerang uniformity of $f(x) = x^{2^m - 1}$ over $\mathbb{F}_{2^{2m}}$ ($m > 1$): $\mathcal{B}_f = 4$ when $m$ is odd (Theorem 3.1) and $\mathcal{B}_f = 2$ when $m$ is even (Theorem 3.3), together with $\mathcal{B}_f < \Delta_f$ for all $m \ge 3$ (and $\mathcal{B}_f \le \Delta_f$ for all $m \ge 2$, with $\mathcal{B}_f = \Delta_f = 2$ at $m = 2$).
  - CCZ-equivalence consequence (Section 1): no permutation in the CCZ-equivalence class of $x^{2^m - 1}$ over $\mathbb{F}_{2^{2m}}$ ($m \ge 2$) has boomerang uniformity strictly smaller than $2^m - 2$.
  - Explicit instantiations on $\mathbb{F}_{2^6}$ ($f(x) = x^7$: $\Delta_f = 6$, $\mathcal{B}_f = 4$, Example 3.2) and $\mathbb{F}_{2^8}$ ($f(x) = x^{15}$: $\Delta_f = 14$, $\mathcal{B}_f = 2$, Example 3.4).
  - General DDT–BCT inequalities and APN characterizations: $\Delta_f(a, b) \le \mathcal{B}_f(a, b)$ (Lemma 3.5), $\Delta_f \le \mathcal{B}_f$ for permutations (Section 1), $\mathcal{B}_f(a, b) = \Delta_f(a, b)$ for $a, b \in \mathbb{F}_q^*$ when $f$ is APN or an APN permutation (Lemma 3.6), any permutation with $\mathcal{B}_f = 2$ is APN (Proposition 3.7), and any APN function over $\mathbb{F}_{2^n}$ ($n \ge 2$) satisfies $\mathcal{B}_f = 2$ (repaired Theorem 3.8; see `## Formalization Notes` for the $n = 1$ boundary case where $\mathcal{B}_f \le 2$ and $\mathcal{B}_0 = 0$).
  - Failure of the converse of Theorem 3.8 witnessed by $f(x) = x^{15}$ on $\mathbb{F}_{2^8}$ (Remark 3.9), plus concrete APN permutation and non-permutation witnesses on $\mathbb{F}_{2^3}$ and $\mathbb{F}_{2^2}$.
- **Section 4 (`Papers/arxiv_2105_04284/Section4Example.lean`)**:
  - Concrete verification of the concluding-remarks example $f(x) = x^{45}$ on $\mathbb{F}_{2^8}$: $f$ is not a permutation, is locally-APN, has $\Delta_f = 14$, and has $\mathcal{B}_f = 2$ (both on `GaloisField 2 8` and on any finite field $F$ with $\lvert F \rvert = 2^8$).

## Module Map

- `Papers/arxiv_2105_04284.lean` — Root re-export module.
- `Papers/arxiv_2105_04284/Defs.lean` — Canonical `PaperLib` carrier aliases (`Function.addDeriv`, `Function.diffTableCount`, `Function.differentialUniformity`, `Function.IsAPN`, `Function.boomerangTableCount`, `Function.boomerangUniformity`, `Function.IsLocallyAPN`) and power-map scaling recalls.
- `Papers/arxiv_2105_04284/DifferentialUniformity.lean` — Finite-field identities on $\mathbb{F}_{2^{2m}}$, Lemma 2.2, local-APNness, and exact differential uniformity of $x^{2^m - 1}$.
- `Papers/arxiv_2105_04284/BoomerangEven.lean` — Interior/boundary BCT decomposition for $x^{2^m - 1}$ and Theorem 3.3 ($\mathcal{B}_f = 2$ for $m > 1$ even).
- `Papers/arxiv_2105_04284/BoomerangOdd.lean` — Theorem 3.1 ($\mathcal{B}_f = 4$ for $m > 1$ odd), strict inequality $\mathcal{B}_f < \Delta_f$ ($m \ge 3$), non-bijectivity ($m \ge 2$), CCZ-class permutation boomerang lower bound, and Examples 3.2 and 3.4 (and Remark 3.9).
- `Papers/arxiv_2105_04284/APNProperties.lean` — Lemmas 3.5–3.6, Proposition 3.7, Theorem 3.8 ($n \ge 2$ repairs, $n = 1$ refutation `theorem_P2_disproof` and `counterexample_theorem_P2_gf2`, and non-vacuity witnesses).
- `Papers/arxiv_2105_04284/Section4Example.lean` — Section 4 example $x \mapsto x^{45}$ over $\mathbb{F}_{2^8}$ ($\Delta_f = 14$, $\mathcal{B}_f = 2$, locally-APN).
