# On $-1$-Differential Uniformity of Ternary APN Power Functions (`arXiv:2101.10543v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Haode Yan, *"On $-1$-differential uniformity of ternary APN power functions"* (`arXiv:2101.10543v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None. Every compiled definition, lemma, theorem, and corollary in Haode Yan, *"On $-1$-differential uniformity of ternary APN power functions"* (`arXiv:2101.10543v1`) holds as stated and is proved without extra hypotheses under standard Lean axioms.

## Source & Attribution

- **Title**: *On $-1$-differential uniformity of ternary APN power functions*
- **Author(s)**: Haode Yan
- **Copyright**: Copyright © 2021 Haode Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.10543 (`arXiv:2101.10543v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, theorem, and corollary in `arXiv:2101.10543v1` (Sections 1–5, covering all ten entries of Table 2) is formalized on canonical finite-field carriers (`GaloisField 3 n`, `GaloisField p n`, and general finite fields `[Field F] [Finite F]`).

General finite-field definitions and power-function reduction lemmas for multiplicative $c$-differential uniformity live in `PaperLib.InformationTheory.Cryptography.DifferentialUniformity.Basic`:

- `FiniteField.cDiffDeriv`, `FiniteField.cDiffCount`, `FiniteField.cDiffMaxOne`, `FiniteField.cDiffUniformity`
- `FiniteField.IsDifferentiallyCUniform`, `FiniteField.IsPerfectCNonlinear`, `FiniteField.IsAlmostPerfectCNonlinear`
- `FiniteField.cDiffUniformity_pow`, `FiniteField.cDiffUniformity_pow_le`, `FiniteField.cDiffUniformity_one_pow`

All paper-specific results live inside `namespace Papers.arxiv_2101_10543` and are re-exported by `Papers/arxiv_2101_10543.lean`.

## Module & Theorem Map

| Source item (`arXiv:2101.10543v1`) | Module | Lean declaration(s) | Bound |
|:--- |:--- |:--- |:--- |
| Section 1, Definition 1 | `PaperLib/InformationTheory/Cryptography/DifferentialUniformity/Basic.lean` | `FiniteField.cDiffDeriv`, `FiniteField.cDiffCount`, `FiniteField.cDiffUniformity`, `FiniteField.IsDifferentiallyCUniform`, `FiniteField.IsPerfectCNonlinear`, `FiniteField.IsAlmostPerfectCNonlinear` | — |
| Section 1, Lemma 1 | `Preliminaries.lean` | `cDiffUniformity_pow_galoisField`, `cDiffUniformity_neg_one_pow_le` | $\max(\max_b {}_c\Delta_F(1,b), \gcd(d, p^n - 1))$ |
| Section 2, Theorem 1 | `HalfPower.lean` | `neg_one_cDiffUniformity_half_pow_le_two` | ${}_{-1}\Delta_{x^d} \le 2$ ($n \equiv 1 \pmod 4$, $d = \frac{3^{(n+1)/2}-1}{2}$) |
| Section 2, Theorem 2 | `HalfPower.lean` | `neg_one_cDiffUniformity_half_pow_le_four` | ${}_{-1}\Delta_{x^d} \le 4$ ($n \equiv 3 \pmod 4$, $d = \frac{3^{(n+1)/2}-1}{2}$) |
| Section 2, Corollary 1 | `HalfPower.lean` | `neg_one_cDiffUniformity_half_pow_add`, `neg_one_cDiffUniformity_half_pow_add_le_two`, `neg_one_cDiffUniformity_half_pow_add_le_four` | ${}_{-1}\Delta_{x^{d'}} \le 2$ ($n \equiv 3 \pmod 4$) and $\le 4$ ($n \equiv 1 \pmod 4$) for $d' = \frac{3^{(n+1)/2}-1}{2} + \frac{3^n-1}{2}$ |
| Section 3, Theorem 3 | `EighthPower.lean` | `neg_one_cDiffUniformity_eighth_pow_le_two` | ${}_{-1}\Delta_{x^d} \le 2$ ($n \equiv 1 \pmod 4$, $d = \frac{3^{n+1}-1}{8}$) |
| Section 3, Theorem 4 | `EighthPower.lean` | `neg_one_cDiffUniformity_eighth_pow_le_four` | ${}_{-1}\Delta_{x^d} \le 4$ ($n \equiv 3 \pmod 4$, $d = \frac{3^{n+1}-1}{8}$) |
| Section 3, Corollary 2 | `EighthPower.lean` | `neg_one_cDiffUniformity_eighth_pow_add`, `neg_one_cDiffUniformity_eighth_pow_add_le_two`, `neg_one_cDiffUniformity_eighth_pow_add_le_four` | ${}_{-1}\Delta_{x^{d'}} \le 2$ ($n \equiv 3 \pmod 4$) and $\le 4$ ($n \equiv 1 \pmod 4$) for $d' = \frac{3^{n+1}-1}{8} + \frac{3^n-1}{2}$ |
| Section 4, Theorem 5 | `OddAPNPower.lean` | `neg_one_cDiffUniformity_odd_apn_pow_le_four` | ${}_{-1}\Delta_{x^d} \le 4$ ($n$ odd, $d = \frac{3^n+1}{4} + \frac{3^n-1}{2}$) |
| Section 5, Theorem 6 | `QuarticPower.lean` | `neg_one_cDiffUniformity_quartic_pow_le_four`, `neg_one_cDiffUniformity_quartic_pow_le_four'` | ${}_{-1}\Delta_{x^d} \le 4$ ($n \equiv 3 \pmod 4$, $d = (3^{(n+1)/4}-1)(3^{(n+1)/2}+1)$) |

Each section module also provides concrete non-prime-field instantiations (`GaloisField 3 3`, `GaloisField 3 5`, and `GaloisField 3 7`) verifying non-vacuity of the congruence and parity hypotheses.
