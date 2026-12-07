# Attaining the Exponent 5/4 for the Sum-Product Problem in Finite Fields (`arXiv:2103.08252`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ali Mohammadi and Sophie Stevens, *"Attaining the exponent 5/4 for the sum-product problem in finite fields"* (`arXiv:2103.08252`, DOI [`10.1093/imrn/rnab338`](https://doi.org/10.1093/imrn/rnab338)).

All compiled results are formalized in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, using canonical finite-set, commutative-group, projective-incidence, and sum-product infrastructure from `Mathlib`, `TauCeti`, and `PaperLib`.

## Modules

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| [`MomentEnergy.lean`](Papers/arxiv_2103_08252/MomentEnergy.lean) | §2, §2.1, Lemmas 1–3 (``, ``, ``) | `logFactor`, `mulMomentEnergy`, `addMomentEnergy`, `fieldDivSet`, `fieldMulMomentEnergy`, `card_pow_div_pow_le_zpow`, `card_nsmul_sub_nsmul_le_zpow`, `exists_subsets_addMomentEnergy_regular`, `exists_subset_addMomentEnergy_regularisation` |
| [`TrilinearEnergy.lean`](Papers/arxiv_2103_08252/TrilinearEnergy.lean) | §2.2, Lemma 6 (``) | `trilinearMulAddEnergy`, `exists_const_trilinearMulAddEnergy_le_charP`, `exists_const_trilinearMulAddEnergy_le_zmod`, `exists_const_trilinearMulAddEnergy_le_charZero`, `not_exists_const_trilinearMulAddEnergy_le_without_zero_notMem` |
| [`BilinearIncidence.lean`](Papers/arxiv_2103_08252/BilinearIncidence.lean) | §2.3, Lemma 7 (``) & dual `d * u = s + b` | `bilinearAddMulCount`, `bilinearMulEqAddCount`, `exists_const_bilinearAddMulCount_le_zmod`, `exists_const_bilinearAddMulCount_le_charP`, `exists_const_bilinearMulEqAddCount_le_zmod` |
| [`MixedEnergyI.lean`](Papers/arxiv_2103_08252/MixedEnergyI.lean) | §2.2, Lemmas 4–5 (``, ``) | `exists_subsets_add_mul_sq_momentEnergy_charP`, `exists_subsets_mul_add_sq_momentEnergy_charP`, `not_exists_const_lemma4_without_ne_singleton_zero` |
| [`MixedEnergyII.lean`](Papers/arxiv_2103_08252/MixedEnergyII.lean) | §2.3, Lemmas 8–9 (``, ``) | `exists_subsets_mul_add_momentEnergy_zmod`, `exists_subsets_add_mul_momentEnergy_zmod`, `exists_subsets_mul_add_momentEnergy_charP`, `exists_subsets_add_mul_momentEnergy_charP`, `not_exists_const_lemma9_without_ne_singleton_zero` |
| [`DoubleCounting.lean`](Papers/arxiv_2103_08252/DoubleCounting.lean) | §3, Propositions 1–2 (``, ``) | `exists_subset_rss_additive_sum`, `exists_subset_rss_additive_sub`, `exists_subset_rss_mul`, `exists_subset_rss_div`, `exists_subset_rss_field_mul`, `exists_subset_rss_field_div` |
| [`MainTheorem.lean`](Papers/arxiv_2103_08252/MainTheorem.lean) | §1, §4, Theorem 2 (``) & Theorem 1 recovery | `exists_const_max_card_add_mul_ge_charP`, `exists_const_max_card_sub_mul_ge_charP`, `exists_const_max_card_add_fieldDiv_ge_charP`, `exists_const_max_card_sub_fieldDiv_ge_charP`, `theorem_main`, `theorem_main_zmod`, `theorem_main_charZero`, `corollary_eleven_ninths_zmod` |

## Statement Correspondence

- **Main Theorem (Theorem 2, ``, `main.tex:116-124`)**:
  - `Papers.arxiv_2103_08252.theorem_main` (simultaneous uniform constant across all four operator pairs `(+, *)`, `(-, *)`, `(+, /)`, `(-, /)` over any field of characteristic `p ≠ 2` with `p ≠ 0 → |A| ≤ C_p p^{1/2}`),
  - individual operator bounds `exists_const_max_card_add_mul_ge_charP`, `exists_const_max_card_sub_mul_ge_charP`, `exists_const_max_card_add_fieldDiv_ge_charP`, `exists_const_max_card_sub_fieldDiv_ge_charP`, and pointwise quotient-set corollaries `exists_const_max_card_add_div_ge_charP`, `exists_const_max_card_sub_div_ge_charP`,
  - specializations `theorem_main_zmod` (`ZMod p`) and `theorem_main_charZero` (characteristic zero, no cardinality cutoff).
- **11/9 Benchmark Recovery (Theorem 1 / [RudShaShk], `main.tex:108-113`)**:
  - `Papers.arxiv_2103_08252.corollary_eleven_ninths_zmod` in the `|A| ≤ C_p p^{1/2}` range.
- **Lemma 1 (``, `main.tex:161-167`)**:
  - `card_nsmul_sub_nsmul_le_zpow`, `card_pow_div_pow_le_zpow` (and difference/ratio & cleared `ℕ`-product variants).
- **Lemma 2 (``, `main.tex:173-177`)**:
  - `exists_subsets_addMomentEnergy_regular`, `exists_subsets_mulMomentEnergy_regular`.
- **Lemma 3 (``, `main.tex:181-187`)**:
  - `exists_subset_addMomentEnergy_regularisation`, `exists_subset_mulMomentEnergy_regularisation`, and uniform `logFactor` versions.
- **Lemma 4 (``, `main.tex:195-200`)**:
  - `exists_subsets_add_mul_sq_momentEnergy_charP`, `exists_subsets_add_mul_sq_momentEnergy_zmod`, `exists_subsets_add_mul_sq_momentEnergy_charZero` (with sharp `A ≠ {0}` hypothesis).
- **Lemma 5 (``, `main.tex:202-207`)**:
  - `exists_subsets_mul_add_sq_momentEnergy_charP`, `exists_subsets_mul_add_sq_momentEnergy_zmod`, `exists_subsets_mul_add_sq_momentEnergy_charZero`.
- **Lemma 6 (``, `main.tex:211-218`)**:
  - `exists_const_trilinearMulAddEnergy_le_charP`, `exists_const_trilinearMulAddEnergy_le_zmod`, `exists_const_trilinearMulAddEnergy_le_charZero`.
- **Lemma 7 (``, `main.tex:268-273`)**:
  - `exists_const_bilinearAddMulCount_le_zmod`, `exists_const_bilinearAddMulCount_le_charP`, `exists_const_bilinearAddMulCount_le_charZero`, and dual `exists_const_bilinearMulEqAddCount_le_*`.
- **Lemma 8 (``, `main.tex:276-281`)**:
  - `exists_subsets_mul_add_momentEnergy_zmod`, `exists_subsets_mul_add_momentEnergy_charP`, `exists_subsets_mul_add_momentEnergy_charZero`.
- **Lemma 9 (``, `main.tex:320-325`)**:
  - `exists_subsets_add_mul_momentEnergy_zmod`, `exists_subsets_add_mul_momentEnergy_charP`, `exists_subsets_add_mul_momentEnergy_charZero` (with sharp `A ≠ {0}` hypothesis).
- **Propositions 1 and 2 (``, ``, `main.tex:329-396`)**:
  - `exists_subset_rss_additive_sum`, `exists_subset_rss_additive_sub`, `exists_subset_rss_mul`, `exists_subset_rss_div`, `exists_subset_rss_field_mul`, `exists_subset_rss_field_div`.

## Formalization Notes

- **Lemma 4 (``, `main.tex:195-200`, `arXiv:2103.08252`)**: The compiled statement omits `A ≠ {0}` (the proof assumes `0 ∉ A` on line 223, which cannot be made without loss of generality when `A = {0}`). At `A = {0}`, any dense subset satisfies `B = C = {0}`, giving `\E_4(B) \E^\times(C, U)^2 = |U \setminus \{0\}|^4` while `|A|^7 |U|^3 = |U|^3`, violating the bound as `|U| → ∞` (formalized in `Papers.arxiv_2103_08252.not_exists_const_lemma4_without_ne_singleton_zero` and `Papers.arxiv_2103_08252.not_exists_const_lemma4_without_ne_singleton_zero_zmod`). Adding `A ≠ {0}` provides the sharp repair, and holds in Section 4 (`MainTheorem.lean`) where `A` is large.
- **Lemma 9 (``, `main.tex:320-325`, `arXiv:2103.08252`)**: Similarly omits `A ≠ {0}`; at `A = {0}` and `U = \F_p^*`, `\E_4({0}) \E_4^\times({0}, U) = (p - 1)^4` while `|A - A||A||A / U||U|^2 = (p - 1)^2 ≤ p^4` and the right-hand side is `O((\log 1)^\alpha (p - 1)^2)` (formalized in `Papers.arxiv_2103_08252.not_exists_const_lemma9_without_ne_singleton_zero`). Adding `A ≠ {0}` repairs Lemma 9 sharply and holds automatically in Section 4 because `0 ∉ A₂ ⊇ A₄`.
- **Propositions 1 and 2 (`` and ``, `main.tex:329-396`, `arXiv:2103.08252`)**:
  - In the proof of Proposition 1 (`main.tex:352,355`), `P_C` appears for `P_B` and `(2|B|/3)^2` appears for `(|B|/3)^2` (since `|S_a ∩ S_b| ≥ |B|/3` when `|S_a|, |S_b| ≥ 2|B|/3`); the Lean proof uses `P_B` and `(|B|/3)^2` (giving factor `1 / 9`).
  - `main.tex:334,371,374,395` assert `\E_{4/3}(B) ≈ |\mathcal{F}|\nu^{4/3}` and `\E(A, \mathcal{F}) ≈ |\mathcal{E}|\mu^2` for the shells `\mathcal{F}, \mathcal{E}` obtained by dyadic localization of the double-counting sums; the dyadic localization establishes the lower bounds `|\mathcal{F}|\nu^{4/3} ≤ \E_{4/3}(B)` and `|\mathcal{E}|\mu^2 ≤ \E(A, \mathcal{F})`, which are the exact bounds used in Section 4 (`main.tex:449,453`).
- **Lemma 6 (``, `main.tex:211-218`, `arXiv:2103.08252`)**: Proved in greater generality via 3D affine point–plane incidences over arbitrary characteristic (including `p = 2` and `p = 0`) and arbitrary `Y, Z ⊆ \F`, requiring only `0 ∉ X` (sharpness proved in `Papers.arxiv_2103_08252.not_exists_const_trilinearMulAddEnergy_le_without_zero_notMem`).
- **Zero-guarded ratio sets**: Because division by zero in Lean's `Field` returns `0`, ratio sets `A / B` and multiplicative energies involving `0` are formalized via `fieldDivSet A B = A / B.erase 0` and `fieldMulMomentEnergy`, matching mathematical division by nonzero elements (`exists_const_max_card_add_div_ge_charP` and `exists_const_max_card_sub_div_ge_charP` also recover the pointwise `A / A` statements).

## Source & Attribution

- **Title**: *Attaining the Exponent 5/4 for the Sum-Product Problem in Finite Fields*
- **Author(s)**: Ali Mohammadi, Sophie Stevens
- **Copyright**: Copyright © 2021 Ali Mohammadi, Sophie Stevens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.08252 (`arXiv:2103.08252v3`); DOI: https://doi.org/10.1093/imrn/rnab338
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
