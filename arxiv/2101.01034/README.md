# Formalization of arXiv:2101.01034 (*Sidon sets for linear forms*)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Melvyn B. Nathanson, *Sidon sets for linear forms* (`Journal of Number Theory` 239 (2022), 207–227; `main.tex`), exported via [`Papers.arxiv_2101_01034`](Papers/arxiv_2101_01034/) with all paper declarations strictly inside `namespace Papers.arxiv_2101_01034` over the canonical shared carriers in `PaperLib.Combinatorics.LinearFormSidon.{Basic,Extension}` and `PaperLib.Combinatorics.Additive.HigherSidon`.

## Source & Attribution

- **Title**: *Sidon sets for linear forms*
- **Author(s)**: Melvyn B. Nathanson
- **Source**: [https://arxiv.org/abs/2101.01034](https://arxiv.org/abs/2101.01034) (latest arXiv record: [`arXiv:2101.01034v3`](https://arxiv.org/abs/2101.01034v3), 2021-11-11); DOI: [10.1016/j.jnt.2021.08.005](https://doi.org/10.1016/j.jnt.2021.08.005); Journal reference: Journal of Number Theory 239 (2022), 207–227
- **Copyright**: Copyright © 2021 Melvyn B. Nathanson (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2101_01034.lean` and `Papers/arxiv_2101_01034/**/*.lean`) and accompanying `README.md` (`## Formalization Notes`) are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Formalization Notes

* **Characteristic-zero hypothesis for the dyadic example (`Basic.lean`, Section 1, `hasPropertyN_two_pow`)**: Section 1 notes over a field $\mathbf{F}$ that the dyadic linear form $\varphi(x_1, \dots, x_h) = \sum_{i=1}^h 2^{i-1} x_i$ satisfies property $N$. In positive characteristic, distinct subset sums can coincide (for example, in $\mathbb{Z}/3\mathbb{Z}$ with $h = 2$, $c_1 + c_2 = 1 + 2 = 0 = s(\emptyset)$). Accordingly, `hasPropertyN_two_pow` includes the `[CharZero R]` hypothesis, alongside `hasPropertyN_two_pow_nat` over $\mathbb{N}$.
* **Empty-set image convention for contractions (`Basic.lean`, `Contractions.lean`, `Perturbations.lean`, Sections 1, 3, and 4)**: While Section 1 remarks $\varphi(\emptyset) = \{0\}$ (and the proof of Lemma 3 writes $\varphi_J(\emptyset) = \{0\}$), the set-comprehension definition $\varphi_J(A) = \{ \sum_{j \in J} c_j a_j : a_j \in A \text{ for all } j \in J \}$ evaluates to $\emptyset$ when $A = \emptyset$ and $J \neq \emptyset$, and to $\{0\}$ when $J = \emptyset$. The formalization adopts this uniform set-comprehension convention so that the partition identity Eq. (5) in Lemma 1 (`linearFormImage_insert`) and the $A' = \emptyset$ case of Lemma 3 (`infinite_perturbation_pairwise_disjoint_linearFormTranslate`) hold directly without a special case.

## Modules

| Module | Source Coverage | Summary |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2101_01034/Basic.lean) | Sec. 1–2, Sec. 3 intro (`main.tex:180–432`) | Property $N$ characterizations (`hasPropertyN_zero`, `hasPropertyN_one_iff`, `hasPropertyN_iff_injective_sum`, `hasPropertyN_iff_card_subsetSum`, `hasPropertyN_smul_iff`), linear-form scaling and semilinear transfer (`isLinearFormSidon_smul_iff`, `isLinearFormSidon_semilinearMap_iff`, `isLinearFormSidon_int_iff_rat`), property-$N$ obstruction (`hasPropertyN_of_isLinearFormSidon`), $2^{i-1}$ & $1$ benchmarks, separation from `Set.IsAddSidonOfOrder` (`exists_isAddSidonOfOrder_not_isLinearFormSidon_const_one`), and `{0, 1, 9}` witness |
| [`Contractions.lean`](Papers/arxiv_2101_01034/Contractions.lean) | Sec. 3 (`main.tex:430–618`) | Slice-translate endpoint identities (`linearFormTranslate_empty`, `linearFormTranslate_univ`), Lemma 1 (`linearFormImage_insert`, `pairwise_disjoint_linearFormTranslate_of_isLinearFormSidon`, `isLinearFormSidon_insert_of_pairwise_disjoint`, `isLinearFormSidon_insert_iff`), Lemma 2 (`infinite_pairwise_disjoint_linearFormTranslate`, `exists_pairwise_disjoint_linearFormTranslate`), Theorem 1 (`exists_linearFormSidon_tfae`, `exists_infinite_linearFormSidon_iff_hasPropertyN`), and `Fin 2 → ℚ` witness |
| [`Perturbations.lean`](Papers/arxiv_2101_01034/Perturbations.lean) | Sec. 4 (`main.tex:626–858`) | `WithAbs` bridges (`hasPropertyN_toAbs_iff`, `isLinearFormSidon_toAbs_iff`, `isLinearFormSidon_toAbs_image_iff`), $\ell^\infty$/$\ell^1$ norm formulas, Eqs. (10)–(11) zero-infimum theorems (`sInf_norm_ne_zero_eq_zero`, `sInf_norm_pow_eq_zero`, `sInf_vec_norm_ne_zero_eq_zero`, `sInf_vec_norm_pow_smul_eq_zero`), Lemma 3 (`infinite_perturbation_pairwise_disjoint_linearFormTranslate` and `_withAbs`), `IsEpsilonPerturbation`, Theorems 2–3 (`exists_linearFormSidon_perturbation`, `exists_linearFormSidon_tendsto_sub` and `_withAbs` forms), and `PiLp 1` witness |
| [`Padic.lean`](Papers/arxiv_2101_01034/Padic.lean) | Sec. 5 (`main.tex:863–982`) | Lemma 4 (`infinite_padic_pairwise_disjoint_linearFormTranslate`), Theorem 4 (`exists_strictMono_linearFormSidon_padic_lt`), Theorem 5 (`exists_strictMono_linearFormSidon_padic_tendsto`), and `c = ![1, 2]` witness |
| [`Growth.lean`](Papers/arxiv_2101_01034/Growth.lean) | Sec. 6 (`main.tex:993–1236`) | `countingAbs` (`ℕ∞`), `countingInt`, `countingPosNat`, Theorem 6 (`countingAbs_pow_le_countingAbs`, `countingAbs_le_countingAbs_rpow`, `ncard_ball_le_rpow_of_finite`), `exists_coprime_int_linearForm`, Theorem 7 (`exists_countingInt_le_mul_rpow`, `isBigO_countingInt_linearFormSidon`, `isBigO_countingInt_linearFormSidon_rat`), Theorem 8 (`exists_injective_pos_linearFormSidon_growth`, `exists_injective_pnat_linearFormSidon_growth`), Theorem 9 (`exists_infinite_pos_linearFormSidon_lower_growth`), and `![3, 5, 7]` joint witness |
| [`LogPrimes.lean`](Papers/arxiv_2101_01034/LogPrimes.lean) | Sec. 7 Item 1 (`main.tex:1243–1260`) | `logPrimesSet`, `infinite_logPrimesSet`, `isLinearFormSidon_logPrimesSet_{int,coe,rat}`, and 3-element prime logarithm witness |

## Source Coverage Notes

* **Complete theorem coverage**: every formalizable definition, lemma, proposition, and theorem in Sections 1–6 and Section 7 Item 1 (`main.tex`) is faithfully formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
* **Open problems / historical remarks not formalized as theorems**:
  * Section 7 Items 2–5 (`main.tex:1261–1328`) pose open questions (Ruzsa-style constructions, polynomial/bounded perturbations in $\mathbb{Z}$, extremal size in $\{1,\dots,n\}$, Erdős–Stöhr-type $\liminf$ bounds, and inverse Sidon problems).
  * Historical remarks citing Erdős–Moser (Sec. 1, `main.tex:331–339`) and Bose–Chowla / Erdős–Stöhr (Sec. 6, `main.tex:1028–1046`) serve as background motivation rather than new results proved in this paper.
* **Formalization conventions** (every compiled theorem and lemma statement in `arXiv:2101.01034v3` holds as mathematically intended):
  * Running convention $h \ge 1$ (`main.tex:181`) is stated explicitly (`hh : 0 < h`) where $1/h$ or $2h - 1$ appears.
  * For Theorem 8 (`main.tex:1134–1143`), both the `0`-indexed `ℕ` sequence (`exists_injective_pos_linearFormSidon_growth`) and the `1`-indexed `ℕ+` sequence (`exists_injective_pnat_linearFormSidon_growth`, matching $a_1 = 1$ and $a_{k+1} \le 4^h k^{2h-1} + k$ directly) are provided.
  * `countingAbs` uses `Set.encard` in `ℕ∞` to avoid `Set.ncard`'s `0`-junk value on infinite balls (such as $\mathbb{Q}$), and `ncard_ball_le_rpow_of_finite` includes the corresponding ball-finiteness guard.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2101_01034
```
