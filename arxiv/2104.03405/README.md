# Rational Approximations to Two Irrational Numbers (`arXiv:2104.03405v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikita Shulga's paper *"Rational approximations to two irrational numbers"* (`arXiv:2104.03405v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero conditional conjecture hypotheses.

## Formalization Notes

- **Title**: *Rational approximations to two irrational numbers*
- **Author**: Nikita Shulga
- **Source**: `arXiv:2104.03405v2` (https://arxiv.org/abs/2104.03405; DOI: https://doi.org/10.2140/moscow.2022.11.1)

None.

## Source & Attribution

- **Title**: *Rational approximations to two irrational numbers*
- **Author(s)**: Nikita Shulga
- **Copyright**: Copyright © 2021 Nikita Shulga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.03405 (`arXiv:2104.03405` / `arXiv:2104.03405v2`); DOI: https://doi.org/10.2140/moscow.2022.11.1; Moscow J. Comb. Number Th. 11 (2022) 1-10 (Rank #128)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, auxiliary lemma, introductory theorem/corollary, and main result of `arXiv:2104.03405v2` is formalized inside `namespace Papers.arxiv_2104_03405` on canonical `Mathlib`, `TauCeti`, and `PaperLib` continued-fraction and Diophantine-approximation carriers (`Real.distInt`, `Real.convergent`, `Real.goldenRatio`, `Dynamics.convDen`, `Dynamics.cfPartQuotNat`, `Dynamics.cfIter`, `GenContFract.continuant`, `GenContFract.infEvalInt`). All declarations depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In addition to Shulga's main theorem (both the sharp lower bound with constant $C = \sqrt{5}(1 - \sqrt{\phi})$ and its optimality construction), the formalization proves the introductory results of Dubickas (`Theorem A`) and Moshchevitin (`Theorem B` and `Corollary A`) directly under standard Lean axioms.

## Module Structure

- `Papers/arxiv_2104_03405.lean`: top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2104_03405/Defs.lean`: constants `tau`, `phi`, `moshK`, `shulgaC` and their algebraic relations; irrationality measure function `irrationalityMeasure` and reciprocal difference `diffRecip`; Minkowski upper bound (`irrationalityMeasure_le_inv`), convergent-denominator realization (`irrationalityMeasure_eq_abs_convergent`), and complete-quotient reciprocal identities (`inv_irrationalityMeasure_eq_cfIter`, `inv_irrationalityMeasure_eq_succ_add_div`, `cfXi_ratio`).
- `Papers/arxiv_2104_03405/Auxiliary.lean`: continuant-Fibonacci identities (`continuant_append_eq_fib`, `convDen_succ_append_replicate_one`), canonical finite continued-fraction uniqueness (`normCFPair`, `finEvalList_eq_iff_norm`), finiteness of shared convergent-denominator pairs (`lemma_conseq`, `lemma_conseq_one`), and interval-splitting reciprocal lower bound (`lemma_xd`).
- `Papers/arxiv_2104_03405/Word.lean`: ordered union enumeration `cfWordVal` and infinite word `cfWord` over `CfWordLetter` (`B`, `Q`, `T`) on $D_\alpha \cup D_\beta$, swap symmetry, `B`-letter transitions, and gap extraction (`case_one_two_gap_of_infinite`).
- `Papers/arxiv_2104_03405/Alternation.lean`: `QQ` and `TT` run-start extraction (`cfWord_inf_QQ_start`, `cfWord_inf_TT_start`) and eventual strict alternation of convergent denominators (`cfWord_eventually_alternating`).
- `Papers/arxiv_2104_03405/LowerBound.lean`: Section 3 proof of the main inequality, including partial-quotient forcing (`lemma_one_first`, `lemma_one_second`, `lemma_one`), non-shared and shared convergent-denominator contradictions (`case_one_one_left`, `case_one_one_right`, `case_one_two_contradiction`), golden-ratio tail subword finiteness (`lemma_qqtt`, `case_two_contradiction`), and Shulga's main theorem (`theorem_one_part_one`, `theorem_one`).
- `Papers/arxiv_2104_03405/Optimality.lean`: Section 4 optimality construction, including coprime linear approximation to $\sqrt{\tau}$ (`exists_coprime_int_add_mul_phi_approx`), Fibonacci-type sequence `fibShiftSeq`, construction of $\theta = [0; b_1, \dots, b_w, \overline{1}]$, and optimality of `shulgaC` (`theorem_one_part_two`).
- `Papers/arxiv_2104_03405/Moshchevitin.lean`: proofs of Moshchevitin's oscillation bound (`theorem_B`), linear reciprocal-difference corollary (`corollary_A_of_theorem_B`, `corollary_A`), Dubickas's unboundedness theorem (`theorem_A`, `theorem_A_not_isBounded`), and concrete intended-domain specializations on $(\sqrt{2}, \tau)$ (`sqrt_two_and_tau_hypotheses`, `sqrt_two_tau_unbounded_diffRecip`, `sqrt_two_tau_shulga_lower_bound`).

## Correspondence Table

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2104_03405`) | Module |
|:--- |:--- |:--- |
| Equation `(1)` (``) | `irrationalityMeasure_eq_abs_convergent`, `irrationalityMeasure_eq_distInt_convDen` | `Defs.lean`, `LowerBound.lean` |
| Equation `(2)` (``) | `irrationalityMeasure_le_inv` | `Defs.lean` |
| Equation `(3)` (``) | `diffRecip`, `diffRecip_def`, `abs_diffRecip_eq` | `Defs.lean` |
| Theorem A (``) | `theorem_A`, `theorem_A_not_isBounded` | `Moshchevitin.lean` |
| Equations `(4)`–`(7)` (``–``) | `tau`, `phi`, `moshK`, `shulgaC`, `shulgaC_eq_moshK_mul` | `Defs.lean` |
| Theorem B (``, `\eqref{mosh1}`) | `theorem_B` | `Moshchevitin.lean` |
| Corollary A (``) | `corollary_A_of_theorem_B`, `corollary_A` | `Moshchevitin.lean` |
| Theorem 1 (``, Part 1 & Part 2) | `theorem_one_part_one`, `theorem_one_part_two`, `theorem_one` | `LowerBound.lean`, `Optimality.lean` |
| Equations `(11)`–`(12)` (``, ``) | `inv_irrationalityMeasure_eq_cfIter`, `inv_irrationalityMeasure_eq_succ_add_div` | `Defs.lean` |
| Lemma 2.1 (``) | `lemma_conseq`, `lemma_conseq_pairs` | `Auxiliary.lean`, `LowerBound.lean` |
| Lemma 2.2 (``) | `lemma_conseq_one`, `lemma_conseq_one_pairs` | `Auxiliary.lean`, `LowerBound.lean` |
| Lemma 2.3 (``) | `lemma_xd` | `Auxiliary.lean` |
| Equation `(13)` (``) | `continuant_append_eq_fib`, `convDen_succ_append_replicate_one` | `Auxiliary.lean` |
| Lemma 3.1 (``, `\eqref{first}`, `\eqref{second}`) | `lemma_one_first`, `lemma_one_second`, `lemma_one` | `LowerBound.lean` |
| Lemma 3.2 (``) | `lemma_qqtt` | `LowerBound.lean` |
