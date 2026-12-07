# On the Hardness of the Determinant: Sum of Regular Set-Multilinear Circuits (`arXiv:2109.10094`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, theorems, and corollaries
of S. Raja and Sumukha Bharadwaj G V, *On the Hardness of the Determinant: Sum of Regular
Set-Multilinear Circuits* (`arXiv:2109.10094`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) over arbitrary commutative rings `K`.

## Source & Attribution

- **Title**: *On the Hardness of the Determinant: Sum of Regular Set-Multilinear Circuits*
- **Author(s)**: S Raja, Sumukha Bharadwaj G V
- **Copyright**: Copyright © 2021 S Raja, Sumukha Bharadwaj G V (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.10094 (`arXiv:2109.10094v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The formalization builds on canonical upstream arithmetic circuit, set-multilinear polynomial, and
Erdős–Szekeres foundations in `Cslib` and `CslibFrontier` (`Cslib.Circuits.Circuit`,
`arithSignature`, `Circuit.polynomial`, `Circuit.noncommPolynomial`, `Circuit.innerSize`,
`genericMatrix`, `detFamily`, `permFamily`, `VP`, `MvPolynomial.IsSetMultilinear`, and
`exists_strictMonoOn_or_strictAntiOn_of_mul_lt`), and proves Theorem 10 of Arvind and Srinivasan
(STOC 2010) unconditionally from first principles.

- `Papers/arxiv_2109_10094/Defs.lean`: Contiguous permutation intervals (`RegInterval`), bottom-up
  interval semantics (`wireInterval`), syntactic regular set-multilinear circuits
  (`IsRegularSetMultilinear`, `RegularCircuit`), determinant and permanent expansions, Facts 1–3,
  noncommutative Cayley determinant and permanent (`cayleyDet`, `cayleyPerm`), semantic
  set-multilinearity (`IsRegularSetMultilinear.isSetMultilinear_polynomial`), and abelianization
  injectivity on ordered set-multilinear words
  (`IsRegularSetMultilinear.noncommPolynomial_eq_cayleyDet`).
- `Papers/arxiv_2109_10094/CayleyReduction.lean`: Unconditional proof of Theorem 2 (Theorem 10 of
  Arvind–Srinivasan, `arvind_srinivasan_theorem10`) via `n × n` matrix-unit block interleaving
  (`asSubst`, `lift_asSubst_cayleyDet`) and matrix-algebra circuit simulation, together with its
  regular set-multilinear refinement (`regular_cayleyDet_to_cayleyPerm`) under `RegInterval.half`.
- `Papers/arxiv_2109_10094/Transformations.lean`: Reversal Lemma (`reversal_lemma`), Composition
  Lemmas for 2 and `k` circuits (`composition_lemma_two`, `composition_lemma_two_root_scaled`,
  `composition_lemma_k`, and `lemma3_literal_counterexample`), same-ordering merging
  (`sumSamePermRegularCircuits`), and the `d - 1 ≤ innerSize` bound
  (`sub_one_le_innerSize_of_regular`).
- `Papers/arxiv_2109_10094/Restriction.lean`: Principal submatrix projection (`submatrixSubst`,
  `projection_submatrixSubst_det`, `projection_submatrixSubst_permanent`), induced ordering
  (`inducedPerm`), constant-folding circuit restriction (`restrictRegularCircuit`), and degree
  restriction (`restrict_regular_det`, `restrict_regular_perm`).
- `Papers/arxiv_2109_10094/MainTheorems.lean`: Erdős–Szekeres theorem (`erdos_szekeres`,
  `perm_exists_monotone_subseq`), sum-of-`k` determinant collapse
  (`theorem4_sum_of_k_regular_det`, `theorem4_sum_of_k_regular_det_real`), sum-of-2 determinant to
  permanent (`theorem3_sum_of_two_regular_det_to_perm`), Corollary 1
  (`corollary1_sum_of_k_regular_det_to_perm`), the `VP` complexity implication
  (`permFamily_mem_VP_of_sum_regular_det`), and concrete non-vacuity witnesses
  (`nonvacuity_two_regular_det`, `nonvacuity_cayleyDet_circuit`).
- `Papers/arxiv_2109_10094.lean`: Top-level re-export umbrella.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2109_10094.*`) |
| :--- | :--- |
| Definition 1 (`main.tex:164-167`) | `RegInterval`, `wireInterval`, `IsRegularSetMultilinear`, `RegularCircuit` |
| Definition 2 (`main.tex:196-206`) | `det_genericMatrix_eq_sum`, `permanent_genericMatrix_eq_sum`, `cayleyDet`, `cayleyPerm` |
| Theorem 1 / [ES35] (`main.tex:210-212`) | `erdos_szekeres`, `perm_exists_monotone_subseq` |
| Facts 1–3 (`main.tex:214-216`) | `fact1_det_mul`, `fact2_det_permMatrix`, `fact3_sign_mul` |
| Theorem 2 / Theorem 10 of [AS10] (`main.tex:243-245`) | `arvind_srinivasan_theorem10`, `regular_cayleyDet_to_cayleyPerm` |
| Lemma 1 / `lem:reverse` (`main.tex:253-257`) | `reversal_lemma` |
| Lemma 2 / `lem:composition` (`main.tex:287-290`) | `composition_lemma_two_signed`, `composition_lemma_two_root_scaled`, `composition_lemma_two` |
| Theorem 3 (`main.tex:325-327`) | `theorem3_sum_of_two_regular_det_to_perm` |
| Lemma 3 (`main.tex:349-351`) | `lemma3_literal_counterexample`, `composition_lemma_k_signed`, `composition_lemma_k` |
| Theorem 4 (`main.tex:355-357`) | `theorem4_sum_of_k_regular_det`, `theorem4_sum_of_k_regular_det_real` |
| Corollary 1 (`main.tex:391-394`) | `corollary1_sum_of_k_regular_det_to_perm`, `permFamily_mem_VP_of_sum_regular_det` |

## Formalization Notes

1. **Sign factor in Lemma 3 (`main.tex:349-351`, `arXiv:2109.10094`)**: Unlike the proof of
   Lemma 2 (`main.tex:296`), the literal statement of Lemma 3 defines `C'` solely as the sum of
   the row-substituted circuits `C_r^{τ(σ_r)}` (substituting `x_{τ(i), j}` for `x_{i, j}`) and
   omits multiplying by `sgn(τ)` when `sgn(τ) = -1`. Over any ring where `2 ≠ 0` and for any odd
   permutation `τ`, the substituted sum computes `-DET_n(X) ≠ DET_n(X)`. The compiling witness
   `Papers.arxiv_2109_10094.lemma3_literal_counterexample` demonstrates this over `ℚ` for `n = 2`,
   `k = 2`, and `τ = Equiv.swap 0 1`. The repaired statements `composition_lemma_k_signed`
   (computing `sgn(τ) • DET_n` with identical size) and `composition_lemma_k` (incorporating
   `sgn(τ)` scaling to recover `DET_n`) capture the intended result.
2. **Size accounting under sign correction in Lemma 2 (`main.tex:287-296`) and Theorem 4
   (`main.tex:355-357`)**: In the proof of Lemma 2 (`main.tex:296`), multiplying the root of
   `Ĉ₁ + Ĉ₂` by `-1` adds one internal multiplication gate (`innerSize ≤ s + 1`, plus one constant
   leaf `-1`), formalized as `composition_lemma_two_root_scaled`, though placing a multiplication
   gate above the top addition gate departs slightly from a literal top-level sum `C₁' + C₂'`.
   Distributing `sgn(τ)` into each summand preserves the literal sum-of-regular form at cost at
   most `+1` inner gate per summand (`composition_lemma_two`, `composition_lemma_k`). In Theorem 4
   (`theorem4_sum_of_k_regular_det`), deferring the single `sgn(τ)` multiplication until after all
   `k` summands merge into one regular set-multilinear circuit yields `innerSize ≤ s + 1` (matching
   the stated `s + 1` bound for internal arithmetic gates, and `size ≤ t + 2` when constant leaves
   are also counted).
3. **Floor/parity conventions (`main.tex:223, 326, 389, 392`)**: Following the paper's convention
   ignoring floors for readability, Theorem 3 and Corollary 1 are stated for the exact integer
   degrees `Nat.sqrt n / 2` and `⌊n ^ (1 / 2 ^ (k - 1)) / 2⌋₊`, derived via the exact
   integer-power Erdős–Szekeres bound `n ≤ d ^ (2 ^ (k - 1))` and principal submatrix restriction
   to even degree `2 * m ≤ d`.
4. **General ring coefficients**: Every result holds over an arbitrary commutative ring `K`
   (including characteristic `2`, since `sgn(σ)^2 = 1` in `ℤˣ` and no divisions are performed),
   generalizing the paper's field hypothesis `𝔽`.
