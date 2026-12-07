# `arxiv-2102.04197`: Concerning Three Classes of Non-Diophantine Arithmetics

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Michele Caprio, Andrea Aveni, and Sayan Mukherjee,
> *Concerning three classes of Non-Diophantine arithmetics*,
> `arXiv:2102.04197v3` (`Template.tex`).

All sound definitions, lemmas, propositions, and theorems in the compiled source are formalized
with zero `sorry`s, alongside formal standard-Lean-axiom disproofs and sharp positive repairs for
the claims noted in [`## Formalization Notes`](#formalization-notes).

## Source & Attribution

- **Title**: *Concerning three classes of non-Diophantine arithmetics*
- **Author(s)**: Michele Caprio, Andrea Aveni, Sayan Mukherjee
- **Copyright**: Copyright © 2021 Michele Caprio, Andrea Aveni, Sayan Mukherjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.04197 (`arXiv:2102.04197v3`); DOI: https://doi.org/10.2140/involve.2022.15.763; Involve 15 (2022) 763-774
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Formalization uncovered four mathematical claims in the compiled source (`arXiv:2102.04197v3`,
`Template.tex`) that fail as stated and admit formal
standard-Lean-axiom disproofs together with sharp positive repairs (all downstream results in the
paper remain valid and are formally proved without conditional wrappers):

1. **Carrier characterization (``, Template.tex:233, Section 3 Template.tex:570,
   Table 1 Template.tex:178, `arXiv:2102.04197v3`)**:
   - The binary closure conditions `(i)–(iii)` alone (`Papers.arxiv_2102_04197.IsClassAMCarrier`
     and `Papers.arxiv_2102_04197.IsClassABoxMCarrier`) are satisfied by $[0, 1] \cap \mathbb{Q}$
     and $[-1, 1] \cap \mathbb{Q}$, which omit $\sqrt{2}/2$: disproved by
     `Papers.arxiv_2102_04197.rationalUnitIcc_isClassAMCarrier`,
     `Papers.arxiv_2102_04197.rationalUnitIcc_ne_Icc`,
     `Papers.arxiv_2102_04197.exists_isClassAMCarrier_ne_Icc`,
     `Papers.arxiv_2102_04197.not_forall_isClassAMCarrier_eq_Icc`,
     `Papers.arxiv_2102_04197.rationalNegOneOneIcc_isClassABoxMCarrier`,
     `Papers.arxiv_2102_04197.rationalNegOneOneIcc_ne_Icc`, and
     `Papers.arxiv_2102_04197.not_forall_isClassABoxMCarrier_eq_Icc`.
   - **Sharp repair**: Because the proof at `Template.tex:237` invokes closure under arbitrary
     $\oplus$-summations, adding closure under limits of $\oplus$-series (resp. $\boxplus$-series)
     recovers $A_M = [0, M]$ (`Papers.arxiv_2102_04197.eq_Icc_of_isClassAMCarrier_of_seriesClosed`)
     and $A_{-M,M} = [-M, M]$
     (`Papers.arxiv_2102_04197.eq_Icc_of_isClassABoxMCarrier_of_seriesClosed`).

2. **Semiring and multiplicative associativity claims for $\mathbf{A}_M$ (Abstract
   Template.tex:126, Section 1 Template.tex:166, Table 1 Template.tex:181, Section 2
   Template.tex:250, `arXiv:2102.04197v3`)**:
   - **Distributivity**: Left distributivity of $\otimes$ over $\oplus$ fails for every $M \ge 1$
     at $(1/2, M, M)$ ($M/2 \neq M$), so no `Semiring` realizes $(\oplus, \otimes)$: disproved by
     `Papers.arxiv_2102_04197.not_leftDistrib_am` and
     `Papers.arxiv_2102_04197.not_exists_semiring_am`.
   - **Multiplicative associativity**: $\otimes$ is associative on $[0, M]$ ($M \ge 1$) **if and
     only if** $M = 1$, failing for every $M > 1$ at $(M, M, 1/M)$: disproved and characterized by
     `Papers.arxiv_2102_04197.not_amMul_assoc`,
     `Papers.arxiv_2102_04197.not_exists_commMonoidWithZero_am`, and
     `Papers.arxiv_2102_04197.amMul_assoc_iff`.
   - **Sharp repairs**: `Papers.arxiv_2102_04197.amAddCommMonoid`,
     `Papers.arxiv_2102_04197.amMulZeroOneClass`,
     `Papers.arxiv_2102_04197.amCommMonoidWithZeroOne` ($M = 1$),
     `Papers.arxiv_2102_04197.amMul_amAdd_le` (unconditional subdistributivity),
     `Papers.arxiv_2102_04197.amMul_amAdd_of_add_le` (exact distributivity when $b + c \le M$),
     `Papers.arxiv_2102_04197.amMul_assoc_of_one_le`, and
     `Papers.arxiv_2102_04197.amMul_assoc_of_mul_le`.

3. **Semiring claim for $\mathbf{B}_M$ and $\overline{\mathbb{R}}$ (Abstract Template.tex:126,
   Section 1 Template.tex:170, Table 1 Template.tex:181, Section 4 Template.tex:673,
   Template.tex:721, `arXiv:2102.04197v3`)**:
   - Distributivity fails at $(0, f(1), f(-1))$ and no `Semiring` structure on `EReal` or `[0, M]`
     can simultaneously extend real arithmetic at $\{0, 1, -1\}$ and satisfy
     $+\infty + (+\infty) = +\infty$ and $(-1) \cdot (+\infty) = -\infty$: disproved by
     `Papers.arxiv_2102_04197.not_leftDistrib_bm`,
     `Papers.arxiv_2102_04197.not_exists_semiring_bm`,
     `Papers.arxiv_2102_04197.not_exists_semiring_ereal_extending_real`, and
     `Papers.arxiv_2102_04197.not_exists_semiring_bm_extending_real`.
   - **Sharp repairs**: `Papers.arxiv_2102_04197.bmAddCommMonoid`,
     `Papers.arxiv_2102_04197.bmCommMonoidWithZero`,
     `Papers.arxiv_2102_04197.bmMul_bmAdd_of_zeroBM_le`,
     `Papers.arxiv_2102_04197.bmAdd_bmMul_of_zeroBM_le`,
     `Papers.arxiv_2102_04197.bmMul_bmAdd_of_zeroBM_le_of_lt_top`, and
     `Papers.arxiv_2102_04197.bmAdd_bmMul_of_zeroBM_le_of_lt_top`.

4. **Universal heap absorption $M \dotplus a = M$ for all $a \in B_M$ (Section 4
   Template.tex:725, `arXiv:2102.04197v3`)**:
   - Under Mathlib's canonical `EReal` addition (`⊤ + ⊥ = ⊥`), evaluating at $a = 0$
     (`Papers.arxiv_2102_04197.botBM`) gives $M \dotplus 0 = 0 \neq M$: disproved by
     `Papers.arxiv_2102_04197.bmAdd_top_bot`,
     `Papers.arxiv_2102_04197.bmAdd_top_bot_ne_top`, and
     `Papers.arxiv_2102_04197.not_forall_bmAdd_top_eq_top`.
   - **Sharp repairs**: `Papers.arxiv_2102_04197.bmAdd_top_iff_ne_bot`
     ($M \dotplus a = M \iff a \neq 0$), `Papers.arxiv_2102_04197.bmAdd_top_of_ne_bot`,
     `Papers.arxiv_2102_04197.bmAdd_top_of_pos`, `Papers.arxiv_2102_04197.bmAdd_top_top`, and
     `Papers.arxiv_2102_04197.bmIterateAdd_top`.

- **Minor typographical and domain clarifications (compiled source)**:
  - `Template.tex:229`: upper index of the finite sum prints $\sum_{n=1}^n x_n$ for
    $\sum_{n=1}^k x_n$; formalized in `Papers.arxiv_2102_04197.coe_amPartialSum`.
  - `Template.tex:230`: prints "imposing on $M$ the relative topology" (meaning $A_M$).
  - `Template.tex:243`: greedy digit recursion prints $m x^j$ instead of $m x^{j+1}$; formalized
    with $x^{n+1}$ in `eq_Icc_of_isClassAMCarrier_of_seriesClosed`.
  - `Template.tex:570`: the non-associativity counterexample $-2 \boxplus (M \boxplus 1) \neq
    (-2 \boxplus M) \boxplus 1$ tacitly requires $M \ge 2$ and prints the intermediate term as
    $-1 \boxplus M$ rather than $(M - 2) \boxplus 1 = M - 1$; both the universal $M \ge 1$
    counterexample `not_boxAdd_assoc` and the source $M \ge 2$ example
    `boxAdd_neg_two_counterexample` are formalized.
  - `Template.tex:583`: defines $y_n := \sum_{n \le k} x_n$ (meaning $y_k := \sum_{n=1}^k x_n$);
    formalized for arbitrary sequences (`tendsto_projABoxM_iff`), `0`-indexed partial sums
    (`tendsto_projABoxM_partialSum_iff`), and `1`-indexed `Finset.Icc 1 k` partial sums
    (`tendsto_projABoxM_partialSum_Icc_iff`).
  - `Template.tex:585–587`: $\liminf_n y_n \ge M$ and $\limsup_n y_n \le -M$ are interpreted in
    $\overline{\mathbb{R}}$ (`EReal`) so that sequences diverging to $\pm\infty$ satisfy the bounds.

## Module Layout

- [`Papers/arxiv_2102_04197.lean`](Papers/arxiv_2102_04197/): public umbrella module re-exporting all
  four components.
- [`Defs.lean`](Papers/arxiv_2102_04197/Defs.lean): Section 1 abstract prearithmetics (`Prearithmetic`), canonical Diophantine
  prearithmetics (`realPrearithmetic`, `nonnegRealPrearithmetic`, `erealPrearithmetic`), weak
  projectivity (`WeaklyProjective`, `weakProjAdd`, `weakProjMul`), projectivity (`IsProjective`),
  identity-recovery theorems (`weaklyProjective_eq_of_id`, `isProjective_eq_of_refl`), and
  `iccCompleteLinearOrder`.
- [`ClassAM.lean`](Papers/arxiv_2102_04197/ClassAM.lean): Section 2 and Table 1 column 1 (`{A_M}_{M ≥ 1}`), including
  axiomatic characterization, rational counterexample & series-closed repair, `⊕` associativity,
  `AddCommMonoid` and `MulZeroOneClass` structures, semiring and multiplicative associativity
  disproofs & repairs (`amMul_assoc_iff`, subdistributivity, bounded distributivity), heap paradox
  examples (`10^6`, `1`, `2^31 - 1`), weak projectivity wrt `ℝ≥0`, series convergence in `A_M` and
  `projAM`, and Lemma 2.4 (``: `lem1_am`, `lem1_am_Icc`).
- [`ClassABoxM.lean`](Papers/arxiv_2102_04197/ClassABoxM.lean): Section 3 and Table 1 column 2 (`{A_{-M,M}}_{M ≥ 1}`),
  including axiomatic characterization, rational counterexample & series-closed repair, clamped
  operations, failure of `⊞` associativity (`not_boxAdd_assoc` for all `M ≥ 1`, plus `M ≥ 2`
  example `boxAdd_neg_two_counterexample`) and absence of semiring, heap paradox, weak
  projectivity wrt `ℝ`, extended-real `liminf`/`limsup` convergence criterion
  (`tendsto_projABoxM_iff`), absolute & non-oscillating series convergence, failure of tail
  splitting (`exists_series_projABoxM_tail_ne`), and concrete oscillating/convergent/divergent
  witnesses.
- [`ClassBM.lean`](Papers/arxiv_2102_04197/ClassBM.lean): Section 4 and Table 1 column 3 (`{B_M}_{M > 0}`), including the
  arctangent/tangent generator pair (`fBM`, `fBMInv`), order isomorphism (`orderIsoBM`) and
  homeomorphism (`homeomorphBM`) `EReal ≃ₜ Set.Icc 0 M`, projectivity wrt `EReal`
  (`isProjective_bm`), `AddCommMonoid` and `CommMonoidWithZero` structures, semiring disproofs on
  `B_M` and `EReal` with restricted distributivity repairs, heap paradox disproof at `a = 0` with
  sharp `a ≠ 0` characterization, series convergence & absolute convergence, and nontrivial `M = 2`
  witnesses (`bm_witness_two`).

## Verification

```bash
lake build
```
