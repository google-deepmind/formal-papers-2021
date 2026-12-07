# Formalization of arXiv:2102.08627 — *Dynamical behavior of alternate base expansions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Dynamical behavior of alternate base expansions*
- **Author(s)**: Émilie Charlier, Célia Cisternino, Karma Dajani
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.08627v1 (`arXiv:2102.08627v1`); DOI: https://doi.org/10.1017/etds.2021.161; Ergodic Theory and Dynamical Systems
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

- **Paper**: Émilie Charlier, Célia Cisternino, and Karma Dajani, *Dynamical behavior of alternate base expansions* ([arXiv:2102.08627v1](https://arxiv.org/abs/2102.08627), DOI `10.1017/etds.2021.161`)
- **Source**: `Charlier-Cisternino-Dajani.tex`
- **Root module**: `Papers/arxiv-2102.08627.lean` (`Papers.arxiv_2102_08627`)
- **Upstream `PaperLib` Foundations Used**:
  - `PaperLib.Dynamics.Ergodic.Exactness`
  - `PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic`
  - `PaperLib.Dynamics.IntervalMap.BetaTransformation`
  - `PaperLib.Dynamics.IntervalMap.CantorRealBase`
  - `PaperLib.Dynamics.IntervalMap.AlternateBase`
  - `PaperLib.Dynamics.IntervalMap.PiecewiseMonotone`
  - `PaperLib.Dynamics.IntervalMap.BranchEntropy`
  - `PaperLib.Dynamics.IntervalMap.LasotaYorke.{LowerBound,ConvexBranch,ConvexMap}`
  - `PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Highlights & Architectural Design

1. **Canonical Upstream Carriers**:
   - Reuses `Dynamics.betaMap` (`PaperLib.Dynamics.IntervalMap.BetaTransformation`), `Numeration.{baseProd,IsCantorRep,IsCantorBase,HasDivergentProd}` (`PaperLib.Dynamics.IntervalMap.CantorRealBase`), `Dynamics.alternateBaseMap` (`PaperLib.Dynamics.IntervalMap.AlternateBase`), Rokhlin exactness (`PaperLib.Dynamics.Ergodic.Exactness`), Lasota–Yorke Theorem 4 (`PaperLib.Dynamics.IntervalMap.LasotaYorke.ConvexMap`), Kolmogorov–Sinai entropy (`PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic`, `PaperLib.Dynamics.IntervalMap.BranchEntropy`), and Birkhoff's pointwise ergodic theorem (`PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic`).
2. **Complete Proofs of All Cited External Results Under Standard Lean Axioms**:
   - Every cited theorem is proved unconditionally under standard Lean axioms:
     - **Lasota–Yorke (1982) Theorem 4**: proved in `PaperLib.Dynamics.IntervalMap.LasotaYorke.ConvexMap`.
     - **Góra's (2009) explicit density formula** (Proposition 25): proved directly via Perron–Frobenius action on step indicators `[0, u]` and fixed-point uniqueness (`PiecewiseLinearComp.lean`, `CompositionDynamics.lean`).
     - **Rokhlin entropy $\log(\beta_{n-1}\cdots\beta_0)$** (Theorem 14, Theorem 2): proved from `PaperLib.Dynamics.IntervalMap.BranchEntropy` (`CompositionDynamics.lean`).
     - **Abramov / fiber-splitting entropy $\frac{1}{p}\log(\beta_{p-1}\cdots\beta_0)$** (Proposition 21): proved directly via fiber-splitting partition entropy and the Kolmogorov–Sinai iterate law (`SystemTransport.lean`, `AlternateBaseDynamics.lean`).
3. **Full Coverage of All Sections & Worked Examples**:
   - Real, Cantor, and alternate-base greedy/lazy algorithms and transformations (`RealAndCantorBase.lean`, `AlternateBase.lean`), including the harmonic Cantor base $1 + 1/(n+1)$, the $\varphi^2$ real-base examples, and the $\bigl(\frac{1+\sqrt{13}}{2}, \frac{5+\sqrt{13}}{6}\bigr)$ first-five-digit computations.
   - Alternate-base invariant measure $\mu_{\boldsymbol{\beta}}$, equivalence with $\lambda_p$, ergodicity, non-exactness for $p > 1$, Radon–Nikodym density, and Birkhoff almost-everywhere digit frequencies (`AlternateBaseDynamics.lean`).
   - Extended greedy, lazy (extended and core), greedy $\boldsymbol{\beta}$-shift (including non-surjectivity of $\psi_{\boldsymbol{\beta}}$ for every alternate base), real-base $\beta$-shift, and lazy $\boldsymbol{\beta}$-shift measurable isomorphisms (`ShiftAndConjugacy.lean`, `DynamicalIsomorphisms.lean`).
   - Pedicini allowable digit sets, dual digit sets, greedy–lazy conjugacy, product-base comparison theorems (Lemma 41, Proposition 43, Proposition 44, Theorem 45, Proposition 50, Corollary 51), and all worked examples (`AllowableDigitSet.lean`, `ProductDigitComparison.lean`).

## Source-to-Lean Correspondence

All paper declarations below live in `namespace Papers.arxiv_2102_08627`.

| Paper Item (`arXiv:2102.08627v1`) | Primary Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 2.2 (Theorem 2, Remark 3, $T_\beta$, $L_\beta$, Example 1) | `RealAndCantorBase.lean`, `CompositionDynamics.lean` | `extBetaMap`, `lazyBetaMap`, `lazyBetaDigit`, `lazyBetaDigit_isLeast`, `existsUnique_realBetaMeasure`, `kolmogorovSinaiEntropy_realBetaMeasure`, `betaMap_nonsingular_leb` |
| Sec. 3 (Proposition 7, Proposition 9, Proposition 11, Example 6, Example 10) | `RealAndCantorBase.lean`, `AlternateBase.lean` | `seqGreedyCompose_eq_of_isGreatest`, `extAltBetaMap_iterate_snd_eq_of_isGreatest`, `lazyAltBetaMap_iterate_snd_eq_of_isLeast`, `lazyAltDigit_isLeast`, `lazy_tail_shift_counterexample_racine13`, `racine13Base`, `greedyDigits_racine13Base_golden`, `lazyDigits_racine13Base_golden` |
| Sec. 4.1 (Theorem 12, Lemma 13, Theorem 14, Corollary 15) | `LasotaYorke/ConvexMap.lean`, `PiecewiseLinearComp.lean`, `CompositionDynamics.lean` | `Dynamics.IsLasotaYorkeMap.existsUnique_invariant_ac_probMeasure`, `IsConstSlopePartitionMap.exists_comp`, `existsUnique_seqGreedyMeasure`, `isExact_seqGreedyMeasure`, `kolmogorovSinaiEntropy_seqGreedyMeasure`, `leb_eq_zero_or_one_of_preimage_seqGreedyCompose` |
| Sec. 4.1 (Lemma 16, Proposition 17, Corollary 18, Proposition 19, Lemma 20, Proposition 21, Proposition 22, Theorem 23, non-exactness) | `SystemTransport.lean`, `AlternateBaseDynamics.lean` | `altFiberMeasure_eq_map`, `measurePreserving_altBetaIcoMap`, `altInvMeasure_equiv_altLebMeasure`, `isMeasurablyIsomorphic_induced_slice`, `kolmogorovSinaiEntropy_altBetaIcoMap`, `global_theorem_alternateBase`, `not_isExact_altBetaIcoMap_of_one_lt` |
| Sec. 4.2 (Theorem 24) | `DynamicalIsomorphisms.lean` | `isMeasurablyIsomorphic_greedy_extended`, `global_theorem_alternateBase_extended`, `extAltInvMeasure_eq_withDensity`, `extAltInvDensity_eq_zero_of_one_le` |
| Sec. 4.3 (Proposition 25, Lemma 27, Proposition 28, Example 26) | `PiecewiseLinearComp.lean`, `CompositionDynamics.lean`, `AlternateBaseDynamics.lean` | `constSlopePF_goraUnnormDensity_ae_eq`, `goraDensity_eq_seqGreedyMeasure`, `seqGreedyMeasure_racine13Base_density`, `seqGreedyMeasure_racine13Base_Ico`, `integral_altLebMeasure_slice`, `altInvMeasure_eq_withDensity` |
| Sec. 4.4 (Proposition 29) | `AlternateBaseDynamics.lean` | `ae_tendsto_digit_frequency_greedyAlt`, `ae_tendsto_digit_frequency_greedyAlt_Ico` |
| Sec. 5 (Theorem 30, Theorem 31, Theorem 32, Remark 33) | `ShiftAndConjugacy.lean`, `DynamicalIsomorphisms.lean` | `altConjMeasurableEquiv`, `lazyAltDigit_sub_eq_ceil_sub_one_sub_greedyDigit`, `isomorphism_greedy_lazy`, `global_theorem_lazy_extended`, `global_theorem_lazy_core` |
| Sec. 6 (Lemma 34, Theorem 35, Theorem 37, Remark 38) | `ShiftAndConjugacy.lean`, `DynamicalIsomorphisms.lean` | `wordShift_mem_altShiftSetShift_succ`, `not_surjOn_altCodingMap`, `isomorphism_greedy_shift`, `global_theorem_altShift`, `isomorphism_realBeta_shift`, `isomorphism_greedyShift_lazyShift`, `isomorphism_lazyCore_lazyShift` |
| Sec. 7.1 (Eq. (10), Example 39, Example 40) | `AllowableDigitSet.lean` | `IsAllowableDigitSet`, `dualDigitSet`, `lazyDigitMap_conj_greedyDigitMap`, `goldenGreedyDigitSet`, `goldenLazyDigitSet` |
| Sec. 7.2 (Lemma 41, Lemma 42, Proposition 43, Proposition 44, Theorem 45, Proposition 50, Corollary 51, worked examples) | `ProductDigitComparison.lean` | `isAllowableDigitSet_altDigitSet`, `one_le_of_mem_altDigitSet_pos`, `greedyDigitMap_le_extAltBetaMap_iterate_p`, `greedyDigitMap_eq_extAltBetaMap_iff_lazy`, `greedyDigitMap_eq_extAltBetaMap_of_monotone`, `isLexMonotoneAltDigitEval_iff`, `greedyDigitMap_eq_extAltBetaMap_finTwo`, `threeHalvesFourBase_greedy_eq`, `sqrt567Base_greedy_eq_on_unit`, `sqrt567Base_greedy_ne` |

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv-2102.08627.lean` | 195 |
| `Papers/arxiv-2102.08627/AllowableDigitSet.lean` | 1,361 |
| `Papers/arxiv-2102.08627/RealAndCantorBase.lean` | 1,209 |
| `Papers/arxiv-2102.08627/AlternateBase.lean` | 1,320 |
| `Papers/arxiv-2102.08627/PiecewiseLinearComp.lean` | 1,477 |
| `Papers/arxiv-2102.08627/ShiftAndConjugacy.lean` | 1,137 |
| `Papers/arxiv-2102.08627/ProductDigitComparison.lean` | 1,485 |
| `Papers/arxiv-2102.08627/SystemTransport.lean` | 860 |
| `Papers/arxiv-2102.08627/CompositionDynamics.lean` | 950 |
| `Papers/arxiv-2102.08627/AlternateBaseDynamics.lean` | 877 |
| `Papers/arxiv-2102.08627/DynamicalIsomorphisms.lean` | 890 |

## Formalization Notes

- **Section 3.2, displayed lazy equivalence (`Charlier-Cisternino-Dajani.tex:625`, `arXiv:2102.08627v1`)**: The displayed reformulation of the lazy-algorithm tail inequality prints $\sum_{n=0}^N \frac{a_n}{\prod_{k=0}^n \beta_k} + \frac{x_{\boldsymbol{\beta}^{(N)}}}{\prod_{k=0}^N \beta_k} \ge x$, using the $N$-th shift $x_{\boldsymbol{\beta}^{(N)}}$ instead of the $(N+1)$-th shift $x_{\boldsymbol{\beta}^{(N+1)}}$ required by the tail sum $\sum_{n=N+1}^{\infty} \frac{\lceil \beta_n \rceil - 1}{\prod_{k=0}^n \beta_k} = \frac{x_{\boldsymbol{\beta}^{(N+1)}}}{\prod_{k=0}^N \beta_k}$. On `racine13Base` $\boldsymbol{\beta} = \bigl(\frac{1+\sqrt{13}}{2}, \frac{5+\sqrt{13}}{6}\bigr)$ at $N = 0$ and $x = x_{\boldsymbol{\beta}^{(1)}} / \beta_0 \in (0, x_{\boldsymbol{\beta}}]$, the printed inequality fails for $a_0 = 0$ because $x_{\boldsymbol{\beta}^{(0)}} < x_{\boldsymbol{\beta}^{(1)}}$, whereas the defining tail-sum inequality holds (`Papers.arxiv_2102_08627.lazy_tail_shift_counterexample_racine13`, proved under standard Lean axioms). We formalize the repaired equivalence with $x_{\boldsymbol{\beta}^{(N+1)}}$ in `Papers.arxiv_2102_08627.lazyAltDigit_isLeast` and `Papers.arxiv_2102_08627.lazyAltDigit_isLeast_tsum`, and every numbered theorem, proposition, lemma, and corollary in the paper holds as stated.
