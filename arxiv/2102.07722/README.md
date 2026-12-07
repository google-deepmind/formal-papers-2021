# Expansions in Cantor Real Bases (`arXiv:2102.07722`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Émilie Charlier and Célia Cisternino, *Expansions in Cantor real bases*, Monatshefte für Mathematik (2021), [`arXiv:2102.07722`](https://arxiv.org/abs/2102.07722), DOI [`10.1007/s00605-021-01598-6`](https://doi.org/10.1007/s00605-021-01598-6).

## Formalization Notes

Recorded statement discrepancies against the compiled LaTeX source `CharlierCisternino2020.tex` (`arXiv:2102.07722`, Monatshefte für Mathematik, DOI `10.1007/s00605-021-01598-6`).

### 1. Greedy Expansion of `1` for `B = (√13, (1 + √13)/2, (5 + √13)/6, ...)` (`CharlierCisternino2020.tex:285-286`)

- **Compiled claim**: In Section 3 (Example, item 2, lines 285–286), for $\alpha = \frac{1+\sqrt{13}}{2}$, $\beta = \frac{5+\sqrt{13}}{6}$, and $\boldsymbol{\beta} = (\sqrt{13}, \alpha, \beta, \alpha, \beta, \dots)$, the paper writes $d_{\boldsymbol{\beta}}(1) = 3(10)^\omega$ (and for all $m \in \mathbb{N}$, $d_{\boldsymbol{\beta}^{(2m+1)}}(1) = 2010^\omega$ and $d_{\boldsymbol{\beta}^{(2m+2)}}(1) = 110^\omega$).
- **Note**: Running the greedy algorithm from $n = 0$ on $x = 1$ gives:
  - $d_{\boldsymbol{\beta}}(1)_0 = \lfloor \sqrt{13} \rfloor = 3$, $r_0 = \sqrt{13} - 3$;
  - $d_{\boldsymbol{\beta}}(1)_1 = \lfloor \alpha(\sqrt{13} - 3) \rfloor = \lfloor 5 - \sqrt{13} \rfloor = 1$, $r_1 = 4 - \sqrt{13}$;
  - $d_{\boldsymbol{\beta}}(1)_2 = \lfloor \beta(4 - \sqrt{13}) \rfloor = \lfloor \frac{7 - \sqrt{13}}{6} \rfloor = 0$, $r_2 = \frac{7 - \sqrt{13}}{6}$;
  - $d_{\boldsymbol{\beta}}(1)_3 = \lfloor \alpha \cdot \frac{7 - \sqrt{13}}{6} \rfloor = \lfloor \frac{\sqrt{13} - 1}{2} \rfloor = 1$, $r_3 = \frac{\sqrt{13} - 3}{2} \ne r_1$;
  - $d_{\boldsymbol{\beta}}(1)_4 = \lfloor \beta \cdot \frac{\sqrt{13} - 3}{2} \rfloor = \lfloor \frac{\sqrt{13} - 1}{6} \rfloor = 0$, $r_4 = \frac{\sqrt{13} - 1}{6}$;
  - $d_{\boldsymbol{\beta}}(1)_5 = \lfloor \alpha \cdot \frac{\sqrt{13} - 1}{6} \rfloor = \lfloor 1 \rfloor = 1$, $r_5 = 0$.

  Hence the greedy expansion terminates at step $5$:
  $$d_{\boldsymbol{\beta}}(1) = 3101010^\omega,$$
  not $3(10)^\omega$. Moreover, evaluating the periodic word $3(10)^\omega$ in $\boldsymbol{\beta}$ yields
  $$\mathrm{val}_{\boldsymbol{\beta}}(3(10)^\omega) = \frac{29 + \sqrt{13}}{9\sqrt{13}} > 1,$$
  so $3(10)^\omega$ is not even a $\boldsymbol{\beta}$-representation of $1$. The shifted expansions $d_{\boldsymbol{\beta}^{(2m+1)}}(1) = 2010^\omega$ and $d_{\boldsymbol{\beta}^{(2m+2)}}(1) = 110^\omega$ stated on line 286 are accurate.
- **Lean witnesses (`Papers/arxiv_2102_07722/PeriodicExamples.lean`)**:
  - Refutation under the exact hypotheses on $\boldsymbol{\beta}$: `Papers.arxiv_2102_07722.CantorRealBase.sqrt13AltBase_not_greedy_3_10` (proving `B.greedy 1 ≠ ultPeriodicWord [3] [1, 0] _`, `1 < B.val (ultPeriodicWord [3] [1, 0] _)`, and `¬ B.IsRep (ultPeriodicWord [3] [1, 0] _) 1`).
  - Adjusted formulation: `Papers.arxiv_2102_07722.CantorRealBase.sqrt13AltBase_greedy` (proving `B.greedy 1 = padZero [3, 1, 0, 1, 0, 1]` along with the stated odd and even shift expansions).

## Source & Attribution

- **Title**: *Expansions in Cantor real bases*
- **Author(s)**: Émilie Charlier, Célia Cisternino
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.07722 (`arXiv:2102.07722v1`); DOI: https://doi.org/10.1007/s00605-021-01598-6; Monatshefte für Mathematik (Rank #193)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Target source**: `CharlierCisternino2020.tex` (`arXiv:2102.07722`, dated `2021-07-01`, lines 1–1341 up to `\end{document}`; uncompiled auxiliary patch `VCpatch-pstricks-1-10.tex` is excluded).
- **Coverage**: All definitions, constructions, lemmas, propositions, theorems, corollaries, examples, and remarks across Sections 2–7 of the compiled paper are formalized inside `namespace Papers.arxiv_2102_07722`.
- **Source note (`## Formalization Notes`)**: One computational discrepancy in a worked example at `CharlierCisternino2020.tex:285-286` is documented in `## Formalization Notes`, together with both a compiling counterexample (`sqrt13AltBase_not_greedy_3_10`) and the adjusted formulation (`sqrt13AltBase_greedy`).

## Canonical Carriers & Upstream Dependencies

- `Dynamics.betaMap` and its interval-map properties (`PaperLib.Dynamics.IntervalMap.BetaTransformation`).
- `InfiniteWord.infSlice` and `InfiniteWord.oneSidedWordFactors` (`PaperLib.Combinatorics.Words.InfiniteWord`).
- `SymbolicDynamics.FullShift.Subshift`, `IsOfFiniteType`, `IsEventuallyPeriodic`, `IsSofic`, `prefixWord`, `prefixLanguage`, `followerSetFamily` (`PaperLib.Dynamics.SymbolicDynamics.Subshift`, `Repetition`, `Sofic`).
- `TauCeti.IsPisot`, `TauCeti.isPisot_iff_minpoly_rat` (`TauCeti.NumberTheory.Pisot.Basic`).
- `Real.irrational_sqrt_six` and linear-combination lemmas (`PaperLib.NumberTheory.Real.Irrational`).
- `NFA`, `Language.IsRegular`, and Myhill–Nerode (`Mathlib.Computability.NFA`, `Mathlib.Computability.MyhillNerode`).

## Module Map

| Module | Source sections / items | Main formalized content |
|:--- |:--- |:--- |
| [`Words.lean`](Papers/arxiv_2102_07722/Words.lean) | Sec. 2, Sec. 4 preliminaries | Lexicographic limits, `IsFiniteWord`, `IsInfiniteWord`, `finiteLen`, `padZero`, `List.periodicWord`, `ultPeriodicWord` |
| [`Defs.lean`](Papers/arxiv_2102_07722/Defs.lean) | Sec. 2, Sec. 3, Sec. 7 intro | `CantorRealBase`, `partialProd`, `shift`, `const`, `ofFiniteRange`, `ofPeriodic`, `IsAlternate`, `alphabet`/`Alphabet` |
| [`Values.lean`](Papers/arxiv_2102_07722/Values.lean) | Sec. 2 (`eq:representationCantor`), Sec. 7 (`eq:representationAlternate`) | `realVal`, `HasRealVal`, `val`, `IsRep`, `finVal`, `ennrealVal`, alternate regrouping identities |
| [`ExistRealization.lean`](Papers/arxiv_2102_07722/ExistRealization.lean) | Sec. 2 (`lem:ExistRepresentation1`, `lem:ExistRepresentation2`, `prop:ExistRepresentation`) | Real-base uniqueness/bounds and Cantor-base existence characterization (`∑ a_n > 1`) |
| [`Greedy.lean`](Papers/arxiv_2102_07722/Greedy.lean) | Sec. 3 (`lem:Greedy`, `prop:ShiftedGreedy`, `cor:ShiftedGreedy`, `pro:GreedyLexGreatest`, `pro:Increasing`, `cor:DB1LexGreatest`, base comparison) | Greedy algorithm via `Dynamics.betaMap`, `iterBetaMap`, `greedy`, `greedyExpansions`, monotonicity, lex maximality |
| [`QuasiGreedy.lean`](Papers/arxiv_2102_07722/QuasiGreedy.lean) | Sec. 4 (`def:quasigreedy`, `prop:QuasiGreedyRep1`, `prop:qDB1LexGreatest`) | Recursive `quasiGreedyOne`, infiniteness, representation of `1`, lex maximality among infinite representations |
| [`Admissible.lean`](Papers/arxiv_2102_07722/Admissible.lean) | Sec. 5 (`lem:Parry1`, `lem:Parry2`, `thm:Parry`, `cor:Parry1`) | Generalized Parry admissibility characterization of `D_β` and greedy expansions via `InfiniteWord.infSlice` |
| [`BShift.lean`](Papers/arxiv_2102_07722/BShift.lean) | Sec. 6 (`prop:ParryDS`, order on `S_β`, `prop:subshift`, `prop:Fac`, `prop:DX`, `cor:DX`) | `greedyClosure` (`S_β`), `unionShiftGreedy` (`Δ_β`), `betaShiftSet` (`Σ_β`), `betaShiftNat`/`betaSubshift`, `oneSidedWordFactors`/`prefixLanguage`, `XWords` |
| [`AlternateExistence.lean`](Papers/arxiv_2102_07722/AlternateExistence.lean) | Sec. 7 (`pro:ExistAlternateBase`) | Characterization and uncountability (`p ≥ 2`) of alternate bases realizing `1` |
| [`Alternate.lean`](Papers/arxiv_2102_07722/Alternate.lean) | Sec. 7.1–7.3 (`pro:PurelyPeriodic`, `pro:NeverReach`, `prop:Parry2`, `prop:DY`) | Non-pure-periodicity of `d_β(1)`, `p`-step periodicity test, alternate Parry test, `YWords`, Myhill–Nerode bridge |
| [`Automaton.lean`](Papers/arxiv_2102_07722/Automaton.lean) | Sec. 7.3 (`𝒜_β`, Theorem L1186–1188 sufficiency) | Finite NFA `altNFA` recognizing `Fac(Σ_β)` and sufficiency for `Σ_β` to be sofic |
| [`Sofic.lean`](Papers/arxiv_2102_07722/Sofic.lean) | Sec. 7.3 (Theorem L1186–1188 necessity & iff) | Separating-prefix construction `w^{(m)}z` proving soficity implies all `d_{β^{(i)}}^*(1)` are ultimately periodic |
| [`PeriodicExamples.lean`](Papers/arxiv_2102_07722/PeriodicExamples.lean) | Sec. 3–5, 7.2–7.3 worked examples | Non-Cantor `1 + 2^{-(n+1)}`, Thue–Morse, `(√13, α, β, ...)` repair/refutation, `(3, φ, φ)^ω`, integer bases, `((16+5√10)/9, 9)^ω`, non-uniqueness (`2(10)^ω`, `110^ω`, `(10)^ω`), `(φ^2, 3+√5)^ω` & 6-state NFA |
| [`QuadraticAndFiniteTypeExamples.lean`](Papers/arxiv_2102_07722/QuadraticAndFiniteTypeExamples.lean) | Sec. 3–4, 7.1–7.3 quadratic & SFT examples | `(2+√3, 2)^ω` vs. `(2+√2, 5)^ω`, `((1+√13)/2, (5+√13)/6)^ω` non-SFT (`2(00)^*2`), Bassino's theorem for `√6(2+√6)`, `(3, β, β, ...)` (`ex:PisotQuadratic`), `(√6, 3, (2+√6)/3)^ω` |
