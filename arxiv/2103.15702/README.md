# Limits of real numbers in the binary signed digit representation

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the coinductive signed-digit convergence theorems, constructive Cauchy
translations, and square-root and multiplication algorithms from Franziskus Wiesnet and Nils Köpp,
*Limits of real numbers in the binary signed digit representation* (`arXiv:2103.15702v5`, published
in *Logical Methods in Computer Science*, Vol. 18, Issue 3, Paper 24, 2022).

## Formalization Notes

Every top-level theorem, proposition, and lemma statement in compiled Sections 2–4 of
`limit.tex` (`arXiv:2103.15702v5`) holds mathematically as stated.
However, under Definition `\ref{def:Cauchy}` (`|x - as n| < 2^{-(p + 1)}` for `n ≥ M p`), four
explicit modulus/index formulas inside compiled proofs and extracted-program listings require
minor shifts or index corrections. Each discrepancy below is verified by a compiling Lean
counterexample on the canonical carriers and paired with its amended theorem.

### 1. Modulus Choice in `thm:StrToCs` Proof and `cStrToCs` (`limit.tex`, lines 416, 445, 450)

- **Source location**: Section 2.4 (``), proof line 416 (`M p := p`), Haskell
  listing `cStrToCs` (line 445, modulus `id`), and informal summary (line 450,
  `∑_{i=1}^n d_i 2^{-i}` with modulus `ι`).
- **Note**: Definition `` (line 344) requires the strict bound
  `|x - as n| < 2^{-(p + 1)}` for all `n ≥ M p`. For the stream `Stream'.const .one`
  representing `x = 1`, the `(n + 1)`-term partial sums computed by `cStrToCsInit`/`cStrToCsStep`
  satisfy `(cStrToCs (Stream'.const .one)).seq n = 1 - 2^{-(n + 1)}`. With the unshifted modulus
  `M p := p`, evaluating at `p = 1`, `n = 1` gives `|1 - 3 / 4| = 1 / 4 = 2^{-(1 + 1)}`, violating
  strict `< 2^{-(1 + 1)}`. Likewise, the `n`-term partial sum `∑_{i=1}^n d_i 2^{-i}` at line 450
  has `|1 - 1 / 2| = 1 / 2` at `p = 1`, `n = 1`.
- **Lean counterexamples**: `Papers.arxiv_2103_15702.not_cStrToCs_id_mod_represents`
  (`CauchyRep.lean`) and `Papers.arxiv_2103_15702.not_ratPartialSum_id_mod_represents`
  (`Errata.lean`).
- **Amended formalization**: `Papers.arxiv_2103_15702.cStrToCs` uses the shifted modulus
  `fun p : ℕ+ ↦ (p : ℕ) + 1`, proved valid for every stream in
  `Papers.arxiv_2103_15702.cStrToCs_represents` (`CauchyRep.lean`); for
  `Real.ratPartialSumSignedDigit`, `Papers.arxiv_2103_15702.ratPartialSum_add_two_mod_represents`
  (`Errata.lean`) establishes strict representation with modulus `fun p : ℕ+ ↦ (p : ℕ) + 2`.

### 2. Modulus Choice in `cRealComplete` (`limit.tex`, lines 871–877)

- **Source location**: Section 3.2 (``), Haskell listing `cRealComplete`
  and accompanying modulus definition `N p := max (M (p + 1)) (p + 2)` (lines 875–877).
- **Note**: While Theorem `\ref{thm:Completeness}` itself holds under Definition
  `\ref{def:Cauchy}`, the extracted witness modulus `p ↦ max (M (p + 1)) (p + 2)` only guarantees
  `|x - as n| ≤ 2^{-(p + 1)} + 2^{-(n + 1)}` under `ConvergesWithModulus xs x M` (since
  `|x - xs n| ≤ 2^{-(p + 1)}` at `n ≥ M (p + 1)`). When `xs n = 1 / 4` for `n ≤ 3` and `0` for
  `n ≥ 4`, with monotone modulus `M p := if p ≤ 2 then 3 else 4`, the sequence converges to `0`
  with modulus `M`, yet at `p = 1`, `n = 3` (`max (M 2) 3 = 3`) the error against `0` is
  `|0 - 1 / 4| = 1 / 4`, failing strict `< 2^{-(1 + 1)}` (even on actual
  `Papers.arxiv_2103_15702.cStrToCs` stream translations).
- **Lean counterexamples**: `Papers.arxiv_2103_15702.not_cRealComplete_literal_mod_represents`
  (`IndirectLimit.lean`) and `Papers.arxiv_2103_15702.not_cRealComplete_literal_mod_on_streams`
  (`Errata.lean`).
- **Amended formalization**: `Papers.arxiv_2103_15702.cRealComplete` uses
  `fun p : ℕ+ ↦ max (M (p + 2)) ((p : ℕ) + 3)`, proved in
  `Papers.arxiv_2103_15702.cRealComplete_represents` and
  `Papers.arxiv_2103_15702.cRealComplete_cauchy_represents` (`IndirectLimit.lean`).

### 3. Lookahead Index `m0 3` in `cSdLimCaseR`/`M`/`L` (`limit.tex`, lines 820–836) and Reversed Prefix Recurrence `g` (`limit.tex`, lines 1212–1216)

- **Source location**: Section 3.1, Haskell listings `cSdLimCaseR`, `cSdLimCaseM`, and `cSdLimCaseL`
  (lines 820–836); and Section 4.2, informal recurrence `g` (lines 1212–1216).
- **Discrepancy (a — `m0 3` index)**: Whereas `coilim` (line 813), the direct proof (lines 762–806),
  and the `Lim` equations (lines 851–857) inspect and anchor at `M 4`, the Haskell helper snippets
  index the tail sequence at `(m0 3) + n2`. For `xs 0 = 1 / 8`, `xs 1 = -1 / 8`, `xs n = 0` (`n ≥ 2`)
  and `M p := if p ≤ 3 then 0 else 2`, `xs` lies in `[-1, 1]` and converges to `0` with modulus
  `M`, and `1 / 8 ≤ xs (M 3)`, yet `2 * xs (M 3 + 1) - 1 = -5 / 4 ∉ [-1, 1]`.
- **Discrepancy (b — reversed recurrence `g`)**: Following `cCoIToConvSeq` (lines 1206–1211, which
  computes `u.take n`), the informal recurrence `g` writes `g(u, 0) = ([], u)` and
  `g(C s v, n + 1) = g(v, n) ★ s`, appending `s` on the right and reversing the digit prefix. On
  `u = .one :: Real.coIZeroStream` (`eval u = 1 / 2`), `g` evaluates via `sdListSum` to `2^{-(n + 1)}`,
  failing convergence to `1 / 2`.
- **Lean counterexamples**: `Papers.arxiv_2103_15702.cSdLimCase_m3_counterexample`,
  `Papers.arxiv_2103_15702.cSdLimCaseR_m3_stream_counterexample`,
  `Papers.arxiv_2103_15702.not_convergesWithModulus_gReversed` (`Errata.lean`).
- **Amended formalization**: `Papers.arxiv_2103_15702.coilim` and
  `Papers.arxiv_2103_15702.coilimAdd` anchor at `M 4`
  (`Papers.arxiv_2103_15702.two_mul_sub_one_mem_coI_of_m4`,
  `Papers.arxiv_2103_15702.evalSignedDigit_coilim`,
  `Papers.arxiv_2103_15702.evalSignedDigit_coilimAdd`), and
  `Papers.arxiv_2103_15702.cCoIToConvSeq` coincides with `u.take n`
  (`Papers.arxiv_2103_15702.cCoIToConvSeq_eq_take`,
  `Papers.arxiv_2103_15702.convergesWithModulus_take`).

## Source & Attribution

- **Title**: Limits of real numbers in the binary signed digit representation
- **Authors**: Franziskus Wiesnet, Nils Köpp
- **Copyright**: Copyright © 2021–2022 Franziskus Wiesnet and Nils Köpp (retained under CC BY 4.0)
- **Source**: [arXiv:2103.15702](https://arxiv.org/abs/2103.15702) (`limit.tex`)
- **Journal & DOI**: *Logical Methods in Computer Science* 18(3:24), 2022 — [10.46298/lmcs-18(3:24)2022](https://doi.org/10.46298/lmcs-18(3:24)2022)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legalcode: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
  The original material is provided as-is without warranties (see Section 5 of CC BY 4.0).
- **Adaptation Notice**: These Lean 4 modules, and `README.md` constitute an
  AI-generated formalization adapted from the source preprint with modifications (including explicit
  modulus and index shifts noted in `## Formalization Notes`). No endorsement by the original authors is implied.

## Scope

- **Formalized mathematical and algorithmic scope**: All formal definitions, lemmas, propositions,
  and theorems in compiled Sections 2–4 of `limit.tex`
  (`arXiv:2103.15702v5`) are formalized in `namespace Papers.arxiv_2103_15702`, together with
  total definitions and evaluation-soundness proofs for the extracted stream and Cauchy-real
  algorithms (`cCoICompat`, `cCoIClosureInv`, `cStrToCs`, `cApproxSplitZeroPtFive`, `cCsToStrAux`,
  `cCsToStr`, `qPlus`, `qMinus`, `cTripleCases`, `coilim`, `coilimAdd`, `cRealComplete`, `cCoILim`,
  `cCoIHeron`, `sqrtStream`, `cCoIMultSum`, `cCoIToConvSeq`, `cCoIMultLim`), as well as lookahead
  prefix-congruence theorems for the direct and indirect limit operators.
- **Out of mathematical scope**: Empirical Haskell runtime benchmarks reported in Figures 3–5 of
  Sections 3.3 and 4.2 are experimental measurements rather than formal mathematical theorems and
  are not formalized.

## Module Architecture

### Reusable Infrastructure

- `PaperLib.Analysis.SignedDigit.Basic` (`PaperLib/Analysis/SignedDigit/Basic.lean`):
  Balanced signed digits `Real.SignedDigit` (`{-1, 0, 1}`), infinite stream evaluation
  `Real.evalSignedDigit` on `Stream' Real.SignedDigit`, rational and real prefix sums, total
  stream corecursion `Real.strCoRec` with evaluation correctness `Real.evalSignedDigit_strCoRec`,
  and the coinductive signed-digit interval `Real.CoI` defined via `OrderHom.gfp` with
  elimination, enhanced coinduction, and stream characterization `Real.CoI = [-1, 1]`.
- `PaperLib.Analysis.SignedDigit.Arithmetic` (`PaperLib/Analysis/SignedDigit/Arithmetic.lean`):
  Constructive stream operations on `Real.CoI` for constants, negation (`Real.coINegStream`),
  digit scaling (`Real.coISdMulStream`), unit shifts (`Real.coIShiftPlusOneStream`,
  `Real.coIShiftMinusOneStream`), doubling (`Real.coIDoubleStream`), carry-propagating online
  averaging (`Real.coIAvgStream`), and 4-digit lookahead division (`Real.coIDivStream`), together
  with closure of `Real.CoI` (`Real.coI_average`, `Real.coI_div`).
- `PaperLib.Analysis.HeronSqrt.Basic` (`PaperLib/Analysis/HeronSqrt/Basic.lean`):
  Heron's square-root sequence `Real.heronSeq`, dyadic positivity lower bounds
  `2 ^ (-(n : ℤ)) ≤ Real.heronSeq x n`, monotone linear convergence on `[0, 1]`, quadratic
  convergence on `[1 / 4, 1]`, and the computable binary bit-length modulus `PNat.posLog` via
  `PNat.auxLog`.

### Paper Modules (`Papers/arxiv_2103_15702/`, `namespace Papers.arxiv_2103_15702`)

| Paper section | Module | Main formalized contents |
|:--- |:--- |:--- |
| Root umbrella | `Papers/arxiv_2103_15702.lean` | Public re-export of all paper modules |
| §§2.4, 3, 4.2 defs | `Defs.lean` | `RatCauchy`, `RatCauchy.Represents`, `CauchyRealSet`, `DependentChoice`, `dcRealizer`, `CountableChoice`, `ccRealizer`, `IsCauchyModulus`, `ConvergesWithModulus`, `TripleCase`, `sdListSum` |
| §§2.3–2.4 | `CauchyRep.lean` | `coICompat`, `coIClosureInv`, `strToCs`, `approxSplit`, `csToStrAux`, `csToStr`, and extracted `cStrToCs`, `cApproxSplitZeroPtFive`, `cCsToStrAux`, `cCsToStr` |
| §§3.1, 3.3 | `DirectLimit.lean` | `coINegToCoIPlusOne`, `coIPosToCoIMinusOne`, `coIToCoIDouble`, `coIAvHalfPlus`, `coIAvHalfMinus`, `tripleCases`, `sdLim_direct`, `coilim`, `coilimAdd`, and prefix-lookahead congruence |
| §§3.2–3.3 | `IndirectLimit.lean` | `realComplete`, `limitProperties`, `sdLim_indirect`, `cRealComplete`, `cCoILim`, and finite-lookahead congruence |
| §§4.1–4.2 | `Applications.lean` | `heronConv`, `heronPosLogConv`, `heronCoI`, `cCoIHeron`, `coISqrt`, `sqrtStream`, `coIMultSum`, `cCoIMultSum`, `coIToConvSeq`, `cCoIToConvSeq`, `convergesWithModulus_mul_left`, `coIMul`, `cCoIMultLim` |
| Discrepancy checks | `Errata.lean` | Compiling counterexamples and verified repairs documented in `## Formalization Notes` |

## Verification

- Built and checked via `lake build`,
  `lake exe runLinter --no-build`,
  `lake env .lake/build/bin/module-system 'Papers.arxiv_2103_15702'`,
