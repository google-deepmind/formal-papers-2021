module

/- Source paper attribution (adapted work):
Franziskus Wiesnet and Nils Köpp, "Limits of real numbers in the binary signed digit
representation", arXiv:2103.15702 (https://arxiv.org/abs/2103.15702),
DOI 10.46298/lmcs-18(3:24)2022, Copyright © 2021–2022 Franziskus Wiesnet and Nils Köpp,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode
https://creativecommons.org/licenses/by/4.0/legalcode). Provided as-is without warranties
(see Section 5 of CC BY 4.0). Adapted into an AI-generated Lean 4 formalization with
modifications; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2103_15702.DirectLimit
public import Papers.arxiv_2103_15702.IndirectLimit

import Mathlib.Data.Stream.Init

/-!
# Compiled-Source Discrepancy Counterexamples and Repairs

This module records explicit counterexamples and repaired formulations for three statement and
listing discrepancies in the compiled source `limit.tex`
(`arXiv:2103.15702v5`):

1. **Unshifted Cauchy modulus in `` (`limit.tex`, lines 416, 445, 450)**:
   Definition `` requires strict precision `|x - as n| < 2^{-(p + 1)}` for all
   `n ≥ M p`, whereas the proof of `` and the `cStrToCs` listing set
   `M p := p`, and the informal summary at line 450 writes the partial sum starting at `0` for
   `n = 0` with `ι : ℤ⁺ → ℕ`. `not_ratPartialSum_id_mod_represents` proves failure of
   `RatCauchy.Represents 1` for `Real.ratPartialSumSignedDigit Real.coIOneStream` with
   `mod := fun p ↦ (p : ℕ)` at `p = 1`, `n = 1` (`|1 - 1 / 2| = 1 / 2`, not `< 1 / 4`), while
   `ratPartialSum_add_two_mod_represents` proves strict representation under the shifted modulus
   `p ↦ (p : ℕ) + 2`. For the `(n + 1)`-th partial-sum sequence `cStrToCs`, compare
   `not_cStrToCs_id_mod_represents` and the repaired `cStrToCs_represents` (modulus
   `p ↦ (p : ℕ) + 1`) in `CauchyRep`.
2. **Unshifted modulus in `cRealComplete` (`limit.tex`, lines 871–877)**:
   The `cRealComplete` listing uses `p ↦ max (M (p + 1)) ((p : ℕ) + 2)`.
   `not_cRealComplete_literal_mod_on_streams` constructs a concrete stream sequence `F` and monotone
   modulus `M` with `ConvergesWithModulus (fun n ↦ Real.evalSignedDigit (F n)) 0 M` whose
   diagonalized `cStrToCs (F n)` sequence with the literal modulus fails
   `RatCauchy.Represents 0` at `p = 1`, `n = 3`, contrasting with the repaired modulus
   `p ↦ max (M (p + 2)) ((p : ℕ) + 3)` in `cRealComplete_represents`.
3. **Lookahead `m0 3` in `cSdLimCaseR`/`cSdLimCaseM`/`cSdLimCaseL` (`limit.tex`, lines 820–836)
   and reversed prefix recurrence `g` (`limit.tex`, lines 1212–1216)**:
   - `cSdLimCase_m3_counterexample` constructs `xs : ℕ → ℝ` in `Real.CoI` converging to `0` with
     monotone modulus `M` and `1 / 8 ≤ xs (M 3)` such that `2 * xs (M 3 + 1) - 1 = -5 / 4` falls
     outside `Real.CoI`, contrasting with `two_mul_sub_one_mem_coI_of_m4` under the `M 4` guard used
     by `sdLim_direct` and `evalSignedDigit_coilimAdd`.
   - `gReversed` models the right-appending recurrence `g(C s v, n + 1) = g(v, n) ★ s`;
     `gReversed_one_zero_seq` computes
     `sdListSum (gReversed (.one :: Real.coIZeroStream) (n + 1)) = 2^{-(n + 1)}`,
     `not_convergesWithModulus_gReversed` refutes modulus convergence to
     `Real.evalSignedDigit (.one :: Real.coIZeroStream) = 1 / 2`, and `convergesWithModulus_take`
     proves the repaired convergence for `u.take n` (matching `cCoIToConvSeq`).

## Main declarations

- `Papers.arxiv_2103_15702.not_ratPartialSum_id_mod_represents`,
  `Papers.arxiv_2103_15702.ratPartialSum_add_two_mod_represents`.
- `Papers.arxiv_2103_15702.not_cRealComplete_literal_mod_on_streams`.
- `Papers.arxiv_2103_15702.cSdLimCase_m3_counterexample`,
  `Papers.arxiv_2103_15702.cSdLimCaseR_m3_stream_counterexample`,
  `Papers.arxiv_2103_15702.two_mul_sub_one_mem_coI_of_m4`.
- `Papers.arxiv_2103_15702.gReversed`, `Papers.arxiv_2103_15702.gReversed_zero`,
  `Papers.arxiv_2103_15702.gReversed_succ`,
  `Papers.arxiv_2103_15702.gReversed_one_zero_seq`,
  `Papers.arxiv_2103_15702.not_convergesWithModulus_gReversed`,
  `Papers.arxiv_2103_15702.convergesWithModulus_take`.

## Source correspondence

- `limit.tex` (`arXiv:2103.15702v5`):
  - Section ``, Subsection 2.4 (``, lines 389–453):
    `not_ratPartialSum_id_mod_represents`, `ratPartialSum_add_two_mod_represents`.
  - Section ``, Subsection 3.1 (``, `cSdLimCaseR`,
    `cSdLimCaseM`, `cSdLimCaseL`, lines 808–860): `cSdLimCase_m3_counterexample`,
    `two_mul_sub_one_mem_coI_of_m4`.
  - Section ``, Subsection 3.2 (``, `cRealComplete`,
    lines 862–878): `not_cRealComplete_literal_mod_on_streams`.
  - Section ``, Subsection 4.2 (``, `cCoIToConvSeq` and `g`,
    lines 1175–1217): `gReversed`, `gReversed_one_zero_seq`,
    `not_convergesWithModulus_gReversed`, `convergesWithModulus_take`.

## Formalization Notes

- In `` (`limit.tex`, lines 416, 445, 450), setting `M p := p` leaves only
  `|x - as p| ≤ 2^{-(p + 1)}` (for `cStrToCs`) or `≤ 2^{-p}` (for `Real.ratPartialSumSignedDigit`),
  violating the strict bound `< 2^{-(p + 1)}` of ``; shifting to `(p : ℕ) + 1`
  for `cStrToCs` (`cStrToCs_represents`) or `(p : ℕ) + 2` for `Real.ratPartialSumSignedDigit`
  (`ratPartialSum_add_two_mod_represents`) restores strict precision.
- In `cRealComplete` (`limit.tex`, lines 871–877), `p ↦ max (M (p + 1)) (p + 2)` yields only an
  error bound that can reach `2^{-(p + 1)}` even on `cStrToCs` representations
  (`not_cRealComplete_literal_mod_on_streams`); shifting to `p ↦ max (M (p + 2)) ((p : ℕ) + 3)`
  restores strict precision (`cRealComplete_represents`).
- In `cSdLimCaseR`/`cSdLimCaseM`/`cSdLimCaseL` (`limit.tex`, lines 820–836), indexing the tail
  sequence at `(m0 3) + n2` while branching on `us (m 4)` fails to keep `2 * xs (M 3 + 1) - 1`
  inside `[-1, 1]` (`cSdLimCase_m3_counterexample`); using `M 4 + n` preserves `Real.CoI`
  membership (`two_mul_sub_one_mem_coI_of_m4`).
- In `` Subsection 4.2 (`limit.tex`, lines 1212–1216), the informal recurrence `g`
  writes `g(u, 0) = ([], u)` (with an extra stream component) and `g(C s v, n + 1) = g(v, n) ★ s`
  (reversing the prefix instead of consing `s :: g(v, n)` as in `cCoIToConvSeq`), which breaks
  convergence of `sdListSum` (`not_convergesWithModulus_gReversed`); using `u.take n` yields the
  intended convergence (`convergesWithModulus_take`).
-/

public section

namespace Papers.arxiv_2103_15702

open Real PaperLib.Real
open scoped Stream'

private lemma monotone_ite_le (k a b : ℕ) (hab : a ≤ b) :
    Monotone (fun p : ℕ+ ↦ if (p : ℕ) ≤ k then a else b) := by
  intro p q hpq
  have hpq' : (p : ℕ) ≤ (q : ℕ) := (PNat.coe_le_coe p q).mpr hpq
  dsimp only
  split_ifs <;> omega

/-! ### Item 1: Unshifted modulus in `` and `cStrToCs` -/

section StrToCsModulus

/-- Discrepancy counterexample for the informal formula in `` (`limit.tex`,
line 450): pairing `Real.ratPartialSumSignedDigit Real.coIOneStream` (where
`Real.evalSignedDigit Real.coIOneStream = 1`) with the unshifted modulus `fun p : ℕ+ ↦ (p : ℕ)`
fails `RatCauchy.Represents 1` at `p = 1`, `n = 1` (`|1 - 1 / 2| = 1 / 2`, not `< 1 / 4`).
Compare `not_cStrToCs_id_mod_represents` and `cStrToCs_represents` in `CauchyRep`. -/
theorem not_ratPartialSum_id_mod_represents :
    ¬ ({ seq := ratPartialSumSignedDigit coIOneStream,
         mod := fun p : ℕ+ ↦ (p : ℕ) } : RatCauchy).Represents 1 := by
  intro hr
  rw [ratCauchy_represents_iff] at hr
  have h1 := hr.2 1 1 (by decide)
  have hseq : ratPartialSumSignedDigit coIOneStream 1 = 1 / 2 := by
    simp [ratPartialSumSignedDigit_succ, ratPartialSumSignedDigit_zero, coIOneStream_def]
  dsimp only at h1
  rw [hseq] at h1
  norm_num at h1

/-- Repaired representation for `Real.ratPartialSumSignedDigit`: shifting the modulus to
`fun p : ℕ+ ↦ (p : ℕ) + 2` restores strict `< 2^{-(p + 1)}` approximation of
`Real.evalSignedDigit u` for every stream `u` (compare `cStrToCs_represents`, which uses
`(n + 1)`-term partial sums with modulus `p ↦ (p : ℕ) + 1`). -/
theorem ratPartialSum_add_two_mod_represents (u : Stream' SignedDigit) :
    ({ seq := ratPartialSumSignedDigit u,
       mod := fun p : ℕ+ ↦ (p : ℕ) + 2 } : RatCauchy).Represents (evalSignedDigit u) := by
  rw [ratCauchy_represents_iff]
  refine ⟨fun a b hab ↦ ?_, fun p n hn ↦ ?_⟩
  · have hnat : (a : ℕ) ≤ (b : ℕ) := (PNat.coe_le_coe a b).mpr hab
    dsimp only
    omega
  · dsimp only at hn ⊢
    rw [ratCast_ratPartialSumSignedDigit]
    have hbound := abs_evalSignedDigit_sub_partialSum_le u n
    have hlt : (2 : ℝ) ^ (-(n : ℤ)) < (2 : ℝ) ^ (-((p : ℤ) + 1)) := by
      refine zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) ?_
      omega
    exact hbound.trans_lt hlt

end StrToCsModulus

/-! ### Item 2: Unshifted modulus in `cRealComplete` on signed-digit streams -/

section RealCompleteModulus

/-- Discrepancy counterexample for the `cRealComplete` modulus (`limit.tex`, lines 871–877) on
actual `cStrToCs` stream translations: taking `F n := .zero :: .one :: Real.coIZeroStream` for
`n ≤ 3` (evaluating to `1 / 4`) and `F n := Real.coIZeroStream` for `n ≥ 4` (evaluating to `0`),
with monotone modulus `M p := if (p : ℕ) ≤ 2 then 3 else 4`, gives convergence to `0` with modulus
`M`, yet the literal modulus `fun p ↦ max (M (p + 1)) ((p : ℕ) + 2)` fails `RatCauchy.Represents 0`
at `p = 1`, `n = 3`, contrasting with `cRealComplete_represents`. -/
theorem not_cRealComplete_literal_mod_on_streams :
    ∃ (F : ℕ → Stream' SignedDigit) (M : ℕ+ → ℕ),
      Monotone M ∧
      ConvergesWithModulus (fun n ↦ evalSignedDigit (F n)) 0 M ∧
      ¬ ({ seq := fun n ↦ (cStrToCs (F n)).seq ((cStrToCs (F n)).mod (cNatPos n)),
           mod := fun p ↦ max (M (p + 1)) ((p : ℕ) + 2) } : RatCauchy).Represents 0 ∧
      (cRealComplete (fun n ↦ cStrToCs (F n)) M).Represents 0 := by
  let F : ℕ → Stream' SignedDigit := fun n ↦
    if n ≤ 3 then .zero :: .one :: coIZeroStream else coIZeroStream
  let M : ℕ+ → ℕ := fun p ↦ if (p : ℕ) ≤ 2 then 3 else 4
  have hM : Monotone M := monotone_ite_le 2 3 4 (by decide)
  have heval_le : evalSignedDigit (.zero :: .one :: coIZeroStream) = 1 / 4 := by
    simp only [evalSignedDigit_cons, evalSignedDigit_coIZeroStream, SignedDigit.toReal_zero,
      SignedDigit.toReal_one]
    norm_num
  have hconv : ConvergesWithModulus (fun n ↦ evalSignedDigit (F n)) 0 M := by
    rw [convergesWithModulus_iff]
    intro p n hn
    dsimp only [M, F] at hn ⊢
    split_ifs at hn with hp
    · have hp_ge : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(p : ℤ)) := by
        have hq : (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) := by norm_num
        rw [hq]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      split_ifs
      · rw [heval_le]
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] using hp_ge
      · simp only [evalSignedDigit_coIZeroStream, sub_self, abs_zero]
        exact zpow_nonneg (by norm_num) _
    · have hn3 : ¬ (n ≤ 3) := by omega
      simp only [hn3, ↓reduceIte, evalSignedDigit_coIZeroStream, sub_self, abs_zero]
      exact zpow_nonneg (by norm_num) _
  refine ⟨F, M, hM, hconv, ?_,
    cRealComplete_represents hM (fun n ↦ cStrToCs_represents (F n)) hconv⟩
  intro hr
  rw [ratCauchy_represents_iff] at hr
  have hmod1 : max (M (1 + 1)) ((1 : ℕ+) + 2 : ℕ) = 3 := by
    have h12 : ((1 + 1 : ℕ+) : ℕ) = 2 := rfl
    dsimp only [M]
    rw [h12]
    norm_num
  have hlt := hr.2 1 3 (by simpa using hmod1.le)
  have hF3 : F 3 = .zero :: .one :: coIZeroStream := rfl
  have hmod3 : (cStrToCs (F 3)).mod (cNatPos 3) = 5 := by
    rw [cStrToCs_mod, cNatPos_coe]
  have hseq3 : (cStrToCs (F 3)).seq 5 = 1 / 4 := by
    rw [cStrToCs_seq_eq, hF3]
    norm_num [ratPartialSumSignedDigit_def, Finset.sum_range_succ, Finset.range_zero,
      coIZeroStream_def]
  dsimp only at hlt
  rw [hmod3, hseq3] at hlt
  norm_num at hlt

end RealCompleteModulus

/-! ### Item 3: Lookahead `M 3` vs `M 4` and reversed prefix recurrence `g` -/

section LookaheadAndPrefixList

/-- Discrepancy counterexample for the `m0 3` index in `cSdLimCaseR` (`limit.tex`, lines
820–836): the sequence `xs n := if n = 0 then 1 / 8 else if n = 1 then -1 / 8 else 0` lies in
`Real.CoI`, converges to `0` with monotone modulus `M p := if (p : ℕ) ≤ 3 then 0 else 2`, and
satisfies `1 / 8 ≤ xs (M 3)`, yet `2 * xs (M 3 + 1) - 1 = -5 / 4 ∉ Real.CoI`. -/
theorem cSdLimCase_m3_counterexample :
    ∃ (xs : ℕ → ℝ) (M : ℕ+ → ℕ),
      Monotone M ∧ (∀ n, xs n ∈ CoI) ∧ ConvergesWithModulus xs 0 M ∧
      1 / 8 ≤ xs (M 3) ∧ 2 * xs (M 3 + 1) - 1 = -5 / 4 ∧ 2 * xs (M 3 + 1) - 1 ∉ CoI := by
  let xs : ℕ → ℝ := fun n ↦ if n = 0 then 1 / 8 else if n = 1 then -1 / 8 else 0
  let M : ℕ+ → ℕ := fun p ↦ if (p : ℕ) ≤ 3 then 0 else 2
  have hM : Monotone M := monotone_ite_le 3 0 2 (by decide)
  have hxs : ∀ n, xs n ∈ CoI := by
    intro n
    rw [mem_coI_iff]
    dsimp only [xs]
    split_ifs <;> norm_num
  have hconv : ConvergesWithModulus xs 0 M := by
    rw [convergesWithModulus_iff]
    intro p n hn
    dsimp only [M, xs] at hn ⊢
    split_ifs at hn with hp
    · have hp_ge : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (-(p : ℤ)) := by
        have hq : (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℤ)) := by norm_num
        rw [hq]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      refine le_trans ?_ hp_ge
      split_ifs <;> norm_num
    · have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      simp only [hn0, hn1, ↓reduceIte, sub_self, abs_zero]
      exact zpow_nonneg (by norm_num) _
  have hM3 : M 3 = 0 := by
    have h3 : ((3 : ℕ+) : ℕ) = 3 := rfl
    dsimp only [M]
    rw [h3]
    norm_num
  have hval : 2 * xs (M 3 + 1) - 1 = -5 / 4 := by
    rw [hM3]
    norm_num [xs]
  refine ⟨xs, M, hM, hxs, hconv, ?_, hval, ?_⟩
  · rw [hM3]
    norm_num [xs]
  · rw [hval, mem_coI_iff]
    norm_num

/-- Repaired `M 4` guard for `cSdLimCaseR` (matching `sdLim_direct` and
`evalSignedDigit_coilimAdd`): if `∀ n, xs n ∈ Real.CoI`, `xs` converges to `x` with modulus `M`,
and `1 / 8 ≤ xs (M 4)`, then `2 * xs (M 4 + n) - 1 ∈ Real.CoI` for every `n : ℕ`. -/
theorem two_mul_sub_one_mem_coI_of_m4 {xs : ℕ → ℝ} {x : ℝ} {M : ℕ+ → ℕ}
    (hxs : ∀ n, xs n ∈ CoI) (hconv : ConvergesWithModulus xs x M)
    (hm4 : 1 / 8 ≤ xs (M 4)) (n : ℕ) :
    2 * xs (M 4 + n) - 1 ∈ CoI := by
  rw [convergesWithModulus_iff] at hconv
  have h4 : |x - xs (M 4)| ≤ 1 / 16 := by
    simpa using (hconv 4 (M 4) le_rfl).trans_eq (by norm_num)
  have hn : |x - xs (M 4 + n)| ≤ 1 / 16 := by
    simpa using (hconv 4 (M 4 + n) (Nat.le_add_right (M 4) n)).trans_eq (by norm_num)
  have h4b := abs_le.mp h4
  have hnb := abs_le.mp hn
  have hmem := abs_le.mp (abs_le_one_of_mem_coI (hxs (M 4 + n)))
  have hnonneg : 0 ≤ xs (M 4 + n) := by linarith
  exact mem_coI_of_abs_le_one (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Stream-level discrepancy witness for `cSdLimCaseR` (`limit.tex`, lines 820–825): on a stream
sequence `F` converging to `0` with monotone modulus `M` and `cTripleCases (F (M 3)) = .caseR`,
evaluating the `cSdLimCaseR` tail step
`Real.coIDoubleStream (Real.coIDoubleStream (qMinus (F (M 3 + 1))))` cannot equal
`2 * Real.evalSignedDigit (F (M 3 + 1)) - 1` (`= -5 / 4`), whereas the repaired `M 4 + n`
algorithm `coilimAdd` evaluates to `0` (`evalSignedDigit_coilimAdd`). -/
theorem cSdLimCaseR_m3_stream_counterexample :
    ∃ (F : ℕ → Stream' SignedDigit) (M : ℕ+ → ℕ),
      Monotone M ∧
      ConvergesWithModulus (fun n ↦ evalSignedDigit (F n)) 0 M ∧
      cTripleCases (F (M 3)) = .caseR ∧
      evalSignedDigit (coIDoubleStream (coIDoubleStream (qMinus (F (M 3 + 1))))) ≠
        2 * evalSignedDigit (F (M 3 + 1)) - 1 ∧
      evalSignedDigit (coilimAdd M F) = 0 := by
  let uPos : Stream' SignedDigit := .one :: .negOne :: .zero :: coINegOneStream
  let uNeg : Stream' SignedDigit := .zero :: .negOne :: .one :: coIZeroStream
  let F : ℕ → Stream' SignedDigit := fun n ↦
    if n = 0 then uPos else if n = 1 then uNeg else coIZeroStream
  let M : ℕ+ → ℕ := fun p ↦ if (p : ℕ) ≤ 3 then 0 else 2
  have hM : Monotone M := monotone_ite_le 3 0 2 (by decide)
  have huPos : evalSignedDigit uPos = 1 / 8 := by
    simp only [uPos, evalSignedDigit_cons, evalSignedDigit_coINegOneStream,
      SignedDigit.toReal_one, SignedDigit.toReal_negOne, SignedDigit.toReal_zero]
    norm_num
  have huNeg : evalSignedDigit uNeg = -1 / 8 := by
    simp only [uNeg, evalSignedDigit_cons, evalSignedDigit_coIZeroStream,
      SignedDigit.toReal_zero, SignedDigit.toReal_negOne, SignedDigit.toReal_one]
    norm_num
  have hconv : ConvergesWithModulus (fun n ↦ evalSignedDigit (F n)) 0 M := by
    rw [convergesWithModulus_iff]
    intro p n hn
    dsimp only [M, F] at hn ⊢
    split_ifs at hn with hp
    · have hp_ge : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (-(p : ℤ)) := by
        have hq : (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℤ)) := by norm_num
        rw [hq]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      split_ifs
      · rw [huPos]
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] using hp_ge
      · rw [huNeg]
        have habs : |(0 : ℝ) - (-1 / 8)| = 1 / 8 := by norm_num
        rwa [habs]
      · simp only [evalSignedDigit_coIZeroStream, sub_self, abs_zero]
        exact zpow_nonneg (by norm_num) _
    · have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      simp only [hn0, hn1, ↓reduceIte, evalSignedDigit_coIZeroStream, sub_self, abs_zero]
      exact zpow_nonneg (by norm_num) _
  have hM3 : M 3 = 0 := by
    have h3 : ((3 : ℕ+) : ℕ) = 3 := rfl
    dsimp only [M]
    rw [h3]
    norm_num
  have htriple : cTripleCases (F (M 3)) = .caseR := by
    rw [hM3]
    have hF0 : F 0 = uPos := rfl
    rw [hF0, cTripleCases_def]
    rfl
  have hne :
      evalSignedDigit (coIDoubleStream (coIDoubleStream (qMinus (F (M 3 + 1))))) ≠
        2 * evalSignedDigit (F (M 3 + 1)) - 1 := by
    have hF1 : F (M 3 + 1) = uNeg := by
      rw [hM3]
      rfl
    have hbdd := abs_le.mp (abs_evalSignedDigit_le_one
      (coIDoubleStream (coIDoubleStream (qMinus (F (M 3 + 1))))))
    rw [hF1] at hbdd ⊢
    rw [huNeg]
    linarith
  exact ⟨F, M, hM, hconv, htriple, hne, evalSignedDigit_coilimAdd hM hconv⟩

/-- Reversed finite-prefix list recurrence `g(C s v, n + 1) = g(v, n) ★ s` from `limit.tex`,
lines 1212–1216. -/
@[expose]
def gReversed (u : Stream' SignedDigit) : ℕ → List SignedDigit
  | 0 => []
  | n + 1 => gReversed u.tail n ++ [u.head]

/-- Base case of `gReversed` at length `0`. -/
@[simp]
lemma gReversed_zero (u : Stream' SignedDigit) : gReversed u 0 = [] :=
  rfl

/-- Successor unfolding of `gReversed`, appending `u.head` to `gReversed u.tail n`. -/
@[simp]
lemma gReversed_succ (u : Stream' SignedDigit) (n : ℕ) :
    gReversed u (n + 1) = gReversed u.tail n ++ [u.head] :=
  rfl

private lemma gReversed_length (u : Stream' SignedDigit) (n : ℕ) :
    (gReversed u n).length = n := by
  induction n generalizing u with
  | zero => simp
  | succ n ih => simp [ih]

private lemma sdListSum_gReversed_zero (n : ℕ) :
    sdListSum (gReversed coIZeroStream n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gReversed_succ, tail_coIZeroStream, head_coIZeroStream, sdListSum_append_singleton,
      ih, SignedDigit.toInt_zero]
    norm_num

/-- Evaluating `sdListSum` on `gReversed (.one :: Real.coIZeroStream) (n + 1)` yields
`2^{-(n + 1)}`, reversing the intended partial sums toward `1 / 2`. -/
theorem gReversed_one_zero_seq (n : ℕ) :
    sdListSum (gReversed (.one :: coIZeroStream) (n + 1)) = (2 : ℚ) ^ (-((n : ℤ) + 1)) := by
  rw [gReversed_succ, Stream'.tail_cons, Stream'.head_cons, sdListSum_append_singleton,
    sdListSum_gReversed_zero, gReversed_length, SignedDigit.toInt_one]
  norm_num

/-- Discrepancy counterexample for the reversed recurrence `g` (`limit.tex`, lines 1212–1216):
on `u := .one :: Real.coIZeroStream` (evaluating to `1 / 2`), the list-sum sequence
`n ↦ sdListSum (gReversed u n)` does not converge to `Real.evalSignedDigit u` with modulus
`fun p ↦ (p : ℕ)` (checked at `p = 3`, `n = 3`, where `|1 / 2 - 1 / 8| = 3 / 8 > 1 / 8`). -/
theorem not_convergesWithModulus_gReversed :
    ¬ ConvergesWithModulus
      (fun n ↦ (sdListSum (gReversed (.one :: coIZeroStream) n) : ℝ))
      (evalSignedDigit (.one :: coIZeroStream))
      (fun p ↦ (p : ℕ)) := by
  intro hc
  rw [convergesWithModulus_iff] at hc
  have h3 := hc 3 3 le_rfl
  have hsum : sdListSum (gReversed (.one :: coIZeroStream) 3) = 1 / 8 := by
    simpa using (gReversed_one_zero_seq 2).trans (by norm_num)
  have heval : evalSignedDigit (.one :: coIZeroStream) = 1 / 2 := by
    simp only [evalSignedDigit_cons, evalSignedDigit_coIZeroStream, SignedDigit.toReal_one]
    norm_num
  rw [hsum, heval] at h3
  norm_num at h3

/-- Repaired convergence lemma matching `cCoIToConvSeq` (`u.take n`): for every signed-digit
stream `u`, the finite-prefix list sums `fun n ↦ (sdListSum (u.take n) : ℝ)` converge to
`Real.evalSignedDigit u` with modulus `fun p ↦ (p : ℕ)`. -/
theorem convergesWithModulus_take (u : Stream' SignedDigit) :
    ConvergesWithModulus
      (fun n ↦ (sdListSum (u.take n) : ℝ))
      (evalSignedDigit u)
      (fun p ↦ (p : ℕ)) := by
  rw [convergesWithModulus_iff]
  intro p n hn
  rw [sdListSum_take, ratCast_ratPartialSumSignedDigit]
  refine (abs_evalSignedDigit_sub_partialSum_le u n).trans ?_
  refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
  omega

end LookaheadAndPrefixList

end Papers.arxiv_2103_15702
