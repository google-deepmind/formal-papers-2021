module

/- Source paper attribution (adapted work):
Franziskus Wiesnet and Nils Köpp, "Limits of real numbers in the binary signed digit
representation", arXiv:2103.15702 (https://arxiv.org/abs/2103.15702),
DOI 10.46298/lmcs-18(3:24)2022, Copyright © 2021–2022 Franziskus Wiesnet and Nils Köpp,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode
https://creativecommons.org/licenses/by/4.0/legalcode). Provided as-is without warranties
(see Section 5 of CC BY 4.0). Adapted into an AI-generated Lean 4 formalization with
modifications; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2103_15702.Defs

import Mathlib.Data.Stream.Init

/-!
# Translating Between Signed-Digit Streams and Cauchy Representations

This module formalizes the basic closure properties of the coinductive signed-digit interval
`Real.CoI` and the constructive bidirectional translation between binary signed-digit streams
(`Stream' Real.SignedDigit`) and constructive rational Cauchy representations
(`Papers.arxiv_2103_15702.RatCauchy`):

1. **Basic closure properties of `Real.CoI`**: compatibility with real equality
   (`Papers.arxiv_2103_15702.coICompat`) and backward closure under signed-digit prepending
   (`Papers.arxiv_2103_15702.coIClosureInv`), together with their extracted stream transformers
   `Papers.arxiv_2103_15702.cCoICompat` and `Papers.arxiv_2103_15702.cCoIClosureInv` and
   evaluation identities `Papers.arxiv_2103_15702.evalSignedDigit_cCoICompat` and
   `Papers.arxiv_2103_15702.evalSignedDigit_cCoIClosureInv`.
2. **Signed-digit streams to Cauchy representations**: the corecursive/recursive prefix-sum
   translator `Papers.arxiv_2103_15702.cStrToCs` (built from
   `Papers.arxiv_2103_15702.cStrToCsInit` and `Papers.arxiv_2103_15702.cStrToCsStep`), its
   closed-form partial-sum characterization `Papers.arxiv_2103_15702.cStrToCs_seq_eq`,
   representation soundness `Papers.arxiv_2103_15702.cStrToCs_represents`, and the membership
   theorem `Papers.arxiv_2103_15702.strToCs`.
3. **Approximate comparison splitting**: `Papers.arxiv_2103_15702.ratLeAbsBound`,
   `Papers.arxiv_2103_15702.approxSplit` for rational bounds `a < b` on
   `Papers.arxiv_2103_15702.CauchyRealSet`, plus the extracted Boolean test
   `Papers.arxiv_2103_15702.cApproxSplitZeroPtFive` for `0 < 1 / 2` with soundness lemmas
   `Papers.arxiv_2103_15702.cApproxSplitZeroPtFive_true` and
   `Papers.arxiv_2103_15702.cApproxSplitZeroPtFive_false`.
4. **Cauchy representations to signed-digit streams**: the one-step digit-extraction helper
   `Papers.arxiv_2103_15702.cCsToStrAux` with invariant lemma
   `Papers.arxiv_2103_15702.cCsToStrAux_represents` and existential theorem
   `Papers.arxiv_2103_15702.csToStrAux`, followed by the corecursive stream translator
   `Papers.arxiv_2103_15702.cCsToStr`, its evaluation soundness
   `Papers.arxiv_2103_15702.evalSignedDigit_cCsToStr`, and `Papers.arxiv_2103_15702.csToStr`.
5. **Non-vacuity and sharpness checks**: round-trip evaluation on
   `Papers.arxiv_2103_15702.thirdStream` and `Papers.arxiv_2103_15702.thirdRatCauchy`, concrete
   checks on `Papers.arxiv_2103_15702.cApproxSplitZeroPtFive`, a counterexample showing why
   `Papers.arxiv_2103_15702.cStrToCs` requires shifted modulus `p ↦ (p : ℕ) + 1`, and sharpness
   witnesses for `Papers.arxiv_2103_15702.approxSplit` and `Papers.arxiv_2103_15702.csToStr`.

## Main declarations

- `Papers.arxiv_2103_15702.coICompat`, `Papers.arxiv_2103_15702.cCoICompat`,
  `Papers.arxiv_2103_15702.cCoICompat_eq`,
  `Papers.arxiv_2103_15702.evalSignedDigit_cCoICompat`.
- `Papers.arxiv_2103_15702.coIClosureInv`, `Papers.arxiv_2103_15702.cCoIClosureInv`,
  `Papers.arxiv_2103_15702.cCoIClosureInv_eq`,
  `Papers.arxiv_2103_15702.evalSignedDigit_cCoIClosureInv`.
- `Papers.arxiv_2103_15702.cStrToCsInit`, `Papers.arxiv_2103_15702.cStrToCsStep`,
  `Papers.arxiv_2103_15702.cStrToCs`, `Papers.arxiv_2103_15702.cStrToCs_seq_eq`,
  `Papers.arxiv_2103_15702.cStrToCs_represents`, `Papers.arxiv_2103_15702.strToCs`.
- `Papers.arxiv_2103_15702.ratLeAbsBound`, `Papers.arxiv_2103_15702.approxSplit`,
  `Papers.arxiv_2103_15702.cApproxSplitZeroPtFive`,
  `Papers.arxiv_2103_15702.cApproxSplitZeroPtFive_true`,
  `Papers.arxiv_2103_15702.cApproxSplitZeroPtFive_false`.
- `Papers.arxiv_2103_15702.cCsToStrAux`, `Papers.arxiv_2103_15702.cCsToStrAux_represents`,
  `Papers.arxiv_2103_15702.csToStrAux`.
- `Papers.arxiv_2103_15702.cCsToStr`, `Papers.arxiv_2103_15702.cCsToStr_eq`,
  `Papers.arxiv_2103_15702.evalSignedDigit_cCsToStr`, `Papers.arxiv_2103_15702.csToStr`.
- Round-trip and sharpness witnesses (`Papers.arxiv_2103_15702.cStrToCs_thirdStream_represents`,
  `Papers.arxiv_2103_15702.evalSignedDigit_cCsToStr_cStrToCs_thirdStream`,
  `Papers.arxiv_2103_15702.evalSignedDigit_cCsToStr_thirdRatCauchy`,
  `Papers.arxiv_2103_15702.not_cStrToCs_id_mod_represents`).

## Source correspondence

- `limit.tex` (`arXiv:2103.15702v5`):
  - Section ``, Subsection 2.3 (`Basic lemmas`):
    - `` (`CoICompat`): `coICompat`, `cCoICompat`, `cCoICompat_eq`,
      `evalSignedDigit_cCoICompat`.
    - `` (`CoIClosureInv`): `coIClosureInv`, `cCoIClosureInv`,
      `cCoIClosureInv_eq`, `evalSignedDigit_cCoIClosureInv`.
  - Section ``, Subsection 2.4 (`Cauchy reals and signed digit streams`):
    - `` (`StrToCs`): `cStrToCsInit`, `cStrToCsStep`, `cStrToCs`,
      `cStrToCs_seq_eq`, `cStrToCs_represents`, `strToCs`.
    - `` (`ApproxSplit`): `ratLeAbsBound`, `approxSplit`,
      `cApproxSplitZeroPtFive`, `cApproxSplitZeroPtFive_true`, `cApproxSplitZeroPtFive_false`.
    - `CsToStrAux`: `cCsToStrAux`, `cCsToStrAux_represents`, `csToStrAux`.
    - `` (`CsToStr`): `cCsToStr`, `cCsToStr_eq`, `evalSignedDigit_cCsToStr`,
      `csToStr`.

## Formalization Notes

- `limit.tex`, Section ``, Subsection 2.4,
  `` (proof and Haskell listing `cStrToCs`):
  - Definition `` defines `x ∈ R` with a strict inequality
    `|x - as n| < 2^{-(p + 1)}` for `n ≥ M p`, whereas the proof of `` and
    `cStrToCs` set `M p := p` (`id : Pos -> Nat`). For `u = Stream'.const .one` (`x = 1`),
    `cStrToCsInit`/`cStrToCsStep` yield `(cStrToCs u).seq p = 1 - 2^{-(p + 1)}`, so
    `|1 - as p| = 2^{-(p + 1)}`, violating strict `< 2^{-(p + 1)}` (see
    `Papers.arxiv_2103_15702.not_cStrToCs_id_mod_represents`). Using the shifted modulus
    `fun p ↦ (p : ℕ) + 1` in `Papers.arxiv_2103_15702.cStrToCs` restores strict inequality for
    all signed-digit streams (`Papers.arxiv_2103_15702.cStrToCs_represents`).
  - Minor typographical notes in the same subsection: the informal sum formula in
    `` writes `∑_{i=1}^n d_i 2^{-i}` (starting at index `1`) rather than the
    `(n + 1)`-term sum `∑_{i=0}^n d_i 2^{-(i + 1)}` computed by `cStrToCsInit`/`cStrToCsStep`; the
    Haskell listing for `cApproxSplitZeroPtFive` writes `cApproxSplitZeropPtFive` on the defining
    equation; the informal case split in the proof of `CsToStrAux` writes strict inequalities
    (`x < -1/2`, `-1/2 < x < 1/2`, `1/2 < x`) rather than the overlapping closed intervals (`x ≤ 0`,
    `-1/2 ≤ x ≤ 1/2`, `0 ≤ x`) produced by `` and realized by
    `cCsToStrAux`; and the Haskell listing for `cCsToStr` writes `cStrToCsAux` instead of
    `cCsToStrAux`.
-/

public section

namespace Papers.arxiv_2103_15702

open Real PaperLib.Real
open scoped Stream'

/-! ### Basic closure lemmas for `Real.CoI` -/

section BasicLemmas

/-- Compatibility of `Real.CoI` with equality in `ℝ`, proved coinductively. -/
theorem coICompat {x y : ℝ} (hx : x ∈ CoI) (hxy : x = y) : y ∈ CoI := by
  refine coI_coind (X := {z : ℝ | ∃ w ∈ CoI, z = w}) ?_ ⟨x, hx, hxy.symm⟩
  rintro z ⟨w, hw, rfl⟩
  obtain ⟨d, w', hw', habs, hweq⟩ := coI_elim hw
  exact ⟨d, w', Set.mem_union_left _ hw', habs, hweq⟩

/-- Extracted stream transformer for `coICompat`. -/
@[expose]
def cCoICompat (u : Stream' SignedDigit) : Stream' SignedDigit :=
  strCoRec u (fun s ↦ (s.head, .inl s.tail))

/-- Definitional expansion of `cCoICompat`. -/
lemma cCoICompat_def (u : Stream' SignedDigit) :
    cCoICompat u = strCoRec u (fun s ↦ (s.head, .inl s.tail)) :=
  rfl

/-- `cCoICompat` computes the identity on signed-digit streams. -/
@[simp]
theorem cCoICompat_eq (u : Stream' SignedDigit) : cCoICompat u = u := by
  rw [cCoICompat_def, strCoRec_eq]
  exact Stream'.eta u

/-- `cCoICompat` preserves signed-digit stream evaluation. -/
theorem evalSignedDigit_cCoICompat (u : Stream' SignedDigit) :
    evalSignedDigit (cCoICompat u) = evalSignedDigit u := by
  rw [cCoICompat_eq]

/-- Backward closure of `Real.CoI` under prepending any signed digit `d`, proved coinductively. -/
theorem coIClosureInv {x : ℝ} (hx : x ∈ CoI) (d : SignedDigit) :
    (d.toReal + x) / 2 ∈ CoI := by
  refine coI_coind (X := {z : ℝ | ∃ e : SignedDigit, ∃ x' ∈ CoI, z = (e.toReal + x') / 2})
    ?_ ⟨d, x, hx, rfl⟩
  rintro z ⟨e, x', hx', rfl⟩
  exact ⟨e, x', Set.mem_union_left _ hx', abs_le_one_of_mem_coI hx', rfl⟩

/-- Extracted stream transformer for `coIClosureInv`. -/
@[expose]
def cCoIClosureInv (d : SignedDigit) (u : Stream' SignedDigit) : Stream' SignedDigit :=
  strCoRec (d, u) (fun p ↦ (p.1, .inl p.2))

/-- Definitional expansion of `cCoIClosureInv`. -/
lemma cCoIClosureInv_def (d : SignedDigit) (u : Stream' SignedDigit) :
    cCoIClosureInv d u = strCoRec (d, u) (fun p ↦ (p.1, .inl p.2)) :=
  rfl

/-- `cCoIClosureInv` prepends `d` to `u`. -/
@[simp]
theorem cCoIClosureInv_eq (d : SignedDigit) (u : Stream' SignedDigit) :
    cCoIClosureInv d u = d :: u := by
  rw [cCoIClosureInv_def, strCoRec_eq]

/-- `cCoIClosureInv d u` evaluates to `(d.toReal + Real.evalSignedDigit u) / 2`. -/
theorem evalSignedDigit_cCoIClosureInv (d : SignedDigit) (u : Stream' SignedDigit) :
    evalSignedDigit (cCoIClosureInv d u) = (d.toReal + evalSignedDigit u) / 2 := by
  rw [cCoIClosureInv_eq, evalSignedDigit_cons]

end BasicLemmas

/-! ### Translating signed-digit streams to Cauchy representations -/

section StreamToCauchy

/-- Initial rational approximation `(u.head / 2, u.tail)` for `cStrToCs`. -/
@[expose]
def cStrToCsInit (u : Stream' SignedDigit) : ℚ × Stream' SignedDigit :=
  ((u.head.toInt : ℚ) / 2, u.tail)

/-- Definitional expansion of `cStrToCsInit`. -/
lemma cStrToCsInit_def (u : Stream' SignedDigit) :
    cStrToCsInit u = ((u.head.toInt : ℚ) / 2, u.tail) :=
  rfl

/-- Inductive step updating `(a, u)` to `(a + u.head / (2^n * 2 * 2), u.tail)`. -/
@[expose]
def cStrToCsStep (n : ℕ) (p : ℚ × Stream' SignedDigit) : ℚ × Stream' SignedDigit :=
  (p.1 + (p.2.head.toInt : ℚ) / (((2 : ℚ) ^ n) * 2 * 2), p.2.tail)

/-- Definitional expansion of `cStrToCsStep`. -/
lemma cStrToCsStep_def (n : ℕ) (p : ℚ × Stream' SignedDigit) :
    cStrToCsStep n p = (p.1 + (p.2.head.toInt : ℚ) / (((2 : ℚ) ^ n) * 2 * 2), p.2.tail) :=
  rfl

/-- Constructive translation from a signed-digit stream to a rational Cauchy representation, using
the shifted modulus `p ↦ (p : ℕ) + 1` so that strict `< 2^{-(p + 1)}` precision holds. -/
@[expose]
def cStrToCs (u : Stream' SignedDigit) : RatCauchy :=
  ⟨fun n ↦ (Nat.rec (motive := fun _ ↦ ℚ × Stream' SignedDigit)
    (cStrToCsInit u) cStrToCsStep n).1, fun p ↦ (p : ℕ) + 1⟩

/-- Definitional expansion of `cStrToCs`. -/
lemma cStrToCs_def (u : Stream' SignedDigit) :
    cStrToCs u =
      ⟨fun n ↦ (Nat.rec (motive := fun _ ↦ ℚ × Stream' SignedDigit)
        (cStrToCsInit u) cStrToCsStep n).1, fun p ↦ (p : ℕ) + 1⟩ :=
  rfl

/-- Modulus projection of `cStrToCs u`. -/
@[simp]
lemma cStrToCs_mod (u : Stream' SignedDigit) (p : ℕ+) :
    (cStrToCs u).mod p = (p : ℕ) + 1 :=
  rfl

private lemma strToCsRec_eq (u : Stream' SignedDigit) (n : ℕ) :
    Nat.rec (motive := fun _ ↦ ℚ × Stream' SignedDigit) (cStrToCsInit u) cStrToCsStep n =
      (ratPartialSumSignedDigit u (n + 1), u.drop (n + 1)) := by
  induction n with
  | zero =>
    change cStrToCsInit u = _
    rw [cStrToCsInit_def, ratPartialSumSignedDigit_succ, ratPartialSumSignedDigit_zero,
      zero_add, Stream'.drop_succ, Stream'.drop_zero]
    refine Prod.ext ?_ rfl
    norm_num [Stream'.head]
    ring
  | succ n ih =>
    change cStrToCsStep n
      (Nat.rec (motive := fun _ ↦ ℚ × Stream' SignedDigit) (cStrToCsInit u) cStrToCsStep n) = _
    rw [ih, cStrToCsStep_def, Stream'.tail_drop']
    refine Prod.ext ?_ rfl
    conv_rhs => rw [ratPartialSumSignedDigit_succ]
    have hhead : (u.drop (n + 1)).head = u.get (n + 1) := by
      simp [Stream'.head, Stream'.get_drop]
    have hpow : (2 : ℚ) ^ (-(((n + 1 : ℕ) : ℤ) + 1)) = 1 / ((2 : ℚ) ^ n * 2 * 2) := by
      rw [Nat.cast_add, Nat.cast_one, zpow_neg, one_div]
      norm_cast
    rw [hhead, hpow, mul_one_div]

/-- The `n`-th term of `(cStrToCs u).seq` equals the `(n + 1)`-st rational partial sum
`Real.ratPartialSumSignedDigit u (n + 1)`. -/
@[simp]
theorem cStrToCs_seq_eq (u : Stream' SignedDigit) (n : ℕ) :
    (cStrToCs u).seq n = ratPartialSumSignedDigit u (n + 1) := by
  rw [cStrToCs_def]
  exact congrArg Prod.fst (strToCsRec_eq u n)

/-- `cStrToCs u` is a constructive Cauchy representation of `Real.evalSignedDigit u`. -/
theorem cStrToCs_represents (u : Stream' SignedDigit) :
    (cStrToCs u).Represents (evalSignedDigit u) := by
  rw [ratCauchy_represents_iff]
  refine ⟨fun a b hab ↦ ?_, fun p n hn ↦ ?_⟩
  · have hnat : (a : ℕ) ≤ (b : ℕ) := (PNat.coe_le_coe a b).mpr hab
    simp only [cStrToCs_mod]
    omega
  · simp only [cStrToCs_mod] at hn
    rw [cStrToCs_seq_eq, ratCast_ratPartialSumSignedDigit]
    have hbound := abs_evalSignedDigit_sub_partialSum_le u (n + 1)
    have hlt : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-((p : ℤ) + 1)) := by
      refine zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) ?_
      omega
    exact hbound.trans_lt hlt

/-- Every real number in `Real.CoI` belongs to `CauchyRealSet` and satisfies `|x| ≤ 1`. -/
theorem strToCs {x : ℝ} (hx : x ∈ CoI) : x ∈ CauchyRealSet ∧ |x| ≤ 1 := by
  obtain ⟨u, rfl⟩ := mem_coI_iff_exists_evalSignedDigit.mp hx
  exact ⟨mem_cauchyRealSet_iff.mpr ⟨cStrToCs u, cStrToCs_represents u⟩,
    abs_evalSignedDigit_le_one u⟩

end StreamToCauchy

/-! ### Approximate comparison splitting and Cauchy-to-stream translation -/

section CauchyToStream

/-- Every rational number `a` satisfies `|a| ≤ 2 ^ n` for some `n : ℕ`. -/
theorem ratLeAbsBound (a : ℚ) : ∃ n : ℕ, |a| ≤ (2 : ℚ) ^ n := by
  obtain ⟨n, hn⟩ := exists_nat_ge |a|
  refine ⟨n, hn.trans ?_⟩
  exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self

/-- Constructive approximate comparison splitting: for any `x ∈ CauchyRealSet` and rational
`a < b`, either `(a : ℝ) ≤ x` or `x ≤ (b : ℝ)`. -/
theorem approxSplit {a b : ℚ} {x : ℝ} (hx : x ∈ CauchyRealSet) (hab : a < b) :
    (a : ℝ) ≤ x ∨ x ≤ (b : ℝ) := by
  obtain ⟨r, hr⟩ := mem_cauchyRealSet_iff.mp hx
  rw [ratCauchy_represents_iff] at hr
  have hdiff_pos : (0 : ℝ) < ((b : ℝ) - (a : ℝ)) := sub_pos.mpr (Rat.cast_lt.mpr hab)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hdiff_pos (by norm_num : (1 : ℝ) / 2 < 1)
  let p : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  have herr : |x - (r.seq (r.mod p) : ℝ)| < (2 : ℝ) ^ (-((p : ℤ) + 1)) := hr.2 p (r.mod p) le_rfl
  have hpow_le : (2 : ℝ) ^ (-((p : ℤ) + 1)) ≤ ((1 : ℝ) / 2) ^ k / 2 := by
    have hexp : -((p : ℤ) + 1) = -((k + 2 : ℕ) : ℤ) := by
      have hp : (p : ℕ) = k + 1 := rfl
      omega
    rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, ← one_div, pow_succ, pow_succ]
    have hnonneg : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ k := by positivity
    linarith
  have herr_half : |x - (r.seq (r.mod p) : ℝ)| < ((b : ℝ) - (a : ℝ)) / 2 := by
    have hdiv : ((1 : ℝ) / 2) ^ k / 2 < ((b : ℝ) - (a : ℝ)) / 2 := by linarith
    exact herr.trans (hpow_le.trans_lt hdiv)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp herr_half
  rcases le_or_gt (r.seq (r.mod p) : ℝ) (((a : ℝ) + (b : ℝ)) / 2) with hmid | hmid
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

/-- Extracted decision procedure comparing `r.seq (r.mod 3)` against `1 / 4` to split
`0 < 1 / 2`. -/
@[expose]
def cApproxSplitZeroPtFive (r : RatCauchy) : Bool :=
  decide (r.seq (r.mod 3) ≤ 1 / 4)

/-- Definitional expansion of `cApproxSplitZeroPtFive`. -/
lemma cApproxSplitZeroPtFive_def (r : RatCauchy) :
    cApproxSplitZeroPtFive r = decide (r.seq (r.mod 3) ≤ 1 / 4) :=
  rfl

private lemma abs_sub_seq_mod_three_lt {r : RatCauchy} {x : ℝ} (hr : r.Represents x) :
    |x - (r.seq (r.mod 3) : ℝ)| < 1 / 16 := by
  rw [ratCauchy_represents_iff] at hr
  have h := hr.2 3 (r.mod 3) le_rfl
  have hpow : (2 : ℝ) ^ (-(((3 : ℕ+) : ℤ) + 1)) = 1 / 16 := by norm_num
  rwa [hpow] at h

/-- When `cApproxSplitZeroPtFive r` returns `true` for a representation `r` of `x`, we have
`x ≤ 1 / 2`. -/
theorem cApproxSplitZeroPtFive_true {r : RatCauchy} {x : ℝ} (hr : r.Represents x)
    (h : cApproxSplitZeroPtFive r = true) : x ≤ 1 / 2 := by
  rw [cApproxSplitZeroPtFive_def, decide_eq_true_eq] at h
  have hq : (r.seq (r.mod 3) : ℝ) ≤ 1 / 4 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr h
  have herr := (abs_lt.mp (abs_sub_seq_mod_three_lt hr)).2
  linarith

/-- When `cApproxSplitZeroPtFive r` returns `false` for a representation `r` of `x`, we have
`0 ≤ x`. -/
theorem cApproxSplitZeroPtFive_false {r : RatCauchy} {x : ℝ} (hr : r.Represents x)
    (h : cApproxSplitZeroPtFive r = false) : 0 ≤ x := by
  rw [cApproxSplitZeroPtFive_def, decide_eq_false_iff_not, not_le] at h
  have hq : (1 / 4 : ℝ) < (r.seq (r.mod 3) : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr h
  have herr := (abs_lt.mp (abs_sub_seq_mod_three_lt hr)).1
  linarith

/-- Extracted single-step digit and remainder extractor mapping a Cauchy representation `r` of
`x ∈ [-1, 1]` to `(d, r')` representing `2 * x - d ∈ [-1, 1]`. -/
@[expose]
def cCsToStrAux (r : RatCauchy) : SignedDigit × RatCauchy :=
  if r.seq (r.mod 3) ≤ -1 / 4 then
    (.negOne, ⟨fun n ↦ 2 * r.seq n + 1, fun p ↦ r.mod (p + 1)⟩)
  else if r.seq (r.mod 3) ≤ 1 / 4 then
    (.zero, ⟨fun n ↦ 2 * r.seq n, fun p ↦ r.mod (p + 1)⟩)
  else
    (.one, ⟨fun n ↦ 2 * r.seq n - 1, fun p ↦ r.mod (p + 1)⟩)

/-- Definitional expansion of `cCsToStrAux`. -/
lemma cCsToStrAux_def (r : RatCauchy) :
    cCsToStrAux r =
      if r.seq (r.mod 3) ≤ -1 / 4 then
        (.negOne, ⟨fun n ↦ 2 * r.seq n + 1, fun p ↦ r.mod (p + 1)⟩)
      else if r.seq (r.mod 3) ≤ 1 / 4 then
        (.zero, ⟨fun n ↦ 2 * r.seq n, fun p ↦ r.mod (p + 1)⟩)
      else
        (.one, ⟨fun n ↦ 2 * r.seq n - 1, fun p ↦ r.mod (p + 1)⟩) :=
  rfl

/-- Modulus projection of the remainder Cauchy representation returned by `cCsToStrAux`. -/
@[simp]
lemma cCsToStrAux_snd_mod (r : RatCauchy) (p : ℕ+) :
    (cCsToStrAux r).2.mod p = r.mod (p + 1) := by
  rw [cCsToStrAux_def]
  split_ifs <;> rfl

/-- Sequence projection of the remainder Cauchy representation returned by `cCsToStrAux`. -/
lemma cCsToStrAux_snd_seq (r : RatCauchy) (n : ℕ) :
    (cCsToStrAux r).2.seq n = 2 * r.seq n - ((cCsToStrAux r).1.toInt : ℚ) := by
  rw [cCsToStrAux_def]
  split_ifs
  · simp only [SignedDigit.toInt_negOne, Int.cast_neg, Int.cast_one]
    ring
  · simp
  · simp only [SignedDigit.toInt_one, Int.cast_one]

/-- Correctness of `cCsToStrAux`: if `r` represents `x` with `|x| ≤ 1`, then the returned Cauchy
representation `(cCsToStrAux r).2` represents `2 * x - d.toReal`, which lies in `[-1, 1]` and
satisfies `x = ((2 * x - d.toReal) + d.toReal) / 2`. -/
theorem cCsToStrAux_represents {r : RatCauchy} {x : ℝ} (hr : r.Represents x) (hx : |x| ≤ 1) :
    let res := cCsToStrAux r
    res.2.Represents (2 * x - res.1.toReal) ∧
      |2 * x - res.1.toReal| ≤ 1 ∧
      x = ((2 * x - res.1.toReal) + res.1.toReal) / 2 := by
  dsimp only
  have herr3 := abs_lt.mp (abs_sub_seq_mod_three_lt hr)
  rw [ratCauchy_represents_iff] at hr
  refine ⟨?_, ?_, by ring⟩
  · rw [ratCauchy_represents_iff]
    refine ⟨fun a b hab ↦ ?_, fun p n hn ↦ ?_⟩
    · simp only [cCsToStrAux_snd_mod]
      exact hr.1 (add_le_add hab le_rfl)
    · simp only [cCsToStrAux_snd_mod] at hn
      rw [cCsToStrAux_snd_seq]
      push_cast [← SignedDigit.toReal_eq_intCast]
      have hsub :
          |(2 * x - (cCsToStrAux r).1.toReal) - (2 * (r.seq n : ℝ) - (cCsToStrAux r).1.toReal)| =
            2 * |x - (r.seq n : ℝ)| := by
        rw [show (2 * x - (cCsToStrAux r).1.toReal) -
            (2 * (r.seq n : ℝ) - (cCsToStrAux r).1.toReal) = 2 * (x - (r.seq n : ℝ)) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hbound := hr.2 (p + 1) n hn
      have hpow : 2 * (2 : ℝ) ^ (-(((p + 1 : ℕ+) : ℤ) + 1)) = (2 : ℝ) ^ (-((p : ℤ) + 1)) := by
        have hp : ((p + 1 : ℕ+) : ℤ) = (p : ℤ) + 1 := by simp
        rw [hp, show -((p : ℤ) + 1 + 1) = -((p : ℤ) + 1) + (-1 : ℤ) by ring,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
        ring
      rw [hsub]
      linarith
  · obtain ⟨hx1, hx2⟩ := abs_le.mp hx
    rw [cCsToStrAux_def]
    split_ifs with h1 h2
    · have hq : (r.seq (r.mod 3) : ℝ) ≤ -1 / 4 := by
        simpa using (Rat.cast_le (K := ℝ)).mpr h1
      simp only [SignedDigit.toReal_negOne]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hq1 : (-1 / 4 : ℝ) < (r.seq (r.mod 3) : ℝ) := by
        simpa using (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge h1)
      have hq2 : (r.seq (r.mod 3) : ℝ) ≤ 1 / 4 := by
        simpa using (Rat.cast_le (K := ℝ)).mpr h2
      simp only [SignedDigit.toReal_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hq : (1 / 4 : ℝ) < (r.seq (r.mod 3) : ℝ) := by
        simpa using (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge h2)
      simp only [SignedDigit.toReal_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- One-step signed-digit decomposition on `CauchyRealSet ∩ [-1, 1]`. -/
theorem csToStrAux {x : ℝ} (hxR : x ∈ CauchyRealSet) (hx : |x| ≤ 1) :
    ∃ d : SignedDigit, ∃ y ∈ CauchyRealSet, |y| ≤ 1 ∧ x = (y + d.toReal) / 2 := by
  obtain ⟨r, hr⟩ := mem_cauchyRealSet_iff.mp hxR
  obtain ⟨hrep, hyabs, hxeq⟩ := cCsToStrAux_represents hr hx
  exact ⟨(cCsToStrAux r).1, 2 * x - (cCsToStrAux r).1.toReal,
    mem_cauchyRealSet_iff.mpr ⟨(cCsToStrAux r).2, hrep⟩, hyabs, hxeq⟩

/-- Corecursive translation from a constructive Cauchy representation `r` (representing some
`x ∈ [-1, 1]`) to a binary signed-digit stream. -/
@[expose]
def cCsToStr (r : RatCauchy) : Stream' SignedDigit :=
  strCoRec (cCsToStrAux r) (fun p ↦ (p.1, .inr (cCsToStrAux p.2)))

/-- Definitional expansion of `cCsToStr`. -/
lemma cCsToStr_def (r : RatCauchy) :
    cCsToStr r = strCoRec (cCsToStrAux r) (fun p ↦ (p.1, .inr (cCsToStrAux p.2))) :=
  rfl

/-- Head digit produced by `cCsToStr`. -/
@[simp]
lemma head_cCsToStr (r : RatCauchy) : (cCsToStr r).head = (cCsToStrAux r).1 := by
  rw [cCsToStr_def, head_strCoRec]

/-- Tail stream produced by `cCsToStr`. -/
@[simp]
lemma tail_cCsToStr (r : RatCauchy) : (cCsToStr r).tail = cCsToStr (cCsToStrAux r).2 := by
  rw [cCsToStr_def, tail_strCoRec, cCsToStr_def]

/-- One-step corecursive unfolding equation for `cCsToStr`. -/
theorem cCsToStr_eq (r : RatCauchy) :
    cCsToStr r = (cCsToStrAux r).1 :: cCsToStr (cCsToStrAux r).2 := by
  rw [← Stream'.eta (cCsToStr r), head_cCsToStr, tail_cCsToStr]

/-- Soundness of `cCsToStr`: if `r` represents `x` with `|x| ≤ 1`, then
`Real.evalSignedDigit (cCsToStr r) = x`. -/
theorem evalSignedDigit_cCsToStr {r : RatCauchy} {x : ℝ} (hr : r.Represents x) (hx : |x| ≤ 1) :
    evalSignedDigit (cCsToStr r) = x := by
  let R : SignedDigit × RatCauchy → ℝ → Prop := fun p z ↦
    |z| ≤ 1 ∧ p.2.Represents (2 * z - p.1.toReal) ∧ |2 * z - p.1.toReal| ≤ 1
  rw [cCsToStr_def]
  refine evalSignedDigit_strCoRec_of_abs_le_one R (fun _ _ hz ↦ hz.1) ?_
    ⟨hx, cCsToStrAux_represents hr hx |>.1, cCsToStrAux_represents hr hx |>.2.1⟩
  intro p z hp
  obtain ⟨_, hs, hy⟩ := hp
  obtain ⟨hrep', hy', _⟩ := cCsToStrAux_represents hs hy
  exact ⟨2 * z - p.1.toReal, ⟨hy, hrep', hy'⟩, by ring⟩

/-- Every real number `x ∈ CauchyRealSet` with `|x| ≤ 1` belongs to `Real.CoI`. -/
theorem csToStr {x : ℝ} (hxR : x ∈ CauchyRealSet) (hx : |x| ≤ 1) : x ∈ CoI := by
  let P : Set ℝ :=
    {z : ℝ | ∃ d : SignedDigit, ∃ y ∈ CauchyRealSet, |y| ≤ 1 ∧ z = (y + d.toReal) / 2}
  refine coI_coind (X := P) ?_ (csToStrAux hxR hx)
  rintro z ⟨d, y, hyR, hy, rfl⟩
  exact ⟨d, y, Set.mem_union_right _ (csToStrAux hyR hy), hy, by rw [add_comm]⟩

end CauchyToStream

/-! ### Non-vacuity round-trip and sharpness checks -/

section NonVacuity

/-- `cStrToCs thirdStream` represents `1 / 3`. -/
theorem cStrToCs_thirdStream_represents : (cStrToCs thirdStream).Represents (1 / 3) := by
  rw [← evalSignedDigit_thirdStream]
  exact cStrToCs_represents thirdStream

/-- Round-trip witness on `thirdStream`: translating `thirdStream` via `cStrToCs` and back via
`cCsToStr` evaluates to `1 / 3`. -/
theorem evalSignedDigit_cCsToStr_cStrToCs_thirdStream :
    evalSignedDigit (cCsToStr (cStrToCs thirdStream)) = 1 / 3 :=
  evalSignedDigit_cCsToStr cStrToCs_thirdStream_represents (by norm_num)

/-- Evaluation witness on `thirdRatCauchy`: `cCsToStr thirdRatCauchy` evaluates to `1 / 3`. -/
theorem evalSignedDigit_cCsToStr_thirdRatCauchy :
    evalSignedDigit (cCsToStr thirdRatCauchy) = 1 / 3 :=
  evalSignedDigit_cCsToStr thirdRatCauchy_represents (by norm_num)

/-- Concrete head-digit computation for the round-trip stream
`cCsToStr (cStrToCs thirdStream)`. -/
theorem head_cCsToStr_cStrToCs_thirdStream :
    (cCsToStr (cStrToCs thirdStream)).head = .one := by
  rw [head_cCsToStr, cCsToStrAux_def]
  have hseq : (cStrToCs thirdStream).seq ((cStrToCs thirdStream).mod 3) = 11 / 32 := by
    rw [cStrToCs_mod, cStrToCs_seq_eq]
    norm_num [ratPartialSumSignedDigit_succ, ratPartialSumSignedDigit_zero, thirdStream_def]
  rw [hseq]
  norm_num

/-- Concrete check: `cApproxSplitZeroPtFive` returns `true` on `RatCauchy.const 0`. -/
theorem cApproxSplitZeroPtFive_const_zero :
    cApproxSplitZeroPtFive (RatCauchy.const 0) = true := by
  simp [cApproxSplitZeroPtFive_def]

/-- Concrete check: `cApproxSplitZeroPtFive` returns `false` on `thirdRatCauchy`. -/
theorem cApproxSplitZeroPtFive_thirdRatCauchy :
    cApproxSplitZeroPtFive thirdRatCauchy = false := by
  rw [cApproxSplitZeroPtFive_def, decide_eq_false_iff_not, not_le]
  rw [thirdRatCauchy_mod, thirdRatCauchy_seq]
  norm_num [ratPartialSumSignedDigit_succ, ratPartialSumSignedDigit_zero, thirdStream_def]

/-- Erratum witness for the Cauchy modulus bound: using the unshifted modulus `p ↦ (p : ℕ)` in
`cStrToCs` fails the strict `< 2^{-(p + 1)}` requirement of `RatCauchy.Represents` at
`u = Stream'.const .one` (`1`). -/
theorem not_cStrToCs_id_mod_represents :
    ¬ ({ seq := (cStrToCs (Stream'.const .one)).seq,
         mod := fun p : ℕ+ ↦ (p : ℕ) } : RatCauchy).Represents
        (evalSignedDigit (Stream'.const .one)) := by
  intro hr
  rw [ratCauchy_represents_iff] at hr
  have h1 := hr.2 1 1 (by decide)
  have hseq : (cStrToCs (Stream'.const .one)).seq 1 = 3 / 4 := by
    rw [cStrToCs_seq_eq]
    norm_num [ratPartialSumSignedDigit_succ, ratPartialSumSignedDigit_zero]
  simp only [evalSignedDigit_const, SignedDigit.toReal_one, hseq] at h1
  norm_num at h1

/-- Sharpness check for `csToStr`: `2 ∈ CauchyRealSet`, yet `¬ (|2| ≤ 1)` and `2 ∉ Real.CoI`. -/
theorem not_csToStr_two :
    (2 : ℝ) ∈ CauchyRealSet ∧ ¬ (|(2 : ℝ)| ≤ 1) ∧ (2 : ℝ) ∉ CoI :=
  ⟨ratCast_mem_cauchyRealSet 2, by norm_num, two_notMem_coI⟩

/-- Sharpness check for `approxSplit`: the disjunction fails when `b < a`. -/
theorem not_approxSplit_of_gt :
    ∃ a b : ℚ, ∃ x ∈ CauchyRealSet, b < a ∧ ¬ ((a : ℝ) ≤ x ∨ x ≤ (b : ℝ)) := by
  refine ⟨1, 0, 1 / 2, ?_, by norm_num, by norm_num⟩
  simpa using ratCast_mem_cauchyRealSet (1 / 2)

end NonVacuity

end Papers.arxiv_2103_15702
