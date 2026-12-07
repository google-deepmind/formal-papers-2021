module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Federici, Ryota Tomioka, Patrick
   Forré, "An Information-theoretic Approach to Distribution Shifts", arXiv:2106.03783 (v2),
   https://arxiv.org/abs/2106.03783. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2106_03783.Defs

import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# CMNIST, d-CMNIST, and y-CMNIST Sample Carrier, Weights, and Splits (`arXiv:2106.03783v2`)

Formalization of the discrete sample carrier, exact rational conditional probabilities, joint
probability mass functions, probability measures, and train/test selection splits for CMNIST,
d-CMNIST, and y-CMNIST from Appendix C.1–C.3 of Federici, Tomioka, and Forré, *"An
Information-theoretic Approach to Distribution Shifts"* (`arXiv:2106.03783v2`), under standard
Lean axioms.

## Main declarations

* `CMNISTSample`, `cmnist{C,D,Y,E,T,X}`: discrete sample carrier and measurable variables.
* `cmnistSelProb`, `cmnistColorProb`, `cmnistLabelGivenDigitProb`, `dcmnistEnvProb`,
  `dcmnistDigitGivenEnvProb`, `ycmnistLabelGivenEnvProb`, `ycmnistDigitGivenLabelProb`: exact
  rational conditional probabilities.
* `{cmnist,dcmnist,ycmnist}Weight`, `{cmnist,dcmnist,ycmnist}PMF`,
  `{cmnist,dcmnist,ycmnist}Measure`: joint rational weights, `PMF`s, probability measures, and
  train/test split probabilities.
* `CMNISTCore`, `cmnistReduce`, `{cmnist,dcmnist,ycmnist}CoreNum`, `{full,train,test}CoreNum`,
  `coreNatProb`: reduced discrete core carrier and integer-weight counting helpers.

## Source correspondence

* Appendix C.1–C.3 (`sections/neurips/appendix.tex:322-461`): sample space, rational
  conditionals, joint distributions, and train/test splits for CMNIST, d-CMNIST, and y-CMNIST.

## Formalization Notes

None in this module (the Table 1 d-CMNIST numerical erratum is proved in
`CMNISTCriteriaAndErrata.lean` and documented under `## Formalization Notes` in `README.md`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_03783

/-! ### Sample carrier, projections, and exact rational weights -/

section SampleAndWeights

/-- Discrete sample carrier `(C, D, Y, E, T)` for CMNIST, d-CMNIST, and y-CMNIST. -/
abbrev CMNISTSample : Type := Bool × Fin 10 × Bool × Fin 3 × Bool

/-- Color projection `C` on `CMNISTSample` (`false` = green, `true` = red). -/
@[expose] def cmnistC (ω : CMNISTSample) : Bool := ω.1

/-- Unfolding of `cmnistC`. -/
theorem cmnistC_def (ω : CMNISTSample) : cmnistC ω = ω.1 := by rfl

/-- Digit projection `D` on `CMNISTSample`. -/
@[expose] def cmnistD (ω : CMNISTSample) : Fin 10 := ω.2.1

/-- Unfolding of `cmnistD`. -/
theorem cmnistD_def (ω : CMNISTSample) : cmnistD ω = ω.2.1 := by rfl

/-- Label projection `Y` on `CMNISTSample`. -/
@[expose] def cmnistY (ω : CMNISTSample) : Bool := ω.2.2.1

/-- Unfolding of `cmnistY`. -/
theorem cmnistY_def (ω : CMNISTSample) : cmnistY ω = ω.2.2.1 := by rfl

/-- Environment projection `E` on `CMNISTSample`. -/
@[expose] def cmnistE (ω : CMNISTSample) : Fin 3 := ω.2.2.2.1

/-- Unfolding of `cmnistE`. -/
theorem cmnistE_def (ω : CMNISTSample) : cmnistE ω = ω.2.2.2.1 := by rfl

/-- Binary selection indicator `T` on `CMNISTSample` (`true` = train, `false` = test). -/
@[expose] def cmnistT (ω : CMNISTSample) : Bool := ω.2.2.2.2

/-- Unfolding of `cmnistT`. -/
theorem cmnistT_def (ω : CMNISTSample) : cmnistT ω = ω.2.2.2.2 := by rfl

/-- Discrete sufficient picture feature `(C, D)` on `CMNISTSample`. -/
@[expose] def cmnistX (ω : CMNISTSample) : Bool × Fin 10 := (cmnistC ω, cmnistD ω)

/-- Unfolding of `cmnistX`. -/
theorem cmnistX_def (ω : CMNISTSample) : cmnistX ω = (cmnistC ω, cmnistD ω) := by rfl

@[simp] theorem cmnistC_mk (c : Bool) (d : Fin 10) (y : Bool) (e : Fin 3) (t : Bool) :
    cmnistC (c, d, y, e, t) = c := by rfl

@[simp] theorem cmnistD_mk (c : Bool) (d : Fin 10) (y : Bool) (e : Fin 3) (t : Bool) :
    cmnistD (c, d, y, e, t) = d := by rfl

@[simp] theorem cmnistY_mk (c : Bool) (d : Fin 10) (y : Bool) (e : Fin 3) (t : Bool) :
    cmnistY (c, d, y, e, t) = y := by rfl

@[simp] theorem cmnistE_mk (c : Bool) (d : Fin 10) (y : Bool) (e : Fin 3) (t : Bool) :
    cmnistE (c, d, y, e, t) = e := by rfl

@[simp] theorem cmnistT_mk (c : Bool) (d : Fin 10) (y : Bool) (e : Fin 3) (t : Bool) :
    cmnistT (c, d, y, e, t) = t := by rfl

@[simp] theorem cmnistX_mk (c : Bool) (d : Fin 10) (y : Bool) (e : Fin 3) (t : Bool) :
    cmnistX (c, d, y, e, t) = (c, d) := by rfl

/-- Measurability of `cmnistC`. -/
@[fun_prop] theorem measurable_cmnistC : Measurable cmnistC := Measurable.of_discrete

/-- Measurability of `cmnistD`. -/
@[fun_prop] theorem measurable_cmnistD : Measurable cmnistD := Measurable.of_discrete

/-- Measurability of `cmnistY`. -/
@[fun_prop] theorem measurable_cmnistY : Measurable cmnistY := Measurable.of_discrete

/-- Measurability of `cmnistE`. -/
@[fun_prop] theorem measurable_cmnistE : Measurable cmnistE := Measurable.of_discrete

/-- Measurability of `cmnistT`. -/
@[fun_prop] theorem measurable_cmnistT : Measurable cmnistT := Measurable.of_discrete

/-- Measurability of `cmnistX`. -/
@[fun_prop] theorem measurable_cmnistX : Measurable cmnistX := Measurable.of_discrete

/-- Deterministic selection probability $p(t \mid e)$: $t = \mathrm{true}$ iff $e \in \{0, 1\}$. -/
def cmnistSelProb (e : Fin 3) (t : Bool) : ℚ :=
  if t = decide (e.val < 2) then 1 else 0

/-- Unfolding of `cmnistSelProb`. -/
theorem cmnistSelProb_def (e : Fin 3) (t : Bool) :
    cmnistSelProb e t = if t = decide (e.val < 2) then 1 else 0 := by rfl

/-- Conditional color probability $p(c \mid y, e)$ shared across all three datasets. -/
def cmnistColorProb (y : Bool) (e : Fin 3) (c : Bool) : ℚ :=
  let p1 : ℚ :=
    if y then (if e = 0 then 1 / 10 else if e = 1 then 1 / 5 else 9 / 10)
    else (if e = 0 then 9 / 10 else if e = 1 then 4 / 5 else 1 / 10)
  if c then p1 else 1 - p1

/-- Unfolding of `cmnistColorProb`. -/
theorem cmnistColorProb_def (y : Bool) (e : Fin 3) (c : Bool) :
    cmnistColorProb y e c =
      let p1 : ℚ :=
        if y then (if e = 0 then 1 / 10 else if e = 1 then 1 / 5 else 9 / 10)
        else (if e = 0 then 9 / 10 else if e = 1 then 4 / 5 else 1 / 10)
      if c then p1 else 1 - p1 := by rfl

/-- Conditional label probability $p(y \mid d)$ for CMNIST and d-CMNIST. -/
def cmnistLabelGivenDigitProb (d : Fin 10) (y : Bool) : ℚ :=
  let p1 : ℚ := if d.val < 5 then 1 / 4 else 3 / 4
  if y then p1 else 1 - p1

/-- Unfolding of `cmnistLabelGivenDigitProb`. -/
theorem cmnistLabelGivenDigitProb_def (d : Fin 10) (y : Bool) :
    cmnistLabelGivenDigitProb d y =
      let p1 : ℚ := if d.val < 5 then 1 / 4 else 3 / 4
      if y then p1 else 1 - p1 := by rfl

/-- Marginal environment probability $p(e) = (1/2, 1/6, 1/3)$ for d-CMNIST and y-CMNIST. -/
def dcmnistEnvProb (e : Fin 3) : ℚ :=
  if e = 0 then 1 / 2 else if e = 1 then 1 / 6 else 1 / 3

/-- Unfolding of `dcmnistEnvProb`. -/
theorem dcmnistEnvProb_def (e : Fin 3) :
    dcmnistEnvProb e = if e = 0 then 1 / 2 else if e = 1 then 1 / 6 else 1 / 3 := by rfl

/-- Conditional digit probability $p(d \mid e)$ for d-CMNIST. -/
def dcmnistDigitGivenEnvProb (e : Fin 3) (d : Fin 10) : ℚ :=
  if e = 0 then (if d.val < 5 then 3 / 25 else 2 / 25)
  else if e = 1 then (if d.val < 5 then 1 / 25 else 4 / 25)
  else 1 / 10

/-- Unfolding of `dcmnistDigitGivenEnvProb`. -/
theorem dcmnistDigitGivenEnvProb_def (e : Fin 3) (d : Fin 10) :
    dcmnistDigitGivenEnvProb e d =
      if e = 0 then (if d.val < 5 then 3 / 25 else 2 / 25)
      else if e = 1 then (if d.val < 5 then 1 / 25 else 4 / 25) else 1 / 10 := by rfl

/-- Conditional label probability $p(y \mid e)$ for y-CMNIST. -/
def ycmnistLabelGivenEnvProb (e : Fin 3) (y : Bool) : ℚ :=
  let p0 : ℚ := if e = 0 then 3 / 5 else if e = 1 then 1 / 5 else 1 / 2
  if y then 1 - p0 else p0

/-- Unfolding of `ycmnistLabelGivenEnvProb`. -/
theorem ycmnistLabelGivenEnvProb_def (e : Fin 3) (y : Bool) :
    ycmnistLabelGivenEnvProb e y =
      let p0 : ℚ := if e = 0 then 3 / 5 else if e = 1 then 1 / 5 else 1 / 2
      if y then 1 - p0 else p0 := by rfl

/-- Conditional digit probability $p(d \mid y)$ for y-CMNIST. -/
def ycmnistDigitGivenLabelProb (y : Bool) (d : Fin 10) : ℚ :=
  if y then (if d.val < 5 then 1 / 20 else 3 / 20)
  else (if d.val < 5 then 3 / 20 else 1 / 20)

/-- Unfolding of `ycmnistDigitGivenLabelProb`. -/
theorem ycmnistDigitGivenLabelProb_def (y : Bool) (d : Fin 10) :
    ycmnistDigitGivenLabelProb y d =
      if y then (if d.val < 5 then 1 / 20 else 3 / 20)
      else (if d.val < 5 then 3 / 20 else 1 / 20) := by rfl

/-- Joint rational probability mass function for CMNIST. -/
def cmnistWeight (ω : CMNISTSample) : ℚ :=
  (1 / 10 : ℚ) * (1 / 3 : ℚ) * cmnistLabelGivenDigitProb (cmnistD ω) (cmnistY ω) *
    cmnistColorProb (cmnistY ω) (cmnistE ω) (cmnistC ω) * cmnistSelProb (cmnistE ω) (cmnistT ω)

/-- Unfolding of `cmnistWeight`. -/
theorem cmnistWeight_def (ω : CMNISTSample) :
    cmnistWeight ω = (1 / 10 : ℚ) * (1 / 3 : ℚ) *
      cmnistLabelGivenDigitProb (cmnistD ω) (cmnistY ω) *
      cmnistColorProb (cmnistY ω) (cmnistE ω) (cmnistC ω) *
      cmnistSelProb (cmnistE ω) (cmnistT ω) := by rfl

/-- Joint rational probability mass function for d-CMNIST. -/
def dcmnistWeight (ω : CMNISTSample) : ℚ :=
  dcmnistEnvProb (cmnistE ω) * dcmnistDigitGivenEnvProb (cmnistE ω) (cmnistD ω) *
    cmnistLabelGivenDigitProb (cmnistD ω) (cmnistY ω) *
    cmnistColorProb (cmnistY ω) (cmnistE ω) (cmnistC ω) * cmnistSelProb (cmnistE ω) (cmnistT ω)

/-- Unfolding of `dcmnistWeight`. -/
theorem dcmnistWeight_def (ω : CMNISTSample) :
    dcmnistWeight ω = dcmnistEnvProb (cmnistE ω) *
      dcmnistDigitGivenEnvProb (cmnistE ω) (cmnistD ω) *
      cmnistLabelGivenDigitProb (cmnistD ω) (cmnistY ω) *
      cmnistColorProb (cmnistY ω) (cmnistE ω) (cmnistC ω) *
      cmnistSelProb (cmnistE ω) (cmnistT ω) := by rfl

/-- Joint rational probability mass function for y-CMNIST. -/
def ycmnistWeight (ω : CMNISTSample) : ℚ :=
  dcmnistEnvProb (cmnistE ω) * ycmnistLabelGivenEnvProb (cmnistE ω) (cmnistY ω) *
    ycmnistDigitGivenLabelProb (cmnistY ω) (cmnistD ω) *
    cmnistColorProb (cmnistY ω) (cmnistE ω) (cmnistC ω) * cmnistSelProb (cmnistE ω) (cmnistT ω)

/-- Unfolding of `ycmnistWeight`. -/
theorem ycmnistWeight_def (ω : CMNISTSample) :
    ycmnistWeight ω = dcmnistEnvProb (cmnistE ω) *
      ycmnistLabelGivenEnvProb (cmnistE ω) (cmnistY ω) *
      ycmnistDigitGivenLabelProb (cmnistY ω) (cmnistD ω) *
      cmnistColorProb (cmnistY ω) (cmnistE ω) (cmnistC ω) *
      cmnistSelProb (cmnistE ω) (cmnistT ω) := by rfl

/-- Reduced 48-element discrete core `(C, D < 5, Y, E, T)` capturing all dataset probabilities. -/
abbrev CMNISTCore : Type := Bool × Bool × Bool × Fin 3 × Bool

/-- Projection from `CMNISTSample` to the reduced discrete core `CMNISTCore`. -/
@[expose] def cmnistReduce (ω : CMNISTSample) : CMNISTCore :=
  (cmnistC ω, decide ((cmnistD ω).val < 5), cmnistY ω, cmnistE ω, cmnistT ω)

/-- Unfolding of `cmnistReduce`. -/
theorem cmnistReduce_def (ω : CMNISTSample) :
    cmnistReduce ω = (cmnistC ω, decide ((cmnistD ω).val < 5), cmnistY ω, cmnistE ω, cmnistT ω) :=
  rfl

@[simp] theorem cmnistReduce_mk (c : Bool) (d : Fin 10) (y : Bool) (e : Fin 3) (t : Bool) :
    cmnistReduce (c, d, y, e, t) = (c, decide (d.val < 5), y, e, t) := by rfl

private def cmnistColorNum (y : Bool) (e : Fin 3) (c : Bool) : ℕ :=
  let p1 : ℕ :=
    if y then (if e = 0 then 1 else if e = 1 then 2 else 9)
    else (if e = 0 then 9 else if e = 1 then 8 else 1)
  if c then p1 else 10 - p1

/-- Integer weight numerator $6000 \, p_{\mathrm{CMNIST}}(\omega)$ on `CMNISTCore`. -/
@[expose] def cmnistCoreNum (κ : CMNISTCore) : ℕ :=
  let (c, low, y, e, t) := κ
  let p1 : ℕ :=
    if y then (if e = 0 then 1 else if e = 1 then 2 else 9)
    else (if e = 0 then 9 else if e = 1 then 8 else 1)
  5 * (if y then (if low then 1 else 3) else (if low then 3 else 1)) *
    (if c then p1 else 10 - p1) * (if t = decide (e.val < 2) then 1 else 0)

/-- Integer weight numerator $6000 \, p_{\mathrm{d\text{-}CMNIST}}(\omega)$ on `CMNISTCore`. -/
@[expose] def dcmnistCoreNum (κ : CMNISTCore) : ℕ :=
  let (c, low, y, e, t) := κ
  let p1 : ℕ :=
    if y then (if e = 0 then 1 else if e = 1 then 2 else 9)
    else (if e = 0 then 9 else if e = 1 then 8 else 1)
  (if e = 0 then (if low then 9 else 6) else if e = 1 then (if low then 1 else 4) else 5) *
    (if y then (if low then 1 else 3) else (if low then 3 else 1)) *
    (if c then p1 else 10 - p1) * (if t = decide (e.val < 2) then 1 else 0)

/-- Integer weight numerator $6000 \, p_{\mathrm{y\text{-}CMNIST}}(\omega)$ on `CMNISTCore`. -/
@[expose] def ycmnistCoreNum (κ : CMNISTCore) : ℕ :=
  let (c, low, y, e, t) := κ
  let p1 : ℕ :=
    if y then (if e = 0 then 1 else if e = 1 then 2 else 9)
    else (if e = 0 then 9 else if e = 1 then 8 else 1)
  (if e = 0 then (if y then 6 else 9) else if e = 1 then (if y then 4 else 1) else 5) *
    (if y then (if low then 1 else 3) else (if low then 3 else 1)) *
    (if c then p1 else 10 - p1) * (if t = decide (e.val < 2) then 1 else 0)

private lemma cmnistColorProb_eq_num (y : Bool) (e : Fin 3) (c : Bool) :
    cmnistColorProb y e c = (cmnistColorNum y e c : ℚ) / 10 := by
  cases y <;> fin_cases e <;> cases c <;> norm_num [cmnistColorProb_def, cmnistColorNum]

private lemma cmnistSelProb_eq_nat (e : Fin 3) (t : Bool) :
    cmnistSelProb e t = ((if t = decide (e.val < 2) then 1 else 0 : ℕ) : ℚ) := by
  rw [cmnistSelProb_def]; split_ifs <;> norm_num

/-- Full-distribution core integer weight multiplier ($2 \cdot w_{\mathrm{core}}$). -/
@[expose] def fullCoreNum (nw : CMNISTCore → ℕ) (κ : CMNISTCore) : ℕ := 2 * nw κ

/-- Unfolding of `fullCoreNum`. -/
theorem fullCoreNum_def (nw : CMNISTCore → ℕ) (κ : CMNISTCore) :
    fullCoreNum nw κ = 2 * nw κ := by rfl

/-- Training-split core integer weight multiplier ($3 \cdot w_{\mathrm{core}}$ for $t=1$). -/
@[expose] def trainCoreNum (nw : CMNISTCore → ℕ) (κ : CMNISTCore) : ℕ :=
  if κ.2.2.2.2 then 3 * nw κ else 0

/-- Unfolding of `trainCoreNum`. -/
theorem trainCoreNum_def (nw : CMNISTCore → ℕ) (κ : CMNISTCore) :
    trainCoreNum nw κ = if κ.2.2.2.2 then 3 * nw κ else 0 := by rfl

/-- Test-split core integer weight multiplier ($6 \cdot w_{\mathrm{core}}$ for $t=0$). -/
@[expose] def testCoreNum (nw : CMNISTCore → ℕ) (κ : CMNISTCore) : ℕ :=
  if !κ.2.2.2.2 then 6 * nw κ else 0

/-- Unfolding of `testCoreNum`. -/
theorem testCoreNum_def (nw : CMNISTCore → ℕ) (κ : CMNISTCore) :
    testCoreNum nw κ = if !κ.2.2.2.2 then 6 * nw κ else 0 := by rfl

private lemma cmnistWeight_eq_core (ω : CMNISTSample) :
    cmnistWeight ω = (fullCoreNum cmnistCoreNum (cmnistReduce ω) : ℚ) / 12000 := by
  rcases ω with ⟨c, d, y, e, t⟩
  simp only [cmnistWeight_def, cmnistReduce, cmnistC_mk, cmnistD_mk, cmnistY_mk, cmnistE_mk,
    cmnistT_mk, cmnistLabelGivenDigitProb_def, cmnistColorProb_eq_num, cmnistColorNum,
    cmnistSelProb_eq_nat, fullCoreNum, cmnistCoreNum]
  by_cases hd : d.val < 5 <;> cases y <;> fin_cases e <;> cases t <;> cases c <;>
    simp [hd] <;> ring

private lemma dcmnistWeight_eq_core (ω : CMNISTSample) :
    dcmnistWeight ω = (fullCoreNum dcmnistCoreNum (cmnistReduce ω) : ℚ) / 12000 := by
  rcases ω with ⟨c, d, y, e, t⟩
  simp only [dcmnistWeight_def, cmnistReduce, cmnistC_mk, cmnistD_mk, cmnistY_mk, cmnistE_mk,
    cmnistT_mk, dcmnistEnvProb_def, dcmnistDigitGivenEnvProb_def, cmnistLabelGivenDigitProb_def,
    cmnistColorProb_eq_num, cmnistColorNum, cmnistSelProb_eq_nat, fullCoreNum, dcmnistCoreNum]
  by_cases hd : d.val < 5 <;> cases y <;> fin_cases e <;> cases t <;> cases c <;>
    simp [hd] <;> ring

private lemma ycmnistWeight_eq_core (ω : CMNISTSample) :
    ycmnistWeight ω = (fullCoreNum ycmnistCoreNum (cmnistReduce ω) : ℚ) / 12000 := by
  rcases ω with ⟨c, d, y, e, t⟩
  simp only [ycmnistWeight_def, cmnistReduce, cmnistC_mk, cmnistD_mk, cmnistY_mk, cmnistE_mk,
    cmnistT_mk, dcmnistEnvProb_def, ycmnistLabelGivenEnvProb_def, ycmnistDigitGivenLabelProb_def,
    cmnistColorProb_eq_num, cmnistColorNum, cmnistSelProb_eq_nat, fullCoreNum, ycmnistCoreNum]
  by_cases hd : d.val < 5 <;> cases y <;> fin_cases e <;> cases t <;> cases c <;>
    simp [hd] <;> ring

private lemma sum_fin10_decide_lt_five {M : Type*} [AddCommMonoid M] (f : Bool → M) :
    ∑ d : Fin 10, f (decide (d.val < 5)) = 5 • f true + 5 • f false := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
  simp only [Nat.reduceAdd, Nat.reduceLT, decide_true, decide_false]
  abel

/-- Exact integer probability numerator $\sum_{\kappa} \mathbf{1}_{p(\kappa)} \, w(\kappa)$ on
`CMNISTCore` (representing $2400 \cdot P(p)$). -/
@[expose] def coreNatProb (nw : CMNISTCore → ℕ) (p : CMNISTCore → Bool) : ℕ :=
  let sumBool (g : Bool → ℕ) := g true + g false
  sumBool fun c ↦ sumBool fun low ↦ sumBool fun y ↦
    (fun g : Fin 3 → ℕ ↦ g 0 + g 1 + g 2) fun e ↦ sumBool fun t ↦
      if p (c, low, y, e, t) then nw (c, low, y, e, t) else 0

/-- Equivalence of `coreNatProb` with the `Fintype` sum over `CMNISTCore`. -/
lemma coreNatProb_eq_sum (nw : CMNISTCore → ℕ) (p : CMNISTCore → Bool) :
    coreNatProb nw p = ∑ κ : CMNISTCore, if p κ then nw κ else 0 := by
  simp only [coreNatProb, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, add_assoc]

/-- Lifting a core predicate sum from `CMNISTCore` to `CMNISTSample` multiplies by `5`. -/
lemma sum_cmnistSample_core_nat (nw : CMNISTCore → ℕ) (p : CMNISTCore → Bool) :
    ∑ ω : CMNISTSample, (if p (cmnistReduce ω) then nw (cmnistReduce ω) else 0) =
      5 * coreNatProb nw p := by
  rw [coreNatProb_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let G : Bool → ℕ := fun low ↦ ∑ r : Bool × Fin 3 × Bool,
    if p (c, low, r) then nw (c, low, r) else 0
  have hL : (∑ d : Fin 10, ∑ r : Bool × Fin 3 × Bool,
      if p (cmnistReduce (c, d, r)) then nw (cmnistReduce (c, d, r)) else 0) =
      5 • G true + 5 • G false := by
    rw [← sum_fin10_decide_lt_five G]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun ⟨y, e, t⟩ _ ↦ by
      simp [cmnistReduce]
  have hR : (∑ y : Bool × Bool × Fin 3 × Bool, if p (c, y) then nw (c, y) else 0) =
      G true + G false := by rw [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [Fintype.sum_prod_type, hL, hR, smul_eq_mul, smul_eq_mul, mul_add]

end SampleAndWeights

/-! ### Joint PMFs, probability measures, and train/test splits -/

section DistributionsAndSplits

private lemma weight_nonneg_of_core {w : CMNISTSample → ℚ} {nw : CMNISTCore → ℕ}
    (hw : ∀ ω, w ω = (nw (cmnistReduce ω) : ℚ) / 12000) (ω : CMNISTSample) : 0 ≤ w ω := by
  rw [hw]; positivity

private lemma weight_sum_of_core {w : CMNISTSample → ℚ} {nw : CMNISTCore → ℕ}
    (hw : ∀ ω, w ω = (nw (cmnistReduce ω) : ℚ) / 12000)
    (hsum : coreNatProb nw (fun _ ↦ true) = 2400) : ∑ ω : CMNISTSample, w ω = 1 := by
  simp_rw [hw, ← Finset.sum_div]
  have hs := sum_cmnistSample_core_nat nw (fun _ ↦ true)
  simp only [↓reduceIte] at hs
  have hcast : (∑ ω : CMNISTSample, (nw (cmnistReduce ω) : ℚ)) =
      ((∑ ω : CMNISTSample, nw (cmnistReduce ω) : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast, hs, hsum]; norm_num

private lemma ennreal_sum_ofReal_eq_one {w : CMNISTSample → ℚ} (hw0 : ∀ ω, 0 ≤ w ω)
    (hsum : ∑ ω : CMNISTSample, w ω = 1) : ∑ ω : CMNISTSample, ENNReal.ofReal (w ω) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ Rat.cast_nonneg.mpr (hw0 ω)), ← Rat.cast_sum,
    hsum, Rat.cast_one, ENNReal.ofReal_one]

/-- Nonnegativity of `cmnistWeight`. -/
theorem cmnistWeight_nonneg (ω : CMNISTSample) : 0 ≤ cmnistWeight ω :=
  weight_nonneg_of_core cmnistWeight_eq_core ω

/-- Nonnegativity of `dcmnistWeight`. -/
theorem dcmnistWeight_nonneg (ω : CMNISTSample) : 0 ≤ dcmnistWeight ω :=
  weight_nonneg_of_core dcmnistWeight_eq_core ω

/-- Nonnegativity of `ycmnistWeight`. -/
theorem ycmnistWeight_nonneg (ω : CMNISTSample) : 0 ≤ ycmnistWeight ω :=
  weight_nonneg_of_core ycmnistWeight_eq_core ω

/-- Total probability mass of `cmnistWeight` sums to `1`. -/
theorem cmnistWeight_sum : ∑ ω : CMNISTSample, cmnistWeight ω = 1 :=
  weight_sum_of_core cmnistWeight_eq_core (by decide)

/-- Total probability mass of `dcmnistWeight` sums to `1`. -/
theorem dcmnistWeight_sum : ∑ ω : CMNISTSample, dcmnistWeight ω = 1 :=
  weight_sum_of_core dcmnistWeight_eq_core (by decide)

/-- Total probability mass of `ycmnistWeight` sums to `1`. -/
theorem ycmnistWeight_sum : ∑ ω : CMNISTSample, ycmnistWeight ω = 1 :=
  weight_sum_of_core ycmnistWeight_eq_core (by decide)

/-- Discrete joint `PMF CMNISTSample` for CMNIST. -/
def cmnistPMF : PMF CMNISTSample :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (cmnistWeight ω))
    (ennreal_sum_ofReal_eq_one cmnistWeight_nonneg cmnistWeight_sum)

/-- Unfolding of `cmnistPMF`. -/
theorem cmnistPMF_def :
    cmnistPMF = PMF.ofFintype (fun ω ↦ ENNReal.ofReal (cmnistWeight ω))
      (by rw [← ENNReal.ofReal_sum_of_nonneg
          (fun ω _ ↦ Rat.cast_nonneg.mpr (cmnistWeight_nonneg ω)),
        ← Rat.cast_sum, cmnistWeight_sum, Rat.cast_one, ENNReal.ofReal_one]) := by rfl

/-- Pointwise evaluation of `cmnistPMF`. -/
@[simp] theorem cmnistPMF_apply (ω : CMNISTSample) :
    cmnistPMF ω = ENNReal.ofReal (cmnistWeight ω) := by rfl

/-- Support characterization for `cmnistPMF`. -/
theorem mem_support_cmnistPMF_iff (ω : CMNISTSample) :
    ω ∈ cmnistPMF.support ↔ 0 < cmnistWeight ω := by
  rw [PMF.mem_support_iff, cmnistPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le, Rat.cast_pos]

/-- Discrete joint `PMF CMNISTSample` for d-CMNIST. -/
def dcmnistPMF : PMF CMNISTSample :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (dcmnistWeight ω))
    (ennreal_sum_ofReal_eq_one dcmnistWeight_nonneg dcmnistWeight_sum)

/-- Unfolding of `dcmnistPMF`. -/
theorem dcmnistPMF_def :
    dcmnistPMF = PMF.ofFintype (fun ω ↦ ENNReal.ofReal (dcmnistWeight ω))
      (by rw [← ENNReal.ofReal_sum_of_nonneg
          (fun ω _ ↦ Rat.cast_nonneg.mpr (dcmnistWeight_nonneg ω)),
        ← Rat.cast_sum, dcmnistWeight_sum, Rat.cast_one, ENNReal.ofReal_one]) := by rfl

/-- Pointwise evaluation of `dcmnistPMF`. -/
@[simp] theorem dcmnistPMF_apply (ω : CMNISTSample) :
    dcmnistPMF ω = ENNReal.ofReal (dcmnistWeight ω) := by rfl

/-- Support characterization for `dcmnistPMF`. -/
theorem mem_support_dcmnistPMF_iff (ω : CMNISTSample) :
    ω ∈ dcmnistPMF.support ↔ 0 < dcmnistWeight ω := by
  rw [PMF.mem_support_iff, dcmnistPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le, Rat.cast_pos]

/-- Discrete joint `PMF CMNISTSample` for y-CMNIST. -/
def ycmnistPMF : PMF CMNISTSample :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (ycmnistWeight ω))
    (ennreal_sum_ofReal_eq_one ycmnistWeight_nonneg ycmnistWeight_sum)

/-- Unfolding of `ycmnistPMF`. -/
theorem ycmnistPMF_def :
    ycmnistPMF = PMF.ofFintype (fun ω ↦ ENNReal.ofReal (ycmnistWeight ω))
      (by rw [← ENNReal.ofReal_sum_of_nonneg
          (fun ω _ ↦ Rat.cast_nonneg.mpr (ycmnistWeight_nonneg ω)),
        ← Rat.cast_sum, ycmnistWeight_sum, Rat.cast_one, ENNReal.ofReal_one]) := by rfl

/-- Pointwise evaluation of `ycmnistPMF`. -/
@[simp] theorem ycmnistPMF_apply (ω : CMNISTSample) :
    ycmnistPMF ω = ENNReal.ofReal (ycmnistWeight ω) := by rfl

/-- Support characterization for `ycmnistPMF`. -/
theorem mem_support_ycmnistPMF_iff (ω : CMNISTSample) :
    ω ∈ ycmnistPMF.support ↔ 0 < ycmnistWeight ω := by
  rw [PMF.mem_support_iff, ycmnistPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le, Rat.cast_pos]

/-- Joint probability measure on `CMNISTSample` for CMNIST. -/
def cmnistMeasure : Measure CMNISTSample := cmnistPMF.toMeasure

/-- Unfolding of `cmnistMeasure`. -/
theorem cmnistMeasure_def : cmnistMeasure = cmnistPMF.toMeasure := by rfl

/-- `cmnistMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCmnistMeasure : IsProbabilityMeasure cmnistMeasure := by
  rw [cmnistMeasure_def]; infer_instance

/-- Singleton probability under `cmnistMeasure`. -/
@[simp] theorem cmnistMeasure_singleton (ω : CMNISTSample) :
    cmnistMeasure {ω} = ENNReal.ofReal (cmnistWeight ω) := by
  rw [cmnistMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
    cmnistPMF_apply]

/-- Real-valued singleton probability under `cmnistMeasure`. -/
theorem cmnistMeasure_real_singleton (ω : CMNISTSample) :
    cmnistMeasure.real {ω} = cmnistWeight ω := by
  rw [Measure.real, cmnistMeasure_singleton,
    ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (cmnistWeight_nonneg ω))]

/-- Joint probability measure on `CMNISTSample` for d-CMNIST. -/
def dcmnistMeasure : Measure CMNISTSample := dcmnistPMF.toMeasure

/-- Unfolding of `dcmnistMeasure`. -/
theorem dcmnistMeasure_def : dcmnistMeasure = dcmnistPMF.toMeasure := by rfl

/-- `dcmnistMeasure` is a probability measure. -/
instance instIsProbabilityMeasureDcmnistMeasure : IsProbabilityMeasure dcmnistMeasure := by
  rw [dcmnistMeasure_def]; infer_instance

/-- Singleton probability under `dcmnistMeasure`. -/
@[simp] theorem dcmnistMeasure_singleton (ω : CMNISTSample) :
    dcmnistMeasure {ω} = ENNReal.ofReal (dcmnistWeight ω) := by
  rw [dcmnistMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
    dcmnistPMF_apply]

/-- Real-valued singleton probability under `dcmnistMeasure`. -/
theorem dcmnistMeasure_real_singleton (ω : CMNISTSample) :
    dcmnistMeasure.real {ω} = dcmnistWeight ω := by
  rw [Measure.real, dcmnistMeasure_singleton,
    ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (dcmnistWeight_nonneg ω))]

/-- Joint probability measure on `CMNISTSample` for y-CMNIST. -/
def ycmnistMeasure : Measure CMNISTSample := ycmnistPMF.toMeasure

/-- Unfolding of `ycmnistMeasure`. -/
theorem ycmnistMeasure_def : ycmnistMeasure = ycmnistPMF.toMeasure := by rfl

/-- `ycmnistMeasure` is a probability measure. -/
instance instIsProbabilityMeasureYcmnistMeasure : IsProbabilityMeasure ycmnistMeasure := by
  rw [ycmnistMeasure_def]; infer_instance

/-- Singleton probability under `ycmnistMeasure`. -/
@[simp] theorem ycmnistMeasure_singleton (ω : CMNISTSample) :
    ycmnistMeasure {ω} = ENNReal.ofReal (ycmnistWeight ω) := by
  rw [ycmnistMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
    ycmnistPMF_apply]

/-- Real-valued singleton probability under `ycmnistMeasure`. -/
theorem ycmnistMeasure_real_singleton (ω : CMNISTSample) :
    ycmnistMeasure.real {ω} = ycmnistWeight ω := by
  rw [Measure.real, ycmnistMeasure_singleton,
    ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (ycmnistWeight_nonneg ω))]

/-- Measure of a decidable subset of a finite discrete space as a sum over singletons. -/
lemma measure_apply_eq_sum_ite {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (s : Set α) [DecidablePred (· ∈ s)] :
    μ s = ∑ x : α, if x ∈ s then μ {x} else 0 := by
  have hs : (↑(Finset.univ.filter (· ∈ s)) : Set α) = s := by ext x; simp
  rw [← Finset.sum_filter, sum_measure_singleton, hs]

/-- Probability of a core-factored event `{ω | p (cmnistReduce ω) = true}` via `coreNatProb`. -/
lemma core_set_prob_eq {μ : Measure CMNISTSample} {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    (p : CMNISTCore → Bool) :
    μ {ω | p (cmnistReduce ω) = true} = ENNReal.ofReal ((coreNatProb nw p : ℝ) / 2400) := by
  rw [measure_apply_eq_sum_ite]
  simp_rw [Set.mem_ofPred_eq, hμ, ← ENNReal.ofReal_zero, ← apply_ite ENNReal.ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> positivity)]
  congr 1
  have hsum : (∑ ω : CMNISTSample,
      if p (cmnistReduce ω) = true then ((nw (cmnistReduce ω) : ℝ) / 12000) else 0) =
      ((∑ ω : CMNISTSample, if p (cmnistReduce ω) then nw (cmnistReduce ω) else 0 : ℕ) : ℝ) /
        12000 := by
    rw [Nat.cast_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp
  rw [hsum, sum_cmnistSample_core_nat nw p]; push_cast; ring

private lemma core_train_test_prob {μ : Measure CMNISTSample} {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((fullCoreNum nw (cmnistReduce ω) : ℝ) / 12000))
    (htr : coreNatProb (fullCoreNum nw) (fun κ ↦ κ.2.2.2.2) = 1600)
    (hte : coreNatProb (fullCoreNum nw) (fun κ ↦ !κ.2.2.2.2) = 800) :
    μ (cmnistT ⁻¹' {true}) = 2 / 3 ∧ μ (cmnistT ⁻¹' {false}) = 1 / 3 := by
  have h1 : cmnistT ⁻¹' {true} = {ω | (fun κ : CMNISTCore ↦ κ.2.2.2.2) (cmnistReduce ω) = true} :=
    by ext ω; simp [cmnistReduce]
  have h0 : cmnistT ⁻¹' {false} =
      {ω | (fun κ : CMNISTCore ↦ !κ.2.2.2.2) (cmnistReduce ω) = true} := by
    ext ω; cases h : cmnistT ω <;> simp [cmnistReduce, h]
  refine ⟨?_, ?_⟩
  · rw [h1, core_set_prob_eq hμ (fun κ ↦ κ.2.2.2.2), htr,
      show ((1600 : ℕ) : ℝ) / 2400 = 2 / 3 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  · rw [h0, core_set_prob_eq hμ (fun κ ↦ !κ.2.2.2.2), hte,
      show ((800 : ℕ) : ℝ) / 2400 = 1 / 3 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

/-- Singleton probability under `cmnistMeasure` in core form. -/
lemma cmnistMeasure_singleton_core (ω : CMNISTSample) : cmnistMeasure {ω} =
    ENNReal.ofReal ((fullCoreNum cmnistCoreNum (cmnistReduce ω) : ℝ) / 12000) := by
  rw [cmnistMeasure_singleton, cmnistWeight_eq_core]; push_cast; rfl

/-- Singleton probability under `dcmnistMeasure` in core form. -/
lemma dcmnistMeasure_singleton_core (ω : CMNISTSample) : dcmnistMeasure {ω} =
    ENNReal.ofReal ((fullCoreNum dcmnistCoreNum (cmnistReduce ω) : ℝ) / 12000) := by
  rw [dcmnistMeasure_singleton, dcmnistWeight_eq_core]; push_cast; rfl

/-- Singleton probability under `ycmnistMeasure` in core form. -/
lemma ycmnistMeasure_singleton_core (ω : CMNISTSample) : ycmnistMeasure {ω} =
    ENNReal.ofReal ((fullCoreNum ycmnistCoreNum (cmnistReduce ω) : ℝ) / 12000) := by
  rw [ycmnistMeasure_singleton, ycmnistWeight_eq_core]; push_cast; rfl

/-- Train split probability $p(t = 1) = 2/3$ under CMNIST. -/
theorem cmnistMeasure_train_prob : cmnistMeasure (cmnistT ⁻¹' {true}) = 2 / 3 :=
  (core_train_test_prob cmnistMeasure_singleton_core (by decide) (by decide)).1

/-- Test split probability $p(t = 0) = 1/3$ under CMNIST. -/
theorem cmnistMeasure_test_prob : cmnistMeasure (cmnistT ⁻¹' {false}) = 1 / 3 :=
  (core_train_test_prob cmnistMeasure_singleton_core (by decide) (by decide)).2

/-- Train split probability $p(t = 1) = 2/3$ under d-CMNIST. -/
theorem dcmnistMeasure_train_prob : dcmnistMeasure (cmnistT ⁻¹' {true}) = 2 / 3 :=
  (core_train_test_prob dcmnistMeasure_singleton_core (by decide) (by decide)).1

/-- Test split probability $p(t = 0) = 1/3$ under d-CMNIST. -/
theorem dcmnistMeasure_test_prob : dcmnistMeasure (cmnistT ⁻¹' {false}) = 1 / 3 :=
  (core_train_test_prob dcmnistMeasure_singleton_core (by decide) (by decide)).2

/-- Train split probability $p(t = 1) = 2/3$ under y-CMNIST. -/
theorem ycmnistMeasure_train_prob : ycmnistMeasure (cmnistT ⁻¹' {true}) = 2 / 3 :=
  (core_train_test_prob ycmnistMeasure_singleton_core (by decide) (by decide)).1

/-- Test split probability $p(t = 0) = 1/3$ under y-CMNIST. -/
theorem ycmnistMeasure_test_prob : ycmnistMeasure (cmnistT ⁻¹' {false}) = 1 / 3 :=
  (core_train_test_prob ycmnistMeasure_singleton_core (by decide) (by decide)).2

/-- `trainMeasure cmnistT cmnistMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTrainCmnist :
    IsProbabilityMeasure (trainMeasure cmnistT cmnistMeasure) :=
  isProbabilityMeasure_trainMeasure (by rw [cmnistMeasure_train_prob]; norm_num)

/-- `testMeasure cmnistT cmnistMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTestCmnist :
    IsProbabilityMeasure (testMeasure cmnistT cmnistMeasure) :=
  isProbabilityMeasure_testMeasure (by rw [cmnistMeasure_test_prob]; norm_num)

/-- `trainMeasure cmnistT dcmnistMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTrainDcmnist :
    IsProbabilityMeasure (trainMeasure cmnistT dcmnistMeasure) :=
  isProbabilityMeasure_trainMeasure (by rw [dcmnistMeasure_train_prob]; norm_num)

/-- `testMeasure cmnistT dcmnistMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTestDcmnist :
    IsProbabilityMeasure (testMeasure cmnistT dcmnistMeasure) :=
  isProbabilityMeasure_testMeasure (by rw [dcmnistMeasure_test_prob]; norm_num)

/-- `trainMeasure cmnistT ycmnistMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTrainYcmnist :
    IsProbabilityMeasure (trainMeasure cmnistT ycmnistMeasure) :=
  isProbabilityMeasure_trainMeasure (by rw [ycmnistMeasure_train_prob]; norm_num)

/-- `testMeasure cmnistT ycmnistMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTestYcmnist :
    IsProbabilityMeasure (testMeasure cmnistT ycmnistMeasure) :=
  isProbabilityMeasure_testMeasure (by rw [ycmnistMeasure_test_prob]; norm_num)

end DistributionsAndSplits

end Papers.arxiv_2106_03783
