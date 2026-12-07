module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richárd Grünwald, Zsolt Páles, "Local and
   global comparison of nonsymmetric generalized Bajraktarević means", arXiv:2112.11871 (v2),
   https://arxiv.org/abs/2112.11871. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MeanInequalities.BajraktarevicMean.Basic
public import PaperLib.Analysis.MeanInequalities.BajraktarevicMean.DiagonalDerivatives
public import PaperLib.Analysis.MeanInequalities.BajraktarevicMean.LocalCriterion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Definitions and Preliminaries for Generalized Bajraktarević Means

This module formalizes the foundational definitions, building-block families, and preliminary
theorems from Richárd Grünwald and Zsolt Páles, *"Local and global comparison of nonsymmetric
generalized Bajraktarević means"* (`arXiv:2112.11871v2`, Sections 1–3), under standard Lean axioms:

1. **Weight sums and generalized Bajraktarević means**:
   `weightSum` (`p₀(x) = ∑ i, p i x`), `genBajraktarevicMean` (`A_{f,p}` on `I ^ n`), and the
   local and global comparison relations `IsLocallySmaller` and `IsGloballySmaller`, together with
   their `_def`, `_apply` / `_iff`, positivity, continuity, differentiability, and `C^ℓ` APIs.
2. **Power weights, power-logarithmic generators, and Stolarsky difference quotients**:
   `powerWeight` (`λ_i x ^ α_i`), `powerLogGen` (`x ^ a` for `a ≠ 0` and `log x` for `a = 0`),
   and `stolarskyDiffQuot` (`g_{r,s}(t)`), including derivative formulas, difference-quotient
   reductions, translation scaling, and monotonicity in `(min r s, max r s)`.
3. **Section 1 & Preliminaries theorems**:
   the strict mean property (`genBajraktarevicMean_strictMean`), global-to-local comparison
   (`isLocallySmaller_of_isGloballySmaller`), the Páles–Zakaria local comparison criterion
   (`thmPZ17_firstOrder`, `thmPZ17_secondOrder_necessary`, `thmPZ17_sufficient`, `thmPZ17`), and
   the Grünwald–Páles diagonal derivative formulas and `C^ℓ` regularity (`lemDB_part1`,
   `lemDB_part2a`, `lemDB_part2b`, `lemDB_contDiffOn`).

## Main declarations

* `Papers.arxiv_2112_11871.weightSum`, `weightSum_def`, `weightSum_apply`, `weightSum_pos`,
  `continuousOn_weightSum`, `differentiableOn_weightSum`, `contDiffOn_weightSum`,
  `hasDerivAt_weightSum`, `deriv_weightSum`.
* `Papers.arxiv_2112_11871.genBajraktarevicMean`, `genBajraktarevicMean_def`,
  `genBajraktarevicMean_apply`.
* `Papers.arxiv_2112_11871.IsLocallySmaller`, `isLocallySmaller_def`, `isLocallySmaller_iff`.
* `Papers.arxiv_2112_11871.IsGloballySmaller`, `isGloballySmaller_def`, `isGloballySmaller_iff`.
* `Papers.arxiv_2112_11871.powerWeight`, `powerWeight_def`, `powerWeight_apply`,
  `powerWeight_pos`, `contDiffOn_powerWeight`.
* `Papers.arxiv_2112_11871.powerLogGen`, `powerLogGen_def`, `powerLogGen_apply`,
  `powerLogGen_of_ne_zero`, `powerLogGen_zero`, `contDiffOn_powerLogGen`, `deriv_powerLogGen`,
  `deriv_powerLogGen_ne_zero`, `abs_deriv_powerLogGen`, `powerLogGen_sub_div_deriv`.
* `Papers.arxiv_2112_11871.stolarskyDiffQuot`, `stolarskyDiffQuot_def`,
  `stolarskyDiffQuot_apply`, `stolarskyDiffQuot_symm`, `stolarskyDiffQuot_add_const`,
  `stolarskyDiffQuot_le_of_min_max`.
* `Papers.arxiv_2112_11871.genBajraktarevicMean_strictMean`,
  `Papers.arxiv_2112_11871.isLocallySmaller_of_isGloballySmaller`.
* `Papers.arxiv_2112_11871.thmPZ17_firstOrder`,
  `Papers.arxiv_2112_11871.thmPZ17_secondOrder_necessary`,
  `Papers.arxiv_2112_11871.thmPZ17_sufficient`, `Papers.arxiv_2112_11871.thmPZ17`.
* `Papers.arxiv_2112_11871.lemDB_part1`, `Papers.arxiv_2112_11871.lemDB_part2a`,
  `Papers.arxiv_2112_11871.lemDB_part2b`, `Papers.arxiv_2112_11871.lemDB_contDiffOn`.

## Source correspondence

* `main.tex` (`arXiv:2112.11871v2`):
  * Section 1 (Eq. (1)): `genBajraktarevicMean`, `weightSum`, `genBajraktarevicMean_strictMean`.
  * Section 1 (Eq. (2)): `IsLocallySmaller`, `IsGloballySmaller`,
    `isLocallySmaller_of_isGloballySmaller`.
  * Section 2 (Theorem A): `thmPZ17_firstOrder`, `thmPZ17_secondOrder_necessary`,
    `thmPZ17_sufficient`, `thmPZ17`.
  * Section 2 (Lemma A): `lemDB_part1`, `lemDB_part2a`, `lemDB_part2b`, `lemDB_contDiffOn`.
  * Section 2 (Eq. (9), Eq. (13)): `powerWeight`, `powerLogGen`.
  * Section 3 (proof of Corollary 10): `stolarskyDiffQuot`.
-/

@[expose] public section

open Filter Function PaperLib Set
open scoped Matrix Topology

namespace Papers.arxiv_2112_11871

/-! ### 1. Weight Sums, Generalized Bajraktarević Means, and Comparison Predicates -/

/-- Sum `p₀(x) = ∑ i, p i x` of a family of weight functions `p : Fin n → ℝ → ℝ` at `x : ℝ`. -/
def weightSum {n : ℕ} (p : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin n, p i x

/-- Definitional expansion of `weightSum`. -/
theorem weightSum_def {n : ℕ} (p : Fin n → ℝ → ℝ) :
    weightSum p = fun x ↦ ∑ i : Fin n, p i x :=
  rfl

/-- Pointwise evaluation of `weightSum`. -/
@[simp, grind =]
theorem weightSum_apply {n : ℕ} (p : Fin n → ℝ → ℝ) (x : ℝ) :
    weightSum p x = ∑ i : Fin n, p i x :=
  rfl

/-- Positivity of `weightSum p x` when `0 < n` and every weight `p i x` is positive. -/
theorem weightSum_pos {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ} {x : ℝ}
    (hp : ∀ i, 0 < p i x) : 0 < weightSum p x :=
  Finset.sum_pos (fun i _ ↦ hp i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Continuity of `weightSum p` on `I` when each weight `p i` is continuous on `I`. -/
theorem continuousOn_weightSum {n : ℕ} {p : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hp : ∀ i, ContinuousOn (p i) I) : ContinuousOn (weightSum p) I := by
  rw [weightSum_def]
  have hsum : ∀ s : Finset (Fin n), ContinuousOn (fun x ↦ ∑ i ∈ s, p i x) I := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuousOn_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hp i).add ih
  exact hsum Finset.univ

/-- Differentiability of `weightSum p` on `I` when each weight `p i` is differentiable on `I`. -/
theorem differentiableOn_weightSum {n : ℕ} {p : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hp : ∀ i, DifferentiableOn ℝ (p i) I) : DifferentiableOn ℝ (weightSum p) I := by
  rw [weightSum_def]
  exact DifferentiableOn.fun_sum fun i _ ↦ hp i

/-- `C^ℓ` regularity of `weightSum p` on `I` when each weight `p i` is `C^ℓ` on `I`. -/
theorem contDiffOn_weightSum {n : ℕ} {ℓ : WithTop ℕ∞} {p : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hp : ∀ i, ContDiffOn ℝ ℓ (p i) I) : ContDiffOn ℝ ℓ (weightSum p) I := by
  rw [weightSum_def]
  exact ContDiffOn.sum fun i _ ↦ hp i

/-- Derivative relation `HasDerivAt` for `weightSum p` at `x`. -/
theorem hasDerivAt_weightSum {n : ℕ} {p : Fin n → ℝ → ℝ} {x : ℝ}
    (hp : ∀ i, DifferentiableAt ℝ (p i) x) :
    HasDerivAt (weightSum p) (∑ i : Fin n, deriv (p i) x) x := by
  rw [weightSum_def]
  exact HasDerivAt.fun_sum fun i _ ↦ (hp i).hasDerivAt

/-- Derivative formula `deriv (weightSum p) x = ∑ i, deriv (p i) x`. -/
theorem deriv_weightSum {n : ℕ} {p : Fin n → ℝ → ℝ} {x : ℝ}
    (hp : ∀ i, DifferentiableAt ℝ (p i) x) :
    deriv (weightSum p) x = ∑ i : Fin n, deriv (p i) x :=
  (hasDerivAt_weightSum hp).deriv

/-- The `n`-variable generalized Bajraktarević mean on `I : Set ℝ` with generator `f : ℝ → ℝ`
and weight functions `p : Fin n → ℝ → ℝ`. -/
noncomputable def genBajraktarevicMean (I : Set ℝ) (f : ℝ → ℝ) {n : ℕ}
    (p : Fin n → ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.bajraktarevicMean I f p x

/-- Definitional expansion of `genBajraktarevicMean`. -/
theorem genBajraktarevicMean_def (I : Set ℝ) (f : ℝ → ℝ) {n : ℕ}
    (p : Fin n → ℝ → ℝ) :
    genBajraktarevicMean I f p = Real.bajraktarevicMean I f p :=
  rfl

/-- Unfolding lemma for `genBajraktarevicMean`. -/
@[simp, grind =]
theorem genBajraktarevicMean_apply (I : Set ℝ) (f : ℝ → ℝ) {n : ℕ}
    (p : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    genBajraktarevicMean I f p x = Real.bajraktarevicMean I f p x :=
  rfl

/-- Local comparison of generalized Bajraktarević means on `I`: `genBajraktarevicMean I f p` is
locally smaller than `genBajraktarevicMean I g q` on `I`. -/
def IsLocallySmaller (I : Set ℝ) (f : ℝ → ℝ) {n : ℕ}
    (p : Fin n → ℝ → ℝ) (g : ℝ → ℝ) (q : Fin n → ℝ → ℝ) : Prop :=
  Real.LocallySmallerOn I n (genBajraktarevicMean I f p) (genBajraktarevicMean I g q)

/-- Definitional expansion of `IsLocallySmaller`. -/
theorem isLocallySmaller_def (I : Set ℝ) (f : ℝ → ℝ) {n : ℕ}
    (p : Fin n → ℝ → ℝ) (g : ℝ → ℝ) (q : Fin n → ℝ → ℝ) :
    IsLocallySmaller I f p g q =
      Real.LocallySmallerOn I n (genBajraktarevicMean I f p) (genBajraktarevicMean I g q) :=
  rfl

/-- Characterization of `IsLocallySmaller`. -/
@[simp, grind =]
theorem isLocallySmaller_iff {I : Set ℝ} {f : ℝ → ℝ} {n : ℕ}
    {p : Fin n → ℝ → ℝ} {g : ℝ → ℝ} {q : Fin n → ℝ → ℝ} :
    IsLocallySmaller I f p g q ↔
      Real.LocallySmallerOn I n (genBajraktarevicMean I f p) (genBajraktarevicMean I g q) :=
  Iff.rfl

/-- Global comparison of generalized Bajraktarević means on `I`: `genBajraktarevicMean I f p` is
globally smaller than `genBajraktarevicMean I g q` on `I`. -/
def IsGloballySmaller (I : Set ℝ) (f : ℝ → ℝ) {n : ℕ}
    (p : Fin n → ℝ → ℝ) (g : ℝ → ℝ) (q : Fin n → ℝ → ℝ) : Prop :=
  Real.GloballySmallerOn I n (genBajraktarevicMean I f p) (genBajraktarevicMean I g q)

/-- Definitional expansion of `IsGloballySmaller`. -/
theorem isGloballySmaller_def (I : Set ℝ) (f : ℝ → ℝ) {n : ℕ}
    (p : Fin n → ℝ → ℝ) (g : ℝ → ℝ) (q : Fin n → ℝ → ℝ) :
    IsGloballySmaller I f p g q =
      Real.GloballySmallerOn I n (genBajraktarevicMean I f p) (genBajraktarevicMean I g q) :=
  rfl

/-- Characterization of `IsGloballySmaller`. -/
@[simp, grind =]
theorem isGloballySmaller_iff {I : Set ℝ} {f : ℝ → ℝ} {n : ℕ}
    {p : Fin n → ℝ → ℝ} {g : ℝ → ℝ} {q : Fin n → ℝ → ℝ} :
    IsGloballySmaller I f p g q ↔
      Real.GloballySmallerOn I n (genBajraktarevicMean I f p) (genBajraktarevicMean I g q) :=
  Iff.rfl

/-! ### 2. Power Weights, Power-Logarithmic Generators, and Stolarsky Quotients -/

/-- Power weight function `x ↦ lam i * x ^ alpha i` on `(0, ∞)`. -/
noncomputable def powerWeight {n : ℕ} (lam alpha : Fin n → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  lam i * x ^ alpha i

/-- Definitional expansion of `powerWeight`. -/
theorem powerWeight_def {n : ℕ} (lam alpha : Fin n → ℝ) (i : Fin n) :
    powerWeight lam alpha i = fun x ↦ lam i * x ^ alpha i :=
  rfl

/-- Pointwise evaluation of `powerWeight`. -/
@[simp, grind =]
theorem powerWeight_apply {n : ℕ} (lam alpha : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    powerWeight lam alpha i x = lam i * x ^ alpha i :=
  rfl

/-- Positivity of `powerWeight lam alpha i x` for `0 < lam i` and `0 < x`. -/
theorem powerWeight_pos {n : ℕ} (lam alpha : Fin n → ℝ) (i : Fin n) {x : ℝ}
    (hlam : 0 < lam i) (hx : 0 < x) :
    0 < powerWeight lam alpha i x :=
  mul_pos hlam (Real.rpow_pos_of_pos hx (alpha i))

/-- Higher regularity of `powerWeight lam alpha i` on any subset `I ⊆ Set.Ioi (0 : ℝ)`. -/
theorem contDiffOn_powerWeight {n : ℕ} (lam alpha : Fin n → ℝ) (i : Fin n)
    {ℓ : WithTop ℕ∞} {I : Set ℝ} (hI : I ⊆ Set.Ioi 0) :
    ContDiffOn ℝ ℓ (powerWeight lam alpha i) I := by
  rw [powerWeight_def]
  refine ContDiffOn.const_smul (lam i) ?_
  intro x hx
  exact (Real.contDiffAt_rpow_const_of_ne (hI hx).ne').contDiffWithinAt

/-- Power-logarithmic generator family `f_a(x) = x ^ a` for `a ≠ 0` and `Real.log x` for
`a = 0` on `(0, ∞)`. -/
noncomputable def powerLogGen (a : ℝ) (x : ℝ) : ℝ :=
  if a ≠ 0 then x ^ a else Real.log x

/-- Definitional expansion of `powerLogGen`. -/
theorem powerLogGen_def (a : ℝ) :
    powerLogGen a = fun x ↦ if a ≠ 0 then x ^ a else Real.log x :=
  rfl

/-- Pointwise evaluation of `powerLogGen`. -/
@[simp, grind =]
theorem powerLogGen_apply (a x : ℝ) :
    powerLogGen a x = if a ≠ 0 then x ^ a else Real.log x :=
  rfl

/-- Value of `powerLogGen a x` when `a ≠ 0`. -/
theorem powerLogGen_of_ne_zero {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    powerLogGen a x = x ^ a := by
  simp only [powerLogGen_apply, eq_true ha, ite_true]

/-- Value of `powerLogGen 0 x`. -/
theorem powerLogGen_zero (x : ℝ) :
    powerLogGen 0 x = Real.log x := by
  simp only [powerLogGen_apply, ne_self_iff_false, ite_false]

/-- Higher regularity of `powerLogGen a` on any subset `I ⊆ Set.Ioi (0 : ℝ)`. -/
theorem contDiffOn_powerLogGen (a : ℝ) {ℓ : WithTop ℕ∞} {I : Set ℝ} (hI : I ⊆ Set.Ioi 0) :
    ContDiffOn ℝ ℓ (powerLogGen a) I := by
  rw [powerLogGen_def]
  split_ifs with ha
  · intro x hx
    exact (Real.contDiffAt_rpow_const_of_ne (hI hx).ne').contDiffWithinAt
  · intro x hx
    exact (Real.contDiffAt_log.mpr (hI hx).ne').contDiffWithinAt

/-- Derivative of `powerLogGen a` at any `x > 0`. -/
theorem deriv_powerLogGen (a : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (powerLogGen a) x = (if a ≠ 0 then a else 1) * x ^ (a - 1) := by
  by_cases ha : a ≠ 0
  · have hfun : powerLogGen a = fun y : ℝ ↦ y ^ a := by
      ext y
      exact powerLogGen_of_ne_zero ha y
    rw [hfun, (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).deriv]
    simp only [eq_true ha, ite_true]
  · have ha0 : a = 0 := not_ne_iff.mp ha
    subst ha0
    have hfun : powerLogGen 0 = Real.log := by
      ext y
      exact powerLogGen_zero y
    rw [hfun, (Real.hasDerivAt_log hx.ne').deriv]
    simp only [ne_self_iff_false, ite_false, one_mul, zero_sub, Real.rpow_neg_one]

/-- Nonvanishing of the derivative of `powerLogGen a` at any `x > 0`. -/
theorem deriv_powerLogGen_ne_zero (a : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (powerLogGen a) x ≠ 0 := by
  rw [deriv_powerLogGen a hx]
  refine mul_ne_zero ?_ (Real.rpow_pos_of_pos hx (a - 1)).ne'
  split_ifs with ha
  · exact ha
  · exact one_ne_zero

/-- Absolute value of the derivative of `powerLogGen a` at any `x > 0`. -/
theorem abs_deriv_powerLogGen (a : ℝ) {x : ℝ} (hx : 0 < x) :
    |deriv (powerLogGen a) x| = (if a ≠ 0 then |a| else 1) * x ^ (a - 1) := by
  rw [deriv_powerLogGen a hx, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx (a - 1))]
  split_ifs
  · rfl
  · rw [abs_one]

/-- Stolarsky difference quotient `g_{r,s}(t) = (t ^ r - t ^ s) / (r - s)` for `r ≠ s` and
`t ^ r * Real.log t` for `r = s`, defined for `0 < t`. -/
noncomputable def stolarskyDiffQuot (r s t : ℝ) : ℝ :=
  if r ≠ s then (t ^ r - t ^ s) / (r - s) else t ^ r * Real.log t

/-- Definitional expansion of `stolarskyDiffQuot`. -/
theorem stolarskyDiffQuot_def (r s : ℝ) :
    stolarskyDiffQuot r s =
      fun t ↦ if r ≠ s then (t ^ r - t ^ s) / (r - s) else t ^ r * Real.log t :=
  rfl

/-- Pointwise evaluation of `stolarskyDiffQuot`. -/
@[simp, grind =]
theorem stolarskyDiffQuot_apply (r s t : ℝ) :
    stolarskyDiffQuot r s t =
      if r ≠ s then (t ^ r - t ^ s) / (r - s) else t ^ r * Real.log t :=
  rfl

/-- Symmetry of `stolarskyDiffQuot r s t` in `r` and `s`. -/
theorem stolarskyDiffQuot_symm (r s t : ℝ) :
    stolarskyDiffQuot r s t = stolarskyDiffQuot s r t := by
  simp only [stolarskyDiffQuot_apply]
  by_cases hrs : r = s
  · subst hrs
    rfl
  · have hsr : s ≠ r := Ne.symm hrs
    simp only [eq_true hrs, eq_true hsr, ite_true]
    rw [← neg_sub (t ^ s) (t ^ r), ← neg_sub s r, neg_div_neg_eq]

/-- Difference-quotient identity relating `powerLogGen a` to `stolarskyDiffQuot a 0` for
`0 < x` and `0 < y`. -/
theorem powerLogGen_sub_div_deriv (a : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (powerLogGen a x - powerLogGen a y) / deriv (powerLogGen a) y =
      y * stolarskyDiffQuot a 0 (x / y) := by
  rw [deriv_powerLogGen a hy]
  by_cases ha : a ≠ 0
  · simp only [powerLogGen_apply, stolarskyDiffQuot_apply, eq_true ha, ite_true, sub_zero,
      Real.rpow_zero]
    rw [Real.div_rpow hx.le hy.le a, Real.rpow_sub hy a 1, Real.rpow_one]
    have hyp : y ^ a ≠ 0 := (Real.rpow_pos_of_pos hy a).ne'
    field_simp [ha, hy.ne', hyp]
  · have ha0 : a = 0 := not_ne_iff.mp ha
    subst ha0
    simp only [powerLogGen_apply, stolarskyDiffQuot_apply, ne_self_iff_false, ite_false,
      zero_sub, Real.rpow_zero, one_mul]
    rw [Real.rpow_neg_one, Real.log_div hx.ne' hy.ne']
    field_simp [hy.ne']

/-- Translation scaling identity `stolarskyDiffQuot (b + δ) δ t = t ^ δ * stolarskyDiffQuot b 0 t`
for `0 < t`. -/
theorem stolarskyDiffQuot_add_const (b δ : ℝ) {t : ℝ} (ht : 0 < t) :
    stolarskyDiffQuot (b + δ) δ t = t ^ δ * stolarskyDiffQuot b 0 t := by
  by_cases hb : b = 0
  · subst hb
    simp only [stolarskyDiffQuot_apply, zero_add, ne_self_iff_false, ite_false,
      Real.rpow_zero, one_mul]
  · have hbd : b + δ ≠ δ := fun h ↦ hb (by linarith)
    simp only [stolarskyDiffQuot_apply, eq_true hbd, eq_true hb, ite_true, sub_zero,
      Real.rpow_zero]
    rw [Real.rpow_add ht b δ]
    field_simp [hb]
    ring

private noncomputable def expSlope (z : ℝ) : ℝ :=
  if z ≠ 0 then (Real.exp z - 1) / z else 1

private noncomputable def expDivDiff (x y : ℝ) : ℝ :=
  if x ≠ y then (Real.exp x - Real.exp y) / (x - y) else Real.exp x

private lemma expDivDiff_symm (x y : ℝ) : expDivDiff x y = expDivDiff y x := by
  simp only [expDivDiff]
  by_cases hxy : x = y
  · subst hxy
    rfl
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [eq_true hxy, eq_true hyx, ite_true]
    rw [← neg_sub (Real.exp y) (Real.exp x), ← neg_sub y x, neg_div_neg_eq]

private lemma expDivDiff_eq_exp_mul (x y : ℝ) :
    expDivDiff x y = Real.exp y * expSlope (x - y) := by
  simp only [expDivDiff, expSlope]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    simp only [eq_true hxy, eq_true hsub, ite_true]
    have hexp : Real.exp x = Real.exp y * Real.exp (x - y) := by
      rw [← Real.exp_add, add_sub_cancel]
    rw [hexp]
    ring

private lemma expSlope_mono : Monotone expSlope := by
  have hpos_ge : ∀ z : ℝ, 0 < z → 1 ≤ expSlope z := by
    intro z hz
    simp only [expSlope, eq_true hz.ne', ite_true, one_le_div hz]
    linarith [Real.add_one_le_exp z]
  have hneg_le : ∀ z : ℝ, z < 0 → expSlope z ≤ 1 := by
    intro z hz
    simp only [expSlope, eq_true hz.ne, ite_true, div_le_iff_of_neg hz, one_mul]
    linarith [Real.add_one_le_exp z]
  rw [monotone_iff_forall_lt]
  intro z₁ z₂ hz
  by_cases hz₁0 : z₁ = 0
  · subst hz₁0
    simpa [expSlope] using hpos_ge z₂ hz
  · by_cases hz₂0 : z₂ = 0
    · subst hz₂0
      simpa [expSlope] using hneg_le z₁ hz
    · rcases lt_or_gt_of_ne hz₁0 with hz₁_neg | hz₁_pos <;>
        rcases lt_or_gt_of_ne hz₂0 with hz₂_neg | hz₂_pos
      · simp only [expSlope, eq_true hz₁0, eq_true hz₂0, ite_true]
        have hprod : 0 < z₁ * z₂ := mul_pos_of_neg_of_neg hz₁_neg hz₂_neg
        have hh : 0 < z₂ - z₁ := sub_pos.mpr hz
        have h1 : 0 ≤ Real.exp (-(z₂ - z₁)) - 1 + (z₂ - z₁) := by
          linarith [Real.add_one_le_exp (-(z₂ - z₁))]
        have h2 : 0 ≤ Real.exp (-z₂) - 1 + z₂ := by
          linarith [Real.add_one_le_exp (-z₂)]
        have hsum : 0 ≤ (-z₂) * (Real.exp (-(z₂ - z₁)) - 1 + (z₂ - z₁)) +
            (z₂ - z₁) * (Real.exp (-z₂) - 1 + z₂) :=
          add_nonneg (mul_nonneg (neg_pos.mpr hz₂_neg).le h1) (mul_nonneg hh.le h2)
        have hexp_mul := mul_nonneg (Real.exp_pos z₂).le hsum
        have he1 : Real.exp z₂ * Real.exp (-(z₂ - z₁)) = Real.exp z₁ := by
          rw [← Real.exp_add]
          congr 1
          ring
        have he2 : Real.exp z₂ * Real.exp (-z₂) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hcross : (Real.exp z₁ - 1) * z₂ ≤ (Real.exp z₂ - 1) * z₁ := by
          nlinarith
        have hdiv : ((Real.exp z₁ - 1) * z₂) / (z₁ * z₂) ≤
            ((Real.exp z₂ - 1) * z₁) / (z₁ * z₂) :=
          div_le_div_of_nonneg_right hcross hprod.le
        have hl : ((Real.exp z₁ - 1) * z₂) / (z₁ * z₂) = (Real.exp z₁ - 1) / z₁ := by
          field_simp [hz₁0, hz₂0]
        have hr : ((Real.exp z₂ - 1) * z₁) / (z₁ * z₂) = (Real.exp z₂ - 1) / z₂ := by
          field_simp [hz₁0, hz₂0]
        rwa [hl, hr] at hdiv
      · exact (hneg_le z₁ hz₁_neg).trans (hpos_ge z₂ hz₂_pos)
      · linarith
      · simp only [expSlope, eq_true hz₁0, eq_true hz₂0, ite_true,
          div_le_div_iff₀ hz₁_pos hz₂_pos]
        have hh : 0 < z₂ - z₁ := sub_pos.mpr hz
        have h1 : 0 ≤ Real.exp (z₂ - z₁) - 1 - (z₂ - z₁) := by
          linarith [Real.add_one_le_exp (z₂ - z₁)]
        have h2 : 0 ≤ Real.exp (-z₁) - 1 + z₁ := by
          linarith [Real.add_one_le_exp (-z₁)]
        have hsum : 0 ≤ z₁ * (Real.exp (z₂ - z₁) - 1 - (z₂ - z₁)) +
            (z₂ - z₁) * (Real.exp (-z₁) - 1 + z₁) :=
          add_nonneg (mul_nonneg hz₁_pos.le h1) (mul_nonneg hh.le h2)
        have hexp_mul := mul_nonneg (Real.exp_pos z₁).le hsum
        have he1 : Real.exp z₁ * Real.exp (z₂ - z₁) = Real.exp z₂ := by
          rw [← Real.exp_add, add_sub_cancel]
        have he2 : Real.exp z₁ * Real.exp (-z₁) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith

private lemma expDivDiff_le_of_le {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    expDivDiff x₁ y₁ ≤ expDivDiff x₂ y₂ := by
  have h1 : expDivDiff x₁ y₁ ≤ expDivDiff x₂ y₁ := by
    rw [expDivDiff_eq_exp_mul x₁ y₁, expDivDiff_eq_exp_mul x₂ y₁]
    exact mul_le_mul_of_nonneg_left (expSlope_mono (sub_le_sub_right hx y₁)) (Real.exp_pos y₁).le
  have h2 : expDivDiff x₂ y₁ ≤ expDivDiff x₂ y₂ := by
    rw [expDivDiff_symm x₂ y₁, expDivDiff_symm x₂ y₂,
      expDivDiff_eq_exp_mul y₁ x₂, expDivDiff_eq_exp_mul y₂ x₂]
    exact mul_le_mul_of_nonneg_left (expSlope_mono (sub_le_sub_right hy x₂)) (Real.exp_pos x₂).le
  exact h1.trans h2

private lemma expDivDiff_min_max (x y : ℝ) :
    expDivDiff x y = expDivDiff (min x y) (max x y) := by
  rcases le_total x y with hxy | hyx
  · simp [min_eq_left hxy, max_eq_right hxy]
  · simp [min_eq_right hyx, max_eq_left hyx, expDivDiff_symm]

private lemma stolarskyDiffQuot_eq_log_mul_expDivDiff (a b : ℝ) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≠ 1) :
    stolarskyDiffQuot a b t =
      Real.log t * expDivDiff (a * Real.log t) (b * Real.log t) := by
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht ht1
  have ha : t ^ a = Real.exp (a * Real.log t) := by
    rw [Real.rpow_def_of_pos ht a, mul_comm]
  have hb : t ^ b = Real.exp (b * Real.log t) := by
    rw [Real.rpow_def_of_pos ht b, mul_comm]
  by_cases hab : a = b
  · subst hab
    simp only [stolarskyDiffQuot_apply, expDivDiff, ne_self_iff_false, ite_false, ha]
    ring
  · have hab_log : a * Real.log t ≠ b * Real.log t := fun h ↦ hab (mul_right_cancel₀ hlog h)
    simp only [stolarskyDiffQuot_apply, expDivDiff, eq_true hab, eq_true hab_log, ite_true,
      ha, hb]
    field_simp [hab, hlog]

private lemma min_mul_of_nonneg_right' (a b c : ℝ) (hc : 0 ≤ c) :
    min (a * c) (b * c) = min a b * c := by
  rcases le_total a b with hab | hba
  · simp [min_eq_left hab, min_eq_left (mul_le_mul_of_nonneg_right hab hc)]
  · simp [min_eq_right hba, min_eq_right (mul_le_mul_of_nonneg_right hba hc)]

private lemma max_mul_of_nonneg_right' (a b c : ℝ) (hc : 0 ≤ c) :
    max (a * c) (b * c) = max a b * c := by
  rcases le_total a b with hab | hba
  · simp [max_eq_right hab, max_eq_right (mul_le_mul_of_nonneg_right hab hc)]
  · simp [max_eq_left hba, max_eq_left (mul_le_mul_of_nonneg_right hba hc)]

private lemma min_mul_of_nonpos_right' (a b c : ℝ) (hc : c ≤ 0) :
    min (a * c) (b * c) = max a b * c := by
  rcases le_total a b with hab | hba
  · simp [max_eq_right hab, min_eq_right (mul_le_mul_of_nonpos_right hab hc)]
  · simp [max_eq_left hba, min_eq_left (mul_le_mul_of_nonpos_right hba hc)]

private lemma max_mul_of_nonpos_right' (a b c : ℝ) (hc : c ≤ 0) :
    max (a * c) (b * c) = min a b * c := by
  rcases le_total a b with hab | hba
  · simp [min_eq_left hab, max_eq_left (mul_le_mul_of_nonpos_right hab hc)]
  · simp [min_eq_right hba, max_eq_right (mul_le_mul_of_nonpos_right hba hc)]

/-- Monotonicity of the Stolarsky difference quotient `stolarskyDiffQuot r s t` for `0 < t` with
respect to `(min r s, max r s)`. -/
theorem stolarskyDiffQuot_le_of_min_max {r s u v t : ℝ} (ht : 0 < t)
    (hmin : min r s ≤ min u v) (hmax : max r s ≤ max u v) :
    stolarskyDiffQuot r s t ≤ stolarskyDiffQuot u v t := by
  by_cases ht1 : t = 1
  · subst ht1
    have h1 : ∀ a b : ℝ, stolarskyDiffQuot a b 1 = 0 := by
      intro a b
      simp only [stolarskyDiffQuot_apply]
      split_ifs <;> simp
    rw [h1 r s, h1 u v]
  · set c : ℝ := Real.log t
    have hc : c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht ht1
    rw [stolarskyDiffQuot_eq_log_mul_expDivDiff r s ht ht1,
      stolarskyDiffQuot_eq_log_mul_expDivDiff u v ht ht1]
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hmin' : min (u * c) (v * c) ≤ min (r * c) (s * c) := by
        rw [min_mul_of_nonpos_right' u v c hc_neg.le, min_mul_of_nonpos_right' r s c hc_neg.le]
        exact mul_le_mul_of_nonpos_right hmax hc_neg.le
      have hmax' : max (u * c) (v * c) ≤ max (r * c) (s * c) := by
        rw [max_mul_of_nonpos_right' u v c hc_neg.le, max_mul_of_nonpos_right' r s c hc_neg.le]
        exact mul_le_mul_of_nonpos_right hmin hc_neg.le
      have hexp : expDivDiff (u * c) (v * c) ≤ expDivDiff (r * c) (s * c) := by
        rw [expDivDiff_min_max (u * c) (v * c), expDivDiff_min_max (r * c) (s * c)]
        exact expDivDiff_le_of_le hmin' hmax'
      exact mul_le_mul_of_nonpos_left hexp hc_neg.le
    · have hmin' : min (r * c) (s * c) ≤ min (u * c) (v * c) := by
        rw [min_mul_of_nonneg_right' r s c hc_pos.le, min_mul_of_nonneg_right' u v c hc_pos.le]
        exact mul_le_mul_of_nonneg_right hmin hc_pos.le
      have hmax' : max (r * c) (s * c) ≤ max (u * c) (v * c) := by
        rw [max_mul_of_nonneg_right' r s c hc_pos.le, max_mul_of_nonneg_right' u v c hc_pos.le]
        exact mul_le_mul_of_nonneg_right hmax hc_pos.le
      have hexp : expDivDiff (r * c) (s * c) ≤ expDivDiff (u * c) (v * c) := by
        rw [expDivDiff_min_max (r * c) (s * c), expDivDiff_min_max (u * c) (v * c)]
        exact expDivDiff_le_of_le hmin' hmax'
      exact mul_le_mul_of_nonneg_left hexp hc_pos.le

/-! ### 3. Section 1 & Preliminaries Paper Statements -/

/-- Every generalized Bajraktarević mean on a nonempty open interval `I` with continuous,
strictly monotone (increasing or decreasing) generator `f`, positive arity `0 < n`, and
everywhere positive weights `p i y > 0` on `I` is a strict mean on `I`. -/
theorem genBajraktarevicMean_strictMean {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hfc : ContinuousOn f I) (hf : StrictMonoOn f I ∨ StrictAntiOn f I)
    {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ} (hp : ∀ i, ∀ y ∈ I, 0 < p i y) :
    Real.IsStrictMeanOn I n (genBajraktarevicMean I f p) :=
  Real.isStrictMeanOn_bajraktarevicMean hI hfc hf hn hp

/-- Global comparison of two generalized Bajraktarević means on a nonempty open interval `I`
implies local comparison on `I`. -/
theorem isLocallySmaller_of_isGloballySmaller {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} {n : ℕ} {p : Fin n → ℝ → ℝ} {g : ℝ → ℝ} {q : Fin n → ℝ → ℝ}
    (hglob : IsGloballySmaller I f p g q) :
    IsLocallySmaller I f p g q :=
  hglob.locallySmallerOn hI.isOpen

/-- First-order necessary condition of the Páles–Zakaria local comparison criterion: if `M` and `N`
are `n`-variable means on `I` with `M` locally smaller than `N` and both partially differentiable
at every diagonal point `(y, …, y)` (`y ∈ I`), then their first-order diagonal partial derivatives
agree at every `y ∈ I`. -/
theorem thmPZ17_firstOrder {I : Set ℝ} {n : ℕ}
    {M N : (Fin n → ℝ) → ℝ} (hM : Real.IsMeanOn I n M) (hN : Real.IsMeanOn I n N)
    (hloc : Real.LocallySmallerOn I n M N)
    (hMd : ∀ i : Fin n, ∀ y ∈ I,
      DifferentiableAt ℝ (fun t ↦ M (Function.update (fun _ ↦ y) i t)) y)
    (hNd : ∀ i : Fin n, ∀ y ∈ I,
      DifferentiableAt ℝ (fun t ↦ N (Function.update (fun _ ↦ y) i t)) y)
    (i : Fin n) {y : ℝ} (hy : y ∈ I) :
    deriv (fun t ↦ M (Function.update (fun _ ↦ y) i t)) y =
      deriv (fun t ↦ N (Function.update (fun _ ↦ y) i t)) y :=
  Real.partialDeriv_diag_eq_of_locallySmallerOn hM hN hloc hMd hNd i hy

/-- Second-order necessary condition of the Páles–Zakaria local comparison criterion: if `M` and
`N` are `n`-variable means on `I` with `M` locally smaller than `N` and both twice differentiable
at every diagonal point `(y, …, y)` (`y ∈ I`), then the `(n - 1) × (n - 1)` leading principal
submatrix of `D²N(y, …, y) - D²M(y, …, y)` is positive semidefinite for every `y ∈ I`. -/
theorem thmPZ17_secondOrder_necessary {I : Set ℝ} {n : ℕ}
    {M N : (Fin n → ℝ) → ℝ} (hM : Real.IsMeanOn I n M) (hN : Real.IsMeanOn I n N)
    (hloc : Real.LocallySmallerOn I n M N)
    (hM1 : ∀ y ∈ I, ∀ᶠ x in 𝓝 (fun _ : Fin n ↦ y), DifferentiableAt ℝ M x)
    (hM2 : ∀ y ∈ I, DifferentiableAt ℝ (fderiv ℝ M) (fun _ : Fin n ↦ y))
    (hN1 : ∀ y ∈ I, ∀ᶠ x in 𝓝 (fun _ : Fin n ↦ y), DifferentiableAt ℝ N x)
    (hN2 : ∀ y ∈ I, DifferentiableAt ℝ (fderiv ℝ N) (fun _ : Fin n ↦ y))
    {y : ℝ} (hy : y ∈ I) :
    Matrix.PosSemidef (fun i j : Fin (n - 1) ↦
      fderiv ℝ (fderiv ℝ N) (fun _ ↦ y)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1) -
      fderiv ℝ (fderiv ℝ M) (fun _ ↦ y)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1)) :=
  Real.hessianSubmatrix_posSemidef_of_locallySmallerOn hM hN hloc hM1 hM2 hN1 hN2 hy

/-- Second-order sufficient condition of the Páles–Zakaria local comparison criterion: if `2 ≤ n`,
`M` and `N` are `n`-variable means on a nonempty open interval `I` that are `C²` at every diagonal
point `(y, …, y)` (`y ∈ I`), have equal first-order partial derivatives along the diagonal, and
satisfy positive definiteness of the `(n - 1) × (n - 1)` leading principal submatrix of
`D²N(y, …, y) - D²M(y, …, y)` for all `y ∈ I`, then `M` is locally smaller than `N` on `I`. -/
theorem thmPZ17_sufficient {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {n : ℕ} (hn : 2 ≤ n) {M N : (Fin n → ℝ) → ℝ}
    (hM : Real.IsMeanOn I n M) (hN : Real.IsMeanOn I n N)
    (hMC2 : ∀ y ∈ I, ContDiffAt ℝ 2 M (fun _ : Fin n ↦ y))
    (hNC2 : ∀ y ∈ I, ContDiffAt ℝ 2 N (fun _ : Fin n ↦ y))
    (hfirst : ∀ i : Fin n, ∀ y ∈ I,
      deriv (fun t ↦ M (Function.update (fun _ ↦ y) i t)) y =
        deriv (fun t ↦ N (Function.update (fun _ ↦ y) i t)) y)
    (hpos : ∀ y ∈ I, Matrix.PosDef (fun i j : Fin (n - 1) ↦
      fderiv ℝ (fderiv ℝ N) (fun _ ↦ y)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1) -
      fderiv ℝ (fderiv ℝ M) (fun _ ↦ y)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1))) :
    Real.LocallySmallerOn I n M N :=
  Real.locallySmallerOn_of_hessianSubmatrix_posDef hI hn hM hN hMC2 hNC2 hfirst hpos

/-- Full Páles–Zakaria local comparison theorem combining first-order necessary, second-order
necessary, and second-order sufficient conditions for `n`-variable means (`2 ≤ n`) on a nonempty
open interval `I`. -/
theorem thmPZ17 {I : Set ℝ} (hI : Real.IsOpenInterval I) {n : ℕ} (hn : 2 ≤ n)
    {M N : (Fin n → ℝ) → ℝ} (hM : Real.IsMeanOn I n M) (hN : Real.IsMeanOn I n N) :
    (Real.LocallySmallerOn I n M N →
      (∀ i : Fin n, ∀ y ∈ I,
        DifferentiableAt ℝ (fun t ↦ M (Function.update (fun _ ↦ y) i t)) y) →
      (∀ i : Fin n, ∀ y ∈ I,
        DifferentiableAt ℝ (fun t ↦ N (Function.update (fun _ ↦ y) i t)) y) →
      ∀ i : Fin n, ∀ y ∈ I,
        deriv (fun t ↦ M (Function.update (fun _ ↦ y) i t)) y =
          deriv (fun t ↦ N (Function.update (fun _ ↦ y) i t)) y) ∧
    (Real.LocallySmallerOn I n M N →
      (∀ y ∈ I, ∀ᶠ x in 𝓝 (fun _ : Fin n ↦ y), DifferentiableAt ℝ M x) →
      (∀ y ∈ I, DifferentiableAt ℝ (fderiv ℝ M) (fun _ : Fin n ↦ y)) →
      (∀ y ∈ I, ∀ᶠ x in 𝓝 (fun _ : Fin n ↦ y), DifferentiableAt ℝ N x) →
      (∀ y ∈ I, DifferentiableAt ℝ (fderiv ℝ N) (fun _ : Fin n ↦ y)) →
      ∀ y ∈ I, Matrix.PosSemidef (fun i j : Fin (n - 1) ↦
        fderiv ℝ (fderiv ℝ N) (fun _ ↦ y)
          (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
          (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1) -
        fderiv ℝ (fderiv ℝ M) (fun _ ↦ y)
          (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
          (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1))) ∧
    ((∀ y ∈ I, ContDiffAt ℝ 2 M (fun _ : Fin n ↦ y)) →
      (∀ y ∈ I, ContDiffAt ℝ 2 N (fun _ : Fin n ↦ y)) →
      (∀ i : Fin n, ∀ y ∈ I,
        deriv (fun t ↦ M (Function.update (fun _ ↦ y) i t)) y =
          deriv (fun t ↦ N (Function.update (fun _ ↦ y) i t)) y) →
      (∀ y ∈ I, Matrix.PosDef (fun i j : Fin (n - 1) ↦
        fderiv ℝ (fderiv ℝ N) (fun _ ↦ y)
          (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
          (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1) -
        fderiv ℝ (fderiv ℝ M) (fun _ ↦ y)
          (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
          (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1))) →
      Real.LocallySmallerOn I n M N) :=
  ⟨fun hloc hMd hNd i _ hy ↦ thmPZ17_firstOrder hM hN hloc hMd hNd i hy,
    fun hloc hM1 hM2 hN1 hN2 _ hy ↦ thmPZ17_secondOrder_necessary hM hN hloc hM1 hM2 hN1 hN2 hy,
    fun hMC2 hNC2 hfirst hpos ↦ thmPZ17_sufficient hI hn hM hN hMC2 hNC2 hfirst hpos⟩

/-- First-order diagonal partial derivative formula for a generalized Bajraktarević mean:
when `f` is differentiable with nonvanishing derivative on `I`, all weights `p k` are strictly
positive on `I`, and `p i` is continuous on `I`, the `i`-th coordinate slice through `(y, …, y)`
(`y ∈ I`) has derivative `p i y / weightSum p y` at `y`. -/
theorem lemDB_part1 {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {n : ℕ} {p : Fin n → ℝ → ℝ} (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x)
    (i : Fin n) (hp_cont : ContinuousOn (p i) I) {y : ℝ} (hy : y ∈ I) :
    HasDerivAt (fun t ↦ genBajraktarevicMean I f p (Function.update (fun _ ↦ y) i t))
      (p i y / weightSum p y) y :=
  Real.hasDerivAt_bajraktarevicMean_slice hI hf hf' hp_pos i hp_cont hy

/-- Pure second-order diagonal partial derivative formula for a generalized Bajraktarević mean:
when `f` is twice differentiable with nonvanishing first derivative on `I`, all weights `p k` are
strictly positive on `I`, and `p i` is `C¹` on `I`, the pure second-order `i`-th coordinate
partial derivative along the diagonal at `y ∈ I` exists and equals
`2 * deriv (p i) y * (weightSum p y - p i y) / weightSum p y ^ 2 +
p i y * (weightSum p y - p i y) / weightSum p y ^ 2 * (deriv (deriv f) y / deriv f y)`. -/
theorem lemDB_part2a {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hf'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x)
    {n : ℕ} {p : Fin n → ℝ → ℝ} (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x)
    (i : Fin n) (hp_c1 : ContDiffOn ℝ 1 (p i) I) {y : ℝ} (hy : y ∈ I) :
    HasDerivAt
      (fun t ↦ deriv (fun s ↦ genBajraktarevicMean I f p (Function.update (fun _ ↦ y) i s)) t)
      (2 * deriv (p i) y * (weightSum p y - p i y) / weightSum p y ^ 2 +
        p i y * (weightSum p y - p i y) / weightSum p y ^ 2 *
          (deriv (deriv f) y / deriv f y)) y :=
  Real.hasDerivAt_deriv_bajraktarevicMean_slice hI hf hf' hy (hf'' y hy) hp_pos i hp_c1

/-- Mixed second-order diagonal partial derivative formula for a generalized Bajraktarević mean:
for distinct coordinates `i ≠ j` and `y ∈ I`, when `f` is twice differentiable with nonvanishing
first derivative on `I`, all weights `p k` are strictly positive on `I`, and `p i`, `p j` are
differentiable on `I`, the mixed second-order partial derivative along the diagonal at `y ∈ I`
exists and equals
`-(deriv (p i) y * p j y + p i y * deriv (p j) y) / weightSum p y ^ 2 -
(p i y * p j y) / weightSum p y ^ 2 * (deriv (deriv f) y / deriv f y)`. -/
theorem lemDB_part2b {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hf'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x)
    {n : ℕ} {p : Fin n → ℝ → ℝ} (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x)
    {i j : Fin n} (hij : i ≠ j)
    (hp_i : DifferentiableOn ℝ (p i) I) (hp_j : DifferentiableOn ℝ (p j) I)
    {y : ℝ} (hy : y ∈ I) :
    HasDerivAt
      (fun s ↦ deriv (fun t ↦ genBajraktarevicMean I f p
        (Function.update (Function.update (fun _ ↦ y) i s) j t)) y)
      (-(deriv (p i) y * p j y + p i y * deriv (p j) y) / weightSum p y ^ 2 -
        (p i y * p j y) / weightSum p y ^ 2 * (deriv (deriv f) y / deriv f y)) y :=
  Real.hasDerivAt_mixed_bajraktarevicMean_slice hI hf hf' hy (hf'' y hy) hp_pos hij hp_i hp_j

/-- Higher smoothness `C^ℓ` (`1 ≤ ℓ`) of a generalized Bajraktarević mean on `I ^ n` when `0 < n`,
`f` is `C^ℓ` on `I` with nonvanishing first derivative, and every weight `p k` is strictly positive
and `C^ℓ` on `I`. -/
theorem lemDB_contDiffOn {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {ℓ : WithTop ℕ∞} (hℓ : 1 ≤ ℓ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ℓ f I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x) (hp_c : ∀ k, ContDiffOn ℝ ℓ (p k) I) :
    ContDiffOn ℝ ℓ (genBajraktarevicMean I f p) (Set.pi Set.univ fun _ : Fin n ↦ I) :=
  Real.contDiffOn_bajraktarevicMean hI hℓ hf hf' hn hp_pos hp_c

end Papers.arxiv_2112_11871
