module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faqruddin Ali Azam, Edward Richmond, "On
   the Generating Function for Intervals in Young's Lattice", arXiv:2107.09149,
   https://arxiv.org/abs/2107.09149, DOI: https://doi.org/10.37236/11407. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Papers.arxiv_2107_09149.Staircase

import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rational Function Pole Orders, Residue Sums, Dominant Pole Asymptotics, and Partition Counts

This module develops univariate rational-function pole orders, regular evaluation, limit bridges,
positive-residue pole summation, dominant unit-circle pole coefficient asymptotics via partial
fractions, and the generating series and asymptotic growth of fixed-length partition counts
$c_{k, n}$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.09149».poleOrderAt`, `Papers.«arxiv-2107.09149».IsRegularAt`,
  `Papers.«arxiv-2107.09149».ratEvalAt`, `Papers.«arxiv-2107.09149».linFactor`,
  `Papers.«arxiv-2107.09149».ratFuncMap`: pole order, regularity predicate, reduced evaluation,
  linear scaling factor $a - X$, and scalar-field extension on `RatFunc`, together with pole-order
  characterizations, normed punctured-neighborhood `Filter.Tendsto` bridges, and complex
  field-extension invariance.
- `Papers.«arxiv-2107.09149».poleOrderAt_sum_le`,
  `Papers.«arxiv-2107.09149».poleOrderAt_finSum_le`,
  `Papers.«arxiv-2107.09149».ratEvalAt_linFactor_pow_mul_sum`,
  `Papers.«arxiv-2107.09149».poleOrderAt_sum_eq_sup'_of_pos`,
  `Papers.«arxiv-2107.09149».poleOrderAt_finSum_eq_sup'_of_pos`: pole-order upper bounds and
  exact order / positivity / filtered residue-sum formulas for sums of rational functions.
- `Papers.«arxiv-2107.09149».isEquivalent_coeff_of_dominant_pole_one`,
  `Papers.«arxiv-2107.09149».isEquivalent_coeff_of_dominant_pole_one_of_cleared_denom`:
  coefficient asymptotics $[X^n] F \sim B n^{d - 1} / (d - 1)!$ for rational generating series
  whose complex poles lie on the unit circle with a unique dominant pole of order $d \ge 1$ at $1$.
- `Papers.«arxiv-2107.09149».countPartitionsOfLen_powerSeries_mul_prod`,
  `Papers.«arxiv-2107.09149».countPartitionsOfLen_powerSeries_mul_prod_of_pos`,
  `Papers.«arxiv-2107.09149».isEquivalent_countPartitionsOfLen`: rational generating series
  identity $\sum_{n \ge 0} c_{k, n} X^n \prod_{m=1}^k (1 - X^m) = X^k$ and asymptotic equivalence
  $c_{k, n} \sim n^{k - 1} / (k! (k - 1)!)$ for $k \ge 1$.

## Source correspondence

Source file: `main_v3.tex` (`arXiv:2107.09149v1`):
- Section 2 (p. 3, lines 264–267, `\label{Eq:y_is_0_recursion}`):
  `countPartitionsOfLen_powerSeries_mul_prod`, `countPartitionsOfLen_powerSeries_mul_prod_of_pos`.
- Section 4 (p. 9, lines 625–633, `\label{L:pole_sums}`): `poleOrderAt`, `IsRegularAt`,
  `ratEvalAt`, `linFactor`, `poleOrderAt_sum_le`, `poleOrderAt_finSum_le`,
  `poleOrderAt_sum_eq_sup'_of_pos`, `poleOrderAt_finSum_eq_sup'_of_pos`.
- Section 4 (pp. 10–11, lines 661–665, 691–695): `tendsto_ratEvalAt_nhdsWithin`,
  `tendsto_sub_pow_mul_ratEvalAt_nhdsWithin`, `isEquivalent_coeff_of_dominant_pole_one`,
  `isEquivalent_coeff_of_dominant_pole_one_of_cleared_denom`, `isEquivalent_countPartitionsOfLen`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators Polynomial PowerSeries

namespace Papers.arxiv_2107_09149

/-! ### 1. Pole Order, Regular Evaluation, Limit Bridges & Scalar Extension on `RatFunc` -/

private theorem eq_of_monic_of_dvd_dvd {L : Type*} [Field L] {p q : L[X]}
    (hp : p.Monic) (hq : q.Monic) (hpq : p ∣ q) (hqp : q ∣ p) : p = q := by
  obtain ⟨u, rfl⟩ := hpq
  have hu0 : u ≠ 0 := right_ne_zero_of_mul hq.ne_zero
  have hdeg_le : (p * u).natDegree ≤ p.natDegree := Polynomial.natDegree_le_of_dvd hqp hp.ne_zero
  rw [Polynomial.natDegree_mul hp.ne_zero hu0] at hdeg_le
  have hu_eq : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hlc : (p * u).leadingCoeff = 1 := hq.leadingCoeff
  rw [hu_eq, Polynomial.leadingCoeff_mul, hp.leadingCoeff, one_mul, Polynomial.leadingCoeff_C]
    at hlc
  rw [hu_eq, hlc, map_one, mul_one]

private theorem denom_neg_eq {K : Type*} [Field K] (f : RatFunc K) : (-f).denom = f.denom := by
  have hdvd : ∀ g : RatFunc K, (-g).denom ∣ g.denom := fun g ↦
    (RatFunc.denom_dvd g.denom_ne_zero).mpr
      ⟨-g.num, by rw [map_neg, neg_div, RatFunc.num_div_denom]⟩
  have hd2 : f.denom ∣ (-f).denom := by simpa only [neg_neg] using hdvd (-f)
  exact eq_of_monic_of_dvd_dvd (RatFunc.monic_denom (-f)) (RatFunc.monic_denom f) (hdvd f) hd2

/-- Order of the pole of `f : RatFunc K` at `a : K` (`f.denom.rootMultiplicity a`). -/
noncomputable def poleOrderAt {K : Type*} [Field K] (f : RatFunc K) (a : K) : ℕ :=
  f.denom.rootMultiplicity a
/-- Definitional unfolding of `poleOrderAt`. -/
theorem poleOrderAt_def {K : Type*} [Field K] (f : RatFunc K) (a : K) :
    poleOrderAt f a = f.denom.rootMultiplicity a := rfl
/-- Regularity predicate stating `f : RatFunc K` has no pole at `a` (`f.denom.eval a ≠ 0`). -/
def IsRegularAt {K : Type*} [Field K] (f : RatFunc K) (a : K) : Prop := f.denom.eval a ≠ 0
/-- Definitional unfolding of `IsRegularAt`. -/
theorem isRegularAt_def {K : Type*} [Field K] (f : RatFunc K) (a : K) :
    IsRegularAt f a ↔ f.denom.eval a ≠ 0 := Iff.rfl
/-- Reduced evaluation `f.num.eval a / f.denom.eval a` of `f : RatFunc K` at `a : K`. -/
noncomputable def ratEvalAt {K : Type*} [Field K] (f : RatFunc K) (a : K) : K :=
  f.num.eval a / f.denom.eval a
/-- Definitional unfolding of `ratEvalAt`. -/
theorem ratEvalAt_def {K : Type*} [Field K] (f : RatFunc K) (a : K) :
    ratEvalAt f a = f.num.eval a / f.denom.eval a := rfl
/-- Linear factor `a - X` in `RatFunc K` used to clear poles at `x = a`. -/
noncomputable def linFactor (K : Type*) [Field K] (a : K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (Polynomial.C a - Polynomial.X)
/-- Definitional unfolding of `linFactor`. -/
theorem linFactor_def (K : Type*) [Field K] (a : K) :
    linFactor K a = algebraMap K[X] (RatFunc K) (Polynomial.C a - Polynomial.X) := rfl

section BasicAPI
variable {K : Type*} [Field K]

/-- `IsRegularAt f a` holds if and only if `poleOrderAt f a = 0`. -/
theorem isRegularAt_iff_poleOrderAt_eq_zero {f : RatFunc K} {a : K} :
    IsRegularAt f a ↔ poleOrderAt f a = 0 := by
  rw [isRegularAt_def, poleOrderAt_def, Polynomial.rootMultiplicity_eq_zero_iff]
  simp [RatFunc.denom_ne_zero f, Polynomial.IsRoot]
/-- `0 < poleOrderAt f a` holds if and only if `f` is not regular at `a`. -/
theorem poleOrderAt_pos_iff_not_isRegularAt {f : RatFunc K} {a : K} :
    0 < poleOrderAt f a ↔ ¬ IsRegularAt f a := by
  rw [isRegularAt_iff_poleOrderAt_eq_zero, Nat.pos_iff_ne_zero]
/-- The zero rational function has pole order `0` everywhere. -/
@[simp, grind =] theorem poleOrderAt_zero (a : K) : poleOrderAt (0 : RatFunc K) a = 0 := by
  simp [poleOrderAt_def]
/-- The unit rational function `1` has pole order `0` everywhere. -/
@[simp, grind =] theorem poleOrderAt_one (a : K) : poleOrderAt (1 : RatFunc K) a = 0 := by
  simp [poleOrderAt_def]
/-- Every polynomial coerced to `RatFunc K` has pole order `0` everywhere. -/
@[simp, grind =] theorem poleOrderAt_algebraMap (p : K[X]) (a : K) :
    poleOrderAt (algebraMap K[X] (RatFunc K) p) a = 0 := by simp [poleOrderAt_def]
/-- Constant rational functions have pole order `0` everywhere. -/
@[simp, grind =] theorem poleOrderAt_C (c a : K) : poleOrderAt (RatFunc.C c) a = 0 := by
  simp [poleOrderAt_def]
/-- The indeterminate `RatFunc.X` has pole order `0` everywhere. -/
@[simp, grind =] theorem poleOrderAt_X (a : K) : poleOrderAt (RatFunc.X : RatFunc K) a = 0 := by
  simp [poleOrderAt_def]
/-- Negation preserves `poleOrderAt`. -/
@[simp, grind =] theorem poleOrderAt_neg (f : RatFunc K) (a : K) :
    poleOrderAt (-f) a = poleOrderAt f a := by rw [poleOrderAt_def, denom_neg_eq, poleOrderAt_def]
/-- The zero rational function is regular everywhere. -/
@[simp] theorem isRegularAt_zero (a : K) : IsRegularAt (0 : RatFunc K) a := by
  simp [isRegularAt_def]
/-- The unit rational function `1` is regular everywhere. -/
@[simp] theorem isRegularAt_one (a : K) : IsRegularAt (1 : RatFunc K) a := by
  simp [isRegularAt_def]
/-- Every polynomial coerced to `RatFunc K` is regular everywhere. -/
@[simp] theorem isRegularAt_algebraMap (p : K[X]) (a : K) :
    IsRegularAt (algebraMap K[X] (RatFunc K) p) a := by simp [isRegularAt_def]
/-- Constant rational functions are regular everywhere. -/
@[simp] theorem isRegularAt_C (c a : K) : IsRegularAt (RatFunc.C c) a := by simp [isRegularAt_def]
/-- The indeterminate `RatFunc.X` is regular everywhere. -/
@[simp] theorem isRegularAt_X (a : K) : IsRegularAt (RatFunc.X : RatFunc K) a := by
  simp [isRegularAt_def]
/-- `linFactor K a` is regular everywhere. -/
@[simp] theorem isRegularAt_linFactor (a b : K) : IsRegularAt (linFactor K a) b :=
  isRegularAt_algebraMap _ _
/-- Negation preserves `IsRegularAt`. -/
@[simp] theorem isRegularAt_neg {f : RatFunc K} {a : K} :
    IsRegularAt (-f) a ↔ IsRegularAt f a := by rw [isRegularAt_def, denom_neg_eq, isRegularAt_def]
/-- Sums of rational functions regular at `a` remain regular at `a`. -/
theorem isRegularAt_add {f g : RatFunc K} {a : K} (hf : IsRegularAt f a) (hg : IsRegularAt g a) :
    IsRegularAt (f + g) a := by
  obtain ⟨r, hr⟩ := RatFunc.denom_add_dvd f g
  exact fun h0 ↦ mul_ne_zero hf hg
    (by rw [← Polynomial.eval_mul, hr, Polynomial.eval_mul, h0, zero_mul])
/-- Differences of rational functions regular at `a` remain regular at `a`. -/
theorem isRegularAt_sub {f g : RatFunc K} {a : K} (hf : IsRegularAt f a) (hg : IsRegularAt g a) :
    IsRegularAt (f - g) a := by
  rw [sub_eq_add_neg]; exact isRegularAt_add hf (isRegularAt_neg.mpr hg)
/-- Finite sums of rational functions regular at `a` remain regular at `a`. -/
theorem isRegularAt_sum {ι : Type*} {S : Finset ι} {f : ι → RatFunc K} {a : K}
    (h : ∀ i ∈ S, IsRegularAt (f i) a) : IsRegularAt (∑ i ∈ S, f i) a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isRegularAt_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
/-- Products of rational functions regular at `a` remain regular at `a`. -/
theorem isRegularAt_mul {f g : RatFunc K} {a : K} (hf : IsRegularAt f a) (hg : IsRegularAt g a) :
    IsRegularAt (f * g) a := by
  obtain ⟨r, hr⟩ := RatFunc.denom_mul_dvd f g
  exact fun h0 ↦ mul_ne_zero hf hg
    (by rw [← Polynomial.eval_mul, hr, Polynomial.eval_mul, h0, zero_mul])
/-- Powers of a rational function regular at `a` remain regular at `a`. -/
theorem isRegularAt_pow {f : RatFunc K} {a : K} (hf : IsRegularAt f a) (n : ℕ) :
    IsRegularAt (f ^ n) a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact isRegularAt_mul ih hf
/-- Finite products of rational functions regular at `a` remain regular at `a`. -/
theorem isRegularAt_prod {ι : Type*} {S : Finset ι} {f : ι → RatFunc K} {a : K}
    (h : ∀ i ∈ S, IsRegularAt (f i) a) : IsRegularAt (∏ i ∈ S, f i) a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isRegularAt_mul (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
/-- A polynomial fraction `p / q` with `q.eval a ≠ 0` is regular at `a`. -/
theorem isRegularAt_div_algebraMap (p : K[X]) {q : K[X]} {a : K} (hq : q.eval a ≠ 0) :
    IsRegularAt (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) a := by
  obtain ⟨r, hr⟩ := RatFunc.denom_div_dvd p q
  exact fun h0 ↦ hq (by rw [hr, Polynomial.eval_mul, h0, zero_mul])
/-- Evaluating `0 : RatFunc K` at `a` yields `0`. -/
@[simp, grind =] theorem ratEvalAt_zero (a : K) : ratEvalAt (0 : RatFunc K) a = 0 := by
  simp [ratEvalAt_def]
/-- Evaluating `1 : RatFunc K` at `a` yields `1`. -/
@[simp, grind =] theorem ratEvalAt_one (a : K) : ratEvalAt (1 : RatFunc K) a = 1 := by
  simp [ratEvalAt_def]
/-- Evaluating `RatFunc.C c` at `a` yields `c`. -/
@[simp, grind =] theorem ratEvalAt_C (c a : K) : ratEvalAt (RatFunc.C c) a = c := by
  simp [ratEvalAt_def]
/-- Evaluating `RatFunc.X` at `a` yields `a`. -/
@[simp, grind =] theorem ratEvalAt_X (a : K) : ratEvalAt (RatFunc.X : RatFunc K) a = a := by
  simp [ratEvalAt_def]
/-- Evaluating a coerced polynomial `algebraMap K[X] (RatFunc K) p` at `a` yields `p.eval a`. -/
@[simp, grind =] theorem ratEvalAt_algebraMap (p : K[X]) (a : K) :
    ratEvalAt (algebraMap K[X] (RatFunc K) p) a = p.eval a := by simp [ratEvalAt_def]
/-- Evaluating `linFactor K a` at `b` yields `a - b`. -/
@[simp, grind =] theorem ratEvalAt_linFactor (a b : K) : ratEvalAt (linFactor K a) b = a - b := by
  rw [linFactor_def, ratEvalAt_algebraMap]; simp

/-- Additivity of `ratEvalAt` on rational functions regular at `a`. -/
theorem ratEvalAt_add {f g : RatFunc K} {a : K} (hf : IsRegularAt f a) (hg : IsRegularAt g a) :
    ratEvalAt (f + g) a = ratEvalAt f a + ratEvalAt g a :=
  RatFunc.eval_add (RingHom.id K) a hf hg

/-- Multiplicativity of `ratEvalAt` on rational functions regular at `a`. -/
theorem ratEvalAt_mul {f g : RatFunc K} {a : K} (hf : IsRegularAt f a) (hg : IsRegularAt g a) :
    ratEvalAt (f * g) a = ratEvalAt f a * ratEvalAt g a :=
  RatFunc.eval_mul (RingHom.id K) a hf hg
/-- Power rule for `ratEvalAt` on rational functions regular at `a`. -/
theorem ratEvalAt_pow {f : RatFunc K} {a : K} (hf : IsRegularAt f a) (n : ℕ) :
    ratEvalAt (f ^ n) a = ratEvalAt f a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ratEvalAt_mul (isRegularAt_pow hf n) hf, ih, pow_succ]
/-- Finite-sum linearity of `ratEvalAt` on rational functions regular at `a`. -/
theorem ratEvalAt_sum {ι : Type*} {S : Finset ι} {f : ι → RatFunc K} {a : K}
    (h : ∀ i ∈ S, IsRegularAt (f i) a) :
    ratEvalAt (∑ i ∈ S, f i) a = ∑ i ∈ S, ratEvalAt (f i) a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, IsRegularAt (f j) a := fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, ratEvalAt_add (h i (Finset.mem_insert_self i s)) (isRegularAt_sum hs),
      ih hs, Finset.sum_insert hi]
/-- Finite-product multiplicativity of `ratEvalAt` on rational functions regular at `a`. -/
theorem ratEvalAt_prod {ι : Type*} {S : Finset ι} {f : ι → RatFunc K} {a : K}
    (h : ∀ i ∈ S, IsRegularAt (f i) a) :
    ratEvalAt (∏ i ∈ S, f i) a = ∏ i ∈ S, ratEvalAt (f i) a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, IsRegularAt (f j) a := fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,
      ratEvalAt_mul (h i (Finset.mem_insert_self i s)) (isRegularAt_prod hs), ih hs,
      Finset.prod_insert hi]
/-- Evaluating `p / q` at `a` equals `p.eval a / q.eval a` when `q.eval a ≠ 0`. -/
theorem ratEvalAt_div_algebraMap (p : K[X]) {q : K[X]} {a : K} (hq : q.eval a ≠ 0) :
    ratEvalAt (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) a =
      p.eval a / q.eval a := by
  have hq0 : q ≠ 0 := fun h0 ↦ hq (by simp [h0])
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr
    (rfl : algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q = _)
  rw [ratEvalAt_def, div_eq_div_iff (isRegularAt_div_algebraMap p hq) hq]
  simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval a) hcross
/-- Quotient rule for `IsRegularAt` and `ratEvalAt` when `g` is regular and nonzero at `a`. -/
theorem isRegularAt_and_ratEvalAt_div {f g : RatFunc K} {a : K}
    (hf : IsRegularAt f a) (hg : IsRegularAt g a) (hga : ratEvalAt g a ≠ 0) :
    IsRegularAt (f / g) a ∧ ratEvalAt (f / g) a = ratEvalAt f a / ratEvalAt g a := by
  have hgnum : g.num.eval a ≠ 0 := fun h0 ↦ hga (by simp [ratEvalAt_def, h0])
  have hgnum_ne : g.num ≠ 0 := fun h0 ↦ hgnum (by simp [h0])
  have hden : (f.denom * g.num).eval a ≠ 0 := by
    rw [Polynomial.eval_mul]; exact mul_ne_zero hf hgnum
  have hrew : f / g = algebraMap K[X] (RatFunc K) (f.num * g.denom) /
      algebraMap K[X] (RatFunc K) (f.denom * g.num) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    have hfd := RatFunc.algebraMap_ne_zero f.denom_ne_zero
    have hgd := RatFunc.algebraMap_ne_zero g.denom_ne_zero
    have hgn := RatFunc.algebraMap_ne_zero hgnum_ne
    rw [map_mul, map_mul]; field_simp
  rw [hrew]
  refine ⟨isRegularAt_div_algebraMap _ hden, ?_⟩
  have hf_ev : f.denom.eval a ≠ 0 := hf
  have hg_ev : g.denom.eval a ≠ 0 := hg
  rw [ratEvalAt_div_algebraMap _ hden, Polynomial.eval_mul, Polynomial.eval_mul,
    ratEvalAt_def, ratEvalAt_def]
  field_simp

private theorem num_rootMultiplicity_eq_zero_of_pole {f : RatFunc K} {a : K}
    (hpos : 0 < poleOrderAt f a) : f.num.rootMultiplicity a = 0 := by
  have hroot : f.denom.eval a = 0 := (Polynomial.rootMultiplicity_pos f.denom_ne_zero).mp hpos
  obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom f
  have hev := congrArg (Polynomial.eval a) huv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, hroot, mul_zero, add_zero,
    Polynomial.eval_one] at hev
  exact Polynomial.rootMultiplicity_eq_zero (right_ne_zero_of_mul_eq_one hev)

/-- Exact pole order of a nonzero polynomial quotient `N / D` in `RatFunc K`. -/
theorem poleOrderAt_div_algebraMap {N D : K[X]} (hN : N ≠ 0) (hD : D ≠ 0) (a : K) :
    poleOrderAt (algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D) a =
      D.rootMultiplicity a - N.rootMultiplicity a := by
  set f := algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D
  have hf_num : f.num ≠ 0 := RatFunc.num_ne_zero
    (div_ne_zero (RatFunc.algebraMap_ne_zero hN) (RatFunc.algebraMap_ne_zero hD))
  have hmult : f.num.rootMultiplicity a + D.rootMultiplicity a =
      N.rootMultiplicity a + poleOrderAt f a := by
    have hcross : f.num * D = N * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hD).mpr rfl
    have h := congrArg (Polynomial.rootMultiplicity a) hcross
    rwa [Polynomial.rootMultiplicity_mul (mul_ne_zero hf_num hD),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hN f.denom_ne_zero), ← poleOrderAt_def] at h
  by_cases hden : poleOrderAt f a = 0
  · omega
  · have hnum0 := num_rootMultiplicity_eq_zero_of_pole (Nat.pos_of_ne_zero hden); omega
/-- If `f * algebraMap D = algebraMap N` (`D ≠ 0`), then `poleOrderAt f a ≤ D.rootMultiplicity a`.
-/
theorem poleOrderAt_le_of_mul_eq_algebraMap {f : RatFunc K} {N D : K[X]} (hD : D ≠ 0)
    (heq : f * algebraMap K[X] (RatFunc K) D = algebraMap K[X] (RatFunc K) N) (a : K) :
    poleOrderAt f a ≤ D.rootMultiplicity a := by
  rw [(eq_div_iff (RatFunc.algebraMap_ne_zero hD)).mpr heq]
  by_cases hN : N = 0
  · simp [hN]
  · rw [poleOrderAt_div_algebraMap hN hD a]; omega
/-- If `f * algebraMap D = algebraMap N` (`D ≠ 0`, `N ≠ 0`), then
`poleOrderAt f a = D.rootMultiplicity a - N.rootMultiplicity a`. -/
theorem poleOrderAt_eq_of_mul_eq_algebraMap {f : RatFunc K} {N D : K[X]} (hN : N ≠ 0) (hD : D ≠ 0)
    (heq : f * algebraMap K[X] (RatFunc K) D = algebraMap K[X] (RatFunc K) N) (a : K) :
    poleOrderAt f a = D.rootMultiplicity a - N.rootMultiplicity a := by
  rw [(eq_div_iff (RatFunc.algebraMap_ne_zero hD)).mpr heq, poleOrderAt_div_algebraMap hN hD a]
/-- If `f * algebraMap D = algebraMap N` (`D ≠ 0`, `N.eval a ≠ 0`), then
`poleOrderAt f a = D.rootMultiplicity a`. -/
theorem poleOrderAt_eq_rootMultiplicity_of_eval_ne_zero {f : RatFunc K} {N D : K[X]} {a : K}
    (hD : D ≠ 0) (hNa : N.eval a ≠ 0)
    (heq : f * algebraMap K[X] (RatFunc K) D = algebraMap K[X] (RatFunc K) N) :
    poleOrderAt f a = D.rootMultiplicity a := by
  have hN : N ≠ 0 := fun h0 ↦ hNa (by simp [h0])
  rw [poleOrderAt_eq_of_mul_eq_algebraMap hN hD heq a,
    Polynomial.rootMultiplicity_eq_zero hNa, Nat.sub_zero]
/-- For coprime `N` and `D` (`D ≠ 0`), `poleOrderAt (N / D) a = D.rootMultiplicity a`. -/
theorem poleOrderAt_div_of_coprime {N D : K[X]} (hcop : IsCoprime N D) (hD : D ≠ 0) (a : K) :
    poleOrderAt (algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D) a =
      D.rootMultiplicity a := by
  by_cases hDa : D.eval a = 0
  · obtain ⟨u, v, huv⟩ := hcop
    have hev := congrArg (Polynomial.eval a) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hDa, mul_zero, add_zero,
      Polynomial.eval_one] at hev
    exact poleOrderAt_eq_rootMultiplicity_of_eval_ne_zero hD (right_ne_zero_of_mul_eq_one hev)
      (div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hD))
  · have h0 : D.rootMultiplicity a = 0 := Polynomial.rootMultiplicity_eq_zero hDa
    have hle := poleOrderAt_le_of_mul_eq_algebraMap hD
      (div_mul_cancel₀ (algebraMap K[X] (RatFunc K) N) (RatFunc.algebraMap_ne_zero hD)) a
    omega

private theorem C_sub_X_ne_zero (a : K) : (Polynomial.C a - Polynomial.X : K[X]) ≠ 0 := fun h ↦ by
  simpa using congrArg (fun p : K[X] ↦ p.coeff 1) h
private theorem rootMultiplicity_C_sub_X_pow (a : K) (p : ℕ) :
    ((Polynomial.C a - Polynomial.X : K[X]) ^ p).rootMultiplicity a = p := by
  have hrew : (Polynomial.C a - Polynomial.X : K[X]) ^ p =
      Polynomial.C ((-1 : K) ^ p) * (Polynomial.X - Polynomial.C a) ^ p := by
    have h1 : (Polynomial.C a - Polynomial.X : K[X]) =
        Polynomial.C (-1 : K) * (Polynomial.X - Polynomial.C a) := by
      simp only [map_neg, map_one]; ring
    rw [h1, mul_pow, ← map_pow]
  rw [hrew, Polynomial.rootMultiplicity_C_mul (pow_ne_zero p (neg_ne_zero.mpr one_ne_zero)),
    Polynomial.rootMultiplicity_X_sub_C_pow]
variable (K) in
/-- `linFactor K a` is nonzero in `RatFunc K`. -/
theorem linFactor_ne_zero (a : K) : linFactor K a ≠ 0 :=
  RatFunc.algebraMap_ne_zero (C_sub_X_ne_zero a)
/-- Multiplying `f : RatFunc K` by `(a - X)^p` reduces `poleOrderAt · a` by `p` (truncated). -/
@[simp, grind =] theorem poleOrderAt_linFactor_pow_mul (f : RatFunc K) (a : K) (p : ℕ) :
    poleOrderAt (linFactor K a ^ p * f) a = poleOrderAt f a - p := by
  by_cases hf : f = 0
  · simp [hf]
  · set L : K[X] := (Polynomial.C a - Polynomial.X) ^ p
    have hL : L ≠ 0 := pow_ne_zero p (C_sub_X_ne_zero a)
    have hfnum : f.num ≠ 0 := RatFunc.num_ne_zero hf
    have hrew : linFactor K a ^ p * f =
        algebraMap K[X] (RatFunc K) (L * f.num) / algebraMap K[X] (RatFunc K) f.denom := by
      conv_lhs => rw [← RatFunc.num_div_denom f]
      rw [linFactor_def, ← map_pow, mul_div_assoc', ← map_mul]
    rw [hrew, poleOrderAt_div_algebraMap (mul_ne_zero hL hfnum) f.denom_ne_zero a,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hL hfnum), rootMultiplicity_C_sub_X_pow,
      ← poleOrderAt_def]
    by_cases hpole : poleOrderAt f a = 0
    · omega
    · have hnum0 := num_rootMultiplicity_eq_zero_of_pole (Nat.pos_of_ne_zero hpole); omega
/-- `poleOrderAt f a ≤ p` holds if and only if `(a - X)^p * f` is regular at `a`. -/
theorem poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul (f : RatFunc K) (a : K) (p : ℕ) :
    poleOrderAt f a ≤ p ↔ IsRegularAt (linFactor K a ^ p * f) a := by
  rw [isRegularAt_iff_poleOrderAt_eq_zero, poleOrderAt_linFactor_pow_mul, Nat.sub_eq_zero_iff_le]
/-- If `poleOrderAt f a < P`, then `(a - X)^P * f` is regular at `a` and evaluates to `0` at `a`.
-/
theorem isRegularAt_and_ratEvalAt_eq_zero_of_poleOrderAt_lt {f : RatFunc K} {a : K} {P : ℕ}
    (hlt : poleOrderAt f a < P) :
    IsRegularAt (linFactor K a ^ P * f) a ∧ ratEvalAt (linFactor K a ^ P * f) a = 0 := by
  have hreg := (poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul f a P).mp hlt.le
  refine ⟨hreg, ?_⟩
  set p := poleOrderAt f a
  have hreg_p := (poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul f a p).mp le_rfl
  have hsplit : linFactor K a ^ P * f = linFactor K a ^ (P - p) * (linFactor K a ^ p * f) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
  rw [hsplit, ratEvalAt_mul (isRegularAt_pow (isRegularAt_linFactor a a) _) hreg_p,
    ratEvalAt_pow (isRegularAt_linFactor a a), ratEvalAt_linFactor, sub_self,
    zero_pow (by omega : P - p ≠ 0), zero_mul]
/-- If `(a - X)^p * f` is regular at `a` and nonzero at `a`, then `poleOrderAt f a = p`. -/
theorem poleOrderAt_eq_of_isRegularAt_of_ratEvalAt_ne_zero {f : RatFunc K} {a : K} {p : ℕ}
    (hreg : IsRegularAt (linFactor K a ^ p * f) a)
    (hne : ratEvalAt (linFactor K a ^ p * f) a ≠ 0) : poleOrderAt f a = p := by
  rcases ((poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul f a p).mpr hreg).eq_or_lt with
    heq | hlt
  · exact heq
  · exact absurd (isRegularAt_and_ratEvalAt_eq_zero_of_poleOrderAt_lt hlt).2 hne
/-- For `1 ≤ p`, `poleOrderAt f a = p` iff `(a - X)^p * f` is regular and nonzero at `a`. -/
theorem poleOrderAt_eq_iff_of_one_le {f : RatFunc K} {a : K} {p : ℕ} (hp : 1 ≤ p) :
    poleOrderAt f a = p ↔
      IsRegularAt (linFactor K a ^ p * f) a ∧ ratEvalAt (linFactor K a ^ p * f) a ≠ 0 := by
  refine ⟨fun heq ↦ ?_, fun ⟨hreg, hne⟩ ↦
    poleOrderAt_eq_of_isRegularAt_of_ratEvalAt_ne_zero hreg hne⟩
  have hreg := (poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul f a p).mp heq.le
  refine ⟨hreg, ?_⟩
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, poleOrderAt_zero] at heq; omega
  set g := linFactor K a ^ p * f
  set L : K[X] := (Polynomial.C a - Polynomial.X) ^ p
  have hL : L ≠ 0 := pow_ne_zero p (C_sub_X_ne_zero a)
  have hfnum : f.num ≠ 0 := RatFunc.num_ne_zero hf_ne
  have hgnum : g.num ≠ 0 :=
    RatFunc.num_ne_zero (mul_ne_zero (pow_ne_zero p (linFactor_ne_zero K a)) hf_ne)
  have hg_eq : g = algebraMap K[X] (RatFunc K) (L * f.num) / algebraMap K[X] (RatFunc K) f.denom :=
    by dsimp only [g]; conv_lhs => rw [← RatFunc.num_div_denom f]
       rw [linFactor_def, ← map_pow, mul_div_assoc', ← map_mul]
  have hmult := congrArg (Polynomial.rootMultiplicity a)
    ((RatFunc.num_mul_eq_mul_denom_iff f.denom_ne_zero).mpr hg_eq)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hgnum f.denom_ne_zero),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hL hfnum) g.denom_ne_zero),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hL hfnum),
    rootMultiplicity_C_sub_X_pow, ← poleOrderAt_def f a, heq,
    ← poleOrderAt_def g a, isRegularAt_iff_poleOrderAt_eq_zero.mp hreg, add_zero] at hmult
  have hfnum0 := num_rootMultiplicity_eq_zero_of_pole (by omega : 0 < poleOrderAt f a)
  have hgnum_eval : g.num.eval a ≠ 0 := fun h0 ↦ by
    have hpos := (Polynomial.rootMultiplicity_pos hgnum).mpr h0; omega
  exact div_ne_zero hgnum_eval hreg
/-- Pole order of a product is bounded by the sum of the pole orders. -/
theorem poleOrderAt_mul_le (f g : RatFunc K) (a : K) :
    poleOrderAt (f * g) a ≤ poleOrderAt f a + poleOrderAt g a := by
  rw [poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul, pow_add,
    show linFactor K a ^ poleOrderAt f a * linFactor K a ^ poleOrderAt g a * (f * g) =
      (linFactor K a ^ poleOrderAt f a * f) * (linFactor K a ^ poleOrderAt g a * g) by ring]
  exact isRegularAt_mul
    ((poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul f a _).mp le_rfl)
    ((poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul g a _).mp le_rfl)
end BasicAPI

/-! #### Limit Bridges on Normed Fields (`ℝ` and `ℂ`) -/

/-- Continuity limit for a rational function `G` over a normed field regular at `a`. -/
theorem tendsto_ratEvalAt_nhds {K : Type*} [NormedField K] {G : RatFunc K} {a : K}
    (hG : IsRegularAt G a) :
    Filter.Tendsto (fun x : K ↦ G.num.eval x / G.denom.eval x) (nhds a) (nhds (ratEvalAt G a)) :=
  (G.num.continuous.tendsto a).div (G.denom.continuous.tendsto a) hG

/-- Punctured-neighborhood limit for `G.num.eval x / G.denom.eval x` as `x → a` when `G` is
regular at `a`. -/
theorem tendsto_ratEvalAt_nhdsWithin {K : Type*} [NormedField K] {G : RatFunc K} {a : K}
    (hG : IsRegularAt G a) :
    Filter.Tendsto (fun x : K ↦ G.num.eval x / G.denom.eval x)
      (nhdsWithin a {a}ᶜ) (nhds (ratEvalAt G a)) :=
  (tendsto_ratEvalAt_nhds hG).mono_left nhdsWithin_le_nhds

/-- Every rational function over a normed field is regular on a punctured neighborhood of `a`. -/
theorem eventually_isRegularAt_nhdsWithin {K : Type*} [NormedField K] (f : RatFunc K) (a : K) :
    ∀ᶠ x : K in nhdsWithin a {a}ᶜ, IsRegularAt f x := by
  obtain ⟨q, hfq, hndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f.denom f.denom_ne_zero a
  have hqa : q.eval a ≠ 0 := mt Polynomial.dvd_iff_isRoot.mpr hndvd
  filter_upwards [nhdsWithin_le_nhds ((isOpen_ne.preimage q.continuous).mem_nhds hqa),
    self_mem_nhdsWithin] with x hqx hxa
  rw [isRegularAt_def, hfq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hxa)) hqx

/-- Punctured-neighborhood limit bridge: if `poleOrderAt f a ≤ p`, then `(a - x)^p * ratEvalAt f x`
tends to `ratEvalAt (linFactor K a ^ p * f) a` as `x → a` (`x ≠ a`). -/
theorem tendsto_sub_pow_mul_ratEvalAt_nhdsWithin {K : Type*} [NormedField K] {f : RatFunc K}
    {a : K} {p : ℕ} (hp : poleOrderAt f a ≤ p) :
    Filter.Tendsto (fun x : K ↦ (a - x) ^ p * ratEvalAt f x)
      (nhdsWithin a {a}ᶜ) (nhds (ratEvalAt (linFactor K a ^ p * f) a)) := by
  refine (tendsto_ratEvalAt_nhdsWithin
    ((poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul f a p).mp hp)).congr' ?_
  filter_upwards [eventually_isRegularAt_nhdsWithin f a] with x hx
  change ratEvalAt (linFactor K a ^ p * f) x = (a - x) ^ p * ratEvalAt f x
  rw [ratEvalAt_mul (isRegularAt_pow (isRegularAt_linFactor a x) p) hx,
    ratEvalAt_pow (isRegularAt_linFactor a x) p, ratEvalAt_linFactor]

/-! #### Scalar-Field Extension `ratFuncMap` and Complex Pole-Order Invariance -/

private theorem ratFuncMap_hφ {K L : Type*} [Field K] [Field L] (φ : K →+* L) :
    nonZeroDivisors K[X] ≤ (nonZeroDivisors L[X]).comap (Polynomial.mapRingHom φ) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective φ φ.injective)

/-- Scalar-field extension ring homomorphism `RatFunc K →+* RatFunc L` induced by `φ : K →+* L`. -/
noncomputable def ratFuncMap {K L : Type*} [Field K] [Field L] (φ : K →+* L) :
    RatFunc K →+* RatFunc L :=
  RatFunc.mapRingHom (Polynomial.mapRingHom φ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective φ φ.injective))

/-- Definitional unfolding of `ratFuncMap`. -/
theorem ratFuncMap_def {K L : Type*} [Field K] [Field L] (φ : K →+* L) :
    ratFuncMap φ = RatFunc.mapRingHom (Polynomial.mapRingHom φ)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective φ φ.injective)) := rfl

section MapAPI
variable {K L : Type*} [Field K] [Field L] (φ : K →+* L)

/-- `ratFuncMap φ` commutes with `algebraMap K[X] (RatFunc K)` via `Polynomial.map φ`. -/
@[simp, grind =] theorem ratFuncMap_algebraMap (p : K[X]) :
    ratFuncMap φ (algebraMap K[X] (RatFunc K) p) = algebraMap L[X] (RatFunc L) (p.map φ) := by
  simpa [ratFuncMap_def, RatFunc.coe_mapRingHom_eq_coe_map] using
    RatFunc.map_apply_div (Polynomial.mapRingHom φ) (ratFuncMap_hφ φ) p 1
/-- `ratFuncMap φ` sends `RatFunc.C c` to `RatFunc.C (φ c)`. -/
@[simp, grind =] theorem ratFuncMap_C (c : K) : ratFuncMap φ (RatFunc.C c) = RatFunc.C (φ c) := by
  rw [← RatFunc.algebraMap_C, ratFuncMap_algebraMap, Polynomial.map_C, RatFunc.algebraMap_C]
/-- `ratFuncMap φ` sends `RatFunc.X` to `RatFunc.X`. -/
@[simp, grind =] theorem ratFuncMap_X : ratFuncMap φ (RatFunc.X : RatFunc K) = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncMap_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]
/-- `ratFuncMap φ` sends `linFactor K a` to `linFactor L (φ a)`. -/
@[simp, grind =] theorem ratFuncMap_linFactor (a : K) :
    ratFuncMap φ (linFactor K a) = linFactor L (φ a) := by simp [linFactor_def]

/-- `ratFuncMap φ` commutes with taking the monic reduced denominator. -/
@[simp, grind =] theorem denom_ratFuncMap (f : RatFunc K) :
    (ratFuncMap φ f).denom = f.denom.map φ := by
  set g := ratFuncMap φ f
  set P := f.num.map φ
  set Q := f.denom.map φ
  have hg_eq : g = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q :=
    RatFunc.map_apply (Polynomial.mapRingHom φ) (ratFuncMap_hφ φ) f
  have hQ_monic : Q.Monic := (RatFunc.monic_denom f).map φ
  have hdvd1 : g.denom ∣ Q := hg_eq ▸ RatFunc.denom_div_dvd P Q
  have hcop : IsCoprime Q P := by
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom f
    refine ⟨v.map φ, u.map φ, ?_⟩
    have hm := congrArg (Polynomial.map φ) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at hm
    linear_combination hm
  have hcross : g.num * Q = P * g.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hQ_monic.ne_zero).mpr hg_eq
  have hdvd2 : Q ∣ g.denom := hcop.dvd_of_dvd_mul_left ⟨g.num, by linear_combination -hcross⟩
  exact eq_of_monic_of_dvd_dvd (RatFunc.monic_denom g) hQ_monic hdvd1 hdvd2

/-- `ratFuncMap φ` commutes with taking the reduced numerator. -/
@[simp, grind =] theorem num_ratFuncMap (f : RatFunc K) : (ratFuncMap φ f).num = f.num.map φ := by
  set g := ratFuncMap φ f
  have hg_eq : g = algebraMap L[X] (RatFunc L) (f.num.map φ) /
      algebraMap L[X] (RatFunc L) (f.denom.map φ) :=
    RatFunc.map_apply (Polynomial.mapRingHom φ) (ratFuncMap_hφ φ) f
  have hQ_ne : f.denom.map φ ≠ 0 := ((RatFunc.monic_denom f).map φ).ne_zero
  have hcross : g.num * f.denom.map φ = f.num.map φ * g.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hQ_ne).mpr hg_eq
  rw [denom_ratFuncMap] at hcross
  exact mul_right_cancel₀ hQ_ne hcross

private theorem rootMultiplicity_map_field (p : K[X]) (a : K) :
    (p.map φ).rootMultiplicity (φ a) = p.rootMultiplicity a := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hp' : p.map φ ≠ 0 := Polynomial.map_ne_zero hp
  have hiff : ∀ n : ℕ, n ≤ (p.map φ).rootMultiplicity (φ a) ↔ n ≤ p.rootMultiplicity a :=
    fun n ↦ by
      rw [Polynomial.le_rootMultiplicity_iff hp', Polynomial.le_rootMultiplicity_iff hp]
      have hmap : ((Polynomial.X - Polynomial.C a) ^ n).map φ =
          (Polynomial.X - Polynomial.C (φ a)) ^ n := by simp
      rw [← hmap]
      exact Polynomial.map_dvd_map φ φ.injective ((Polynomial.monic_X_sub_C a).pow n)
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Scalar-field extension `ratFuncMap φ` preserves `poleOrderAt`. -/
@[simp, grind =] theorem poleOrderAt_ratFuncMap (f : RatFunc K) (a : K) :
    poleOrderAt (ratFuncMap φ f) (φ a) = poleOrderAt f a := by
  rw [poleOrderAt_def, denom_ratFuncMap, rootMultiplicity_map_field, poleOrderAt_def]
/-- Scalar-field extension `ratFuncMap φ` preserves `IsRegularAt`. -/
@[simp] theorem isRegularAt_ratFuncMap_iff (f : RatFunc K) (a : K) :
    IsRegularAt (ratFuncMap φ f) (φ a) ↔ IsRegularAt f a := by
  rw [isRegularAt_iff_poleOrderAt_eq_zero, isRegularAt_iff_poleOrderAt_eq_zero,
    poleOrderAt_ratFuncMap]
/-- Scalar-field extension `ratFuncMap φ` commutes with `ratEvalAt`. -/
@[simp, grind =] theorem ratEvalAt_ratFuncMap (f : RatFunc K) (a : K) :
    ratEvalAt (ratFuncMap φ f) (φ a) = φ (ratEvalAt f a) := by
  rw [ratEvalAt_def, num_ratFuncMap, denom_ratFuncMap, Polynomial.eval_map_apply,
    Polynomial.eval_map_apply, ← map_div₀, ratEvalAt_def]

end MapAPI

/-- Specialization of `poleOrderAt_ratFuncMap` to `algebraMap ℝ ℂ`. -/
theorem poleOrderAt_ratFuncMap_complex (f : RatFunc ℝ) (a : ℝ) :
    poleOrderAt (ratFuncMap (algebraMap ℝ ℂ) f) (a : ℂ) = poleOrderAt f a :=
  poleOrderAt_ratFuncMap (algebraMap ℝ ℂ) f a

/-! ### 2. Pole Orders and Positive-Residue Sums of Rational Functions -/

/-- The pole order at `a` of a finite sum is at most any common upper bound `P` on the pole orders
of the summands. -/
theorem poleOrderAt_sum_le {K ι : Type*} [Field K] (S : Finset ι) (f : ι → RatFunc K) (a : K)
    {P : ℕ} (hP : ∀ i ∈ S, poleOrderAt (f i) a ≤ P) : poleOrderAt (∑ i ∈ S, f i) a ≤ P := by
  rw [poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul, Finset.mul_sum]
  exact isRegularAt_sum fun i hi ↦
    (poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul (f i) a P).mp (hP i hi)

/-- The pole order at `a` of a finite sum over `S` is at most `S.sup (fun i ↦ poleOrderAt (f i) a)`.
-/
theorem poleOrderAt_sum_le_sup {K ι : Type*} [Field K] (S : Finset ι) (f : ι → RatFunc K) (a : K) :
    poleOrderAt (∑ i ∈ S, f i) a ≤ S.sup (fun i ↦ poleOrderAt (f i) a) :=
  poleOrderAt_sum_le S f a fun _ hi ↦ Finset.le_sup (f := fun j ↦ poleOrderAt (f j) a) hi

/-- Nonempty `Finset.sup'` form of `poleOrderAt_sum_le_sup`. -/
theorem poleOrderAt_sum_le_sup' {K ι : Type*} [Field K] {S : Finset ι} (hS : S.Nonempty)
    (f : ι → RatFunc K) (a : K) :
    poleOrderAt (∑ i ∈ S, f i) a ≤ S.sup' hS (fun i ↦ poleOrderAt (f i) a) :=
  poleOrderAt_sum_le S f a fun _ hi ↦ Finset.le_sup' (fun j ↦ poleOrderAt (f j) a) hi

/-- Indexed `Fin s` (`1 ≤ s`) form of the pole-order sum upper bound. -/
theorem poleOrderAt_finSum_le {K : Type*} [Field K] {s : ℕ} (hs : 1 ≤ s)
    (f : Fin s → RatFunc K) (a : K) :
    poleOrderAt (∑ i : Fin s, f i) a ≤
      Finset.univ.sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ (fun i : Fin s ↦ poleOrderAt (f i) a) :=
  poleOrderAt_sum_le_sup' _ f a

/-- Filtered residue-sum formula over any field: when `∀ i ∈ S, poleOrderAt (f i) a ≤ P`, scaling
`∑ i ∈ S, f i` by `(a - X)^P` and evaluating at `a` sums the individual scaled values over those
indices achieving `poleOrderAt (f i) a = P`. -/
theorem ratEvalAt_linFactor_pow_mul_sum {K ι : Type*} [Field K] (S : Finset ι) (f : ι → RatFunc K)
    (a : K) {P : ℕ} (hP : ∀ i ∈ S, poleOrderAt (f i) a ≤ P) :
    ratEvalAt (linFactor K a ^ P * ∑ i ∈ S, f i) a =
      ∑ i ∈ S.filter (fun i ↦ poleOrderAt (f i) a = P),
        ratEvalAt (linFactor K a ^ poleOrderAt (f i) a * f i) a := by
  classical
  have hterm : ∀ i ∈ S, IsRegularAt (linFactor K a ^ P * f i) a := fun i hi ↦
    (poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul (f i) a P).mp (hP i hi)
  rw [Finset.mul_sum, ratEvalAt_sum hterm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases heq : poleOrderAt (f i) a = P
  · rw [ite_eq_left heq, heq]
  · rw [ite_eq_right heq,
      (isRegularAt_and_ratEvalAt_eq_zero_of_poleOrderAt_lt (lt_of_le_of_ne (hP i hi) heq)).2]

/-- Positive-residue sum theorem on a nonempty `Finset`: over a strict linearly ordered field, if
every summand `f i` (`i ∈ S`) has positive scaled value `ratEvalAt ((a - X)^{p_i} * f i) a > 0`
where `p_i = poleOrderAt (f i) a`, then `F = ∑ i ∈ S, f i` has exact pole order
`P = S.sup' hS (fun i ↦ poleOrderAt (f i) a)`, `(a - X)^P * F` is regular and strictly positive at
`a`, and its value at `a` equals the sum over `{i ∈ S | p_i = P}`. -/
theorem poleOrderAt_sum_eq_sup'_of_pos {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {S : Finset ι} (hS : S.Nonempty) (f : ι → RatFunc K) (a : K)
    (hpos : ∀ i ∈ S, 0 < ratEvalAt (linFactor K a ^ poleOrderAt (f i) a * f i) a) :
    let P := S.sup' hS (fun i ↦ poleOrderAt (f i) a)
    let F := ∑ i ∈ S, f i
    let G := linFactor K a ^ P * F
    poleOrderAt F a = P ∧
      IsRegularAt G a ∧
      0 < ratEvalAt G a ∧
      ratEvalAt G a = ∑ i ∈ S.filter (fun i ↦ poleOrderAt (f i) a = P),
        ratEvalAt (linFactor K a ^ poleOrderAt (f i) a * f i) a := by
  classical
  dsimp only
  set P := S.sup' hS (fun i ↦ poleOrderAt (f i) a)
  set F := ∑ i ∈ S, f i
  set G := linFactor K a ^ P * F
  have hle : ∀ i ∈ S, poleOrderAt (f i) a ≤ P :=
    fun _ hi ↦ Finset.le_sup' (fun j ↦ poleOrderAt (f j) a) hi
  have hreg : IsRegularAt G a :=
    (poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul F a P).mp (poleOrderAt_sum_le S f a hle)
  have hsum : ratEvalAt G a = ∑ i ∈ S.filter (fun i ↦ poleOrderAt (f i) a = P),
      ratEvalAt (linFactor K a ^ poleOrderAt (f i) a * f i) a :=
    ratEvalAt_linFactor_pow_mul_sum S f a hle
  obtain ⟨i₀, hi₀S, hi₀P⟩ := Finset.exists_mem_eq_sup' hS (fun i ↦ poleOrderAt (f i) a)
  have hG_pos : 0 < ratEvalAt G a := by
    rw [hsum]
    exact Finset.sum_pos (fun i hi ↦ hpos i (Finset.mem_filter.mp hi).1)
      ⟨i₀, Finset.mem_filter.mpr ⟨hi₀S, hi₀P.symm⟩⟩
  exact ⟨poleOrderAt_eq_of_isRegularAt_of_ratEvalAt_ne_zero hreg hG_pos.ne', hreg, hG_pos, hsum⟩

/-- Indexed `Fin s` (`1 ≤ s`) form of the positive-residue sum theorem. -/
theorem poleOrderAt_finSum_eq_sup'_of_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {s : ℕ} (hs : 1 ≤ s) (f : Fin s → RatFunc K) (a : K)
    (hpos : ∀ i : Fin s, 0 < ratEvalAt (linFactor K a ^ poleOrderAt (f i) a * f i) a) :
    let hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    let P := Finset.univ.sup' hne (fun i : Fin s ↦ poleOrderAt (f i) a)
    let F := ∑ i : Fin s, f i
    let G := linFactor K a ^ P * F
    poleOrderAt F a = P ∧
      IsRegularAt G a ∧
      0 < ratEvalAt G a ∧
      ratEvalAt G a = ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ poleOrderAt (f i) a = P),
        ratEvalAt (linFactor K a ^ poleOrderAt (f i) a * f i) a :=
  poleOrderAt_sum_eq_sup'_of_pos ⟨⟨0, hs⟩, Finset.mem_univ _⟩ f a fun i _ ↦ hpos i

/-! ### 3. Dominant Unit-Circle Pole Coefficient Asymptotics via Partial Fractions -/

private noncomputable def invOneSubMulX (α : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ α ^ n

private theorem mul_invOneSubMulX (α : ℂ) :
    (1 - PowerSeries.C α * PowerSeries.X) * invOneSubMulX α = 1 := by
  ext n
  rcases n with _ | n
  · simp [invOneSubMulX]
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n),
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      invOneSubMulX, PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ', sub_self]

private theorem inv_X_sub_C_powerSeries {z : ℂ} (hz : z ≠ 0) :
    (-PowerSeries.C z⁻¹ * invOneSubMulX z⁻¹) *
      (((Polynomial.X - Polynomial.C z : ℂ[X]) : ℂ⟦X⟧)) = 1 := by
  have hlin : (((Polynomial.X - Polynomial.C z : ℂ[X]) : ℂ⟦X⟧)) =
      -PowerSeries.C z * (1 - PowerSeries.C z⁻¹ * PowerSeries.X) := by
    rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, neg_mul, mul_sub, mul_one,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ hz, map_one, one_mul, neg_sub]
  calc (-PowerSeries.C z⁻¹ * invOneSubMulX z⁻¹) * (((Polynomial.X - Polynomial.C z : ℂ[X]) : ℂ⟦X⟧))
      = (PowerSeries.C z⁻¹ * PowerSeries.C z) *
          ((1 - PowerSeries.C z⁻¹ * PowerSeries.X) * invOneSubMulX z⁻¹) := by rw [hlin]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hz, map_one, mul_invOneSubMulX, mul_one]

private theorem sum_range_choose_add (n m : ℕ) :
    ∑ i ∈ Finset.range (n + 1), Nat.choose (i + m) m = Nat.choose (n + 1 + m) (m + 1) := by
  induction n with
  | zero => simp [add_comm 1 m]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show n + 1 + 1 + m = (n + 1 + m) + 1 by omega,
      Nat.choose_succ_succ' (n + 1 + m) m]; omega

private theorem coeff_invOneSubMulX_pow (α : ℂ) (m n : ℕ) :
    PowerSeries.coeff n (invOneSubMulX α ^ (m + 1)) = (Nat.choose (n + m) m : ℂ) * α ^ n := by
  induction m generalizing n with
  | zero => simp [invOneSubMulX]
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hcongr : ∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (invOneSubMulX α ^ (m + 1)) *
          PowerSeries.coeff (n - i) (invOneSubMulX α) =
        ∑ i ∈ Finset.range (n + 1), (Nat.choose (i + m) m : ℂ) * α ^ n :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [ih i, invOneSubMulX, PowerSeries.coeff_mk, mul_assoc, ← pow_add,
          Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [hcongr, ← Finset.sum_mul, ← Nat.cast_sum, sum_range_choose_add,
      show n + 1 + m = n + (m + 1) by omega]

private theorem map_pfd_identity {R A ι : Type*} [CommRing R] [CommRing A] [DecidableEq ι]
    (ψ : R[X] →+* A) {s : Finset ι} {f q : R[X]} {g : ι → R[X]} {m : ι → ℕ}
    {r : (i : ι) → Fin (m i) → R[X]} {gi : ι → A} (hgi : ∀ i ∈ s, gi i * ψ (g i) = 1)
    (hf : f = q * (∏ i ∈ s, g i ^ m i) +
      ∑ i ∈ s, ∑ j : Fin (m i), r i j * g i ^ j.1 * ∏ k ∈ s.erase i, g k ^ m k) :
    ψ f * ∏ i ∈ s, gi i ^ m i =
      ψ q + ∑ i ∈ s, ∑ j : Fin (m i), ψ (r i j.rev) * gi i ^ (j.1 + 1) := by
  have hc : ∀ x ∈ s, ψ (g x ^ m x) * gi x ^ m x = 1 := fun x hx ↦ by
    rw [map_pow, ← mul_pow, mul_comm, hgi x hx, one_pow]
  rw [hf, map_add, map_mul, map_prod, add_mul, mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl hc, Finset.prod_const_one, mul_one, add_right_inj, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_sum, Finset.sum_mul, ← Equiv.sum_comp Fin.revPerm]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  rw [Fin.revPerm_apply, map_mul, map_prod, ← Finset.prod_erase_mul s _ hi,
    ← mul_rotate', mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun x hx ↦ hc x (Finset.mem_of_mem_erase hx),
    Finset.prod_const_one, mul_one, map_mul, map_pow, mul_left_comm]
  refine congrArg (_ * ·) ?_
  have hj : j.1 + 1 + j.rev.1 = m i := by rw [Fin.val_rev]; omega
  rw [← mul_one (gi i ^ (j.1 + 1)), ← @one_pow A _ j.rev.1, ← hgi i hi,
    mul_pow, ← mul_assoc, ← pow_add, hj]

private theorem tendsto_choose_div_pow_one (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Nat.choose (n + k) k : ℝ) / ((n : ℝ) ^ k / (k.factorial : ℝ)))
      Filter.atTop (nhds 1) := by
  have heq : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (Nat.choose (n + k) k : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ k / (k.factorial : ℝ)) := by
    simpa only [card_Icc_bot_rectDiagram] using isEquivalent_card_rectDiagram k
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp heq
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact div_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

private theorem tendsto_natCast_pow_atTop {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ m) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact le_self_pow₀ (by exact_mod_cast hn) (by omega)

private theorem tendsto_choose_div_pow_zero {j k : ℕ} (hjk : j < k) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Nat.choose (n + j) j : ℝ) / ((n : ℝ) ^ k / (k.factorial : ℝ)))
      Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (k - j))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_pow_atTop (by omega))
  have hmul : Filter.Tendsto
      (fun n : ℕ ↦ ((Nat.choose (n + j) j : ℝ) / ((n : ℝ) ^ j / (j.factorial : ℝ))) *
        ((k.factorial : ℝ) / (j.factorial : ℝ)) * ((n : ℝ) ^ (k - j))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_choose_div_pow_one j).mul tendsto_const_nhds).mul hpow
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [show (n : ℝ) ^ k = (n : ℝ) ^ j * (n : ℝ) ^ (k - j) by
    rw [← pow_add, Nat.add_sub_cancel' hjk.le]]
  field_simp

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Dominant unit-circle pole asymptotics**: if `F : ℝ⟦X⟧` represents a rational function
`R : RatFunc ℝ` (`(R.denom : ℝ⟦X⟧) * F = (R.num : ℝ⟦X⟧)`) whose complex denominator roots all lie on
the unit circle, with `poleOrderAt R 1 = d` (`1 ≤ d`) and strictly smaller pole order `< d` at
every complex `z ≠ 1`, then `B := ratEvalAt (linFactor ℝ 1 ^ d * R) 1` is nonzero and
`PowerSeries.coeff n F ~ B * n ^ (d - 1) / (d - 1)!` as `n → ∞`. -/
theorem isEquivalent_coeff_of_dominant_pole_one {F : ℝ⟦X⟧} {R : RatFunc ℝ} {d : ℕ}
    (hd : 1 ≤ d)
    (hF : ((R.denom : ℝ[X]) : ℝ⟦X⟧) * F = ((R.num : ℝ[X]) : ℝ⟦X⟧))
    (hunit : ∀ z : ℂ, (R.denom.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1)
    (hpole1 : poleOrderAt R 1 = d)
    (hpoles : ∀ z : ℂ, z ≠ 1 → poleOrderAt (ratFuncMap (algebraMap ℝ ℂ) R) z < d) :
    let B : ℝ := ratEvalAt (linFactor ℝ 1 ^ d * R) 1
    B ≠ 0 ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ PowerSeries.coeff n F)
        (fun n : ℕ ↦ B * (n : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) := by
  classical
  dsimp only
  set B : ℝ := ratEvalAt (linFactor ℝ 1 ^ d * R) 1
  have hB : B ≠ 0 := ((poleOrderAt_eq_iff_of_one_le hd).mp hpole1).2
  refine ⟨hB, ?_⟩
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  set Rc : RatFunc ℂ := ratFuncMap φ R
  set Fc : ℂ⟦X⟧ := PowerSeries.map φ F
  have hden_map : Rc.denom = R.denom.map φ := denom_ratFuncMap φ R
  have hnum_map : Rc.num = R.num.map φ := num_ratFuncMap φ R
  have hcoe_map : ∀ P : ℝ[X], PowerSeries.map φ (P : ℝ⟦X⟧) = ((P.map φ : ℂ[X]) : ℂ⟦X⟧) :=
    fun P ↦ by ext n; simp
  have hFc : ((Rc.denom : ℂ[X]) : ℂ⟦X⟧) * Fc = ((Rc.num : ℂ[X]) : ℂ⟦X⟧) := by
    have hm := congrArg (PowerSeries.map φ) hF
    rwa [map_mul, hcoe_map, hcoe_map, ← hden_map, ← hnum_map] at hm
  set S : Finset ℂ := Rc.denom.roots.toFinset
  let m : ℂ → ℕ := fun z ↦ poleOrderAt Rc z
  have hS_iff : ∀ z : ℂ, z ∈ S ↔ Rc.denom.IsRoot z := fun z ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots Rc.denom_ne_zero]
  have hS_norm : ∀ z ∈ S, ‖z‖ = 1 := fun z hz ↦ hunit z (hden_map ▸ (hS_iff z).mp hz)
  have hS_ne_zero : ∀ z ∈ S, z ≠ 0 := fun z hz h0 ↦ by
    have := hS_norm z hz; rw [h0, norm_zero] at this; norm_num at this
  have hden_prod : Rc.denom = ∏ z ∈ S, (Polynomial.X - Polynomial.C z) ^ m z := by
    rw [(IsAlgClosed.splits Rc.denom).eq_prod_roots_of_monic (RatFunc.monic_denom Rc),
      Finset.prod_multiset_map_count]
    exact Finset.prod_congr rfl fun z _ ↦ by rw [Polynomial.count_roots, ← poleOrderAt_def]
  have hm1 : m 1 = d := by
    dsimp only [m, Rc]; simpa using (poleOrderAt_ratFuncMap φ R 1).trans hpole1
  have h1S : (1 : ℂ) ∈ S := by
    rw [hS_iff, ← Polynomial.rootMultiplicity_pos Rc.denom_ne_zero, ← poleOrderAt_def]
    change 0 < m 1; omega
  have hg_monic : ∀ z ∈ S, (Polynomial.X - Polynomial.C z).Monic :=
    fun z _ ↦ Polynomial.monic_X_sub_C z
  have hg_cop : Set.Pairwise (S : Set ℂ)
      fun z₁ z₂ ↦ IsCoprime (Polynomial.X - Polynomial.C z₁) (Polynomial.X - Polynomial.C z₂) :=
    fun z₁ _ z₂ _ hne ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
  obtain ⟨q, r, hr_deg, hpfd_poly⟩ :=
    Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow Rc.num hg_monic hg_cop m
  let c : (z : ℂ) → Fin (m z) → ℂ := fun z j ↦ (r z j.rev).coeff 0
  have hr_eq_C : ∀ z ∈ S, ∀ j : Fin (m z), r z j.rev = Polynomial.C (c z j) := fun z hz j ↦ by
    have hd1 : (r z j.rev).degree < 1 := by
      simpa [Polynomial.degree_X_sub_C] using hr_deg z hz j.rev
    have hd0 : (r z j.rev).degree ≤ 0 := by
      cases hd_opt : (r z j.rev).degree with
      | bot => exact bot_le
      | coe k =>
        rw [hd_opt] at hd1
        exact WithBot.coe_le_coe.mpr (Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hd1)).le
    exact Polynomial.eq_C_of_degree_le_zero hd0
  let gi_rat : ℂ → RatFunc ℂ :=
    fun z ↦ (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C z))⁻¹
  have hgi_rat :
      ∀ z ∈ S, gi_rat z * algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C z) = 1 :=
    fun z _ ↦ inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero z))
  have hpfd_rat := map_pfd_identity (algebraMap ℂ[X] (RatFunc ℂ)) hgi_rat hpfd_poly
  have hlhs_rat : algebraMap ℂ[X] (RatFunc ℂ) Rc.num * ∏ z ∈ S, gi_rat z ^ m z = Rc := by
    have hprod_inv : (∏ z ∈ S, gi_rat z ^ m z) = (algebraMap ℂ[X] (RatFunc ℂ) Rc.denom)⁻¹ := by
      rw [hden_prod, map_prod, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun z _ ↦ by rw [map_pow, inv_pow]
    rw [hprod_inv, ← div_eq_mul_inv, RatFunc.num_div_denom]
  rw [hlhs_rat] at hpfd_rat
  let j_max : Fin (m 1) := ⟨d - 1, by omega⟩
  have hc_lead : c 1 j_max * (-1 : ℂ) ^ d = (B : ℂ) := by
    have hB_map : ratEvalAt (linFactor ℂ 1 ^ d * Rc) 1 = (B : ℂ) := by
      have hm_lin : linFactor ℂ 1 ^ d * Rc = ratFuncMap φ (linFactor ℝ 1 ^ d * R) := by simp [Rc]
      rw [hm_lin, show (1 : ℂ) = φ 1 from (map_one φ).symm, ratEvalAt_ratFuncMap]; rfl
    rw [← hB_map, hpfd_rat, mul_add, Finset.mul_sum]
    have hq_reg : IsRegularAt (linFactor ℂ 1 ^ d * algebraMap ℂ[X] (RatFunc ℂ) q) 1 :=
      isRegularAt_mul (isRegularAt_pow (isRegularAt_linFactor 1 1) d) (isRegularAt_algebraMap q 1)
    have hq_zero : ratEvalAt (linFactor ℂ 1 ^ d * algebraMap ℂ[X] (RatFunc ℂ) q) 1 = 0 := by
      rw [ratEvalAt_mul (isRegularAt_pow (isRegularAt_linFactor 1 1) d)
        (isRegularAt_algebraMap q 1), ratEvalAt_pow (isRegularAt_linFactor 1 1) d,
        ratEvalAt_linFactor, sub_self, zero_pow (by omega : d ≠ 0), zero_mul]
    have hterm_1 : ∀ j : Fin (m 1),
        linFactor ℂ 1 ^ d * (algebraMap ℂ[X] (RatFunc ℂ) (r 1 j.rev) * gi_rat 1 ^ (j.1 + 1)) =
          RatFunc.C (c 1 j * (-1 : ℂ) ^ (j.1 + 1)) * linFactor ℂ 1 ^ (d - (j.1 + 1)) := fun j ↦ by
      have hj_le : j.1 + 1 ≤ d := by have := j.isLt; omega
      have hgi1 : gi_rat 1 = -(linFactor ℂ 1)⁻¹ := by
        dsimp only [gi_rat, linFactor]
        rw [show (Polynomial.X - Polynomial.C (1 : ℂ)) = -(Polynomial.C 1 - Polynomial.X) by ring,
          map_neg, inv_neg]
      have hpow_split : linFactor ℂ 1 ^ d =
          linFactor ℂ 1 ^ (d - (j.1 + 1)) * linFactor ℂ 1 ^ (j.1 + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hj_le]
      have hcancel : linFactor ℂ 1 ^ (j.1 + 1) * (-(linFactor ℂ 1)⁻¹) ^ (j.1 + 1) =
          RatFunc.C ((-1 : ℂ) ^ (j.1 + 1)) := by
        rw [show (-(linFactor ℂ 1)⁻¹ : RatFunc ℂ) = RatFunc.C (-1) * (linFactor ℂ 1)⁻¹ by simp,
          mul_pow, ← mul_assoc, mul_right_comm (linFactor ℂ 1 ^ (j.1 + 1)),
          ← mul_pow, mul_inv_cancel₀ (linFactor_ne_zero ℂ 1), one_pow, one_mul, map_pow]
      rw [hr_eq_C 1 h1S j, RatFunc.algebraMap_C, hgi1, hpow_split]
      calc linFactor ℂ 1 ^ (d - (j.1 + 1)) * linFactor ℂ 1 ^ (j.1 + 1) *
              (RatFunc.C (c 1 j) * (-(linFactor ℂ 1)⁻¹) ^ (j.1 + 1))
          = RatFunc.C (c 1 j) * (linFactor ℂ 1 ^ (j.1 + 1) * (-(linFactor ℂ 1)⁻¹) ^ (j.1 + 1)) *
              linFactor ℂ 1 ^ (d - (j.1 + 1)) := by ring
        _ = RatFunc.C (c 1 j * (-1 : ℂ) ^ (j.1 + 1)) * linFactor ℂ 1 ^ (d - (j.1 + 1)) := by
              rw [hcancel, ← map_mul]
    have hterm_ne1 : ∀ z ∈ S, z ≠ 1 → ∀ j : Fin (m z),
        IsRegularAt (linFactor ℂ 1 ^ d *
          (algebraMap ℂ[X] (RatFunc ℂ) (r z j.rev) * gi_rat z ^ (j.1 + 1))) 1 ∧
        ratEvalAt (linFactor ℂ 1 ^ d *
          (algebraMap ℂ[X] (RatFunc ℂ) (r z j.rev) * gi_rat z ^ (j.1 + 1))) 1 = 0 :=
      fun z _ hzne j ↦ by
        have hrew_z : linFactor ℂ 1 ^ d *
            (algebraMap ℂ[X] (RatFunc ℂ) (r z j.rev) * gi_rat z ^ (j.1 + 1)) =
          algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.C 1 - Polynomial.X) ^ d * r z j.rev) /
            algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C z) ^ (j.1 + 1)) := by
          dsimp only [linFactor, gi_rat]
          rw [← map_pow, inv_pow, ← map_pow, ← mul_assoc, ← map_mul, div_eq_mul_inv]
        have hden_ev : ((Polynomial.X - Polynomial.C z) ^ (j.1 + 1)).eval 1 ≠ 0 := by
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact pow_ne_zero _ (sub_ne_zero.mpr hzne.symm)
        rw [hrew_z]
        refine ⟨isRegularAt_div_algebraMap _ hden_ev, ?_⟩
        rw [ratEvalAt_div_algebraMap _ hden_ev, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_self,
          zero_pow (by omega : d ≠ 0), zero_mul, zero_div]
    have hsum_reg : ∀ z ∈ S, IsRegularAt (linFactor ℂ 1 ^ d *
        ∑ j : Fin (m z), algebraMap ℂ[X] (RatFunc ℂ) (r z j.rev) * gi_rat z ^ (j.1 + 1)) 1 :=
      fun z hz ↦ by
        rw [Finset.mul_sum]; refine isRegularAt_sum fun j _ ↦ ?_
        by_cases hz1 : z = 1
        · subst hz1; rw [hterm_1 j]
          exact isRegularAt_mul (isRegularAt_C _ _) (isRegularAt_pow (isRegularAt_linFactor 1 1) _)
        · exact (hterm_ne1 z hz hz1 j).1
    rw [ratEvalAt_add hq_reg (isRegularAt_sum hsum_reg), hq_zero, zero_add,
      ratEvalAt_sum hsum_reg, Finset.sum_eq_single 1]
    · rw [Finset.mul_sum, ratEvalAt_sum fun j _ ↦ by
        rw [hterm_1 j]; exact isRegularAt_mul (isRegularAt_C _ _)
          (isRegularAt_pow (isRegularAt_linFactor 1 1) _)]
      rw [Finset.sum_eq_single j_max]
      · rw [hterm_1 j_max, show j_max.1 + 1 = d by dsimp [j_max]; omega, Nat.sub_self, pow_zero,
          mul_one, ratEvalAt_C]
      · intro j _ hjne
        have hj_lt : j.1 + 1 < d := by
          have := j.isLt
          have hne_val : j.1 ≠ d - 1 := fun hv ↦ hjne (Fin.ext hv)
          omega
        rw [hterm_1 j, ratEvalAt_mul (isRegularAt_C _ _)
          (isRegularAt_pow (isRegularAt_linFactor 1 1) _),
          ratEvalAt_pow (isRegularAt_linFactor 1 1) _, ratEvalAt_linFactor, sub_self,
          zero_pow (by omega : d - (j.1 + 1) ≠ 0), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j_max) hnot
    · intro z hz hzne
      rw [Finset.mul_sum, ratEvalAt_sum fun j _ ↦ (hterm_ne1 z hz hzne j).1]
      exact Finset.sum_eq_zero fun j _ ↦ (hterm_ne1 z hz hzne j).2
    · intro hnot; exact absurd h1S hnot
  let gi_ps : ℂ → ℂ⟦X⟧ := fun z ↦ -PowerSeries.C z⁻¹ * invOneSubMulX z⁻¹
  have hgi_ps :
      ∀ z ∈ S, gi_ps z * Polynomial.coeToPowerSeries.ringHom (Polynomial.X - Polynomial.C z) = 1 :=
    fun z hz ↦ inv_X_sub_C_powerSeries (hS_ne_zero z hz)
  have hpfd_ps := map_pfd_identity Polynomial.coeToPowerSeries.ringHom hgi_ps hpfd_poly
  have hlhs_ps : Polynomial.coeToPowerSeries.ringHom Rc.num * ∏ z ∈ S, gi_ps z ^ m z = Fc := by
    have hden_inv : ((Rc.denom : ℂ[X]) : ℂ⟦X⟧) * ∏ z ∈ S, gi_ps z ^ m z = 1 := by
      change Polynomial.coeToPowerSeries.ringHom Rc.denom * ∏ z ∈ S, gi_ps z ^ m z = 1
      rw [hden_prod, map_prod, ← Finset.prod_mul_distrib]
      refine (Finset.prod_congr rfl fun z hz ↦ ?_).trans Finset.prod_const_one
      rw [map_pow, ← mul_pow, mul_comm, hgi_ps z hz, one_pow]
    change (((Rc.num : ℂ[X]) : ℂ⟦X⟧)) * ∏ z ∈ S, gi_ps z ^ m z = Fc
    calc (((Rc.num : ℂ[X]) : ℂ⟦X⟧)) * ∏ z ∈ S, gi_ps z ^ m z
        = Fc * (((Rc.denom : ℂ[X]) : ℂ⟦X⟧) * ∏ z ∈ S, gi_ps z ^ m z) := by rw [← hFc]; ring
      _ = Fc := by rw [hden_inv, mul_one]
  rw [hlhs_ps] at hpfd_ps
  have hcoeff_Fc : ∀ n : ℕ, q.natDegree < n →
      PowerSeries.coeff n Fc =
        (B : ℂ) * (Nat.choose (n + (d - 1)) (d - 1) : ℂ) +
        ((∑ j ∈ (Finset.univ : Finset (Fin (m 1))).erase j_max,
            (c 1 j * (-1 : ℂ) ^ (j.1 + 1)) * (Nat.choose (n + j.1) j.1 : ℂ)) +
          ∑ z ∈ S.erase 1, ∑ j : Fin (m z),
            (c z j * (-z⁻¹) ^ (j.1 + 1)) * (Nat.choose (n + j.1) j.1 : ℂ) * (z⁻¹) ^ n) := by
    intro n hn
    have hq_coeff : PowerSeries.coeff n (Polynomial.coeToPowerSeries.ringHom q) = 0 := by
      change PowerSeries.coeff n ((q : ℂ[X]) : ℂ⟦X⟧) = 0
      rw [Polynomial.coeff_coe]; exact Polynomial.coeff_eq_zero_of_natDegree_lt hn
    have hterm_ps : ∀ z ∈ S, ∀ j : Fin (m z),
        PowerSeries.coeff n
          (Polynomial.coeToPowerSeries.ringHom (r z j.rev) * gi_ps z ^ (j.1 + 1)) =
        (c z j * (-z⁻¹) ^ (j.1 + 1)) * (Nat.choose (n + j.1) j.1 : ℂ) * (z⁻¹) ^ n :=
      fun z hz j ↦ by
        have hgi_pow : gi_ps z ^ (j.1 + 1) =
            PowerSeries.C ((-z⁻¹) ^ (j.1 + 1)) * invOneSubMulX z⁻¹ ^ (j.1 + 1) := by
          dsimp only [gi_ps]
          rw [show (-PowerSeries.C z⁻¹ : ℂ⟦X⟧) = PowerSeries.C (-z⁻¹) by simp, mul_pow, ← map_pow]
        change PowerSeries.coeff n (((r z j.rev : ℂ[X]) : ℂ⟦X⟧) * gi_ps z ^ (j.1 + 1)) = _
        rw [hr_eq_C z hz j, Polynomial.coe_C, hgi_pow, ← mul_assoc, ← map_mul,
          PowerSeries.coeff_C_mul, coeff_invOneSubMulX_pow]
        ring
    rw [hpfd_ps, map_add, hq_coeff, zero_add, map_sum, ← Finset.add_sum_erase _ _ h1S]
    have hsplit1 : PowerSeries.coeff n
        (∑ j : Fin (m 1), Polynomial.coeToPowerSeries.ringHom (r 1 j.rev) * gi_ps 1 ^ (j.1 + 1)) =
      (B : ℂ) * (Nat.choose (n + (d - 1)) (d - 1) : ℂ) +
        ∑ j ∈ (Finset.univ : Finset (Fin (m 1))).erase j_max,
          (c 1 j * (-1 : ℂ) ^ (j.1 + 1)) * (Nat.choose (n + j.1) j.1 : ℂ) := by
      rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j_max)]
      congr 1
      · rw [hterm_ps 1 h1S j_max, inv_one, one_pow, mul_one,
          show j_max.1 + 1 = d by dsimp [j_max]; omega, hc_lead]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hterm_ps 1 h1S j, inv_one, one_pow, mul_one]
    rw [hsplit1, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm_ps z (Finset.mem_of_mem_erase hz) j
  let scaleR : ℕ → ℝ := fun n ↦ B * (n : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)
  let scaleC : ℕ → ℂ := fun n ↦ (scaleR n : ℂ)
  have hsub_zero : ∀ (C₀ z₀ : ℂ) (j₀ : ℕ), ‖z₀‖ = 1 → j₀ < d - 1 →
      Filter.Tendsto (fun n : ℕ ↦ (C₀ * (Nat.choose (n + j₀) j₀ : ℂ) * z₀ ^ n) / scaleC n)
        Filter.atTop (nhds 0) := fun C₀ z₀ j₀ hz₀ hj₀ ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ (‖C₀‖ / |B|) *
          ((Nat.choose (n + j₀) j₀ : ℝ) / ((n : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_choose_div_pow_zero hj₀)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    dsimp only [scaleC, scaleR]
    have habs1 : |(n : ℝ) ^ (d - 1)| = (n : ℝ) ^ (d - 1) :=
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _)
    have habs2 : |((d - 1).factorial : ℝ)| = ((d - 1).factorial : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    have hB_abs : |B| ≠ 0 := abs_ne_zero.mpr hB
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdf : ((d - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [norm_div, norm_mul, norm_mul, norm_pow, hz₀, one_pow, mul_one,
      Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, abs_div, abs_mul, habs1, habs2]
    field_simp
  have hrem1_zero : Filter.Tendsto
      (fun n : ℕ ↦ (∑ j ∈ (Finset.univ : Finset (Fin (m 1))).erase j_max,
        (c 1 j * (-1 : ℂ) ^ (j.1 + 1)) * (Nat.choose (n + j.1) j.1 : ℂ)) / scaleC n)
      Filter.atTop (nhds 0) := by
    simp_rw [Finset.sum_div]
    refine tendsto_finset_sum_zero _ _ fun j hj ↦ ?_
    have hj_lt : j.1 < d - 1 := by
      have := j.isLt
      have hne_val : j.1 ≠ d - 1 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
      omega
    simpa using hsub_zero (c 1 j * (-1 : ℂ) ^ (j.1 + 1)) 1 j.1 norm_one hj_lt
  have hrem2_zero : Filter.Tendsto
      (fun n : ℕ ↦ (∑ z ∈ S.erase 1, ∑ j : Fin (m z),
        (c z j * (-z⁻¹) ^ (j.1 + 1)) * (Nat.choose (n + j.1) j.1 : ℂ) * (z⁻¹) ^ n) / scaleC n)
      Filter.atTop (nhds 0) := by
    simp_rw [Finset.sum_div]
    refine tendsto_finset_sum_zero _ _ fun z hz ↦
      tendsto_finset_sum_zero _ _ fun j _ ↦ ?_
    have hmz_lt : m z < d := hpoles z (Finset.mem_erase.mp hz).1
    have hj_lt : j.1 < d - 1 := by have := j.isLt; omega
    have hnorm_inv : ‖z⁻¹‖ = 1 := by rw [norm_inv, hS_norm z (Finset.mem_of_mem_erase hz), inv_one]
    exact hsub_zero (c z j * (-z⁻¹) ^ (j.1 + 1)) z⁻¹ j.1 hnorm_inv hj_lt
  have hmain_one : Filter.Tendsto
      (fun n : ℕ ↦ ((B : ℂ) * (Nat.choose (n + (d - 1)) (d - 1) : ℂ)) / scaleC n)
      Filter.atTop (nhds 1) := by
    have hreal := (Complex.continuous_ofReal.tendsto 1).comp (tendsto_choose_div_pow_one (d - 1))
    rw [Complex.ofReal_one] at hreal
    refine hreal.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    change (((Nat.choose (n + (d - 1)) (d - 1) : ℝ) /
      ((n : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) : ℝ) : ℂ) =
      ((B : ℂ) * (Nat.choose (n + (d - 1)) (d - 1) : ℂ)) / scaleC n
    have hB_c : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdf_c : ((d - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    dsimp only [scaleC, scaleR]
    push_cast
    field_simp
  have htot_c : Filter.Tendsto (fun n : ℕ ↦ PowerSeries.coeff n Fc / scaleC n)
      Filter.atTop (nhds 1) := by
    have hsum_lim : Filter.Tendsto
        (fun n : ℕ ↦ ((B : ℂ) * (Nat.choose (n + (d - 1)) (d - 1) : ℂ)) / scaleC n +
          ((∑ j ∈ (Finset.univ : Finset (Fin (m 1))).erase j_max,
              (c 1 j * (-1 : ℂ) ^ (j.1 + 1)) * (Nat.choose (n + j.1) j.1 : ℂ)) / scaleC n +
            (∑ z ∈ S.erase 1, ∑ j : Fin (m z),
              (c z j * (-z⁻¹) ^ (j.1 + 1)) * (Nat.choose (n + j.1) j.1 : ℂ) * (z⁻¹) ^ n) /
              scaleC n))
        Filter.atTop (nhds 1) := by
      simpa using hmain_one.add (hrem1_zero.add hrem2_zero)
    refine hsum_lim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop q.natDegree] with n hn
    rw [hcoeff_Fc n hn, add_div, add_div]
  have htot_r : Filter.Tendsto (fun n : ℕ ↦ PowerSeries.coeff n F / scaleR n)
      Filter.atTop (nhds 1) := by
    have hre := (Complex.continuous_re.tendsto 1).comp htot_c
    refine (by simpa using hre : Filter.Tendsto _ _ (nhds (1 : ℝ))).congr fun n ↦ ?_
    change (PowerSeries.coeff n Fc / (scaleR n : ℂ)).re = PowerSeries.coeff n F / scaleR n
    have hFc_n : PowerSeries.coeff n Fc = Complex.ofReal (PowerSeries.coeff n F) := by simp [Fc, φ]
    rw [hFc_n, ← Complex.ofReal_div, Complex.ofReal_re]
  exact Asymptotics.isEquivalent_of_tendsto_one htot_r

/-- If `R * algebraMap D` is a polynomial for a nonzero `D : ℝ[X]` whose complex roots all lie on
the unit circle, then `R.denom.coeff 0 ≠ 0` and all complex roots of `R.denom` lie on the unit
circle. -/
theorem denom_roots_norm_one_of_mul_eq_algebraMap {R : RatFunc ℝ} {D : ℝ[X]}
    (hD : D ≠ 0) (hD_unit : ∀ z : ℂ, Polynomial.aeval z D = 0 → ‖z‖ = 1)
    (hmem : R * algebraMap ℝ[X] (RatFunc ℝ) D ∈ Set.range (algebraMap ℝ[X] (RatFunc ℝ))) :
    R.denom.coeff 0 ≠ 0 ∧
      ∀ z : ℂ, (R.denom.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1 := by
  obtain ⟨N, hN⟩ := hmem
  have hR : R = algebraMap ℝ[X] (RatFunc ℝ) N / algebraMap ℝ[X] (RatFunc ℝ) D :=
    (eq_div_iff (RatFunc.algebraMap_ne_zero hD)).mpr hN.symm
  obtain ⟨U, hU⟩ := hR ▸ RatFunc.denom_div_dvd N D
  have hroots : ∀ z : ℂ, (R.denom.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1 := fun z hz ↦ by
    apply hD_unit z
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hU, Polynomial.map_mul, Polynomial.eval_mul,
      hz.eq_zero, zero_mul]
  refine ⟨fun hc0 ↦ ?_, hroots⟩
  have hz0 : (R.denom.map (algebraMap ℝ ℂ)).IsRoot 0 := by
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hc0,
      map_zero]
  have h1 := hroots 0 hz0
  rw [norm_zero] at h1; norm_num at h1

/-- Cleared-denominator wrapper for `isEquivalent_coeff_of_dominant_pole_one`: given `D, N : ℝ[X]`
with `D ≠ 0`, all complex roots of `D` on the unit circle, `(D : ℝ⟦X⟧) * F = (N : ℝ⟦X⟧)`, and
`R * algebraMap D = algebraMap N`, a unique dominant pole of order `d ≥ 1` at `1` yields
`PowerSeries.coeff n F ~ B * n ^ (d - 1) / (d - 1)!`. -/
theorem isEquivalent_coeff_of_dominant_pole_one_of_cleared_denom
    {F : ℝ⟦X⟧} {R : RatFunc ℝ} {D N : ℝ[X]} {d : ℕ}
    (hd : 1 ≤ d) (hD : D ≠ 0)
    (hD_unit : ∀ z : ℂ, Polynomial.aeval z D = 0 → ‖z‖ = 1)
    (hDF : (D : ℝ⟦X⟧) * F = (N : ℝ⟦X⟧))
    (hRN : R * algebraMap ℝ[X] (RatFunc ℝ) D = algebraMap ℝ[X] (RatFunc ℝ) N)
    (hpole1 : poleOrderAt R 1 = d)
    (hpoles : ∀ z : ℂ, z ≠ 1 → poleOrderAt (ratFuncMap (algebraMap ℝ ℂ) R) z < d) :
    let B : ℝ := ratEvalAt (linFactor ℝ 1 ^ d * R) 1
    B ≠ 0 ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ PowerSeries.coeff n F)
        (fun n : ℕ ↦ B * (n : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) := by
  have ⟨_, hunit⟩ := denom_roots_norm_one_of_mul_eq_algebraMap hD hD_unit ⟨N, hRN.symm⟩
  have hD0 : D.coeff 0 ≠ 0 := fun hc0 ↦ by
    have hz : Polynomial.aeval (0 : ℂ) D = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_map, hc0, map_zero]
    have h1 := hD_unit 0 hz
    rw [norm_zero] at h1; norm_num at h1
  have hD_ps_unit : IsUnit (D : ℝ⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (by rwa [Polynomial.constantCoeff_coe]))
  have hcross : R.num * D = N * R.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hD).mpr
      ((eq_div_iff (RatFunc.algebraMap_ne_zero hD)).mpr hRN)
  have hF_red : ((R.denom : ℝ[X]) : ℝ⟦X⟧) * F = ((R.num : ℝ[X]) : ℝ⟦X⟧) := by
    refine hD_ps_unit.mul_left_cancel ?_
    calc (D : ℝ⟦X⟧) * (((R.denom : ℝ[X]) : ℝ⟦X⟧) * F)
        = ((D : ℝ⟦X⟧) * F) * ((R.denom : ℝ[X]) : ℝ⟦X⟧) := by ring
      _ = (N : ℝ⟦X⟧) * ((R.denom : ℝ[X]) : ℝ⟦X⟧) := by rw [hDF]
      _ = ((N * R.denom : ℝ[X]) : ℝ⟦X⟧) := (Polynomial.coe_mul N R.denom).symm
      _ = ((R.num * D : ℝ[X]) : ℝ⟦X⟧) := by rw [← hcross]
      _ = (D : ℝ⟦X⟧) * ((R.num : ℝ[X]) : ℝ⟦X⟧) := by rw [Polynomial.coe_mul, mul_comm]
  exact isEquivalent_coeff_of_dominant_pole_one hd hF_red hunit hpole1 hpoles

/-! ### 4. Cyclotomic Denominator Factors `1 - X ^ m` and Asymptotics of $c_{k, n}$ -/

/-- For `1 ≤ m`, `1 - X ^ m` is nonzero in `K[X]`. -/
theorem one_sub_X_pow_ne_zero {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) :
    (1 - (Polynomial.X : K[X]) ^ m) ≠ 0 := fun h0 ↦ by
  have hev := congrArg (Polynomial.eval 0) h0
  simp [zero_pow (by omega : m ≠ 0)] at hev

/-- Every complex root of `1 - X ^ m` (`1 ≤ m`) has norm `1`. -/
theorem norm_eq_one_of_aeval_one_sub_X_pow_eq_zero {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : Polynomial.aeval z (1 - (Polynomial.X : ℝ[X]) ^ m) = 0) : ‖z‖ = 1 := by
  have hzm : z ^ m = 1 := by
    simp only [map_sub, map_one, map_pow, Polynomial.aeval_X, sub_eq_zero] at hz
    exact hz.symm
  have hnm : ‖z‖ ^ m = 1 := by rw [← norm_pow, hzm, norm_one]
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · have := pow_lt_one₀ (norm_nonneg z) hlt (by omega : m ≠ 0); linarith
  · exact heq
  · have := one_lt_pow₀ hgt (by omega : m ≠ 0); linarith

/-- Over any characteristic-zero field and `1 ≤ m`, `(1 - X) / (1 - X ^ m)` is regular at `1` and
evaluates to `1 / m` at `1`. -/
theorem isRegularAt_and_ratEvalAt_linFactor_div_one_sub_X_pow {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) :
    IsRegularAt (linFactor K 1 / algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ m)) 1 ∧
      ratEvalAt (linFactor K 1 / algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ m)) 1 =
        1 / (m : K) := by
  have hgeom : ∀ n : ℕ, (1 - (Polynomial.X : K[X]) ^ n) =
      (Polynomial.C 1 - Polynomial.X) * ∑ j ∈ Finset.range n, Polynomial.X ^ j := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]; simp only [map_one]; ring
  set S : K[X] := ∑ j ∈ Finset.range m, Polynomial.X ^ j
  have hS1 : S.eval 1 = (m : K) := by simp [S]
  have hS1_ne : S.eval 1 ≠ 0 := by rw [hS1]; exact Nat.cast_ne_zero.mpr (by omega)
  have hrew : linFactor K 1 / algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ m) =
      algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) S := by
    rw [linFactor_def, hgeom m, map_mul,
      ← mul_one (algebraMap K[X] (RatFunc K) (Polynomial.C 1 - Polynomial.X)),
      mul_assoc, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero (C_sub_X_ne_zero 1)), map_one,
      one_mul]
  rw [hrew]
  exact ⟨isRegularAt_div_algebraMap 1 hS1_ne,
    by rw [ratEvalAt_div_algebraMap 1 hS1_ne, Polynomial.eval_one, hS1]⟩

/-- Over any characteristic-zero field, every root of `1 - X ^ m` (`1 ≤ m`) is simple
(`rootMultiplicity z ≤ 1`). -/
theorem rootMultiplicity_one_sub_X_pow_le_one {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : 1 ≤ m) (z : K) : (1 - (Polynomial.X : K[X]) ^ m).rootMultiplicity z ≤ 1 := by
  by_contra hgt
  obtain ⟨hr, hdr⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot (one_sub_X_pow_ne_zero hm)).mp
    (Nat.lt_of_not_ge hgt)
  have hzm : z ^ m = 1 := by
    have h0 : (1 - (Polynomial.X : K[X]) ^ m).eval z = 0 := hr
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      sub_eq_zero] at h0
    exact h0.symm
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega : m ≠ 0)] at hzm; exact zero_ne_one hzm
  have hd_ev : (Polynomial.derivative (1 - (Polynomial.X : K[X]) ^ m)).eval z = 0 := hdr
  rw [Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub, Polynomial.derivative_X_pow,
    Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, neg_eq_zero] at hd_ev
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega : m ≠ 0)) (pow_ne_zero (m - 1) hz0) hd_ev

/-- If `Nat.Coprime m₁ m₂` (`1 ≤ m₁`, `1 ≤ m₂`) and `z ≠ 1` in a field `K`, then `z` cannot be a
common root of `1 - X ^ m₁` and `1 - X ^ m₂`. -/
theorem rootMultiplicity_mul_one_sub_X_pow_le_one_of_coprime {K : Type*} [Field K] [CharZero K]
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hcop : Nat.Coprime m₁ m₂) {z : K} (hz1 : z ≠ 1) :
    ((1 - (Polynomial.X : K[X]) ^ m₁) * (1 - (Polynomial.X : K[X]) ^ m₂)).rootMultiplicity z ≤ 1 :=
  by
  rw [Polynomial.rootMultiplicity_mul
    (mul_ne_zero (one_sub_X_pow_ne_zero hm₁) (one_sub_X_pow_ne_zero hm₂))]
  have hle1 := rootMultiplicity_one_sub_X_pow_le_one hm₁ z
  have hle2 := rootMultiplicity_one_sub_X_pow_le_one hm₂ z
  by_cases hr1 : (1 - (Polynomial.X : K[X]) ^ m₁).IsRoot z
  · have hr2 : ¬ (1 - (Polynomial.X : K[X]) ^ m₂).IsRoot z := fun hr2 ↦ by
      have hz_m1 : z ^ m₁ = 1 := by
        have h0 : (1 - (Polynomial.X : K[X]) ^ m₁).eval z = 0 := hr1
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
          Polynomial.eval_X, sub_eq_zero] at h0
        exact h0.symm
      have hz_m2 : z ^ m₂ = 1 := by
        have h0 : (1 - (Polynomial.X : K[X]) ^ m₂).eval z = 0 := hr2
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
          Polynomial.eval_X, sub_eq_zero] at h0
        exact h0.symm
      have hz0 : z ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (by omega : m₁ ≠ 0)] at hz_m1; exact zero_ne_one hz_m1
      let u : Kˣ := Units.mk0 z hz0
      have hu1 : u ^ m₁ = 1 := Units.ext (by simpa [u] using hz_m1)
      have hu2 : u ^ m₂ = 1 := Units.ext (by simpa [u] using hz_m2)
      have hdvd : orderOf u ∣ Nat.gcd m₁ m₂ :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu1) (orderOf_dvd_of_pow_eq_one hu2)
      rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at hdvd
      exact hz1 (congrArg Units.val hdvd)
    rw [Polynomial.rootMultiplicity_eq_zero hr2, add_zero]; exact hle1
  · rw [Polynomial.rootMultiplicity_eq_zero hr1, zero_add]; exact hle2

private theorem qPochhammer_X_self_eq_prod_Icc (R : Type*) [CommRing R] (k : ℕ) :
    TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) (PowerSeries.X : R⟦X⟧) k =
      ∏ m ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : R⟦X⟧) ^ m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ, ih, ← pow_succ', Finset.prod_Icc_succ_top (Nat.succ_pos k)]

/-- Formal power-series generating identity for `countPartitionsOfLen`:
$(\sum_{n \ge 0} c_{k, n} X^n) \prod_{m=1}^k (1 - X^m) = X^k$ for $k \ge 1$ (and $1$ for $k = 0$).
-/
theorem countPartitionsOfLen_powerSeries_mul_prod (R : Type*) [CommRing R] (k : ℕ) :
    (PowerSeries.mk fun n ↦ (countPartitionsOfLen k n : R)) *
      ∏ m ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : R⟦X⟧) ^ m) =
    if k = 0 then 1 else (PowerSeries.X : R⟦X⟧) ^ k := by
  rcases k with _ | k
  · rw [ite_eq_left rfl, show Finset.Icc 1 0 = ∅ by simp, Finset.prod_empty, mul_one]
    ext n; simp [PowerSeries.coeff_one]
  · rw [ite_eq_right (Nat.succ_ne_zero k)]
    let S_le : ℕ → R⟦X⟧ := fun m ↦
      PowerSeries.mk fun n ↦ (Nat.card {lam : YoungDiagram // lam.colLen 0 ≤ m ∧ lam.card = n} : R)
    have hS_inv : ∀ m : ℕ, S_le m * ∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j) = 1 :=
      fun m ↦ by
        simpa [S_le, qPochhammer_X_self_eq_prod_Icc] using
          PowerSeries.powerSeriesMk_colLen_le_nat_mul_qPochhammer R le_rfl m
    have hdiff : (PowerSeries.mk fun n ↦ (countPartitionsOfLen (k + 1) n : R)) =
        S_le (k + 1) - S_le k := by
      ext n
      rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        eq_sub_iff_add_eq]
      have hfin_all : Finite {lam : YoungDiagram // lam.card = n} :=
        Finite.of_equiv n.Partition YoungDiagram.equivPartition.symm
      let projEq : {lam : YoungDiagram // lam.colLen 0 = k + 1 ∧ lam.card = n} →
          {lam : YoungDiagram // lam.card = n} := fun x ↦ ⟨x.1, x.2.2⟩
      let projLe : {lam : YoungDiagram // lam.colLen 0 ≤ k ∧ lam.card = n} →
          {lam : YoungDiagram // lam.card = n} := fun x ↦ ⟨x.1, x.2.2⟩
      have hfin_eq : Finite {lam : YoungDiagram // lam.colLen 0 = k + 1 ∧ lam.card = n} :=
        Finite.of_injective projEq fun x₁ x₂ h ↦
          Subtype.ext (congrArg (fun y : {lam : YoungDiagram // lam.card = n} ↦ y.1) h)
      have hfin_le : Finite {lam : YoungDiagram // lam.colLen 0 ≤ k ∧ lam.card = n} :=
        Finite.of_injective projLe fun x₁ x₂ h ↦
          Subtype.ext (congrArg (fun y : {lam : YoungDiagram // lam.card = n} ↦ y.1) h)
      let e : {lam : YoungDiagram // lam.colLen 0 ≤ k + 1 ∧ lam.card = n} ≃
          {lam : YoungDiagram // lam.colLen 0 = k + 1 ∧ lam.card = n} ⊕
            {lam : YoungDiagram // lam.colLen 0 ≤ k ∧ lam.card = n} :=
        { toFun := fun x ↦ if h : x.1.colLen 0 = k + 1 then Sum.inl ⟨x.1, h, x.2.2⟩
            else Sum.inr ⟨x.1, by omega, x.2.2⟩
          invFun := fun s ↦ match s with
            | Sum.inl x => ⟨x.1, by omega, x.2.2⟩
            | Sum.inr x => ⟨x.1, by omega, x.2.2⟩
          left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
          right_inv := fun s ↦ by
            rcases s with x | x
            · dsimp only; rw [dite_eq_left x.2.1]
            · dsimp only; rw [dite_eq_right (by have := x.2.1; omega)] }
      rw [countPartitionsOfLen_def, ← Nat.cast_add, ← @Nat.card_sum _ _ hfin_eq hfin_le,
        Nat.card_congr e]
    rw [hdiff, sub_mul, hS_inv (k + 1), Finset.prod_Icc_succ_top (Nat.succ_pos k),
      ← mul_assoc, hS_inv k, one_mul, sub_sub_cancel]

/-- Positive-length specialization of `countPartitionsOfLen_powerSeries_mul_prod`. -/
theorem countPartitionsOfLen_powerSeries_mul_prod_of_pos (R : Type*) [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) :
    (PowerSeries.mk fun n ↦ (countPartitionsOfLen k n : R)) *
      ∏ m ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : R⟦X⟧) ^ m) =
    (PowerSeries.X : R⟦X⟧) ^ k := by
  rw [countPartitionsOfLen_powerSeries_mul_prod, ite_eq_right (by omega)]

private theorem rootMultiplicity_prod_one_sub_X_pow (z : ℂ) (r : ℕ) :
    (∏ m ∈ Finset.Icc 1 r, (1 - (Polynomial.X : ℂ[X]) ^ m)).rootMultiplicity z =
      ∑ m ∈ Finset.Icc 1 r, (1 - (Polynomial.X : ℂ[X]) ^ m).rootMultiplicity z := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos r), Finset.sum_Icc_succ_top (Nat.succ_pos r),
      Polynomial.rootMultiplicity_mul (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun m hm ↦ one_sub_X_pow_ne_zero (Finset.mem_Icc.mp hm).1)
        (one_sub_X_pow_ne_zero (Nat.succ_pos r))), ih]

/-- **Asymptotic growth of fixed-length partition counts**: for every `1 ≤ k`,
`countPartitionsOfLen k n ~ n ^ (k - 1) / (k! * (k - 1)!)` as `n → ∞`. -/
theorem isEquivalent_countPartitionsOfLen {k : ℕ} (hk : 1 ≤ k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (countPartitionsOfLen k n : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (k - 1) / ((k.factorial : ℝ) * ((k - 1).factorial : ℝ))) := by
  set F : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ (countPartitionsOfLen k n : ℝ)
  set D : ℝ[X] := ∏ m ∈ Finset.Icc 1 k, (1 - (Polynomial.X : ℝ[X]) ^ m)
  set N : ℝ[X] := (Polynomial.X : ℝ[X]) ^ k
  set Rc : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) N / algebraMap ℝ[X] (RatFunc ℝ) D
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm ↦
    one_sub_X_pow_ne_zero (Finset.mem_Icc.mp hm).1
  have hD_unit : ∀ z : ℂ, Polynomial.aeval z D = 0 → ‖z‖ = 1 := fun z hz ↦ by
    rw [map_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨m, hm, hzm⟩ := hz
    exact norm_eq_one_of_aeval_one_sub_X_pow_eq_zero (Finset.mem_Icc.mp hm).1 hzm
  have hDF : (D : ℝ⟦X⟧) * F = (N : ℝ⟦X⟧) := by
    have hcoeD : (D : ℝ⟦X⟧) = ∏ m ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : ℝ⟦X⟧) ^ m) := by
      change Polynomial.coeToPowerSeries.ringHom D = _; rw [map_prod]; simp
    have hcoeN : (N : ℝ⟦X⟧) = (PowerSeries.X : ℝ⟦X⟧) ^ k := by
      change Polynomial.coeToPowerSeries.ringHom N = _; simp [N]
    rw [mul_comm, hcoeD, hcoeN]
    exact countPartitionsOfLen_powerSeries_mul_prod_of_pos ℝ hk
  have hRN : Rc * algebraMap ℝ[X] (RatFunc ℝ) D = algebraMap ℝ[X] (RatFunc ℝ) N :=
    div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hD)
  have hscaled_eq : linFactor ℝ 1 ^ k * Rc =
      algebraMap ℝ[X] (RatFunc ℝ) N *
        ∏ m ∈ Finset.Icc 1 k,
          (linFactor ℝ 1 / algebraMap ℝ[X] (RatFunc ℝ) (1 - Polynomial.X ^ m)) := by
    have hcard : (Finset.Icc 1 k).card = k := by simp
    rw [Finset.prod_div_distrib, Finset.prod_const, hcard, ← map_prod,
      show ∏ m ∈ Finset.Icc 1 k, (1 - (Polynomial.X : ℝ[X]) ^ m) = D from rfl]
    dsimp only [Rc]; ring
  have hreg_prod : IsRegularAt (linFactor ℝ 1 ^ k * Rc) 1 := by
    rw [hscaled_eq]
    exact isRegularAt_mul (isRegularAt_algebraMap N 1) (isRegularAt_prod fun m hm ↦
      (isRegularAt_and_ratEvalAt_linFactor_div_one_sub_X_pow (Finset.mem_Icc.mp hm).1).1)
  have hprod_fac : ∏ m ∈ Finset.Icc 1 k, (m : ℝ) = (k.factorial : ℝ) := by
    have hnat : ∀ r : ℕ, ∏ m ∈ Finset.Icc 1 r, m = r.factorial := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.prod_Icc_succ_top (Nat.succ_pos r), ih, Nat.factorial_succ, mul_comm]
    rw [← Nat.cast_prod, hnat k]
  have hval : ratEvalAt (linFactor ℝ 1 ^ k * Rc) 1 = 1 / (k.factorial : ℝ) := by
    rw [hscaled_eq, ratEvalAt_mul (isRegularAt_algebraMap N 1) (isRegularAt_prod fun m hm ↦
      (isRegularAt_and_ratEvalAt_linFactor_div_one_sub_X_pow (Finset.mem_Icc.mp hm).1).1),
      ratEvalAt_algebraMap, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
      ratEvalAt_prod fun m hm ↦
        (isRegularAt_and_ratEvalAt_linFactor_div_one_sub_X_pow (Finset.mem_Icc.mp hm).1).1]
    have hcongr : (∏ m ∈ Finset.Icc 1 k,
        ratEvalAt (linFactor ℝ 1 / algebraMap ℝ[X] (RatFunc ℝ) (1 - Polynomial.X ^ m)) 1) =
        ∏ m ∈ Finset.Icc 1 k, (1 / (m : ℝ)) :=
      Finset.prod_congr rfl fun m hm ↦
        (isRegularAt_and_ratEvalAt_linFactor_div_one_sub_X_pow (Finset.mem_Icc.mp hm).1).2
    rw [hcongr, Finset.prod_div_distrib, Finset.prod_const_one, hprod_fac]
  have hB_ne : ratEvalAt (linFactor ℝ 1 ^ k * Rc) 1 ≠ 0 := by
    rw [hval]; exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hpole1 : poleOrderAt Rc 1 = k :=
    poleOrderAt_eq_of_isRegularAt_of_ratEvalAt_ne_zero hreg_prod hB_ne
  have hpoles : ∀ z : ℂ, z ≠ 1 → poleOrderAt (ratFuncMap (algebraMap ℝ ℂ) Rc) z < k :=
    fun z hz1 ↦ by
      have hD_map : D.map (algebraMap ℝ ℂ) =
          ∏ m ∈ Finset.Icc 1 k, (1 - (Polynomial.X : ℂ[X]) ^ m) := by
        rw [Polynomial.map_prod]; simp
      have hD_map_ne : D.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hD
      have hRN_c : ratFuncMap (algebraMap ℝ ℂ) Rc *
          algebraMap ℂ[X] (RatFunc ℂ) (D.map (algebraMap ℝ ℂ)) =
          algebraMap ℂ[X] (RatFunc ℂ) (N.map (algebraMap ℝ ℂ)) := by
        have hm := congrArg (ratFuncMap (algebraMap ℝ ℂ)) hRN
        rwa [map_mul, ratFuncMap_algebraMap, ratFuncMap_algebraMap] at hm
      have hle := poleOrderAt_le_of_mul_eq_algebraMap hD_map_ne hRN_c z
      have h1_mem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
      have hm1_zero : (1 - (Polynomial.X : ℂ[X]) ^ 1).rootMultiplicity z = 0 := by
        apply Polynomial.rootMultiplicity_eq_zero
        simp only [Polynomial.IsRoot.def, pow_one, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_X]
        exact sub_ne_zero.mpr hz1.symm
      have hrest_le : ∑ m ∈ (Finset.Icc 1 k).erase 1,
          (1 - (Polynomial.X : ℂ[X]) ^ m).rootMultiplicity z ≤ k - 1 := by
        calc ∑ m ∈ (Finset.Icc 1 k).erase 1, (1 - (Polynomial.X : ℂ[X]) ^ m).rootMultiplicity z
            ≤ ∑ _m ∈ (Finset.Icc 1 k).erase 1, 1 := Finset.sum_le_sum fun m hm ↦
              rootMultiplicity_one_sub_X_pow_le_one
                (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hm)).1 z
          _ = ((Finset.Icc 1 k).erase 1).card := by simp
          _ = k - 1 := by rw [Finset.card_erase_of_mem h1_mem, Nat.card_Icc]; omega
      rw [hD_map, rootMultiplicity_prod_one_sub_X_pow z k, ← Finset.add_sum_erase _ _ h1_mem,
        hm1_zero, zero_add] at hle
      omega
  have heq := (isEquivalent_coeff_of_dominant_pole_one_of_cleared_denom
    hk hD hD_unit hDF hRN hpole1 hpoles).2
  refine (heq.congr_left (Filter.Eventually.of_forall fun n ↦ PowerSeries.coeff_mk n _)).congr_right
    (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [hval, one_div_mul_eq_div, div_div]

end Papers.arxiv_2107_09149
