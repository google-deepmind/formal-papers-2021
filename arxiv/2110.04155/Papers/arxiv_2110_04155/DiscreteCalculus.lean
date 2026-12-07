module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Q. H. Liu, "Asynchronous finite differences
   in most probable distribution with finite numbers of particles", arXiv:2110.04155 (v2),
   https://arxiv.org/abs/2110.04155, DOI: https://doi.org/10.1016/j.aop.2022.168884. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Algebra.Polynomial.FiniteDifference

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Calculus of Variations with Synchronous and Asynchronous Differences

This module formalizes the discrete calculus of variations developed in Section II of Q. H. Liu,
"Asynchronous finite differences in most probable distribution with finite numbers of particles"
(`arXiv:2110.04155v2`), reusing Mathlib's forward finite-difference operator `fwdDiff` (`Δ_[h]`)
and `PaperLib`'s backward finite-difference operator `backwardDiff`.

## Main declarations

* `fwdDiffQuot`, `bwdDiffQuot`, `fwdDiffQuot2`, `bwdDiffQuot2`: first- and second-order forward
  and backward difference quotients on `ℝ → ℝ`, with unit-step specialization (`h = 1`).
* `IsDiscreteLinear`: the linear function class `L` where `fwdDiff h f = backwardDiff h f`,
  characterized via vanishing second-order differences `(fwdDiff h)^[2] f = 0` and
  `(backwardDiff h)^[2] f = 0`, as affine-linear maps `n ↦ n • a + b` on `ℤ → G`, and satisfied
  along every coordinate step by particle-number and energy constraints on `(Fin k → ℤ) → ℝ`.
* `pairDiffFF`, `pairDiffFB`, `pairDiffBF`, `pairDiffBB`, `pairDiff2FF`, `pairDiff2FB`,
  `pairDiff2BF`, `pairDiff2BB`: the four synchronous (`1f2f`, `1b2b`) and asynchronous (`1f2b`,
  `1b2f`) first- and second-order finite-difference operators for sums `f₁ + f₂`, together with
  their linear-perturbation / Lagrange-multiplier invariance laws under `IsDiscreteLinear`.
* `logFactorial`: the integer-indexed log-factorial `n ↦ Real.log (n.toNat !)` with exact first-
  and second-order forward and backward difference identities on nonnegative/positive integers.

## Source correspondence

* `main.tex` (Section II, `arXiv:2110.04155v2`):
  - Forward, backward, and second-order differences (`main.tex:145-172`): `fwdDiff_iter_two_apply`,
    `backwardDiff_iter_two_apply`.
  - Linear class `L` (`main.tex:172-179`): `IsDiscreteLinear`,
    `isDiscreteLinear_iff_fwdDiff_iter_two`, `isDiscreteLinear_iff_backwardDiff_iter_two`,
    `isDiscreteLinear_int_iff_affine`, `isDiscreteLinear_int_real_iff_affine`,
    `isDiscreteLinear_coord_affine`.
  - Four difference combinations (`1f2f`, `1f2b`, `1b2f`, `1b2b`, Eqs. `1-1`–`1-4` and
    `2-1`–`2-4`, `main.tex:181-218`): `pairDiffFF`, `pairDiffFB`, `pairDiffBF`, `pairDiffBB`,
    `pairDiff2FF`, `pairDiff2FB`, `pairDiff2BF`, `pairDiff2BB`.
  - Difference quotients (`main.tex:220-233`): `fwdDiffQuot`, `bwdDiffQuot`, `fwdDiffQuot2`,
    `bwdDiffQuot2`.
  - Discrete Lagrange functional & linear constraint invariance (Eqs. `Theorem`, `variation`,
    `T21`–`T24`, `main.tex:234-313, 390-393`): `pairDiffFF_add_left`, `pairDiffFB_add_left`,
    `pairDiffBF_add_linear_left`, `pairDiffBB_add_linear_left`, `pairDiffFF_add_right`,
    `pairDiffFB_add_linear_right`, `pairDiffBF_add_right`, `pairDiffBB_add_linear_right`,
    `pairDiff2FF_add_linear_left`, `pairDiff2FB_add_linear_left`,
    `pairDiff2BF_add_linear_left`, `pairDiff2BB_add_linear_left`, and right-summand analogs.

## Formalization Notes

None in this module; see `ErrataCounterexamples.lean` for the Eq. `Sol` evaluation-point
discrepancy between Section II and Section III.
-/

public section

namespace Papers.arxiv_2110_04155

open scoped fwdDiff

section SecondOrderOperators

variable {M G : Type*} [AddCommGroup M] [AddCommGroup G]

/-- Explicit expansion of the second-order forward difference `(fwdDiff h)^[2] f x`. -/
theorem fwdDiff_iter_two_apply (h : M) (f : M → G) (x : M) :
    (fwdDiff h)^[2] f x = f (x + h + h) - 2 • f (x + h) + f x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, fwdDiff, two_nsmul]
  abel

/-- Explicit expansion of the second-order backward difference `(backwardDiff h)^[2] f x`. -/
theorem backwardDiff_iter_two_apply (h : M) (f : M → G) (x : M) :
    (backwardDiff h)^[2] f x = f x - 2 • f (x - h) + f (x - h - h) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, backwardDiff_apply,
    two_nsmul]
  abel

/-- Explicit real-valued expansion of `(fwdDiff h)^[2] f x`. -/
theorem fwdDiff_iter_two_real_apply (h : M) (f : M → ℝ) (x : M) :
    (fwdDiff h)^[2] f x = f (x + h + h) - 2 * f (x + h) + f x := by
  rw [fwdDiff_iter_two_apply, nsmul_eq_mul]
  ring

/-- Explicit real-valued expansion of `(backwardDiff h)^[2] f x`. -/
theorem backwardDiff_iter_two_real_apply (h : M) (f : M → ℝ) (x : M) :
    (backwardDiff h)^[2] f x = f x - 2 * f (x - h) + f (x - h - h) := by
  rw [backwardDiff_iter_two_apply, nsmul_eq_mul]
  ring

end SecondOrderOperators

section DifferenceQuotients

/-- First-order forward difference quotient `(Δ_[h] f x) / h` on `ℝ → ℝ`. -/
noncomputable def fwdDiffQuot (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  fwdDiff h f x / h

/-- Unfolded definition of `fwdDiffQuot`. -/
theorem fwdDiffQuot_def (h : ℝ) (f : ℝ → ℝ) :
    fwdDiffQuot h f = fun x ↦ fwdDiff h f x / h := by
  rfl

/-- Evaluation of `fwdDiffQuot`. -/
@[simp, grind =]
theorem fwdDiffQuot_apply (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fwdDiffQuot h f x = (f (x + h) - f x) / h := by
  rfl

/-- First-order backward difference quotient `(backwardDiff h f x) / h` on `ℝ → ℝ`. -/
noncomputable def bwdDiffQuot (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  backwardDiff h f x / h

/-- Unfolded definition of `bwdDiffQuot`. -/
theorem bwdDiffQuot_def (h : ℝ) (f : ℝ → ℝ) :
    bwdDiffQuot h f = fun x ↦ backwardDiff h f x / h := by
  rfl

/-- Evaluation of `bwdDiffQuot`. -/
@[simp, grind =]
theorem bwdDiffQuot_apply (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    bwdDiffQuot h f x = (f x - f (x - h)) / h := by
  rfl

/-- Second-order forward difference quotient `((fwdDiff h)^[2] f x) / h ^ 2` on `ℝ → ℝ`. -/
noncomputable def fwdDiffQuot2 (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (fwdDiff h)^[2] f x / h ^ 2

/-- Unfolded definition of `fwdDiffQuot2`. -/
theorem fwdDiffQuot2_def (h : ℝ) (f : ℝ → ℝ) :
    fwdDiffQuot2 h f = fun x ↦ (fwdDiff h)^[2] f x / h ^ 2 := by
  rfl

/-- Evaluation of `fwdDiffQuot2`. -/
@[simp, grind =]
theorem fwdDiffQuot2_apply (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fwdDiffQuot2 h f x = (fwdDiff h)^[2] f x / h ^ 2 := by
  rfl

/-- Second-order backward difference quotient `((backwardDiff h)^[2] f x) / h ^ 2` on `ℝ → ℝ`. -/
noncomputable def bwdDiffQuot2 (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (backwardDiff h)^[2] f x / h ^ 2

/-- Unfolded definition of `bwdDiffQuot2`. -/
theorem bwdDiffQuot2_def (h : ℝ) (f : ℝ → ℝ) :
    bwdDiffQuot2 h f = fun x ↦ (backwardDiff h)^[2] f x / h ^ 2 := by
  rfl

/-- Evaluation of `bwdDiffQuot2`. -/
@[simp, grind =]
theorem bwdDiffQuot2_apply (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    bwdDiffQuot2 h f x = (backwardDiff h)^[2] f x / h ^ 2 := by
  rfl

/-- At unit lattice spacing `h = 1`, `fwdDiffQuot` equals `fwdDiff 1`. -/
theorem fwdDiffQuot_one (f : ℝ → ℝ) (x : ℝ) :
    fwdDiffQuot 1 f x = fwdDiff 1 f x := by
  simp [fwdDiff]

/-- At unit lattice spacing `h = 1`, `bwdDiffQuot` equals `backwardDiff 1`. -/
theorem bwdDiffQuot_one (f : ℝ → ℝ) (x : ℝ) :
    bwdDiffQuot 1 f x = backwardDiff 1 f x := by
  simp [backwardDiff_apply]

/-- At unit lattice spacing `h = 1`, `fwdDiffQuot2` equals `(fwdDiff 1)^[2]`. -/
theorem fwdDiffQuot2_one (f : ℝ → ℝ) (x : ℝ) :
    fwdDiffQuot2 1 f x = (fwdDiff 1)^[2] f x := by
  simp

/-- At unit lattice spacing `h = 1`, `bwdDiffQuot2` equals `(backwardDiff 1)^[2]`. -/
theorem bwdDiffQuot2_one (f : ℝ → ℝ) (x : ℝ) :
    bwdDiffQuot2 1 f x = (backwardDiff 1)^[2] f x := by
  simp

end DifferenceQuotients

section LinearClass

variable {M G : Type*} [AddCommGroup M] [AddCommGroup G]

/-- The class `L` of discrete-linear functions with respect to increment `h`: those functions
whose forward and backward finite differences agree everywhere. -/
def IsDiscreteLinear (h : M) (f : M → G) : Prop :=
  fwdDiff h f = backwardDiff h f

/-- Unfolded definition of `IsDiscreteLinear`. -/
theorem isDiscreteLinear_def (h : M) (f : M → G) :
    IsDiscreteLinear h f = (fwdDiff h f = backwardDiff h f) := by
  rfl

/-- Pointwise characterization of `IsDiscreteLinear`. -/
@[simp, grind =]
theorem isDiscreteLinear_iff {h : M} {f : M → G} :
    IsDiscreteLinear h f ↔ ∀ x : M, fwdDiff h f x = backwardDiff h f x := by
  simp only [isDiscreteLinear_def, funext_iff]

/-- A function belongs to the linear class `L` at step `h` iff its second-order forward
difference vanishes identically. -/
theorem isDiscreteLinear_iff_fwdDiff_iter_two (h : M) (f : M → G) :
    IsDiscreteLinear h f ↔ (fwdDiff h)^[2] f = 0 := by
  rw [isDiscreteLinear_iff, funext_iff]
  constructor
  · intro hf y
    have hxy := hf (y + h)
    rw [backwardDiff_eq_fwdDiff_sub, add_sub_cancel_right] at hxy
    rw [Function.iterate_succ_apply', Function.iterate_one, Pi.zero_apply, fwdDiff, hxy, sub_self]
  · intro hf x
    have hy := hf (x - h)
    rw [Function.iterate_succ_apply', Function.iterate_one, Pi.zero_apply, fwdDiff,
      sub_add_cancel, sub_eq_zero] at hy
    rw [backwardDiff_eq_fwdDiff_sub]
    exact hy

/-- A function belongs to the linear class `L` at step `h` iff its second-order backward
difference vanishes identically. -/
theorem isDiscreteLinear_iff_backwardDiff_iter_two (h : M) (f : M → G) :
    IsDiscreteLinear h f ↔ (backwardDiff h)^[2] f = 0 := by
  rw [isDiscreteLinear_iff_fwdDiff_iter_two, funext_iff, funext_iff]
  constructor
  · intro hf x
    rw [backwardDiff_iter_eq_fwdDiff_iter_sub]
    simpa using hf (x - 2 • h)
  · intro hf x
    have hx := hf (x + 2 • h)
    rw [backwardDiff_iter_eq_fwdDiff_iter_sub, add_sub_cancel_right] at hx
    simpa using hx

/-- Every constant function belongs to `IsDiscreteLinear h`. -/
theorem isDiscreteLinear_const (h : M) (c : G) :
    IsDiscreteLinear h (fun _ : M ↦ c) := by
  rw [isDiscreteLinear_iff]
  intro x
  simp [fwdDiff]

/-- `IsDiscreteLinear h` is closed under addition. -/
theorem isDiscreteLinear_add {h : M} {f g : M → G}
    (hf : IsDiscreteLinear h f) (hg : IsDiscreteLinear h g) :
    IsDiscreteLinear h (f + g) := by
  rw [isDiscreteLinear_iff_fwdDiff_iter_two] at hf hg ⊢
  rw [fwdDiff_iter_add, hf, hg, add_zero]

/-- `IsDiscreteLinear h` is closed under negation. -/
theorem isDiscreteLinear_neg {h : M} {f : M → G} (hf : IsDiscreteLinear h f) :
    IsDiscreteLinear h (-f) := by
  rw [isDiscreteLinear_iff_fwdDiff_iter_two] at hf ⊢
  rw [← neg_one_zsmul f, fwdDiff_iter_const_smul, hf, smul_zero]

/-- `IsDiscreteLinear h` is closed under subtraction. -/
theorem isDiscreteLinear_sub {h : M} {f g : M → G}
    (hf : IsDiscreteLinear h f) (hg : IsDiscreteLinear h g) :
    IsDiscreteLinear h (f - g) := by
  rw [sub_eq_add_neg]
  exact isDiscreteLinear_add hf (isDiscreteLinear_neg hg)

/-- `IsDiscreteLinear h` is closed under scalar multiplication. -/
theorem isDiscreteLinear_smul {R : Type*} [Ring R] [Module R G] {h : M} (r : R) {f : M → G}
    (hf : IsDiscreteLinear h f) :
    IsDiscreteLinear h (r • f) := by
  rw [isDiscreteLinear_iff_fwdDiff_iter_two] at hf ⊢
  rw [fwdDiff_iter_const_smul, hf, smul_zero]

/-- On `ℤ → G` with unit step `1`, `IsDiscreteLinear 1 f` holds iff `f` is affine-linear,
i.e., `f n = n • a + b` for some `a b : G`. -/
theorem isDiscreteLinear_int_iff_affine (f : ℤ → G) :
    IsDiscreteLinear (1 : ℤ) f ↔ ∃ a b : G, ∀ n : ℤ, f n = n • a + b := by
  constructor
  · intro hf
    rw [isDiscreteLinear_iff] at hf
    set a : G := fwdDiff (1 : ℤ) f 0
    have hconst : ∀ n : ℤ, fwdDiff (1 : ℤ) f n = a := by
      intro n
      induction n using Int.induction_on with
      | zero => rfl
      | succ k ih =>
        have hstep := hf (k + 1 : ℤ)
        rw [backwardDiff_eq_fwdDiff_sub, add_sub_cancel_right] at hstep
        exact hstep.trans ih
      | pred k ih =>
        have hstep := hf (-↑k : ℤ)
        rw [backwardDiff_eq_fwdDiff_sub, sub_eq_add_neg] at hstep
        exact hstep.symm.trans ih
    refine ⟨a, f 0, fun n ↦ ?_⟩
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hk : f ((k : ℤ) + 1) - f (k : ℤ) = a := by
        simpa [fwdDiff] using hconst (k : ℤ)
      calc
        f ((k : ℤ) + 1) = (f ((k : ℤ) + 1) - f (k : ℤ)) + f (k : ℤ) := by abel
        _ = a + ((k : ℤ) • a + f 0) := by rw [hk, ih]
        _ = ((k : ℤ) + 1) • a + f 0 := by rw [add_zsmul, one_zsmul]; abel
    | pred k ih =>
      have hk : f (-↑k : ℤ) - f (-↑k - 1 : ℤ) = a := by
        have h' := hconst (-↑k - 1 : ℤ)
        rw [fwdDiff] at h'
        simpa [sub_add_cancel] using h'
      calc
        f (-↑k - 1 : ℤ) = f (-↑k : ℤ) - a := by rw [← hk]; abel
        _ = ((-↑k : ℤ) • a + f 0) - a := by rw [ih]
        _ = (-↑k - 1 : ℤ) • a + f 0 := by rw [sub_zsmul, one_zsmul]; abel
  · rintro ⟨a, b, hab⟩
    rw [isDiscreteLinear_iff]
    intro x
    simp only [fwdDiff, backwardDiff_apply, hab]
    have h1 : (x + 1) • a + b - (x • a + b) = a := by
      rw [add_zsmul, one_zsmul]
      abel
    have h2 : x • a + b - ((x - 1) • a + b) = a := by
      rw [sub_zsmul, one_zsmul]
      abel
    exact h1.trans h2.symm

/-- On `ℤ → ℝ` with unit step `1`, `IsDiscreteLinear 1 f` holds iff `f` is affine-linear over `ℝ`:
`f n = a * n + b`. -/
theorem isDiscreteLinear_int_real_iff_affine (f : ℤ → ℝ) :
    IsDiscreteLinear (1 : ℤ) f ↔ ∃ a b : ℝ, ∀ n : ℤ, f n = a * (n : ℝ) + b := by
  rw [isDiscreteLinear_int_iff_affine]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b, fun n ↦ ?_⟩
    simpa [zsmul_eq_mul, mul_comm] using hab n
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b, fun n ↦ ?_⟩
    simpa [zsmul_eq_mul, mul_comm] using hab n

/-- On the `k`-dimensional integer lattice `(Fin k → ℤ) → ℝ`, every affine functional
`n ↦ ∑ i, a i * n i + b` belongs to `IsDiscreteLinear (Pi.single j 1)` along every coordinate
`j : Fin k`. In particular, particle-number and energy constraints belong to `L`. -/
theorem isDiscreteLinear_coord_affine {k : ℕ} (a : Fin k → ℝ) (b : ℝ) (j : Fin k) :
    IsDiscreteLinear (Pi.single j (1 : ℤ))
      (fun n : Fin k → ℤ ↦ ∑ i : Fin k, a i * (n i : ℝ) + b) := by
  rw [isDiscreteLinear_iff]
  intro n
  have hsingle :
      ∑ i : Fin k, a i * (((Pi.single j (1 : ℤ) : Fin k → ℤ) i : ℤ) : ℝ) = a j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  have hplus :
      (∑ i : Fin k, a i * (((n + (Pi.single j (1 : ℤ) : Fin k → ℤ)) i : ℤ) : ℝ) + b) -
        (∑ i : Fin k, a i * (n i : ℝ) + b) = a j := by
    have hsub :
        (∑ i : Fin k, a i * (((n + (Pi.single j (1 : ℤ) : Fin k → ℤ)) i : ℤ) : ℝ)) -
          ∑ i : Fin k, a i * (n i : ℝ) =
          ∑ i : Fin k, a i * (((Pi.single j (1 : ℤ) : Fin k → ℤ) i : ℤ) : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, Int.cast_add]
      ring
    linarith
  have hminus :
      (∑ i : Fin k, a i * (n i : ℝ) + b) -
        (∑ i : Fin k, a i * (((n - (Pi.single j (1 : ℤ) : Fin k → ℤ)) i : ℤ) : ℝ) + b) = a j := by
    have hsub :
        (∑ i : Fin k, a i * (n i : ℝ)) -
          ∑ i : Fin k, a i * (((n - (Pi.single j (1 : ℤ) : Fin k → ℤ)) i : ℤ) : ℝ) =
          ∑ i : Fin k, a i * (((Pi.single j (1 : ℤ) : Fin k → ℤ) i : ℤ) : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.sub_apply, Int.cast_sub]
      ring
    linarith
  simp only [fwdDiff, backwardDiff_apply]
  exact hplus.trans hminus.symm

end LinearClass

section FourDifferenceModes

variable {M G : Type*} [AddCommGroup M] [AddCommGroup G]

/-- Synchronous forward-forward first-order combination `1f2f`: `Δ_[h] f₁ + Δ_[h] f₂`. -/
def pairDiffFF (h : M) (f₁ f₂ : M → G) : M → G :=
  fwdDiff h f₁ + fwdDiff h f₂

/-- Unfolded definition of `pairDiffFF`. -/
theorem pairDiffFF_def (h : M) (f₁ f₂ : M → G) :
    pairDiffFF h f₁ f₂ = fwdDiff h f₁ + fwdDiff h f₂ := by
  rfl

/-- Evaluation of `pairDiffFF`. -/
@[simp, grind =]
theorem pairDiffFF_apply (h : M) (f₁ f₂ : M → G) (x : M) :
    pairDiffFF h f₁ f₂ x = fwdDiff h f₁ x + fwdDiff h f₂ x := by
  rfl

/-- Asynchronous forward-backward first-order combination `1f2b`:
`Δ_[h] f₁ + backwardDiff h f₂`. -/
def pairDiffFB (h : M) (f₁ f₂ : M → G) : M → G :=
  fwdDiff h f₁ + backwardDiff h f₂

/-- Unfolded definition of `pairDiffFB`. -/
theorem pairDiffFB_def (h : M) (f₁ f₂ : M → G) :
    pairDiffFB h f₁ f₂ = fwdDiff h f₁ + backwardDiff h f₂ := by
  rfl

/-- Evaluation of `pairDiffFB`. -/
@[simp, grind =]
theorem pairDiffFB_apply (h : M) (f₁ f₂ : M → G) (x : M) :
    pairDiffFB h f₁ f₂ x = fwdDiff h f₁ x + backwardDiff h f₂ x := by
  rfl

/-- Asynchronous backward-forward first-order combination `1b2f`:
`backwardDiff h f₁ + Δ_[h] f₂`. -/
def pairDiffBF (h : M) (f₁ f₂ : M → G) : M → G :=
  backwardDiff h f₁ + fwdDiff h f₂

/-- Unfolded definition of `pairDiffBF`. -/
theorem pairDiffBF_def (h : M) (f₁ f₂ : M → G) :
    pairDiffBF h f₁ f₂ = backwardDiff h f₁ + fwdDiff h f₂ := by
  rfl

/-- Evaluation of `pairDiffBF`. -/
@[simp, grind =]
theorem pairDiffBF_apply (h : M) (f₁ f₂ : M → G) (x : M) :
    pairDiffBF h f₁ f₂ x = backwardDiff h f₁ x + fwdDiff h f₂ x := by
  rfl

/-- Synchronous backward-backward first-order combination `1b2b`:
`backwardDiff h f₁ + backwardDiff h f₂`. -/
def pairDiffBB (h : M) (f₁ f₂ : M → G) : M → G :=
  backwardDiff h f₁ + backwardDiff h f₂

/-- Unfolded definition of `pairDiffBB`. -/
theorem pairDiffBB_def (h : M) (f₁ f₂ : M → G) :
    pairDiffBB h f₁ f₂ = backwardDiff h f₁ + backwardDiff h f₂ := by
  rfl

/-- Evaluation of `pairDiffBB`. -/
@[simp, grind =]
theorem pairDiffBB_apply (h : M) (f₁ f₂ : M → G) (x : M) :
    pairDiffBB h f₁ f₂ x = backwardDiff h f₁ x + backwardDiff h f₂ x := by
  rfl

/-- Synchronous second-order difference `1f2f`: `(fwdDiff h)^[2] f₁ + (fwdDiff h)^[2] f₂`. -/
def pairDiff2FF (h : M) (f₁ f₂ : M → G) : M → G :=
  (fwdDiff h)^[2] f₁ + (fwdDiff h)^[2] f₂

/-- Unfolded definition of `pairDiff2FF`. -/
theorem pairDiff2FF_def (h : M) (f₁ f₂ : M → G) :
    pairDiff2FF h f₁ f₂ = (fwdDiff h)^[2] f₁ + (fwdDiff h)^[2] f₂ := by
  rfl

/-- Evaluation of `pairDiff2FF`. -/
@[simp, grind =]
theorem pairDiff2FF_apply (h : M) (f₁ f₂ : M → G) (x : M) :
    pairDiff2FF h f₁ f₂ x = (fwdDiff h)^[2] f₁ x + (fwdDiff h)^[2] f₂ x := by
  rfl

/-- Asynchronous second-order difference `1f2b`:
`(fwdDiff h)^[2] f₁ + (backwardDiff h)^[2] f₂`. -/
def pairDiff2FB (h : M) (f₁ f₂ : M → G) : M → G :=
  (fwdDiff h)^[2] f₁ + (backwardDiff h)^[2] f₂

/-- Unfolded definition of `pairDiff2FB`. -/
theorem pairDiff2FB_def (h : M) (f₁ f₂ : M → G) :
    pairDiff2FB h f₁ f₂ = (fwdDiff h)^[2] f₁ + (backwardDiff h)^[2] f₂ := by
  rfl

/-- Evaluation of `pairDiff2FB`. -/
@[simp, grind =]
theorem pairDiff2FB_apply (h : M) (f₁ f₂ : M → G) (x : M) :
    pairDiff2FB h f₁ f₂ x = (fwdDiff h)^[2] f₁ x + (backwardDiff h)^[2] f₂ x := by
  rfl

/-- Asynchronous second-order difference `1b2f`:
`(backwardDiff h)^[2] f₁ + (fwdDiff h)^[2] f₂`. -/
def pairDiff2BF (h : M) (f₁ f₂ : M → G) : M → G :=
  (backwardDiff h)^[2] f₁ + (fwdDiff h)^[2] f₂

/-- Unfolded definition of `pairDiff2BF`. -/
theorem pairDiff2BF_def (h : M) (f₁ f₂ : M → G) :
    pairDiff2BF h f₁ f₂ = (backwardDiff h)^[2] f₁ + (fwdDiff h)^[2] f₂ := by
  rfl

/-- Evaluation of `pairDiff2BF`. -/
@[simp, grind =]
theorem pairDiff2BF_apply (h : M) (f₁ f₂ : M → G) (x : M) :
    pairDiff2BF h f₁ f₂ x = (backwardDiff h)^[2] f₁ x + (fwdDiff h)^[2] f₂ x := by
  rfl

/-- Synchronous second-order difference `1b2b`:
`(backwardDiff h)^[2] f₁ + (backwardDiff h)^[2] f₂`. -/
def pairDiff2BB (h : M) (f₁ f₂ : M → G) : M → G :=
  (backwardDiff h)^[2] f₁ + (backwardDiff h)^[2] f₂

/-- Unfolded definition of `pairDiff2BB`. -/
theorem pairDiff2BB_def (h : M) (f₁ f₂ : M → G) :
    pairDiff2BB h f₁ f₂ = (backwardDiff h)^[2] f₁ + (backwardDiff h)^[2] f₂ := by
  rfl

/-- Evaluation of `pairDiff2BB`. -/
@[simp, grind =]
theorem pairDiff2BB_apply (h : M) (f₁ f₂ : M → G) (x : M) :
    pairDiff2BB h f₁ f₂ x = (backwardDiff h)^[2] f₁ x + (backwardDiff h)^[2] f₂ x := by
  rfl

/-- Adding any function `g` to `f₁` shifts `pairDiffFF` by `fwdDiff h g`. -/
theorem pairDiffFF_add_left {h : M} {f₁ f₂ g : M → G} :
    pairDiffFF h (f₁ + g) f₂ = pairDiffFF h f₁ f₂ + fwdDiff h g := by
  ext x
  simp only [pairDiffFF_apply, Pi.add_apply, fwdDiff_add]
  abel

/-- Adding any function `g` to `f₁` shifts `pairDiffFB` by `fwdDiff h g`. -/
theorem pairDiffFB_add_left {h : M} {f₁ f₂ g : M → G} :
    pairDiffFB h (f₁ + g) f₂ = pairDiffFB h f₁ f₂ + fwdDiff h g := by
  ext x
  simp only [pairDiffFB_apply, Pi.add_apply, fwdDiff_add]
  abel

/-- Adding a linear-class function `l ∈ L` to `f₁` shifts `pairDiffBF` by `fwdDiff h l`. -/
theorem pairDiffBF_add_linear_left {h : M} {f₁ f₂ l : M → G} (hl : IsDiscreteLinear h l) :
    pairDiffBF h (f₁ + l) f₂ = pairDiffBF h f₁ f₂ + fwdDiff h l := by
  ext x
  rw [isDiscreteLinear_iff] at hl
  simp only [pairDiffBF_apply, Pi.add_apply, backwardDiff_add, hl x]
  abel

/-- Adding a linear-class function `l ∈ L` to `f₁` shifts `pairDiffBB` by `fwdDiff h l`. -/
theorem pairDiffBB_add_linear_left {h : M} {f₁ f₂ l : M → G} (hl : IsDiscreteLinear h l) :
    pairDiffBB h (f₁ + l) f₂ = pairDiffBB h f₁ f₂ + fwdDiff h l := by
  ext x
  rw [isDiscreteLinear_iff] at hl
  simp only [pairDiffBB_apply, Pi.add_apply, backwardDiff_add, hl x]
  abel

/-- Adding any function `g` to `f₂` shifts `pairDiffFF` by `fwdDiff h g`. -/
theorem pairDiffFF_add_right {h : M} {f₁ f₂ g : M → G} :
    pairDiffFF h f₁ (f₂ + g) = pairDiffFF h f₁ f₂ + fwdDiff h g := by
  ext x
  simp only [pairDiffFF_apply, Pi.add_apply, fwdDiff_add]
  abel

/-- Adding a linear-class function `l ∈ L` to `f₂` shifts `pairDiffFB` by `fwdDiff h l`. -/
theorem pairDiffFB_add_linear_right {h : M} {f₁ f₂ l : M → G} (hl : IsDiscreteLinear h l) :
    pairDiffFB h f₁ (f₂ + l) = pairDiffFB h f₁ f₂ + fwdDiff h l := by
  ext x
  rw [isDiscreteLinear_iff] at hl
  simp only [pairDiffFB_apply, Pi.add_apply, backwardDiff_add, hl x]
  abel

/-- Adding any function `g` to `f₂` shifts `pairDiffBF` by `fwdDiff h g`. -/
theorem pairDiffBF_add_right {h : M} {f₁ f₂ g : M → G} :
    pairDiffBF h f₁ (f₂ + g) = pairDiffBF h f₁ f₂ + fwdDiff h g := by
  ext x
  simp only [pairDiffBF_apply, Pi.add_apply, fwdDiff_add]
  abel

/-- Adding a linear-class function `l ∈ L` to `f₂` shifts `pairDiffBB` by `fwdDiff h l`. -/
theorem pairDiffBB_add_linear_right {h : M} {f₁ f₂ l : M → G} (hl : IsDiscreteLinear h l) :
    pairDiffBB h f₁ (f₂ + l) = pairDiffBB h f₁ f₂ + fwdDiff h l := by
  ext x
  rw [isDiscreteLinear_iff] at hl
  simp only [pairDiffBB_apply, Pi.add_apply, backwardDiff_add, hl x]
  abel

/-- Second-order difference `pairDiff2FF` is invariant under adding `l ∈ L` to `f₁`. -/
theorem pairDiff2FF_add_linear_left {h : M} {f₁ f₂ l : M → G} (hl : IsDiscreteLinear h l) :
    pairDiff2FF h (f₁ + l) f₂ = pairDiff2FF h f₁ f₂ := by
  rw [isDiscreteLinear_iff_fwdDiff_iter_two] at hl
  simp [pairDiff2FF_def, hl]

/-- Second-order difference `pairDiff2FB` is invariant under adding `l ∈ L` to `f₁`. -/
theorem pairDiff2FB_add_linear_left {h : M} {f₁ f₂ l : M → G} (hl : IsDiscreteLinear h l) :
    pairDiff2FB h (f₁ + l) f₂ = pairDiff2FB h f₁ f₂ := by
  rw [isDiscreteLinear_iff_fwdDiff_iter_two] at hl
  simp [pairDiff2FB_def, hl]

/-- Second-order difference `pairDiff2BF` is invariant under adding `l ∈ L` to `f₁`. -/
theorem pairDiff2BF_add_linear_left {h : M} {f₁ f₂ l : M → G} (hl : IsDiscreteLinear h l) :
    pairDiff2BF h (f₁ + l) f₂ = pairDiff2BF h f₁ f₂ := by
  rw [isDiscreteLinear_iff_backwardDiff_iter_two] at hl
  simp [pairDiff2BF_def, hl]

/-- Second-order difference `pairDiff2BB` is invariant under adding `l ∈ L` to `f₁`. -/
theorem pairDiff2BB_add_linear_left {h : M} {f₁ f₂ l : M → G} (hl : IsDiscreteLinear h l) :
    pairDiff2BB h (f₁ + l) f₂ = pairDiff2BB h f₁ f₂ := by
  rw [isDiscreteLinear_iff_backwardDiff_iter_two] at hl
  simp [pairDiff2BB_def, hl]

/-- Second-order difference `pairDiff2FF` is invariant under adding `l ∈ L` to `f₂`. -/
theorem pairDiff2FF_add_linear_right {h : M} {f₁ f₂ l : M → G} (hl : IsDiscreteLinear h l) :
    pairDiff2FF h f₁ (f₂ + l) = pairDiff2FF h f₁ f₂ := by
  rw [isDiscreteLinear_iff_fwdDiff_iter_two] at hl
  simp [pairDiff2FF_def, hl]

/-- Second-order difference `pairDiff2FB` is invariant under adding `l ∈ L` to `f₂`. -/
theorem pairDiff2FB_add_linear_right {h : M} {f₁ f₂ l : M → G} (hl : IsDiscreteLinear h l) :
    pairDiff2FB h f₁ (f₂ + l) = pairDiff2FB h f₁ f₂ := by
  rw [isDiscreteLinear_iff_backwardDiff_iter_two] at hl
  simp [pairDiff2FB_def, hl]

/-- Second-order difference `pairDiff2BF` is invariant under adding `l ∈ L` to `f₂`. -/
theorem pairDiff2BF_add_linear_right {h : M} {f₁ f₂ l : M → G} (hl : IsDiscreteLinear h l) :
    pairDiff2BF h f₁ (f₂ + l) = pairDiff2BF h f₁ f₂ := by
  rw [isDiscreteLinear_iff_fwdDiff_iter_two] at hl
  simp [pairDiff2BF_def, hl]

/-- Second-order difference `pairDiff2BB` is invariant under adding `l ∈ L` to `f₂`. -/
theorem pairDiff2BB_add_linear_right {h : M} {f₁ f₂ l : M → G} (hl : IsDiscreteLinear h l) :
    pairDiff2BB h f₁ (f₂ + l) = pairDiff2BB h f₁ f₂ := by
  rw [isDiscreteLinear_iff_backwardDiff_iter_two] at hl
  simp [pairDiff2BB_def, hl]

/-- When `l ∈ L`, absorbing `l` into `f₁` versus `f₂` yields the identical first-order
combination across all four modes (`1f2f`, `1f2b`, `1b2f`, `1b2b`). -/
theorem pairDiff_linear_absorb_comm {h : M} {f₁ f₂ l : M → G} (hl : IsDiscreteLinear h l) :
    pairDiffFF h (f₁ + l) f₂ = pairDiffFF h f₁ (f₂ + l) ∧
      pairDiffFB h (f₁ + l) f₂ = pairDiffFB h f₁ (f₂ + l) ∧
      pairDiffBF h (f₁ + l) f₂ = pairDiffBF h f₁ (f₂ + l) ∧
      pairDiffBB h (f₁ + l) f₂ = pairDiffBB h f₁ (f₂ + l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pairDiffFF_add_left, pairDiffFF_add_right]
  · rw [pairDiffFB_add_left, pairDiffFB_add_linear_right hl]
  · rw [pairDiffBF_add_linear_left hl, pairDiffBF_add_right]
  · rw [pairDiffBB_add_linear_left hl, pairDiffBB_add_linear_right hl]

end FourDifferenceModes

section LogFactorial

/-- Log-factorial function on integers `n ↦ Real.log (n.toNat !)`, guarded to `0 ≤ n` in
difference identities. -/
noncomputable def logFactorial (n : ℤ) : ℝ :=
  Real.log (n.toNat.factorial : ℝ)

/-- Unfolded definition of `logFactorial`. -/
theorem logFactorial_def (n : ℤ) :
    logFactorial n = Real.log (n.toNat.factorial : ℝ) := by
  rfl

/-- Evaluation of `logFactorial` at a nonnegative integer cast `n : ℕ`. -/
@[simp, grind =]
theorem logFactorial_natCast (n : ℕ) :
    logFactorial (n : ℤ) = Real.log (n.factorial : ℝ) := by
  simp [logFactorial_def]

/-- `logFactorial 0 = 0`. -/
@[simp]
theorem logFactorial_zero : logFactorial 0 = 0 := by
  simp [logFactorial_def]

/-- `logFactorial 1 = 0`. -/
@[simp]
theorem logFactorial_one : logFactorial 1 = 0 := by
  simp [logFactorial_def]

/-- First-order forward difference of `logFactorial`: `Δ_[1] logFactorial n = Real.log (n + 1)`
for `0 ≤ n`. -/
theorem fwdDiff_logFactorial {n : ℤ} (hn : 0 ≤ n) :
    fwdDiff (1 : ℤ) logFactorial n = Real.log ((n : ℝ) + 1) := by
  have h1 : (n + 1).toNat = n.toNat + 1 := by omega
  have hn_cast : ((n.toNat : ℤ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  have hpos : (n.toNat.factorial : ℝ) ≠ 0 := by positivity
  have hsucc_pos : ((n.toNat : ℝ) + 1) ≠ 0 := by positivity
  rw [fwdDiff, logFactorial_def, logFactorial_def, h1, Nat.factorial_succ]
  push_cast
  rw [Real.log_mul hsucc_pos hpos]
  simp only [Int.cast_natCast] at hn_cast
  rw [hn_cast]
  ring

/-- First-order backward difference of `logFactorial`:
`backwardDiff 1 logFactorial n = Real.log n` for `1 ≤ n`. -/
theorem backwardDiff_logFactorial {n : ℤ} (hn : 1 ≤ n) :
    backwardDiff (1 : ℤ) logFactorial n = Real.log (n : ℝ) := by
  rw [backwardDiff_eq_fwdDiff_sub, fwdDiff_logFactorial (by omega)]
  push_cast
  ring_nf

/-- Second-order forward difference of `logFactorial`:
`(fwdDiff 1)^[2] logFactorial n = Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1))` for `0 ≤ n`. -/
theorem fwdDiff_iter_two_logFactorial {n : ℤ} (hn : 0 ≤ n) :
    (fwdDiff (1 : ℤ))^[2] logFactorial n = Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, fwdDiff,
    fwdDiff_logFactorial (by omega), fwdDiff_logFactorial hn]
  have hn_real : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
  push_cast
  rw [Real.log_div (by linarith) h2]
  ring_nf

/-- Second-order backward difference of `logFactorial`:
`(backwardDiff 1)^[2] logFactorial n = Real.log ((n : ℝ) / ((n : ℝ) - 1))` for `2 ≤ n`. -/
theorem backwardDiff_iter_two_logFactorial {n : ℤ} (hn : 2 ≤ n) :
    (backwardDiff (1 : ℤ))^[2] logFactorial n = Real.log ((n : ℝ) / ((n : ℝ) - 1)) := by
  rw [backwardDiff_iter_eq_fwdDiff_iter_sub, two_nsmul,
    fwdDiff_iter_two_logFactorial (by omega)]
  push_cast
  have h1 : (n : ℝ) - 2 + 2 = (n : ℝ) := by ring
  have h2 : (n : ℝ) - 2 + 1 = (n : ℝ) - 1 := by ring
  rw [h1, h2]

/-- For `0 ≤ n`, `(fwdDiff 1)^[2] logFactorial n` is strictly positive (strict discrete convexity
of `logFactorial`). -/
theorem fwdDiff_iter_two_logFactorial_pos {n : ℤ} (hn : 0 ≤ n) :
    0 < (fwdDiff (1 : ℤ))^[2] logFactorial n := by
  rw [fwdDiff_iter_two_logFactorial hn]
  have hn_real : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine Real.log_pos ?_
  rw [one_lt_div (by linarith)]
  linarith

/-- For `2 ≤ n`, `(backwardDiff 1)^[2] logFactorial n` is strictly positive. -/
theorem backwardDiff_iter_two_logFactorial_pos {n : ℤ} (hn : 2 ≤ n) :
    0 < (backwardDiff (1 : ℤ))^[2] logFactorial n := by
  rw [backwardDiff_iter_two_logFactorial hn]
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine Real.log_pos ?_
  rw [one_lt_div (by linarith)]
  linarith

/-- Concrete non-vacuity witness showing `pairDiff2FB` on `(logFactorial, -logFactorial)` is
non-zero and separates from `pairDiff2FF` at `n = 2`. -/
theorem nonvacuity_discreteCalculus_pairDiff_separation :
    IsDiscreteLinear (1 : ℤ) (fun n : ℤ ↦ (3 : ℝ) * (n : ℝ) + 5) ∧
      pairDiffFB (1 : ℤ) logFactorial (-logFactorial) 2 = Real.log (3 / 2) ∧
      pairDiff2FB (1 : ℤ) logFactorial (-logFactorial) 2 =
        Real.log ((4 / 3) / (2 / 1)) ∧
      pairDiff2FF (1 : ℤ) logFactorial (-logFactorial) 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isDiscreteLinear_int_real_iff_affine _).mpr ⟨3, 5, fun _ ↦ rfl⟩
  · rw [pairDiffFB_apply, backwardDiff_neg, Pi.neg_apply,
      fwdDiff_logFactorial (by norm_num), backwardDiff_logFactorial (by norm_num)]
    norm_num
    rw [← sub_eq_add_neg, ← Real.log_div (by norm_num) (by norm_num)]
  · rw [pairDiff2FB_apply, backwardDiff_iter_neg, Pi.neg_apply,
      fwdDiff_iter_two_logFactorial (by norm_num),
      backwardDiff_iter_two_logFactorial (by norm_num)]
    norm_num
    rw [← sub_eq_add_neg, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  · rw [pairDiff2FF_apply, fwdDiff_iter_two_real_apply, fwdDiff_iter_two_real_apply]
    simp only [Pi.neg_apply]
    ring

end LogFactorial

end Papers.arxiv_2110_04155

end
