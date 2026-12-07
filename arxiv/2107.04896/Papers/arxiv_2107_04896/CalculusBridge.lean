module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai and Wei Huang, "Euclidean Algebras", arXiv:2107.04896v2 (v1, 2021-07-10),
https://arxiv.org/abs/2107.04896. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Coordinate Partial Derivatives and Second-Order Regularity

This module bridges coordinate partial derivatives on open sets in `EuclideanSpace ℝ (Fin n)` to
Fréchet differentiability, `ContDiffOn ℝ 1` and `ContDiffOn ℝ 2` regularity, Clairaut's theorem
on mixed partial derivatives, `Laplacian.laplacian`, and `InnerProductSpace.HarmonicOnNhd`,
supporting Section 6 of Xingde Dai and Wei Huang, *Euclidean Algebras* (`arXiv:2107.04896v2`).

## Main declarations

* `EuclideanAlgebra.partialDeriv`, `EuclideanAlgebra.HasPartialDerivAt`: coordinate partial
  derivatives along standard basis directions `EuclideanSpace.single j 1`.
* `EuclideanAlgebra.hasFDerivAt_of_continuousOn_partialDeriv`: continuous partial derivatives on
  an open set imply Fréchet differentiability with explicit differential.
* `EuclideanAlgebra.contDiffOn_one_of_partialDeriv`,
  `EuclideanAlgebra.contDiffOn_two_of_secondPartialDeriv`: `C¹` and `C²` regularity on open sets
  from existence and continuity of first and second coordinate partial derivatives.
* `EuclideanAlgebra.partialDeriv_comm_of_contDiffOn`: Clairaut symmetry of mixed second partial
  derivatives on open sets for `ContDiffOn ℝ 2` functions.
* `EuclideanAlgebra.laplacian_eq_sum_partialDeriv`: expression of `Laplacian.laplacian` as the
  sum of pure second coordinate partial derivatives.
* `EuclideanAlgebra.harmonicOnNhd_of_contDiffOn_sum_partialDeriv_eq_zero`: criterion for
  `InnerProductSpace.HarmonicOnNhd` from vanishing sum of pure second partial derivatives.

## Source correspondence

Supporting multivariable calculus infrastructure for Section 6 (`\label{ss:analytic}`) of
`main.tex` (`arXiv:2107.04896v2`); no direct standalone theorem
label.

-/

public section

open Filter Topology

namespace Papers.arxiv_2107_04896

namespace EuclideanAlgebra

section PartialDeriv

/-- The `j`-th coordinate partial derivative of `f : EuclideanSpace ℝ (Fin n) → F` at `x`,
defined as the one-dimensional derivative along `t ↦ x + t • EuclideanSpace.single j 1` at `0`. -/
noncomputable def partialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → F) (x : EuclideanSpace ℝ (Fin n)) : F :=
  deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1)) 0

/-- Predicate asserting that `f : EuclideanSpace ℝ (Fin n) → F` has `j`-th coordinate partial
derivative `v` at `x`. -/
def HasPartialDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → F) (v : F)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1)) v 0

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
  {j : Fin n} {f g : EuclideanSpace ℝ (Fin n) → F} {v w : F} {x : EuclideanSpace ℝ (Fin n)}

/-- Definitional unfolding of `partialDeriv`. -/
theorem partialDeriv_def (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j f x = deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1)) 0 := by rfl

/-- Definitional unfolding of `HasPartialDerivAt`. -/
theorem hasPartialDerivAt_def (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → F) (v : F)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasPartialDerivAt j f v x ↔
      HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1)) v 0 := by rfl

/-- If `f` has `j`-th partial derivative `v` at `x`, then `partialDeriv j f x = v`. -/
theorem HasPartialDerivAt.partialDeriv_eq (hf : HasPartialDerivAt j f v x) :
    partialDeriv j f x = v :=
  hf.deriv

/-- Uniqueness of the partial derivative value. -/
theorem HasPartialDerivAt.unique (h₁ : HasPartialDerivAt j f v x)
    (h₂ : HasPartialDerivAt j f w x) : v = w :=
  HasDerivAt.unique h₁ h₂

/-- A Fréchet derivative at `x` restricts to coordinate partial derivatives along every basis
direction. -/
theorem HasFDerivAt.hasPartialDerivAt {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    (hf : HasFDerivAt f f' x) (j : Fin n) :
    HasPartialDerivAt j f (f' (EuclideanSpace.single j 1)) x := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1)).const_add x
  have hfx : HasFDerivAt f f' (x + (0 : ℝ) • EuclideanSpace.single j 1) := by simpa using hf
  simpa [HasPartialDerivAt, Function.comp_def] using hfx.comp_hasDerivAt 0 hline

/-- A Fréchet derivative computes `partialDeriv j f x` by evaluation on `EuclideanSpace.single j 1`.
-/
theorem HasFDerivAt.partialDeriv_eq {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    (hf : HasFDerivAt f f' x) (j : Fin n) :
    partialDeriv j f x = f' (EuclideanSpace.single j 1) :=
  (HasFDerivAt.hasPartialDerivAt hf j).partialDeriv_eq

/-- Partial derivatives are invariant under equality on a neighborhood of `x`. -/
theorem HasPartialDerivAt.congr_of_eventuallyEq (hf : HasPartialDerivAt j f v x)
    (h : g =ᶠ[𝓝 x] f) : HasPartialDerivAt j g v x :=
  HasDerivAt.congr_of_eventuallyEq hf
    (h.comp_tendsto (Continuous.tendsto' (by fun_prop) 0 x (by simp)))

/-- `partialDeriv` is invariant under equality on a neighborhood of `x`. -/
theorem partialDeriv_congr_of_eventuallyEq (h : g =ᶠ[𝓝 x] f) :
    partialDeriv j g x = partialDeriv j f x :=
  (h.comp_tendsto (Continuous.tendsto' (by fun_prop) 0 x (by simp))).deriv_eq

@[simp]
theorem hasPartialDerivAt_const (j : Fin n) (c : F) (x : EuclideanSpace ℝ (Fin n)) :
    HasPartialDerivAt j (fun _ ↦ c) 0 x :=
  hasDerivAt_const 0 c

@[simp]
theorem hasPartialDerivAt_zero (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasPartialDerivAt j (0 : EuclideanSpace ℝ (Fin n) → F) 0 x :=
  hasDerivAt_const 0 (0 : F)

@[simp]
theorem partialDeriv_const (j : Fin n) (c : F) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (fun _ ↦ c) x = 0 :=
  deriv_const 0 c

@[simp]
theorem partialDeriv_zero (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (0 : EuclideanSpace ℝ (Fin n) → F) x = 0 :=
  deriv_const 0 (0 : F)

/-- Linearity of `HasPartialDerivAt` under pointwise addition. -/
@[to_fun]
theorem HasPartialDerivAt.add (hf : HasPartialDerivAt j f v x)
    (hg : HasPartialDerivAt j g w x) : HasPartialDerivAt j (f + g) (v + w) x :=
  HasDerivAt.fun_add hf hg

/-- Linearity of `HasPartialDerivAt` under pointwise subtraction. -/
@[to_fun]
theorem HasPartialDerivAt.sub (hf : HasPartialDerivAt j f v x)
    (hg : HasPartialDerivAt j g w x) : HasPartialDerivAt j (f - g) (v - w) x :=
  HasDerivAt.fun_sub hf hg

/-- Linearity of `HasPartialDerivAt` under pointwise negation. -/
@[to_fun]
theorem HasPartialDerivAt.neg (hf : HasPartialDerivAt j f v x) :
    HasPartialDerivAt j (-f) (-v) x :=
  HasDerivAt.fun_neg hf

/-- Linearity of `HasPartialDerivAt` under constant scalar multiplication. -/
@[to_fun]
theorem HasPartialDerivAt.const_smul (c : ℝ) (hf : HasPartialDerivAt j f v x) :
    HasPartialDerivAt j (c • f) (c • v) x :=
  HasDerivAt.fun_const_smul c hf

/-- Additivity of `partialDeriv` for functions with partial derivatives at `x`. -/
theorem partialDeriv_add (hf : HasPartialDerivAt j f v x)
    (hg : HasPartialDerivAt j g w x) :
    partialDeriv j (f + g) x = partialDeriv j f x + partialDeriv j g x := by
  rw [(hf.add hg).partialDeriv_eq, hf.partialDeriv_eq, hg.partialDeriv_eq]

/-- Additivity of `partialDeriv` for pointwise sums of functions with partial derivatives at `x`.
-/
theorem partialDeriv_fun_add (hf : HasPartialDerivAt j f v x)
    (hg : HasPartialDerivAt j g w x) :
    partialDeriv j (fun y ↦ f y + g y) x = partialDeriv j f x + partialDeriv j g x :=
  partialDeriv_add hf hg

/-- Subtraction rule for `partialDeriv` for functions with partial derivatives at `x`. -/
theorem partialDeriv_sub (hf : HasPartialDerivAt j f v x)
    (hg : HasPartialDerivAt j g w x) :
    partialDeriv j (f - g) x = partialDeriv j f x - partialDeriv j g x := by
  rw [(hf.sub hg).partialDeriv_eq, hf.partialDeriv_eq, hg.partialDeriv_eq]

/-- Subtraction rule for `partialDeriv` for pointwise differences. -/
theorem partialDeriv_fun_sub (hf : HasPartialDerivAt j f v x)
    (hg : HasPartialDerivAt j g w x) :
    partialDeriv j (fun y ↦ f y - g y) x = partialDeriv j f x - partialDeriv j g x :=
  partialDeriv_sub hf hg

@[simp]
theorem partialDeriv_neg (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (-f) x = -partialDeriv j f x :=
  deriv.fun_neg

@[simp]
theorem partialDeriv_fun_neg (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (fun y ↦ -f y) x = -partialDeriv j f x :=
  deriv.fun_neg

@[simp]
theorem partialDeriv_const_smul (c : ℝ) (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (c • f) x = c • partialDeriv j f x :=
  deriv_fun_const_smul_field c _

@[simp]
theorem partialDeriv_fun_const_smul (c : ℝ) (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (fun y ↦ c • f y) x = c • partialDeriv j f x :=
  deriv_fun_const_smul_field c _

end PartialDeriv

section Regularity

private lemma norm_prefixStep_le {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) (k : ℕ) (hk : k < n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖WithLp.toLp 2 (fun j : Fin n ↦ if (j : ℕ) < k then h j else 0) +
        (t * h ⟨k, hk⟩) • EuclideanSpace.single ⟨k, hk⟩ 1‖ ≤ ‖h‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hsq_t : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hik : (i : ℕ) < k
  · have hne : i ≠ ⟨k, hk⟩ := fun hEq ↦ hik.ne (congrArg Fin.val hEq)
    simp [hik, hne]
  · by_cases heq : i = ⟨k, hk⟩
    · subst heq
      simp only [lt_self_iff_false, ↓reduceIte, zero_add, Real.norm_eq_abs, sq_abs, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) hsq_t
    · simp only [hik, heq, ↓reduceIte, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Real.norm_eq_abs, sq_abs]
      positivity

/-- If all coordinate partial derivatives of `f : EuclideanSpace ℝ (Fin n) → ℝ` exist and are
continuous on an open set `Ω`, then `f` is Fréchet differentiable at every `x ∈ Ω` with derivative
`∑ j, g j x • EuclideanSpace.proj (𝕜 := ℝ) j`. -/
theorem hasFDerivAt_of_continuousOn_partialDeriv {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ j, ∀ x ∈ Ω, HasPartialDerivAt j f (g j x) x)
    (hg : ∀ j, ContinuousOn (g j) Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    HasFDerivAt f (∑ j : Fin n, g j x • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set ε : ℝ := c / (n + 1 : ℝ)
  have hε : 0 < ε := div_pos hc (by positivity)
  have hg_nhds : ∀ j : Fin n, ∀ᶠ y in 𝓝 x, ‖g j y - g j x‖ ≤ ε := fun j ↦ by
    have hcont : ContinuousAt (g j) x := (hg j).continuousAt (hΩ.mem_nhds hx)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hcont.tendsto.eventually
      (Metric.closedBall_mem_nhds (g j x) hε)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hΩ.mem_nhds hx) (Filter.eventually_all.2 hg_nhds))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  let p : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ WithLp.toLp 2 (fun j : Fin n ↦ if (j : ℕ) < k then h j else 0)
  have hp0 : p 0 = 0 := by ext j; simp [p]
  have hpn : p n = h := by ext j; simp [p, j.isLt]
  have hstep : ∀ k : Fin n,
      ‖(f (x + p (k + 1)) - f (x + p k)) - g k x * h k‖ ≤ ε * ‖h‖ := by
    intro k
    let j : Fin n := k
    let φ : ℝ → ℝ := fun t ↦
      f (x + p k + (t * h j) • EuclideanSpace.single j 1) - t * (g j x * h j)
    have hp_succ : p (k + 1) = p k + (1 * h j) • EuclideanSpace.single j 1 := by
      ext i
      simp only [p, one_mul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hi : i = j
      · subst hi
        simp [j]
      · have hne : (i : ℕ) ≠ (k : ℕ) := fun hval ↦ hi (Fin.ext hval)
        have hlt : ((i : ℕ) < (k : ℕ) + 1) ↔ ((i : ℕ) < (k : ℕ)) := by omega
        simp [hi, hlt]
    have hφ0 : φ 0 = f (x + p k) := by simp [φ]
    have hφ1 : φ 1 = f (x + p (k + 1)) - g j x * h j := by
      simp [φ, hp_succ, add_assoc]
    have hy_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        x + p k + (t * h j) • EuclideanSpace.single j 1 ∈ Metric.ball x δ := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
      exact (norm_prefixStep_le h k k.isLt ht).trans_lt hh
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt φ
          ((g j (x + p k + (t * h j) • EuclideanSpace.single j 1) - g j x) * h j)
          (Set.Icc (0 : ℝ) 1) t := by
      intro t ht
      set y : EuclideanSpace ℝ (Fin n) := x + p k + (t * h j) • EuclideanSpace.single j 1
      have hyΩ : y ∈ Ω := (hδ (hy_ball t ht)).1
      have hpart : HasDerivAt (fun u : ℝ ↦ f (y + u • EuclideanSpace.single j 1)) (g j y) 0 :=
        (hasPartialDerivAt_def j f (g j y) y).mp (hf j y hyΩ)
      have hlin : HasDerivAt (fun s : ℝ ↦ (s - t) * h j) (h j) t := by
        simpa using ((hasDerivAt_id t).sub_const t).mul_const (h j)
      have hcomp : HasDerivAt
          (fun s : ℝ ↦ f (x + p k + (s * h j) • EuclideanSpace.single j 1)) (g j y * h j) t := by
        have hfun : (fun s : ℝ ↦ f (x + p k + (s * h j) • EuclideanSpace.single j 1)) =
            (fun u : ℝ ↦ f (y + u • EuclideanSpace.single j 1)) ∘ (fun s : ℝ ↦ (s - t) * h j) := by
          ext s
          simp only [Function.comp_apply, y]
          congr 1
          module
        rw [hfun]
        exact hpart.comp_of_eq t hlin (by simp)
      have hφ_deriv : HasDerivAt φ (g j y * h j - g j x * h j) t :=
        hcomp.sub (by simpa using (hasDerivAt_id t).mul_const (g j x * h j))
      rw [← sub_mul] at hφ_deriv
      exact hφ_deriv.hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(g j (x + p k + (t * h j) • EuclideanSpace.single j 1) - g j x) * h j‖ ≤ ε * ‖h‖ := by
      intro t ht
      have hg_le : ‖g j (x + p k + (t * h j) • EuclideanSpace.single j 1) - g j x‖ ≤ ε :=
        (hδ (hy_ball t ht)).2 j
      have hj_le : ‖h j‖ ≤ ‖h‖ := PiLp.norm_apply_le h j
      rw [norm_mul]
      exact mul_le_mul hg_le hj_le (norm_nonneg _) hε.le
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
    rw [hφ1, hφ0, sub_right_comm] at hmvt
    simpa [Real.norm_of_nonneg zero_le_one] using hmvt
  have hsum_eq : f (x + h) - f x - (∑ j : Fin n, g j x • EuclideanSpace.proj (𝕜 := ℝ) j) h =
      ∑ k : Fin n, ((f (x + p (k + 1)) - f (x + p k)) - g k x * h k) := by
    rw [Finset.sum_sub_distrib]
    have htel : ∑ k : Fin n, (f (x + p (k + 1)) - f (x + p k)) = f (x + h) - f x := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (x + p (k + 1)) - f (x + p k)) n,
        Finset.sum_range_sub (fun k ↦ f (x + p k)) n, hpn, hp0, add_zero]
    rw [htel]
    simp [smul_eq_mul]
  rw [hsum_eq]
  calc ‖∑ k : Fin n, ((f (x + p (k + 1)) - f (x + p k)) - g k x * h k)‖
      ≤ ∑ k : Fin n, ‖(f (x + p (k + 1)) - f (x + p k)) - g k x * h k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, ε * ‖h‖ := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = (n : ℝ) * (c / (n + 1 : ℝ)) * ‖h‖ := by simp [ε, mul_assoc]
    _ ≤ c * ‖h‖ := by
      gcongr
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hc.le]

/-- If all coordinate partial derivatives of `f : EuclideanSpace ℝ (Fin n) → ℝ` exist and are
continuous on an open set `Ω`, then `f` is `C¹` on `Ω`. -/
theorem contDiffOn_one_of_partialDeriv {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ j, ∀ x ∈ Ω, HasPartialDerivAt j f (g j x) x)
    (hg : ∀ j, ContinuousOn (g j) Ω) :
    ContDiffOn ℝ 1 f Ω := by
  have hfd : ∀ x ∈ Ω, HasFDerivAt f (∑ j : Fin n, g j x • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    fun x hx ↦ hasFDerivAt_of_continuousOn_partialDeriv hΩ hf hg hx
  have hdiff : DifferentiableOn ℝ f Ω :=
    fun x hx ↦ (hfd x hx).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn (fderiv ℝ f) Ω :=
    (continuousOn_finsetSum Finset.univ fun j _ ↦ (hg j).smul continuousOn_const).congr
      fun x hx ↦ (hfd x hx).fderiv
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨hdiff, fun h0 ↦ absurd h0 (by simp), contDiffOn_zero.mpr hcont⟩

/-- If `f : EuclideanSpace ℝ (Fin n) → ℝ` has all first partial derivatives on an open set `Ω` and
all second partial derivatives exist and are continuous on `Ω`, then `f` is `C²` on `Ω`. -/
theorem contDiffOn_two_of_secondPartialDeriv {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : ∀ j, ∀ x ∈ Ω, HasPartialDerivAt j f (partialDeriv j f x) x)
    (hf₂ : ∀ i j, ∀ x ∈ Ω,
      HasPartialDerivAt i (partialDeriv j f) (partialDeriv i (partialDeriv j f) x) x)
    (hc₂ : ∀ i j, ContinuousOn (partialDeriv i (partialDeriv j f)) Ω) :
    ContDiffOn ℝ 2 f Ω := by
  have hc1_part : ∀ j, ContDiffOn ℝ 1 (partialDeriv j f) Ω := fun j ↦
    contDiffOn_one_of_partialDeriv hΩ (fun i x hx ↦ hf₂ i j x hx) (fun i ↦ hc₂ i j)
  have hfd : ∀ x ∈ Ω,
      HasFDerivAt f (∑ j : Fin n, partialDeriv j f x • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    fun x hx ↦ hasFDerivAt_of_continuousOn_partialDeriv hΩ hf₁
      (fun j ↦ (hc1_part j).continuousOn) hx
  have hdiff : DifferentiableOn ℝ f Ω :=
    fun x hx ↦ (hfd x hx).differentiableAt.differentiableWithinAt
  have hc1_fderiv : ContDiffOn ℝ 1 (fderiv ℝ f) Ω :=
    (ContDiffOn.sum fun j _ ↦
      (hc1_part j).smul_const (EuclideanSpace.proj (𝕜 := ℝ) j)).congr
      fun x hx ↦ (hfd x hx).fderiv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨hdiff, fun h1 ↦ absurd h1 (by simp), hc1_fderiv⟩

end Regularity

section SecondOrder

private theorem partialDeriv_partialDeriv_eq_fderiv_fderiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → F}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (i j : Fin n) :
    partialDeriv i (partialDeriv j f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hev : partialDeriv j f =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact HasFDerivAt.partialDeriv_eq
      ((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt two_ne_zero).hasFDerivAt j
  rw [partialDeriv_congr_of_eventuallyEq hev]
  have hd2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have happly := hd2.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j 1) x)
  simpa using HasFDerivAt.partialDeriv_eq happly i

/-- **Clairaut's theorem**: mixed second partial derivatives of a `C²` function on an open set
in `EuclideanSpace ℝ (Fin n)` commute. -/
theorem partialDeriv_comm_of_contDiffOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → F}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (i j : Fin n) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  rw [partialDeriv_partialDeriv_eq_fderiv_fderiv hΩ hf hx i j,
    partialDeriv_partialDeriv_eq_fderiv_fderiv hΩ hf hx j i]
  exact (hf.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by simp) _ _

/-- On an open set `Ω ⊆ EuclideanSpace ℝ (Fin n)`, the Laplacian of a `C²` function at `x ∈ Ω`
equals the sum of its pure second coordinate partial derivatives. -/
theorem laplacian_eq_sum_partialDeriv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → F}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    Laplacian.laplacian f x = ∑ i : Fin n, partialDeriv i (partialDeriv i f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    partialDeriv_partialDeriv_eq_fderiv_fderiv hΩ hf hx i i]
  simp

/-- A `C²` function on an open set `Ω ⊆ EuclideanSpace ℝ (Fin n)` whose sum of pure second
coordinate partial derivatives vanishes on `Ω` is harmonic on a neighborhood of `Ω`. -/
theorem harmonicOnNhd_of_contDiffOn_sum_partialDeriv_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → F}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hsum : ∀ x ∈ Ω, ∑ i : Fin n, partialDeriv i (partialDeriv i f) x = 0) :
    InnerProductSpace.HarmonicOnNhd f Ω := by
  intro x hx
  refine ⟨hf.contDiffAt (hΩ.mem_nhds hx), ?_⟩
  filter_upwards [hΩ.mem_nhds hx] with y hy
  rw [laplacian_eq_sum_partialDeriv hΩ hf hy, hsum y hy]
  rfl

end SecondOrder

end EuclideanAlgebra

end Papers.arxiv_2107_04896
