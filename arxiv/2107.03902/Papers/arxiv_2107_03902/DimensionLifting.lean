module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yating Niu, "Liouville type theorem of
   integral equation with anisotropic struture", arXiv:2107.03902,
   https://arxiv.org/abs/2107.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03902.Defs
public import Papers.arxiv_2107_03902.MovingPlanes
public import Papers.arxiv_2107_03902.HarmonicKernel1D
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Dimension Lifting $(n, b) \to (n + 1, b - 1)$ for Anisotropic Integral Equations

This module formalizes the cylindrical lifting construction
$$\bar{u}(x', x_n, x_{n+1}) = u\!\left(x', \sqrt{x_n^2 + x_{n+1}^2}\right)$$
from Section 3 (equation (3.4), `\eqref{s14}`) and Section 4 (equations (4.8)–(4.9)) of
Yating Niu, *Liouville type theorem of integral equation with anisotropic structure*
(`arXiv:2107.03902v2`), proving under standard Lean axioms that lifting a positive solution of the
$n$-dimensional anisotropic integral equation (or system) with parameter $b > 1$ yields a positive
solution of the $(n + 1)$-dimensional anisotropic integral equation (or system) with parameter
$b - 1$.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {n : ℕ}

/-! ### Part 1: Cylindrical Projection and Lifting -/

/-- Cylindrical projection
$\pi(X) = (X_1, \dots, X_{n-1}, \sqrt{X_n^2 + X_{n+1}^2}) \in \overline{\mathbb{R}^n_+}$
from $\mathbb{R}^{n+1}$ to $\overline{\mathbb{R}^n_+}$. -/
noncomputable def projectFromNextDim [NeZero n] (X : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
    if i ≠ lastIdx n then X i.castSucc
    else Real.sqrt (X (lastIdx n).castSucc ^ 2 + X (lastIdx (n + 1)) ^ 2)

theorem projectFromNextDim_def [NeZero n] (X : EuclideanSpace ℝ (Fin (n + 1))) :
    projectFromNextDim X =
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
        if i ≠ lastIdx n then X i.castSucc
        else Real.sqrt (X (lastIdx n).castSucc ^ 2 + X (lastIdx (n + 1)) ^ 2) := by rfl

@[simp]
theorem projectFromNextDim_lastIdx [NeZero n] (X : EuclideanSpace ℝ (Fin (n + 1))) :
    projectFromNextDim X (lastIdx n) =
      Real.sqrt (X (lastIdx n).castSucc ^ 2 + X (lastIdx (n + 1)) ^ 2) := by
  change (if lastIdx n ≠ lastIdx n then X (lastIdx n).castSucc
    else Real.sqrt (X (lastIdx n).castSucc ^ 2 + X (lastIdx (n + 1)) ^ 2)) = _
  simp

@[simp]
theorem projectFromNextDim_apply_ne [NeZero n] (X : EuclideanSpace ℝ (Fin (n + 1)))
    {i : Fin n} (hi : i ≠ lastIdx n) :
    projectFromNextDim X i = X i.castSucc := by
  change (if i ≠ lastIdx n then X i.castSucc
    else Real.sqrt (X (lastIdx n).castSucc ^ 2 + X (lastIdx (n + 1)) ^ 2)) = _
  simp [hi]

theorem projectFromNextDim_mem_closedUpperHalfSpace [NeZero n]
    (X : EuclideanSpace ℝ (Fin (n + 1))) :
    projectFromNextDim X ∈ closedUpperHalfSpace n := by
  rw [mem_closedUpperHalfSpace_iff, projectFromNextDim_lastIdx]
  exact Real.sqrt_nonneg _

theorem projectFromNextDim_mem_upperHalfSpace [NeZero n]
    {X : EuclideanSpace ℝ (Fin (n + 1))} (hX : X ∈ upperHalfSpace (n + 1)) :
    projectFromNextDim X ∈ upperHalfSpace n := by
  rw [mem_upperHalfSpace_iff] at hX ⊢
  rw [projectFromNextDim_lastIdx]
  exact Real.sqrt_pos.mpr (by positivity)

theorem norm_projectFromNextDim [NeZero n] (X : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖projectFromNextDim X‖ = ‖X‖ := by
  have hsq : ‖projectFromNextDim X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (lastIdx n)), Fin.sum_univ_castSucc,
      ← Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin n ↦ ‖X i.castSucc‖ ^ 2)
        (Finset.mem_univ (lastIdx n))]
    have hlast_eq : Fin.last n = lastIdx (n + 1) := by ext; simp [val_lastIdx]
    have hsum_eq :
        ∑ i ∈ Finset.univ.erase (lastIdx n), ‖projectFromNextDim X i‖ ^ 2 =
        ∑ i ∈ Finset.univ.erase (lastIdx n), ‖X i.castSucc‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [projectFromNextDim_apply_ne X (Finset.mem_erase.mp hi).1]
    rw [hsum_eq, hlast_eq, projectFromNextDim_lastIdx, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (projectFromNextDim X), norm_nonneg X]

theorem continuous_projectFromNextDim [NeZero n] :
    Continuous (projectFromNextDim (n := n)) := by
  have hpi : Continuous (fun X : EuclideanSpace ℝ (Fin (n + 1)) ↦
      fun i : Fin n ↦
        if i ≠ lastIdx n then X i.castSucc
        else Real.sqrt (X (lastIdx n).castSucc ^ 2 + X (lastIdx (n + 1)) ^ 2)) := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = lastIdx n
    · subst hi
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      exact Real.continuous_sqrt.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n).castSucc).continuous.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (lastIdx (n + 1))).continuous.pow 2))
    · simp only [ne_eq, hi, not_false_eq_true, ↓reduceIte]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp hpi

/-- Cylindrical lift $\bar{u}(x', x_n, x_{n+1}) = u(x', \sqrt{x_n^2 + x_{n+1}^2})$ from
equation (3.4) (`\eqref{s14}`). -/
noncomputable def liftToNextDim [NeZero n] (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  u (projectFromNextDim X)

theorem liftToNextDim_def [NeZero n] (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : EuclideanSpace ℝ (Fin (n + 1))) :
    liftToNextDim u X = u (projectFromNextDim X) := by rfl

@[simp]
theorem liftToNextDim_apply [NeZero n] (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : EuclideanSpace ℝ (Fin (n + 1))) :
    liftToNextDim u X = u (projectFromNextDim X) := by rfl

theorem liftToNextDim_even_penultimate [NeZero n] (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : EuclideanSpace ℝ (Fin (n + 1))) :
    liftToNextDim u ((WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm fun i ↦
      if i = (lastIdx n).castSucc then -X i else X i) = liftToNextDim u X := by
  rw [liftToNextDim_apply, liftToNextDim_apply]
  congr 1; ext i
  by_cases hi : i = lastIdx n
  · subst hi
    have hne : lastIdx (n + 1) ≠ (lastIdx n).castSucc := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [val_lastIdx, Fin.val_castSucc] at hv
      have := NeZero.pos n; omega
    simp [projectFromNextDim_lastIdx, hne]
  · have hne : i.castSucc ≠ (lastIdx n).castSucc := fun h ↦ hi (Fin.castSucc_inj.mp h)
    rw [projectFromNextDim_apply_ne _ hi, projectFromNextDim_apply_ne _ hi]
    change (if i.castSucc = (lastIdx n).castSucc then -X i.castSucc else X i.castSucc) = _
    simp [hne]

theorem projectFromNextDim_lastIdx_of_boundary [NeZero n]
    {X : EuclideanSpace ℝ (Fin (n + 1))} (hX : X (lastIdx (n + 1)) = 0) :
    projectFromNextDim X (lastIdx n) = |X (lastIdx n).castSucc| := by
  rw [projectFromNextDim_lastIdx, hX]
  simp [Real.sqrt_sq_eq_abs]

theorem liftToNextDim_on_boundary [NeZero n] (u : EuclideanSpace ℝ (Fin n) → ℝ)
    {X : EuclideanSpace ℝ (Fin (n + 1))} (hX : X (lastIdx (n + 1)) = 0) :
    liftToNextDim u X =
      u (joinLast n (dropLastCoord n (projectFromNextDim X)) |X (lastIdx n).castSucc|) := by
  rw [liftToNextDim_apply, ← projectFromNextDim_lastIdx_of_boundary hX, joinLast_dropLastCoord]

/-! ### Part 2: Coordinate Splitting `joinLast2` and Pointwise Kernel Lifting Identity -/

/-- Combine $y' \in \mathbb{R}^{n-1}$ and the last two coordinates $(a, c) \in \mathbb{R}^2$ into
$Y = (y', a, c) \in \mathbb{R}^{n+1}$. -/
noncomputable def joinLast2 (n : ℕ)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (a c : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  joinLast (n + 1) (joinLast n y' a) c

theorem joinLast2_def (n : ℕ)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (a c : ℝ) :
    joinLast2 n y' a c = joinLast (n + 1) (joinLast n y' a) c := by rfl

@[simp]
theorem joinLast2_lastIdx (n : ℕ)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (a c : ℝ) :
    joinLast2 n y' a c (lastIdx (n + 1)) = c := by
  rw [joinLast2_def, joinLast_lastIdx]

@[simp]
theorem joinLast2_penultimate (n : ℕ) [NeZero n]
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (a c : ℝ) :
    joinLast2 n y' a c (lastIdx n).castSucc = a := by
  rw [joinLast2_def]
  have hlt : ((lastIdx n).castSucc).val < (n + 1) - 1 := by
    simp only [Fin.val_castSucc, val_lastIdx]; have := NeZero.pos n; omega
  rw [joinLast_of_lt (n + 1) _ _ hlt]
  have heq : (⟨((lastIdx n).castSucc).val, hlt⟩ : Fin n) = lastIdx n := by
    ext; simp [val_lastIdx]
  rw [heq, joinLast_lastIdx]

@[simp]
theorem joinLast2_of_lt (n : ℕ)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (a c : ℝ)
    {i : Fin (n + 1)} (hi : i.val < n - 1) :
    joinLast2 n y' a c i = y' ⟨i.val, hi⟩ := by
  rw [joinLast2_def, joinLast_of_lt (n + 1) _ _ (by omega : i.val < (n + 1) - 1),
    joinLast_of_lt n _ _ hi]

theorem projectFromNextDim_joinLast2_polar [NeZero n]
    (y' : EuclideanSpace ℝ (Fin (n - 1))) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    projectFromNextDim (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) =
      joinLast n y' r := by
  ext i
  by_cases hi : i = lastIdx n
  · subst hi
    rw [projectFromNextDim_lastIdx, joinLast2_penultimate, joinLast2_lastIdx, joinLast_lastIdx]
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [hsq, Real.sqrt_sq hr]
  · have hlt : i.val < n - 1 := by
      have h1 := i.isLt
      have h2 : i.val ≠ n - 1 := fun h ↦ hi (by ext; rw [val_lastIdx]; exact h)
      omega
    rw [projectFromNextDim_apply_ne _ hi, joinLast2_of_lt n _ _ _ (by simpa using hlt),
      joinLast_of_lt n _ _ hlt]
    simp

private theorem vertReflect_joinLast' [NeZero n]
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (yₙ : ℝ) :
    vertReflect (joinLast n y' yₙ) = joinLast n y' (-yₙ) := by
  ext i
  by_cases hi : i.val < n - 1
  · have hne : i ≠ lastIdx n := fun h ↦ by
      have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; omega
    simp [vertReflect_apply, hne, joinLast_of_lt n _ _ hi]
  · have hlast : i = lastIdx n := by
      ext; have := i.isLt; have := NeZero.pos n; rw [val_lastIdx]; omega
    subst hlast; simp

private theorem vertReflect_joinLast2
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (a c : ℝ) :
    vertReflect (joinLast2 n y' a c) = joinLast2 n y' a (-c) := by
  rw [joinLast2_def, joinLast2_def, vertReflect_joinLast']

private theorem norm_sub_joinLast_sq' [NeZero n]
    (x' y' : EuclideanSpace ℝ (Fin (n - 1))) (a b : ℝ) :
    ‖joinLast n x' a - joinLast n y' b‖ ^ 2 = ‖x' - y'‖ ^ 2 + (a - b) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (lastIdx n))]
  have hlast : ‖(joinLast n x' a - joinLast n y' b) (lastIdx n)‖ ^ 2 = (a - b) ^ 2 := by
    simp [Real.norm_eq_abs, sq_abs]
  rw [hlast, add_comm]
  congr 1
  refine Finset.sum_bij (fun (i : Fin n) hi ↦
      ⟨i.val, by
        have hne : i ≠ lastIdx n := (Finset.mem_erase.mp hi).1
        have h1 := i.isLt
        have h2 : i.val ≠ n - 1 := fun h ↦ hne (by ext; rw [val_lastIdx]; exact h)
        omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ i₂ _ h ↦ by ext; exact congrArg (Fin.val : Fin (n - 1) → ℕ) h)
    (fun j _ ↦ ⟨⟨j.val, by have := NeZero.pos n; have := j.isLt; omega⟩,
      Finset.mem_erase.mpr ⟨fun heq ↦ by
        have h := congrArg Fin.val heq; rw [val_lastIdx] at h; dsimp only at h
        have := j.isLt; omega, Finset.mem_univ _⟩, rfl⟩)
    fun i hi ↦ ?_
  have hne : i ≠ lastIdx n := (Finset.mem_erase.mp hi).1
  have hlt : i.val < n - 1 := by
    have h1 := i.isLt
    have h2 : i.val ≠ n - 1 := fun h ↦ hne (by ext; rw [val_lastIdx]; exact h)
    omega
  simp [PiLp.sub_apply, joinLast_of_lt n _ _ hlt]

private theorem norm_sub_joinLast2_polar_convex [NeZero n]
    (x' y' : EuclideanSpace ℝ (Fin (n - 1))) (ρ r φ θ τ : ℝ) :
    ‖joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ) -
      joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)‖ ^ 2 * (1 - τ) +
    ‖joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ) -
      vertReflect (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ))‖ ^ 2 * τ =
      (‖x' - y'‖ ^ 2 + ρ ^ 2 + r ^ 2) -
        2 * ρ * r * (Real.cos φ * Real.cos θ + Real.sin φ * (Real.sin θ * (1 - 2 * τ))) := by
  rw [vertReflect_joinLast2]
  simp only [joinLast2_def, norm_sub_joinLast_sq']
  linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq φ + r ^ 2 * Real.cos_sq_add_sin_sq θ

/-! #### 2D Disk Change of Variables, Rotational Invariance, and Beta Integrals -/

private def unitDisk : Set (ℝ × ℝ) := {ξ | ξ.1 ^ 2 + ξ.2 ^ 2 < 1}

private theorem measurableSet_unitDisk : MeasurableSet unitDisk :=
  isOpen_lt (by fun_prop) continuous_const |>.measurableSet

private noncomputable def diskParam (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos p.1, Real.sin p.1 * (1 - 2 * p.2))

private noncomputable def fderivDiskParam (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-Real.sin p.1, 0; Real.cos p.1 * (1 - 2 * p.2), -2 * Real.sin p.1]).toContinuousLinearMap

private theorem hasFDerivAt_diskParam (p : ℝ × ℝ) :
    HasFDerivAt diskParam (fderivDiskParam p) p := by
  unfold fderivDiskParam diskParam
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.cos q.1)
      ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hasFDerivAt_fst
  have h2a : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin q.1)
      ((Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hasFDerivAt_fst
  have h2b : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - 2 * q.2)
      ((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := (hasFDerivAt_const (1 : ℝ) p).sub
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (2 : ℝ))
    convert h using 1; ext <;> simp
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin q.1 * (1 - 2 * q.2))
      ((Real.cos p.1 * (1 - 2 * p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-2 * Real.sin p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert h2a.mul h2b using 1; ext <;> simp <;> ring
  convert h1.prodMk h2 using 1; ext <;> simp

private theorem det_fderivDiskParam (p : ℝ × ℝ) :
    (fderivDiskParam p).det = 2 * Real.sin p.1 ^ 2 := by
  unfold fderivDiskParam
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

private theorem injOn_diskParam :
    InjOn diskParam (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) 1) := by
  rintro ⟨θ₁, τ₁⟩ ⟨hθ₁, _⟩ ⟨θ₂, τ₂⟩ ⟨hθ₂, _⟩ heq
  simp only [diskParam, Prod.mk.injEq] at heq
  have hθ : θ₁ = θ₂ := Real.injOn_cos ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hθ₂.1.le, hθ₂.2.le⟩ heq.1
  subst hθ
  have hτ : 1 - 2 * τ₁ = 1 - 2 * τ₂ :=
    mul_left_cancel₀ (Real.sin_pos_of_pos_of_lt_pi hθ₁.1 hθ₁.2).ne' heq.2
  exact Prod.ext rfl (by linarith)

private theorem image_diskParam :
    diskParam '' (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) 1) = unitDisk := by
  ext ⟨ξ₁, ξ₂⟩
  simp only [mem_image, mem_prod, mem_Ioo, diskParam, Prod.mk.injEq, unitDisk, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨θ, τ⟩, ⟨⟨hθ0, hθπ⟩, ⟨hτ0, hτ1⟩⟩, rfl, rfl⟩
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hprod : 0 < τ * (1 - τ) := mul_pos hτ0 (sub_pos.mpr hτ1)
    have hid : Real.cos θ ^ 2 + (Real.sin θ * (1 - 2 * τ)) ^ 2 =
        1 - 4 * Real.sin θ ^ 2 * (τ * (1 - τ)) := by linear_combination Real.cos_sq_add_sin_sq θ
    nlinarith [sq_pos_of_pos hsin]
  · intro hlt
    have hξ₁_sq : ξ₁ ^ 2 < 1 := by nlinarith [sq_nonneg ξ₂]
    have hξ₁_lt1 : ξ₁ < 1 := by nlinarith
    have hξ₁_gt : -1 < ξ₁ := by nlinarith
    set θ := Real.arccos ξ₁
    have hθ0 : 0 < θ := Real.arccos_pos.mpr hξ₁_lt1
    have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr hξ₁_gt
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hξ₂_abs : |ξ₂| < Real.sin θ := by
      have hsq : |ξ₂| ^ 2 < Real.sin θ ^ 2 := by
        rw [sq_abs, Real.sin_arccos, Real.sq_sqrt (by nlinarith)]; linarith
      nlinarith [abs_nonneg ξ₂]
    have hu_lt : ξ₂ / Real.sin θ < 1 :=
      (div_lt_one hsin_pos).mpr (lt_of_le_of_lt (le_abs_self _) hξ₂_abs)
    have hu_gt : -1 < ξ₂ / Real.sin θ := by
      rw [lt_div_iff₀ hsin_pos]; linarith [(abs_lt.mp hξ₂_abs).1]
    refine ⟨(θ, (1 - ξ₂ / Real.sin θ) / 2), ⟨⟨hθ0, hθπ⟩, ⟨by linarith, by linarith⟩⟩,
      Real.cos_arccos hξ₁_gt.le hξ₁_lt1.le, ?_⟩
    field_simp [hsin_pos.ne']; ring

private noncomputable def rot2D (φ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]).toContinuousLinearMap

private theorem rot2D_apply (φ : ℝ) (z : ℝ × ℝ) :
    rot2D φ z = (Real.cos φ * z.1 - Real.sin φ * z.2, Real.sin φ * z.1 + Real.cos φ * z.2) := by
  unfold rot2D
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp; ring

private theorem det_rot2D (φ : ℝ) : (rot2D φ).det = 1 := by
  unfold rot2D
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  linear_combination Real.cos_sq_add_sin_sq φ

private theorem rot2D_neg_comp (φ : ℝ) (z : ℝ × ℝ) : rot2D (-φ) (rot2D φ z) = z := by
  simp only [rot2D_apply, Real.cos_neg, Real.sin_neg]
  ext <;> dsimp only
  · linear_combination z.1 * Real.cos_sq_add_sin_sq φ
  · linear_combination z.2 * Real.cos_sq_add_sin_sq φ

private theorem rot2D_norm_sq (φ : ℝ) (z : ℝ × ℝ) :
    (rot2D φ z).1 ^ 2 + (rot2D φ z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  simp only [rot2D_apply]; linear_combination (z.1 ^ 2 + z.2 ^ 2) * Real.cos_sq_add_sin_sq φ

private theorem rot2D_inner (φ : ℝ) (z : ℝ × ℝ) :
    Real.cos φ * (rot2D φ z).1 + Real.sin φ * (rot2D φ z).2 = z.1 := by
  simp only [rot2D_apply]; linear_combination z.1 * Real.cos_sq_add_sin_sq φ

private theorem lintegral_rot2D_unitDisk (φ : ℝ) (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ ξ in unitDisk, g ξ = ∫⁻ z in unitDisk, g (rot2D φ z) := by
  have himg : rot2D φ '' unitDisk = unitDisk := by
    ext ξ; simp only [mem_image, unitDisk, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩; rwa [rot2D_norm_sq]
    · intro hξ
      refine ⟨rot2D (-φ) ξ, by rwa [rot2D_norm_sq], ?_⟩
      simpa using rot2D_neg_comp (-φ) ξ
  conv_lhs => rw [← himg]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_unitDisk
    (fun z _ ↦ (rot2D φ).hasFDerivAt.hasFDerivWithinAt)
    (fun z₁ _ z₂ _ h ↦ by simpa [rot2D_neg_comp] using congrArg (rot2D (-φ)) h)]
  simp [det_rot2D]

private theorem lintegral_Ioo_sq_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    ∫⁻ t in Ioo (-a) a, ENNReal.ofReal ((a ^ 2 - t ^ 2) ^ ((b - 3) / 2)) =
      ENNReal.ofReal (a ^ (b - 2) *
        (Real.sqrt Real.pi * Real.Gamma ((b - 1) / 2) / Real.Gamma (b / 2))) := by
  let ψ : ℝ → ℝ := fun s ↦ a * (1 - 2 * s)
  have himg : ψ '' Ioo (0 : ℝ) 1 = Ioo (-a) a := by
    ext t; simp only [mem_image, mem_Ioo, ψ]
    constructor
    · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      have ht1 : t / a < 1 := (div_lt_one ha).mpr h2
      have ht2 : -1 < t / a := by rw [lt_div_iff₀ ha]; linarith
      exact ⟨(1 - t / a) / 2, ⟨by linarith, by linarith⟩, by field_simp [ha.ne']; ring⟩
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt ψ (-2 * a) (Ioo 0 1) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).const_mul (2 : ℝ))
    convert (h1.const_mul a).hasDerivWithinAt using 1; ring
  have hinj : InjOn ψ (Ioo 0 1) := fun s₁ _ s₂ _ h ↦ by
    simp only [ψ] at h; have := mul_left_cancel₀ ha.ne' h; linarith
  have hcongr : ∀ s ∈ Ioo (0 : ℝ) 1,
      |-2 * a| • (a ^ 2 - ψ s ^ 2) ^ ((b - 3) / 2) =
        ((2 : ℝ) ^ (b - 2) * a ^ (b - 2)) *
          (s ^ ((b - 1) / 2 - 1) * (1 - s) ^ ((b - 1) / 2 - 1)) := fun s hs ↦ by
    have hs0 : 0 < s := hs.1
    have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
    rw [smul_eq_mul, show |-2 * a| = 2 * a by
      rw [show -2 * a = -(2 * a) by ring, abs_neg, abs_of_pos (by positivity)]]
    have hfac : a ^ 2 - ψ s ^ 2 = (2 * a) ^ 2 * (s * (1 - s)) := by simp only [ψ]; ring
    rw [hfac, Real.mul_rpow (sq_nonneg _) (by positivity), Real.mul_rpow hs0.le hs1.le,
      ← Real.rpow_natCast (2 * a) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * ((b - 3) / 2) = b - 3 by push_cast; ring,
      show (b - 3) / 2 = (b - 1) / 2 - 1 by ring, ← mul_assoc,
      mul_comm (2 * a), ← Real.rpow_add_one (by positivity : 2 * a ≠ 0),
      show b - 3 + 1 = b - 2 by ring, Real.mul_rpow two_pos.le ha.le]
  have hboch :
      ∫ t in Ioo (-a) a, (a ^ 2 - t ^ 2) ^ ((b - 3) / 2) =
        a ^ (b - 2) * (Real.sqrt Real.pi * Real.Gamma ((b - 1) / 2) / Real.Gamma (b / 2)) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      setIntegral_congr_fun measurableSet_Ioo hcongr, MeasureTheory.integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)]
    have hbeta := ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self (a := (b - 1) / 2)
    rw [show 2 * ((b - 1) / 2) - 1 = b - 2 by ring] at hbeta
    have hβeval : ProbabilityTheory.beta (1 / 2) ((b - 1) / 2) =
        Real.sqrt Real.pi * Real.Gamma ((b - 1) / 2) / Real.Gamma (b / 2) := by
      rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]; congr 2; ring
    calc (2 : ℝ) ^ (b - 2) * a ^ (b - 2) * ProbabilityTheory.beta ((b - 1) / 2) ((b - 1) / 2)
        = a ^ (b - 2) * ((2 : ℝ) ^ (b - 2) *
            ProbabilityTheory.beta ((b - 1) / 2) ((b - 1) / 2)) := by ring
      _ = a ^ (b - 2) * ProbabilityTheory.beta (1 / 2) ((b - 1) / 2) := by rw [← hbeta]
      _ = _ := by rw [hβeval]
  have hint : IntegrableOn (fun t : ℝ ↦ (a ^ 2 - t ^ 2) ^ ((b - 3) / 2)) (Ioo (-a) a) volume := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    have hbeta_int : IntegrableOn
        (fun s : ℝ ↦ s ^ ((b - 1) / 2 - 1) * (1 - s) ^ ((b - 1) / 2 - 1)) (Ioo 0 1) volume :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
    exact (hbeta_int.const_mul ((2 : ℝ) ^ (b - 2) * a ^ (b - 2))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ (hcongr s hs).symm)
  rw [← hboch, ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _

private theorem greenConstD_lift_eq {n : ℕ} {b : ℝ} (hb : 1 < b) :
    greenConstD (n + 1) (b - 1) * (2 : ℝ) ^ (2 - b) *
      (Real.sqrt Real.pi * Real.Gamma ((b - 1) / 2) / Real.Gamma (b / 2)) * (2 : ℝ) ^ (b - 1) =
    greenConstD n b := by
  rw [greenConstD_def, greenConstD_def]
  have hΓ1 : Real.Gamma ((b - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ2 : Real.Gamma (b / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hnum : (((n + 1 : ℕ) : ℝ) + (b - 1) - 2) / 2 = ((n : ℝ) + b - 2) / 2 := by
    push_cast; ring
  have htwo : (2 : ℝ) ^ (b - 1 - 2) * (2 : ℝ) ^ (2 - b) * (2 : ℝ) ^ (b - 1) =
      (2 : ℝ) ^ (b - 2) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
  have hpi : Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.sqrt Real.pi =
      Real.pi ^ (-(n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; push_cast; ring
  rw [hnum]
  field_simp [hΓ1, hΓ2]
  calc (2 : ℝ) ^ (b - 1 - 2) * Real.pi ^ (-(((n + 1 : ℕ) : ℝ) / 2)) *
        Real.Gamma (((n : ℝ) + b - 2) / 2) * (2 : ℝ) ^ (2 - b) *
        Real.sqrt Real.pi * (2 : ℝ) ^ (b - 1)
      = ((2 : ℝ) ^ (b - 1 - 2) * (2 : ℝ) ^ (2 - b) * (2 : ℝ) ^ (b - 1)) *
        (Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.sqrt Real.pi) *
        Real.Gamma (((n : ℝ) + b - 2) / 2) := by rw [neg_div]; ring
    _ = Real.Gamma (((n : ℝ) + b - 2) / 2) * (2 : ℝ) ^ (b - 2) *
        Real.pi ^ (-((n : ℝ) / 2)) := by rw [htwo, hpi, neg_div]; ring

private theorem integrableOn_greenIntegrand_of_lb {c p m A B : ℝ} (hc : 0 < c) (hp : 0 ≤ p)
    (hm : 0 < m) (hlow : ∀ τ ∈ Ioo (0 : ℝ) 1, m ≤ A * (1 - τ) + B * τ) :
    IntegrableOn
      (fun τ : ℝ ↦ (A * (1 - τ) + B * τ) ^ (-p) * (τ * (1 - τ)) ^ (c / 2 - 1))
      (Ioo (0 : ℝ) 1) volume := by
  have hbeta : IntegrableOn (fun τ : ℝ ↦ τ ^ (c / 2 - 1) * (1 - τ) ^ (c / 2 - 1))
      (Ioo 0 1) volume :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
  refine (hbeta.const_mul (m ^ (-p))).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun τ hτ ↦ ?_) measurableSet_Ioo
    have hpos : 0 < A * (1 - τ) + B * τ := lt_of_lt_of_le hm (hlow τ hτ)
    exact (((((continuousAt_const.sub continuousAt_id).const_mul A).add
        (continuousAt_id.const_mul B)).rpow_const (Or.inl hpos.ne')).mul
      ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).rpow_const
        (Or.inl (mul_pos hτ.1 (sub_pos.mpr hτ.2)).ne'))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hpos : 0 < A * (1 - τ) + B * τ := lt_of_lt_of_le hm (hlow τ hτ)
    have hnn : 0 ≤ (A * (1 - τ) + B * τ) ^ (-p) * (τ * (1 - τ)) ^ (c / 2 - 1) :=
      mul_nonneg (Real.rpow_nonneg hpos.le _)
        (Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _)
    rw [Real.norm_of_nonneg hnn, Real.mul_rpow hτ.1.le (sub_nonneg.mpr hτ.2.le)]
    refine mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (Real.rpow_nonneg hτ.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _))
    rw [Real.rpow_neg hpos.le, Real.rpow_neg hm.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hm _) (Real.rpow_le_rpow hm.le (hlow τ hτ) hp)

private theorem lintegral_greenKernelK_lift_theta [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 1 < b)
    {x' y' : EuclideanSpace ℝ (Fin (n - 1))} {ρ r φ : ℝ}
    (hρ : 0 < ρ) (hr : 0 < r) (hneq : joinLast n x' ρ ≠ joinLast n y' r) :
    ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal (greenKernelK (b - 1)
        (joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ))
        (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) *
        (r * Real.sin θ) ^ (b - 1) * r) =
      ENNReal.ofReal (r ^ b * greenKernelK b (joinLast n x' ρ) (joinLast n y' r)) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hD_pos : 0 < greenConstD (n + 1) (b - 1) := greenConstD_pos (by omega) hb1
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  set D2 : ℝ := ‖x' - y'‖ ^ 2 + ρ ^ 2 + r ^ 2
  set p : ℝ := ((n : ℝ) + b - 2) / 2
  have hp_nn : 0 ≤ p := by simp only [p]; linarith
  have hp_eq : (((n + 1 : ℕ) : ℝ) + (b - 1) - 2) / 2 = p := by simp only [p]; push_cast; ring
  set m := ‖joinLast n x' ρ - joinLast n y' r‖ ^ 2
  have hm_pos : 0 < m := sq_pos_of_pos (norm_sub_pos_iff.mpr hneq)
  have hm_eq : m = ‖x' - y'‖ ^ 2 + (ρ - r) ^ 2 := norm_sub_joinLast_sq' x' y' ρ r
  have hD_lb : ∀ c : ℝ, c ≤ 1 → m ≤ D2 - 2 * ρ * r * c := fun c hc ↦ by
    have hmul : 2 * ρ * r * c ≤ 2 * ρ * r := by
      have := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * ρ * r); linarith
    rw [hm_eq]; simp only [D2]; linarith [show (ρ - r) ^ 2 = ρ ^ 2 + r ^ 2 - 2 * ρ * r by ring]
  -- Step 1: Expand `greenKernelK (b - 1)` into a double `lintegral` over `(0, π) × (0, 1)`.
  let gDisk : ℝ × ℝ → ℝ≥0∞ := fun ξ ↦
    ENNReal.ofReal ((D2 - 2 * ρ * r * (Real.cos φ * ξ.1 + Real.sin φ * ξ.2)) ^ (-p) *
      (1 - (ξ.1 ^ 2 + ξ.2 ^ 2)) ^ ((b - 3) / 2))
  have hstep1 :
      (∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (greenKernelK (b - 1)
          (joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ))
          (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) *
          (r * Real.sin θ) ^ (b - 1) * r)) =
      ENNReal.ofReal (greenConstD (n + 1) (b - 1) * r ^ b * (2 : ℝ) ^ (2 - b)) *
        ∫⁻ q in Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) 1,
          ENNReal.ofReal |(fderivDiskParam q).det| * gDisk (diskParam q) := by
    have hinner : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (greenKernelK (b - 1)
          (joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ))
          (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) *
          (r * Real.sin θ) ^ (b - 1) * r) =
        ENNReal.ofReal (greenConstD (n + 1) (b - 1) * r ^ b * (2 : ℝ) ^ (2 - b)) *
          ∫⁻ τ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal |(fderivDiskParam (θ, τ)).det| * gDisk (diskParam (θ, τ)) := by
      intro θ hθ
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hrθ : (r * Real.sin θ) ^ (b - 1) * r = r ^ b * Real.sin θ ^ (b - 1) := by
        rw [Real.mul_rpow hr.le hsin.le]
        have : r ^ (b - 1) * r = r ^ b := by rw [← Real.rpow_add_one hr.ne']; congr 1; ring
        linear_combination Real.sin θ ^ (b - 1) * this
      have hint_θ : IntegrableOn
          (fun τ : ℝ ↦
            (‖joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ) -
              joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)‖ ^ 2 * (1 - τ) +
            ‖joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ) -
              vertReflect (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ))‖ ^ 2 * τ) ^ (-p) *
              (τ * (1 - τ)) ^ ((b - 1) / 2 - 1)) (Ioo 0 1) volume :=
        integrableOn_greenIntegrand_of_lb hb1 hp_nn hm_pos fun τ hτ ↦ by
          rw [norm_sub_joinLast2_polar_convex]
          refine hD_lb _ ?_
          have h1 : Real.cos θ ^ 2 + (Real.sin θ * (1 - 2 * τ)) ^ 2 ≤ 1 := by
            have : 0 ≤ 4 * Real.sin θ ^ 2 * (τ * (1 - τ)) := by
              have := hτ.1.le; have := sub_nonneg.mpr hτ.2.le; positivity
            linarith [Real.cos_sq_add_sin_sq θ,
              show Real.cos θ ^ 2 + (Real.sin θ * (1 - 2 * τ)) ^ 2 =
                Real.cos θ ^ 2 + Real.sin θ ^ 2 - 4 * Real.sin θ ^ 2 * (τ * (1 - τ)) by ring]
          nlinarith [sq_nonneg (Real.cos φ - Real.cos θ),
            sq_nonneg (Real.sin φ - Real.sin θ * (1 - 2 * τ)), Real.cos_sq_add_sin_sq φ]
      rw [greenKernelK_def, mul_assoc, hrθ, hp_eq]
      have hrearr : ∀ I : ℝ,
          greenConstD (n + 1) (b - 1) * I * (r ^ b * Real.sin θ ^ (b - 1)) =
          (greenConstD (n + 1) (b - 1) * r ^ b) * (I * Real.sin θ ^ (b - 1)) := fun _ ↦ by ring
      rw [hrearr, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ greenConstD (n + 1) (b - 1) * r ^ b), mul_assoc]
      congr 1
      rw [ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦
            mul_nonneg (Real.rpow_nonneg
              (add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hτ.2.le))
                (mul_nonneg (sq_nonneg _) hτ.1.le)) _)
              (Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _)),
        ofReal_integral_eq_lintegral_ofReal hint_θ
          (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦
            mul_nonneg (Real.rpow_nonneg
              (add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hτ.2.le))
                (mul_nonneg (sq_nonneg _) hτ.1.le)) _)
              (Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _)),
        ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hτ0 : 0 < τ := hτ.1
      have hτ1 : 0 < 1 - τ := sub_pos.mpr hτ.2
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [det_fderivDiskParam, abs_of_pos (by positivity : 0 < 2 * Real.sin θ ^ 2),
        norm_sub_joinLast2_polar_convex]
      simp only [diskParam]
      have h1sub : 1 - (Real.cos θ ^ 2 + (Real.sin θ * (1 - 2 * τ)) ^ 2) =
          (2 * Real.sin θ) ^ 2 * (τ * (1 - τ)) := by
        linear_combination -Real.cos_sq_add_sin_sq θ
      rw [h1sub, Real.mul_rpow (sq_nonneg _) (by positivity),
        ← Real.rpow_natCast (2 * Real.sin θ) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * ((b - 3) / 2) = b - 3 by push_cast; ring,
        Real.mul_rpow two_pos.le hsin.le, show (b - 1) / 2 - 1 = (b - 3) / 2 by ring]
      have h2comb : (2 : ℝ) ^ (2 - b) * 2 * (2 : ℝ) ^ (b - 3) = 1 := by
        rw [← Real.rpow_add_one two_pos.ne', ← Real.rpow_add two_pos,
          show 2 - b + 1 + (b - 3) = 0 by ring, Real.rpow_zero]
      have hsincomb : Real.sin θ ^ 2 * Real.sin θ ^ (b - 3) = Real.sin θ ^ (b - 1) := by
        rw [← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_add hsin]; congr 1; push_cast; ring
      set W := (D2 - 2 * ρ * r *
        (Real.cos φ * Real.cos θ + Real.sin φ * (Real.sin θ * (1 - 2 * τ)))) ^ (-p)
      calc W * (τ * (1 - τ)) ^ ((b - 3) / 2) * Real.sin θ ^ (b - 1)
          = ((2 : ℝ) ^ (2 - b) * 2 * (2 : ℝ) ^ (b - 3)) * W *
            (τ * (1 - τ)) ^ ((b - 3) / 2) * (Real.sin θ ^ 2 * Real.sin θ ^ (b - 3)) := by
            rw [h2comb, hsincomb, one_mul]
        _ = (2 : ℝ) ^ (2 - b) * (2 * Real.sin θ ^ 2 *
            (W * ((2 : ℝ) ^ (b - 3) * Real.sin θ ^ (b - 3) * (τ * (1 - τ)) ^ ((b - 3) / 2)))) := by
            ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hmeas : Measurable (fun q : ℝ × ℝ ↦
        ENNReal.ofReal |(fderivDiskParam q).det| * gDisk (diskParam q)) := by
      have hdet : Measurable fun q : ℝ × ℝ ↦ |(fderivDiskParam q).det| := by
        simp_rw [det_fderivDiskParam]; fun_prop
      have h1 : Measurable fun q : ℝ × ℝ ↦
          D2 - 2 * ρ * r * (Real.cos φ * (diskParam q).1 + Real.sin φ * (diskParam q).2) := by
        unfold diskParam; fun_prop
      have h2 : Measurable fun q : ℝ × ℝ ↦ 1 - ((diskParam q).1 ^ 2 + (diskParam q).2 ^ 2) := by
        unfold diskParam; fun_prop
      exact (ENNReal.measurable_ofReal.comp hdet).mul
        (ENNReal.measurable_ofReal.comp ((h1.pow_const (-p)).mul (h2.pow_const ((b - 3) / 2))))
    rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas.aemeasurable]
  -- Step 2: Change variables `(θ, τ) ↦ ξ = diskParam (θ, τ) ∈ unitDisk` and rotate by `φ`.
  have hstep2 :
      (∫⁻ q in Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) 1,
        ENNReal.ofReal |(fderivDiskParam q).det| * gDisk (diskParam q)) =
      ∫⁻ z in unitDisk,
        ENNReal.ofReal ((D2 - 2 * ρ * r * z.1) ^ (-p) *
          (1 - (z.1 ^ 2 + z.2 ^ 2)) ^ ((b - 3) / 2)) := by
    rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        (measurableSet_Ioo.prod measurableSet_Ioo)
        (fun q _ ↦ (hasFDerivAt_diskParam q).hasFDerivWithinAt) injOn_diskParam gDisk,
      image_diskParam, lintegral_rot2D_unitDisk φ]
    refine setLIntegral_congr_fun measurableSet_unitDisk fun z _ ↦ ?_
    simp only [gDisk, rot2D_inner, rot2D_norm_sq]
  -- Step 3: Evaluate the rotated disk integral by Tonelli and the 1D Beta integral.
  have hstep3 :
      (∫⁻ z in unitDisk,
        ENNReal.ofReal ((D2 - 2 * ρ * r * z.1) ^ (-p) *
          (1 - (z.1 ^ 2 + z.2 ^ 2)) ^ ((b - 3) / 2))) =
      ENNReal.ofReal (Real.sqrt Real.pi * Real.Gamma ((b - 1) / 2) / Real.Gamma (b / 2)) *
        ∫⁻ z₁ in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal ((D2 - 2 * ρ * r * z₁) ^ (-p) * (1 - z₁ ^ 2) ^ ((b - 2) / 2)) := by
    have hmeas_ind : Measurable (unitDisk.indicator fun z : ℝ × ℝ ↦
        ENNReal.ofReal ((D2 - 2 * ρ * r * z.1) ^ (-p) *
          (1 - (z.1 ^ 2 + z.2 ^ 2)) ^ ((b - 3) / 2))) := by
      refine Measurable.indicator ?_ measurableSet_unitDisk
      have h1 : Measurable fun z : ℝ × ℝ ↦ D2 - 2 * ρ * r * z.1 := by fun_prop
      have h2 : Measurable fun z : ℝ × ℝ ↦ 1 - (z.1 ^ 2 + z.2 ^ 2) := by fun_prop
      exact ENNReal.measurable_ofReal.comp ((h1.pow_const (-p)).mul (h2.pow_const ((b - 3) / 2)))
    rw [← lintegral_indicator measurableSet_unitDisk, Measure.volume_eq_prod,
      lintegral_prod _ hmeas_ind.aemeasurable]
    have houter :
        (∫⁻ z₁ : ℝ, ∫⁻ z₂ : ℝ,
          unitDisk.indicator (fun z : ℝ × ℝ ↦
            ENNReal.ofReal ((D2 - 2 * ρ * r * z.1) ^ (-p) *
              (1 - (z.1 ^ 2 + z.2 ^ 2)) ^ ((b - 3) / 2))) (z₁, z₂)) =
        ∫⁻ z₁ in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal ((D2 - 2 * ρ * r * z₁) ^ (-p)) *
            ∫⁻ z₂ in Ioo (-Real.sqrt (1 - z₁ ^ 2)) (Real.sqrt (1 - z₁ ^ 2)),
              ENNReal.ofReal ((Real.sqrt (1 - z₁ ^ 2) ^ 2 - z₂ ^ 2) ^ ((b - 3) / 2)) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun z₁ ↦ ?_
      by_cases hz₁ : z₁ ∈ Ioo (-1 : ℝ) 1
      · rw [indicator_of_mem hz₁]
        have h1z : 0 < 1 - z₁ ^ 2 := by nlinarith [hz₁.1, hz₁.2]
        have ha : 0 < Real.sqrt (1 - z₁ ^ 2) := Real.sqrt_pos.mpr h1z
        have hD_pos : 0 < D2 - 2 * ρ * r * z₁ := lt_of_lt_of_le hm_pos (hD_lb z₁ hz₁.2.le)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun z₂ ↦ ?_
        have hmem : (z₁, z₂) ∈ unitDisk ↔
            z₂ ∈ Ioo (-Real.sqrt (1 - z₁ ^ 2)) (Real.sqrt (1 - z₁ ^ 2)) := by
          simp only [unitDisk, mem_ofPred_eq, mem_Ioo]
          constructor
          · intro h
            have hsq : |z₂| ^ 2 < Real.sqrt (1 - z₁ ^ 2) ^ 2 := by
              rw [sq_abs, Real.sq_sqrt h1z.le]; linarith
            exact abs_lt.mp (by nlinarith [abs_nonneg z₂])
          · rintro ⟨h1, h2⟩
            have : z₂ ^ 2 < Real.sqrt (1 - z₁ ^ 2) ^ 2 := by nlinarith
            rw [Real.sq_sqrt h1z.le] at this; linarith
        by_cases hz₂ : z₂ ∈ Ioo (-Real.sqrt (1 - z₁ ^ 2)) (Real.sqrt (1 - z₁ ^ 2))
        · rw [indicator_of_mem hz₂, indicator_of_mem (hmem.mpr hz₂),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hD_pos.le _), Real.sq_sqrt h1z.le,
            show 1 - (z₁ ^ 2 + z₂ ^ 2) = 1 - z₁ ^ 2 - z₂ ^ 2 by ring]
        · rw [indicator_of_notMem hz₂, indicator_of_notMem (fun h ↦ hz₂ (hmem.mp h))]
      · rw [indicator_of_notMem hz₁]
        have hzero : ∀ z₂ : ℝ, (z₁, z₂) ∉ unitDisk := fun z₂ hmem ↦ by
          simp only [unitDisk, mem_ofPred_eq] at hmem
          have : z₁ ^ 2 < 1 := by nlinarith [sq_nonneg z₂]
          exact hz₁ ⟨by nlinarith, by nlinarith⟩
        simp [indicator_of_notMem (hzero _)]
    rw [houter, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun z₁ hz₁ ↦ ?_
    have h1z : 0 < 1 - z₁ ^ 2 := by nlinarith [hz₁.1, hz₁.2]
    have ha : 0 < Real.sqrt (1 - z₁ ^ 2) := Real.sqrt_pos.mpr h1z
    have hD_pos : 0 < D2 - 2 * ρ * r * z₁ := lt_of_lt_of_le hm_pos (hD_lb z₁ hz₁.2.le)
    have hsqrt_pow : Real.sqrt (1 - z₁ ^ 2) ^ (b - 2) = (1 - z₁ ^ 2) ^ ((b - 2) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h1z.le]; congr 1; ring
    have hC_nn : 0 ≤ Real.sqrt Real.pi * Real.Gamma ((b - 1) / 2) / Real.Gamma (b / 2) := by
      have := Real.Gamma_pos_of_pos (by linarith : 0 < (b - 1) / 2)
      have := Real.Gamma_pos_of_pos (by linarith : 0 < b / 2)
      positivity
    rw [lintegral_Ioo_sq_sub_rpow ha hb, hsqrt_pow,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hD_pos.le _), ← ENNReal.ofReal_mul hC_nn]
    congr 1; ring
  -- Step 4: Substitute `z₁ = 1 - 2τ` (`τ ∈ (0, 1)`) to recover `greenKernelK b`.
  have hstep4 :
      (∫⁻ z₁ in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal ((D2 - 2 * ρ * r * z₁) ^ (-p) * (1 - z₁ ^ 2) ^ ((b - 2) / 2))) =
      ENNReal.ofReal ((2 : ℝ) ^ (b - 1)) *
        ENNReal.ofReal (∫ τ in Ioo (0 : ℝ) 1,
          (‖joinLast n x' ρ - joinLast n y' r‖ ^ 2 * (1 - τ) +
            ‖joinLast n x' ρ - vertReflect (joinLast n y' r)‖ ^ 2 * τ) ^ (-p) *
            (τ * (1 - τ)) ^ (b / 2 - 1)) := by
    let ψ : ℝ → ℝ := fun τ ↦ 1 - 2 * τ
    have himg : ψ '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
      ext z; simp only [mem_image, mem_Ioo, ψ]
      constructor
      · rintro ⟨τ, ⟨h0, h1⟩, rfl⟩; constructor <;> linarith
      · rintro ⟨h1, h2⟩; exact ⟨(1 - z) / 2, ⟨by linarith, by linarith⟩, by ring⟩
    have hderiv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt ψ (-2) (Ioo 0 1) τ := fun τ _ ↦ by
      simpa using ((hasDerivAt_const τ (1 : ℝ)).fun_sub
        ((hasDerivAt_id τ).const_mul (2 : ℝ))).hasDerivWithinAt
    have hinj : InjOn ψ (Ioo 0 1) := fun τ₁ _ τ₂ _ h ↦ by simp only [ψ] at h; linarith
    have hint_τ : IntegrableOn
        (fun τ : ℝ ↦
          (‖joinLast n x' ρ - joinLast n y' r‖ ^ 2 * (1 - τ) +
            ‖joinLast n x' ρ - vertReflect (joinLast n y' r)‖ ^ 2 * τ) ^ (-p) *
            (τ * (1 - τ)) ^ (b / 2 - 1)) (Ioo 0 1) volume :=
      integrableOn_greenIntegrand_of_lb hb0 hp_nn hm_pos fun τ hτ ↦ by
        have hle := norm_sub_le_norm_sub_vertReflect
          (x := joinLast n x' ρ) (y := joinLast n y' r)
          (by rw [mem_closedUpperHalfSpace_iff, joinLast_lastIdx]; exact hρ.le)
          (by rw [mem_closedUpperHalfSpace_iff, joinLast_lastIdx]; exact hr.le)
        have hB : m ≤ ‖joinLast n x' ρ - vertReflect (joinLast n y' r)‖ ^ 2 := by
          nlinarith [norm_nonneg (joinLast n x' ρ - joinLast n y' r),
            norm_nonneg (joinLast n x' ρ - vertReflect (joinLast n y' r))]
        nlinarith [hτ.1.le, sub_nonneg.mpr hτ.2.le]
    have hconv_n : ∀ τ : ℝ,
        D2 - 2 * ρ * r * (1 - 2 * τ) =
          ‖joinLast n x' ρ - joinLast n y' r‖ ^ 2 * (1 - τ) +
            ‖joinLast n x' ρ - vertReflect (joinLast n y' r)‖ ^ 2 * τ := fun τ ↦ by
      rw [vertReflect_joinLast', norm_sub_joinLast_sq', norm_sub_joinLast_sq']; simp only [D2]; ring
    have hpt : ∀ τ ∈ Ioo (0 : ℝ) 1,
        |(-2 : ℝ)| • ((D2 - 2 * ρ * r * ψ τ) ^ (-p) * (1 - ψ τ ^ 2) ^ ((b - 2) / 2)) =
        (2 : ℝ) ^ (b - 1) *
          ((‖joinLast n x' ρ - joinLast n y' r‖ ^ 2 * (1 - τ) +
            ‖joinLast n x' ρ - vertReflect (joinLast n y' r)‖ ^ 2 * τ) ^ (-p) *
            (τ * (1 - τ)) ^ (b / 2 - 1)) := fun τ hτ ↦ by
      have hτ0 : 0 < τ := hτ.1
      have hτ1 : 0 < 1 - τ := sub_pos.mpr hτ.2
      rw [smul_eq_mul, show |(-2 : ℝ)| = 2 by norm_num]
      simp only [ψ]
      rw [hconv_n τ, show 1 - (1 - 2 * τ) ^ 2 = (2 : ℝ) ^ 2 * (τ * (1 - τ)) by ring,
        Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul two_pos.le, show ((2 : ℕ) : ℝ) * ((b - 2) / 2) = b - 2 by push_cast; ring,
        show (b - 2) / 2 = b / 2 - 1 by ring]
      have h2mul : (2 : ℝ) * (2 : ℝ) ^ (b - 2) = (2 : ℝ) ^ (b - 1) := by
        rw [mul_comm, ← Real.rpow_add_one two_pos.ne']; congr 1; ring
      linear_combination (‖joinLast n x' ρ - joinLast n y' r‖ ^ 2 * (1 - τ) +
          ‖joinLast n x' ρ - vertReflect (joinLast n y' r)‖ ^ 2 * τ) ^ (-p) *
        (τ * (1 - τ)) ^ (b / 2 - 1) * h2mul
    have hint_z : IntegrableOn
        (fun z₁ : ℝ ↦ (D2 - 2 * ρ * r * z₁) ^ (-p) * (1 - z₁ ^ 2) ^ ((b - 2) / 2))
        (Ioo (-1 : ℝ) 1) volume := by
      rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
      exact (hint_τ.const_mul ((2 : ℝ) ^ (b - 1))).congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ (hpt τ hτ).symm)
    have hboch :
        (∫ z₁ in Ioo (-1 : ℝ) 1, (D2 - 2 * ρ * r * z₁) ^ (-p) * (1 - z₁ ^ 2) ^ ((b - 2) / 2)) =
        (2 : ℝ) ^ (b - 1) * ∫ τ in Ioo (0 : ℝ) 1,
          (‖joinLast n x' ρ - joinLast n y' r‖ ^ 2 * (1 - τ) +
            ‖joinLast n x' ρ - vertReflect (joinLast n y' r)‖ ^ 2 * τ) ^ (-p) *
            (τ * (1 - τ)) ^ (b / 2 - 1) := by
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
        setIntegral_congr_fun measurableSet_Ioo hpt, MeasureTheory.integral_const_mul]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _), ← hboch,
      ofReal_integral_eq_lintegral_ofReal hint_z]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z₁ hz₁
    exact mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hm_pos (hD_lb z₁ hz₁.2.le)).le _)
      (Real.rpow_nonneg (by nlinarith [hz₁.1, hz₁.2]) _)
  -- Step 5: Combine constants using `greenConstD_lift_eq`.
  rw [hstep1, hstep2, hstep3, hstep4, greenKernelK_def]
  have hC1 : 0 ≤ greenConstD (n + 1) (b - 1) * r ^ b * (2 : ℝ) ^ (2 - b) := by positivity
  have hC2 : 0 ≤ Real.sqrt Real.pi * Real.Gamma ((b - 1) / 2) / Real.Gamma (b / 2) := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < (b - 1) / 2)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < b / 2)
    positivity
  have hC3 : 0 ≤ (2 : ℝ) ^ (b - 1) := Real.rpow_nonneg two_pos.le _
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hC1,
    ← ENNReal.ofReal_mul (mul_nonneg hC1 hC2),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC1 hC2) hC3)]
  congr 1
  simp only [p]
  linear_combination
    r ^ b * (∫ τ in Ioo (0 : ℝ) 1,
      (‖joinLast n x' ρ - joinLast n y' r‖ ^ 2 * (1 - τ) +
        ‖joinLast n x' ρ - vertReflect (joinLast n y' r)‖ ^ 2 * τ) ^
          (-(((n : ℝ) + b - 2) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1)) *
      greenConstD_lift_eq (n := n) hb

private theorem measurable_joinLast (m : ℕ) [NeZero m] :
    Measurable (fun p : EuclideanSpace ℝ (Fin (m - 1)) × ℝ ↦ joinLast m p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin (m - 1)) × ℝ ↦ joinLast m p.1 p.2) =
      ⇑(joinLastMeasurableEquiv m) := funext fun p ↦ (joinLastMeasurableEquiv_apply m p).symm
  rw [heq]
  exact (joinLastMeasurableEquiv m).measurable

private theorem stronglyMeasurable_greenKernelK [NeZero n] (b : ℝ)
    (X : EuclideanSpace ℝ (Fin n)) :
    StronglyMeasurable (fun Y : EuclideanSpace ℝ (Fin n) ↦ greenKernelK b X Y) := by
  have hv : Continuous (vertReflect (n := n)) := by
    have hpi : Continuous (fun Y : EuclideanSpace ℝ (Fin n) ↦
        fun i : Fin n ↦ if i = lastIdx n then -Y i else Y i) := by
      refine continuous_pi fun i ↦ ?_
      by_cases hi : i = lastIdx n
      · subst hi
        simp only [↓reduceIte]
        exact continuous_neg.comp (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n)).continuous
      · simp only [hi, ↓reduceIte]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have heq : (vertReflect (n := n)) = fun Y ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm
        (fun i : Fin n ↦ if i = lastIdx n then -Y i else Y i) := by
      funext Y; ext i; simp [vertReflect_apply]
    rw [heq]
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp hpi
  have hF : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (‖X - p.1‖ ^ 2 * (1 - p.2) + ‖X - vertReflect p.1‖ ^ 2 * p.2) ^
        (-(((n : ℝ) + b - 2) / 2)) * (p.2 * (1 - p.2)) ^ (b / 2 - 1)) := by
    have h1 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ‖X - p.1‖ ^ 2 * (1 - p.2) + ‖X - vertReflect p.1‖ ^ 2 * p.2 :=
      ((((measurable_const.sub measurable_fst).norm.pow_const 2).mul
          (measurable_const.sub measurable_snd)).add
        (((measurable_const.sub (hv.measurable.comp measurable_fst)).norm.pow_const 2).mul
          measurable_snd))
    exact (h1.pow_const _).mul
      ((measurable_snd.mul (measurable_const.sub measurable_snd)).pow_const _)
  simpa only [greenKernelK_def] using
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1))).const_mul _

/-- **Pointwise Kernel Lifting Identity (Identity 2)**:
integrating the $(n+1)$-dimensional kernel $K_{b-1}(X, Y) y_{n+1}^{b-1}$ around the semicircle
$Y = (y', r\cos\theta, r\sin\theta)$ ($\theta \in (0, \pi)$) recovers $r^b K_b(x, y)$ exactly. -/
theorem integral_greenKernelK_lift_theta [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 1 < b)
    {x' y' : EuclideanSpace ℝ (Fin (n - 1))} {ρ r φ : ℝ}
    (hρ : 0 < ρ) (hr : 0 < r)
    (hneq : joinLast n x' ρ ≠ joinLast n y' r) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
      greenKernelK (b - 1) (joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ))
        (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) * (r * Real.sin θ) ^ (b - 1) * r =
      r ^ b * greenKernelK b (joinLast n x' ρ) (joinLast n y' r) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hnn : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      0 ≤ greenKernelK (b - 1) (joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ))
        (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) * (r * Real.sin θ) ^ (b - 1) * r :=
    fun θ hθ ↦ by
      have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hK := greenKernelK_nonneg (by omega) hb1
        (joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ))
        (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ))
      positivity
  have hjoin_meas : Measurable (fun θ : ℝ ↦ joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) := by
    have h1 : Measurable (fun θ : ℝ ↦ joinLast n y' (r * Real.cos θ)) :=
      (measurable_joinLast n).comp
        (measurable_const.prodMk (measurable_const.mul Real.continuous_cos.measurable))
    have h2 : Measurable (fun θ : ℝ ↦ joinLast (n + 1) (joinLast n y' (r * Real.cos θ))
        (r * Real.sin θ)) :=
      (measurable_joinLast (n + 1)).comp
        (h1.prodMk (measurable_const.mul Real.continuous_sin.measurable))
    simpa only [joinLast2_def] using h2
  have hmeas : AEStronglyMeasurable
      (fun θ : ℝ ↦ greenKernelK (b - 1) (joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ))
        (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) * (r * Real.sin θ) ^ (b - 1) * r)
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
    have hK_sm := (stronglyMeasurable_greenKernelK (b - 1)
      (joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ))).comp_measurable hjoin_meas
    have hmul_meas : Measurable fun θ : ℝ ↦ (r * Real.sin θ) ^ (b - 1) * r := by fun_prop
    have : (fun θ : ℝ ↦ greenKernelK (b - 1) (joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ))
        (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) * (r * Real.sin θ) ^ (b - 1) * r) =
      fun θ : ℝ ↦ greenKernelK (b - 1) (joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ))
        (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) * ((r * Real.sin θ) ^ (b - 1) * r) := by
      funext θ; ring
    rw [this]
    exact (hK_sm.mul hmul_meas.stronglyMeasurable).aestronglyMeasurable
  have hrhs_nn : 0 ≤ r ^ b * greenKernelK b (joinLast n x' ρ) (joinLast n y' r) :=
    mul_nonneg (Real.rpow_nonneg hr.le _) (greenKernelK_nonneg hn hb0 _ _)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioo hnn) hmeas,
    lintegral_greenKernelK_lift_theta hn hb hρ hr hneq, ENNReal.toReal_ofReal hrhs_nn]

/-! ### Part 3: Full Integral Equation and System Lifting Theorems -/

private theorem measurableSet_upperHalfSpace (m : ℕ) [NeZero m] :
    MeasurableSet (upperHalfSpace m) := by
  rw [upperHalfSpace_def]
  exact (isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx m)).continuous).measurableSet

private theorem image_polarCoord_symm_upperHalfPlane :
    polarCoord.symm '' (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi) = univ ×ˢ Ioi (0 : ℝ) := by
  ext ⟨a, c⟩
  simp only [mem_image, mem_prod, mem_Ioi, mem_Ioo, mem_univ, true_and]
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨hr, hθ0, hθπ⟩, hEq⟩
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hc : r * Real.sin θ = c := congrArg Prod.snd hEq
    rw [← hc]; exact mul_pos hr hsin
  · intro hc
    have hsrc : (a, c) ∈ polarCoord.source := by
      simp only [polarCoord_source, mem_union, mem_ofPred_eq]; exact Or.inr hc.ne'
    refine ⟨polarCoord (a, c), ?_, polarCoord.left_inv hsrc⟩
    have htgt := polarCoord.map_source hsrc
    simp only [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at htgt
    refine ⟨htgt.1, ?_, htgt.2.2⟩
    have hsin_mul : (polarCoord (a, c)).1 * Real.sin (polarCoord (a, c)).2 = c :=
      congrArg Prod.snd (polarCoord.left_inv hsrc)
    have hsin_pos : 0 < Real.sin (polarCoord (a, c)).2 := by nlinarith [htgt.1]
    by_contra hle
    push Not at hle
    have hneg := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(polarCoord (a, c)).2)
      (by linarith [htgt.2.1])
    rw [Real.sin_neg] at hneg; linarith

private theorem lintegral_upperHalfPlane_polar (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in Set.univ ×ˢ Set.Ioi (0 : ℝ), g q =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal p.1 * g (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
  rw [← image_polarCoord_symm_upperHalfPlane]
  have hsub : Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono Subset.rfl (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_Ioi.prod measurableSet_Ioo)
    (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono hsub)]
  refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]; rfl

private theorem lintegral_upperHalfSpace_lift_polar [NeZero n]
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ Y in upperHalfSpace (n + 1), g Y =
      ∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
        ∫⁻ r in Ioi (0 : ℝ),
          ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal r * g (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) := by
  have hpre1 : joinLastMeasurableEquiv (n + 1) ⁻¹' upperHalfSpace (n + 1) =
      Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
    ext ⟨x, c⟩
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ioi, mem_upperHalfSpace_iff]
    rw [joinLastMeasurableEquiv_apply, joinLast_lastIdx]
  have hg1 : Measurable fun p : EuclideanSpace ℝ (Fin (n + 1 - 1)) × ℝ ↦
      g (joinLast (n + 1) p.1 p.2) :=
    hg.comp (measurable_joinLast (n + 1))
  rw [← (measurePreserving_joinLastMeasurableEquiv (n + 1)).setLIntegral_comp_preimage_emb
      (joinLastMeasurableEquiv (n + 1)).measurableEmbedding, hpre1]
  have h1 : (∫⁻ p in Set.univ ×ˢ Set.Ioi (0 : ℝ), g (joinLastMeasurableEquiv (n + 1) p)) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ c in Ioi (0 : ℝ), g (joinLast (n + 1) x c) := by
    simp only [joinLastMeasurableEquiv_apply]
    rw [Measure.volume_eq_prod, setLIntegral_prod _ hg1.aemeasurable, Measure.restrict_univ]
    rfl
  rw [h1, ← (measurePreserving_joinLastMeasurableEquiv n).lintegral_comp_emb
      (joinLastMeasurableEquiv n).measurableEmbedding]
  have hg2 : Measurable fun p : (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) × ℝ ↦
      g (joinLast2 n p.1.1 p.1.2 p.2) := by
    have hcomp := hg1.comp (((measurable_joinLast n).comp measurable_fst).prodMk measurable_snd)
    simpa only [Function.comp_def, joinLast2_def] using hcomp
  have houter_meas : Measurable fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
      ∫⁻ c in Ioi (0 : ℝ), g (joinLast2 n q.1 q.2 c) := hg2.lintegral_prod_right'
  have h2 : (∫⁻ q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ,
        ∫⁻ c in Ioi (0 : ℝ), g (joinLast (n + 1) (joinLastMeasurableEquiv n q) c)) =
      ∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
        ∫⁻ a : ℝ, ∫⁻ c in Ioi (0 : ℝ), g (joinLast2 n y' a c) := by
    simp only [joinLastMeasurableEquiv_apply, ← joinLast2_def]
    rw [Measure.volume_eq_prod, lintegral_prod _ houter_meas.aemeasurable]
  rw [h2]
  refine lintegral_congr fun y' ↦ ?_
  have hgy' : Measurable fun q : ℝ × ℝ ↦ g (joinLast2 n y' q.1 q.2) :=
    hg2.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hsplit : (∫⁻ a : ℝ, ∫⁻ c in Ioi (0 : ℝ), g (joinLast2 n y' a c)) =
      ∫⁻ q in Set.univ ×ˢ Set.Ioi (0 : ℝ), g (joinLast2 n y' q.1 q.2) := by
    rw [Measure.volume_eq_prod, setLIntegral_prod _ hgy'.aemeasurable, Measure.restrict_univ]
  rw [hsplit, lintegral_upperHalfPlane_polar]
  have hp_meas : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 * g (joinLast2 n y' (p.1 * Real.cos p.2) (p.1 * Real.sin p.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hgy'.comp continuous_polarCoord_symm.measurable)
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hp_meas.aemeasurable]

private theorem quasiMeasurePreserving_projectFromNextDim [NeZero n] :
    QuasiMeasurePreserving (projectFromNextDim (n := n))
      (volume.restrict (upperHalfSpace (n + 1))) (volume.restrict (upperHalfSpace n)) := by
  refine ⟨continuous_projectFromNextDim.measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply continuous_projectFromNextDim.measurable hs]
  have h1 : (volume.restrict (upperHalfSpace (n + 1))) (projectFromNextDim ⁻¹' s) =
      ∫⁻ Y in upperHalfSpace (n + 1),
        (projectFromNextDim ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) Y := by
    rw [lintegral_indicator (continuous_projectFromNextDim.measurable hs), setLIntegral_const,
      one_mul]
  rw [h1, lintegral_upperHalfSpace_lift_polar _
    (measurable_const.indicator (continuous_projectFromNextDim.measurable hs))]
  have hinner : ∀ (y' : EuclideanSpace ℝ (Fin (n - 1))) (r : ℝ), 0 < r →
      (∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal r *
          (projectFromNextDim ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ))) =
      ENNReal.ofReal Real.pi *
        (ENNReal.ofReal r * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (joinLast n y' r)) := fun y' r hr ↦ by
    have hcongr : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal r *
          (projectFromNextDim ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) =
        ENNReal.ofReal r * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (joinLast n y' r) := fun θ _ ↦ by
      congr 1
      by_cases hmem : joinLast n y' r ∈ s
      · have hmem' : joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ) ∈
            projectFromNextDim ⁻¹' s := by
          rw [Set.mem_preimage, projectFromNextDim_joinLast2_polar y' hr.le θ]; exact hmem
        rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
      · have hmem' : joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ) ∉
            projectFromNextDim ⁻¹' s := by
          rw [Set.mem_preimage, projectFromNextDim_joinLast2_polar y' hr.le θ]; exact hmem
        rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const,
      Real.volume_Ioo, sub_zero, mul_comm]
  have hmid :
      (∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
        ∫⁻ r in Ioi (0 : ℝ),
          ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal r *
              (projectFromNextDim ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞))
                (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ))) =
      ENNReal.ofReal Real.pi *
        ∫⁻ y in upperHalfSpace n,
          ENNReal.ofReal (y (lastIdx n)) * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
    have hpull :
        (∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
          ∫⁻ r in Ioi (0 : ℝ),
            ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
              ENNReal.ofReal r *
                (projectFromNextDim ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞))
                  (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ))) =
        ENNReal.ofReal Real.pi *
          ∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
            ∫⁻ r in Ioi (0 : ℝ),
              ENNReal.ofReal r * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (joinLast n y' r) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y' ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ hinner y' r hr
    rw [hpull]; congr 1
    have hpre : joinLastMeasurableEquiv n ⁻¹' upperHalfSpace n = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
      ext ⟨y', r⟩
      simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ioi, mem_upperHalfSpace_iff]
      rw [joinLastMeasurableEquiv_apply, joinLast_lastIdx]
    rw [← (measurePreserving_joinLastMeasurableEquiv n).setLIntegral_comp_preimage_emb
      (joinLastMeasurableEquiv n).measurableEmbedding, hpre]
    simp only [joinLastMeasurableEquiv_apply, joinLast_lastIdx]
    have hmeas_n : Measurable fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
        ENNReal.ofReal p.2 * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (joinLast n p.1 p.2) :=
      (ENNReal.measurable_ofReal.comp measurable_snd).mul
        ((measurable_const.indicator hs).comp (measurable_joinLast n))
    rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas_n.aemeasurable, Measure.restrict_univ]
  rw [hmid]
  have hzero : ∫⁻ y in upperHalfSpace n,
      ENNReal.ofReal (y (lastIdx n)) * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) y = 0 := by
    have hm : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (y (lastIdx n)) * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) y :=
      (ENNReal.measurable_ofReal.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n)).continuous.measurable).mul
        (measurable_const.indicator hs)
    rw [lintegral_eq_zero_iff hm]
    have hs0 : ∀ᵐ y ∂(volume.restrict (upperHalfSpace n)), y ∉ s := by
      rw [ae_iff]; simpa [Measure.restrict_apply hs] using h0
    filter_upwards [hs0] with y hy
    simp [indicator_of_notMem hy]
  rw [hzero, mul_zero]

/-- **Full Integral Equation Lifting Theorem**:
if $u(x) = \int_{\mathbb{R}^n_+} K_b(x,y) y_n^b h(y)\,dy$ on $\mathbb{R}^n_+$ with $n \ge 3$,
$b > 1$, and $h \ge 0$ a.e.-measurable, then the cylindrical lift $\bar{u}(X) = u(\pi(X))$
satisfies the $(n + 1)$-dimensional integral equation
$\bar{u}(X) = \int_{\mathbb{R}^{n+1}_+} K_{b-1}(X,Y) Y_{n+1}^{b-1} \bar{h}(Y)\,dY$
for every $X \in \mathbb{R}^{n+1}_+$. -/
theorem liftToNextDim_integral_eq [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 1 < b)
    {u h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_meas : AEMeasurable h (volume.restrict (upperHalfSpace n)))
    (hh_nonneg : ∀ y ∈ upperHalfSpace n, 0 ≤ h y)
    (hu_eq : ∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * h y)
        (upperHalfSpace n) volume ∧
      u x = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * h y) :
    ∀ X ∈ upperHalfSpace (n + 1),
      IntegrableOn (fun Y ↦ greenKernelK (b - 1) X Y * Y (lastIdx (n + 1)) ^ (b - 1) *
          liftToNextDim h Y) (upperHalfSpace (n + 1)) volume ∧
      liftToNextDim u X = ∫ Y in upperHalfSpace (n + 1),
        greenKernelK (b - 1) X Y * Y (lastIdx (n + 1)) ^ (b - 1) * liftToNextDim h Y := by
  intro X hX
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  let x' : EuclideanSpace ℝ (Fin (n - 1)) := dropLastCoord n (dropLastCoord (n + 1) X)
  let a₀ : ℝ := X (lastIdx n).castSucc
  let c₀ : ℝ := X (lastIdx (n + 1))
  have hc₀ : 0 < c₀ := mem_upperHalfSpace_iff.mp hX
  have hac_mem : (a₀, c₀) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) := ⟨trivial, hc₀⟩
  rw [← image_polarCoord_symm_upperHalfPlane] at hac_mem
  rcases hac_mem with ⟨⟨ρ, φ⟩, ⟨hρ, _, _⟩, hpolar_eq⟩
  have hρcos : ρ * Real.cos φ = a₀ := congrArg Prod.fst hpolar_eq
  have hρsin : ρ * Real.sin φ = c₀ := congrArg Prod.snd hpolar_eq
  have hX_eq : X = joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ) := by
    rw [hρcos, hρsin]
    ext i
    by_cases hi1 : i = lastIdx (n + 1)
    · subst hi1; simp [c₀]
    · by_cases hi2 : i = (lastIdx n).castSucc
      · subst hi2; simp [a₀]
      · have hlt : i.val < n - 1 := by
          have h1 := i.isLt
          have h2 : i.val ≠ n := fun h ↦ hi1 (by ext; rw [val_lastIdx]; simpa using h)
          have h3 : i.val ≠ n - 1 := fun h ↦
            hi2 (by ext; simp only [Fin.val_castSucc, val_lastIdx]; exact h)
          omega
        rw [joinLast2_of_lt n _ _ _ hlt]; simp [x', dropLastCoord_apply]
  have hx_eq : projectFromNextDim X = joinLast n x' ρ := by
    rw [hX_eq, projectFromNextDim_joinLast2_polar x' hρ.le φ]
  obtain ⟨hG_int, hu_val⟩ := hu_eq (projectFromNextDim X) (projectFromNextDim_mem_upperHalfSpace hX)
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun Y ↦
    greenKernelK (b - 1) X Y * Y (lastIdx (n + 1)) ^ (b - 1) * liftToNextDim h Y
  have hF_nn : ∀ Y ∈ upperHalfSpace (n + 1), 0 ≤ F Y := fun Y hY ↦
    mul_nonneg (mul_nonneg (greenKernelK_nonneg (by omega) hb1 X Y)
        (Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hY).le _))
      (hh_nonneg _ (projectFromNextDim_mem_upperHalfSpace hY))
  have hF_meas : AEStronglyMeasurable F (volume.restrict (upperHalfSpace (n + 1))) :=
    (((stronglyMeasurable_greenKernelK (b - 1) X).aestronglyMeasurable).mul
      ((((EuclideanSpace.proj (𝕜 := ℝ) (lastIdx (n + 1))).continuous.measurable.pow_const
        (b - 1)).stronglyMeasurable).aestronglyMeasurable)).mul
      (hh_meas.comp_quasiMeasurePreserving
        quasiMeasurePreserving_projectFromNextDim).aestronglyMeasurable
  let h₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ max (hh_meas.mk h y) 0
  have hh₀_meas : Measurable h₀ := (hh_meas.measurable_mk).max measurable_const
  have hh₀_nn : ∀ y, 0 ≤ h₀ y := fun y ↦ le_max_right _ _
  have hh_ae : h =ᵐ[volume.restrict (upperHalfSpace n)] h₀ := by
    filter_upwards [hh_meas.ae_eq_mk, ae_restrict_mem (measurableSet_upperHalfSpace n)] with y hy hm
    simp only [h₀, ← hy, max_eq_left (hh_nonneg y hm)]
  have hlh_ae : liftToNextDim h =ᵐ[volume.restrict (upperHalfSpace (n + 1))] liftToNextDim h₀ :=
    quasiMeasurePreserving_projectFromNextDim.ae_eq_comp hh_ae
  have hlint : ∫⁻ Y in upperHalfSpace (n + 1), ENNReal.ofReal (F Y) =
      ENNReal.ofReal (u (projectFromNextDim X)) := by
    have hcongr_F :
        (∫⁻ Y in upperHalfSpace (n + 1), ENNReal.ofReal (F Y)) =
        ∫⁻ Y in upperHalfSpace (n + 1),
          ENNReal.ofReal (greenKernelK (b - 1) X Y * Y (lastIdx (n + 1)) ^ (b - 1) *
            liftToNextDim h₀ Y) :=
      lintegral_congr_ae (hlh_ae.mono fun Y hY ↦ by simp only [F, hY])
    rw [hcongr_F]
    have hF₀_meas : Measurable fun Y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ENNReal.ofReal (greenKernelK (b - 1) X Y * Y (lastIdx (n + 1)) ^ (b - 1) *
          liftToNextDim h₀ Y) :=
      ENNReal.measurable_ofReal.comp
        ((((stronglyMeasurable_greenKernelK (b - 1) X).measurable.mul
            ((EuclideanSpace.proj (𝕜 := ℝ)
              (lastIdx (n + 1))).continuous.measurable.pow_const _))).mul
          (hh₀_meas.comp continuous_projectFromNextDim.measurable))
    rw [lintegral_upperHalfSpace_lift_polar _ hF₀_meas]
    have hstep_inner :
        (∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
          ∫⁻ r in Ioi (0 : ℝ),
            ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
              ENNReal.ofReal r *
                ENNReal.ofReal (greenKernelK (b - 1) X
                  (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) *
                  (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ) (lastIdx (n + 1))) ^ (b - 1) *
                  liftToNextDim h₀ (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)))) =
        ∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
          ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (greenKernelK b (joinLast n x' ρ) (joinLast n y' r) *
              r ^ b * h₀ (joinLast n y' r)) := by
      have hae_ne : ∀ᵐ y' : EuclideanSpace ℝ (Fin (n - 1)) ∂volume, y' ≠ x' := by
        have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
        rw [ae_iff]; simp
      refine lintegral_congr_ae (hae_ne.mono fun y' hy' ↦
        setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_)
      have hneq : joinLast n x' ρ ≠ joinLast n y' r := fun h ↦
        hy' (by simpa using (congrArg (dropLastCoord n) h).symm)
      have hpull :
          (∫⁻ θ in Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal r *
              ENNReal.ofReal (greenKernelK (b - 1) X
                (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) *
                (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ) (lastIdx (n + 1))) ^ (b - 1) *
                liftToNextDim h₀ (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)))) =
          (∫⁻ θ in Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal (greenKernelK (b - 1)
              (joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ))
              (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) *
              (r * Real.sin θ) ^ (b - 1) * r)) *
            ENNReal.ofReal (h₀ (joinLast n y' r)) := by
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
        have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        have hK_nn := greenKernelK_nonneg (by omega) hb1
          (joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ))
          (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ))
        have hprod_nn : 0 ≤ greenKernelK (b - 1)
            (joinLast2 n x' (ρ * Real.cos φ) (ρ * Real.sin φ))
            (joinLast2 n y' (r * Real.cos θ) (r * Real.sin θ)) *
            (r * Real.sin θ) ^ (b - 1) * r :=
          mul_nonneg (mul_nonneg hK_nn (Real.rpow_nonneg (mul_nonneg hr.le hsin.le) _)) hr.le
        rw [joinLast2_lastIdx, liftToNextDim_apply,
          projectFromNextDim_joinLast2_polar y' hr.le θ, hX_eq,
          ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul hprod_nn]
        congr 1; ring
      rw [hpull, lintegral_greenKernelK_lift_theta hn hb hρ hr hneq,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr.le _)
          (greenKernelK_nonneg hn hb0 _ _))]
      congr 1; ring
    rw [hstep_inner]
    have hpre_n : joinLastMeasurableEquiv n ⁻¹' upperHalfSpace n = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
      ext ⟨y', r⟩
      simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ioi, mem_upperHalfSpace_iff]
      rw [joinLastMeasurableEquiv_apply, joinLast_lastIdx]
    have hG₀_meas : Measurable fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
        ENNReal.ofReal (greenKernelK b (joinLast n x' ρ) (joinLast n p.1 p.2) *
          p.2 ^ b * h₀ (joinLast n p.1 p.2)) :=
      ENNReal.measurable_ofReal.comp
        ((((stronglyMeasurable_greenKernelK b (joinLast n x' ρ)).measurable.comp
            (measurable_joinLast n)).mul (measurable_snd.pow_const b)).mul
          (hh₀_meas.comp (measurable_joinLast n)))
    have hsplit_n :
        (∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
          ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (greenKernelK b (joinLast n x' ρ) (joinLast n y' r) *
              r ^ b * h₀ (joinLast n y' r))) =
        ∫⁻ p in Set.univ ×ˢ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (greenKernelK b (joinLast n x' ρ) (joinLast n p.1 p.2) *
            p.2 ^ b * h₀ (joinLast n p.1 p.2)) := by
      rw [Measure.volume_eq_prod, setLIntegral_prod _ hG₀_meas.aemeasurable, Measure.restrict_univ]
    rw [hsplit_n, ← hpre_n, ← hx_eq]
    have hmp_n := (measurePreserving_joinLastMeasurableEquiv n).setLIntegral_comp_preimage_emb
      (joinLastMeasurableEquiv n).measurableEmbedding
      (fun y ↦ ENNReal.ofReal (greenKernelK b (projectFromNextDim X) y *
        y (lastIdx n) ^ b * h₀ y)) (upperHalfSpace n)
    have hstep :
        (∫⁻ p in joinLastMeasurableEquiv n ⁻¹' upperHalfSpace n,
          ENNReal.ofReal (greenKernelK b (projectFromNextDim X) (joinLast n p.1 p.2) *
            p.2 ^ b * h₀ (joinLast n p.1 p.2))) =
        ∫⁻ y in upperHalfSpace n,
          ENNReal.ofReal (greenKernelK b (projectFromNextDim X) y * y (lastIdx n) ^ b * h₀ y) := by
      rw [← hmp_n]
      refine setLIntegral_congr_fun
        ((joinLastMeasurableEquiv n).measurable (measurableSet_upperHalfSpace n))
        fun ⟨y', r⟩ _ ↦ by simp [joinLastMeasurableEquiv_apply]
    have hcongr_h :
        (∫⁻ y in upperHalfSpace n,
          ENNReal.ofReal (greenKernelK b (projectFromNextDim X) y * y (lastIdx n) ^ b * h₀ y)) =
        ∫⁻ y in upperHalfSpace n,
          ENNReal.ofReal (greenKernelK b (projectFromNextDim X) y * y (lastIdx n) ^ b * h y) :=
      lintegral_congr_ae (hh_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [hstep, hcongr_h,
      ← ofReal_integral_eq_lintegral_ofReal hG_int
        (ae_restrict_of_forall_mem (measurableSet_upperHalfSpace n) fun y hy ↦
          mul_nonneg (mul_nonneg (greenKernelK_nonneg hn hb0 _ _)
            (Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy).le _)) (hh_nonneg y hy)),
      ← hu_val]
  have hfin : HasFiniteIntegral F (volume.restrict (upperHalfSpace (n + 1))) := by
    rw [hasFiniteIntegral_iff_eNorm,
      setLIntegral_congr_fun (measurableSet_upperHalfSpace (n + 1)) fun Y hY ↦
        Real.eNorm_eq_ofReal (hF_nn Y hY), hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨hF_meas, hfin⟩, ?_⟩
  have hu_nn : 0 ≤ u (projectFromNextDim X) := by
    rw [hu_val]
    exact setIntegral_nonneg (measurableSet_upperHalfSpace n) fun y hy ↦
      mul_nonneg (mul_nonneg (greenKernelK_nonneg hn hb0 _ _)
        (Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy).le _)) (hh_nonneg y hy)
  rw [liftToNextDim_apply,
    integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem (measurableSet_upperHalfSpace (n + 1)) hF_nn) hF_meas,
    hlint, ENNReal.toReal_ofReal hu_nn]

/-- **Single-Equation Dimension Lifting (Section 3, equations (3.4)–(3.6))**:
if $u$ is a positive continuous solution of the $n$-dimensional anisotropic integral equation (1.1)
with parameter $b > 1$ ($n \ge 3$), then $\bar{u}(X) = u(\pi(X))$ is a positive continuous
solution of the $(n + 1)$-dimensional anisotropic integral equation (3.6) with parameter $b - 1$. -/
theorem isPositiveIntegralSolution_liftToNextDim [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 1 < b)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsPositiveIntegralSolution b f u) :
    IsPositiveIntegralSolution (b - 1) f (liftToNextDim u) := by
  rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu ⊢
  obtain ⟨⟨hu_cont, hu_nn, hu_eq⟩, hu_pos⟩ := hu
  have hcont : ContinuousOn (liftToNextDim u) (closedUpperHalfSpace (n + 1)) :=
    hu_cont.comp continuous_projectFromNextDim.continuousOn
      (fun X _ ↦ projectFromNextDim_mem_closedUpperHalfSpace X)
  have hnn : ∀ X ∈ closedUpperHalfSpace (n + 1), 0 ≤ liftToNextDim u X := fun X _ ↦
    hu_nn _ (projectFromNextDim_mem_closedUpperHalfSpace X)
  have hpos : ∀ X ∈ closedUpperHalfSpace (n + 1), 0 < liftToNextDim u X := fun X _ ↦
    hu_pos _ (projectFromNextDim_mem_closedUpperHalfSpace X)
  have hfu_cont : ContinuousOn (fun y ↦ f (u y)) (upperHalfSpace n) :=
    hf_cont.comp (hu_cont.mono upperHalfSpace_subset_closedUpperHalfSpace)
      (fun y hy ↦ hu_nn y (upperHalfSpace_subset_closedUpperHalfSpace hy))
  have heq := liftToNextDim_integral_eq hn hb
    (hfu_cont.aestronglyMeasurable (measurableSet_upperHalfSpace n)).aemeasurable
    (fun y hy ↦ hf_nonneg _ (hu_nn y (upperHalfSpace_subset_closedUpperHalfSpace hy))) hu_eq
  exact ⟨⟨hcont, hnn, heq⟩, hpos⟩

/-- **System Dimension Lifting (Section 4, equations (4.8)–(4.9))**:
if $(u, v)$ is a positive continuous solution of the $n$-dimensional anisotropic integral
system (1.2) with parameter $b > 1$ ($n \ge 3$), then $(\bar{u}, \bar{v})$ is a positive
continuous solution of the $(n + 1)$-dimensional anisotropic integral system (4.8)–(4.9) with
parameter $b - 1$. -/
theorem isPositiveIntegralSystemSolution_liftToNextDim [NeZero n] (hn : 3 ≤ n) {b : ℝ}
    (hb : 1 < b) {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : IsPositiveIntegralSystemSolution b f g u v) :
    IsPositiveIntegralSystemSolution (b - 1) f g (liftToNextDim u) (liftToNextDim v) := by
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def] at huv ⊢
  obtain ⟨⟨hu_cont, hv_cont, huv_nn, hu_eq, hv_eq⟩, huv_pos⟩ := huv
  have hcont_u : ContinuousOn (liftToNextDim u) (closedUpperHalfSpace (n + 1)) :=
    hu_cont.comp continuous_projectFromNextDim.continuousOn
      (fun X _ ↦ projectFromNextDim_mem_closedUpperHalfSpace X)
  have hcont_v : ContinuousOn (liftToNextDim v) (closedUpperHalfSpace (n + 1)) :=
    hv_cont.comp continuous_projectFromNextDim.continuousOn
      (fun X _ ↦ projectFromNextDim_mem_closedUpperHalfSpace X)
  have hnn : ∀ X ∈ closedUpperHalfSpace (n + 1),
      0 ≤ liftToNextDim u X ∧ 0 ≤ liftToNextDim v X := fun X _ ↦
    huv_nn _ (projectFromNextDim_mem_closedUpperHalfSpace X)
  have hpos : ∀ X ∈ closedUpperHalfSpace (n + 1),
      0 < liftToNextDim u X ∧ 0 < liftToNextDim v X := fun X _ ↦
    huv_pos _ (projectFromNextDim_mem_closedUpperHalfSpace X)
  have hfv_cont : ContinuousOn (fun y ↦ f (v y)) (upperHalfSpace n) :=
    hf_cont.comp (hv_cont.mono upperHalfSpace_subset_closedUpperHalfSpace)
      (fun y hy ↦ (huv_nn y (upperHalfSpace_subset_closedUpperHalfSpace hy)).2)
  have hgu_cont : ContinuousOn (fun y ↦ g (u y)) (upperHalfSpace n) :=
    hg_cont.comp (hu_cont.mono upperHalfSpace_subset_closedUpperHalfSpace)
      (fun y hy ↦ (huv_nn y (upperHalfSpace_subset_closedUpperHalfSpace hy)).1)
  have heq_u := liftToNextDim_integral_eq hn hb
    (hfv_cont.aestronglyMeasurable (measurableSet_upperHalfSpace n)).aemeasurable
    (fun y hy ↦ hf_nonneg _ (huv_nn y (upperHalfSpace_subset_closedUpperHalfSpace hy)).2) hu_eq
  have heq_v := liftToNextDim_integral_eq hn hb
    (hgu_cont.aestronglyMeasurable (measurableSet_upperHalfSpace n)).aemeasurable
    (fun y hy ↦ hg_nonneg _ (huv_nn y (upperHalfSpace_subset_closedUpperHalfSpace hy)).1) hv_eq
  exact ⟨⟨hcont_u, hcont_v, hnn, heq_u, heq_v⟩, hpos⟩

end Papers.arxiv_2107_03902
