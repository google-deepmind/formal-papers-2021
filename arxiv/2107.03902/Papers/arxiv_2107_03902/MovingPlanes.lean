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
public import TauCeti.MeasureTheory.Integral.RieszPotential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Section 2: Symmetry of Solutions via the Method of Moving Planes

This module formalizes Section 2 (*Symmetry of solutions*, lines 198–390) of Yating Niu,
*Liouville type theorem of integral equation with anisotropic structure* (`arXiv:2107.03902v2`),
under standard Lean axioms:

- Reflection symmetries, positivity, and distance comparisons for the anisotropic Neumann Green's
  function $K_b(x,y)$ (`greenKernelK`).
- Horizontal translation invariance along $\partial \mathbb{R}^n_+$ and covariance under the
  weighted Kelvin transform $v(x) = |x|^{-(n+b-2)} u(x/|x|^2)$ (`anisotropicKelvin`).
- The upper bound $K_b(x,y) \le C_{n,b} \|x - y^*\|^{-b} \|x - y\|^{2-n}$ and
  $K_b(x,y) y_n^b \le C_{n,b} \|x - y\|^{2-n}$ from equation (2.2) (`\eqref{G2}`).
- **Lemma 2.1** (`\label{lem1}`, `lemma_2_1_reflection_identity`): moving-plane reflection integral
  identity for solutions of the Kelvin-transformed integral equation.
- Pointwise inequalities (2.5) (`\eqref{s4}`) and (2.6) (`\eqref{s5}`), Mean Value Theorem power
  estimate, and the moving-plane integral inequality on $\Sigma_\lambda^-$.
- **Lemma 2.2** (`\label{lem2}`, `lemma_2_2_moving_plane_start`) and **Lemma 2.3** (`\label{lem3}`,
  `lemma_2_3_moving_plane_critical`) via the Hardy–Littlewood–Sobolev inequality.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {n : ℕ}

/-! ### Reflection and Geometric Identities -/

theorem vertReflect_reflectCoord1 [NeZero n] (hn : 2 ≤ n) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    vertReflect (reflectCoord1 lam y) = reflectCoord1 lam (vertReflect y) := by
  have h0 : (0 : Fin n) ≠ lastIdx n := zero_ne_lastIdx hn
  have h0' : lastIdx n ≠ (0 : Fin n) := h0.symm
  ext i
  by_cases hi0 : i = 0
  · subst hi0
    simp [h0]
  · by_cases hil : i = lastIdx n
    · subst hil
      simp [h0']
    · simp [hi0, hil]

theorem vertReflect_zero_coord [NeZero n] (hn : 2 ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    vertReflect y 0 = y 0 := by
  have hne : (0 : Fin n) ≠ lastIdx n := zero_ne_lastIdx hn
  simp [vertReflect_apply, hne]

@[simp]
theorem vertReflect_zero [NeZero n] : vertReflect (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i
  by_cases hi : i = lastIdx n <;> simp [hi]

theorem vertReflect_smul [NeZero n] (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    vertReflect (c • y) = c • vertReflect y := by
  ext i
  by_cases hi : i = lastIdx n <;> simp [hi, mul_neg]

theorem vertReflect_sub [NeZero n] (x y : EuclideanSpace ℝ (Fin n)) :
    vertReflect (x - y) = vertReflect x - vertReflect y := by
  ext i
  by_cases hi : i = lastIdx n
  · simp [hi]
    ring
  · simp [hi]

theorem vertReflect_eq_self_of_mem_boundaryUpperHalfSpace [NeZero n]
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ boundaryUpperHalfSpace n) :
    vertReflect x₀ = x₀ := by
  rw [mem_boundaryUpperHalfSpace_iff] at hx₀
  ext i
  by_cases hi : i = lastIdx n
  · simp [hi, hx₀]
  · simp [hi]

theorem vertReflect_add_of_mem_boundaryUpperHalfSpace [NeZero n]
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ boundaryUpperHalfSpace n)
    (y : EuclideanSpace ℝ (Fin n)) :
    vertReflect (y + x₀) = vertReflect y + x₀ := by
  rw [mem_boundaryUpperHalfSpace_iff] at hx₀
  ext i
  by_cases hi : i = lastIdx n
  · simp [hi, hx₀]
  · simp [hi]

theorem norm_sub_vertReflect_comm [NeZero n] (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - vertReflect y‖ = ‖y - vertReflect x‖ := by
  calc
    ‖x - vertReflect y‖ = ‖vertReflect (x - vertReflect y)‖ := (norm_vertReflect _).symm
    _ = ‖vertReflect x - y‖ := by rw [vertReflect_sub, vertReflect_involutive]
    _ = ‖y - vertReflect x‖ := norm_sub_rev _ _

theorem norm_reflectCoord1_sub_reflectCoord1 [NeZero n] (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖reflectCoord1 lam x - reflectCoord1 lam y‖ = ‖x - y‖ := by
  simp only [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = 0
  · subst hi
    simp only [PiLp.sub_apply, reflectCoord1_zero, Real.norm_eq_abs, sq_abs]
    ring
  · simp [hi]

theorem norm_reflectCoord1_sub [NeZero n] (lam : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖reflectCoord1 lam x - y‖ = ‖x - reflectCoord1 lam y‖ := by
  calc
    ‖reflectCoord1 lam x - y‖ =
        ‖reflectCoord1 lam (reflectCoord1 lam x) - reflectCoord1 lam y‖ :=
      (norm_reflectCoord1_sub_reflectCoord1 lam (reflectCoord1 lam x) y).symm
    _ = ‖x - reflectCoord1 lam y‖ := by rw [reflectCoord1_involutive]

theorem norm_reflectCoord1_sub_vertReflect [NeZero n] (hn : 2 ≤ n) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖reflectCoord1 lam x - vertReflect y‖ = ‖x - vertReflect (reflectCoord1 lam y)‖ := by
  rw [norm_reflectCoord1_sub, vertReflect_reflectCoord1 hn]

theorem norm_reflectCoord1_sub_vertReflect_reflectCoord1 [NeZero n] (hn : 2 ≤ n) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖reflectCoord1 lam x - vertReflect (reflectCoord1 lam y)‖ = ‖x - vertReflect y‖ := by
  rw [vertReflect_reflectCoord1 hn, norm_reflectCoord1_sub_reflectCoord1]

theorem norm_reflectCoord1_sub_sq_sub_norm_sub_sq [NeZero n] (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖reflectCoord1 lam x - y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * (x 0 - lam) * (y 0 - lam) := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (0 : Fin n)]
  · simp only [PiLp.sub_apply, reflectCoord1_zero, Real.norm_eq_abs, sq_abs]
    ring
  · intro i _ hi
    simp [hi]
  · intro h
    exact False.elim (h (Finset.mem_univ 0))

theorem norm_sub_vertReflect_sq_sub_norm_sub_sq [NeZero n]
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - vertReflect y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * x (lastIdx n) * y (lastIdx n) := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (lastIdx n)]
  · simp only [PiLp.sub_apply, vertReflect_lastIdx, Real.norm_eq_abs, sq_abs]
    ring
  · intro i _ hi
    simp [hi]
  · intro h
    exact False.elim (h (Finset.mem_univ (lastIdx n)))

theorem norm_sub_le_norm_sub_vertReflect [NeZero n]
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedUpperHalfSpace n)
    (hy : y ∈ closedUpperHalfSpace n) :
    ‖x - y‖ ≤ ‖x - vertReflect y‖ := by
  rw [mem_closedUpperHalfSpace_iff] at hx hy
  have hsq : ‖x - y‖ ^ 2 ≤ ‖x - vertReflect y‖ ^ 2 := by
    have hdiff := norm_sub_vertReflect_sq_sub_norm_sub_sq x y
    nlinarith
  nlinarith [norm_nonneg (x - y), norm_nonneg (x - vertReflect y)]

theorem norm_sub_lt_norm_sub_vertReflect [NeZero n]
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n)
    (hy : y ∈ upperHalfSpace n) :
    ‖x - y‖ < ‖x - vertReflect y‖ := by
  rw [mem_upperHalfSpace_iff] at hx hy
  have hsq : ‖x - y‖ ^ 2 < ‖x - vertReflect y‖ ^ 2 := by
    have hdiff := norm_sub_vertReflect_sq_sub_norm_sub_sq x y
    nlinarith
  nlinarith [norm_nonneg (x - y), norm_nonneg (x - vertReflect y)]

theorem lastIdx_le_norm_sub_vertReflect [NeZero n]
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedUpperHalfSpace n)
    (hy : y ∈ closedUpperHalfSpace n) :
    y (lastIdx n) ≤ ‖x - vertReflect y‖ := by
  rw [mem_closedUpperHalfSpace_iff] at hx hy
  have hterm : (x (lastIdx n) + y (lastIdx n)) ^ 2 ≤ ‖x - vertReflect y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hmem : lastIdx n ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hle := Finset.single_le_sum (f := fun i ↦ ‖(x - vertReflect y) i‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) hmem
    simpa [PiLp.sub_apply, vertReflect_lastIdx, Real.norm_eq_abs, sq_abs, sub_neg_eq_add] using hle
  have hsq : y (lastIdx n) ^ 2 ≤ ‖x - vertReflect y‖ ^ 2 := by
    nlinarith
  nlinarith [norm_nonneg (x - vertReflect y)]

theorem norm_sub_le_norm_reflectCoord1_sub [NeZero n] {lam : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ movingHalfSpace lam)
    (hy : y ∈ movingHalfSpace lam) :
    ‖x - y‖ ≤ ‖reflectCoord1 lam x - y‖ := by
  have hx0 : lam ≤ x 0 := (mem_movingHalfSpace_iff.mp hx).2
  have hy0 : lam ≤ y 0 := (mem_movingHalfSpace_iff.mp hy).2
  have hsq : ‖x - y‖ ^ 2 ≤ ‖reflectCoord1 lam x - y‖ ^ 2 := by
    have hdiff := norm_reflectCoord1_sub_sq_sub_norm_sub_sq lam x y
    nlinarith
  nlinarith [norm_nonneg (x - y), norm_nonneg (reflectCoord1 lam x - y)]

theorem norm_sub_lt_norm_reflectCoord1_sub [NeZero n] {lam : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : lam < x 0) (hy : lam < y 0) :
    ‖x - y‖ < ‖reflectCoord1 lam x - y‖ := by
  have hsq : ‖x - y‖ ^ 2 < ‖reflectCoord1 lam x - y‖ ^ 2 := by
    have hdiff := norm_reflectCoord1_sub_sq_sub_norm_sub_sq lam x y
    nlinarith
  nlinarith [norm_nonneg (x - y), norm_nonneg (reflectCoord1 lam x - y)]

theorem norm_sub_vertReflect_le_norm_reflectCoord1_sub_vertReflect [NeZero n] (hn : 2 ≤ n)
    {lam : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ movingHalfSpace lam)
    (hy : y ∈ movingHalfSpace lam) :
    ‖x - vertReflect y‖ ≤ ‖reflectCoord1 lam x - vertReflect y‖ := by
  have hx0 : lam ≤ x 0 := (mem_movingHalfSpace_iff.mp hx).2
  have hy0 : lam ≤ (vertReflect y) 0 := by
    rw [vertReflect_zero_coord hn]
    exact (mem_movingHalfSpace_iff.mp hy).2
  have hsq : ‖x - vertReflect y‖ ^ 2 ≤ ‖reflectCoord1 lam x - vertReflect y‖ ^ 2 := by
    have hdiff := norm_reflectCoord1_sub_sq_sub_norm_sub_sq lam x (vertReflect y)
    nlinarith
  nlinarith [norm_nonneg (x - vertReflect y), norm_nonneg (reflectCoord1 lam x - vertReflect y)]

theorem norm_sub_vertReflect_lt_norm_reflectCoord1_sub_vertReflect [NeZero n] (hn : 2 ≤ n)
    {lam : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (hx : lam < x 0) (hy : lam < y 0) :
    ‖x - vertReflect y‖ < ‖reflectCoord1 lam x - vertReflect y‖ := by
  have hy0 : lam < (vertReflect y) 0 := by
    rw [vertReflect_zero_coord hn]
    exact hy
  have hsq : ‖x - vertReflect y‖ ^ 2 < ‖reflectCoord1 lam x - vertReflect y‖ ^ 2 := by
    have hdiff := norm_reflectCoord1_sub_sq_sub_norm_sub_sq lam x (vertReflect y)
    nlinarith
  nlinarith [norm_nonneg (x - vertReflect y), norm_nonneg (reflectCoord1 lam x - vertReflect y)]

theorem norm_reflectCoord1_le_norm [NeZero n] {lam : ℝ} (hlam : 0 ≤ lam)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ movingHalfSpace lam) :
    ‖reflectCoord1 lam y‖ ≤ ‖y‖ := by
  have hy0 : lam ≤ y 0 := (mem_movingHalfSpace_iff.mp hy).2
  have hdiff := norm_reflectCoord1_sub_sq_sub_norm_sub_sq lam y 0
  simp only [sub_zero, PiLp.zero_apply] at hdiff
  have hsq : ‖reflectCoord1 lam y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg (reflectCoord1 lam y), norm_nonneg y]

theorem norm_reflectCoord1_lt_norm [NeZero n] {lam : ℝ} (hlam : 0 < lam)
    {y : EuclideanSpace ℝ (Fin n)} (hy : lam < y 0) :
    ‖reflectCoord1 lam y‖ < ‖y‖ := by
  have hdiff := norm_reflectCoord1_sub_sq_sub_norm_sub_sq lam y 0
  simp only [sub_zero, PiLp.zero_apply] at hdiff
  have hsq : ‖reflectCoord1 lam y‖ ^ 2 < ‖y‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg (reflectCoord1 lam y), norm_nonneg y]

theorem norm_pos_of_mem_upperHalfSpace [NeZero n]
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ upperHalfSpace n) : 0 < ‖y‖ := by
  rw [norm_pos_iff]
  intro h
  have : y (lastIdx n) = 0 := by simp [h]
  linarith [mem_upperHalfSpace_iff.mp hy]

theorem reflectCoord1_mem_upperHalfSpace [NeZero n] (hn : 2 ≤ n) (lam : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ upperHalfSpace n) :
    reflectCoord1 lam y ∈ upperHalfSpace n := by
  rw [mem_upperHalfSpace_iff, reflectCoord1_lastIdx hn]
  exact mem_upperHalfSpace_iff.mp hy

/-! ### Reflection Symmetries, Translation Invariance, and Positivity of `greenKernelK` -/

theorem greenKernelK_comm [NeZero n] (b : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    greenKernelK b x y = greenKernelK b y x := by
  simp only [greenKernelK_def, norm_sub_rev x y, norm_sub_vertReflect_comm x y]

theorem greenKernelK_reflectCoord1_both [NeZero n] (hn : 2 ≤ n) (b lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    greenKernelK b (reflectCoord1 lam x) (reflectCoord1 lam y) = greenKernelK b x y := by
  simp only [greenKernelK_def, norm_reflectCoord1_sub_reflectCoord1,
    norm_reflectCoord1_sub_vertReflect_reflectCoord1 hn]

theorem greenKernelK_reflectCoord1_left [NeZero n] (hn : 2 ≤ n) (b lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    greenKernelK b (reflectCoord1 lam x) y = greenKernelK b x (reflectCoord1 lam y) := by
  simp only [greenKernelK_def, norm_reflectCoord1_sub, norm_reflectCoord1_sub_vertReflect hn]

theorem greenKernelK_add_right_of_mem_boundaryUpperHalfSpace [NeZero n] (b : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ boundaryUpperHalfSpace n) :
    greenKernelK b x (y + x₀) = greenKernelK b (x - x₀) y := by
  have h1 : x - (y + x₀) = x - x₀ - y := by abel
  have h2 : x - vertReflect (y + x₀) = x - x₀ - vertReflect y := by
    rw [vertReflect_add_of_mem_boundaryUpperHalfSpace hx₀]
    abel
  simp only [greenKernelK_def, h1, h2]

theorem greenKernelK_add_both_of_mem_boundaryUpperHalfSpace [NeZero n] (b : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ boundaryUpperHalfSpace n) :
    greenKernelK b (x + x₀) (y + x₀) = greenKernelK b x y := by
  rw [greenKernelK_add_right_of_mem_boundaryUpperHalfSpace b (x + x₀) y hx₀, add_sub_cancel_right]

theorem greenKernelK_nonneg [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ greenKernelK b x y := by
  rw [greenKernelK_def]
  refine mul_nonneg (greenConstD_pos hn hb).le ?_
  refine setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦ ?_
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hbase1 : 0 ≤ ‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ := by positivity
  have hbase2 : 0 ≤ τ * (1 - τ) := by positivity
  exact mul_nonneg (Real.rpow_nonneg hbase1 _) (Real.rpow_nonneg hbase2 _)

/-! ### Kelvin Inversion and Covariance of `greenKernelK` (Lines 224–231) -/

/-- Euclidean Kelvin inversion $\iota(x) = |x|^{-2} x$. -/
noncomputable def kelvinInversion
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (‖x‖ ^ 2)⁻¹ • x

theorem kelvinInversion_def (x : EuclideanSpace ℝ (Fin n)) :
    kelvinInversion x = (‖x‖ ^ 2)⁻¹ • x := by rfl

@[simp]
theorem kelvinInversion_apply (x : EuclideanSpace ℝ (Fin n)) :
    kelvinInversion x = (‖x‖ ^ 2)⁻¹ • x := by rfl

theorem norm_kelvinInversion (x : EuclideanSpace ℝ (Fin n)) :
    ‖kelvinInversion x‖ = ‖x‖⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [kelvinInversion_def, norm_smul, Real.norm_of_nonneg (by positivity), sq,
      mul_inv, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

theorem vertReflect_kelvinInversion [NeZero n] (y : EuclideanSpace ℝ (Fin n)) :
    vertReflect (kelvinInversion y) = kelvinInversion (vertReflect y) := by
  rw [kelvinInversion_def, kelvinInversion_def, vertReflect_smul, norm_vertReflect]

theorem norm_kelvinInversion_sub_sq
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖kelvinInversion x - kelvinInversion y‖ ^ 2 =
      ‖x - y‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  rw [kelvinInversion_def, kelvinInversion_def, norm_sub_sq_real, norm_sub_sq_real,
    norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
    Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
    real_inner_smul_left, real_inner_smul_right]
  field_simp [hx_pos.ne', hy_pos.ne']
  ring

theorem greenKernelK_kelvinInversion [NeZero n] (b : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    greenKernelK b (kelvinInversion x) (kelvinInversion y) =
      (‖x‖ * ‖y‖) ^ ((n : ℝ) + b - 2) * greenKernelK b x y := by
  have hy_vert : vertReflect y ≠ 0 := by
    intro h
    apply hy
    simpa using congrArg vertReflect h
  have h1 := norm_kelvinInversion_sub_sq hx hy
  have h2 : ‖kelvinInversion x - vertReflect (kelvinInversion y)‖ ^ 2 =
      ‖x - vertReflect y‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
    rw [vertReflect_kelvinInversion, norm_kelvinInversion_sub_sq hx hy_vert, norm_vertReflect]
  have hxy_pos : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  have hxy_sq_pos : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 := by positivity
  rw [greenKernelK_def, greenKernelK_def]
  have hcongr :
      (∫ τ in Ioo (0 : ℝ) 1,
        (‖kelvinInversion x - kelvinInversion y‖ ^ 2 * (1 - τ) +
          ‖kelvinInversion x - vertReflect (kelvinInversion y)‖ ^ 2 * τ) ^
            (-(((n : ℝ) + b - 2) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1)) =
      (‖x‖ * ‖y‖) ^ ((n : ℝ) + b - 2) *
        ∫ τ in Ioo (0 : ℝ) 1,
          (‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ) ^
            (-(((n : ℝ) + b - 2) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hτ0 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2.le
    have hτ1 : 0 ≤ τ := hτ.1.le
    have hbase : 0 ≤ ‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ := by positivity
    rw [h1, h2]
    have hfactor :
        ‖x - y‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) * (1 - τ) +
          ‖x - vertReflect y‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) * τ =
        (‖x‖ ^ 2 * ‖y‖ ^ 2)⁻¹ *
          (‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ) := by ring
    rw [hfactor, Real.mul_rpow (inv_nonneg.mpr hxy_sq_pos.le) hbase]
    have hpow :
        ((‖x‖ ^ 2 * ‖y‖ ^ 2)⁻¹) ^ (-(((n : ℝ) + b - 2) / 2)) =
          (‖x‖ * ‖y‖) ^ ((n : ℝ) + b - 2) := by
      have hsq_eq : ‖x‖ ^ 2 * ‖y‖ ^ 2 = (‖x‖ * ‖y‖) ^ (2 : ℝ) := by
        rw [← mul_pow, ← Real.rpow_natCast]
        norm_num
      rw [hsq_eq, Real.inv_rpow (Real.rpow_nonneg hxy_pos.le _),
        ← Real.rpow_neg (Real.rpow_nonneg hxy_pos.le _), neg_neg,
        ← Real.rpow_mul hxy_pos.le]
      ring_nf
    rw [hpow]
    ring
  rw [hcongr]
  ring

theorem kelvinSourceTerm_anisotropicKelvin (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    (f : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ≠ 0) (hu : 0 < u (kelvinInversion y)) :
    kelvinSourceTerm b (quotientNonlinearity n b f) (anisotropicKelvin b u) y =
      f (u (kelvinInversion y)) / ‖y‖ ^ ((n : ℝ) + b + 2) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hden : (n : ℝ) + b - 2 ≠ 0 := by linarith
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hprod : anisotropicKelvin b u y * ‖y‖ ^ ((n : ℝ) + b - 2) = u (kelvinInversion y) := by
    rw [anisotropicKelvin_apply, ← kelvinInversion_def, mul_right_comm,
      ← Real.rpow_add hy_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [kelvinSourceTerm_apply, hprod, quotientNonlinearity_apply, anisotropicKelvin_apply,
    ← kelvinInversion_def, Real.mul_rpow (Real.rpow_nonneg hy_pos.le _) hu.le]
  have hpow :
      (‖y‖ ^ (-((n : ℝ) + b - 2))) ^ critExp n b = ‖y‖ ^ (-((n : ℝ) + b + 2)) := by
    rw [← Real.rpow_mul hy_pos.le, critExp_def]
    congr 1
    field_simp [hden]
  have hu_pow_ne : u (kelvinInversion y) ^ critExp n b ≠ 0 :=
    (Real.rpow_pos_of_pos hu _).ne'
  rw [hpow, Real.rpow_neg hy_pos.le]
  field_simp [hu_pow_ne]

/-! ### Integrability, Monotonicity, and Upper Bound of `greenKernelK` -/

private noncomputable def greenIntegrand (n : ℕ) (b A B τ : ℝ) : ℝ :=
  (A * (1 - τ) + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1)

private theorem continuousOn_greenIntegrand {n : ℕ} {b A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ContinuousOn (greenIntegrand n b A B) (Ioo (0 : ℝ) 1) := by
  intro τ hτ
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hlin : 0 < A * (1 - τ) + B * τ := by positivity
  have hprod : 0 < τ * (1 - τ) := by positivity
  refine ContinuousWithinAt.mul ?_ ?_
  · exact (((continuousAt_const.sub continuousAt_id).const_mul A).add
      (continuousAt_id.const_mul B)).rpow_const (Or.inl hlin.ne') |>.continuousWithinAt
  · exact (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).rpow_const
      (Or.inl hprod.ne') |>.continuousWithinAt

private theorem integrableOn_greenIntegrand {n : ℕ} {b A B : ℝ}
    (hb : 0 < b) (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (greenIntegrand n b A B) (Ioo (0 : ℝ) 1) volume := by
  have hbeta : IntegrableOn (fun τ : ℝ ↦ τ ^ (b / 2 - 1) * (1 - τ) ^ (b / 2 - 1))
      (Ioo (0 : ℝ) 1) volume :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
  let m := min A B
  have hm_pos : 0 < m := lt_min hA hB
  let C := max (m ^ (-(((n : ℝ) + b - 2) / 2))) ((A + B) ^ (-(((n : ℝ) + b - 2) / 2)))
  have hdom : IntegrableOn (fun τ : ℝ ↦ C * (τ ^ (b / 2 - 1) * (1 - τ) ^ (b / 2 - 1)))
      (Ioo (0 : ℝ) 1) volume := hbeta.const_mul C
  refine hdom.mono' ((continuousOn_greenIntegrand hA hB).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hm_le : m ≤ A * (1 - τ) + B * τ := by
    have h1 : m * (1 - τ) ≤ A * (1 - τ) :=
      mul_le_mul_of_nonneg_right (min_le_left A B) hτ1.le
    have h2 : m * τ ≤ B * τ :=
      mul_le_mul_of_nonneg_right (min_le_right A B) hτ0.le
    linarith
  have h_le_AB : A * (1 - τ) + B * τ ≤ A + B := by nlinarith
  have hlin_pos : 0 < A * (1 - τ) + B * τ := lt_of_lt_of_le hm_pos hm_le
  have hpow_le : (A * (1 - τ) + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) ≤ C := by
    rcases le_or_gt (-(((n : ℝ) + b - 2) / 2)) 0 with hexp | hexp
    · refine le_trans ?_ (le_max_left _ _)
      rw [Real.rpow_neg hlin_pos.le, Real.rpow_neg hm_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _)
        (Real.rpow_le_rpow hm_pos.le hm_le (by linarith))
    · refine le_trans ?_ (le_max_right _ _)
      exact Real.rpow_le_rpow hlin_pos.le h_le_AB hexp.le
  have hnonneg : 0 ≤ greenIntegrand n b A B τ := by
    unfold greenIntegrand
    exact mul_nonneg (Real.rpow_nonneg hlin_pos.le _) (Real.rpow_nonneg (by positivity) _)
  rw [Real.norm_of_nonneg hnonneg]
  unfold greenIntegrand
  rw [Real.mul_rpow hτ0.le hτ1.le]
  exact mul_le_mul_of_nonneg_right hpow_le
    (mul_nonneg (Real.rpow_nonneg hτ0.le _) (Real.rpow_nonneg hτ1.le _))

theorem greenKernelK_reflectCoord1_le [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    {lam : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ movingHalfSpace lam)
    (hy : y ∈ movingHalfSpace lam) (hxy : x ≠ y) :
    greenKernelK b (reflectCoord1 lam x) y ≤ greenKernelK b x y := by
  have hn2 : 2 ≤ n := by omega
  have hA1 : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
  have hAB : ‖x - y‖ ≤ ‖reflectCoord1 lam x - y‖ :=
    norm_sub_le_norm_reflectCoord1_sub hx hy
  have hA2 : 0 < ‖reflectCoord1 lam x - y‖ ^ 2 := by
    have : 0 < ‖reflectCoord1 lam x - y‖ := lt_of_lt_of_le (norm_sub_pos_iff.mpr hxy) hAB
    exact sq_pos_of_pos this
  have hB1_pos : 0 < ‖x - vertReflect y‖ :=
    lt_of_le_of_lt (norm_nonneg (x - y))
      (norm_sub_lt_norm_sub_vertReflect (movingHalfSpace_subset_upperHalfSpace lam hx)
        (movingHalfSpace_subset_upperHalfSpace lam hy))
  have hB1 : 0 < ‖x - vertReflect y‖ ^ 2 := sq_pos_of_pos hB1_pos
  have hBB : ‖x - vertReflect y‖ ≤ ‖reflectCoord1 lam x - vertReflect y‖ :=
    norm_sub_vertReflect_le_norm_reflectCoord1_sub_vertReflect hn2 hx hy
  have hB2 : 0 < ‖reflectCoord1 lam x - vertReflect y‖ ^ 2 :=
    sq_pos_of_pos (lt_of_lt_of_le hB1_pos hBB)
  rw [greenKernelK_def, greenKernelK_def]
  refine mul_le_mul_of_nonneg_left ?_ (greenConstD_pos hn hb).le
  refine setIntegral_mono_on
    (integrableOn_greenIntegrand hb hA2 hB2)
    (integrableOn_greenIntegrand hb hA1 hB1)
    measurableSet_Ioo fun τ hτ ↦ ?_
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hsqA : ‖x - y‖ ^ 2 ≤ ‖reflectCoord1 lam x - y‖ ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have hsqB : ‖x - vertReflect y‖ ^ 2 ≤ ‖reflectCoord1 lam x - vertReflect y‖ ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have hlin_le :
      ‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ ≤
        ‖reflectCoord1 lam x - y‖ ^ 2 * (1 - τ) +
          ‖reflectCoord1 lam x - vertReflect y‖ ^ 2 * τ := by nlinarith
  have hlin_pos : 0 < ‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ := by positivity
  have hlin_pos2 :
      0 < ‖reflectCoord1 lam x - y‖ ^ 2 * (1 - τ) +
        ‖reflectCoord1 lam x - vertReflect y‖ ^ 2 * τ := lt_of_lt_of_le hlin_pos hlin_le
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hexp : 0 ≤ ((n : ℝ) + b - 2) / 2 := by linarith
  have hrpow :
      (‖reflectCoord1 lam x - y‖ ^ 2 * (1 - τ) +
        ‖reflectCoord1 lam x - vertReflect y‖ ^ 2 * τ) ^ (-(((n : ℝ) + b - 2) / 2)) ≤
      (‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ) ^ (-(((n : ℝ) + b - 2) / 2)) := by
    rw [Real.rpow_neg hlin_pos2.le, Real.rpow_neg hlin_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlin_pos _)
      (Real.rpow_le_rpow hlin_pos.le hlin_le hexp)
  exact mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (by positivity) _)

theorem greenKernelK_reflectCoord1_lt [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    {lam : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ movingHalfSpace lam)
    (hy : y ∈ movingHalfSpace lam) (hx0 : lam < x 0) (hy0 : lam < y 0) (hxy : x ≠ y) :
    greenKernelK b (reflectCoord1 lam x) y < greenKernelK b x y := by
  have hn2 : 2 ≤ n := by omega
  have hA1 : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
  have hAB : ‖x - y‖ < ‖reflectCoord1 lam x - y‖ :=
    norm_sub_lt_norm_reflectCoord1_sub hx0 hy0
  have hA2 : 0 < ‖reflectCoord1 lam x - y‖ ^ 2 :=
    sq_pos_of_pos (lt_trans (norm_sub_pos_iff.mpr hxy) hAB)
  have hB1_pos : 0 < ‖x - vertReflect y‖ :=
    lt_of_le_of_lt (norm_nonneg (x - y))
      (norm_sub_lt_norm_sub_vertReflect (movingHalfSpace_subset_upperHalfSpace lam hx)
        (movingHalfSpace_subset_upperHalfSpace lam hy))
  have hB1 : 0 < ‖x - vertReflect y‖ ^ 2 := sq_pos_of_pos hB1_pos
  have hBB : ‖x - vertReflect y‖ < ‖reflectCoord1 lam x - vertReflect y‖ :=
    norm_sub_vertReflect_lt_norm_reflectCoord1_sub_vertReflect hn2 hx0 hy0
  have hB2 : 0 < ‖reflectCoord1 lam x - vertReflect y‖ ^ 2 :=
    sq_pos_of_pos (lt_trans hB1_pos hBB)
  rw [greenKernelK_def, greenKernelK_def]
  refine mul_lt_mul_of_pos_left ?_ (greenConstD_pos hn hb)
  have hInt1 := integrableOn_greenIntegrand (n := n) hb hA2 hB2
  have hInt2 := integrableOn_greenIntegrand (n := n) hb hA1 hB1
  have hsub_int : IntegrableOn
      (fun τ ↦ greenIntegrand n b (‖x - y‖ ^ 2) (‖x - vertReflect y‖ ^ 2) τ -
        greenIntegrand n b (‖reflectCoord1 lam x - y‖ ^ 2)
          (‖reflectCoord1 lam x - vertReflect y‖ ^ 2) τ)
      (Ioo (0 : ℝ) 1) volume := hInt2.sub hInt1
  rw [← sub_pos]
  change 0 < (∫ τ in Ioo (0 : ℝ) 1,
      greenIntegrand n b (‖x - y‖ ^ 2) (‖x - vertReflect y‖ ^ 2) τ) -
    ∫ τ in Ioo (0 : ℝ) 1,
      greenIntegrand n b (‖reflectCoord1 lam x - y‖ ^ 2)
        (‖reflectCoord1 lam x - vertReflect y‖ ^ 2) τ
  rw [← integral_sub hInt2 hInt1]
  have hpos_on : ∀ τ ∈ Ioo (0 : ℝ) 1,
      0 < greenIntegrand n b (‖x - y‖ ^ 2) (‖x - vertReflect y‖ ^ 2) τ -
        greenIntegrand n b (‖reflectCoord1 lam x - y‖ ^ 2)
          (‖reflectCoord1 lam x - vertReflect y‖ ^ 2) τ := by
    intro τ hτ
    have hτ0 : 0 < τ := hτ.1
    have hτ1 : 0 < 1 - τ := sub_pos.mpr hτ.2
    have hsqA : ‖x - y‖ ^ 2 < ‖reflectCoord1 lam x - y‖ ^ 2 := by
      nlinarith [norm_nonneg (x - y), norm_nonneg (reflectCoord1 lam x - y)]
    have hsqB : ‖x - vertReflect y‖ ^ 2 < ‖reflectCoord1 lam x - vertReflect y‖ ^ 2 := by
      nlinarith [norm_nonneg (x - vertReflect y), norm_nonneg (reflectCoord1 lam x - vertReflect y)]
    have hlin_lt :
        ‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ <
          ‖reflectCoord1 lam x - y‖ ^ 2 * (1 - τ) +
            ‖reflectCoord1 lam x - vertReflect y‖ ^ 2 * τ := by nlinarith
    have hlin_pos : 0 < ‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ := by positivity
    have hlin_pos2 :
        0 < ‖reflectCoord1 lam x - y‖ ^ 2 * (1 - τ) +
          ‖reflectCoord1 lam x - vertReflect y‖ ^ 2 * τ := lt_trans hlin_pos hlin_lt
    have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hexp : 0 < ((n : ℝ) + b - 2) / 2 := by linarith
    have hrpow :
        (‖reflectCoord1 lam x - y‖ ^ 2 * (1 - τ) +
          ‖reflectCoord1 lam x - vertReflect y‖ ^ 2 * τ) ^ (-(((n : ℝ) + b - 2) / 2)) <
        (‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ) ^ (-(((n : ℝ) + b - 2) / 2)) := by
      rw [Real.rpow_neg hlin_pos2.le, Real.rpow_neg hlin_pos.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hlin_pos _)
        (Real.rpow_lt_rpow hlin_pos.le hlin_lt hexp)
    unfold greenIntegrand
    rw [sub_pos]
    exact mul_lt_mul_of_pos_right hrpow (Real.rpow_pos_of_pos (by positivity) _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ (hpos_on τ hτ).le) hsub_int]
  have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support
      (fun τ ↦ greenIntegrand n b (‖x - y‖ ^ 2) (‖x - vertReflect y‖ ^ 2) τ -
        greenIntegrand n b (‖reflectCoord1 lam x - y‖ ^ 2)
          (‖reflectCoord1 lam x - vertReflect y‖ ^ 2) τ) ∩ Ioo 0 1 :=
    fun τ hτ ↦ ⟨(hpos_on τ hτ).ne', hτ⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  simp

private theorem rpow_le_one_add_two_rpow {b u : ℝ} (hu_low : 1 / 2 ≤ u) (hu_high : u ≤ 1) :
    u ^ (b / 2 - 1) ≤ 1 + (2 : ℝ) ^ (1 - b / 2) := by
  have hu_pos : 0 < u := by linarith
  have h2_pos : 0 < (2 : ℝ) ^ (1 - b / 2) := Real.rpow_pos_of_pos two_pos _
  rcases le_or_gt 0 (b / 2 - 1) with hexp | hexp
  · have h1 : u ^ (b / 2 - 1) ≤ (1 : ℝ) ^ (b / 2 - 1) :=
      Real.rpow_le_rpow hu_pos.le hu_high hexp
    rw [Real.one_rpow] at h1
    linarith
  · have hexp' : 0 ≤ 1 - b / 2 := by linarith
    have heq : b / 2 - 1 = -(1 - b / 2) := by ring
    have h1 : u ^ (b / 2 - 1) ≤ (1 / 2 : ℝ) ^ (b / 2 - 1) := by
      rw [heq, Real.rpow_neg hu_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hu_low hexp')
    have h2 : (1 / 2 : ℝ) ^ (b / 2 - 1) = (2 : ℝ) ^ (1 - b / 2) := by
      rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
      congr 1
      ring
    linarith

private theorem greenIntegrand_le_sum {n : ℕ} {b A B τ : ℝ} (hn : 3 ≤ n) (hb : 0 < b)
    (hA : 0 < A) (hAB : A ≤ B) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    greenIntegrand n b A B τ ≤
      (2 : ℝ) ^ (((n : ℝ) + b - 2) / 2) * (1 + (2 : ℝ) ^ (1 - b / 2)) *
        ((A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1) +
          A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) * (1 - τ) ^ (b / 2 - 1)) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hexp : 0 < ((n : ℝ) + b - 2) / 2 := by linarith
  let C₀ := (2 : ℝ) ^ (((n : ℝ) + b - 2) / 2) * (1 + (2 : ℝ) ^ (1 - b / 2))
  have hC₀ : 0 < C₀ := by positivity
  have hterm1_nonneg :
      0 ≤ (A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1) := by positivity
  have hterm2_nonneg :
      0 ≤ A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) * (1 - τ) ^ (b / 2 - 1) := by positivity
  unfold greenIntegrand
  rw [Real.mul_rpow hτ0.le hτ1.le]
  rcases le_or_gt τ (1 / 2) with hhalf | hhalf
  · have h1τ_bound : (1 - τ) ^ (b / 2 - 1) ≤ 1 + (2 : ℝ) ^ (1 - b / 2) :=
      rpow_le_one_add_two_rpow (by linarith) (by linarith)
    have hlin_ge : (A + B * τ) / 2 ≤ A * (1 - τ) + B * τ := by nlinarith
    have hlin_pos1 : 0 < (A + B * τ) / 2 := by positivity
    have hlin_pos2 : 0 < A * (1 - τ) + B * τ := lt_of_lt_of_le hlin_pos1 hlin_ge
    have hrpow :
        (A * (1 - τ) + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) ≤
          (2 : ℝ) ^ (((n : ℝ) + b - 2) / 2) *
            (A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) := by
      have h1 : (A * (1 - τ) + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) ≤
          ((A + B * τ) / 2) ^ (-(((n : ℝ) + b - 2) / 2)) := by
        rw [Real.rpow_neg hlin_pos2.le, Real.rpow_neg hlin_pos1.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlin_pos1 _)
          (Real.rpow_le_rpow hlin_pos1.le hlin_ge hexp.le)
      have h2 : ((A + B * τ) / 2) ^ (-(((n : ℝ) + b - 2) / 2)) =
          (2 : ℝ) ^ (((n : ℝ) + b - 2) / 2) *
            (A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_neg, mul_comm]
      exact h1.trans_eq h2
    have hmul :
        (A * (1 - τ) + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) *
          (τ ^ (b / 2 - 1) * (1 - τ) ^ (b / 2 - 1)) ≤
        C₀ * ((A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1)) := by
      calc
        (A * (1 - τ) + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) *
            (τ ^ (b / 2 - 1) * (1 - τ) ^ (b / 2 - 1)) =
          ((A * (1 - τ) + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * (1 - τ) ^ (b / 2 - 1)) *
            τ ^ (b / 2 - 1) := by ring
        _ ≤ ((2 : ℝ) ^ (((n : ℝ) + b - 2) / 2) *
              (A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) *
              (1 + (2 : ℝ) ^ (1 - b / 2))) * τ ^ (b / 2 - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hτ0.le _)
          exact mul_le_mul hrpow h1τ_bound (Real.rpow_nonneg hτ1.le _) (by positivity)
        _ = C₀ * ((A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1)) := by ring
    linarith [mul_nonneg hC₀.le hterm2_nonneg]
  · have hτ_bound : τ ^ (b / 2 - 1) ≤ 1 + (2 : ℝ) ^ (1 - b / 2) :=
      rpow_le_one_add_two_rpow hhalf.le hτ.2.le
    have hlin_ge : B / 2 ≤ A * (1 - τ) + B * τ := by nlinarith
    have hlin_pos1 : 0 < B / 2 := by positivity
    have hlin_pos2 : 0 < A * (1 - τ) + B * τ := lt_of_lt_of_le hlin_pos1 hlin_ge
    have hB_split :
        B ^ (-(((n : ℝ) + b - 2) / 2)) ≤
          A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) := by
      have hsplit : (-(((n : ℝ) + b - 2) / 2)) = -(((n : ℝ) - 2) / 2) + -(b / 2) := by ring
      rw [hsplit, Real.rpow_add hB]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hB.le _)
      rw [Real.rpow_neg hB.le, Real.rpow_neg hA.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hA _)
        (Real.rpow_le_rpow hA.le hAB (by linarith))
    have hrpow :
        (A * (1 - τ) + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) ≤
          (2 : ℝ) ^ (((n : ℝ) + b - 2) / 2) *
            (A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2))) := by
      have h1 : (A * (1 - τ) + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) ≤
          (B / 2) ^ (-(((n : ℝ) + b - 2) / 2)) := by
        rw [Real.rpow_neg hlin_pos2.le, Real.rpow_neg hlin_pos1.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlin_pos1 _)
          (Real.rpow_le_rpow hlin_pos1.le hlin_ge hexp.le)
      have h2 : (B / 2) ^ (-(((n : ℝ) + b - 2) / 2)) =
          (2 : ℝ) ^ (((n : ℝ) + b - 2) / 2) * B ^ (-(((n : ℝ) + b - 2) / 2)) := by
        rw [div_eq_mul_inv, Real.mul_rpow hB.le (by positivity),
          Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_neg, mul_comm]
      exact (h1.trans_eq h2).trans
        (mul_le_mul_of_nonneg_left hB_split (Real.rpow_nonneg two_pos.le _))
    have hmul :
        (A * (1 - τ) + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) *
          (τ ^ (b / 2 - 1) * (1 - τ) ^ (b / 2 - 1)) ≤
        C₀ * (A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) * (1 - τ) ^ (b / 2 - 1)) := by
      calc
        (A * (1 - τ) + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) *
            (τ ^ (b / 2 - 1) * (1 - τ) ^ (b / 2 - 1)) =
          ((A * (1 - τ) + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1)) *
            (1 - τ) ^ (b / 2 - 1) := by ring
        _ ≤ ((2 : ℝ) ^ (((n : ℝ) + b - 2) / 2) *
              (A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2))) *
              (1 + (2 : ℝ) ^ (1 - b / 2))) * (1 - τ) ^ (b / 2 - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hτ1.le _)
          exact mul_le_mul hrpow hτ_bound (Real.rpow_nonneg hτ0.le _) (by positivity)
        _ = C₀ * (A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) * (1 - τ) ^ (b / 2 - 1)) := by
          ring
    linarith [mul_nonneg hC₀.le hterm1_nonneg]

private theorem add_mul_rpow_mul_rpow_scale {n : ℕ} {b A B τ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hτ : 0 < τ) :
    (A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1) =
      A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) * (B / A) *
        (((B / A) * τ) ^ (b / 2 - 1) * (1 + (B / A) * τ) ^ (-(b / 2 + ((n : ℝ) - 2) / 2))) := by
  have h1 : A + B * τ = A * (1 + (B / A) * τ) := by
    field_simp [hA.ne']
  have h2 : ((B / A) * τ) ^ (b / 2 - 1) = (B / A) ^ (b / 2 - 1) * τ ^ (b / 2 - 1) :=
    Real.mul_rpow (by positivity) hτ.le
  have h3 : (B / A) ^ (b / 2 - 1) = B ^ (b / 2 - 1) * A ^ (-(b / 2 - 1)) := by
    rw [div_eq_mul_inv, Real.mul_rpow hB.le (inv_nonneg.mpr hA.le),
      Real.inv_rpow hA.le, ← Real.rpow_neg hA.le]
  have h4 : -(((n : ℝ) + b - 2) / 2) = -(b / 2 + ((n : ℝ) - 2) / 2) := by ring
  rw [h1, Real.mul_rpow hA.le (by positivity), h4, h2, h3]
  have hA_comb :
      A ^ (-(b / 2 + ((n : ℝ) - 2) / 2)) =
        A ^ (-(((n : ℝ) - 2) / 2)) * A⁻¹ * A ^ (-(b / 2 - 1)) := by
    rw [← Real.rpow_neg_one A, ← Real.rpow_add hA, ← Real.rpow_add hA]
    congr 1
    ring
  have hB_comb :
      B ^ (-(b / 2)) * B * B ^ (b / 2 - 1) = 1 := by
    nth_rw 2 [← Real.rpow_one B]
    rw [← Real.rpow_add hB, ← Real.rpow_add hB]
    have : -(b / 2) + 1 + (b / 2 - 1) = 0 := by ring
    rw [this, Real.rpow_zero]
  rw [hA_comb]
  calc
    A ^ (-(((n : ℝ) - 2) / 2)) * A⁻¹ * A ^ (-(b / 2 - 1)) *
        (1 + B / A * τ) ^ (-(b / 2 + ((n : ℝ) - 2) / 2)) * τ ^ (b / 2 - 1) =
      A ^ (-(((n : ℝ) - 2) / 2)) * (B ^ (-(b / 2)) * B * B ^ (b / 2 - 1)) * A⁻¹ *
        A ^ (-(b / 2 - 1)) *
        (1 + B / A * τ) ^ (-(b / 2 + ((n : ℝ) - 2) / 2)) * τ ^ (b / 2 - 1) := by
      rw [hB_comb, mul_one]
    _ = A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) * (B / A) *
        (B ^ (b / 2 - 1) * A ^ (-(b / 2 - 1)) * τ ^ (b / 2 - 1) *
          (1 + B / A * τ) ^ (-(b / 2 + ((n : ℝ) - 2) / 2))) := by
      rw [div_eq_mul_inv]
      ring

/-- Explicit upper-bound constant $C_{n,b} > 0$ for $K_b(x,y)$ in equation (2.2) (`\eqref{G2}`,
line 213). -/
noncomputable def greenUpperBoundConst (n : ℕ) (b : ℝ) : ℝ :=
  greenConstD n b *
    (2 : ℝ) ^ (((n : ℝ) + b - 2) / 2) * (1 + (2 : ℝ) ^ (1 - b / 2)) *
    (ProbabilityTheory.beta (b / 2) (((n : ℝ) - 2) / 2) +
      (∫ τ in Ioo (0 : ℝ) 1, (1 - τ) ^ (b / 2 - 1)) + 1)

theorem greenUpperBoundConst_pos {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 0 < b) :
    0 < greenUpperBoundConst n b := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hD : 0 < greenConstD n b := greenConstD_pos hn hb
  have hbeta_int :
      0 ≤ ∫ x in Ioi (0 : ℝ),
        x ^ (b / 2 - 1) * (1 + x) ^ (-(b / 2 + ((n : ℝ) - 2) / 2)) := by
    refine setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    positivity
  rw [TauCeti.integral_rpow_mul_one_add_rpow (by linarith) (by linarith)] at hbeta_int
  have hI2 : 0 ≤ ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) ^ (b / 2 - 1) :=
    setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦
      Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _
  rw [greenUpperBoundConst]
  positivity

/-- **Green Kernel Upper Bound** (equation (2.2) `\eqref{G2}` for $\gamma = 0$, lines 213 &
312–315):
For $n \ge 3$, $b > 0$, and $x, y \in \overline{\mathbb{R}^n_+}$ with $x \ne y$,
$$K_b(x,y) \le C_{n,b} \|x - y^*\|^{-b} \|x - y\|^{2 - n}.$$ -/
theorem greenKernelK_le_const_mul [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedUpperHalfSpace n)
    (hy : y ∈ closedUpperHalfSpace n) (hxy : x ≠ y) :
    greenKernelK b x y ≤
      greenUpperBoundConst n b * ‖x - vertReflect y‖ ^ (-b) * ‖x - y‖ ^ (2 - (n : ℝ)) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  let A := ‖x - y‖ ^ 2
  let B := ‖x - vertReflect y‖ ^ 2
  have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hA : 0 < A := sq_pos_of_pos hxy_pos
  have hle_norm : ‖x - y‖ ≤ ‖x - vertReflect y‖ := norm_sub_le_norm_sub_vertReflect hx hy
  have hxy_vert_pos : 0 < ‖x - vertReflect y‖ := lt_of_lt_of_le hxy_pos hle_norm
  have hAB : A ≤ B := sq_le_sq.mpr
    (by rwa [abs_of_nonneg hxy_pos.le, abs_of_nonneg hxy_vert_pos.le])
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  let Φ : ℝ → ℝ := fun u ↦ u ^ (b / 2 - 1) * (1 + u) ^ (-(b / 2 + ((n : ℝ) - 2) / 2))
  have hΦ_int : IntegrableOn Φ (Ioi (0 : ℝ)) volume :=
    TauCeti.integrableOn_rpow_mul_one_add_rpow (by linarith) (by linarith)
  have hΦ_comp_Ioi : IntegrableOn (fun τ ↦ Φ ((B / A) * τ)) (Ioi (0 : ℝ)) volume := by
    rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff Φ 0 (div_pos hB hA), mul_zero]
    exact hΦ_int
  have hterm1_int_Ioi :
      IntegrableOn (fun τ : ℝ ↦ (A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1))
        (Ioi (0 : ℝ)) volume := by
    refine IntegrableOn.congr_fun
      (hΦ_comp_Ioi.const_mul (A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) * (B / A)))
      (fun τ hτ ↦ (add_mul_rpow_mul_rpow_scale hA hB hτ).symm) measurableSet_Ioi
  have hterm1_int :
      IntegrableOn (fun τ : ℝ ↦ (A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1))
        (Ioo (0 : ℝ) 1) volume :=
    hterm1_int_Ioi.mono_set Ioo_subset_Ioi_self
  have h1τ_int : IntegrableOn (fun τ : ℝ ↦ (1 - τ) ^ (b / 2 - 1)) (Ioo (0 : ℝ) 1) volume := by
    have h0 := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1) (b := b / 2) |>.mpr
      ⟨one_pos, by linarith⟩
    refine h0.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioo
    simp
  have hterm2_int :
      IntegrableOn
        (fun τ : ℝ ↦ A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) * (1 - τ) ^ (b / 2 - 1))
        (Ioo (0 : ℝ) 1) volume :=
    h1τ_int.const_mul (A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)))
  let C₀ := (2 : ℝ) ^ (((n : ℝ) + b - 2) / 2) * (1 + (2 : ℝ) ^ (1 - b / 2))
  have hdom_int :
      IntegrableOn
        (fun τ : ℝ ↦ C₀ * ((A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1) +
          A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) * (1 - τ) ^ (b / 2 - 1)))
        (Ioo (0 : ℝ) 1) volume :=
    (hterm1_int.add hterm2_int).const_mul C₀
  have hint_le :
      (∫ τ in Ioo (0 : ℝ) 1, greenIntegrand n b A B τ) ≤
        C₀ * ((∫ τ in Ioo (0 : ℝ) 1,
            (A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1)) +
          A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) *
            ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) ^ (b / 2 - 1)) := by
    calc
      (∫ τ in Ioo (0 : ℝ) 1, greenIntegrand n b A B τ) ≤
          ∫ τ in Ioo (0 : ℝ) 1,
            C₀ * ((A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1) +
              A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) * (1 - τ) ^ (b / 2 - 1)) :=
        setIntegral_mono_on (integrableOn_greenIntegrand hb hA hB) hdom_int
          measurableSet_Ioo fun τ hτ ↦ greenIntegrand_le_sum hn hb hA hAB hτ
      _ = C₀ * ((∫ τ in Ioo (0 : ℝ) 1,
            (A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1)) +
          A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) *
            ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) ^ (b / 2 - 1)) := by
        rw [MeasureTheory.integral_const_mul, integral_add hterm1_int hterm2_int,
          MeasureTheory.integral_const_mul]
  have hterm1_eval :
      (∫ τ in Ioo (0 : ℝ) 1, (A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1)) ≤
        A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) *
          ProbabilityTheory.beta (b / 2) (((n : ℝ) - 2) / 2) := by
    calc
      (∫ τ in Ioo (0 : ℝ) 1, (A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1)) ≤
          ∫ τ in Ioi (0 : ℝ), (A + B * τ) ^ (-(((n : ℝ) + b - 2) / 2)) * τ ^ (b / 2 - 1) := by
        refine setIntegral_mono_set hterm1_int_Ioi
          (ae_restrict_of_forall_mem measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by positivity)
          (Eventually.of_forall Ioo_subset_Ioi_self)
      _ = ∫ τ in Ioi (0 : ℝ),
          (A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) * (B / A)) * Φ ((B / A) * τ) :=
        setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦
          add_mul_rpow_mul_rpow_scale hA hB hτ
      _ = A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) *
          ProbabilityTheory.beta (b / 2) (((n : ℝ) - 2) / 2) := by
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_comp_mul_left_Ioi Φ 0 (div_pos hB hA), mul_zero,
          smul_eq_mul,
          TauCeti.integral_rpow_mul_one_add_rpow (by linarith) (by linarith)]
        have hBA : B / A ≠ 0 := (div_pos hB hA).ne'
        field_simp [hBA]
  have hA_pow : A ^ (-(((n : ℝ) - 2) / 2)) = ‖x - y‖ ^ (2 - (n : ℝ)) := by
    dsimp [A]
    rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hxy_pos.le]
    congr 1
    ring
  have hB_pow : B ^ (-(b / 2)) = ‖x - vertReflect y‖ ^ (-b) := by
    dsimp [B]
    rw [← Real.rpow_natCast ‖x - vertReflect y‖ 2, ← Real.rpow_mul hxy_vert_pos.le]
    congr 1
    ring
  have hAB_pos : 0 ≤ A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)) := by positivity
  rw [greenKernelK_def, greenUpperBoundConst, ← hA_pow, ← hB_pow]
  change greenConstD n b * (∫ τ in Ioo (0 : ℝ) 1, greenIntegrand n b A B τ) ≤ _
  have hcomb :
      (∫ τ in Ioo (0 : ℝ) 1, greenIntegrand n b A B τ) ≤
        C₀ * (ProbabilityTheory.beta (b / 2) (((n : ℝ) - 2) / 2) +
          (∫ τ in Ioo (0 : ℝ) 1, (1 - τ) ^ (b / 2 - 1)) + 1) *
          (A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2))) := by
    have hC₀_pos : 0 ≤ C₀ := by positivity
    nlinarith
  have hD_pos : 0 ≤ greenConstD n b := (greenConstD_pos hn hb).le
  calc
    greenConstD n b * (∫ τ in Ioo (0 : ℝ) 1, greenIntegrand n b A B τ) ≤
        greenConstD n b * (C₀ * (ProbabilityTheory.beta (b / 2) (((n : ℝ) - 2) / 2) +
          (∫ τ in Ioo (0 : ℝ) 1, (1 - τ) ^ (b / 2 - 1)) + 1) *
          (A ^ (-(((n : ℝ) - 2) / 2)) * B ^ (-(b / 2)))) :=
      mul_le_mul_of_nonneg_left hcomb hD_pos
    _ = greenConstD n b * (2 : ℝ) ^ (((n : ℝ) + b - 2) / 2) * (1 + (2 : ℝ) ^ (1 - b / 2)) *
        (ProbabilityTheory.beta (b / 2) (((n : ℝ) - 2) / 2) +
          (∫ τ in Ioo (0 : ℝ) 1, (1 - τ) ^ (b / 2 - 1)) + 1) *
        B ^ (-(b / 2)) * A ^ (-(((n : ℝ) - 2) / 2)) := by
      dsimp [C₀]
      ring

/-- Weighted Green kernel bound from lines 312–315:
Since $y_n^b / \|x - y^*\|^b \le 1$ on $\overline{\mathbb{R}^n_+}$, for all
$x, y \in \overline{\mathbb{R}^n_+}$ with $x \ne y$,
$$K_b(x,y) y_n^b \le C_{n,b} \|x - y\|^{2 - n}.$$ -/
theorem greenKernelK_mul_lastIdx_rpow_le [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedUpperHalfSpace n)
    (hy : y ∈ closedUpperHalfSpace n) (hxy : x ≠ y) :
    greenKernelK b x y * y (lastIdx n) ^ b ≤
      greenUpperBoundConst n b * ‖x - y‖ ^ (2 - (n : ℝ)) := by
  have hy_nonneg : 0 ≤ y (lastIdx n) := mem_closedUpperHalfSpace_iff.mp hy
  have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hvert_pos : 0 < ‖x - vertReflect y‖ :=
    lt_of_lt_of_le hxy_pos (norm_sub_le_norm_sub_vertReflect hx hy)
  have hyn_le : y (lastIdx n) ≤ ‖x - vertReflect y‖ :=
    lastIdx_le_norm_sub_vertReflect hx hy
  have hratio : ‖x - vertReflect y‖ ^ (-b) * y (lastIdx n) ^ b ≤ 1 := by
    rw [Real.rpow_neg hvert_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hvert_pos b), mul_one]
    exact Real.rpow_le_rpow hy_nonneg hyn_le hb.le
  calc
    greenKernelK b x y * y (lastIdx n) ^ b ≤
        (greenUpperBoundConst n b * ‖x - vertReflect y‖ ^ (-b) * ‖x - y‖ ^ (2 - (n : ℝ))) *
          y (lastIdx n) ^ b :=
      mul_le_mul_of_nonneg_right (greenKernelK_le_const_mul hn hb hx hy hxy)
        (Real.rpow_nonneg hy_nonneg b)
    _ = greenUpperBoundConst n b * ‖x - y‖ ^ (2 - (n : ℝ)) *
        (‖x - vertReflect y‖ ^ (-b) * y (lastIdx n) ^ b) := by ring
    _ ≤ greenUpperBoundConst n b * ‖x - y‖ ^ (2 - (n : ℝ)) * 1 := by
      refine mul_le_mul_of_nonneg_left hratio ?_
      exact mul_nonneg (greenUpperBoundConst_pos hn hb).le (Real.rpow_nonneg hxy_pos.le _)
    _ = greenUpperBoundConst n b * ‖x - y‖ ^ (2 - (n : ℝ)) := mul_one _

end Papers.arxiv_2107_03902
