module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Syahreza Fadhilla, Bobby Eka Gunara,
   Ardian Nata Atmaja, "BPS Skyrmions of Generalized Skyrme Model In Higher Dimensions",
   arXiv:2108.08694 (v3), https://arxiv.org/abs/2108.08694. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.PolysphericalCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2108_08694.EvenPolysphericalChart
public import Papers.arxiv_2108_08694.TensorCalculusBridge

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Odd-Dimensional Polyspherical Regular-Patch Chart (`d = 2N + 1`)

Smooth regular-patch forward coordinate map `oddCoordMap` and explicit right-inverse chart
`oddChart` on the open patch `oddChartDomain N φ₀ ⊆ EuclideanSpace ℝ (Fin (2 * N + 1))` for
Appendix B.1 of `arXiv:2108.08694v3`:

- Smoothness `contDiff_oddCoordMap`, `contDiffAt_oddChart`, and mutual patch inversion
  `oddCoordMap_oddChart` and `oddChart_oddCoordMap`.
- Tangent Jacobian matrix `coordTangentMatrix_oddCoordMap_col`, orthogonal metric identity
  `transpose_mul_coordTangentMatrix_oddCoordMap` on
  `Geometry.Polyspherical.polysphericalMetricOddDiag`, and volume-element factorization
  `prod_oddCoordMetricDiag`.
-/

public section

noncomputable section

open Finset Set
open scoped ContDiff Matrix Topology InnerProductSpace

namespace Papers.arxiv_2108_08694

open Geometry.Polyspherical

/-! ### 1. Regular-Patch Odd Polyspherical Chart -/

section OddPolysphericalChart

/-- Open regular coordinate patch around reference azimuthal angles `φ₀ : Fin N → ℝ` in odd
spatial dimension `2 * N + 1` (covering `θ₀ ∈ (0, π)`, and when `N = 0`, `x 0 > 0`). -/
def oddChartDomain (N : ℕ) (φ₀ : Fin N → ℝ) : Set (EuclideanSpace ℝ (Fin (2 * N + 1))) :=
  {x | (N = 0 → 0 < x 0) ∧ ∀ i : Fin N, 0 < Real.cos (φ₀ i) * x ⟨2 * i.val + 1, by omega⟩ +
    Real.sin (φ₀ i) * x ⟨2 * i.val + 2, by omega⟩}

theorem isOpen_oddChartDomain (N : ℕ) (φ₀ : Fin N → ℝ) : IsOpen (oddChartDomain N φ₀) := by
  have h1 : IsOpen {x : EuclideanSpace ℝ (Fin (2 * N + 1)) | N = 0 → 0 < x 0} := by
    by_cases hN : N = 0
    · have hset : {x : EuclideanSpace ℝ (Fin (2 * N + 1)) | N = 0 → 0 < x 0} =
          (EuclideanSpace.proj (0 : Fin (2 * N + 1)) :
            EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ) ⁻¹' Set.Ioi 0 := by
        ext x; simp [hN]
      rw [hset]
      exact isOpen_Ioi.preimage (EuclideanSpace.proj (0 : Fin (2 * N + 1)) :
        EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).continuous
    · have hset : {x : EuclideanSpace ℝ (Fin (2 * N + 1)) | N = 0 → 0 < x 0} = Set.univ := by
        ext x; simp [hN]
      rw [hset]; exact isOpen_univ
  have h2 : IsOpen (⋂ i : Fin N, (fun x : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
      Real.cos (φ₀ i) * x ⟨2 * i.val + 1, by omega⟩ +
      Real.sin (φ₀ i) * x ⟨2 * i.val + 2, by omega⟩) ⁻¹' Set.Ioi 0) := by
    refine isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage ?_
    exact (continuous_const.mul (EuclideanSpace.proj _ :
      EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).continuous).add
      (continuous_const.mul (EuclideanSpace.proj _ :
      EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).continuous)
  have hset : oddChartDomain N φ₀ =
      {x : EuclideanSpace ℝ (Fin (2 * N + 1)) | N = 0 → 0 < x 0} ∩
      ⋂ i : Fin N, (fun x : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
        Real.cos (φ₀ i) * x ⟨2 * i.val + 1, by omega⟩ +
        Real.sin (φ₀ i) * x ⟨2 * i.val + 2, by omega⟩) ⁻¹' Set.Ioi 0 := by
    ext x; simp [oddChartDomain]
  rw [hset]; exact h1.inter h2

/-- Odd planar radius `ρ_i = √(x_{2i+1}² + x_{2i+2}²)`. -/
def ρOdd {N : ℕ} (x : EuclideanSpace ℝ (Fin (2 * N + 1))) (i : Fin N) : ℝ :=
  Real.sqrt (x ⟨2 * i.val + 1, by omega⟩ ^ 2 + x ⟨2 * i.val + 2, by omega⟩ ^ 2)

/-- Odd tail squared sum `∑_{i ≥ k} ρ_i²`. -/
def tailSumSqOdd {N : ℕ} (x : EuclideanSpace ℝ (Fin (2 * N + 1))) (k : ℕ) : ℝ :=
  ∑ i : Fin N with k ≤ i.val,
    (x ⟨2 * i.val + 1, by omega⟩ ^ 2 + x ⟨2 * i.val + 2, by omega⟩ ^ 2)

/-- Odd inverse radial coordinate `r = √(∑ x_k²)`. -/
def rOddChart {N : ℕ} (x : EuclideanSpace ℝ (Fin (2 * N + 1))) : ℝ :=
  Real.sqrt (∑ k : Fin (2 * N + 1), x k ^ 2)

/-- Odd inverse polar coordinates: `θ_0 = π/2 - arctan(x_0 / √(∑ ρ_i²)) ∈ (0, π)`,
`θ_{b+1} = arctan(√(tailSumSq(b + 1)) / ρ_b) ∈ (0, π/2)`. -/
def θOddChart {N : ℕ} (x : EuclideanSpace ℝ (Fin (2 * N + 1))) (a : Fin N) : ℝ :=
  if h0 : a.val = 0 then Real.pi / 2 - Real.arctan (x 0 / Real.sqrt (tailSumSqOdd x 0))
  else Real.arctan (Real.sqrt (tailSumSqOdd x a.val) / ρOdd x ⟨a.val - 1, by omega⟩)

/-- Odd inverse azimuthal coordinates `φ_i = atan2Rot (φ₀ i) x_{2i+1} x_{2i+2}`. -/
def φOddChart (N : ℕ) (φ₀ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin (2 * N + 1)))
    (i : Fin N) : ℝ :=
  atan2Rot (φ₀ i) (x ⟨2 * i.val + 1, by omega⟩) (x ⟨2 * i.val + 2, by omega⟩)

/-- Forward odd polyspherical coordinate map on packed vector `(r, θ, φ)`. -/
def oddCoordMap (N : ℕ) (u : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  polysphericalOdd N (u 0) (fun a ↦ u ⟨a.val + 1, by omega⟩)
    (fun i ↦ u ⟨i.val + (N + 1), by omega⟩)

/-- Regular-patch inverse chart `Ψ_odd` on `EuclideanSpace ℝ (Fin (2 * N + 1))`. -/
def oddChart (N : ℕ) (φ₀ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  WithLp.toLp 2 fun k : Fin (2 * N + 1) ↦
    if h0 : k.val = 0 then rOddChart x
    else if h : k.val < N + 1 then θOddChart x ⟨k.val - 1, by omega⟩
    else φOddChart N φ₀ x ⟨k.val - (N + 1), by omega⟩

private lemma pair_sum_eq_sum_even_aux {N : ℕ} (f : Fin (2 * N) → ℝ) :
    ∑ i : Fin N, (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) =
      ∑ k : Fin (2 * N), f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hfin : ∀ g : Fin (2 * (N + 1)) → ℝ,
        ∑ k : Fin (2 * (N + 1)), g k =
          (∑ k : Fin (2 * N), g ⟨k.val, by omega⟩) +
            (g ⟨2 * N, by omega⟩ + g ⟨2 * N + 1, by omega⟩) := fun g ↦ by
      let e1 : Fin (2 * (N + 1)) ≃ Fin ((2 * N + 1) + 1) := finCongr (by omega)
      have h1 := Fintype.sum_equiv e1 g (fun k ↦ g ⟨k.val, by omega⟩) fun k ↦ rfl
      rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hs : (∑ x : Fin (2 * N), g ⟨x.castSucc.castSucc.val, by omega⟩) =
          ∑ k : Fin (2 * N), g ⟨k.val, by omega⟩ := rfl
      have ha : g ⟨(Fin.last (2 * N)).castSucc.val, by omega⟩ = g ⟨2 * N, by omega⟩ := rfl
      have hb : g ⟨(Fin.last (2 * N + 1)).val, by omega⟩ = g ⟨2 * N + 1, by omega⟩ := rfl
      rw [hs, ha, hb]; ring
    rw [Fin.sum_univ_castSucc, hfin f, ← ih (fun k ↦ f ⟨k.val, by omega⟩)]
    rfl

private lemma pair_sum_eq_sum_odd {N : ℕ} (f : Fin (2 * N + 1) → ℝ) :
    f 0 + ∑ i : Fin N, (f ⟨2 * i.val + 1, by omega⟩ + f ⟨2 * i.val + 2, by omega⟩) =
      ∑ k : Fin (2 * N + 1), f k := by
  rw [Fin.sum_univ_succ]; congr 1
  exact pair_sum_eq_sum_even_aux (fun k : Fin (2 * N) ↦ f k.succ)

private lemma ρOdd_pos_of_mem {N : ℕ} {φ₀ : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hx : x ∈ oddChartDomain N φ₀) (i : Fin N) : 0 < ρOdd x i := by
  have hi := hx.2 i
  have hsq : (Real.cos (φ₀ i) * x ⟨2 * i.val + 1, by omega⟩ +
      Real.sin (φ₀ i) * x ⟨2 * i.val + 2, by omega⟩) ^ 2 +
      (-Real.sin (φ₀ i) * x ⟨2 * i.val + 1, by omega⟩ +
      Real.cos (φ₀ i) * x ⟨2 * i.val + 2, by omega⟩) ^ 2 =
      x ⟨2 * i.val + 1, by omega⟩ ^ 2 + x ⟨2 * i.val + 2, by omega⟩ ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (φ₀ i)
    linear_combination (x ⟨2 * i.val + 1, by omega⟩ ^ 2 + x ⟨2 * i.val + 2, by omega⟩ ^ 2) * h1
  refine Real.sqrt_pos.mpr ?_
  rw [← hsq]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hi) (sq_nonneg _)

private lemma tailSumSqOdd_pos_of_mem {N : ℕ} {φ₀ : Fin N → ℝ}
    {x : EuclideanSpace ℝ (Fin (2 * N + 1))} (hx : x ∈ oddChartDomain N φ₀)
    {k : ℕ} (hk : k < N) : 0 < tailSumSqOdd x k := by
  refine Finset.sum_pos' (fun i _ ↦ by positivity) ⟨⟨k, hk⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, ?_⟩
  have hpos := ρOdd_pos_of_mem hx ⟨k, hk⟩
  have hsq : ρOdd x ⟨k, hk⟩ ^ 2 =
      x ⟨2 * k + 1, by omega⟩ ^ 2 + x ⟨2 * k + 2, by omega⟩ ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [← hsq]; exact sq_pos_of_pos hpos

private lemma tailSumSqOdd_step {N : ℕ} (x : EuclideanSpace ℝ (Fin (2 * N + 1)))
    {k : ℕ} (hk : k < N) :
    tailSumSqOdd x k = ρOdd x ⟨k, hk⟩ ^ 2 + tailSumSqOdd x (k + 1) := by
  have hsplit : (Finset.univ.filter fun i : Fin N ↦ k ≤ i.val) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin N ↦ k + 1 ≤ i.val) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [tailSumSqOdd, hsplit, Finset.sum_insert (by simp), ← tailSumSqOdd, ρOdd,
    Real.sq_sqrt (by positivity)]

private lemma tailSumSqOdd_last {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    tailSumSqOdd x (N - 1) = ρOdd x ⟨N - 1, by omega⟩ ^ 2 := by
  have hempty : (Finset.univ.filter fun i : Fin N ↦ N - 1 + 1 ≤ i.val) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; have := i.isLt; omega
  have h := tailSumSqOdd_step x (by omega : N - 1 < N)
  rw [h, tailSumSqOdd, hempty, Finset.sum_empty, add_zero]

private lemma sum_sq_odd_eq {N : ℕ} (x : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    ∑ k : Fin (2 * N + 1), x k ^ 2 = x 0 ^ 2 + tailSumSqOdd x 0 := by
  rw [tailSumSqOdd, Finset.filter_true_of_mem (fun i _ ↦ Nat.zero_le _)]
  exact (pair_sum_eq_sum_odd (fun k ↦ x k ^ 2)).symm

/-- `oddCoordMap N` is `C^∞` everywhere on `EuclideanSpace ℝ (Fin (2 * N + 1))`. -/
theorem contDiff_oddCoordMap (N : ℕ) : ContDiff ℝ ⊤ (oddCoordMap N) := by
  refine (EuclideanSpace.equiv (Fin (2 * N + 1)) ℝ).symm.toContinuousLinearMap.contDiff.comp ?_
  rw [contDiff_pi]; intro k
  let L : EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun a : Fin N ↦ EuclideanSpace.proj ⟨a.val + 1, by omega⟩)
  have hμ : ∀ j : Fin (N + 1), ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
      polysphericalCosineOdd N (fun a ↦ u ⟨a.val + 1, by omega⟩) j) := fun j ↦ by
    have hcomp : (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
        polysphericalCosineOdd N (fun a ↦ u ⟨a.val + 1, by omega⟩) j) =
        (fun θ : EuclideanSpace ℝ (Fin N) ↦ hypersphericalDirection N θ j) ∘ L := by
      ext u; simp [polysphericalCosineOdd_def, L]
    rw [hcomp]; exact (contDiff_hypersphericalDirection N j).comp L.contDiff
  have hr : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ u 0) :=
    (EuclideanSpace.proj (0 : Fin (2 * N + 1)) :
      EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).contDiff
  by_cases h0 : k.val = 0
  · have hk0 : k = 0 := Fin.ext h0; subst hk0
    have hfun : (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ oddCoordMap N u 0) = fun u ↦
        u 0 * polysphericalCosineOdd N (fun a ↦ u ⟨a.val + 1, by omega⟩) 0 := by
      ext u; exact polysphericalOdd_apply_zero N _ _ _
    change ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ oddCoordMap N u 0)
    rw [hfun]; exact hr.mul (hμ 0)
  · have hk := k.isLt; rcases Nat.even_or_odd' (k.val - 1) with ⟨i, hi | hi⟩
    · have hi2 : 2 * i + 1 < 2 * N + 1 := by omega
      have hkeq : k = ⟨2 * i + 1, hi2⟩ := Fin.ext (by dsimp; omega)
      have hi_lt : i < N := by omega
      rw [hkeq]
      have hfun : (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
          oddCoordMap N u ⟨2 * i + 1, hi2⟩) = fun u ↦
          u 0 * polysphericalCosineOdd N (fun a ↦ u ⟨a.val + 1, by omega⟩)
            (⟨i, hi_lt⟩ : Fin N).succ * Real.cos (u ⟨i + (N + 1), by omega⟩) := by
        ext u; exact polysphericalOdd_apply_even N _ _ _ ⟨i, hi_lt⟩
      change ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
        oddCoordMap N u ⟨2 * i + 1, hi2⟩)
      rw [hfun]
      have hφ : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
          Real.cos (u ⟨i + (N + 1), by omega⟩)) :=
        (EuclideanSpace.proj (⟨i + (N + 1), by omega⟩ : Fin (2 * N + 1)) :
          EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).contDiff.cos
      exact (hr.mul (hμ _)).mul hφ
    · have hi2 : 2 * i + 2 < 2 * N + 1 := by omega
      have hkeq : k = ⟨2 * i + 2, hi2⟩ := Fin.ext (by dsimp; omega)
      have hi_lt : i < N := by omega
      rw [hkeq]
      have hfun : (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
          oddCoordMap N u ⟨2 * i + 2, hi2⟩) = fun u ↦
          u 0 * polysphericalCosineOdd N (fun a ↦ u ⟨a.val + 1, by omega⟩)
            (⟨i, hi_lt⟩ : Fin N).succ * Real.sin (u ⟨i + (N + 1), by omega⟩) := by
        ext u; exact polysphericalOdd_apply_odd N _ _ _ ⟨i, hi_lt⟩
      change ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
        oddCoordMap N u ⟨2 * i + 2, hi2⟩)
      rw [hfun]
      have hφ : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
          Real.sin (u ⟨i + (N + 1), by omega⟩)) :=
        (EuclideanSpace.proj (⟨i + (N + 1), by omega⟩ : Fin (2 * N + 1)) :
          EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).contDiff.sin
      exact (hr.mul (hμ _)).mul hφ

/-- `oddChart N φ₀` is `C^∞` at every point in `oddChartDomain`. -/
theorem contDiffAt_oddChart {N : ℕ} (φ₀ : Fin N → ℝ)
    {x : EuclideanSpace ℝ (Fin (2 * N + 1))} (hx : x ∈ oddChartDomain N φ₀) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (oddChart N φ₀) x := by
  refine ((EuclideanSpace.equiv (Fin (2 * N + 1)) ℝ).symm.toContinuousLinearMap
    ).contDiff.contDiffAt.comp x ?_
  rw [contDiffAt_pi]; intro k
  have hp : ∀ m : Fin (2 * N + 1),
      ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ y m) x :=
    fun m ↦ (EuclideanSpace.proj m :
      EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).contDiff.contDiffAt
  have hk := k.isLt; by_cases h0 : k.val = 0
  · dsimp only [oddChart, WithLp.ofLp_toLp]; simp only [h0, ↓reduceDIte, rOddChart]
    have hsum : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
        ∑ m : Fin (2 * N + 1), y m ^ 2) x := ContDiffAt.sum fun m _ ↦ (hp m).pow 2
    have hne : ∑ m : Fin (2 * N + 1), x m ^ 2 ≠ 0 := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [pow_ne_zero 2 (hx.1 rfl).ne']
      · rw [sum_sq_odd_eq]; exact (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (tailSumSqOdd_pos_of_mem hx hN)).ne'
    exact (Real.contDiffAt_sqrt hne).comp x hsum
  · by_cases hlt : k.val < N + 1
    · dsimp only [oddChart, WithLp.ofLp_toLp]; simp only [h0, hlt, ↓reduceDIte]
      set a : Fin N := ⟨k.val - 1, by omega⟩
      by_cases ha0 : a.val = 0
      · simp only [θOddChart, ha0, ↓reduceDIte]
        have htail : ContDiffAt ℝ n (fun y ↦ Real.sqrt (tailSumSqOdd y 0)) x := by
          have hsum : ContDiffAt ℝ n (fun y ↦ tailSumSqOdd y 0) x :=
            ContDiffAt.sum fun i _ ↦ ((hp _).pow 2).add ((hp _).pow 2)
          exact (Real.contDiffAt_sqrt (tailSumSqOdd_pos_of_mem hx (ha0 ▸ a.isLt)).ne').comp x hsum
        exact contDiffAt_const.sub ((Real.contDiff_arctan.contDiffAt).comp x
          ((hp 0).div htail
            (Real.sqrt_pos.mpr (tailSumSqOdd_pos_of_mem hx (ha0 ▸ a.isLt))).ne'))
      · simp only [θOddChart, ha0, ↓reduceDIte]
        have htail : ContDiffAt ℝ n (fun y ↦ Real.sqrt (tailSumSqOdd y a.val)) x := by
          have hsum : ContDiffAt ℝ n (fun y ↦ tailSumSqOdd y a.val) x :=
            ContDiffAt.sum fun i _ ↦ ((hp _).pow 2).add ((hp _).pow 2)
          exact (Real.contDiffAt_sqrt (tailSumSqOdd_pos_of_mem hx a.isLt).ne').comp x hsum
        have hρ : ContDiffAt ℝ n (fun y ↦ ρOdd y ⟨a.val - 1, by omega⟩) x := by
          have hsum : ContDiffAt ℝ n (fun y ↦
              y ⟨2 * (a.val - 1) + 1, by omega⟩ ^ 2 +
              y ⟨2 * (a.val - 1) + 2, by omega⟩ ^ 2) x :=
            ((hp _).pow 2).add ((hp _).pow 2)
          have hsq : ρOdd x ⟨a.val - 1, by omega⟩ ^ 2 =
              x ⟨2 * (a.val - 1) + 1, by omega⟩ ^ 2 +
              x ⟨2 * (a.val - 1) + 2, by omega⟩ ^ 2 := Real.sq_sqrt (by positivity)
          have hne : x ⟨2 * (a.val - 1) + 1, by omega⟩ ^ 2 +
              x ⟨2 * (a.val - 1) + 2, by omega⟩ ^ 2 ≠ 0 := by
            rw [← hsq]; exact pow_ne_zero 2 (ρOdd_pos_of_mem hx _).ne'
          exact (Real.contDiffAt_sqrt hne).comp x hsum
        exact (Real.contDiff_arctan.contDiffAt).comp x
          (htail.div hρ (ρOdd_pos_of_mem hx _).ne')
    · dsimp only [oddChart, WithLp.ofLp_toLp]; simp only [h0, hlt, ↓reduceDIte, φOddChart]
      exact contDiffAt_atan2Rot (hp _) (hp _) (hx.2 _)

/-- Right-inverse identity `oddCoordMap N (oddChart N φ₀ x) = x` on `oddChartDomain N φ₀`. -/
theorem oddCoordMap_oddChart {N : ℕ} (φ₀ : Fin N → ℝ)
    {x : EuclideanSpace ℝ (Fin (2 * N + 1))} (hx : x ∈ oddChartDomain N φ₀) :
    oddCoordMap N (oddChart N φ₀ x) = x := by
  let u := oddChart N φ₀ x
  have hu0 : u 0 = rOddChart x := by
    dsimp only [u, oddChart, WithLp.ofLp_toLp]
    simp only [Fin.val_zero, ↓reduceDIte]
  have huθ : ∀ a : Fin N, u ⟨a.val + 1, by omega⟩ = θOddChart x a := fun a ↦ by
    have ha := a.isLt
    dsimp only [u, oddChart, WithLp.ofLp_toLp]
    split_ifs <;> first | contradiction | omega | rfl
  have huφ : ∀ i : Fin N, u ⟨i.val + (N + 1), by omega⟩ = φOddChart N φ₀ x i := fun i ↦ by
    have hi := i.isLt
    dsimp only [u, oddChart, WithLp.ofLp_toLp]
    split_ifs <;> first | contradiction | omega | (congr 1; exact Fin.ext (by simp))
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext k; have hk0 : k = 0 := Fin.ext (by omega); subst hk0
    rw [oddCoordMap, polysphericalOdd_apply_zero, polysphericalCosineOdd_def,
      hypersphericalDirection_zero, mul_one, hu0, rOddChart, Fin.sum_univ_one]
    exact Real.sqrt_sq (hx.1 rfl).le
  · have hS0_pos : 0 < Real.sqrt (tailSumSqOdd x 0) :=
      Real.sqrt_pos.mpr (tailSumSqOdd_pos_of_mem hx hN)
    have hr_pos : 0 < rOddChart x := by
      rw [rOddChart, sum_sq_odd_eq]
      exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (tailSumSqOdd_pos_of_mem hx hN))
    have hr_eq : rOddChart x = Real.sqrt (Real.sqrt (tailSumSqOdd x 0) ^ 2 + x 0 ^ 2) := by
      rw [rOddChart, sum_sq_odd_eq, Real.sq_sqrt (tailSumSqOdd_pos_of_mem hx hN).le, add_comm]
    have hsqrt_div : Real.sqrt (1 + (x 0 / Real.sqrt (tailSumSqOdd x 0)) ^ 2) =
        rOddChart x / Real.sqrt (tailSumSqOdd x 0) := by
      rw [show 1 + (x 0 / Real.sqrt (tailSumSqOdd x 0)) ^ 2 =
          (Real.sqrt (tailSumSqOdd x 0) ^ 2 + x 0 ^ 2) / Real.sqrt (tailSumSqOdd x 0) ^ 2 by
          field_simp [hS0_pos.ne'],
        Real.sqrt_div (by positivity), Real.sqrt_sq hS0_pos.le, ← hr_eq]
    have hcos0 : Real.cos (θOddChart x ⟨0, hN⟩) = x 0 / rOddChart x := by
      simp only [θOddChart, ↓reduceDIte, Real.cos_pi_div_two_sub, Real.sin_arctan, hsqrt_div]
      field_simp [hS0_pos.ne', hr_pos.ne']
    have hsin0 : Real.sin (θOddChart x ⟨0, hN⟩) =
        Real.sqrt (tailSumSqOdd x 0) / rOddChart x := by
      simp only [θOddChart, ↓reduceDIte, Real.sin_pi_div_two_sub, Real.cos_arctan, hsqrt_div]
      field_simp [hS0_pos.ne', hr_pos.ne']
    have hcos_succ : ∀ b : Fin (N - 1), Real.cos (θOddChart x ⟨b.val + 1, by omega⟩) =
        ρOdd x ⟨b.val, by omega⟩ / Real.sqrt (tailSumSqOdd x b.val) := fun b ↦ by
      have hb := b.isLt
      simp only [θOddChart, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      rw [cos_arctan_div (ρOdd_pos_of_mem hx _),
        Real.sq_sqrt (tailSumSqOdd_pos_of_mem hx (by omega)).le, ← tailSumSqOdd_step x (by omega)]
    have hsin_succ : ∀ b : Fin (N - 1), Real.sin (θOddChart x ⟨b.val + 1, by omega⟩) =
        Real.sqrt (tailSumSqOdd x (b.val + 1)) / Real.sqrt (tailSumSqOdd x b.val) := fun b ↦ by
      have hb := b.isLt
      simp only [θOddChart, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      rw [sin_arctan_div (ρOdd_pos_of_mem hx _),
        Real.sq_sqrt (tailSumSqOdd_pos_of_mem hx (by omega)).le, ← tailSumSqOdd_step x (by omega)]
    have hsin_prod : ∀ k : ℕ, 1 ≤ k → k ≤ N →
        (∏ b : Fin N with b.val < k, Real.sin (θOddChart x b)) =
          Real.sqrt (tailSumSqOdd x (k - 1)) / rOddChart x := fun k hk1 hkN ↦ by
      induction k with
      | zero => omega
      | succ k' ih =>
        rcases Nat.eq_zero_or_pos k' with rfl | hk'pos
        · have hflt : (Finset.univ.filter fun b : Fin N ↦ b.val < 1) = {⟨0, hN⟩} := by
            ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          rw [hflt, Finset.prod_singleton, Nat.sub_self, hsin0]
        · have hsplit : (Finset.univ.filter fun b : Fin N ↦ b.val < k' + 1) =
              insert ⟨k', by omega⟩ (Finset.univ.filter fun b : Fin N ↦ b.val < k') := by
            ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          rw [hsplit, Finset.prod_insert (by simp), ih hk'pos (by omega)]
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk'pos.ne'
          have hbe : (⟨k', by omega⟩ : Fin N) = ⟨m + 1, by omega⟩ := Fin.ext hm
          rw [hbe, hsin_succ ⟨m, by omega⟩, show k' - 1 = m by omega,
            show k' + 1 - 1 = m + 1 by omega]
          have hm_ne : Real.sqrt (tailSumSqOdd x m) ≠ 0 :=
            (Real.sqrt_pos.mpr (tailSumSqOdd_pos_of_mem hx (by omega))).ne'
          field_simp [hm_ne]
    have hrμ0 : rOddChart x * polysphericalCosineOdd N (fun a ↦ u ⟨a.val + 1, by omega⟩) 0 =
        x 0 := by
      simp_rw [polysphericalCosineOdd_def, huθ]
      rw [hypersphericalDirection_eq_prod_of_lt _ hN]
      have hempty : (Finset.univ.filter fun b : Fin N ↦ b.val < (0 : Fin (N + 1)).val) = ∅ := by
        ext b; simp
      rw [hempty, Finset.prod_empty, one_mul,
        show (⟨(0 : Fin (N + 1)).val, hN⟩ : Fin N) = ⟨0, hN⟩ from rfl, hcos0,
        mul_div_cancel₀ _ hr_pos.ne']
    have hrμ_succ : ∀ i : Fin N, rOddChart x * polysphericalCosineOdd N
        (fun a ↦ u ⟨a.val + 1, by omega⟩) i.succ = ρOdd x i := fun i ↦ by
      simp_rw [polysphericalCosineOdd_def, huθ]
      have hisv : i.succ.val = i.val + 1 := rfl
      by_cases hi : i.succ.val < N
      · rw [hypersphericalDirection_eq_prod_of_lt _ hi,
          hsin_prod i.succ.val (by omega) hi.le]
        have hbe : (⟨i.succ.val, hi⟩ : Fin N) = ⟨i.val + 1, by omega⟩ := Fin.ext hisv
        rw [hbe, hcos_succ ⟨i.val, by omega⟩, show i.succ.val - 1 = i.val by rfl]
        have hm_ne : Real.sqrt (tailSumSqOdd x i.val) ≠ 0 :=
          (Real.sqrt_pos.mpr (tailSumSqOdd_pos_of_mem hx i.isLt)).ne'
        field_simp [hr_pos.ne', hm_ne]
      · have his : i.succ = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        have hie : i = ⟨N - 1, by omega⟩ := Fin.ext (by
          have h1 := congrArg Fin.val his; simp only [Fin.val_succ] at h1; dsimp; omega)
        rw [his, hypersphericalDirection_last,
          show (∏ b : Fin N, Real.sin (θOddChart x b)) =
              ∏ b : Fin N with b.val < N, Real.sin (θOddChart x b) from by
            congr 1; ext b; simp,
          hsin_prod N hN le_rfl, tailSumSqOdd_last hN x, Real.sqrt_sq (ρOdd_pos_of_mem hx _).le,
          ← hie]
        exact mul_div_cancel₀ _ hr_pos.ne'
    ext k
    by_cases h0 : k.val = 0
    · have hk0 : k = 0 := Fin.ext h0; subst hk0
      rw [oddCoordMap, polysphericalOdd_apply_zero, hu0, hrμ0]
    · have hk := k.isLt; rcases Nat.even_or_odd' (k.val - 1) with ⟨i, hi | hi⟩
      · have hi2 : 2 * i + 1 < 2 * N + 1 := by omega
        have hkeq : k = ⟨2 * i + 1, hi2⟩ := Fin.ext (by dsimp; omega)
        have hi_lt : i < N := by omega
        rw [hkeq, oddCoordMap, polysphericalOdd_apply_even _ _ _ _ ⟨i, hi_lt⟩, hu0,
          hrμ_succ ⟨i, hi_lt⟩, huφ, φOddChart, cos_atan2Rot (hx.2 ⟨i, hi_lt⟩)]
        exact mul_div_cancel₀ _ (ρOdd_pos_of_mem hx ⟨i, hi_lt⟩).ne'
      · have hi2 : 2 * i + 2 < 2 * N + 1 := by omega
        have hkeq : k = ⟨2 * i + 2, hi2⟩ := Fin.ext (by dsimp; omega)
        have hi_lt : i < N := by omega
        rw [hkeq, oddCoordMap, polysphericalOdd_apply_odd _ _ _ _ ⟨i, hi_lt⟩, hu0,
          hrμ_succ ⟨i, hi_lt⟩, huφ, φOddChart, sin_atan2Rot (hx.2 ⟨i, hi_lt⟩)]
        exact mul_div_cancel₀ _ (ρOdd_pos_of_mem hx ⟨i, hi_lt⟩).ne'

/-- `oddCoordMap N u₀` lies in `oddChartDomain N φ₀` and is inverted by `oddChart N φ₀` when
`0 < r₀`, `θ₀ 0 ∈ (0, π)`, and `θ₀ b.succ ∈ (0, π / 2)`. -/
theorem oddChart_oddCoordMap {N : ℕ} {r₀ : ℝ} {θ₀ : Fin N → ℝ} {φ₀ : Fin N → ℝ}
    (hr₀ : 0 < r₀) (hθ₀0 : ∀ h0 : 0 < N, θ₀ ⟨0, h0⟩ ∈ Set.Ioo 0 Real.pi)
    (hθ₀s : ∀ b : Fin (N - 1), θ₀ ⟨b.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let u₀ : EuclideanSpace ℝ (Fin (2 * N + 1)) := WithLp.toLp 2 fun k ↦
      if h0 : k.val = 0 then r₀
      else if h : k.val < N + 1 then θ₀ ⟨k.val - 1, by omega⟩
      else φ₀ ⟨k.val - (N + 1), by omega⟩
    let x₀ := oddCoordMap N u₀
    x₀ ∈ oddChartDomain N φ₀ ∧ oddChart N φ₀ x₀ = u₀ := by
  intro u₀ x₀
  have hu0 : u₀ 0 = r₀ := by
    dsimp only [u₀, WithLp.ofLp_toLp]
    simp only [Fin.val_zero, ↓reduceDIte]
  have huθ : ∀ a : Fin N, u₀ ⟨a.val + 1, by omega⟩ = θ₀ a := fun a ↦ by
    have ha := a.isLt
    dsimp only [u₀, WithLp.ofLp_toLp]
    split_ifs <;> first | contradiction | omega | rfl
  have huφ : ∀ i : Fin N, u₀ ⟨i.val + (N + 1), by omega⟩ = φ₀ i := fun i ↦ by
    have hi := i.isLt
    dsimp only [u₀, WithLp.ofLp_toLp]
    split_ifs <;> first | contradiction | omega | (congr 1; exact Fin.ext (by simp))
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hx0 : x₀ 0 = r₀ := by
      dsimp only [x₀, oddCoordMap]
      rw [polysphericalOdd_apply_zero, polysphericalCosineOdd_def, hypersphericalDirection_zero,
        hu0, mul_one]
    refine ⟨⟨fun _ ↦ hx0 ▸ hr₀, fun i ↦ Fin.elim0 i⟩, ?_⟩
    ext k; have hk0 : k = 0 := Fin.ext (by omega); subst hk0
    have hsum0 : (∑ m : Fin (2 * 0 + 1), x₀ m ^ 2) = x₀ 0 ^ 2 := Fin.sum_univ_one _
    simp only [oddChart, WithLp.ofLp_toLp, Fin.val_zero, ↓reduceDIte, rOddChart,
      hsum0, hx0, Real.sqrt_sq hr₀.le, hu0]
  · have hsin0_pos : 0 < Real.sin (θ₀ ⟨0, hN⟩) :=
      Real.sin_pos_of_pos_of_lt_pi (hθ₀0 hN).1 (hθ₀0 hN).2
    have hsin_succ_pos : ∀ b : Fin (N - 1), 0 < Real.sin (θ₀ ⟨b.val + 1, by omega⟩) := fun b ↦
      Real.sin_pos_of_pos_of_lt_pi (hθ₀s b).1 (by linarith [(hθ₀s b).2, Real.pi_pos])
    have hcos_succ_pos : ∀ b : Fin (N - 1), 0 < Real.cos (θ₀ ⟨b.val + 1, by omega⟩) := fun b ↦
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ₀s b).1, Real.pi_pos], (hθ₀s b).2⟩
    have hsin_all_pos : ∀ a : Fin N, 0 < Real.sin (θ₀ a) := fun a ↦ by
      rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
      · exact (Fin.ext ha0 : a = ⟨0, hN⟩) ▸ hsin0_pos
      · exact (Fin.ext (by dsimp; omega) : a = ⟨(a.val - 1) + 1, by omega⟩) ▸
          hsin_succ_pos ⟨a.val - 1, by omega⟩
    have hcos_ne_pos : ∀ a : Fin N, a.val ≠ 0 → 0 < Real.cos (θ₀ a) := fun a ha0 ↦
      (Fin.ext (by dsimp; omega) : a = ⟨(a.val - 1) + 1, by omega⟩) ▸
        hcos_succ_pos ⟨a.val - 1, by omega⟩
    have hμ_pos : ∀ i : Fin N, 0 < polysphericalCosineOdd N θ₀ i.succ := fun i ↦ by
      rw [polysphericalCosineOdd_def]
      by_cases hi : i.succ.val < N
      · rw [hypersphericalDirection_eq_prod_of_lt _ hi]
        exact mul_pos (Finset.prod_pos fun c _ ↦ hsin_all_pos c)
          (hcos_ne_pos ⟨i.succ.val, hi⟩ (by dsimp [Fin.val_succ]; omega))
      · have hisv : i.succ.val = i.val + 1 := rfl
        have his : i.succ = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [his, hypersphericalDirection_last]; exact Finset.prod_pos fun c _ ↦ hsin_all_pos c
    have hx_zero : x₀ 0 = r₀ * Real.cos (θ₀ ⟨0, hN⟩) := by
      dsimp only [x₀, oddCoordMap]
      rw [polysphericalOdd_apply_zero, hu0, polysphericalCosineOdd_def]
      simp_rw [huθ]
      rw [hypersphericalDirection_eq_prod_of_lt _ hN]
      have hempty : (Finset.univ.filter fun b : Fin N ↦ b.val < (0 : Fin (N + 1)).val) = ∅ := by
        ext b; simp
      rw [hempty, Finset.prod_empty, one_mul]; rfl
    have hx_even : ∀ i : Fin N, x₀ ⟨2 * i.val + 1, by omega⟩ =
        r₀ * polysphericalCosineOdd N θ₀ i.succ * Real.cos (φ₀ i) := fun i ↦ by
      dsimp only [x₀, oddCoordMap]; rw [polysphericalOdd_apply_even, hu0]
      simp_rw [huθ, huφ]
    have hx_odd : ∀ i : Fin N, x₀ ⟨2 * i.val + 2, by omega⟩ =
        r₀ * polysphericalCosineOdd N θ₀ i.succ * Real.sin (φ₀ i) := fun i ↦ by
      dsimp only [x₀, oddCoordMap]; rw [polysphericalOdd_apply_odd, hu0]
      simp_rw [huθ, huφ]
    have hx_mem : x₀ ∈ oddChartDomain N φ₀ := by
      refine ⟨fun h0 ↦ absurd h0 hN.ne', fun i ↦ ?_⟩
      rw [hx_even i, hx_odd i]
      have hlin : Real.cos (φ₀ i) * (r₀ * polysphericalCosineOdd N θ₀ i.succ * Real.cos (φ₀ i)) +
          Real.sin (φ₀ i) * (r₀ * polysphericalCosineOdd N θ₀ i.succ * Real.sin (φ₀ i)) =
          r₀ * polysphericalCosineOdd N θ₀ i.succ := by
        linear_combination (r₀ * polysphericalCosineOdd N θ₀ i.succ) *
          Real.sin_sq_add_cos_sq (φ₀ i)
      rw [hlin]; exact mul_pos hr₀ (hμ_pos i)
    refine ⟨hx_mem, ?_⟩
    have hρ_eq : ∀ i : Fin N, ρOdd x₀ i = r₀ * polysphericalCosineOdd N θ₀ i.succ := fun i ↦ by
      rw [ρOdd, hx_even i, hx_odd i]
      have hsum : (r₀ * polysphericalCosineOdd N θ₀ i.succ * Real.cos (φ₀ i)) ^ 2 +
          (r₀ * polysphericalCosineOdd N θ₀ i.succ * Real.sin (φ₀ i)) ^ 2 =
          (r₀ * polysphericalCosineOdd N θ₀ i.succ) ^ 2 := by
        linear_combination (r₀ * polysphericalCosineOdd N θ₀ i.succ) ^ 2 *
          Real.sin_sq_add_cos_sq (φ₀ i)
      rw [hsum, Real.sqrt_sq (mul_pos hr₀ (hμ_pos i)).le]
    have htail_eq : ∀ k : ℕ, Real.sqrt (tailSumSqOdd x₀ k) = r₀ *
        Real.sqrt (∑ i : Fin N with k ≤ i.val, polysphericalCosineOdd N θ₀ i.succ ^ 2) :=
      fun k ↦ by
        have hsum : tailSumSqOdd x₀ k = r₀ ^ 2 *
            ∑ i : Fin N with k ≤ i.val, polysphericalCosineOdd N θ₀ i.succ ^ 2 := by
          rw [tailSumSqOdd, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsq : ρOdd x₀ i ^ 2 = x₀ ⟨2 * i.val + 1, by omega⟩ ^ 2 +
              x₀ ⟨2 * i.val + 2, by omega⟩ ^ 2 := Real.sq_sqrt (by positivity)
          rw [← hsq, hρ_eq i]; ring
        rw [hsum, Real.sqrt_mul (sq_nonneg r₀), Real.sqrt_sq hr₀.le]
    have htail0_sum : (∑ i : Fin N with 0 ≤ i.val, polysphericalCosineOdd N θ₀ i.succ ^ 2) =
        Real.sin (θ₀ ⟨0, hN⟩) ^ 2 := by
      have hsum_all := sum_sq_polysphericalCosineOdd N θ₀
      rw [Fin.sum_univ_succ] at hsum_all
      have h0 : polysphericalCosineOdd N θ₀ 0 = Real.cos (θ₀ ⟨0, hN⟩) := by
        rw [polysphericalCosineOdd_def, hypersphericalDirection_eq_prod_of_lt _ hN]
        have hempty : (Finset.univ.filter fun b : Fin N ↦ b.val < (0 : Fin (N + 1)).val) = ∅ := by
          ext b; simp
        rw [hempty, Finset.prod_empty, one_mul]; rfl
      rw [h0] at hsum_all
      rw [Finset.filter_true_of_mem (fun i _ ↦ Nat.zero_le _)]
      linear_combination hsum_all - Real.sin_sq_add_cos_sq (θ₀ ⟨0, hN⟩)
    have htail0 : Real.sqrt (tailSumSqOdd x₀ 0) = r₀ * Real.sin (θ₀ ⟨0, hN⟩) := by
      rw [htail_eq 0, htail0_sum, Real.sqrt_sq hsin0_pos.le]
    have hrec : ∀ (m : ℕ) (θ : Fin m → ℝ) (k : ℕ), k ≤ m →
        (∑ i : Fin (m + 1) with k ≤ i.val, hypersphericalDirection m θ i ^ 2) =
          ∏ b : Fin m with b.val < k, Real.sin (θ b) ^ 2 := by
      intro m θ k hk
      induction m generalizing k with
      | zero =>
        obtain rfl : k = 0 := by omega
        have hs : (Finset.univ.filter fun i : Fin 1 ↦ 0 ≤ i.val) = {0} := by
          ext i; fin_cases i; simp
        have hp : (Finset.univ.filter fun b : Fin 0 ↦ b.val < 0) = ∅ := by
          ext b; exact Fin.elim0 b
        rw [hs, hp, Finset.sum_singleton, Finset.prod_empty, hypersphericalDirection_zero,
          one_pow]
      | succ m ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · rw [Finset.filter_true_of_mem (fun i _ ↦ Nat.zero_le _), sum_sq_hypersphericalDirection]
          have hempty : (Finset.univ.filter fun b : Fin (m + 1) ↦ b.val < 0) = ∅ := by
            ext b; simp
          rw [hempty, Finset.prod_empty]
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
          have hsum_s : (∑ i : Fin (m + 1 + 1) with k' + 1 ≤ i.val,
              hypersphericalDirection (m + 1) θ i ^ 2) =
              Real.sin (θ 0) ^ 2 * ∑ j : Fin (m + 1) with k' ≤ j.val,
                hypersphericalDirection m (fun p ↦ θ p.succ) j ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij
              (fun i hi ↦ ⟨i.val - 1, by
                have _ := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
              (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := (Finset.mem_filter.mp hi).2; dsimp; omega⟩)
              (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
                have h1 := (Finset.mem_filter.mp hi₁).2
                have h2 := (Finset.mem_filter.mp hi₂).2
                have hv := congrArg Fin.val h; dsimp at hv; omega))
              (fun j hj ↦ ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := (Finset.mem_filter.mp hj).2; dsimp [Fin.val_succ]; omega⟩, Fin.ext rfl⟩)
              (fun i hi ↦ by
                have h1 := (Finset.mem_filter.mp hi).2
                have hieq : i = (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (m + 1)).succ :=
                  Fin.ext (by dsimp; omega)
                conv_lhs => rw [hieq, hypersphericalDirection_succ_succ, mul_pow])
          rw [hsum_s, ih _ k' (by omega)]
          have h0_mem : (0 : Fin (m + 1)) ∈ Finset.univ.filter (fun b : Fin (m + 1) ↦
              b.val < k' + 1) := by simp
          rw [← Finset.mul_prod_erase _ _ h0_mem]; congr 1
          refine Finset.prod_bij (fun b _ ↦ ⟨b.val + 1, by have := b.isLt; omega⟩)
            (fun b hb ↦ Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hb).2; dsimp; omega⟩⟩)
            (fun b₁ _ b₂ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
            (fun c hc ↦
              have hcv : c.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hc).1 (Fin.ext h)
              ⟨⟨c.val - 1, by have := c.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have hc2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hc).2).2
                  dsimp; omega⟩,
                Fin.ext (by dsimp; omega)⟩)
            (fun b _ ↦ rfl)
    ext k
    have hk := k.isLt; by_cases h0 : k.val = 0
    · have hk0 : k = 0 := Fin.ext h0; subst hk0
      dsimp only [oddChart, WithLp.ofLp_toLp]
      simp only [Fin.val_zero, ↓reduceDIte, rOddChart, sum_sq_odd_eq, hx_zero]
      rw [← Real.sq_sqrt (tailSumSqOdd_pos_of_mem hx_mem hN).le, htail0]
      have hsq : (r₀ * Real.cos (θ₀ ⟨0, hN⟩)) ^ 2 + (r₀ * Real.sin (θ₀ ⟨0, hN⟩)) ^ 2 =
          r₀ ^ 2 := by
        linear_combination r₀ ^ 2 * Real.sin_sq_add_cos_sq (θ₀ ⟨0, hN⟩)
      rw [hsq, Real.sqrt_sq hr₀.le, hu0]
    · by_cases hlt : k.val < N + 1
      · dsimp only [oddChart, WithLp.ofLp_toLp]
        simp only [h0, hlt, ↓reduceDIte]
        set a : Fin N := ⟨k.val - 1, by omega⟩
        by_cases ha0 : a.val = 0
        · have hk_eq : k = ⟨a.val + 1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
          have ha_eq : a = ⟨0, hN⟩ := Fin.ext ha0
          simp only [θOddChart, ha0, ↓reduceDIte, hx_zero, htail0]
          have htan : r₀ * Real.cos (θ₀ ⟨0, hN⟩) / (r₀ * Real.sin (θ₀ ⟨0, hN⟩)) =
              Real.tan (Real.pi / 2 - θ₀ ⟨0, hN⟩) := by
            rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
            field_simp [hr₀.ne', hsin0_pos.ne']
          rw [htan, Real.arctan_tan (by linarith [(hθ₀0 hN).2, Real.pi_pos])
            (by linarith [(hθ₀0 hN).1, Real.pi_pos])]
          rw [sub_sub_cancel, ← ha_eq]; conv_rhs => rw [hk_eq, huθ a]
        · simp only [θOddChart, ha0, ↓reduceDIte]
          obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'; subst hN'
          set b : Fin N' := ⟨a.val - 1, by have := a.isLt; omega⟩
          have hab : a = ⟨b.val + 1, by omega⟩ := Fin.ext (by dsimp [b]; omega)
          have hθ_sum : (∑ i : Fin (N' + 1) with a.val ≤ i.val,
              polysphericalCosineOdd (N' + 1) θ₀ i.succ ^ 2) =
              Real.sin (θ₀ 0) ^ 2 *
                ((∏ c : Fin N' with c.val < b.val, Real.sin (θ₀ c.succ) ^ 2) *
                  Real.sin (θ₀ ⟨b.val + 1, by omega⟩) ^ 2) := by
            have hr_b := hrec N' (fun c ↦ θ₀ c.succ) (b.val + 1) (by omega)
            have hs_eq : (∑ i : Fin (N' + 1) with a.val ≤ i.val,
                polysphericalCosineOdd (N' + 1) θ₀ i.succ ^ 2) =
                Real.sin (θ₀ 0) ^ 2 * ∑ i : Fin (N' + 1) with b.val + 1 ≤ i.val,
                  hypersphericalDirection N' (fun c ↦ θ₀ c.succ) i ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr (by ext i; simp [hab]) fun i _ ↦ ?_
              rw [polysphericalCosineOdd_def, hypersphericalDirection_succ_succ, mul_pow]
            have hsplit : (Finset.univ.filter fun c : Fin N' ↦ c.val < b.val + 1) =
                insert b (Finset.univ.filter fun c : Fin N' ↦ c.val < b.val) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega
            rw [hs_eq, hr_b, hsplit, Finset.prod_insert (by simp),
              show b.succ = (⟨b.val + 1, by omega⟩ : Fin (N' + 1)) from Fin.ext rfl]
            ring
          have hP_pos : 0 < ∏ c : Fin N' with c.val < b.val, Real.sin (θ₀ c.succ) :=
            Finset.prod_pos fun c _ ↦ hsin_all_pos c.succ
          rw [htail_eq a.val, hθ_sum, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_mul (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sqrt_sq (hsin_all_pos 0).le,
            Real.sqrt_sq (hsin_succ_pos b).le, Finset.prod_pow,
            Real.sqrt_sq hP_pos.le, hρ_eq ⟨a.val - 1, by omega⟩,
            polysphericalCosineOdd_def, show (⟨a.val - 1, by omega⟩ : Fin (N' + 1)).succ =
              b.castSucc.succ from rfl,
            hypersphericalDirection_succ_succ,
            hypersphericalDirection_eq_prod_of_lt _ b.isLt]
          have hsin_prod_eq : (∏ c : Fin N' with c.val < b.val, Real.sin (θ₀ c.succ)) =
              ∏ c : Fin N' with c.val < b.castSucc.val, Real.sin (θ₀ c.succ) := rfl
          have hdiv : r₀ * (Real.sin (θ₀ 0) * ((∏ c : Fin N' with c.val < b.val,
                Real.sin (θ₀ c.succ)) * Real.sin (θ₀ ⟨b.val + 1, by omega⟩))) /
              (r₀ * (Real.sin (θ₀ 0) * ((∏ c : Fin N' with c.val < b.castSucc.val,
                Real.sin (θ₀ c.succ)) * Real.cos (θ₀ (⟨b.castSucc.val, b.isLt⟩ : Fin N').succ)))) =
              Real.tan (θ₀ ⟨b.val + 1, by omega⟩) := by
            rw [← hsin_prod_eq, Real.tan_eq_sin_div_cos,
              show (⟨b.castSucc.val, b.isLt⟩ : Fin N').succ =
                (⟨b.val + 1, by omega⟩ : Fin (N' + 1)) from Fin.ext rfl]
            field_simp [hr₀.ne', (hsin_all_pos 0).ne', hP_pos.ne', (hcos_succ_pos b).ne']
          rw [hdiv, Real.arctan_tan (by linarith [(hθ₀s b).1, Real.pi_pos]) (hθ₀s b).2]
          have hk_eq : k = ⟨a.val + 1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
          rw [← hab]; conv_rhs => rw [hk_eq, huθ a]
      · dsimp only [oddChart, WithLp.ofLp_toLp]
        simp only [h0, hlt, ↓reduceDIte, φOddChart]
        set i : Fin N := ⟨k.val - (N + 1), by omega⟩
        have hk_eq : k = ⟨i.val + (N + 1), by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hx_even i, hx_odd i,
          atan2Rot_cos_sin (φ₀ i) (r₀ * polysphericalCosineOdd N θ₀ i.succ)]
        conv_rhs => rw [hk_eq, huφ i]

/-- Column `k` of `coordTangentMatrix (oddCoordMap N) u` equals the corresponding partial
derivative vector of `polysphericalOdd`. -/
theorem coordTangentMatrix_oddCoordMap_col {N : ℕ}
    (u : EuclideanSpace ℝ (Fin (2 * N + 1))) (k : Fin (2 * N + 1)) :
    (WithLp.toLp 2 fun j ↦ coordTangentMatrix (oddCoordMap N) u j k) =
      let r := u 0
      let θ : Fin N → ℝ := fun a ↦ u ⟨a.val + 1, by omega⟩
      let φ : Fin N → ℝ := fun i ↦ u ⟨i.val + (N + 1), by omega⟩
      if h0 : k.val = 0 then deriv (fun s ↦ polysphericalOdd N s θ φ) r
      else if h : k.val < N + 1 then
        deriv (fun t ↦ polysphericalOdd N r (Function.update θ ⟨k.val - 1, by omega⟩ t) φ)
          (θ ⟨k.val - 1, by omega⟩)
      else
        have _hk := k.isLt
        deriv (fun ψ ↦ polysphericalOdd N r θ (Function.update φ ⟨k.val - (N + 1), by omega⟩ ψ))
          (φ ⟨k.val - (N + 1), by omega⟩) := by
  let φMap : EuclideanSpace ℝ (Fin (2 * N + 1)) → EuclideanSpace ℝ (Fin (2 * N + 1)) :=
    oddCoordMap N
  have hdiff : DifferentiableAt ℝ φMap u :=
    (contDiff_oddCoordMap N).differentiable (by simp) u
  have hline : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (Function.update u.ofLp k t))
      (EuclideanSpace.single k (1 : ℝ)) (u k) := by
    have h : (fun t : ℝ ↦ WithLp.toLp 2 (Function.update u.ofLp k t)) =
        fun t : ℝ ↦ u + (t - u k) • EuclideanSpace.single k 1 := by
      ext t m
      by_cases hm : m = k
      · subst hm; simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, hm]
    rw [h]
    simpa using (((hasDerivAt_id (u k)).sub_const (u k)).smul_const
      (EuclideanSpace.single k (1 : ℝ))).const_add u
  have hslice : HasDerivAt (fun t : ℝ ↦ φMap (WithLp.toLp 2 (Function.update u.ofLp k t)))
      (fderiv ℝ φMap u (EuclideanSpace.single k 1)) (u k) := by
    have hu_eq : WithLp.toLp 2 (Function.update u.ofLp k (u k)) = u := by
      ext m
      by_cases hm : m = k
      · subst hm; simp
      · simp [hm]
    have hfd : HasFDerivAt φMap (fderiv ℝ φMap u)
        (WithLp.toLp 2 (Function.update u.ofLp k (u k))) := by
      rw [hu_eq]; exact hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt (u k) hline
  have hcol : (WithLp.toLp 2 fun j ↦ coordTangentMatrix φMap u j k) =
      fderiv ℝ φMap u (EuclideanSpace.single k 1) := by
    ext j; rw [WithLp.ofLp_toLp, coordTangentMatrix_apply]
  change (WithLp.toLp 2 fun j ↦ coordTangentMatrix φMap u j k) = _
  rw [hcol, ← hslice.deriv]
  have hk := k.isLt
  by_cases h0 : k.val = 0
  · have hkeq : k = 0 := Fin.ext h0
    have harg : u k = u 0 := congrArg u hkeq
    dsimp only; split_ifs
    rw [harg]; congr 2; ext t
    dsimp only [φMap, oddCoordMap]
    have hu0 : Function.update u.ofLp k t 0 = t := by
      rw [← hkeq, Function.update_self]
    have huθ : (fun a : Fin N ↦ Function.update u.ofLp k t ⟨a.val + 1, by omega⟩) =
        fun a ↦ u ⟨a.val + 1, by omega⟩ := by
      ext a; rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp [h0]))]
    have huφ : (fun i : Fin N ↦ Function.update u.ofLp k t ⟨i.val + (N + 1), by omega⟩) =
        fun i ↦ u ⟨i.val + (N + 1), by omega⟩ := by
      ext i
      rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp [h0]))]
    rw [hu0, huθ, huφ]
  · by_cases hlt : k.val < N + 1
    · simp only [h0, hlt, ↓reduceDIte]
      set a₀ : Fin N := ⟨k.val - 1, by omega⟩
      have hka : k = ⟨a₀.val + 1, by omega⟩ := Fin.ext (by dsimp [a₀]; omega)
      have harg : u k = u ⟨a₀.val + 1, by omega⟩ := congrArg u hka
      rw [harg]; congr 2; ext t
      dsimp only [φMap, oddCoordMap]
      have hu0 : Function.update u.ofLp k t 0 = u 0 := by
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
      have huθ : (fun a : Fin N ↦ Function.update u.ofLp k t ⟨a.val + 1, by omega⟩) =
          Function.update (fun a ↦ u ⟨a.val + 1, by omega⟩) a₀ t := by
        ext a; by_cases ha : a = a₀
        · subst ha; rw [← hka, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (by intro h; exact ha (Fin.ext (by
              have hv := congrArg Fin.val (h.trans hka); dsimp at hv; omega))),
            Function.update_of_ne ha]
      have huφ : (fun i : Fin N ↦ Function.update u.ofLp k t ⟨i.val + (N + 1), by omega⟩) =
          fun i ↦ u ⟨i.val + (N + 1), by omega⟩ := by
        ext i; rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]
      rw [hu0, huθ, huφ]
    · simp only [h0, hlt, ↓reduceDIte]
      set i₀ : Fin N := ⟨k.val - (N + 1), by omega⟩
      have hki : k = ⟨i₀.val + (N + 1), by omega⟩ := Fin.ext (by dsimp [i₀]; omega)
      have harg : u k = u ⟨i₀.val + (N + 1), by omega⟩ := congrArg u hki
      rw [harg]; congr 2; ext t
      dsimp only [φMap, oddCoordMap]
      have hu0 : Function.update u.ofLp k t 0 = u 0 := by
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
      have huθ : (fun a : Fin N ↦ Function.update u.ofLp k t ⟨a.val + 1, by omega⟩) =
          fun a ↦ u ⟨a.val + 1, by omega⟩ := by
        ext a; rw [Function.update_of_ne (Fin.ne_of_val_ne (by
          have ha := a.isLt; simp; omega))]
      have huφ : (fun i : Fin N ↦ Function.update u.ofLp k t ⟨i.val + (N + 1), by omega⟩) =
          Function.update (fun i ↦ u ⟨i.val + (N + 1), by omega⟩) i₀ t := by
        ext i; by_cases hi : i = i₀
        · subst hi; rw [← hki, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (by intro h; exact hi (Fin.ext (by
              have hv := congrArg Fin.val (h.trans hki); dsimp at hv; omega))),
            Function.update_of_ne hi]
      rw [hu0, huθ, huφ]

/-- `Tᵀ * T = Matrix.diagonal (Geometry.Polyspherical.polysphericalMetricOddDiag N ...)`
everywhere globally. -/
theorem transpose_mul_coordTangentMatrix_oddCoordMap {N : ℕ}
    (u : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    (coordTangentMatrix (oddCoordMap N) u)ᵀ * (coordTangentMatrix (oddCoordMap N) u) =
      Matrix.diagonal (Geometry.Polyspherical.polysphericalMetricOddDiag N
        (u 0) (fun a ↦ u ⟨a.val + 1, by omega⟩)) := by
  let r := u 0
  let θ : Fin N → ℝ := fun a ↦ u ⟨a.val + 1, by omega⟩
  let φ : Fin N → ℝ := fun i ↦ u ⟨i.val + (N + 1), by omega⟩
  ext k l
  have hinner :
      ((coordTangentMatrix (oddCoordMap N) u)ᵀ *
        (coordTangentMatrix (oddCoordMap N) u)) k l =
      ⟪WithLp.toLp 2 (fun j ↦ coordTangentMatrix (oddCoordMap N) u j k),
        WithLp.toLp 2 (fun j ↦ coordTangentMatrix (oddCoordMap N) u j l)⟫_ℝ := by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner, coordTangentMatrix_oddCoordMap_col u k, coordTangentMatrix_oddCoordMap_col u l]
  have hk := k.isLt; have hl := l.isLt
  by_cases hkl : k = l
  · subst hkl; rw [Matrix.diagonal_apply_eq]
    split_ifs with h0 hlt
    · rw [real_inner_self_eq_norm_sq]
      conv_rhs =>
        rw [show k = 0 from Fin.ext h0,
          Geometry.Polyspherical.polysphericalMetricOddDiag_apply_zero]
      exact norm_sq_deriv_polysphericalOdd_radial N r θ φ
    · have hk_eq : k = ⟨(⟨k.val - 1, by omega⟩ : Fin N).val + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      conv_rhs =>
        rw [hk_eq, Geometry.Polyspherical.polysphericalMetricOddDiag_apply_polar]
      exact (inner_deriv_polysphericalOdd_polar N r θ φ ⟨k.val - 1, by omega⟩
        ⟨k.val - 1, by omega⟩).trans (by simp [r, θ, Fin.lt_def])
    · have hk_eq : k = ⟨(⟨k.val - (N + 1), by omega⟩ : Fin N).val + (N + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      conv_rhs =>
        rw [hk_eq, Geometry.Polyspherical.polysphericalMetricOddDiag_apply_azim]
      exact (inner_deriv_polysphericalOdd_azimuth N r θ φ ⟨k.val - (N + 1), by omega⟩
        ⟨k.val - (N + 1), by omega⟩).trans (by simp [r, θ])
  · rw [Matrix.diagonal_apply_ne _ hkl]
    split_ifs with hk0 hkn hl0 hln
    · exact False.elim (hkl (Fin.ext (by omega)))
    · exact inner_deriv_polysphericalOdd_radial_polar N r θ φ _
    · exact inner_deriv_polysphericalOdd_radial_azimuth N r θ φ _
    · rw [real_inner_comm]; exact inner_deriv_polysphericalOdd_radial_polar N r θ φ _
    · have ha : (⟨k.val - 1, by omega⟩ : Fin N) ≠ ⟨l.val - 1, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      rw [inner_deriv_polysphericalOdd_polar]; simp [ha]
    · exact inner_deriv_polysphericalOdd_polar_azimuth N r θ φ _ _
    · rw [real_inner_comm]; exact inner_deriv_polysphericalOdd_radial_azimuth N r θ φ _
    · rw [real_inner_comm]; exact inner_deriv_polysphericalOdd_polar_azimuth N r θ φ _ _
    · have hi : (⟨k.val - (N + 1), by omega⟩ : Fin N) ≠ ⟨l.val - (N + 1), by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      rw [inner_deriv_polysphericalOdd_azimuth]; simp [hi]

/-- Product of `Geometry.Polyspherical.polysphericalMetricOddDiag N r θ` matches the radial-polar
weight in `polysphericalPolarLaplacian_odd_{zero,succ}`. -/
theorem prod_oddCoordMetricDiag (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) :
    (∏ l : Fin (2 * N + 1), Geometry.Polyspherical.polysphericalMetricOddDiag N r θ l) =
      r ^ (2 * (2 * N)) * ∏ b : Fin N,
        (Real.cos (θ b) ^ (2 * (if b.val = 0 then 0 else 1)) *
          Real.sin (θ b) ^ (2 * (2 * N - 2 * b.val - 1))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hu : (Finset.univ : Finset (Fin (2 * 0 + 1))) = {0} := by
      ext l; fin_cases l; simp
    rw [hu, Finset.prod_singleton,
      Geometry.Polyspherical.polysphericalMetricOddDiag_apply_zero]
    simp
  have hsplit : (∏ l : Fin (2 * N + 1),
        Geometry.Polyspherical.polysphericalMetricOddDiag N r θ l) =
      (∏ a : Fin N, r ^ 2 * ∏ c : Fin N with c.val < a.val, Real.sin (θ c) ^ 2) *
        ∏ i : Fin N, r ^ 2 * polysphericalCosineOdd N θ i.succ ^ 2 := by
    have h1 : (∏ l : Fin (2 * N + 1),
          Geometry.Polyspherical.polysphericalMetricOddDiag N r θ l) =
        Geometry.Polyspherical.polysphericalMetricOddDiag N r θ 0 *
          ((∏ a : Fin N,
              Geometry.Polyspherical.polysphericalMetricOddDiag N r θ ⟨a.val + 1, by omega⟩) *
            ∏ i : Fin N,
              Geometry.Polyspherical.polysphericalMetricOddDiag N r θ
                ⟨i.val + (N + 1), by omega⟩) := by
      let e : Fin (2 * N + 1) ≃ Fin ((N + 1) + N) := finCongr (by omega)
      have he := Fintype.prod_equiv e
        (Geometry.Polyspherical.polysphericalMetricOddDiag N r θ)
        (fun k ↦ Geometry.Polyspherical.polysphericalMetricOddDiag N r θ ⟨k.val, by omega⟩)
        fun k ↦ rfl
      rw [he, Fin.prod_univ_add, Fin.prod_univ_succ, mul_assoc]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; exact Fin.ext (by dsimp; omega)
    rw [h1, Geometry.Polyspherical.polysphericalMetricOddDiag_apply_zero]
    have hp : ∀ a : Fin N,
        Geometry.Polyspherical.polysphericalMetricOddDiag N r θ ⟨a.val + 1, by omega⟩ =
        r ^ 2 * ∏ c : Fin N with c.val < a.val, Real.sin (θ c) ^ 2 := fun a ↦
      Geometry.Polyspherical.polysphericalMetricOddDiag_apply_polar r θ a
    have ha : ∀ i : Fin N,
        Geometry.Polyspherical.polysphericalMetricOddDiag N r θ ⟨i.val + (N + 1), by omega⟩ =
        r ^ 2 * polysphericalCosineOdd N θ i.succ ^ 2 := fun i ↦
      Geometry.Polyspherical.polysphericalMetricOddDiag_apply_azim r θ i
    rw [one_mul, Finset.prod_congr rfl fun a _ ↦ hp a, Finset.prod_congr rfl fun i _ ↦ ha i]
  rw [hsplit, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hr_pow : (r ^ 2) ^ N * (r ^ 2) ^ N = r ^ (2 * (2 * N)) := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  have hpol_prod : (∏ a : Fin N, ∏ c : Fin N with c.val < a.val, Real.sin (θ c) ^ 2) =
      ∏ c : Fin N, (Real.sin (θ c) ^ 2) ^ (N - 1 - c.val) := by
    simp_rw [Finset.prod_filter]; rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [← Finset.prod_filter, Finset.prod_const]
    have hcard : (Finset.univ.filter fun a : Fin N ↦ c.val < a.val).card = N - 1 - c.val := by
      let S := Finset.univ.filter (fun a : Fin N ↦ c.val < a.val)
      let e : {a : Fin N // a ∈ S} ≃ Fin (N - 1 - c.val) :=
        { toFun := fun b ↦ ⟨b.1.val - (c.val + 1), by
            have hb := (Finset.mem_filter.mp b.2).2; have := b.1.isLt; omega⟩
          invFun := fun k ↦ ⟨⟨k.val + c.val + 1, by have := k.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
          left_inv := fun b ↦ Subtype.ext (Fin.ext (by
            have hb := (Finset.mem_filter.mp b.2).2; dsimp; omega))
          right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
      rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_fin]
    rw [hcard]
  have hcos_prod : (∏ i : Fin N, polysphericalCosineOdd N θ i.succ ^ 2) =
      (∏ b : Fin N, Real.cos (θ b) ^ (2 * (if b.val = 0 then 0 else 1))) *
        ∏ c : Fin N, (Real.sin (θ c) ^ 2) ^ (N - c.val) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have hsplit_i : (∏ i : Fin (m + 1), polysphericalCosineOdd (m + 1) θ i.succ ^ 2) =
        (∏ b : Fin m, polysphericalCosineOdd (m + 1) θ (⟨b.val + 1, by omega⟩ :
          Fin (m + 2)) ^ 2) *
          polysphericalCosineOdd (m + 1) θ ⟨m + 1, Nat.lt_succ_self _⟩ ^ 2 := by
      rw [Fin.prod_univ_castSucc]; rfl
    have hlt : ∀ b : Fin m,
        polysphericalCosineOdd (m + 1) θ ⟨b.val + 1, by omega⟩ ^ 2 =
          Real.cos (θ ⟨b.val + 1, by omega⟩) ^ 2 *
            ∏ c : Fin (m + 1) with c.val < b.val + 1, Real.sin (θ c) ^ 2 := fun b ↦ by
      rw [polysphericalCosineOdd_def, hypersphericalDirection_eq_prod_of_lt _ (by dsimp; omega),
        mul_pow, Finset.prod_pow, mul_comm]
    have hlast : polysphericalCosineOdd (m + 1) θ ⟨m + 1, Nat.lt_succ_self _⟩ ^ 2 =
        ∏ c : Fin (m + 1), Real.sin (θ c) ^ 2 := by
      rw [polysphericalCosineOdd_def, hypersphericalDirection_last, Finset.prod_pow]
    have hcos_eq : (∏ b : Fin m, Real.cos (θ ⟨b.val + 1, by omega⟩) ^ 2) =
        ∏ b : Fin (m + 1), Real.cos (θ b) ^ (2 * (if b.val = 0 then 0 else 1)) := by
      rw [Fin.prod_univ_succ]; simp only [Fin.val_zero, ↓reduceIte, mul_zero, pow_zero, one_mul,
        Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, mul_one]
      refine Finset.prod_congr rfl fun b _ ↦ ?_; congr 3
    have hswap : (∏ b : Fin m, ∏ c : Fin (m + 1) with c.val < b.val + 1, Real.sin (θ c) ^ 2) =
        ∏ c : Fin (m + 1), (Real.sin (θ c) ^ 2) ^ (m - c.val) := by
      simp_rw [Finset.prod_filter]; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      rw [← Finset.prod_filter, Finset.prod_const]
      have hcard : (Finset.univ.filter fun b : Fin m ↦ c.val < b.val + 1).card = m - c.val := by
        let S := Finset.univ.filter (fun b : Fin m ↦ c.val < b.val + 1)
        let e : {b : Fin m // b ∈ S} ≃ Fin (m - c.val) :=
          { toFun := fun b ↦ ⟨b.1.val - c.val, by
              have hb := (Finset.mem_filter.mp b.2).2; have := b.1.isLt; omega⟩
            invFun := fun k ↦ ⟨⟨k.val + c.val, by have := k.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
            left_inv := fun b ↦ Subtype.ext (Fin.ext (by
              have hb := (Finset.mem_filter.mp b.2).2; dsimp; omega))
            right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
        rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_fin]
      rw [hcard]
    rw [hsplit_i, Finset.prod_congr rfl fun b _ ↦ hlt b, hlast, Finset.prod_mul_distrib,
      hcos_eq, hswap, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [← pow_succ]; congr 1; have := c.isLt; omega
  calc (r ^ 2) ^ N * (∏ a : Fin N, ∏ c : Fin N with c.val < a.val, Real.sin (θ c) ^ 2) *
        ((r ^ 2) ^ N * ∏ i : Fin N, polysphericalCosineOdd N θ i.succ ^ 2)
      = ((r ^ 2) ^ N * (r ^ 2) ^ N) *
          ((∏ c : Fin N, (Real.sin (θ c) ^ 2) ^ (N - 1 - c.val)) *
            ((∏ b : Fin N, Real.cos (θ b) ^ (2 * (if b.val = 0 then 0 else 1))) *
              ∏ c : Fin N, (Real.sin (θ c) ^ 2) ^ (N - c.val))) := by
        rw [hpol_prod, hcos_prod]; ring
    _ = r ^ (2 * (2 * N)) * ∏ b : Fin N, (Real.cos (θ b) ^ (2 * (if b.val = 0 then 0 else 1)) *
          Real.sin (θ b) ^ (2 * (2 * N - 2 * b.val - 1))) := by
        rw [hr_pow]; congr 1
        rw [mul_left_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [← pow_add, ← pow_mul]; congr 2; have hb := b.isLt; omega

end OddPolysphericalChart

end Papers.arxiv_2108_08694
