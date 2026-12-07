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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2108_08694.TensorCalculusBridge

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Even-Dimensional Polyspherical Regular-Patch Chart (`d = 2N`)

Smooth regular-patch forward coordinate map `evenCoordMap` and explicit right-inverse chart
`evenChart` on the open patch `evenChartDomain N φ₀ ⊆ EuclideanSpace ℝ (Fin (2 * N))` for
Appendices B.1 and B.2 of `arXiv:2108.08694v3`:

- Rotated 2D planar azimuth helper `atan2Rot` avoiding `arccos` endpoint singularities.
- Smoothness `contDiff_evenCoordMap`, `contDiffAt_evenChart`, and mutual patch inversion
  `evenCoordMap_evenChart` and `evenChart_evenCoordMap`.
- Tangent Jacobian matrix `coordTangentMatrix_evenCoordMap_col`, orthogonal metric identity
  `transpose_mul_coordTangentMatrix_evenCoordMap` on
  `Geometry.Polyspherical.polysphericalMetricEvenDiag`, and volume-element factorization
  `prod_evenCoordMetricDiag`.
-/

public section

noncomputable section

open Finset Set
open scoped ContDiff Matrix Topology InnerProductSpace

namespace Papers.arxiv_2108_08694

open Geometry.Polyspherical

/-! ### 1. Rotated Planar Azimuth Helper -/

section PlanarAzimuth

/-- Smooth rotated 2D polar angle centered at reference angle `φ₀`. -/
def atan2Rot (φ₀ u v : ℝ) : ℝ :=
  φ₀ + Real.arctan ((-Real.sin φ₀ * u + Real.cos φ₀ * v) /
    (Real.cos φ₀ * u + Real.sin φ₀ * v))

private lemma cos_sin_atan2Rot_denom_sq (φ₀ u v : ℝ) :
    (Real.cos φ₀ * u + Real.sin φ₀ * v) ^ 2 +
      (-Real.sin φ₀ * u + Real.cos φ₀ * v) ^ 2 = u ^ 2 + v ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq φ₀
  linear_combination (u ^ 2 + v ^ 2) * h1

/-- Cosine of `atan2Rot φ₀ u v` equals `u / √(u² + v²)` when `0 < cos φ₀ * u + sin φ₀ * v`. -/
theorem cos_atan2Rot {φ₀ u v : ℝ} (hpos : 0 < Real.cos φ₀ * u + Real.sin φ₀ * v) :
    Real.cos (atan2Rot φ₀ u v) = u / Real.sqrt (u ^ 2 + v ^ 2) := by
  let c := Real.cos φ₀ * u + Real.sin φ₀ * v
  let s := -Real.sin φ₀ * u + Real.cos φ₀ * v
  have hc_pos : 0 < c := hpos
  have hsq : c ^ 2 + s ^ 2 = u ^ 2 + v ^ 2 := cos_sin_atan2Rot_denom_sq φ₀ u v
  have hden : Real.sqrt (1 + (s / c) ^ 2) = Real.sqrt (u ^ 2 + v ^ 2) / c := by
    rw [show 1 + (s / c) ^ 2 = (u ^ 2 + v ^ 2) / c ^ 2 by rw [← hsq]; field_simp [hc_pos.ne'],
      Real.sqrt_div (by rw [← hsq]; positivity), Real.sqrt_sq hc_pos.le]
  rw [atan2Rot, Real.cos_add, Real.cos_arctan, Real.sin_arctan]
  change Real.cos φ₀ * (1 / Real.sqrt (1 + (s / c) ^ 2)) -
      Real.sin φ₀ * ((s / c) / Real.sqrt (1 + (s / c) ^ 2)) = _
  rw [hden, one_div_div, div_div_div_cancel_right₀ hc_pos.ne', mul_div_assoc', mul_div_assoc',
    ← sub_div]
  congr 1; dsimp only [c, s]
  linear_combination u * Real.sin_sq_add_cos_sq φ₀

/-- Sine of `atan2Rot φ₀ u v` equals `v / √(u² + v²)` when `0 < cos φ₀ * u + sin φ₀ * v`. -/
theorem sin_atan2Rot {φ₀ u v : ℝ} (hpos : 0 < Real.cos φ₀ * u + Real.sin φ₀ * v) :
    Real.sin (atan2Rot φ₀ u v) = v / Real.sqrt (u ^ 2 + v ^ 2) := by
  let c := Real.cos φ₀ * u + Real.sin φ₀ * v
  let s := -Real.sin φ₀ * u + Real.cos φ₀ * v
  have hc_pos : 0 < c := hpos
  have hsq : c ^ 2 + s ^ 2 = u ^ 2 + v ^ 2 := cos_sin_atan2Rot_denom_sq φ₀ u v
  have hden : Real.sqrt (1 + (s / c) ^ 2) = Real.sqrt (u ^ 2 + v ^ 2) / c := by
    rw [show 1 + (s / c) ^ 2 = (u ^ 2 + v ^ 2) / c ^ 2 by rw [← hsq]; field_simp [hc_pos.ne'],
      Real.sqrt_div (by rw [← hsq]; positivity), Real.sqrt_sq hc_pos.le]
  rw [atan2Rot, Real.sin_add, Real.cos_arctan, Real.sin_arctan]
  change Real.sin φ₀ * (1 / Real.sqrt (1 + (s / c) ^ 2)) +
      Real.cos φ₀ * ((s / c) / Real.sqrt (1 + (s / c) ^ 2)) = _
  rw [hden, one_div_div, div_div_div_cancel_right₀ hc_pos.ne', mul_div_assoc', mul_div_assoc',
    ← add_div]
  congr 1; dsimp only [c, s]
  linear_combination v * Real.sin_sq_add_cos_sq φ₀

/-- `atan2Rot` recovers `φ₀` on `(R cos φ₀, R sin φ₀)`. -/
theorem atan2Rot_cos_sin (φ₀ R : ℝ) :
    atan2Rot φ₀ (R * Real.cos φ₀) (R * Real.sin φ₀) = φ₀ := by
  have hnum : -Real.sin φ₀ * (R * Real.cos φ₀) + Real.cos φ₀ * (R * Real.sin φ₀) = 0 := by ring
  rw [atan2Rot, hnum, zero_div, Real.arctan_zero, add_zero]

lemma contDiffAt_atan2Rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ₀ : ℝ} {f g : E → ℝ} {x : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (hpos : 0 < Real.cos φ₀ * f x + Real.sin φ₀ * g x) :
    ContDiffAt ℝ n (fun y ↦ atan2Rot φ₀ (f y) (g y)) x := by
  have hnum : ContDiffAt ℝ n (fun y ↦ -Real.sin φ₀ * f y + Real.cos φ₀ * g y) x :=
    ((contDiffAt_const.mul hf).add (contDiffAt_const.mul hg))
  have hden : ContDiffAt ℝ n (fun y ↦ Real.cos φ₀ * f y + Real.sin φ₀ * g y) x :=
    ((contDiffAt_const.mul hf).add (contDiffAt_const.mul hg))
  exact contDiffAt_const.add ((Real.contDiff_arctan.contDiffAt).comp x (hnum.div hden hpos.ne'))

lemma cos_arctan_div {x y : ℝ} (hx : 0 < x) :
    Real.cos (Real.arctan (y / x)) = x / Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Real.cos_arctan, show 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 by field_simp [hx.ne'],
    Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
  have hr : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hx.ne', hr.ne']

lemma sin_arctan_div {x y : ℝ} (hx : 0 < x) :
    Real.sin (Real.arctan (y / x)) = y / Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Real.sin_arctan, show 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 by field_simp [hx.ne'],
    Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
  have hr : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hx.ne', hr.ne']

lemma contDiff_hypersphericalDirection (m : ℕ) (i : Fin (m + 1)) :
    ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin m) ↦ hypersphericalDirection m θ i) := by
  induction m with
  | zero =>
    simp_rw [hypersphericalDirection_zero]; exact contDiff_const
  | succ m ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp_rw [hypersphericalDirection_succ_zero]
      exact (EuclideanSpace.proj (0 : Fin (m + 1)) :
        EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.cos
    · simp_rw [hypersphericalDirection_succ_succ]
      have h0 : ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin (m + 1)) ↦ Real.sin (θ 0)) :=
        (EuclideanSpace.proj (0 : Fin (m + 1)) :
          EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.sin
      let L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
        (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun k : Fin m ↦ EuclideanSpace.proj k.succ)
      have hj := (ih j).comp L.contDiff
      exact h0.mul hj

end PlanarAzimuth

/-! ### 2. Regular-Patch Even Polyspherical Chart -/

section EvenPolysphericalChart

/-- Open regular coordinate patch around reference azimuthal angles `φ₀ : Fin N → ℝ` in even
spatial dimension `2 * N`. -/
def evenChartDomain (N : ℕ) (φ₀ : Fin N → ℝ) : Set (EuclideanSpace ℝ (Fin (2 * N))) :=
  {x | ∀ i : Fin N, 0 < Real.cos (φ₀ i) * x ⟨2 * i.val, by omega⟩ +
    Real.sin (φ₀ i) * x ⟨2 * i.val + 1, by omega⟩}

theorem isOpen_evenChartDomain (N : ℕ) (φ₀ : Fin N → ℝ) : IsOpen (evenChartDomain N φ₀) := by
  have hset : evenChartDomain N φ₀ = ⋂ i : Fin N, (fun x : EuclideanSpace ℝ (Fin (2 * N)) ↦
      Real.cos (φ₀ i) * x ⟨2 * i.val, by omega⟩ +
      Real.sin (φ₀ i) * x ⟨2 * i.val + 1, by omega⟩) ⁻¹' Set.Ioi 0 := by
    ext x; simp [evenChartDomain]
  rw [hset]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage ?_
  have hc1 := (EuclideanSpace.proj (⟨2 * i.val, by omega⟩ : Fin (2 * N)) :
    EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] ℝ).continuous
  have hc2 := (EuclideanSpace.proj (⟨2 * i.val + 1, by omega⟩ : Fin (2 * N)) :
    EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] ℝ).continuous
  exact (continuous_const.mul hc1).add (continuous_const.mul hc2)

/-- Even planar radius `ρ_i = √(x_{2i}² + x_{2i+1}²)`. -/
def ρEven {N : ℕ} (x : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) : ℝ :=
  Real.sqrt (x ⟨2 * i.val, by omega⟩ ^ 2 + x ⟨2 * i.val + 1, by omega⟩ ^ 2)

/-- Even tail squared sum `∑_{i ≥ k} ρ_i²`. -/
def tailSumSqEven {N : ℕ} (x : EuclideanSpace ℝ (Fin (2 * N))) (k : ℕ) : ℝ :=
  ∑ i : Fin N with k ≤ i.val,
    (x ⟨2 * i.val, by omega⟩ ^ 2 + x ⟨2 * i.val + 1, by omega⟩ ^ 2)

/-- Even inverse radial coordinate `r = √(∑ x_k²)`. -/
def rEvenChart {N : ℕ} (x : EuclideanSpace ℝ (Fin (2 * N))) : ℝ :=
  Real.sqrt (∑ k : Fin (2 * N), x k ^ 2)

/-- Even inverse polar coordinates `θ_a = arctan(√(tailSumSq(a + 1)) / ρ_a)`. -/
def θEvenChart {N : ℕ} (x : EuclideanSpace ℝ (Fin (2 * N))) (a : Fin (N - 1)) : ℝ :=
  Real.arctan (Real.sqrt (tailSumSqEven x (a.val + 1)) / ρEven x ⟨a.val, by omega⟩)

/-- Even inverse azimuthal coordinates `φ_i = atan2Rot (φ₀ i) x_{2i} x_{2i+1}`. -/
def φEvenChart (N : ℕ) (φ₀ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin (2 * N)))
    (i : Fin N) : ℝ :=
  atan2Rot (φ₀ i) (x ⟨2 * i.val, by omega⟩) (x ⟨2 * i.val + 1, by omega⟩)

/-- Forward even polyspherical coordinate map on packed vector `(r, θ, φ)` (`1 ≤ N`). -/
def evenCoordMap (N : ℕ) (hN : 1 ≤ N) (u : EuclideanSpace ℝ (Fin (2 * N))) :
    EuclideanSpace ℝ (Fin (2 * N)) :=
  polysphericalEven N (u ⟨0, by omega⟩) (fun a ↦ u ⟨a.val + 1, by omega⟩)
    (fun i ↦ u ⟨i.val + N, by omega⟩)

/-- Regular-patch inverse chart `Ψ_even` on `EuclideanSpace ℝ (Fin (2 * N))`. -/
def evenChart (N : ℕ) (φ₀ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    EuclideanSpace ℝ (Fin (2 * N)) :=
  WithLp.toLp 2 fun k : Fin (2 * N) ↦
    if h0 : k.val = 0 then rEvenChart x
    else if h : k.val < N then θEvenChart x ⟨k.val - 1, by omega⟩
    else φEvenChart N φ₀ x ⟨k.val - N, by omega⟩

private lemma pair_sum_eq_sum_even {N : ℕ} (f : Fin (2 * N) → ℝ) :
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

private lemma ρEven_pos_of_mem {N : ℕ} {φ₀ : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin (2 * N))}
    (hx : x ∈ evenChartDomain N φ₀) (i : Fin N) : 0 < ρEven x i := by
  have hi := hx i
  have hsq : (Real.cos (φ₀ i) * x ⟨2 * i.val, by omega⟩ +
      Real.sin (φ₀ i) * x ⟨2 * i.val + 1, by omega⟩) ^ 2 +
      (-Real.sin (φ₀ i) * x ⟨2 * i.val, by omega⟩ +
      Real.cos (φ₀ i) * x ⟨2 * i.val + 1, by omega⟩) ^ 2 =
      x ⟨2 * i.val, by omega⟩ ^ 2 + x ⟨2 * i.val + 1, by omega⟩ ^ 2 :=
    cos_sin_atan2Rot_denom_sq _ _ _
  refine Real.sqrt_pos.mpr ?_
  rw [← hsq]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hi) (sq_nonneg _)

private lemma tailSumSqEven_pos_of_mem {N : ℕ} {φ₀ : Fin N → ℝ}
    {x : EuclideanSpace ℝ (Fin (2 * N))} (hx : x ∈ evenChartDomain N φ₀)
    {k : ℕ} (hk : k < N) : 0 < tailSumSqEven x k := by
  refine Finset.sum_pos' (fun i _ ↦ by positivity) ⟨⟨k, hk⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, ?_⟩
  have hpos := ρEven_pos_of_mem hx ⟨k, hk⟩
  have hsq : ρEven x ⟨k, hk⟩ ^ 2 =
      x ⟨2 * k, by omega⟩ ^ 2 + x ⟨2 * k + 1, by omega⟩ ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [← hsq]; exact sq_pos_of_pos hpos

private lemma tailSumSqEven_zero {N : ℕ} (x : EuclideanSpace ℝ (Fin (2 * N))) :
    tailSumSqEven x 0 = ∑ k : Fin (2 * N), x k ^ 2 := by
  rw [tailSumSqEven, Finset.filter_true_of_mem (fun i _ ↦ Nat.zero_le _)]
  exact pair_sum_eq_sum_even (fun k ↦ x k ^ 2)

private lemma tailSumSqEven_step {N : ℕ} (x : EuclideanSpace ℝ (Fin (2 * N)))
    {k : ℕ} (hk : k < N) :
    tailSumSqEven x k =
      ρEven x ⟨k, hk⟩ ^ 2 + tailSumSqEven x (k + 1) := by
  have hsplit : (Finset.univ.filter fun i : Fin N ↦ k ≤ i.val) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin N ↦ k + 1 ≤ i.val) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨k, hk⟩ : Fin N) ∉ Finset.univ.filter (fun i : Fin N ↦ k + 1 ≤ i.val) := by
    simp
  rw [tailSumSqEven, hsplit, Finset.sum_insert hnot, ← tailSumSqEven, ρEven,
    Real.sq_sqrt (by positivity)]

private lemma tailSumSqEven_last {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    tailSumSqEven x (N - 1) = ρEven x ⟨N - 1, by omega⟩ ^ 2 := by
  have hempty : (Finset.univ.filter fun i : Fin N ↦ N - 1 + 1 ≤ i.val) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; have := i.isLt; omega
  have h := tailSumSqEven_step x (by omega : N - 1 < N)
  rw [h, tailSumSqEven, hempty, Finset.sum_empty, add_zero]

/-- `evenCoordMap N hN` is `C^∞` everywhere on `EuclideanSpace ℝ (Fin (2 * N))`. -/
theorem contDiff_evenCoordMap (N : ℕ) (hN : 1 ≤ N) :
    ContDiff ℝ ⊤ (evenCoordMap N hN) := by
  refine (EuclideanSpace.equiv (Fin (2 * N)) ℝ).symm.toContinuousLinearMap.contDiff.comp ?_
  rw [contDiff_pi]; intro k
  have hk := k.isLt
  obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  subst hN'
  let L : EuclideanSpace ℝ (Fin (2 * (N' + 1))) →L[ℝ] EuclideanSpace ℝ (Fin N') :=
    (EuclideanSpace.equiv (Fin N') ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun a : Fin N' ↦ EuclideanSpace.proj ⟨a.val + 1, by omega⟩)
  have hr : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
      u ⟨0, by omega⟩) :=
    (EuclideanSpace.proj (⟨0, by omega⟩ : Fin (2 * (N' + 1))) :
      EuclideanSpace ℝ (Fin (2 * (N' + 1))) →L[ℝ] ℝ).contDiff
  have hμ : ∀ j : Fin (N' + 1), ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
      polysphericalCosineEven (N' + 1) (fun a ↦ u ⟨a.val + 1, by omega⟩) j) := fun j ↦ by
    have hcomp : (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
        polysphericalCosineEven (N' + 1) (fun a ↦ u ⟨a.val + 1, by omega⟩) j) =
        (fun θ : EuclideanSpace ℝ (Fin N') ↦ hypersphericalDirection N' θ j) ∘ L := by
      ext u; simp [polysphericalCosineEven_succ, L]
    rw [hcomp]
    exact (contDiff_hypersphericalDirection N' j).comp L.contDiff
  rcases Nat.even_or_odd' k.val with ⟨i, hi | hi⟩
  · have hi2 : 2 * i < 2 * (N' + 1) := by omega
    have hkeq : k = ⟨2 * i, hi2⟩ := Fin.ext hi
    rw [hkeq]
    have hi_lt : i < N' + 1 := by omega
    have hfun : (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
        evenCoordMap (N' + 1) hN u ⟨2 * i, hi2⟩) =
        fun u ↦ u ⟨0, by omega⟩ *
          polysphericalCosineEven (N' + 1) (fun a ↦ u ⟨a.val + 1, by omega⟩) ⟨i, hi_lt⟩ *
          Real.cos (u ⟨i + (N' + 1), by omega⟩) := by
      ext u; exact polysphericalEven_apply_even (N' + 1) _ _ _ ⟨i, hi_lt⟩
    change ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
      evenCoordMap (N' + 1) hN u ⟨2 * i, hi2⟩)
    rw [hfun]
    have hφ : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
        Real.cos (u ⟨i + (N' + 1), by omega⟩)) :=
      (EuclideanSpace.proj (⟨i + (N' + 1), by omega⟩ : Fin (2 * (N' + 1))) :
        EuclideanSpace ℝ (Fin (2 * (N' + 1))) →L[ℝ] ℝ).contDiff.cos
    exact (hr.mul (hμ ⟨i, hi_lt⟩)).mul hφ
  · have hi2 : 2 * i + 1 < 2 * (N' + 1) := by omega
    have hkeq : k = ⟨2 * i + 1, hi2⟩ := Fin.ext hi
    rw [hkeq]
    have hi_lt : i < N' + 1 := by omega
    have hfun : (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
        evenCoordMap (N' + 1) hN u ⟨2 * i + 1, hi2⟩) =
        fun u ↦ u ⟨0, by omega⟩ *
          polysphericalCosineEven (N' + 1) (fun a ↦ u ⟨a.val + 1, by omega⟩) ⟨i, hi_lt⟩ *
          Real.sin (u ⟨i + (N' + 1), by omega⟩) := by
      ext u; exact polysphericalEven_apply_odd (N' + 1) _ _ _ ⟨i, hi_lt⟩
    change ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
      evenCoordMap (N' + 1) hN u ⟨2 * i + 1, hi2⟩)
    rw [hfun]
    have hφ : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
        Real.sin (u ⟨i + (N' + 1), by omega⟩)) :=
      (EuclideanSpace.proj (⟨i + (N' + 1), by omega⟩ : Fin (2 * (N' + 1))) :
        EuclideanSpace ℝ (Fin (2 * (N' + 1))) →L[ℝ] ℝ).contDiff.sin
    exact (hr.mul (hμ ⟨i, hi_lt⟩)).mul hφ

/-- `evenChart N φ₀` is `C^∞` (hence `C^2` and differentiable) at every point in `evenChartDomain`.
-/
theorem contDiffAt_evenChart {N : ℕ} (hN : 1 ≤ N) (φ₀ : Fin N → ℝ)
    {x : EuclideanSpace ℝ (Fin (2 * N))} (hx : x ∈ evenChartDomain N φ₀) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (evenChart N φ₀) x := by
  refine (EuclideanSpace.equiv (Fin (2 * N)) ℝ).symm.toContinuousLinearMap.contDiff.contDiffAt.comp
    x ?_
  rw [contDiffAt_pi]; intro k
  have hp : ∀ m : Fin (2 * N), ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin (2 * N)) ↦ y m) x :=
    fun m ↦ (EuclideanSpace.proj m :
      EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] ℝ).contDiff.contDiffAt
  have hρ_cd : ∀ i : Fin N, ContDiffAt ℝ n (fun y ↦ ρEven y i) x := fun i ↦ by
    have hsum : ContDiffAt ℝ n (fun y ↦
        y ⟨2 * i.val, by omega⟩ ^ 2 + y ⟨2 * i.val + 1, by omega⟩ ^ 2) x :=
      ((hp _).pow 2).add ((hp _).pow 2)
    have hne : x ⟨2 * i.val, by omega⟩ ^ 2 + x ⟨2 * i.val + 1, by omega⟩ ^ 2 ≠ 0 := by
      have hsq : ρEven x i ^ 2 = x ⟨2 * i.val, by omega⟩ ^ 2 + x ⟨2 * i.val + 1, by omega⟩ ^ 2 :=
        Real.sq_sqrt (by positivity)
      rw [← hsq]; exact pow_ne_zero 2 (ρEven_pos_of_mem hx i).ne'
    exact (Real.contDiffAt_sqrt hne).comp x hsum
  have hk := k.isLt; by_cases h0 : k.val = 0
  · dsimp only [evenChart, WithLp.ofLp_toLp]; simp only [h0, ↓reduceDIte]
    have hsum : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin (2 * N)) ↦
        ∑ m : Fin (2 * N), y m ^ 2) x :=
      ContDiffAt.sum fun m _ ↦ (hp m).pow 2
    have hne : ∑ m : Fin (2 * N), x m ^ 2 ≠ 0 := by
      rw [← tailSumSqEven_zero]; exact (tailSumSqEven_pos_of_mem hx hN).ne'
    exact (Real.contDiffAt_sqrt hne).comp x hsum
  · by_cases hlt : k.val < N
    · dsimp only [evenChart, WithLp.ofLp_toLp]; simp only [h0, hlt, ↓reduceDIte, θEvenChart]
      set a : Fin (N - 1) := ⟨k.val - 1, by omega⟩
      have htail : ContDiffAt ℝ n (fun y ↦ Real.sqrt (tailSumSqEven y (a.val + 1))) x := by
        have hsum : ContDiffAt ℝ n (fun y ↦ tailSumSqEven y (a.val + 1)) x :=
          ContDiffAt.sum fun i _ ↦ ((hp _).pow 2).add ((hp _).pow 2)
        exact (Real.contDiffAt_sqrt (tailSumSqEven_pos_of_mem hx (by omega)).ne').comp x hsum
      exact (Real.contDiff_arctan.contDiffAt).comp x
        (htail.div (hρ_cd ⟨a.val, by omega⟩) (ρEven_pos_of_mem hx _).ne')
    · dsimp only [evenChart, WithLp.ofLp_toLp]; simp only [h0, hlt, ↓reduceDIte, φEvenChart]
      exact contDiffAt_atan2Rot (hp _) (hp _) (hx _)

/-- Right-inverse identity `evenCoordMap N hN (evenChart N φ₀ x) = x` on `evenChartDomain`. -/
theorem evenCoordMap_evenChart {N : ℕ} (hN : 1 ≤ N) (φ₀ : Fin N → ℝ)
    {x : EuclideanSpace ℝ (Fin (2 * N))} (hx : x ∈ evenChartDomain N φ₀) :
    evenCoordMap N hN (evenChart N φ₀ x) = x := by
  let u := evenChart N φ₀ x
  have hu0 : u ⟨0, by omega⟩ = rEvenChart x := by
    dsimp only [u, evenChart, WithLp.ofLp_toLp]
    split_ifs <;> first | omega | rfl
  have huθ : ∀ a : Fin (N - 1), u ⟨a.val + 1, by omega⟩ = θEvenChart x a := fun a ↦ by
    have ha := a.isLt
    dsimp only [u, evenChart, WithLp.ofLp_toLp]
    split_ifs <;> first | contradiction | omega | rfl
  have huφ : ∀ i : Fin N, u ⟨i.val + N, by omega⟩ = φEvenChart N φ₀ x i := fun i ↦ by
    have hi := i.isLt
    dsimp only [u, evenChart, WithLp.ofLp_toLp]
    split_ifs <;> first | omega | (congr 1; exact Fin.ext (by simp))
  have hcosθ : ∀ a : Fin (N - 1), Real.cos (θEvenChart x a) =
      ρEven x ⟨a.val, by omega⟩ / Real.sqrt (tailSumSqEven x a.val) := fun a ↦ by
    have ha := a.isLt
    rw [θEvenChart, cos_arctan_div (ρEven_pos_of_mem hx _),
      Real.sq_sqrt (tailSumSqEven_pos_of_mem hx (by omega)).le, ← tailSumSqEven_step x (by omega)]
  have hsinθ : ∀ a : Fin (N - 1), Real.sin (θEvenChart x a) =
      Real.sqrt (tailSumSqEven x (a.val + 1)) / Real.sqrt (tailSumSqEven x a.val) := fun a ↦ by
    have ha := a.isLt
    rw [θEvenChart, sin_arctan_div (ρEven_pos_of_mem hx _),
      Real.sq_sqrt (tailSumSqEven_pos_of_mem hx (by omega)).le, ← tailSumSqEven_step x (by omega)]
  have hsin_prod : ∀ k : ℕ, k ≤ N - 1 →
      (∏ b : Fin (N - 1) with b.val < k, Real.sin (θEvenChart x b)) =
        Real.sqrt (tailSumSqEven x k) / rEvenChart x := fun k hk ↦ by
    induction k with
    | zero =>
      have hempty : (Finset.univ.filter fun b : Fin (N - 1) ↦ b.val < 0) = ∅ := by ext b; simp
      rw [hempty, Finset.prod_empty, tailSumSqEven_zero, rEvenChart, div_self]
      rw [← tailSumSqEven_zero]; exact (Real.sqrt_pos.mpr (tailSumSqEven_pos_of_mem hx hN)).ne'
    | succ k' ih =>
      have hsplit : (Finset.univ.filter fun b : Fin (N - 1) ↦ b.val < k' + 1) =
          insert ⟨k', by omega⟩ (Finset.univ.filter fun b : Fin (N - 1) ↦ b.val < k') := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hsplit, Finset.prod_insert (by simp), ih (by omega), hsinθ ⟨k', by omega⟩]
      have hpos : Real.sqrt (tailSumSqEven x k') ≠ 0 :=
        (Real.sqrt_pos.mpr (tailSumSqEven_pos_of_mem hx (by omega))).ne'
      field_simp [hpos]
  have hr_ne : rEvenChart x ≠ 0 := by
    rw [rEvenChart, ← tailSumSqEven_zero]
    exact (Real.sqrt_pos.mpr (tailSumSqEven_pos_of_mem hx hN)).ne'
  have hrμ : ∀ i : Fin N, rEvenChart x * polysphericalCosineEven N
      (fun a ↦ u ⟨a.val + 1, by omega⟩) i = ρEven x i := fun i ↦ by
    obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    subst hN'
    have hμ : polysphericalCosineEven (N' + 1) (fun a ↦ u ⟨a.val + 1, by omega⟩) i =
        hypersphericalDirection N' (fun a ↦ θEvenChart x a) i := by
      rw [polysphericalCosineEven_succ]
      exact congrArg (hypersphericalDirection N' · i) (funext huθ)
    rw [hμ]
    by_cases hi : i.val < N'
    · rw [hypersphericalDirection_eq_prod_of_lt _ hi]
      have hsp : (∏ b : Fin N' with b.val < i.val, Real.sin (θEvenChart x b)) =
          ∏ b : Fin (N'.succ - 1) with b.val < i.val, Real.sin (θEvenChart x b) := rfl
      rw [hsp, hsin_prod i.val (by omega), hcosθ ⟨i.val, hi⟩]
      have hpos : Real.sqrt (tailSumSqEven x i.val) ≠ 0 :=
        (Real.sqrt_pos.mpr (tailSumSqEven_pos_of_mem hx i.isLt)).ne'
      field_simp [hr_ne, hpos]
    · have hle : N' ≤ i.val := not_lt.mp hi
      have hlt : i.val < N' + 1 := i.isLt
      have his : i = ⟨N', Nat.lt_succ_self N'⟩ := Fin.ext (by dsimp; omega)
      rw [his, hypersphericalDirection_last]
      have hsp : (∏ b : Fin N', Real.sin (θEvenChart x b)) =
          ∏ b : Fin (N'.succ - 1) with b.val < N', Real.sin (θEvenChart x b) := by
        refine Finset.prod_bij (fun b _ ↦ ⟨b.val, b.isLt⟩)
          (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun c _ ↦ ⟨⟨c.val, c.isLt⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      rw [hsp, hsin_prod N' le_rfl,
        show tailSumSqEven x N' = ρEven x ⟨N', Nat.lt_succ_self N'⟩ ^ 2 from by
          simpa using tailSumSqEven_last (by omega : 1 ≤ N' + 1) x,
        Real.sqrt_sq (ρEven_pos_of_mem hx _).le]
      field_simp [hr_ne]
  ext k
  have hk := k.isLt
  rcases Nat.even_or_odd' k.val with ⟨i, hi | hi⟩
  · have hi2 : 2 * i < 2 * N := by omega
    have hkeq : k = ⟨2 * i, hi2⟩ := Fin.ext hi
    have hi_lt : i < N := by omega
    rw [hkeq, evenCoordMap, polysphericalEven_apply_even _ _ _ _ ⟨i, hi_lt⟩, hu0, hrμ, huφ,
      φEvenChart, cos_atan2Rot (hx ⟨i, hi_lt⟩)]
    exact mul_div_cancel₀ _ (ρEven_pos_of_mem hx _).ne'
  · have hi2 : 2 * i + 1 < 2 * N := by omega
    have hkeq : k = ⟨2 * i + 1, hi2⟩ := Fin.ext hi
    have hi_lt : i < N := by omega
    rw [hkeq, evenCoordMap, polysphericalEven_apply_odd _ _ _ _ ⟨i, hi_lt⟩, hu0, hrμ, huφ,
      φEvenChart, sin_atan2Rot (hx ⟨i, hi_lt⟩)]
    exact mul_div_cancel₀ _ (ρEven_pos_of_mem hx _).ne'

/-- `evenCoordMap N hN u₀` lies in `evenChartDomain N φ₀` and is inverted by `evenChart N φ₀`
when `0 < r₀` and `θ₀ a ∈ (0, π / 2)` (`φ₀ i = u₀ (i + N)`). -/
theorem evenChart_evenCoordMap {N : ℕ} (hN : 1 ≤ N) {r₀ : ℝ} {θ₀ : Fin (N - 1) → ℝ}
    {φ₀ : Fin N → ℝ} (hr₀ : 0 < r₀) (hθ₀ : ∀ a, θ₀ a ∈ Set.Ioo 0 (Real.pi / 2)) :
    let u₀ : EuclideanSpace ℝ (Fin (2 * N)) := WithLp.toLp 2 fun k ↦
      if h0 : k.val = 0 then r₀
      else if h : k.val < N then θ₀ ⟨k.val - 1, by omega⟩
      else φ₀ ⟨k.val - N, by omega⟩
    let x₀ := evenCoordMap N hN u₀
    x₀ ∈ evenChartDomain N φ₀ ∧ evenChart N φ₀ x₀ = u₀ := by
  intro u₀ x₀
  have hu0 : u₀ ⟨0, by omega⟩ = r₀ := by
    dsimp only [u₀, WithLp.ofLp_toLp]
    split_ifs <;> first | omega | rfl
  have huθ : ∀ a : Fin (N - 1), u₀ ⟨a.val + 1, by omega⟩ = θ₀ a := fun a ↦ by
    have ha := a.isLt
    dsimp only [u₀, WithLp.ofLp_toLp]
    split_ifs <;> first | contradiction | omega | rfl
  have huφ : ∀ i : Fin N, u₀ ⟨i.val + N, by omega⟩ = φ₀ i := fun i ↦ by
    have hi := i.isLt
    dsimp only [u₀, WithLp.ofLp_toLp]
    split_ifs <;> first | omega | (congr 1; exact Fin.ext (by simp))
  have hsin_pos : ∀ a, 0 < Real.sin (θ₀ a) := fun a ↦
    Real.sin_pos_of_pos_of_lt_pi (hθ₀ a).1 (by linarith [(hθ₀ a).2, Real.pi_pos])
  have hcos_pos : ∀ a, 0 < Real.cos (θ₀ a) := fun a ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ₀ a).1, Real.pi_pos], (hθ₀ a).2⟩
  have hμ_pos : ∀ i : Fin N, 0 < polysphericalCosineEven N θ₀ i := fun i ↦ by
    obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [polysphericalCosineEven_succ]
    by_cases hi : i.val < N'
    · rw [hypersphericalDirection_eq_prod_of_lt _ hi]
      exact mul_pos (Finset.prod_pos fun c _ ↦ hsin_pos c) (hcos_pos _)
    · have hle : N' ≤ i.val := not_lt.mp hi
      have hlt : i.val < N' + 1 := i.isLt
      have his : i = ⟨N', Nat.lt_succ_self N'⟩ := Fin.ext (by dsimp; omega)
      rw [his, hypersphericalDirection_last]; exact Finset.prod_pos fun c _ ↦ hsin_pos c
  have hx_even : ∀ i : Fin N, x₀ ⟨2 * i.val, by omega⟩ =
      r₀ * polysphericalCosineEven N θ₀ i * Real.cos (φ₀ i) := fun i ↦ by
    dsimp only [x₀, evenCoordMap]; rw [polysphericalEven_apply_even, hu0]
    simp_rw [huθ, huφ]
  have hx_odd : ∀ i : Fin N, x₀ ⟨2 * i.val + 1, by omega⟩ =
      r₀ * polysphericalCosineEven N θ₀ i * Real.sin (φ₀ i) := fun i ↦ by
    dsimp only [x₀, evenCoordMap]; rw [polysphericalEven_apply_odd, hu0]
    simp_rw [huθ, huφ]
  have hx_mem : x₀ ∈ evenChartDomain N φ₀ := fun i ↦ by
    rw [hx_even i, hx_odd i]
    have hlin : Real.cos (φ₀ i) * (r₀ * polysphericalCosineEven N θ₀ i * Real.cos (φ₀ i)) +
        Real.sin (φ₀ i) * (r₀ * polysphericalCosineEven N θ₀ i * Real.sin (φ₀ i)) =
        r₀ * polysphericalCosineEven N θ₀ i := by
      linear_combination (r₀ * polysphericalCosineEven N θ₀ i) * Real.sin_sq_add_cos_sq (φ₀ i)
    rw [hlin]; exact mul_pos hr₀ (hμ_pos i)
  refine ⟨hx_mem, ?_⟩
  have hρ_eq : ∀ i : Fin N, ρEven x₀ i = r₀ * polysphericalCosineEven N θ₀ i := fun i ↦ by
    rw [ρEven, hx_even i, hx_odd i]
    have hsum : (r₀ * polysphericalCosineEven N θ₀ i * Real.cos (φ₀ i)) ^ 2 +
        (r₀ * polysphericalCosineEven N θ₀ i * Real.sin (φ₀ i)) ^ 2 =
        (r₀ * polysphericalCosineEven N θ₀ i) ^ 2 := by
      linear_combination (r₀ * polysphericalCosineEven N θ₀ i) ^ 2 *
        (Real.sin_sq_add_cos_sq (φ₀ i))
    rw [hsum, Real.sqrt_sq (mul_pos hr₀ (hμ_pos i)).le]
  have htail_eq : ∀ k : ℕ, k ≤ N →
      Real.sqrt (tailSumSqEven x₀ k) = r₀ *
        Real.sqrt (∑ i : Fin N with k ≤ i.val, polysphericalCosineEven N θ₀ i ^ 2) :=
    fun k _ ↦ by
      have hsum : tailSumSqEven x₀ k = r₀ ^ 2 *
          ∑ i : Fin N with k ≤ i.val, polysphericalCosineEven N θ₀ i ^ 2 := by
        rw [tailSumSqEven, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsq : ρEven x₀ i ^ 2 =
            x₀ ⟨2 * i.val, by omega⟩ ^ 2 + x₀ ⟨2 * i.val + 1, by omega⟩ ^ 2 :=
          Real.sq_sqrt (by positivity)
        rw [← hsq, hρ_eq i]; ring
      rw [hsum, Real.sqrt_mul (sq_nonneg r₀), Real.sqrt_sq hr₀.le]
  have hsum_tail_cos : ∀ a : Fin (N - 1),
      (∑ i : Fin N with a.val + 1 ≤ i.val, polysphericalCosineEven N θ₀ i ^ 2) =
        (∏ b : Fin (N - 1) with b.val < a.val, Real.sin (θ₀ b) ^ 2) *
          Real.sin (θ₀ a) ^ 2 := fun a ↦ by
    obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0); subst hN'
    have hrec : ∀ (m : ℕ) (θ : Fin m → ℝ) (k : ℕ), k ≤ m →
        (∑ i : Fin (m + 1) with k ≤ i.val, hypersphericalDirection m θ i ^ 2) =
          ∏ b : Fin m with b.val < k, Real.sin (θ b) ^ 2 := by
      intro m θ k hk
      induction m generalizing k with
      | zero =>
        obtain rfl : k = 0 := by omega
        simp [hypersphericalDirection_zero]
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
            refine Finset.sum_bij (fun i hi ↦ (⟨i.val - 1, by
                have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩ : Fin (m + 1)))
              (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := (Finset.mem_filter.mp hi).2; dsimp; omega⟩)
              (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
                have h1 := (Finset.mem_filter.mp hi₁).2
                have h2 := (Finset.mem_filter.mp hi₂).2
                have hv := congrArg Fin.val h; dsimp at hv; omega))
              (fun j hj ↦ ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩, Fin.ext rfl⟩)
              (fun i hi ↦ by
                have h1 := (Finset.mem_filter.mp hi).2
                have hieq : i = (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (m + 1)).succ :=
                  Fin.ext (by dsimp; omega)
                conv_lhs => rw [hieq, hypersphericalDirection_succ_succ, mul_pow])
          rw [hsum_s, ih _ k' (by omega)]
          have h0_mem : (0 : Fin (m + 1)) ∈ Finset.univ.filter (fun b : Fin (m + 1) ↦
              b.val < k' + 1) := by simp
          rw [← Finset.mul_prod_erase _ _ h0_mem]
          congr 1
          refine Finset.prod_bij (fun b hb ↦ (⟨b.val + 1, by
              have := (Finset.mem_filter.mp hb).2; omega⟩ : Fin (m + 1)))
            (fun b hb ↦ Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hb).2; dsimp; omega⟩⟩)
            (fun b₁ _ b₂ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
            (fun c hc ↦ ⟨⟨c.val - 1, by
                have hc1 := (Finset.mem_erase.mp hc).1
                have hcv : c.val ≠ 0 := fun h ↦ hc1 (Fin.ext h)
                have := c.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hc1 := (Finset.mem_erase.mp hc).1
                have hc2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hc).2).2
                have hcv : c.val ≠ 0 := fun h ↦ hc1 (Fin.ext h)
                dsimp; omega⟩, Fin.ext (by
                have hc1 := (Finset.mem_erase.mp hc).1
                have hcv : c.val ≠ 0 := fun h ↦ hc1 (Fin.ext h)
                dsimp; omega)⟩)
            (fun b _ ↦ rfl)
    have hr1 := hrec N' θ₀ (a.val + 1) (by omega)
    have hsplit : (Finset.univ.filter fun b : Fin N' ↦ b.val < a.val + 1) =
        insert a (Finset.univ.filter fun b : Fin N' ↦ b.val < a.val) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    simp_rw [polysphericalCosineEven_succ]
    rw [hr1, hsplit, Finset.prod_insert (by simp), mul_comm]; rfl
  ext k
  have hk := k.isLt; by_cases h0 : k.val = 0
  · have hkeq : k = ⟨0, by omega⟩ := Fin.ext h0; rw [hkeq, hu0]
    simp only [evenChart, WithLp.ofLp_toLp, ↓reduceDIte, rEvenChart]
    rw [← tailSumSqEven_zero, htail_eq 0 (Nat.zero_le _)]
    have h0' : (∑ i : Fin N with 0 ≤ i.val, polysphericalCosineEven N θ₀ i ^ 2) = 1 := by
      rw [Finset.filter_true_of_mem (fun i _ ↦ Nat.zero_le _), sum_sq_polysphericalCosineEven hN]
    rw [h0', Real.sqrt_one, mul_one]
  · by_cases hlt : k.val < N
    · simp only [evenChart, WithLp.ofLp_toLp, h0, hlt, ↓reduceDIte, θEvenChart]
      set a : Fin (N - 1) := ⟨k.val - 1, by omega⟩
      rw [htail_eq (a.val + 1) (by omega), hsum_tail_cos a,
        Real.sqrt_mul (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sqrt_sq (hsin_pos a).le, Finset.prod_pow,
        Real.sqrt_sq (Finset.prod_nonneg fun b _ ↦ (hsin_pos b).le), hρ_eq ⟨a.val, by omega⟩]
      obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      subst hN'
      have ha_lt : a.val < N' := a.isLt
      have hdir := hypersphericalDirection_eq_prod_of_lt (θ := (θ₀ : Fin N' → ℝ))
        (i := ⟨a.val, by omega⟩) ha_lt
      rw [polysphericalCosineEven_succ,
        show hypersphericalDirection N' θ₀ ⟨a.val, by omega⟩ =
          (∏ b : Fin N' with b.val < a.val, Real.sin (θ₀ b)) * Real.cos (θ₀ ⟨a.val, ha_lt⟩)
          from hdir]
      have hP : (∏ b : Fin N' with b.val < a.val, Real.sin (θ₀ b)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun b _ ↦ (hsin_pos b).ne'
      have hsp : (∏ b : Fin (N'.succ - 1) with b.val < a.val, Real.sin (θ₀ b)) =
          ∏ b : Fin N' with b.val < a.val, Real.sin (θ₀ b) := rfl
      rw [hsp]
      have hdiv : r₀ * ((∏ b : Fin N' with b.val < a.val, Real.sin (θ₀ b)) * Real.sin (θ₀ a)) /
          (r₀ * ((∏ b : Fin N' with b.val < a.val, Real.sin (θ₀ b)) *
            Real.cos (θ₀ ⟨a.val, ha_lt⟩))) = Real.tan (θ₀ a) := by
        rw [Real.tan_eq_sin_div_cos]; change _ / (r₀ * (_ * Real.cos (θ₀ a))) = _
        field_simp [hr₀.ne', hP, (hcos_pos a).ne']
      rw [hdiv, Real.arctan_tan (by linarith [(hθ₀ a).1, Real.pi_pos]) (hθ₀ a).2]
      have hkeq : k = ⟨a.val + 1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
      conv_rhs => rw [hkeq, huθ a]
    · simp only [evenChart, WithLp.ofLp_toLp, h0, hlt, ↓reduceDIte, φEvenChart]
      let i : Fin N := ⟨k.val - N, by omega⟩
      change atan2Rot (φ₀ i) (x₀ ⟨2 * i.val, by omega⟩) (x₀ ⟨2 * i.val + 1, by omega⟩) = u₀ k
      rw [hx_even i, hx_odd i, atan2Rot_cos_sin (φ₀ i) (r₀ * polysphericalCosineEven N θ₀ i)]
      have hkeq : k = ⟨i.val + N, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      conv_rhs => rw [hkeq, huφ i]

/-- Column `k` of `coordTangentMatrix (evenCoordMap N hN) u` equals the corresponding partial
derivative vector of `polysphericalEven`. -/
theorem coordTangentMatrix_evenCoordMap_col {N : ℕ} (hN : 1 ≤ N)
    (u : EuclideanSpace ℝ (Fin (2 * N))) (k : Fin (2 * N)) :
    (WithLp.toLp 2 fun j ↦ coordTangentMatrix (evenCoordMap N hN) u j k) =
      let r := u ⟨0, by omega⟩
      let θ : Fin (N - 1) → ℝ := fun a ↦ u ⟨a.val + 1, by omega⟩
      let φ : Fin N → ℝ := fun i ↦ u ⟨i.val + N, by omega⟩
      if h0 : k.val = 0 then deriv (fun s ↦ polysphericalEven N s θ φ) r
      else if h : k.val < N then
        deriv (fun t ↦ polysphericalEven N r (Function.update θ ⟨k.val - 1, by omega⟩ t) φ)
          (θ ⟨k.val - 1, by omega⟩)
      else
        have _hk := k.isLt
        deriv (fun ψ ↦ polysphericalEven N r θ (Function.update φ ⟨k.val - N, by omega⟩ ψ))
          (φ ⟨k.val - N, by omega⟩) := by
  let φMap : EuclideanSpace ℝ (Fin (2 * N)) → EuclideanSpace ℝ (Fin (2 * N)) := evenCoordMap N hN
  have hdiff : DifferentiableAt ℝ φMap u :=
    (contDiff_evenCoordMap N hN).differentiable (by simp) u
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
  · have hkeq : k = ⟨0, by omega⟩ := Fin.ext h0
    have harg : u k = u ⟨0, by omega⟩ := congrArg u hkeq
    dsimp only; split_ifs
    rw [harg]; congr 2; ext t
    dsimp only [φMap, evenCoordMap]
    have hu0 : Function.update u.ofLp k t ⟨0, by omega⟩ = t := by
      rw [← hkeq, Function.update_self]
    have huθ : (fun a : Fin (N - 1) ↦ Function.update u.ofLp k t ⟨a.val + 1, by omega⟩) =
        fun a ↦ u ⟨a.val + 1, by omega⟩ := by
      ext a; rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp [h0]))]
    have huφ : (fun i : Fin N ↦ Function.update u.ofLp k t ⟨i.val + N, by omega⟩) =
        fun i ↦ u ⟨i.val + N, by omega⟩ := by
      ext i
      rw [Function.update_of_ne (Fin.ne_of_val_ne (by have hi := i.isLt; simp [h0]; omega))]
    rw [hu0, huθ, huφ]
  · by_cases hlt : k.val < N
    · simp only [h0, hlt, ↓reduceDIte]
      set a₀ : Fin (N - 1) := ⟨k.val - 1, by omega⟩
      have hka : k = ⟨a₀.val + 1, by omega⟩ := Fin.ext (by dsimp [a₀]; omega)
      have harg : u k = u ⟨a₀.val + 1, by omega⟩ := congrArg u hka
      rw [harg]; congr 2; ext t
      dsimp only [φMap, evenCoordMap]
      have hu0 : Function.update u.ofLp k t ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
      have huθ : (fun a : Fin (N - 1) ↦ Function.update u.ofLp k t ⟨a.val + 1, by omega⟩) =
          Function.update (fun a ↦ u ⟨a.val + 1, by omega⟩) a₀ t := by
        ext a; by_cases ha : a = a₀
        · subst ha; rw [← hka, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (by intro h; exact ha (Fin.ext (by
              have hv := congrArg Fin.val (h.trans hka); dsimp at hv; omega))),
            Function.update_of_ne ha]
      have huφ : (fun i : Fin N ↦ Function.update u.ofLp k t ⟨i.val + N, by omega⟩) =
          fun i ↦ u ⟨i.val + N, by omega⟩ := by
        ext i; rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]
      rw [hu0, huθ, huφ]
    · simp only [h0, hlt, ↓reduceDIte]
      set i₀ : Fin N := ⟨k.val - N, by omega⟩
      have hki : k = ⟨i₀.val + N, by omega⟩ := Fin.ext (by dsimp [i₀]; omega)
      have harg : u k = u ⟨i₀.val + N, by omega⟩ := congrArg u hki
      rw [harg]; congr 2; ext t
      dsimp only [φMap, evenCoordMap]
      have hu0 : Function.update u.ofLp k t ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
      have huθ : (fun a : Fin (N - 1) ↦ Function.update u.ofLp k t ⟨a.val + 1, by omega⟩) =
          fun a ↦ u ⟨a.val + 1, by omega⟩ := by
        ext a; rw [Function.update_of_ne (Fin.ne_of_val_ne (by have ha := a.isLt; simp; omega))]
      have huφ : (fun i : Fin N ↦ Function.update u.ofLp k t ⟨i.val + N, by omega⟩) =
          Function.update (fun i ↦ u ⟨i.val + N, by omega⟩) i₀ t := by
        ext i; by_cases hi : i = i₀
        · subst hi; rw [← hki, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (by intro h; exact hi (Fin.ext (by
              have hv := congrArg Fin.val (h.trans hki); dsimp at hv; omega))),
            Function.update_of_ne hi]
      rw [hu0, huθ, huφ]

/-- `Tᵀ * T = Matrix.diagonal (Geometry.Polyspherical.polysphericalMetricEvenDiag N ...)`
everywhere globally. -/
theorem transpose_mul_coordTangentMatrix_evenCoordMap {N : ℕ} (hN : 1 ≤ N)
    (u : EuclideanSpace ℝ (Fin (2 * N))) :
    (coordTangentMatrix (evenCoordMap N hN) u)ᵀ *
        (coordTangentMatrix (evenCoordMap N hN) u) =
      Matrix.diagonal (Geometry.Polyspherical.polysphericalMetricEvenDiag N
        (u ⟨0, by omega⟩) (fun a ↦ u ⟨a.val + 1, by omega⟩)) := by
  let r := u ⟨0, by omega⟩
  let θ : Fin (N - 1) → ℝ := fun a ↦ u ⟨a.val + 1, by omega⟩
  let φ : Fin N → ℝ := fun i ↦ u ⟨i.val + N, by omega⟩
  ext k l
  have hinner :
      ((coordTangentMatrix (evenCoordMap N hN) u)ᵀ *
        (coordTangentMatrix (evenCoordMap N hN) u)) k l =
      ⟪WithLp.toLp 2 (fun j ↦ coordTangentMatrix (evenCoordMap N hN) u j k),
        WithLp.toLp 2 (fun j ↦ coordTangentMatrix (evenCoordMap N hN) u j l)⟫_ℝ := by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner, coordTangentMatrix_evenCoordMap_col hN u k,
    coordTangentMatrix_evenCoordMap_col hN u l]
  have hk := k.isLt; have hl := l.isLt
  by_cases hkl : k = l
  · subst hkl
    rw [Matrix.diagonal_apply_eq, Geometry.Polyspherical.polysphericalMetricEvenDiag_def]
    split_ifs with h0 hlt
    · rw [real_inner_self_eq_norm_sq]; exact norm_sq_deriv_polysphericalEven_radial hN r θ φ
    · exact (inner_deriv_polysphericalEven_polar N r θ φ ⟨k.val - 1, by omega⟩
        ⟨k.val - 1, by omega⟩).trans (by simp [r, θ, Fin.lt_def])
    · exact (inner_deriv_polysphericalEven_azimuth N r θ φ ⟨k.val - N, by omega⟩
        ⟨k.val - N, by omega⟩).trans (by simp [r, θ])
  · rw [Matrix.diagonal_apply_ne _ hkl]
    split_ifs with hk0 hkn hl0 hln
    · exact False.elim (hkl (Fin.ext (by omega)))
    · exact inner_deriv_polysphericalEven_radial_polar N r θ φ _
    · exact inner_deriv_polysphericalEven_radial_azimuth N r θ φ _
    · rw [real_inner_comm]; exact inner_deriv_polysphericalEven_radial_polar N r θ φ _
    · have ha : (⟨k.val - 1, by omega⟩ : Fin (N - 1)) ≠ ⟨l.val - 1, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      rw [inner_deriv_polysphericalEven_polar]; simp [ha]
    · exact inner_deriv_polysphericalEven_polar_azimuth N r θ φ _ _
    · rw [real_inner_comm]; exact inner_deriv_polysphericalEven_radial_azimuth N r θ φ _
    · rw [real_inner_comm]; exact inner_deriv_polysphericalEven_polar_azimuth N r θ φ _ _
    · have hi : (⟨k.val - N, by omega⟩ : Fin N) ≠ ⟨l.val - N, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      rw [inner_deriv_polysphericalEven_azimuth]; simp [hi]

/-- Product of `Geometry.Polyspherical.polysphericalMetricEvenDiag N r θ` matches the radial-polar
weight in `polysphericalPolarLaplacian_even`. -/
theorem prod_evenCoordMetricDiag {N : ℕ} (hN : 1 ≤ N) (r : ℝ) (θ : Fin (N - 1) → ℝ) :
    (∏ l : Fin (2 * N), Geometry.Polyspherical.polysphericalMetricEvenDiag N r θ l) =
      r ^ (2 * (2 * N - 1)) * ∏ b : Fin (N - 1),
        (Real.cos (θ b) ^ 2 * Real.sin (θ b) ^ (2 * (2 * (N - 1) - 2 * b.val - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hsplit : (∏ l : Fin (2 * (m + 1)),
        Geometry.Polyspherical.polysphericalMetricEvenDiag (m + 1) r θ l) =
      (∏ a : Fin m, r ^ 2 * ∏ c : Fin m with c.val < a.val, Real.sin (θ c) ^ 2) *
        ∏ i : Fin (m + 1), r ^ 2 * polysphericalCosineEven (m + 1) θ i ^ 2 := by
    have h1 : (∏ l : Fin (2 * (m + 1)),
          Geometry.Polyspherical.polysphericalMetricEvenDiag (m + 1) r θ l) =
        Geometry.Polyspherical.polysphericalMetricEvenDiag (m + 1) r θ ⟨0, by omega⟩ *
          ((∏ a : Fin m,
              Geometry.Polyspherical.polysphericalMetricEvenDiag (m + 1) r θ
                ⟨a.val + 1, by omega⟩) *
            ∏ i : Fin (m + 1),
              Geometry.Polyspherical.polysphericalMetricEvenDiag (m + 1) r θ
                ⟨i.val + (m + 1), by omega⟩) := by
      let e : Fin (2 * (m + 1)) ≃ Fin ((m + 1) + (m + 1)) := finCongr (by omega)
      have he := Fintype.prod_equiv e
        (Geometry.Polyspherical.polysphericalMetricEvenDiag (m + 1) r θ)
        (fun k ↦ Geometry.Polyspherical.polysphericalMetricEvenDiag (m + 1) r θ ⟨k.val, by omega⟩)
        fun k ↦ rfl
      rw [he, Fin.prod_univ_add, Fin.prod_univ_succ, mul_assoc]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; exact Fin.ext (by simp)
    rw [h1, Geometry.Polyspherical.polysphericalMetricEvenDiag_apply_zero (by omega), one_mul]
    have hp : ∀ a : Fin m,
        Geometry.Polyspherical.polysphericalMetricEvenDiag (m + 1) r θ ⟨a.val + 1, by omega⟩ =
        r ^ 2 * ∏ c : Fin m with c.val < a.val, Real.sin (θ c) ^ 2 := fun a ↦
      Geometry.Polyspherical.polysphericalMetricEvenDiag_apply_polar r θ a
    have ha : ∀ i : Fin (m + 1),
        Geometry.Polyspherical.polysphericalMetricEvenDiag (m + 1) r θ
          ⟨i.val + (m + 1), by omega⟩ =
        r ^ 2 * polysphericalCosineEven (m + 1) θ i ^ 2 := fun i ↦
      Geometry.Polyspherical.polysphericalMetricEvenDiag_apply_azim r θ i
    rw [Finset.prod_congr rfl fun a _ ↦ hp a, Finset.prod_congr rfl fun i _ ↦ ha i]
  rw [hsplit, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hr_pow : (r ^ 2) ^ m * (r ^ 2) ^ (m + 1) = r ^ (2 * (2 * (m + 1) - 1)) := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  have hcos_prod : (∏ i : Fin (m + 1), polysphericalCosineEven (m + 1) θ i ^ 2) =
      (∏ b : Fin m, Real.cos (θ b) ^ 2) *
        ∏ b : Fin m, (Real.sin (θ b) ^ 2) ^ (m - b.val) := by
    rw [Fin.prod_univ_castSucc]
    have hlast : polysphericalCosineEven (m + 1) θ (Fin.last m) ^ 2 =
        ∏ b : Fin m, Real.sin (θ b) ^ 2 := by
      rw [polysphericalCosineEven_succ]
      have hl : (Fin.last m : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext rfl
      rw [hl, hypersphericalDirection_last, Finset.prod_pow]
    have hlt : ∀ b : Fin m, polysphericalCosineEven (m + 1) θ b.castSucc ^ 2 =
        Real.cos (θ b) ^ 2 * ∏ c : Fin m with c.val < b.val, Real.sin (θ c) ^ 2 := fun b ↦ by
      rw [polysphericalCosineEven_succ, hypersphericalDirection_eq_prod_of_lt _ b.isLt, mul_pow,
        Finset.prod_pow, mul_comm]; rfl
    rw [Finset.prod_congr rfl fun b _ ↦ hlt b, hlast, Finset.prod_mul_distrib, mul_assoc]
    congr 1
    have hswap : (∏ b : Fin m, ∏ c : Fin m with c.val < b.val, Real.sin (θ c) ^ 2) =
        ∏ c : Fin m, (Real.sin (θ c) ^ 2) ^ (m - 1 - c.val) := by
      simp_rw [Finset.prod_filter]; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      rw [← Finset.prod_filter, Finset.prod_const]
      have hcard : (Finset.univ.filter fun b : Fin m ↦ c.val < b.val).card = m - 1 - c.val := by
        let S := Finset.univ.filter (fun b : Fin m ↦ c.val < b.val)
        let e : {b : Fin m // b ∈ S} ≃ Fin (m - 1 - c.val) :=
          { toFun := fun b ↦ ⟨b.1.val - (c.val + 1), by
              have hb := (Finset.mem_filter.mp b.2).2; have := b.1.isLt; omega⟩
            invFun := fun k ↦ ⟨⟨k.val + c.val + 1, by have := k.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
            left_inv := fun b ↦ Subtype.ext (Fin.ext (by
              have hb := (Finset.mem_filter.mp b.2).2; dsimp; omega))
            right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
        rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_fin]
      rw [hcard]
    rw [hswap, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [← pow_succ]; congr 1; have := c.isLt; omega
  have hpol_prod : (∏ a : Fin m, ∏ c : Fin m with c.val < a.val, Real.sin (θ c) ^ 2) =
      ∏ c : Fin m, (Real.sin (θ c) ^ 2) ^ (m - 1 - c.val) := by
    simp_rw [Finset.prod_filter]; rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [← Finset.prod_filter, Finset.prod_const]
    have hcard : (Finset.univ.filter fun a : Fin m ↦ c.val < a.val).card = m - 1 - c.val := by
      let S := Finset.univ.filter (fun a : Fin m ↦ c.val < a.val)
      let e : {a : Fin m // a ∈ S} ≃ Fin (m - 1 - c.val) :=
        { toFun := fun b ↦ ⟨b.1.val - (c.val + 1), by
            have hb := (Finset.mem_filter.mp b.2).2; have := b.1.isLt; omega⟩
          invFun := fun k ↦ ⟨⟨k.val + c.val + 1, by have := k.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
          left_inv := fun b ↦ Subtype.ext (Fin.ext (by
            have hb := (Finset.mem_filter.mp b.2).2; dsimp; omega))
          right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
      rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_fin]
    rw [hcard]
  calc (r ^ 2) ^ m * (∏ a : Fin m, ∏ c : Fin m with c.val < a.val, Real.sin (θ c) ^ 2) *
        ((r ^ 2) ^ (m + 1) * ∏ i : Fin (m + 1), polysphericalCosineEven (m + 1) θ i ^ 2)
      = ((r ^ 2) ^ m * (r ^ 2) ^ (m + 1)) *
          ((∏ c : Fin m, (Real.sin (θ c) ^ 2) ^ (m - 1 - c.val)) *
            ((∏ b : Fin m, Real.cos (θ b) ^ 2) *
              ∏ b : Fin m, (Real.sin (θ b) ^ 2) ^ (m - b.val))) := by
        rw [hpol_prod, hcos_prod]; ring
    _ = r ^ (2 * (2 * (m + 1) - 1)) *
          ∏ b : Fin (m + 1 - 1), (Real.cos (θ b) ^ 2 *
            Real.sin (θ b) ^ (2 * (2 * (m + 1 - 1) - 2 * b.val - 1))) := by
        rw [hr_pow]; congr 1
        rw [mul_left_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [← pow_add, ← pow_mul]
        congr 1; have hb := b.isLt; congr 1; omega

end EvenPolysphericalChart

end Papers.arxiv_2108_08694
