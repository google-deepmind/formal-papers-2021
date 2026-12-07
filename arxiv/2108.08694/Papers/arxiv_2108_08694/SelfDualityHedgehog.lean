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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2108_08694.HedgehogAnsatz
public import Papers.arxiv_2108_08694.SelfDualityTensor

import PaperLib.Geometry.Riemannian.PolysphericalCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Papers.arxiv_2108_08694.BPSBounds

/-!
# Even Hedgehog Tensorial Self-Duality and Rigidity

Instantiation of `IsSecondSubmodelSelfDualTensor` on the even-dimensional generalized hedgehog map
`hedgehogFieldEven`, constructing the explicit orthonormal frame `hedgehogOrthonormalFrameEven`,
proving equivalence with eq. (277) for `hedgehogSignedEigenvaluesEven`, and deducing `w_i² = 1`
and `|B| = 1` rigidity for `d = 2 * k ≥ 4`.
-/

public section

noncomputable section

open Finset
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2108_08694

open Geometry.Polyspherical

/-- Signed strain eigenvalues `(ξ', sin ξ / r, …, w_i sin ξ / r)` for `hedgehogFieldEven`. -/
def hedgehogSignedEigenvaluesEven (N : ℕ) (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) :
    Fin (2 * N) → ℝ :=
  fun k ↦ if k.val = 0 then xiDeriv else if k.val < N then sinDivR
    else have := k.isLt; (w ⟨k.val - N, by omega⟩ : ℝ) * sinDivR

/-- Definitional unfolding of `hedgehogSignedEigenvaluesEven`. -/
theorem hedgehogSignedEigenvaluesEven_def (N : ℕ) (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) :
    hedgehogSignedEigenvaluesEven N w xiDeriv sinDivR = fun k ↦
      if k.val = 0 then xiDeriv else if k.val < N then sinDivR
      else have := k.isLt; (w ⟨k.val - N, by omega⟩ : ℝ) * sinDivR := by rfl

/-- Entry formula for `hedgehogSignedEigenvaluesEven`. -/
@[simp]
theorem hedgehogSignedEigenvaluesEven_apply (N : ℕ) (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ)
    (k : Fin (2 * N)) :
    hedgehogSignedEigenvaluesEven N w xiDeriv sinDivR k =
      if k.val = 0 then xiDeriv else if k.val < N then sinDivR
      else have := k.isLt; (w ⟨k.val - N, by omega⟩ : ℝ) * sinDivR := by rfl

private def evenMetricDiag (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ) (k : Fin (2 * N)) : ℝ :=
  if h0 : k.val = 0 then 1
  else if h : k.val < N then
    r ^ 2 * ∏ c : Fin (N - 1) with c.val < k.val - 1, Real.sin (θ c) ^ 2
  else have := k.isLt; r ^ 2 * polysphericalCosineEven N θ ⟨k.val - N, by omega⟩ ^ 2

private lemma evenMetricDiag_pos {N : ℕ} {r : ℝ} {θ : Fin (N - 1) → ℝ}
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0)
    (k : Fin (2 * N)) : 0 < evenMetricDiag N r θ k := by
  have hk := k.isLt; dsimp only [evenMetricDiag]; split_ifs
  · exact zero_lt_one
  · exact mul_pos (sq_pos_of_ne_zero hr) (Finset.prod_pos fun c _ ↦ sq_pos_of_ne_zero (hsin c))
  · exact mul_pos (sq_pos_of_ne_zero hr)
      (sq_pos_of_ne_zero (polysphericalCosineEven_ne_zero θ hsin hcos _))

private def unitTangentEven (N : ℕ) (θ : Fin (N - 1) → ℝ) (ψ : Fin N → ℝ)
    (k : Fin (2 * N)) : EuclideanSpace ℝ (Fin (2 * N)) :=
  if h0 : k.val = 0 then deriv (fun s ↦ polysphericalEven N s θ ψ) 1
  else if h : k.val < N then
    let a : Fin (N - 1) := ⟨k.val - 1, by omega⟩
    deriv (fun t ↦ polysphericalEven N 1 (Function.update θ a t) ψ) (θ a)
  else have := k.isLt; let i : Fin N := ⟨k.val - N, by omega⟩
    deriv (fun u ↦ polysphericalEven N 1 θ (Function.update ψ i u)) (ψ i)

private lemma unitTangentEven_zero {N : ℕ} (θ : Fin (N - 1) → ℝ) (ψ : Fin N → ℝ)
    {k : Fin (2 * N)} (hk : k.val = 0) :
    unitTangentEven N θ ψ k = polysphericalEven N 1 θ ψ := by
  simp only [unitTangentEven, hk, ↓reduceDIte]
  have heq : (fun s ↦ polysphericalEven N s θ ψ) = fun s ↦ s • polysphericalEven N 1 θ ψ := by
    ext s j; have hj := j.isLt
    rcases Nat.even_or_odd j.val with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [(Fin.ext (by dsimp; omega) : j = ⟨2 * (⟨i, by omega⟩ : Fin N).val, by omega⟩),
        PiLp.smul_apply, smul_eq_mul, polysphericalEven_apply_even, polysphericalEven_apply_even]
      ring
    · rw [(Fin.ext (by dsimp; omega) : j = ⟨2 * (⟨i, by omega⟩ : Fin N).val + 1, by omega⟩),
        PiLp.smul_apply, smul_eq_mul, polysphericalEven_apply_odd, polysphericalEven_apply_odd]
      ring
  rw [heq]; simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (polysphericalEven N 1 θ ψ)).deriv

private lemma inner_unitTangentEven {N : ℕ} (hN : 1 ≤ N) (θ : Fin (N - 1) → ℝ) (ψ : Fin N → ℝ)
    (k l : Fin (2 * N)) :
    ⟪unitTangentEven N θ ψ k, unitTangentEven N θ ψ l⟫_ℝ =
      if k = l then evenMetricDiag N 1 θ k else 0 := by
  have hk := k.isLt; have hl := l.isLt
  wlog hkl_le : k.val ≤ l.val generalizing k l
  · rw [real_inner_comm, this l k hl hk (Nat.le_of_not_ge hkl_le)]
    by_cases h : k = l <;> simp [h, Ne.symm]
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte, unitTangentEven, evenMetricDiag]; split_ifs
    · rw [real_inner_self_eq_norm_sq]; exact norm_sq_deriv_polysphericalEven_radial hN 1 θ ψ
    · simpa [Fin.lt_def] using inner_deriv_polysphericalEven_polar N 1 θ ψ
        ⟨k.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
    · simpa using inner_deriv_polysphericalEven_azimuth N 1 θ ψ
        ⟨k.val - N, by omega⟩ ⟨k.val - N, by omega⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ (hkl h).elim]
    by_cases hk0 : k.val = 0
    · have hl0 : l.val ≠ 0 := fun h ↦ hkl (Fin.ext (hk0.trans h.symm))
      simp only [unitTangentEven, hk0, hl0, ↓reduceDIte]; split_ifs
      · exact inner_deriv_polysphericalEven_radial_polar N 1 θ ψ _
      · exact inner_deriv_polysphericalEven_radial_azimuth N 1 θ ψ _
    · have hl0 : l.val ≠ 0 := by omega
      simp only [unitTangentEven, hk0, hl0, ↓reduceDIte]; split_ifs
      · rw [inner_deriv_polysphericalEven_polar,
          ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (by simp; omega)]
      · exact inner_deriv_polysphericalEven_polar_azimuth N 1 θ ψ _ _
      · omega
      · rw [inner_deriv_polysphericalEven_azimuth,
          ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (by simp; omega)]

private lemma inner_finCons_smul {d : ℕ} (a₁ a₂ c₁ c₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) a₁ (fun b ↦ c₁ * u₁ b)),
        WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) a₂ (fun b ↦ c₂ * u₂ b))⟫_ℝ =
      a₁ * a₂ + c₁ * c₂ * ⟪u₁, u₂⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Finset.mul_sum]
  congr 1 <;> [ring; exact Finset.sum_congr rfl fun _ _ ↦ by ring]

private def hedgehogFrameVec (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) (j : Fin (2 * N + 1)) :
    EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  Fin.cases (hedgehogFieldEven N ξ w r θ φ) (fun k : Fin (2 * N) ↦
    if k.val = 0 then
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (-Real.sin (ξ r))
        (fun b ↦ Real.cos (ξ r) * hedgehogUnitVecEven N w θ φ b))
    else
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) 0
        (fun b ↦ (r / |r|) * (Real.sqrt (evenMetricDiag N 1 θ k))⁻¹ *
          unitTangentEven N θ (fun l ↦ (w l : ℝ) * φ l) k b))) j

/-- Explicit orthonormal frame adapted to `hedgehogFieldEven` on the regular locus. -/
def hedgehogOrthonormalFrameEven (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun a j ↦ hedgehogFrameVec N ξ w r θ φ j a

/-- Zeroth column of `hedgehogOrthonormalFrameEven` is `hedgehogFieldEven`. -/
@[simp]
theorem hedgehogOrthonormalFrameEven_apply_zero (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) (a : Fin (2 * N + 1)) :
    hedgehogOrthonormalFrameEven N ξ w r θ φ a 0 = hedgehogFieldEven N ξ w r θ φ a := by
  simp [hedgehogOrthonormalFrameEven, hedgehogFrameVec]

/-- Orthogonality `Qᵀ * Q = 1` of `hedgehogOrthonormalFrameEven` on the regular locus. -/
theorem hedgehogOrthonormalFrameEven_orthogonal {N : ℕ} (hN : 1 ≤ N) (ξ : ℝ → ℝ)
    (w : Fin N → ℤ) {r : ℝ} (hr : r ≠ 0) {θ : Fin (N - 1) → ℝ} (φ : Fin N → ℝ)
    (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0) :
    (hedgehogOrthonormalFrameEven N ξ w r θ φ)ᵀ *
        hedgehogOrthonormalFrameEven N ξ w r θ φ = 1 := by
  let ψ : Fin N → ℝ := fun l ↦ (w l : ℝ) * φ l
  let n : EuclideanSpace ℝ (Fin (2 * N)) := hedgehogUnitVecEven N w θ φ
  have hn_sq : ⟪n, n⟫_ℝ = 1 :=
    (real_inner_self_eq_norm_sq n).trans (norm_sq_hedgehogUnitVecEven hN w θ φ)
  have hn_tan : ∀ k : Fin (2 * N), k.val ≠ 0 → ⟪n, unitTangentEven N θ ψ k⟫_ℝ = 0 := fun k hk ↦ by
    have hne : (⟨0, by omega⟩ : Fin (2 * N)) ≠ k := fun h ↦ hk (congrArg Fin.val h).symm
    have hn0 : n = unitTangentEven N θ ψ ⟨0, by omega⟩ := by
      simp only [n, hedgehogUnitVecEven_def]; exact (unitTangentEven_zero θ ψ rfl).symm
    rw [hn0, inner_unitTangentEven hN, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
  have hinner_col : ∀ j₁ j₂ : Fin (2 * N + 1),
      ⟪hedgehogFrameVec N ξ w r θ φ j₁, hedgehogFrameVec N ξ w r θ φ j₂⟫_ℝ =
        if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂; wlog hj_le : j₁.val ≤ j₂.val generalizing j₁ j₂
    · rw [real_inner_comm, this j₂ j₁ (Nat.le_of_not_ge hj_le)]
      by_cases h : j₁ = j₂ <;> simp [h, Ne.symm]
    rcases Fin.eq_zero_or_eq_succ j₁ with rfl | ⟨k₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j₂ with rfl | ⟨k₂, rfl⟩
    · simp only [hedgehogFrameVec, Fin.cases_zero, ↓reduceIte, real_inner_self_eq_norm_sq]
      rw [mem_sphere_zero_iff_norm.mp (hedgehogFieldEven_mem_sphere hN ξ w r θ φ), one_pow]
    · simp only [hedgehogFrameVec, Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero k₂).symm,
        ↓reduceIte, hedgehogFieldEven_def]
      by_cases hk₂ : k₂.val = 0
      · simp only [hk₂, ↓reduceIte, inner_finCons_smul]; rw [hn_sq]; ring
      · simp only [hk₂, ↓reduceIte, inner_finCons_smul]; rw [hn_tan k₂ hk₂]; ring
    · simp at hj_le
    · simp only [hedgehogFrameVec, Fin.cases_succ, Fin.succ_inj]
      by_cases hk₁ : k₁.val = 0 <;> by_cases hk₂ : k₂.val = 0
      · have hk12 : k₁ = k₂ := Fin.ext (hk₁.trans hk₂.symm); subst hk12
        simp only [hk₁, ↓reduceIte, inner_finCons_smul]
        rw [hn_sq, mul_one, neg_mul_neg, ← sq, ← sq, Real.sin_sq_add_cos_sq]
      · have hne : k₁ ≠ k₂ := fun h ↦ hk₂ (h ▸ hk₁)
        simp only [hk₁, hk₂, hne, ↓reduceIte, inner_finCons_smul]; rw [hn_tan k₂ hk₂]; ring
      · simp only [Fin.val_succ, hk₂, Nat.add_le_add_iff_right] at hj_le; omega
      · simp only [hk₁, hk₂, ↓reduceIte, inner_finCons_smul, zero_mul, zero_add]
        rw [inner_unitTangentEven hN]; by_cases hk12 : k₁ = k₂
        · subst hk12
          have hpos := evenMetricDiag_pos (N := N) (r := 1) one_ne_zero hsin hcos k₁
          simp only [↓reduceIte]
          field_simp [hr, abs_ne_zero.mpr hr, hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
          rw [sq_abs, Real.sq_sqrt hpos.le]
        · simp [hk12]
  ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply, ← hinner_col j₁ j₂, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [hedgehogOrthonormalFrameEven, RCLike.inner_apply, mul_comm]

/-- Exact equivalence between `IsSecondSubmodelSelfDualTensor` for `hedgehogFieldEven` on the
regular locus and the eigenvalue self-duality eq. (277) for `hedgehogSignedEigenvaluesEven`. -/
theorem isSecondSubmodelSelfDualTensor_hedgehogFieldEven_iff {k : ℕ} (hk : 1 ≤ k) (σ : ℝ)
    (ξ : ℝ → ℝ) (w : Fin k → ℤ) {r : ℝ} {θ : Fin (k - 1) → ℝ} (φ : Fin k → ℝ)
    {gInv : Fin (2 * k) → ℝ}
    (hg : ∀ j : Fin (2 * k), gInv j =
      (if h0 : j.val = 0 then 1
       else if h : j.val < k then
         r ^ 2 * ∏ c : Fin (k - 1) with c.val < j.val - 1, Real.sin (θ c) ^ 2
       else
         have := j.isLt
         r ^ 2 * polysphericalCosineEven k θ ⟨j.val - k, by omega⟩ ^ 2)⁻¹)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r) :
    IsSecondSubmodelSelfDualTensor k σ (hedgehogFieldEven k ξ w r θ φ)
        (hedgehogJacobianEven k ξ w r θ φ) gInv ↔
      let lam := hedgehogSignedEigenvaluesEven k w (deriv ξ r) (Real.sin (ξ r) / r)
      let Q := hedgehogOrthonormalFrameEven k ξ w r θ φ
      ∀ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
        (∏ i ∈ S, lam i) - (Q.det * σ) * (∏ j ∈ Finset.univ \ S, lam j) = 0 := by
  let Q := hedgehogOrthonormalFrameEven k ξ w r θ φ
  have hQ : Qᵀ * Q = 1 := hedgehogOrthonormalFrameEven_orthogonal hk ξ w hr φ hsin hcos
  have hQφ : ∀ a, Q a 0 = hedgehogFieldEven k ξ w r θ φ a :=
    hedgehogOrthonormalFrameEven_apply_zero k ξ w r θ φ
  have hg_pos : ∀ j : Fin (2 * k), 0 < gInv j := fun j ↦ by
    rw [hg j]; exact inv_pos.mpr (evenMetricDiag_pos hr hsin hcos j)
  have hQJ : ∀ a j, weightedJacobian (hedgehogJacobianEven k ξ w r θ φ) gInv a j =
      Q a j.succ * hedgehogSignedEigenvaluesEven k w (deriv ξ r) (Real.sin (ξ r) / r) j := by
    intro a j; have hj := j.isLt
    rw [weightedJacobian_apply, hedgehogJacobianEven_apply, hg j]
    by_cases hj0 : j.val = 0
    · rw [show (if h0 : j.val = 0 then 1 else if h : j.val < k then _ else _) =
        evenMetricDiag k r θ j from rfl,
        show evenMetricDiag k r θ j = 1 by simp [evenMetricDiag, hj0],
        inv_one, Real.sqrt_one, mul_one, hedgehogFieldEvenTangent_zero w hξ θ φ hj0]
      simp only [Q, hedgehogOrthonormalFrameEven, Matrix.of_apply, hedgehogFrameVec,
        Fin.cases_succ, hj0, ↓reduceIte, hedgehogSignedEigenvaluesEven_apply]
      refine Fin.cases ?_ (fun _ ↦ ?_) a <;> [simp; (simp; ring)]
    · rw [show (if h0 : j.val = 0 then 1 else if h : j.val < k then _ else _) =
        evenMetricDiag k r θ j from rfl, hedgehogFieldEvenTangent_pos ξ w r θ φ hj0]
      have hr_diag : evenMetricDiag k r θ j = r ^ 2 * evenMetricDiag k 1 θ j := by
        simp only [evenMetricDiag, hj0, ↓reduceDIte]; split_ifs <;> simp
      rw [hr_diag, mul_inv, Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg r)),
        Real.sqrt_inv (r ^ 2), Real.sqrt_sq_eq_abs, Real.sqrt_inv]
      simp only [Q, hedgehogOrthonormalFrameEven, Matrix.of_apply, hedgehogFrameVec,
        Fin.cases_succ, hj0, ↓reduceIte, hedgehogSignedEigenvaluesEven_apply]
      by_cases hjN : j.val < k
      · simp only [hjN, ↓reduceIte]; refine Fin.cases ?_ (fun b ↦ ?_) a; · simp
        simp only [Fin.cons_succ, hedgehogUnitVecEvenTangent_polar w θ φ hj0 hjN,
          show deriv (fun t ↦ polysphericalEven k 1 (Function.update θ ⟨j.val - 1, by omega⟩ t)
            (fun l ↦ (w l : ℝ) * φ l)) (θ ⟨j.val - 1, by omega⟩) b =
            unitTangentEven k θ (fun l ↦ (w l : ℝ) * φ l) j b by simp [unitTangentEven, hj0, hjN]]
        field_simp [hr, abs_ne_zero.mpr hr]
      · simp only [hjN, ↓reduceIte]; refine Fin.cases ?_ (fun b ↦ ?_) a; · simp
        simp only [Fin.cons_succ, hedgehogUnitVecEvenTangent_azimuth w θ φ hjN,
          PiLp.smul_apply, smul_eq_mul,
          show deriv (fun u ↦ polysphericalEven k 1 θ (Function.update (fun l ↦ (w l : ℝ) * φ l)
            ⟨j.val - k, by omega⟩ u)) ((w ⟨j.val - k, by omega⟩ : ℝ) * φ ⟨j.val - k, by omega⟩)
            b = unitTangentEven k θ (fun l ↦ (w l : ℝ) * φ l) j b by
            simp [unitTangentEven, hj0, hjN]]
        field_simp [hr, abs_ne_zero.mpr hr]
  exact isSecondSubmodelSelfDualTensor_iff_of_orthonormalFrame hg_pos hQ hQφ hQJ

/-- **Even hedgehog tensorial self-duality rigidity** (footnote 3 of `arXiv:2108.08694v3`):
for `2 ≤ k` (`d = 2 * k ≥ 4`), if `hedgehogFieldEven` satisfies `IsSecondSubmodelSelfDualTensor`
at a regular point `(r, θ, φ)` with `sin (ξ r) ≠ 0` and `deriv ξ r ≠ 0`, then ALL azimuthal winding
numbers satisfy `w_i ^ 2 = 1`, `|∏ i, w_i| = 1`, and `deriv ξ r ^ 2 = (sin (ξ r) / r) ^ 2`. -/
theorem hedgehogFieldEven_selfDualTensor_rigidity {k : ℕ} (hk : 2 ≤ k) (σ : ℝ)
    (ξ : ℝ → ℝ) (w : Fin k → ℤ) {r : ℝ} {θ : Fin (k - 1) → ℝ} (φ : Fin k → ℝ)
    {gInv : Fin (2 * k) → ℝ}
    (hg : ∀ j : Fin (2 * k), gInv j =
      (if h0 : j.val = 0 then 1
       else if h : j.val < k then
         r ^ 2 * ∏ c : Fin (k - 1) with c.val < j.val - 1, Real.sin (θ c) ^ 2
       else
         have := j.isLt
         r ^ 2 * polysphericalCosineEven k θ ⟨j.val - k, by omega⟩ ^ 2)⁻¹)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r) (hsinξ : Real.sin (ξ r) ≠ 0) (hξd : deriv ξ r ≠ 0)
    (hsd : IsSecondSubmodelSelfDualTensor k σ (hedgehogFieldEven k ξ w r θ φ)
      (hedgehogJacobianEven k ξ w r θ φ) gInv) :
    (∀ i : Fin k, w i ^ 2 = 1) ∧ |∏ i : Fin k, (w i : ℝ)| = 1 ∧
      deriv ξ r ^ 2 = (Real.sin (ξ r) / r) ^ 2 := by
  have heq := (isSecondSubmodelSelfDualTensor_hedgehogFieldEven_iff (by omega) σ ξ w φ hg
    hr hsin hcos hξ).mp hsd
  let lam := hedgehogSignedEigenvaluesEven k w (deriv ξ r) (Real.sin (ξ r) / r)
  have hsinr : Real.sin (ξ r) / r ≠ 0 := div_ne_zero hsinξ hr
  have hcard : k ≤ (Finset.univ.filter fun j ↦ lam j ≠ 0).card := by
    have hinj : Function.Injective (fun t : Fin k ↦ (⟨t.val, by omega⟩ : Fin (2 * k))) :=
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
    calc k = (Finset.univ.image (fun t : Fin k ↦ (⟨t.val, by omega⟩ : Fin (2 * k)))).card := by
            rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
      _ ≤ (Finset.univ.filter fun j ↦ lam j ≠ 0).card := Finset.card_le_card fun j hj ↦ by
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [lam, hedgehogSignedEigenvaluesEven_apply]
            split_ifs <;> [exact hξd; exact hsinr; omega]
  have hsq := (secondSubmodel_selfDual_sq_eq k
    (-((hedgehogOrthonormalFrameEven k ξ w r θ φ).det * σ)) hcard (fun S hS ↦ by
    simpa [lam, hedgehogSignedEigenvaluesEven, sub_eq_add_neg] using heq S hS)).2
  have h1 : lam ⟨1, by omega⟩ ^ 2 = (Real.sin (ξ r) / r) ^ 2 := by
    simp [lam, hedgehogSignedEigenvaluesEven_apply, show (1 : ℕ) < k by omega]
  have h01 : deriv ξ r ^ 2 = (Real.sin (ξ r) / r) ^ 2 := by
    simpa [lam, hedgehogSignedEigenvaluesEven_apply, show (1 : ℕ) < k by omega, h1] using
      hsq ⟨0, by omega⟩ ⟨1, by omega⟩
  have hw : ∀ i : Fin k, w i ^ 2 = 1 := fun i ↦ by
    have hi := hsq ⟨k + i.val, by omega⟩ ⟨1, by omega⟩
    rw [h1] at hi
    simp only [lam, hedgehogSignedEigenvaluesEven_apply, show k + i.val ≠ 0 by omega, ↓reduceIte,
      show ¬ k + i.val < k by omega] at hi
    rw [show (⟨k + i.val - k, by omega⟩ : Fin k) = i from Fin.ext (by dsimp; omega), mul_pow] at hi
    exact_mod_cast (mul_right_cancel₀ (pow_ne_zero 2 hsinr)
      (by simpa [one_mul] using hi.trans (one_mul _).symm) : (w i : ℝ) ^ 2 = 1)
  have hprod : |∏ i : Fin k, (w i : ℝ)| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, ← Finset.prod_pow,
      Finset.prod_congr rfl (fun i _ ↦ (by exact_mod_cast hw i : (w i : ℝ) ^ 2 = 1)),
      Finset.prod_const_one, Real.sqrt_one]
  exact ⟨hw, hprod, h01⟩


end Papers.arxiv_2108_08694
