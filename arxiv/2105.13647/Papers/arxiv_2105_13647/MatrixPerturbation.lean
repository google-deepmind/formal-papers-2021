module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Hyuck Hong, Jaeyong Park, Sung-Jin
   Kim, Junil Choi, "Hybrid Beamforming for Intelligent Reflecting Surface Aided Millimeter Wave
   MIMO Systems", arXiv:2105.13647 (v5), https://arxiv.org/abs/2105.13647, DOI:
   https://doi.org/10.1109/TWC.2022.3157880. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13647.SvdReduction

import PaperLib.Analysis.Matrix.UnitarySVD
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Matrix Frobenius Perturbation, Semi-Unitary Rounding, and Singular Value Sorting

This module provides matrix Frobenius-norm submultiplicativity and unitary invariance, polar
semi-unitary rounding for matrices with near-identity Gram matrices `Aᴴ A ≈ I`, exact singular
values of `Q_r * diag(d) * Q_tᴴ` for semi-unitary factors `(Q_r, Q_t)`, and finite permutation
sorting lemmas used in the asymptotic analysis of `arXiv:2105.13647v5` (Sections III–IV).

## Main declarations

- `frobeniusNormSq_mul_le`, `frobeniusNormSq_unitary_mul`, `frobeniusNormSq_mul_unitary`,
  `exists_isSemiUnitary_frobenius_close_of_gram_close`: Frobenius submultiplicativity, unitary
  invariance, and polar semi-unitary rounding.
- `toEuclideanLinearIsometry`, `toEuclideanLinearIsometry_toLinearMap`, `adjoint_toEuclideanLin_eq`,
  `singularValueOf_semiUnitary_mul_diagonal_mul_conjTranspose`: Euclidean linear isometry
  embedding and singular value preservation under semi-unitary factors.
- `exists_antitone_perm`: existence of a permutation sorting a finite real array in descending
  (`Antitone`) order.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Part 1: Frobenius Submultiplicativity, Unitary Invariance, and Semi-Unitary Rounding -/

/-- Squared Frobenius norm is submultiplicative: `‖A B‖_F^2 ≤ ‖A‖_F^2 ‖B‖_F^2`. -/
theorem frobeniusNormSq_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    frobeniusNormSq (A * B) ≤ frobeniusNormSq A * frobeniusNormSq B := by
  simp only [frobeniusNormSq_def, Matrix.mul_apply]
  calc ∑ i : m, ∑ j : n, ‖∑ u : k, A i u * B u j‖ ^ 2
      ≤ ∑ i : m, ∑ j : n, (∑ u : k, ‖A i u‖ ^ 2) * (∑ u : k, ‖B u j‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have h1 : ‖∑ u : k, A i u * B u j‖ ≤ ∑ u : k, ‖A i u‖ * ‖B u j‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun u _ ↦ norm_mul _ _)
        have h2 : ‖∑ u : k, A i u * B u j‖ ^ 2 ≤ (∑ u : k, ‖A i u‖ * ‖B u j‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (∑ u : k, A i u * B u j)]) h1
        exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun u ↦ ‖A i u‖) (fun u ↦ ‖B u j‖))
    _ = (∑ i : m, ∑ u : k, ‖A i u‖ ^ 2) * (∑ j : n, ∑ u : k, ‖B u j‖ ^ 2) := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ i : m, ∑ u : k, ‖A i u‖ ^ 2) * (∑ u : k, ∑ j : n, ‖B u j‖ ^ 2) := by
        congr 1; exact Finset.sum_comm

/-- Left-multiplication by an isometric matrix preserves squared Frobenius norm. -/
theorem frobeniusNormSq_unitary_mul {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] {U : Matrix m k ℂ} (hU : Uᴴ * U = 1) (A : Matrix k n ℂ) :
    frobeniusNormSq (U * A) = frobeniusNormSq A := by
  apply Complex.ofReal_injective
  rw [frobeniusNormSq_eq_trace_conjTranspose_mul, frobeniusNormSq_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]

/-- Right-multiplication by a co-isometric matrix preserves squared Frobenius norm. -/
theorem frobeniusNormSq_mul_unitary {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] (A : Matrix m k ℂ) {V : Matrix k n ℂ} (hV : V * Vᴴ = 1) :
    frobeniusNormSq (A * V) = frobeniusNormSq A := by
  apply Complex.ofReal_injective
  rw [frobeniusNormSq_eq_trace_mul_conjTranspose, frobeniusNormSq_eq_trace_mul_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, hV, Matrix.one_mul]

/-- If `‖Aᴴ A - I‖_F^2 ≤ 1 / 4`, then `A` admits a semi-unitary rounding `Q` (`Qᴴ Q = I`) with
`‖A - Q‖_F^2 ≤ ‖A‖_F^2 ‖Aᴴ A - I‖_F^2`. -/
theorem exists_isSemiUnitary_frobenius_close_of_gram_close {m k : Type*}
    [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m k ℂ) (hgram : frobeniusNormSq (Aᴴ * A - 1) ≤ 1 / 4) :
    ∃ Q : Matrix m k ℂ, IsSemiUnitary Q ∧
      frobeniusNormSq (A - Q) ≤ frobeniusNormSq A * frobeniusNormSq (Aᴴ * A - 1) := by
  let G : Matrix k k ℂ := Aᴴ * A
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  obtain ⟨U, d, _, hG_eq⟩ := hG.exists_unitary_mul_diagonal_mul_conjTranspose
  let Um : Matrix k k ℂ := (U : Matrix k k ℂ)
  have hU1 : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU2 : Um * Umᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hG_sub : G - 1 = Um * Matrix.diagonal (fun j ↦ ((d j - 1 : ℝ) : ℂ)) * Umᴴ := by
    rw [hG_eq]
    calc Um * Matrix.diagonal (fun j ↦ (d j : ℂ)) * Umᴴ - 1
        = Um * Matrix.diagonal (fun j ↦ (d j : ℂ)) * Umᴴ - Um * 1 * Umᴴ := by
          rw [Matrix.mul_one, hU2]
      _ = Um * (Matrix.diagonal (fun j ↦ (d j : ℂ)) - 1) * Umᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = Um * Matrix.diagonal (fun j ↦ ((d j - 1 : ℝ) : ℂ)) * Umᴴ := by
          congr 2; ext i j
          simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply, Complex.ofReal_sub,
            Complex.ofReal_one]
          split_ifs <;> simp
  have hnorm_G : frobeniusNormSq (G - 1) = ∑ j : k, (d j - 1) ^ 2 := by
    rw [hG_sub, frobeniusNormSq_mul_unitary _ (by simpa only [Matrix.conjTranspose_conjTranspose]
      using hU1), frobeniusNormSq_unitary_mul hU1, frobeniusNormSq_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro i _ hij; simp [hij.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hd_lo : ∀ j : k, 1 / 2 ≤ d j := by
    intro j
    have hsq : (d j - 1) ^ 2 ≤ 1 / 4 := by
      calc (d j - 1) ^ 2 ≤ ∑ i : k, (d i - 1) ^ 2 :=
            Finset.single_le_sum (f := fun i : k ↦ (d i - 1) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        _ = frobeniusNormSq (G - 1) := hnorm_G.symm
        _ ≤ 1 / 4 := hgram
    have hbounds := abs_le_of_sq_le_sq' (by nlinarith : (d j - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2)
      (by norm_num)
    linarith [hbounds.1]
  let S : Matrix k k ℂ := Um * Matrix.diagonal (fun j ↦ ((Real.sqrt (d j))⁻¹ : ℂ)) * Umᴴ
  let Q : Matrix m k ℂ := A * S
  have hS_herm : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs <;> simp [RCLike.star_def]
  have hG_eq' : G = Um * Matrix.diagonal (fun j ↦ (d j : ℂ)) * Umᴴ := hG_eq
  have hQ_semi : IsSemiUnitary Q := by
    rw [isSemiUnitary_iff]
    calc Qᴴ * Q = Sᴴ * (Aᴴ * A) * S := by
          simp only [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = S * G * S := by rw [hS_herm]
      _ = Um * Matrix.diagonal (fun j ↦ ((Real.sqrt (d j))⁻¹ : ℂ)) * (Umᴴ * Um) *
            Matrix.diagonal (fun j ↦ (d j : ℂ)) * (Umᴴ * Um) *
            Matrix.diagonal (fun j ↦ ((Real.sqrt (d j))⁻¹ : ℂ)) * Umᴴ := by
          simp only [S, hG_eq', Matrix.mul_assoc]
      _ = Um * (Matrix.diagonal (fun j ↦ ((Real.sqrt (d j))⁻¹ : ℂ)) *
            Matrix.diagonal (fun j ↦ (d j : ℂ)) *
            Matrix.diagonal (fun j ↦ ((Real.sqrt (d j))⁻¹ : ℂ))) * Umᴴ := by
          rw [hU1, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Um * 1 * Umᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          rw [← Matrix.diagonal_one]; congr 1; ext j
          have hdpos : 0 < d j := by linarith [hd_lo j]
          have hsq : Real.sqrt (d j) ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          have h1 : (Real.sqrt (d j))⁻¹ * d j * (Real.sqrt (d j))⁻¹ = 1 := by
            have hss : d j = Real.sqrt (d j) * Real.sqrt (d j) := (Real.mul_self_sqrt hdpos.le).symm
            calc (Real.sqrt (d j))⁻¹ * d j * (Real.sqrt (d j))⁻¹
                = (Real.sqrt (d j))⁻¹ * (Real.sqrt (d j) * Real.sqrt (d j)) *
                    (Real.sqrt (d j))⁻¹ := by nth_rw 2 [hss]
              _ = 1 := by field_simp [hsq]
          rw [h1, Complex.ofReal_one]
      _ = 1 := by rw [Matrix.mul_one, hU2]
  have h1S : 1 - S = Um * Matrix.diagonal (fun j ↦ ((1 - (Real.sqrt (d j))⁻¹ : ℝ) : ℂ)) * Umᴴ := by
    calc (1 : Matrix k k ℂ) - S
        = Um * 1 * Umᴴ - Um * Matrix.diagonal (fun j ↦ ((Real.sqrt (d j))⁻¹ : ℂ)) * Umᴴ := by
          rw [Matrix.mul_one, hU2]
      _ = Um * (1 - Matrix.diagonal (fun j ↦ ((Real.sqrt (d j))⁻¹ : ℂ))) * Umᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = _ := by
          congr 2; ext i j
          simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
            Complex.ofReal_sub, Complex.ofReal_one]
          split_ifs <;> simp
  have hnorm_1S : frobeniusNormSq (1 - S) ≤ frobeniusNormSq (G - 1) := by
    rw [h1S, frobeniusNormSq_mul_unitary _ (by simpa only [Matrix.conjTranspose_conjTranspose]
      using hU1), frobeniusNormSq_unitary_mul hU1, frobeniusNormSq_def, hnorm_G]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hdpos : 0 < d j := by linarith [hd_lo j]
      have hs_lo : (1 / 2 : ℝ) ≤ Real.sqrt (d j) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith [hd_lo j])
      set s := Real.sqrt (d j)
      have hs_pos : 0 < s := by linarith
      have hs_prod : 1 ≤ s * (s + 1) := by
        have hss : s ^ 2 = d j := Real.sq_sqrt hdpos.le
        nlinarith [hd_lo j]
      have hdiff_id : 1 - s⁻¹ = (d j - 1) / (s * (s + 1)) := by
        have hss : s ^ 2 = d j := Real.sq_sqrt hdpos.le
        field_simp [hs_pos.ne', (by linarith : s + 1 ≠ 0)]
        nlinarith [hss]
      have habs_le : |1 - s⁻¹| ≤ |d j - 1| := by
        rw [hdiff_id, abs_div, abs_of_pos (mul_pos hs_pos (by linarith))]
        exact div_le_self (abs_nonneg _) hs_prod
      exact sq_le_sq.mpr habs_le
    · intro i _ hij; simp [hij.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  refine ⟨Q, hQ_semi, ?_⟩
  have hAQ : A - Q = A * (1 - S) := by simp only [Q, Matrix.mul_sub, Matrix.mul_one]
  rw [hAQ]
  exact (frobeniusNormSq_mul_le A (1 - S)).trans
    (mul_le_mul_of_nonneg_left hnorm_1S (frobeniusNormSq_nonneg A))

/-! ### Part 2: Singular Values of `Q_r * diag(d) * Q_tᴴ` and Permutation Sorting -/

/-- `Matrix.toEuclideanLin Q` as a `LinearIsometry` when `IsSemiUnitary Q`. -/
def toEuclideanLinearIsometry {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Q : Matrix m n ℂ) (hQ : IsSemiUnitary Q) :
    EuclideanSpace ℂ n →ₗᵢ[ℂ] EuclideanSpace ℂ m where
  toLinearMap := Matrix.toEuclideanLin Q
  norm_map' z := by
    have hsq : ‖Matrix.toEuclideanLin Q z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      apply Complex.ofReal_injective
      simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul',
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      calc ∑ x : m, ∑ y : n, ∑ i : n,
            starRingEnd ℂ (Q x i) * starRingEnd ℂ (z.ofLp i) * (Q x y * z.ofLp y)
          = ∑ x : m, ∑ i : n, ∑ y : n,
              (starRingEnd ℂ (Q x i) * Q x y) * (starRingEnd ℂ (z.ofLp i) * z.ofLp y) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
        _ = ∑ i : n, ∑ y : n, ∑ x : m,
              (starRingEnd ℂ (Q x i) * Q x y) * (starRingEnd ℂ (z.ofLp i) * z.ofLp y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ i : n, ∑ y : n, (Qᴴ * Q) i y * (starRingEnd ℂ (z.ofLp i) * z.ofLp y) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← Finset.sum_mul, Matrix.mul_apply]
            rfl
        _ = ∑ i : n, starRingEnd ℂ (z.ofLp i) * z.ofLp i := by
            simp [(isSemiUnitary_iff Q).mp hQ, Matrix.one_apply]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin Q z), norm_nonneg z]

@[simp]
theorem toEuclideanLinearIsometry_toLinearMap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Q : Matrix m n ℂ) (hQ : IsSemiUnitary Q) :
    (toEuclideanLinearIsometry Q hQ).toLinearMap = Matrix.toEuclideanLin Q := by rfl

/-- Adjoint of `Matrix.toEuclideanLin A` equals `Matrix.toEuclideanLin Aᴴ`. -/
theorem adjoint_toEuclideanLin_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    LinearMap.adjoint (Matrix.toEuclideanLin A) = Matrix.toEuclideanLin Aᴴ := by
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [LinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.star_def,
    map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Singular values of `Q_r * Matrix.diagonal d * Q_tᴴ` equal `‖d (π ℓ)‖` (for `ℓ < |m|`) and `0`
(for `|m| ≤ ℓ`) whenever `Q_r` and `Q_t` are semi-unitary and `π` sorts `‖d ·‖` antitone. -/
theorem singularValueOf_semiUnitary_mul_diagonal_mul_conjTranspose {r t m : Type*}
    [Fintype r] [Fintype t] [Fintype m] [DecidableEq t] [DecidableEq m]
    {Q_r : Matrix r m ℂ} {Q_t : Matrix t m ℂ}
    (hQr : IsSemiUnitary Q_r) (hQt : IsSemiUnitary Q_t) (d : m → ℂ)
    (π : Fin (Fintype.card m) ≃ m) (hπ : Antitone (fun ℓ ↦ ‖d (π ℓ)‖)) :
    (∀ ℓ : ℕ, (hℓ : ℓ < Fintype.card m) →
      singularValueOf (Q_r * Matrix.diagonal d * Q_tᴴ) ℓ = ‖d (π ⟨ℓ, hℓ⟩)‖) ∧
    (∀ ℓ : ℕ, Fintype.card m ≤ ℓ →
      singularValueOf (Q_r * Matrix.diagonal d * Q_tᴴ) ℓ = 0) := by
  have hsv : (Matrix.toEuclideanLin (Q_r * Matrix.diagonal d * Q_tᴴ)).singularValues =
      (Matrix.toEuclideanLin (Matrix.diagonal d)).singularValues := by
    rw [toEuclideanLin_mul, toEuclideanLin_mul, ← adjoint_toEuclideanLin_eq Q_t,
      ← toEuclideanLinearIsometry_toLinearMap Q_r hQr,
      ← toEuclideanLinearIsometry_toLinearMap Q_t hQt,
      LinearMap.comp_assoc,
      LinearMap.singularValues_linearIsometry_comp,
      LinearMap.singularValues_comp_adjoint_linearIsometry]
  refine ⟨fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_⟩
  · rw [singularValueOf_def, hsv, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun m ℂ) d π hπ ⟨ℓ, hℓ⟩
  · rw [singularValueOf_def, hsv]
    refine LinearMap.singularValues_of_finrank_le_right _ ?_
    rwa [finrank_euclideanSpace]

/-- Every real-valued function on a finite type admits a permutation sorting its values in
non-increasing (`Antitone`) order. -/
theorem exists_antitone_perm {α : Type*} [Fintype α] (w : α → ℝ) :
    ∃ π : Fin (Fintype.card α) ≃ α, Antitone (w ∘ π) := by
  classical
  let n := Fintype.card α
  have hfin : ∀ (k : ℕ) (f : Fin k → ℝ), ∃ σ : Equiv.Perm (Fin k), Antitone (f ∘ σ) := by
    intro k
    induction k with
    | zero => intro f; exact ⟨Equiv.refl _, fun a ↦ Fin.elim0 a⟩
    | succ k ih =>
      intro f
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1))) f
        Finset.univ_nonempty
      let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i₀
      let f' : Fin k → ℝ := fun j ↦ f (τ j.succ)
      obtain ⟨σ', hσ'⟩ := ih f'
      let σ₁ : Equiv.Perm (Fin (k + 1)) :=
        { toFun := Fin.cases 0 (fun j ↦ (σ' j).succ)
          invFun := Fin.cases 0 (fun j ↦ (σ'.symm j).succ)
          left_inv := fun x ↦ by cases x using Fin.cases with | zero => rfl | succ j => simp
          right_inv := fun x ↦ by cases x using Fin.cases with | zero => rfl | succ j => simp }
      refine ⟨τ * σ₁, fun a b hab ↦ ?_⟩
      change f (τ (σ₁ b)) ≤ f (τ (σ₁ a))
      cases a using Fin.cases with
      | zero =>
        simp only [σ₁, Equiv.coe_fn_mk, Fin.cases_zero, τ, Equiv.swap_apply_left]
        exact hi₀ _ (Finset.mem_univ _)
      | succ ia =>
        cases b using Fin.cases with
        | zero => exact absurd hab (by exact not_le_of_gt (Fin.succ_pos ia))
        | succ ib =>
          simp only [σ₁, Equiv.coe_fn_mk, Fin.cases_succ]
          exact hσ' (Fin.succ_le_succ_iff.mp hab)
  let e : Fin n ≃ α := (Fintype.equivFin α).symm
  obtain ⟨σ, hσ⟩ := hfin n (w ∘ e)
  exact ⟨σ.trans e, fun a b hab ↦ hσ hab⟩

end Papers.arxiv_2105_13647

end
