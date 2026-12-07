module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10880.TProdSpectral

import PaperLib.Analysis.Matrix.KyFan
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# T-Product Variational Principles: Courant–Fischer and Extreme Stiefel Trace Sums

Variational characterizations of T-eigenvalues for symmetric and Hermitian third-order
T-product tensors on canonical `Tensor3D` and `EuclideanSpace` carriers:

1. **Fourier column vectors & Parseval Rayleigh identities**: `freqVec` mapping column-slice
   tensors `X : Tensor3D (Fin m) (Fin 1) p ℂ` to `Fin p → EuclideanSpace ℂ (Fin m)` via `kronDFT`,
   Parseval inner product and Rayleigh quadratic form (`tInner_tProd_complex_eq_sum_freq`,
   `tInner_self_complex_eq_sum_freq`, `tInner_tProd_toComplex_eq_sum_freq`).
2. **T-product Courant–Fischer theorem (`courantFischer_tProd_max_min`,
   `courantFischer_tProd_min_max`)**: block-frequency Courant–Fischer max-min and min-max
   variational principles, together with the global
   real Courant–Fischer characterizations (`courantFischer_tProd_global_max_min`,
   `courantFischer_tProd_global_min_max`) for `tEigVec hC idx`.
3. **Extreme T-eigenvalue Stiefel trace sums**: complex Ky Fan Hermitian trace max/min bounds
   and attainment (`stiefel_trace_max_hermitian`, `stiefel_trace_min_hermitian`) and summed
   T-eigenvalue representations (`stiefel_trace_max_sum_tBlockEigVec`,
   `stiefel_trace_min_sum_tBlockEigVec`).

## Source correspondence (`arXiv:2109.10880v2`)

Read against `TProd_Major_Ind_v3.tex`:
* `\label{eq:thm:Courant-Fischer T-product}`: `tInner_tProd_complex_eq_sum_freq`,
  `tInner_self_complex_eq_sum_freq`, `tInner_tProd_toComplex_eq_sum_freq`.
* `\label{thm:Courant-Fischer T-product}`: `courantFischer_tProd_max_min`,
  `courantFischer_tProd_min_max`, `courantFischer_tProd_global_max_min`,
  `courantFischer_tProd_global_min_max`.
* `\label{thm:extreme T-eigenvalues sum rep}`, `\label{lma:T eigenvalue sum rep}`:
  `stiefel_trace_max_hermitian`, `stiefel_trace_min_hermitian`,
  `stiefel_trace_max_sum_tBlockEigVec`, `stiefel_trace_min_sum_tBlockEigVec`.
-/

public section
noncomputable section

open Complex Finset Function Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2109_10880

/-! ### 1. Fourier Column Vectors and Parseval Rayleigh Identities -/

section Parseval
variable {m p : ℕ}

/-- The `k`-th Fourier column vector `WithLp.toLp 2 (fun a ↦ blockCirculantFreq X k a 0)`
(`x_i` in `\label{eq:thm:Courant-Fischer T-product}`). -/
def freqVec (X : Tensor3D (Fin m) (Fin 1) p ℂ) (k : Fin p) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 (fun a ↦ Matrix.blockCirculantFreq X k a 0)

theorem freqVec_def (X : Tensor3D (Fin m) (Fin 1) p ℂ) (k : Fin p) :
    freqVec X k = WithLp.toLp 2 (fun a ↦ Matrix.blockCirculantFreq X k a 0) := by rfl

private lemma freqVec_eq_kronDFT (X : Tensor3D (Fin m) (Fin 1) p ℂ) (k : Fin p) (a : Fin m) :
    freqVec X k a = (Real.sqrt p : ℂ) * (kronDFT p m *ᵥ fun ia ↦ unfold X ia 0) (k, a) := by
  have h : (kronDFT p m *ᵥ fun ia ↦ unfold X ia 0) (k, a) =
      (Matrix.posDFTMatrix p *ᵥ fun d ↦ X d a 0) k := by
    simp only [kronDFT_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap,
      Matrix.one_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp [unfold_apply]
    · intro b _ hb; simp [hb.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [freqVec_def, PiLp.toLp_apply, Matrix.blockCirculantFreq_apply_eq_sqrt_mul_posDFTMatrix_mulVec,
    h]

@[simp] theorem freqVec_zero (k : Fin p) : freqVec (0 : Tensor3D (Fin m) (Fin 1) p ℂ) k = 0 := by
  ext a; simp [freqVec_def, Matrix.blockCirculantFreq_apply]

@[simp] theorem freqVec_add (X Y : Tensor3D (Fin m) (Fin 1) p ℂ) (k : Fin p) :
    freqVec (X + Y) k = freqVec X k + freqVec Y k := by
  ext a; simp [freqVec_def, Matrix.blockCirculantFreq_apply, mul_add, Finset.sum_add_distrib]

@[simp] theorem freqVec_smul (c : ℂ) (X : Tensor3D (Fin m) (Fin 1) p ℂ) (k : Fin p) :
    freqVec (c • X) k = c • freqVec X k := by
  ext a; simp [freqVec_def, Matrix.blockCirculantFreq_apply, Finset.mul_sum, mul_left_comm]

theorem freqVec_eq_zero_iff [NeZero p] {X : Tensor3D (Fin m) (Fin 1) p ℂ} :
    (∀ k : Fin p, freqVec X k = 0) ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h k ↦ by subst h; simp⟩
  have hsqrt : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos p)))
  have hk : kronDFT p m *ᵥ (fun ia ↦ unfold X ia 0) = 0 := by
    ext ⟨k, a⟩; have hk0 := congrArg (fun v : EuclideanSpace ℂ (Fin m) ↦ v a) (h k)
    rw [freqVec_eq_kronDFT] at hk0; simpa [hsqrt] using hk0
  have hU : (kronDFT p m)ᴴ * kronDFT p m = 1 :=
    Unitary.star_mul_self_of_mem kronDFT_mem_unitaryGroup
  have hx : (fun ia ↦ unfold X ia 0) = 0 := by
    calc (fun ia ↦ unfold X ia 0)
        = (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) *ᵥ fun ia ↦ unfold X ia 0 := by
            rw [Matrix.one_mulVec]
      _ = (kronDFT p m)ᴴ *ᵥ (kronDFT p m *ᵥ fun ia ↦ unfold X ia 0) := by
            rw [Matrix.mulVec_mulVec, hU]
      _ = 0 := by rw [hk, Matrix.mulVec_zero]
  ext d a b; rw [Fin.eq_zero b]; simpa [unfold_apply] using congr_fun hx (d, a)

/-- Surjectivity of `freqVec`: any collection of frequency vectors `y k` arises from a unique
complex tensor `X`. -/
theorem exists_freqVec_eq [NeZero p] (y : Fin p → EuclideanSpace ℂ (Fin m)) :
    ∃! X : Tensor3D (Fin m) (Fin 1) p ℂ, ∀ k : Fin p, freqVec X k = y k := by
  have hsqrt : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos p)))
  let v : Fin p × Fin m → ℂ :=
    (kronDFT p m)ᴴ *ᵥ fun ka ↦ (Real.sqrt p : ℂ)⁻¹ * y ka.1 ka.2
  let X : Tensor3D (Fin m) (Fin 1) p ℂ := fun d ↦ Matrix.of fun a _ ↦ v (d, a)
  have hU : kronDFT p m * (kronDFT p m)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp kronDFT_mem_unitaryGroup
  have hX : ∀ k, freqVec X k = y k := fun k ↦ by
    ext a; rw [freqVec_eq_kronDFT]
    have hunf : (fun ia ↦ unfold X ia 0) = v := by ext ⟨d, b⟩; simp [X, unfold_apply]
    rw [hunf, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, mul_inv_cancel_left₀ hsqrt]
  refine ⟨X, hX, fun X' hX' ↦ ?_⟩
  rw [← sub_eq_zero, ← freqVec_eq_zero_iff]; intro k
  rw [sub_eq_add_neg, ← neg_one_smul ℂ X, freqVec_add, freqVec_smul, hX' k, hX k, neg_one_smul,
    add_neg_cancel]

private lemma kronDFT_mulVec_mul_bcirc {C : Tensor3D (Fin m) (Fin m) p ℂ}
    (X : Tensor3D (Fin m) (Fin 1) p ℂ) [NeZero p] (k : Fin p) (a : Fin m) :
    (kronDFT p m *ᵥ (bcirc C *ᵥ fun ia ↦ unfold X ia 0)) (k, a) =
      (Real.sqrt p : ℂ)⁻¹ * ((Matrix.blockCirculantFreq C k).toEuclideanLin (freqVec X k)) a := by
  have hsqrt : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos p)))
  have hU : (kronDFT p m)ᴴ * kronDFT p m = 1 :=
    Unitary.star_mul_self_of_mem kronDFT_mem_unitaryGroup
  have h1 : kronDFT p m * bcirc C =
      Matrix.blockDiagRect (Matrix.blockCirculantFreq C) * kronDFT p m := by
    rw [← kronDFT_mul_bcirc_mul_conjTranspose C, Matrix.mul_assoc, hU, Matrix.mul_one]
  calc (kronDFT p m *ᵥ (bcirc C *ᵥ fun ia ↦ unfold X ia 0)) (k, a)
      = ((kronDFT p m * bcirc C) *ᵥ fun ia ↦ unfold X ia 0) (k, a) := by rw [Matrix.mulVec_mulVec]
    _ = (Matrix.blockDiagRect (Matrix.blockCirculantFreq C) *ᵥ
          (kronDFT p m *ᵥ fun ia ↦ unfold X ia 0)) (k, a) := by rw [h1, ← Matrix.mulVec_mulVec]
    _ = ((Matrix.blockCirculantFreq C k) *ᵥ fun b ↦
          (kronDFT p m *ᵥ fun ia ↦ unfold X ia 0) (k, b)) a := Matrix.blockDiagRect_mulVec _ _ k a
    _ = (Real.sqrt p : ℂ)⁻¹ * ((Matrix.blockCirculantFreq C k).toEuclideanLin (freqVec X k)) a := by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec,
            dotProduct]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [freqVec_eq_kronDFT, mul_left_comm, inv_mul_cancel_left₀ hsqrt]; rfl

/-- Parseval identity for the T-product quadratic form:
`tInner X (tProd C X) = (p : ℂ)⁻¹ * ∑ k, ⟪freqVec X k, (blockCirculantFreq C k).toEuclideanLin
(freqVec X k)⟫_ℂ`. -/
theorem tInner_tProd_complex_eq_sum_freq [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℂ)
    (X : Tensor3D (Fin m) (Fin 1) p ℂ) :
    tInner X (tProd C X) = (p : ℂ)⁻¹ *
      ∑ k : Fin p, ⟪freqVec X k,
        (Matrix.blockCirculantFreq C k).toEuclideanLin (freqVec X k)⟫_ℂ := by
  have hU : (kronDFT p m)ᴴ * kronDFT p m = 1 :=
    Unitary.star_mul_self_of_mem kronDFT_mem_unitaryGroup
  have hU2 : kronDFT p m * (kronDFT p m)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp kronDFT_mem_unitaryGroup
  let x : Fin p × Fin m → ℂ := fun ia ↦ unfold X ia 0
  let y : Fin p × Fin m → ℂ := kronDFT p m *ᵥ x
  let z : Fin p × Fin m → ℂ := kronDFT p m *ᵥ (bcirc C *ᵥ x)
  have hy : x = (kronDFT p m)ᴴ *ᵥ y := by simp [y, Matrix.mulVec_mulVec, hU]
  have hz : bcirc C *ᵥ x = (kronDFT p m)ᴴ *ᵥ z := by
    change bcirc C *ᵥ x = (kronDFT p m)ᴴ *ᵥ (kronDFT p m *ᵥ (bcirc C *ᵥ x))
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hdot : tInner X (tProd C X) = star y ⬝ᵥ z := by
    rw [tInner_tProd_eq_quadForm]
    calc star x ⬝ᵥ (bcirc C *ᵥ x)
        = star ((kronDFT p m)ᴴ *ᵥ y) ⬝ᵥ ((kronDFT p m)ᴴ *ᵥ z) := by conv_lhs => rw [hz, hy]
      _ = (star y ᵥ* kronDFT p m) ⬝ᵥ ((kronDFT p m)ᴴ *ᵥ z) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      _ = star y ⬝ᵥ ((kronDFT p m * (kronDFT p m)ᴴ) *ᵥ z) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star y ⬝ᵥ z := by rw [hU2, Matrix.one_mulVec]
  have hsqrt_sq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  rw [hdot, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hz' : z (k, a) = (Real.sqrt p : ℂ)⁻¹ *
      ((Matrix.blockCirculantFreq C k).toEuclideanLin (freqVec X k)) a :=
    kronDFT_mulVec_mul_bcirc X k a
  have hy' : y (k, a) = (Real.sqrt p : ℂ)⁻¹ * freqVec X k a := by
    rw [freqVec_eq_kronDFT, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos p))))]
  change star (y (k, a)) * z (k, a) = (p : ℂ)⁻¹ *
    ⟪freqVec X k a, ((Matrix.blockCirculantFreq C k).toEuclideanLin (freqVec X k)) a⟫_ℂ
  rw [hy', hz']
  simp only [RCLike.inner_apply, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
  have hp_inv : (Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
    rw [← mul_inv, hsqrt_sq]
  rw [← hp_inv]; ring

/-- Parseval identity for `tInner X X`. -/
theorem tInner_self_complex_eq_sum_freq [NeZero p] (X : Tensor3D (Fin m) (Fin 1) p ℂ) :
    tInner X X = (p : ℂ)⁻¹ * ∑ k : Fin p, ((‖freqVec X k‖ ^ 2 : ℝ) : ℂ) := by
  have h := tInner_tProd_complex_eq_sum_freq (tIdentity (α := Fin m) (p := p) (R := ℂ)) X
  have hid : tProd (tIdentity (α := Fin m) (p := p) (R := ℂ)) X = X := by
    rw [tProd_def, bcirc_tIdentity, Matrix.one_mul, fold_unfold]
  rw [hid] at h; rw [h]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [blockCirculantFreq_tIdentity]
  change ⟪freqVec X k, (Matrix.toLpLin 2 2 (1 : Matrix (Fin m) (Fin m) ℂ)) (freqVec X k)⟫_ℂ = _
  rw [Matrix.toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K]; simp

/-- Parseval identity for real tensor `C` applied to complex `X`. -/
theorem tInner_tProd_toComplex_eq_sum_freq [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℝ)
    (X : Tensor3D (Fin m) (Fin 1) p ℂ) :
    (tInner X (tProd (toComplex C) X)).re = (p : ℝ)⁻¹ *
      ∑ k : Fin p, (⟪freqVec X k, (bcircFreqReal C k).toEuclideanLin (freqVec X k)⟫_ℂ).re := by
  rw [tInner_tProd_complex_eq_sum_freq, ← funext (bcircFreqReal_def C),
    show (p : ℂ)⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) from by simp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]

end Parseval

/-! ### 2. T-Product Courant–Fischer Theorem -/

section CourantFischer
variable {m p : ℕ}

private lemma tInner_self_pos_iff {𝕜 : Type*} [RCLike 𝕜] (X : Tensor3D (Fin m) (Fin 1) p 𝕜) :
    0 < RCLike.re (tInner X X) ↔ X ≠ 0 := by
  have hsq : RCLike.re (tInner X X) = ∑ k : Fin p, ∑ a : Fin m, ‖X k a 0‖ ^ 2 := by
    simp only [tInner_def, Fin.sum_univ_one, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [RCLike.star_def, mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hsq]; constructor
  · intro h h0; subst h0; simp at h
  · intro hne
    obtain ⟨⟨k₀, a₀⟩, hka⟩ : ∃ ka : Fin p × Fin m, X ka.1 ka.2 0 ≠ 0 := by
      by_contra h0; push Not at h0; apply hne; ext k a b; rw [Fin.eq_zero b]; exact h0 (k, a)
    exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨a₀, Finset.mem_univ a₀, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hka)⟩⟩

private lemma real_rayleigh_quotient_eq (C : Tensor3D (Fin m) (Fin m) p ℝ)
    (X : Tensor3D (Fin m) (Fin 1) p ℝ) :
    tInner X (tProd C X) / tInner X X =
      ⟪(bcirc C).toEuclideanLin (WithLp.toLp 2 (fun ia ↦ unfold X ia 0)),
        WithLp.toLp 2 (fun ia ↦ unfold X ia 0)⟫_ℝ /
        ‖WithLp.toLp 2 (fun ia : Fin p × Fin m ↦ unfold X ia 0)‖ ^ 2 := by
  have hnum : tInner X (tProd C X) =
      ⟪(bcirc C).toEuclideanLin (WithLp.toLp 2 (fun ia ↦ unfold X ia 0)),
        WithLp.toLp 2 (fun ia ↦ unfold X ia 0)⟫_ℝ := by
    rw [tInner_tProd_eq_quadForm, real_inner_comm, PiLp.inner_apply]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial,
      dotProduct, Pi.star_apply, star_trivial, PiLp.toLp_apply]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hden : tInner X X = ‖WithLp.toLp 2 (fun ia : Fin p × Fin m ↦ unfold X ia 0)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, tInner_eq_dotProduct_unfold, PiLp.inner_apply]
    simp [dotProduct, sq]
  rw [hnum, hden]

private lemma isSymmetric_bcircFreqReal_lin {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) (k : Fin p) : (bcircFreqReal C k).toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_bcircFreqReal hC k)

private lemma eigenvalues_toEuclideanLin_eq_eigenvalues₀ {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n) :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues hn = hA.eigenvalues₀ := by
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let σ : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let w := hA.eigenvectorBasis.reindex σ.symm
  refine hS.eigenvalues_eq_of_eigenbasis hn w hA.eigenvalues₀_antitone fun i ↦ ?_
  have hw := hA.toEuclideanLin_eigenvectorBasis (σ i)
  rw [← hA.eigenvalues_apply_equivOfCardEq i]
  change A.toEuclideanLin (w i) =
    (hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i) : 𝕜) • w i
  simp [w, OrthonormalBasis.coe_reindex, σ, hw]

private lemma eigenvalues_bcircFreqReal_eq {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) (k : Fin p) (j : Fin m) :
    (isSymmetric_bcircFreqReal_lin hC k).eigenvalues finrank_euclideanSpace
      (Fin.cast (Fintype.card_fin m).symm j) = tBlockEigVec hC k j := by
  rw [tBlockEigVec_def, eigenvalues_toEuclideanLin_eq_eigenvalues₀ (isHermitian_bcircFreqReal hC k)]

private lemma inner_hermitian_re_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (_hA : A.IsHermitian) (x : EuclideanSpace 𝕜 (Fin n)) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 := by
  rw [← inner_conj_symm]; exact RCLike.conj_re _

private lemma complex_rayleigh_block_quad {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C)
    (X : Tensor3D (Fin m) (Fin 1) p ℂ) (i : Fin p) (hxi : freqVec X i ≠ 0) :
    (⟪freqVec X i, (bcircFreqReal C i).toEuclideanLin (freqVec X i)⟫_ℂ).re =
      ‖freqVec X i‖ ^ 2 *
        (⟪(bcircFreqReal C i).toEuclideanLin ((‖freqVec X i‖⁻¹ : ℂ) • freqVec X i),
          (‖freqVec X i‖⁻¹ : ℂ) • freqVec X i⟫_ℂ).re := by
  have hnorm_pos : 0 < ‖freqVec X i‖ := norm_pos_iff.mpr hxi
  rw [show (‖freqVec X i‖⁻¹ : ℂ) = (((‖freqVec X i‖⁻¹ : ℝ)) : ℂ) by simp, map_smul,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← RCLike.re_eq_complex_re,
    inner_hermitian_re_eq (isHermitian_bcircFreqReal hC i), RCLike.re_eq_complex_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp [hnorm_pos.ne']

private lemma complex_single_freq_rayleigh [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℝ)
    (hC : IsSymmetric C) (i₀ : Fin p) (v₀ : EuclideanSpace ℂ (Fin m)) (hv₀ : ‖v₀‖ = 1) :
    ∃ X : Tensor3D (Fin m) (Fin 1) p ℂ, X ≠ 0 ∧
      (∀ i, freqVec X i = if i = i₀ then v₀ else 0) ∧
      (tInner X (tProd (toComplex C) X)).re / (tInner X X).re =
        (⟪(bcircFreqReal C i₀).toEuclideanLin v₀, v₀⟫_ℂ).re := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  obtain ⟨X, hX, _⟩ := exists_freqVec_eq (fun i ↦ if i = i₀ then v₀ else 0)
  have hXne : X ≠ 0 := by
    intro h0; subst h0; have hv0 := hX i₀; simp only [freqVec_zero, ↓reduceIte] at hv0
    rw [← hv0, norm_zero] at hv₀; exact zero_ne_one hv₀
  have hden : (tInner X X).re = (p : ℝ)⁻¹ := by
    rw [tInner_self_complex_eq_sum_freq]
    simp only [show (p : ℂ)⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) from by simp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, hX]
    rw [Finset.sum_eq_single i₀]
    · simp [hv₀]
    · intro i _ hi; simp [hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hnum : (tInner X (tProd (toComplex C) X)).re =
      (p : ℝ)⁻¹ * (⟪(bcircFreqReal C i₀).toEuclideanLin v₀, v₀⟫_ℂ).re := by
    rw [tInner_tProd_toComplex_eq_sum_freq, Finset.sum_eq_single i₀]
    · simp only [hX, ↓reduceIte]; congr 1
      simpa [RCLike.re_eq_complex_re] using
        inner_hermitian_re_eq (isHermitian_bcircFreqReal hC i₀) v₀
    · intro i _ hi; simp [hX i, hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  exact ⟨X, hXne, hX, by rw [hnum, hden, mul_div_cancel_left₀ _ (inv_ne_zero hp.ne')]⟩

/-- **Block Courant–Fischer Max–Min Theorem**:
for `[NeZero p]`, symmetric `C`, and block indices `1 ≤ k i ≤ m`, the max over block-subspace
tuples `(S : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)))` with `finrank ℂ (S i) = k i` of
the minimum Rayleigh quotient on `{X ≠ 0 | ∀ i, freqVec X i ∈ S i}` equals `val = inf_i λ_{i, k_i}`,
both achieved and bounded. -/
theorem courantFischer_tProd_max_min [NeZero p]
    {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) (k : Fin p → ℕ)
    (hk : ∀ i, 1 ≤ k i ∧ k i ≤ m) :
    let val := Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ tBlockEigVec hC i ⟨k i - 1, by have := (hk i).1; have := (hk i).2; omega⟩)
    (∃ S : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)), (∀ i, Module.finrank ℂ (S i) = k i) ∧
      ∀ X : Tensor3D (Fin m) (Fin 1) p ℂ, X ≠ 0 → (∀ i, freqVec X i ∈ S i) →
        val ≤ (tInner X (tProd (toComplex C) X)).re / (tInner X X).re) ∧
    (∀ S : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)), (∀ i, Module.finrank ℂ (S i) = k i) →
      ∃ X : Tensor3D (Fin m) (Fin 1) p ℂ, X ≠ 0 ∧ (∀ i, freqVec X i ∈ S i) ∧
        (tInner X (tProd (toComplex C) X)).re / (tInner X X).re ≤ val) := by
  intro val
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hidx : ∀ i, k i - 1 < Fintype.card (Fin m) := fun i ↦ by
    rw [Fintype.card_fin]; have := (hk i).1; have := (hk i).2; omega
  have hsub_lt : ∀ i, k i - 1 < m := fun i ↦ by have := (hk i).1; have := (hk i).2; omega
  constructor
  · choose S hS_dim hS_lb using fun i : Fin p ↦
      (isSymmetric_bcircFreqReal_lin hC i).exists_submodule_forall_unit_eigenvalue_le_re_inner
        finrank_euclideanSpace ⟨k i - 1, hidx i⟩
    refine ⟨S, fun i ↦ (hS_dim i).trans (by
      change (k i - 1) + 1 = k i; have := (hk i).1; omega), fun X hX hXS ↦ ?_⟩
    have hXden : 0 < (tInner X X).re := (tInner_self_pos_iff X).mpr hX
    rw [le_div_iff₀ hXden, tInner_tProd_toComplex_eq_sum_freq, tInner_self_complex_eq_sum_freq]
    simp only [show (p : ℂ)⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) from by simp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    rw [← mul_assoc, mul_comm val (p : ℝ)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp.le)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hxi : freqVec X i = 0
    · simp [hxi]
    · have hnorm_pos : 0 < ‖freqVec X i‖ := norm_pos_iff.mpr hxi
      let u := (‖freqVec X i‖⁻¹ : ℂ) • freqVec X i
      have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hlam : val ≤ (isSymmetric_bcircFreqReal_lin hC i).eigenvalues
          finrank_euclideanSpace ⟨k i - 1, hidx i⟩ := by
        have hcast : (⟨k i - 1, hidx i⟩ : Fin (Fintype.card (Fin m))) =
            Fin.cast (Fintype.card_fin m).symm ⟨k i - 1, hsub_lt i⟩ := by ext; rfl
        rw [hcast, eigenvalues_bcircFreqReal_eq hC i]
        exact Finset.inf'_le (fun r : Fin p ↦ tBlockEigVec hC r ⟨k r - 1, hsub_lt r⟩)
          (Finset.mem_univ i)
      have hlb : val ≤ (⟪(bcircFreqReal C i).toEuclideanLin u, u⟫_ℂ).re := by
        simpa [RCLike.re_eq_complex_re] using
          hlam.trans (hS_lb i u ((S i).smul_mem _ (hXS i)) hu_norm)
      rw [complex_rayleigh_block_quad hC X i hxi, mul_comm (‖freqVec X i‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right hlb (sq_nonneg _)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i ↦ tBlockEigVec hC i ⟨k i - 1, hsub_lt i⟩)
    intro S hS
    obtain ⟨v₀, hv₀_mem, hv₀_norm, hv₀_le⟩ :=
      (isSymmetric_bcircFreqReal_lin hC i₀).exists_unit_vector_re_inner_le_eigenvalue
        finrank_euclideanSpace ⟨k i₀ - 1, hidx i₀⟩ (S i₀)
        ((hS i₀).trans (by change k i₀ = (k i₀ - 1) + 1; have := (hk i₀).1; omega))
    obtain ⟨X, hXne, hXfreq, hquot⟩ := complex_single_freq_rayleigh C hC i₀ v₀ hv₀_norm
    refine ⟨X, hXne, fun i ↦ ?_, ?_⟩
    · rw [hXfreq i]; by_cases hi : i = i₀ <;> simp [hi, hv₀_mem]
    · rw [hquot]; refine le_trans ?_ hi₀.symm.le
      have hcast : (⟨k i₀ - 1, hidx i₀⟩ : Fin (Fintype.card (Fin m))) =
          Fin.cast (Fintype.card_fin m).symm ⟨k i₀ - 1, hsub_lt i₀⟩ := by ext; rfl
      rw [← eigenvalues_bcircFreqReal_eq hC i₀, ← hcast]
      simpa [RCLike.re_eq_complex_re] using hv₀_le

private lemma exists_submodule_forall_unit_re_inner_le_of_eig {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (r : ℕ) (hr : r ≤ n) :
    ∃ T : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)), Module.finrank 𝕜 T = n - r ∧
      ∀ x ∈ T, ‖x‖ = 1 → (hlt : r < n) → RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 ≤
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
          finrank_euclideanSpace ⟨r, by simpa using hlt⟩ := by
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hS.eigenvectorBasis finrank_euclideanSpace
  let s : Set (Fin (Fintype.card (Fin n))) := {j | r ≤ (j : ℕ)}
  let fs : Finset (Fin (Fintype.card (Fin n))) := Finset.univ.filter fun j ↦ r ≤ (j : ℕ)
  have hs_coe : (fs : Set (Fin (Fintype.card (Fin n)))) = s := by ext j; simp [fs, s]
  refine ⟨b.spanIndices s, ?_, fun x hx hnorm hrn ↦ ?_⟩
  · have hlt : (Finset.univ.filter fun j : Fin (Fintype.card (Fin n)) ↦ (j : ℕ) < r).card = r := by
      have hr' : r ≤ Fintype.card (Fin n) := by simpa using hr
      have : Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ (j : ℕ) < r) =
          Finset.univ.image (Fin.castLE hr') := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h ↦ ⟨⟨j.val, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ by subst ha; exact a.isLt⟩
      rw [this, Finset.card_image_of_injective _ (Fin.castLE_injective hr'), Finset.card_fin]
    have hcomp : fs.card +
        (Finset.univ.filter fun j : Fin (Fintype.card (Fin n)) ↦ (j : ℕ) < r).card = n := by
      simpa [fs, not_le] using Finset.card_filter_add_card_filter_not (s := (Finset.univ :
        Finset (Fin (Fintype.card (Fin n))))) (p := fun j ↦ r ≤ (j : ℕ))
    rw [← hs_coe, b.finrank_spanIndices fs]; omega
  · have hbound : ∀ j ∈ s, hS.eigenvalues finrank_euclideanSpace j ≤
        hS.eigenvalues finrank_euclideanSpace ⟨r, by simpa using hrn⟩ := fun j hj ↦
      hS.eigenvalues_antitone finrank_euclideanSpace (Fin.le_def.mpr hj)
    simpa [hnorm] using
      hS.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace hbound hx

/-- **Block Courant–Fischer Min–Max Theorem**:
under the cross-block condition Eq. (424)
(`∀ j hlt, tBlockEigVec hC j ⟨k j, hlt⟩ ≤ val`) with `i₀` attaining
`val = tBlockEigVec hC i₀ ⟨k i₀ - 1, ...⟩`, the min over block-subspace tuples `T` with
`finrank ℂ (T i) = if i = i₀ then m - k i + 1 else m - k i` of the maximum Rayleigh quotient
on `{X ≠ 0 | ∀ i, freqVec X i ∈ T i}` also equals `val`. -/
theorem courantFischer_tProd_min_max [NeZero p]
    {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) (k : Fin p → ℕ)
    (hk : ∀ i, 1 ≤ k i ∧ k i ≤ m) (i₀ : Fin p)
    (_hi₀ : tBlockEigVec hC i₀ ⟨k i₀ - 1, by have := (hk i₀).1; have := (hk i₀).2; omega⟩ =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ tBlockEigVec hC i ⟨k i - 1, by have := (hk i).1; have := (hk i).2; omega⟩))
    (hcross : ∀ j : Fin p, ∀ hlt : k j < m,
      tBlockEigVec hC j ⟨k j, hlt⟩ ≤
        tBlockEigVec hC i₀ ⟨k i₀ - 1, by have := (hk i₀).1; have := (hk i₀).2; omega⟩) :
    let val := tBlockEigVec hC i₀ ⟨k i₀ - 1, by have := (hk i₀).1; have := (hk i₀).2; omega⟩
    (∃ T : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)),
      (∀ i, Module.finrank ℂ (T i) = if i = i₀ then m - k i + 1 else m - k i) ∧
      ∀ X : Tensor3D (Fin m) (Fin 1) p ℂ, X ≠ 0 → (∀ i, freqVec X i ∈ T i) →
        (tInner X (tProd (toComplex C) X)).re / (tInner X X).re ≤ val) ∧
    (∀ T : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)),
      (∀ i, Module.finrank ℂ (T i) = if i = i₀ then m - k i + 1 else m - k i) →
      ∃ X : Tensor3D (Fin m) (Fin 1) p ℂ, X ≠ 0 ∧ (∀ i, freqVec X i ∈ T i) ∧
        val ≤ (tInner X (tProd (toComplex C) X)).re / (tInner X X).re) := by
  intro val
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  let r : Fin p → ℕ := fun i ↦ if i = i₀ then k i - 1 else k i
  have hr : ∀ i, r i ≤ m := fun i ↦ by
    dsimp only [r]; split_ifs
    · exact (Nat.sub_le (k i) 1).trans (hk i).2
    · exact (hk i).2
  have hidx : k i₀ - 1 < Fintype.card (Fin m) := by
    rw [Fintype.card_fin]; have := (hk i₀).1; have := (hk i₀).2; omega
  have hsub_lt0 : k i₀ - 1 < m := by have := (hk i₀).1; have := (hk i₀).2; omega
  constructor
  · choose T hT_dim hT_ub using fun i : Fin p ↦
      exists_submodule_forall_unit_re_inner_le_of_eig (isHermitian_bcircFreqReal hC i) (r i) (hr i)
    refine ⟨T, fun i ↦ (hT_dim i).trans ?_, fun X hX hXT ↦ ?_⟩
    · dsimp only [r]; split_ifs <;> have h1 := (hk i).1 <;> have h2 := (hk i).2 <;> omega
    · have hXden : 0 < (tInner X X).re := (tInner_self_pos_iff X).mpr hX
      rw [div_le_iff₀ hXden, tInner_tProd_toComplex_eq_sum_freq, tInner_self_complex_eq_sum_freq]
      simp only [show (p : ℂ)⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) from by simp, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      rw [← mul_assoc, mul_comm val (p : ℝ)⁻¹, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp.le)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hxi : freqVec X i = 0
      · simp [hxi]
      · have hnorm_pos : 0 < ‖freqVec X i‖ := norm_pos_iff.mpr hxi
        by_cases hri : r i < m
        · let u := (‖freqVec X i‖⁻¹ : ℂ) • freqVec X i
          have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
          have hub : (⟪(bcircFreqReal C i).toEuclideanLin u, u⟫_ℂ).re ≤
              (isSymmetric_bcircFreqReal_lin hC i).eigenvalues
                finrank_euclideanSpace ⟨r i, by simpa using hri⟩ := by
            simpa [RCLike.re_eq_complex_re] using hT_ub i u ((T i).smul_mem _ (hXT i)) hu_norm hri
          have hlam : (isSymmetric_bcircFreqReal_lin hC i).eigenvalues
              finrank_euclideanSpace ⟨r i, by simpa using hri⟩ ≤ val := by
            have hcast : (⟨r i, by simpa using hri⟩ : Fin (Fintype.card (Fin m))) =
                Fin.cast (Fintype.card_fin m).symm ⟨r i, hri⟩ := by ext; rfl
            rw [hcast, eigenvalues_bcircFreqReal_eq hC i]
            by_cases hi : i = i₀
            · subst hi; exact (congrArg (tBlockEigVec hC i) (Fin.ext (by simp [r]))).le
            · have hrk : r i = k i := ite_eq_right_iff.mpr fun h ↦ absurd h hi
              have hklt : k i < m := hrk ▸ hri
              exact (congrArg (tBlockEigVec hC i) (Fin.ext (by simp [hrk]))).trans_le
                (hcross i hklt)
          rw [complex_rayleigh_block_quad hC X i hxi, mul_comm (‖freqVec X i‖ ^ 2)]
          exact mul_le_mul_of_nonneg_right (hub.trans hlam) (sq_nonneg _)
        · have hdim0 : Module.finrank ℂ (T i) = 0 := by rw [hT_dim i]; have := hr i; omega
          have hx0 := hXT i; rw [Submodule.finrank_eq_zero.mp hdim0, Submodule.mem_bot] at hx0
          exact absurd hx0 hxi
  · intro T hT
    obtain ⟨S, hS_dim, hS_lb⟩ :=
      (isSymmetric_bcircFreqReal_lin hC i₀).exists_submodule_forall_unit_eigenvalue_le_re_inner
        finrank_euclideanSpace ⟨k i₀ - 1, hidx⟩
    have hsum_dim : m < Module.finrank ℂ S + Module.finrank ℂ (T i₀) := by
      have hS1 : Module.finrank ℂ S = k i₀ :=
        hS_dim.trans (by change (k i₀ - 1) + 1 = k i₀; have := (hk i₀).1; omega)
      have hT1 : Module.finrank ℂ (T i₀) = m - k i₀ + 1 := by simpa only [↓reduceIte] using hT i₀
      have := (hk i₀).1; have := (hk i₀).2; omega
    have hinf_pos : 0 < Module.finrank ℂ ↥(S ⊓ T i₀) := by
      have hsub := Submodule.finrank_sup_add_finrank_inf_eq S (T i₀)
      have hsup : Module.finrank ℂ ↥(S ⊔ T i₀) ≤ m :=
        (Submodule.finrank_le (S ⊔ T i₀)).trans finrank_euclideanSpace_fin.le
      omega
    have hne_bot : S ⊓ T i₀ ≠ ⊥ := fun hbot ↦ by
      have hfr : Module.finrank ℂ ↥(S ⊓ T i₀) = 0 := by rw [hbot, finrank_bot]
      omega
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let v₀ := (‖w‖⁻¹ : ℂ) • w
    have hv₀_norm : ‖v₀‖ = 1 := by
      simp [v₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    obtain ⟨X, hXne, hXfreq, hquot⟩ := complex_single_freq_rayleigh C hC i₀ v₀ hv₀_norm
    refine ⟨X, hXne, fun i ↦ ?_, ?_⟩
    · rw [hXfreq i]; by_cases hi : i = i₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]; exact hi ▸ (T i₀).smul_mem _ hw_mem.2
      · simp [hi]
    · rw [hquot]
      have hcast : (⟨k i₀ - 1, hidx⟩ : Fin (Fintype.card (Fin m))) =
          Fin.cast (Fintype.card_fin m).symm ⟨k i₀ - 1, hsub_lt0⟩ := by ext; rfl
      have hv₀' : (isSymmetric_bcircFreqReal_lin hC i₀).eigenvalues
          finrank_euclideanSpace ⟨k i₀ - 1, hidx⟩ ≤
          (⟪(bcircFreqReal C i₀).toEuclideanLin v₀, v₀⟫_ℂ).re := by
        simpa [RCLike.re_eq_complex_re] using hS_lb v₀ (S.smul_mem _ hw_mem.1) hv₀_norm
      rw [hcast, eigenvalues_bcircFreqReal_eq hC i₀] at hv₀'; exact hv₀'

private noncomputable def realColToEuclidean (m p : ℕ) :
    Tensor3D (Fin m) (Fin 1) p ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p × Fin m) where
  toFun X := WithLp.toLp 2 (fun ia ↦ unfold X ia 0)
  invFun v d := Matrix.of fun a _ ↦ v (d, a)
  left_inv X := by ext d a b; rw [Fin.eq_zero b]; simp [unfold_apply]
  right_inv v := by ext ⟨d, a⟩; simp [unfold_apply]
  map_add' X Y := by ext ⟨d, a⟩; simp [unfold_apply]
  map_smul' c X := by ext ⟨d, a⟩; simp [unfold_apply]

private lemma rayleigh_real_eq_unit {C : Tensor3D (Fin m) (Fin m) p ℝ}
    {X : Tensor3D (Fin m) (Fin 1) p ℝ} (hX : X ≠ 0) :
    let u := ‖realColToEuclidean m p X‖⁻¹ • realColToEuclidean m p X
    ‖u‖ = 1 ∧ tInner X (tProd C X) / tInner X X = ⟪(bcirc C).toEuclideanLin u, u⟫_ℝ := by
  intro u
  have hv_ne : realColToEuclidean m p X ≠ 0 := fun h0 ↦
    hX ((realColToEuclidean m p).injective (h0.trans (realColToEuclidean m p).map_zero.symm))
  have hnorm : 0 < ‖realColToEuclidean m p X‖ := norm_pos_iff.mpr hv_ne
  refine ⟨by simp [u, norm_smul, inv_mul_cancel₀ hnorm.ne'], ?_⟩
  rw [real_rayleigh_quotient_eq]
  change ⟪(bcirc C).toEuclideanLin (realColToEuclidean m p X), realColToEuclidean m p X⟫_ℝ /
      ‖realColToEuclidean m p X‖ ^ 2 = ⟪(bcirc C).toEuclideanLin u, u⟫_ℝ
  simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]; field_simp [hnorm.ne']

/-- **Global Real Courant–Fischer Max–Min**:
`tEigVec hC idx` equals the max-min of `(tInner X (tProd C X)) / (tInner X X)` over all
real subspaces of `Tensor3D (Fin m) (Fin 1) p ℝ` of dimension `idx.val + 1`. -/
theorem courantFischer_tProd_global_max_min {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) (idx : Fin (p * m)) :
    (∃ S : Submodule ℝ (Tensor3D (Fin m) (Fin 1) p ℝ), Module.finrank ℝ S = idx.val + 1 ∧
      ∀ X ∈ S, X ≠ 0 → tEigVec hC idx ≤ tInner X (tProd C X) / tInner X X) ∧
    (∀ S : Submodule ℝ (Tensor3D (Fin m) (Fin 1) p ℝ), Module.finrank ℝ S = idx.val + 1 →
      ∃ X ∈ S, X ≠ 0 ∧ tInner X (tProd C X) / tInner X X ≤ tEigVec hC idx) := by
  let e := realColToEuclidean m p
  have hM := isHermitian_bcirc_of_isSymmetric hC
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let k : Fin (Fintype.card (Fin p × Fin m)) :=
    Fin.cast (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) idx
  have heig : hT.eigenvalues finrank_euclideanSpace k = tEigVec hC idx := by
    rw [eigenvalues_toEuclideanLin_eq_eigenvalues₀ hM]
    simp only [tEigVec_def, IsHermitian.tEigVec_def]; rfl
  rw [← heig]; constructor
  · obtain ⟨V, hVdim, hVlb⟩ :=
      hT.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace k
    refine ⟨V.comap e.toLinearMap, ?_, fun X hX hXne ↦ ?_⟩
    · rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, hVdim]; rfl
    · obtain ⟨hu_norm, hquot⟩ := rayleigh_real_eq_unit (C := C) hXne
      rw [hquot]; exact hVlb _ (V.smul_mem _ hX) hu_norm
  · intro S hS
    have hVdim : Module.finrank ℝ (S.map e.toLinearMap) = (k : ℕ) + 1 := by
      rw [LinearEquiv.finrank_map_eq, hS]; rfl
    obtain ⟨u, hu_mem, hu_norm, hu_le⟩ :=
      hT.exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace k
        (S.map e.toLinearMap) hVdim
    obtain ⟨X, hXS, hXe⟩ := hu_mem
    have hXne : X ≠ 0 := fun h0 ↦ by
      subst h0; simp only [map_zero] at hXe; rw [← hXe] at hu_norm; simp at hu_norm
    refine ⟨X, hXS, hXne, ?_⟩
    rw [(rayleigh_real_eq_unit (C := C) hXne).2]
    change ⟪(bcirc C).toEuclideanLin (‖e X‖⁻¹ • e X), ‖e X‖⁻¹ • e X⟫_ℝ ≤
      hT.eigenvalues finrank_euclideanSpace k
    have hXe' : e X = u := hXe; have hnorm1 : ‖u‖ = 1 := hu_norm
    simpa [hXe', hnorm1] using hu_le

/-- **Global Real Courant–Fischer Min–Max**:
`tEigVec hC idx` equals the min-max of `(tInner X (tProd C X)) / (tInner X X)` over all
real subspaces of `Tensor3D (Fin m) (Fin 1) p ℝ` of dimension `p * m - idx.val`. -/
theorem courantFischer_tProd_global_min_max {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) (idx : Fin (p * m)) :
    (∃ T : Submodule ℝ (Tensor3D (Fin m) (Fin 1) p ℝ), Module.finrank ℝ T = p * m - idx.val ∧
      ∀ X ∈ T, X ≠ 0 → tInner X (tProd C X) / tInner X X ≤ tEigVec hC idx) ∧
    (∀ T : Submodule ℝ (Tensor3D (Fin m) (Fin 1) p ℝ), Module.finrank ℝ T = p * m - idx.val →
      ∃ X ∈ T, X ≠ 0 ∧ tEigVec hC idx ≤ tInner X (tProd C X) / tInner X X) := by
  have hrev : idx.rev.val = p * m - (idx.val + 1) := Fin.val_rev idx
  have hneg := courantFischer_tProd_global_max_min hC.neg idx.rev
  have heig_neg : tEigVec hC.neg idx.rev = -tEigVec hC idx := by rw [tEigVec_neg hC]; simp
  have hray_neg : ∀ X : Tensor3D (Fin m) (Fin 1) p ℝ,
      tInner X (tProd (-C) X) / tInner X X = -(tInner X (tProd C X) / tInner X X) := fun X ↦ by
    have ht : tProd (-C) X = -(tProd C X) := by ext d a b; simp [tProd_apply]
    have hi : tInner X (-(tProd C X)) = -tInner X (tProd C X) := by
      simp [tInner_def, Finset.sum_neg_distrib]
    rw [ht, hi, neg_div]
  have hdim : p * m - idx.val = idx.rev.val + 1 := by omega
  rw [hdim]; refine ⟨?_, ?_⟩
  · obtain ⟨S, hSdim, hSlb⟩ := hneg.1; refine ⟨S, hSdim, fun X hX hXne ↦ ?_⟩
    have h1 := hSlb X hX hXne; rw [heig_neg, hray_neg] at h1; linarith
  · intro T hT; obtain ⟨X, hXT, hXne, hXle⟩ := hneg.2 T hT
    rw [heig_neg, hray_neg] at hXle; exact ⟨X, hXT, hXne, by linarith⟩

end CourantFischer

/-! ### 3. Extreme T-Eigenvalue Stiefel Trace Sums -/

section StiefelTraceSum
variable {m p : ℕ}

private lemma complex_toEuclideanLin_stiefel_cols {k m : ℕ} {U : Matrix (Fin k) (Fin m) ℂ}
    (hU : U * Uᴴ = 1) :
    Orthonormal ℂ (fun j : Fin k ↦ WithLp.toLp 2 (fun a ↦ star (U j a))) := by
  rw [orthonormal_iff_ite]; intro i j
  have hij := congr_fun (congr_fun hU i) j; rw [PiLp.inner_apply]
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, RCLike.inner_apply,
    mul_comm, eq_comm] using hij

private lemma trace_stiefel_eq_sum_re_inner {k m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (U : Matrix (Fin k) (Fin m) ℂ) :
    (U * A * Uᴴ).trace.re =
      ∑ i : Fin k, RCLike.re ⟪A.toEuclideanLin (WithLp.toLp 2 (fun a ↦ star (U i a))),
        WithLp.toLp 2 (fun a ↦ star (U i a))⟫_ℂ := by
  have htr : (U * A * Uᴴ).trace =
      ∑ i : Fin k, ⟪WithLp.toLp 2 (fun a ↦ star (U i a)),
        A.toEuclideanLin (WithLp.toLp 2 (fun a ↦ star (U i a)))⟫_ℂ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply]; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      RCLike.inner_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, Complex.star_def,
      starRingEnd_self_apply]
    calc ∑ x, (∑ y, U i y * A y x) * (starRingEnd ℂ) (U i x)
        = ∑ x, ∑ y, U i y * A y x * (starRingEnd ℂ) (U i x) :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_mul _ _ _
      _ = ∑ y, ∑ x, U i y * A y x * (starRingEnd ℂ) (U i x) := Finset.sum_comm
      _ = ∑ y, (∑ x, A y x * (starRingEnd ℂ) (U i x)) * U i y := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            symm; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [htr, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [RCLike.re_eq_complex_re] using
    inner_hermitian_re_eq hA (WithLp.toLp 2 (fun a ↦ star (U i a)))

/-- **Complex Hermitian Ky Fan Stiefel Trace Maximization**: for Hermitian
`A : Matrix (Fin m) (Fin m) ℂ` and `k ≤ m`, every row-orthonormal `U : Matrix (Fin k) (Fin m) ℂ`
(`U * Uᴴ = 1`) satisfies `(U * A * Uᴴ).trace.re ≤ ∑ j : Fin k, hA.eigenvalues₀ (Fin.castLE ... j)`,
with equality attained by some `U` with `U * Uᴴ = 1`. -/
theorem stiefel_trace_max_hermitian {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian)
    {k : ℕ} (hk : k ≤ m) :
    (∀ U : Matrix (Fin k) (Fin m) ℂ, U * Uᴴ = 1 →
      (U * A * Uᴴ).trace.re ≤
        ∑ j : Fin k, hA.eigenvalues₀ (Fin.castLE (by simpa using hk) j)) ∧
    (∃ U : Matrix (Fin k) (Fin m) ℂ, U * Uᴴ = 1 ∧
      (U * A * Uᴴ).trace.re =
        ∑ j : Fin k, hA.eigenvalues₀ (Fin.castLE (by simpa using hk) j)) := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  constructor
  · intro U hU
    have hle := hT.sum_re_inner_apply_self_le_sum_eigenvalues finrank_euclideanSpace
      (complex_toEuclideanLin_stiefel_cols hU)
    have hrhs : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin m)) ↦
        (j : ℕ) < Fintype.card (Fin k)), hT.eigenvalues finrank_euclideanSpace j =
        ∑ j : Fin k, hA.eigenvalues₀ (Fin.castLE (by simpa using hk) j) := by
      have hk' : Fintype.card (Fin k) ≤ Fintype.card (Fin m) := by simpa using hk
      have hfilt : Finset.univ.filter (fun j : Fin (Fintype.card (Fin m)) ↦
          (j : ℕ) < Fintype.card (Fin k)) = Finset.univ.image (Fin.castLE hk') := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h ↦ ⟨⟨j.val, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ by subst ha; exact a.isLt⟩
      rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hk' h),
        eigenvalues_toEuclideanLin_eq_eigenvalues₀ hA,
        ← Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_fin k)).toEquiv
          (fun i ↦ hA.eigenvalues₀ (Fin.castLE hk' i))
          (fun j ↦ hA.eigenvalues₀ (Fin.castLE (by simpa using hk) j)) (fun _ ↦ by congr 1)]
    rw [trace_stiefel_eq_sum_re_inner hA, ← hrhs]; exact hle
  · let b := hT.eigenvectorBasis finrank_euclideanSpace
    have hk' : Fintype.card (Fin k) ≤ Fintype.card (Fin m) := by simpa using hk
    let jcast : Fin k → Fin (Fintype.card (Fin m)) := fun i ↦
      Fin.castLE hk' (Fin.cast (Fintype.card_fin k).symm i)
    let U : Matrix (Fin k) (Fin m) ℂ := Matrix.of fun i a ↦ star (b (jcast i) a)
    have hjcast_inj : Function.Injective jcast := fun a b h ↦ by
      have := Fin.castLE_injective hk' h; exact Fin.ext (by simpa using congrArg Fin.val this)
    have hU : U * Uᴴ = 1 := by
      ext i j; have horth := (orthonormal_iff_ite.mp b.orthonormal) (jcast i) (jcast j)
      rw [PiLp.inner_apply] at horth
      simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, RCLike.inner_apply,
        mul_comm, hjcast_inj.eq_iff] using horth
    refine ⟨U, hU, ?_⟩; rw [trace_stiefel_eq_sum_re_inner hA]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol : WithLp.toLp 2 (fun a ↦ star (U i a)) = b (jcast i) := by ext a; simp [U]
    rw [hcol, hT.apply_eigenvectorBasis finrank_euclideanSpace (jcast i), inner_smul_left,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 (jcast i),
      eigenvalues_toEuclideanLin_eq_eigenvalues₀ hA, RCLike.re_eq_complex_re]
    simp only [RCLike.ofReal_one, one_pow, mul_one, Complex.conj_re]
    exact congrArg hA.eigenvalues₀ (Fin.ext rfl)

/-- **Complex Hermitian Ky Fan Stiefel Trace Minimization**: for Hermitian
`A : Matrix (Fin m) (Fin m) ℂ` and `k ≤ m`, every row-orthonormal `U : Matrix (Fin k) (Fin m) ℂ`
(`U * Uᴴ = 1`) satisfies
`∑ j : Fin k, hA.eigenvalues₀ ⟨m - 1 - j.val, ...⟩ ≤ (U * A * Uᴴ).trace.re`,
with equality attained by some `U` with `U * Uᴴ = 1`. -/
theorem stiefel_trace_min_hermitian {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian)
    {k : ℕ} (hk : k ≤ m) :
    (∀ U : Matrix (Fin k) (Fin m) ℂ, U * Uᴴ = 1 →
      ∑ j : Fin k, hA.eigenvalues₀
        ⟨m - 1 - j.val, by rw [Fintype.card_fin]; omega⟩ ≤ (U * A * Uᴴ).trace.re) ∧
    (∃ U : Matrix (Fin k) (Fin m) ℂ, U * Uᴴ = 1 ∧
      (U * A * Uᴴ).trace.re = ∑ j : Fin k, hA.eigenvalues₀
        ⟨m - 1 - j.val, by rw [Fintype.card_fin]; omega⟩) := by
  have hmax := stiefel_trace_max_hermitian hA.neg hk
  have heig_neg : ∀ j : Fin k, hA.neg.eigenvalues₀ (Fin.castLE (by simpa using hk) j) =
      -hA.eigenvalues₀ ⟨m - 1 - j.val, by rw [Fintype.card_fin]; omega⟩ := fun j ↦ by
    rw [tHermitianEigenvalues₀Neg hA]; congr 2; ext; simp [Fin.rev]; omega
  have htr_neg : ∀ U : Matrix (Fin k) (Fin m) ℂ,
      (U * (-A) * Uᴴ).trace.re = -(U * A * Uᴴ).trace.re := fun U ↦ by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  refine ⟨fun U hU ↦ ?_, ?_⟩
  · have h1 := hmax.1 U hU; rw [htr_neg] at h1
    simp_rw [heig_neg, Finset.sum_neg_distrib] at h1; linarith
  · obtain ⟨U, hU, htr⟩ := hmax.2; rw [htr_neg] at htr
    simp_rw [heig_neg, Finset.sum_neg_distrib] at htr; exact ⟨U, hU, by linarith⟩

/-- **Summed Extreme T-Eigenvalue Maximization**: for symmetric `C` and `k : Fin p → ℕ` (`k i ≤ m`),
the sum over `i : Fin p` of `(U i * bcircFreqReal C i * (U i)ᴴ).trace.re` over row-orthonormal
`U i` (`U i * (U i)ᴴ = 1`) is bounded above by `∑ i, ∑ j : Fin (k i), tBlockEigVec hC i ...`,
and this maximum is attained. -/
theorem stiefel_trace_max_sum_tBlockEigVec {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) (k : Fin p → ℕ) (hk : ∀ i, k i ≤ m) :
    (∀ U : (i : Fin p) → Matrix (Fin (k i)) (Fin m) ℂ, (∀ i, U i * (U i)ᴴ = 1) →
      ∑ i : Fin p, (U i * bcircFreqReal C i * (U i)ᴴ).trace.re ≤
        ∑ i : Fin p, ∑ j : Fin (k i), tBlockEigVec hC i (Fin.castLE (hk i) j)) ∧
    (∃ U : (i : Fin p) → Matrix (Fin (k i)) (Fin m) ℂ, (∀ i, U i * (U i)ᴴ = 1) ∧
      ∑ i : Fin p, (U i * bcircFreqReal C i * (U i)ᴴ).trace.re =
        ∑ i : Fin p, ∑ j : Fin (k i), tBlockEigVec hC i (Fin.castLE (hk i) j)) := by
  constructor
  · intro U hU; refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [tBlockEigVec_def] using
      (stiefel_trace_max_hermitian (isHermitian_bcircFreqReal hC i) (hk i)).1 (U i) (hU i)
  · choose U hU1 hU2 using fun i : Fin p ↦
      (stiefel_trace_max_hermitian (isHermitian_bcircFreqReal hC i) (hk i)).2
    refine ⟨U, hU1, Finset.sum_congr rfl fun i _ ↦ ?_⟩; simpa [tBlockEigVec_def] using hU2 i

/-- **Summed Extreme T-Eigenvalue Minimization**. -/
theorem stiefel_trace_min_sum_tBlockEigVec {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) (k : Fin p → ℕ) (hk : ∀ i, k i ≤ m) :
    (∀ U : (i : Fin p) → Matrix (Fin (k i)) (Fin m) ℂ, (∀ i, U i * (U i)ᴴ = 1) →
      ∑ i : Fin p, ∑ j : Fin (k i),
          tBlockEigVec hC i ⟨m - 1 - j.val, by have := j.isLt; have := hk i; omega⟩ ≤
        ∑ i : Fin p, (U i * bcircFreqReal C i * (U i)ᴴ).trace.re) ∧
    (∃ U : (i : Fin p) → Matrix (Fin (k i)) (Fin m) ℂ, (∀ i, U i * (U i)ᴴ = 1) ∧
      ∑ i : Fin p, (U i * bcircFreqReal C i * (U i)ᴴ).trace.re =
        ∑ i : Fin p, ∑ j : Fin (k i),
          tBlockEigVec hC i ⟨m - 1 - j.val, by have := j.isLt; have := hk i; omega⟩) := by
  constructor
  · intro U hU; refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [tBlockEigVec_def] using
      (stiefel_trace_min_hermitian (isHermitian_bcircFreqReal hC i) (hk i)).1 (U i) (hU i)
  · choose U hU1 hU2 using fun i : Fin p ↦
      (stiefel_trace_min_hermitian (isHermitian_bcircFreqReal hC i) (hk i)).2
    refine ⟨U, hU1, Finset.sum_congr rfl fun i _ ↦ ?_⟩; simpa [tBlockEigVec_def] using hU2 i

end StiefelTraceSum

end Papers.arxiv_2109_10880
