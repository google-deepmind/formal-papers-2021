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

public import Papers.arxiv_2109_10880.GueTail
public import Papers.arxiv_2109_10880.UnitarilyInvariantNorm

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Moment Bounds for Largest T-Eigenvalues and T-Singular Values of GUE T-Product Tensors

Complex Hermitian maximum T-eigenvalue bridge (`tEigMaxComplex`), spectral mapping under real
scaling and tensor exponential, and expectation bounds for `λ_max(exp (γ X))` and `σ_max(X)` when
`X` satisfies `IsGUETensorEnsemble`.

## Main declarations

* `IsHermitian.smul_real`, `tEigMaxComplex`, `tEigMaxComplex_eq_sup'_block`,
  `tEigMaxComplex_tExp`, `tEigMaxComplex_tExp_smul_of_nonneg`,
  `tEigMaxComplex_tExp_smul_of_nonpos`, `tSingMax_complex_eq_sup'_block`,
  `tSingMax_tExp_eq_max`, `tSingMax_tExp_le_max`.
* `psiTail`, `integrableOn_psiTail_integrand`, `psiTail_nonneg`, `psiTail_mono_gamma`,
  `integrable_tEigMaxComplex_tExp`, `integral_tEigMaxComplex_tExp_le_of_nonneg`,
  `integral_tEigMaxComplex_tExp_le`.
* `phiTail`, `integrableOn_phiTail_integrand`, `two_le_phiTail`, `phiTail_nonneg`,
  `integrable_tSingMax`, `integral_tSingMax_le`.

## Source correspondence (`arXiv:2109.10880v2`, §4.2–4.3)

* `\label{lma:exp of largest T eigen tensor exponential}` (lines 1811–1847): `psiTail`,
  `integrableOn_psiTail_integrand`, `psiTail_nonneg`, `psiTail_mono_gamma`,
  `integrable_tEigMaxComplex_tExp`, `integral_tEigMaxComplex_tExp_le_of_nonneg`,
  `integral_tEigMaxComplex_tExp_le`.
* `\label{lma:exp of largest T sv tensor exponential}` (lines 1946–1979): `phiTail`,
  `integrableOn_phiTail_integrand`, `two_le_phiTail`, `phiTail_nonneg`,
  `integrable_tSingMax`, `integral_tSingMax_le`.

## Formalization Notes

* `\label{lma:exp of largest T eigen tensor exponential}` (lines 1817, 1839–1842) writes
  `+ c₂ m (y - 2)^{3/2}` inside the exponential (which diverges as `y → ∞`) instead of
  `- c₂ m (y - 2)^{3/2}`, integrates from `-∞` instead of `2` (for `y ≤ 2` the right-tail bound
  does not apply and `P(λ_max > y) ≤ 1` contributes the `exp (2 * γ)` baseline), omits the `p`
  union factor across the `p` Fourier frequency blocks, and ignores `γ < 0`, for which
  `λ_max(exp (γ X)) = exp ((-γ) * λ_max(-X))` so `|γ|` governs the bound via `hX.neg`.
* `\label{lma:exp of largest T sv tensor exponential}` (lines 1951, 1974–1976) integrates
  `d₁ exp(-d₂ m z^{3/2})` from `-2` instead of `0` (for `y ∈ [0, 2]` the tail bound does not
  hold and `P(σ_max > y) ≤ 1` contributes a baseline `2`) and omits the `2 * p` union factor
  in `min 1 (2 * p * d₁ * exp(-d₂ m z^{3/2}))`.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_10880

open Complex Filter Function MeasureTheory Matrix ProbabilityTheory Real Set
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Complex Hermitian Maximum T-Eigenvalue and Exponential Spectral Bridge -/

section ComplexTEigMax

variable {p m : ℕ}

/-- Scaling a Hermitian tensor over `𝕜` by a real scalar preserves `IsHermitian`. -/
theorem IsHermitian.smul_real {α : Type*} {𝕜 : Type*} [RCLike 𝕜] {C : Tensor3D α α p 𝕜}
    (hC : IsHermitian C) (γ : ℝ) : IsHermitian (γ • C) := by
  rw [isHermitian_def] at hC ⊢
  ext k a b
  have h1 := congr_fun (congr_fun (congr_fun hC k) a) b
  simp only [tConjTranspose_apply] at h1
  simp only [tConjTranspose_apply, Pi.smul_apply, Matrix.smul_apply, star_smul, star_trivial, h1]

section WithNeZero

variable [NeZero p] [NeZero m]

/-- Largest T-eigenvalue `λ_max(C)` of a complex Hermitian tensor (`p, m ≠ 0`). -/
def tEigMaxComplex {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C) : ℝ :=
  hC.tEigVec ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩

theorem tEigMaxComplex_def {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C) :
    tEigMaxComplex hC = hC.tEigVec ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩ := by rfl

/-- Every T-eigenvalue of a complex Hermitian tensor is bounded above by `tEigMaxComplex hC`. -/
theorem tEigVec_le_tEigMaxComplex {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C)
    (idx : Fin (p * m)) : hC.tEigVec idx ≤ tEigMaxComplex hC :=
  hC.tEigVec_antitone (Fin.le_def.mpr (Nat.zero_le _))

omit [NeZero m] in
private lemma tEigVec_complex_eq_decSort_block {C : Tensor3D (Fin m) (Fin m) p ℂ}
    (hC : IsHermitian C) :
    hC.tEigVec = TauCeti.decSort (fun idx : Fin (p * m) ↦
      (hC.isHermitian_blockCirculantFreq (finProdFinEquiv.symm idx).1).eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm (finProdFinEquiv.symm idx).2)) := by
  obtain ⟨U, D, hU, _, _, hCUD, hDfreq⟩ := tEigenDecomp_complex hC
  set raw : Fin (p * m) → ℝ := fun idx ↦
    (hC.isHermitian_blockCirculantFreq (finProdFinEquiv.symm idx).1).eigenvalues₀
      (Fin.cast (Fintype.card_fin m).symm (finProdFinEquiv.symm idx).2)
  have hUU : bcirc U * (bcirc U)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (isUnitary_iff_bcirc_mem_unitaryGroup.mp hU)
  have hCD : (bcirc C).charpoly = (bcirc D).charpoly := by
    conv_lhs => rw [hCUD, bcirc_tProd, bcirc_tProd, bcirc_tConjTranspose]
    rw [Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hKron : (bcirc D).charpoly =
      (Matrix.blockDiagRect (Matrix.blockCirculantFreq D)).charpoly := by
    have hK : (kronDFT p m)ᴴ * kronDFT p m = 1 :=
      Unitary.star_mul_self_of_mem kronDFT_mem_unitaryGroup
    rw [← kronDFT_mul_bcirc_mul_conjTranspose D, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hK,
      Matrix.one_mul]
  have hDdiag : Matrix.blockDiagRect (Matrix.blockCirculantFreq D) =
      Matrix.diagonal (fun kj : Fin p × Fin m ↦ (raw (finProdFinEquiv kj) : ℂ)) := by
    ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
    by_cases hk : k₁ = k₂
    · subst hk; by_cases hj : j₁ = j₂
      · subst hj
        rw [Matrix.blockDiagRect_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), hDfreq k₁,
          Matrix.diagonal_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl),
          Matrix.diagonal_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        dsimp only [raw]; rw [Equiv.symm_apply_apply]
      · rw [Matrix.blockDiagRect_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), hDfreq k₁,
          Matrix.diagonal_apply_ne _ hj,
          Matrix.diagonal_apply_ne _ fun h ↦ hj (Prod.mk.inj h).2]
    · rw [Matrix.blockDiagRect_apply, ite_eq_right_of_eq_false _ _ (eq_false hk),
        Matrix.diagonal_apply_ne _ fun h ↦ hk (Prod.mk.inj h).1]
  let d := TauCeti.decSort raw
  let M : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
    Matrix.diagonal fun kj : Fin p × Fin m ↦ (d (finProdFinEquiv kj) : ℂ)
  have hchar : (bcirc C).charpoly = M.charpoly := by
    rw [hCD, hKron, hDdiag, Matrix.charpoly_diagonal, Matrix.charpoly_diagonal,
      ← Equiv.prod_comp finProdFinEquiv.symm (fun kj : Fin p × Fin m ↦
        Polynomial.X - Polynomial.C ((raw (finProdFinEquiv kj) : ℝ) : ℂ)),
      ← Equiv.prod_comp finProdFinEquiv.symm (fun kj : Fin p × Fin m ↦
        Polynomial.X - Polynomial.C ((d (finProdFinEquiv kj) : ℝ) : ℂ))]
    simp only [Equiv.apply_symm_apply]
    rw [← Equiv.prod_comp (Tuple.sortDesc raw)
      (fun idx : Fin (p * m) ↦ Polynomial.X - Polynomial.C ((raw idx : ℝ) : ℂ))]
    exact Finset.prod_congr rfl fun idx _ ↦ by
      rw [← Function.comp_apply (f := raw) (g := Tuple.sortDesc raw),
        ← TauCeti.decSort_eq_comp_sortDesc]
  have hMherm : M.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext kj; simp)
  have hch := hC.bcirc_isHermitian.eigenvalues₀_eq_of_charpoly_eq hMherm hchar
  let eCard : Fin (Fintype.card (Fin p × Fin m)) ≃ Fin (p * m) :=
    finCongr (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
  let φ : Fin (Fintype.card (Fin p × Fin m)) ≃ Fin p × Fin m := eCard.trans finProdFinEquiv.symm
  let w := (EuclideanSpace.basisFun (Fin p × Fin m) ℂ).reindex φ.symm
  let μ : Fin (Fintype.card (Fin p × Fin m)) → ℝ := fun r ↦ d (eCard r)
  have hw : ∀ r, M.toEuclideanLin (w r) = (μ r : ℂ) • w r := fun r ↦ by
    have hs : w r = EuclideanSpace.single (φ r) (1 : ℂ) := by
      simp [w, EuclideanSpace.basisFun_apply]
    rw [hs, EuclideanSpace.single]; ext a
    simp only [Matrix.toLpLin_apply, PiLp.ofLp_single, PiLp.toLp_apply, PiLp.smul_apply,
      smul_eq_mul, M, Matrix.diagonal_mulVec_single, mul_one, Pi.single_apply, μ]
    have hφ : finProdFinEquiv (φ r) = eCard r := by
      dsimp [φ]; exact finProdFinEquiv.apply_symm_apply (eCard r)
    rw [hφ]; split_ifs <;> simp
  have hdiag := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hMherm) finrank_euclideanSpace w
    (fun r s hrs ↦ TauCeti.decSort_antitone raw (Fin.le_def.mpr (Fin.le_def.mp hrs))) hw
  ext idx
  simp only [IsHermitian.tEigVec_def]
  rw [congr_fun hch _]
  exact (congr_fun hdiag _).trans (by simp [eCard])

/-- `tEigMaxComplex hC` equals the maximum of the top block eigenvalues across `Fin p`. -/
theorem tEigMaxComplex_eq_sup'_block {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C) :
    tEigMaxComplex hC = Finset.univ.sup' Finset.univ_nonempty (fun k : Fin p ↦
      (hC.isHermitian_blockCirculantFreq k).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos m⟩) := by
  set raw : Fin (p * m) → ℝ := fun idx ↦
    (hC.isHermitian_blockCirculantFreq (finProdFinEquiv.symm idx).1).eigenvalues₀
      (Fin.cast (Fintype.card_fin m).symm (finProdFinEquiv.symm idx).2)
  rw [tEigMaxComplex_def, tEigVec_complex_eq_decSort_block]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun k _ ↦ ?_)
  · set idx₀ := Tuple.sortDesc raw ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩
    rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    calc raw idx₀
        ≤ (hC.isHermitian_blockCirculantFreq (finProdFinEquiv.symm idx₀).1).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos m⟩ :=
          (hC.isHermitian_blockCirculantFreq _).eigenvalues₀_antitone
            (Fin.le_def.mpr (Nat.zero_le _))
      _ ≤ _ := Finset.le_sup' (fun k : Fin p ↦
          (hC.isHermitian_blockCirculantFreq k).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos m⟩)
          (Finset.mem_univ (finProdFinEquiv.symm idx₀).1)
  · have hraw : (hC.isHermitian_blockCirculantFreq k).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos m⟩ =
        raw (finProdFinEquiv (k, ⟨0, NeZero.pos m⟩)) := by
      dsimp only [raw]; rw [Equiv.symm_apply_apply]; rfl
    rw [hraw]; exact TauCeti.le_decSort_zero raw _ _

omit [NeZero m] in
private lemma tEigVec_complex_smul_of_nonneg {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) {γ : ℝ} (hγ : 0 ≤ γ) :
    (hC.smul_real γ).tEigVec = fun idx ↦ γ * hC.tEigVec idx := by
  have hcfc : tCfc (fun x : ℝ ↦ γ * x) C = γ • C := bcirc_injective (by
    rw [bcirc_tCfc _ hC, bcirc_smul]
    exact cfc_const_mul_id γ (bcirc C)
      (Matrix.isHermitian_iff_isSelfAdjoint.mp hC.bcirc_isHermitian))
  have hmono : Monotone (fun x : ℝ ↦ γ * x) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hγ
  have h1 := tEigVec_tCfc_of_monotone hmono hC
  ext idx
  have h1i := congr_fun h1 idx
  simp only [IsHermitian.tEigVec_def, Function.comp_apply] at h1i ⊢
  have hch : (bcirc (γ • C)).charpoly = (bcirc (tCfc (fun x : ℝ ↦ γ * x) C)).charpoly := by
    rw [hcfc]
  have heig := (hC.smul_real γ).bcirc_isHermitian.eigenvalues₀_eq_of_charpoly_eq
    (isHermitian_tCfc (fun x : ℝ ↦ γ * x) hC).bcirc_isHermitian hch
  rw [congr_fun heig _]
  exact h1i

omit [NeZero p] [NeZero m] in
private lemma tEigVec_complex_neg {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C) :
    hC.neg.tEigVec = fun idx ↦ -hC.tEigVec (Fin.rev idx) := by
  have hM := hC.bcirc_isHermitian
  have hch := hC.neg.bcirc_isHermitian.eigenvalues₀_eq_of_charpoly_eq hM.neg (by rw [bcirc_neg])
  ext idx; simp only [IsHermitian.tEigVec_def]
  rw [congr_fun hch _, hM.eigenvalues₀_neg]
  congr 2; ext; simp [Fin.rev]

private lemma tEigMaxComplex_neg_add_nonneg {C : Tensor3D (Fin m) (Fin m) p ℂ}
    (hC : IsHermitian C) : 0 ≤ tEigMaxComplex hC + tEigMaxComplex hC.neg := by
  rw [tEigMaxComplex_def, tEigMaxComplex_def, tEigVec_complex_neg hC]
  dsimp only
  have hanti := hC.tEigVec_antitone
    (Fin.le_def.mpr (Nat.zero_le _) :
      (⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩ : Fin (p * m)) ≤
        Fin.rev ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩)
  linarith

private lemma tEigMaxComplex_congr {C D : Tensor3D (Fin m) (Fin m) p ℂ}
    (hC : IsHermitian C) (hD : IsHermitian D) (h : C = D) :
    tEigMaxComplex hC = tEigMaxComplex hD := by subst h; rfl

/-- Spectral mapping for the largest T-eigenvalue of `tExp C`. -/
theorem tEigMaxComplex_tExp {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C) :
    tEigMaxComplex (isHermitian_tExp hC) = Real.exp (tEigMaxComplex hC) := by
  rw [tEigMaxComplex_def, tEigMaxComplex_def, congr_fun (tEigVec_tExp hC) _]; rfl

/-- Spectral mapping for `tEigMaxComplex (tExp (γ • C))` when `0 ≤ γ`. -/
theorem tEigMaxComplex_tExp_smul_of_nonneg {C : Tensor3D (Fin m) (Fin m) p ℂ}
    (hC : IsHermitian C) {γ : ℝ} (hγ : 0 ≤ γ) :
    tEigMaxComplex (isHermitian_tExp (hC.smul_real γ)) = Real.exp (γ * tEigMaxComplex hC) := by
  rw [tEigMaxComplex_tExp (hC.smul_real γ), tEigMaxComplex_def, tEigMaxComplex_def,
    tEigVec_complex_smul_of_nonneg hC hγ]

/-- Spectral mapping for `tEigMaxComplex (tExp (γ • C))` when `γ ≤ 0`. -/
theorem tEigMaxComplex_tExp_smul_of_nonpos {C : Tensor3D (Fin m) (Fin m) p ℂ}
    (hC : IsHermitian C) {γ : ℝ} (hγ : γ ≤ 0) :
    tEigMaxComplex (isHermitian_tExp (hC.smul_real γ)) =
      Real.exp ((-γ) * tEigMaxComplex hC.neg) := by
  have hsmul : tExp (γ • C) = tExp ((-γ) • (-C)) := by rw [neg_smul_neg]
  rw [tEigMaxComplex_congr _ (isHermitian_tExp (hC.neg.smul_real (-γ))) hsmul]
  exact tEigMaxComplex_tExp_smul_of_nonneg hC.neg (neg_nonneg.mpr hγ)

/-- Largest T-singular value of a complex tensor equals the maximum block Euclidean operator
norm across `Fin p`. -/
theorem tSingMax_complex_eq_sup'_block (C : Tensor3D (Fin m) (Fin m) p ℂ) :
    tSingMax C = Finset.univ.sup' Finset.univ_nonempty (fun k : Fin p ↦
      ‖Matrix.blockCirculantFreq C k‖) := by
  set raw : Fin (p * m) → ℝ := fun idx ↦
    (Matrix.blockCirculantFreq C (finProdFinEquiv.symm idx).1).toEuclideanLin.singularValues
      (finProdFinEquiv.symm idx).2
  have hnorm : ∀ k : Fin p,
      (Matrix.blockCirculantFreq C k).toEuclideanLin.singularValues 0 =
        ‖Matrix.blockCirculantFreq C k‖ := fun k ↦ by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
      LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  rw [tSingMax_def, tSingVec_complex_eq_decSort_blockSing C]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun k _ ↦ ?_)
  · set idx₀ := Tuple.sortDesc raw ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩
    rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    refine (LinearMap.singularValues_antitone _ (Nat.zero_le _)).trans ?_
    rw [hnorm]
    exact Finset.le_sup' (fun k : Fin p ↦ ‖Matrix.blockCirculantFreq C k‖)
      (Finset.mem_univ (finProdFinEquiv.symm idx₀).1)
  · have hraw : ‖Matrix.blockCirculantFreq C k‖ =
        raw (finProdFinEquiv (k, ⟨0, NeZero.pos m⟩)) := by
      dsimp only [raw]; rw [Equiv.symm_apply_apply]; exact (hnorm k).symm
    rw [hraw]; exact TauCeti.le_decSort_zero raw _ _

/-- Exact formula for `tSingMax (tExp (γ • C))` as `max (exp (γ λ_max(C))) (exp (-γ λ_max(-C)))`
for every Hermitian complex tensor `C` and every `γ : ℝ`. -/
theorem tSingMax_tExp_eq_max {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C) (γ : ℝ) :
    tSingMax (tExp (γ • C)) =
      max (Real.exp (γ * tEigMaxComplex hC)) (Real.exp (-γ * tEigMaxComplex hC.neg)) := by
  have htpsd : IsTPSD (tExp (γ • C)) := (isTPD_tExp (hC.smul_real γ)).isTPSD
  have hs : tSingMax (tExp (γ • C)) = tEigMaxComplex (isHermitian_tExp (hC.smul_real γ)) := by
    rw [tSingMax_def, tSingVec_of_isTPSD htpsd, tEigMaxComplex_def]
  rw [hs]
  have hsum : 0 ≤ tEigMaxComplex hC + tEigMaxComplex hC.neg := tEigMaxComplex_neg_add_nonneg hC
  rcases le_total 0 γ with hγ | hγ
  · have hle : -γ * tEigMaxComplex hC.neg ≤ γ * tEigMaxComplex hC := by nlinarith
    rw [tEigMaxComplex_tExp_smul_of_nonneg hC hγ,
      max_eq_left (Real.exp_le_exp.mpr hle)]
  · have hle : γ * tEigMaxComplex hC ≤ -γ * tEigMaxComplex hC.neg := by nlinarith
    rw [tEigMaxComplex_tExp_smul_of_nonpos hC hγ,
      max_eq_right (Real.exp_le_exp.mpr hle)]

/-- Exponential operator-norm upper bound `tSingMax (tExp (γ • C)) ≤ exp (|γ| * tSingMax C)` for
every Hermitian tensor `C` over `[RCLike 𝕜]` and every `γ : ℝ`. -/
theorem tSingMax_tExp_le_max {𝕜 : Type*} [RCLike 𝕜] {C : Tensor3D (Fin m) (Fin m) p 𝕜}
    (hC : IsHermitian C) (γ : ℝ) :
    tSingMax (tExp (γ • C)) ≤ Real.exp (|γ| * tSingMax C) := by
  have hle_sing : ∀ {D : Tensor3D (Fin m) (Fin m) p 𝕜} (hD : IsHermitian D),
      hD.tEigVec ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩ ≤ tSingMax D := fun hD ↦ by
    rw [tSingMax_of_isHermitian_eq_sup'_abs_tEigVec hD]
    exact (le_abs_self _).trans (Finset.le_sup' (fun i ↦ |hD.tEigVec i|) (Finset.mem_univ _))
  have htpsd : IsTPSD (tExp (γ • C)) := (isTPD_tExp (hC.smul_real γ)).isTPSD
  rw [tSingMax_def, tSingVec_of_isTPSD htpsd]
  rcases le_total 0 γ with hγ | hγ
  · have heig := congr_fun (tEigVec_tExp (hC.smul_real γ))
      ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩
    have hsmul := congr_fun (tEigVec_complex_smul_of_nonneg hC hγ)
      ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩
    change ((isTPSD_def _).mp htpsd).1.tEigVec ⟨0, _⟩ ≤ _
    rw [heig, Function.comp_apply, hsmul, abs_of_nonneg hγ]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle_sing hC) hγ)
  · have hsmul : tExp (γ • C) = tExp ((-γ) • (-C)) := by rw [neg_smul_neg]
    have htpsd' : IsTPSD (tExp ((-γ) • (-C))) := (isTPD_tExp (hC.neg.smul_real (-γ))).isTPSD
    have heq : ((isTPSD_def _).mp htpsd).1.tEigVec
        ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩ =
        ((isTPSD_def _).mp htpsd').1.tEigVec
        ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩ := by
      simp only [IsHermitian.tEigVec_def, hsmul]
    have heig := congr_fun (tEigVec_tExp (hC.neg.smul_real (-γ)))
      ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩
    have hsmul' := congr_fun (tEigVec_complex_smul_of_nonneg hC.neg (neg_nonneg.mpr hγ))
      ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩
    have hsing_neg : tSingMax (-C) = tSingMax C := by
      rw [tSingMax_def, tSingMax_def, tSingVec_neg]
    change ((isTPSD_def _).mp htpsd).1.tEigVec ⟨0, _⟩ ≤ _
    rw [heq, heig, Function.comp_apply, hsmul', abs_of_nonpos hγ]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((hle_sing hC.neg).trans_eq hsing_neg) (neg_nonneg.mpr hγ))

end WithNeZero

end ComplexTEigMax

/-! ### 2. Expectation of Largest T-Eigenvalue of `exp (γ X)` -/

section PsiTailAndMoment

/-- Repaired upper bound `ψ(p, m, γ, c₁, c₂)` for `𝔼[λ_max(exp (γ X))]` (`γ ≥ 0`) from
`\label{lma:exp of largest T eigen tensor exponential}` (`arXiv:2109.10880v2`, line 1817). -/
def psiTail (p m : ℕ) (γ c₁ c₂ : ℝ) : ℝ :=
  Real.exp (2 * γ) +
    ∫ y in Set.Ioi (2 : ℝ),
      γ * (p : ℝ) * c₁ * Real.exp (γ * y - c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2))

theorem psiTail_def (p m : ℕ) (γ c₁ c₂ : ℝ) :
    psiTail p m γ c₁ c₂ = Real.exp (2 * γ) +
      ∫ y in Set.Ioi (2 : ℝ),
        γ * (p : ℝ) * c₁ * Real.exp (γ * y - c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2)) := by rfl

private lemma integrableOn_exp_mul_sub_rpow_three_halves {m : ℕ} (hm : 1 ≤ m) (γ : ℝ)
    {c₂ : ℝ} (hc₂ : 0 < c₂) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (γ * y - c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2)))
      (Set.Ioi (2 : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcm_pos : 0 < c₂ * (m : ℝ) := mul_pos hc₂ hm_pos
  set K : ℝ := (|γ| + 1) / (c₂ * (m : ℝ))
  set L : ℝ := max 1 (K ^ 2)
  set y₀ : ℝ := 2 + L
  have hL1 : 1 ≤ L := le_max_left _ _
  have hy0_gt : 2 < y₀ := by linarith
  let F : ℝ → ℝ := fun y ↦ Real.exp (γ * y - c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2))
  have hF_cont : Continuous F :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).rpow_const
        fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2))))
  have h1 : IntegrableOn F (Set.Ioc 2 y₀) :=
    hF_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn F (Set.Ioi y₀) := by
    refine ((integrableOn_exp_neg_Ioi y₀).const_mul (Real.exp (2 * (|γ| + 1)))).mono'
      hF_cont.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy ↦ ?_)
    have hy_gt : y₀ < y := Set.mem_Ioi.mp hy
    have hy2_pos : 0 < y - 2 := by linarith
    have hKL : K ≤ Real.sqrt (y - 2) :=
      Real.le_sqrt_of_sq_le (by linarith [le_max_right (1 : ℝ) (K ^ 2)])
    have hrpow : (y - 2) ^ ((3 : ℝ) / 2) = (y - 2) * Real.sqrt (y - 2) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hy2_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hlin : (|γ| + 1) * (y - 2) ≤ c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2) := by
      have hK_eq : |γ| + 1 = c₂ * (m : ℝ) * K := (mul_div_cancel₀ _ hcm_pos.ne').symm
      rw [hK_eq, hrpow, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hKL hy2_pos.le).trans_eq (mul_comm _ _)) hcm_pos.le
    have hgam : γ * y ≤ |γ| * y := mul_le_mul_of_nonneg_right (le_abs_self γ) (by linarith)
    have hexp : γ * y - c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2) ≤ 2 * (|γ| + 1) + (-y) := by
      linarith
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hexp
  rw [← Set.Ioc_union_Ioi_eq_Ioi hy0_gt.le]
  exact h1.union h2

/-- Integrability of the `psiTail` integrand on `(2, ∞)` for all `γ : ℝ`, `1 ≤ m`, and `0 < c₂`. -/
theorem integrableOn_psiTail_integrand (p m : ℕ) (hm : 1 ≤ m) (γ c₁ c₂ : ℝ) (hc₂ : 0 < c₂) :
    IntegrableOn (fun y : ℝ ↦
      γ * (p : ℝ) * c₁ * Real.exp (γ * y - c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2)))
      (Set.Ioi (2 : ℝ)) :=
  (integrableOn_exp_mul_sub_rpow_three_halves hm γ hc₂).const_mul (γ * (p : ℝ) * c₁)

/-- `psiTail` is nonnegative whenever `0 ≤ γ` and `0 ≤ c₁`. -/
theorem psiTail_nonneg (p m : ℕ) {γ c₁ : ℝ} (hγ : 0 ≤ γ) (hc₁ : 0 ≤ c₁) (c₂ : ℝ) :
    0 ≤ psiTail p m γ c₁ c₂ := by
  rw [psiTail_def]
  refine add_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (mul_nonneg hγ (Nat.cast_nonneg p)) hc₁) (Real.exp_pos _).le

/-- Monotonicity of `psiTail` in `γ` on `[0, ∞)` when `1 ≤ m`, `0 ≤ c₁`, and `0 < c₂`. -/
theorem psiTail_mono_gamma (p : ℕ) {m : ℕ} (hm : 1 ≤ m) {γ₁ γ₂ c₁ c₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) :
    psiTail p m γ₁ c₁ c₂ ≤ psiTail p m γ₂ c₁ c₂ := by
  rw [psiTail_def, psiTail_def]
  refine add_le_add (Real.exp_le_exp.mpr (by linarith)) ?_
  refine setIntegral_mono_on (integrableOn_psiTail_integrand p m hm γ₁ c₁ c₂ hc₂)
    (integrableOn_psiTail_integrand p m hm γ₂ c₁ c₂ hc₂) measurableSet_Ioi fun y hy ↦ ?_
  have hy_gt : 2 < y := Set.mem_Ioi.mp hy
  have hy_nn : 0 ≤ y := by linarith
  have hpref : γ₁ * (p : ℝ) * c₁ ≤ γ₂ * (p : ℝ) * c₁ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg p)) hc₁
  have hexp : Real.exp (γ₁ * y - c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2)) ≤
      Real.exp (γ₂ * y - c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2)) :=
    Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_right hγ hy_nn) _)
  exact mul_le_mul hpref hexp (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (hγ₁.trans hγ) (Nat.cast_nonneg p)) hc₁)

private lemma measurable_tEigMaxComplex_ensemble {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X) :
    Measurable (fun ω ↦ tEigMaxComplex (hX.isHermitian ω)) := by
  let i₀ : Fin (Fintype.card (Fin m)) := ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos m⟩
  have hblock : ∀ k : Fin p, Measurable (fun ω ↦
      (hX.isHermitian_blockCirculantFreq ω k).eigenvalues₀ i₀) := fun k ↦ by
    have hsub : Measurable (fun ω ↦ (⟨Matrix.blockCirculantFreq (X ω) k,
        hX.isHermitian_blockCirculantFreq ω k⟩ :
        {B : Matrix (Fin m) (Fin m) ℂ // B.IsHermitian})) :=
      Measurable.subtype_mk (hX.measurable_blockCirculantFreq k)
    change Measurable (fun ω ↦ (⟨Matrix.blockCirculantFreq (X ω) k,
      hX.isHermitian_blockCirculantFreq ω k⟩ :
      {B : Matrix (Fin m) (Fin m) ℂ // B.IsHermitian}).2.eigenvalues₀ i₀)
    exact (measurable_pi_apply i₀).comp (Matrix.measurable_eigenvalues₀.comp hsub)
  rw [show (fun ω ↦ tEigMaxComplex (hX.isHermitian ω)) =
      (Finset.univ : Finset (Fin p)).sup' Finset.univ_nonempty (fun k ω ↦
        (hX.isHermitian_blockCirculantFreq ω k).eigenvalues₀ i₀) from funext fun ω ↦ by
    rw [tEigMaxComplex_eq_sup'_block, Finset.sup'_apply]]
  exact Finset.measurable_sup' Finset.univ_nonempty fun k _ ↦ hblock k

private lemma psiTail_integral_shift (p m : ℕ) (γ c₁ c₂ : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ),
        γ * (p : ℝ) * c₁ * Real.exp (γ * (s + 2) - c₂ * (m : ℝ) * s ^ ((3 : ℝ) / 2)) =
      ∫ y in Set.Ioi (2 : ℝ),
        γ * (p : ℝ) * c₁ * Real.exp (γ * y - c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2)) := by
  have hmp := measurePreserving_add_right (volume : Measure ℝ) 2
  have hemb := measurableEmbedding_addRight (2 : ℝ)
  have hpre : (fun s : ℝ ↦ s + 2) ⁻¹' Set.Ioi 2 = Set.Ioi 0 := by ext s; simp
  have h := hmp.setIntegral_preimage_emb hemb (fun y : ℝ ↦
    γ * (p : ℝ) * c₁ * Real.exp (γ * y - c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2))) (Set.Ioi 2)
  rw [hpre] at h
  simpa only [add_sub_cancel_right] using h

private lemma integral_tEigMaxComplex_tExp_nonneg_aux {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    Integrable (fun ω ↦ tEigMaxComplex (isHermitian_tExp ((hX.isHermitian ω).smul_real γ))) P ∧
      ∫ ω, tEigMaxComplex (isHermitian_tExp ((hX.isHermitian ω).smul_real γ)) ∂P ≤
        psiTail p m γ gueTailC1 gueTailC2 := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  let Λ : Ω → ℝ := fun ω ↦ tEigMaxComplex (hX.isHermitian ω)
  have hΛ_meas : Measurable Λ := measurable_tEigMaxComplex_ensemble hX
  have hfun_eq : (fun ω ↦ tEigMaxComplex (isHermitian_tExp ((hX.isHermitian ω).smul_real γ))) =
      fun ω ↦ Real.exp (γ * Λ ω) :=
    funext fun ω ↦ tEigMaxComplex_tExp_smul_of_nonneg (hX.isHermitian ω) hγ
  rw [hfun_eq]
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · refine ⟨(integrable_const (1 : ℝ)).congr (Eventually.of_forall fun ω ↦ by simp), ?_⟩
    simp [psiTail_def]
  · let h : Ω → ℝ := fun ω ↦ max 0 (Λ ω - 2)
    let g : ℝ → ℝ := fun s ↦ γ * Real.exp (γ * (s + 2))
    let M : Ω → ℝ := fun ω ↦ Real.exp (γ * (h ω + 2))
    have hh_nn : ∀ ω, 0 ≤ h ω := fun ω ↦ le_max_left 0 _
    have hh_meas : Measurable h := measurable_const.max (hΛ_meas.sub measurable_const)
    have hg_cont : Continuous g :=
      continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const)))
    have hM_sub : ∀ ω, M ω - Real.exp (2 * γ) = ∫ s in (0 : ℝ)..h ω, g s := fun ω ↦ by
      have hderiv : ∀ s ∈ Set.uIcc 0 (h ω),
          HasDerivAt (fun u : ℝ ↦ Real.exp (γ * (u + 2))) (g s) s := fun s _ ↦
        ((((hasDerivAt_id s).add_const 2).const_mul γ).exp).congr_deriv (by
          dsimp [g]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable _ _)]
      dsimp [M]; rw [zero_add, mul_comm γ 2]
    have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul P (Eventually.of_forall hh_nn)
      hh_meas.aemeasurable (fun t _ ↦ hg_cont.intervalIntegrable 0 t)
      (Eventually.of_forall fun s ↦ mul_nonneg hγ (Real.exp_pos _).le)
    simp_rw [← hM_sub] at hlayer
    let T : ℝ → ℝ := fun s ↦
      γ * (p : ℝ) * gueTailC1 * Real.exp (γ * (s + 2) - gueTailC2 * (m : ℝ) * s ^ ((3 : ℝ) / 2))
    have hT_int : IntegrableOn T (Set.Ioi 0) := by
      have hmp := measurePreserving_add_right (volume : Measure ℝ) 2
      have hemb := measurableEmbedding_addRight (2 : ℝ)
      have hpre : (fun s : ℝ ↦ s + 2) ⁻¹' Set.Ioi 2 = Set.Ioi 0 := by ext s; simp
      have h' := (hmp.integrableOn_comp_preimage hemb).mpr
        (integrableOn_psiTail_integrand p m hm γ gueTailC1 gueTailC2 gueTailC2_pos)
      rw [hpre] at h'
      simpa only [Function.comp_def, add_sub_cancel_right] using h'
    have hT_nn : ∀ s, 0 ≤ T s := fun s ↦
      mul_nonneg (mul_nonneg (mul_nonneg hγ (Nat.cast_nonneg p)) gueTailC1_pos.le)
        (Real.exp_pos _).le
    have hlin_bound : ∫⁻ ω, ENNReal.ofReal (M ω - Real.exp (2 * γ)) ∂P ≤
        ENNReal.ofReal (∫ s in Set.Ioi 0, T s) := by
      rw [hlayer, ofReal_integral_eq_lintegral_ofReal hT_int (Eventually.of_forall hT_nn)]
      refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun s hs ↦ ?_)
      have hs_pos : 0 < s := Set.mem_Ioi.mp hs
      have hset : {ω | s < h ω} = {ω | ∃ k : Fin p, 2 + s <
          (hX.isHermitian_blockCirculantFreq ω k).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos m⟩} := by
        ext ω
        simp only [h, Λ, Set.mem_ofPred_eq, lt_sup_iff, not_lt.mpr hs_pos.le, false_or,
          lt_sub_iff_add_lt', tEigMaxComplex_eq_sup'_block, Finset.lt_sup'_iff, Finset.mem_univ,
          true_and]
      have htail := hX.largest_eigenvalue_tail_lt hs_pos
      rw [← hset] at htail
      have hmeas_le : P {ω | s < h ω} ≤ ENNReal.ofReal ((p : ℝ) * gueTailC1 *
          Real.exp (-gueTailC2 * (m : ℝ) * s ^ ((3 : ℝ) / 2))) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal htail
      have hmul : P {ω | s < h ω} * ENNReal.ofReal (g s) ≤
          ENNReal.ofReal ((p : ℝ) * gueTailC1 *
            Real.exp (-gueTailC2 * (m : ℝ) * s ^ ((3 : ℝ) / 2))) * ENNReal.ofReal (g s) := by
        gcongr
      refine hmul.trans_eq ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) gueTailC1_pos.le)
        (Real.exp_pos _).le)]
      congr 1; dsimp [T, g]
      rw [mul_mul_mul_comm, ← Real.exp_add]
      refine congrArg₂ (· * ·) (by ring) (congrArg Real.exp (by ring))
    have hMsub_int : Integrable (fun ω ↦ M ω - Real.exp (2 * γ)) P := by
      refine ⟨((hh_meas.add measurable_const |>.const_mul γ).exp.sub
        measurable_const).aestronglyMeasurable, ?_⟩
      change ∫⁻ ω, ‖M ω - Real.exp (2 * γ)‖ₑ ∂P < ⊤
      have h_enorm : ∀ ω, ‖M ω - Real.exp (2 * γ)‖ₑ = ENNReal.ofReal (M ω - Real.exp (2 * γ)) :=
        fun ω ↦ Real.eNorm_of_nonneg (by
          dsimp [M]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hh_nn ω])))
      simp_rw [h_enorm]
      exact hlin_bound.trans_lt ENNReal.ofReal_lt_top
    have hM_int : Integrable M P :=
      (hMsub_int.add (integrable_const (Real.exp (2 * γ)))).congr
        (Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
    have hf_le_M : ∀ ω, Real.exp (γ * Λ ω) ≤ M ω := fun ω ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by dsimp [h]; linarith [le_max_right 0 (Λ ω - 2)]) hγ)
    have hf_int : Integrable (fun ω ↦ Real.exp (γ * Λ ω)) P :=
      hM_int.mono ((hΛ_meas.const_mul γ).exp.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hf_le_M ω)
    refine ⟨hf_int, ?_⟩
    have hbound_sub : ∫ ω, (M ω - Real.exp (2 * γ)) ∂P ≤ ∫ s in Set.Ioi 0, T s := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ by
        dsimp [M]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hh_nn ω])))
        hMsub_int.aestronglyMeasurable]
      exact (ENNReal.toReal_le_of_le_ofReal (setIntegral_nonneg measurableSet_Ioi fun s _ ↦ hT_nn s)
        hlin_bound)
    calc ∫ ω, Real.exp (γ * Λ ω) ∂P
        ≤ ∫ ω, M ω ∂P := integral_mono hf_int hM_int hf_le_M
      _ = Real.exp (2 * γ) + ∫ ω, (M ω - Real.exp (2 * γ)) ∂P := by
          rw [integral_congr_ae (Eventually.of_forall fun ω ↦ (by ring :
              M ω = Real.exp (2 * γ) + (M ω - Real.exp (2 * γ)))),
            integral_add (integrable_const _) hMsub_int, integral_const, probReal_univ, one_smul]
      _ ≤ Real.exp (2 * γ) + ∫ s in Set.Ioi 0, T s := by gcongr
      _ = psiTail p m γ gueTailC1 gueTailC2 := by
          rw [psiTail_def, psiTail_integral_shift]

/-- Integrability of `tEigMaxComplex (tExp (γ • X ω))` for every `IsGUETensorEnsemble P X` and
every `γ : ℝ`. -/
theorem integrable_tEigMaxComplex_tExp {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X) (γ : ℝ) :
    Integrable (fun ω ↦ tEigMaxComplex (isHermitian_tExp ((hX.isHermitian ω).smul_real γ))) P := by
  rcases le_total 0 γ with hγ | hγ
  · exact (integral_tEigMaxComplex_tExp_nonneg_aux hX hγ).1
  · have hcongr : (fun ω ↦ tEigMaxComplex (isHermitian_tExp ((hX.isHermitian ω).smul_real γ))) =
        fun ω ↦ tEigMaxComplex (isHermitian_tExp ((hX.neg.isHermitian ω).smul_real (-γ))) := by
      ext ω; exact tEigMaxComplex_congr _ _ (by simp only [Pi.neg_apply, neg_smul_neg])
    rw [hcongr]
    exact (integral_tEigMaxComplex_tExp_nonneg_aux hX.neg (neg_nonneg.mpr hγ)).1

/-- Expectation bound for the largest T-eigenvalue of `tExp (γ • X)` when `0 ≤ γ`. -/
theorem integral_tEigMaxComplex_tExp_le_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ ω, tEigMaxComplex (isHermitian_tExp ((hX.isHermitian ω).smul_real γ)) ∂P ≤
      psiTail p m γ gueTailC1 gueTailC2 :=
  (integral_tEigMaxComplex_tExp_nonneg_aux hX hγ).2

/-- Expectation bound for the largest T-eigenvalue of `tExp (γ • X)` for arbitrary `γ : ℝ`,
governed by `|γ|`. -/
theorem integral_tEigMaxComplex_tExp_le {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X) (γ : ℝ) :
    ∫ ω, tEigMaxComplex (isHermitian_tExp ((hX.isHermitian ω).smul_real γ)) ∂P ≤
      psiTail p m |γ| gueTailC1 gueTailC2 := by
  rcases le_total 0 γ with hγ | hγ
  · rw [abs_of_nonneg hγ]; exact integral_tEigMaxComplex_tExp_le_of_nonneg hX hγ
  · have hcongr : (fun ω ↦ tEigMaxComplex (isHermitian_tExp ((hX.isHermitian ω).smul_real γ))) =
        fun ω ↦ tEigMaxComplex (isHermitian_tExp ((hX.neg.isHermitian ω).smul_real (-γ))) := by
      ext ω; exact tEigMaxComplex_congr _ _ (by simp only [Pi.neg_apply, neg_smul_neg])
    rw [hcongr, abs_of_nonpos hγ]
    exact integral_tEigMaxComplex_tExp_le_of_nonneg hX.neg (neg_nonneg.mpr hγ)

end PsiTailAndMoment

/-! ### 3. Expectation of Largest T-Singular Value of `X` -/

section PhiTailAndMoment

/-- Repaired upper bound `φ(p, m, d₁, d₂)` for `𝔼[σ_max(X)]` from
`\label{lma:exp of largest T sv tensor exponential}` (`arXiv:2109.10880v2`, line 1951). -/
def phiTail (p m : ℕ) (d₁ d₂ : ℝ) : ℝ :=
  2 + ∫ z in Set.Ioi (0 : ℝ),
    min 1 (2 * (p : ℝ) * d₁ * Real.exp (-d₂ * (m : ℝ) * z ^ ((3 : ℝ) / 2)))

theorem phiTail_def (p m : ℕ) (d₁ d₂ : ℝ) :
    phiTail p m d₁ d₂ = 2 + ∫ z in Set.Ioi (0 : ℝ),
      min 1 (2 * (p : ℝ) * d₁ * Real.exp (-d₂ * (m : ℝ) * z ^ ((3 : ℝ) / 2))) := by rfl

/-- Integrability of the `phiTail` integrand on `(0, ∞)` for `1 ≤ m` and `0 < d₂`. -/
theorem integrableOn_phiTail_integrand (p m : ℕ) (hm : 1 ≤ m) (d₁ d₂ : ℝ) (hd₂ : 0 < d₂) :
    IntegrableOn (fun z : ℝ ↦
      min 1 (2 * (p : ℝ) * d₁ * Real.exp (-d₂ * (m : ℝ) * z ^ ((3 : ℝ) / 2))))
      (Set.Ioi (0 : ℝ)) := by
  have hbase : IntegrableOn (fun z : ℝ ↦ Real.exp (-d₂ * (m : ℝ) * z ^ ((3 : ℝ) / 2)))
      (Set.Ioi (0 : ℝ)) := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) 2
    have hemb := measurableEmbedding_addRight (2 : ℝ)
    have hpre : (fun z : ℝ ↦ z + 2) ⁻¹' Set.Ioi 2 = Set.Ioi 0 := by ext z; simp
    have h := (hmp.integrableOn_comp_preimage hemb).mpr
      (integrableOn_exp_mul_sub_rpow_three_halves hm 0 hd₂)
    rw [hpre] at h
    simpa only [Function.comp_def, zero_mul, zero_sub, neg_mul, add_sub_cancel_right] using h
  have hcont : Continuous (fun z : ℝ ↦
      min 1 (2 * (p : ℝ) * d₁ * Real.exp (-d₂ * (m : ℝ) * z ^ ((3 : ℝ) / 2)))) :=
    continuous_const.min (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦
        Or.inr (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)))))
  refine (hbase.const_mul (2 * (p : ℝ) * |d₁|)).mono' hcont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun z ↦ ?_
  rw [Real.norm_eq_abs]
  have hmin_le : ∀ x : ℝ, |min 1 x| ≤ |x| := fun x ↦ by
    rcases le_total 1 x with hx | hx
    · rw [min_eq_left hx, abs_one]; exact hx.trans (le_abs_self x)
    · rw [min_eq_right hx]
  refine (hmin_le _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
    abs_of_nonneg (Nat.cast_nonneg p), abs_of_pos (Real.exp_pos _)]

/-- Lower bound `2 ≤ phiTail p m d₁ d₂` whenever `0 ≤ d₁`. -/
theorem two_le_phiTail (p m : ℕ) {d₁ : ℝ} (hd₁ : 0 ≤ d₁) (d₂ : ℝ) :
    2 ≤ phiTail p m d₁ d₂ := by
  rw [phiTail_def]
  refine le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ ?_)
  exact le_min zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (Nat.cast_nonneg p)) hd₁) (Real.exp_pos _).le)

/-- Nonnegativity of `phiTail p m d₁ d₂` whenever `0 ≤ d₁`. -/
theorem phiTail_nonneg (p m : ℕ) {d₁ : ℝ} (hd₁ : 0 ≤ d₁) (d₂ : ℝ) :
    0 ≤ phiTail p m d₁ d₂ :=
  (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_phiTail p m hd₁ d₂)

private lemma measurable_tSingMax_ensemble {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X) :
    Measurable (fun ω ↦ tSingMax (X ω)) := by
  have hcont : Continuous (tSingMax (p := p) (m := m) (𝕜 := ℂ)) := by
    rw [show (tSingMax (p := p) (m := m) (𝕜 := ℂ)) =
      fun C ↦ tSingVec C ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩ from funext tSingMax_def]
    exact (continuous_apply _).comp continuous_tSingVec
  exact hcont.measurable.comp hX.measurable

private lemma integral_tSingMax_aux {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X) :
    Integrable (fun ω ↦ tSingMax (X ω)) P ∧
      ∫ ω, tSingMax (X ω) ∂P ≤ phiTail p m gueTailC1 gueTailC2 := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  let s : Ω → ℝ := fun ω ↦ tSingMax (X ω)
  have hs_nn : ∀ ω, 0 ≤ s ω := fun ω ↦ tSingMax_nonneg (X ω)
  have hs_meas : Measurable s := measurable_tSingMax_ensemble hX
  have hlayer := lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hs_nn) hs_meas.aemeasurable
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 2 ∪ Set.Ioi 2 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_two).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 2) (Set.Ioi 2) := Set.Ioc_disjoint_Ioi_same
  have hlint_split : ∫⁻ y in Set.Ioi 0, P {ω | y < s ω} =
      (∫⁻ y in Set.Ioc 0 2, P {ω | y < s ω}) + ∫⁻ y in Set.Ioi 2, P {ω | y < s ω} := by
    rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
  have hleft : ∫⁻ y in Set.Ioc (0 : ℝ) 2, P {ω | y < s ω} ≤ ENNReal.ofReal 2 := by
    calc ∫⁻ y in Set.Ioc (0 : ℝ) 2, P {ω | y < s ω}
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 2, (1 : ENNReal) :=
          setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun _ _ ↦ prob_le_one)
      _ = ENNReal.ofReal 2 := by simp [Real.volume_Ioc]
  let φ : ℝ → ℝ := fun z ↦
    min 1 (2 * (p : ℝ) * gueTailC1 * Real.exp (-gueTailC2 * (m : ℝ) * z ^ ((3 : ℝ) / 2)))
  have hφ_int : IntegrableOn φ (Set.Ioi 0) :=
    integrableOn_phiTail_integrand p m hm gueTailC1 gueTailC2 gueTailC2_pos
  have hφ_nn : ∀ z, 0 ≤ φ z := fun z ↦
    le_min zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Nat.cast_nonneg p)) gueTailC1_pos.le) (Real.exp_pos _).le)
  have hshift : ∫⁻ y in Set.Ioi 2, P {ω | y < s ω} =
      ∫⁻ z in Set.Ioi 0, P {ω | 2 + z < s ω} := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) 2
    have hemb := measurableEmbedding_addRight (2 : ℝ)
    have hpre : (fun z : ℝ ↦ z + 2) ⁻¹' Set.Ioi 2 = Set.Ioi 0 := by ext z; simp
    have h := hmp.setLIntegral_comp_preimage_emb hemb (fun y : ℝ ↦ P {ω | y < s ω}) (Set.Ioi 2)
    rw [hpre] at h
    simpa only [add_comm _ (2 : ℝ)] using h.symm
  have hright : ∫⁻ y in Set.Ioi 2, P {ω | y < s ω} ≤ ENNReal.ofReal (∫ z in Set.Ioi 0, φ z) := by
    rw [hshift, ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall hφ_nn)]
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun z hz ↦ ?_)
    have hz_pos : 0 < z := Set.mem_Ioi.mp hz
    have hset : {ω | 2 + z < s ω} = {ω | ∃ k : Fin p, 2 + z < ‖blockCirculantFreq (X ω) k‖} := by
      ext ω
      simp only [s, Set.mem_ofPred_eq, tSingMax_complex_eq_sup'_block, Finset.lt_sup'_iff,
        Finset.mem_univ, true_and]
    have htail := hX.largest_singularValue_tail hz_pos
    rw [← hset] at htail
    have hle_min : P.real {ω | 2 + z < s ω} ≤ φ z :=
      le_min ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) htail
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hle_min
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (s ω) ∂P ≤
      ENNReal.ofReal (phiTail p m gueTailC1 gueTailC2) := by
    rw [hlayer, hlint_split]
    refine (add_le_add hleft hright).trans_eq ?_
    rw [← ENNReal.ofReal_add (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun z _ ↦ hφ_nn z),
      ← phiTail_def]
  have hs_int : Integrable s P := by
    refine ⟨hs_meas.aestronglyMeasurable, ?_⟩
    change ∫⁻ ω, ‖s ω‖ₑ ∂P < ⊤
    have h_enorm : ∀ ω, ‖s ω‖ₑ = ENNReal.ofReal (s ω) := fun ω ↦ Real.eNorm_of_nonneg (hs_nn ω)
    simp_rw [h_enorm]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hs_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hs_nn) hs_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (phiTail_nonneg p m gueTailC1_pos.le gueTailC2) hlint_le

/-- Integrability of `tSingMax (X ω)` for every `IsGUETensorEnsemble P X`. -/
theorem integrable_tSingMax {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X) :
    Integrable (fun ω ↦ tSingMax (X ω)) P :=
  (integral_tSingMax_aux hX).1

/-- Expectation bound `𝔼[σ_max(X)] ≤ phiTail p m gueTailC1 gueTailC2` for every
`IsGUETensorEnsemble P X`. -/
theorem integral_tSingMax_le {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X) :
    ∫ ω, tSingMax (X ω) ∂P ≤ phiTail p m gueTailC1 gueTailC2 :=
  (integral_tSingMax_aux hX).2

end PhiTailAndMoment

end Papers.arxiv_2109_10880
