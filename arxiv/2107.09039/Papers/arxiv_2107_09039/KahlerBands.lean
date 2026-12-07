module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Engineering
   geometrically flat Chern bands with Fubini-Study K\"ahler structure", arXiv:2107.09039 (v2),
   https://arxiv.org/abs/2107.09039, DOI: https://doi.org/10.1103/PhysRevB.104.115160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09039.BandGeometry

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Kähler Bands, Flat Kähler Bands, and Projected Confining Potential

Formalization of Sections II (Kähler, flat Kähler, and quasi-Kähler bands) and III (projected
confining potential) (`main.tex:76–87, 118–193`) of Mera and Ozawa (*Engineering geometrically flat
Chern bands with Fubini–Study Kähler structure*) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Kähler, flat Kähler, and quasi-Kähler bands**: orientation-compatible complex structures,
   Roy saturation, and uniqueness of the flat Kähler triple `(ω, j_τ, g)` in `(τ, C)`.
2. **Projected confining potential**: Berry covariant derivative expansion, holomorphic and
   antiholomorphic decompositions, saturation, and explicit counterexample to the `η_{11}` typo.
-/

public section
noncomputable section

open ComplexConjugate Finset Matrix
open scoped ContDiff Matrix.Norms.Elementwise UpperHalfPlane

namespace Papers.arxiv_2107_09039

private lemma fderiv_pi_eval {ι E : Type*} {F' : ι → Type*}
    [(i : ι) → NormedAddCommGroup (F' i)] [(i : ι) → NormedSpace ℝ (F' i)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → (i : ι) → F' i} {k v : E}
    (hΦ : DifferentiableAt ℝ Φ k) (i : ι) :
    fderiv ℝ (fun x ↦ Φ x i) k v = fderiv ℝ Φ k v i := by
  have := DFunLike.congr_fun (fderiv_apply hΦ i) v
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using this

private lemma differentiableAt_matrix_iff {n : ℕ}
    {A : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ} :
    DifferentiableAt ℝ A k ↔ ∀ a b, DifferentiableAt ℝ (fun x ↦ A x a b) k :=
  ⟨fun h a b ↦ (differentiableAt_pi.mp ((differentiableAt_pi.mp h) a)) b,
   fun h ↦ differentiableAt_pi.2 fun a ↦ differentiableAt_pi.2 fun b ↦ h a b⟩

private lemma fderiv_matrix_entry {n : ℕ} {A : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k v : Fin 2 → ℝ} (hA : DifferentiableAt ℝ A k) (a b : Fin n) :
    fderiv ℝ A k v a b = fderiv ℝ (fun x ↦ A x a b) k v := by
  have h1 : fderiv ℝ (fun x ↦ A x a) k v = fderiv ℝ A k v a := fderiv_pi_eval hA a
  have h2 : fderiv ℝ (fun x ↦ A x a b) k v = fderiv ℝ (fun x ↦ A x a) k v b :=
    fderiv_pi_eval ((differentiableAt_pi.mp hA) a) b
  rw [h2, h1]

private lemma fderiv_matrix_mul {n : ℕ}
    {A B : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k v : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ A k) (hB : DifferentiableAt ℝ B k) :
    fderiv ℝ (fun x ↦ A x * B x) k v = fderiv ℝ A k v * B k + A k * fderiv ℝ B k v := by
  have hAe := differentiableAt_matrix_iff.mp hA
  have hBe := differentiableAt_matrix_iff.mp hB
  have hm : DifferentiableAt ℝ (fun x ↦ A x * B x) k := differentiableAt_matrix_iff.mpr fun a b ↦ by
    simpa [Matrix.mul_apply] using DifferentiableAt.fun_sum fun c _ ↦ (hAe a c).mul (hBe c b)
  ext a b
  have h1 := DFunLike.congr_fun (HasFDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦
    (hAe a c).hasFDerivAt.mul (hBe c b).hasFDerivAt).fderiv v
  have heq : (fun x ↦ (A x * B x) a b) = fun x ↦ ∑ c : Fin n, A x a c * B x c b := by
    funext x; simp [Matrix.mul_apply]
  rw [fderiv_matrix_entry hm a b, heq]
  have h1' : fderiv ℝ (fun x ↦ ∑ c : Fin n, A x a c * B x c b) k v =
      ∑ c : Fin n, (A k a c * fderiv ℝ (fun x ↦ B x c b) k v +
        B k c b * fderiv ℝ (fun x ↦ A x a c) k v) := by simpa using h1
  rw [h1']; simp [Matrix.add_apply, Matrix.mul_apply, fderiv_matrix_entry hA,
    fderiv_matrix_entry hB, Finset.sum_add_distrib, mul_comm, add_comm]

private lemma fderiv_matrix_mulVec {n : ℕ}
    {A : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {w : (Fin 2 → ℝ) → Fin n → ℂ}
    {k v : Fin 2 → ℝ} (hA : DifferentiableAt ℝ A k) (hw : DifferentiableAt ℝ w k) :
    fderiv ℝ (fun x ↦ A x *ᵥ w x) k v = fderiv ℝ A k v *ᵥ w k + A k *ᵥ fderiv ℝ w k v := by
  have hAe := differentiableAt_matrix_iff.mp hA
  have hwe := differentiableAt_pi.mp hw
  have hmv : DifferentiableAt ℝ (fun x ↦ A x *ᵥ w x) k := differentiableAt_pi.2 fun a ↦ by
    simpa [Matrix.mulVec, dotProduct] using DifferentiableAt.fun_sum fun c _ ↦ (hAe a c).mul (hwe c)
  ext a
  have h1 := DFunLike.congr_fun (HasFDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦
    (hAe a c).hasFDerivAt.mul (hwe c).hasFDerivAt).fderiv v
  have heq : (fun x ↦ (A x *ᵥ w x) a) = fun x ↦ ∑ c : Fin n, A x a c * w x c := by
    funext x; simp [Matrix.mulVec, dotProduct]
  rw [← fderiv_pi_eval hmv a, heq]
  have h1' : fderiv ℝ (fun x ↦ ∑ c : Fin n, A x a c * w x c) k v =
      ∑ c : Fin n, (A k a c * fderiv ℝ (fun x ↦ w x c) k v +
        w k c * fderiv ℝ (fun x ↦ A x a c) k v) := by simpa using h1
  rw [h1']; simp [Matrix.mulVec, dotProduct, fderiv_matrix_entry hA, fderiv_pi_eval hw,
    Finset.sum_add_distrib, mul_comm, add_comm]

private lemma projDeriv_star {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k : Fin 2 → ℝ} (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, IsStarProjection (P x)) (i : Fin 2) :
    star (projDeriv P i k) = projDeriv P i k := by
  let st : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := star, map_add' := star_add, map_smul' := fun r M ↦ by ext a b; simp,
      cont := continuous_pi fun a ↦ continuous_pi fun b ↦
        Complex.conjCLE.continuous.comp ((continuous_apply a).comp (continuous_apply b)) }
  have hst := DFunLike.congr_fun (st.hasFDerivAt.comp k hdiff.hasFDerivAt).fderiv (Pi.single i 1)
  have heq : (st ∘ P) = P := funext fun x ↦ (hP x).isSelfAdjoint.star_eq
  rw [heq] at hst; rw [projDeriv_apply]; exact hst.symm

private lemma projDeriv_idem {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k : Fin 2 → ℝ} (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, IsStarProjection (P x)) (i : Fin 2) :
    projDeriv P i k * P k + P k * projDeriv P i k = projDeriv P i k := by
  have heq : (fun x ↦ P x * P x) = P := funext fun x ↦ (hP x).isIdempotentElem
  have h := DFunLike.congr_fun (congrArg (fun f ↦ fderiv ℝ f k) heq) (Pi.single i 1)
  simp only [projDeriv_apply]; rwa [fderiv_matrix_mul hdiff hdiff] at h

private lemma proj_mul_projDeriv_mul_proj {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ}
    (hdiff : DifferentiableAt ℝ P k) (hP : ∀ x, IsStarProjection (P x)) (i : Fin 2) :
    P k * projDeriv P i k * P k = 0 := by
  have h2 := congrArg (fun M ↦ P k * M * P k) (projDeriv_idem hdiff hP i)
  rw [mul_add, add_mul, Matrix.mul_assoc, Matrix.mul_assoc, (hP k).isIdempotentElem,
    ← Matrix.mul_assoc (P k) (P k), (hP k).isIdempotentElem, ← Matrix.mul_assoc] at h2
  exact add_eq_left.mp h2

private lemma one_sub_proj_mul_projDeriv {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ}
    (hdiff : DifferentiableAt ℝ P k) (hP : ∀ x, IsStarProjection (P x)) (i : Fin 2) :
    (1 - P k) * projDeriv P i k = projDeriv P i k * P k := by
  rw [sub_mul, one_mul]
  calc projDeriv P i k - P k * projDeriv P i k
      = (projDeriv P i k * P k + P k * projDeriv P i k) - P k * projDeriv P i k := by
        rw [projDeriv_idem hdiff hP i]
    _ = projDeriv P i k * P k := add_sub_cancel_right _ _

private lemma quantumGeomTensor_eq_sum_entry_mul_star {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ}
    (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) (i j : Fin 2) :
    quantumGeomTensor P i j k =
      ∑ p : Fin n × Fin n,
        (P k * projDeriv P i k) p.1 p.2 * star ((P k * projDeriv P j k) p.1 p.2) := by
  have hs (x) : IsStarProjection (P x) := (TauCeti.mem_hermitianProjectorLocus.mp (hP x)).1
  have hid : P k * projDeriv P i k * projDeriv P j k =
      (P k * projDeriv P i k) * star (P k * projDeriv P j k) := by
    calc P k * projDeriv P i k * projDeriv P j k
        = (P k * projDeriv P i k * (1 - P k)) * projDeriv P j k := by
          rw [mul_sub, mul_one, proj_mul_projDeriv_mul_proj hdiff hs i, sub_zero]
      _ = (P k * projDeriv P i k) * (projDeriv P j k * P k) := by
          rw [Matrix.mul_assoc (P k * projDeriv P i k), one_sub_proj_mul_projDeriv hdiff hs j]
      _ = (P k * projDeriv P i k) * star (P k * projDeriv P j k) := by
          rw [star_mul, (hs k).isSelfAdjoint.star_eq, projDeriv_star hdiff hs j]
  rw [quantumGeomTensor_apply, hid, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Fintype.sum_prod_type]

private lemma norm_berryCurvature_half_eq_abs {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ}
    (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) :
    ‖berryCurvature P k‖ / 2 = |berrySymplectic12 P k| := by
  rw [berrySymplectic12_eq_quantumGeomTensor_im hdiff hP,
    berryCurvature_eq_two_mul_I_mul_im hdiff hP, norm_mul, norm_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]; ring

/-! ### Section 4: Kähler, Flat Kähler, and Quasi-Kähler Bands -/

/-- Orientation-compatible smooth `2π`-periodic complex structure `J` on `ℝ²`. -/
def IsOrientedComplexStruct (J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ContDiff ℝ ⊤ J ∧ (∀ (k : Fin 2 → ℝ) (m₁ m₂ : ℤ),
    J (fun i ↦ k i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = J k) ∧
  (∀ k, J k * J k = -1 ∧ 0 < J k 1 0)

theorem isOrientedComplexStruct_def (J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    IsOrientedComplexStruct J ↔ ContDiff ℝ ⊤ J ∧ (∀ (k : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      J (fun i ↦ k i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = J k) ∧
      (∀ k, J k * J k = -1 ∧ 0 < J k 1 0) := by rw [IsOrientedComplexStruct]

@[simp] theorem isOrientedComplexStruct_iff (J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    IsOrientedComplexStruct J ↔ ContDiff ℝ ⊤ J ∧ (∀ (k : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      J (fun i ↦ k i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = J k) ∧
      (∀ k, J k * J k = -1 ∧ 0 < J k 1 0) := by rw [IsOrientedComplexStruct]

/-- Constant `complexStructMat τ` is an orientation-compatible complex structure. -/
theorem isOrientedComplexStruct_const_complexStructMat (τ : ℍ) :
    IsOrientedComplexStruct (fun _ ↦ complexStructMat τ) :=
  ⟨contDiff_const, fun _ _ _ ↦ rfl, fun _ ↦ ⟨complexStructMat_sq τ, by simp [τ.im_pos]⟩⟩

/-- Every `2 × 2` real matrix `J` with `J^2 = -1` and `J 1 0 > 0` equals `complexStructMat τ`
for a unique modular parameter `τ : ℍ`. -/
theorem existsUnique_modularParam_complexStructMat {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hsq : J * J = -1) (hpos : 0 < J 1 0) :
    ∃! τ : ℍ, J = complexStructMat τ := by
  have h10_ne : J 1 0 ≠ 0 := hpos.ne'
  have htr : J 0 0 + J 1 1 = 0 := by
    have h := congrFun (congrFun hsq 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply_ne
      (by decide : (1 : Fin 2) ≠ 0), neg_zero] at h
    exact (mul_eq_zero.mp (by linarith : J 1 0 * (J 0 0 + J 1 1) = 0)).resolve_left h10_ne
  have h01 : J 0 1 = -(1 + J 0 0 ^ 2) / J 1 0 := by
    have h := congrFun (congrFun hsq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply_eq] at h
    field_simp [h10_ne]; linarith
  let τ : ℍ := ⟨⟨-J 0 0 / J 1 0, 1 / J 1 0⟩, by simpa using div_pos one_pos hpos⟩
  refine ⟨τ, ?_, fun τ' hτ' ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [τ, complexStructMat_apply, Complex.normSq_apply, h01,
        show J 1 1 = -J 0 0 by linarith] <;> field_simp [h10_ne]; ring
  · have h1 : J 1 0 = 1 / τ'.im := by simp [hτ', complexStructMat_apply]
    have h0 : J 0 0 = -τ'.re / τ'.im := by simp [hτ', complexStructMat_apply]; ring
    have him : τ'.im = 1 / J 1 0 := by rw [h1]; field_simp [τ'.im_pos.ne']
    have hre : τ'.re = -J 0 0 / J 1 0 := by rw [h0, him]; field_simp [h10_ne]
    exact UpperHalfPlane.ext (Complex.ext (by simpa [τ] using hre) (by simpa [τ] using him))

/-- `J`-holomorphicity of a smooth band projector `P : ℝ² → Mat_n(ℂ)` with respect to `J`. -/
def IsJHolomorphic {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ (k v : Fin 2 → ℝ),
    fderiv ℝ P k (J k *ᵥ v) = -Complex.I • (P k * fderiv ℝ P k v - fderiv ℝ P k v * P k)

theorem isJHolomorphic_def {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    IsJHolomorphic P J ↔ ∀ (k v : Fin 2 → ℝ),
      fderiv ℝ P k (J k *ᵥ v) = -Complex.I • (P k * fderiv ℝ P k v - fderiv ℝ P k v * P k) := by
  rw [IsJHolomorphic]

@[simp] theorem isJHolomorphic_iff {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    IsJHolomorphic P J ↔ ∀ (k v : Fin 2 → ℝ),
      fderiv ℝ P k (J k *ᵥ v) = -Complex.I • (P k * fderiv ℝ P k v - fderiv ℝ P k v * P k) := by
  rw [IsJHolomorphic]

private lemma isJHolomorphic_complexStructMat_iff {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ} {τ : ℍ}
    (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ)
    (hhol : ∀ v : Fin 2 → ℝ,
      fderiv ℝ P k (complexStructMat τ *ᵥ v) =
        -Complex.I • (P k * fderiv ℝ P k v - fderiv ℝ P k v * P k)) :
    P k * projDeriv P 1 k = star (τ : ℂ) • (P k * projDeriv P 0 k) := by
  have hs (x) : IsStarProjection (P x) := (TauCeti.mem_hermitianProjectorLocus.mp (hP x)).1
  have hv := hhol (Pi.single 0 1)
  have hmulvec : complexStructMat τ *ᵥ (Pi.single 0 1 : Fin 2 → ℝ) =
      (-τ.re / τ.im) • (Pi.single 0 (1 : ℝ)) + (1 / τ.im) • (Pi.single 1 (1 : ℝ)) := by
    ext i; fin_cases i <;>
      simp [complexStructMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hmulvec, map_add, map_smul, map_smul] at hv
  have hv' : ((-τ.re / τ.im : ℝ) : ℂ) • projDeriv P 0 k + ((1 / τ.im : ℝ) : ℂ) • projDeriv P 1 k =
      -Complex.I • (P k * projDeriv P 0 k - projDeriv P 0 k * P k) := by
    simpa only [projDeriv_apply, Complex.coe_smul] using hv
  have hmul := congrArg (fun M ↦ P k * M) hv'
  simp only [mul_add, Matrix.mul_smul, mul_sub, ← Matrix.mul_assoc,
    proj_mul_projDeriv_mul_proj hdiff hs 0, sub_zero] at hmul
  rw [(hs k).isIdempotentElem] at hmul
  have him_ne : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  have hc : (1 / (τ.im : ℂ)) • (P k * projDeriv P 1 k) =
      ((1 / (τ.im : ℂ)) * star (τ : ℂ)) • (P k * projDeriv P 0 k) := by
    calc (1 / (τ.im : ℂ)) • (P k * projDeriv P 1 k)
        = (-Complex.I) • (P k * projDeriv P 0 k) -
            ((-τ.re / τ.im : ℝ) : ℂ) • (P k * projDeriv P 0 k) := by
          simpa using eq_sub_of_add_eq' hmul
      _ = ((1 / (τ.im : ℂ)) * star (τ : ℂ)) • (P k * projDeriv P 0 k) := by
          rw [← sub_smul]; congr 1
          apply Complex.ext <;> simp <;> field_simp [τ.im_pos.ne']
  rw [mul_smul] at hc
  exact smul_right_injective (Matrix (Fin n) (Fin n) ℂ) (one_div_ne_zero him_ne) hc

private lemma quantumMetric_and_symplectic_of_isJHolomorphic_at {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ} {τ : ℍ}
    (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ)
    (hhol : ∀ v : Fin 2 → ℝ,
      fderiv ℝ P k (complexStructMat τ *ᵥ v) =
        -Complex.I • (P k * fderiv ℝ P k v - fderiv ℝ P k v * P k)) :
    quantumMetric P k = (τ.im * quantumMetric P k 0 0) • invUnimodularMetric τ ∧
      berrySymplectic12 P k = τ.im * quantumMetric P k 0 0 ∧
      Real.sqrt (quantumMetric P k).det = ‖berryCurvature P k‖ / 2 := by
  have hrel := isJHolomorphic_complexStructMat_iff hdiff hP hhol
  have hQ00_eq : (quantumMetric P k 0 0 : ℂ) = quantumGeomTensor P 0 0 k := by
    have hc := conj_quantumGeomTensor hdiff hP 0 0
    rw [Complex.star_def, Complex.ext_iff] at hc; simp at hc
    exact Complex.ext (quantumGeomTensor_re_eq_quantumMetric hdiff hP 0 0).symm (by simp; linarith)
  have hQ01 : quantumGeomTensor P 0 1 k = (τ : ℂ) * quantumMetric P k 0 0 := by
    rw [quantumGeomTensor_eq_sum_entry_mul_star hdiff hP 0 1, hQ00_eq,
      quantumGeomTensor_eq_sum_entry_mul_star hdiff hP 0 0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hrel, Matrix.smul_apply, smul_eq_mul, star_mul, star_star]; ring
  have hQ11 : quantumGeomTensor P 1 1 k = (Complex.normSq τ : ℂ) * quantumMetric P k 0 0 := by
    rw [quantumGeomTensor_eq_sum_entry_mul_star hdiff hP 1 1, hQ00_eq,
      quantumGeomTensor_eq_sum_entry_mul_star hdiff hP 0 0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hrel, Matrix.smul_apply, smul_eq_mul, star_mul, star_star, Complex.star_def]
    calc (conj (τ : ℂ) * (P k * projDeriv P 0 k) p.1 p.2) *
            ((starRingEnd ℂ) ((P k * projDeriv P 0 k) p.1 p.2) * (τ : ℂ))
        = ((τ : ℂ) * conj (τ : ℂ)) *
            ((P k * projDeriv P 0 k) p.1 p.2 * conj ((P k * projDeriv P 0 k) p.1 p.2)) := by ring
      _ = (Complex.normSq τ : ℂ) *
            ((P k * projDeriv P 0 k) p.1 p.2 * conj ((P k * projDeriv P 0 k) p.1 p.2)) := by
          rw [Complex.mul_conj]
  have h10 : quantumMetric P k 1 0 = quantumMetric P k 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (quantumMetric_isSymm hdiff hP) 0) 1
  have hg01 : quantumMetric P k 0 1 = τ.re * quantumMetric P k 0 0 := by
    rw [← quantumGeomTensor_re_eq_quantumMetric hdiff hP 0 1, hQ01]; simp
  have hg11 : quantumMetric P k 1 1 = Complex.normSq τ * quantumMetric P k 0 0 := by
    rw [← quantumGeomTensor_re_eq_quantumMetric hdiff hP 1 1, hQ11]; simp
  have him_ne : τ.im ≠ 0 := τ.im_pos.ne'
  have hg_eq : quantumMetric P k = (τ.im * quantumMetric P k 0 0) • invUnimodularMetric τ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, invUnimodularMetric_apply,
        smul_eq_mul, hg01, h10, hg11, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> field_simp [him_ne]
  have hw_eq : berrySymplectic12 P k = τ.im * quantumMetric P k 0 0 := by
    rw [berrySymplectic12_eq_quantumGeomTensor_im hdiff hP, hQ01]; simp
  have hg00_nn : 0 ≤ quantumMetric P k 0 0 := by
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
      quantumMetric_posSemidef hdiff hP (Pi.single 0 1)
  have hsat : Real.sqrt (quantumMetric P k).det = ‖berryCurvature P k‖ / 2 := by
    have hdet : (quantumMetric P k).det = (τ.im * quantumMetric P k 0 0) ^ 2 := by
      calc (quantumMetric P k).det = ((τ.im * quantumMetric P k 0 0) • invUnimodularMetric τ).det :=
            congrArg Matrix.det hg_eq
        _ = (τ.im * quantumMetric P k 0 0) ^ 2 := by
            rw [Matrix.det_smul, Fintype.card_fin, det_invUnimodularMetric, mul_one]
    rw [hdet, norm_berryCurvature_half_eq_abs hdiff hP, hw_eq,
      Real.sqrt_sq (mul_nonneg τ.im_pos.le hg00_nn), abs_of_nonneg (mul_nonneg τ.im_pos.le hg00_nn)]
  exact ⟨hg_eq, hw_eq, hsat⟩

/-- A **Kähler band**: smooth band projector `P` that is `J`-holomorphic with respect to an
oriented complex structure `J` and is an immersion (`0 < det g(k)` everywhere). -/
def IsKahlerBand (n : ℕ) (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsSmoothBandProjector n P ∧
  ∃ J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
    IsOrientedComplexStruct J ∧ IsJHolomorphic P J ∧ ∀ k, 0 < (quantumMetric P k).det

theorem isKahlerBand_def (n : ℕ) (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) :
    IsKahlerBand n P ↔ IsSmoothBandProjector n P ∧
      ∃ J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
        IsOrientedComplexStruct J ∧ IsJHolomorphic P J ∧ ∀ k, 0 < (quantumMetric P k).det := by
  rw [IsKahlerBand]

@[simp] theorem isKahlerBand_iff (n : ℕ) (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) :
    IsKahlerBand n P ↔ IsSmoothBandProjector n P ∧
      ∃ J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
        IsOrientedComplexStruct J ∧ IsJHolomorphic P J ∧ ∀ k, 0 < (quantumMetric P k).det := by
  rw [IsKahlerBand]

/-- A **flat Kähler band**: Kähler band with constant quantum metric, Berry symplectic form,
and complex structure. -/
def IsFlatKahlerBand (n : ℕ) (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsSmoothBandProjector n P ∧
  ∃ J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
    IsOrientedComplexStruct J ∧ IsJHolomorphic P J ∧ (∀ k, 0 < (quantumMetric P k).det) ∧
    (∀ k, quantumMetric P k = quantumMetric P 0) ∧
    (∀ k, berrySymplectic12 P k = berrySymplectic12 P 0) ∧ (∀ k, J k = J 0)

theorem isFlatKahlerBand_def (n : ℕ) (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) :
    IsFlatKahlerBand n P ↔ IsSmoothBandProjector n P ∧
      ∃ J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
        IsOrientedComplexStruct J ∧ IsJHolomorphic P J ∧ (∀ k, 0 < (quantumMetric P k).det) ∧
        (∀ k, quantumMetric P k = quantumMetric P 0) ∧
        (∀ k, berrySymplectic12 P k = berrySymplectic12 P 0) ∧ (∀ k, J k = J 0) := by
  rw [IsFlatKahlerBand]

/-- A **quasi-Kähler band**: non-constant `J`-holomorphic smooth band projector that fails to be
an immersion at some point (`∃ k, det g(k) = 0`). -/
def IsQuasiKahlerBand (n : ℕ) (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsSmoothBandProjector n P ∧ (∃ k₁ k₂, P k₁ ≠ P k₂) ∧ (∃ k₀, (quantumMetric P k₀).det = 0) ∧
  ∃ J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ, IsOrientedComplexStruct J ∧ IsJHolomorphic P J

theorem isQuasiKahlerBand_def (n : ℕ) (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) :
    IsQuasiKahlerBand n P ↔ IsSmoothBandProjector n P ∧ (∃ k₁ k₂, P k₁ ≠ P k₂) ∧
      (∃ k₀, (quantumMetric P k₀).det = 0) ∧
      ∃ J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
        IsOrientedComplexStruct J ∧ IsJHolomorphic P J := by rw [IsQuasiKahlerBand]

/-- Every Kähler band has nondegenerate quantum metric and saturates Roy's inequality
everywhere. -/
theorem isKahlerBand_roys_equality {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hK : IsKahlerBand n P) (k : Fin 2 → ℝ) :
    0 < (quantumMetric P k).det ∧ Real.sqrt (quantumMetric P k).det = ‖berryCurvature P k‖ / 2 := by
  rcases hK with ⟨hsm, J, hJ, hhol, hdet⟩
  obtain ⟨hsm_cd, _, hsm_loc⟩ := (isSmoothBandProjector_iff n P).mp hsm
  obtain ⟨τ, hτ, _⟩ := existsUnique_modularParam_complexStructMat (hJ.2.2 k).1 (hJ.2.2 k).2
  have hq := quantumMetric_and_symplectic_of_isJHolomorphic_at (hsm_cd.differentiable (by simp) k)
    hsm_loc (fun v ↦ by have hk := hhol k v; rwa [hτ] at hk)
  exact ⟨hdet k, hq.2.2⟩

/-- Every quasi-Kähler band saturates Roy's inequality everywhere. -/
theorem isQuasiKahlerBand_roys_equality {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hqK : IsQuasiKahlerBand n P) (k : Fin 2 → ℝ) :
    Real.sqrt (quantumMetric P k).det = ‖berryCurvature P k‖ / 2 := by
  rcases hqK with ⟨hsm, _, _, J, hJ, hhol⟩
  obtain ⟨hsm_cd, _, hsm_loc⟩ := (isSmoothBandProjector_iff n P).mp hsm
  obtain ⟨τ, hτ, _⟩ := existsUnique_modularParam_complexStructMat (hJ.2.2 k).1 (hJ.2.2 k).2
  exact (quantumMetric_and_symplectic_of_isJHolomorphic_at (hsm_cd.differentiable (by simp) k)
    hsm_loc (fun v ↦ by have hk := hhol k v; rwa [hτ] at hk)).2.2

/-- A flat Kähler band is uniquely determined by its modular parameter `τ : ℍ` and positive
Chern invariant `C = 4π √(det g)` (`eq: flat Kahler triple`). -/
theorem isFlatKahlerBand_triple_unique {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hFK : IsFlatKahlerBand n P) :
    ∃! p : ℍ × ℝ, 0 < p.2 ∧
      (∀ k, quantumMetric P k = (p.2 / (4 * Real.pi)) • invUnimodularMetric p.1) ∧
      (∀ k, berrySymplectic12 P k = p.2 / (4 * Real.pi)) := by
  rcases hFK with ⟨hsm, J, hJ, hhol, hdet, hgc, hwc, _⟩
  obtain ⟨hsm_cd, _, hsm_loc⟩ := (isSmoothBandProjector_iff n P).mp hsm
  obtain ⟨τ, hτ, _⟩ := existsUnique_modularParam_complexStructMat (hJ.2.2 0).1 (hJ.2.2 0).2
  have hdiff0 := hsm_cd.differentiable (by simp) 0
  obtain ⟨hg0, hw0, _⟩ := quantumMetric_and_symplectic_of_isJHolomorphic_at hdiff0 hsm_loc
    (fun v ↦ by have hk := hhol 0 v; rwa [hτ] at hk)
  let C : ℝ := 4 * Real.pi * Real.sqrt (quantumMetric P 0).det
  have hC_pos : 0 < C :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr (hdet 0))
  have hdet0 : (quantumMetric P 0).det = (τ.im * quantumMetric P 0 0 0) ^ 2 := by
    calc (quantumMetric P 0).det = ((τ.im * quantumMetric P 0 0 0) • invUnimodularMetric τ).det :=
          congrArg Matrix.det hg0
      _ = (τ.im * quantumMetric P 0 0 0) ^ 2 := by
          rw [Matrix.det_smul, Fintype.card_fin, det_invUnimodularMetric, mul_one]
  have hscale : C / (4 * Real.pi) = τ.im * quantumMetric P 0 0 0 := by
    have hg00_nn : 0 ≤ quantumMetric P 0 0 0 := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
        quantumMetric_posSemidef hdiff0 hsm_loc (Pi.single 0 1)
    dsimp [C]; rw [hdet0, Real.sqrt_sq (mul_nonneg τ.im_pos.le hg00_nn)]
    field_simp [Real.pi_ne_zero]
  refine ⟨⟨τ, C⟩, ⟨hC_pos, fun k ↦ ?_, fun k ↦ ?_⟩, fun ⟨τ', C'⟩ ⟨hC'_pos, hg', hw'⟩ ↦ ?_⟩
  · calc quantumMetric P k = quantumMetric P 0 := hgc k
      _ = (τ.im * quantumMetric P 0 0 0) • invUnimodularMetric τ := hg0
      _ = (C / (4 * Real.pi)) • invUnimodularMetric τ := by rw [hscale]
  · calc berrySymplectic12 P k = berrySymplectic12 P 0 := hwc k
      _ = τ.im * quantumMetric P 0 0 0 := hw0
      _ = C / (4 * Real.pi) := hscale.symm
  · have hC'_eq : C' = C := by
      have hw0' : berrySymplectic12 P 0 = C' / (4 * Real.pi) := hw' 0
      have hdet0' : (quantumMetric P 0).det = berrySymplectic12 P 0 ^ 2 := by rw [hdet0, hw0]
      dsimp [C]; rw [hdet0', hw0', Real.sqrt_sq (div_nonneg hC'_pos.le (by positivity))]
      field_simp [Real.pi_ne_zero]
    have hτ'_eq : τ' = τ := by
      have hg0' : quantumMetric P 0 = (C' / (4 * Real.pi)) • invUnimodularMetric τ' := hg' 0
      have hg'' : (C / (4 * Real.pi)) • invUnimodularMetric τ' =
          (C / (4 * Real.pi)) • invUnimodularMetric τ := by
        calc (C / (4 * Real.pi)) • invUnimodularMetric τ' = quantumMetric P 0 := by
              rw [← hC'_eq, hg0']
          _ = (C / (4 * Real.pi)) • invUnimodularMetric τ := by rw [hg0, hscale]
      have hinv := smul_right_injective _ (div_pos hC_pos (by positivity)).ne' hg''
      have h00 := congrFun (congrFun hinv 0) 0
      have h01 := congrFun (congrFun hinv 0) 1
      simp only [invUnimodularMetric_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one] at h00 h01
      have him : τ'.im = τ.im := by simpa using congrArg (· ⁻¹) h00
      have hre : τ'.re = τ.re := mul_left_cancel₀ (one_div_ne_zero τ.im_pos.ne') (him ▸ h01)
      exact UpperHalfPlane.ext (Complex.ext hre him)
    exact Prod.ext hτ'_eq hC'_eq

/-! ### Section 5: Projected Confining Potential -/

/-- Berry covariant derivative `∇_i ψ(k) = P(k) ∂_i ψ(k)` for a band section `ψ`. -/
def berryCovDeriv {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (i : Fin 2)
    (ψ : (Fin 2 → ℝ) → Fin n → ℂ) (k : Fin 2 → ℝ) : Fin n → ℂ :=
  P k *ᵥ vecDeriv ψ i k

theorem berryCovDeriv_def {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (i : Fin 2)
    (ψ : (Fin 2 → ℝ) → Fin n → ℂ) (k : Fin 2 → ℝ) :
    berryCovDeriv P i ψ k = P k *ᵥ vecDeriv ψ i k := by rw [berryCovDeriv]

@[simp] theorem berryCovDeriv_apply {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (i : Fin 2)
    (ψ : (Fin 2 → ℝ) → Fin n → ℂ) (k : Fin 2 → ℝ) :
    berryCovDeriv P i ψ k = P k *ᵥ vecDeriv ψ i k := by rw [berryCovDeriv]

/-- Second partial derivative `∂_i ∂_j ψ(k)`. -/
def secondDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : (Fin 2 → ℝ) → E) (i j : Fin 2) (k : Fin 2 → ℝ) : E :=
  vecDeriv (vecDeriv ψ j) i k

theorem secondDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : (Fin 2 → ℝ) → E) (i j : Fin 2) (k : Fin 2 → ℝ) :
    secondDeriv ψ i j k = vecDeriv (vecDeriv ψ j) i k := by rw [secondDeriv]

@[simp] theorem secondDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : (Fin 2 → ℝ) → E) (i j : Fin 2) (k : Fin 2 → ℝ) :
    secondDeriv ψ i j k = vecDeriv (vecDeriv ψ j) i k := by rw [secondDeriv]

/-- Holomorphic Berry covariant derivative `∇_z = (i / (2 Im τ)) (τ̄ ∇_1 - ∇_2)`. -/
def holBerryCovDeriv {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (τ : ℍ)
    (ψ : (Fin 2 → ℝ) → Fin n → ℂ) (k : Fin 2 → ℝ) : Fin n → ℂ :=
  (Complex.I / (2 * (τ.im : ℂ))) •
    (star (τ : ℂ) • berryCovDeriv P 0 ψ k - berryCovDeriv P 1 ψ k)

theorem holBerryCovDeriv_def {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (τ : ℍ)
    (ψ : (Fin 2 → ℝ) → Fin n → ℂ) (k : Fin 2 → ℝ) :
    holBerryCovDeriv P τ ψ k = (Complex.I / (2 * (τ.im : ℂ))) •
      (star (τ : ℂ) • berryCovDeriv P 0 ψ k - berryCovDeriv P 1 ψ k) := by rw [holBerryCovDeriv]

/-- Antiholomorphic Berry covariant derivative `∇_{z̄} = (i / (2 Im τ)) (∇_2 - τ ∇_1)`. -/
def antiholBerryCovDeriv {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (τ : ℍ)
    (ψ : (Fin 2 → ℝ) → Fin n → ℂ) (k : Fin 2 → ℝ) : Fin n → ℂ :=
  (Complex.I / (2 * (τ.im : ℂ))) •
    (berryCovDeriv P 1 ψ k - (τ : ℂ) • berryCovDeriv P 0 ψ k)

theorem antiholBerryCovDeriv_def {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (τ : ℍ)
    (ψ : (Fin 2 → ℝ) → Fin n → ℂ) (k : Fin 2 → ℝ) :
    antiholBerryCovDeriv P τ ψ k = (Complex.I / (2 * (τ.im : ℂ))) •
      (berryCovDeriv P 1 ψ k - (τ : ℂ) • berryCovDeriv P 0 ψ k) := by rw [antiholBerryCovDeriv]

private lemma rankOne_proj_mul_proj_eq_trace {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : P ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    P * M * P = (P * M).trace • P := by
  obtain ⟨x, _, hx⟩ := TauCeti.exists_rankOneHermitianProjector_eq_of_mem_hermitianProjectorLocus hP
  rw [← hx, TauCeti.rankOneHermitianProjector_def]
  ext a b
  simp only [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply,
    vecMulVec_apply, Matrix.trace, Matrix.diag_apply, smul_eq_mul, dotProduct]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  refine Finset.sum_congr rfl fun c _ ↦ ?_; ring

private lemma vecDeriv_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : (Fin 2 → ℝ) → E} {k : Fin 2 → ℝ} (hψ : ContDiff ℝ 2 ψ) (i : Fin 2) :
    DifferentiableAt ℝ (vecDeriv ψ i) k := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) k :=
    (hψ.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let ev : ((Fin 2 → ℝ) →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E (Pi.single i (1 : ℝ) : Fin 2 → ℝ)
  have heq : vecDeriv ψ i = ev ∘ fderiv ℝ ψ := funext fun x ↦ by rw [vecDeriv_apply]; rfl
  rw [heq]; exact ev.differentiableAt.comp k hd

private lemma secondDeriv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : (Fin 2 → ℝ) → E} {k : Fin 2 → ℝ} (hψ : ContDiff ℝ 2 ψ) (i j : Fin 2) :
    secondDeriv ψ i j k = secondDeriv ψ j i k := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) k :=
    (hψ.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have heq (a b : Fin 2) : secondDeriv ψ a b k =
      fderiv ℝ (fderiv ℝ ψ) k (Pi.single a 1) (Pi.single b 1) := by
    let ev : ((Fin 2 → ℝ) →L[ℝ] E) →L[ℝ] E :=
      ContinuousLinearMap.apply ℝ E (Pi.single b (1 : ℝ) : Fin 2 → ℝ)
    have heq1 : vecDeriv ψ b = ev ∘ fderiv ℝ ψ := funext fun x ↦ by rw [vecDeriv_apply]; rfl
    have hc := DFunLike.congr_fun (ev.hasFDerivAt.comp k hd.hasFDerivAt).fderiv (Pi.single a 1)
    rw [secondDeriv_apply, vecDeriv_apply, heq1]; exact hc
  rw [heq i j, heq j i]; exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private lemma berryCovDeriv_twice_eq {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {ψ : (Fin 2 → ℝ) → Fin n → ℂ} {k : Fin 2 → ℝ} (hP_diff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ)
    (hψ : ContDiff ℝ 2 ψ) (hsec : ∀ x, P x *ᵥ ψ x = ψ x) (i j : Fin 2) :
    berryCovDeriv P i (berryCovDeriv P j ψ) k =
      P k *ᵥ secondDeriv ψ i j k + quantumGeomTensor P i j k • ψ k := by
  have hs (x) : IsStarProjection (P x) := (TauCeti.mem_hermitianProjectorLocus.mp (hP x)).1
  have hc : berryCovDeriv P i (berryCovDeriv P j ψ) k =
      P k *ᵥ (projDeriv P i k *ᵥ vecDeriv ψ j k + P k *ᵥ secondDeriv ψ i j k) := by
    conv_lhs => rw [berryCovDeriv_apply, vecDeriv_apply]
    change P k *ᵥ fderiv ℝ (fun x ↦ P x *ᵥ vecDeriv ψ j x) k (Pi.single i 1) = _
    rw [fderiv_matrix_mulVec hP_diff (vecDeriv_differentiableAt hψ j), projDeriv_apply,
      secondDeriv_apply, vecDeriv_apply (vecDeriv ψ j)]
  have hsec_d : projDeriv P j k *ᵥ ψ k + P k *ᵥ vecDeriv ψ j k = vecDeriv ψ j k := by
    have h := DFunLike.congr_fun (congrArg (fun f ↦ fderiv ℝ f k) (funext hsec)) (Pi.single j 1)
    rw [projDeriv_apply, vecDeriv_apply]
    rwa [fderiv_matrix_mulVec hP_diff ((hψ.differentiable (by simp)) k)] at h
  have hmid : P k *ᵥ (projDeriv P i k *ᵥ vecDeriv ψ j k) = quantumGeomTensor P i j k • ψ k := by
    calc P k *ᵥ (projDeriv P i k *ᵥ vecDeriv ψ j k)
        = (P k * projDeriv P i k) *ᵥ (projDeriv P j k *ᵥ ψ k + P k *ᵥ vecDeriv ψ j k) := by
          rw [hsec_d, Matrix.mulVec_mulVec]
      _ = (P k * projDeriv P i k * projDeriv P j k) *ᵥ ψ k +
            (P k * projDeriv P i k * P k) *ᵥ vecDeriv ψ j k := by
          rw [mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (P k * (projDeriv P i k * projDeriv P j k) * P k) *ᵥ ψ k := by
          rw [proj_mul_projDeriv_mul_proj hP_diff hs i, Matrix.zero_mulVec, add_zero]
          nth_rw 1 [← hsec k]; rw [Matrix.mulVec_mulVec]
          exact congrArg (· *ᵥ ψ k) (by simp only [Matrix.mul_assoc])
      _ = quantumGeomTensor P i j k • ψ k := by
          rw [rankOne_proj_mul_proj_eq_trace (hP k), Matrix.smul_mulVec, hsec k,
            quantumGeomTensor_apply, Matrix.mul_assoc]
  rw [hc, Matrix.mulVec_add, hmid, Matrix.mulVec_mulVec, (hs k).isIdempotentElem, add_comm]

/-- **Projected confining potential identity** (`eq: projected confining potential`). -/
theorem projectedConfiningPotential_eq {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    {k : Fin 2 → ℝ} (τ : ℍ) (lam : ℝ) (hP_diff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ)
    (hψ : ContDiff ℝ 2 ψ) (hsec : ∀ x, P x *ᵥ ψ x = ψ x) :
    P k *ᵥ (-(lam / 2) • ∑ i : Fin 2, ∑ j : Fin 2,
        unimodularMetric τ i j • secondDeriv ψ i j k) =
      -(lam / 2) • ∑ i : Fin 2, ∑ j : Fin 2,
        unimodularMetric τ i j • berryCovDeriv P i (berryCovDeriv P j ψ) k +
      ((lam / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        unimodularMetric τ i j * quantumMetric P k i j) • ψ k := by
  have hcov (i j : Fin 2) : P k *ᵥ secondDeriv ψ i j k =
      berryCovDeriv P i (berryCovDeriv P j ψ) k - quantumGeomTensor P i j k • ψ k :=
    eq_sub_of_add_eq (berryCovDeriv_twice_eq hP_diff hP hψ hsec i j).symm
  have hQ_eq : ∑ i : Fin 2, ∑ j : Fin 2,
      (unimodularMetric τ i j : ℂ) * quantumGeomTensor P i j k =
      ((∑ i : Fin 2, ∑ j : Fin 2, unimodularMetric τ i j * quantumMetric P k i j : ℝ) : ℂ) := by
    have h01_η : unimodularMetric τ 1 0 = unimodularMetric τ 0 1 :=
      congrFun (congrFun (unimodularMetric_isSymm τ) 0) 1
    have him0 : (quantumGeomTensor P 0 0 k).im = 0 := by
      have hc := conj_quantumGeomTensor hP_diff hP 0 0
      rw [Complex.star_def, Complex.ext_iff] at hc
      simp only [Complex.conj_re, Complex.conj_im, true_and] at hc; linarith
    have him1 : (quantumGeomTensor P 1 1 k).im = 0 := by
      have hc := conj_quantumGeomTensor hP_diff hP 1 1
      rw [Complex.star_def, Complex.ext_iff] at hc
      simp only [Complex.conj_re, Complex.conj_im, true_and] at hc; linarith
    have h01 : quantumGeomTensor P 1 0 k = star (quantumGeomTensor P 0 1 k) :=
      (conj_quantumGeomTensor hP_diff hP 0 1).symm
    simp only [Fin.sum_univ_two, h01_η, ← quantumGeomTensor_re_eq_quantumMetric hP_diff hP]
    apply Complex.ext
    · simp
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, him0, him1, h01, Complex.star_def, Complex.conj_im]; ring
  simp only [Matrix.mulVec_smul, Matrix.mulVec_sum, hcov, smul_sub, Finset.sum_sub_distrib,
    ← Complex.coe_smul, ← Finset.sum_smul, smul_smul]
  rw [hQ_eq, sub_eq_add_neg, ← neg_smul]
  congr 2; push_cast; ring

private lemma unimodularMetric_berryCovDeriv_hol_antihol {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    {k : Fin 2 → ℝ} (τ : ℍ) (hP_diff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ)
    (hψ : ContDiff ℝ 2 ψ) (hsec : ∀ x, P x *ᵥ ψ x = ψ x) :
    ∑ i : Fin 2, ∑ j : Fin 2,
        unimodularMetric τ i j • berryCovDeriv P i (berryCovDeriv P j ψ) k =
      (4 * τ.im) • holBerryCovDeriv P τ (antiholBerryCovDeriv P τ ψ) k -
        (Complex.I * berryCurvature P k) • ψ k ∧
    ∑ i : Fin 2, ∑ j : Fin 2,
        unimodularMetric τ i j • berryCovDeriv P i (berryCovDeriv P j ψ) k =
      (4 * τ.im) • antiholBerryCovDeriv P τ (holBerryCovDeriv P τ ψ) k +
        (Complex.I * berryCurvature P k) • ψ k := by
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  have hdv (m : Fin 2) : DifferentiableAt ℝ (berryCovDeriv P m ψ) k := by
    have hv := vecDeriv_differentiableAt (ψ := ψ) (k := k) hψ m
    exact differentiableAt_pi.2 fun a ↦ by
      simpa [berryCovDeriv_apply, Matrix.mulVec, dotProduct] using
        DifferentiableAt.fun_sum fun c _ ↦
          ((differentiableAt_matrix_iff.mp hP_diff) a c).mul ((differentiableAt_pi.mp hv) c)
  have hsmul_add {φ₁ φ₂ : (Fin 2 → ℝ) → Fin n → ℂ} (c₁ c₂ : ℂ) (m : Fin 2)
      (hφ₁ : DifferentiableAt ℝ φ₁ k) (hφ₂ : DifferentiableAt ℝ φ₂ k) :
      berryCovDeriv P m (fun x ↦ c₁ • φ₁ x + c₂ • φ₂ x) k =
        c₁ • berryCovDeriv P m φ₁ k + c₂ • berryCovDeriv P m φ₂ k := by
    let L₁ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
      { toFun := fun v ↦ c₁ • v, map_add' := fun u v ↦ smul_add c₁ u v,
        map_smul' := fun r v ↦ (smul_comm r c₁ v).symm,
        cont := continuous_pi fun a ↦ continuous_const.mul (continuous_apply a) }
    let L₂ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
      { toFun := fun v ↦ c₂ • v, map_add' := fun u v ↦ smul_add c₂ u v,
        map_smul' := fun r v ↦ (smul_comm r c₂ v).symm,
        cont := continuous_pi fun a ↦ continuous_const.mul (continuous_apply a) }
    have hf := (L₁.hasFDerivAt.comp k hφ₁.hasFDerivAt).add (L₂.hasFDerivAt.comp k hφ₂.hasFDerivAt)
    rw [berryCovDeriv_apply, vecDeriv_apply, show (fun x ↦ c₁ • φ₁ x + c₂ • φ₂ x) =
      (L₁ ∘ φ₁) + (L₂ ∘ φ₂) from rfl, hf.fderiv]
    simp [L₁, L₂, Matrix.mulVec_add, Matrix.mulVec_smul]
  let α : ℂ := Complex.I / (2 * (τ.im : ℂ))
  have hanti_eq : antiholBerryCovDeriv P τ ψ =
      fun x ↦ α • berryCovDeriv P 1 ψ x + (-α * (τ : ℂ)) • berryCovDeriv P 0 ψ x := by
    funext x; rw [antiholBerryCovDeriv_def, smul_sub, smul_smul, sub_eq_add_neg]; congr 1
    dsimp [α]; module
  have hhol_eq : holBerryCovDeriv P τ ψ =
      fun x ↦ (α * star (τ : ℂ)) • berryCovDeriv P 0 ψ x + (-α) • berryCovDeriv P 1 ψ x := by
    funext x; rw [holBerryCovDeriv_def, smul_sub, smul_smul, sub_eq_add_neg, neg_smul]
  have h01 : berryCovDeriv P 0 (berryCovDeriv P 1 ψ) k =
      berryCovDeriv P 1 (berryCovDeriv P 0 ψ) k + berryCurvature P k • ψ k := by
    rw [berryCovDeriv_twice_eq hP_diff hP hψ hsec 0 1,
      berryCovDeriv_twice_eq hP_diff hP hψ hsec 1 0, secondDeriv_comm hψ 0 1,
      show berryCurvature P k = quantumGeomTensor P 0 1 k - quantumGeomTensor P 1 0 k by
        simp [berryCurvature_apply, mul_sub, Matrix.mul_assoc], sub_smul]
    abel
  let D00 := berryCovDeriv P 0 (berryCovDeriv P 0 ψ) k
  let D10 := berryCovDeriv P 1 (berryCovDeriv P 0 ψ) k
  let D11 := berryCovDeriv P 1 (berryCovDeriv P 1 ψ) k
  let Fψ := berryCurvature P k • ψ k
  have hL : ∑ i : Fin 2, ∑ j : Fin 2,
      unimodularMetric τ i j • berryCovDeriv P i (berryCovDeriv P j ψ) k =
      ((1 / (τ.im : ℂ)) * Complex.normSq τ) • D00 +
      (-(2 * (τ.re : ℂ)) / (τ.im : ℂ)) • D10 +
      (1 / (τ.im : ℂ)) • D11 + (-(τ.re : ℂ) / (τ.im : ℂ)) • Fψ := by
    simp only [Fin.sum_univ_two, unimodularMetric_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← Complex.coe_smul, h01, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_neg]
    simp only [D00, D10, D11, Fψ, smul_add, smul_smul]; module
  have hHA : holBerryCovDeriv P τ (antiholBerryCovDeriv P τ ψ) k =
      (α ^ 2 * (τ : ℂ) * star (τ : ℂ)) • (-D00) + (α ^ 2 * (star (τ : ℂ) + (τ : ℂ))) • D10 +
      (-α ^ 2) • D11 + (α ^ 2 * star (τ : ℂ)) • Fψ := by
    rw [holBerryCovDeriv_def, hanti_eq, hsmul_add α (-α * (τ : ℂ)) 0 (hdv 1) (hdv 0),
      hsmul_add α (-α * (τ : ℂ)) 1 (hdv 1) (hdv 0)]
    simp only [h01, D00, D10, D11, Fψ, α, smul_add, smul_sub, smul_smul]; module
  have hAH : antiholBerryCovDeriv P τ (holBerryCovDeriv P τ ψ) k =
      (α ^ 2 * (τ : ℂ) * star (τ : ℂ)) • (-D00) + (α ^ 2 * (star (τ : ℂ) + (τ : ℂ))) • D10 +
      (-α ^ 2) • D11 + (α ^ 2 * (τ : ℂ)) • Fψ := by
    rw [antiholBerryCovDeriv_def, hhol_eq, hsmul_add (α * star (τ : ℂ)) (-α) 0 (hdv 0) (hdv 1),
      hsmul_add (α * star (τ : ℂ)) (-α) 1 (hdv 0) (hdv 1)]
    simp only [h01, D00, D10, D11, Fψ, α, smul_add, smul_sub, smul_smul]; module
  have hα2 : α ^ 2 = -(1 / (4 * (τ.im : ℂ) ^ 2)) := by dsimp [α]; rw [div_pow, Complex.I_sq]; ring
  have hns : (τ : ℂ) * star (τ : ℂ) = (Complex.normSq τ : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have hsum_τ : star (τ : ℂ) + (τ : ℂ) = 2 * (τ.re : ℂ) := by apply Complex.ext <;> simp; ring
  have hstar_τ : star (τ : ℂ) = (τ.re : ℂ) - Complex.I * (τ.im : ℂ) := by apply Complex.ext <;> simp
  have hcoe_τ : (τ : ℂ) = (τ.re : ℂ) + Complex.I * (τ.im : ℂ) := by apply Complex.ext <;> simp
  have c0 : ((1 / (τ.im : ℂ)) * Complex.normSq τ) =
      -((4 * (τ.im : ℂ)) * (α ^ 2 * (τ : ℂ) * star (τ : ℂ))) := by
    rw [hα2, mul_assoc (-(1 / (4 * (τ.im : ℂ) ^ 2))), hns]; field_simp [him]
  have c1 : (-(2 * (τ.re : ℂ)) / (τ.im : ℂ)) =
      (4 * (τ.im : ℂ)) * (α ^ 2 * (star (τ : ℂ) + (τ : ℂ))) := by
    rw [hα2, hsum_τ]; field_simp [him]
  have c2 : (1 / (τ.im : ℂ)) = (4 * (τ.im : ℂ)) * (-α ^ 2) := by
    rw [hα2]; field_simp [him]
  constructor
  · have cF : (-(τ.re : ℂ) / (τ.im : ℂ)) =
        (4 * (τ.im : ℂ)) * (α ^ 2 * star (τ : ℂ)) - Complex.I := by
      rw [hα2, hstar_τ]; field_simp [him]; simp
    rw [hL, hHA, ← Complex.coe_smul]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, smul_add, smul_neg, smul_smul]
    rw [c0, c1, c2, cF]; simp only [Fψ, smul_smul]; module
  · have cF : (-(τ.re : ℂ) / (τ.im : ℂ)) = (4 * (τ.im : ℂ)) * (α ^ 2 * (τ : ℂ)) + Complex.I := by
      rw [hα2, hcoe_τ]; field_simp [him]; simp
    rw [hL, hAH, ← Complex.coe_smul]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, smul_add, smul_neg, smul_smul]
    rw [c0, c1, c2, cF]; simp only [Fψ, smul_smul]; module

/-- Holomorphic decomposition (`eq: hol V`, with `τ.im` correcting the printed `η_{11}` typo). -/
theorem projectedConfiningPotential_hol {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    {k : Fin 2 → ℝ} (τ : ℍ) (lam : ℝ) (hP_diff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ)
    (hψ : ContDiff ℝ 2 ψ) (hsec : ∀ x, P x *ᵥ ψ x = ψ x) :
    P k *ᵥ (-(lam / 2) • ∑ i : Fin 2, ∑ j : Fin 2,
        unimodularMetric τ i j • secondDeriv ψ i j k) =
      (-(2 * lam * τ.im) : ℂ) • holBerryCovDeriv P τ (antiholBerryCovDeriv P τ ψ) k +
        (lam : ℂ) • ((Complex.I / 2 * berryCurvature P k +
          ((1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
            unimodularMetric τ i j * quantumMetric P k i j : ℝ)) • ψ k) := by
  rw [projectedConfiningPotential_eq τ lam hP_diff hP hψ hsec,
    (unimodularMetric_berryCovDeriv_hol_antihol τ hP_diff hP hψ hsec).1]
  simp only [← Complex.coe_smul, smul_sub, smul_smul, add_smul, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_neg]
  module

/-- Antiholomorphic decomposition (`eq: antihol V`, with `τ.im` correcting `η_{11}`). -/
theorem projectedConfiningPotential_antihol {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    {k : Fin 2 → ℝ} (τ : ℍ) (lam : ℝ) (hP_diff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ)
    (hψ : ContDiff ℝ 2 ψ) (hsec : ∀ x, P x *ᵥ ψ x = ψ x) :
    P k *ᵥ (-(lam / 2) • ∑ i : Fin 2, ∑ j : Fin 2,
        unimodularMetric τ i j • secondDeriv ψ i j k) =
      (-(2 * lam * τ.im) : ℂ) • antiholBerryCovDeriv P τ (holBerryCovDeriv P τ ψ) k +
        (lam : ℂ) • ((-(Complex.I / 2) * berryCurvature P k +
          ((1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
            unimodularMetric τ i j * quantumMetric P k i j : ℝ)) • ψ k) := by
  rw [projectedConfiningPotential_eq τ lam hP_diff hP hψ hsec,
    (unimodularMetric_berryCovDeriv_hol_antihol τ hP_diff hP hψ hsec).2]
  simp only [← Complex.coe_smul, smul_add, smul_smul, add_smul, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_neg]
  module

/-- Saturation of the dispersive potential term when `g(k) = f • η^{-1}(τ)`. -/
theorem confiningPotential_saturation {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ} (τ : ℍ) (f : ℝ)
    (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ)
    (hg : quantumMetric P k = f • invUnimodularMetric τ) :
    ∑ i : Fin 2, ∑ j : Fin 2, unimodularMetric τ i j * quantumMetric P k i j = 2 * f ∧
      (berrySymplectic12 P k = f →
        -Complex.I * berryCurvature P k =
          ((∑ i : Fin 2, ∑ j : Fin 2,
            unimodularMetric τ i j * quantumMetric P k i j : ℝ) : ℂ)) ∧
      (berrySymplectic12 P k = -f →
        Complex.I * berryCurvature P k =
          ((∑ i : Fin 2, ∑ j : Fin 2,
            unimodularMetric τ i j * quantumMetric P k i j : ℝ) : ℂ)) := by
  have htr : ∑ i : Fin 2, ∑ j : Fin 2, unimodularMetric τ i j * quantumMetric P k i j = 2 * f := by
    have hmul := unimodularMetric_mul_inv τ
    have h00 := congrFun (congrFun hmul 0) 0
    have h11 := congrFun (congrFun hmul 1) 1
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h00 h11
    have h10 : unimodularMetric τ 1 0 = unimodularMetric τ 0 1 := by
      have h := congrFun (congrFun (unimodularMetric_isSymm τ) 0) 1
      simp only [Matrix.transpose_apply] at h; exact h
    have hi10 : invUnimodularMetric τ 1 0 = invUnimodularMetric τ 0 1 := by
      have h := congrFun (congrFun (invUnimodularMetric_isSymm τ) 0) 1
      simp only [Matrix.transpose_apply] at h; exact h
    rw [hg]; simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, h10, hi10]
    have h00' : unimodularMetric τ 0 0 * invUnimodularMetric τ 0 0 +
        unimodularMetric τ 0 1 * invUnimodularMetric τ 0 1 = 1 := by rwa [← hi10]
    have h11' : unimodularMetric τ 0 1 * invUnimodularMetric τ 0 1 +
        unimodularMetric τ 1 1 * invUnimodularMetric τ 1 1 = 1 := by rwa [← h10]
    linear_combination f * h00' + f * h11'
  refine ⟨htr, fun hp ↦ ?_, fun hm ↦ ?_⟩
  · rw [htr, berryCurvature_eq_two_mul_I_mul_im hdiff hP,
      ← berrySymplectic12_eq_quantumGeomTensor_im hdiff hP, hp]
    calc -Complex.I * (2 * Complex.I * ↑f) = -(Complex.I * Complex.I) * (2 * ↑f) := by ring
      _ = ↑(2 * f) := by rw [Complex.I_mul_I]; push_cast; ring
  · rw [htr, berryCurvature_eq_two_mul_I_mul_im hdiff hP,
      ← berrySymplectic12_eq_quantumGeomTensor_im hdiff hP, hm]
    calc Complex.I * (2 * Complex.I * ↑(-f)) = -(Complex.I * Complex.I) * (2 * ↑f) := by
          push_cast; ring
      _ = ↑(2 * f) := by rw [Complex.I_mul_I]; push_cast; ring

/-- Erratum counterexample (`main.tex:142-161`): the paper prints `η_{11}` (`|τ|² / Im τ`) in
place of `τ₂ = Im τ` in `eq: hol V`. At `τ = 1 + i`, `η_{11} = 2 ≠ 1 = τ.im`, and the printed
formula fails on the constant rank-one projector `diag(1, 0)` and the `2π`-periodic global Bloch
section `ψ(k) = (cos(k₀), 0)` at `k = 0`. -/
theorem erratum_hol_V_eta11_counterexample :
    ∃ (τ : ℍ) (n : ℕ) (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
      (ψ : (Fin 2 → ℝ) → Fin n → ℂ) (k : Fin 2 → ℝ),
      IsSmoothBandProjector n P ∧ ContDiff ℝ 2 ψ ∧
      (∀ x (m₁ m₂ : ℤ),
        ψ (fun i ↦ x i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = ψ x) ∧
      (∀ x, P x *ᵥ ψ x = ψ x) ∧
      unimodularMetric τ 0 0 ≠ τ.im ∧
      P k *ᵥ (-(1 / 2 : ℝ) • ∑ i : Fin 2, ∑ j : Fin 2,
          unimodularMetric τ i j • secondDeriv ψ i j k) ≠
        (-(2 * (1 : ℝ) * unimodularMetric τ 0 0) : ℂ) •
            holBerryCovDeriv P τ (antiholBerryCovDeriv P τ ψ) k +
          ((1 : ℝ) : ℂ) • (((Complex.I * (unimodularMetric τ 0 0 : ℂ)) / (2 * (τ.im : ℂ)) *
            berryCurvature P k + ((1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
              unimodularMetric τ i j * quantumMetric P k i j : ℝ)) • ψ k) := by
  let τ : ℍ := ⟨1 + Complex.I, by simp⟩
  let P0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let P : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ P0
  let ψ : (Fin 2 → ℝ) → Fin 2 → ℂ := fun x ↦ ![(Real.cos (x 0) : ℂ), 0]
  have hP_loc : P0 ∈ TauCeti.hermitianProjectorLocus (Fin 2) ℂ := by
    rw [TauCeti.mem_hermitianProjectorLocus]; refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [isIdempotentElem_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [P0]
    · rw [isSelfAdjoint_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [P0]
    · simp [P0]
  have hsm : IsSmoothBandProjector 2 P :=
    (isSmoothBandProjector_iff 2 P).mpr ⟨contDiff_const, fun _ _ _ ↦ rfl, fun _ ↦ hP_loc⟩
  have hψ : ContDiff ℝ 2 ψ := by
    have hcos_cd : ContDiff ℝ 2 (fun x : Fin 2 → ℝ ↦ (Real.cos (x 0) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)))
    refine contDiff_pi.2 fun i ↦ ?_
    fin_cases i
    · exact hcos_cd
    · exact contDiff_const
  have hper : ∀ x (m₁ m₂ : ℤ),
      ψ (fun i ↦ x i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = ψ x := by
    intro x m₁ m₂
    ext i; fin_cases i
    · change (Real.cos (x 0 + 2 * Real.pi * (m₁ : ℝ)) : ℂ) = (Real.cos (x 0) : ℂ)
      rw [mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]
    · rfl
  have hsec : ∀ x, P x *ᵥ ψ x = ψ x := fun x ↦ by
    ext i; fin_cases i <;> simp [P, P0, ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have heta : unimodularMetric τ 0 0 ≠ τ.im := by
    simp [τ, unimodularMetric_apply, Complex.normSq_apply]
  have hcurv : berryCurvature P 0 = 0 := by
    simp [berryCurvature_apply, projDeriv_apply, P, fderiv_const_apply]
  have hmet : quantumMetric P 0 = 0 := by
    ext i j; simp [quantumMetric_apply, projDeriv_apply, P, fderiv_const_apply]
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
  have hp0 (x : Fin 2 → ℝ) : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) p0 x := p0.hasFDerivAt
  have hvec (a : Fin 2) (x : Fin 2 → ℝ) : vecDeriv ψ a x =
      ![if a = 0 then (-(Real.sin (x 0) : ℂ)) else 0, 0] := by
    have hcos0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.cos (y 0)) ((-Real.sin (x 0)) • p0) x := by
      have h := (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x (hp0 x)
      exact h
    have hcos : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (Real.cos (y 0) : ℂ))
        (Complex.ofRealCLM.comp ((-Real.sin (x 0)) • p0)) x := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp x hcos0
      exact h
    have hpi : HasFDerivAt ψ (ContinuousLinearMap.pi fun i ↦
        if i = 0 then Complex.ofRealCLM.comp ((-Real.sin (x 0)) • p0) else 0) x := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact hcos
      · exact hasFDerivAt_const (0 : ℂ) x
    rw [vecDeriv_apply, hpi.fderiv]
    ext i; fin_cases i <;> fin_cases a <;> simp [p0]
  have hsecD (a b : Fin 2) :
      secondDeriv ψ a b 0 = ![if a = 0 ∧ b = 0 then (-1 : ℂ) else 0, 0] := by
    have hfun : vecDeriv ψ b = fun x ↦ ![if b = 0 then (-(Real.sin (x 0) : ℂ)) else 0, 0] :=
      funext (hvec b)
    rw [secondDeriv_apply, vecDeriv_apply, hfun]
    by_cases hb : b = 0
    · subst hb
      have hsin0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ Real.sin (x 0))
          ((Real.cos 0) • p0) (0 : Fin 2 → ℝ) := by
        have h := (Real.hasDerivAt_sin ((0 : Fin 2 → ℝ) 0)).comp_hasFDerivAt (0 : Fin 2 → ℝ)
          (hp0 (0 : Fin 2 → ℝ))
        exact h
      have hsin1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (Real.sin (x 0) : ℂ))
          (Complex.ofRealCLM.comp ((Real.cos 0) • p0)) (0 : Fin 2 → ℝ) := by
        have h := Complex.ofRealCLM.hasFDerivAt.comp (0 : Fin 2 → ℝ) hsin0
        exact h
      have hsin : HasFDerivAt (fun x : Fin 2 → ℝ ↦ -(Real.sin (x 0) : ℂ))
          (-(Complex.ofRealCLM.comp ((Real.cos 0) • p0))) (0 : Fin 2 → ℝ) := hsin1.fun_neg
      have hpi : HasFDerivAt
          (fun x : Fin 2 → ℝ ↦ ![if (0 : Fin 2) = 0 then (-(Real.sin (x 0) : ℂ)) else 0, 0])
          (ContinuousLinearMap.pi fun i ↦
            if i = 0 then -(Complex.ofRealCLM.comp ((Real.cos 0) • p0)) else 0) 0 := by
        rw [hasFDerivAt_pi]; intro i; fin_cases i
        · exact hsin
        · exact hasFDerivAt_const (0 : ℂ) (0 : Fin 2 → ℝ)
      rw [hpi.fderiv]
      ext i; fin_cases i <;> fin_cases a <;> simp [p0]
    · have hb1 : b = 1 := by
        fin_cases b
        · exact absurd rfl hb
        · rfl
      subst hb1
      have hzero : (fun (x : Fin 2 → ℝ) ↦
          (![if (1 : Fin 2) = 0 then (-(Real.sin (x 0) : ℂ)) else 0, 0] : Fin 2 → ℂ)) =
          fun _ ↦ 0 := by ext x i; fin_cases i <;> simp
      rw [hzero, fderiv_const_apply]; ext i; fin_cases i <;> simp
  have hLH : (P 0 *ᵥ (-(1 / 2 : ℝ) • ∑ i : Fin 2, ∑ j : Fin 2,
      unimodularMetric τ i j • secondDeriv ψ i j 0)) 0 = 1 := by
    simp only [Fin.sum_univ_two, hsecD]
    simp [P, P0, Matrix.mulVec, dotProduct, unimodularMetric_apply, τ, Complex.normSq_apply]
    norm_num
  have hhol := projectedConfiningPotential_hol (P := P) (k := (0 : Fin 2 → ℝ)) τ 1
    (differentiableAt_const P0) (fun _ ↦ hP_loc) hψ hsec
  refine ⟨τ, 2, P, ψ, 0, hsm, hψ, hper, hsec, heta, fun hbad ↦ ?_⟩
  have hhol0 := congrFun hhol 0
  have hbad0 := congrFun hbad 0
  rw [hLH, hcurv, hmet] at hhol0 hbad0
  have hτim : τ.im = 1 := by simp [τ]
  have hη00 : unimodularMetric τ 0 0 = 2 := by
    simp [τ, unimodularMetric_apply, Complex.normSq_apply]; norm_num
  rw [hτim] at hhol0 hbad0
  rw [hη00] at hbad0
  simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, add_zero,
    zero_smul, smul_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hhol0 hbad0
  have hfalse : (1 : ℂ) = 0 := by
    push_cast at hhol0 hbad0
    linear_combination 2 * hhol0 - hbad0
  norm_num at hfalse

end Papers.arxiv_2107_09039
