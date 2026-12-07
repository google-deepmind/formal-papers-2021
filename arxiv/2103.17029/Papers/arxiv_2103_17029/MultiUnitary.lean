/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park,
   "Existence and emergent dynamics of quadratically separable states to the Lohe tensor model",
   arXiv:2103.17029, https://arxiv.org/abs/2103.17029, DOI: https://doi.org/10.1137/21m1409664.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2103_17029.LoheTensor
public import Papers.arxiv_2103_17029.MultiMatrix
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multiple Unitary Matrix (MUM) Model and Unitary Tensor Equivalence

Formalization of the multiple unitary matrix (MUM) model `Eq. (5.6)`–`Eq. (5.7)`,
unitary group invariance, global forward existence/uniqueness, Repaired Proposition 5.2
(unnormalized unitary tensor equivalence and normalized quadratic separability), and a concrete
non-commuting heterogeneous `U(2) × U(2)` witness from Ha–Kim–Park
(*Existence and emergent dynamics of quadratically separable states to the Lohe tensor model*,
`arXiv:2103.17029`, Section 5).

## Main declarations

- `mumRank4`, `conjTranspose_mumRank4`, `mumLiftFreqTensor`, `conjTranspose_mumLiftFreqTensor`,
  `applyRank4_mumRank4`.
- `mumRhs`, `IsMUMSol`, `contDiff_mumRhs`, `eqOn_Ici_of_hasDerivWithinAt_mumRhs`,
  `mem_unitaryGroup_on_Ico_of_hasDerivWithinAt_mumRhs`, `mem_unitaryGroup_of_isMUMSol`,
  `existsUnique_isMUMSol`, `mumRhs_eq_mmRhs_of_mem_unitaryGroup`.
- `isLoheTensorSol_tensorProdMatrices_of_isMUMSol`, `isQuadraticallySeparable_of_isMUMSol`,
  `exists_isMUMSol_tensorProdMatrices_of_isLoheTensorSol`,
  `exists_isMUMSol_qss_of_isLoheTensorSol`, `mum_noncommuting_qss_witness`.

## Source correspondence

- `Eq. (5.6)`, `Eq. (5.7)` (`main.tex` ll. 1241–1256):
  `mumRhs`, `IsMUMSol`, `mumLiftFreqTensor`.
- Repaired `Prop 5.2` (`main.tex` ll. 1258–1276):
  `isLoheTensorSol_tensorProdMatrices_of_isMUMSol`, `isQuadraticallySeparable_of_isMUMSol`,
  `exists_isMUMSol_tensorProdMatrices_of_isLoheTensorSol`,
  `exists_isMUMSol_qss_of_isLoheTensorSol`.

## Formalization Notes

- `Prop 5.2` claims `T_i = U_i^1 ⊗ ... ⊗ U_i^m` (`U_i^p ∈ U(d_p)`) is a `Def 1.1` QSS, failing
  when any `d_p ≥ 2` since `‖U_i^p‖_F = √|d_p| ≠ 1`; repaired via unnormalized unitary tensor
  equivalence (`κ = κ₁ + κ₂`) and normalized QSS equivalence for
  `Ũ_i^p = (√|d_p|)⁻¹ • U_i^p` with rescaled coupling `(∏ p, |d_p|) * (κ₁ + κ₂)`.
-/

public section

namespace Papers.arxiv_2103_17029

open scoped ComplexConjugate InnerProductSpace Kronecker Matrix Matrix.Norms.Frobenius

universe u

/-! ### Private Calculus, Frobenius, and Smoothness Helpers -/

private lemma re_eq_zero_of_star_eq_neg {z : ℂ} (hz : star z = -z) : z.re = 0 := by
  have h : z.re = -z.re := by simpa using congrArg Complex.re hz
  linarith

private lemma hasDerivWithinAt_norm_sq_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun r ↦ ‖f r‖ ^ 2) (2 * (⟪f t, f'⟫_ℂ).re) s t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (HasDerivWithinAt.inner ℂ hf hf)
  have hfun : (Complex.reCLM ∘ fun r ↦ ⟪f r, f r⟫_ℂ) = fun r ↦ ‖f r‖ ^ 2 :=
    funext fun r ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (f r)).symm
  have hderiv : Complex.reCLM (⟪f t, f'⟫_ℂ + ⟪f', f t⟫_ℂ) = 2 * (⟪f t, f'⟫_ℂ).re := by
    simp only [Complex.reCLM_apply, Complex.add_re]
    rw [← inner_conj_symm (f t) f']; simp only [Complex.conj_re]; ring
  rwa [hfun, hderiv] at hre

private lemma continuousOn_sum_univ {X E ι : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] {u : Set X} (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, ContinuousOn (f i) u) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_prod_finset {X 𝕜 ι : Type*} [TopologicalSpace X] [TopologicalSpace 𝕜]
    [CommRing 𝕜] [IsTopologicalRing 𝕜] {u : Set X} (s : Finset ι) (f : ι → X → 𝕜)
    (hf : ∀ i ∈ s, ContinuousOn (f i) u) : ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def frobToPiCLE (α β : Type*) [Fintype α] [Fintype β] :
    Matrix α β ℂ ≃L[ℝ] (α → β → ℂ) :=
  let toL : Matrix α β ℂ →ₗ[ℝ] (α → β → ℂ) :=
    { toFun := fun M a b ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let invL : (α → β → ℂ) →ₗ[ℝ] Matrix α β ℂ :=
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearEquiv := LinearEquiv.ofLinearMap toL invL rfl rfl
    continuous_toFun := AddMonoidHomClass.continuous_of_bound toL 1 fun M ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg M)]; intro a
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg M)]; intro b
      exact Matrix.norm_apply_le_frobenius_norm M a b
    continuous_invFun := AddMonoidHomClass.continuous_of_bound invL
        (Real.sqrt (Fintype.card α * Fintype.card β : ℝ)) fun f ↦ by
      have hsq :
          ‖invL f‖ ^ 2 ≤ (Real.sqrt (Fintype.card α * Fintype.card β : ℝ) * ‖f‖) ^ 2 := by
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
          mul_pow, Real.sq_sqrt (by positivity)]
        simp only [Real.rpow_two]
        calc ∑ a : α, ∑ b : β, ‖invL f a b‖ ^ 2
            ≤ ∑ _a : α, ∑ _b : β, ‖f‖ ^ 2 :=
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
                pow_le_pow_left₀ (norm_nonneg _)
                  ((norm_le_pi_norm (f a) b).trans (norm_le_pi_norm f a)) 2
          _ = (Fintype.card α * Fintype.card β : ℝ) * ‖f‖ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      exact le_of_sq_le_sq hsq (by positivity) }

private noncomputable def matrixConjTransposeCLM (α β : Type*) [Fintype α] [Fintype β] :
    Matrix α β ℂ →L[ℝ] Matrix β α ℂ :=
  (frobToPiCLE β α).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun b ↦ ContinuousLinearMap.pi fun a ↦
      Complex.conjCLE.toContinuousLinearMap.comp
        ((ContinuousLinearMap.proj (R := ℝ) b).comp
          ((ContinuousLinearMap.proj (R := ℝ) a).comp (frobToPiCLE α β).toContinuousLinearMap)))

private lemma isCompact_closed_matrix_pi {N m : ℕ} {d₁ d₂ : Fin m → Type u}
    (e : (Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) ≃ₜ
      (Fin N → (p : Fin m) → d₁ p → d₂ p → ℂ))
    {S : Set (Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ)}
    (he : ∀ U j p a b, e U j p a b = U j p a b) (hS : IsClosed S) (R : ℝ)
    (hbd : ∀ U ∈ S, ∀ j p a b, ‖U j p a b‖ ≤ R) : IsCompact S := by
  let B : Set (Fin N → (p : Fin m) → d₁ p → d₂ p → ℂ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
      Metric.closedBall (0 : ℂ) R
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) R
  have hsub : e '' S ⊆ B := by
    rintro y ⟨U, hU, rfl⟩ j _ p _ a _ b _; rw [Metric.mem_closedBall, dist_zero_right, he]
    exact hbd U hU j p a b
  exact (e.isCompact_image).mp (hB.of_isClosed_subset ((e.isClosed_image).mpr hS) hsub)

private lemma contDiff_matrix_of_coord {E α β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] [Fintype β] {F : E → Matrix α β ℂ}
    (hF : ∀ a b, ContDiff ℝ 1 (fun x ↦ F x a b)) : ContDiff ℝ 1 F :=
  (frobToPiCLE α β).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi' fun a ↦ contDiff_pi' fun b ↦ hF a b)

private lemma contDiff_matrix_mul_coord {E α β γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype β] {F : E → Matrix α β ℂ} {G : E → Matrix β γ ℂ}
    (hF : ∀ x y, ContDiff ℝ 1 (fun e ↦ F e x y)) (hG : ∀ y z, ContDiff ℝ 1 (fun e ↦ G e y z))
    (x : α) (z : γ) : ContDiff ℝ 1 (fun e ↦ (F e * G e) x z) := by
  simp only [Matrix.mul_apply]; exact ContDiff.sum fun y _ ↦ (hF x y).mul (hG y z)

private lemma contDiff_prod_finset {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) :
    ContDiff ℝ 1 (fun e ↦ ∏ i ∈ s, f i e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_matrix_prod_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {d₁ d₂ : Fin m → Type u} [∀ p, Fintype (d₁ p)] [∀ p, Fintype (d₂ p)]
    (U V : E → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ)
    (hU : ∀ q a b, ContDiff ℝ 1 (fun e ↦ U e q a b))
    (hV : ∀ q a b, ContDiff ℝ 1 (fun e ↦ V e q a b)) (p : Fin m) :
    ContDiff ℝ 1 (fun e ↦ ∏ ℓ ∈ Finset.univ.erase p, ⟪U e ℓ, V e ℓ⟫_ℂ) :=
  contDiff_prod_finset (Finset.univ.erase p) (fun ℓ e ↦ ⟪U e ℓ, V e ℓ⟫_ℂ) fun ℓ _ ↦ by
    simp_rw [Matrix.frobenius_inner_eq_sum_conj_mul]
    exact ContDiff.sum fun c _ ↦ ContDiff.sum fun d _ ↦
      ((Complex.conjCLE.toContinuousLinearMap.contDiff).comp (hU ℓ c d)).mul (hV ℓ c d)

private lemma contDiff_pi_matrix_coord {N m : ℕ} {d₁ d₂ : Fin m → Type u}
    [∀ p, Fintype (d₁ p)] [∀ p, Fintype (d₂ p)] (k : Fin N) (q : Fin m) (c : d₁ q) (d : d₂ q) :
    ContDiff ℝ 1 (fun U : Fin N → (r : Fin m) → Matrix (d₁ r) (d₂ r) ℂ ↦ U k q c d) :=
  ((ContinuousLinearMap.proj (R := ℝ) d).comp ((ContinuousLinearMap.proj (R := ℝ) c).comp
    ((frobToPiCLE (d₁ q) (d₂ q)).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun r ↦ Matrix (d₁ r) (d₂ r) ℂ) q).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin N ↦ (r : Fin m) → Matrix (d₁ r) (d₂ r) ℂ) k))))).contDiff

/-! ### 1. Lifted Rank-4 / Rank-`4m` Frequencies for MUM -/

section MultipleUnitaryMatrixModel
variable {N m : ℕ} {d : Fin m → Type u}

section MUMRank4Def
variable [∀ p, DecidableEq (d p)]

/-- Rank-4 Kronecker embedding `(-i H j p) ⊗ₖ 1` of Hermitian frequency `H j p`. -/
def mumRank4 (H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ) (j : Fin N) (p : Fin m) :
    Matrix (d p × d p) (d p × d p) ℂ := ((-Complex.I) • H j p) ⊗ₖ (1 : Matrix (d p) (d p) ℂ)

theorem mumRank4_apply (H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ)
    (j : Fin N) (p : Fin m) (a₁ b₁ a₂ b₂ : d p) :
    mumRank4 H j p (a₁, b₁) (a₂, b₂) = (-Complex.I * H j p a₁ a₂) * (if b₁ = b₂ then 1 else 0) := by
  simp [mumRank4, Matrix.one_apply]

/-- Skew-Hermiticity `(mumRank4 H j p)ᴴ = -mumRank4 H j p` when `(H j p)ᴴ = H j p`. -/
theorem conjTranspose_mumRank4 {H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ}
    {j : Fin N} {p : Fin m} (hH : (H j p)ᴴ = H j p) : (mumRank4 H j p)ᴴ = -mumRank4 H j p := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hHe : star (H j p a₂ a₁) = H j p a₁ a₂ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH a₁) a₂
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, mumRank4_apply, star_mul, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg, hHe]
  by_cases h : b₁ = b₂ <;> simp [h, eq_comm, mul_comm]

/-- Lifted rank-`4m` frequency tensor for the MUM model constructed from Hermitian matrices `H`. -/
def mumLiftFreqTensor (H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ) (j : Fin N) :
    Matrix ((r : Fin (2 * m)) → mmDim d d r) ((r : Fin (2 * m)) → mmDim d d r) ℂ :=
  mmLiftFreqTensor (mumRank4 H) j

theorem mumLiftFreqTensor_apply
    (H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ) (j : Fin N)
    (α β : (r : Fin (2 * m)) → mmDim d d r) :
    mumLiftFreqTensor H j α β = ∑ k : Fin m, (-Complex.I * H j k (mmFst α k) (mmFst β k)) *
      (if mmSnd α k = mmSnd β k then (1 : ℂ) else 0) * ∏ ℓ ∈ Finset.univ.erase k,
        ((if mmFst α ℓ = mmFst β ℓ then (1 : ℂ) else 0) *
          (if mmSnd α ℓ = mmSnd β ℓ then (1 : ℂ) else 0)) := by
  simp [mumLiftFreqTensor, mmLiftFreqTensor_apply, mumRank4_apply]

/-- Skew-Hermiticity of `mumLiftFreqTensor H j` when `∀ j p, (H j p)ᴴ = H j p`. -/
theorem conjTranspose_mumLiftFreqTensor {H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ}
    (hH : ∀ j p, (H j p)ᴴ = H j p) (j : Fin N) :
    (mumLiftFreqTensor H j)ᴴ = -mumLiftFreqTensor H j :=
  conjTranspose_mmLiftFreqTensor (fun i p ↦ conjTranspose_mumRank4 (hH i p)) j

end MUMRank4Def

/-! ### 2. MUM Vector Field, Unitarity Invariance, Global Flow, and Tensor Equivalence -/

section MUMDynamics
variable [∀ p, Fintype (d p)]

/-- Right-hand side of the multiple unitary matrix (MUM) model on `U(d_0) × ... × U(d_{m-1})`
for agent `j`, factor `p`. -/
noncomputable def mumRhs (H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ) (κ : ℝ)
    (U : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ) (j : Fin N) (p : Fin m) :
    Matrix (d p) (d p) ℂ :=
  -(Complex.I • (H j p * U j p)) +
    (κ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
      ((∏ ℓ ∈ Finset.univ.erase p, ⟪U j ℓ, U k ℓ⟫_ℂ) • U k p -
        (∏ ℓ ∈ Finset.univ.erase p, ⟪U k ℓ, U j ℓ⟫_ℂ) • (U j p * (U k p)ᴴ * U j p)))

theorem mumRhs_apply (H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ) (κ : ℝ)
    (U : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ) (j : Fin N) (p : Fin m) (a b : d p) :
    mumRhs H κ U j p a b = -(Complex.I * (H j p * U j p) a b) +
      (κ : ℂ) * ((N : ℂ)⁻¹ * ∑ k : Fin N,
        ((∏ ℓ ∈ Finset.univ.erase p, ⟪U j ℓ, U k ℓ⟫_ℂ) * U k p a b -
          (∏ ℓ ∈ Finset.univ.erase p, ⟪U k ℓ, U j ℓ⟫_ℂ) * (U j p * (U k p)ᴴ * U j p) a b)) := by
  simp [mumRhs, Matrix.sum_apply]

/-- Smoothness (`ContDiff ℝ 1`) of the MUM vector field `mumRhs`. -/
theorem contDiff_mumRhs (H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ) (κ : ℝ) :
    ContDiff ℝ 1 (mumRhs H κ) := by
  refine contDiff_pi' fun j ↦ contDiff_pi' fun p ↦ contDiff_matrix_of_coord fun a b ↦ ?_
  have hcoord : ∀ k q c e, ContDiff ℝ 1
      (fun U : Fin N → (r : Fin m) → Matrix (d r) (d r) ℂ ↦ U k q c e) :=
    contDiff_pi_matrix_coord
  have hstar : ∀ k q c e, ContDiff ℝ 1
      (fun U : Fin N → (r : Fin m) → Matrix (d r) (d r) ℂ ↦ (U k q)ᴴ c e) :=
    fun k q c e ↦ Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hcoord k q e c)
  have hprod : ∀ a₁ a₂, ContDiff ℝ 1
      (fun U : Fin N → (r : Fin m) → Matrix (d r) (d r) ℂ ↦
        ∏ ℓ ∈ Finset.univ.erase p, ⟪U a₁ ℓ, U a₂ ℓ⟫_ℂ) := fun a₁ a₂ ↦
    contDiff_matrix_prod_inner (fun U : Fin N → (r : Fin m) → Matrix (d r) (d r) ℂ ↦ U a₁)
      (fun U ↦ U a₂) (hcoord a₁) (hcoord a₂) p
  simp_rw [mumRhs_apply]
  have hL : ContDiff ℝ 1
      (fun U : Fin N → (r : Fin m) → Matrix (d r) (d r) ℂ ↦
        -(Complex.I * (H j p * U j p) a b)) :=
    ((contDiff_const (c := Complex.I)).mul
      (contDiff_matrix_mul_coord (F := fun _ ↦ H j p) (fun _ _ ↦ contDiff_const)
        (hcoord j p) a b)).neg
  have hR : ContDiff ℝ 1
      (fun U : Fin N → (r : Fin m) → Matrix (d r) (d r) ℂ ↦
        (κ : ℂ) * ((N : ℂ)⁻¹ * ∑ k : Fin N,
          ((∏ ℓ ∈ Finset.univ.erase p, ⟪U j ℓ, U k ℓ⟫_ℂ) * U k p a b -
            (∏ ℓ ∈ Finset.univ.erase p, ⟪U k ℓ, U j ℓ⟫_ℂ) *
              (U j p * (U k p)ᴴ * U j p) a b))) :=
    (contDiff_const.mul (contDiff_const.mul (ContDiff.sum fun k _ ↦
      ((hprod j k).mul (hcoord k p a b)).sub ((hprod k j).mul
        (contDiff_matrix_mul_coord (contDiff_matrix_mul_coord (hcoord j p) (hstar k p))
          (hcoord j p) a b)))))
  exact hL.add hR

/-- Forward uniqueness on `Set.Ici 0` for the MUM model. -/
theorem eqOn_Ici_of_hasDerivWithinAt_mumRhs
    {H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} {κ : ℝ}
    {U₁ U₂ : ℝ → Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ}
    (h₁ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U₁ (mumRhs H κ (U₁ t)) (Set.Ici 0) t)
    (h₂ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U₂ (mumRhs H κ (U₂ t)) (Set.Ici 0) t)
    (h0 : U₁ 0 = U₂ 0) : Set.EqOn U₁ U₂ (Set.Ici 0) :=
  ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ (contDiff_mumRhs H κ).contDiffOn
    (fun t ht ↦ ⟨Set.mem_univ _, h₁ t ht⟩) (fun t ht ↦ ⟨Set.mem_univ _, h₂ t ht⟩) h0

section MUMUnitary
variable [∀ p, DecidableEq (d p)]

/-- Forward solution predicate on `[0, ∞)` for the MUM model with Hermitian natural
frequencies `(H j p)ᴴ = H j p` and unitary initial data `U 0 j p ∈ Matrix.unitaryGroup (d p) ℂ`. -/
def IsMUMSol (H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ) (κ : ℝ)
    (U : ℝ → Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ) : Prop :=
  (∀ j p, (H j p)ᴴ = H j p) ∧ (∀ j p, U 0 j p ∈ Matrix.unitaryGroup (d p) ℂ) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U (mumRhs H κ (U t)) (Set.Ici 0) t

theorem isMUMSol_iff (H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ) (κ : ℝ)
    (U : ℝ → Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ) :
    IsMUMSol H κ U ↔ (∀ j p, (H j p)ᴴ = H j p) ∧
      (∀ j p, U 0 j p ∈ Matrix.unitaryGroup (d p) ℂ) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U (mumRhs H κ (U t)) (Set.Ici 0) t := Iff.rfl

/-- Contraction of `mumRank4 H j p` against a matrix `X` gives `-i * (H j p * X)`. -/
theorem applyRank4_mumRank4 (H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ)
    (j : Fin N) (p : Fin m) (X : Matrix (d p) (d p) ℂ) :
    applyRank4 (mumRank4 H) j p X = -(Complex.I • (H j p * X)) := by
  ext a b
  simp only [applyRank4_apply, mumRank4_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [ite_mul, Finset.sum_ite_eq, Finset.mem_univ]; ring

private lemma hasDerivWithinAt_sq_matrix_mul {n : Type*} [Fintype n]
    {F : ℝ → Matrix n n ℂ} {F' : Matrix n n ℂ} {G : ℝ → Matrix n n ℂ} {G' : Matrix n n ℂ}
    {s : Set ℝ} {t : ℝ} (hF : HasDerivWithinAt F F' s t) (hG : HasDerivWithinAt G G' s t) :
    HasDerivWithinAt (fun r ↦ F r * G r) (F' * G t + F t * G') s t := by
  have hFc : ∀ a b, HasDerivWithinAt (fun r ↦ F r a b) (F' a b) s t := fun a b ↦
    ((ContinuousLinearMap.proj (R := ℝ) b).comp ((ContinuousLinearMap.proj (R := ℝ) a).comp
      (frobToPiCLE n n).toContinuousLinearMap)).hasFDerivAt.comp_hasDerivWithinAt t hF
  have hGc : ∀ b c, HasDerivWithinAt (fun r ↦ G r b c) (G' b c) s t := fun b c ↦
    ((ContinuousLinearMap.proj (R := ℝ) c).comp ((ContinuousLinearMap.proj (R := ℝ) b).comp
      (frobToPiCLE n n).toContinuousLinearMap)).hasFDerivAt.comp_hasDerivWithinAt t hG
  have hprod : HasDerivWithinAt (fun r a c ↦ (F r * G r) a c) (fun a c ↦ (F' * G t + F t * G') a c)
      s t := by
    rw [hasDerivWithinAt_pi]; intro a; rw [hasDerivWithinAt_pi]; intro c
    simp only [Matrix.mul_apply, Matrix.add_apply]
    simpa [Finset.sum_add_distrib] using
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun b _ ↦ (hFc a b).mul (hGc b c)
  exact (frobToPiCLE n n).symm.hasFDerivAt.comp_hasDerivWithinAt t hprod

private lemma hasDerivWithinAt_sq_matrix_conjTranspose {n : Type*} [Finite n]
    {F : ℝ → Matrix n n ℂ} {F' : Matrix n n ℂ} {s : Set ℝ} {t : ℝ}
    (hF : HasDerivWithinAt F F' s t) : HasDerivWithinAt (fun r ↦ (F r)ᴴ) F'ᴴ s t :=
  have := Fintype.ofFinite n
  (matrixConjTransposeCLM n n).hasFDerivAt.comp_hasDerivWithinAt t hF

private lemma neg_re_inner_mul_le {α : Type*} [Fintype α] (E A : Matrix α α ℂ) :
    -(⟪E, A * E⟫_ℂ).re ≤ ‖A‖ * ‖E‖ ^ 2 :=
  ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)).trans_eq
      (by ring)))

private lemma neg_re_inner_mul_right_le {α : Type*} [Fintype α] (E A : Matrix α α ℂ) :
    -(⟪E, E * A⟫_ℂ).re ≤ ‖A‖ * ‖E‖ ^ 2 :=
  ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)).trans_eq
      (by ring)))

private lemma re_skew_mul_left_eq_zero {α : Type*} [Fintype α] {M : Matrix α α ℂ}
    (hM : Mᴴ = -M) (E : Matrix α α ℂ) : (⟪E, M * E⟫_ℂ).re = 0 :=
  re_eq_zero_of_star_eq_neg (by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← Matrix.trace_conjTranspose]
    have hconj : (Eᴴ * (M * E))ᴴ = -(Eᴴ * (M * E)) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    rw [hconj, Matrix.trace_neg])

private lemma re_skew_mul_right_eq_zero {α : Type*} [Fintype α] {M : Matrix α α ℂ}
    (hM : Mᴴ = -M) (E : Matrix α α ℂ) : (⟪E, E * M⟫_ℂ).re = 0 :=
  re_eq_zero_of_star_eq_neg (by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← Matrix.trace_conjTranspose]
    have hconj : (Eᴴ * (E * M))ᴴ = Mᴴ * (Eᴴ * E) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hconj, hM, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm, Matrix.mul_assoc])

/-- Unitarity conservation on `Set.Ico 0 T`: any forward solution `U` to the MUM ODE starting
in `Matrix.unitaryGroup` stays in `Matrix.unitaryGroup` on `[0, T)`. -/
theorem mem_unitaryGroup_on_Ico_of_hasDerivWithinAt_mumRhs
    {H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} (hH : ∀ j p, (H j p)ᴴ = H j p) {κ : ℝ}
    {U : ℝ → Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} {T : ℝ}
    (hU₀ : ∀ j p, U 0 j p ∈ Matrix.unitaryGroup (d p) ℂ)
    (hU : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt U (mumRhs H κ (U t)) (Set.Ici 0) t)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (j : Fin N) (p : Fin m) :
    U t j p ∈ Matrix.unitaryGroup (d p) ℂ := by
  let E : ℝ → Matrix (d p) (d p) ℂ := fun r ↦ 1 - U r j p * (U r j p)ᴴ
  let W : ℝ → Matrix (d p) (d p) ℂ := fun r ↦ (κ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
    (∏ ℓ ∈ Finset.univ.erase p, ⟪U r j ℓ, U r k ℓ⟫_ℂ) • (U r k p * (U r j p)ᴴ))
  let M : Matrix (d p) (d p) ℂ := -Complex.I • H j p
  have hM : Mᴴ = -M := by simp [M, Matrix.conjTranspose_smul, hH j p]
  let E' : ℝ → Matrix (d p) (d p) ℂ := fun r ↦ M * E r - E r * M - E r * W r - (W r)ᴴ * E r
  have hU_cont : ContinuousOn U (Set.Ico 0 T) := fun r hr ↦
    (hU r hr).continuousWithinAt.mono Set.Ico_subset_Ici_self
  have hE_deriv : ∀ r ∈ Set.Ico 0 t, HasDerivWithinAt E (E' r) (Set.Ici r) r := by
    intro r hr
    have hrT : r ∈ Set.Ico 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    have hdU : HasDerivWithinAt (fun s ↦ U s j p) (mumRhs H κ (U r) j p) (Set.Ici r) r :=
      (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hU r hrT) j) p).mono
        (Set.Ici_subset_Ici.mpr hr.1)
    refine ((hasDerivWithinAt_const r (Set.Ici r) (1 : Matrix (d p) (d p) ℂ)).sub
      (hasDerivWithinAt_sq_matrix_mul hdU
        (hasDerivWithinAt_sq_matrix_conjTranspose hdU))).congr_deriv ?_
    let X : Matrix (d p) (d p) ℂ := U r j p
    let C : Matrix (d p) (d p) ℂ := (κ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
      ((∏ ℓ ∈ Finset.univ.erase p, ⟪U r j ℓ, U r k ℓ⟫_ℂ) • U r k p -
        (∏ ℓ ∈ Finset.univ.erase p, ⟪U r k ℓ, U r j ℓ⟫_ℂ) • (X * (U r k p)ᴴ * X)))
    have hpc : ∀ a b, (starRingEnd ℂ) (∏ ℓ ∈ Finset.univ.erase p, ⟪U r a ℓ, U r b ℓ⟫_ℂ) =
        ∏ ℓ ∈ Finset.univ.erase p, ⟪U r b ℓ, U r a ℓ⟫_ℂ := fun a b ↦ by
      rw [map_prod]; exact Finset.prod_congr rfl fun ℓ _ ↦ inner_conj_symm _ _
    have hC_conj : Cᴴ = (κ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
        ((∏ ℓ ∈ Finset.univ.erase p, ⟪U r k ℓ, U r j ℓ⟫_ℂ) • (U r k p)ᴴ -
          (∏ ℓ ∈ Finset.univ.erase p, ⟪U r j ℓ, U r k ℓ⟫_ℂ) • (Xᴴ * U r k p * Xᴴ))) := by
      simp only [C, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
        Complex.conj_ofReal, map_inv₀, Complex.conj_natCast]
      congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [hpc j k, hpc k j, Matrix.mul_assoc]
    have hW_conj : (W r)ᴴ = (κ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
        (∏ ℓ ∈ Finset.univ.erase p, ⟪U r k ℓ, U r j ℓ⟫_ℂ) • (X * (U r k p)ᴴ)) := by
      simp only [W, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, map_inv₀,
        Complex.conj_natCast]
      congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [hpc j k]
    have hCX : C * Xᴴ = W r - (W r)ᴴ * (X * Xᴴ) := by
      simp only [C, W, hW_conj, Matrix.smul_mul, Matrix.sum_mul, Matrix.sub_mul,
        smul_sub, Finset.sum_sub_distrib, Matrix.mul_assoc]; rfl
    have hXC : X * Cᴴ = (W r)ᴴ - (X * Xᴴ) * W r := by
      simp only [hC_conj, hW_conj, W, Matrix.mul_smul, Matrix.mul_sum, Matrix.mul_sub,
        smul_sub, Finset.sum_sub_distrib, Matrix.mul_assoc]; rfl
    have hmum_eq : mumRhs H κ (U r) j p = M * X + C := by simp [mumRhs, M, C, X]
    change 0 - ((mumRhs H κ (U r) j p) * Xᴴ + X * (mumRhs H κ (U r) j p)ᴴ) = E' r
    rw [hmum_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc, hCX, hXC, hM]; simp only [E', E, X]; noncomm_ring
  have hUc : ContinuousOn U (Set.Icc 0 t) := hU_cont.mono fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
  have hUq : ∀ k q, ContinuousOn (fun r ↦ U r k q) (Set.Icc 0 t) := fun k q ↦
    (continuousOn_pi.mp (continuousOn_pi.mp hUc k)) q
  have hW_cont : ContinuousOn W (Set.Icc 0 t) :=
    ((continuousOn_sum_univ Finset.univ
      (fun k r ↦ (∏ ℓ ∈ Finset.univ.erase p, ⟪U r j ℓ, U r k ℓ⟫_ℂ) • (U r k p * (U r j p)ᴴ))
      fun k _ ↦ (continuousOn_prod_finset (𝕜 := ℂ) _ _ fun ℓ _ ↦
          (hUq j ℓ).inner (hUq k ℓ)).smul ((hUq k p).mul
          ((matrixConjTransposeCLM (d p) (d p)).continuous.continuousOn.comp
            (hUq j p) (Set.mapsTo_univ _ _)))).const_smul ((N : ℂ)⁻¹)).const_smul (κ : ℂ)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hW_cont
  let C : ℝ := 4 * max C₀ 0
  have hE_cont : ContinuousOn (fun r ↦ ‖E r‖ ^ 2) (Set.Icc 0 t) :=
    (continuousOn_const.sub ((hUq j p).mul
      ((matrixConjTransposeCLM (d p) (d p)).continuous.continuousOn.comp
        (hUq j p) (Set.mapsTo_univ _ _)))).norm.pow 2
  have hE_le : ∀ r ∈ Set.Ico 0 t, 2 * (⟪E r, E' r⟫_ℂ).re ≤ -(-C) * ‖E r‖ ^ 2 := fun r hr ↦ by
    have hsplit : (⟪E r, E' r⟫_ℂ).re = (⟪E r, M * E r⟫_ℂ).re - (⟪E r, E r * M⟫_ℂ).re -
        (⟪E r, E r * W r⟫_ℂ).re - (⟪E r, (W r)ᴴ * E r⟫_ℂ).re := by
      simp only [E', inner_sub_right, Complex.sub_re]
    have hW1 := neg_re_inner_mul_right_le (E r) (W r)
    have hW2 : -(⟪E r, (W r)ᴴ * E r⟫_ℂ).re ≤ ‖W r‖ * ‖E r‖ ^ 2 := by
      simpa [Matrix.frobenius_norm_conjTranspose] using neg_re_inner_mul_le (E r) (W r)ᴴ
    have hCbd : 4 * ‖W r‖ ≤ C := mul_le_mul_of_nonneg_left
      ((hC₀ r (Set.Ico_subset_Icc_self hr)).trans (le_max_left _ _)) (by norm_num)
    have hsq_nn : 0 ≤ ‖E r‖ ^ 2 := sq_nonneg _
    rw [hsplit, re_skew_mul_left_eq_zero hM, re_skew_mul_right_eq_zero hM, sub_zero, zero_sub]
    nlinarith
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hE_cont
    (fun r hr ↦ hasDerivWithinAt_norm_sq_complex (hE_deriv r hr)) hE_le ⟨ht.1, le_rfl⟩
  have hE0 : ‖E 0‖ ^ 2 = 0 := by
    have hunit : U 0 j p * (U 0 j p)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU₀ j p)
    simp [E, hunit]
  rw [hE0, zero_mul] at hgron
  have hEt_zero : E t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hgron (sq_nonneg _)))
  exact Matrix.mem_unitaryGroup_iff.mpr
    (by simpa [Matrix.star_eq_conjTranspose] using (sub_eq_zero.mp hEt_zero).symm)

/-- Unitarity conservation along any global forward MUM solution `IsMUMSol H κ U`. -/
theorem mem_unitaryGroup_of_isMUMSol {H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} {κ : ℝ}
    {U : ℝ → Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} (hU : IsMUMSol H κ U)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (j : Fin N) (p : Fin m) :
    U t j p ∈ Matrix.unitaryGroup (d p) ℂ :=
  mem_unitaryGroup_on_Ico_of_hasDerivWithinAt_mumRhs hU.1
    hU.2.1 (fun s hs ↦ hU.2.2 s hs.1) ⟨ht, lt_add_one t⟩ j p

private lemma norm_unitary_eq_sqrt_card {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A ∈ Matrix.unitaryGroup n ℂ) :
    ‖A‖ = Real.sqrt (Fintype.card n : ℝ) := by
  have h1 : ‖A‖ = ‖(⟨A, hA⟩ : Matrix.unitaryGroup n ℂ) * (1 : Matrix n n ℂ)‖ := by simp
  rw [h1, Matrix.frobenius_norm_unitary_mul, Matrix.frobenius_norm_one]

/-- Global forward existence and uniqueness on `[0, ∞)` for the MUM model inside the compact
unitary product manifold. -/
theorem existsUnique_isMUMSol {H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ}
    (hH : ∀ j p, (H j p)ᴴ = H j p) (κ : ℝ)
    {U₀ : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ}
    (hU₀ : ∀ j p, U₀ j p ∈ Matrix.unitaryGroup (d p) ℂ) :
    ∃ U : ℝ → Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ,
      U 0 = U₀ ∧ IsMUMSol H κ U ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt U (mumRhs H κ (U t)) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ j p, U t j p ∈ Matrix.unitaryGroup (d p) ℂ) ∧
      ∀ V : ℝ → Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ,
        V 0 = U₀ → IsMUMSol H κ V → Set.EqOn V U (Set.Ici 0) := by
  let E := Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ
  let K : Set E := {U | ∀ j p, U j p ∈ Matrix.unitaryGroup (d p) ℂ}
  have hK_closed : IsClosed K := by
    rw [show K = ⋂ (j : Fin N) (p : Fin m), {U : E | U j p * (U j p)ᴴ = 1} from by
      ext U; simp [K, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun p ↦ isClosed_singleton.preimage ?_
    have hUjp : Continuous (fun U : E ↦ U j p) := (continuous_apply p).comp (continuous_apply j)
    exact hUjp.mul ((matrixConjTransposeCLM (d p) (d p)).continuous.comp hUjp)
  let R : ℝ := Real.sqrt ((Finset.univ.sup (fun p : Fin m ↦ Fintype.card (d p)) : ℕ) : ℝ)
  let e : E ≃ₜ (Fin N → (p : Fin m) → d p → d p → ℂ) :=
    Homeomorph.piCongrRight fun _ ↦ Homeomorph.piCongrRight fun p ↦
      (frobToPiCLE (d p) (d p)).toHomeomorph
  have hK_compact : IsCompact K := isCompact_closed_matrix_pi e (fun _ _ _ _ _ ↦ rfl) hK_closed R
    fun U hU j p a b ↦ ((Matrix.norm_apply_le_frobenius_norm _ a b).trans_eq
      (norm_unitary_eq_sqrt_card (hU j p))).trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr
        (Finset.le_sup (f := fun q : Fin m ↦ Fintype.card (d q)) (Finset.mem_univ p))))
  have htrap : ∀ (T : ℝ) (V : ℝ → E), 0 < T → V 0 = U₀ →
      (∀ t ∈ Set.Ico 0 T, V t ∈ (Set.univ : Set E) ∧
        HasDerivWithinAt V (mumRhs H κ (V t)) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ico 0 T, V t ∈ K := fun T V _ hV0 hV t ht j p ↦
    mem_unitaryGroup_on_Ico_of_hasDerivWithinAt_mumRhs hH
      (fun j' p' ↦ hV0 ▸ hU₀ j' p') (fun s hs ↦ (hV s hs).2) ht j p
  obtain ⟨U, hU_init, hU_sol, hU_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
      (contDiff_mumRhs H κ).contDiffOn (Set.mem_univ U₀) hK_compact (fun _ _ ↦ Set.mem_univ _) htrap
  have hsol : IsMUMSol H κ U :=
    ⟨hH, fun j p ↦ hU_init ▸ hU₀ j p, fun t ht ↦ (hU_sol t ht).2.2.hasDerivWithinAt⟩
  refine ⟨U, hU_init, hsol, fun t ht ↦ (hU_sol t ht).2.2,
    fun t ht j p ↦ mem_unitaryGroup_of_isMUMSol hsol ht j p,
    fun V hV0 hV ↦ hU_uniq V hV0 fun t ht ↦ ⟨Set.mem_univ _, hV.2.2 t ht⟩⟩

/-- On unitary tuples `U j p ∈ U(d p)`, `mumRhs H (κ₁ + κ₂)` equals `mmRhs (mumRank4 H) κ₁ κ₂`. -/
theorem mumRhs_eq_mmRhs_of_mem_unitaryGroup
    (H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ) (κ₁ κ₂ : ℝ)
    {U : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ}
    (hU : ∀ j p, U j p ∈ Matrix.unitaryGroup (d p) ℂ) :
    mumRhs H (κ₁ + κ₂) U = mmRhs (mumRank4 H) κ₁ κ₂ U := by
  ext j p a b
  have hterm₁ : ∀ k : Fin N, U k p * (U j p)ᴴ * U j p = U k p := fun k ↦ by
    have h1 : (U j p)ᴴ * U j p = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU j p)
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have hterm₂ : ∀ k : Fin N, U j p * (U j p)ᴴ * U k p = U k p := fun k ↦ by
    have h2 : U j p * (U j p)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU j p)
    rw [h2, Matrix.one_mul]
  have hrhs_eq : mumRhs H (κ₁ + κ₂) U j p = mmRhs (mumRank4 H) κ₁ κ₂ U j p := by
    simp only [mumRhs, mmRhs_def, applyRank4_mumRank4, hterm₁, hterm₂]
    rw [Complex.ofReal_add, add_smul, add_assoc]
  rw [hrhs_eq]

private lemma isMMSol_of_isMUMSol {H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} {κ₁ κ₂ : ℝ}
    {U : ℝ → Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} (hU : IsMUMSol H (κ₁ + κ₂) U) :
    IsMMSol (mumRank4 H) κ₁ κ₂ U := by
  rw [isMMSol_iff]; refine ⟨fun j p ↦ conjTranspose_mumRank4 (hU.1 j p), fun t ht ↦ ?_⟩
  have hmem : ∀ j p, U t j p ∈ Matrix.unitaryGroup (d p) ℂ :=
    fun j p ↦ mem_unitaryGroup_of_isMUMSol hU ht j p
  rw [← mumRhs_eq_mmRhs_of_mem_unitaryGroup H κ₁ κ₂ hmem]; exact hU.2.2 t ht

private lemma norm_inv_sqrt_card_smul_eq_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A ∈ Matrix.unitaryGroup n ℂ) :
    ‖(Real.sqrt (Fintype.card n : ℝ))⁻¹ • A‖ = 1 := by
  have hpos : 0 < Real.sqrt (Fintype.card n : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), norm_unitary_eq_sqrt_card hA,
    inv_mul_cancel₀ hpos.ne']

private lemma isMMSol_rescaled_of_isMUMSol [∀ p, Nonempty (d p)]
    {H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} {κ₁ κ₂ : ℝ}
    {U : ℝ → Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} (hU : IsMUMSol H (κ₁ + κ₂) U) :
    let D : ℝ := ∏ p : Fin m, (Fintype.card (d p) : ℝ)
    IsMMSol (mumRank4 H) (D * κ₁) (D * κ₂)
      (fun t i p ↦ (Real.sqrt (Fintype.card (d p) : ℝ))⁻¹ • U t i p) := by
  intro D
  let c : (p : Fin m) → ℝ := fun p ↦ (Real.sqrt (Fintype.card (d p) : ℝ))⁻¹
  let Utilde : ℝ → Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ := fun t i p ↦ c p • U t i p
  have hc_sq : ∀ p, (c p : ℂ) ^ 2 = ((Fintype.card (d p) : ℝ)⁻¹ : ℂ) := fun p ↦ by
    have h : c p ^ 2 = (Fintype.card (d p) : ℝ)⁻¹ := by
      simp only [c, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast h
  have hD_prod : ∀ p : Fin m, (D : ℂ) * ((∏ ℓ ∈ Finset.univ.erase p, (c ℓ : ℂ) ^ 2) *
      (c p : ℂ) ^ 2) = 1 := fun p ↦ by
    simp_rw [hc_sq]
    have hR : D * ((∏ ℓ ∈ Finset.univ.erase p, (Fintype.card (d ℓ) : ℝ)⁻¹) *
        (Fintype.card (d p) : ℝ)⁻¹) = 1 := by
      dsimp only [D]
      rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ (Fintype.card (d ℓ) : ℝ))
        (Finset.mem_univ p), Finset.prod_inv_distrib]
      have h1 : (Fintype.card (d p) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have h2 : (∏ ℓ ∈ Finset.univ.erase p, (Fintype.card (d ℓ) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [h1, h2]
    exact_mod_cast hR
  have hinner_scale : ∀ t j k ℓ,
      ⟪Utilde t j ℓ, Utilde t k ℓ⟫_ℂ = (c ℓ : ℂ) ^ 2 * ⟪U t j ℓ, U t k ℓ⟫_ℂ := fun t j k ℓ ↦ by
    simp only [Utilde, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← Complex.coe_smul,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  have hU_mm := (isMMSol_iff _ _ _ U).mp (isMMSol_of_isMUMSol hU)
  rw [isMMSol_iff]; refine ⟨hU_mm.1, fun t ht ↦ ?_⟩
  refine hasDerivWithinAt_pi.mpr fun j ↦ hasDerivWithinAt_pi.mpr fun p ↦ ?_
  have hdjp := (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hU_mm.2 t ht) j) p).const_smul
    (c p)
  refine hdjp.congr_deriv ?_
  let s := (∏ ℓ ∈ Finset.univ.erase p, (c ℓ : ℂ) ^ 2) * (c p : ℂ) ^ 2
  have hterm : ∀ (κ : ℝ) (f : Fin N → Matrix (d p) (d p) ℂ),
      ((D * κ : ℝ) : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N, (s * (c p : ℂ)) • f k) =
      (c p : ℂ) • ((κ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N, f k)) := fun κ f ↦ by
    rw [← Finset.smul_sum, smul_smul, smul_smul, smul_smul, smul_smul]; congr 1
    calc ((D * κ : ℝ) : ℂ) * (N : ℂ)⁻¹ * (s * (c p : ℂ))
        = ((D : ℂ) * s) * ((c p : ℂ) * (κ : ℂ) * (N : ℂ)⁻¹) := by rw [Complex.ofReal_mul]; ring
      _ = (c p : ℂ) * (κ : ℂ) * (N : ℂ)⁻¹ := by rw [hD_prod p, one_mul]
  have hscale_m : ∀ (A B C : Matrix (d p) (d p) ℂ),
      (c p • A) * (c p • B)ᴴ * (c p • C) =
        ((c p : ℂ) * (c p : ℂ) ^ 2) • (A * Bᴴ * C) := fun A B C ↦ by
    simp only [Matrix.conjTranspose_smul, ← Complex.coe_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  have hprod_scale : ∀ a₁ a₂, (∏ ℓ ∈ Finset.univ.erase p, ⟪Utilde t a₁ ℓ, Utilde t a₂ ℓ⟫_ℂ) =
      (∏ ℓ ∈ Finset.univ.erase p, (c ℓ : ℂ) ^ 2) *
        (∏ ℓ ∈ Finset.univ.erase p, ⟪U t a₁ ℓ, U t a₂ ℓ⟫_ℂ) := fun a₁ a₂ ↦ by
    simp_rw [hinner_scale, Finset.prod_mul_distrib]
  have hrank4 : applyRank4 (mumRank4 H) j p (Utilde t j p) =
      c p • applyRank4 (mumRank4 H) j p (U t j p) := by
    simp only [applyRank4_mumRank4, Utilde, Matrix.mul_smul, smul_neg]; rw [smul_comm]
  have hsum_scale : ∀ (f₁ f₂ : Fin N → Matrix (d p) (d p) ℂ),
      (∑ k : Fin N, ((∏ ℓ ∈ Finset.univ.erase p, ⟪Utilde t j ℓ, Utilde t k ℓ⟫_ℂ) •
            (((c p : ℂ) * (c p : ℂ) ^ 2) • f₁ k) -
          (∏ ℓ ∈ Finset.univ.erase p, ⟪Utilde t k ℓ, Utilde t j ℓ⟫_ℂ) •
            (((c p : ℂ) * (c p : ℂ) ^ 2) • f₂ k))) =
      ∑ k : Fin N, (s * (c p : ℂ)) •
        ((∏ ℓ ∈ Finset.univ.erase p, ⟪U t j ℓ, U t k ℓ⟫_ℂ) • f₁ k -
          (∏ ℓ ∈ Finset.univ.erase p, ⟪U t k ℓ, U t j ℓ⟫_ℂ) • f₂ k) := fun f₁ f₂ ↦
    Finset.sum_congr rfl fun k _ ↦ by
      simp only [hprod_scale, smul_smul, smul_sub]; congr 2 <;> ring
  have hs₁ := hsum_scale (fun k ↦ U t k p * (U t j p)ᴴ * U t j p)
    (fun k ↦ U t j p * (U t k p)ᴴ * U t j p)
  have hs₂ := hsum_scale (fun k ↦ U t j p * (U t j p)ᴴ * U t k p)
    (fun k ↦ U t j p * (U t k p)ᴴ * U t j p)
  change c p • mmRhs (mumRank4 H) κ₁ κ₂ (U t) j p =
    mmRhs (mumRank4 H) (D * κ₁) (D * κ₂) (Utilde t) j p
  symm; simp only [mmRhs_def, hrank4]
  simp_rw [show ∀ t i q, Utilde t i q = c q • U t i q from fun _ _ _ ↦ rfl, hscale_m]
  rw [hs₁, hs₂, hterm, hterm]; simp [smul_add]

/-- Unnormalized unitary tensor equivalence: any MUM solution `U` with coupling `κ₁ + κ₂` stays
in `Matrix.unitaryGroup` and yields a solution `T t i = tensorProdMatrices (U t i)` to the Lohe
tensor ODE with `mumLiftFreqTensor H` and `mmKappa κ₁ κ₂`. -/
theorem isLoheTensorSol_tensorProdMatrices_of_isMUMSol
    {H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} {κ₁ κ₂ : ℝ}
    {U : ℝ → Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} (hU : IsMUMSol H (κ₁ + κ₂) U) :
    IsLoheTensorSol (mumLiftFreqTensor H) (mmKappa κ₁ κ₂) (fun t i ↦ tensorProdMatrices (U t i)) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ i p, U t i p ∈ Matrix.unitaryGroup (d p) ℂ :=
  ⟨isLoheTensorSol_tensorProdMatrices_of_isMMSol (isMMSol_of_isMUMSol hU),
    fun _ ht i p ↦ mem_unitaryGroup_of_isMUMSol hU ht i p⟩

/-- Normalized QSS equivalence: assuming `[∀ p, Nonempty (d p)]`, if `U` solves MUM with
coupling `κ₁ + κ₂`, then `Ũ t i p := (√|d p|)⁻¹ • U t i p` forms a quadratically separable
solution to the Lohe tensor ODE with `mumLiftFreqTensor H` and rescaled coupling
`mmKappa (D * κ₁) (D * κ₂)` where `D = ∏ p, (Fintype.card (d p) : ℝ)`. -/
theorem isQuadraticallySeparable_of_isMUMSol [∀ p, Nonempty (d p)]
    {H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} {κ₁ κ₂ : ℝ}
    {U : ℝ → Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} (hU : IsMUMSol H (κ₁ + κ₂) U) :
    let D : ℝ := ∏ p : Fin m, (Fintype.card (d p) : ℝ)
    let T : ℝ → Fin N → EuclideanSpace ℂ ((r : Fin (2 * m)) → mmDim d d r) :=
      fun t i ↦ tensorProdMatrices (fun p ↦ (Real.sqrt (Fintype.card (d p) : ℝ))⁻¹ • U t i p)
    IsLoheTensorSol (mumLiftFreqTensor H) (mmKappa (D * κ₁) (D * κ₂)) T ∧
      ∀ t ∈ Set.Ici (0 : ℝ), IsQuadraticallySeparable (T t) := by
  intro D T
  refine ⟨isLoheTensorSol_tensorProdMatrices_of_isMMSol (isMMSol_rescaled_of_isMUMSol hU),
    fun t ht ↦ (isQuadraticallySeparable_iff _).mpr
      ⟨fun i p ↦ (Real.sqrt (Fintype.card (d p) : ℝ))⁻¹ • U t i p,
      fun i p ↦ norm_inv_sqrt_card_smul_eq_one (mem_unitaryGroup_of_isMUMSol hU ht i p),
      fun _ ↦ rfl⟩⟩

/-- Unnormalized unitary tensor converse: any solution `T` to the Lohe tensor ODE with
`mumLiftFreqTensor H`, `mmKappa κ₁ κ₂`, and unitary factorized initial data
`T 0 i = tensorProdMatrices (U₀ i)` factors as `T t i = tensorProdMatrices (U t i)` for the
unique MUM solution `U` with coupling `κ₁ + κ₂`. -/
theorem exists_isMUMSol_tensorProdMatrices_of_isLoheTensorSol
    {H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} (hH : ∀ j p, (H j p)ᴴ = H j p) {κ₁ κ₂ : ℝ}
    {T : ℝ → Fin N → EuclideanSpace ℂ ((r : Fin (2 * m)) → mmDim d d r)}
    (hT : IsLoheTensorSol (mumLiftFreqTensor H) (mmKappa κ₁ κ₂) T)
    {U₀ : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ}
    (hU₀ : ∀ i p, U₀ i p ∈ Matrix.unitaryGroup (d p) ℂ)
    (hT₀ : ∀ i, T 0 i = tensorProdMatrices (U₀ i)) :
    ∃ U : ℝ → Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ,
      U 0 = U₀ ∧ IsMUMSol H (κ₁ + κ₂) U ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i p, U t i p ∈ Matrix.unitaryGroup (d p) ℂ) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, T t i = tensorProdMatrices (U t i) := by
  obtain ⟨U, hU_init, hU_sol, _, hU_unit, _⟩ := existsUnique_isMUMSol hH (κ₁ + κ₂) hU₀
  obtain ⟨hT'_sol, _⟩ := isLoheTensorSol_tensorProdMatrices_of_isMUMSol hU_sol
  have hT'_sol' := (isLoheTensorSol_iff _ _ _).mp hT'_sol
  have hT_sol' := (isLoheTensorSol_iff _ _ _).mp hT
  have hT'_0 : (fun t i ↦ tensorProdMatrices (U t i)) 0 = T 0 :=
    funext fun i ↦ by simp only [hU_init, hT₀ i]
  have heq : Set.EqOn (fun t i ↦ tensorProdMatrices (U t i)) T (Set.Ici 0) :=
    eqOn_Ici_of_hasDerivWithinAt_loheTensorRhs hT'_sol'.2 hT_sol'.2 hT'_0
  exact ⟨U, hU_init, hU_sol, hU_unit, fun t ht i ↦ (congrFun (heq ht) i).symm⟩

/-- Normalized QSS converse: assuming `[∀ p, Nonempty (d p)]`, any solution `T` to the Lohe
tensor ODE with `mumLiftFreqTensor H`, rescaled coupling `mmKappa (D * κ₁) (D * κ₂)`
(`D = ∏ p, |d p|`), and normalized unitary factorized initial data factors for all `t ≥ 0` via the
unique MUM solution `U` with coupling `κ₁ + κ₂` and remains quadratically separable. -/
theorem exists_isMUMSol_qss_of_isLoheTensorSol [∀ p, Nonempty (d p)]
    {H : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ} (hH : ∀ j p, (H j p)ᴴ = H j p) {κ₁ κ₂ : ℝ}
    {T : ℝ → Fin N → EuclideanSpace ℂ ((r : Fin (2 * m)) → mmDim d d r)}
    (hT : IsLoheTensorSol (mumLiftFreqTensor H)
      (mmKappa ((∏ p : Fin m, (Fintype.card (d p) : ℝ)) * κ₁)
        ((∏ p : Fin m, (Fintype.card (d p) : ℝ)) * κ₂)) T)
    {U₀ : Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ}
    (hU₀ : ∀ i p, U₀ i p ∈ Matrix.unitaryGroup (d p) ℂ)
    (hT₀ : ∀ i, T 0 i =
      tensorProdMatrices (fun p ↦ (Real.sqrt (Fintype.card (d p) : ℝ))⁻¹ • U₀ i p)) :
    ∃ U : ℝ → Fin N → (p : Fin m) → Matrix (d p) (d p) ℂ,
      U 0 = U₀ ∧ IsMUMSol H (κ₁ + κ₂) U ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i p, U t i p ∈ Matrix.unitaryGroup (d p) ℂ) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, T t i =
        tensorProdMatrices (fun p ↦ (Real.sqrt (Fintype.card (d p) : ℝ))⁻¹ • U t i p)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), IsQuadraticallySeparable (T t)) := by
  obtain ⟨U, hU_init, hU_sol, _, hU_unit, _⟩ := existsUnique_isMUMSol hH (κ₁ + κ₂) hU₀
  obtain ⟨hT'_sol, hT'_qss⟩ := isQuadraticallySeparable_of_isMUMSol hU_sol
  have hT'_sol' := (isLoheTensorSol_iff _ _ _).mp hT'_sol
  have hT_sol' := (isLoheTensorSol_iff _ _ _).mp hT
  have hT'_0 : (fun t i ↦ tensorProdMatrices
        (fun p ↦ (Real.sqrt (Fintype.card (d p) : ℝ))⁻¹ • U t i p)) 0 = T 0 :=
    funext fun i ↦ by simp only [hU_init, hT₀ i]
  have heq : Set.EqOn (fun t i ↦ tensorProdMatrices
        (fun p ↦ (Real.sqrt (Fintype.card (d p) : ℝ))⁻¹ • U t i p)) T (Set.Ici 0) :=
    eqOn_Ici_of_hasDerivWithinAt_loheTensorRhs hT'_sol'.2 hT_sol'.2 hT'_0
  refine ⟨U, hU_init, hU_sol, hU_unit, fun t ht i ↦ (congrFun (heq ht) i).symm, fun t ht ↦ ?_⟩
  have hq := hT'_qss t ht; dsimp only at hq
  rwa [show (fun i ↦ tensorProdMatrices
      (fun p ↦ (Real.sqrt (Fintype.card (d p) : ℝ))⁻¹ • U t i p)) = T t from
    funext fun i ↦ congrFun (heq ht) i] at hq

section Witness

/-- Concrete non-commuting heterogeneous witness in `U(2) × U(2)` (`m = 2`, `N = 2`,
`d _ = Fin 2`) with Pauli frequencies `σ_z, σ_x` confirming non-vacuity of the normalized
unitary-to-Lohe-tensor quadratic separability equivalence. -/
theorem mum_noncommuting_qss_witness :
    let d : Fin 2 → Type := fun _ ↦ Fin 2
    let pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
    let pauliX : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let H : Fin 2 → (p : Fin 2) → Matrix (d p) (d p) ℂ :=
      fun j _ ↦ if j = 0 then pauliZ else pauliX
    let U₀ : Fin 2 → (p : Fin 2) → Matrix (d p) (d p) ℂ :=
      fun i p ↦ if i = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else if p = 0 then pauliX else pauliZ
    (∀ j p, (H j p)ᴴ = H j p) ∧ (∀ p, H 0 p * H 1 p ≠ H 1 p * H 0 p) ∧
    (∀ i p, U₀ i p ∈ Matrix.unitaryGroup (d p) ℂ) ∧ U₀ 0 ≠ U₀ 1 ∧
    ∃ U : ℝ → Fin 2 → (p : Fin 2) → Matrix (d p) (d p) ℂ,
      U 0 = U₀ ∧ IsMUMSol H (1 / 2 + 1 / 2) U ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i p, U t i p ∈ Matrix.unitaryGroup (d p) ℂ) ∧
      IsLoheTensorSol (mumLiftFreqTensor H) (mmKappa 2 2)
        (fun t i ↦ tensorProdMatrices (fun p ↦ (Real.sqrt 2)⁻¹ • U t i p)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), IsQuadraticallySeparable
        (fun i ↦ tensorProdMatrices (fun p ↦ (Real.sqrt 2)⁻¹ • U t i p))) := by
  intro d pauliZ pauliX H U₀
  have hZ_herm : pauliZᴴ = pauliZ := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
  have hX_herm : pauliXᴴ = pauliX := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
  have hZ_unit : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  have hX_unit : pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliX, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
  have hH : ∀ j p, (H j p)ᴴ = H j p := fun j p ↦ by fin_cases j <;> [exact hZ_herm; exact hX_herm]
  have hnoncomm : ∀ p, H 0 p * H 1 p ≠ H 1 p * H 0 p := fun p h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [H, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01
  have hU₀ : ∀ i p, U₀ i p ∈ Matrix.unitaryGroup (d p) ℂ := fun i p ↦ by
    fin_cases i <;> fin_cases p <;> simp only [U₀, Fin.isValue]
    · exact one_mem _
    · exact one_mem _
    · exact hX_unit
    · exact hZ_unit
  have hU₀_ne : U₀ 0 ≠ U₀ 1 := fun h ↦ by
    have h0 := congrFun (congrFun (congrFun h 0) 0) 0; simp [U₀, pauliX] at h0
  obtain ⟨U, hU_init, hU_sol, _, hU_unit, _⟩ := existsUnique_isMUMSol hH (1 / 2 + 1 / 2) hU₀
  obtain ⟨hT_sol, hT_qss⟩ := isQuadraticallySeparable_of_isMUMSol hU_sol
  have hT_sol' : IsLoheTensorSol (mumLiftFreqTensor H) (mmKappa 2 2)
      (fun t i ↦ tensorProdMatrices (fun p ↦ (Real.sqrt 2)⁻¹ • U t i p)) := by
    have hc : (∏ _p : Fin 2, (2 : ℝ)) * (1 / 2 : ℝ) = 2 := by norm_num
    simpa only [d, Fintype.card_fin, Nat.cast_ofNat, hc] using hT_sol
  have hT_qss' : ∀ t ∈ Set.Ici (0 : ℝ), IsQuadraticallySeparable
      (fun i ↦ tensorProdMatrices (fun p ↦ (Real.sqrt 2)⁻¹ • U t i p)) := by simpa [d] using hT_qss
  exact ⟨hH, hnoncomm, hU₀, hU₀_ne, U, hU_init, hU_sol, hU_unit, hT_sol', hT_qss'⟩

end Witness

end MUMUnitary

end MUMDynamics

end MultipleUnitaryMatrixModel

end Papers.arxiv_2103_17029
