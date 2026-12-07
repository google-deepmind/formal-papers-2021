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
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2103_17029.LoheTensor
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multi-Matrix (MM) Model and Rank-`2m` Tensor Separability

Formalization of the multi-matrix (MM) model `Eq. (5.1)`, `Eq. (5.3)`, `Eq. (5.4)`,
norm conservation, global forward existence/uniqueness, and Repaired Proposition 5.1 from
Ha–Kim–Park (*Existence and emergent dynamics of quadratically separable states to the Lohe
tensor model*, `arXiv:2103.17029`, Section 5).

## Main declarations

- `applyRank4`, `mmRhs`, `IsMMSol`, `re_inner_mmRhs_eq_zero`, `norm_eq_of_isMMSol`,
  `contDiff_mmRhs`, `eqOn_Ici_of_hasDerivWithinAt_mmRhs`, `existsUnique_isMMSol`.
- `mmKappa`, `mmKappa_even`, `mmKappa_odd`, `mmKappa_of_ne`, `mmLiftFreqTensor`,
  `conjTranspose_mmLiftFreqTensor`.
- `isLoheTensorSol_tensorProdMatrices_of_isMMSol`, `isQuadraticallySeparable_of_isMMSol`,
  `exists_isMMSol_tensorProdMatrices_of_isLoheTensorSol`.

## Source correspondence

- `Eq. (5.1)`, `Eq. (5.3)`, `Eq. (5.4)`
  (`main.tex` ll. 1125–1164):
  `mmRhs`, `mmKappa`, `mmLiftFreqTensor`.
- Repaired `Prop 5.1` (`main.tex` ll. 1217–1235):
  `isLoheTensorSol_tensorProdMatrices_of_isMMSol`, `isQuadraticallySeparable_of_isMMSol`,
  `exists_isMMSol_tensorProdMatrices_of_isLoheTensorSol`.

## Formalization Notes

- `Prop 5.1(1)` omits unit-norm initial data `‖U₀ i p‖ = 1` (needed for `Def 1.1` QSS, though
  unnormalized tensor separability holds unconditionally) and the `Eq. (5.3)` coupling
  conditions; both the unconditional unnormalized and normalized QSS statements are proved.
-/

public section

namespace Papers.arxiv_2103_17029

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

universe u

/-! ### Private Matrix, Analytic, and Compactness Helpers -/

private lemma re_eq_zero_of_star_eq_neg {z : ℂ} (hz : star z = -z) : z.re = 0 := by
  have h : z.re = -z.re := by simpa using congrArg Complex.re hz
  linarith

private lemma re_sum_conj_mul_skewHermitian {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : Mᴴ = -M) (v : ι → ℂ) : (∑ x : ι, ∑ y : ι, star (v x) * (M x y * v y)).re = 0 := by
  refine re_eq_zero_of_star_eq_neg ?_
  have hM' : ∀ x y, star (M y x) = -M x y := fun x y ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM x) y
  calc star (∑ x : ι, ∑ y : ι, star (v x) * (M x y * v y))
      = ∑ x : ι, ∑ y : ι, star (v y) * (star (M x y) * v x) := by
          simp only [star_sum, star_mul, star_star]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ x : ι, ∑ y : ι, star (v x) * (star (M y x) * v y) := Finset.sum_comm
    _ = -∑ x : ι, ∑ y : ι, star (v x) * (M x y * v y) := by
          simp only [hM', neg_mul, mul_neg, Finset.sum_neg_distrib]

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

private lemma norm_sq_const_Ici_of_re_inner_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedSpace ℝ E] {f f' : ℝ → E}
    (hf : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (horth : ∀ t ∈ Set.Ici (0 : ℝ), (⟪f t, f' t⟫_ℂ).re = 0)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) : ‖f t‖ = ‖f 0‖ := by
  have hconst := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun r ↦ ‖f r‖ ^ 2)
    (fun r hr ↦ by
      have hd := hasDerivWithinAt_norm_sq_complex (hf r hr)
      rw [horth r hr, mul_zero] at hd; exact hd.differentiableWithinAt)
    (fun r hr ↦ by
      have hd := hasDerivWithinAt_norm_sq_complex (hf r hr)
      rw [horth r hr, mul_zero] at hd
      simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
        hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 r hr)) ht le_rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hconst

private lemma hasFDerivAt_norm_sq_complex_euc {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    HasFDerivAt (fun y : EuclideanSpace ℂ ι ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • (Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ))) x := by
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℂ ι ↦ ⟪y, y⟫_ℂ)
      ((fderivInnerCLM ℂ (x, x)).comp
        ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))) x := by
    simpa only [id_eq] using HasFDerivAt.inner ℂ (hasFDerivAt_id x) (hasFDerivAt_id x)
  have h1 := Complex.reCLM.hasFDerivAt.comp x hinner
  have hfun : (Complex.reCLM ∘ fun y : EuclideanSpace ℂ ι ↦ ⟪y, y⟫_ℂ) = fun y ↦ ‖y‖ ^ 2 :=
    funext fun y ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
  have hlin : Complex.reCLM.comp ((fderivInnerCLM ℂ (x, x)).comp
        ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))) =
      (2 : ℝ) • (Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)) := by
    ext h; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, smul_eq_mul,
      Complex.reCLM_apply, Complex.add_re, ContinuousLinearMap.coe_restrictScalars',
      innerSL_apply_apply]
    rw [← inner_conj_symm x h]; simp only [Complex.conj_re]; ring
  rwa [hfun, hlin] at h1

private lemma continuous_sum_univ {X E ι : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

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

private noncomputable def frobToEucCLM (α β : Type*) [Fintype α] [Fintype β] :
    Matrix α β ℂ →L[ℝ] EuclideanSpace ℂ (α × β) :=
  let lm : Matrix α β ℂ →ₗ[ℝ] EuclideanSpace ℂ (α × β) :=
    { toFun := fun M ↦ WithLp.toLp 2 fun p : α × β ↦ M p.1 p.2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := lm
    cont := AddMonoidHomClass.continuous_of_bound lm 1 fun M ↦ by
      have hsq : ‖lm M‖ ^ 2 = ‖M‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
          Fintype.sum_prod_type]
        simp_rw [Real.rpow_two]; rfl
      rw [one_mul]; exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le }

private lemma frobToEucCLM_inner {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ⟪frobToEucCLM α β A, frobToEucCLM α β B⟫_ℂ = ⟪A, B⟫_ℂ := by
  rw [PiLp.inner_apply, Matrix.frobenius_inner_eq_sum_conj_mul, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply']; rfl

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

/-! ### 1. Multi-Matrix (MM) Model (`Eq. (5.1)`) -/

section MultiMatrixModel

variable {N m : ℕ} {d₁ d₂ : Fin m → Type u} [∀ p, Fintype (d₁ p)] [∀ p, Fintype (d₂ p)]

/-- Rank-4 contraction `[B j p X]_{a b} = ∑ c d, B j p (a, b) (c, d) * X c d`. -/
def applyRank4 (B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ)
    (j : Fin N) (p : Fin m) (X : Matrix (d₁ p) (d₂ p) ℂ) : Matrix (d₁ p) (d₂ p) ℂ :=
  Matrix.of fun a b ↦ ∑ c : d₁ p, ∑ d : d₂ p, B j p (a, b) (c, d) * X c d

theorem applyRank4_apply
    (B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ) (j : Fin N) (p : Fin m)
    (X : Matrix (d₁ p) (d₂ p) ℂ) (a : d₁ p) (b : d₂ p) :
    applyRank4 B j p X a b = ∑ c : d₁ p, ∑ d : d₂ p, B j p (a, b) (c, d) * X c d := by
  unfold applyRank4; rfl

/-- Right-hand side of the multi-matrix (MM) model for agent `j`, factor `p`. -/
noncomputable def mmRhs (B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ)
    (κ₁ κ₂ : ℝ) (U : Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) (j : Fin N) (p : Fin m) :
    Matrix (d₁ p) (d₂ p) ℂ :=
  applyRank4 B j p (U j p) +
    (κ₁ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
      ((∏ ℓ ∈ Finset.univ.erase p, ⟪U j ℓ, U k ℓ⟫_ℂ) • (U k p * (U j p)ᴴ * U j p) -
        (∏ ℓ ∈ Finset.univ.erase p, ⟪U k ℓ, U j ℓ⟫_ℂ) • (U j p * (U k p)ᴴ * U j p))) +
    (κ₂ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
      ((∏ ℓ ∈ Finset.univ.erase p, ⟪U j ℓ, U k ℓ⟫_ℂ) • (U j p * (U j p)ᴴ * U k p) -
        (∏ ℓ ∈ Finset.univ.erase p, ⟪U k ℓ, U j ℓ⟫_ℂ) • (U j p * (U k p)ᴴ * U j p)))

/-- Definitional equation for `mmRhs`. -/
theorem mmRhs_def (B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ)
    (κ₁ κ₂ : ℝ) (U : Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) (j : Fin N) (p : Fin m) :
    mmRhs B κ₁ κ₂ U j p = applyRank4 B j p (U j p) +
      (κ₁ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
        ((∏ ℓ ∈ Finset.univ.erase p, ⟪U j ℓ, U k ℓ⟫_ℂ) • (U k p * (U j p)ᴴ * U j p) -
          (∏ ℓ ∈ Finset.univ.erase p, ⟪U k ℓ, U j ℓ⟫_ℂ) • (U j p * (U k p)ᴴ * U j p))) +
      (κ₂ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
        ((∏ ℓ ∈ Finset.univ.erase p, ⟪U j ℓ, U k ℓ⟫_ℂ) • (U j p * (U j p)ᴴ * U k p) -
          (∏ ℓ ∈ Finset.univ.erase p, ⟪U k ℓ, U j ℓ⟫_ℂ) • (U j p * (U k p)ᴴ * U j p))) := by
  unfold mmRhs; rfl

theorem mmRhs_apply
    (B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ) (κ₁ κ₂ : ℝ)
    (U : Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) (j : Fin N) (p : Fin m) (a : d₁ p)
    (b : d₂ p) :
    mmRhs B κ₁ κ₂ U j p a b = applyRank4 B j p (U j p) a b +
      (κ₁ : ℂ) * ((N : ℂ)⁻¹ * ∑ k : Fin N,
        ((∏ ℓ ∈ Finset.univ.erase p, ⟪U j ℓ, U k ℓ⟫_ℂ) * (U k p * (U j p)ᴴ * U j p) a b -
          (∏ ℓ ∈ Finset.univ.erase p, ⟪U k ℓ, U j ℓ⟫_ℂ) * (U j p * (U k p)ᴴ * U j p) a b)) +
      (κ₂ : ℂ) * ((N : ℂ)⁻¹ * ∑ k : Fin N,
        ((∏ ℓ ∈ Finset.univ.erase p, ⟪U j ℓ, U k ℓ⟫_ℂ) * (U j p * (U j p)ᴴ * U k p) a b -
          (∏ ℓ ∈ Finset.univ.erase p, ⟪U k ℓ, U j ℓ⟫_ℂ) *
            (U j p * (U k p)ᴴ * U j p) a b)) := by
  simp [mmRhs, Matrix.sum_apply]

/-- Forward solution predicate on `[0, ∞)` for the multi-matrix (MM) model. -/
def IsMMSol (B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ)
    (κ₁ κ₂ : ℝ) (U : ℝ → Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) : Prop :=
  (∀ j p, (B j p)ᴴ = -B j p) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U (mmRhs B κ₁ κ₂ (U t)) (Set.Ici 0) t

theorem isMMSol_iff
    (B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ) (κ₁ κ₂ : ℝ)
    (U : ℝ → Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) :
    IsMMSol B κ₁ κ₂ U ↔ (∀ j p, (B j p)ᴴ = -B j p) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U (mmRhs B κ₁ κ₂ (U t)) (Set.Ici 0) t := Iff.rfl

private lemma re_inner_mm_pair_eq_zero (U : Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ)
    (j k : Fin N) (p : Fin m) {M₁ M₂ : Matrix (d₁ p) (d₂ p) ℂ}
    (htr : star ((U j p)ᴴ * M₁).trace = ((U j p)ᴴ * M₂).trace) :
    (⟪U j p, (∏ ℓ ∈ Finset.univ.erase p, ⟪U j ℓ, U k ℓ⟫_ℂ) • M₁ -
      (∏ ℓ ∈ Finset.univ.erase p, ⟪U k ℓ, U j ℓ⟫_ℂ) • M₂⟫_ℂ).re = 0 := by
  refine re_eq_zero_of_star_eq_neg ?_
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul]
  have hprod : star (∏ ℓ ∈ Finset.univ.erase p, ⟪U j ℓ, U k ℓ⟫_ℂ) =
      ∏ ℓ ∈ Finset.univ.erase p, ⟪U k ℓ, U j ℓ⟫_ℂ := by
    rw [star_prod]; exact Finset.prod_congr rfl fun ℓ _ ↦ inner_conj_symm _ _
  have hprod' : star (∏ ℓ ∈ Finset.univ.erase p, ⟪U k ℓ, U j ℓ⟫_ℂ) =
      ∏ ℓ ∈ Finset.univ.erase p, ⟪U j ℓ, U k ℓ⟫_ℂ := by rw [← hprod, star_star]
  have htr' : star ((U j p)ᴴ * M₂).trace = ((U j p)ᴴ * M₁).trace := by rw [← htr, star_star]
  rw [star_sub, star_mul, star_mul, hprod, hprod', htr, htr']; ring

/-- Orthogonality `re ⟪U j p, mmRhs B κ₁ κ₂ U j p⟫_ℂ = 0` for skew-Hermitian rank-4 frequency
tensors `(B j p)ᴴ = -B j p`. -/
theorem re_inner_mmRhs_eq_zero
    (B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ)
    (hB : ∀ j p, (B j p)ᴴ = -B j p) (κ₁ κ₂ : ℝ)
    (U : Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) (j : Fin N) (p : Fin m) :
    (⟪U j p, mmRhs B κ₁ κ₂ U j p⟫_ℂ).re = 0 := by
  have hlin : (⟪U j p, applyRank4 B j p (U j p)⟫_ℂ).re = 0 := by
    rw [Matrix.frobenius_inner_eq_sum_conj_mul]
    have heq : (∑ a : d₁ p, ∑ b : d₂ p,
        (starRingEnd ℂ) (U j p a b) * applyRank4 B j p (U j p) a b) =
        ∑ x : d₁ p × d₂ p, ∑ y : d₁ p × d₂ p,
          star (U j p x.1 x.2) * (B j p x y * U j p y.1 y.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [applyRank4_apply, Finset.mul_sum, Fintype.sum_prod_type]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Complex.star_def]
    rw [heq]; exact re_sum_conj_mul_skewHermitian (hB j p) (fun x : d₁ p × d₂ p ↦ U j p x.1 x.2)
  have hsum_zero : ∀ (r : ℝ) (f : Fin N → Matrix (d₁ p) (d₂ p) ℂ),
      (∀ k, (⟪U j p, f k⟫_ℂ).re = 0) →
      (⟪U j p, (r : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N, f k)⟫_ℂ).re = 0 := by
    intro r f hf
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sum,
      smul_eq_mul, smul_eq_mul]
    simp only [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.inv_re,
      Complex.natCast_re, Complex.natCast_im, Complex.inv_im, Complex.re_sum]
    rw [Finset.sum_eq_zero fun k _ ↦ hf k]; ring
  simp only [mmRhs, inner_add_right, Complex.add_re]
  rw [hlin, hsum_zero κ₁ _ (fun k ↦ re_inner_mm_pair_eq_zero U j k p (by
      rw [← Matrix.trace_conjTranspose]; congr 1
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc])),
    hsum_zero κ₂ _ (fun k ↦ re_inner_mm_pair_eq_zero U j k p (by
      rw [← Matrix.trace_conjTranspose]
      have hconj : ((U j p)ᴴ * (U j p * (U j p)ᴴ * U k p))ᴴ =
          (U k p)ᴴ * U j p * (U j p)ᴴ * U j p := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hconj, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]))]
  ring

/-- Conservation of Frobenius norms `‖U t j p‖ = ‖U 0 j p‖` along any MM solution. -/
theorem norm_eq_of_isMMSol {B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ}
    {κ₁ κ₂ : ℝ} {U : ℝ → Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ}
    (hU : IsMMSol B κ₁ κ₂ U) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (j : Fin N) (p : Fin m) :
    ‖U t j p‖ = ‖U 0 j p‖ :=
  norm_sq_const_Ici_of_re_inner_zero
    (fun r hr ↦ hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hU.2 r hr) j) p)
    (fun r _ ↦ re_inner_mmRhs_eq_zero B hU.1 κ₁ κ₂ (U r) j p) ht

/-- Smoothness (`ContDiff ℝ 1`) of the multi-matrix vector field `mmRhs`. -/
theorem contDiff_mmRhs (B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ)
    (κ₁ κ₂ : ℝ) : ContDiff ℝ 1 (mmRhs B κ₁ κ₂) := by
  refine contDiff_pi' fun j ↦ contDiff_pi' fun p ↦ contDiff_matrix_of_coord fun a b ↦ ?_
  have hcoord : ∀ k q c d, ContDiff ℝ 1
      (fun U : Fin N → (r : Fin m) → Matrix (d₁ r) (d₂ r) ℂ ↦ U k q c d) :=
    contDiff_pi_matrix_coord
  have hstar : ∀ k q c d, ContDiff ℝ 1
      (fun U : Fin N → (r : Fin m) → Matrix (d₁ r) (d₂ r) ℂ ↦ (U k q)ᴴ c d) :=
    fun k q c d ↦ Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hcoord k q d c)
  have hprod : ∀ a₁ a₂, ContDiff ℝ 1
      (fun U : Fin N → (r : Fin m) → Matrix (d₁ r) (d₂ r) ℂ ↦
        ∏ ℓ ∈ Finset.univ.erase p, ⟪U a₁ ℓ, U a₂ ℓ⟫_ℂ) := fun a₁ a₂ ↦
    contDiff_matrix_prod_inner (fun U : Fin N → (r : Fin m) → Matrix (d₁ r) (d₂ r) ℂ ↦ U a₁)
      (fun U ↦ U a₂) (hcoord a₁) (hcoord a₂) p
  simp_rw [mmRhs_apply]
  refine ((ContDiff.sum fun c _ ↦ ContDiff.sum fun d _ ↦
      contDiff_const.mul (hcoord j p c d)).add
    (contDiff_const.mul (contDiff_const.mul (ContDiff.sum fun k _ ↦ ?_)))).add
    (contDiff_const.mul (contDiff_const.mul (ContDiff.sum fun k _ ↦ ?_)))
  · exact ((hprod j k).mul (contDiff_matrix_mul_coord
      (contDiff_matrix_mul_coord (hcoord k p) (hstar j p)) (hcoord j p) a b)).sub
      ((hprod k j).mul (contDiff_matrix_mul_coord
        (contDiff_matrix_mul_coord (hcoord j p) (hstar k p)) (hcoord j p) a b))
  · exact ((hprod j k).mul (contDiff_matrix_mul_coord
      (contDiff_matrix_mul_coord (hcoord j p) (hstar j p)) (hcoord k p) a b)).sub
      ((hprod k j).mul (contDiff_matrix_mul_coord
        (contDiff_matrix_mul_coord (hcoord j p) (hstar k p)) (hcoord j p) a b))

/-- Forward uniqueness on `Set.Ici 0` for the multi-matrix (MM) model. -/
theorem eqOn_Ici_of_hasDerivWithinAt_mmRhs
    {B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ} {κ₁ κ₂ : ℝ}
    {U₁ U₂ : ℝ → Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ}
    (h₁ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U₁ (mmRhs B κ₁ κ₂ (U₁ t)) (Set.Ici 0) t)
    (h₂ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U₂ (mmRhs B κ₁ κ₂ (U₂ t)) (Set.Ici 0) t)
    (h0 : U₁ 0 = U₂ 0) : Set.EqOn U₁ U₂ (Set.Ici 0) :=
  ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ (contDiff_mmRhs B κ₁ κ₂).contDiffOn
    (fun t ht ↦ ⟨Set.mem_univ _, h₁ t ht⟩) (fun t ht ↦ ⟨Set.mem_univ _, h₂ t ht⟩) h0

/-- Global forward existence and uniqueness on `[0, ∞)` for the multi-matrix (MM) model. -/
theorem existsUnique_isMMSol {B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ}
    (hB : ∀ j p, (B j p)ᴴ = -B j p) (κ₁ κ₂ : ℝ)
    (U₀ : Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) :
    ∃ U : ℝ → Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ,
      U 0 = U₀ ∧ IsMMSol B κ₁ κ₂ U ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt U (mmRhs B κ₁ κ₂ (U t)) t) ∧
      ∀ V : ℝ → Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ,
        V 0 = U₀ → IsMMSol B κ₁ κ₂ V → Set.EqOn V U (Set.Ici 0) := by
  let E := Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ
  let projjp : ∀ j p, E →L[ℝ] Matrix (d₁ p) (d₂ p) ℂ := fun j p ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun p ↦ Matrix (d₁ p) (d₂ p) ℂ) p).comp
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin N ↦ (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) j)
  let W : E → ℝ := fun U ↦ ∑ j : Fin N, ∑ p : Fin m, ‖frobToEucCLM (d₁ p) (d₂ p) (U j p)‖ ^ 2
  let W' : E → E →L[ℝ] ℝ := fun U ↦ ∑ j : Fin N, ∑ p : Fin m,
    ((2 : ℝ) • (Complex.reCLM.comp
      ((innerSL ℂ (frobToEucCLM (d₁ p) (d₂ p) (U j p))).restrictScalars ℝ))).comp
      ((frobToEucCLM (d₁ p) (d₂ p)).comp (projjp j p))
  have hW' : ∀ U ∈ (Set.univ : Set E), HasFDerivAt W (W' U) U := fun U _ ↦
    HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun p _ ↦ by
      convert (hasFDerivAt_norm_sq_complex_euc (frobToEucCLM (d₁ p) (d₂ p) (U j p))).comp U
        ((frobToEucCLM (d₁ p) (d₂ p)).comp (projjp j p)).hasFDerivAt using 1
      rfl
  have hWv : ∀ U ∈ (Set.univ : Set E), W' U (mmRhs B κ₁ κ₂ U) ≤ 0 := fun U _ ↦ by
    have hval : W' U (mmRhs B κ₁ κ₂ U) =
        ∑ j : Fin N, ∑ p : Fin m, 2 * (⟪U j p, mmRhs B κ₁ κ₂ U j p⟫_ℂ).re := by
      simp only [W', sum_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
        Complex.reCLM_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
        projjp, frobToEucCLM_inner]; rfl
    rw [hval, Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun p _ ↦ by
      rw [re_inner_mmRhs_eq_zero B hB κ₁ κ₂ U j p, mul_zero]]
  have hW_eq : ∀ U : E, W U = ∑ j : Fin N, ∑ p : Fin m, ‖U j p‖ ^ 2 := fun U ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), frobToEucCLM_inner]
  have hK : IsCompact {U ∈ (Set.univ : Set E) |
      (0 : E →L[ℝ] ℝ) U = (0 : E →L[ℝ] ℝ) U₀ ∧ W U ≤ W U₀} := by
    rw [show {U ∈ (Set.univ : Set E) | (0 : E →L[ℝ] ℝ) U = (0 : E →L[ℝ] ℝ) U₀ ∧ W U ≤ W U₀} =
        {U : E | W U ≤ W U₀} from by ext U; simp]
    let e : E ≃ₜ (Fin N → (p : Fin m) → d₁ p → d₂ p → ℂ) :=
      Homeomorph.piCongrRight fun _ ↦ Homeomorph.piCongrRight fun p ↦
        (frobToPiCLE (d₁ p) (d₂ p)).toHomeomorph
    refine isCompact_closed_matrix_pi e (fun _ _ _ _ _ ↦ rfl) (isClosed_Iic.preimage
      (continuous_sum_univ Finset.univ _ fun j _ ↦ continuous_sum_univ Finset.univ _ fun p _ ↦
        ((frobToEucCLM (d₁ p) (d₂ p)).continuous.comp
          ((continuous_apply p).comp (continuous_apply j))).norm.pow 2))
      (Real.sqrt (W U₀)) fun U hU j p a b ↦ ?_
    have hnn : 0 ≤ ∑ j : Fin N, ∑ p : Fin m, ‖U₀ j p‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hU' : ∑ j : Fin N, ∑ p : Fin m, ‖U j p‖ ^ 2 ≤ W U₀ := (hW_eq U) ▸ hU
    have hle_j : ∑ q : Fin m, ‖U j q‖ ^ 2 ≤ ∑ k : Fin N, ∑ q : Fin m, ‖U k q‖ ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg (‖U k q‖))
        (Finset.mem_univ j)
    have hW0 : 0 ≤ W U₀ := (hW_eq U₀).symm ▸ hnn
    have hle_entry : ‖U j p a b‖ ^ 2 ≤ (Real.sqrt (W U₀)) ^ 2 :=
      ((pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_apply_le_frobenius_norm _ a b) 2).trans
        ((Finset.single_le_sum (fun q _ ↦ sq_nonneg (‖U j q‖)) (Finset.mem_univ p)).trans
          hle_j)).trans (hU'.trans_eq (Real.sq_sqrt hW0).symm)
    exact le_of_sq_le_sq hle_entry (Real.sqrt_nonneg _)
  obtain ⟨U, hU0, hU, huniq⟩ :=
    ODE.existsUnique_globalForward_of_lyapunov_compactSublevel isOpen_univ
      (contDiff_mmRhs B κ₁ κ₂).contDiffOn hW' hWv 0 (fun _ _ ↦ rfl) (Set.mem_univ U₀) hK
  refine ⟨U, hU0, ⟨hB, fun t ht ↦ (hU t ht).2.2.2.hasDerivWithinAt⟩,
    fun t ht ↦ (hU t ht).2.2.2, fun V hV0 hV ↦ huniq V hV0 fun t ht ↦ ⟨Set.mem_univ _, hV.2 t ht⟩⟩

end MultiMatrixModel

/-! ### 2. Coupling Mask `Eq. (5.3)`, Lifted Frequency `Eq. (5.4)`, and Prop. 5.1 -/

section MMLiftDef

/-- MM coupling selection on `Fin (2 * m) → Bool`: `κ₁` when `false` appears exclusively at an
even index `mmEven p`, `κ₂` when exclusively at an odd index `mmOdd p`, and `0` otherwise. -/
def mmKappa {m : ℕ} (κ₁ κ₂ : ℝ) (i : Fin (2 * m) → Bool) : ℝ :=
  if ∃ p : Fin m, i = fun r ↦ !decide (r = mmEven p) then κ₁
  else if ∃ p : Fin m, i = fun r ↦ !decide (r = mmOdd p) then κ₂ else 0

/-- Definitional equation for `mmKappa`. -/
theorem mmKappa_def {m : ℕ} (κ₁ κ₂ : ℝ) (i : Fin (2 * m) → Bool) :
    mmKappa κ₁ κ₂ i = if ∃ p : Fin m, i = fun r ↦ !decide (r = mmEven p) then κ₁
      else if ∃ p : Fin m, i = fun r ↦ !decide (r = mmOdd p) then κ₂ else 0 := by
  unfold mmKappa; rfl

/-- Evaluation of `mmKappa` on an even single-`false` selector mask. -/
@[simp] theorem mmKappa_even {m : ℕ} (κ₁ κ₂ : ℝ) (p : Fin m) :
    mmKappa κ₁ κ₂ (fun r ↦ !decide (r = mmEven p)) = κ₁ := by
  have hp : ∃ q : Fin m, (fun r ↦ !decide (r = mmEven p)) = fun r ↦ !decide (r = mmEven q) :=
    ⟨p, rfl⟩
  simp only [mmKappa_def, hp, ↓reduceIte]

/-- Evaluation of `mmKappa` on an odd single-`false` selector mask. -/
@[simp] theorem mmKappa_odd {m : ℕ} (κ₁ κ₂ : ℝ) (p : Fin m) :
    mmKappa κ₁ κ₂ (fun r ↦ !decide (r = mmOdd p)) = κ₂ := by
  have hno :
      ¬∃ q : Fin m, (fun r ↦ !decide (r = mmOdd p)) = fun r ↦ !decide (r = mmEven q) := by
    rintro ⟨q, hq⟩; have h1 := congrFun hq (mmEven q); simp [mmEven_ne_mmOdd q p] at h1
  have hq : ∃ q : Fin m, (fun r ↦ !decide (r = mmOdd p)) = fun r ↦ !decide (r = mmOdd q) :=
    ⟨p, rfl⟩
  simp only [mmKappa_def, hno, hq, ↓reduceIte]

/-- Vanishing of `mmKappa` away from the even and odd single-`false` selector masks. -/
theorem mmKappa_of_ne {m : ℕ} (κ₁ κ₂ : ℝ) {i : Fin (2 * m) → Bool}
    (h1 : ∀ p : Fin m, i ≠ fun r ↦ !decide (r = mmEven p))
    (h2 : ∀ p : Fin m, i ≠ fun r ↦ !decide (r = mmOdd p)) : mmKappa κ₁ κ₂ i = 0 := by
  simp only [mmKappa_def, not_exists.mpr h1, not_exists.mpr h2, ↓reduceIte]

end MMLiftDef

section MMLiftMatrix
variable {N m : ℕ} {d₁ d₂ : Fin m → Type u} [∀ p, DecidableEq (d₁ p)] [∀ p, DecidableEq (d₂ p)]

/-- Lifted rank-`4m` frequency tensor `A j` induced from rank-4 tensors `B j p`. -/
def mmLiftFreqTensor (B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ)
    (j : Fin N) :
    Matrix ((r : Fin (2 * m)) → mmDim d₁ d₂ r) ((r : Fin (2 * m)) → mmDim d₁ d₂ r) ℂ :=
  Matrix.of fun α β ↦ ∑ k : Fin m, B j k (mmFst α k, mmSnd α k) (mmFst β k, mmSnd β k) *
    ∏ ℓ ∈ Finset.univ.erase k,
      ((if mmFst α ℓ = mmFst β ℓ then (1 : ℂ) else 0) *
        (if mmSnd α ℓ = mmSnd β ℓ then (1 : ℂ) else 0))

theorem mmLiftFreqTensor_apply
    (B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ) (j : Fin N)
    (α β : (r : Fin (2 * m)) → mmDim d₁ d₂ r) :
    mmLiftFreqTensor B j α β =
      ∑ k : Fin m, B j k (mmFst α k, mmSnd α k) (mmFst β k, mmSnd β k) *
        ∏ ℓ ∈ Finset.univ.erase k,
          ((if mmFst α ℓ = mmFst β ℓ then (1 : ℂ) else 0) *
            (if mmSnd α ℓ = mmSnd β ℓ then (1 : ℂ) else 0)) := by
  unfold mmLiftFreqTensor; rfl

/-- Skew-Hermiticity of `mmLiftFreqTensor B j` whenever `∀ j p, (B j p)ᴴ = -B j p`. -/
theorem conjTranspose_mmLiftFreqTensor
    {B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ}
    (hB : ∀ j p, (B j p)ᴴ = -B j p) (j : Fin N) :
    (mmLiftFreqTensor B j)ᴴ = -mmLiftFreqTensor B j := by
  ext α β
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, mmLiftFreqTensor_apply, star_sum,
    star_mul, star_prod]
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hBk : star (B j k (mmFst β k, mmSnd β k) (mmFst α k, mmSnd α k)) =
      -B j k (mmFst α k, mmSnd α k) (mmFst β k, mmSnd β k) := by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (hB j k) (mmFst α k, mmSnd α k)) (mmFst β k, mmSnd β k)
  have hprod : (∏ ℓ ∈ Finset.univ.erase k,
      star (if mmSnd β ℓ = mmSnd α ℓ then (1 : ℂ) else 0) *
        star (if mmFst β ℓ = mmFst α ℓ then (1 : ℂ) else 0)) =
      ∏ ℓ ∈ Finset.univ.erase k,
        ((if mmFst α ℓ = mmFst β ℓ then (1 : ℂ) else 0) *
          (if mmSnd α ℓ = mmSnd β ℓ then (1 : ℂ) else 0)) := by
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_; rw [mul_comm]; congr 1
    · by_cases h : mmFst β ℓ = mmFst α ℓ <;> simp [eq_comm, h]
    · by_cases h : mmSnd β ℓ = mmSnd α ℓ <;> simp [eq_comm, h]
  rw [hBk, hprod]; ring

end MMLiftMatrix

section MMLiftEquiv
variable {N m : ℕ} {d₁ d₂ : Fin m → Type u} [∀ p, Fintype (d₁ p)] [∀ p, Fintype (d₂ p)]

private lemma sum_prod_update_factor (A B C : (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) (k : Fin m)
    (M : Matrix (d₁ k) (d₂ k) ℂ) (fk : d₁ k × d₂ k → ℂ)
    (α₀ : (r : Fin (2 * m)) → mmDim d₁ d₂ r)
    (hfk : ∑ x : d₁ k × d₂ k, fk x = M (mmFst α₀ k) (mmSnd α₀ k)) :
    (∑ g : (p : Fin m) → d₁ p × d₂ p, ∏ p : Fin m, if h : p = k then fk (h ▸ g p)
      else (star (B p (g p).1 (g p).2) * A p (g p).1 (g p).2) *
        C p (mmFst α₀ p) (mmSnd α₀ p)) =
      (∏ ℓ ∈ Finset.univ.erase k, ⟪B ℓ, A ℓ⟫_ℂ) *
        tensorProdMatrices (Function.update C k M) α₀ := by
  classical
  let term : (p : Fin m) → d₁ p × d₂ p → ℂ := fun p x ↦ if h : p = k then fk (h ▸ x)
    else (star (B p x.1 x.2) * A p x.1 x.2) * C p (mmFst α₀ p) (mmSnd α₀ p)
  have h1 : (∑ x : d₁ k × d₂ k, term k x) = M (mmFst α₀ k) (mmSnd α₀ k) := by
    have heq : (∑ x : d₁ k × d₂ k, term k x) = ∑ x, fk x :=
      Finset.sum_congr rfl fun x _ ↦ by simp [term]
    rw [heq, hfk]
  have hoff : (∏ ℓ ∈ Finset.univ.erase k, ∑ x : d₁ ℓ × d₂ ℓ, term ℓ x) =
      (∏ ℓ ∈ Finset.univ.erase k, ⟪B ℓ, A ℓ⟫_ℂ) *
        ∏ ℓ ∈ Finset.univ.erase k, Function.update C k M ℓ (mmFst α₀ ℓ) (mmSnd α₀ ℓ) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    have hne := Finset.ne_of_mem_erase hℓ
    have hterm : (∑ x : d₁ ℓ × d₂ ℓ, term ℓ x) = (∑ x : d₁ ℓ × d₂ ℓ,
        (star (B ℓ x.1 x.2) * A ℓ x.1 x.2)) * C ℓ (mmFst α₀ ℓ) (mmSnd α₀ ℓ) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [term, hne]
    rw [hterm, Function.update_of_ne hne, Matrix.frobenius_inner_eq_sum_conj_mul,
      Fintype.sum_prod_type]; rfl
  rw [← Fintype.prod_sum term, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), h1, hoff,
    tensorProdMatrices_apply, ← Finset.mul_prod_erase Finset.univ
      (fun p ↦ Function.update C k M p (mmFst α₀ p) (mmSnd α₀ p)) (Finset.mem_univ k),
    Function.update_self]; ring

private lemma sum_tensorProdMatrices_single (A B C : (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ)
    (k : Fin m) (α₀ : (r : Fin (2 * m)) → mmDim d₁ d₂ r) (isEven : Bool) :
    let idx : Fin (2 * m) → Bool := fun r ↦ decide (r ≠ if isEven then mmEven k else mmOdd k)
    let M : Matrix (d₁ k) (d₂ k) ℂ :=
      if isEven then A k * (B k)ᴴ * C k else C k * (B k)ᴴ * A k
    (∑ α₁, tensorProdMatrices A (mixIdx idx α₀ α₁) * star (tensorProdMatrices B α₁) *
        tensorProdMatrices C (mixIdx (fun r ↦ !(idx r)) α₀ α₁)) =
      (∏ ℓ ∈ Finset.univ.erase k, ⟪B ℓ, A ℓ⟫_ℂ) *
        tensorProdMatrices (Function.update C k M) α₀ := by
  intro idx M
  let fk : d₁ k × d₂ k → ℂ := fun x ↦ if isEven
    then A k (mmFst α₀ k) x.2 * (B k)ᴴ x.2 x.1 * C k x.1 (mmSnd α₀ k)
    else C k (mmFst α₀ k) x.2 * (B k)ᴴ x.2 x.1 * A k x.1 (mmSnd α₀ k)
  have hreidx : (∑ α₁, tensorProdMatrices A (mixIdx idx α₀ α₁) * star (tensorProdMatrices B α₁) *
        tensorProdMatrices C (mixIdx (fun r ↦ !(idx r)) α₀ α₁)) =
      ∑ g : (p : Fin m) → d₁ p × d₂ p, ∏ p : Fin m, if h : p = k then fk (h ▸ g p)
        else (star (B p (g p).1 (g p).2) * A p (g p).1 (g p).2) *
          C p (mmFst α₀ p) (mmSnd α₀ p) := by
    refine Fintype.sum_equiv (mmEquiv d₁ d₂) _ _ fun α₁ ↦ ?_
    simp only [tensorProdMatrices_apply, mmFst_mixIdx, mmSnd_mixIdx]
    rw [star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    by_cases hp : p = k
    · subst hp
      cases isEven
      · have h1 : idx (mmEven p) = true := decide_eq_true (mmEven_ne_mmOdd p p)
        have h2 : idx (mmOdd p) = false := by simp [idx]
        simp [fk, h1, h2, mmEquiv_apply, Matrix.conjTranspose_apply, RCLike.star_def]; ring
      · have h1 : idx (mmOdd p) = true := decide_eq_true (Ne.symm (mmEven_ne_mmOdd p p))
        have h2 : idx (mmEven p) = false := by simp [idx]
        simp [fk, h1, h2, mmEquiv_apply, Matrix.conjTranspose_apply, RCLike.star_def]
    · cases isEven
      · have h1 : (decide (mmEven p ≠ mmOdd k)) = true := decide_eq_true (mmEven_ne_mmOdd p k)
        have h2 : (decide (mmOdd p ≠ mmOdd k)) = true :=
          decide_eq_true (fun h ↦ hp (mmOdd_injective h))
        simp only [idx, h1, h2, ↓reduceIte, Bool.not_true, Bool.false_eq_true, mmEquiv_apply]
        simp only [hp, ↓reduceDIte]; ring
      · have h1 : (decide (mmOdd p ≠ mmEven k)) = true :=
          decide_eq_true (Ne.symm (mmEven_ne_mmOdd k p))
        have h2 : (decide (mmEven p ≠ mmEven k)) = true :=
          decide_eq_true (fun h ↦ hp (mmEven_injective h))
        simp only [idx, h1, h2, ↓reduceIte, Bool.not_true, Bool.false_eq_true, mmEquiv_apply]
        simp only [hp, ↓reduceDIte]; ring
  rw [hreidx]; refine sum_prod_update_factor A B C k M fk α₀ ?_
  cases isEven <;> simp [M, fk, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]

private lemma sum_tensorProdMatrices_even (A B C : (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ)
    (k : Fin m) (α₀ : (r : Fin (2 * m)) → mmDim d₁ d₂ r) :
    (∑ α₁, tensorProdMatrices A (mixIdx (fun r ↦ !decide (r = mmEven k)) α₀ α₁) *
        star (tensorProdMatrices B α₁) *
        tensorProdMatrices C (mixIdx (fun r ↦ !(!decide (r = mmEven k))) α₀ α₁)) =
      (∏ ℓ ∈ Finset.univ.erase k, ⟪B ℓ, A ℓ⟫_ℂ) *
        tensorProdMatrices (Function.update C k (A k * (B k)ᴴ * C k)) α₀ := by
  simpa [ne_eq, decide_not] using sum_tensorProdMatrices_single A B C k α₀ true

private lemma sum_tensorProdMatrices_odd (A B C : (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ)
    (k : Fin m) (α₀ : (r : Fin (2 * m)) → mmDim d₁ d₂ r) :
    (∑ α₁, tensorProdMatrices A (mixIdx (fun r ↦ !decide (r = mmOdd k)) α₀ α₁) *
        star (tensorProdMatrices B α₁) *
        tensorProdMatrices C (mixIdx (fun r ↦ !(!decide (r = mmOdd k))) α₀ α₁)) =
      (∏ ℓ ∈ Finset.univ.erase k, ⟪B ℓ, A ℓ⟫_ℂ) *
        tensorProdMatrices (Function.update C k (C k * (B k)ᴴ * A k)) α₀ := by
  simpa [ne_eq, decide_not] using sum_tensorProdMatrices_single A B C k α₀ false

private lemma mmLiftFreqTensor_lin_apply [∀ p, DecidableEq (d₁ p)] [∀ p, DecidableEq (d₂ p)]
    (B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ)
    (U : Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) (j : Fin N)
    (α₀ : (r : Fin (2 * m)) → mmDim d₁ d₂ r) :
    (∑ α₁, mmLiftFreqTensor B j α₀ α₁ * ∏ p : Fin m, U j p (mmFst α₁ p) (mmSnd α₁ p)) =
      ∑ k : Fin m, ∏ p : Fin m,
        Function.update (U j) k (applyRank4 B j k (U j k)) p (mmFst α₀ p) (mmSnd α₀ p) := by
  simp_rw [mmLiftFreqTensor_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let term : (p : Fin m) → d₁ p × d₂ p → ℂ := fun p x ↦
    if h : p = k then B j k (mmFst α₀ k, mmSnd α₀ k) (h ▸ x) * U j k (h ▸ x).1 (h ▸ x).2
    else ((if mmFst α₀ p = x.1 then (1 : ℂ) else 0) *
      (if mmSnd α₀ p = x.2 then (1 : ℂ) else 0)) * U j p x.1 x.2
  have hreidx : (∑ α₁ : (r : Fin (2 * m)) → mmDim d₁ d₂ r,
      B j k (mmFst α₀ k, mmSnd α₀ k) (mmFst α₁ k, mmSnd α₁ k) *
        (∏ ℓ ∈ Finset.univ.erase k, ((if mmFst α₀ ℓ = mmFst α₁ ℓ then (1 : ℂ) else 0) *
            (if mmSnd α₀ ℓ = mmSnd α₁ ℓ then (1 : ℂ) else 0))) *
        ∏ p : Fin m, U j p (mmFst α₁ p) (mmSnd α₁ p)) =
      ∑ g : (p : Fin m) → d₁ p × d₂ p, ∏ p : Fin m, term p (g p) := by
    refine Fintype.sum_equiv (mmEquiv d₁ d₂) _ _ fun α₁ ↦ ?_
    have hpr : (∏ p : Fin m, term p (mmEquiv d₁ d₂ α₁ p)) =
        (B j k (mmFst α₀ k, mmSnd α₀ k) (mmFst α₁ k, mmSnd α₁ k) *
          U j k (mmFst α₁ k) (mmSnd α₁ k)) * ∏ p ∈ Finset.univ.erase k,
            (((if mmFst α₀ p = mmFst α₁ p then (1 : ℂ) else 0) *
              (if mmSnd α₀ p = mmSnd α₁ p then (1 : ℂ) else 0)) *
              U j p (mmFst α₁ p) (mmSnd α₁ p)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have htk : term k (mmEquiv d₁ d₂ α₁ k) = B j k (mmFst α₀ k, mmSnd α₀ k)
          (mmFst α₁ k, mmSnd α₁ k) * U j k (mmFst α₁ k) (mmSnd α₁ k) := by
        simp [term, mmEquiv_apply]
      rw [htk]; congr 1; refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hne := Finset.ne_of_mem_erase hp
      simp [term, hne, mmEquiv_apply]
    rw [hpr, ← Finset.mul_prod_erase Finset.univ (fun p ↦ U j p (mmFst α₁ p) (mmSnd α₁ p))
      (Finset.mem_univ k)]
    conv_rhs => rw [Finset.prod_mul_distrib]
    ring
  rw [hreidx, ← Fintype.prod_sum term]; refine Finset.prod_congr rfl fun p _ ↦ ?_
  by_cases hp : p = k
  · subst hp; rw [Function.update_self, applyRank4_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    simp [term]
  · rw [Function.update_of_ne hp]
    have hsum_t : (∑ x : d₁ p × d₂ p, term p x) = ∑ x : d₁ p × d₂ p,
        ((if mmFst α₀ p = x.1 then (1 : ℂ) else 0) *
          (if mmSnd α₀ p = x.2 then (1 : ℂ) else 0)) * U j p x.1 x.2 :=
      Finset.sum_congr rfl fun x _ ↦ by simp only [term, hp, ↓reduceDIte]
    rw [hsum_t, Fintype.sum_prod_type]
    have hsum_a : ∀ a : d₁ p, (∑ b : d₂ p,
        ((if mmFst α₀ p = a then (1 : ℂ) else 0) *
          (if mmSnd α₀ p = b then (1 : ℂ) else 0)) * U j p a b) =
        (if mmFst α₀ p = a then (1 : ℂ) else 0) * U j p a (mmSnd α₀ p) := fun a ↦ by
      simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.mem_univ]
    simp_rw [hsum_a]; simp [ite_mul, Finset.sum_ite_eq, Finset.mem_univ]

private lemma loheTensorRhs_mmLiftFreqTensor_tensorProdMatrices
    [∀ p, DecidableEq (d₁ p)] [∀ p, DecidableEq (d₂ p)]
    (B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ)
    (κ₁ κ₂ : ℝ) (U : Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) (j : Fin N) :
    loheTensorRhs (mmLiftFreqTensor B) (mmKappa κ₁ κ₂) (fun i ↦ tensorProdMatrices (U i)) j =
      ∑ k : Fin m, tensorProdMatrices (Function.update (U j) k (mmRhs B κ₁ κ₂ U j k)) := by
  ext α₀; rw [loheTensorRhs_apply]
  have hsum_eval : (∑ k : Fin m, tensorProdMatrices
      (Function.update (U j) k (mmRhs B κ₁ κ₂ U j k))).ofLp α₀ = ∑ k : Fin m, ∏ p : Fin m,
      Function.update (U j) k (mmRhs B κ₁ κ₂ U j k) p (mmFst α₀ p) (mmSnd α₀ p) := by
    rw [WithLp.ofLp_sum]; simp [tensorProdMatrices_apply]
  have hlin_eval : (∑ α₁, mmLiftFreqTensor B j α₀ α₁ * tensorProdMatrices (U j) α₁) =
      ∑ k : Fin m, ∏ p : Fin m,
        Function.update (U j) k (applyRank4 B j k (U j k)) p (mmFst α₀ p) (mmSnd α₀ p) := by
    simpa [tensorProdMatrices_apply] using mmLiftFreqTensor_lin_apply B U j α₀
  rw [hsum_eval, hlin_eval]
  let i₁ : Fin m → Fin (2 * m) → Bool := fun k r ↦ !decide (r = mmEven k)
  let i₂ : Fin m → Fin (2 * m) → Bool := fun k r ↦ !decide (r = mmOdd k)
  have hi_disj : Disjoint (Finset.univ.image i₁) (Finset.univ.image i₂) := by
    rw [Finset.disjoint_left]; rintro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨k₂, _, hk⟩
    exact mmEven_ne_mmOdd k₁ k₂ (by simpa [i₁, i₂] using congrFun hk (mmEven k₁))
  have hi_sum : ∀ f : (Fin (2 * m) → Bool) → ℂ,
      (∑ i : Fin (2 * m) → Bool, (mmKappa κ₁ κ₂ i : ℂ) * f i) =
      (κ₁ : ℂ) * (∑ k : Fin m, f (i₁ k)) + (κ₂ : ℂ) * (∑ k : Fin m, f (i₂ k)) := fun f ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image i₁ ∪ Finset.univ.image i₂))
      (fun i _ hi ↦ by simp [mmKappa_of_ne κ₁ κ₂
        (fun k hk ↦ hi (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk.symm⟩)))
        (fun k hk ↦ hi (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk.symm⟩)))])]
    rw [Finset.sum_union hi_disj,
      Finset.sum_image (fun a _ b _ hab ↦
        mmEven_injective (by simpa [i₁] using (congrFun hab (mmEven a)).symm)),
      Finset.sum_image (fun a _ b _ hab ↦
        mmOdd_injective (by simpa [i₂] using (congrFun hab (mmOdd a)).symm))]
    simp only [i₁, i₂, mmKappa_even, mmKappa_odd, ← Finset.mul_sum]
  have hmean_sum : ∀ (i : Fin (2 * m) → Bool),
      (∑ α₁, (loheTensorMean (fun a ↦ tensorProdMatrices (U a)) (mixIdx i α₀ α₁) *
          star (tensorProdMatrices (U j) α₁) *
          tensorProdMatrices (U j) (mixIdx (fun r ↦ !(i r)) α₀ α₁) -
        tensorProdMatrices (U j) (mixIdx i α₀ α₁) *
          star (loheTensorMean (fun a ↦ tensorProdMatrices (U a)) α₁) *
          tensorProdMatrices (U j) (mixIdx (fun r ↦ !(i r)) α₀ α₁))) =
      ((N : ℂ)⁻¹) * ∑ k' : Fin N, ∑ α₁,
        (tensorProdMatrices (U k') (mixIdx i α₀ α₁) * star (tensorProdMatrices (U j) α₁) *
            tensorProdMatrices (U j) (mixIdx (fun r ↦ !(i r)) α₀ α₁) -
          tensorProdMatrices (U j) (mixIdx i α₀ α₁) * star (tensorProdMatrices (U k') α₁) *
            tensorProdMatrices (U j) (mixIdx (fun r ↦ !(i r)) α₀ α₁)) := fun i ↦ by
    have hN : (starRingEnd ℂ) (N : ℂ)⁻¹ = (N : ℂ)⁻¹ := by simp
    simp only [loheTensorMean_apply, Complex.star_def, map_mul, map_sum, hN, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun α₁ k' ↦ tensorProdMatrices (U j) (mixIdx i α₀ α₁) *
        ((N : ℂ)⁻¹ * (starRingEnd ℂ) (tensorProdMatrices (U k') α₁)) *
        tensorProdMatrices (U j) (mixIdx (fun r ↦ !(i r)) α₀ α₁)), ← Finset.sum_sub_distrib]
    have hpull : ∀ k' : Fin N, (∑ α₁, (N : ℂ)⁻¹ * tensorProdMatrices (U k') (mixIdx i α₀ α₁) *
          (starRingEnd ℂ) (tensorProdMatrices (U j) α₁) *
          tensorProdMatrices (U j) (mixIdx (fun r ↦ !(i r)) α₀ α₁) -
        ∑ α₁, tensorProdMatrices (U j) (mixIdx i α₀ α₁) *
          ((N : ℂ)⁻¹ * (starRingEnd ℂ) (tensorProdMatrices (U k') α₁)) *
          tensorProdMatrices (U j) (mixIdx (fun r ↦ !(i r)) α₀ α₁)) =
        (N : ℂ)⁻¹ * ∑ α₁, (tensorProdMatrices (U k') (mixIdx i α₀ α₁) *
            (starRingEnd ℂ) (tensorProdMatrices (U j) α₁) *
            tensorProdMatrices (U j) (mixIdx (fun r ↦ !(i r)) α₀ α₁) -
          tensorProdMatrices (U j) (mixIdx i α₀ α₁) *
            (starRingEnd ℂ) (tensorProdMatrices (U k') α₁) *
            tensorProdMatrices (U j) (mixIdx (fun r ↦ !(i r)) α₀ α₁)) := fun k' ↦ by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α₁ _ ↦ by ring
    simp_rw [hpull, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hrhs_expand : (∑ k : Fin m, ∏ p : Fin m,
      Function.update (U j) k (mmRhs B κ₁ κ₂ U j k) p (mmFst α₀ p) (mmSnd α₀ p)) =
      (∑ k : Fin m, ∏ p : Fin m,
        Function.update (U j) k (applyRank4 B j k (U j k)) p (mmFst α₀ p) (mmSnd α₀ p)) +
      (κ₁ : ℂ) * ∑ k : Fin m, ((N : ℂ)⁻¹ * ∑ k' : Fin N,
        ((∏ ℓ ∈ Finset.univ.erase k, ⟪U j ℓ, U k' ℓ⟫_ℂ) *
            tensorProdMatrices (Function.update (U j) k (U k' k * (U j k)ᴴ * U j k)) α₀ -
          (∏ ℓ ∈ Finset.univ.erase k, ⟪U k' ℓ, U j ℓ⟫_ℂ) *
            tensorProdMatrices (Function.update (U j) k (U j k * (U k' k)ᴴ * U j k)) α₀)) +
      (κ₂ : ℂ) * ∑ k : Fin m, ((N : ℂ)⁻¹ * ∑ k' : Fin N,
        ((∏ ℓ ∈ Finset.univ.erase k, ⟪U j ℓ, U k' ℓ⟫_ℂ) *
            tensorProdMatrices (Function.update (U j) k (U j k * (U j k)ᴴ * U k' k)) α₀ -
          (∏ ℓ ∈ Finset.univ.erase k, ⟪U k' ℓ, U j ℓ⟫_ℂ) *
            tensorProdMatrices (Function.update (U j) k (U j k * (U k' k)ᴴ * U j k)) α₀)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let R := ∏ p ∈ Finset.univ.erase k, U j p (mmFst α₀ p) (mmSnd α₀ p)
    have hupd : ∀ M : Matrix (d₁ k) (d₂ k) ℂ,
        (∏ p : Fin m, Function.update (U j) k M p (mmFst α₀ p) (mmSnd α₀ p)) =
        M (mmFst α₀ k) (mmSnd α₀ k) * R := fun M ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun p hp ↦
        by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
    have htp : ∀ (c₁ c₂ : Fin N → ℂ) (f₁ f₂ : Fin N → Matrix (d₁ k) (d₂ k) ℂ),
        (∑ k' : Fin N, (c₁ k' * tensorProdMatrices (Function.update (U j) k (f₁ k')) α₀ -
          c₂ k' * tensorProdMatrices (Function.update (U j) k (f₂ k')) α₀)) =
        (∑ k' : Fin N, (c₁ k' * f₁ k' (mmFst α₀ k) (mmSnd α₀ k) -
          c₂ k' * f₂ k' (mmFst α₀ k) (mmSnd α₀ k))) * R := fun c₁ c₂ f₁ f₂ ↦ by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
      simp only [tensorProdMatrices_apply, hupd]; ring
    rw [hupd (mmRhs B κ₁ κ₂ U j k), hupd (applyRank4 B j k (U j k)), mmRhs_apply]
    rw [htp (fun k' ↦ ∏ ℓ ∈ Finset.univ.erase k, ⟪U j ℓ, U k' ℓ⟫_ℂ)
        (fun k' ↦ ∏ ℓ ∈ Finset.univ.erase k, ⟪U k' ℓ, U j ℓ⟫_ℂ)
        (fun k' ↦ U k' k * (U j k)ᴴ * U j k) (fun k' ↦ U j k * (U k' k)ᴴ * U j k),
      htp (fun k' ↦ ∏ ℓ ∈ Finset.univ.erase k, ⟪U j ℓ, U k' ℓ⟫_ℂ)
        (fun k' ↦ ∏ ℓ ∈ Finset.univ.erase k, ⟪U k' ℓ, U j ℓ⟫_ℂ)
        (fun k' ↦ U j k * (U j k)ᴴ * U k' k) (fun k' ↦ U j k * (U k' k)ᴴ * U j k)]
    ring
  rw [hi_sum, hrhs_expand]
  simp_rw [hmean_sum, Finset.sum_sub_distrib, i₁, i₂, sum_tensorProdMatrices_even,
    sum_tensorProdMatrices_odd, ← Finset.sum_sub_distrib]
  ring

/-- Unconditional unnormalized tensor separability: any MM solution `U` yields a solution
`T t i = tensorProdMatrices (U t i)` to the Lohe tensor ODE with lifted frequency
`mmLiftFreqTensor B` and couplings `mmKappa κ₁ κ₂`, with no unit-norm hypothesis required. -/
theorem isLoheTensorSol_tensorProdMatrices_of_isMMSol
    [∀ p, DecidableEq (d₁ p)] [∀ p, DecidableEq (d₂ p)]
    {B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ} {κ₁ κ₂ : ℝ}
    {U : ℝ → Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ} (hU : IsMMSol B κ₁ κ₂ U) :
    IsLoheTensorSol (mmLiftFreqTensor B) (mmKappa κ₁ κ₂)
      (fun t i ↦ tensorProdMatrices (U t i)) := by
  rw [isLoheTensorSol_iff]
  refine ⟨conjTranspose_mmLiftFreqTensor hU.1, fun t ht ↦ ?_⟩
  rw [hasDerivWithinAt_pi]; intro j
  let toEuc : (((r : Fin (2 * m)) → mmDim d₁ d₂ r) → ℂ) →L[ℝ]
      EuclideanSpace ℂ ((r : Fin (2 * m)) → mmDim d₁ d₂ r) :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_toLp 2 _ }
  have hd := toEuc.hasFDerivAt.comp_hasDerivWithinAt t <| hasDerivWithinAt_tensorProdMatrices
    fun p ↦ hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hU.2 t ht) j) p
  have hd' : HasDerivWithinAt (fun r ↦ tensorProdMatrices (U r j))
      (∑ k : Fin m, tensorProdMatrices (Function.update (U t j) k (mmRhs B κ₁ κ₂ (U t) j k)))
      (Set.Ici 0) t := hd.congr_deriv rfl
  rwa [← loheTensorRhs_mmLiftFreqTensor_tensorProdMatrices] at hd'

/-- Normalized tensor separability: under the initial unit-norm assumption `∀ i p, ‖U 0 i p‖ = 1`,
the tensor-product trajectory `T t i = tensorProdMatrices (U t i)` solves the Lohe tensor ODE and
is quadratically separable for all `t ≥ 0`. -/
theorem isQuadraticallySeparable_of_isMMSol
    [∀ p, DecidableEq (d₁ p)] [∀ p, DecidableEq (d₂ p)]
    {B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ} {κ₁ κ₂ : ℝ}
    {U : ℝ → Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ} (hU : IsMMSol B κ₁ κ₂ U)
    (hU₀ : ∀ i p, ‖U 0 i p‖ = 1) :
    IsLoheTensorSol (mmLiftFreqTensor B) (mmKappa κ₁ κ₂) (fun t i ↦ tensorProdMatrices (U t i)) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), IsQuadraticallySeparable (fun i ↦ tensorProdMatrices (U t i)) :=
  ⟨isLoheTensorSol_tensorProdMatrices_of_isMMSol hU, fun t ht ↦
    (isQuadraticallySeparable_iff _).mpr
      ⟨U t, fun i p ↦ (norm_eq_of_isMMSol hU ht i p).trans (hU₀ i p), fun _ ↦ rfl⟩⟩

/-- Factorized tensor converse: every forward solution `T` to the Lohe tensor ODE with lifted
frequency `mmLiftFreqTensor B` (`(B j p)ᴴ = -B j p`), coupling `mmKappa κ₁ κ₂`, and unit-norm
factorized initial data `T 0 i = tensorProdMatrices (U₀ i)` factors for all `t ≥ 0` as
`T t i = tensorProdMatrices (U t i)` for a unique MM solution `U` starting at `U₀`. -/
theorem exists_isMMSol_tensorProdMatrices_of_isLoheTensorSol
    [∀ p, DecidableEq (d₁ p)] [∀ p, DecidableEq (d₂ p)]
    {B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ}
    (hB : ∀ j p, (B j p)ᴴ = -B j p) {κ₁ κ₂ : ℝ}
    {T : ℝ → Fin N → EuclideanSpace ℂ ((r : Fin (2 * m)) → mmDim d₁ d₂ r)}
    (hT : IsLoheTensorSol (mmLiftFreqTensor B) (mmKappa κ₁ κ₂) T)
    {U₀ : Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ}
    (hU₀ : ∀ i p, ‖U₀ i p‖ = 1) (hT₀ : ∀ i, T 0 i = tensorProdMatrices (U₀ i)) :
    ∃ U : ℝ → Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ,
      U 0 = U₀ ∧ IsMMSol B κ₁ κ₂ U ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i p, ‖U t i p‖ = 1) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, T t i = tensorProdMatrices (U t i)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), IsQuadraticallySeparable (T t)) := by
  obtain ⟨U, hU_init, hU_sol, _, _⟩ := existsUnique_isMMSol hB κ₁ κ₂ U₀
  have hT'_sol :=
    (isLoheTensorSol_iff _ _ _).mp (isLoheTensorSol_tensorProdMatrices_of_isMMSol hU_sol)
  have hT_sol := (isLoheTensorSol_iff _ _ _).mp hT
  have hT'_0 : (fun t i ↦ tensorProdMatrices (U t i)) 0 = T 0 :=
    funext fun i ↦ by simp only [hU_init, hT₀ i]
  have heq : Set.EqOn (fun t i ↦ tensorProdMatrices (U t i)) T (Set.Ici 0) :=
    eqOn_Ici_of_hasDerivWithinAt_loheTensorRhs hT'_sol.2 hT_sol.2 hT'_0
  refine ⟨U, hU_init, hU_sol, fun t ht i p ↦ ?_, fun t ht i ↦ (congrFun (heq ht) i).symm,
    fun t ht ↦ (isQuadraticallySeparable_iff _).mpr ?_⟩
  · rw [norm_eq_of_isMMSol hU_sol ht i p, hU_init]; exact hU₀ i p
  · exact ⟨U t, fun i p ↦ by rw [norm_eq_of_isMMSol hU_sol ht i p, hU_init]; exact hU₀ i p,
      fun i ↦ (congrFun (heq ht) i).symm⟩

end MMLiftEquiv

end Papers.arxiv_2103_17029
