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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lohe Tensor Model and Quadratically Separable States

Formalization of the rank-`m` complex Lohe tensor (LT) model and rank-`2m` interleaved
quadratically separable states (QSS) from Ha–Kim–Park
(*Existence and emergent dynamics of quadratically separable states to the Lohe tensor model*,
`arXiv:2103.17029`, Section 1).

## Main declarations

- **LT model (`Eq. (1.1)`)**: `mixIdx`, `loheTensorMean`, `loheTensorRhs`, `IsLoheTensorSol`,
  `re_inner_loheTensorRhs_eq_zero`, `norm_eq_of_isLoheTensorSol`, `contDiff_loheTensorRhs`,
  `eqOn_Ici_of_hasDerivWithinAt_loheTensorRhs`, `existsUnique_isLoheTensorSol`.
- **Interleaved tensor product & QSS (`Def 1.1`)**: `mmEven`, `mmOdd`, `mmEven_injective`,
  `mmOdd_injective`, `mmEven_ne_mmOdd`, `mmDim`, `mmFst`, `mmSnd`, `mmEquiv`, `mmFst_mixIdx`,
  `mmSnd_mixIdx`, `tensorProdMatrices`, `hasDerivWithinAt_tensorProdMatrices`,
  `inner_tensorProdMatrices`, `norm_tensorProdMatrices`, `IsQuadraticallySeparable`.

## Source correspondence

- `Eq. (1.1)` (`main.tex` ll. 121–128):
  `loheTensorMean`, `loheTensorRhs`, `IsLoheTensorSol`.
- `Def 1.1` (`main.tex` ll. 131–138):
  `tensorProdMatrices`, `IsQuadraticallySeparable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_17029

open scoped ComplexConjugate InnerProductSpace Matrix

universe u

/-! ### Shared Calculus, Matrix, and Inner-Product Helpers -/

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

private lemma hasDerivWithinAt_prod_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℂ} {f' : ι → ℂ} {u : Set ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivWithinAt (f i) (f' i) u t) :
    HasDerivWithinAt (fun r ↦ ∏ i ∈ s, f i r)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j t) u t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivWithinAt_const t u (1 : ℂ)
  | insert a s ha ih =>
    have hmul := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hfn : (fun r ↦ ∏ i ∈ insert a s, f i r) = f a * fun r ↦ ∏ i ∈ s, f i r :=
      funext fun r ↦ Finset.prod_insert ha
    rw [hfn]; refine hmul.congr_deriv ?_; rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have hsplit : (∑ i ∈ s, f' i * ∏ j ∈ (insert a s).erase i, f j t) =
        f a t * ∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : a ≠ i := fun h ↦ ha (h ▸ hi)
      have her : (insert a s).erase i = insert a (s.erase i) := by
        ext j; by_cases hj : j = a <;> simp [hj, hia]
      rw [her, Finset.prod_insert fun h ↦ ha (Finset.mem_of_mem_erase h)]; ring
    rw [hsplit]

/-! ### 1. Lohe Tensor Model -/

section LoheTensorDef
variable {m : ℕ} {d : Fin m → Type u}

/-- Componentwise index selector mixing `α₀` (at `false`) and `α₁` (at `true`). -/
def mixIdx (i : Fin m → Bool) (α₀ α₁ : (k : Fin m) → d k) : (k : Fin m) → d k :=
  fun k ↦ if i k then α₁ k else α₀ k

theorem mixIdx_apply (i : Fin m → Bool) (α₀ α₁ : (k : Fin m) → d k)
    (k : Fin m) : mixIdx i α₀ α₁ k = if i k then α₁ k else α₀ k := by
  unfold mixIdx; rfl

private def swapIdx (d : Fin m → Type u) (i : Fin m → Bool)
    (p : ((k : Fin m) → d k) × ((k : Fin m) → d k)) :
    ((k : Fin m) → d k) × ((k : Fin m) → d k) :=
  (mixIdx (fun k ↦ !(i k)) p.1 p.2, mixIdx i p.1 p.2)

private lemma swapIdx_involutive (d : Fin m → Type u) (i : Fin m → Bool) :
    Function.Involutive (swapIdx d i) := fun ⟨_, _⟩ ↦ by
  ext k <;> by_cases hk : i k <;> simp [swapIdx, mixIdx_apply, hk]

end LoheTensorDef

section LoheTensorMean
variable {N m : ℕ} {d : Fin m → Type u}

/-- Empirical mean tensor `N⁻¹ ∑ k, T k` for an `N`-agent ensemble of rank-`m` complex tensors. -/
noncomputable def loheTensorMean (T : Fin N → EuclideanSpace ℂ ((k : Fin m) → d k)) :
    EuclideanSpace ℂ ((k : Fin m) → d k) := ((N : ℂ)⁻¹) • ∑ k : Fin N, T k

theorem loheTensorMean_apply (T : Fin N → EuclideanSpace ℂ ((k : Fin m) → d k))
    (α : (k : Fin m) → d k) : loheTensorMean T α = (N : ℂ)⁻¹ * ∑ k : Fin N, T k α := by
  simp [loheTensorMean, PiLp.smul_apply, smul_eq_mul, Finset.sum_apply]

@[simp, grind =] theorem loheTensorMean_zero_count
    (T : Fin 0 → EuclideanSpace ℂ ((k : Fin m) → d k)) : loheTensorMean T = 0 := by
  simp [loheTensorMean]

@[simp] theorem loheTensorMean_const [NeZero N] (x : EuclideanSpace ℂ ((k : Fin m) → d k)) :
    loheTensorMean (fun _ : Fin N ↦ x) = x := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [loheTensorMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ N x, smul_smul, inv_mul_cancel₀ hN, one_smul]

end LoheTensorMean

section LoheTensorModel
variable {N m : ℕ} {d : Fin m → Type u} [∀ k, Fintype (d k)]

/-- Right-hand side of the rank-`m` complex Lohe tensor ODE for agent `j`. -/
noncomputable def loheTensorRhs
    (A : Fin N → Matrix ((k : Fin m) → d k) ((k : Fin m) → d k) ℂ) (κ : (Fin m → Bool) → ℝ)
    (T : Fin N → EuclideanSpace ℂ ((k : Fin m) → d k)) (j : Fin N) :
    EuclideanSpace ℂ ((k : Fin m) → d k) :=
  WithLp.toLp 2 fun α₀ ↦ (∑ α₁, A j α₀ α₁ * T j α₁) +
    ∑ i : Fin m → Bool, (κ i : ℂ) * ∑ α₁,
      (loheTensorMean T (mixIdx i α₀ α₁) * star (T j α₁) * T j (mixIdx (fun k ↦ !(i k)) α₀ α₁) -
        T j (mixIdx i α₀ α₁) * star (loheTensorMean T α₁) * T j (mixIdx (fun k ↦ !(i k)) α₀ α₁))

theorem loheTensorRhs_apply
    (A : Fin N → Matrix ((k : Fin m) → d k) ((k : Fin m) → d k) ℂ) (κ : (Fin m → Bool) → ℝ)
    (T : Fin N → EuclideanSpace ℂ ((k : Fin m) → d k)) (j : Fin N) (α₀ : (k : Fin m) → d k) :
    loheTensorRhs A κ T j α₀ = (∑ α₁, A j α₀ α₁ * T j α₁) +
      ∑ i : Fin m → Bool, (κ i : ℂ) * ∑ α₁,
        (loheTensorMean T (mixIdx i α₀ α₁) * star (T j α₁) *
            T j (mixIdx (fun k ↦ !(i k)) α₀ α₁) -
          T j (mixIdx i α₀ α₁) * star (loheTensorMean T α₁) *
            T j (mixIdx (fun k ↦ !(i k)) α₀ α₁)) := by
  unfold loheTensorRhs; rfl

/-- Forward solution predicate on `[0, ∞)` for the Lohe tensor ODE with skew-Hermitian
natural frequency tensors `(A j)ᴴ = -A j`. -/
def IsLoheTensorSol (A : Fin N → Matrix ((k : Fin m) → d k) ((k : Fin m) → d k) ℂ)
    (κ : (Fin m → Bool) → ℝ) (T : ℝ → Fin N → EuclideanSpace ℂ ((k : Fin m) → d k)) : Prop :=
  (∀ j, (A j)ᴴ = -A j) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt T (loheTensorRhs A κ (T t)) (Set.Ici 0) t

theorem isLoheTensorSol_iff
    (A : Fin N → Matrix ((k : Fin m) → d k) ((k : Fin m) → d k) ℂ) (κ : (Fin m → Bool) → ℝ)
    (T : ℝ → Fin N → EuclideanSpace ℂ ((k : Fin m) → d k)) :
    IsLoheTensorSol A κ T ↔ (∀ j, (A j)ᴴ = -A j) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt T (loheTensorRhs A κ (T t)) (Set.Ici 0) t := Iff.rfl

/-- Unconditional orthogonality `re ⟪T j, loheTensorRhs A κ T j⟫_ℂ = 0` for skew-Hermitian
natural frequencies `(A j)ᴴ = -A j` and arbitrary real couplings `κ`. -/
theorem re_inner_loheTensorRhs_eq_zero
    (A : Fin N → Matrix ((k : Fin m) → d k) ((k : Fin m) → d k) ℂ) (hA : ∀ j, (A j)ᴴ = -A j)
    (κ : (Fin m → Bool) → ℝ) (T : Fin N → EuclideanSpace ℂ ((k : Fin m) → d k)) (j : Fin N) :
    (⟪T j, loheTensorRhs A κ T j⟫_ℂ).re = 0 := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply', loheTensorRhs_apply, mul_add, Finset.sum_add_distrib,
    Complex.add_re]
  have hlin : (∑ x, (starRingEnd ℂ) (T j x) * ∑ x_1, A j x x_1 * T j x_1).re = 0 := by
    simp_rw [Finset.mul_sum]; exact re_sum_conj_mul_skewHermitian (hA j) (T j)
  rw [hlin, zero_add]
  have hcomm : (∑ x, (starRingEnd ℂ) (T j x) * ∑ i, (κ i : ℂ) * ∑ α₁,
      (loheTensorMean T (mixIdx i x α₁) * star (T j α₁) * T j (mixIdx (fun k ↦ !(i k)) x α₁) -
        T j (mixIdx i x α₁) * star (loheTensorMean T α₁) *
          T j (mixIdx (fun k ↦ !(i k)) x α₁))) =
      ∑ i, (κ i : ℂ) * ∑ α₀, star (T j α₀) * ∑ α₁,
        (loheTensorMean T (mixIdx i α₀ α₁) * star (T j α₁) *
            T j (mixIdx (fun k ↦ !(i k)) α₀ α₁) -
          T j (mixIdx i α₀ α₁) * star (loheTensorMean T α₁) *
            T j (mixIdx (fun k ↦ !(i k)) α₀ α₁)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α₀ _ ↦
      Finset.sum_congr rfl fun α₁ _ ↦ by simp only [RCLike.star_def]; ring
  rw [hcomm, Complex.re_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  let f₁ : ((k : Fin m) → d k) × ((k : Fin m) → d k) → ℂ := fun p ↦
    star (T j p.1) * loheTensorMean T (mixIdx i p.1 p.2) * star (T j p.2) *
      T j (mixIdx (fun k ↦ !(i k)) p.1 p.2)
  let f₂ : ((k : Fin m) → d k) × ((k : Fin m) → d k) → ℂ := fun p ↦
    star (T j p.1) * T j (mixIdx i p.1 p.2) * star (loheTensorMean T p.2) *
      T j (mixIdx (fun k ↦ !(i k)) p.1 p.2)
  have hsplit : (∑ α₀, star (T j α₀) * ∑ α₁,
      (loheTensorMean T (mixIdx i α₀ α₁) * star (T j α₁) *
          T j (mixIdx (fun k ↦ !(i k)) α₀ α₁) -
        T j (mixIdx i α₀ α₁) * star (loheTensorMean T α₁) *
          T j (mixIdx (fun k ↦ !(i k)) α₀ α₁))) = (∑ p, f₁ p) - ∑ p, f₂ p := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α₀ _ ↦ by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun α₁ _ ↦ by dsimp [f₁, f₂]; ring
  have hconj : ∑ p, f₁ p = star (∑ p, f₂ p) := by
    rw [← (swapIdx_involutive d i).bijective.sum_comp f₁, star_sum]
    refine Finset.sum_congr rfl fun ⟨α₀, α₁⟩ _ ↦ ?_
    have hf : mixIdx i (swapIdx d i (α₀, α₁)).1 (swapIdx d i (α₀, α₁)).2 = α₁ := by
      ext k; by_cases hk : i k <;> simp [swapIdx, mixIdx_apply, hk]
    have hs : mixIdx (fun k ↦ !(i k)) (swapIdx d i (α₀, α₁)).1
        (swapIdx d i (α₀, α₁)).2 = α₀ := by
      ext k; by_cases hk : i k <;> simp [swapIdx, mixIdx_apply, hk]
    dsimp [f₁, f₂]; rw [hf, hs]; simp only [swapIdx, map_mul, starRingEnd_self_apply]; ring
  rw [hsplit, hconj, Complex.sub_re, Complex.star_def, Complex.conj_re, sub_self, mul_zero]

/-- Conservation of Frobenius norms along any forward solution to the Lohe tensor ODE. -/
theorem norm_eq_of_isLoheTensorSol {A : Fin N → Matrix ((k : Fin m) → d k) ((k : Fin m) → d k) ℂ}
    {κ : (Fin m → Bool) → ℝ} {T : ℝ → Fin N → EuclideanSpace ℂ ((k : Fin m) → d k)}
    (hT : IsLoheTensorSol A κ T) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (j : Fin N) :
    ‖T t j‖ = ‖T 0 j‖ :=
  norm_sq_const_Ici_of_re_inner_zero
    (fun r hr ↦ (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt
      r (hT.2 r hr)) (fun r _ ↦ re_inner_loheTensorRhs_eq_zero A hT.1 κ (T r) j) ht

/-- Smoothness (`ContDiff ℝ 1`) of the Lohe tensor vector field `loheTensorRhs A κ`. -/
theorem contDiff_loheTensorRhs (A : Fin N → Matrix ((k : Fin m) → d k) ((k : Fin m) → d k) ℂ)
    (κ : (Fin m → Bool) → ℝ) : ContDiff ℝ 1 (loheTensorRhs A κ) := by
  refine contDiff_pi' fun j ↦ ?_
  let toEuc : (((k : Fin m) → d k) → ℂ) →L[ℝ] EuclideanSpace ℂ ((k : Fin m) → d k) :=
    (EuclideanSpace.equiv ((k : Fin m) → d k) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ
  change ContDiff ℝ 1 (toEuc ∘ fun T α₀ ↦ _)
  refine toEuc.contDiff.comp (contDiff_pi' fun α₀ ↦ ?_)
  have hcoord : ∀ k β, ContDiff ℝ 1
      (fun T : Fin N → EuclideanSpace ℂ ((r : Fin m) → d r) ↦ T k β) := fun k β ↦
    (((EuclideanSpace.proj (𝕜 := ℂ) β).restrictScalars ℝ).comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N ↦ EuclideanSpace ℂ ((r : Fin m) → d r)) k)).contDiff
  have hmean : ∀ β, ContDiff ℝ 1
      (fun T : Fin N → EuclideanSpace ℂ ((r : Fin m) → d r) ↦ loheTensorMean T β) := fun β ↦ by
    simp_rw [loheTensorMean_apply]; exact contDiff_const.mul (ContDiff.sum fun k _ ↦ hcoord k β)
  refine (ContDiff.sum fun α₁ _ ↦ contDiff_const.mul (hcoord j α₁)).add
    (ContDiff.sum fun i _ ↦ contDiff_const.mul (ContDiff.sum fun α₁ _ ↦ ?_))
  have hc : ContDiff ℝ 1 (fun z : ℂ ↦ star z) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff (n := 1)
  exact (((hmean _).mul (hc.comp (hcoord j α₁))).mul (hcoord j _)).sub
    (((hcoord j _).mul (hc.comp (hmean α₁))).mul (hcoord j _))

/-- Forward uniqueness on `Set.Ici 0` for the Lohe tensor ODE. -/
theorem eqOn_Ici_of_hasDerivWithinAt_loheTensorRhs
    {A : Fin N → Matrix ((k : Fin m) → d k) ((k : Fin m) → d k) ℂ} {κ : (Fin m → Bool) → ℝ}
    {T₁ T₂ : ℝ → Fin N → EuclideanSpace ℂ ((k : Fin m) → d k)}
    (h₁ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt T₁ (loheTensorRhs A κ (T₁ t)) (Set.Ici 0) t)
    (h₂ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt T₂ (loheTensorRhs A κ (T₂ t)) (Set.Ici 0) t)
    (h0 : T₁ 0 = T₂ 0) : Set.EqOn T₁ T₂ (Set.Ici 0) :=
  ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ (contDiff_loheTensorRhs A κ).contDiffOn
    (fun t ht ↦ ⟨Set.mem_univ _, h₁ t ht⟩) (fun t ht ↦ ⟨Set.mem_univ _, h₂ t ht⟩) h0

/-- Global forward existence and uniqueness on `[0, ∞)` for the Lohe tensor ODE
under skew-Hermitian natural frequency tensors `(A j)ᴴ = -A j`. -/
theorem existsUnique_isLoheTensorSol
    {A : Fin N → Matrix ((k : Fin m) → d k) ((k : Fin m) → d k) ℂ} (hA : ∀ j, (A j)ᴴ = -A j)
    (κ : (Fin m → Bool) → ℝ) (T₀ : Fin N → EuclideanSpace ℂ ((k : Fin m) → d k)) :
    ∃ T : ℝ → Fin N → EuclideanSpace ℂ ((k : Fin m) → d k),
      T 0 = T₀ ∧ IsLoheTensorSol A κ T ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt T (loheTensorRhs A κ (T t)) t) ∧
      ∀ S : ℝ → Fin N → EuclideanSpace ℂ ((k : Fin m) → d k),
        S 0 = T₀ → IsLoheTensorSol A κ S → Set.EqOn S T (Set.Ici 0) := by
  let E := Fin N → EuclideanSpace ℂ ((k : Fin m) → d k)
  let projj : Fin N → E →L[ℝ] EuclideanSpace ℂ ((k : Fin m) → d k) := fun j ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℂ ((k : Fin m) → d k)) j
  let W : E → ℝ := fun T ↦ ∑ j : Fin N, ‖T j‖ ^ 2
  let W' : E → E →L[ℝ] ℝ := fun T ↦ ∑ j : Fin N,
    ((2 : ℝ) • (Complex.reCLM.comp ((innerSL ℂ (T j)).restrictScalars ℝ))).comp (projj j)
  have hW : ∀ T ∈ (Set.univ : Set E), HasFDerivAt W (W' T) T := fun T _ ↦
    HasFDerivAt.fun_sum fun j _ ↦ by
      convert (hasFDerivAt_norm_sq_complex_euc (T j)).comp T (projj j).hasFDerivAt using 1
      rfl
  have hWv : ∀ T ∈ (Set.univ : Set E), W' T (loheTensorRhs A κ T) ≤ 0 := fun T _ ↦ by
    have hval : W' T (loheTensorRhs A κ T) =
        ∑ j : Fin N, 2 * (⟪T j, loheTensorRhs A κ T j⟫_ℂ).re := by
      simp only [W', sum_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
        Complex.reCLM_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
        projj]; rfl
    rw [hval, Finset.sum_eq_zero fun j _ ↦ by
      rw [re_inner_loheTensorRhs_eq_zero A hA κ T j, mul_zero]]
  have hK : IsCompact {T ∈ (Set.univ : Set E) |
      (0 : E →L[ℝ] ℝ) T = (0 : E →L[ℝ] ℝ) T₀ ∧ W T ≤ W T₀} := by
    rw [show {T ∈ (Set.univ : Set E) | (0 : E →L[ℝ] ℝ) T = (0 : E →L[ℝ] ℝ) T₀ ∧ W T ≤ W T₀} =
        {T : E | W T ≤ W T₀} from by ext T; simp]
    let e : E ≃ₜ (Fin N → ((k : Fin m) → d k) → ℂ) :=
      Homeomorph.piCongrRight fun _ ↦ (EuclideanSpace.equiv ((k : Fin m) → d k) ℂ).toHomeomorph
    have hclosed : IsClosed {T : E | W T ≤ W T₀} := isClosed_Iic.preimage
      (continuous_sum_univ Finset.univ (fun j (T : E) ↦ ‖T j‖ ^ 2)
        fun j _ ↦ ((continuous_apply j).norm).pow 2)
    have hsub : e '' {T : E | W T ≤ W T₀} ⊆
        Metric.closedBall (0 : Fin N → ((k : Fin m) → d k) → ℂ) (Real.sqrt (W T₀)) := by
      rintro y ⟨T, hT, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j; rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]; intro α
      have hle : ‖T j‖ ^ 2 ≤ W T :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg (‖T i‖)) (Finset.mem_univ j)
      exact le_of_sq_le_sq (((pow_le_pow_left₀ (norm_nonneg _)
        (PiLp.norm_apply_le (p := 2) (T j) α) 2).trans (hle.trans hT)).trans_eq
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm) (Real.sqrt_nonneg _)
    exact (e.isCompact_image).mp
      ((isCompact_closedBall _ _).of_isClosed_subset
        ((e.isClosed_image).mpr hclosed) hsub)
  obtain ⟨T, hT0, hT, huniq⟩ :=
    ODE.existsUnique_globalForward_of_lyapunov_compactSublevel isOpen_univ
      (contDiff_loheTensorRhs A κ).contDiffOn hW hWv 0 (fun _ _ ↦ rfl) (Set.mem_univ T₀) hK
  refine ⟨T, hT0, ⟨hA, fun t ht ↦ (hT t ht).2.2.2.hasDerivWithinAt⟩,
    fun t ht ↦ (hT t ht).2.2.2, fun S hS0 hS ↦ huniq S hS0 fun t ht ↦ ⟨Set.mem_univ _, hS.2 t ht⟩⟩

end LoheTensorModel

/-! ### 2. Rank-`2m` Interleaved Tensor Product & Quadratic Separability -/

section InterleavedTensor

/-- Even coordinate `2p` in `Fin (2 * m)` for matrix row index of factor `p`. -/
@[expose] def mmEven {m : ℕ} (p : Fin m) : Fin (2 * m) := ⟨2 * p.1, by omega⟩

/-- Odd coordinate `2p + 1` in `Fin (2 * m)` for matrix column index of factor `p`. -/
@[expose] def mmOdd {m : ℕ} (p : Fin m) : Fin (2 * m) := ⟨2 * p.1 + 1, by omega⟩

@[simp, grind =] theorem mmEven_val {m : ℕ} (p : Fin m) : (mmEven p).1 = 2 * p.1 := rfl
@[simp, grind =] theorem mmOdd_val {m : ℕ} (p : Fin m) : (mmOdd p).1 = 2 * p.1 + 1 := rfl

/-- Injectivity of the even index embedding `mmEven`. -/
theorem mmEven_injective {m : ℕ} : Function.Injective (mmEven (m := m)) := fun _ _ h ↦ by
  ext; have := congrArg Fin.val h; simp only [mmEven_val] at this; omega

/-- Injectivity of the odd index embedding `mmOdd`. -/
theorem mmOdd_injective {m : ℕ} : Function.Injective (mmOdd (m := m)) := fun _ _ h ↦ by
  ext; have := congrArg Fin.val h; simp only [mmOdd_val] at this; omega

/-- Disjointness of even and odd coordinates: `mmEven p ≠ mmOdd q`. -/
theorem mmEven_ne_mmOdd {m : ℕ} (p q : Fin m) : mmEven p ≠ mmOdd q := fun h ↦ by
  have := congrArg Fin.val h; simp only [mmEven_val, mmOdd_val] at this; omega

/-- Interleaved dimension family `(d₁ 0, d₂ 0, d₁ 1, d₂ 1, ...)` on `Fin (2 * m)`. -/
@[expose] def mmDim {m : ℕ} (d₁ d₂ : Fin m → Type u) (r : Fin (2 * m)) : Type u :=
  if r.1 % 2 = 0 then d₁ ⟨r.1 / 2, by have := r.isLt; omega⟩
  else d₂ ⟨r.1 / 2, by have := r.isLt; omega⟩

@[simp, grind =] theorem mmDim_mmEven {m : ℕ} (d₁ d₂ : Fin m → Type u) (p : Fin m) :
    mmDim d₁ d₂ (mmEven p) = d₁ p := by
  have hmod : (mmEven p).1 % 2 = 0 := by simp [Nat.mul_mod_right]
  have hhalf : (⟨(mmEven p).1 / 2, by have := (mmEven p).isLt; omega⟩ : Fin m) = p := by ext; simp
  simp only [mmDim, hmod, ite_true, hhalf]

@[simp, grind =] theorem mmDim_mmOdd {m : ℕ} (d₁ d₂ : Fin m → Type u) (p : Fin m) :
    mmDim d₁ d₂ (mmOdd p) = d₂ p := by
  have hmod : (mmOdd p).1 % 2 ≠ 0 := by simp
  have hhalf : (⟨(mmOdd p).1 / 2, by have := (mmOdd p).isLt; omega⟩ : Fin m) = p := by
    ext; simp; omega
  simp only [mmDim, hmod, ite_false, hhalf]

/-- `Fintype` instance on the interleaved rank-`2m` index coordinate type `mmDim d₁ d₂ r`. -/
noncomputable scoped instance instFintypeMmDim {m : ℕ} {d₁ d₂ : Fin m → Type u}
    [∀ p, Fintype (d₁ p)] [∀ p, Fintype (d₂ p)] (r : Fin (2 * m)) : Fintype (mmDim d₁ d₂ r) :=
  if h : r.1 % 2 = 0 then Fintype.ofEquiv (d₁ ⟨r.1 / 2, by have := r.isLt; omega⟩)
    (Equiv.cast (by simp only [mmDim, h, ite_true]))
  else Fintype.ofEquiv (d₂ ⟨r.1 / 2, by have := r.isLt; omega⟩)
    (Equiv.cast (by simp only [mmDim, h, ite_false]))

/-- Row coordinate of factor `p` extracted from a rank-`2m` multi-index `α`. -/
def mmFst {m : ℕ} {d₁ d₂ : Fin m → Type u} (α : (r : Fin (2 * m)) → mmDim d₁ d₂ r)
    (p : Fin m) : d₁ p := cast (mmDim_mmEven d₁ d₂ p) (α (mmEven p))

/-- Column coordinate of factor `p` extracted from a rank-`2m` multi-index `α`. -/
def mmSnd {m : ℕ} {d₁ d₂ : Fin m → Type u} (α : (r : Fin (2 * m)) → mmDim d₁ d₂ r)
    (p : Fin m) : d₂ p := cast (mmDim_mmOdd d₁ d₂ p) (α (mmOdd p))

/-- Equivalence between rank-`2m` interleaved multi-indices and `m`-tuples of matrix indices. -/
def mmEquiv {m : ℕ} (d₁ d₂ : Fin m → Type u) :
    ((r : Fin (2 * m)) → mmDim d₁ d₂ r) ≃ ((p : Fin m) → d₁ p × d₂ p) where
  toFun α p := (mmFst α p, mmSnd α p)
  invFun g r :=
    if h : r.1 % 2 = 0 then
      cast (by simp only [mmDim, h, ite_true]) (g ⟨r.1 / 2, by have := r.isLt; omega⟩).1
    else cast (by simp only [mmDim, h, ite_false]) (g ⟨r.1 / 2, by have := r.isLt; omega⟩).2
  left_inv α := by
    ext r; apply eq_of_heq; by_cases h : r.1 % 2 = 0
    · have hr : mmEven ⟨r.1 / 2, by have := r.isLt; omega⟩ = r := by ext; simp; omega
      simp only [h, dite_true, mmFst]
      exact (cast_heq _ _).trans ((cast_heq _ _).trans (by rw [hr]))
    · have hr : mmOdd ⟨r.1 / 2, by have := r.isLt; omega⟩ = r := by ext; simp; omega
      simp only [h, dite_false, mmSnd]
      exact (cast_heq _ _).trans ((cast_heq _ _).trans (by rw [hr]))
  right_inv g := by
    ext p <;> apply eq_of_heq
    · have hmod : (mmEven p).1 % 2 = 0 := by simp [Nat.mul_mod_right]
      have hhalf :
          (⟨(mmEven p).1 / 2, by have := (mmEven p).isLt; omega⟩ : Fin m) = p := by
        ext; simp
      simp only [mmFst, hmod, dite_true]
      exact (cast_heq _ _).trans ((cast_heq _ _).trans (by rw [hhalf]))
    · have hmod : (mmOdd p).1 % 2 ≠ 0 := by simp
      have hhalf :
          (⟨(mmOdd p).1 / 2, by have := (mmOdd p).isLt; omega⟩ : Fin m) = p := by
        ext; simp; omega
      simp only [mmSnd, hmod, dite_false]
      exact (cast_heq _ _).trans ((cast_heq _ _).trans (by rw [hhalf]))

theorem mmEquiv_apply {m : ℕ} (d₁ d₂ : Fin m → Type u)
    (α : (r : Fin (2 * m)) → mmDim d₁ d₂ r) (p : Fin m) :
    mmEquiv d₁ d₂ α p = (mmFst α p, mmSnd α p) := by unfold mmEquiv; rfl

@[simp, grind =] theorem mmFst_mmEquiv_symm {m : ℕ} (d₁ d₂ : Fin m → Type u)
    (g : (p : Fin m) → d₁ p × d₂ p) (p : Fin m) :
    mmFst ((mmEquiv d₁ d₂).symm g) p = (g p).1 :=
  congrArg Prod.fst (congrFun ((mmEquiv d₁ d₂).apply_symm_apply g) p)

@[simp, grind =] theorem mmSnd_mmEquiv_symm {m : ℕ} (d₁ d₂ : Fin m → Type u)
    (g : (p : Fin m) → d₁ p × d₂ p) (p : Fin m) :
    mmSnd ((mmEquiv d₁ d₂).symm g) p = (g p).2 :=
  congrArg Prod.snd (congrFun ((mmEquiv d₁ d₂).apply_symm_apply g) p)

@[simp, grind =] theorem mmFst_mixIdx {m : ℕ} {d₁ d₂ : Fin m → Type u} (i : Fin (2 * m) → Bool)
    (α₀ α₁ : (r : Fin (2 * m)) → mmDim d₁ d₂ r) (p : Fin m) :
    mmFst (mixIdx i α₀ α₁) p = if i (mmEven p) then mmFst α₁ p else mmFst α₀ p := by
  by_cases h : i (mmEven p) <;> simp [mmFst, mixIdx, h]

@[simp, grind =] theorem mmSnd_mixIdx {m : ℕ} {d₁ d₂ : Fin m → Type u} (i : Fin (2 * m) → Bool)
    (α₀ α₁ : (r : Fin (2 * m)) → mmDim d₁ d₂ r) (p : Fin m) :
    mmSnd (mixIdx i α₀ α₁) p = if i (mmOdd p) then mmSnd α₁ p else mmSnd α₀ p := by
  by_cases h : i (mmOdd p) <;> simp [mmSnd, mixIdx, h]

section TensorProd
variable {m : ℕ} {d₁ d₂ : Fin m → Type u}

/-- Rank-`2m` tensor product `U 0 ⊗ ... ⊗ U (m - 1)` in interleaved `EuclideanSpace`. -/
noncomputable def tensorProdMatrices (U : (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) :
    EuclideanSpace ℂ ((r : Fin (2 * m)) → mmDim d₁ d₂ r) :=
  WithLp.toLp 2 fun α ↦ ∏ p : Fin m, U p (mmFst α p) (mmSnd α p)

theorem tensorProdMatrices_apply (U : (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ)
    (α : (r : Fin (2 * m)) → mmDim d₁ d₂ r) :
    tensorProdMatrices U α = ∏ p : Fin m, U p (mmFst α p) (mmSnd α p) := by
  unfold tensorProdMatrices; rfl

section FrobeniusTensor

open scoped Matrix.Norms.Frobenius

private noncomputable def matrixEntryCLM (α β : Type*) [Fintype α] [Fintype β]
    (a : α) (b : β) : Matrix α β ℂ →L[ℝ] ℂ :=
  let lm : Matrix α β ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  LinearMap.mkContinuous lm 1 fun M ↦ by
    rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M a b

/-- Leibniz product rule for differentiating a time-dependent rank-`2m` tensor product
in function coordinates (`WithLp.ofLp`). -/
theorem hasDerivWithinAt_tensorProdMatrices [∀ p, Finite (d₁ p)] [∀ p, Finite (d₂ p)]
    {U : ℝ → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ}
    {U' : (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ} {s : Set ℝ} {t : ℝ}
    (hU : ∀ p, HasDerivWithinAt (fun r ↦ U r p) (U' p) s t) :
    HasDerivWithinAt (fun r ↦ (tensorProdMatrices (U r)).ofLp)
      ((∑ k : Fin m, tensorProdMatrices (Function.update (U t) k (U' k))).ofLp) s t := by
  have _ : ∀ p, Fintype (d₁ p) := fun p ↦ Fintype.ofFinite (d₁ p)
  have _ : ∀ p, Fintype (d₂ p) := fun p ↦ Fintype.ofFinite (d₂ p)
  have hpi : HasDerivWithinAt
      (fun r (α : (r' : Fin (2 * m)) → mmDim d₁ d₂ r') ↦
        ∏ p : Fin m, U r p (mmFst α p) (mmSnd α p))
      (fun α ↦ ∑ k : Fin m,
        ∏ p : Fin m, Function.update (U t) k (U' k) p (mmFst α p) (mmSnd α p)) s t := by
    rw [hasDerivWithinAt_pi]; intro α
    have hcoord : ∀ p : Fin m, HasDerivWithinAt (fun r ↦ U r p (mmFst α p) (mmSnd α p))
        (U' p (mmFst α p) (mmSnd α p)) s t := fun p ↦
      (matrixEntryCLM (d₁ p) (d₂ p) (mmFst α p) (mmSnd α p)).hasFDerivAt.comp_hasDerivWithinAt t
        (hU p)
    refine (hasDerivWithinAt_prod_finset Finset.univ fun p _ ↦ hcoord p).congr_deriv ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ
      (fun p ↦ Function.update (U t) k (U' k) p (mmFst α p) (mmSnd α p)) (Finset.mem_univ k),
      Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun p hp ↦
      by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
  refine hpi.congr_deriv ?_
  ext α; simp [WithLp.ofLp_sum, tensorProdMatrices_apply]

variable [∀ p, Fintype (d₁ p)] [∀ p, Fintype (d₂ p)]

/-- Multiplicativity of the `EuclideanSpace` inner product with the Frobenius inner product on
rank-`2m` tensor products of matrices. -/
theorem inner_tensorProdMatrices (U V : (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) :
    ⟪tensorProdMatrices U, tensorProdMatrices V⟫_ℂ = ∏ p : Fin m, ⟪U p, V p⟫_ℂ := by
  rw [PiLp.inner_apply]
  have hsum : (∑ α : (r : Fin (2 * m)) → mmDim d₁ d₂ r,
      ⟪tensorProdMatrices U α, tensorProdMatrices V α⟫_ℂ) =
      ∑ g : (p : Fin m) → d₁ p × d₂ p,
        ∏ p : Fin m, (starRingEnd ℂ) (U p (g p).1 (g p).2) * V p (g p).1 (g p).2 := by
    refine Fintype.sum_equiv (mmEquiv d₁ d₂) _ _ fun α ↦ ?_
    simp only [RCLike.inner_apply', tensorProdMatrices_apply, mmEquiv_apply, map_prod,
      Finset.prod_mul_distrib]
  rw [hsum, ← Fintype.prod_sum fun p (x : d₁ p × d₂ p) ↦
    (starRingEnd ℂ) (U p x.1 x.2) * V p x.1 x.2]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Matrix.frobenius_inner_eq_sum_conj_mul, Fintype.sum_prod_type]

/-- Multiplicativity of the Euclidean/Frobenius norm on rank-`2m` tensor products of matrices. -/
theorem norm_tensorProdMatrices (U : (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ) :
    ‖tensorProdMatrices U‖ = ∏ p : Fin m, ‖U p‖ := by
  have hsq : ‖tensorProdMatrices U‖ ^ 2 = (∏ p : Fin m, ‖U p‖) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_tensorProdMatrices]
    have hprod : (∏ p : Fin m, ⟪U p, U p⟫_ℂ) = ((∏ p : Fin m, ‖U p‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [inner_self_eq_norm_sq_to_K]; rfl
    rw [hprod, RCLike.re_to_complex, Complex.ofReal_re, Finset.prod_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun p _ ↦ norm_nonneg (U p))).mp hsq

/-- A rank-`2m` tensor ensemble `T` is quadratically separable if each `T i` factors as
`tensorProdMatrices (U i)` with unit Frobenius norms `‖U i p‖ = 1` for all `i` and `p`. -/
def IsQuadraticallySeparable {N : ℕ}
    (T : Fin N → EuclideanSpace ℂ ((r : Fin (2 * m)) → mmDim d₁ d₂ r)) : Prop :=
  ∃ U : Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ,
    (∀ i p, ‖U i p‖ = 1) ∧ ∀ i, T i = tensorProdMatrices (U i)

theorem isQuadraticallySeparable_iff {N : ℕ}
    (T : Fin N → EuclideanSpace ℂ ((r : Fin (2 * m)) → mmDim d₁ d₂ r)) :
    IsQuadraticallySeparable T ↔ ∃ U : Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ,
      (∀ i p, ‖U i p‖ = 1) ∧ ∀ i, T i = tensorProdMatrices (U i) := Iff.rfl

end FrobeniusTensor

end TensorProd

end InterleavedTensor

end Papers.arxiv_2103_17029
