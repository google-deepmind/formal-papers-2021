module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khodr Shamseddine, "On the analyticity of
   WLUD^\infty functions of one variable and WLUD^\infty functions of several variables in a
   complete non-Archimedean valued field", arXiv:2108.12933 (v2),
   https://arxiv.org/abs/2108.12933. Original paper copyright (c) 2021 Khodr Shamseddine,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2108_12933.HahnValuation
public import Papers.arxiv_2108_12933.SeveralVariablesDefs

import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2108_12933.SeveralVariablesCalculus
import Papers.arxiv_2108_12933.SeveralVariablesWLUD

/-!
# Multivariate Inverse and Implicit Function Theorems for WLUD Maps

This module formalizes the multivariate Inverse Function Theorem (``) and Implicit
Function Theorem for weakly locally uniformly differentiable (WLUD) maps over a complete
non-Archimedean ordered field `𝒩` with Archimedean skeleton group under standard Lean axioms,
following Section 2 of Khodr Shamseddine, *"On the analyticity of $\mathrm{WLUD}^\infty$ functions
of one variable and $\mathrm{WLUD}^\infty$ functions of several variables in a complete
non-Archimedean valued field"* (`arXiv:2108.12933v2`).

## Main declarations

* `Nonarchimedean.multivariate_inverse_function_theorem`: local invertibility, openness of image,
  WLUD regularity of the local inverse, and Jacobian matrix inversion formula
  `jacobianMatrix f (g t) = (jacobianMatrix g t)⁻¹` when `jacobianDet g t₀ ≠ 0`.
* `Nonarchimedean.implicit_function_theorem`: local implicit resolution
  `{t ∈ U | Φ t = 0} = {joinCoords hmn.le u (φ u) | u ∈ R}` by a WLUD map `φ` when
  `Φ t₀ = 0` and `tailJacobianDet hmn.le Φ t₀ ≠ 0`.

## Source correspondence

* Section 2, Inverse Function Theorem (``, lines 233–243 of `arXiv:2108.12933v2`).
* Section 2, Implicit Function Theorem (lines 252–267 of `arXiv:2108.12933v2`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2108_12933

open scoped _root_.Papers.arxiv_2108_12933.FiniteArchimedeanClass Nonarchimedean

namespace Nonarchimedean

section MultivariateInverseHelpers

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [TopologicalSpace 𝒩] [OrderTopology 𝒩]

omit [OrderTopology 𝒩] in
private lemma uniform_mv_linear_approx_around {n : ℕ}
    {g : (Fin n → 𝒩) → (Fin n → 𝒩)} {A : Set (Fin n → 𝒩)} {t₀ : Fin n → 𝒩} {η : 𝒩}
    (hg : IsWLUDMapAt g A t₀) (hη : 0 < η) :
    ∃ δ₁ > 0, maxBall t₀ δ₁ ⊆ A ∧
      (∀ t ∈ maxBall t₀ δ₁, IsFrechetDiffAt g t) ∧
      ∀ x ∈ maxBall t₀ δ₁, ∀ y ∈ maxBall t₀ δ₁,
        maxNorm (g y - g x - (jacobianMatrix g t₀).mulVec (y - x)) ≤ η * maxNorm (y - x) := by
  let J₀ := jacobianMatrix g t₀
  let K : 𝒩 := (n : 𝒩) * (n : 𝒩) * 6 + 1
  have hK : 0 < K := by positivity
  let ε₀ : 𝒩 := (η / 2) / K
  have hε₀ : 0 < ε₀ := div_pos (half_pos hη) hK
  rcases hg with ⟨_, _, U₀, _, _, hU₀A, hdiff₀, hb₀⟩
  rcases hb₀ ε₀ hε₀ with ⟨δ₀, hδ₀, hsub₀, hbound₀⟩
  let δ₁ := δ₀ / 2
  have hδ₁ : 0 < δ₁ := half_pos hδ₀
  have hsub₁ : maxBall t₀ δ₁ ⊆ maxBall t₀ δ₀ := maxBall_subset_maxBall (half_le_self hδ₀.le)
  refine ⟨δ₁, hδ₁, (hsub₁.trans hsub₀).trans hU₀A, fun t ht ↦ hdiff₀ t (hsub₀ (hsub₁ ht)),
    fun x hx y hy ↦ ?_⟩
  have h1 : maxNorm (g y - g x - frechetDeriv g x (y - x)) ≤ (η / 2) * maxNorm (y - x) := by
    have hε₀_le : ε₀ ≤ η / 2 := by
      have hK1 : 1 ≤ K := by
        dsimp [K]
        linarith [show (0 : 𝒩) ≤ (n : 𝒩) * (n : 𝒩) * 6 by positivity]
      exact div_le_self (half_pos hη).le hK1
    exact (hbound₀ x (hsub₁ hx) y (hsub₁ hy)).trans
      (mul_le_mul_of_nonneg_right hε₀_le (maxNorm_nonneg _))
  have h2 : maxNorm (frechetDeriv g x (y - x) - J₀.mulVec (y - x)) ≤ (η / 2) * maxNorm (y - x) := by
    rw [(hdiff₀ x (hsub₀ (hsub₁ hx))).frechetDeriv_apply_eq_mulVec, ← Matrix.sub_mulVec]
    refine (maxNorm_mulVec_le (jacobianMatrix g x - J₀) (y - x)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (maxNorm_nonneg _)
    have hentry : ∀ i j, |jacobianMatrix g x i j - J₀ i j| ≤ 6 * ε₀ := fun i j ↦
      abs_jacobianMatrix_sub_le_of_wlud_bound hδ₀ hsub₀ hdiff₀ hbound₀ hx i j
    have hsum : ∑ i : Fin n, ∑ j : Fin n, |jacobianMatrix g x i j - J₀ i j| ≤
        (n : 𝒩) * (n : 𝒩) * (6 * ε₀) := by
      calc ∑ i : Fin n, ∑ j : Fin n, |jacobianMatrix g x i j - J₀ i j|
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (6 * ε₀) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
        _ = (n : 𝒩) * ((n : 𝒩) * (6 * ε₀)) := by simp [nsmul_eq_mul]
        _ = (n : 𝒩) * (n : 𝒩) * (6 * ε₀) := by ring
    have hK_bound : (n : 𝒩) * (n : 𝒩) * (6 * ε₀) ≤ η / 2 := by
      calc (n : 𝒩) * (n : 𝒩) * (6 * ε₀) = ((n : 𝒩) * (n : 𝒩) * 6) * ε₀ := by ring
        _ ≤ K * ε₀ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hε₀.le
        _ = η / 2 := mul_div_cancel₀ _ hK.ne'
    exact hsum.trans hK_bound
  have hsplit : g y - g x - J₀.mulVec (y - x) =
      (g y - g x - frechetDeriv g x (y - x)) + (frechetDeriv g x (y - x) - J₀.mulVec (y - x)) := by
    abel
  rw [hsplit]
  calc maxNorm ((g y - g x - frechetDeriv g x (y - x)) +
        (frechetDeriv g x (y - x) - J₀.mulVec (y - x)))
      ≤ maxNorm (g y - g x - frechetDeriv g x (y - x)) +
          maxNorm (frechetDeriv g x (y - x) - J₀.mulVec (y - x)) := maxNorm_add_le _ _
    _ ≤ (η / 2) * maxNorm (y - x) + (η / 2) * maxNorm (y - x) := add_le_add h1 h2
    _ = η * maxNorm (y - x) := by ring

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma mv_inverse_remainder_bound {n : ℕ}
    {g : (Fin n → 𝒩) → (Fin n → 𝒩)} {u v : Fin n → 𝒩} {C_inv L_lip ε' : 𝒩}
    (hJu : jacobianDet g u ≠ 0) (hu_diff : IsFrechetDiffAt g u)
    (hJinv_bound : ∑ i : Fin n, ∑ j : Fin n, |(jacobianMatrix g u)⁻¹ i j| ≤ C_inv)
    (huv_le : maxNorm (v - u) ≤ L_lip * maxNorm (g v - g u))
    (hC : 0 ≤ C_inv) (hε' : 0 ≤ ε')
    (hrem : maxNorm (g v - g u - frechetDeriv g u (v - u)) ≤ ε' * maxNorm (v - u)) :
    maxNorm (v - u - (jacobianMatrix g u)⁻¹.mulVec (g v - g u)) ≤
      C_inv * L_lip * ε' * maxNorm (g v - g u) := by
  let Ju := jacobianMatrix g u
  have hJu_unit : IsUnit Ju.det := isUnit_iff_ne_zero.mpr hJu
  have hid : v - u - Ju⁻¹.mulVec (g v - g u) =
      -Ju⁻¹.mulVec (g v - g u - frechetDeriv g u (v - u)) := by
    have h1 : Ju⁻¹.mulVec (g v - g u - (jacobianMatrix g u).mulVec (v - u)) =
        Ju⁻¹.mulVec (g v - g u) - (v - u) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Ju hJu_unit,
        Matrix.one_mulVec]
    rw [hu_diff.frechetDeriv_apply_eq_mulVec, h1]
    abel
  rw [hid, maxNorm_neg]
  calc maxNorm (Ju⁻¹.mulVec (g v - g u - frechetDeriv g u (v - u)))
      ≤ (∑ i : Fin n, ∑ j : Fin n, |Ju⁻¹ i j|) *
          maxNorm (g v - g u - frechetDeriv g u (v - u)) := maxNorm_mulVec_le Ju⁻¹ _
    _ ≤ C_inv * (ε' * maxNorm (v - u)) :=
        mul_le_mul hJinv_bound hrem (maxNorm_nonneg _) hC
    _ ≤ C_inv * (ε' * (L_lip * maxNorm (g v - g u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huv_le hε') hC
    _ = C_inv * L_lip * ε' * maxNorm (g v - g u) := by ring

private lemma continuousAt_jacobianMatrix_inv {n : ℕ}
    {g : (Fin n → 𝒩) → (Fin n → 𝒩)} {A : Set (Fin n → 𝒩)} {t₀ : Fin n → 𝒩}
    (hg : IsWLUDMapAt g A t₀) (hdet : jacobianDet g t₀ ≠ 0) :
    ContinuousAt (fun t ↦ jacobianDet g t) t₀ ∧
      ∀ i j : Fin n, ContinuousAt (fun t ↦ (jacobianMatrix g t)⁻¹ i j) t₀ := by
  have hcont_entries : ContinuousAt (fun t ↦ jacobianMatrix g t) t₀ := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact hg.continuousAt_jacobian.2 i j
  have hcont_det : ContinuousAt (fun t ↦ jacobianDet g t) t₀ :=
    (continuous_id.matrix_det).continuousAt.comp hcont_entries
  refine ⟨hcont_det, fun i j ↦ ?_⟩
  have hcont_inv_det : ContinuousAt (fun t ↦ (jacobianDet g t)⁻¹) t₀ :=
    hcont_det.inv₀ hdet
  have hcont_adj : ContinuousAt (fun t ↦ (jacobianMatrix g t).adjugate i j) t₀ := by
    have h1 := (continuous_id.matrix_adjugate).continuousAt.comp hcont_entries
    exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.comp h1
  have h_eq : (fun t ↦ (jacobianMatrix g t)⁻¹ i j) =
      fun t ↦ (jacobianDet g t)⁻¹ * (jacobianMatrix g t).adjugate i j := by
    ext t
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    rfl
  rw [h_eq]
  exact hcont_inv_det.mul hcont_adj

private lemma isWLUDMapOn_affine_joinZero {n m : ℕ} (hmn : m ≤ n)
    (R : Set (Fin (n - m) → 𝒩)) (hR : IsOpen R) :
    IsWLUDMapOn (fun u : Fin (n - m) → 𝒩 ↦ joinCoords hmn u (0 : Fin m → 𝒩)) R := by
  let L : (Fin (n - m) → 𝒩) →ₗ[𝒩] (Fin n → 𝒩) :=
    (joinLinearMap hmn).comp (LinearMap.inl 𝒩 (Fin (n - m) → 𝒩) (Fin m → 𝒩))
  have hL : (fun u : Fin (n - m) → 𝒩 ↦ joinCoords hmn u (0 : Fin m → 𝒩)) = L := by
    ext u i
    rfl
  rw [hL]
  exact ⟨hR, fun u hu ↦ isWLUDMapAt_linearMap L hR hu⟩

omit [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩] [OrderTopology 𝒩] in
private lemma continuous_truncCoords {n m : ℕ} :
    Continuous (fun t : Fin n → 𝒩 ↦ truncCoords (m := m) t) := by
  apply continuous_pi
  intro i
  exact @continuous_apply (Fin n) (fun _ ↦ 𝒩) _ ⟨i.1, by omega⟩

end MultivariateInverseHelpers

section MultivariateCalculus

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [Archimedean (FiniteArchimedeanClass 𝒩)] [Nontrivial (FiniteArchimedeanClass 𝒩)]
  [UniformSpace 𝒩] [OrderTopology 𝒩] [IsUniformAddGroup 𝒩] [CompleteSpace 𝒩]

/-- Multivariate non-Archimedean Inverse Function Theorem (``): if `g` is `WLUD` on
`A` and `jacobianDet g t₀ ≠ 0` at `t₀ ∈ A`, then there exists an open neighborhood `Ω ⊆ A` of
`t₀` on which `g` is injective with open image `g '' Ω`, nonvanishing Jacobian determinant, and a
`WLUD` two-sided inverse `f` satisfying `jacobianMatrix f (g t) = (jacobianMatrix g t)⁻¹` for
all `t ∈ Ω`. -/
theorem multivariate_inverse_function_theorem {n : ℕ}
    {g : (Fin n → 𝒩) → (Fin n → 𝒩)} {A : Set (Fin n → 𝒩)} {t₀ : Fin n → 𝒩}
    (hg : IsWLUDMapOn g A) (ht₀ : t₀ ∈ A) (hg' : jacobianDet g t₀ ≠ 0) :
    ∃ Ω, IsOpen Ω ∧ t₀ ∈ Ω ∧ Ω ⊆ A ∧ Set.InjOn g Ω ∧ IsOpen (g '' Ω) ∧
      (∀ t ∈ Ω, jacobianDet g t ≠ 0) ∧
      ∃ f : (Fin n → 𝒩) → (Fin n → 𝒩),
        (∀ t ∈ Ω, f (g t) = t) ∧
        (∀ x ∈ g '' Ω, g (f x) = x ∧ f x ∈ Ω) ∧
        IsWLUDMapOn f (g '' Ω) ∧
        ∀ t ∈ Ω, jacobianMatrix f (g t) = (jacobianMatrix g t)⁻¹ := by
  let J₀ := jacobianMatrix g t₀
  have hJ₀_unit : IsUnit J₀.det := isUnit_iff_ne_zero.mpr hg'
  let M_inv : 𝒩 := ∑ i : Fin n, ∑ j : Fin n, |J₀⁻¹ i j|
  have hM_nonneg : 0 ≤ M_inv :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C_inv : 𝒩 := M_inv + 1
  have hC_pos : 0 < C_inv := by dsimp [C_inv]; linarith
  obtain ⟨η, hη_pos, hη_val, hη_lt⟩ := exists_pos_infinitesimal (𝒩 := 𝒩)
  have h1mη : 0 < 1 - η := by linarith
  have hhalf_le : (1 : 𝒩) / 2 ≤ 1 - η := by linarith
  obtain ⟨δ₁, hδ₁, hB₁_A, hB₁_diff, hB₁_lin⟩ :=
    uniform_mv_linear_approx_around (hg.2 t₀ ht₀) (div_pos hη_pos hC_pos)
  have h_lower_B₁ : ∀ x ∈ maxBall t₀ δ₁, ∀ y ∈ maxBall t₀ δ₁,
      maxNorm (y - x) ≤ (2 * C_inv) * maxNorm (g y - g x) := by
    intro x hx y hy
    have h1 : J₀⁻¹.mulVec (g y - g x - J₀.mulVec (y - x)) =
        J₀⁻¹.mulVec (g y - g x) - (y - x) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J₀ hJ₀_unit,
        Matrix.one_mulVec]
    have hsplit : y - x = J₀⁻¹.mulVec (g y - g x) -
        J₀⁻¹.mulVec (g y - g x - J₀.mulVec (y - x)) := by
      rw [h1]
      abel
    have htri : maxNorm (y - x) ≤ maxNorm (J₀⁻¹.mulVec (g y - g x)) +
        maxNorm (J₀⁻¹.mulVec (g y - g x - J₀.mulVec (y - x))) := by
      calc maxNorm (y - x) =
            maxNorm (J₀⁻¹.mulVec (g y - g x) + -J₀⁻¹.mulVec (g y - g x - J₀.mulVec (y - x))) := by
              conv_lhs => rw [hsplit, sub_eq_add_neg]
        _ ≤ maxNorm (J₀⁻¹.mulVec (g y - g x)) +
              maxNorm (-J₀⁻¹.mulVec (g y - g x - J₀.mulVec (y - x))) := maxNorm_add_le _ _
        _ = maxNorm (J₀⁻¹.mulVec (g y - g x)) +
              maxNorm (J₀⁻¹.mulVec (g y - g x - J₀.mulVec (y - x))) := by rw [maxNorm_neg]
    have hp1 : maxNorm (J₀⁻¹.mulVec (g y - g x)) ≤ C_inv * maxNorm (g y - g x) :=
      (maxNorm_mulVec_le J₀⁻¹ (g y - g x)).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C_inv]; linarith) (maxNorm_nonneg _))
    have hp2 : maxNorm (J₀⁻¹.mulVec (g y - g x - J₀.mulVec (y - x))) ≤
        η * maxNorm (y - x) := by
      calc maxNorm (J₀⁻¹.mulVec (g y - g x - J₀.mulVec (y - x)))
          ≤ C_inv * maxNorm (g y - g x - J₀.mulVec (y - x)) :=
            (maxNorm_mulVec_le J₀⁻¹ _).trans
              (mul_le_mul_of_nonneg_right (by dsimp [C_inv]; linarith) (maxNorm_nonneg _))
        _ ≤ C_inv * ((η / C_inv) * maxNorm (y - x)) :=
            mul_le_mul_of_nonneg_left (hB₁_lin x hx y hy) hC_pos.le
        _ = η * maxNorm (y - x) := by field_simp [hC_pos.ne']
    have hstep : (1 - η) * maxNorm (y - x) ≤ C_inv * maxNorm (g y - g x) := by linarith
    have hhalf : (1 / 2) * maxNorm (y - x) ≤ C_inv * maxNorm (g y - g x) :=
      (mul_le_mul_of_nonneg_right hhalf_le (maxNorm_nonneg _)).trans hstep
    linarith
  obtain ⟨hcont_det, hcont_inv⟩ := continuousAt_jacobianMatrix_inv (hg.2 t₀ ht₀) hg'
  have hdet_nhds : {t | jacobianDet g t ≠ 0} ∈ nhds t₀ :=
    hcont_det.preimage_mem_nhds (isOpen_ne.mem_nhds hg')
  have hinv_nhds : {t | ∀ i j, |(jacobianMatrix g t)⁻¹ i j| ≤ |J₀⁻¹ i j| + 1} ∈ nhds t₀ := by
    have heach : ∀ i j : Fin n,
        {t | |(jacobianMatrix g t)⁻¹ i j| ≤ |J₀⁻¹ i j| + 1} ∈ nhds t₀ := by
      intro i j
      have hIoo : Set.Ioo (J₀⁻¹ i j - 1) (J₀⁻¹ i j + 1) ∈ nhds (J₀⁻¹ i j) :=
        isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      refine Filter.mem_of_superset ((hcont_inv i j).preimage_mem_nhds hIoo) fun t ht ↦ ?_
      have hlt : |(jacobianMatrix g t)⁻¹ i j - J₀⁻¹ i j| < 1 :=
        abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have htri : |(jacobianMatrix g t)⁻¹ i j| ≤
          |J₀⁻¹ i j| + |(jacobianMatrix g t)⁻¹ i j - J₀⁻¹ i j| := by
        simpa [add_comm] using abs_add_le (J₀⁻¹ i j) ((jacobianMatrix g t)⁻¹ i j - J₀⁻¹ i j)
      exact htri.trans (by linarith [hlt])
    have hbi : (⋂ i ∈ (Finset.univ : Finset (Fin n)), ⋂ j ∈ (Finset.univ : Finset (Fin n)),
        {t | |(jacobianMatrix g t)⁻¹ i j| ≤ |J₀⁻¹ i j| + 1}) ∈ nhds t₀ :=
      (Filter.biInter_finset_mem Finset.univ).mpr fun i _ ↦
        (Filter.biInter_finset_mem Finset.univ).mpr fun j _ ↦ heach i j
    refine Filter.mem_of_superset hbi fun t ht i j ↦ ?_
    exact (Set.mem_iInter₂.mp ((Set.mem_iInter₂.mp ht) i (Finset.mem_univ i))) j (Finset.mem_univ j)
  rcases mem_nhds_pi_iff_exists_maxBall.mp (Filter.inter_mem hdet_nhds hinv_nhds) with
    ⟨δ₂, hδ₂, hball₂⟩
  let r_Ω : 𝒩 := min (δ₁ / 2) δ₂
  have hr_Ω : 0 < r_Ω := lt_min (half_pos hδ₁) hδ₂
  let Ω : Set (Fin n → 𝒩) := maxBall t₀ r_Ω
  have hΩ_open : IsOpen Ω := isOpen_maxBall t₀ r_Ω
  have ht₀Ω : t₀ ∈ Ω := self_mem_maxBall t₀ hr_Ω
  have hΩ_sub_B₁ : Ω ⊆ maxBall t₀ δ₁ :=
    maxBall_subset_maxBall ((min_le_left _ _).trans (half_le_self hδ₁.le))
  have hΩ_sub_A : Ω ⊆ A := hΩ_sub_B₁.trans hB₁_A
  have hΩ_det_ne : ∀ t ∈ Ω, jacobianDet g t ≠ 0 := fun t ht ↦
    (hball₂ (maxBall_subset_maxBall (min_le_right _ _) ht)).1
  let C_inv' : 𝒩 := M_inv + (n : 𝒩) * (n : 𝒩) + 1
  have hC'_pos : 0 < C_inv' := by dsimp [C_inv']; positivity
  have hΩ_inv_bound : ∀ t ∈ Ω,
      ∑ i : Fin n, ∑ j : Fin n, |(jacobianMatrix g t)⁻¹ i j| ≤ C_inv' := by
    intro t ht
    have hb := (hball₂ (maxBall_subset_maxBall (min_le_right _ _) ht)).2
    calc ∑ i : Fin n, ∑ j : Fin n, |(jacobianMatrix g t)⁻¹ i j|
        ≤ ∑ i : Fin n, ∑ j : Fin n, (|J₀⁻¹ i j| + 1) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by simpa [J₀] using hb i j
      _ = M_inv + (n : 𝒩) * (n : 𝒩) := by
          simp [M_inv, Finset.sum_add_distrib, nsmul_eq_mul]
      _ ≤ C_inv' := by dsimp [C_inv']; linarith
  have hinj : Set.InjOn g Ω := by
    intro x hx y hy hgxy
    have hlb := h_lower_B₁ x (hΩ_sub_B₁ hx) y (hΩ_sub_B₁ hy)
    rw [hgxy, sub_self, maxNorm_zero, mul_zero] at hlb
    exact (sub_eq_zero.mp (maxNorm_eq_zero_iff.mp
      (le_antisymm hlb (maxNorm_nonneg (y - x))))).symm
  have himg_open : IsOpen (g '' Ω) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨t₁, ht₁Ω, rfl⟩
    have ht₁_lt : maxNorm (t₁ - t₀) < r_Ω := mem_maxBall_iff.mp ht₁Ω
    let r : 𝒩 := (r_Ω - maxNorm (t₁ - t₀)) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    let ρ : 𝒩 := ((1 - η) / C_inv) * r
    have hρ_pos : 0 < ρ := mul_pos (div_pos h1mη hC_pos) hr_pos
    let B_bar : Set (Fin n → 𝒩) := {t | ∀ i, |t i - t₁ i| ≤ r}
    have hB_sub_Ω : B_bar ⊆ Ω := by
      intro z hz
      rw [mem_maxBall_iff]
      have hzr : maxNorm (z - t₁) ≤ r := (maxNorm_le_iff hr_pos.le).mpr hz
      have htri : maxNorm (z - t₀) ≤ maxNorm (z - t₁) + maxNorm (t₁ - t₀) :=
        maxNorm_sub_le z t₁ t₀
      dsimp [r] at hzr
      linarith
    refine ⟨maxBall (g t₁) ρ, fun w hw ↦ ?_, isOpen_maxBall (g t₁) ρ,
      self_mem_maxBall (g t₁) hρ_pos⟩
    let Φ : (Fin n → 𝒩) → (Fin n → 𝒩) := fun x ↦ x + J₀⁻¹.mulVec (w - g x)
    have hΦ_lip : ∀ x ∈ B_bar, ∀ y ∈ B_bar, ∀ i : Fin n,
        |Φ y i - Φ x i| ≤ η * Finset.univ.fold max 0 (fun j ↦ |y j - x j|) := by
      intro x hx y hy i
      have hid : Φ y - Φ x = -J₀⁻¹.mulVec (g y - g x - J₀.mulVec (y - x)) := by
        have h1 : J₀⁻¹.mulVec (g y - g x - J₀.mulVec (y - x)) =
            J₀⁻¹.mulVec (g y - g x) - (y - x) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J₀ hJ₀_unit,
            Matrix.one_mulVec]
        have h2 : Φ y - Φ x = (y - x) - J₀⁻¹.mulVec (g y - g x) := by
          dsimp [Φ]
          rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub]
          abel
        rw [h2, h1]
        abel
      have hnorm : maxNorm (Φ y - Φ x) ≤ η * maxNorm (y - x) := by
        rw [hid, maxNorm_neg]
        calc maxNorm (J₀⁻¹.mulVec (g y - g x - J₀.mulVec (y - x)))
            ≤ C_inv * maxNorm (g y - g x - J₀.mulVec (y - x)) :=
              (maxNorm_mulVec_le J₀⁻¹ _).trans
                (mul_le_mul_of_nonneg_right (by dsimp [C_inv]; linarith) (maxNorm_nonneg _))
          _ ≤ C_inv * ((η / C_inv) * maxNorm (y - x)) :=
              mul_le_mul_of_nonneg_left
                (hB₁_lin x (hΩ_sub_B₁ (hB_sub_Ω hx)) y (hΩ_sub_B₁ (hB_sub_Ω hy))) hC_pos.le
          _ = η * maxNorm (y - x) := by field_simp [hC_pos.ne']
      exact (abs_apply_le_maxNorm (Φ y - Φ x) i).trans hnorm
    have hΦ_maps : MapsTo Φ B_bar B_bar := by
      intro x hx
      change ∀ i, |Φ x i - t₁ i| ≤ r
      rw [← maxNorm_le_iff hr_pos.le]
      have ht₁_bar : t₁ ∈ B_bar := fun i ↦ by simpa using hr_pos.le
      have hcenter : maxNorm (Φ t₁ - t₁) ≤ (1 - η) * r := by
        have hsub : Φ t₁ - t₁ = J₀⁻¹.mulVec (w - g t₁) := by dsimp [Φ]; abel
        rw [hsub]
        calc maxNorm (J₀⁻¹.mulVec (w - g t₁))
            ≤ C_inv * maxNorm (w - g t₁) :=
              (maxNorm_mulVec_le J₀⁻¹ _).trans
                (mul_le_mul_of_nonneg_right (by dsimp [C_inv]; linarith) (maxNorm_nonneg _))
          _ ≤ C_inv * ρ := mul_le_mul_of_nonneg_left (mem_maxBall_iff.mp hw).le hC_pos.le
          _ = (1 - η) * r := by dsimp [ρ]; field_simp [hC_pos.ne']
      have hstep : maxNorm (Φ x - Φ t₁) ≤ η * maxNorm (x - t₁) := by
        rw [maxNorm_le_iff (mul_nonneg hη_pos.le (maxNorm_nonneg _))]
        intro i
        exact hΦ_lip t₁ ht₁_bar x hx i
      have hx_norm : maxNorm (x - t₁) ≤ r := (maxNorm_le_iff hr_pos.le).mpr hx
      calc maxNorm (Φ x - t₁) ≤ maxNorm (Φ x - Φ t₁) + maxNorm (Φ t₁ - t₁) :=
            maxNorm_sub_le (Φ x) (Φ t₁) t₁
        _ ≤ η * maxNorm (x - t₁) + (1 - η) * r := add_le_add hstep hcenter
        _ ≤ η * r + (1 - η) * r := by linarith [mul_le_mul_of_nonneg_left hx_norm hη_pos.le]
        _ = r := by ring
    obtain ⟨tStar, ⟨htStar_bar, htStar_fix⟩, -⟩ :=
      exists_fixedPoint_of_infinitesimal_contraction_pi t₁ hr_pos.le hη_pos.le hη_val Φ
        hΦ_maps hΦ_lip
    have hzero : J₀⁻¹.mulVec (w - g tStar) = 0 := by
      have h1 : Φ tStar - tStar = 0 := sub_eq_zero.mpr htStar_fix
      dsimp [Φ] at h1
      simpa using h1
    have hw_eq : w = g tStar := by
      have h1 := congr_arg J₀.mulVec hzero
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J₀ hJ₀_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact sub_eq_zero.mp h1
    exact ⟨tStar, hB_sub_Ω htStar_bar, hw_eq.symm⟩
  let f : (Fin n → 𝒩) → (Fin n → 𝒩) := Function.invFunOn g Ω
  have hf_left : ∀ t ∈ Ω, f (g t) = t := fun t ht ↦ hinj.leftInvOn_invFunOn ht
  have hf_right : ∀ x ∈ g '' Ω, g (f x) = x ∧ f x ∈ Ω := fun x hx ↦
    ⟨Function.invFunOn_eq hx, Function.invFunOn_mem hx⟩
  have hf_lip : ∀ x ∈ g '' Ω, ∀ y ∈ g '' Ω,
      maxNorm (f y - f x) ≤ (2 * C_inv) * maxNorm (y - x) := by
    intro x hx y hy
    have hlb := h_lower_B₁ (f x) (hΩ_sub_B₁ (hf_right x hx).2) (f y) (hΩ_sub_B₁ (hf_right y hy).2)
    simpa [C_inv, (hf_right x hx).1, (hf_right y hy).1] using hlb
  let L_const : 𝒩 := C_inv' * (2 * C_inv)
  have hL_pos : 0 < L_const := by dsimp [L_const]; positivity
  have hf_hasDiff : ∀ x ∈ g '' Ω,
      HasFrechetDerivAt f (Matrix.toLin' (jacobianMatrix g (f x))⁻¹) x := by
    intro x hx ε hε
    rcases mem_nhds_pi_iff_exists_maxBall.mp (himg_open.mem_nhds hx) with ⟨r₁, hr₁, hr₁_sub⟩
    let ε' : 𝒩 := ε / L_const
    have hε' : 0 < ε' := div_pos hε hL_pos
    rcases (hB₁_diff (f x) (hΩ_sub_B₁ (hf_right x hx).2)).hasFrechetDerivAt ε' hε' with
      ⟨δ₃, hδ₃, hb₃⟩
    refine ⟨min r₁ (δ₃ / (2 * C_inv)), lt_min hr₁ (div_pos hδ₃ (by positivity)), fun y hy ↦ ?_⟩
    have hy_img : y ∈ g '' Ω := hr₁_sub (hy.trans_le (min_le_left _ _))
    have hfy_dist : maxNorm (f y - f x) < δ₃ := by
      calc maxNorm (f y - f x) ≤ (2 * C_inv) * maxNorm (y - x) := hf_lip x hx y hy_img
        _ < (2 * C_inv) * (δ₃ / (2 * C_inv)) :=
            mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) (by positivity)
        _ = δ₃ := mul_div_cancel₀ δ₃ (by positivity)
    have huv_le : maxNorm (f y - f x) ≤ (2 * C_inv) * maxNorm (g (f y) - g (f x)) := by
      rw [(hf_right y hy_img).1, (hf_right x hx).1]
      exact hf_lip x hx y hy_img
    have hbound := mv_inverse_remainder_bound
      (hΩ_det_ne (f x) (hf_right x hx).2)
      (hB₁_diff (f x) (hΩ_sub_B₁ (hf_right x hx).2))
      (hΩ_inv_bound (f x) (hf_right x hx).2)
      huv_le hC'_pos.le hε'.le (hb₃ (f y) hfy_dist)
    rw [(hf_right y hy_img).1, (hf_right x hx).1] at hbound
    simpa [Matrix.toLin'_apply, L_const, ε', mul_div_cancel₀ _ hL_pos.ne'] using hbound
  have hf_jac_eq : ∀ t ∈ Ω, jacobianMatrix f (g t) = (jacobianMatrix g t)⁻¹ := by
    intro t ht
    have hgt_img : g t ∈ g '' Ω := ⟨t, ht, rfl⟩
    ext i j
    rw [jacobianMatrix_apply,
      ((hf_hasDiff (g t) hgt_img).hasPartialDerivAt i j).partialDeriv_eq,
      Matrix.toLin'_apply, hf_left t ht]
    rw [Matrix.mulVec, dotProduct]
    have hsum : (∑ k : Fin n, (jacobianMatrix g t)⁻¹ i k *
        (Pi.single j (1 : 𝒩) : Fin n → 𝒩) k) =
        ∑ k : Fin n, if k = j then (jacobianMatrix g t)⁻¹ i k else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    rw [hsum, Finset.sum_ite_eq']
    simp
  have hf_wlud : IsWLUDMapOn f (g '' Ω) := by
    refine ⟨himg_open, fun x₀ hx₀ ↦ ?_⟩
    refine ⟨himg_open, hx₀, g '' Ω, himg_open, hx₀, Subset.rfl,
      fun x hx ↦ (hf_hasDiff x hx).isFrechetDiffAt, fun ε hε ↦ ?_⟩
    rcases mem_nhds_pi_iff_exists_maxBall.mp (himg_open.mem_nhds hx₀) with ⟨r₀, hr₀, hr₀_sub⟩
    let ε' : 𝒩 := ε / L_const
    have hε' : 0 < ε' := div_pos hε hL_pos
    rcases hg.2 (f x₀) (hΩ_sub_A (hf_right x₀ hx₀).2) with ⟨_, _, _, _, _, _, _, hbf₁⟩
    rcases hbf₁ ε' hε' with ⟨δ₃, hδ₃, _, hbound₁⟩
    let δ : 𝒩 := min r₀ (δ₃ / (2 * C_inv))
    have hball_sub : maxBall x₀ δ ⊆ g '' Ω := fun z hz ↦
      hr₀_sub (hz.trans_le (min_le_left _ _))
    have hmap_δ₃ : ∀ z ∈ maxBall x₀ δ, f z ∈ maxBall (f x₀) δ₃ := by
      intro z hz
      rw [mem_maxBall_iff]
      calc maxNorm (f z - f x₀) ≤ (2 * C_inv) * maxNorm (z - x₀) := hf_lip x₀ hx₀ z (hball_sub hz)
        _ < (2 * C_inv) * (δ₃ / (2 * C_inv)) :=
            mul_lt_mul_of_pos_left (hz.trans_le (min_le_right _ _)) (by positivity)
        _ = δ₃ := mul_div_cancel₀ δ₃ (by positivity)
    refine ⟨δ, lt_min hr₀ (div_pos hδ₃ (by positivity)), hball_sub, fun x hx y hy ↦ ?_⟩
    have hx_img : x ∈ g '' Ω := hball_sub hx
    have hy_img : y ∈ g '' Ω := hball_sub hy
    have huv_le : maxNorm (f y - f x) ≤ (2 * C_inv) * maxNorm (g (f y) - g (f x)) := by
      rw [(hf_right y hy_img).1, (hf_right x hx_img).1]
      exact hf_lip x hx_img y hy_img
    have hbound := mv_inverse_remainder_bound
      (hΩ_det_ne (f x) (hf_right x hx_img).2)
      (hB₁_diff (f x) (hΩ_sub_B₁ (hf_right x hx_img).2))
      (hΩ_inv_bound (f x) (hf_right x hx_img).2)
      huv_le hC'_pos.le hε'.le (hbound₁ (f x) (hmap_δ₃ x hx) (f y) (hmap_δ₃ y hy))
    rw [(hf_right y hy_img).1, (hf_right x hx_img).1] at hbound
    rw [(hf_hasDiff x hx_img).frechetDeriv_eq]
    simpa [Matrix.toLin'_apply, L_const, ε', mul_div_cancel₀ _ hL_pos.ne'] using hbound
  exact ⟨Ω, hΩ_open, ht₀Ω, hΩ_sub_A, hinj, himg_open, hΩ_det_ne,
    f, hf_left, hf_right, hf_wlud, hf_jac_eq⟩

/-- Multivariate non-Archimedean Implicit Function Theorem: if `m < n`, `Φ` is `WLUD` on
`A`, `Φ t₀ = 0`, and `tailJacobianDet hmn.le Φ t₀ ≠ 0` at `t₀ ∈ A`, then there exist open
neighborhoods `U ⊆ A` of `t₀` and `R` of `truncCoords (m := m) t₀` and a `WLUD` map `φ` on `R`
such that `tailJacobianDet hmn.le Φ t ≠ 0` for all `t ∈ U` and
`{t ∈ U | Φ t = 0} = {joinCoords hmn.le u (φ u) | u ∈ R}`. -/
theorem implicit_function_theorem {n m : ℕ} (hmn : m < n)
    {Φ : (Fin n → 𝒩) → (Fin m → 𝒩)} {A : Set (Fin n → 𝒩)} {t₀ : Fin n → 𝒩}
    (hΦ : IsWLUDMapOn Φ A) (ht₀ : t₀ ∈ A) (hΦ₀ : Φ t₀ = 0)
    (hJ : tailJacobianDet hmn.le Φ t₀ ≠ 0) :
    ∃ U : Set (Fin n → 𝒩), ∃ R : Set (Fin (n - m) → 𝒩),
      ∃ φ : (Fin (n - m) → 𝒩) → (Fin m → 𝒩),
        IsOpen U ∧ t₀ ∈ U ∧ U ⊆ A ∧
        IsOpen R ∧ truncCoords (m := m) t₀ ∈ R ∧
        IsWLUDMapOn φ R ∧
        (∀ t ∈ U, tailJacobianDet hmn.le Φ t ≠ 0) ∧
        {t ∈ U | Φ t = 0} = {joinCoords hmn.le u (φ u) | u ∈ R} := by
  let G : (Fin n → 𝒩) → (Fin n → 𝒩) :=
    fun t ↦ joinCoords hmn.le (truncCoords (m := m) t) (Φ t)
  have hG_wlud : IsWLUDMapOn G A :=
    ⟨hΦ.1, fun t ht ↦ (isWLUDMapAt_truncCoords hΦ.1 ht).joinCoords hmn.le (hΦ.2 t ht)⟩
  have hG_det : jacobianDet G t₀ ≠ 0 := by
    rw [jacobianDet_joinCoords_truncCoords]
    exact hJ
  obtain ⟨Ω, hΩ_open, ht₀Ω, hΩ_sub_A, _, hGimg_open, hΩ_det_ne,
    F, hF_left, hF_right, hF_wlud, _⟩ :=
    multivariate_inverse_function_theorem hG_wlud ht₀ hG_det
  let u₀ : Fin (n - m) → 𝒩 := truncCoords (m := m) t₀
  have hGt₀ : G t₀ = joinCoords hmn.le u₀ (0 : Fin m → 𝒩) := by
    simp [G, u₀, hΦ₀]
  have hcenter_mem : joinCoords hmn.le u₀ (0 : Fin m → 𝒩) ∈ G '' Ω := by
    rw [← hGt₀]
    exact ⟨t₀, ht₀Ω, rfl⟩
  rcases mem_nhds_pi_iff_exists_maxBall.mp (hGimg_open.mem_nhds hcenter_mem) with
    ⟨δ_R, hδ_R, hR_ball⟩
  let R : Set (Fin (n - m) → 𝒩) := maxBall u₀ δ_R
  have hR_open : IsOpen R := isOpen_maxBall u₀ δ_R
  have hu₀R : u₀ ∈ R := self_mem_maxBall u₀ hδ_R
  have hR_maps : MapsTo (fun u : Fin (n - m) → 𝒩 ↦ joinCoords hmn.le u (0 : Fin m → 𝒩))
      R (G '' Ω) := by
    intro u hu
    apply hR_ball
    rw [mem_maxBall_iff] at hu ⊢
    have hdiff : joinCoords hmn.le u (0 : Fin m → 𝒩) - joinCoords hmn.le u₀ (0 : Fin m → 𝒩) =
        joinCoords hmn.le (u - u₀) (0 : Fin m → 𝒩) := by
      ext i
      by_cases hi : i.1 < n - m <;> simp [joinCoords_def, hi]
    rw [hdiff, maxNorm_joinCoords, maxNorm_zero, max_eq_left (maxNorm_nonneg _)]
    exact hu
  let φ : (Fin (n - m) → 𝒩) → (Fin m → 𝒩) :=
    fun u ↦ tailCoords hmn.le (F (joinCoords hmn.le u (0 : Fin m → 𝒩)))
  have hφ_wlud : IsWLUDMapOn φ R := by
    have h1 : IsWLUDMapOn (F ∘ fun u : Fin (n - m) → 𝒩 ↦ joinCoords hmn.le u (0 : Fin m → 𝒩)) R :=
      (isWLUDMapOn_affine_joinZero hmn.le R hR_open).comp hF_wlud hR_maps
    have h2 : IsWLUDMapOn (fun x : Fin n → 𝒩 ↦ tailCoords hmn.le x) Set.univ :=
      ⟨isOpen_univ, fun x _ ↦ isWLUDMapAt_tailCoords hmn.le isOpen_univ (Set.mem_univ x)⟩
    exact h1.comp h2 fun _ _ ↦ Set.mem_univ _
  let U : Set (Fin n → 𝒩) := Ω ∩ {t | truncCoords (m := m) t ∈ R}
  have hU_open : IsOpen U := hΩ_open.inter (hR_open.preimage continuous_truncCoords)
  have ht₀U : t₀ ∈ U := ⟨ht₀Ω, hu₀R⟩
  have hU_sub_A : U ⊆ A := Set.inter_subset_left.trans hΩ_sub_A
  have hU_det_ne : ∀ t ∈ U, tailJacobianDet hmn.le Φ t ≠ 0 := by
    intro t ht
    rw [← jacobianDet_joinCoords_truncCoords]
    exact hΩ_det_ne t ht.1
  refine ⟨U, R, φ, hU_open, ht₀U, hU_sub_A, hR_open, hu₀R, hφ_wlud, hU_det_ne, ?_⟩
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨htΩ, htuR⟩, hΦt⟩
    refine ⟨truncCoords (m := m) t, htuR, ?_⟩
    have hGt : G t = joinCoords hmn.le (truncCoords (m := m) t) (0 : Fin m → 𝒩) := by
      simp [G, hΦt]
    have hFt : F (joinCoords hmn.le (truncCoords (m := m) t) (0 : Fin m → 𝒩)) = t := by
      rw [← hGt]
      exact hF_left t htΩ
    dsimp [φ]
    rw [hFt, joinCoords_truncCoords_tailCoords]
  · rintro ⟨u, huR, rfl⟩
    let x : Fin n → 𝒩 := joinCoords hmn.le u (0 : Fin m → 𝒩)
    have hx_img : x ∈ G '' Ω := hR_maps huR
    obtain ⟨hGs, hsΩ⟩ := hF_right x hx_img
    have htrunc_Fs : truncCoords (m := m) (F x) = u := by
      have h1 := congr_arg (truncCoords (m := m)) hGs
      simpa [G, x] using h1
    have hΦ_Fs : Φ (F x) = 0 := by
      have h1 := congr_arg (tailCoords hmn.le) hGs
      simpa [G, x] using h1
    have hjoin_eq : joinCoords hmn.le u (φ u) = F x := by
      calc joinCoords hmn.le u (φ u) =
            joinCoords hmn.le (truncCoords (m := m) (F x)) (tailCoords hmn.le (F x)) := by
              rw [htrunc_Fs]
        _ = F x := joinCoords_truncCoords_tailCoords hmn.le (F x)
    rw [hjoin_eq]
    exact ⟨⟨hsΩ, show truncCoords (m := m) (F x) ∈ R by rwa [htrunc_Fs]⟩, hΦ_Fs⟩

end MultivariateCalculus

end Nonarchimedean

end Papers.arxiv_2108_12933
