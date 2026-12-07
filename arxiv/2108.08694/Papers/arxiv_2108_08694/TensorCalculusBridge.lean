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

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2108_08694.SkyrmeModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tensor Calculus Bridge: Cofactor Equivariance, Voss–Weyl Divergence, and Local Projection

Analytic and algebraic bridge for deriving the radial Euler–Lagrange equations of Appendices B.1
and B.2 of `arXiv:2108.08694v3` directly from the full Cartesian covariant PDE:

- **Cofactor orthogonal equivariance (`CofactorOrthogonal`)**: `skyrmeCofactorH_conj_orthogonal`
  proves `skyrmeCofactorH n d (Q * A * Qᵀ) = Q * skyrmeCofactorH n d A * Qᵀ` whenever `1 ≤ n`
  and `Q * Qᵀ = 1`.
- **Tangent matrix & Voss–Weyl divergence (`VossWeylDivergence`)**: right-inverse Jacobian
  `fderiv_rightInverse_eq_inv_metric_mul_transpose` (`J_Ψ = G⁻¹ Tᵀ`) and Clairaut-symmetry
  Voss–Weyl divergence formula `divergence_tangent_mul_eq_vossWeyl`.
- **Local `C²` sphere-constraint projection (`LocalSphereProjection`)**: neighborhood-level
  (`ContDiffOn ℝ 2 φ s` / `∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 φ y`) counterparts of
  `skyrmeField_inner_secondDeriv_eq_neg_strain` and `sphereConstraint_projection_cofactorH`
  valid on regular coordinate patches avoiding `r = 0` and angular poles.
-/

public section

noncomputable section

open Finset Set
open scoped ContDiff Matrix Topology InnerProductSpace

namespace Papers.arxiv_2108_08694

/-! ### 1. Orthogonal Conjugation Equivariance of `skyrmeCofactorH` -/

section CofactorOrthogonal

private lemma det_submatrix_id_eq_zero_of_not_injective {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    {p : Fin d → Fin d} (hp : ¬ Function.Injective p) :
    (Q.submatrix id p).det = 0 := by
  obtain ⟨c₁, c₂, heq, hne⟩ := Function.not_injective_iff.mp hp
  exact Matrix.det_zero_of_column_eq hne (fun r ↦ by simp [Matrix.submatrix_apply, heq])

private lemma det_submatrix_id_perm {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (α : Equiv.Perm (Fin d)) :
    (Q.submatrix id ⇑α).det = ((Equiv.Perm.sign α : ℤ) : ℝ) * Q.det := by
  simp [Matrix.det_permute', Equiv.Perm.sign]

/-- Orthogonal conjugation equivariance of `skyrmeCofactorH`: for `1 ≤ n` and any
`Q : Matrix (Fin d) (Fin d) ℝ` with `Q * Qᵀ = 1`,
`Matrix.of (skyrmeCofactorH n d (Q * A * Qᵀ)) = Q * Matrix.of (skyrmeCofactorH n d A) * Qᵀ`. -/
theorem skyrmeCofactorH_conj_orthogonal {n d : ℕ} (hn : 1 ≤ n)
    (Q A : Matrix (Fin d) (Fin d) ℝ) (hQ : Q * Qᵀ = 1) :
    Matrix.of (skyrmeCofactorH n d (Q * A * Qᵀ)) =
      Q * Matrix.of (skyrmeCofactorH n d A) * Qᵀ := by
  classical
  ext i₀ j₀
  by_cases hd0 : d = 0
  · subst hd0; exact Fin.elim0 i₀
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  let z0 : Fin d := ⟨0, hd⟩
  let P₁ : Finset (Fin d) :=
    (Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n)
  let P₂ : Finset (Fin d) :=
    (Finset.univ : Finset (Fin d)).filter (fun m ↦ n ≤ m.val)
  let F (σ τ : Equiv.Perm (Fin d)) (m : Fin d) (ab : Fin d × Fin d) : ℝ :=
    if m = z0 then (Q i₀ ab.1 * Q (σ z0) ab.1) * (Q j₀ ab.2 * Q (τ z0) ab.2)
    else if m.val < n then Q (σ m) ab.1 * A ab.1 ab.2 * Q (τ m) ab.2
    else if ab.1 = ab.2 then Q (σ m) ab.1 * Q (τ m) ab.1 else 0
  have hQ_dot : ∀ a b : Fin d, ∑ p : Fin d, Q a p * Q b p = if a = b then 1 else 0 := fun a b ↦ by
    have h := congrFun (congrFun hQ a) b
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hF_sum : ∀ (σ τ : Equiv.Perm (Fin d)) (m : Fin d),
      (∑ ab : Fin d × Fin d, F σ τ m ab) =
        if m = z0 then (if σ z0 = i₀ then (1 : ℝ) else 0) * (if τ z0 = j₀ then 1 else 0)
        else if m.val < n then (Q * A * Qᵀ) (σ m) (τ m)
        else if σ m = τ m then 1 else 0 := fun σ τ m ↦ by
    rw [Fintype.sum_prod_type]
    by_cases hm0 : m = z0
    · simp only [F, hm0, ↓reduceIte]
      have h1 : (∑ a : Fin d, ∑ b : Fin d, (Q i₀ a * Q (σ z0) a) * (Q j₀ b * Q (τ z0) b)) =
          (∑ a : Fin d, Q i₀ a * Q (σ z0) a) * (∑ b : Fin d, Q j₀ b * Q (τ z0) b) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [h1, hQ_dot i₀ (σ z0), hQ_dot j₀ (τ z0)]; simp only [eq_comm]
    · by_cases hmn : m.val < n
      · simp only [F, hm0, hmn, ↓reduceIte]
        have hQAQ : (Q * A * Qᵀ) (σ m) (τ m) =
            ∑ a : Fin d, ∑ b : Fin d, Q (σ m) a * A a b * Q (τ m) b := by
          rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        exact hQAQ.symm
      · simp only [F, hm0, hmn, ↓reduceIte]
        have hdiag : (∑ a : Fin d, ∑ b : Fin d,
            (if a = b then Q (σ m) a * Q (τ m) a else 0)) =
            ∑ a : Fin d, Q (σ m) a * Q (τ m) a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm])
            (fun ha ↦ (ha (Finset.mem_univ _)).elim)]
          simp
        rw [hdiag, hQ_dot]
  have hsplit_univ : (Finset.univ : Finset (Fin d)) = insert z0 (P₁ ∪ P₂) := by
    ext m; dsimp only [P₁, P₂, z0]
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff, Fin.ext_iff]
    omega
  have hz0_nmem : z0 ∉ P₁ ∪ P₂ := by simp [P₁, P₂, z0]; omega
  have hP12_disj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [P₁, P₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hprod_id : ∀ σ τ : Equiv.Perm (Fin d),
      (∏ m : Fin d, ∑ ab : Fin d × Fin d, F σ τ m ab) =
        if σ z0 = i₀ ∧ τ z0 = j₀ ∧ (∀ m : Fin d, n ≤ m.val → σ m = τ m) then
          ∏ m ∈ P₁, (Q * A * Qᵀ) (σ m) (τ m)
        else 0 := fun σ τ ↦ by
    simp_rw [hF_sum]
    have hP₁_ne : ∀ m ∈ P₁, m ≠ z0 ∧ m.val < n := fun m hm ↦ by
      simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [z0] at this; omega, hm.2⟩
    have hP₂_ne : ∀ m ∈ P₂, m ≠ z0 ∧ ¬ m.val < n := fun m hm ↦ by
      simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [z0] at this; omega, by omega⟩
    rw [hsplit_univ, Finset.prod_insert hz0_nmem, Finset.prod_union hP12_disj]
    simp only [↓reduceIte]
    have h1 : (∏ m ∈ P₁, if m = z0 then (if σ z0 = i₀ then (1 : ℝ) else 0) *
          (if τ z0 = j₀ then 1 else 0)
        else if m.val < n then (Q * A * Qᵀ) (σ m) (τ m) else if σ m = τ m then 1 else 0) =
        ∏ m ∈ P₁, (Q * A * Qᵀ) (σ m) (τ m) :=
      Finset.prod_congr rfl fun m hm ↦ by
        obtain ⟨hne, hlt⟩ := hP₁_ne m hm; simp only [hne, hlt, ↓reduceIte]
    have h2 : (∏ m ∈ P₂, if m = z0 then (if σ z0 = i₀ then (1 : ℝ) else 0) *
          (if τ z0 = j₀ then 1 else 0)
        else if m.val < n then (Q * A * Qᵀ) (σ m) (τ m) else if σ m = τ m then 1 else 0) =
        if ∀ m : Fin d, n ≤ m.val → σ m = τ m then 1 else 0 := by
      have hp2 : (∏ m ∈ P₂, if m = z0 then (if σ z0 = i₀ then (1 : ℝ) else 0) *
            (if τ z0 = j₀ then 1 else 0)
          else if m.val < n then (Q * A * Qᵀ) (σ m) (τ m) else if σ m = τ m then 1 else 0) =
          ∏ m ∈ P₂, (if σ m = τ m then (1 : ℝ) else 0) :=
        Finset.prod_congr rfl fun m hm ↦ by
          obtain ⟨hne, hnlt⟩ := hP₂_ne m hm; simp only [hne, hnlt, ↓reduceIte]
      rw [hp2]
      split_ifs with hall
      · refine Finset.prod_eq_one fun m hm ↦ ?_
        split_ifs with hm'
        · rfl
        · exact absurd (hall m (Finset.mem_filter.mp hm).2) hm'
      · push Not at hall; obtain ⟨m, hm, hne⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩) (by simp [hne])
    rw [h1, h2]
    by_cases hσ : σ z0 = i₀ <;> by_cases hτ : τ z0 = j₀ <;>
      by_cases hall : ∀ m : Fin d, n ≤ m.val → σ m = τ m <;> simp [hσ, hτ, hall]
  have hLHS : skyrmeCofactorH n d (Q * A * Qᵀ) i₀ j₀ =
      ∑ σ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ m : Fin d, ∑ ab : Fin d × Fin d, F σ τ m ab := by
    rw [skyrmeCofactorH_def]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [hprod_id]; dsimp only [P₁, z0]; split_ifs <;> simp
  let eFun : (Fin d → Fin d × Fin d) ≃ (Fin d → Fin d) × (Fin d → Fin d) :=
    { toFun := fun f ↦ (fun m ↦ (f m).1, fun m ↦ (f m).2)
      invFun := fun pq m ↦ (pq.1 m, pq.2 m)
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let K (p q : Fin d → Fin d) : ℝ :=
    Q i₀ (p z0) * Q j₀ (q z0) *
      (if ∀ m : Fin d, n ≤ m.val → p m = q m then (1 : ℝ) else 0) *
      ∏ m ∈ P₁, A (p m) (q m)
  have hF_split : ∀ (σ τ : Equiv.Perm (Fin d)) (p q : Fin d → Fin d),
      (∏ m : Fin d, F σ τ m (p m, q m)) =
        K p q * (∏ m : Fin d, Q (σ m) (p m)) * (∏ m : Fin d, Q (τ m) (q m)) := fun σ τ p q ↦ by
    have hL : (∏ m : Fin d, F σ τ m (p m, q m)) =
        ((Q i₀ (p z0) * Q (σ z0) (p z0)) * (Q j₀ (q z0) * Q (τ z0) (q z0))) *
          ((∏ m ∈ P₁, Q (σ m) (p m) * A (p m) (q m) * Q (τ m) (q m)) *
            (∏ m ∈ P₂, if p m = q m then Q (σ m) (p m) * Q (τ m) (p m) else 0)) := by
      rw [hsplit_univ, Finset.prod_insert hz0_nmem, Finset.prod_union hP12_disj]
      have hz0_eq : F σ τ z0 (p z0, q z0) =
          (Q i₀ (p z0) * Q (σ z0) (p z0)) * (Q j₀ (q z0) * Q (τ z0) (q z0)) := by
        simp [F]
      have hP1_f : (∏ m ∈ P₁, F σ τ m (p m, q m)) =
          ∏ m ∈ P₁, Q (σ m) (p m) * A (p m) (q m) * Q (τ m) (q m) :=
        Finset.prod_congr rfl fun m hm ↦ by
          have hm' := (Finset.mem_filter.mp hm).2
          have hne : m ≠ z0 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [z0] at this; omega
          simp [F, hne, hm'.2]
      have hP2_f : (∏ m ∈ P₂, F σ τ m (p m, q m)) =
          ∏ m ∈ P₂, if p m = q m then Q (σ m) (p m) * Q (τ m) (p m) else 0 :=
        Finset.prod_congr rfl fun m hm ↦ by
          have hm' := (Finset.mem_filter.mp hm).2
          have hne : m ≠ z0 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [z0] at this; omega
          have hnlt : ¬ m.val < n := by omega
          simp [F, hne, hnlt]
      rw [hz0_eq, hP1_f, hP2_f]
    have hP2_eq : (∏ m ∈ P₂, if p m = q m then Q (σ m) (p m) * Q (τ m) (p m) else 0) =
        (if ∀ m : Fin d, n ≤ m.val → p m = q m then (1 : ℝ) else 0) *
          ∏ m ∈ P₂, Q (σ m) (p m) * Q (τ m) (q m) := by
      split_ifs with hall
      · rw [one_mul]; refine Finset.prod_congr rfl fun m hm ↦ ?_
        have hpq := hall m (Finset.mem_filter.mp hm).2
        rw [ite_eq_left_of_eq_true _ _ (eq_true hpq), hpq]
      · rw [zero_mul]; push Not at hall; obtain ⟨m, hm, hne⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩) (by simp [hne])
    have hP1_eq : (∏ m ∈ P₁, Q (σ m) (p m) * A (p m) (q m) * Q (τ m) (q m)) =
        (∏ m ∈ P₁, A (p m) (q m)) *
          ((∏ m ∈ P₁, Q (σ m) (p m)) * (∏ m ∈ P₁, Q (τ m) (q m))) := by
      simp_rw [Finset.prod_mul_distrib]
      ring
    have hQ_prod : (∏ m : Fin d, Q (σ m) (p m)) * (∏ m : Fin d, Q (τ m) (q m)) =
        (Q (σ z0) (p z0) * Q (τ z0) (q z0)) *
          ((∏ m ∈ P₁, Q (σ m) (p m)) * (∏ m ∈ P₁, Q (τ m) (q m)) *
            ∏ m ∈ P₂, Q (σ m) (p m) * Q (τ m) (q m)) := by
      conv_lhs =>
        rw [hsplit_univ, Finset.prod_insert hz0_nmem, Finset.prod_union hP12_disj,
          Finset.prod_insert hz0_nmem, Finset.prod_union hP12_disj]
      simp_rw [Finset.prod_mul_distrib]; ring
    rw [hL, hP1_eq, hP2_eq]; dsimp only [K]
    rw [mul_assoc _ (∏ m : Fin d, Q (σ m) (p m)) (∏ m : Fin d, Q (τ m) (q m)), hQ_prod]; ring
  have hmid : skyrmeCofactorH n d (Q * A * Qᵀ) i₀ j₀ =
      ∑ p : Fin d → Fin d, ∑ q : Fin d → Fin d,
        K p q * (Q.submatrix id p).det * (Q.submatrix id q).det := by
    rw [hLHS]
    have h1 : ∀ σ τ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℝ) *
          (∏ m : Fin d, ∑ ab : Fin d × Fin d, F σ τ m ab) =
        ∑ p : Fin d → Fin d, ∑ q : Fin d → Fin d,
          K p q * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin d, Q (σ m) (p m)) *
            (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ m : Fin d, Q (τ m) (q m)) := fun σ τ ↦ by
      rw [Fintype.prod_sum]
      have he := Fintype.sum_equiv eFun
        (fun f ↦ ∏ m : Fin d, F σ τ m (f m))
        (fun pq ↦ ∏ m : Fin d, F σ τ m (pq.1 m, pq.2 m))
        (fun _ ↦ rfl)
      rw [he, Fintype.sum_prod_type, Finset.mul_sum]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hF_split σ τ p q]; push_cast; ring
    have hmove : (∑ σ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d),
        ∑ p : Fin d → Fin d, ∑ q : Fin d → Fin d,
          K p q * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin d, Q (σ m) (p m)) *
            (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ m : Fin d, Q (τ m) (q m))) =
        ∑ p : Fin d → Fin d, ∑ q : Fin d → Fin d,
          K p q * (∑ σ : Equiv.Perm (Fin d),
              ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin d, Q (σ m) (p m)) *
            (∑ τ : Equiv.Perm (Fin d),
              ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ m : Fin d, Q (τ m) (q m)) := by
      have h_in : ∀ σ : Equiv.Perm (Fin d),
          (∑ τ : Equiv.Perm (Fin d), ∑ p : Fin d → Fin d, ∑ q : Fin d → Fin d,
            K p q * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin d, Q (σ m) (p m)) *
              (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ m : Fin d, Q (τ m) (q m))) =
          ∑ p : Fin d → Fin d, ∑ τ : Equiv.Perm (Fin d), ∑ q : Fin d → Fin d,
            K p q * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin d, Q (σ m) (p m)) *
              (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ m : Fin d, Q (τ m) (q m)) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [h_in]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h_q : ∀ σ : Equiv.Perm (Fin d),
          (∑ τ : Equiv.Perm (Fin d), ∑ q : Fin d → Fin d,
            K p q * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin d, Q (σ m) (p m)) *
              (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ m : Fin d, Q (τ m) (q m))) =
          ∑ q : Fin d → Fin d, ∑ τ : Equiv.Perm (Fin d),
            K p q * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin d, Q (σ m) (p m)) *
              (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ m : Fin d, Q (τ m) (q m)) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [h_q]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      symm
      rw [Finset.mul_sum (a := K p q) (s := Finset.univ), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [h1]; rw [hmove]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hdp : (Q.submatrix id p).det =
        ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin d, Q (σ m) (p m) := by
      rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [Units.smul_def, zsmul_eq_mul]
    have hdq : (Q.submatrix id q).det =
        ∑ τ : Equiv.Perm (Fin d), ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ m : Fin d, Q (τ m) (q m) := by
      rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp [Units.smul_def, zsmul_eq_mul]
    rw [hdp, hdq]
  have hQdet : Q.det * Q.det = 1 := by
    calc Q.det * Q.det = Q.det * Qᵀ.det := by rw [Matrix.det_transpose]
      _ = (Q * Qᵀ).det := (Matrix.det_mul Q Qᵀ).symm
      _ = (1 : Matrix (Fin d) (Fin d) ℝ).det := by rw [hQ]
      _ = 1 := Matrix.det_one
  have hperm_sum : ∀ f : (Fin d → Fin d) → ℝ,
      (∑ p : Fin d → Fin d, f p * (Q.submatrix id p).det) =
        ∑ α : Equiv.Perm (Fin d), f α * (((Equiv.Perm.sign α : ℤ) : ℝ) * Q.det) := fun f ↦ by
    have hbij : (∑ p : Fin d → Fin d, f p * (Q.submatrix id p).det) =
        ∑ p ∈ (Finset.univ : Finset (Fin d → Fin d)).filter Function.Injective,
          f p * (Q.submatrix id p).det := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : Function.Injective p
      · simp [hp]
      · simp [hp, det_submatrix_id_eq_zero_of_not_injective Q hp]
    have heq : (∑ α : Equiv.Perm (Fin d), f α * (((Equiv.Perm.sign α : ℤ) : ℝ) * Q.det)) =
        ∑ p ∈ (Finset.univ : Finset (Fin d → Fin d)).filter Function.Injective,
          f p * (Q.submatrix id p).det := by
      refine Finset.sum_bij (fun (α : Equiv.Perm (Fin d)) _ ↦ (α : Fin d → Fin d))
        (fun α _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.injective⟩) ?_ ?_ ?_
      · intro α₁ _ α₂ _ h; exact Equiv.coe_fn_injective h
      · intro p hp
        exact ⟨Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr
          ⟨(Finset.mem_filter.mp hp).2, rfl⟩), Finset.mem_univ _, rfl⟩
      · intro α _; rw [det_submatrix_id_perm]
    exact hbij.trans heq.symm
  rw [Matrix.of_apply, hmid]
  have hsum_pq :
      (∑ p : Fin d → Fin d, ∑ q : Fin d → Fin d,
        K p q * (Q.submatrix id p).det * (Q.submatrix id q).det) =
      ∑ α : Equiv.Perm (Fin d), ∑ β : Equiv.Perm (Fin d),
        K α β * ((Equiv.Perm.sign α * Equiv.Perm.sign β : ℤ) : ℝ) := by
    have hinner : ∀ p : Fin d → Fin d,
        (∑ q : Fin d → Fin d, K p q * (Q.submatrix id p).det * (Q.submatrix id q).det) =
          ∑ β : Equiv.Perm (Fin d),
            (K p β * (Q.submatrix id p).det) * (((Equiv.Perm.sign β : ℤ) : ℝ) * Q.det) :=
      fun p ↦ hperm_sum (fun q ↦ K p q * (Q.submatrix id p).det)
    simp_rw [hinner]; rw [Finset.sum_comm]
    have houter : ∀ β : Equiv.Perm (Fin d),
        (∑ p : Fin d → Fin d,
          (K p β * (Q.submatrix id p).det) * (((Equiv.Perm.sign β : ℤ) : ℝ) * Q.det)) =
        ∑ α : Equiv.Perm (Fin d),
          (K α β * (((Equiv.Perm.sign β : ℤ) : ℝ) * Q.det)) *
            (((Equiv.Perm.sign α : ℤ) : ℝ) * Q.det) := fun β ↦ by
      rw [← hperm_sum (fun p ↦ K p β * (((Equiv.Perm.sign β : ℤ) : ℝ) * Q.det))]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    simp_rw [houter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    calc (K α β * (((Equiv.Perm.sign β : ℤ) : ℝ) * Q.det)) *
          (((Equiv.Perm.sign α : ℤ) : ℝ) * Q.det)
        = K α β * ((Equiv.Perm.sign α : ℤ) : ℝ) * ((Equiv.Perm.sign β : ℤ) : ℝ) *
            (Q.det * Q.det) := by ring
      _ = K α β * ((Equiv.Perm.sign α * Equiv.Perm.sign β : ℤ) : ℝ) := by
          rw [hQdet]; push_cast; ring
  rw [hsum_pq]
  have hRHS : (Q * Matrix.of (skyrmeCofactorH n d A) * Qᵀ) i₀ j₀ =
      ∑ α : Equiv.Perm (Fin d), ∑ β : Equiv.Perm (Fin d),
        K α β * ((Equiv.Perm.sign α * Equiv.Perm.sign β : ℤ) : ℝ) := by
    calc (Q * Matrix.of (skyrmeCofactorH n d A) * Qᵀ) i₀ j₀
        = ∑ j : Fin d, (∑ i : Fin d, Q i₀ i * skyrmeCofactorH n d A i j) * Q j₀ j := by
          rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_apply, Matrix.transpose_apply]; rfl
      _ = ∑ j : Fin d, ∑ i : Fin d, ∑ α : Equiv.Perm (Fin d), ∑ β : Equiv.Perm (Fin d),
            Q i₀ i * (if α z0 = i ∧ β z0 = j ∧ (∀ m : Fin d, n ≤ m.val → α m = β m) then
              ((Equiv.Perm.sign α * Equiv.Perm.sign β : ℤ) : ℝ) * ∏ m ∈ P₁, A (α m) (β m)
            else 0) * Q j₀ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [skyrmeCofactorH_def, Finset.mul_sum, Finset.sum_mul]; rfl
      _ = ∑ α : Equiv.Perm (Fin d), ∑ β : Equiv.Perm (Fin d),
            K α β * ((Equiv.Perm.sign α * Equiv.Perm.sign β : ℤ) : ℝ) := by
          rw [Finset.sum_comm]
          have hi_sum : ∀ i : Fin d,
              (∑ j : Fin d, ∑ α : Equiv.Perm (Fin d), ∑ β : Equiv.Perm (Fin d),
                Q i₀ i * (if α z0 = i ∧ β z0 = j ∧ (∀ m : Fin d, n ≤ m.val → α m = β m) then
                  ((Equiv.Perm.sign α * Equiv.Perm.sign β : ℤ) : ℝ) * ∏ m ∈ P₁, A (α m) (β m)
                else 0) * Q j₀ j) =
              ∑ α : Equiv.Perm (Fin d), ∑ β : Equiv.Perm (Fin d),
                if α z0 = i ∧ (∀ m : Fin d, n ≤ m.val → α m = β m) then
                  Q i₀ i * Q j₀ (β z0) * ((Equiv.Perm.sign α * Equiv.Perm.sign β : ℤ) : ℝ) *
                    ∏ m ∈ P₁, A (α m) (β m)
                else 0 := fun i ↦ by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [Finset.sum_eq_single (β z0)
              (fun j _ hj ↦ by simp [hj.symm])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
            by_cases hA : α z0 = i ∧ β z0 = β z0 ∧ ∀ m : Fin d, n ≤ m.val → α m = β m
            · have hB : α z0 = i ∧ ∀ m : Fin d, n ≤ m.val → α m = β m := ⟨hA.1, hA.2.2⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true hA),
                ite_eq_left_of_eq_true _ _ (eq_true hB)]; ring
            · have hB : ¬ (α z0 = i ∧ ∀ m : Fin d, n ≤ m.val → α m = β m) :=
                fun h ↦ hA ⟨h.1, rfl, h.2⟩
              rw [ite_eq_right_of_eq_false _ _ (eq_false hA),
                ite_eq_right_of_eq_false _ _ (eq_false hB)]; ring
          calc (∑ i : Fin d, ∑ j : Fin d, ∑ α : Equiv.Perm (Fin d), ∑ β : Equiv.Perm (Fin d),
                Q i₀ i * (if α z0 = i ∧ β z0 = j ∧ (∀ m : Fin d, n ≤ m.val → α m = β m) then
                  ((Equiv.Perm.sign α * Equiv.Perm.sign β : ℤ) : ℝ) * ∏ m ∈ P₁, A (α m) (β m)
                else 0) * Q j₀ j)
              = ∑ i : Fin d, ∑ α : Equiv.Perm (Fin d), ∑ β : Equiv.Perm (Fin d),
                  if α z0 = i ∧ (∀ m : Fin d, n ≤ m.val → α m = β m) then
                    Q i₀ i * Q j₀ (β z0) * ((Equiv.Perm.sign α * Equiv.Perm.sign β : ℤ) : ℝ) *
                      ∏ m ∈ P₁, A (α m) (β m)
                  else 0 := Finset.sum_congr rfl fun i _ ↦ hi_sum i
            _ = ∑ α : Equiv.Perm (Fin d), ∑ β : Equiv.Perm (Fin d),
                  K α β * ((Equiv.Perm.sign α * Equiv.Perm.sign β : ℤ) : ℝ) := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
                rw [Finset.sum_eq_single (α z0)
                  (fun i _ hi ↦ by simp [hi.symm])
                  (fun h ↦ (h (Finset.mem_univ _)).elim)]
                dsimp only [K]
                by_cases hA : α z0 = α z0 ∧ ∀ m : Fin d, n ≤ m.val → α m = β m
                · have hB : ∀ m : Fin d, n ≤ m.val → α m = β m := hA.2
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hA),
                    ite_eq_left_of_eq_true _ _ (eq_true hB)]; ring
                · have hB : ¬ ∀ m : Fin d, n ≤ m.val → α m = β m := fun h ↦ hA ⟨rfl, h⟩
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hA),
                    ite_eq_right_of_eq_false _ _ (eq_false hB)]
                  ring
  exact hRHS.symm

end CofactorOrthogonal

/-! ### 2. Tangent Matrix, Inverse-Chart Jacobian, and Voss–Weyl Divergence -/

section VossWeylDivergence

/-- Column-indexed coordinate tangent matrix `T j k = (∂_{u_k} Φ(u)) j` of a map
`Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordTangentMatrix {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k ↦ fderiv ℝ Φ u (EuclideanSpace.single k 1) j

/-- Entry formula for `coordTangentMatrix`. -/
@[simp] theorem coordTangentMatrix_apply {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    coordTangentMatrix Φ u j k = fderiv ℝ Φ u (EuclideanSpace.single k 1) j := by
  rw [coordTangentMatrix]

private lemma ofLp_sum_apply {d : ℕ} (s : Finset (Fin d))
    (f : Fin d → EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ m : Fin d, v m • EuclideanSpace.single m (1 : ℝ) := by
  ext m
  rw [ofLp_sum_apply]
  simp [EuclideanSpace.single]

private lemma fderiv_coordTangentMatrix_symm {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} (hΦ : ContDiffAt ℝ 2 Φ u) (j k l : Fin d) :
    fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j k) u (EuclideanSpace.single l 1) =
      fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j l) u (EuclideanSpace.single k 1) := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ Φ) u :=
    (hΦ.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hev : ∀ m r : Fin d,
      fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j m) u (EuclideanSpace.single r 1) =
        fderiv ℝ (fderiv ℝ Φ) u (EuclideanSpace.single r 1) (EuclideanSpace.single m 1) j :=
    fun m r ↦ by
      let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
        (EuclideanSpace.proj j).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single m 1))
      have hcomp : HasFDerivAt (fun v ↦ ev (fderiv ℝ Φ v)) (ev.comp (fderiv ℝ (fderiv ℝ Φ) u)) u :=
        ev.hasFDerivAt.comp u hf1.hasFDerivAt
      change fderiv ℝ (fun v ↦ ev (fderiv ℝ Φ v)) u (EuclideanSpace.single r 1) = _
      rw [hcomp.fderiv]; rfl
  rw [hev k l, hev l k, (hΦ.isSymmSndFDerivAt (by simp)).eq]

private lemma hasFDerivAt_finset_prod {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (f' : ι → E →L[ℝ] ℝ) (x : E)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∏ i ∈ s, f i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • f' i) x := by
  induction s using Finset.induction_on with
  | empty => simp [hasFDerivAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hmul := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine hmul.congr_fderiv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [smul_smul, Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]

/-- Right-inverse Jacobian identity: if `Φ ∘ Ψ =ᶠ[𝓝 x] id` and `Tᵀ * T = Matrix.diagonal g` at
`u = Ψ x` with `g k * gInv k = 1`, then `(fderiv ℝ Ψ x (e_j)) k = gInv k * T j k`. -/
theorem fderiv_rightInverse_eq_inv_metric_mul_transpose {d : ℕ}
    {Φ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hinv : ∀ᶠ y in 𝓝 x, Φ (Ψ y) = y)
    (hΦ : DifferentiableAt ℝ Φ (Ψ x)) (hΨ : DifferentiableAt ℝ Ψ x)
    {g gInv : Fin d → ℝ}
    (hTT : (coordTangentMatrix Φ (Ψ x))ᵀ * (coordTangentMatrix Φ (Ψ x)) = Matrix.diagonal g)
    (hgInv : ∀ k, g k * gInv k = 1) (k j : Fin d) :
    fderiv ℝ Ψ x (EuclideanSpace.single j 1) k = gInv k * coordTangentMatrix Φ (Ψ x) j k := by
  let T := coordTangentMatrix Φ (Ψ x)
  let J : Matrix (Fin d) (Fin d) ℝ := fun r c ↦ fderiv ℝ Ψ x (EuclideanSpace.single c 1) r
  have hcomp : (fderiv ℝ Φ (Ψ x)).comp (fderiv ℝ Ψ x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    have h1 := (hΦ.hasFDerivAt.comp x hΨ.hasFDerivAt).congr_of_eventuallyEq
      (hinv.mono fun _ h ↦ h.symm)
    exact h1.unique (hasFDerivAt_id x)
  have hTJ : T * J = 1 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hvec : fderiv ℝ Ψ x (EuclideanSpace.single c 1) =
        ∑ m : Fin d, J m c • EuclideanSpace.single m (1 : ℝ) :=
      euclideanSpace_eq_sum_single (fderiv ℝ Ψ x (EuclideanSpace.single c 1))
    have hap := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
      L (EuclideanSpace.single c 1) r) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hap
    rw [hvec, map_sum, ofLp_sum_apply] at hap
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul] at hap
    have hsingle : (EuclideanSpace.single c (1 : ℝ)) r = if r = c then 1 else 0 := by
      simp [EuclideanSpace.single]
    rw [hsingle] at hap
    rw [← hap]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [T]; rw [coordTangentMatrix_apply]; ring
  have hleft : (Matrix.diagonal gInv * Tᵀ) * T = 1 := by
    rw [Matrix.mul_assoc, hTT]; ext a b
    by_cases hab : a = b
    · subst hab; simp [mul_comm (gInv a), hgInv a]
    · simp [hab]
  have hJ_eq : J = Matrix.diagonal gInv * Tᵀ := by
    calc J = 1 * J := (Matrix.one_mul J).symm
      _ = ((Matrix.diagonal gInv * Tᵀ) * T) * J := by rw [hleft]
      _ = (Matrix.diagonal gInv * Tᵀ) * (T * J) := Matrix.mul_assoc _ _ _
      _ = (Matrix.diagonal gInv * Tᵀ) * 1 := by rw [hTJ]
      _ = Matrix.diagonal gInv * Tᵀ := Matrix.mul_one _
  have hent := congrFun (congrFun hJ_eq k) j
  simpa [J, T] using hent

/-- **Voss–Weyl divergence identity** on a regular coordinate patch:
if `Φ ∘ Ψ =ᶠ[𝓝 x] id`, `Φ` is `C²` at `u = Ψ x`, `Ψ` is differentiable at `x`, `Tᵀ T = diag(g)`
in a neighborhood of `u` with `∀ l, 0 < g u l`, and `V` is differentiable at `u`, then
`∑ j, ∂_{x_j} (∑ k, T(Ψ y)_{jk} V(Ψ y)_k) = (√(∏ l, g u l))⁻¹ ∑ k, ∂_{u_k} (√(∏ l, g v l) V_k)`. -/
theorem divergence_tangent_mul_eq_vossWeyl {d : ℕ}
    {Φ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V g : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hinv : ∀ᶠ y in 𝓝 x, Φ (Ψ y) = y)
    (hΦ : ContDiffAt ℝ 2 Φ (Ψ x)) (hΨ : DifferentiableAt ℝ Ψ x)
    (hV : ∀ k, DifferentiableAt ℝ (fun v ↦ V v k) (Ψ x))
    (hg_eq : ∀ᶠ v in 𝓝 (Ψ x),
      (coordTangentMatrix Φ v)ᵀ * (coordTangentMatrix Φ v) = Matrix.diagonal (g v))
    (hg_pos : ∀ l, 0 < g (Ψ x) l) :
    ∑ j : Fin d, fderiv ℝ (fun y ↦ ∑ k : Fin d, coordTangentMatrix Φ (Ψ y) j k * V (Ψ y) k) x
        (EuclideanSpace.single j 1) =
      (Real.sqrt (∏ l : Fin d, g (Ψ x) l))⁻¹ *
        ∑ k : Fin d, fderiv ℝ (fun v ↦ Real.sqrt (∏ l : Fin d, g v l) * V v k) (Ψ x)
          (EuclideanSpace.single k 1) := by
  let u := Ψ x
  let T := coordTangentMatrix Φ u
  let gInv : Fin d → ℝ := fun k ↦ (g u k)⁻¹
  have hgInv : ∀ k, g u k * gInv k = 1 := fun k ↦ mul_inv_cancel₀ (hg_pos k).ne'
  have hTTu : Tᵀ * T = Matrix.diagonal (g u) := hg_eq.self_of_nhds
  have hTT_entry : ∀ a b : Fin d,
      ∑ j : Fin d, T j a * T j b = if a = b then g u a else 0 := fun a b ↦ by
    have h := congrFun (congrFun hTTu a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] using h
  have hf1 : DifferentiableAt ℝ (fderiv ℝ Φ) u :=
    (hΦ.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hT_diff : ∀ j k : Fin d, DifferentiableAt ℝ (fun v ↦ coordTangentMatrix Φ v j k) u :=
    fun j k ↦ by
      let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
        (EuclideanSpace.proj j).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single k 1))
      exact ev.differentiableAt.comp u hf1
  have hF_diff : ∀ j : Fin d,
      DifferentiableAt ℝ (fun v ↦ ∑ k : Fin d, coordTangentMatrix Φ v j k * V v k) u :=
    fun j ↦ DifferentiableAt.fun_sum fun k _ ↦ (hT_diff j k).mul (hV k)
  have hΨ_deriv := fun k j ↦ fderiv_rightInverse_eq_inv_metric_mul_transpose hinv
    (hΦ.differentiableAt (by decide)) hΨ hTTu hgInv k j
  have hΨ_decomp : ∀ j : Fin d,
      fderiv ℝ Ψ x (EuclideanSpace.single j 1) =
        ∑ l : Fin d, (gInv l * T j l) • EuclideanSpace.single l (1 : ℝ) := fun j ↦ by
    rw [euclideanSpace_eq_sum_single (fderiv ℝ Ψ x (EuclideanSpace.single j 1))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [hΨ_deriv l j]
  have hLHS : (∑ j : Fin d,
      fderiv ℝ (fun y ↦ ∑ k : Fin d, coordTangentMatrix Φ (Ψ y) j k * V (Ψ y) k) x
        (EuclideanSpace.single j 1)) =
      ∑ k : Fin d, fderiv ℝ (fun v ↦ V v k) u (EuclideanSpace.single k 1) +
      ∑ k : Fin d, (∑ l : Fin d, gInv l * ∑ j : Fin d, T j l *
          fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j k) u (EuclideanSpace.single l 1)) *
        V u k := by
    have hterm : ∀ j : Fin d,
        fderiv ℝ (fun y ↦ ∑ k : Fin d, coordTangentMatrix Φ (Ψ y) j k * V (Ψ y) k) x
          (EuclideanSpace.single j 1) =
        ∑ l : Fin d, gInv l * T j l * ∑ k : Fin d,
          (fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j k) u (EuclideanSpace.single l 1) * V u k +
            T j k * fderiv ℝ (fun v ↦ V v k) u (EuclideanSpace.single l 1)) := fun j ↦ by
      have hcomp := (hF_diff j).hasFDerivAt.comp x hΨ.hasFDerivAt
      change fderiv ℝ ((fun v ↦ ∑ k : Fin d, coordTangentMatrix Φ v j k * V v k) ∘ Ψ) x
          (EuclideanSpace.single j 1) = _
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hΨ_decomp j, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, smul_eq_mul]; congr 1
      have hsum_f : HasFDerivAt (fun v ↦ ∑ k : Fin d, coordTangentMatrix Φ v j k * V v k)
          (∑ k : Fin d, fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j k * V v k) u) u :=
        HasFDerivAt.fun_sum fun k _ ↦ ((hT_diff j k).mul (hV k)).hasFDerivAt
      rw [hsum_f.fderiv, sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul := (hT_diff j k).hasFDerivAt.mul (hV k).hasFDerivAt
      rw [show (fun v ↦ coordTangentMatrix Φ v j k * V v k) =
          (fun v ↦ coordTangentMatrix Φ v j k) * (fun v ↦ V v k) from rfl, hmul.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]; dsimp only [T, u]; ring
    have hsplit : (∑ j : Fin d,
        fderiv ℝ (fun y ↦ ∑ k : Fin d, coordTangentMatrix Φ (Ψ y) j k * V (Ψ y) k) x
          (EuclideanSpace.single j 1)) =
        (∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin d,
          gInv l * T j l *
            (fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j k) u (EuclideanSpace.single l 1) *
              V u k)) +
        (∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin d,
          gInv l * T j l *
            (T j k * fderiv ℝ (fun v ↦ V v k) u (EuclideanSpace.single l 1))) := by
      simp_rw [hterm, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have hA : (∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin d,
        gInv l * T j l * (T j k * fderiv ℝ (fun v ↦ V v k) u (EuclideanSpace.single l 1))) =
        ∑ k : Fin d, fderiv ℝ (fun v ↦ V v k) u (EuclideanSpace.single k 1) := by
      calc (∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin d, gInv l * T j l *
              (T j k * fderiv ℝ (fun v ↦ V v k) u (EuclideanSpace.single l 1)))
          = ∑ l : Fin d, ∑ k : Fin d, (gInv l * (∑ j : Fin d, T j l * T j k)) *
              fderiv ℝ (fun v ↦ V v k) u (EuclideanSpace.single l 1) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
        _ = ∑ k : Fin d, ∑ l : Fin d, (if l = k then (1 : ℝ) else 0) *
              fderiv ℝ (fun v ↦ V v k) u (EuclideanSpace.single l 1) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hTT_entry l k]; by_cases hlk : l = k
            · subst hlk; simp [mul_comm (gInv l), hgInv l]
            · simp [hlk]
        _ = ∑ k : Fin d, fderiv ℝ (fun v ↦ V v k) u (EuclideanSpace.single k 1) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
            simp
    have hB : (∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin d,
        gInv l * T j l *
          (fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j k) u (EuclideanSpace.single l 1) * V u k)) =
        ∑ k : Fin d, (∑ l : Fin d, gInv l * ∑ j : Fin d, T j l *
          fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j k) u (EuclideanSpace.single l 1)) * V u k := by
      rw [Finset.sum_comm]
      have h1 : ∀ l : Fin d, (∑ j : Fin d, ∑ k : Fin d, gInv l * T j l *
          (fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j k) u (EuclideanSpace.single l 1) *
            V u k)) =
          ∑ k : Fin d, (gInv l * ∑ j : Fin d, T j l *
            fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j k) u (EuclideanSpace.single l 1)) *
            V u k := fun l ↦ by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hsplit, add_comm, hA, hB]
  have hg_ev : ∀ l : Fin d, (fun v ↦ g v l) =ᶠ[𝓝 u]
      fun v ↦ ∑ j : Fin d, coordTangentMatrix Φ v j l ^ 2 := fun l ↦ by
    filter_upwards [hg_eq] with v hv
    have h := congrFun (congrFun hv l) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq] at h
    rw [← h]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hg_diff : ∀ l : Fin d, DifferentiableAt ℝ (fun v ↦ g v l) u := fun l ↦
    (DifferentiableAt.fun_sum fun j _ ↦ (hT_diff j l).pow 2).congr_of_eventuallyEq (hg_ev l)
  have hg_fderiv : ∀ l k : Fin d,
      fderiv ℝ (fun v ↦ g v l) u (EuclideanSpace.single k 1) =
        2 * ∑ j : Fin d, T j l *
          fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j l) u (EuclideanSpace.single k 1) :=
    fun l k ↦ by
    have hd_sum : HasFDerivAt (fun v ↦ ∑ j : Fin d, coordTangentMatrix Φ v j l ^ 2)
        (∑ j : Fin d, fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j l ^ 2) u) u :=
      HasFDerivAt.fun_sum fun j _ ↦ ((hT_diff j l).pow 2).hasFDerivAt
    rw [(hd_sum.congr_of_eventuallyEq (hg_ev l)).fderiv, sum_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq := ((hT_diff j l).hasFDerivAt.pow 2)
    rw [hsq.fderiv]; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
    dsimp only [T]; ring
  let P : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ∏ l : Fin d, g v l
  have hP_pos : 0 < P u := Finset.prod_pos fun l _ ↦ hg_pos l
  have hP_fderiv : HasFDerivAt P
      (∑ l : Fin d, (∏ m ∈ Finset.univ.erase l, g u m) • fderiv ℝ (fun v ↦ g v l) u) u :=
    hasFDerivAt_finset_prod Finset.univ (fun l v ↦ g v l)
      (fun l ↦ fderiv ℝ (fun v ↦ g v l) u) u (fun l _ ↦ (hg_diff l).hasFDerivAt)
  have hS_fderiv : HasFDerivAt (fun v ↦ Real.sqrt (P v))
      ((2 * Real.sqrt (P u))⁻¹ • fderiv ℝ P u) u := by
    have hs := (Real.hasDerivAt_sqrt hP_pos.ne').comp_hasFDerivAt u hP_fderiv
    refine hs.congr_fderiv ?_; rw [hP_fderiv.fderiv, one_div]
  have hS_diff : DifferentiableAt ℝ (fun v ↦ Real.sqrt (P v)) u := hS_fderiv.differentiableAt
  have hS_log : ∀ k : Fin d,
      (Real.sqrt (P u))⁻¹ *
          fderiv ℝ (fun v ↦ Real.sqrt (P v)) u (EuclideanSpace.single k 1) =
        ∑ l : Fin d, gInv l * ∑ j : Fin d, T j l *
          fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j k) u (EuclideanSpace.single l 1) :=
    fun k ↦ by
      rw [hS_fderiv.fderiv, smul_apply, smul_eq_mul, hP_fderiv.fderiv, sum_apply]
      have hfac : ∀ l : Fin d, (∏ m ∈ Finset.univ.erase l, g u m) = P u * gInv l := fun l ↦ by
        have hp : g u l * (∏ m ∈ Finset.univ.erase l, g u m) = P u :=
          Finset.mul_prod_erase Finset.univ (fun m ↦ g u m) (Finset.mem_univ l)
        rw [← hp, mul_comm (g u l), mul_assoc, hgInv l, mul_one]
      have hsq : Real.sqrt (P u) * Real.sqrt (P u) = P u := Real.mul_self_sqrt hP_pos.le
      have hS_ne : Real.sqrt (P u) ≠ 0 := (Real.sqrt_pos.mpr hP_pos).ne'
      simp_rw [smul_apply, smul_eq_mul, hfac, hg_fderiv _ k]
      have hcomb : (Real.sqrt (P u))⁻¹ * ((2 * Real.sqrt (P u))⁻¹ *
          ∑ l : Fin d, P u * gInv l * (2 * ∑ j : Fin d, T j l *
            fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j l) u (EuclideanSpace.single k 1))) =
          ∑ l : Fin d, gInv l * ∑ j : Fin d, T j l *
            fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j l) u (EuclideanSpace.single k 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hPu : P u * 2 = Real.sqrt (P u) * Real.sqrt (P u) * 2 := by rw [hsq]
        have hP_cancel : (Real.sqrt (P u))⁻¹ * ((2 * Real.sqrt (P u))⁻¹ * (P u * 2)) = 1 := by
          rw [hPu]; field_simp [hS_ne]
        calc (Real.sqrt (P u))⁻¹ * ((2 * Real.sqrt (P u))⁻¹ * (P u * gInv l *
              (2 * ∑ j : Fin d, T j l *
                fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j l) u (EuclideanSpace.single k 1))))
            = ((Real.sqrt (P u))⁻¹ * ((2 * Real.sqrt (P u))⁻¹ * (P u * 2))) *
                (gInv l * ∑ j : Fin d, T j l *
                  fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j l) u (EuclideanSpace.single k 1)) := by
              ring
          _ = gInv l * ∑ j : Fin d, T j l *
                fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j l) u (EuclideanSpace.single k 1) := by
              rw [hP_cancel, one_mul]
      rw [hcomb]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_coordTangentMatrix_symm hΦ j l k]
  have hRHS : (Real.sqrt (P u))⁻¹ *
      ∑ k : Fin d, fderiv ℝ (fun v ↦ Real.sqrt (P v) * V v k) u (EuclideanSpace.single k 1) =
      ∑ k : Fin d, fderiv ℝ (fun v ↦ V v k) u (EuclideanSpace.single k 1) +
      ∑ k : Fin d, (∑ l : Fin d, gInv l * ∑ j : Fin d, T j l *
          fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j k) u (EuclideanSpace.single l 1)) *
        V u k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul := (hS_diff.hasFDerivAt.mul (hV k).hasFDerivAt)
    rw [show (fun v ↦ Real.sqrt (P v) * V v k) =
        (fun v ↦ Real.sqrt (P v)) * (fun v ↦ V v k) from rfl, hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hS_ne : Real.sqrt (P u) ≠ 0 := (Real.sqrt_pos.mpr hP_pos).ne'
    calc (Real.sqrt (P u))⁻¹ * (Real.sqrt (P u) *
          fderiv ℝ (fun v ↦ V v k) u (EuclideanSpace.single k 1) +
          V u k * fderiv ℝ (fun v ↦ Real.sqrt (P v)) u (EuclideanSpace.single k 1))
        = ((Real.sqrt (P u))⁻¹ * Real.sqrt (P u)) *
            fderiv ℝ (fun v ↦ V v k) u (EuclideanSpace.single k 1) +
          ((Real.sqrt (P u))⁻¹ *
            fderiv ℝ (fun v ↦ Real.sqrt (P v)) u (EuclideanSpace.single k 1)) * V u k := by ring
      _ = fderiv ℝ (fun v ↦ V v k) u (EuclideanSpace.single k 1) +
          (∑ l : Fin d, gInv l * ∑ j : Fin d, T j l *
            fderiv ℝ (fun v ↦ coordTangentMatrix Φ v j k) u (EuclideanSpace.single l 1)) *
          V u k := by rw [inv_mul_cancel₀ hS_ne, one_mul, hS_log k]
  exact hLHS.trans hRHS.symm

end VossWeylDivergence

/-! ### 3. Local-Neighborhood Sphere-Constraint Projection -/

section LocalSphereProjection

private lemma differentiableAt_finset_prod {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Neighborhood-local second-order sphere-constraint identity (`impEq2`):
if `∀ y, ‖φ y‖ ^ 2 = 1` and `∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 φ y`, then
`∑ a, φ x a * ∂_j ∂_i φ x a = -(Jᵀ J)_{ij}`. -/
theorem skyrmeField_inner_secondDeriv_eq_neg_strain_of_nhds {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) {x : EuclideanSpace ℝ (Fin d)}
    (hC2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 φ y) (i j : Fin d) :
    ∑ a : Fin (d + 1),
        φ x a *
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single j 1) a =
      - Matrix.rightCauchyGreen (skyrmeJacobian φ x) i j := by
  have hC2x : ContDiffAt ℝ 2 φ x := hC2.self_of_nhds
  have hdiff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
    hC2.mono fun _ hy ↦ hy.differentiableAt (by decide)
  have hC1_fderiv : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hC2x.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  let vi : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let vj : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hdiff_di : DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y vi) x :=
    hC1_fderiv.clm_apply (differentiableAt_const vi)
  have hinner_zero : (fun y ↦ ⟪φ y, fderiv ℝ φ y vi⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hdiff_ev] with y hy
    rw [PiLp.inner_apply]
    have hy0 := skyrmeField_inner_deriv_eq_zero hsphere hy i
    simpa [vi, RCLike.inner_apply, conj_trivial, mul_comm] using hy0
  have hderiv_apply : fderiv ℝ (fun y ↦ ⟪φ y, fderiv ℝ φ y vi⟫_ℝ) x vj = 0 := by
    rw [hinner_zero.fderiv_eq, fderiv_const_apply]; rfl
  rw [fderiv_inner_apply (ℝ) hdiff_ev.self_of_nhds hdiff_di vj] at hderiv_apply
  have hprod : ⟪φ x, fderiv ℝ (fun y ↦ fderiv ℝ φ y vi) x vj⟫_ℝ =
      - ⟪fderiv ℝ φ x vj, fderiv ℝ φ x vi⟫_ℝ :=
    eq_neg_of_add_eq_zero_left hderiv_apply
  rw [PiLp.inner_apply] at hprod
  have hlhs : (∑ a : Fin (d + 1), φ x a * fderiv ℝ (fun y ↦ fderiv ℝ φ y vi) x vj a) =
      ∑ a : Fin (d + 1), ⟪φ x a, fderiv ℝ (fun y ↦ fderiv ℝ φ y vi) x vj a⟫_ℝ :=
    Finset.sum_congr rfl fun a _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hlhs, hprod, rightCauchyGreen_skyrmeJacobian_apply, real_inner_comm]

private lemma differentiableAt_skyrmeJacobian_entry_of_nhds {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin d)} (hC2 : ContDiffAt ℝ 2 φ x)
    (b : Fin (d + 1)) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ skyrmeJacobian φ y b i) x := by
  have hvi := ((hC2.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (EuclideanSpace.single i 1))
  rw [show (fun y ↦ skyrmeJacobian φ y b i) = fun y ↦ (EuclideanSpace.proj b :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) (fderiv ℝ φ y (EuclideanSpace.single i 1)) by
    ext y; rw [skyrmeJacobian_apply]; rfl]
  exact (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).differentiableAt.comp
    x hvi

private lemma fderiv_skyrmeJacobian_entry_of_nhds {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin d)} (hC2 : ContDiffAt ℝ 2 φ x)
    (v : EuclideanSpace ℝ (Fin d)) (b : Fin (d + 1)) (i : Fin d) :
    fderiv ℝ (fun y ↦ skyrmeJacobian φ y b i) x v =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x v b := by
  have hvi := ((hC2.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (EuclideanSpace.single i 1))
  let pb : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := EuclideanSpace.proj b
  have hcomp : HasFDerivAt (fun y ↦ skyrmeJacobian φ y b i)
      (pb.comp (fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x)) x := by
    convert pb.hasFDerivAt.comp x hvi.hasFDerivAt using 1
    ext y; rw [Function.comp_apply, skyrmeJacobian_apply]; rfl
  rw [hcomp.fderiv]; rfl

/-- Local-neighborhood specialization of `sphereConstraint_projection_cofactorH`:
if `∀ y, ‖φ y‖ ^ 2 = 1` and `∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 φ y`, then
`(δ^{cb} - φ^c φ^b) * (α * ∑ j, ∂_j(J H)_{bj} - β dV_b) =
  α(∑ j, ∂_j(J H)_{cj} + φ^c ∑ H D) - β(...)`. -/
theorem sphereConstraint_projection_cofactorH_of_nhds {d : ℕ} (n : ℕ)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) {x : EuclideanSpace ℝ (Fin d)}
    (hC2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 φ y)
    (dV : Fin (d + 1) → ℝ) (α β : ℝ) (c : Fin (d + 1)) :
    ∑ b : Fin (d + 1), ((if c = b then (1 : ℝ) else 0) - φ x c * φ x b) *
        (α * ∑ j : Fin d,
          fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y b i *
            skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)) i j) x
            (EuclideanSpace.single j 1) - β * dV b) =
      α * (∑ j : Fin d,
          fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y c i *
            skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)) i j) x
            (EuclideanSpace.single j 1) +
        φ x c * ∑ j : Fin d, ∑ i : Fin d,
          skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ x)) i j *
            Matrix.rightCauchyGreen (skyrmeJacobian φ x) i j) -
      β * (dV c - φ x c * ∑ b : Fin (d + 1), φ x b * dV b) := by
  have hC2x : ContDiffAt ℝ 2 φ x := hC2.self_of_nhds
  have hdiff_φ : DifferentiableAt ℝ φ x := hC2x.differentiableAt (by decide)
  let H : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ :=
    fun y i j ↦ skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)) i j
  have hRCG : ∀ i j, DifferentiableAt ℝ (fun y ↦ Matrix.rightCauchyGreen (skyrmeJacobian φ y) i j)
      x := fun i j ↦ by
    simp_rw [Matrix.rightCauchyGreen_apply]
    exact DifferentiableAt.fun_sum fun a _ ↦
      (differentiableAt_skyrmeJacobian_entry_of_nhds hC2x a i).mul
        (differentiableAt_skyrmeJacobian_entry_of_nhds hC2x a j)
  have hH : ∀ i j, DifferentiableAt ℝ (fun y ↦ H y i j) x := fun i j ↦ by
    simp_rw [H, skyrmeCofactorH_def]
    refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.fun_sum fun τ _ ↦ ?_
    split_ifs
    · exact (differentiableAt_const _).mul (differentiableAt_finset_prod _ _ x fun m _ ↦
        hRCG (σ m) (τ m))
    · exact differentiableAt_const 0
  let F : Fin (d + 1) → ℝ := fun b ↦
    α * ∑ j : Fin d, fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y b i * H y i j) x
      (EuclideanSpace.single j 1) - β * dV b
  have hproj : (∑ b : Fin (d + 1), ((if c = b then (1 : ℝ) else 0) - φ x c * φ x b) * F b) =
      F c - φ x c * ∑ b : Fin (d + 1), φ x b * F b := by
    simp_rw [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
  have hdiv_sum : ∀ b : Fin (d + 1), ∀ j : Fin d,
      fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y b i * H y i j) x
        (EuclideanSpace.single j 1) =
        ∑ i : Fin d, (fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) b * H x i j +
          skyrmeJacobian φ x b i * fderiv ℝ (fun y ↦ H y i j) x (EuclideanSpace.single j 1)) := by
    intro b j
    have hsum_fd : HasFDerivAt (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y b i * H y i j)
        (∑ i : Fin d, fderiv ℝ (fun y ↦ skyrmeJacobian φ y b i * H y i j) x) x :=
      HasFDerivAt.fun_sum fun i _ ↦
        ((differentiableAt_skyrmeJacobian_entry_of_nhds hC2x b i).mul (hH i j)).hasFDerivAt
    rw [hsum_fd.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : HasFDerivAt (fun y ↦ skyrmeJacobian φ y b i * H y i j)
        (skyrmeJacobian φ x b i • fderiv ℝ (fun y ↦ H y i j) x +
          H x i j • fderiv ℝ (fun y ↦ skyrmeJacobian φ y b i) x) x :=
      (differentiableAt_skyrmeJacobian_entry_of_nhds hC2x b i).hasFDerivAt.mul
        (hH i j).hasFDerivAt
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, fderiv_skyrmeJacobian_entry_of_nhds hC2x]; ring
  have hinner_div : (∑ b : Fin (d + 1), φ x b * ∑ j : Fin d,
      fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y b i * H y i j) x
        (EuclideanSpace.single j 1)) =
      -(∑ j : Fin d, ∑ i : Fin d,
        H x i j * Matrix.rightCauchyGreen (skyrmeJacobian φ x) i j) := by
    simp_rw [hdiv_sum, Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : (∑ b : Fin (d + 1), φ x b *
        (fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) b * H x i j +
        skyrmeJacobian φ x b i * fderiv ℝ (fun y ↦ H y i j) x (EuclideanSpace.single j 1))) =
        (∑ b : Fin (d + 1), φ x b * fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) b) * H x i j +
        (∑ b : Fin (d + 1), φ x b * fderiv ℝ φ x (EuclideanSpace.single i 1) b) *
          fderiv ℝ (fun y ↦ H y i j) x (EuclideanSpace.single j 1) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, skyrmeJacobian_apply]
    rw [hexp, skyrmeField_inner_secondDeriv_eq_neg_strain_of_nhds hsphere hC2 i j,
      skyrmeField_inner_deriv_eq_zero hsphere hdiff_φ i, zero_mul, add_zero]; ring
  have hsum_F : (∑ b : Fin (d + 1), φ x b * F b) =
      α * -(∑ j : Fin d, ∑ i : Fin d,
        H x i j * Matrix.rightCauchyGreen (skyrmeJacobian φ x) i j) -
      β * ∑ b : Fin (d + 1), φ x b * dV b := by
    rw [← hinner_div]
    simp_rw [F, mul_sub, Finset.sum_sub_distrib, mul_left_comm (φ x _), ← Finset.mul_sum]
  change ∑ b : Fin (d + 1), ((if c = b then (1 : ℝ) else 0) - φ x c * φ x b) * F b = _
  rw [hproj, hsum_F]; dsimp only [F]; ring

end LocalSphereProjection

end Papers.arxiv_2108_08694
