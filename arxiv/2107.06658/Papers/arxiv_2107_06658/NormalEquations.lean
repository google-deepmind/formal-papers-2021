module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06658.Defs

import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Linear Hypothesis Class Normal Equations (`arXiv:2107.06658`)

Formalizes the variational derivation of the normal equations `A_∞ θ_∞* = b_∞` and `A_T θ_T* = b_T`
for the linear hypothesis class `\label{eq:hc2}` from Section 5.2
(`\label{eq:ts}`, `\label{eq:tst}`) of Matthew E. Levine and Andrew M. Stuart, *A Framework for
Machine Learning of Model Error in Dynamical Systems* (`arXiv:2107.06658v3`).

## Main declarations

* `Papers.arxiv_2107_06658.popGram_transpose`,
  `Papers.arxiv_2107_06658.isHermitian_popGram`: symmetry of the population Gram matrix `A_∞`.
* `Papers.arxiv_2107_06658.empGram_transpose`,
  `Papers.arxiv_2107_06658.isHermitian_empGram`: symmetry of the empirical Gram matrix `A_T`.
* `Papers.arxiv_2107_06658.populationLoss_linearModel_add_sub`,
  `Papers.arxiv_2107_06658.existsUnique_globalMinimizer_populationLoss_linearModel`:
  exact quadratic expansion and normal equation `A_∞ θ_∞* = b_∞` (`\label{eq:ts}`).
* `Papers.arxiv_2107_06658.empiricalLoss_linearModel_add_sub`,
  `Papers.arxiv_2107_06658.existsUnique_globalMinimizer_empiricalLoss_linearModel`:
  exact quadratic expansion and normal equation `A_T θ_T* = b_T` (`\label{eq:tst}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06658v3`):
* Section 5.2 (`\label{eq:ts}`, `\label{eq:tst}`): `populationLoss_linearModel_add_sub`,
  `existsUnique_globalMinimizer_populationLoss_linearModel`, `empiricalLoss_linearModel_add_sub`,
  `existsUnique_globalMinimizer_empiricalLoss_linearModel`.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Set WithLp
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2107_06658

section LinearNormalEquations

variable {d p : ℕ}

/-- Symmetry of the population Gram matrix `A_∞`. -/
theorem popGram_transpose (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (popGram μ f)ᵀ = popGram μ f := by
  ext i j
  simp only [Matrix.transpose_apply, popGram_apply, real_inner_comm]

/-- `popGram μ f` is Hermitian (real symmetric). -/
theorem isHermitian_popGram (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (popGram μ f).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact popGram_transpose μ f

/-- Symmetry of the empirical Gram matrix `A_T`. -/
theorem empGram_transpose (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    (empGram f traj T)ᵀ = empGram f traj T := by
  ext i j
  simp only [Matrix.transpose_apply, empGram_apply, real_inner_comm]

/-- `empGram f traj T` is Hermitian (real symmetric). -/
theorem isHermitian_empGram (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    (empGram f traj T).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact empGram_transpose f traj T

private lemma integrable_norm_sq_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {g : α → E} (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ‖g x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg

private lemma integrable_inner_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g₁ g₂ : α → E}
    (h₁ : MemLp g₁ 2 μ) (h₂ : MemLp g₂ 2 μ) :
    Integrable (fun x ↦ ⟪g₁ x, g₂ x⟫_ℝ) μ := by
  have hdom : Integrable (fun x ↦ ‖g₁ x‖ ^ 2 + ‖g₂ x‖ ^ 2) μ :=
    (integrable_norm_sq_of_memLp h₁).add (integrable_norm_sq_of_memLp h₂)
  refine hdom.mono' (h₁.aestronglyMeasurable.inner h₂.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  have hcs : |⟪g₁ x, g₂ x⟫_ℝ| ≤ ‖g₁ x‖ * ‖g₂ x‖ := abs_real_inner_le_norm (g₁ x) (g₂ x)
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (‖g₁ x‖ - ‖g₂ x‖)]

/-- **Population normal equation** (Section 5.2, `\label{eq:ts}`): if `f_ℓ` and `m†` are in `L²(μ)`,
then `θ` is a global minimizer of `θ ↦ ℒ_μ(m(·; θ), m†)` iff `A_∞ θ = b_∞`; in particular, when
`A_∞` is invertible, `thetaInf μ f mDag = A_∞⁻¹ b_∞` is the unique global minimizer. -/
theorem populationLoss_linearModel_add_sub {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ ℓ, MemLp (f ℓ) 2 μ) (hm : MemLp mDag 2 μ)
    (θ h : EuclideanSpace ℝ (Fin p)) :
    populationLoss μ (linearModel f (θ + h)) mDag - populationLoss μ (linearModel f θ) mDag =
      2 * ⟪(popGram μ f).toEuclideanLin θ - popRhs μ f mDag, h⟫_ℝ +
        ∫ x, ‖linearModel f h x‖ ^ 2 ∂μ := by
  have hmem (v : EuclideanSpace ℝ (Fin p)) : MemLp (linearModel f v) 2 μ := by
    have heq : linearModel f v = fun x ↦ ∑ ℓ : Fin p, (v.ofLp ℓ • f ℓ) x := by
      ext x; simp [linearModel_def]
    rw [heq]
    exact memLp_finsetSum Finset.univ fun ℓ _ ↦ (hf ℓ).const_smul (v.ofLp ℓ)
  have h1 : Integrable (fun x ↦ ‖linearModel f (θ + h) x - mDag x‖ ^ 2) μ :=
    integrable_norm_sq_of_memLp ((hmem (θ + h)).sub hm)
  have h2 : Integrable (fun x ↦ ‖linearModel f θ x - mDag x‖ ^ 2) μ :=
    integrable_norm_sq_of_memLp ((hmem θ).sub hm)
  have h_in1 : Integrable (fun x ↦ ⟪linearModel f θ x, linearModel f h x⟫_ℝ) μ :=
    integrable_inner_of_memLp (hmem θ) (hmem h)
  have h_in2 : Integrable (fun x ↦ ⟪mDag x, linearModel f h x⟫_ℝ) μ :=
    integrable_inner_of_memLp hm (hmem h)
  have h_sqh : Integrable (fun x ↦ ‖linearModel f h x‖ ^ 2) μ :=
    integrable_norm_sq_of_memLp (hmem h)
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ‖linearModel f (θ + h) x - mDag x‖ ^ 2 - ‖linearModel f θ x - mDag x‖ ^ 2 =
        (2 * ⟪linearModel f θ x, linearModel f h x⟫_ℝ - 2 * ⟪mDag x, linearModel f h x⟫_ℝ) +
          ‖linearModel f h x‖ ^ 2 := by
    rw [linearModel_add, add_sub_right_comm, norm_add_sq_real, inner_sub_left]
    ring
  rw [populationLoss_def, populationLoss_def, ← integral_sub h1 h2]
  simp_rw [hpt]
  have hint_diff : Integrable (fun x ↦ 2 * ⟪linearModel f θ x, linearModel f h x⟫_ℝ -
      2 * ⟪mDag x, linearModel f h x⟫_ℝ) μ := (h_in1.const_mul 2).sub (h_in2.const_mul 2)
  rw [integral_add hint_diff h_sqh, integral_sub (h_in1.const_mul 2) (h_in2.const_mul 2),
    integral_const_mul, integral_const_mul]
  have hA : ∫ x, ⟪linearModel f θ x, linearModel f h x⟫_ℝ ∂μ =
      ⟪(popGram μ f).toEuclideanLin θ, h⟫_ℝ := by
    have hptA (x : EuclideanSpace ℝ (Fin d)) :
        ⟪linearModel f θ x, linearModel f h x⟫_ℝ =
          ∑ i : Fin p, ∑ j : Fin p, (h.ofLp i * θ.ofLp j) * ⟪f i x, f j x⟫_ℝ := by
      rw [real_inner_comm]
      simp only [linearModel_def, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hptA]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_inner_of_memLp (hf i) (hf j)).const_mul _]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrable_inner_of_memLp (hf _) (hf j)).const_mul _, integral_const_mul]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, popGram_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hb : ∫ x, ⟪mDag x, linearModel f h x⟫_ℝ ∂μ = ⟪popRhs μ f mDag, h⟫_ℝ := by
    have hptb (x : EuclideanSpace ℝ (Fin d)) :
        ⟪mDag x, linearModel f h x⟫_ℝ = ∑ i : Fin p, h.ofLp i * ⟪mDag x, f i x⟫_ℝ := by
      simp only [linearModel_def, inner_sum, inner_smul_right]
    simp_rw [hptb]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      (integrable_inner_of_memLp hm (hf i)).const_mul _]
    simp_rw [integral_const_mul]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, popRhs_apply]
  rw [hA, hb, inner_sub_left]
  ring

/-- When `A_∞` is invertible and `f_ℓ, m† ∈ L²(μ)`, `thetaInf μ f mDag` is the unique global
minimizer of `θ ↦ ℒ_μ(m(·; θ), m†)` and satisfies `A_∞ θ_∞* = b_∞` (`\label{eq:ts}`). -/
theorem existsUnique_globalMinimizer_populationLoss_linearModel
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ ℓ, MemLp (f ℓ) 2 μ) (hm : MemLp mDag 2 μ)
    (hunit : IsUnit (popGram μ f)) :
    ∃! θstar : EuclideanSpace ℝ (Fin p),
      (∀ θ : EuclideanSpace ℝ (Fin p),
        populationLoss μ (linearModel f θstar) mDag ≤ populationLoss μ (linearModel f θ) mDag) ∧
      (popGram μ f).toEuclideanLin θstar = popRhs μ f mDag := by
  have hdet : IsUnit (popGram μ f).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hnorm : (popGram μ f).toEuclideanLin (thetaInf μ f mDag) = popRhs μ f mDag := by
    rw [thetaInf_def]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, WithLp.toLp_ofLp]
  refine ⟨thetaInf μ f mDag, ⟨fun θ ↦ ?_, hnorm⟩, ?_⟩
  · have h := populationLoss_linearModel_add_sub hf hm (thetaInf μ f mDag) (θ - thetaInf μ f mDag)
    rw [add_sub_cancel, hnorm, sub_self, inner_zero_left, mul_zero, zero_add] at h
    have hnn : 0 ≤ ∫ x, ‖linearModel f (θ - thetaInf μ f mDag) x‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  · rintro θ ⟨_, hθ⟩
    have hmul : (popGram μ f).mulVec θ.ofLp = (popGram μ f).mulVec (thetaInf μ f mDag).ofLp := by
      have := congrArg WithLp.ofLp (hθ.trans hnorm.symm)
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using this
    have hof := congrArg (fun v ↦ (popGram μ f)⁻¹.mulVec v) hmul
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hof
    exact WithLp.ofLp_injective 2 hof

/-- **Empirical normal equation** (Section 5.2, `\label{eq:tst}`): for `T > 0` and continuous
`f_ℓ ∘ traj`, `m† ∘ traj` on `[0, T]`, when `A_T` is invertible, `thetaT f mDag traj T` is the
unique global minimizer of `θ ↦ ℐ_T(m(·; θ))` and satisfies `A_T θ_T* = b_T`. -/
theorem empiricalLoss_linearModel_add_sub
    {f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {traj : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 < T)
    (hf : ∀ ℓ, ContinuousOn (fun t ↦ f ℓ (traj t)) (Icc 0 T))
    (hm : ContinuousOn (fun t ↦ mDag (traj t)) (Icc 0 T))
    (θ h : EuclideanSpace ℝ (Fin p)) :
    empiricalLoss traj T (linearModel f (θ + h)) mDag -
        empiricalLoss traj T (linearModel f θ) mDag =
      2 * ⟪(empGram f traj T).toEuclideanLin θ - empRhs f mDag traj T, h⟫_ℝ +
        T⁻¹ * ∫ t in (0 : ℝ)..T, ‖linearModel f h (traj t)‖ ^ 2 := by
  have hcf (ℓ : Fin p) : ContinuousOn (fun t ↦ f ℓ (traj t)) (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]; exact hf ℓ
  have hcm : ContinuousOn (fun t ↦ mDag (traj t)) (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]; exact hm
  have hcl (v : EuclideanSpace ℝ (Fin p)) :
      ContinuousOn (fun t ↦ linearModel f v (traj t)) (uIcc 0 T) := by
    simp only [linearModel_def]
    exact continuousOn_finsetSum Finset.univ fun ℓ _ ↦ (hcf ℓ).const_smul (v.ofLp ℓ)
  have h1 : IntervalIntegrable (fun t ↦ ‖linearModel f (θ + h) (traj t) - mDag (traj t)‖ ^ 2)
      volume 0 T := (((hcl (θ + h)).sub hcm).norm.pow 2).intervalIntegrable
  have h2 : IntervalIntegrable (fun t ↦ ‖linearModel f θ (traj t) - mDag (traj t)‖ ^ 2)
      volume 0 T := (((hcl θ).sub hcm).norm.pow 2).intervalIntegrable
  have h_in1 : IntervalIntegrable
      (fun t ↦ ⟪linearModel f θ (traj t), linearModel f h (traj t)⟫_ℝ) volume 0 T :=
    ((hcl θ).inner (hcl h)).intervalIntegrable
  have h_in2 : IntervalIntegrable
      (fun t ↦ ⟪mDag (traj t), linearModel f h (traj t)⟫_ℝ) volume 0 T :=
    (hcm.inner (hcl h)).intervalIntegrable
  have h_sqh : IntervalIntegrable (fun t ↦ ‖linearModel f h (traj t)‖ ^ 2) volume 0 T :=
    ((hcl h).norm.pow 2).intervalIntegrable
  have hpt (t : ℝ) :
      ‖linearModel f (θ + h) (traj t) - mDag (traj t)‖ ^ 2 -
        ‖linearModel f θ (traj t) - mDag (traj t)‖ ^ 2 =
        (2 * ⟪linearModel f θ (traj t), linearModel f h (traj t)⟫_ℝ -
          2 * ⟪mDag (traj t), linearModel f h (traj t)⟫_ℝ) + ‖linearModel f h (traj t)‖ ^ 2 := by
    rw [linearModel_add, add_sub_right_comm, norm_add_sq_real, inner_sub_left]
    ring
  rw [empiricalLoss_def, empiricalLoss_def, ← mul_sub, ← intervalIntegral.integral_sub h1 h2]
  simp_rw [hpt]
  rw [intervalIntegral.integral_add ((h_in1.const_mul 2).sub (h_in2.const_mul 2)) h_sqh,
    intervalIntegral.integral_sub (h_in1.const_mul 2) (h_in2.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hA : T⁻¹ * ∫ t in (0 : ℝ)..T, ⟪linearModel f θ (traj t), linearModel f h (traj t)⟫_ℝ =
      ⟪(empGram f traj T).toEuclideanLin θ, h⟫_ℝ := by
    have hptA (t : ℝ) :
        ⟪linearModel f θ (traj t), linearModel f h (traj t)⟫_ℝ =
          ∑ i : Fin p, ∑ j : Fin p, (h.ofLp i * θ.ofLp j) * ⟪f i (traj t), f j (traj t)⟫_ℝ := by
      rw [real_inner_comm]
      simp only [linearModel_def, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hptA]
    have hint_ij (i j : Fin p) :
        IntervalIntegrable (fun t ↦ (h.ofLp i * θ.ofLp j) * ⟪f i (traj t), f j (traj t)⟫_ℝ)
          volume 0 T := (((hcf i).inner (hcf j)).intervalIntegrable).const_mul _
    have hint_i (i : Fin p) :
        IntervalIntegrable
          (fun t ↦ ∑ j : Fin p, (h.ofLp i * θ.ofLp j) * ⟪f i (traj t), f j (traj t)⟫_ℝ)
          volume 0 T := by
      have heq : (fun t ↦ ∑ j : Fin p, (h.ofLp i * θ.ofLp j) * ⟪f i (traj t), f j (traj t)⟫_ℝ) =
          ∑ j : Fin p, fun t ↦ (h.ofLp i * θ.ofLp j) * ⟪f i (traj t), f j (traj t)⟫_ℝ := by
        ext t; simp
      rw [heq]
      exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_ij i j
    rw [intervalIntegral.integral_finsetSum (f := fun i t ↦
      ∑ j : Fin p, (h.ofLp i * θ.ofLp j) * ⟪f i (traj t), f j (traj t)⟫_ℝ) fun i _ ↦ hint_i i]
    have hstep (i : Fin p) :
        (∫ t in (0 : ℝ)..T, ∑ j : Fin p, (h.ofLp i * θ.ofLp j) * ⟪f i (traj t), f j (traj t)⟫_ℝ) =
          ∑ j : Fin p, (h.ofLp i * θ.ofLp j) *
            ∫ t in (0 : ℝ)..T, ⟪f i (traj t), f j (traj t)⟫_ℝ := by
      rw [intervalIntegral.integral_finsetSum (f := fun j t ↦
        (h.ofLp i * θ.ofLp j) * ⟪f i (traj t), f j (traj t)⟫_ℝ) fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
    simp_rw [hstep]
    rw [Finset.mul_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, empGram_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hb : T⁻¹ * ∫ t in (0 : ℝ)..T, ⟪mDag (traj t), linearModel f h (traj t)⟫_ℝ =
      ⟪empRhs f mDag traj T, h⟫_ℝ := by
    have hptb (t : ℝ) :
        ⟪mDag (traj t), linearModel f h (traj t)⟫_ℝ =
          ∑ i : Fin p, h.ofLp i * ⟪mDag (traj t), f i (traj t)⟫_ℝ := by
      simp only [linearModel_def, inner_sum, inner_smul_right]
    simp_rw [hptb]
    rw [intervalIntegral.integral_finsetSum (f := fun i t ↦
      h.ofLp i * ⟪mDag (traj t), f i (traj t)⟫_ℝ) fun i _ ↦
        ((hcm.inner (hcf i)).intervalIntegrable).const_mul _]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [Finset.mul_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, empRhs_apply]
    ring
  rw [inner_sub_left, ← hA, ← hb]
  ring

/-- When `A_T` is invertible, `thetaT f mDag traj T` is the unique global minimizer of the
empirical trajectory loss `θ ↦ ℐ_T(m(·; θ))` and satisfies `A_T θ_T* = b_T` (`\label{eq:tst}`). -/
theorem existsUnique_globalMinimizer_empiricalLoss_linearModel
    {f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {traj : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 < T)
    (hf : ∀ ℓ, ContinuousOn (fun t ↦ f ℓ (traj t)) (Icc 0 T))
    (hm : ContinuousOn (fun t ↦ mDag (traj t)) (Icc 0 T))
    (hunit : IsUnit (empGram f traj T)) :
    ∃! θstar : EuclideanSpace ℝ (Fin p),
      (∀ θ : EuclideanSpace ℝ (Fin p),
        empiricalLoss traj T (linearModel f θstar) mDag ≤
          empiricalLoss traj T (linearModel f θ) mDag) ∧
      (empGram f traj T).toEuclideanLin θstar = empRhs f mDag traj T := by
  have hdet : IsUnit (empGram f traj T).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hnorm : (empGram f traj T).toEuclideanLin (thetaT f mDag traj T) = empRhs f mDag traj T := by
    rw [thetaT_def]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, WithLp.toLp_ofLp]
  refine ⟨thetaT f mDag traj T, ⟨fun θ ↦ ?_, hnorm⟩, ?_⟩
  · have h := empiricalLoss_linearModel_add_sub hT hf hm (thetaT f mDag traj T)
      (θ - thetaT f mDag traj T)
    rw [add_sub_cancel, hnorm, sub_self, inner_zero_left, mul_zero, zero_add] at h
    have hnn : 0 ≤ T⁻¹ * ∫ t in (0 : ℝ)..T,
        ‖linearModel f (θ - thetaT f mDag traj T) (traj t)‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hT.le)
        (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)
    linarith
  · rintro θ ⟨_, hθ⟩
    have hmul : (empGram f traj T).mulVec θ.ofLp =
        (empGram f traj T).mulVec (thetaT f mDag traj T).ofLp := by
      have := congrArg WithLp.ofLp (hθ.trans hnorm.symm)
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using this
    have hof := congrArg (fun v ↦ (empGram f traj T)⁻¹.mulVec v) hmul
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hof
    exact WithLp.ofLp_injective 2 hof

end LinearNormalEquations

end Papers.arxiv_2107_06658
