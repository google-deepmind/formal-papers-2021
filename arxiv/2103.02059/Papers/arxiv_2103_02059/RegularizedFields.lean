module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, "Observer Path Planning for
   Maximum Information", arXiv:2103.02059v2, https://arxiv.org/abs/2103.02059, DOI:
   https://doi.org/10.1080/02331934.2021.2011868. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02059.LocalPMP

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# Smoothly Regularized Controlled Vector Fields for `(P3)` and `(P1)`

Smoothly regularized controlled vector fields `regFieldP3` and `regFieldP1` for the
curvature-constrained `(P3)` and curvature-unconstrained `(P1)` observer path planning problems
from C. Yalçın Kaya, *Observer Path Planning for Maximum Information* (`arXiv:2103.02059v2`),
establishing `Dynamics.IsRegularControlField` globally and exact agreement with the unregularized
dynamics and state Jacobians outside the origin cutoff ball.

## Main declarations

* `Papers.arxiv_2103_02059.regFieldP3`, `Papers.arxiv_2103_02059.regFieldP1`: regularized
  controlled vector fields.
* `Papers.arxiv_2103_02059.exists_isRegularControlField_regFieldP3`,
  `Papers.arxiv_2103_02059.exists_isRegularControlField_regFieldP1`: global Carathéodory–`C¹`
  regularity.
* `Papers.arxiv_2103_02059.regFieldP3_eq_of_sq_add_sq_ge`,
  `Papers.arxiv_2103_02059.regFieldP1_eq_of_sq_add_sq_ge`,
  `Papers.arxiv_2103_02059.fderiv_regFieldP3_eq`,
  `Papers.arxiv_2103_02059.fderiv_regFieldP1_eq`: agreement with unregularized dynamics and
  state Jacobians on `δ² ≤ x² + y²`.

## Source correspondence

* `bot6.tex`, Sections 2, 2.1, and 2.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02059

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Regularized observer path planning fields `(P3)` and `(P1)` -/

section RegularizedFields

/-- Smoothly regularized controlled vector field for the curvature-constrained observer path
planning problem `(P3)` on `EuclideanSpace ℝ (Fin 6) × Set.Icc (-v * a) (v * a)`. -/
@[expose] noncomputable def regFieldP3 (δ v a : ℝ) :
    EuclideanSpace ℝ (Fin 6) × Set.Icc (-v * a) (v * a) → EuclideanSpace ℝ (Fin 6) :=
  fun p ↦ !₂[
    v * Real.cos (p.1 2),
    v * Real.sin (p.1 2),
    (p.2 : ℝ) / v,
    (p.1 0) ^ 2 * regInvR4 δ (p.1 0) (p.1 1),
    (p.1 1) ^ 2 * regInvR4 δ (p.1 0) (p.1 1),
    (p.1 0) * (p.1 1) * regInvR4 δ (p.1 0) (p.1 1)
  ]

/-- Definitional unfolding of `regFieldP3`. -/
theorem regFieldP3_def (δ v a : ℝ) (p : EuclideanSpace ℝ (Fin 6) × Set.Icc (-v * a) (v * a)) :
    regFieldP3 δ v a p = !₂[
      v * Real.cos (p.1 2),
      v * Real.sin (p.1 2),
      (p.2 : ℝ) / v,
      (p.1 0) ^ 2 * regInvR4 δ (p.1 0) (p.1 1),
      (p.1 1) ^ 2 * regInvR4 δ (p.1 0) (p.1 1),
      (p.1 0) * (p.1 1) * regInvR4 δ (p.1 0) (p.1 1)
    ] := rfl

/-- Smoothly regularized controlled vector field for the curvature-unconstrained observer path
planning problem `(P1)` on `EuclideanSpace ℝ (Fin 5) × ℝ`. -/
@[expose] noncomputable def regFieldP1 (δ v : ℝ) :
    EuclideanSpace ℝ (Fin 5) × ℝ → EuclideanSpace ℝ (Fin 5) :=
  fun p ↦ !₂[
    v * Real.cos p.2,
    v * Real.sin p.2,
    (p.1 0) ^ 2 * regInvR4 δ (p.1 0) (p.1 1),
    (p.1 1) ^ 2 * regInvR4 δ (p.1 0) (p.1 1),
    (p.1 0) * (p.1 1) * regInvR4 δ (p.1 0) (p.1 1)
  ]

/-- Definitional unfolding of `regFieldP1`. -/
theorem regFieldP1_def (δ v : ℝ) (p : EuclideanSpace ℝ (Fin 5) × ℝ) :
    regFieldP1 δ v p = !₂[
      v * Real.cos p.2,
      v * Real.sin p.2,
      (p.1 0) ^ 2 * regInvR4 δ (p.1 0) (p.1 1),
      (p.1 1) ^ 2 * regInvR4 δ (p.1 0) (p.1 1),
      (p.1 0) * (p.1 1) * regInvR4 δ (p.1 0) (p.1 1)
    ] := rfl

private lemma norm_toLp_le_sum {n : ℕ} (w : Fin n → ℝ) :
    ‖WithLp.toLp 2 w‖ ≤ ∑ i : Fin n, |w i| := by
  have hsq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ (∑ i : Fin n, |w i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hle : ∀ i : Fin n, (WithLp.toLp 2 w i) ^ 2 = |w i| ^ 2 := fun i ↦ by
      simp [sq_abs]
    simp_rw [hle]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ abs_nonneg (w i))
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma norm_proj_le_one {n : ℕ} (i : Fin n) :
    ‖PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, PiLp.proj_apply, Real.norm_eq_abs]
  exact Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i

private lemma isRegularControlField_of_components {n : ℕ} {U : Type*} [TopologicalSpace U]
    (c : Fin n → EuclideanSpace ℝ (Fin n) → U → ℝ)
    (hcont : ∀ i, Continuous (fun p : EuclideanSpace ℝ (Fin n) × U ↦ c i p.1 p.2))
    (hc1 : ∀ i u, ContDiff ℝ 1 (fun x ↦ c i x u))
    (hfd_cont : ∀ i, Continuous (fun p : EuclideanSpace ℝ (Fin n) × U ↦
      fderiv ℝ (fun x ↦ c i x p.2) p.1))
    (hM : ∀ i, ∃ M_i : ℝ, 0 ≤ M_i ∧ ∀ x u, |c i x u| ≤ M_i)
    (hL : ∀ i, ∃ L_i : ℝ, 0 ≤ L_i ∧ ∀ x u, ‖fderiv ℝ (fun y ↦ c i y u) x‖ ≤ L_i) :
    ∃ M L : ℝ, Dynamics.IsRegularControlField
      (fun p : EuclideanSpace ℝ (Fin n) × U ↦ WithLp.toLp 2 (fun i ↦ c i p.1 p.2)) M L := by
  choose M_i hM0 hM_bd using hM
  choose L_i hL0 hL_bd using hL
  refine ⟨∑ i, M_i i, ∑ i, L_i i, Finset.sum_nonneg (fun i _ ↦ hM0 i),
    Finset.sum_nonneg (fun i _ ↦ hL0 i), ?_, ?_, ?_, ?_, ?_⟩
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ hcont i)
  · intro u
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (fun i ↦ c i x u)) =
        fun x ↦ ∑ i : Fin n, c i x u • WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by
      ext x j
      simp [Pi.single_apply]
    rw [heq]
    exact ContDiff.sum fun i _ ↦ (hc1 i u).smul contDiff_const
  · let b : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
    have hfd_eq : ∀ (x : EuclideanSpace ℝ (Fin n)) (u : U),
        fderiv ℝ (fun y ↦ WithLp.toLp 2 (fun i ↦ c i y u)) x =
          ∑ i : Fin n, (fderiv ℝ (fun y ↦ c i y u) x).smulRight (b i) := by
      intro x u
      have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (fun i ↦ c i y u)) =
          fun y ↦ ∑ i : Fin n, c i y u • b i := by
        ext y j; simp [b, Pi.single_apply]
      rw [heq]
      have hhas : HasFDerivAt (fun y ↦ ∑ i : Fin n, c i y u • b i)
          (∑ i : Fin n, (fderiv ℝ (fun y ↦ c i y u) x).smulRight (b i)) x :=
        HasFDerivAt.fun_sum fun i _ ↦
          ((hc1 i u).differentiable one_ne_zero x).hasFDerivAt.smul_const (b i)
      exact hhas.fderiv
    have hrew : (fun p : EuclideanSpace ℝ (Fin n) × U ↦
          fderiv ℝ (fun x ↦ WithLp.toLp 2 (fun i ↦ c i x p.2)) p.1) =
        fun p ↦ ∑ i : Fin n,
          (ContinuousLinearMap.toSpanSingleton ℝ (b i)).comp
            (fderiv ℝ (fun y ↦ c i y p.2) p.1) := by
      ext p h
      rw [hfd_eq p.1 p.2]
      simp [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply]
    rw [hrew]
    refine Finset.univ.induction (continuous_const) fun i s hi ih ↦ ?_
    simp_rw [Finset.sum_insert hi]
    exact (continuous_const.clm_comp (hfd_cont i)).add ih
  · intro x u
    exact (norm_toLp_le_sum _).trans (Finset.sum_le_sum fun i _ ↦ hM_bd i x u)
  · intro x u
    let b : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
    have hb_norm : ∀ i, ‖b i‖ ≤ 1 := fun i ↦ by
      have hsq : ‖b i‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [b, Pi.single_apply]
      nlinarith [norm_nonneg (b i)]
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (fun i ↦ c i y u)) =
        fun y ↦ ∑ i : Fin n, c i y u • b i := by
      ext y j; simp [b, Pi.single_apply]
    have hhas : HasFDerivAt (fun y ↦ ∑ i : Fin n, c i y u • b i)
        (∑ i : Fin n, (fderiv ℝ (fun y ↦ c i y u) x).smulRight (b i)) x :=
      HasFDerivAt.fun_sum fun i _ ↦
        ((hc1 i u).differentiable one_ne_zero x).hasFDerivAt.smul_const (b i)
    rw [heq, hhas.fderiv]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    calc ‖(fderiv ℝ (fun y ↦ c i y u) x).smulRight (b i)‖
      _ = ‖fderiv ℝ (fun y ↦ c i y u) x‖ * ‖b i‖ := ContinuousLinearMap.norm_smulRight_apply _ _
      _ ≤ L_i i * 1 := mul_le_mul (hL_bd i x u) (hb_norm i) (norm_nonneg _) (hL0 i)
      _ = L_i i := mul_one _

private lemma contDiff_pair_proj {n : ℕ} (i j : Fin n) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i, x j)) :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).contDiff).prodMk
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j).contDiff)

private lemma fderiv_comp_pair_proj_le {n : ℕ} {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {C : ℝ} (hC : ∀ p : ℝ × ℝ, ‖fderiv ℝ g p‖ ≤ C) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ g (y i, y j)) x‖ ≤ C := by
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × ℝ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).prod
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j)
  have hP_norm : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul, Prod.norm_def]
    exact max_le
      (by simpa [P, PiLp.proj_apply] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y i))
      (by simpa [P, PiLp.proj_apply] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y j))
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ g (y i, y j))
      ((fderiv ℝ g (x i, x j)).comp P) x :=
    ((hg.differentiable one_ne_zero (x i, x j)).hasFDerivAt).comp x P.hasFDerivAt
  rw [hfd.fderiv]
  calc ‖(fderiv ℝ g (x i, x j)).comp P‖
    _ ≤ ‖fderiv ℝ g (x i, x j)‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * 1 := mul_le_mul (hC (x i, x j)) hP_norm (norm_nonneg _)
        ((norm_nonneg _).trans (hC (x i, x j)))
    _ = C := mul_one C

private lemma continuous_fderiv_comp_pair_proj {n : ℕ} {U : Type*} [TopologicalSpace U]
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (i j : Fin n) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × U ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ g (y i, y j)) p.1) := by
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × ℝ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).prod
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j)
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × U ↦
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ g (y i, y j)) p.1) =
      fun p ↦ (fderiv ℝ g (p.1 i, p.1 j)).comp P := by
    ext p h
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ g (y i, y j))
        ((fderiv ℝ g (p.1 i, p.1 j)).comp P) p.1 :=
      ((hg.differentiable one_ne_zero (p.1 i, p.1 j)).hasFDerivAt).comp p.1 P.hasFDerivAt
    rw [hfd.fderiv]
  rw [heq]
  have hcont_g : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hcont_pair : Continuous (fun p : EuclideanSpace ℝ (Fin n) × U ↦ (p.1 i, p.1 j)) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).continuous.comp continuous_fst).prodMk
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j).continuous.comp continuous_fst)
  exact (hcont_g.comp hcont_pair).clm_comp continuous_const

/-- Regularity of `regFieldP3 δ v a` in the sense of `Dynamics.IsRegularControlField` whenever
`δ > 0`, `v > 0`, and `a ≥ 0`. -/
theorem exists_isRegularControlField_regFieldP3 {δ v a : ℝ} (hδ : 0 < δ) (hv : 0 < v)
    (ha : 0 ≤ a) :
    ∃ M L : ℝ, Dynamics.IsRegularControlField (regFieldP3 δ v a) M L := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_abs_deriv_smoothTransition
  let g₁ : ℝ × ℝ → ℝ := fun r ↦ r.1 ^ 2 * regInvR4 δ r.1 r.2
  let g₂ : ℝ × ℝ → ℝ := fun r ↦ r.2 ^ 2 * regInvR4 δ r.1 r.2
  let g₃ : ℝ × ℝ → ℝ := fun r ↦ r.1 * r.2 * regInvR4 δ r.1 r.2
  have hg₁_c1 : ContDiff ℝ 1 g₁ := (contDiff_fst.pow 2).mul (contDiff_regInvR4 hδ)
  have hg₂_c1 : ContDiff ℝ 1 g₂ := (contDiff_snd.pow 2).mul (contDiff_regInvR4 hδ)
  have hg₃_c1 : ContDiff ℝ 1 g₃ := (contDiff_fst.mul contDiff_snd).mul (contDiff_regInvR4 hδ)
  let c : Fin 6 → EuclideanSpace ℝ (Fin 6) → Set.Icc (-v * a) (v * a) → ℝ :=
    fun i x u ↦ match i with
    | 0 => v * Real.cos (x 2)
    | 1 => v * Real.sin (x 2)
    | 2 => (u : ℝ) / v
    | 3 => g₁ (x 0, x 1)
    | 4 => g₂ (x 0, x 1)
    | 5 => g₃ (x 0, x 1)
  have heq : regFieldP3 δ v a =
      fun p ↦ WithLp.toLp 2 (fun i ↦ c i p.1 p.2) := by
    ext p i
    fin_cases i <;> rfl
  rw [heq]
  refine isRegularControlField_of_components c ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · exact continuous_const.mul
        (Real.continuous_cos.comp
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2).continuous.comp continuous_fst))
    · exact continuous_const.mul
        (Real.continuous_sin.comp
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2).continuous.comp continuous_fst))
    · exact (continuous_subtype_val.comp continuous_snd).div_const v
    · exact hg₁_c1.continuous.comp
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 0).continuous.comp continuous_fst).prodMk
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 1).continuous.comp continuous_fst))
    · exact hg₂_c1.continuous.comp
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 0).continuous.comp continuous_fst).prodMk
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 1).continuous.comp continuous_fst))
    · exact hg₃_c1.continuous.comp
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 0).continuous.comp continuous_fst).prodMk
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 1).continuous.comp continuous_fst))
  · intro i u; fin_cases i
    · exact contDiff_const.mul
        (Real.contDiff_cos.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2).contDiff)
    · exact contDiff_const.mul
        (Real.contDiff_sin.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2).contDiff)
    · exact contDiff_const
    · exact hg₁_c1.comp (contDiff_pair_proj 0 1)
    · exact hg₂_c1.comp (contDiff_pair_proj 0 1)
    · exact hg₃_c1.comp (contDiff_pair_proj 0 1)
  · intro i; fin_cases i
    · have hf : (fun p : EuclideanSpace ℝ (Fin 6) × Set.Icc (-v * a) (v * a) ↦
          fderiv ℝ (fun x ↦ v * Real.cos (x 2)) p.1) =
          fun p ↦ (-v * Real.sin (p.1 2)) •
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2) := by
        ext p h
        have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 6) ↦ v * Real.cos (x 2))
            ((-v * Real.sin (p.1 2)) •
              (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2)) p.1 := by
          refine (((Real.hasDerivAt_cos (p.1 2)).comp_hasFDerivAt p.1
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2).hasFDerivAt).const_mul v).congr_fderiv
            ?_
          ext y
          change v * (-Real.sin (p.1 2) * y 2) = (-v * Real.sin (p.1 2)) * y 2
          ring
        rw [hfd.fderiv]
      rw [hf]
      exact (continuous_const.mul
        (Real.continuous_sin.comp
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2).continuous.comp
            continuous_fst))).smul continuous_const
    · have hf : (fun p : EuclideanSpace ℝ (Fin 6) × Set.Icc (-v * a) (v * a) ↦
          fderiv ℝ (fun x ↦ v * Real.sin (x 2)) p.1) =
          fun p ↦ (v * Real.cos (p.1 2)) •
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2) := by
        ext p h
        have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 6) ↦ v * Real.sin (x 2))
            ((v * Real.cos (p.1 2)) •
              (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2)) p.1 := by
          refine (((Real.hasDerivAt_sin (p.1 2)).comp_hasFDerivAt p.1
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2).hasFDerivAt).const_mul v).congr_fderiv
            ?_
          ext y
          change v * (Real.cos (p.1 2) * y 2) = (v * Real.cos (p.1 2)) * y 2
          ring
        rw [hfd.fderiv]
      rw [hf]
      exact (continuous_const.mul
        (Real.continuous_cos.comp
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2).continuous.comp
            continuous_fst))).smul continuous_const
    · have hf : (fun p : EuclideanSpace ℝ (Fin 6) × Set.Icc (-v * a) (v * a) ↦
          fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (p.2 : ℝ) / v) p.1) =
          fun _ ↦ (0 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ) := by
        ext p; simp
      rw [hf]
      exact continuous_const
    · exact continuous_fderiv_comp_pair_proj hg₁_c1 0 1
    · exact continuous_fderiv_comp_pair_proj hg₂_c1 0 1
    · exact continuous_fderiv_comp_pair_proj hg₃_c1 0 1
  · intro i; fin_cases i
    · refine ⟨v, hv.le, fun x _ ↦ ?_⟩
      rw [abs_mul, abs_of_pos hv]
      exact mul_le_of_le_one_right hv.le (Real.abs_cos_le_one _)
    · refine ⟨v, hv.le, fun x _ ↦ ?_⟩
      rw [abs_mul, abs_of_pos hv]
      exact mul_le_of_le_one_right hv.le (Real.abs_sin_le_one _)
    · refine ⟨a, ha, fun _ u ↦ ?_⟩
      rw [abs_div, abs_of_pos hv, div_le_iff₀ hv]
      exact abs_le.mpr ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
    · exact ⟨2 / δ ^ 2, by positivity, fun x _ ↦ abs_sq_fst_mul_regInvR4_le hδ (x 0) (x 1)⟩
    · exact ⟨2 / δ ^ 2, by positivity, fun x _ ↦ abs_sq_snd_mul_regInvR4_le hδ (x 0) (x 1)⟩
    · exact ⟨2 / δ ^ 2, by positivity, fun x _ ↦ abs_mul_regInvR4_le hδ (x 0) (x 1)⟩
  · intro i; fin_cases i
    · refine ⟨v, hv.le, fun x _ ↦ ?_⟩
      have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ v * Real.cos (y 2))
          ((-v * Real.sin (x 2)) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2)) x := by
        refine (((Real.hasDerivAt_cos (x 2)).comp_hasFDerivAt x
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2).hasFDerivAt).const_mul v).congr_fderiv
          ?_
        ext y
        change v * (-Real.sin (x 2) * y 2) = (-v * Real.sin (x 2)) * y 2
        ring
      rw [hfd.fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hv]
      calc v * |Real.sin (x 2)| * ‖PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2‖
        _ ≤ v * 1 * 1 := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact norm_proj_le_one 2
        _ = v := by ring
    · refine ⟨v, hv.le, fun x _ ↦ ?_⟩
      have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ v * Real.sin (y 2))
          ((v * Real.cos (x 2)) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2)) x := by
        refine (((Real.hasDerivAt_sin (x 2)).comp_hasFDerivAt x
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2).hasFDerivAt).const_mul v).congr_fderiv
          ?_
        ext y
        change v * (Real.cos (x 2) * y 2) = (v * Real.cos (x 2)) * y 2
        ring
      rw [hfd.fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hv]
      calc v * |Real.cos (x 2)| * ‖PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2‖
        _ ≤ v * 1 * 1 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact norm_proj_le_one 2
        _ = v := by ring
    · refine ⟨0, le_rfl, fun x u ↦ ?_⟩
      simp [c]
    · exact ⟨(30 + 16 * K) / δ ^ 3, by positivity, fun x _ ↦
        fderiv_comp_pair_proj_le hg₁_c1 (norm_fderiv_sq_fst_mul_regInvR4_le hδ hK) 0 1 x⟩
    · exact ⟨(30 + 16 * K) / δ ^ 3, by positivity, fun x _ ↦
        fderiv_comp_pair_proj_le hg₂_c1 (norm_fderiv_sq_snd_mul_regInvR4_le hδ hK) 0 1 x⟩
    · exact ⟨(30 + 16 * K) / δ ^ 3, by positivity, fun x _ ↦
        fderiv_comp_pair_proj_le hg₃_c1 (norm_fderiv_mul_regInvR4_le hδ hK) 0 1 x⟩

/-- Regularity of `regFieldP1 δ v` in the sense of `Dynamics.IsRegularControlField` whenever
`δ > 0` and `v > 0`. -/
theorem exists_isRegularControlField_regFieldP1 {δ v : ℝ} (hδ : 0 < δ) (hv : 0 < v) :
    ∃ M L : ℝ, Dynamics.IsRegularControlField (regFieldP1 δ v) M L := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_abs_deriv_smoothTransition
  let g₁ : ℝ × ℝ → ℝ := fun r ↦ r.1 ^ 2 * regInvR4 δ r.1 r.2
  let g₂ : ℝ × ℝ → ℝ := fun r ↦ r.2 ^ 2 * regInvR4 δ r.1 r.2
  let g₃ : ℝ × ℝ → ℝ := fun r ↦ r.1 * r.2 * regInvR4 δ r.1 r.2
  have hg₁_c1 : ContDiff ℝ 1 g₁ := (contDiff_fst.pow 2).mul (contDiff_regInvR4 hδ)
  have hg₂_c1 : ContDiff ℝ 1 g₂ := (contDiff_snd.pow 2).mul (contDiff_regInvR4 hδ)
  have hg₃_c1 : ContDiff ℝ 1 g₃ := (contDiff_fst.mul contDiff_snd).mul (contDiff_regInvR4 hδ)
  let c : Fin 5 → EuclideanSpace ℝ (Fin 5) → ℝ → ℝ :=
    fun i x u ↦ match i with
    | 0 => v * Real.cos u
    | 1 => v * Real.sin u
    | 2 => g₁ (x 0, x 1)
    | 3 => g₂ (x 0, x 1)
    | 4 => g₃ (x 0, x 1)
  have heq : regFieldP1 δ v =
      fun p ↦ WithLp.toLp 2 (fun i ↦ c i p.1 p.2) := by
    ext p i
    fin_cases i <;> rfl
  rw [heq]
  refine isRegularControlField_of_components c ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · exact continuous_const.mul (Real.continuous_cos.comp continuous_snd)
    · exact continuous_const.mul (Real.continuous_sin.comp continuous_snd)
    · exact hg₁_c1.continuous.comp
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 0).continuous.comp continuous_fst).prodMk
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 1).continuous.comp continuous_fst))
    · exact hg₂_c1.continuous.comp
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 0).continuous.comp continuous_fst).prodMk
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 1).continuous.comp continuous_fst))
    · exact hg₃_c1.continuous.comp
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 0).continuous.comp continuous_fst).prodMk
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 1).continuous.comp continuous_fst))
  · intro i u; fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact hg₁_c1.comp (contDiff_pair_proj 0 1)
    · exact hg₂_c1.comp (contDiff_pair_proj 0 1)
    · exact hg₃_c1.comp (contDiff_pair_proj 0 1)
  · intro i; fin_cases i
    · have hf : (fun p : EuclideanSpace ℝ (Fin 5) × ℝ ↦
          fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 5) ↦ v * Real.cos p.2) p.1) =
          fun _ ↦ (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) := by
        ext p; simp
      rw [hf]; exact continuous_const
    · have hf : (fun p : EuclideanSpace ℝ (Fin 5) × ℝ ↦
          fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 5) ↦ v * Real.sin p.2) p.1) =
          fun _ ↦ (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) := by
        ext p; simp
      rw [hf]; exact continuous_const
    · exact continuous_fderiv_comp_pair_proj hg₁_c1 0 1
    · exact continuous_fderiv_comp_pair_proj hg₂_c1 0 1
    · exact continuous_fderiv_comp_pair_proj hg₃_c1 0 1
  · intro i; fin_cases i
    · refine ⟨v, hv.le, fun _ u ↦ ?_⟩
      rw [abs_mul, abs_of_pos hv]
      exact mul_le_of_le_one_right hv.le (Real.abs_cos_le_one _)
    · refine ⟨v, hv.le, fun _ u ↦ ?_⟩
      rw [abs_mul, abs_of_pos hv]
      exact mul_le_of_le_one_right hv.le (Real.abs_sin_le_one _)
    · exact ⟨2 / δ ^ 2, by positivity, fun x _ ↦ abs_sq_fst_mul_regInvR4_le hδ (x 0) (x 1)⟩
    · exact ⟨2 / δ ^ 2, by positivity, fun x _ ↦ abs_sq_snd_mul_regInvR4_le hδ (x 0) (x 1)⟩
    · exact ⟨2 / δ ^ 2, by positivity, fun x _ ↦ abs_mul_regInvR4_le hδ (x 0) (x 1)⟩
  · intro i; fin_cases i
    · exact ⟨0, le_rfl, fun x u ↦ by simp [c]⟩
    · exact ⟨0, le_rfl, fun x u ↦ by simp [c]⟩
    · exact ⟨(30 + 16 * K) / δ ^ 3, by positivity, fun x _ ↦
        fderiv_comp_pair_proj_le hg₁_c1 (norm_fderiv_sq_fst_mul_regInvR4_le hδ hK) 0 1 x⟩
    · exact ⟨(30 + 16 * K) / δ ^ 3, by positivity, fun x _ ↦
        fderiv_comp_pair_proj_le hg₂_c1 (norm_fderiv_sq_snd_mul_regInvR4_le hδ hK) 0 1 x⟩
    · exact ⟨(30 + 16 * K) / δ ^ 3, by positivity, fun x _ ↦
        fderiv_comp_pair_proj_le hg₃_c1 (norm_fderiv_mul_regInvR4_le hδ hK) 0 1 x⟩

/-- Outside the cutoff ball `δ^2 ≤ x^2 + y^2`, `regFieldP3` agrees with the unregularized `(P3)`
dynamics. -/
theorem regFieldP3_eq_of_sq_add_sq_ge {δ v a : ℝ} (hδ : 0 < δ)
    {z : EuclideanSpace ℝ (Fin 6)} (hz : δ ^ 2 ≤ (z 0) ^ 2 + (z 1) ^ 2)
    (u : Set.Icc (-v * a) (v * a)) :
    regFieldP3 δ v a (z, u) = !₂[
      v * Real.cos (z 2),
      v * Real.sin (z 2),
      (u : ℝ) / v,
      (z 0) ^ 2 / ((z 0) ^ 2 + (z 1) ^ 2) ^ 2,
      (z 1) ^ 2 / ((z 0) ^ 2 + (z 1) ^ 2) ^ 2,
      (z 0) * (z 1) / ((z 0) ^ 2 + (z 1) ^ 2) ^ 2
    ] := by
  have hinv := regInvR4_eq_inv_of_le hδ hz
  ext i
  fin_cases i <;> simp [regFieldP3, hinv, div_eq_mul_inv]

/-- Outside the cutoff ball `δ^2 ≤ x^2 + y^2`, `regFieldP1` agrees with the unregularized `(P1)`
dynamics. -/
theorem regFieldP1_eq_of_sq_add_sq_ge {δ v : ℝ} (hδ : 0 < δ)
    {z : EuclideanSpace ℝ (Fin 5)} (hz : δ ^ 2 ≤ (z 0) ^ 2 + (z 1) ^ 2) (u : ℝ) :
    regFieldP1 δ v (z, u) = !₂[
      v * Real.cos u,
      v * Real.sin u,
      (z 0) ^ 2 / ((z 0) ^ 2 + (z 1) ^ 2) ^ 2,
      (z 1) ^ 2 / ((z 0) ^ 2 + (z 1) ^ 2) ^ 2,
      (z 0) * (z 1) / ((z 0) ^ 2 + (z 1) ^ 2) ^ 2
    ] := by
  have hinv := regInvR4_eq_inv_of_le hδ hz
  ext i
  fin_cases i <;> simp [regFieldP1, hinv, div_eq_mul_inv]

private lemma hasFDerivAt_unreg_info {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (hne : (z i) ^ 2 + (z j) ^ 2 ≠ 0) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ 2 / ((y i) ^ 2 + (y j) ^ 2) ^ 2)
      (((2 * z i * ((z j) ^ 2 - (z i) ^ 2)) / ((z i) ^ 2 + (z j) ^ 2) ^ 3) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i +
        ((-4 * (z i) ^ 2 * z j) / ((z i) ^ 2 + (z j) ^ 2) ^ 3) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j) z ∧
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (y j) ^ 2 / ((y i) ^ 2 + (y j) ^ 2) ^ 2)
      (((-4 * z i * (z j) ^ 2) / ((z i) ^ 2 + (z j) ^ 2) ^ 3) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i +
        ((2 * z j * ((z i) ^ 2 - (z j) ^ 2)) / ((z i) ^ 2 + (z j) ^ 2) ^ 3) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j) z ∧
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) * (y j) / ((y i) ^ 2 + (y j) ^ 2) ^ 2)
      (((z j * ((z j) ^ 2 - 3 * (z i) ^ 2)) / ((z i) ^ 2 + (z j) ^ 2) ^ 3) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i +
        ((z i * ((z i) ^ 2 - 3 * (z j) ^ 2)) / ((z i) ^ 2 + (z j) ^ 2) ^ 3) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j) z := by
  let pi := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i
  let pj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) pi z := pi.hasFDerivAt
  have hpj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) pj z := pj.hasFDerivAt
  have hr2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ 2 + (y j) ^ 2)
      ((2 * z i) • pi + (2 * z j) • pj) z := by
    refine ((hpi.pow 2).add (hpj.pow 2)).congr_fderiv ?_
    ext h
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.proj_apply, Nat.add_one_sub_one, pow_one, pi, pj]
    ring
  have hr4 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ((y i) ^ 2 + (y j) ^ 2) ^ 2)
      ((2 * ((z i) ^ 2 + (z j) ^ 2)) • ((2 * z i) • pi + (2 * z j) • pj)) z := by
    refine (hr2.pow 2).congr_fderiv ?_
    ext h
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.proj_apply, Nat.add_one_sub_one, pow_one, pi, pj]
    ring
  have hr4_ne : ((z i) ^ 2 + (z j) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (((y i) ^ 2 + (y j) ^ 2) ^ 2)⁻¹)
      ((-((((z i) ^ 2 + (z j) ^ 2) ^ 2) ^ 2)⁻¹) •
        ((2 * ((z i) ^ 2 + (z j) ^ 2)) • ((2 * z i) • pi + (2 * z j) • pj))) z := by
    have hi : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-((((z i) ^ 2 + (z j) ^ 2) ^ 2) ^ 2)⁻¹)
        (((z i) ^ 2 + (z j) ^ 2) ^ 2) := by
      simpa [sq] using hasDerivAt_inv hr4_ne
    exact hi.comp_hasFDerivAt z hr4
  refine ⟨?_, ?_, ?_⟩
  · have hm : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ 2 / ((y i) ^ 2 + (y j) ^ 2) ^ 2)
        ((z i) ^ 2 • ((-((((z i) ^ 2 + (z j) ^ 2) ^ 2) ^ 2)⁻¹) •
            ((2 * ((z i) ^ 2 + (z j) ^ 2)) • ((2 * z i) • pi + (2 * z j) • pj))) +
          (((z i) ^ 2 + (z j) ^ 2) ^ 2)⁻¹ • ((2 • z i ^ (2 - 1)) • pi)) z := by
      simpa only [Pi.mul_def, div_eq_mul_inv] using (hpi.pow 2).mul hinv
    refine hm.congr_fderiv ?_
    ext h
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.proj_apply, Nat.add_one_sub_one, pow_one, pi, pj]
    field_simp [hne]
    ring
  · have hm : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (y j) ^ 2 / ((y i) ^ 2 + (y j) ^ 2) ^ 2)
        ((z j) ^ 2 • ((-((((z i) ^ 2 + (z j) ^ 2) ^ 2) ^ 2)⁻¹) •
            ((2 * ((z i) ^ 2 + (z j) ^ 2)) • ((2 * z i) • pi + (2 * z j) • pj))) +
          (((z i) ^ 2 + (z j) ^ 2) ^ 2)⁻¹ • ((2 • z j ^ (2 - 1)) • pj)) z := by
      simpa only [Pi.mul_def, div_eq_mul_inv] using (hpj.pow 2).mul hinv
    refine hm.congr_fderiv ?_
    ext h
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.proj_apply, Nat.add_one_sub_one, pow_one, pi, pj]
    field_simp [hne]
    ring
  · have hm : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) * (y j) / ((y i) ^ 2 + (y j) ^ 2) ^ 2)
        ((z i * z j) • ((-((((z i) ^ 2 + (z j) ^ 2) ^ 2) ^ 2)⁻¹) •
            ((2 * ((z i) ^ 2 + (z j) ^ 2)) • ((2 * z i) • pi + (2 * z j) • pj))) +
          (((z i) ^ 2 + (z j) ^ 2) ^ 2)⁻¹ • (z i • pj + z j • pi)) z := by
      simpa only [Pi.mul_def, div_eq_mul_inv] using (hpi.mul hpj).mul hinv
    refine hm.congr_fderiv ?_
    ext h
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.proj_apply, pi, pj]
    field_simp [hne]
    ring

/-- Explicit state Jacobian formula for `regFieldP3 δ v a` on `δ^2 < (z 0)^2 + (z 1)^2`. -/
theorem fderiv_regFieldP3_eq {δ v a : ℝ} (hδ : 0 < δ)
    {z : EuclideanSpace ℝ (Fin 6)} (hz : δ ^ 2 < (z 0) ^ 2 + (z 1) ^ 2)
    (u : Set.Icc (-v * a) (v * a)) (h : EuclideanSpace ℝ (Fin 6)) :
    fderiv ℝ (fun y ↦ regFieldP3 δ v a (y, u)) z h = !₂[
      -v * Real.sin (z 2) * h 2,
      v * Real.cos (z 2) * h 2,
      0,
      (2 * z 0 * ((z 1) ^ 2 - (z 0) ^ 2) * h 0 - 4 * (z 0) ^ 2 * z 1 * h 1) /
        ((z 0) ^ 2 + (z 1) ^ 2) ^ 3,
      (-4 * z 0 * (z 1) ^ 2 * h 0 + 2 * z 1 * ((z 0) ^ 2 - (z 1) ^ 2) * h 1) /
        ((z 0) ^ 2 + (z 1) ^ 2) ^ 3,
      (z 1 * ((z 1) ^ 2 - 3 * (z 0) ^ 2) * h 0 + z 0 * ((z 0) ^ 2 - 3 * (z 1) ^ 2) * h 1) /
        ((z 0) ^ 2 + (z 1) ^ 2) ^ 3
    ] := by
  let unreg : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) := fun y ↦ !₂[
    v * Real.cos (y 2),
    v * Real.sin (y 2),
    (u : ℝ) / v,
    (y 0) ^ 2 / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2,
    (y 1) ^ 2 / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2,
    (y 0) * (y 1) / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2
  ]
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 6) | δ ^ 2 < (y 0) ^ 2 + (y 1) ^ 2} :=
    isOpen_lt continuous_const
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 0).continuous.pow 2).add
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 1).continuous.pow 2))
  have hev : (fun y ↦ regFieldP3 δ v a (y, u)) =ᶠ[𝓝 z] unreg := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact regFieldP3_eq_of_sq_add_sq_ge hδ hy.le u
  rw [hev.fderiv_eq]
  have hne : (z 0) ^ 2 + (z 1) ^ 2 ≠ 0 :=
    ne_of_gt ((sq_pos_of_pos hδ).trans hz)
  obtain ⟨hf3, hf4, hf5⟩ := hasFDerivAt_unreg_info z 0 1 hne
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ v * Real.cos (y 2))
      ((-v * Real.sin (z 2)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2) z := by
    refine (((Real.hasDerivAt_cos (z 2)).comp_hasFDerivAt z
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2).hasFDerivAt).const_mul v).congr_fderiv ?_
    ext w; change v * (-Real.sin (z 2) * w 2) = (-v * Real.sin (z 2)) * w 2; ring
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ v * Real.sin (y 2))
      ((v * Real.cos (z 2)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2) z := by
    refine (((Real.hasDerivAt_sin (z 2)).comp_hasFDerivAt z
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 6 ↦ ℝ) 2).hasFDerivAt).const_mul v).congr_fderiv ?_
    ext w; change v * (Real.cos (z 2) * w 2) = (v * Real.cos (z 2)) * w 2; ring
  have hf2 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (u : ℝ) / v)
      (0 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ) z :=
    hasFDerivAt_const _ _
  let b : Fin 6 → EuclideanSpace ℝ (Fin 6) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hunreg_eq : unreg = fun y ↦
      (v * Real.cos (y 2)) • b 0 + (v * Real.sin (y 2)) • b 1 + ((u : ℝ) / v) • b 2 +
        ((y 0) ^ 2 / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2) • b 3 +
        ((y 1) ^ 2 / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2) • b 4 +
        ((y 0) * (y 1) / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2) • b 5 := by
    ext y i
    fin_cases i <;> simp [unreg, b]
  have hhas := ((((hf0.smul_const (b 0)).add (hf1.smul_const (b 1))).add
    (hf2.smul_const (b 2))).add (hf3.smul_const (b 3))).add (hf4.smul_const (b 4)) |>.add
    (hf5.smul_const (b 5))
  change HasFDerivAt (fun y ↦
      (v * Real.cos (y 2)) • b 0 + (v * Real.sin (y 2)) • b 1 + ((u : ℝ) / v) • b 2 +
        ((y 0) ^ 2 / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2) • b 3 +
        ((y 1) ^ 2 / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2) • b 4 +
        ((y 0) * (y 1) / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2) • b 5) _ z at hhas
  rw [hunreg_eq, hhas.fderiv]
  ext i
  fin_cases i <;> simp [b] <;> ring

/-- Explicit state Jacobian formula for `regFieldP1 δ v` on `δ^2 < (z 0)^2 + (z 1)^2`. -/
theorem fderiv_regFieldP1_eq {δ v : ℝ} (hδ : 0 < δ)
    {z : EuclideanSpace ℝ (Fin 5)} (hz : δ ^ 2 < (z 0) ^ 2 + (z 1) ^ 2)
    (u : ℝ) (h : EuclideanSpace ℝ (Fin 5)) :
    fderiv ℝ (fun y ↦ regFieldP1 δ v (y, u)) z h = !₂[
      0,
      0,
      (2 * z 0 * ((z 1) ^ 2 - (z 0) ^ 2) * h 0 - 4 * (z 0) ^ 2 * z 1 * h 1) /
        ((z 0) ^ 2 + (z 1) ^ 2) ^ 3,
      (-4 * z 0 * (z 1) ^ 2 * h 0 + 2 * z 1 * ((z 0) ^ 2 - (z 1) ^ 2) * h 1) /
        ((z 0) ^ 2 + (z 1) ^ 2) ^ 3,
      (z 1 * ((z 1) ^ 2 - 3 * (z 0) ^ 2) * h 0 + z 0 * ((z 0) ^ 2 - 3 * (z 1) ^ 2) * h 1) /
        ((z 0) ^ 2 + (z 1) ^ 2) ^ 3
    ] := by
  let unreg : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) := fun y ↦ !₂[
    v * Real.cos u,
    v * Real.sin u,
    (y 0) ^ 2 / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2,
    (y 1) ^ 2 / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2,
    (y 0) * (y 1) / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2
  ]
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 5) | δ ^ 2 < (y 0) ^ 2 + (y 1) ^ 2} :=
    isOpen_lt continuous_const
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 0).continuous.pow 2).add
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 1).continuous.pow 2))
  have hev : (fun y ↦ regFieldP1 δ v (y, u)) =ᶠ[𝓝 z] unreg := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact regFieldP1_eq_of_sq_add_sq_ge hδ hy.le u
  rw [hev.fderiv_eq]
  have hne : (z 0) ^ 2 + (z 1) ^ 2 ≠ 0 :=
    ne_of_gt ((sq_pos_of_pos hδ).trans hz)
  obtain ⟨hf2, hf3, hf4⟩ := hasFDerivAt_unreg_info z 0 1 hne
  have hf0 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 5) ↦ v * Real.cos u)
      (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) z :=
    hasFDerivAt_const _ _
  have hf1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 5) ↦ v * Real.sin u)
      (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) z :=
    hasFDerivAt_const _ _
  let b : Fin 5 → EuclideanSpace ℝ (Fin 5) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hunreg_eq : unreg = fun y ↦
      (v * Real.cos u) • b 0 + (v * Real.sin u) • b 1 +
        ((y 0) ^ 2 / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2) • b 2 +
        ((y 1) ^ 2 / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2) • b 3 +
        ((y 0) * (y 1) / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2) • b 4 := by
    ext y i
    fin_cases i <;> simp [unreg, b]
  have hhas := (((hf0.smul_const (b 0)).add (hf1.smul_const (b 1))).add
    (hf2.smul_const (b 2))).add (hf3.smul_const (b 3)) |>.add (hf4.smul_const (b 4))
  change HasFDerivAt (fun y ↦
      (v * Real.cos u) • b 0 + (v * Real.sin u) • b 1 +
        ((y 0) ^ 2 / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2) • b 2 +
        ((y 1) ^ 2 / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2) • b 3 +
        ((y 0) * (y 1) / ((y 0) ^ 2 + (y 1) ^ 2) ^ 2) • b 4) _ z at hhas
  rw [hunreg_eq, hhas.fderiv]
  ext i
  fin_cases i <;> simp [b] <;> ring

end RegularizedFields

end Papers.arxiv_2103_02059
