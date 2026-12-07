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

public import Papers.arxiv_2103_02059.Adjoints
public import Papers.arxiv_2103_02059.Formulations
public import Papers.arxiv_2103_02059.RegularizedFields

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maximum Principle for Observer Path Planning Problem `(P3)`

This module establishes nonvanishing of `(P3)` and `(P1)` adjoint vectors via strict positivity of
the Fisher information trace and derives the Pontryagin Maximum Principle (in minimization form)
for optimal and `C⁰`-locally optimal trajectories of the curvature-constrained problem `(P3)` from
C. Yalçın Kaya, *Observer Path Planning for Maximum Information* (`arXiv:2103.02059v2`,
Section 2.1).

## Main declarations

* `Papers.arxiv_2103_02059.adjointP3_ne_zero`,
  `Papers.arxiv_2103_02059.adjointP1_ne_zero`: nonvanishing of `(P3)` and `(P1)` adjoint vectors
  along any non-colliding trajectory.
* `Papers.arxiv_2103_02059.local_maximumPrinciple_P3`,
  `Papers.arxiv_2103_02059.maximumPrinciple_P3`: necessary conditions of optimality for `(P3)`.

## Source correspondence

* `bot6.tex`, Section 2.1 (Maximum Principle for Problem `(P3)`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2103_02059

/-! ### Nonvanishing of adjoint vectors via Fisher information positivity -/

section NonvanishingAdjoint

private lemma fisher_trace_pos {tf : ℝ} (htf : 0 < tf) {x y : ℝ → ℝ}
    (hx : ContinuousOn x (Icc 0 tf)) (hy : ContinuousOn y (Icc 0 tf))
    (hnc : ∀ t ∈ Icc 0 tf, x t ^ 2 + y t ^ 2 ≠ 0) :
    0 < (∫ t in (0 : ℝ)..tf, x t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2) +
      ∫ t in (0 : ℝ)..tf, y t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2 := by
  have hden_c : ContinuousOn (fun t ↦ (x t ^ 2 + y t ^ 2) ^ 2) (Icc 0 tf) :=
    ((hx.pow 2).add (hy.pow 2)).pow 2
  have hden_ne : ∀ t ∈ Icc 0 tf, (x t ^ 2 + y t ^ 2) ^ 2 ≠ 0 :=
    fun t ht ↦ pow_ne_zero 2 (hnc t ht)
  have h1c : ContinuousOn (fun t ↦ x t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2) (Icc 0 tf) :=
    (hx.pow 2).div hden_c hden_ne
  have h2c : ContinuousOn (fun t ↦ y t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2) (Icc 0 tf) :=
    (hy.pow 2).div hden_c hden_ne
  have hi1 : IntervalIntegrable (fun t ↦ x t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr h1c.integrableOn_Icc
  have hi2 : IntervalIntegrable (fun t ↦ y t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr h2c.integrableOn_Icc
  rw [← intervalIntegral.integral_add hi1 hi2]
  have heq : EqOn
      (fun t ↦ x t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2 + y t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2)
      (fun t ↦ (x t ^ 2 + y t ^ 2)⁻¹) (Icc 0 tf) := fun t ht ↦ by
    have hpos : 0 < x t ^ 2 + y t ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm (hnc t ht))
    field_simp [hpos.ne']
  have hinv_c : ContinuousOn (fun t ↦ (x t ^ 2 + y t ^ 2)⁻¹) (Icc 0 tf) :=
    ((hx.pow 2).add (hy.pow 2)).inv₀ hnc
  have heq_uIcc : EqOn
      (fun t ↦ x t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2 + y t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2)
      (fun t ↦ (x t ^ 2 + y t ^ 2)⁻¹) (uIcc 0 tf) := by
    rwa [uIcc_of_le htf.le]
  rw [intervalIntegral.integral_congr heq_uIcc]
  exact intervalIntegral.integral_pos htf hinv_c
    (fun t _ ↦ inv_nonneg.mpr (by positivity))
    ⟨0, left_mem_Icc.mpr htf.le,
      inv_pos.mpr (lt_of_le_of_ne (by positivity)
        (Ne.symm (hnc 0 (left_mem_Icc.mpr htf.le))))⟩

/-- Along any `(P3)`-admissible trajectory with its adjoint `lam`, the adjoint vector is nonzero
at every time `t ∈ [0, tf]`, because `z1(tf) + z2(tf) > 0` implies `(λ_{z1}, λ_{z2}) ≠ (0, 0)`. -/
theorem adjointP3_ne_zero {tf v x0 y0 θ0 a : ℝ} {s lam : Fin 6 → W12Interval tf}
    {u : LinfInterval tf} (hadm : IsAdjointP3 tf v s lam)
    (hs : IsAdmissibleP3 tf v x0 y0 θ0 a s u) :
    ∀ t ∈ Icc 0 tf, w12VecRep hs.1.1 lam t ≠ 0 := by
  obtain ⟨htf, -, -, hnc, -⟩ := hs.1
  have hadj := (adjointP3_expanded_iff htf s lam hnc).mp hadm
  have hx_c : ContinuousOn (fun t ↦ w12VecRep htf s t 0) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).continuous.comp_continuousOn
      (w12VecRep_continuousOn htf s)
  have hy_c : ContinuousOn (fun t ↦ w12VecRep htf s t 1) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).continuous.comp_continuousOn
      (w12VecRep_continuousOn htf s)
  have hz1 : w12VecRep htf s tf 3 =
      ∫ t in (0 : ℝ)..tf, fisherIntegrand22 (fun r ↦ w12VecRep htf s r 0)
        (fun r ↦ w12VecRep htf s r 1) t := by
    simpa only [one_pow, inv_one, one_mul] using
      (det_fisherMatrix_eq_P3 (σ := 1) hs).2.1.symm.trans (by simp [fisherMatrix_11])
  have hz2 : w12VecRep htf s tf 4 =
      ∫ t in (0 : ℝ)..tf, fisherIntegrand11 (fun r ↦ w12VecRep htf s r 0)
        (fun r ↦ w12VecRep htf s r 1) t := by
    simpa only [one_pow, inv_one, one_mul] using
      (det_fisherMatrix_eq_P3 (σ := 1) hs).1.symm.trans (by simp [fisherMatrix_00])
  have hpos : 0 < w12VecRep htf s tf 3 + w12VecRep htf s tf 4 := by
    rw [hz1, hz2]
    simpa only [fisherIntegrand22_def, fisherIntegrand11_def] using
      fisher_trace_pos htf hx_c hy_c hnc
  intro t ht heq
  have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z 3) heq
  have h4 := congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z 4) heq
  simp only [PiLp.zero_apply] at h3 h4
  have hz := hadj.1 t ht
  rw [hz.1] at h3
  rw [hz.2.1] at h4
  linarith

/-- Along any `(P1)`-admissible trajectory with its adjoint `lamt`, the adjoint vector is nonzero
at every time `t ∈ [0, tf]`, because `z1(tf) + z2(tf) > 0` implies `(λ_{z1}, λ_{z2}) ≠ (0, 0)`. -/
theorem adjointP1_ne_zero {tf v x0 y0 : ℝ} {st lamt : Fin 5 → W12Interval tf}
    {θ : L2Interval tf} (hadm : IsAdjointP1 tf v st lamt)
    (hst : IsAdmissibleP1 tf v x0 y0 st θ) :
    ∀ t ∈ Icc 0 tf, w12VecRep hst.1 lamt t ≠ 0 := by
  have hst' := hst
  obtain ⟨htf, -, -, hnc, -⟩ := hst'
  have hadj := (adjointP1_expanded_iff htf st lamt hnc).mp hadm
  have hx_c : ContinuousOn (fun t ↦ w12VecRep htf st t 0) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).continuous.comp_continuousOn
      (w12VecRep_continuousOn htf st)
  have hy_c : ContinuousOn (fun t ↦ w12VecRep htf st t 1) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).continuous.comp_continuousOn
      (w12VecRep_continuousOn htf st)
  have hz1 : w12VecRep htf st tf 2 =
      ∫ t in (0 : ℝ)..tf, fisherIntegrand22 (fun r ↦ w12VecRep htf st r 0)
        (fun r ↦ w12VecRep htf st r 1) t := by
    simpa only [one_pow, inv_one, one_mul] using
      (det_fisherMatrix_eq_aux (σ := 1) hst).2.1.symm.trans (by simp [fisherMatrix_11])
  have hz2 : w12VecRep htf st tf 3 =
      ∫ t in (0 : ℝ)..tf, fisherIntegrand11 (fun r ↦ w12VecRep htf st r 0)
        (fun r ↦ w12VecRep htf st r 1) t := by
    simpa only [one_pow, inv_one, one_mul] using
      (det_fisherMatrix_eq_aux (σ := 1) hst).1.symm.trans (by simp [fisherMatrix_00])
  have hpos : 0 < w12VecRep htf st tf 2 + w12VecRep htf st tf 3 := by
    rw [hz1, hz2]
    simpa only [fisherIntegrand22_def, fisherIntegrand11_def] using
      fisher_trace_pos htf hx_c hy_c hnc
  intro t ht heq
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 2) heq
  have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 3) heq
  simp only [PiLp.zero_apply] at h2 h3
  have hz := hadj.1 t ht
  rw [hz.1] at h2
  rw [hz.2.1] at h3
  linarith

end NonvanishingAdjoint

/-! ### Common geometric and adjoint-duality helpers -/

section Helpers

/-- If two coordinates `(i, j)` of `z0 : EuclideanSpace ℝ (Fin n)` satisfy
`2 * δ ^ 2 ≤ z0 i ^ 2 + z0 j ^ 2` with `0 < δ`, then any vector `z` within Euclidean distance
`((√2 - 1) / 2) * δ` of `z0` satisfies `δ ^ 2 < z i ^ 2 + z j ^ 2`. -/
theorem sq_add_sq_gt_of_norm_sub_lt {n : ℕ} {i j : Fin n} {δ : ℝ} (hδ : 0 < δ)
    {z z0 : EuclideanSpace ℝ (Fin n)}
    (hz0 : 2 * δ ^ 2 ≤ z0 i ^ 2 + z0 j ^ 2)
    (hdist : ‖z - z0‖ < ((√2 - 1) / 2) * δ) :
    δ ^ 2 < z i ^ 2 + z j ^ 2 := by
  have hi : |z i - z0 i| ≤ ‖z - z0‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - z0) i
  have hj : |z j - z0 j| ≤ ‖z - z0‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - z0) j
  have hsq2 : ‖!₂[z i, z j] - !₂[z0 i, z0 j]‖ ≤ √2 * ‖z - z0‖ := by
    have hsq : ‖!₂[z i, z j] - !₂[z0 i, z0 j]‖ ^ 2 ≤ (√2 * ‖z - z0‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt zero_le_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have h1 : (z i - z0 i) ^ 2 ≤ ‖z - z0‖ ^ 2 := by
        rw [← sq_abs (z i - z0 i)]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      have h2 : (z j - z0 j) ^ 2 ≤ ‖z - z0‖ ^ 2 := by
        rw [← sq_abs (z j - z0 j)]
        exact pow_le_pow_left₀ (abs_nonneg _) hj 2
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hn0 : √(2 * δ ^ 2) ≤ ‖(!₂[z0 i, z0 j] : EuclideanSpace ℝ (Fin 2))‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact Real.sqrt_le_sqrt hz0
  have hn0' : √2 * δ ≤ ‖(!₂[z0 i, z0 j] : EuclideanSpace ℝ (Fin 2))‖ := by
    rwa [Real.sqrt_mul zero_le_two, Real.sqrt_sq hδ.le] at hn0
  have hrev := norm_sub_norm_le (!₂[z0 i, z0 j] : EuclideanSpace ℝ (Fin 2)) !₂[z i, z j]
  have hsqrt2_lt2 : √2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hnorm_lt : √2 * ‖z - z0‖ < (√2 - 1) * δ := by
    calc √2 * ‖z - z0‖ ≤ 2 * ‖z - z0‖ := mul_le_mul_of_nonneg_right hsqrt2_lt2.le (norm_nonneg _)
      _ < 2 * (((√2 - 1) / 2) * δ) := by linarith
      _ = (√2 - 1) * δ := by ring
  have hsub_pos : δ < ‖(!₂[z i, z j] : EuclideanSpace ℝ (Fin 2))‖ := by
    have : ‖(!₂[z0 i, z0 j] : EuclideanSpace ℝ (Fin 2))‖ -
        ‖(!₂[z i, z j] : EuclideanSpace ℝ (Fin 2))‖ ≤ √2 * ‖z - z0‖ := by
      simpa [norm_sub_rev] using hrev.trans (by simpa [norm_sub_rev] using hsq2)
    linarith
  have hsq_pos : δ ^ 2 < ‖(!₂[z i, z j] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 :=
    pow_lt_pow_left₀ hsub_pos hδ.le two_ne_zero
  rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq_pos

private lemma sqrt_two_sub_one_pos : 0 < (√2 - 1) / 2 := by
  have : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  linarith

private lemma toDual_symm_comp_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (L : E) :
    (InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ L).comp A) = A.adjoint L := by
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- Any continuous curve `rep : ℝ → EuclideanSpace ℝ (Fin n)` on `[0, tf]` (`0 < tf`) whose
`(i, j)` projection never vanishes on `[0, tf]` admits a positive radius `δ > 0` such that
`2 * δ ^ 2 ≤ rep t i ^ 2 + rep t j ^ 2` for all `t ∈ [0, tf]`. -/
theorem exists_min_sq_radius {n : ℕ} {tf : ℝ} (htf : 0 < tf)
    (rep : ℝ → EuclideanSpace ℝ (Fin n)) (hrep : ContinuousOn rep (Icc 0 tf))
    (i j : Fin n) (hnc : ∀ t ∈ Icc 0 tf, rep t i ^ 2 + rep t j ^ 2 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 tf, 2 * δ ^ 2 ≤ rep t i ^ 2 + rep t j ^ 2 := by
  have hcont : ContinuousOn (fun t ↦ rep t i ^ 2 + rep t j ^ 2) (Icc 0 tf) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hrep).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hrep).pow 2)
  obtain ⟨tmin, htmin_mem, htmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr htf.le⟩ hcont
  set m : ℝ := rep tmin i ^ 2 + rep tmin j ^ 2
  have hm : 0 < m := lt_of_le_of_ne (by positivity) (Ne.symm (hnc tmin htmin_mem))
  refine ⟨√(m / 2), Real.sqrt_pos.mpr (by positivity), fun t ht ↦ ?_⟩
  rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ m two_ne_zero]
  exact htmin ht

/-- Given a regular control field `f`, a control `u_bar` on `[0, tf]` (`0 < tf`), and a continuous
curve `p` satisfying the backward integral adjoint equation along the trajectory from `x₀`, the
negated curve `-p` lifts to a `W^{1,2}` tuple `lam` whose continuous representative equals `-p` on
`[0, tf]` and has derivative `-(J(t)^* (-p(t)))` almost everywhere on `[0, tf]`. -/
theorem ae_hasDerivAt_neg_w12VecRep_of_adjoint {n : ℕ} {U : Type*} [TopologicalSpace U]
    {f : EuclideanSpace ℝ (Fin n) × U → EuclideanSpace ℝ (Fin n)} {M L tf : ℝ}
    (hf : Dynamics.IsRegularControlField f M L) (htf : 0 < tf)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u_bar : Dynamics.EkelandControl 0 tf U)
    {p : ℝ → EuclideanSpace ℝ (Fin n)} (hp_cont : ContinuousOn p (Icc 0 tf))
    (hp_sol : ∀ t ∈ Icc 0 tf,
      p t = p tf + ∫ s in t..tf, (Dynamics.controlJacobian hf htf.le x₀ u_bar s).adjoint (p s)) :
    ∃ lam : Fin n → W12Interval tf,
      (∀ t ∈ Icc 0 tf, w12VecRep htf lam t = -p t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf),
        HasDerivAt (w12VecRep htf lam)
          (-((Dynamics.controlJacobian hf htf.le x₀ u_bar t).adjoint (-p t))) t) := by
  set J := Dynamics.controlJacobian hf htf.le x₀ u_bar
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (J t).adjoint (p t)
  have hJ_meas : AEStronglyMeasurable J (volume.restrict (Icc 0 tf)) :=
    Dynamics.aestronglyMeasurable_controlJacobian hf htf.le x₀ u_bar
  have hadj_cont : Continuous
      (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ A.adjoint) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n))).continuous
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc 0 tf)) := by
    have hp_meas : AEStronglyMeasurable p (volume.restrict (Icc 0 tf)) :=
      hp_cont.aestronglyMeasurable measurableSet_Icc
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hadj_cont.comp_aestronglyMeasurable hJ_meas).prodMk hp_meas)
  obtain ⟨Kp, hKp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  have hg_memLp : MemLp g 2 (volume.restrict (Icc 0 tf)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Icc 0 tf)) := ⟨by simp⟩
    refine MemLp.of_bound hg_meas (L * max Kp 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hJ_bd : ‖(J t).adjoint‖ ≤ L := by
      rw [LinearIsometryEquiv.norm_map]
      exact Dynamics.norm_controlJacobian_le hf htf.le x₀ u_bar t
    exact ((J t).adjoint.le_opNorm (p t)).trans
      (mul_le_mul hJ_bd ((hKp t ht).trans (le_max_left _ _)) (norm_nonneg _) hf.nonneg_lip)
  have hg_int : IntegrableOn g (Icc 0 tf) := hg_memLp.integrable one_le_two
  have h_eq_add : ∀ t ∈ Icc 0 tf, -p t = -p 0 + ∫ s in (0 : ℝ)..t, g s := by
    intro t ht
    have hi_0tf : IntervalIntegrable g volume 0 tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr hg_int
    have hi_0t : IntervalIntegrable g volume 0 t :=
      hi_0tf.mono_set (uIcc_subset_uIcc_left (uIcc_of_le htf.le ▸ ht))
    have hi_ttf : IntervalIntegrable g volume t tf :=
      hi_0tf.mono_set (uIcc_subset_uIcc_right (uIcc_of_le htf.le ▸ ht))
    have h0 := hp_sol 0 (left_mem_Icc.mpr htf.le)
    have ht' := hp_sol t ht
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_0t hi_ttf
    have hsub : p 0 = p t + ∫ s in (0 : ℝ)..t, g s := by
      rw [h0, ← hsplit]
      calc p tf + ((∫ s in (0 : ℝ)..t, g s) + ∫ s in t..tf, g s)
        _ = (p tf + ∫ s in t..tf, g s) + ∫ s in (0 : ℝ)..t, g s := by abel
        _ = p t + ∫ s in (0 : ℝ)..t, g s := by rw [ht']
    calc -p t = -p 0 + (p 0 - p t) := by abel
      _ = -p 0 + ∫ s in (0 : ℝ)..t, g s := by rw [hsub]; abel
  obtain ⟨lam, hlam_rep, -⟩ :=
    exists_w12Vec_of_eq_add_intervalIntegral htf hg_memLp h_eq_add
  have h_ae :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      htf.le hg_int).mpr h_eq_add).2
  refine ⟨lam, hlam_rep, ?_⟩
  have hderiv_Ioo := ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) h_ae
  refine ae_mono (le_of_eq restrict_Ioo_eq_restrict_Icc.symm) ?_
  filter_upwards [hderiv_Ioo, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
  have hev : (fun r ↦ -p r) =ᶠ[𝓝 t] w12VecRep htf lam := by
    filter_upwards [isOpen_Ioo.mem_nhds htIoo] with r hr
    exact (hlam_rep r (Ioo_subset_Icc_self hr)).symm
  have hd_lam := ht.congr_of_eventuallyEq hev.symm
  have hg_eq : g t = -(J t).adjoint (-p t) := by
    dsimp only [g]
    rw [map_neg, neg_neg]
  rwa [hg_eq] at hd_lam

end Helpers

/-! ### Pontryagin Maximum Principle for Problem `(P3)` -/

section MaximumPrincipleP3

private lemma contDiff_terminalCostP3 : ContDiff ℝ 1 terminalCostP3 := by
  have hp : ∀ i : Fin 6, ContDiff ℝ 1 (fun s : EuclideanSpace ℝ (Fin 6) ↦ s i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((hp 5).pow 2).sub ((hp 3).mul (hp 4))

private lemma adjoint_fderiv_regFieldP3 {δ v a M Lip : ℝ} (hδ : 0 < δ)
    (hreg : Dynamics.IsRegularControlField (regFieldP3 δ v a) M Lip)
    {z : EuclideanSpace ℝ (Fin 6)} (hz : δ ^ 2 < z 0 ^ 2 + z 1 ^ 2)
    (u : Set.Icc (-v * a) (v * a)) (L : EuclideanSpace ℝ (Fin 6)) :
    (fderiv ℝ (fun y ↦ regFieldP3 δ v a (y, u)) z).adjoint L =
      hamiltonianP3Grad v z 0 L := by
  rw [← hamiltonianP3Grad_eq_const_u v z (u : ℝ) L, hamiltonianP3Grad_def]
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 6) | δ ^ 2 < y 0 ^ 2 + y 1 ^ 2} :=
    isOpen_lt continuous_const
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).continuous.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).continuous.pow 2))
  have hev : (fun y ↦ hamiltonianP3 v y (u : ℝ) L) =ᶠ[𝓝 z]
      fun y ↦ inner ℝ L (regFieldP3 δ v a (y, u)) := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    rw [hamiltonianP3_def, regFieldP3_eq_of_sq_add_sq_ge hδ hy.le u, PiLp.inner_apply,
      Fin.sum_univ_six]
    simp [RCLike.inner_apply]
    ring
  have hfd_f : HasFDerivAt (fun y ↦ regFieldP3 δ v a (y, u))
      (fderiv ℝ (fun y ↦ regFieldP3 δ v a (y, u)) z) z :=
    (hreg.differentiable_state u z).hasFDerivAt
  have hfd_inner : HasFDerivAt (fun y ↦ inner ℝ L (regFieldP3 δ v a (y, u)))
      ((innerSL ℝ L).comp (fderiv ℝ (fun y ↦ regFieldP3 δ v a (y, u)) z)) z :=
    (innerSL ℝ L).hasFDerivAt.comp z hfd_f
  rw [hev.fderiv_eq, hfd_inner.fderiv]
  exact (toDual_symm_comp_innerSL _ L).symm

/-- Local Pontryagin Maximum Principle for Problem `(P3)`: any `C⁰`-local minimizer `(s, u)` of
`(P3)` admits a continuous `W^{1,2}` adjoint vector `lam` satisfying the adjoint ODE and
transversality condition `IsAdjointP3`, nonvanishing on `[0, tf]`, and the a.e. Hamiltonian
minimization condition `H(s(t), u(t), λ(t)) ≤ H(s(t), w, λ(t))` (equivalently
`λ_θ(t) u(t) ≤ λ_θ(t) w`) for all `|w| ≤ v a`. -/
theorem local_maximumPrinciple_P3 {tf v x0 y0 θ0 a : ℝ}
    {s : Fin 6 → W12Interval tf} {u : LinfInterval tf}
    (hs : IsAdmissibleP3 tf v x0 y0 θ0 a s u)
    (hloc : ∃ ρ > 0, ∀ (s' : Fin 6 → W12Interval tf) (u' : LinfInterval tf),
      IsAdmissibleP3 tf v x0 y0 θ0 a s' u' →
      (∀ t ∈ Icc 0 tf, ‖w12VecRep hs.1.1 s' t - w12VecRep hs.1.1 s t‖ < ρ) →
      mayerObjectiveP3 tf s ≤ mayerObjectiveP3 tf s') :
    ∃ lam : Fin 6 → W12Interval tf,
      IsAdjointP3 tf v s lam ∧
      (∀ t ∈ Icc 0 tf, w12VecRep hs.1.1 lam t ≠ 0) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf), ∀ w ∈ Icc (-v * a) (v * a),
        hamiltonianP3 v (w12VecRep hs.1.1 s t) (u t) (w12VecRep hs.1.1 lam t) ≤
          hamiltonianP3 v (w12VecRep hs.1.1 s t) w (w12VecRep hs.1.1 lam t)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf), ∀ w ∈ Icc (-v * a) (v * a),
        w12VecRep hs.1.1 lam t 2 * u t ≤ w12VecRep hs.1.1 lam t 2 * w) := by
  obtain ⟨⟨htf, hv, h0, hnc, hode⟩, ha, hu_bnd⟩ := hs
  obtain ⟨ρ, hρ_pos, hρ⟩ := hloc
  set rep_s := w12VecRep htf s
  obtain ⟨δ, hδ, hδ_le⟩ :=
    exists_min_sq_radius htf rep_s (w12VecRep_continuousOn htf s) 0 1 hnc
  obtain ⟨M, Lip, hreg⟩ := exists_isRegularControlField_regFieldP3 hδ hv ha
  have hva : -v * a ≤ v * a := by
    have : 0 ≤ v * a := mul_nonneg hv.le ha
    linarith
  let U := Set.Icc (-v * a) (v * a)
  let clamp : ℝ → U := fun w ↦
    ⟨max (-v * a) (min (v * a) w),
      ⟨le_max_left _ _, max_le hva (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let u_bar : Dynamics.EkelandControl 0 tf U :=
    Dynamics.EkelandControl.mk (clamp ∘ u)
      (hclamp_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
  have hu_eq : ∀ᵐ t ∂volume.restrict (Icc 0 tf), (u_bar.rep t : ℝ) = u t := by
    have hrep_ae := Dynamics.EkelandControl.rep_mk_ae (a := 0) (b := tf) (clamp ∘ u)
      (hclamp_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    filter_upwards [hrep_ae, hu_bnd] with t htu hbd
    have hmem : u t ∈ U := abs_le.mp hbd |>.imp (by intro h; linarith) (by intro h; exact h)
    have hc : clamp (u t) = ⟨u t, hmem⟩ := by
      ext
      dsimp only [clamp]
      rw [min_eq_right hmem.2, max_eq_right hmem.1]
    have hval := congrArg Subtype.val htu
    simpa [u_bar, hc] using hval
  let x₀ : EuclideanSpace ℝ (Fin 6) := !₂[x0, y0, θ0, 0, 0, 0]
  have hx_bar_eq : EqOn (Dynamics.controlTraj hreg htf.le x₀ u_bar) rep_s (Icc 0 tf) := by
    have hint_ub : IntegrableOn (fun τ ↦ regFieldP3 δ v a (rep_s τ, u_bar.rep τ)) (Icc 0 tf) :=
      (hreg.isCaratheodoryLipschitzOn_control htf.le
        u_bar.aestronglyMeasurable_rep).integrableOn_comp (w12VecRep_continuousOn htf s)
    have hode_ub : ∀ᵐ τ ∂volume.restrict (Icc 0 tf),
        HasDerivAt rep_s (regFieldP3 δ v a (rep_s τ, u_bar.rep τ)) τ := by
      filter_upwards [hode, hu_eq, ae_restrict_mem measurableSet_Icc] with τ hτ htu hmem
      have hsq : δ ^ 2 ≤ rep_s τ 0 ^ 2 + rep_s τ 1 ^ 2 := by
        have := hδ_le τ hmem
        linarith [sq_nonneg δ]
      rwa [regFieldP3_eq_of_sq_add_sq_ge hδ hsq (u_bar.rep τ), htu, ← dynP3_def]
    have heq_add :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        htf.le hint_ub (x := rep_s)).mp
        ⟨w12VecRep_absolutelyContinuousOnInterval_vec htf s, hode_ub⟩)
    rw [h0] at heq_add
    exact (Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hreg htf.le
      (w12VecRep_continuousOn htf s) heq_add).symm
  let ρ' : ℝ := min ρ (((√2 - 1) / 2) * δ)
  have hρ'_pos : 0 < ρ' := lt_min hρ_pos (mul_pos sqrt_two_sub_one_pos hδ)
  have hmin_pmp : ∃ r > 0, ∀ u' ∈ (Set.univ : Set (Dynamics.EkelandControl 0 tf U)),
      (∀ t ∈ Icc 0 tf,
        ‖Dynamics.controlTraj hreg htf.le x₀ u' t -
          Dynamics.controlTraj hreg htf.le x₀ u_bar t‖ < r) →
      terminalCostP3 (Dynamics.controlTraj hreg htf.le x₀ u_bar tf) ≤
        terminalCostP3 (Dynamics.controlTraj hreg htf.le x₀ u' tf) := by
    refine ⟨ρ', hρ'_pos, fun u' _ hdist ↦ ?_⟩
    set x' := Dynamics.controlTraj hreg htf.le x₀ u'
    have hx'_dist : ∀ t ∈ Icc 0 tf, ‖x' t - rep_s t‖ < ρ' := fun t ht ↦ by
      simpa only [hx_bar_eq ht] using hdist t ht
    have hx'_nc : ∀ t ∈ Icc 0 tf, δ ^ 2 < x' t 0 ^ 2 + x' t 1 ^ 2 := fun t ht ↦
      sq_add_sq_gt_of_norm_sub_lt hδ (hδ_le t ht)
        ((hx'_dist t ht).trans_le (min_le_right _ _))
    have hu'_meas : AEStronglyMeasurable (fun t ↦ (u'.rep t : ℝ))
        (volume.restrict (Icc 0 tf)) :=
      continuous_subtype_val.comp_aestronglyMeasurable u'.aestronglyMeasurable_rep
    have hu'_memLp : MemLp (fun t ↦ (u'.rep t : ℝ)) ⊤ (volume.restrict (Icc 0 tf)) :=
      memLp_top_of_bound hu'_meas (v * a) (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_le]
        have hm := (u'.rep t).2
        exact ⟨by linarith [hm.1], hm.2⟩)
    let u'_Linf : LinfInterval tf := hu'_memLp.toLp (fun t ↦ (u'.rep t : ℝ))
    have hu'_ae : ∀ᵐ t ∂volume.restrict (Icc 0 tf), (u'_Linf t : ℝ) = (u'.rep t : ℝ) :=
      hu'_memLp.coeFn_toLp
    have hG_memLp : MemLp (fun t ↦ dynP3 v (x' t) (u'_Linf t)) 2
        (volume.restrict (Icc 0 tf)) := by
      have hfin : IsFiniteMeasure (volume.restrict (Icc 0 tf)) := ⟨by simp⟩
      have hmeas1 : AEStronglyMeasurable (fun t ↦ regFieldP3 δ v a (x' t, u'.rep t))
          (volume.restrict (Icc 0 tf)) :=
        (hreg.isCaratheodoryLipschitzOn_control htf.le
          u'.aestronglyMeasurable_rep).integrableOn_comp
          (Dynamics.continuousOn_controlTraj hreg htf.le x₀ u') |>.aestronglyMeasurable
      have hcongr : (fun t ↦ regFieldP3 δ v a (x' t, u'.rep t)) =ᵐ[volume.restrict (Icc 0 tf)]
          fun t ↦ dynP3 v (x' t) (u'_Linf t) := by
        filter_upwards [hu'_ae, ae_restrict_mem measurableSet_Icc] with t ht hmem
        rw [regFieldP3_eq_of_sq_add_sq_ge hδ (hx'_nc t hmem).le (u'.rep t), ← ht, dynP3_def]
      refine MemLp.of_bound (hmeas1.congr hcongr) M ?_
      filter_upwards [hcongr.symm, ae_restrict_mem measurableSet_Icc] with t ht _
      rw [ht]
      exact hreg.norm_le (x' t) (u'.rep t)
    have hx'_eq_add : ∀ t ∈ Icc 0 tf,
        x' t = x' 0 + ∫ τ in (0 : ℝ)..t, dynP3 v (x' τ) (u'_Linf τ) := fun t ht ↦ by
      have h0' : x' 0 = x₀ := Dynamics.controlTraj_initial hreg htf.le x₀ u'
      have hint' : x' t = x₀ + ∫ τ in (0 : ℝ)..t, regFieldP3 δ v a (x' τ, u'.rep τ) :=
        Dynamics.controlTraj_eq_add_intervalIntegral hreg htf.le x₀ u' t ht
      rw [h0', hint']
      congr 1
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      rw [← ae_restrict_iff' measurableSet_Ioc]
      have hu'_Ioc :=
        ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          le_rfl) hu'_ae
      filter_upwards [hu'_Ioc, ae_restrict_mem measurableSet_Ioc] with τ hτ hmem
      have hτIcc : τ ∈ Icc 0 tf := ⟨hmem.1.le, hmem.2.trans ht.2⟩
      rw [regFieldP3_eq_of_sq_add_sq_ge hδ (hx'_nc τ hτIcc).le (u'.rep τ), hτ, dynP3_def]
    obtain ⟨s', hs'_rep, -⟩ :=
      exists_w12Vec_of_eq_add_intervalIntegral htf hG_memLp hx'_eq_add
    have hx'_ae :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        htf.le (hG_memLp.integrable one_le_two)).mpr hx'_eq_add).2
    have hs'_adm : IsAdmissibleP3 tf v x0 y0 θ0 a s' u'_Linf := by
      refine ⟨⟨htf, hv, ?_, ?_, ?_⟩, ha, ?_⟩
      · rw [hs'_rep 0 (left_mem_Icc.mpr htf.le)]
        exact Dynamics.controlTraj_initial hreg htf.le x₀ u'
      · intro t ht
        rw [hs'_rep t ht]
        exact ne_of_gt ((sq_pos_of_pos hδ).trans (hx'_nc t ht))
      · have hderiv_Ioo := ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hx'_ae
        refine ae_mono (le_of_eq restrict_Ioo_eq_restrict_Icc.symm) ?_
        filter_upwards [hderiv_Ioo, ae_restrict_mem measurableSet_Ioo] with t ht hmem
        have htIcc := Ioo_subset_Icc_self hmem
        have hev : x' =ᶠ[𝓝 t] w12VecRep htf s' := by
          filter_upwards [isOpen_Ioo.mem_nhds hmem] with r hr
          exact (hs'_rep r (Ioo_subset_Icc_self hr)).symm
        have hd := ht.congr_of_eventuallyEq hev.symm
        rwa [hs'_rep t htIcc]
      · filter_upwards [hu'_ae] with t ht
        rw [ht]
        have hm := (u'.rep t).2
        exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
    have hopt := hρ s' u'_Linf hs'_adm fun t ht ↦ by
      rw [hs'_rep t ht]
      exact (hx'_dist t ht).trans_le (min_le_left _ _)
    rw [mayerObjectiveP3_of_pos htf, mayerObjectiveP3_of_pos htf,
      hs'_rep tf (right_mem_Icc.mpr htf.le)] at hopt
    change mayerObjective (rep_s tf 3) (rep_s tf 4) (rep_s tf 5) ≤
      mayerObjective (x' tf 3) (x' tf 4) (x' tf 5) at hopt
    rw [← hx_bar_eq (right_mem_Icc.mpr htf.le)] at hopt
    simpa only [terminalCostP3_def, mayerObjective_def] using hopt
  obtain ⟨p, hp_ac, hp_tf, hp_sol, -, -, hp_max⟩ :=
    local_pmp_fixed_initial hreg htf contDiff_terminalCostP3 x₀ u_bar Set.univ
      (fun _ _ _ ↦ Eventually.of_forall fun _ ↦ mem_univ _) hmin_pmp
  have hp_cont : ContinuousOn p (Icc 0 tf) := by
    simpa only [uIcc_of_le htf.le] using hp_ac.continuousOn
  obtain ⟨lam, hlam_rep, hlam_deriv⟩ :=
    ae_hasDerivAt_neg_w12VecRep_of_adjoint hreg htf x₀ u_bar hp_cont hp_sol
  have hadj : IsAdjointP3 tf v s lam := by
    refine ⟨htf, ?_, ?_⟩
    · rw [hlam_rep tf (right_mem_Icc.mpr htf.le), hp_tf, neg_neg,
        hx_bar_eq (right_mem_Icc.mpr htf.le), terminalCostP3Grad_def, gradient]
    · filter_upwards [hlam_deriv, ae_restrict_mem measurableSet_Icc] with t ht hmem
      have hsq : δ ^ 2 < rep_s t 0 ^ 2 + rep_s t 1 ^ 2 := by
        have := hδ_le t hmem
        have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
        linarith
      have hJ_eq : (Dynamics.controlJacobian hreg htf.le x₀ u_bar t).adjoint (-p t) =
          hamiltonianP3Grad v (rep_s t) 0 (w12VecRep htf lam t) := by
        rw [Dynamics.controlJacobian_def, hx_bar_eq hmem, hlam_rep t hmem]
        exact adjoint_fderiv_regFieldP3 hδ hreg hsq (u_bar.rep t) (-p t)
      rwa [hJ_eq] at ht
  refine ⟨lam, hadj, adjointP3_ne_zero hadj ⟨⟨htf, hv, h0, hnc, hode⟩, ha, hu_bnd⟩, ?_, ?_⟩
  · filter_upwards [hp_max, hu_eq, ae_restrict_mem measurableSet_Icc] with t hmax htu hmem
    intro w hw
    have hsq : δ ^ 2 ≤ rep_s t 0 ^ 2 + rep_s t 1 ^ 2 := by
      have := hδ_le t hmem
      linarith [sq_nonneg δ]
    have hle := hmax ⟨w, hw⟩
    rw [hx_bar_eq hmem, regFieldP3_eq_of_sq_add_sq_ge hδ hsq ⟨w, hw⟩,
      regFieldP3_eq_of_sq_add_sq_ge hδ hsq (u_bar.rep t), htu] at hle
    have hlam_t : w12VecRep htf lam t = -p t := hlam_rep t hmem
    have hle_neg : -inner ℝ (w12VecRep htf lam t) (dynP3 v (rep_s t) w) ≤
        -inner ℝ (w12VecRep htf lam t) (dynP3 v (rep_s t) (u t)) := by
      simpa only [hlam_t, inner_neg_left, neg_neg, dynP3_def] using hle
    have hle' := neg_le_neg_iff.mp hle_neg
    simpa only [hamiltonianP3_eq_inner] using hle'
  · filter_upwards [hp_max, hu_eq, ae_restrict_mem measurableSet_Icc] with t hmax htu hmem
    intro w hw
    have hsq : δ ^ 2 ≤ rep_s t 0 ^ 2 + rep_s t 1 ^ 2 := by
      have := hδ_le t hmem
      linarith [sq_nonneg δ]
    have hle := hmax ⟨w, hw⟩
    rw [hx_bar_eq hmem, regFieldP3_eq_of_sq_add_sq_ge hδ hsq ⟨w, hw⟩,
      regFieldP3_eq_of_sq_add_sq_ge hδ hsq (u_bar.rep t), htu] at hle
    have hlam_t : w12VecRep htf lam t = -p t := hlam_rep t hmem
    have hle_neg : -inner ℝ (w12VecRep htf lam t) (dynP3 v (rep_s t) w) ≤
        -inner ℝ (w12VecRep htf lam t) (dynP3 v (rep_s t) (u t)) := by
      simpa only [hlam_t, inner_neg_left, neg_neg, dynP3_def] using hle
    have hle' := neg_le_neg_iff.mp hle_neg
    rw [← hamiltonianP3_eq_inner, ← hamiltonianP3_eq_inner] at hle'
    simp only [hamiltonianP3_def] at hle'
    have hdiv : w12VecRep htf lam t 2 * (u t / v) ≤ w12VecRep htf lam t 2 * (w / v) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv hv.le
    calc w12VecRep htf lam t 2 * u t = (w12VecRep htf lam t 2 * (u t / v)) * v := by
          field_simp [hv.ne']
      _ ≤ (w12VecRep htf lam t 2 * (w / v)) * v := hmul
      _ = w12VecRep htf lam t 2 * w := by field_simp [hv.ne']

/-- **Pontryagin Maximum Principle for Problem `(P3)`**: any optimal pair `(s, u)` for `(P3)`
admits a nonvanishing `W^{1,2}` adjoint vector `lam` satisfying `IsAdjointP3` and the a.e.
Hamiltonian and switching minimization conditions. -/
theorem maximumPrinciple_P3 {tf v x0 y0 θ0 a : ℝ}
    {s : Fin 6 → W12Interval tf} {u : LinfInterval tf}
    (hopt : IsOptimalP3 tf v x0 y0 θ0 a s u) :
    ∃ lam : Fin 6 → W12Interval tf,
      IsAdjointP3 tf v s lam ∧
      (∀ t ∈ Icc 0 tf, w12VecRep hopt.1.1.1 lam t ≠ 0) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf), ∀ w ∈ Icc (-v * a) (v * a),
        hamiltonianP3 v (w12VecRep hopt.1.1.1 s t) (u t) (w12VecRep hopt.1.1.1 lam t) ≤
          hamiltonianP3 v (w12VecRep hopt.1.1.1 s t) w (w12VecRep hopt.1.1.1 lam t)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf), ∀ w ∈ Icc (-v * a) (v * a),
        w12VecRep hopt.1.1.1 lam t 2 * u t ≤ w12VecRep hopt.1.1.1 lam t 2 * w) :=
  local_maximumPrinciple_P3 hopt.1 ⟨1, one_pos, fun s' u' hs' _ ↦ hopt.2 s' u' hs'⟩

end MaximumPrincipleP3


end Papers.arxiv_2103_02059
