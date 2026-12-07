module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yating Niu, "Liouville type theorem of
   integral equation with anisotropic struture", arXiv:2107.03902,
   https://arxiv.org/abs/2107.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03902.Defs
public import Papers.arxiv_2107_03902.MovingPlanes
public import Papers.arxiv_2107_03902.Symmetry
public import Papers.arxiv_2107_03902.MovingPlaneLemmas
public import Papers.arxiv_2107_03902.IntegralSystem
public import Papers.arxiv_2107_03902.CriticalSymmetry
public import Papers.arxiv_2107_03902.SystemSymmetry
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Compact
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Sections 3–4: Direct Moving Planes for Decaying Critical-Power Solutions

This module formalizes the direct method of moving planes (without Kelvin transform) used in
Sections 3 and 4 (lines 680 and 824) of Yating Niu, *Liouville type theorem of integral equation
with anisotropic structure* (`arXiv:2107.03902v2`), under standard Lean axioms:

- `direct_system_moving_plane_symmetry`: any positive continuous solution pair $(u, v)$ of the
  critical-power integral system on $\overline{\mathbb{R}^m_+}$ ($m \ge 3$, $\beta > 0$) with
  $O(|x|^{-(m+\beta-2)})$ decay at infinity is symmetric across some hyperplane
  $x_1 = \lambda_1 \in \mathbb{R}$.
- `direct_moving_plane_symmetry`: the corresponding scalar specialization for a single positive
  decaying critical-power solution $u$.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {m : ℕ}

/-! ### Critical-Power Nonlinearity and Translation Helpers -/

private theorem isAdmissibleNonlinearity_critPower (hm : 3 ≤ m) {β c : ℝ}
    (hβ : 0 < β) (hc : 0 < c) :
    IsAdmissibleNonlinearity m β (fun t ↦ c * t ^ critExp m β) := by
  have hτ_pos : 0 < critExp m β := critExp_pos hm hβ
  rw [isAdmissibleNonlinearity_iff]
  refine ⟨continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hτ_pos.le),
    fun a ha b hb hab ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mem_Ici.mp ha) hab hτ_pos.le) hc.le, ?_⟩
  intro a ha b hb _
  rw [quotientNonlinearity_apply, quotientNonlinearity_apply,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (mem_Ioi.mp ha) _).ne',
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (mem_Ioi.mp hb) _).ne']

private theorem quotientNonlinearity_critPower_of_pos {β c t : ℝ} (ht : 0 < t) :
    quotientNonlinearity m β (fun s ↦ c * s ^ critExp m β) t = c := by
  rw [quotientNonlinearity_apply, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht _).ne']

private theorem continuous_reflectCoord1_left' [NeZero m] (x : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun μ : ℝ ↦ reflectCoord1 μ x) := by
  have hfun : (fun μ : ℝ ↦ reflectCoord1 μ x) =
      fun μ ↦ reflectCoord1 0 x + (2 * μ) • EuclideanSpace.single (0 : Fin m) (1 : ℝ) := by
    ext μ i
    rw [reflectCoord1_eq_zero_add_single, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  rw [hfun]
  exact continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)

private theorem continuous_reflectCoord1_prod' [NeZero m] :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ reflectCoord1 p.1 p.2) := by
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ reflectCoord1 p.1 p.2) =
      fun p ↦ reflectCoord1 0 p.2 + (2 * p.1) • EuclideanSpace.single (0 : Fin m) (1 : ℝ) := by
    ext p i
    rw [reflectCoord1_eq_zero_add_single, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  rw [hfun]
  exact ((continuous_reflectCoord1 0).comp continuous_snd).add
    ((continuous_const.mul continuous_fst).smul continuous_const)

private theorem integrableOn_norm_rpow_compl_closedBall' [NeZero m]
    {s r : ℝ} (hr : 0 < r) (hs : s < -(m : ℝ)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ ^ s)
      (Metric.closedBall 0 r)ᶜ volume := by
  rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hr, finrank_euclideanSpace_fin]
  exact hs

/-! ### Global Integrability and Finite $L^{2m}$ Bounds from Decay -/

private theorem integrableOn_rpow_of_decay [NeZero m]
    {β C R p : ℝ} (hC : 0 < C) (hR : 0 < R) (hp : 0 < p)
    (hexp : -(p * ((m : ℝ) + β - 2)) < -(m : ℝ))
    {w : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw_cont : ContinuousOn w (closedUpperHalfSpace m))
    (hw_pos : ∀ x ∈ closedUpperHalfSpace m, 0 < w x)
    (hdecay : ∀ x ∈ closedUpperHalfSpace m, R < ‖x‖ →
      w x ≤ C * ‖x‖ ^ (-((m : ℝ) + β - 2))) :
    IntegrableOn (fun y ↦ w y ^ p) (upperHalfSpace m) volume := by
  let S₁ : Set (EuclideanSpace ℝ (Fin m)) := upperHalfSpace m ∩ Metric.closedBall 0 R
  let S₂ : Set (EuclideanSpace ℝ (Fin m)) := upperHalfSpace m \ Metric.closedBall 0 R
  have hS₁_meas : MeasurableSet S₁ := measurableSet_upperHalfSpace.inter measurableSet_closedBall
  have hS₂_meas : MeasurableSet S₂ := measurableSet_upperHalfSpace.diff measurableSet_closedBall
  have hwp_cont : ContinuousOn (fun y ↦ w y ^ p) (closedUpperHalfSpace m) :=
    hw_cont.rpow_const fun y hy ↦ Or.inl (hw_pos y hy).ne'
  have hint₁ : IntegrableOn (fun y ↦ w y ^ p) S₁ volume := by
    let K : Set (EuclideanSpace ℝ (Fin m)) :=
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R ∩ closedUpperHalfSpace m
    have hK_comp : IsCompact K :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).inter_right
        isClosed_closedUpperHalfSpace
    have hK_bdd : BddAbove ((fun y ↦ w y ^ p) '' K) :=
      (hK_comp.image_of_continuousOn (hwp_cont.mono inter_subset_right)).bddAbove
    obtain ⟨M₁, hM₁⟩ := hK_bdd
    have hvol₁ : volume S₁ < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top
    have hdom₁ : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin m) ↦ max M₁ 0) S₁ volume :=
      integrableOn_const hvol₁.ne
    have hS₁_sub : S₁ ⊆ closedUpperHalfSpace m :=
      inter_subset_left.trans upperHalfSpace_subset_closedUpperHalfSpace
    refine hdom₁.mono' ((hwp_cont.mono hS₁_sub).aestronglyMeasurable hS₁_meas) ?_
    filter_upwards [ae_restrict_mem hS₁_meas] with y hy
    have hy_cl : y ∈ closedUpperHalfSpace m := upperHalfSpace_subset_closedUpperHalfSpace hy.1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hw_pos y hy_cl).le p)]
    exact (hM₁ ⟨y, ⟨hy.2, hy_cl⟩, rfl⟩).trans (le_max_left _ _)
  have hint₂ : IntegrableOn (fun y ↦ w y ^ p) S₂ volume := by
    have hdom_compl :
        IntegrableOn (fun y : EuclideanSpace ℝ (Fin m) ↦
          C ^ p * ‖y‖ ^ (-(p * ((m : ℝ) + β - 2)))) (Metric.closedBall 0 R)ᶜ volume :=
      (integrableOn_norm_rpow_compl_closedBall' hR hexp).const_mul _
    have hdom₂ :
        IntegrableOn (fun y : EuclideanSpace ℝ (Fin m) ↦
          C ^ p * ‖y‖ ^ (-(p * ((m : ℝ) + β - 2)))) S₂ volume :=
      hdom_compl.mono_set fun _ hy ↦ hy.2
    have hS₂_sub : S₂ ⊆ closedUpperHalfSpace m :=
      sdiff_subset.trans upperHalfSpace_subset_closedUpperHalfSpace
    refine hdom₂.mono' ((hwp_cont.mono hS₂_sub).aestronglyMeasurable hS₂_meas) ?_
    filter_upwards [ae_restrict_mem hS₂_meas] with y hy
    have hy_cl : y ∈ closedUpperHalfSpace m := upperHalfSpace_subset_closedUpperHalfSpace hy.1
    have hy_R : R < ‖y‖ := by
      have hnot : y ∉ Metric.closedBall 0 R := hy.2
      rwa [mem_closedBall_zero_iff, not_le] at hnot
    have hnorm_pos : 0 < ‖y‖ := lt_trans hR hy_R
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hw_pos y hy_cl).le p)]
    calc
      w y ^ p ≤ (C * ‖y‖ ^ (-((m : ℝ) + β - 2))) ^ p :=
        Real.rpow_le_rpow (hw_pos y hy_cl).le (hdecay y hy_cl hy_R) hp.le
      _ = C ^ p * (‖y‖ ^ (-((m : ℝ) + β - 2))) ^ p :=
        Real.mul_rpow hC.le (Real.rpow_nonneg hnorm_pos.le _)
      _ = C ^ p * ‖y‖ ^ (-(p * ((m : ℝ) + β - 2))) := by
        congr 1
        rw [← Real.rpow_mul hnorm_pos.le]
        congr 1
        ring
  have hunion : S₁ ∪ S₂ = upperHalfSpace m := inter_union_sdiff _ _
  rw [← hunion]
  exact hint₁.union hint₂

private theorem integrableOn_rpow_critExp_sub_one_dim_half_of_decay [NeZero m] (hm : 3 ≤ m)
    {β C R : ℝ} (hβ : 0 < β) (hC : 0 < C) (hR : 0 < R)
    {w : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw_cont : ContinuousOn w (closedUpperHalfSpace m))
    (hw_pos : ∀ x ∈ closedUpperHalfSpace m, 0 < w x)
    (hdecay : ∀ x ∈ closedUpperHalfSpace m, R < ‖x‖ →
      w x ≤ C * ‖x‖ ^ (-((m : ℝ) + β - 2))) :
    IntegrableOn (fun y ↦ (w y ^ (critExp m β - 1)) ^ ((m : ℝ) / 2))
      (upperHalfSpace m) volume := by
  have hm' : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hden : (m : ℝ) + β - 2 ≠ 0 := by linarith
  have hp_pos : 0 < (critExp m β - 1) * ((m : ℝ) / 2) :=
    mul_pos (sub_pos.mpr (one_lt_critExp hm hβ)) (by positivity)
  have hexp_eq : (critExp m β - 1) * ((m : ℝ) / 2) * ((m : ℝ) + β - 2) = 2 * (m : ℝ) := by
    rw [critExp_sub_one hm hβ]
    field_simp [hden]
    ring
  have hint := integrableOn_rpow_of_decay hC hR hp_pos (by linarith) hw_cont hw_pos hdecay
  refine hint.congr_fun (fun y hy ↦ ?_) measurableSet_upperHalfSpace
  exact Real.rpow_mul (hw_pos y (upperHalfSpace_subset_closedUpperHalfSpace hy)).le _ _

private theorem eLpNorm_sub_reflectedFun_lt_top_of_decay [NeZero m] (hm : 3 ≤ m)
    {β C R : ℝ} (hβ : 0 < β) (hC : 0 < C) (hR : 0 < R) (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw_cont : ContinuousOn w (closedUpperHalfSpace m))
    (hw_pos : ∀ x ∈ closedUpperHalfSpace m, 0 < w x)
    (hdecay : ∀ x ∈ closedUpperHalfSpace m, R < ‖x‖ →
      w x ≤ C * ‖x‖ ^ (-((m : ℝ) + β - 2))) :
    eLpNorm (fun x ↦ w x - reflectedFun lam w x) (2 * (m : ℝ≥0∞))
      (volume.restrict (movingViolationSet lam w)) < ⊤ := by
  have hm2 : 2 ≤ m := by omega
  have hm' : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hexp : -(2 * (m : ℝ) * ((m : ℝ) + β - 2)) < -(m : ℝ) := by nlinarith
  have hw_up_cont : ContinuousOn w (upperHalfSpace m) :=
    hw_cont.mono upperHalfSpace_subset_closedUpperHalfSpace
  have hS_meas : MeasurableSet (movingViolationSet lam w) :=
    measurableSet_movingViolationSet hm2 lam hw_up_cont
  have hS_sub : movingViolationSet lam w ⊆ upperHalfSpace m :=
    (movingViolationSet_subset_movingHalfSpace lam w).trans
      (movingHalfSpace_subset_upperHalfSpace lam)
  have hint_w : IntegrableOn (fun x ↦ w x ^ (2 * (m : ℝ))) (movingViolationSet lam w) volume :=
    (integrableOn_rpow_of_decay hC hR h2m_pos hexp hw_cont hw_pos hdecay).mono_set hS_sub
  have hdiff_cont : ContinuousOn (fun x ↦ w x - reflectedFun lam w x) (movingViolationSet lam w) :=
    (hw_up_cont.sub (continuousOn_reflectedFun hm2 lam hw_up_cont)).mono hS_sub
  have hp0 : (2 * (m : ℝ≥0∞)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have hpt : (2 * (m : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top m)
  have htoReal : (2 * (m : ℝ≥0∞)).toReal = 2 * (m : ℝ) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  have hdiff_nn : ∀ x ∈ movingViolationSet lam w, 0 ≤ w x - reflectedFun lam w x :=
    fun x hx ↦ sub_nonneg.mpr (mem_movingViolationSet_iff.mp hx).2.le
  have hdiff_int :
      IntegrableOn (fun x ↦ (w x - reflectedFun lam w x) ^ (2 * (m : ℝ≥0∞)).toReal)
        (movingViolationSet lam w) volume := by
    rw [htoReal]
    refine hint_w.mono'
      ((hdiff_cont.rpow_const fun _ _ ↦ Or.inr h2m_pos.le).aestronglyMeasurable hS_meas) ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    have hx_up : x ∈ upperHalfSpace m := hS_sub hx
    have href_pos : 0 < reflectedFun lam w x := by
      rw [reflectedFun_apply]
      exact hw_pos _ (upperHalfSpace_subset_closedUpperHalfSpace
        (reflectCoord1_mem_upperHalfSpace hm2 lam hx_up))
    have hnn := hdiff_nn x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
    exact Real.rpow_le_rpow hnn (by linarith) h2m_pos.le
  rw [eLpNorm_restrict_eq_ofReal_setIntegral_rpow hS_meas hp0 hpt
    (hdiff_cont.aestronglyMeasurable hS_meas) hdiff_nn hdiff_int]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

/-! ### Translation-Reduced HLS Contraction for Arbitrary $\lambda \in \mathbb{R}$ -/

private theorem satisfiesKelvinIntegralSystem_shift [NeZero m] (hm : 3 ≤ m) {β c₁ c₂ : ℝ}
    (a : ℝ) {u v : EuclideanSpace ℝ (Fin m) → ℝ}
    (huv : IsPositiveIntegralSystemSolution β
      (fun t ↦ c₁ * t ^ critExp m β) (fun t ↦ c₂ * t ^ critExp m β) u v) :
    let s : EuclideanSpace ℝ (Fin m) := a • EuclideanSpace.single (0 : Fin m) (1 : ℝ)
    SatisfiesKelvinIntegralSystem β
      (quotientNonlinearity m β (fun t ↦ c₁ * t ^ critExp m β))
      (quotientNonlinearity m β (fun t ↦ c₂ * t ^ critExp m β))
      (fun x ↦ u (x - s)) (fun x ↦ v (x - s)) := by
  have hm2 : 2 ≤ m := by omega
  intro s
  have hs_bdry : s ∈ boundaryUpperHalfSpace m := by
    rw [mem_boundaryUpperHalfSpace_iff]
    simp [s, (zero_ne_lastIdx hm2).symm]
  have hsub_up : ∀ {x}, x ∈ upperHalfSpace m → x - s ∈ upperHalfSpace m := by
    intro x hx
    rw [mem_upperHalfSpace_iff, PiLp.sub_apply, mem_boundaryUpperHalfSpace_iff.mp hs_bdry, sub_zero]
    exact mem_upperHalfSpace_iff.mp hx
  have hpre_up : (fun y ↦ y - s) ⁻¹' upperHalfSpace m = upperHalfSpace m := by
    ext y
    simp only [mem_preimage, mem_upperHalfSpace_iff, PiLp.sub_apply,
      mem_boundaryUpperHalfSpace_iff.mp hs_bdry, sub_zero]
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin m) ↦ y - s) volume volume :=
    measurePreserving_sub_right volume s
  have hemb : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin m) ↦ y - s) :=
    measurableEmbedding_subRight s
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def] at huv
  rcases huv with ⟨⟨_, _, _, hu_eq, hv_eq⟩, huv_pos⟩
  have hcomp : ∀ (c : ℝ) (w z : EuclideanSpace ℝ (Fin m) → ℝ),
      (∀ x ∈ closedUpperHalfSpace m, 0 < z x) →
      (∀ x ∈ upperHalfSpace m,
        IntegrableOn (fun y ↦ greenKernelK β x y * y (lastIdx m) ^ β * (c * z y ^ critExp m β))
          (upperHalfSpace m) volume ∧
        w x = ∫ y in upperHalfSpace m,
          greenKernelK β x y * y (lastIdx m) ^ β * (c * z y ^ critExp m β)) →
      ∀ x ∈ upperHalfSpace m,
        IntegrableOn
          (fun y ↦ greenKernelK β x y * y (lastIdx m) ^ β *
            kelvinSourceTerm β (quotientNonlinearity m β (fun t ↦ c * t ^ critExp m β))
              (fun z' ↦ z (z' - s)) y)
          (upperHalfSpace m) volume ∧
        w (x - s) = ∫ y in upperHalfSpace m,
          greenKernelK β x y * y (lastIdx m) ^ β *
            kelvinSourceTerm β (quotientNonlinearity m β (fun t ↦ c * t ^ critExp m β))
              (fun z' ↦ z (z' - s)) y := by
    intro c w z hz_pos hw_eq x hx
    obtain ⟨hint, heq⟩ := hw_eq (x - s) (hsub_up hx)
    let F : EuclideanSpace ℝ (Fin m) → ℝ :=
      fun y ↦ greenKernelK β (x - s) y * y (lastIdx m) ^ β * (c * z y ^ critExp m β)
    have hcomp_int : IntegrableOn (F ∘ fun y ↦ y - s) (upperHalfSpace m) volume := by
      have h1 := hmp.integrableOn_comp_preimage hemb (s := upperHalfSpace m) (f := F)
      rw [hpre_up] at h1
      exact h1.mpr hint
    have hcomp_eq : ∫ y in upperHalfSpace m, F (y - s) = ∫ y in upperHalfSpace m, F y := by
      have h1 := hmp.setIntegral_preimage_emb hemb F (upperHalfSpace m)
      rw [hpre_up] at h1
      exact h1
    have hcongr : EqOn (F ∘ fun y ↦ y - s)
        (fun y ↦ greenKernelK β x y * y (lastIdx m) ^ β *
          kelvinSourceTerm β (quotientNonlinearity m β (fun t ↦ c * t ^ critExp m β))
            (fun z' ↦ z (z' - s)) y) (upperHalfSpace m) := by
      intro y hy
      dsimp only [Function.comp_apply, F]
      have hK : greenKernelK β (x - s) (y - s) = greenKernelK β x y := by
        have h := greenKernelK_add_both_of_mem_boundaryUpperHalfSpace β (x - s) (y - s) hs_bdry
        simpa [sub_add_cancel] using h.symm
      have hy_last : (y - s) (lastIdx m) = y (lastIdx m) := by
        rw [PiLp.sub_apply, mem_boundaryUpperHalfSpace_iff.mp hs_bdry, sub_zero]
      have hz_p : 0 < z (y - s) :=
        hz_pos (y - s) (upperHalfSpace_subset_closedUpperHalfSpace (hsub_up hy))
      have harg_pos : 0 < z (y - s) * ‖y‖ ^ ((m : ℝ) + β - 2) :=
        mul_pos hz_p (Real.rpow_pos_of_pos (norm_pos_of_mem_upperHalfSpace hy) _)
      rw [hK, hy_last, kelvinSourceTerm_apply, quotientNonlinearity_critPower_of_pos harg_pos]
    refine ⟨hcomp_int.congr_fun hcongr measurableSet_upperHalfSpace, ?_⟩
    rw [heq, ← hcomp_eq]
    exact setIntegral_congr_fun measurableSet_upperHalfSpace hcongr
  rw [satisfiesKelvinIntegralSystem_def]
  exact ⟨hcomp c₁ u v (fun x hx ↦ (huv_pos x hx).2) hu_eq,
    hcomp c₂ v u (fun x hx ↦ (huv_pos x hx).1) hv_eq⟩

private theorem direct_system_hls_contraction [NeZero m] (hm : 3 ≤ m) {β c₁ c₂ : ℝ}
    (hβ : 0 < β) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C_SYS > 0, ∀ (lam : ℝ) {u v : EuclideanSpace ℝ (Fin m) → ℝ},
      IsPositiveIntegralSystemSolution β
        (fun t ↦ c₁ * t ^ critExp m β) (fun t ↦ c₂ * t ^ critExp m β) u v →
      (eLpNorm (fun x ↦ u x - reflectedFun lam u x) (2 * (m : ℝ≥0∞))
          (volume.restrict (movingViolationSet lam u)) ≤
        ENNReal.ofReal (C_SYS * c₁ * c₂) *
          eLpNorm (fun y ↦ u y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam u)) *
          eLpNorm (fun y ↦ v y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam v)) *
          eLpNorm (fun x ↦ u x - reflectedFun lam u x) (2 * (m : ℝ≥0∞))
            (volume.restrict (movingViolationSet lam u))) ∧
      (eLpNorm (fun x ↦ v x - reflectedFun lam v x) (2 * (m : ℝ≥0∞))
          (volume.restrict (movingViolationSet lam v)) ≤
        ENNReal.ofReal (C_SYS * c₁ * c₂) *
          eLpNorm (fun y ↦ u y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam u)) *
          eLpNorm (fun y ↦ v y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam v)) *
          eLpNorm (fun x ↦ v x - reflectedFun lam v x) (2 * (m : ℝ≥0∞))
            (volume.restrict (movingViolationSet lam v))) := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨C_SYS, hC_SYS_pos, hcontr⟩ := exists_system_movingPlane_hls_contraction (n := m) hm hβ
  refine ⟨C_SYS, hC_SYS_pos, fun lam {u v} huv ↦ ?_⟩
  let a : ℝ := 1 - lam
  let s : EuclideanSpace ℝ (Fin m) := a • EuclideanSpace.single (0 : Fin m) (1 : ℝ)
  let u' : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ u (x - s)
  let v' : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ v (x - s)
  have hs_last : s (lastIdx m) = 0 := by simp [s, (zero_ne_lastIdx hm2).symm]
  have hs_zero : s 0 = a := by simp [s]
  have hsub_up : ∀ {x}, x ∈ upperHalfSpace m → x - s ∈ upperHalfSpace m := by
    intro x hx
    rw [mem_upperHalfSpace_iff, PiLp.sub_apply, hs_last, sub_zero]
    exact mem_upperHalfSpace_iff.mp hx
  have href_shift : ∀ x, reflectCoord1 1 x - s = reflectCoord1 lam (x - s) := by
    intro x
    ext i
    by_cases hi : i = 0
    · subst hi
      rw [PiLp.sub_apply, reflectCoord1_zero, reflectCoord1_zero, PiLp.sub_apply, hs_zero]
      dsimp [a]
      ring
    · rw [PiLp.sub_apply, reflectCoord1_apply, reflectCoord1_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        PiLp.sub_apply]
  have huv_sys := satisfiesKelvinIntegralSystem_shift hm a huv
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def] at huv
  rcases huv with ⟨⟨hu_cont, hv_cont, _, _, _⟩, huv_pos⟩
  have hu_up_cont : ContinuousOn u (upperHalfSpace m) :=
    hu_cont.mono upperHalfSpace_subset_closedUpperHalfSpace
  have hv_up_cont : ContinuousOn v (upperHalfSpace m) :=
    hv_cont.mono upperHalfSpace_subset_closedUpperHalfSpace
  have hu'_cont : ContinuousOn u' (upperHalfSpace m) :=
    hu_up_cont.comp (continuous_id.sub continuous_const).continuousOn fun _ hx ↦ hsub_up hx
  have hv'_cont : ContinuousOn v' (upperHalfSpace m) :=
    hv_up_cont.comp (continuous_id.sub continuous_const).continuousOn fun _ hx ↦ hsub_up hx
  have hu'_pos : ∀ x ∈ upperHalfSpace m, 0 < u' x :=
    fun x hx ↦ (huv_pos (x - s) (upperHalfSpace_subset_closedUpperHalfSpace (hsub_up hx))).1
  have hv'_pos : ∀ x ∈ upperHalfSpace m, 0 < v' x :=
    fun x hx ↦ (huv_pos (x - s) (upperHalfSpace_subset_closedUpperHalfSpace (hsub_up hx))).2
  have hstep := hcontr one_pos hc₁.le hc₂.le
    (isAdmissibleNonlinearity_critPower hm hβ hc₁)
    (isAdmissibleNonlinearity_critPower hm hβ hc₂)
    huv_sys hu'_cont hv'_cont hu'_pos hv'_pos
    (fun y hy ↦ by
      have hy_up := movingHalfSpace_subset_upperHalfSpace 1
        (movingViolationSet_subset_movingHalfSpace 1 v' hy)
      have harg_pos : 0 < v' y * ‖y‖ ^ ((m : ℝ) + β - 2) :=
        mul_pos (hv'_pos y hy_up) (Real.rpow_pos_of_pos (norm_pos_of_mem_upperHalfSpace hy_up) _)
      rw [quotientNonlinearity_critPower_of_pos harg_pos])
    (fun y hy ↦ by
      have hy_up := movingHalfSpace_subset_upperHalfSpace 1
        (movingViolationSet_subset_movingHalfSpace 1 u' hy)
      have harg_pos : 0 < u' y * ‖y‖ ^ ((m : ℝ) + β - 2) :=
        mul_pos (hu'_pos y hy_up) (Real.rpow_pos_of_pos (norm_pos_of_mem_upperHalfSpace hy_up) _)
      rw [quotientNonlinearity_critPower_of_pos harg_pos])
  have hpre_viol : ∀ (w : EuclideanSpace ℝ (Fin m) → ℝ),
      (fun x ↦ x - s) ⁻¹' movingViolationSet lam w = movingViolationSet 1 (fun x ↦ w (x - s)) := by
    intro w
    ext x
    simp only [mem_preimage, mem_movingViolationSet_iff, mem_movingHalfSpace_iff, PiLp.sub_apply,
      hs_last, sub_zero, hs_zero, reflectedFun_apply, href_shift]
    dsimp [a]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, by linarith⟩, h3⟩
  have hmp := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin m))) s
  have hshift_eLp : ∀ (w F : EuclideanSpace ℝ (Fin m) → ℝ) (p : ℝ≥0∞),
      ContinuousOn w (upperHalfSpace m) → ContinuousOn F (upperHalfSpace m) →
      eLpNorm (fun x ↦ F (x - s)) p (volume.restrict (movingViolationSet 1 (fun x ↦ w (x - s)))) =
        eLpNorm F p (volume.restrict (movingViolationSet lam w)) := by
    intro w F p hw_c hF_c
    have hmeas1 : MeasurableSet (movingViolationSet 1 (fun x ↦ w (x - s))) :=
      measurableSet_movingViolationSet hm2 1
        (hw_c.comp (continuous_id.sub continuous_const).continuousOn fun _ hx ↦ hsub_up hx)
    have hmeas2 : MeasurableSet (movingViolationSet lam w) :=
      measurableSet_movingViolationSet hm2 lam hw_c
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hmeas1.nullMeasurableSet,
      ← eLpNorm_indicator_eq_eLpNorm_restrict hmeas2.nullMeasurableSet]
    have hind : (movingViolationSet 1 (fun x ↦ w (x - s))).indicator (fun x ↦ F (x - s)) =
        ((movingViolationSet lam w).indicator F) ∘ (fun x ↦ x - s) := by
      ext x
      rw [Function.comp_apply, ← hpre_viol w]
      by_cases hx : x - s ∈ movingViolationSet lam w
      · have hx' : x ∈ (fun y ↦ y - s) ⁻¹' movingViolationSet lam w := hx
        rw [indicator_of_mem hx, indicator_of_mem hx']
      · have hx' : x ∉ (fun y ↦ y - s) ⁻¹' movingViolationSet lam w := hx
        rw [indicator_of_notMem hx, indicator_of_notMem hx']
    have hF_meas : AEStronglyMeasurable ((movingViolationSet lam w).indicator F) volume :=
      (aestronglyMeasurable_indicator_iff hmeas2).mpr
        ((hF_c.mono ((movingViolationSet_subset_movingHalfSpace lam w).trans
          (movingHalfSpace_subset_upperHalfSpace lam))).aestronglyMeasurable hmeas2)
    rw [hind]
    exact eLpNorm_comp_measurePreserving hF_meas hmp
  have hdiff_u : (fun x ↦ u' x - reflectedFun 1 u' x) =
      fun x ↦ (fun z ↦ u z - reflectedFun lam u z) (x - s) := by
    ext x
    simp only [u', reflectedFun_apply, href_shift]
  have hdiff_v : (fun x ↦ v' x - reflectedFun 1 v' x) =
      fun x ↦ (fun z ↦ v z - reflectedFun lam v z) (x - s) := by
    ext x
    simp only [v', reflectedFun_apply, href_shift]
  have h1 := hshift_eLp u (fun z ↦ u z - reflectedFun lam u z) (2 * (m : ℝ≥0∞)) hu_up_cont
    (hu_up_cont.sub (continuousOn_reflectedFun hm2 lam hu_up_cont))
  have h2 := hshift_eLp v (fun z ↦ v z - reflectedFun lam v z) (2 * (m : ℝ≥0∞)) hv_up_cont
    (hv_up_cont.sub (continuousOn_reflectedFun hm2 lam hv_up_cont))
  have h3 := hshift_eLp u (fun z ↦ u z ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2) hu_up_cont
    (hu_up_cont.rpow_const fun y hy ↦
      Or.inl (huv_pos y (upperHalfSpace_subset_closedUpperHalfSpace hy)).1.ne')
  have h4 := hshift_eLp v (fun z ↦ v z ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2) hv_up_cont
    (hv_up_cont.rpow_const fun y hy ↦
      Or.inl (huv_pos y (upperHalfSpace_subset_closedUpperHalfSpace hy)).2.ne')
  rw [hdiff_u, hdiff_v] at hstep
  dsimp only [u', v'] at hstep
  rw [h1, h2, h3, h4] at hstep
  exact hstep

/-! ### Direct Strict Interior Inequality and Compact-Exhaustion Pushing -/

private theorem direct_strict_lt_interior [NeZero m] (hm : 3 ≤ m) {β c : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (lam : ℝ)
    {w z : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw : ∀ x ∈ upperHalfSpace m,
      IntegrableOn
        (fun y ↦ greenKernelK β x y * y (lastIdx m) ^ β *
          kelvinSourceTerm β (quotientNonlinearity m β (fun t ↦ c * t ^ critExp m β)) z y)
        (upperHalfSpace m) volume ∧
      w x = ∫ y in upperHalfSpace m,
        greenKernelK β x y * y (lastIdx m) ^ β *
          kelvinSourceTerm β (quotientNonlinearity m β (fun t ↦ c * t ^ critExp m β)) z y)
    (hz_cont : ContinuousOn z (upperHalfSpace m))
    (hz_pos : ∀ y ∈ upperHalfSpace m, 0 < z y)
    (hz_le : ∀ y ∈ movingHalfSpace lam, z y ≤ reflectedFun lam z y)
    (hstrict_pt : ∃ y₀ ∈ movingHalfSpace lam, z y₀ < reflectedFun lam z y₀) :
    ∀ x ∈ upperHalfSpace m, lam < x 0 → w x < reflectedFun lam w x := by
  have hm2 : 2 ≤ m := by omega
  have hτ_pos : 0 < critExp m β := critExp_pos hm hβ
  let h := quotientNonlinearity m β (fun t ↦ c * t ^ critExp m β)
  have hsrc_val : ∀ y ∈ upperHalfSpace m, kelvinSourceTerm β h z y = c * z y ^ critExp m β := by
    intro y hy
    rw [kelvinSourceTerm_apply]
    dsimp only [h]
    rw [quotientNonlinearity_critPower_of_pos
      (mul_pos (hz_pos y hy) (Real.rpow_pos_of_pos (norm_pos_of_mem_upperHalfSpace hy) _))]
  obtain ⟨y₀, hy₀_half, hy₀_lt⟩ := hstrict_pt
  have hy₀_up : y₀ ∈ upperHalfSpace m := movingHalfSpace_subset_upperHalfSpace lam hy₀_half
  have hy₀_gt : lam < y₀ 0 := by
    refine lt_of_le_of_ne (mem_movingHalfSpace_iff.mp hy₀_half).2 ?_
    intro hEq
    have href : reflectCoord1 lam y₀ = y₀ := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp [← hEq]; ring
      · simp [hi]
    rw [reflectedFun_apply, href] at hy₀_lt
    exact lt_irrefl _ hy₀_lt
  let U : Set (EuclideanSpace ℝ (Fin m)) :=
    {y ∈ upperHalfSpace m | lam < y 0 ∧ z y < reflectedFun lam z y}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {y : EuclideanSpace ℝ (Fin m) | lam < y 0} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    have h2 :
        IsOpen (upperHalfSpace m ∩ (fun y ↦ reflectedFun lam z y - z y) ⁻¹' Ioi 0) :=
      ((continuousOn_reflectedFun hm2 lam hz_cont).sub hz_cont).isOpen_inter_preimage
        isOpen_upperHalfSpace isOpen_Ioi
    convert h1.inter h2 using 1
    ext y
    simp only [U, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos]
    tauto
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨y₀, hy₀_up, hy₀_gt, hy₀_lt⟩
  intro x hx_up hx0
  have hx_half : x ∈ movingHalfSpace lam :=
    mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hx_up, hx0.le⟩
  let Φ : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦
    (greenKernelK β x y - greenKernelK β (reflectCoord1 lam x) y) * y (lastIdx m) ^ β *
      (kelvinSourceTerm β h z y - kelvinSourceTerm β h z (reflectCoord1 lam y))
  have hΦ_int : IntegrableOn Φ (movingHalfSpace lam) volume :=
    integrableOn_movingHalfSpace_component_reflection_diff hm2 β lam h w z hw hx_up
  have hEq := component_reflection_identity hm β lam h w z hw hx_up
  have hae_ne_x : ∀ᵐ y ∂volume, y ≠ x := compl_mem_ae_iff.mpr (measure_singleton x)
  have hnn : 0 ≤ᵐ[volume.restrict (movingHalfSpace lam)] (fun y ↦ -Φ y) := by
    filter_upwards [ae_restrict_of_ae hae_ne_x,
      ae_restrict_mem (measurableSet_movingHalfSpace lam)] with y hyx hy_half
    have hy_up : y ∈ upperHalfSpace m := movingHalfSpace_subset_upperHalfSpace lam hy_half
    have hK_nn : 0 ≤ greenKernelK β x y - greenKernelK β (reflectCoord1 lam x) y :=
      sub_nonneg.mpr (greenKernelK_reflectCoord1_le hm hβ hx_half hy_half hyx.symm)
    have hyn_nn : 0 ≤ y (lastIdx m) ^ β :=
      Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy_up).le β
    have hsrc_le : kelvinSourceTerm β h z y - kelvinSourceTerm β h z (reflectCoord1 lam y) ≤ 0 := by
      rw [hsrc_val y hy_up, hsrc_val _ (reflectCoord1_mem_upperHalfSpace hm2 lam hy_up)]
      have hle : z y ≤ z (reflectCoord1 lam y) := by
        simpa [reflectedFun_apply] using hz_le y hy_half
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hz_pos y hy_up).le hle hτ_pos.le) hc.le)
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK_nn hyn_nn) hsrc_le)
  have hU_sub_half : U \ {x} ⊆ movingHalfSpace lam := fun y hy ↦
    mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hy.1.1, hy.1.2.1.le⟩
  have hU_sub_supp : U \ {x} ⊆ Function.support (fun y ↦ -Φ y) := by
    intro y hy
    have hy_half : y ∈ movingHalfSpace lam := hU_sub_half hy
    have hK_pos : 0 < greenKernelK β x y - greenKernelK β (reflectCoord1 lam x) y :=
      sub_pos.mpr (greenKernelK_reflectCoord1_lt hm hβ hx_half hy_half hx0 hy.1.2.1 (Ne.symm hy.2))
    have hyn_pos : 0 < y (lastIdx m) ^ β :=
      Real.rpow_pos_of_pos (mem_upperHalfSpace_iff.mp hy.1.1) β
    have hsrc_lt : kelvinSourceTerm β h z y - kelvinSourceTerm β h z (reflectCoord1 lam y) < 0 := by
      rw [hsrc_val y hy.1.1, hsrc_val _ (reflectCoord1_mem_upperHalfSpace hm2 lam hy.1.1)]
      have hlt : z y < z (reflectCoord1 lam y) := by
        simpa [reflectedFun_apply] using hy.1.2.2
      exact sub_neg.mpr (mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow (hz_pos y hy.1.1).le hlt hτ_pos) hc)
    have hneg_pos : 0 < -Φ y := by
      have hΦ_neg : Φ y < 0 := mul_neg_of_pos_of_neg (mul_pos hK_pos hyn_pos) hsrc_lt
      linarith
    exact hneg_pos.ne'
  have hsupp_pos : 0 < (volume.restrict (movingHalfSpace lam))
      (Function.support (fun y ↦ -Φ y)) := by
    have hvol_diff : volume (U \ {x}) = volume U := measure_sdiff_null (measure_singleton x)
    calc
      (0 : ℝ≥0∞) < volume U := hU_pos
      _ = volume (U \ {x}) := hvol_diff.symm
      _ = (volume.restrict (movingHalfSpace lam)) (U \ {x}) := by
        rw [Measure.restrict_apply (hU_open.sdiff isClosed_singleton).measurableSet,
          inter_eq_left.mpr hU_sub_half]
      _ ≤ (volume.restrict (movingHalfSpace lam)) (Function.support (fun y ↦ -Φ y)) :=
        measure_mono hU_sub_supp
  have hint_pos : 0 < ∫ y in movingHalfSpace lam, (-Φ y) :=
    (integral_pos_iff_support_of_nonneg_ae hnn hΦ_int.neg).mpr hsupp_pos
  rw [integral_neg] at hint_pos
  linarith

private theorem direct_exists_eps_eLpNorm_le [NeZero m] (hm : 3 ≤ m)
    {β C R δ : ℝ} (hβ : 0 < β) (hC : 0 < C) (hR : 0 < R) (hδ : 0 < δ) (lam₁ : ℝ)
    {w : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw_cont : ContinuousOn w (closedUpperHalfSpace m))
    (hw_pos : ∀ x ∈ closedUpperHalfSpace m, 0 < w x)
    (hdecay : ∀ x ∈ closedUpperHalfSpace m, R < ‖x‖ →
      w x ≤ C * ‖x‖ ^ (-((m : ℝ) + β - 2)))
    (hstrict : ∀ x ∈ upperHalfSpace m, lam₁ < x 0 → w x < reflectedFun lam₁ w x) :
    ∃ ε > 0, ∀ lam ∈ Icc (lam₁ - ε) lam₁,
      eLpNorm (fun y ↦ w y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
        (volume.restrict (movingViolationSet lam w)) ≤
      ENNReal.ofReal δ := by
  have hm2 : 2 ≤ m := by omega
  have hm' : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hw_up_cont : ContinuousOn w (upperHalfSpace m) :=
    hw_cont.mono upperHalfSpace_subset_closedUpperHalfSpace
  have hw_up_pos : ∀ x ∈ upperHalfSpace m, 0 < w x :=
    fun x hx ↦ hw_pos x (upperHalfSpace_subset_closedUpperHalfSpace hx)
  let φ : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ (w y ^ (critExp m β - 1)) ^ ((m : ℝ) / 2)
  have hφ_int : IntegrableOn φ (upperHalfSpace m) volume :=
    integrableOn_rpow_critExp_sub_one_dim_half_of_decay hm hβ hC hR hw_cont hw_pos hdecay
  let a : ℕ → ℝ := fun k ↦ lam₁ - 1 / ((k : ℝ) + 1)
  let K : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun k ↦
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) ((k : ℝ) + |lam₁| + 1) ∩
      {x | 1 / ((k : ℝ) + 1) ≤ x (lastIdx m)} ∩
      {x | lam₁ + 1 / ((k : ℝ) + 1) ≤ x 0}
  let B : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun k ↦ movingHalfSpace (a k) \ K k
  have hK_compact : ∀ k : ℕ, IsCompact (K k) := fun k ↦
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) ((k : ℝ) + |lam₁| + 1)).inter_right
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ (lastIdx m)))).inter_right
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))
  have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := fun k ↦
    (measurableSet_movingHalfSpace (a k)).diff (hK_compact k).isClosed.measurableSet
  have hB_sub : ∀ k : ℕ, B k ⊆ upperHalfSpace m := fun k ↦
    sdiff_subset.trans (movingHalfSpace_subset_upperHalfSpace (a k))
  have ha_tendsto : Tendsto a atTop (𝓝 lam₁) := by
    simpa [a] using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim_ae :
      ∀ᵐ y ∂(volume.restrict (upperHalfSpace m)),
        Tendsto (fun k ↦ (B k).indicator φ y) atTop (𝓝 0) := by
    have hae_not_hyp : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume, y ∉ movingHyperplane lam₁ :=
      compl_mem_ae_iff.mpr (volume_movingHyperplane (n := m) lam₁)
    filter_upwards [ae_restrict_of_ae hae_not_hyp,
      ae_restrict_mem measurableSet_upperHalfSpace] with y hy_nhyp hy_up
    have hyn_pos : 0 < y (lastIdx m) := mem_upperHalfSpace_iff.mp hy_up
    have hy0_ne : y 0 ≠ lam₁ := fun hEq ↦
      hy_nhyp (mem_movingHyperplane_iff.mpr ⟨hyn_pos, hEq⟩)
    rcases lt_or_gt_of_ne hy0_ne with hy0_lt | hy0_gt
    · have hev : ∀ᶠ k in atTop, y 0 < a k := ha_tendsto.eventually (Ioi_mem_nhds hy0_lt)
      refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
      have hy_notB : y ∉ B k := fun hyB ↦
        not_le_of_gt hk (mem_movingHalfSpace_iff.mp hyB.1).2
      dsimp only
      rw [indicator_of_notMem hy_notB]
    · obtain ⟨N₁, hN₁⟩ := exists_nat_gt ‖y‖
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / y (lastIdx m))
      obtain ⟨N₃, hN₃⟩ := exists_nat_gt (1 / (y 0 - lam₁))
      let N := max N₁ (max N₂ N₃)
      have hev : ∀ᶠ k in atTop, y ∈ K k := by
        refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
        have hk1 : (N₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hk)
        have hk2 : (N₂ : ℝ) ≤ (k : ℝ) :=
          Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hk)
        have hk3 : (N₃ : ℝ) ≤ (k : ℝ) :=
          Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hk)
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [mem_closedBall_zero_iff]
          have : 0 ≤ |lam₁| := abs_nonneg lam₁
          linarith
        · change 1 / ((k : ℝ) + 1) ≤ y (lastIdx m)
          rw [div_le_iff₀ hk1_pos]
          have hlt2 : 1 / y (lastIdx m) < (k : ℝ) + 1 := by linarith
          rw [div_lt_iff₀ hyn_pos] at hlt2
          linarith
        · change lam₁ + 1 / ((k : ℝ) + 1) ≤ y 0
          have hdiff_pos : 0 < y 0 - lam₁ := sub_pos.mpr hy0_gt
          have hlt3 : 1 / (y 0 - lam₁) < (k : ℝ) + 1 := by linarith
          rw [div_lt_iff₀ hdiff_pos] at hlt3
          have hdiv3 : 1 / ((k : ℝ) + 1) ≤ y 0 - lam₁ := by
            rw [div_le_iff₀ hk1_pos]
            linarith
          linarith
      refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
      have hy_notB : y ∉ B k := fun hyB ↦ hyB.2 hk
      dsimp only
      rw [indicator_of_notMem hy_notB]
  have hint_tendsto : Tendsto (fun k ↦ ∫ y in B k, φ y) atTop (𝓝 0) := by
    have hdom :=
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (upperHalfSpace m))
        (F := fun k y ↦ (B k).indicator φ y) (f := fun _ ↦ (0 : ℝ)) (bound := φ)
        (fun k ↦ hφ_int.aestronglyMeasurable.indicator (hB_meas k))
        hφ_int
        (fun k ↦ by
          filter_upwards [ae_restrict_mem measurableSet_upperHalfSpace] with y hy
          have hφy_nn : 0 ≤ φ y :=
            Real.rpow_nonneg (Real.rpow_nonneg (hw_up_pos y hy).le _) _
          by_cases hyB : y ∈ B k
          · rw [indicator_of_mem hyB, Real.norm_of_nonneg hφy_nn]
          · rw [indicator_of_notMem hyB, norm_zero]
            exact hφy_nn)
        hlim_ae
    rw [integral_zero] at hdom
    refine hdom.congr fun k ↦ ?_
    rw [setIntegral_indicator (hB_meas k), inter_eq_right.mpr (hB_sub k)]
  let η : ℝ := δ ^ ((m : ℝ) / 2)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hδ _
  obtain ⟨k, hk_int⟩ := (hint_tendsto.eventually (Iio_mem_nhds hη_pos)).exists
  let G : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦ reflectedFun p.1 w p.2 - w p.2
  have hG_cont : ContinuousOn G (univ ×ˢ upperHalfSpace m) := by
    have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ reflectedFun p.1 w p.2)
        (univ ×ˢ upperHalfSpace m) := by
      have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ reflectedFun p.1 w p.2) =
          w ∘ fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ reflectCoord1 p.1 p.2 :=
        funext fun p ↦ reflectedFun_apply p.1 w p.2
      rw [hfun]
      exact hw_up_cont.comp continuous_reflectCoord1_prod'.continuousOn fun p hp ↦
        reflectCoord1_mem_upperHalfSpace hm2 p.1 hp.2
    have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ w p.2)
        (univ ×ˢ upperHalfSpace m) :=
      hw_up_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    exact h1.sub h2
  have hW_open : IsOpen ((univ ×ˢ upperHalfSpace m) ∩ G ⁻¹' Ioi 0) :=
    hG_cont.isOpen_inter_preimage (isOpen_univ.prod isOpen_upperHalfSpace) isOpen_Ioi
  have hprod_sub : ({lam₁} : Set ℝ) ×ˢ K k ⊆ (univ ×ˢ upperHalfSpace m) ∩ G ⁻¹' Ioi 0 := by
    rintro ⟨μ, x⟩ ⟨hμ, hxK⟩
    have hμ_eq : μ = lam₁ := mem_singleton_iff.mp hμ
    have hx_up : x ∈ upperHalfSpace m := by
      rw [mem_upperHalfSpace_iff]
      have h1 : 1 / ((k : ℝ) + 1) ≤ x (lastIdx m) := hxK.1.2
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hx0 : lam₁ < x 0 := by
      have h2 : lam₁ + 1 / ((k : ℝ) + 1) ≤ x 0 := hxK.2
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    refine ⟨⟨mem_univ _, hx_up⟩, ?_⟩
    rw [mem_preimage, mem_Ioi]
    dsimp only [G]
    rw [hμ_eq]
    exact sub_pos.mpr (hstrict x hx_up hx0)
  obtain ⟨U_lam, U_K, hU_lam_open, _, hlam_in, hK_in, htube⟩ :=
    generalized_tube_lemma isCompact_singleton (hK_compact k) hW_open hprod_sub
  obtain ⟨δ₁, hδ₁_pos, hball⟩ :=
    Metric.isOpen_iff.mp hU_lam_open lam₁ (hlam_in (mem_singleton lam₁))
  let ε : ℝ := min (δ₁ / 2) (1 / ((k : ℝ) + 1))
  have hε_pos : 0 < ε := lt_min (half_pos hδ₁_pos) (by positivity)
  refine ⟨ε, hε_pos, fun lam hlam ↦ ?_⟩
  have hlam_mem_U : lam ∈ U_lam := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlam.2)]
    have hle1 : lam₁ - lam ≤ ε := by linarith [hlam.1]
    have hle2 : ε ≤ δ₁ / 2 := min_le_left _ _
    linarith
  have ha_le_lam : a k ≤ lam := by
    have hle2 : ε ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
    dsimp [a]
    linarith [hlam.1]
  have hS_sub_B : movingViolationSet lam w ⊆ B k := by
    intro y hy
    have hy_half : y ∈ movingHalfSpace lam := movingViolationSet_subset_movingHalfSpace lam w hy
    have hy_ak : y ∈ movingHalfSpace (a k) :=
      mem_movingHalfSpace_iff.mpr
        ⟨(mem_movingHalfSpace_iff.mp hy_half).1,
          ha_le_lam.trans (mem_movingHalfSpace_iff.mp hy_half).2⟩
    refine ⟨hy_ak, fun hyK ↦ ?_⟩
    have hmem_prod : (lam, y) ∈ U_lam ×ˢ U_K := mk_mem_prod hlam_mem_U (hK_in hyK)
    have hpos_G : 0 < G (lam, y) := mem_Ioi.mp (mem_preimage.mp (htube hmem_prod).2)
    have hlt_y : reflectedFun lam w y < w y := (mem_movingViolationSet_iff.mp hy).2
    dsimp only [G] at hpos_G
    linarith
  have hS_meas : MeasurableSet (movingViolationSet lam w) :=
    measurableSet_movingViolationSet hm2 lam hw_up_cont
  have hS_sub_up : movingViolationSet lam w ⊆ upperHalfSpace m := hS_sub_B.trans (hB_sub k)
  have hp0 : ((m : ℝ≥0∞) / 2) ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr (by omega), by norm_num⟩
  have hpt : ((m : ℝ≥0∞) / 2) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top m) (by norm_num)
  have htoReal : ((m : ℝ≥0∞) / 2).toReal = (m : ℝ) / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  have hψ_cont : ContinuousOn (fun y ↦ w y ^ (critExp m β - 1)) (movingViolationSet lam w) :=
    (hw_up_cont.mono hS_sub_up).rpow_const fun y hy ↦ Or.inl (hw_up_pos y (hS_sub_up hy)).ne'
  have hφ_int_S :
      IntegrableOn (fun y ↦ (w y ^ (critExp m β - 1)) ^ ((m : ℝ≥0∞) / 2).toReal)
        (movingViolationSet lam w) volume := by
    rw [htoReal]
    exact hφ_int.mono_set hS_sub_up
  rw [eLpNorm_restrict_eq_ofReal_setIntegral_rpow hS_meas hp0 hpt
    (hψ_cont.aestronglyMeasurable hS_meas)
    (fun y hy ↦ Real.rpow_nonneg (hw_up_pos y (hS_sub_up hy)).le _) hφ_int_S,
    htoReal, one_div_div]
  have hint_le : (∫ y in movingViolationSet lam w, φ y) ≤ η := by
    have hmono : (∫ y in movingViolationSet lam w, φ y) ≤ ∫ y in B k, φ y :=
      setIntegral_mono_set (hφ_int.mono_set (hB_sub k))
        (ae_restrict_of_forall_mem (hB_meas k) fun y hy ↦
          Real.rpow_nonneg (Real.rpow_nonneg (hw_up_pos y (hB_sub k hy)).le _) _)
        (Eventually.of_forall hS_sub_B)
    exact hmono.trans hk_int.le
  have hRHS_eq : (ENNReal.ofReal η) ^ (2 / (m : ℝ)) = ENNReal.ofReal δ := by
    rw [ENNReal.ofReal_rpow_of_pos hη_pos]
    congr 1
    dsimp [η]
    rw [← Real.rpow_mul hδ.le]
    have hexp : (m : ℝ) / 2 * (2 / (m : ℝ)) = 1 := by field_simp [hm_pos.ne']
    rw [hexp, Real.rpow_one]
  rw [← hRHS_eq]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_le) (by positivity)

private theorem direct_tail_eLpNorm_small [NeZero m] (hm : 3 ≤ m)
    {β C R δ : ℝ} (hβ : 0 < β) (hC : 0 < C) (hR : 0 < R) (hδ : 0 < δ)
    {w : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw_cont : ContinuousOn w (closedUpperHalfSpace m))
    (hw_pos : ∀ x ∈ closedUpperHalfSpace m, 0 < w x)
    (hdecay : ∀ x ∈ closedUpperHalfSpace m, R < ‖x‖ →
      w x ≤ C * ‖x‖ ^ (-((m : ℝ) + β - 2))) :
    ∃ lam₀ : ℝ, ∀ lam ≥ lam₀,
      eLpNorm (fun y ↦ w y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
        (volume.restrict (movingHalfSpace lam)) ≤
      ENNReal.ofReal δ := by
  have hm' : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hw_up_cont : ContinuousOn w (upperHalfSpace m) :=
    hw_cont.mono upperHalfSpace_subset_closedUpperHalfSpace
  have hw_up_pos : ∀ x ∈ upperHalfSpace m, 0 < w x :=
    fun x hx ↦ hw_pos x (upperHalfSpace_subset_closedUpperHalfSpace hx)
  let φ : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ (w y ^ (critExp m β - 1)) ^ ((m : ℝ) / 2)
  have hφ_int : IntegrableOn φ (upperHalfSpace m) volume :=
    integrableOn_rpow_critExp_sub_one_dim_half_of_decay hm hβ hC hR hw_cont hw_pos hdecay
  have hlim_ae :
      ∀ᵐ y ∂(volume.restrict (upperHalfSpace m)),
        Tendsto (fun k : ℕ ↦ (movingHalfSpace (k : ℝ)).indicator φ y) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_upperHalfSpace] with y _
    obtain ⟨N, hN⟩ := exists_nat_gt (y 0)
    have hev : ∀ᶠ k : ℕ in atTop, y ∉ movingHalfSpace (k : ℝ) := by
      refine eventually_atTop.mpr ⟨N, fun k hk hyk ↦ ?_⟩
      have hle : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith [(mem_movingHalfSpace_iff.mp hyk).2]
    refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
    dsimp only
    rw [indicator_of_notMem hk]
  have hint_tendsto : Tendsto (fun k : ℕ ↦ ∫ y in movingHalfSpace (k : ℝ), φ y) atTop (𝓝 0) := by
    have hdom :=
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (upperHalfSpace m))
        (F := fun (k : ℕ) y ↦ (movingHalfSpace (k : ℝ)).indicator φ y)
        (f := fun _ ↦ (0 : ℝ)) (bound := φ)
        (fun k ↦ hφ_int.aestronglyMeasurable.indicator (measurableSet_movingHalfSpace (k : ℝ)))
        hφ_int
        (fun k ↦ by
          filter_upwards [ae_restrict_mem measurableSet_upperHalfSpace] with y hy
          have hφy_nn : 0 ≤ φ y :=
            Real.rpow_nonneg (Real.rpow_nonneg (hw_up_pos y hy).le _) _
          by_cases hyk : y ∈ movingHalfSpace (k : ℝ)
          · rw [indicator_of_mem hyk, Real.norm_of_nonneg hφy_nn]
          · rw [indicator_of_notMem hyk, norm_zero]
            exact hφy_nn)
        hlim_ae
    rw [integral_zero] at hdom
    refine hdom.congr fun k ↦ ?_
    rw [setIntegral_indicator (measurableSet_movingHalfSpace (k : ℝ)),
      inter_eq_right.mpr (movingHalfSpace_subset_upperHalfSpace (k : ℝ))]
  let η : ℝ := δ ^ ((m : ℝ) / 2)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hδ _
  obtain ⟨k, hk_int⟩ := (hint_tendsto.eventually (Iio_mem_nhds hη_pos)).exists
  refine ⟨(k : ℝ), fun lam hlam ↦ ?_⟩
  have hsub : movingHalfSpace (n := m) lam ⊆ movingHalfSpace (k : ℝ) := fun y hy ↦
    mem_movingHalfSpace_iff.mpr
      ⟨(mem_movingHalfSpace_iff.mp hy).1, hlam.trans (mem_movingHalfSpace_iff.mp hy).2⟩
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans ?_
  have hS_meas : MeasurableSet (movingHalfSpace (n := m) (k : ℝ)) :=
    measurableSet_movingHalfSpace (k : ℝ)
  have hS_sub : movingHalfSpace (n := m) (k : ℝ) ⊆ upperHalfSpace m :=
    movingHalfSpace_subset_upperHalfSpace (k : ℝ)
  have hp0 : ((m : ℝ≥0∞) / 2) ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr (by omega), by norm_num⟩
  have hpt : ((m : ℝ≥0∞) / 2) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top m) (by norm_num)
  have htoReal : ((m : ℝ≥0∞) / 2).toReal = (m : ℝ) / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  have hψ_cont : ContinuousOn (fun y ↦ w y ^ (critExp m β - 1)) (movingHalfSpace (k : ℝ)) :=
    (hw_up_cont.mono hS_sub).rpow_const fun y hy ↦ Or.inl (hw_up_pos y (hS_sub hy)).ne'
  have hφ_int_S :
      IntegrableOn (fun y ↦ (w y ^ (critExp m β - 1)) ^ ((m : ℝ≥0∞) / 2).toReal)
        (movingHalfSpace (k : ℝ)) volume := by
    rw [htoReal]
    exact hφ_int.mono_set hS_sub
  rw [eLpNorm_restrict_eq_ofReal_setIntegral_rpow hS_meas hp0 hpt
    (hψ_cont.aestronglyMeasurable hS_meas)
    (fun y hy ↦ Real.rpow_nonneg (hw_up_pos y (hS_sub hy)).le _) hφ_int_S,
    htoReal, one_div_div]
  have hRHS_eq : (ENNReal.ofReal η) ^ (2 / (m : ℝ)) = ENNReal.ofReal δ := by
    rw [ENNReal.ofReal_rpow_of_pos hη_pos]
    congr 1
    dsimp [η]
    rw [← Real.rpow_mul hδ.le]
    have hexp : (m : ℝ) / 2 * (2 / (m : ℝ)) = 1 := by field_simp [hm_pos.ne']
    rw [hexp, Real.rpow_one]
  rw [← hRHS_eq]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk_int.le) (by positivity)

/-! ### Direct Moving Planes for Decaying Critical-Power Solutions -/

/-- **Direct Moving-Plane Symmetry for the Critical-Power System** (Section 4, line 824):
Any positive continuous solution pair $(u, v)$ of the critical-power integral system on
$\overline{\mathbb{R}^m_+}$ ($m \ge 3$, $\beta > 0$) with $O(|x|^{-(m+\beta-2)})$ decay at infinity
is symmetric across some hyperplane $x_1 = \lambda_1 \in \mathbb{R}$.

*Source correspondence*: Section 4 (line 824) of `arXiv:2107.03902v2`. -/
theorem direct_system_moving_plane_symmetry [NeZero m] (hm : 3 ≤ m) {β c₁ c₂ : ℝ}
    (hβ : 0 < β) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u v : EuclideanSpace ℝ (Fin m) → ℝ}
    (huv : IsPositiveIntegralSystemSolution β
      (fun t ↦ c₁ * t ^ critExp m β) (fun t ↦ c₂ * t ^ critExp m β) u v)
    (hdecay : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ x ∈ closedUpperHalfSpace m, R < ‖x‖ →
      u x ≤ C * ‖x‖ ^ (-((m : ℝ) + β - 2)) ∧ v x ≤ C * ‖x‖ ^ (-((m : ℝ) + β - 2))) :
    ∃ lam₁ : ℝ, ∀ x ∈ closedUpperHalfSpace m,
      u x = reflectedFun lam₁ u x ∧ v x = reflectedFun lam₁ v x := by
  have hm2 : 2 ≤ m := by omega
  have hm' : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hexp_pos : (0 : ℝ) < (m : ℝ) + β - 2 := by linarith
  obtain ⟨C, R, hC, hR, hdec⟩ := hdecay
  have hdec_u : ∀ x ∈ closedUpperHalfSpace m, R < ‖x‖ →
      u x ≤ C * ‖x‖ ^ (-((m : ℝ) + β - 2)) := fun x hx hr ↦ (hdec x hx hr).1
  have hdec_v : ∀ x ∈ closedUpperHalfSpace m, R < ‖x‖ →
      v x ≤ C * ‖x‖ ^ (-((m : ℝ) + β - 2)) := fun x hx hr ↦ (hdec x hx hr).2
  have huv_sys0 := satisfiesKelvinIntegralSystem_shift hm 0 huv
  have huv_sys :
      SatisfiesKelvinIntegralSystem β
        (quotientNonlinearity m β (fun t ↦ c₁ * t ^ critExp m β))
        (quotientNonlinearity m β (fun t ↦ c₂ * t ^ critExp m β)) u v := by
    simpa only [zero_smul, sub_zero] using huv_sys0
  have huv_copy := huv
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def] at huv_copy
  rcases huv_copy with ⟨⟨hu_cont, hv_cont, _, _, _⟩, huv_pos⟩
  have hu_pos : ∀ x ∈ closedUpperHalfSpace m, 0 < u x := fun x hx ↦ (huv_pos x hx).1
  have hv_pos : ∀ x ∈ closedUpperHalfSpace m, 0 < v x := fun x hx ↦ (huv_pos x hx).2
  have hu_up_cont : ContinuousOn u (upperHalfSpace m) :=
    hu_cont.mono upperHalfSpace_subset_closedUpperHalfSpace
  have hv_up_cont : ContinuousOn v (upperHalfSpace m) :=
    hv_cont.mono upperHalfSpace_subset_closedUpperHalfSpace
  have hu_up_pos : ∀ x ∈ upperHalfSpace m, 0 < u x :=
    fun x hx ↦ hu_pos x (upperHalfSpace_subset_closedUpperHalfSpace hx)
  have hv_up_pos : ∀ x ∈ upperHalfSpace m, 0 < v x :=
    fun x hx ↦ hv_pos x (upperHalfSpace_subset_closedUpperHalfSpace hx)
  obtain ⟨C_SYS, hC_SYS_pos, hcontr⟩ := direct_system_hls_contraction (m := m) hm hβ hc₁ hc₂
  let A : ℝ := C_SYS * c₁ * c₂
  have hA_nn : 0 ≤ A := by positivity
  let δ : ℝ := 1 / (2 * (A + 1))
  have hδ_pos : 0 < δ := by positivity
  have hAδ_le : A * δ * δ ≤ 1 / 2 := by
    have hδ_le_one : δ ≤ 1 := by
      dsimp [δ]
      rw [div_le_one (by positivity)]
      linarith
    have hAδ : (A + 1) * δ = 1 / 2 := by
      dsimp [δ]
      field_simp [show A + 1 ≠ 0 by linarith]
    nlinarith
  let S : Set ℝ := {lam : ℝ | ∀ μ ≥ lam, ∀ x ∈ movingHalfSpace μ,
    u x ≤ reflectedFun μ u x ∧ v x ≤ reflectedFun μ v x}
  -- Step 1: `S` is nonempty (starting the moving planes at large `lam₀`)
  have hS_ne : S.Nonempty := by
    obtain ⟨lam_u, hlam_u⟩ := direct_tail_eLpNorm_small hm hβ hC hR hδ_pos hu_cont hu_pos hdec_u
    obtain ⟨lam_v, hlam_v⟩ := direct_tail_eLpNorm_small hm hβ hC hR hδ_pos hv_cont hv_pos hdec_v
    refine ⟨max lam_u lam_v, fun μ hμ ↦ ?_⟩
    obtain ⟨hstep_u, hstep_v⟩ := hcontr μ huv
    have hle_u :
        eLpNorm (fun y ↦ u y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
          (volume.restrict (movingViolationSet μ u)) ≤ ENNReal.ofReal δ :=
      (eLpNorm_mono_measure _
        (Measure.restrict_mono (movingViolationSet_subset_movingHalfSpace μ u) le_rfl)).trans
        (hlam_u μ ((le_max_left _ _).trans hμ))
    have hle_v :
        eLpNorm (fun y ↦ v y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
          (volume.restrict (movingViolationSet μ v)) ≤ ENNReal.ofReal δ :=
      (eLpNorm_mono_measure _
        (Measure.restrict_mono (movingViolationSet_subset_movingHalfSpace μ v) le_rfl)).trans
        (hlam_v μ ((le_max_right _ _).trans hμ))
    have hα_le :
        ENNReal.ofReal (C_SYS * c₁ * c₂) *
          eLpNorm (fun y ↦ u y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet μ u)) *
          eLpNorm (fun y ↦ v y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet μ v)) ≤
        ENNReal.ofReal (1 / 2) := by
      calc
        ENNReal.ofReal (C_SYS * c₁ * c₂) *
            eLpNorm (fun y ↦ u y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
              (volume.restrict (movingViolationSet μ u)) *
            eLpNorm (fun y ↦ v y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
              (volume.restrict (movingViolationSet μ v)) ≤
          ENNReal.ofReal A * ENNReal.ofReal δ * ENNReal.ofReal δ := by gcongr
        _ = ENNReal.ofReal (A * δ * δ) := by
          rw [← ENNReal.ofReal_mul hA_nn, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hAδ_le
    have hlt_u := eLpNorm_sub_reflectedFun_lt_top_of_decay hm hβ hC hR μ hu_cont hu_pos hdec_u
    have hlt_v := eLpNorm_sub_reflectedFun_lt_top_of_decay hm hβ hC hR μ hv_cont hv_pos hdec_v
    have hu_le :=
      (movingViolationSet_eq_empty_of_eLpNorm_contraction hm2 μ hu_up_cont hlt_u hα_le hstep_u).2
    have hv_le :=
      (movingViolationSet_eq_empty_of_eLpNorm_contraction hm2 μ hv_up_cont hlt_v hα_le hstep_v).2
    exact fun x hx ↦ ⟨hu_le x hx, hv_le x hx⟩
  -- Step 2: `S` is bounded below
  have hS_bdd : BddBelow S := by
    let eₘ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single (lastIdx m) (1 : ℝ)
    have heₘ_up : eₘ ∈ upperHalfSpace m := by
      rw [mem_upperHalfSpace_iff]
      simp [eₘ]
    have heₘ_cl : eₘ ∈ closedUpperHalfSpace m := upperHalfSpace_subset_closedUpperHalfSpace heₘ_up
    have hueₘ_pos : 0 < u eₘ := hu_pos eₘ heₘ_cl
    let L : ℝ := -(max R ((2 * C / u eₘ) ^ (1 / ((m : ℝ) + β - 2))) + 1)
    refine ⟨L, fun lam hlam ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hL_neg : L < 0 := by
      have : 0 < max R ((2 * C / u eₘ) ^ (1 / ((m : ℝ) + β - 2))) :=
        lt_of_lt_of_le hR (le_max_left _ _)
      dsimp [L]
      linarith
    have hlam_neg : lam < 0 := lt_trans hlt hL_neg
    have heₘ_zero : eₘ 0 = 0 := by simp [eₘ, zero_ne_lastIdx hm2]
    have heₘ_half : eₘ ∈ movingHalfSpace lam := by
      rw [mem_movingHalfSpace_iff, heₘ_zero]
      exact ⟨mem_upperHalfSpace_iff.mp heₘ_up, hlam_neg.le⟩
    have hle_u : u eₘ ≤ reflectedFun lam u eₘ := (hlam lam le_rfl eₘ heₘ_half).1
    have href_cl : reflectCoord1 lam eₘ ∈ closedUpperHalfSpace m :=
      upperHalfSpace_subset_closedUpperHalfSpace (reflectCoord1_mem_upperHalfSpace hm2 lam heₘ_up)
    have hnorm_ge : -2 * lam ≤ ‖reflectCoord1 lam eₘ‖ := by
      have h0 : (reflectCoord1 lam eₘ) 0 = 2 * lam := by
        rw [reflectCoord1_zero, heₘ_zero]
        ring
      calc
        -2 * lam = ‖2 * lam‖ := by
          rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
          ring
        _ = ‖(reflectCoord1 lam eₘ) 0‖ := by rw [h0]
        _ ≤ ‖reflectCoord1 lam eₘ‖ := PiLp.norm_apply_le _ 0
    have hR_lt : R < ‖reflectCoord1 lam eₘ‖ := by
      have h1 : R < -L := by
        dsimp [L]
        linarith [le_max_left R ((2 * C / u eₘ) ^ (1 / ((m : ℝ) + β - 2)))]
      linarith
    have hpow_gt : (2 * C / u eₘ) ^ (1 / ((m : ℝ) + β - 2)) < ‖reflectCoord1 lam eₘ‖ := by
      have h1 : (2 * C / u eₘ) ^ (1 / ((m : ℝ) + β - 2)) < -L := by
        dsimp [L]
        linarith [le_max_right R ((2 * C / u eₘ) ^ (1 / ((m : ℝ) + β - 2)))]
      linarith
    have hpow_ge : 2 * C / u eₘ < ‖reflectCoord1 lam eₘ‖ ^ ((m : ℝ) + β - 2) := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hpow_gt hexp_pos
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h1
      exact h1
    have href_norm_pos : 0 < ‖reflectCoord1 lam eₘ‖ := lt_trans hR hR_lt
    have hdec_ref : u (reflectCoord1 lam eₘ) ≤
        C * ‖reflectCoord1 lam eₘ‖ ^ (-((m : ℝ) + β - 2)) := hdec_u _ href_cl hR_lt
    have hsmall : C * ‖reflectCoord1 lam eₘ‖ ^ (-((m : ℝ) + β - 2)) < u eₘ / 2 := by
      rw [Real.rpow_neg href_norm_pos.le, ← div_eq_mul_inv,
        div_lt_iff₀ (Real.rpow_pos_of_pos href_norm_pos _)]
      rw [div_lt_iff₀ hueₘ_pos] at hpow_ge
      linarith
    rw [reflectedFun_apply] at hle_u
    linarith
  -- Step 3: Critical plane `lam₁ := sInf S` and inequalities at `lam₁`
  let lam₁ : ℝ := sInf S
  have hle_gt : ∀ {μ : ℝ}, lam₁ < μ → ∀ x ∈ movingHalfSpace μ,
      u x ≤ reflectedFun μ u x ∧ v x ≤ reflectedFun μ v x := by
    intro μ hμ
    obtain ⟨lam, hlam_mem, hlam_lt⟩ := exists_lt_of_csInf_lt hS_ne hμ
    exact hlam_mem μ hlam_lt.le
  have hle_at : ∀ x ∈ movingHalfSpace lam₁,
      u x ≤ reflectedFun lam₁ u x ∧ v x ≤ reflectedFun lam₁ v x := by
    intro x hx
    have hx_up : x ∈ upperHalfSpace m := movingHalfSpace_subset_upperHalfSpace lam₁ hx
    rcases eq_or_lt_of_le (mem_movingHalfSpace_iff.mp hx).2 with hEq | hlt
    · have href : reflectCoord1 lam₁ x = x := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp [← hEq]; ring
        · simp [hi]
      rw [reflectedFun_apply, reflectedFun_apply, href]
      exact ⟨le_rfl, le_rfl⟩
    · have hev : ∀ᶠ μ in 𝓝[>] lam₁, u x ≤ reflectedFun μ u x ∧ v x ≤ reflectedFun μ v x := by
        filter_upwards [Ioo_mem_nhdsGT hlt] with μ hμ
        exact hle_gt hμ.1 x (mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hx_up, hμ.2.le⟩)
      have hcomp_u : Continuous (fun μ : ℝ ↦ reflectedFun μ u x) := by
        have hfun : (fun μ : ℝ ↦ reflectedFun μ u x) = u ∘ fun μ ↦ reflectCoord1 μ x :=
          funext fun μ ↦ reflectedFun_apply μ u x
        rw [hfun]
        exact hu_up_cont.comp_continuous (continuous_reflectCoord1_left' x) fun μ ↦
          reflectCoord1_mem_upperHalfSpace hm2 μ hx_up
      have hcomp_v : Continuous (fun μ : ℝ ↦ reflectedFun μ v x) := by
        have hfun : (fun μ : ℝ ↦ reflectedFun μ v x) = v ∘ fun μ ↦ reflectCoord1 μ x :=
          funext fun μ ↦ reflectedFun_apply μ v x
        rw [hfun]
        exact hv_up_cont.comp_continuous (continuous_reflectCoord1_left' x) fun μ ↦
          reflectCoord1_mem_upperHalfSpace hm2 μ hx_up
      exact ⟨ge_of_tendsto (hcomp_u.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (hev.mono fun _ h ↦ h.1),
        ge_of_tendsto (hcomp_v.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (hev.mono fun _ h ↦ h.2)⟩
  have hle_ge : ∀ μ ≥ lam₁, ∀ x ∈ movingHalfSpace μ,
      u x ≤ reflectedFun μ u x ∧ v x ≤ reflectedFun μ v x := by
    intro μ hμ
    rcases eq_or_lt_of_le hμ with rfl | hgt
    · exact hle_at
    · exact hle_gt hgt
  -- Step 4: Symmetry on `movingHalfSpace lam₁`
  have hsym_half : ∀ x ∈ movingHalfSpace lam₁,
      u x = reflectedFun lam₁ u x ∧ v x = reflectedFun lam₁ v x := by
    by_contra hnot
    push Not at hnot
    obtain ⟨x₀, hx₀_half, hx₀_ne⟩ := hnot
    have hx₀_le := hle_at x₀ hx₀_half
    have hlt_or : u x₀ < reflectedFun lam₁ u x₀ ∨ v x₀ < reflectedFun lam₁ v x₀ := by
      by_cases hu_eq : u x₀ = reflectedFun lam₁ u x₀
      · exact Or.inr (lt_of_le_of_ne hx₀_le.2 (hx₀_ne hu_eq))
      · exact Or.inl (lt_of_le_of_ne hx₀_le.1 hu_eq)
    have hx₀_up : x₀ ∈ upperHalfSpace m := movingHalfSpace_subset_upperHalfSpace lam₁ hx₀_half
    have hx₀_gt : lam₁ < x₀ 0 := by
      refine lt_of_le_of_ne (mem_movingHalfSpace_iff.mp hx₀_half).2 ?_
      intro hEq
      have href : reflectCoord1 lam₁ x₀ = x₀ := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp [← hEq]; ring
        · simp [hi]
      rcases hlt_or with h | h <;> rw [reflectedFun_apply, href] at h <;> exact lt_irrefl _ h
    have huv_pair := (satisfiesKelvinIntegralSystem_def β _ _ u v).mp huv_sys
    have hstrict_both :
        (∀ x ∈ upperHalfSpace m, lam₁ < x 0 → u x < reflectedFun lam₁ u x) ∧
          (∀ x ∈ upperHalfSpace m, lam₁ < x 0 → v x < reflectedFun lam₁ v x) := by
      rcases hlt_or with hu_lt | hv_lt
      · have hv_strict := direct_strict_lt_interior hm hβ hc₂ lam₁ huv_pair.2 hu_up_cont hu_up_pos
          (fun y hy ↦ (hle_at y hy).1) ⟨x₀, hx₀_half, hu_lt⟩
        have hu_strict := direct_strict_lt_interior hm hβ hc₁ lam₁ huv_pair.1 hv_up_cont hv_up_pos
          (fun y hy ↦ (hle_at y hy).2) ⟨x₀, hx₀_half, hv_strict x₀ hx₀_up hx₀_gt⟩
        exact ⟨hu_strict, hv_strict⟩
      · have hu_strict := direct_strict_lt_interior hm hβ hc₁ lam₁ huv_pair.1 hv_up_cont hv_up_pos
          (fun y hy ↦ (hle_at y hy).2) ⟨x₀, hx₀_half, hv_lt⟩
        have hv_strict := direct_strict_lt_interior hm hβ hc₂ lam₁ huv_pair.2 hu_up_cont hu_up_pos
          (fun y hy ↦ (hle_at y hy).1) ⟨x₀, hx₀_half, hu_strict x₀ hx₀_up hx₀_gt⟩
        exact ⟨hu_strict, hv_strict⟩
    obtain ⟨ε_u, hεu_pos, hnorm_u⟩ :=
      direct_exists_eps_eLpNorm_le hm hβ hC hR hδ_pos lam₁ hu_cont hu_pos hdec_u hstrict_both.1
    obtain ⟨ε_v, hεv_pos, hnorm_v⟩ :=
      direct_exists_eps_eLpNorm_le hm hβ hC hR hδ_pos lam₁ hv_cont hv_pos hdec_v hstrict_both.2
    let ε : ℝ := min ε_u ε_v
    have hε_pos : 0 < ε := lt_min hεu_pos hεv_pos
    have hpush : ∀ lam ∈ Icc (lam₁ - ε) lam₁,
        ∀ x ∈ movingHalfSpace lam, u x ≤ reflectedFun lam u x ∧ v x ≤ reflectedFun lam v x := by
      intro lam hlam
      obtain ⟨hstep_u, hstep_v⟩ := hcontr lam huv
      have hlam_u : lam ∈ Icc (lam₁ - ε_u) lam₁ :=
        ⟨by linarith [hlam.1, min_le_left ε_u ε_v], hlam.2⟩
      have hlam_v : lam ∈ Icc (lam₁ - ε_v) lam₁ :=
        ⟨by linarith [hlam.1, min_le_right ε_u ε_v], hlam.2⟩
      have hα_le :
          ENNReal.ofReal (C_SYS * c₁ * c₂) *
            eLpNorm (fun y ↦ u y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
              (volume.restrict (movingViolationSet lam u)) *
            eLpNorm (fun y ↦ v y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
              (volume.restrict (movingViolationSet lam v)) ≤
          ENNReal.ofReal (1 / 2) := by
        calc
          ENNReal.ofReal (C_SYS * c₁ * c₂) *
              eLpNorm (fun y ↦ u y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
                (volume.restrict (movingViolationSet lam u)) *
              eLpNorm (fun y ↦ v y ^ (critExp m β - 1)) ((m : ℝ≥0∞) / 2)
                (volume.restrict (movingViolationSet lam v)) ≤
            ENNReal.ofReal A * ENNReal.ofReal δ * ENNReal.ofReal δ := by
              gcongr
              · exact hnorm_u lam hlam_u
              · exact hnorm_v lam hlam_v
          _ = ENNReal.ofReal (A * δ * δ) := by
            rw [← ENNReal.ofReal_mul hA_nn, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hAδ_le
      have hlt_u := eLpNorm_sub_reflectedFun_lt_top_of_decay hm hβ hC hR lam hu_cont hu_pos hdec_u
      have hlt_v := eLpNorm_sub_reflectedFun_lt_top_of_decay hm hβ hC hR lam hv_cont hv_pos hdec_v
      have hu_le :=
        (movingViolationSet_eq_empty_of_eLpNorm_contraction
          hm2 lam hu_up_cont hlt_u hα_le hstep_u).2
      have hv_le :=
        (movingViolationSet_eq_empty_of_eLpNorm_contraction
          hm2 lam hv_up_cont hlt_v hα_le hstep_v).2
      exact fun x hx ↦ ⟨hu_le x hx, hv_le x hx⟩
    have hmem_S : lam₁ - ε ∈ S := by
      intro μ hμ
      rcases le_or_gt μ lam₁ with hle | hgt
      · exact hpush μ ⟨hμ, hle⟩
      · exact hle_ge μ hgt.le
    have hle_crit : lam₁ ≤ lam₁ - ε := csInf_le hS_bdd hmem_S
    linarith
  -- Step 5: Extend symmetry to all of `closedUpperHalfSpace m`
  have hsym_up : ∀ x ∈ upperHalfSpace m,
      u x = reflectedFun lam₁ u x ∧ v x = reflectedFun lam₁ v x := by
    intro x hx
    by_cases hx0 : lam₁ ≤ x 0
    · exact hsym_half x (mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hx, hx0⟩)
    · push Not at hx0
      have href_half : reflectCoord1 lam₁ x ∈ movingHalfSpace lam₁ := by
        rw [mem_movingHalfSpace_iff]
        refine ⟨mem_upperHalfSpace_iff.mp (reflectCoord1_mem_upperHalfSpace hm2 lam₁ hx), ?_⟩
        rw [reflectCoord1_zero]
        linarith
      have h := hsym_half (reflectCoord1 lam₁ x) href_half
      rw [reflectedFun_apply, reflectedFun_apply, reflectCoord1_involutive] at h
      rw [reflectedFun_apply, reflectedFun_apply]
      exact ⟨h.1.symm, h.2.symm⟩
  refine ⟨lam₁, fun x hx ↦ ?_⟩
  let eₘ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single (lastIdx m) (1 : ℝ)
  let xseq : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ x + (1 / ((k : ℝ) + 1)) • eₘ
  have hxseq_up : ∀ k, xseq k ∈ upperHalfSpace m := by
    intro k
    rw [mem_upperHalfSpace_iff]
    have hval : xseq k (lastIdx m) = x (lastIdx m) + 1 / ((k : ℝ) + 1) := by simp [xseq, eₘ]
    rw [hval]
    have hxnn : 0 ≤ x (lastIdx m) := mem_closedUpperHalfSpace_iff.mp hx
    positivity
  have hxseq_t : Tendsto xseq atTop (𝓝 x) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • eₘ) atTop (𝓝 0) := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const eₘ
      rwa [zero_smul] at ht
    simpa [xseq] using tendsto_const_nhds.add h0
  have href_cl_map : ∀ {y}, y ∈ closedUpperHalfSpace m →
      reflectCoord1 lam₁ y ∈ closedUpperHalfSpace m := by
    intro y hy
    rw [mem_closedUpperHalfSpace_iff, reflectCoord1_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (zero_ne_lastIdx hm2).symm]
    exact mem_closedUpperHalfSpace_iff.mp hy
  have hwithin : Tendsto xseq atTop (𝓝[closedUpperHalfSpace m] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxseq_t,
      Eventually.of_forall fun k ↦ upperHalfSpace_subset_closedUpperHalfSpace (hxseq_up k)⟩
  have hwithin_ref : Tendsto (fun k ↦ reflectCoord1 lam₁ (xseq k)) atTop
      (𝓝[closedUpperHalfSpace m] (reflectCoord1 lam₁ x)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_reflectCoord1 lam₁).continuousAt.tendsto.comp hxseq_t,
        Eventually.of_forall fun k ↦
          href_cl_map (upperHalfSpace_subset_closedUpperHalfSpace (hxseq_up k))⟩
  have hu_t : Tendsto (fun k ↦ u (xseq k)) atTop (𝓝 (u x)) := (hu_cont x hx).tendsto.comp hwithin
  have hv_t : Tendsto (fun k ↦ v (xseq k)) atTop (𝓝 (v x)) := (hv_cont x hx).tendsto.comp hwithin
  have huref_t :
      Tendsto (fun k ↦ reflectedFun lam₁ u (xseq k)) atTop (𝓝 (reflectedFun lam₁ u x)) := by
    simpa only [reflectedFun_apply, Function.comp_def] using
      (hu_cont _ (href_cl_map hx)).tendsto.comp hwithin_ref
  have hvref_t :
      Tendsto (fun k ↦ reflectedFun lam₁ v (xseq k)) atTop (𝓝 (reflectedFun lam₁ v x)) := by
    simpa only [reflectedFun_apply, Function.comp_def] using
      (hv_cont _ (href_cl_map hx)).tendsto.comp hwithin_ref
  exact ⟨tendsto_nhds_unique hu_t (huref_t.congr fun k ↦ (hsym_up (xseq k) (hxseq_up k)).1.symm),
    tendsto_nhds_unique hv_t (hvref_t.congr fun k ↦ (hsym_up (xseq k) (hxseq_up k)).2.symm)⟩

/-- **Direct Moving-Plane Symmetry for the Scalar Critical-Power Equation** (Section 3, line 680):
Any positive continuous solution $u$ of the critical-power integral equation on
$\overline{\mathbb{R}^m_+}$ ($m \ge 3$, $\beta > 0$) with $O(|x|^{-(m+\beta-2)})$ decay at infinity
is symmetric across some hyperplane $x_1 = \lambda_1 \in \mathbb{R}$.

*Source correspondence*: Section 3 (line 680) of `arXiv:2107.03902v2`. -/
theorem direct_moving_plane_symmetry [NeZero m] (hm : 3 ≤ m) {β cBar : ℝ}
    (hβ : 0 < β) (hcBar : 0 < cBar)
    {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : IsPositiveIntegralSolution β (fun t ↦ cBar * t ^ critExp m β) u)
    (hdecay : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ x ∈ closedUpperHalfSpace m, R < ‖x‖ →
      u x ≤ C * ‖x‖ ^ (-((m : ℝ) + β - 2))) :
    ∃ lam₁ : ℝ, ∀ x ∈ closedUpperHalfSpace m, u x = reflectedFun lam₁ u x := by
  have huu : IsPositiveIntegralSystemSolution β
      (fun t ↦ cBar * t ^ critExp m β) (fun t ↦ cBar * t ^ critExp m β) u u := by
    rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu
    rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def]
    exact ⟨⟨hu.1.1, hu.1.1, fun x hx ↦ ⟨hu.1.2.1 x hx, hu.1.2.1 x hx⟩, hu.1.2.2, hu.1.2.2⟩,
      fun x hx ↦ ⟨hu.2 x hx, hu.2 x hx⟩⟩
  obtain ⟨C, R, hC, hR, hdec⟩ := hdecay
  obtain ⟨lam₁, hsym⟩ := direct_system_moving_plane_symmetry hm hβ hcBar hcBar huu
    ⟨C, R, hC, hR, fun x hx hr ↦ ⟨hdec x hx hr, hdec x hx hr⟩⟩
  exact ⟨lam₁, fun x hx ↦ (hsym x hx).1⟩

end Papers.arxiv_2107_03902
