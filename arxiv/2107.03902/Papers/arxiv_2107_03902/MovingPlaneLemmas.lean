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

public import Papers.arxiv_2107_03902.Symmetry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Section 2 & Section 3: Moving-Plane Lemmas 2.2–2.3 and Symmetry Consequences

This module completes the moving-plane analysis of Section 2 (`Lemma 2.2` `\label{lem2}` and
`Lemma 2.3` `\label{lem3}`) and the symmetry-to-critical-exponent / 1D-ODE reductions of Section 3
(lines 674–699) of Yating Niu, *Liouville type theorem of integral equation with anisotropic
structure* (`arXiv:2107.03902v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {n : ℕ}

/-! ### Kelvin Transform Regularity, Compactness Bounds, and $L^p$ Decay -/

theorem kelvinInversion_mem_upperHalfSpace [NeZero n]
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) :
    kelvinInversion x ∈ upperHalfSpace n := by
  rw [mem_upperHalfSpace_iff, kelvinInversion_apply, PiLp.smul_apply, smul_eq_mul]
  have hx_pos : 0 < x (lastIdx n) := mem_upperHalfSpace_iff.mp hx
  have hnorm_pos : 0 < ‖x‖ := norm_pos_of_mem_upperHalfSpace hx
  positivity

theorem kelvinInversion_mem_closedUpperHalfSpace [NeZero n]
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedUpperHalfSpace n) :
    kelvinInversion x ∈ closedUpperHalfSpace n := by
  rw [mem_closedUpperHalfSpace_iff, kelvinInversion_apply, PiLp.smul_apply, smul_eq_mul]
  have hx_nn : 0 ≤ x (lastIdx n) := mem_closedUpperHalfSpace_iff.mp hx
  positivity

theorem continuousOn_kelvinInversion_upperHalfSpace [NeZero n] :
    ContinuousOn (kelvinInversion (n := n)) (upperHalfSpace n) := by
  have hfun : kelvinInversion (n := n) = fun x ↦ (‖x‖ ^ 2)⁻¹ • x :=
    funext kelvinInversion_apply
  rw [hfun]
  have hc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ 2)⁻¹) (upperHalfSpace n) :=
    (continuous_norm.continuousOn.pow 2).inv₀ fun x hx ↦
      pow_ne_zero 2 (norm_pos_of_mem_upperHalfSpace hx).ne'
  exact hc.smul continuousOn_id

theorem continuousOn_anisotropicKelvin_upperHalfSpace [NeZero n] (b : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u (closedUpperHalfSpace n)) :
    ContinuousOn (anisotropicKelvin b u) (upperHalfSpace n) := by
  have hfun :
      anisotropicKelvin b u =
        fun x ↦ ‖x‖ ^ (-((n : ℝ) + b - 2)) * u (kelvinInversion x) := by
    ext x
    rw [anisotropicKelvin_apply, kelvinInversion_apply]
  rw [hfun]
  refine ContinuousOn.mul ?_ ?_
  · exact continuous_norm.continuousOn.rpow_const fun x hx ↦
      Or.inl (norm_pos_of_mem_upperHalfSpace hx).ne'
  · exact hu.comp continuousOn_kelvinInversion_upperHalfSpace fun x hx ↦
      upperHalfSpace_subset_closedUpperHalfSpace (kelvinInversion_mem_upperHalfSpace hx)

theorem anisotropicKelvin_pos_of_mem_upperHalfSpace [NeZero n] (b : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ x ∈ closedUpperHalfSpace n, 0 < u x)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) :
    0 < anisotropicKelvin b u x := by
  rw [anisotropicKelvin_apply, ← kelvinInversion_def]
  have hnorm_pos : 0 < ‖x‖ := norm_pos_of_mem_upperHalfSpace hx
  have hu_pos : 0 < u (kelvinInversion x) :=
    hu (kelvinInversion x)
      (upperHalfSpace_subset_closedUpperHalfSpace (kelvinInversion_mem_upperHalfSpace hx))
  exact mul_pos (Real.rpow_pos_of_pos hnorm_pos _) hu_pos

theorem anisotropicKelvin_mul_norm_rpow (b : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    anisotropicKelvin b u y * ‖y‖ ^ ((n : ℝ) + b - 2) = u (kelvinInversion y) := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [anisotropicKelvin_apply, ← kelvinInversion_def, mul_right_comm,
    ← Real.rpow_add hy_pos, neg_add_cancel, Real.rpow_zero, one_mul]

theorem norm_ge_of_mem_movingHalfSpace [NeZero n] {lam : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ movingHalfSpace lam) :
    lam ≤ ‖y‖ := by
  calc
    lam ≤ y 0 := (mem_movingHalfSpace_iff.mp hy).2
    _ ≤ ‖y 0‖ := Real.le_norm_self _
    _ ≤ ‖y‖ := PiLp.norm_apply_le y 0

theorem movingHalfSpace_subset_diff_closedBall [NeZero n] {r lam : ℝ} (hr : r < lam) :
    movingHalfSpace (n := n) lam ⊆ upperHalfSpace n \ Metric.closedBall 0 r := by
  intro y hy
  refine ⟨movingHalfSpace_subset_upperHalfSpace lam hy, ?_⟩
  rw [mem_closedBall_zero_iff, not_le]
  exact lt_of_lt_of_le hr (norm_ge_of_mem_movingHalfSpace hy)

theorem kelvinInversion_mem_closedBall_inter_closedUpperHalfSpace [NeZero n] {r : ℝ}
    (hr : 0 < r) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedUpperHalfSpace n)
    (hnorm : r ≤ ‖y‖) :
    kelvinInversion y ∈ Metric.closedBall 0 (1 / r) ∩ closedUpperHalfSpace n := by
  refine ⟨?_, kelvinInversion_mem_closedUpperHalfSpace hy⟩
  rw [mem_closedBall_zero_iff, norm_kelvinInversion, one_div]
  exact inv_anti₀ hr hnorm

theorem exists_pos_bounds_on_closedBall_inter_closedUpperHalfSpace [NeZero n] {r : ℝ}
    (hr : 0 < r) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x) :
    ∃ c_r > 0, ∃ M_r > 0,
      ∀ z ∈ Metric.closedBall 0 (1 / r) ∩ closedUpperHalfSpace n,
        c_r ≤ u z ∧ u z ≤ M_r := by
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall 0 (1 / r) ∩ closedUpperHalfSpace n
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / r)).inter_right
      isClosed_closedUpperHalfSpace
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_zero]
      positivity
    · rw [mem_closedUpperHalfSpace_iff, PiLp.zero_apply]
  have hK_ne : K.Nonempty := ⟨0, h0_mem⟩
  have hu_K : ContinuousOn u K := hu_cont.mono inter_subset_right
  obtain ⟨x_min, hxmin_K, hmin⟩ := hK_compact.exists_isMinOn hK_ne hu_K
  obtain ⟨x_max, hxmax_K, hmax⟩ := hK_compact.exists_isMaxOn hK_ne hu_K
  refine ⟨u x_min, hu_pos x_min hxmin_K.2, u x_max, hu_pos x_max hxmax_K.2, ?_⟩
  intro z hz
  exact ⟨hmin hz, hmax hz⟩

theorem exists_anisotropicKelvin_bounds_of_norm_ge [NeZero n] (b : ℝ) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x) :
    ∃ c_r > 0, ∃ M_r > 0, ∀ y ∈ upperHalfSpace n, r ≤ ‖y‖ →
      c_r ≤ anisotropicKelvin b u y * ‖y‖ ^ ((n : ℝ) + b - 2) ∧
        anisotropicKelvin b u y * ‖y‖ ^ ((n : ℝ) + b - 2) ≤ M_r ∧
        anisotropicKelvin b u y ≤ M_r * ‖y‖ ^ (-((n : ℝ) + b - 2)) := by
  obtain ⟨c_r, hcr_pos, M_r, hMr_pos, hbounds⟩ :=
    exists_pos_bounds_on_closedBall_inter_closedUpperHalfSpace hr hu_cont hu_pos
  refine ⟨c_r, hcr_pos, M_r, hMr_pos, fun y hy hnorm ↦ ?_⟩
  have hy_cl : y ∈ closedUpperHalfSpace n := upperHalfSpace_subset_closedUpperHalfSpace hy
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hr hnorm
  have hmem := kelvinInversion_mem_closedBall_inter_closedUpperHalfSpace hr hy_cl hnorm
  obtain ⟨hlow, hhigh⟩ := hbounds (kelvinInversion y) hmem
  rw [← anisotropicKelvin_mul_norm_rpow b u (norm_pos_iff.mp hy_pos)] at hlow hhigh
  refine ⟨hlow, hhigh, ?_⟩
  rw [anisotropicKelvin_apply, ← kelvinInversion_def, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (hbounds (kelvinInversion y) hmem).2 (Real.rpow_nonneg hy_pos.le _)

theorem quotientNonlinearity_anisotropicKelvin_le_of_le
    {b c_r : ℝ} (hcr : 0 < c_r) {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hc : c_r ≤ anisotropicKelvin b u y * ‖y‖ ^ ((n : ℝ) + b - 2)) :
    quotientNonlinearity n b f (anisotropicKelvin b u y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤
      quotientNonlinearity n b f c_r :=
  ((isAdmissibleNonlinearity_iff n b f).mp hf).2.2 hcr (lt_of_lt_of_le hcr hc) hc

theorem anisotropicKelvin_rpow_critExp_sub_one_le (hn : 3 ≤ n)
    {b M_r : ℝ} (hb : 0 < b) (hMr : 0 < M_r) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy_pos : 0 < anisotropicKelvin b u y)
    (hnorm_pos : 0 < ‖y‖)
    (hM : anisotropicKelvin b u y ≤ M_r * ‖y‖ ^ (-((n : ℝ) + b - 2))) :
    (anisotropicKelvin b u y) ^ (critExp n b - 1) ≤
      M_r ^ (critExp n b - 1) * ‖y‖ ^ (-4 : ℝ) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hden : (n : ℝ) + b - 2 ≠ 0 := by linarith
  have hexp_pos : 0 < critExp n b - 1 := sub_pos.mpr (one_lt_critExp hn hb)
  calc
    (anisotropicKelvin b u y) ^ (critExp n b - 1) ≤
        (M_r * ‖y‖ ^ (-((n : ℝ) + b - 2))) ^ (critExp n b - 1) :=
      Real.rpow_le_rpow hy_pos.le hM hexp_pos.le
    _ = M_r ^ (critExp n b - 1) *
        (‖y‖ ^ (-((n : ℝ) + b - 2))) ^ (critExp n b - 1) :=
      Real.mul_rpow hMr.le (Real.rpow_nonneg hnorm_pos.le _)
    _ = M_r ^ (critExp n b - 1) * ‖y‖ ^ (-4 : ℝ) := by
      congr 1
      rw [← Real.rpow_mul hnorm_pos.le, critExp_sub_one hn hb]
      congr 1
      field_simp [hden]

private theorem integrableOn_norm_rpow_compl_closedBall [NeZero n]
    {s r : ℝ} (hr : 0 < r) (hs : s < -(n : ℝ)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s)
      (Metric.closedBall 0 r)ᶜ volume := by
  rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hr, finrank_euclideanSpace_fin]
  exact hs

theorem eLpNorm_restrict_eq_ofReal_setIntegral_rpow
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict S))
    (hφ_nn : ∀ x ∈ S, 0 ≤ φ x)
    (hφ_int : IntegrableOn (fun x ↦ φ x ^ p.toReal) S volume) :
    eLpNorm φ p (volume.restrict S) =
      (ENNReal.ofReal (∫ x in S, φ x ^ p.toReal)) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hφ_meas]
  congr 1
  have hcongr :
      (∫⁻ x in S, ‖φ x‖ₑ ^ p.toReal) =
        ∫⁻ x in S, ENNReal.ofReal (φ x ^ p.toReal) := by
    refine setLIntegral_congr_fun hS fun x hx ↦ ?_
    rw [Real.eNorm_of_nonneg (hφ_nn x hx),
      ENNReal.ofReal_rpow_of_nonneg (hφ_nn x hx) ENNReal.toReal_nonneg]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hφ_int]
  filter_upwards [ae_restrict_mem hS] with x hx
  exact Real.rpow_nonneg (hφ_nn x hx) _

theorem integrableOn_anisotropicKelvin_rpow_critExp_sub_one_dim_half [NeZero n]
    (hn : 3 ≤ n) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x) :
    IntegrableOn
      (fun y ↦ ((anisotropicKelvin b u y) ^ (critExp n b - 1)) ^ ((n : ℝ) / 2))
      (upperHalfSpace n \ Metric.closedBall 0 r) volume := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  obtain ⟨_, _, M_r, hMr_pos, hbounds⟩ :=
    exists_anisotropicKelvin_bounds_of_norm_ge b hr hu_cont hu_pos
  let S := upperHalfSpace n \ Metric.closedBall 0 r
  have hS_meas : MeasurableSet S :=
    measurableSet_upperHalfSpace.diff measurableSet_closedBall
  have hdom_compl :
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        (M_r ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * ‖y‖ ^ (-2 * (n : ℝ)))
        (Metric.closedBall 0 r)ᶜ volume :=
    (integrableOn_norm_rpow_compl_closedBall hr (by linarith)).const_mul _
  have hdom :
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        (M_r ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * ‖y‖ ^ (-2 * (n : ℝ))) S volume :=
    hdom_compl.mono_set fun y hy ↦ hy.2
  have hv_cont : ContinuousOn (anisotropicKelvin b u) (upperHalfSpace n) :=
    continuousOn_anisotropicKelvin_upperHalfSpace b hu_cont
  have hfun_cont :
      ContinuousOn
        (fun y ↦ ((anisotropicKelvin b u y) ^ (critExp n b - 1)) ^ ((n : ℝ) / 2)) S := by
    refine ((hv_cont.mono sdiff_subset).rpow_const fun y hy ↦
      Or.inl (anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hy.1).ne').rpow_const ?_
    intro y _
    exact Or.inr (by positivity)
  refine hdom.mono' (hfun_cont.aestronglyMeasurable hS_meas) ?_
  filter_upwards [ae_restrict_mem hS_meas] with y hy
  have hy_up : y ∈ upperHalfSpace n := hy.1
  have hy_norm : r ≤ ‖y‖ := by
    have hnot : y ∉ Metric.closedBall 0 r := hy.2
    rw [mem_closedBall_zero_iff, not_le] at hnot
    exact hnot.le
  have hnorm_pos : 0 < ‖y‖ := lt_of_lt_of_le hr hy_norm
  have hvy_pos : 0 < anisotropicKelvin b u y :=
    anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hy_up
  have hle4 := anisotropicKelvin_rpow_critExp_sub_one_le hn hb hMr_pos hvy_pos hnorm_pos
    (hbounds y hy_up hy_norm).2.2
  have hnn : 0 ≤ ((anisotropicKelvin b u y) ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) := by
    positivity
  rw [Real.norm_of_nonneg hnn]
  calc
    ((anisotropicKelvin b u y) ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) ≤
        (M_r ^ (critExp n b - 1) * ‖y‖ ^ (-4 : ℝ)) ^ ((n : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hle4 (by positivity)
    _ = (M_r ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) *
        (‖y‖ ^ (-4 : ℝ)) ^ ((n : ℝ) / 2) :=
      Real.mul_rpow (by positivity) (by positivity)
    _ = (M_r ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * ‖y‖ ^ (-2 * (n : ℝ)) := by
      congr 1
      rw [← Real.rpow_mul hnorm_pos.le]
      congr 1
      ring

theorem integrableOn_anisotropicKelvin_rpow_two_mul_dim_div [NeZero n]
    (hn : 3 ≤ n) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x) :
    IntegrableOn
      (fun y ↦ (anisotropicKelvin b u y) ^ (2 * (n : ℝ) / ((n : ℝ) + b - 2)))
      (upperHalfSpace n \ Metric.closedBall 0 r) volume := by
  have hS_meas : MeasurableSet (upperHalfSpace n \ Metric.closedBall 0 r) :=
    measurableSet_upperHalfSpace.diff measurableSet_closedBall
  refine (integrableOn_anisotropicKelvin_rpow_critExp_sub_one_dim_half
    hn hb hr hu_cont hu_pos).congr_fun (fun y hy ↦ ?_) hS_meas
  dsimp only
  have hvy_pos : 0 < anisotropicKelvin b u y :=
    anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hy.1
  rw [← Real.rpow_mul hvy_pos.le, critExp_sub_one hn hb]
  congr 1
  ring

theorem eLpNorm_anisotropicKelvin_rpow_critExp_sub_one_lt_top [NeZero n]
    (hn : 3 ≤ n) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x) :
    eLpNorm (fun y ↦ (anisotropicKelvin b u y) ^ (critExp n b - 1))
      ((n : ℝ≥0∞) / 2)
      (volume.restrict (upperHalfSpace n \ Metric.closedBall 0 r)) < ⊤ := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  let S := upperHalfSpace n \ Metric.closedBall 0 r
  have hS_meas : MeasurableSet S :=
    measurableSet_upperHalfSpace.diff measurableSet_closedBall
  have hp0 : ((n : ℝ≥0∞) / 2) ≠ 0 := by
    refine ENNReal.div_ne_zero.mpr ⟨?_, by norm_num⟩
    exact Nat.cast_ne_zero.mpr (by omega)
  have hpt : ((n : ℝ≥0∞) / 2) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top n) (by norm_num)
  have htoReal : ((n : ℝ≥0∞) / 2).toReal = (n : ℝ) / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  have hv_cont : ContinuousOn (anisotropicKelvin b u) (upperHalfSpace n) :=
    continuousOn_anisotropicKelvin_upperHalfSpace b hu_cont
  have hφ_cont :
      ContinuousOn (fun y ↦ (anisotropicKelvin b u y) ^ (critExp n b - 1)) S :=
    (hv_cont.mono sdiff_subset).rpow_const fun y hy ↦
      Or.inl (anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hy.1).ne'
  have hφ_int :
      IntegrableOn
        (fun y ↦ ((anisotropicKelvin b u y) ^ (critExp n b - 1)) ^
          ((n : ℝ≥0∞) / 2).toReal) S volume := by
    rw [htoReal]
    exact integrableOn_anisotropicKelvin_rpow_critExp_sub_one_dim_half
      hn hb hr hu_cont hu_pos
  rw [eLpNorm_restrict_eq_ofReal_setIntegral_rpow hS_meas hp0 hpt
    (hφ_cont.aestronglyMeasurable hS_meas)
    (fun y hy ↦ Real.rpow_nonneg
      (anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hy.1).le _) hφ_int]
  rw [htoReal]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

theorem eLpNorm_anisotropicKelvin_two_mul_dim_lt_top [NeZero n]
    (hn : 3 ≤ n) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x) :
    eLpNorm (anisotropicKelvin b u) (2 * (n : ℝ≥0∞))
      (volume.restrict (upperHalfSpace n \ Metric.closedBall 0 r)) < ⊤ := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  obtain ⟨_, _, M_r, hMr_pos, hbounds⟩ :=
    exists_anisotropicKelvin_bounds_of_norm_ge b hr hu_cont hu_pos
  let S := upperHalfSpace n \ Metric.closedBall 0 r
  have hS_meas : MeasurableSet S :=
    measurableSet_upperHalfSpace.diff measurableSet_closedBall
  have hq0 : (2 * (n : ℝ≥0∞)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hqt : (2 * (n : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top n)
  have htoReal : (2 * (n : ℝ≥0∞)).toReal = 2 * (n : ℝ) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  have hv_cont : ContinuousOn (anisotropicKelvin b u) (upperHalfSpace n) :=
    continuousOn_anisotropicKelvin_upperHalfSpace b hu_cont
  have hexp_lt : -((n : ℝ) + b - 2) * (2 * (n : ℝ)) < -(n : ℝ) := by nlinarith
  have hdom :
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        M_r ^ (2 * (n : ℝ)) * ‖y‖ ^ (-((n : ℝ) + b - 2) * (2 * (n : ℝ)))) S volume :=
    ((integrableOn_norm_rpow_compl_closedBall hr hexp_lt).mono_set
      (fun y (hy : y ∈ S) ↦ hy.2)).const_mul _
  have hv_int :
      IntegrableOn
        (fun y ↦ (anisotropicKelvin b u y) ^ (2 * (n : ℝ≥0∞)).toReal) S volume := by
    rw [htoReal]
    have hpow_cont :
        ContinuousOn (fun y ↦ (anisotropicKelvin b u y) ^ (2 * (n : ℝ))) S :=
      (hv_cont.mono sdiff_subset).rpow_const fun y _ ↦ Or.inr (by positivity)
    refine hdom.mono' (hpow_cont.aestronglyMeasurable hS_meas) ?_
    filter_upwards [ae_restrict_mem hS_meas] with y hy
    have hy_up : y ∈ upperHalfSpace n := hy.1
    have hy_norm : r ≤ ‖y‖ := by
      have hnot : y ∉ Metric.closedBall 0 r := hy.2
      rw [mem_closedBall_zero_iff, not_le] at hnot
      exact hnot.le
    have hnorm_pos : 0 < ‖y‖ := lt_of_lt_of_le hr hy_norm
    have hvy_pos : 0 < anisotropicKelvin b u y :=
      anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hy_up
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hvy_pos.le _)]
    calc
      (anisotropicKelvin b u y) ^ (2 * (n : ℝ)) ≤
          (M_r * ‖y‖ ^ (-((n : ℝ) + b - 2))) ^ (2 * (n : ℝ)) :=
        Real.rpow_le_rpow hvy_pos.le (hbounds y hy_up hy_norm).2.2 (by positivity)
      _ = M_r ^ (2 * (n : ℝ)) *
          (‖y‖ ^ (-((n : ℝ) + b - 2))) ^ (2 * (n : ℝ)) :=
        Real.mul_rpow hMr_pos.le (Real.rpow_nonneg hnorm_pos.le _)
      _ = M_r ^ (2 * (n : ℝ)) *
          ‖y‖ ^ (-((n : ℝ) + b - 2) * (2 * (n : ℝ))) := by
        rw [← Real.rpow_mul hnorm_pos.le]
  rw [eLpNorm_restrict_eq_ofReal_setIntegral_rpow hS_meas hq0 hqt
    ((hv_cont.mono sdiff_subset).aestronglyMeasurable hS_meas)
    (fun y hy ↦ (anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hy.1).le) hv_int]
  rw [htoReal]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

theorem eLpNorm_sub_reflectedFun_movingViolationSet_lt_top [NeZero n]
    (hn : 3 ≤ n) {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x) :
    eLpNorm
      (fun x ↦ anisotropicKelvin b u x - reflectedFun lam (anisotropicKelvin b u) x)
      (2 * (n : ℝ≥0∞))
      (volume.restrict (movingViolationSet lam (anisotropicKelvin b u))) < ⊤ := by
  have hn2 : 2 ≤ n := by omega
  let v := anisotropicKelvin b u
  have hv_cont : ContinuousOn v (upperHalfSpace n) :=
    continuousOn_anisotropicKelvin_upperHalfSpace b hu_cont
  have hv_pos : ∀ x ∈ upperHalfSpace n, 0 < v x :=
    fun x hx ↦ anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hx
  let S := movingViolationSet lam v
  have hS_meas : MeasurableSet S := measurableSet_movingViolationSet hn2 lam hv_cont
  have hS_sub_up : S ⊆ upperHalfSpace n :=
    (movingViolationSet_subset_movingHalfSpace lam v).trans
      (movingHalfSpace_subset_upperHalfSpace lam)
  have hS_sub_diff : S ⊆ upperHalfSpace n \ Metric.closedBall 0 (lam / 2) :=
    (movingViolationSet_subset_movingHalfSpace lam v).trans
      (movingHalfSpace_subset_diff_closedBall (half_lt_self hlam))
  have hdiff_meas :
      AEStronglyMeasurable (fun x ↦ v x - reflectedFun lam v x) (volume.restrict S) :=
    ((hv_cont.sub (continuousOn_reflectedFun hn2 lam hv_cont)).mono
      hS_sub_up).aestronglyMeasurable hS_meas
  have hle1 :
      eLpNorm (fun x ↦ v x - reflectedFun lam v x) (2 * (n : ℝ≥0∞))
        (volume.restrict S) ≤
      eLpNorm v (2 * (n : ℝ≥0∞)) (volume.restrict S) := by
    refine eLpNorm_mono_ae hdiff_meas ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    obtain ⟨hx_half, hx_lt⟩ := mem_movingViolationSet_iff.mp hx
    have hx_up : x ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hx_half
    have hxref_up : reflectCoord1 lam x ∈ upperHalfSpace n :=
      reflectCoord1_mem_upperHalfSpace hn2 lam hx_up
    have hvx_pos : 0 < v x := hv_pos x hx_up
    have hvref_pos : 0 < reflectedFun lam v x := by
      rw [reflectedFun_apply]
      exact hv_pos (reflectCoord1 lam x) hxref_up
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hx_lt.le), Real.norm_of_nonneg hvx_pos.le]
    linarith
  have hle2 :
      eLpNorm v (2 * (n : ℝ≥0∞)) (volume.restrict S) ≤
        eLpNorm v (2 * (n : ℝ≥0∞))
          (volume.restrict (upperHalfSpace n \ Metric.closedBall 0 (lam / 2))) :=
    eLpNorm_mono_measure v (Measure.restrict_mono hS_sub_diff le_rfl)
  exact (hle1.trans hle2).trans_lt
    (eLpNorm_anisotropicKelvin_two_mul_dim_lt_top hn hb (half_pos hlam) hu_cont hu_pos)

theorem exists_eLpNorm_anisotropicKelvin_movingHalfSpace_decay [NeZero n]
    (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x) :
    ∃ C_tail > 0, ∀ {lam : ℝ}, 1 ≤ lam →
      eLpNorm (fun y ↦ (anisotropicKelvin b u y) ^ (critExp n b - 1))
        ((n : ℝ≥0∞) / 2)
        (volume.restrict (movingHalfSpace lam)) ≤
      ENNReal.ofReal (C_tail * lam ^ (-1 : ℝ)) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  obtain ⟨_, _, M_1, hM1_pos, hbounds⟩ :=
    exists_anisotropicKelvin_bounds_of_norm_ge b one_pos hu_cont hu_pos
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hInt_32 :
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-(3 * (n : ℝ) / 2)))
        (Metric.closedBall 0 (1 / 2))ᶜ volume :=
    integrableOn_norm_rpow_compl_closedBall hhalf_pos (by linarith)
  let I_tail : ℝ :=
    ∫ y in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))ᶜ,
      ‖y‖ ^ (-(3 * (n : ℝ) / 2))
  have hI_tail_nn : 0 ≤ I_tail :=
    setIntegral_nonneg measurableSet_closedBall.compl fun y _ ↦
      Real.rpow_nonneg (norm_nonneg y) _
  let A_tail : ℝ := (M_1 ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * (I_tail + 1)
  have hA_tail_pos : 0 < A_tail := by positivity
  let C_tail : ℝ := A_tail ^ (2 / (n : ℝ))
  have hC_tail_pos : 0 < C_tail := Real.rpow_pos_of_pos hA_tail_pos _
  refine ⟨C_tail, hC_tail_pos, fun {lam} hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam
  have hS_meas : MeasurableSet (movingHalfSpace (n := n) lam) :=
    measurableSet_movingHalfSpace lam
  have hS_sub_diff1 :
      movingHalfSpace (n := n) lam ⊆
        upperHalfSpace n \ Metric.closedBall 0 (1 / 2) :=
    movingHalfSpace_subset_diff_closedBall (by linarith)
  have hS_sub_compl :
      movingHalfSpace (n := n) lam ⊆
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))ᶜ :=
    fun y hy ↦ (hS_sub_diff1 hy).2
  have hp0 : ((n : ℝ≥0∞) / 2) ≠ 0 := by
    refine ENNReal.div_ne_zero.mpr ⟨?_, by norm_num⟩
    exact Nat.cast_ne_zero.mpr (by omega)
  have hpt : ((n : ℝ≥0∞) / 2) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top n) (by norm_num)
  have htoReal : ((n : ℝ≥0∞) / 2).toReal = (n : ℝ) / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  have hv_cont : ContinuousOn (anisotropicKelvin b u) (upperHalfSpace n) :=
    continuousOn_anisotropicKelvin_upperHalfSpace b hu_cont
  have hφ_cont :
      ContinuousOn (fun y ↦ (anisotropicKelvin b u y) ^ (critExp n b - 1))
        (movingHalfSpace lam) :=
    (hv_cont.mono (movingHalfSpace_subset_upperHalfSpace lam)).rpow_const fun y hy ↦
      Or.inl (anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos
        (movingHalfSpace_subset_upperHalfSpace lam hy)).ne'
  have hφ_int_half :
      IntegrableOn
        (fun y ↦ ((anisotropicKelvin b u y) ^ (critExp n b - 1)) ^ ((n : ℝ) / 2))
        (movingHalfSpace lam) volume :=
    (integrableOn_anisotropicKelvin_rpow_critExp_sub_one_dim_half
      hn hb hhalf_pos hu_cont hu_pos).mono_set hS_sub_diff1
  have hφ_int :
      IntegrableOn
        (fun y ↦ ((anisotropicKelvin b u y) ^ (critExp n b - 1)) ^
          ((n : ℝ≥0∞) / 2).toReal)
        (movingHalfSpace lam) volume := by
    rw [htoReal]
    exact hφ_int_half
  rw [eLpNorm_restrict_eq_ofReal_setIntegral_rpow hS_meas hp0 hpt
    (hφ_cont.aestronglyMeasurable hS_meas)
    (fun y hy ↦ Real.rpow_nonneg
      (anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos
        (movingHalfSpace_subset_upperHalfSpace lam hy)).le _) hφ_int,
    htoReal, one_div_div]
  have hint_le :
      (∫ y in movingHalfSpace (n := n) lam,
        ((anisotropicKelvin b u y) ^ (critExp n b - 1)) ^ ((n : ℝ) / 2)) ≤
      A_tail * lam ^ (-(n : ℝ) / 2) := by
    have hdom_lam :
        IntegrableOn
          (fun y : EuclideanSpace ℝ (Fin n) ↦
            ((M_1 ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * lam ^ (-(n : ℝ) / 2)) *
              ‖y‖ ^ (-(3 * (n : ℝ) / 2)))
          (movingHalfSpace (n := n) lam) volume :=
      (hInt_32.mono_set hS_sub_compl).const_mul _
    have hstep1 :
        (∫ y in movingHalfSpace (n := n) lam,
          ((anisotropicKelvin b u y) ^ (critExp n b - 1)) ^ ((n : ℝ) / 2)) ≤
        ∫ y in movingHalfSpace (n := n) lam,
          ((M_1 ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * lam ^ (-(n : ℝ) / 2)) *
            ‖y‖ ^ (-(3 * (n : ℝ) / 2)) := by
      refine setIntegral_mono_on hφ_int_half hdom_lam hS_meas fun y hy ↦ ?_
      have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy
      have hlam_norm : lam ≤ ‖y‖ := norm_ge_of_mem_movingHalfSpace hy
      have h1_norm : (1 : ℝ) ≤ ‖y‖ := hlam.trans hlam_norm
      have hnorm_pos : 0 < ‖y‖ := lt_of_lt_of_le one_pos h1_norm
      have hvy_pos : 0 < anisotropicKelvin b u y :=
        anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hy_up
      have hle4 := anisotropicKelvin_rpow_critExp_sub_one_le hn hb hM1_pos hvy_pos hnorm_pos
        (hbounds y hy_up h1_norm).2.2
      have hpow_le :
          ((anisotropicKelvin b u y) ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) ≤
            (M_1 ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * ‖y‖ ^ (-2 * (n : ℝ)) := by
        calc
          ((anisotropicKelvin b u y) ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) ≤
              (M_1 ^ (critExp n b - 1) * ‖y‖ ^ (-4 : ℝ)) ^ ((n : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hle4 (by positivity)
          _ = (M_1 ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) *
              (‖y‖ ^ (-4 : ℝ)) ^ ((n : ℝ) / 2) :=
            Real.mul_rpow (by positivity) (by positivity)
          _ = (M_1 ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * ‖y‖ ^ (-2 * (n : ℝ)) := by
            congr 1
            rw [← Real.rpow_mul hnorm_pos.le]
            congr 1
            ring
      have hsplit_norm :
          ‖y‖ ^ (-2 * (n : ℝ)) ≤
            lam ^ (-(n : ℝ) / 2) * ‖y‖ ^ (-(3 * (n : ℝ) / 2)) := by
        have hexp_eq : -2 * (n : ℝ) = -(n : ℝ) / 2 + -(3 * (n : ℝ) / 2) := by ring
        rw [hexp_eq, Real.rpow_add hnorm_pos]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnorm_pos.le _)
        have hneg : -(n : ℝ) / 2 = -((n : ℝ) / 2) := by ring
        rw [hneg, Real.rpow_neg hnorm_pos.le, Real.rpow_neg hlam_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlam_pos _)
          (Real.rpow_le_rpow hlam_pos.le hlam_norm (by positivity))
      calc
        ((anisotropicKelvin b u y) ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) ≤
            (M_1 ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * ‖y‖ ^ (-2 * (n : ℝ)) :=
          hpow_le
        _ ≤ (M_1 ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) *
            (lam ^ (-(n : ℝ) / 2) * ‖y‖ ^ (-(3 * (n : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hsplit_norm (by positivity)
        _ = ((M_1 ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * lam ^ (-(n : ℝ) / 2)) *
            ‖y‖ ^ (-(3 * (n : ℝ) / 2)) := by ring
    have hstep2 :
        (∫ y in movingHalfSpace (n := n) lam, ‖y‖ ^ (-(3 * (n : ℝ) / 2))) ≤ I_tail := by
      refine setIntegral_mono_set hInt_32
        (ae_restrict_of_forall_mem measurableSet_closedBall.compl
          fun y _ ↦ Real.rpow_nonneg (norm_nonneg y) _)
        (Eventually.of_forall hS_sub_compl)
    rw [MeasureTheory.integral_const_mul] at hstep1
    refine hstep1.trans ?_
    calc
      (M_1 ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * lam ^ (-(n : ℝ) / 2) *
          (∫ y in movingHalfSpace (n := n) lam, ‖y‖ ^ (-(3 * (n : ℝ) / 2))) ≤
        (M_1 ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * lam ^ (-(n : ℝ) / 2) *
          (I_tail + 1) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = A_tail * lam ^ (-(n : ℝ) / 2) := by
        dsimp [A_tail]
        ring
  have hRHS_eq :
      (ENNReal.ofReal (A_tail * lam ^ (-(n : ℝ) / 2))) ^ (2 / (n : ℝ)) =
        ENNReal.ofReal (C_tail * lam ^ (-1 : ℝ)) := by
    have h1 := (ENNReal.ofReal_rpow_of_nonneg
      (by positivity : 0 ≤ A_tail * lam ^ (-(n : ℝ) / 2))
      (by positivity : 0 ≤ 2 / (n : ℝ))).symm
    rw [← h1, Real.mul_rpow hA_tail_pos.le (Real.rpow_nonneg hlam_pos.le _),
      ← Real.rpow_mul hlam_pos.le]
    congr 2
    field_simp [hn_pos.ne']
  rw [← hRHS_eq]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_le) (by positivity)

/-! ### Kelvin-Transformed Integral Equation (2.4) and Lemma 2.2 (`\label{lem2}`) -/

private theorem kelvinInversion_eq_inversion :
    kelvinInversion (n := n) =
      EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext x i
  simp [EuclideanGeometry.inversion, dist_zero_right, one_div]

private theorem kelvinInversion_involutive (x : EuclideanSpace ℝ (Fin n)) :
    kelvinInversion (kelvinInversion x) = x := by
  rw [kelvinInversion_eq_inversion]
  exact EuclideanGeometry.inversion_inversion 0 one_ne_zero x

private theorem kelvinInversion_image_upperHalfSpace [NeZero n] :
    kelvinInversion '' upperHalfSpace n = upperHalfSpace n := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact kelvinInversion_mem_upperHalfSpace hx
  · intro hy
    exact ⟨kelvinInversion y, kelvinInversion_mem_upperHalfSpace hy,
      kelvinInversion_involutive y⟩

private theorem injOn_kelvinInversion_upperHalfSpace [NeZero n] :
    InjOn (kelvinInversion (n := n)) (upperHalfSpace n) := by
  intro x _ y _ hxy
  have := congrArg kelvinInversion hxy
  rwa [kelvinInversion_involutive, kelvinInversion_involutive] at this

private theorem abs_det_fderiv_kelvinInversion [NeZero n]
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ upperHalfSpace n) :
    |(fderiv ℝ (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin n)) 1) y).det| =
      ‖y‖ ^ (-2 * (n : ℝ)) := by
  have hy_pos : 0 < ‖y‖ := norm_pos_of_mem_upperHalfSpace hy
  change |LinearMap.det
    (fderiv ℝ (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin n)) 1) y :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| = ‖y‖ ^ (-2 * (n : ℝ))
  rw [EuclideanGeometry.det_fderiv_inversion, finrank_euclideanSpace_fin, dist_zero_right,
    abs_neg, one_div, inv_pow, abs_of_pos (inv_pos.mpr (pow_pos hy_pos (2 * n))),
    ← Real.rpow_natCast ‖y‖ (2 * n), ← Real.rpow_neg hy_pos.le]
  push_cast
  ring_nf

/-- Direct Kelvin-transform change-of-variables computation turning the integral equation (1.1)
or one equation of system (1.2) into the corresponding Kelvin integral equation (2.4) or
(4.1)–(4.2) (lines 204–215 and 709–725). -/
theorem anisotropicKelvin_integral_eq [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    (f : ℝ → ℝ) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < v x)
    (huv : ∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f (v y))
        (upperHalfSpace n) volume ∧
      u x = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * f (v y)) :
    ∀ x ∈ upperHalfSpace n,
      IntegrableOn
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b *
          kelvinSourceTerm b (quotientNonlinearity n b f) (anisotropicKelvin b v) y)
        (upperHalfSpace n) volume ∧
      anisotropicKelvin b u x =
        ∫ y in upperHalfSpace n,
          greenKernelK b x y * y (lastIdx n) ^ b *
            kelvinSourceTerm b (quotientNonlinearity n b f) (anisotropicKelvin b v) y := by
  intro x hx
  have hx_pos : 0 < ‖x‖ := norm_pos_of_mem_upperHalfSpace hx
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hx_inv : kelvinInversion x ∈ upperHalfSpace n := kelvinInversion_mem_upperHalfSpace hx
  obtain ⟨hInt_inv, hu_inv⟩ := huv (kelvinInversion x) hx_inv
  let f' : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun y ↦ fderiv ℝ (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin n)) 1) y
  have hf' : ∀ y ∈ upperHalfSpace n,
      HasFDerivWithinAt (kelvinInversion (n := n)) (f' y) (upperHalfSpace n) y := by
    intro y hy
    have hy_ne : y ≠ 0 := norm_pos_iff.mp (norm_pos_of_mem_upperHalfSpace hy)
    rw [kelvinInversion_eq_inversion]
    exact ((EuclideanGeometry.contDiffAt_inversion (n := 1) hy_ne).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  let G : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ greenKernelK b (kelvinInversion x) z * z (lastIdx n) ^ b * f (v z)
  have hG_img : IntegrableOn G (kelvinInversion '' upperHalfSpace n) volume := by
    rwa [kelvinInversion_image_upperHalfSpace]
  have hG_pull :
      IntegrableOn (fun y ↦ |(f' y).det| • G (kelvinInversion y))
        (upperHalfSpace n) volume :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_upperHalfSpace
      hf' injOn_kelvinInversion_upperHalfSpace G).mp hG_img
  have hInt_eq :
      (∫ z in upperHalfSpace n, G z) =
        ∫ y in upperHalfSpace n, |(f' y).det| • G (kelvinInversion y) := by
    nth_rw 1 [← kelvinInversion_image_upperHalfSpace]
    exact integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_upperHalfSpace
      hf' injOn_kelvinInversion_upperHalfSpace G
  have hpoint :
      ∀ y ∈ upperHalfSpace n,
        ‖x‖ ^ (-((n : ℝ) + b - 2)) * (|(f' y).det| • G (kelvinInversion y)) =
          greenKernelK b x y * y (lastIdx n) ^ b *
            kelvinSourceTerm b (quotientNonlinearity n b f) (anisotropicKelvin b v) y := by
    intro y hy
    have hy_pos : 0 < ‖y‖ := norm_pos_of_mem_upperHalfSpace hy
    have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
    have hyn_pos : 0 < y (lastIdx n) := mem_upperHalfSpace_iff.mp hy
    have hy_inv_cl : kelvinInversion y ∈ closedUpperHalfSpace n :=
      upperHalfSpace_subset_closedUpperHalfSpace (kelvinInversion_mem_upperHalfSpace hy)
    have hvy_pos : 0 < v (kelvinInversion y) := hv_pos (kelvinInversion y) hy_inv_cl
    have hdet : |(f' y).det| = ‖y‖ ^ (-2 * (n : ℝ)) := abs_det_fderiv_kelvinInversion hy
    have hK := greenKernelK_kelvinInversion b hx_ne hy_ne
    have hlast :
        (kelvinInversion y) (lastIdx n) ^ b =
          ‖y‖ ^ (-2 * b) * y (lastIdx n) ^ b := by
      rw [kelvinInversion_apply, PiLp.smul_apply, smul_eq_mul,
        Real.mul_rpow (by positivity) hyn_pos.le,
        Real.inv_rpow (sq_nonneg ‖y‖), ← Real.rpow_natCast ‖y‖ 2,
        ← Real.rpow_mul hy_pos.le, ← Real.rpow_neg hy_pos.le]
      congr 2
      ring
    have hsrc := kelvinSourceTerm_anisotropicKelvin hn hb f v hy_ne hvy_pos
    have hf_eq :
        f (v (kelvinInversion y)) =
          kelvinSourceTerm b (quotientNonlinearity n b f) (anisotropicKelvin b v) y *
            ‖y‖ ^ ((n : ℝ) + b + 2) := by
      rw [hsrc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy_pos _).ne']
    dsimp [G, smul_eq_mul]
    rw [hdet, hK, Real.mul_rpow hx_pos.le hy_pos.le, hlast, hf_eq]
    have hx_cancel :
        ‖x‖ ^ (-((n : ℝ) + b - 2)) * ‖x‖ ^ ((n : ℝ) + b - 2) = 1 := by
      rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero]
    have hy_cancel :
        ‖y‖ ^ (-2 * (n : ℝ)) * ‖y‖ ^ ((n : ℝ) + b - 2) *
          ‖y‖ ^ (-2 * b) * ‖y‖ ^ ((n : ℝ) + b + 2) = 1 := by
      rw [← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]
      have hexp : -2 * (n : ℝ) + ((n : ℝ) + b - 2) + -2 * b + ((n : ℝ) + b + 2) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    calc
      ‖x‖ ^ (-((n : ℝ) + b - 2)) *
          (‖y‖ ^ (-2 * (n : ℝ)) *
            (‖x‖ ^ ((n : ℝ) + b - 2) * ‖y‖ ^ ((n : ℝ) + b - 2) * greenKernelK b x y *
              (‖y‖ ^ (-2 * b) * y (lastIdx n) ^ b) *
              (kelvinSourceTerm b (quotientNonlinearity n b f) (anisotropicKelvin b v) y *
                ‖y‖ ^ ((n : ℝ) + b + 2)))) =
        (‖x‖ ^ (-((n : ℝ) + b - 2)) * ‖x‖ ^ ((n : ℝ) + b - 2)) *
          (‖y‖ ^ (-2 * (n : ℝ)) * ‖y‖ ^ ((n : ℝ) + b - 2) *
            ‖y‖ ^ (-2 * b) * ‖y‖ ^ ((n : ℝ) + b + 2)) *
          (greenKernelK b x y * y (lastIdx n) ^ b *
            kelvinSourceTerm b (quotientNonlinearity n b f) (anisotropicKelvin b v) y) := by
        ring
      _ = greenKernelK b x y * y (lastIdx n) ^ b *
          kelvinSourceTerm b (quotientNonlinearity n b f) (anisotropicKelvin b v) y := by
        rw [hx_cancel, hy_cancel, one_mul, one_mul]
  refine ⟨?_, ?_⟩
  · exact IntegrableOn.congr_fun (hG_pull.const_mul (‖x‖ ^ (-((n : ℝ) + b - 2))))
      (fun y hy ↦ hpoint y hy) measurableSet_upperHalfSpace
  · rw [anisotropicKelvin_apply, ← kelvinInversion_def, hu_inv]
    change ‖x‖ ^ (-((n : ℝ) + b - 2)) * (∫ z in upperHalfSpace n, G z) = _
    rw [hInt_eq, ← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_upperHalfSpace fun y hy ↦ hpoint y hy

/-- If $u$ is a positive solution of the integral equation (1.1), then its Kelvin transform
$v = \text{anisotropicKelvin } b\, u$ satisfies the Kelvin integral equation (2.4)
(lines 204–215). -/
theorem satisfiesKelvinIntegralEq_anisotropicKelvin [NeZero n] (hn : 3 ≤ n) {b : ℝ}
    (hb : 0 < b) {f : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsPositiveIntegralSolution b f u) :
    SatisfiesKelvinIntegralEq b (quotientNonlinearity n b f) (anisotropicKelvin b u) := by
  rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu
  rcases hu with ⟨⟨_, _, hu_eq⟩, hu_pos⟩
  rw [satisfiesKelvinIntegralEq_def]
  exact anisotropicKelvin_integral_eq hn hb f hu_pos hu_eq

theorem movingViolationSet_eq_empty_of_eLpNorm_contraction [NeZero n] (hn : 2 ≤ n) (lam : ℝ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_cont : ContinuousOn v (upperHalfSpace n))
    (hlt_top : eLpNorm (fun x ↦ v x - reflectedFun lam v x) (2 * (n : ℝ≥0∞))
      (volume.restrict (movingViolationSet lam v)) < ⊤)
    {α : ℝ≥0∞} (hα : α ≤ ENNReal.ofReal (1 / 2))
    (hcontr : eLpNorm (fun x ↦ v x - reflectedFun lam v x) (2 * (n : ℝ≥0∞))
        (volume.restrict (movingViolationSet lam v)) ≤
      α * eLpNorm (fun x ↦ v x - reflectedFun lam v x) (2 * (n : ℝ≥0∞))
        (volume.restrict (movingViolationSet lam v))) :
    movingViolationSet lam v = ∅ ∧ ∀ x ∈ movingHalfSpace lam, v x ≤ reflectedFun lam v x := by
  let S := movingViolationSet lam v
  let N := eLpNorm (fun x ↦ v x - reflectedFun lam v x) (2 * (n : ℝ≥0∞)) (volume.restrict S)
  have hα_lt_one : α < 1 := by
    refine hα.trans_lt ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
  have hN_zero : N = 0 := by
    by_contra hN_ne
    have hlt : α * N < N := by
      rw [mul_comm]
      exact (ENNReal.mul_lt_mul_right hN_ne hlt_top.ne hα_lt_one).trans_eq (mul_one N)
    exact not_le_of_gt hlt hcontr
  have hq_ne : (2 * (n : ℝ≥0∞)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hae_zero :
      (fun x ↦ v x - reflectedFun lam v x) =ᵐ[volume.restrict S] 0 :=
    (eLpNorm_eq_zero_iff hq_ne).mp hN_zero
  have hS_meas : MeasurableSet S := measurableSet_movingViolationSet hn lam hv_cont
  have hvol_zero : volume S = 0 := by
    have hfalse : ∀ᵐ x ∂(volume.restrict S), False := by
      filter_upwards [hae_zero, ae_restrict_mem hS_meas] with x hx_eq hx_mem
      have hlt : reflectedFun lam v x < v x := (mem_movingViolationSet_iff.mp hx_mem).2
      have hpos : 0 < v x - reflectedFun lam v x := sub_pos.mpr hlt
      exact hpos.ne' hx_eq
    rw [ae_iff] at hfalse
    simpa [Measure.restrict_apply_univ] using hfalse
  have hS_empty : S = ∅ := movingViolationSet_eq_empty_of_measure_zero hn lam hv_cont hvol_zero
  refine ⟨hS_empty, fun x hx ↦ ?_⟩
  by_contra hnot_le
  rw [not_le] at hnot_le
  have hx_mem : x ∈ S := mem_movingViolationSet_iff.mpr ⟨hx, hnot_le⟩
  rw [hS_empty] at hx_mem
  exact hx_mem

/-- **Lemma 2.2** (`\label{lem2}`, lines 266–335):
Under the assumptions of Theorem 1.1 (`\label{thm0}`), there exists $\lambda_0 > 0$ such that for
all $\lambda \ge \lambda_0$, $v_\lambda(x) \ge v(x)$ for all $x \in \Sigma_\lambda$, where
$v = \text{anisotropicKelvin } b\, u$.

*Source correspondence*: Lemma 2.2 (`\label{lem2}`), lines 266–335 of `arXiv:2107.03902v2`. -/
theorem lemma_2_2_moving_plane_start [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsPositiveIntegralSolution b f u) :
    ∃ lam₀ > 0, ∀ {lam : ℝ}, lam₀ ≤ lam →
      ∀ x ∈ movingHalfSpace lam,
        anisotropicKelvin b u x ≤ reflectedFun lam (anisotropicKelvin b u) x := by
  have hn2 : 2 ≤ n := by omega
  have hv_eq : SatisfiesKelvinIntegralEq b (quotientNonlinearity n b f) (anisotropicKelvin b u) :=
    satisfiesKelvinIntegralEq_anisotropicKelvin hn hb hu
  rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu
  rcases hu with ⟨⟨hu_cont, _, _⟩, hu_pos⟩
  let v := anisotropicKelvin b u
  have hv_cont : ContinuousOn v (upperHalfSpace n) :=
    continuousOn_anisotropicKelvin_upperHalfSpace b hu_cont
  have hv_pos : ∀ x ∈ upperHalfSpace n, 0 < v x :=
    fun x hx ↦ anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hx
  obtain ⟨c_1, hc1_pos, _, _, hbounds⟩ :=
    exists_anisotropicKelvin_bounds_of_norm_ge b one_pos hu_cont hu_pos
  let M_g : ℝ := quotientNonlinearity n b f c_1
  have hMg_nn : 0 ≤ M_g := quotientNonlinearity_nonneg hn hb hf hc1_pos
  obtain ⟨C_MP, hC_MP_pos, hcontr⟩ := exists_movingPlane_hls_contraction (n := n) hn hb
  obtain ⟨C_tail, hC_tail_pos, hdecay⟩ :=
    exists_eLpNorm_anisotropicKelvin_movingHalfSpace_decay hn hb hu_cont hu_pos
  let lam₀ : ℝ := max 1 (2 * (C_MP * M_g * C_tail) + 1)
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨lam₀, hlam₀_pos, fun {lam} hlam ↦ ?_⟩
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam1
  have hlam_large : 2 * (C_MP * M_g * C_tail) ≤ lam := by
    have : 2 * (C_MP * M_g * C_tail) + 1 ≤ lam := (le_max_right _ _).trans hlam
    linarith
  have hMg_bound :
      ∀ y ∈ movingViolationSet lam v,
        quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ M_g := by
    intro y hy
    have hy_half : y ∈ movingHalfSpace lam := movingViolationSet_subset_movingHalfSpace lam v hy
    have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
    have hnorm : 1 ≤ ‖y‖ := hlam1.trans (norm_ge_of_mem_movingHalfSpace hy_half)
    exact quotientNonlinearity_anisotropicKelvin_le_of_le hc1_pos hf (hbounds y hy_up hnorm).1
  have hstep := hcontr hlam_pos hMg_nn hf hv_eq hv_cont hv_pos hMg_bound
  have hle_half :
      eLpNorm (fun y ↦ v y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
        (volume.restrict (movingViolationSet lam v)) ≤
      ENNReal.ofReal (C_tail * lam ^ (-1 : ℝ)) := by
    refine (eLpNorm_mono_measure _
      (Measure.restrict_mono (movingViolationSet_subset_movingHalfSpace lam v) le_rfl)).trans ?_
    exact hdecay hlam1
  have hα_le :
      ENNReal.ofReal (C_MP * M_g) *
        eLpNorm (fun y ↦ v y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
          (volume.restrict (movingViolationSet lam v)) ≤
      ENNReal.ofReal (1 / 2) := by
    calc
      ENNReal.ofReal (C_MP * M_g) *
          eLpNorm (fun y ↦ v y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam v)) ≤
        ENNReal.ofReal (C_MP * M_g) * ENNReal.ofReal (C_tail * lam ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hle_half zero_le
      _ = ENNReal.ofReal (C_MP * M_g * (C_tail * lam ^ (-1 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (1 / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_neg_one]
        have : C_MP * M_g * (C_tail * lam⁻¹) = (C_MP * M_g * C_tail) / lam := by ring
        rw [this, div_le_iff₀ hlam_pos]
        linarith
  have hlt_top :=
    eLpNorm_sub_reflectedFun_movingViolationSet_lt_top hn hb hlam_pos hu_cont hu_pos
  exact (movingViolationSet_eq_empty_of_eLpNorm_contraction hn2 lam hv_cont hlt_top hα_le
    hstep).2

end Papers.arxiv_2107_03902
