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
import Mathlib.Topology.Compactness.Compact

/-!
# Sections 3–4: Case-1 Constancy of the Quotient Nonlinearity and Decay at Infinity

This module formalizes the Case-1 deduction from Sections 3 and 4 (lines 678 and 794) of Yating
Niu, *Liouville type theorem of integral equation with anisotropic structure*
(`arXiv:2107.03902v2`), under standard Lean axioms:

If the Kelvin transform of a positive solution $u$ (or coupled solution pair $(u, v)$) is symmetric
across a hyperplane $x_1 = \lambda$ with $\lambda > 0$, then:
1. $u$ (resp. both $u$ and $v$) decays at infinity as $O(|x|^{-(n+b-2)})$ and is bounded above on
   $\overline{\mathbb{R}^n_+}$.
2. The quotient nonlinearity $g(t) = f(t)/t^{\tilde{\tau}}$ (resp. both quotient nonlinearities) is
   strictly positive and constant on $(0, \sup u]$ (resp. $(0, \sup v]$ and $(0, \sup u]$).
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {n : ℕ}

private theorem kelvinInversion_involutive
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    kelvinInversion (kelvinInversion x) = x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [kelvinInversion_apply, kelvinInversion_apply, norm_smul,
    Real.norm_of_nonneg (by positivity), smul_smul]
  have hscalar : (((‖x‖ ^ 2)⁻¹ * ‖x‖) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ = 1 := by
    field_simp [hpos.ne']
  rw [hscalar, one_smul]

private theorem sym_upperHalfSpace_of_movingHalfSpace [NeZero n] (hn : 2 ≤ n) {lam : ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsym : ∀ x ∈ movingHalfSpace lam, w x = reflectedFun lam w x) :
    ∀ x ∈ upperHalfSpace n, w x = reflectedFun lam w x := by
  intro x hx
  by_cases hle : lam ≤ x 0
  · exact hsym x (mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hx, hle⟩)
  · push Not at hle
    let y := reflectCoord1 lam x
    have hy_up : y ∈ upperHalfSpace n := reflectCoord1_mem_upperHalfSpace hn lam hx
    have hy_ge : lam ≤ y 0 := by
      dsimp [y]
      rw [reflectCoord1_zero]
      linarith
    have hy_half : y ∈ movingHalfSpace lam :=
      mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hy_up, hy_ge⟩
    have hEq := hsym y hy_half
    rw [reflectedFun_apply] at hEq ⊢
    dsimp [y] at hEq
    rw [reflectCoord1_involutive] at hEq
    exact hEq.symm

private theorem decay_and_bddAbove_of_kelvin_sym [NeZero n] (hn : 3 ≤ n) {b lam : ℝ}
    (hb : 0 < b) (hlam : 0 < lam) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hsym : ∀ x ∈ movingHalfSpace lam,
      anisotropicKelvin b u x = reflectedFun lam (anisotropicKelvin b u) x) :
    (∃ C > 0, ∀ x ∈ closedUpperHalfSpace n, 2 / lam < ‖x‖ →
      u x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2))) ∧
    BddAbove (u '' closedUpperHalfSpace n) := by
  have hn2 : 2 ≤ n := by omega
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hexp_pos : (0 : ℝ) < (n : ℝ) + b - 2 := by linarith
  have hsym_up := sym_upperHalfSpace_of_movingHalfSpace hn2 hsym
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  let p₀ : EuclideanSpace ℝ (Fin n) := (2 * lam) • e₀
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall p₀ (lam / 2) ∩ closedUpperHalfSpace n
  have hK_compact : IsCompact K :=
    (isCompact_closedBall p₀ (lam / 2)).inter_right isClosed_closedUpperHalfSpace
  have hK_norm_ge : ∀ y ∈ K, 3 * lam / 2 ≤ ‖y‖ := by
    intro y hy
    have hp₀_norm : ‖p₀‖ = 2 * lam := by
      dsimp [p₀, e₀]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
    have hdist : ‖y - p₀‖ ≤ lam / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy.1
    have htri : ‖p₀‖ ≤ ‖y‖ + ‖y - p₀‖ := by
      simpa [norm_sub_rev] using norm_le_norm_add_norm_sub' p₀ y
    linarith
  have hK_cont_inv : ContinuousOn (kelvinInversion (n := n)) K := by
    have hfun : kelvinInversion (n := n) = fun y ↦ (‖y‖ ^ 2)⁻¹ • y :=
      funext kelvinInversion_apply
    rw [hfun]
    have hc : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2)⁻¹) K :=
      (continuous_norm.continuousOn.pow 2).inv₀ fun y hy ↦
        pow_ne_zero 2 (by linarith [hK_norm_ge y hy])
    exact hc.smul continuousOn_id
  have hK_cont_w : ContinuousOn (anisotropicKelvin b u) K := by
    have hfun : anisotropicKelvin b u =
        fun y ↦ ‖y‖ ^ (-((n : ℝ) + b - 2)) * u (kelvinInversion y) := by
      ext y
      rw [anisotropicKelvin_apply, kelvinInversion_apply]
    rw [hfun]
    refine ContinuousOn.mul ?_ ?_
    · exact continuous_norm.continuousOn.rpow_const fun y hy ↦
        Or.inl (by linarith [hK_norm_ge y hy])
    · exact hu_cont.comp hK_cont_inv fun y hy ↦ kelvinInversion_mem_closedUpperHalfSpace hy.2
  obtain ⟨M, hM⟩ := (hK_compact.image_of_continuousOn hK_cont_w).bddAbove
  let C : ℝ := max 1 M
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hdecay_up : ∀ x ∈ upperHalfSpace n, 2 / lam < ‖x‖ →
      u x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2)) := by
    intro x hx hnorm
    have hx_pos : 0 < ‖x‖ := norm_pos_of_mem_upperHalfSpace hx
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    let y := kelvinInversion x
    have hy_up : y ∈ upperHalfSpace n := kelvinInversion_mem_upperHalfSpace hx
    have hy_norm : ‖y‖ < lam / 2 := by
      dsimp [y]
      rw [norm_kelvinInversion]
      have h1 : (2 / lam)⁻¹ = lam / 2 := by field_simp [hlam.ne']
      rw [← h1]
      exact inv_strictAnti₀ (by positivity) hnorm
    let y' := reflectCoord1 lam y
    have hy'_K : y' ∈ K := by
      refine ⟨?_, upperHalfSpace_subset_closedUpperHalfSpace
        (reflectCoord1_mem_upperHalfSpace hn2 lam hy_up)⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : y' - p₀ = reflectCoord1 0 y := by
        ext i
        by_cases hi : i = 0
        · subst hi
          simp [y', p₀, e₀]
        · simp [y', p₀, e₀, hi]
      have hnorm_ref : ‖reflectCoord1 0 y‖ = ‖y‖ := by
        have h0 : reflectCoord1 0 (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
          ext i
          by_cases hi : i = 0 <;> simp [hi]
        simpa [h0] using norm_reflectCoord1_sub_reflectCoord1 (n := n) 0 y 0
      rw [hsub, hnorm_ref]
      exact hy_norm.le
    have hwy_le : anisotropicKelvin b u y ≤ C := by
      have heq : anisotropicKelvin b u y = anisotropicKelvin b u y' := by
        have h := hsym_up y hy_up
        rw [reflectedFun_apply] at h
        exact h
      rw [heq]
      exact (hM ⟨y', hy'_K, rfl⟩).trans (le_max_right _ _)
    have hux_eq : u x = anisotropicKelvin b u y * ‖x‖ ^ (-((n : ℝ) + b - 2)) := by
      have h1 : anisotropicKelvin b u y * ‖y‖ ^ ((n : ℝ) + b - 2) = u (kelvinInversion y) :=
        anisotropicKelvin_mul_norm_rpow b u (norm_pos_iff.mp (norm_pos_of_mem_upperHalfSpace hy_up))
      rw [show kelvinInversion y = x from kelvinInversion_involutive hx_ne] at h1
      rw [← h1]
      congr 1
      dsimp [y]
      rw [norm_kelvinInversion, Real.inv_rpow hx_pos.le, Real.rpow_neg hx_pos.le]
    rw [hux_eq]
    exact mul_le_mul_of_nonneg_right hwy_le (Real.rpow_nonneg hx_pos.le _)
  have hdecay_cl : ∀ x ∈ closedUpperHalfSpace n, 2 / lam < ‖x‖ →
      u x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2)) := by
    intro x hx hnorm
    let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx n) (1 : ℝ)
    let xseq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x + (1 / ((k : ℝ) + 1)) • eₙ
    have hxseq_tendsto : Tendsto xseq atTop (𝓝 x) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • eₙ) atTop (𝓝 0) := by
        have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const eₙ
        rwa [zero_smul] at ht
      simpa [xseq] using tendsto_const_nhds.add h0
    have hxseq_up : ∀ k, xseq k ∈ upperHalfSpace n := by
      intro k
      rw [mem_upperHalfSpace_iff]
      have hval : xseq k (lastIdx n) = x (lastIdx n) + 1 / ((k : ℝ) + 1) := by simp [xseq, eₙ]
      rw [hval]
      have hxnn : 0 ≤ x (lastIdx n) := mem_closedUpperHalfSpace_iff.mp hx
      positivity
    have hu_tendsto : Tendsto (fun k ↦ u (xseq k)) atTop (𝓝 (u x)) := by
      have hwithin : Tendsto xseq atTop (𝓝[closedUpperHalfSpace n] x) :=
        tendsto_nhdsWithin_iff.mpr ⟨hxseq_tendsto,
          Eventually.of_forall fun k ↦ upperHalfSpace_subset_closedUpperHalfSpace (hxseq_up k)⟩
      exact (hu_cont x hx).tendsto.comp hwithin
    have hnorm_pos : 0 < ‖x‖ := lt_trans (by positivity) hnorm
    have hrhs_tendsto :
        Tendsto (fun k ↦ C * ‖xseq k‖ ^ (-((n : ℝ) + b - 2))) atTop
          (𝓝 (C * ‖x‖ ^ (-((n : ℝ) + b - 2)))) :=
      tendsto_const_nhds.mul
        ((continuousAt_id.rpow_const (Or.inl hnorm_pos.ne')).tendsto.comp
          (continuous_norm.continuousAt.tendsto.comp hxseq_tendsto))
    have hev_norm : ∀ᶠ k in atTop, 2 / lam < ‖xseq k‖ :=
      (continuous_norm.continuousAt.tendsto.comp hxseq_tendsto).eventually (Ioi_mem_nhds hnorm)
    exact le_of_tendsto_of_tendsto hu_tendsto hrhs_tendsto
      (hev_norm.mono fun k hk ↦ hdecay_up (xseq k) (hxseq_up k) hk)
  refine ⟨⟨C, hC_pos, hdecay_cl⟩, ?_⟩
  let R : ℝ := 2 / lam + 1
  have hKball : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩
      closedUpperHalfSpace n) :=
    (isCompact_closedBall 0 R).inter_right isClosed_closedUpperHalfSpace
  obtain ⟨M₁, hM₁⟩ :=
    (hKball.image_of_continuousOn (hu_cont.mono inter_subset_right)).bddAbove
  refine ⟨max M₁ (C * (2 / lam) ^ (-((n : ℝ) + b - 2))), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases hnorm : ‖x‖ ≤ R
  · exact (hM₁ ⟨x, ⟨mem_closedBall_zero_iff.mpr hnorm, hx⟩, rfl⟩).trans (le_max_left _ _)
  · push Not at hnorm
    have hgt : 2 / lam < ‖x‖ := by dsimp [R] at hnorm; linarith
    have hpow : ‖x‖ ^ (-((n : ℝ) + b - 2)) ≤ (2 / lam) ^ (-((n : ℝ) + b - 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hgt.le (by linarith)
    exact ((hdecay_cl x hx hgt).trans
      (mul_le_mul_of_nonneg_left hpow hC_pos.le)).trans (le_max_right _ _)

private theorem const_on_Ioc_sSup_of_sym_eq [NeZero n] (hn : 3 ≤ n) {b lam : ℝ}
    (hb : 0 < b) (hlam : 0 < lam) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : ContinuousOn v (closedUpperHalfSpace n))
    (hv_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < v x)
    (hv_bdd : BddAbove (v '' closedUpperHalfSpace n))
    (hsym : ∀ x ∈ movingHalfSpace lam,
      anisotropicKelvin b v x = reflectedFun lam (anisotropicKelvin b v) x)
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Ioi 0)) (hh_anti : AntitoneOn h (Ioi 0))
    (hh_eq : ∀ y ∈ upperHalfSpace n, lam < y 0 →
      h (anisotropicKelvin b v y * ‖y‖ ^ ((n : ℝ) + b - 2)) =
        h (anisotropicKelvin b v y * ‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2))) :
    ∃ cBar, ∀ t ∈ Ioc 0 (sSup (v '' closedUpperHalfSpace n)), h t = cBar := by
  have hn2 : 2 ≤ n := by omega
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hexp_pos : (0 : ℝ) < (n : ℝ) + b - 2 := by linarith
  have hsym_up := sym_upperHalfSpace_of_movingHalfSpace hn2 hsym
  let z := anisotropicKelvin b v
  let U : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ z y * ‖y‖ ^ ((n : ℝ) + b - 2)
  let W : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ z y * ‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2)
  have hz_cont : ContinuousOn z (upperHalfSpace n) :=
    continuousOn_anisotropicKelvin_upperHalfSpace b hv_cont
  have hz_pos : ∀ y ∈ upperHalfSpace n, 0 < z y :=
    fun y hy ↦ anisotropicKelvin_pos_of_mem_upperHalfSpace b hv_pos hy
  have hU_eq : ∀ y ∈ upperHalfSpace n, U y = v (kelvinInversion y) := fun y hy ↦
    anisotropicKelvin_mul_norm_rpow b v (norm_pos_iff.mp (norm_pos_of_mem_upperHalfSpace hy))
  have hU_cont : ContinuousOn U (upperHalfSpace n) :=
    hz_cont.mul (continuous_norm.continuousOn.rpow_const fun y hy ↦
      Or.inl (norm_pos_of_mem_upperHalfSpace hy).ne')
  have hW_cont : ContinuousOn W (upperHalfSpace n) :=
    hz_cont.mul ((continuous_norm.comp (continuous_reflectCoord1 lam)).continuousOn.rpow_const
      fun y hy ↦ Or.inl (norm_pos_of_mem_upperHalfSpace
        (reflectCoord1_mem_upperHalfSpace hn2 lam hy)).ne')
  have hW_pos : ∀ y ∈ upperHalfSpace n, 0 < W y := fun y hy ↦
    mul_pos (hz_pos y hy) (Real.rpow_pos_of_pos
      (norm_pos_of_mem_upperHalfSpace (reflectCoord1_mem_upperHalfSpace hn2 lam hy)) _)
  have hW_lt_U : ∀ y ∈ upperHalfSpace n, lam < y 0 → W y < U y := by
    intro y hy hy0
    dsimp [W, U]
    have hnorm_lt : ‖reflectCoord1 lam y‖ < ‖y‖ := norm_reflectCoord1_lt_norm hlam hy0
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (norm_nonneg _) hnorm_lt hexp_pos) (hz_pos y hy)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx n) (1 : ℝ)
  let p₀ : EuclideanSpace ℝ (Fin n) := (2 * lam) • e₀
  let yseq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ p₀ + (1 / ((k : ℝ) + 1)) • eₙ
  have hyseq_up : ∀ k, yseq k ∈ upperHalfSpace n := by
    intro k
    rw [mem_upperHalfSpace_iff]
    have hval : yseq k (lastIdx n) = 1 / ((k : ℝ) + 1) := by
      simp [yseq, p₀, e₀, eₙ, (zero_ne_lastIdx hn2).symm]
    rw [hval]
    positivity
  have hyseq_gt : ∀ k, lam < yseq k 0 := by
    intro k
    have hval : yseq k 0 = 2 * lam := by
      simp [yseq, p₀, e₀, eₙ, zero_ne_lastIdx hn2]
    linarith
  have hyseq_tendsto : Tendsto yseq atTop (𝓝 p₀) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • eₙ) atTop (𝓝 0) := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const eₙ
      rwa [zero_smul] at ht
    simpa [yseq] using tendsto_const_nhds.add h0
  have hp₀_norm : ‖p₀‖ = 2 * lam := by
    dsimp [p₀, e₀]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
  have hp₀_cl : p₀ ∈ closedUpperHalfSpace n := by
    rw [mem_closedUpperHalfSpace_iff]
    simp [p₀, e₀, (zero_ne_lastIdx hn2).symm]
  have hinv_p₀_cl : kelvinInversion p₀ ∈ closedUpperHalfSpace n :=
    kelvinInversion_mem_closedUpperHalfSpace hp₀_cl
  let U₀ : ℝ := v (kelvinInversion p₀)
  have hU₀_pos : 0 < U₀ := hv_pos _ hinv_p₀_cl
  have hinv_tendsto :
      Tendsto (fun k ↦ kelvinInversion (yseq k)) atTop (𝓝 (kelvinInversion p₀)) := by
    have hcont_at : ContinuousAt (kelvinInversion (n := n)) p₀ := by
      have hfun : kelvinInversion (n := n) = fun y ↦ (‖y‖ ^ 2)⁻¹ • y :=
        funext kelvinInversion_apply
      rw [hfun]
      exact ((continuous_norm.continuousAt.pow 2).inv₀
        (pow_ne_zero 2 (by dsimp only; rw [hp₀_norm]; positivity))).smul continuousAt_id
    exact hcont_at.tendsto.comp hyseq_tendsto
  have hU_tendsto : Tendsto (fun k ↦ U (yseq k)) atTop (𝓝 U₀) := by
    have hwithin : Tendsto (fun k ↦ kelvinInversion (yseq k)) atTop
        (𝓝[closedUpperHalfSpace n] (kelvinInversion p₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hinv_tendsto, Eventually.of_forall fun k ↦
        upperHalfSpace_subset_closedUpperHalfSpace
          (kelvinInversion_mem_upperHalfSpace (hyseq_up k))⟩
    exact ((hv_cont _ hinv_p₀_cl).tendsto.comp hwithin).congr fun k ↦ (hU_eq _ (hyseq_up k)).symm
  have hz_tendsto : Tendsto (fun k ↦ z (yseq k)) atTop (𝓝 (‖p₀‖ ^ (-((n : ℝ) + b - 2)) * U₀)) := by
    have hnorm_t : Tendsto (fun k ↦ ‖yseq k‖ ^ (-((n : ℝ) + b - 2))) atTop
        (𝓝 (‖p₀‖ ^ (-((n : ℝ) + b - 2)))) :=
      (continuousAt_id.rpow_const
        (Or.inl (show ‖p₀‖ ≠ 0 by rw [hp₀_norm]; positivity))).tendsto.comp
        (continuous_norm.continuousAt.tendsto.comp hyseq_tendsto)
    refine (hnorm_t.mul hU_tendsto).congr fun k ↦ ?_
    dsimp [z]
    rw [anisotropicKelvin_apply, ← kelvinInversion_def, hU_eq _ (hyseq_up k)]
  have hW_tendsto : Tendsto (fun k ↦ W (yseq k)) atTop (𝓝 0) := by
    have href_eq : ∀ k, reflectCoord1 lam (yseq k) = (1 / ((k : ℝ) + 1)) • eₙ := by
      intro k
      ext i
      by_cases hi : i = 0
      · subst hi
        simp [yseq, p₀, e₀, eₙ, zero_ne_lastIdx hn2]
      · simp [yseq, p₀, e₀, eₙ, hi]
    have hnorm_ref : ∀ k, ‖reflectCoord1 lam (yseq k)‖ = 1 / ((k : ℝ) + 1) := by
      intro k
      rw [href_eq k, norm_smul, Real.norm_of_nonneg (by positivity),
        PiLp.norm_single, norm_one, mul_one]
    have hpow_t :
        Tendsto (fun k ↦ ‖reflectCoord1 lam (yseq k)‖ ^ ((n : ℝ) + b - 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ ((n : ℝ) + b - 2)) atTop (𝓝 0) := by
        have ht := (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using ht
      exact h1.congr fun k ↦ by rw [hnorm_ref k]
    simpa [W] using hz_tendsto.mul hpow_t
  let cBar : ℝ := h (U₀ / 2)
  have hconst_init : ∀ t ∈ Ioc 0 (U₀ / 2), h t = cBar := by
    intro t ht
    have hev1 : ∀ᶠ k in atTop, W (yseq k) < t := hW_tendsto.eventually (Iio_mem_nhds ht.1)
    have hev2 : ∀ᶠ k in atTop, U₀ / 2 < U (yseq k) :=
      hU_tendsto.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    have hWk_pos : 0 < W (yseq k) := hW_pos _ (hyseq_up k)
    have hUk_pos : 0 < U (yseq k) := lt_trans (half_pos hU₀_pos) hk2
    have h1 : h (U (yseq k)) ≤ h (U₀ / 2) := hh_anti (half_pos hU₀_pos) hUk_pos hk2.le
    have h2 : h (U₀ / 2) ≤ h t := hh_anti ht.1 (half_pos hU₀_pos) ht.2
    have h3 : h t ≤ h (W (yseq k)) := hh_anti hWk_pos ht.1 hk1.le
    have hEq := hh_eq (yseq k) (hyseq_up k) (hyseq_gt k)
    linarith
  refine ⟨cBar, ?_⟩
  let S : Set ℝ := {t : ℝ | 0 < t ∧ ∀ s ∈ Ioc 0 t, h s = cBar}
  have hS_ne : S.Nonempty := ⟨U₀ / 2, half_pos hU₀_pos, hconst_init⟩
  by_cases hS_bdd : BddAbove S
  · let T : ℝ := sSup S
    let M : ℝ := sSup (v '' closedUpperHalfSpace n)
    have hT_ge : U₀ / 2 ≤ T := le_csSup hS_bdd ⟨half_pos hU₀_pos, hconst_init⟩
    have hT_pos : 0 < T := lt_of_lt_of_le (half_pos hU₀_pos) hT_ge
    have hIoo_const : ∀ s ∈ Ioo 0 T, h s = cBar := by
      intro s hs
      obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hS_ne hs.2
      exact htS.2 s ⟨hs.1, hst.le⟩
    have hM_pos : 0 < M := by
      have h0_cl : (0 : EuclideanSpace ℝ (Fin n)) ∈ closedUpperHalfSpace n := by
        rw [mem_closedUpperHalfSpace_iff]
        simp
      exact lt_of_lt_of_le (hv_pos 0 h0_cl) (le_csSup hv_bdd ⟨0, h0_cl, rfl⟩)
    have hno_bridge : ∀ y ∈ upperHalfSpace n, lam < y 0 → W y < T → T < U y → False := by
      intro y hy hy0 hWT hTU
      have hWy_pos : 0 < W y := hW_pos y hy
      have hUy_pos : 0 < U y := lt_trans hT_pos hTU
      have hW_val : h (W y) = cBar := hIoo_const (W y) ⟨hWy_pos, hWT⟩
      have hU_val : h (U y) = cBar := (hh_eq y hy hy0).trans hW_val
      have hUy_S : U y ∈ S := by
        refine ⟨hUy_pos, fun s hs ↦ ?_⟩
        by_cases hsT : s < T
        · exact hIoo_const s ⟨hs.1, hsT⟩
        · push Not at hsT
          have h1 : h (U y) ≤ h s := hh_anti hs.1 hUy_pos hs.2
          have h2 : h s ≤ h (W y) := hh_anti hWy_pos hs.1 (lt_of_lt_of_le hWT hsT).le
          linarith
      have hle : U y ≤ T := le_csSup hS_bdd hUy_S
      linarith
    have hM_le_T : M ≤ T := by
      by_contra hTM
      push Not at hTM
      have hv_ne : (v '' closedUpperHalfSpace n).Nonempty :=
        ⟨v 0, 0, by rw [mem_closedUpperHalfSpace_iff]; simp, rfl⟩
      obtain ⟨_, ⟨x₁, hx₁_cl, rfl⟩, hTx₁⟩ := exists_lt_of_lt_csSup hv_ne hTM
      have hex_x₂ : ∃ x₂ ∈ upperHalfSpace n, T < v x₂ := by
        let xseq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x₁ + (1 / ((k : ℝ) + 1)) • eₙ
        have hxseq_up : ∀ k, xseq k ∈ upperHalfSpace n := by
          intro k
          rw [mem_upperHalfSpace_iff]
          have hval : xseq k (lastIdx n) = x₁ (lastIdx n) + 1 / ((k : ℝ) + 1) := by
            simp [xseq, eₙ]
          rw [hval]
          have : 0 ≤ x₁ (lastIdx n) := mem_closedUpperHalfSpace_iff.mp hx₁_cl
          positivity
        have hxseq_t : Tendsto xseq atTop (𝓝 x₁) := by
          have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • eₙ) atTop (𝓝 0) := by
            have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const eₙ
            rwa [zero_smul] at ht
          simpa [xseq] using tendsto_const_nhds.add h0
        have hv_t : Tendsto (fun k ↦ v (xseq k)) atTop (𝓝 (v x₁)) :=
          (hv_cont x₁ hx₁_cl).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hxseq_t, Eventually.of_forall fun k ↦
              upperHalfSpace_subset_closedUpperHalfSpace (hxseq_up k)⟩)
        obtain ⟨k, hk⟩ := (hv_t.eventually (Ioi_mem_nhds hTx₁)).exists
        exact ⟨xseq k, hxseq_up k, hk⟩
      obtain ⟨x₂, hx₂_up, hTx₂⟩ := hex_x₂
      let y₂ := kelvinInversion x₂
      have hy₂_up : y₂ ∈ upperHalfSpace n := kelvinInversion_mem_upperHalfSpace hx₂_up
      have hUy₂ : U y₂ = v x₂ := by
        rw [hU_eq y₂ hy₂_up]
        dsimp [y₂]
        rw [kelvinInversion_involutive (norm_pos_iff.mp (norm_pos_of_mem_upperHalfSpace hx₂_up))]
      have hex_yA : ∃ yA ∈ upperHalfSpace n, lam < yA 0 ∧ T < U yA := by
        rcases lt_trichotomy lam (y₂ 0) with hlt | heq | hgt
        · exact ⟨y₂, hy₂_up, hlt, hUy₂ ▸ hTx₂⟩
        · let yseq' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ y₂ + (1 / ((k : ℝ) + 1)) • e₀
          have hy'_up : ∀ k, yseq' k ∈ upperHalfSpace n := by
            intro k
            rw [mem_upperHalfSpace_iff]
            simpa [yseq', e₀, (zero_ne_lastIdx hn2).symm] using mem_upperHalfSpace_iff.mp hy₂_up
          have hy'_gt : ∀ k, lam < yseq' k 0 := by
            intro k
            have hval : yseq' k 0 = lam + 1 / ((k : ℝ) + 1) := by simp [yseq', e₀, ← heq]
            rw [hval]
            linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
          have hy'_t : Tendsto yseq' atTop (𝓝 y₂) := by
            have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • e₀) atTop (𝓝 0) := by
              have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e₀
              rwa [zero_smul] at ht
            simpa [yseq'] using tendsto_const_nhds.add h0
          have hU'_t : Tendsto (fun k ↦ U (yseq' k)) atTop (𝓝 (U y₂)) :=
            (hU_cont.continuousAt (isOpen_upperHalfSpace.mem_nhds hy₂_up)).tendsto.comp hy'_t
          obtain ⟨k, hk⟩ := (hU'_t.eventually (Ioi_mem_nhds (hUy₂ ▸ hTx₂))).exists
          exact ⟨yseq' k, hy'_up k, hy'_gt k, hk⟩
        · let y₃ := reflectCoord1 lam y₂
          have hy₃_up : y₃ ∈ upperHalfSpace n := reflectCoord1_mem_upperHalfSpace hn2 lam hy₂_up
          have hy₃_gt : lam < y₃ 0 := by
            dsimp [y₃]
            rw [reflectCoord1_zero]
            linarith
          have hWy₃ : W y₃ = U y₂ := by
            dsimp [W, U, y₃]
            have hsym_y₂ : z (reflectCoord1 lam y₂) = z y₂ := by
              have h := (hsym_up y₂ hy₂_up).symm
              rw [reflectedFun_apply] at h
              exact h
            rw [hsym_y₂, reflectCoord1_involutive]
          exact ⟨y₃, hy₃_up, hy₃_gt, lt_trans (hUy₂ ▸ hTx₂) (hWy₃ ▸ hW_lt_U y₃ hy₃_up hy₃_gt)⟩
      obtain ⟨yA, hyA_up, hyA_gt, hUyA⟩ := hex_yA
      by_cases hall : ∀ y ∈ upperHalfSpace n, lam < y 0 → T < U y
      · obtain ⟨k, hk⟩ := (hW_tendsto.eventually (Iio_mem_nhds hT_pos)).exists
        exact hno_bridge (yseq k) (hyseq_up k) (hyseq_gt k) hk
          (hall (yseq k) (hyseq_up k) (hyseq_gt k))
      · push Not at hall
        obtain ⟨y₁, hy₁_up, hy₁_gt, hUy₁⟩ := hall
        let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • y₁ + t • yA
        have hγ_cont : Continuous γ :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ upperHalfSpace n ∧ lam < γ t 0 := by
          intro t ht
          have h1 : 0 < γ t (lastIdx n) := by
            simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have ha := mem_upperHalfSpace_iff.mp hy₁_up
            have hb' := mem_upperHalfSpace_iff.mp hyA_up
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · nlinarith
            · nlinarith [ht.2]
          have h2 : lam < γ t 0 := by
            simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · nlinarith
            · nlinarith [ht.2]
          exact ⟨mem_upperHalfSpace_iff.mpr h1, h2⟩
        let φ : ℝ → ℝ := fun t ↦ U (γ t)
        have hφ_cont : ContinuousOn φ (Icc 0 1) :=
          hU_cont.comp hγ_cont.continuousOn fun t ht ↦ (hγ_mem t ht).1
        let J : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | φ t ≤ T}
        have hJ_ne : J.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [φ, γ] using hUy₁⟩
        have hJ_bdd : BddAbove J := ⟨1, fun _ ht ↦ ht.1.2⟩
        let t₀ : ℝ := sSup J
        have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 :=
          ⟨le_csSup hJ_bdd ⟨⟨le_rfl, zero_le_one⟩, by simpa [φ, γ] using hUy₁⟩,
            csSup_le hJ_ne fun _ ht ↦ ht.1.2⟩
        have hJ_closed : IsClosed J :=
          hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have ht₀_J : t₀ ∈ J := hJ_closed.csSup_mem hJ_ne hJ_bdd
        have ht₀_lt : t₀ < 1 := by
          refine lt_of_le_of_ne ht₀_mem.2 ?_
          intro hEq
          have hle1 : φ 1 ≤ T := hEq ▸ ht₀_J.2
          have hφ1 : φ 1 = U yA := by simp [φ, γ]
          linarith
        have hgt_after : ∀ t ∈ Ioc t₀ 1, T < φ t := by
          intro t ht
          by_contra hle
          push Not at hle
          have htJ : t ∈ J := ⟨⟨le_trans ht₀_mem.1 ht.1.le, ht.2⟩, hle⟩
          exact not_le_of_gt ht.1 (le_csSup hJ_bdd htJ)
        have hle_nhds : 𝓝[>] t₀ ≤ 𝓝[Icc (0 : ℝ) 1] t₀ :=
          le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
            (Filter.mem_of_superset (Ioc_mem_nhdsGT ht₀_lt) fun t ht ↦
              ⟨le_trans ht₀_mem.1 ht.1.le, ht.2⟩))
        have hφt₀_ge : T ≤ φ t₀ := by
          have hcont_t₀ : ContinuousWithinAt φ (Icc 0 1) t₀ := hφ_cont t₀ ht₀_mem
          have htend : Tendsto φ (𝓝[>] t₀) (𝓝 (φ t₀)) := hcont_t₀.tendsto.mono_left hle_nhds
          exact ge_of_tendsto htend
            (Filter.mem_of_superset (Ioc_mem_nhdsGT ht₀_lt) fun t ht ↦ (hgt_after t ht).le)
        have hφt₀_eq : U (γ t₀) = T := le_antisymm ht₀_J.2 hφt₀_ge
        have hWt₀_lt : W (γ t₀) < T :=
          hφt₀_eq ▸ hW_lt_U (γ t₀) (hγ_mem t₀ ht₀_mem).1 (hγ_mem t₀ ht₀_mem).2
        have hWγ_cont : ContinuousWithinAt (fun t ↦ W (γ t)) (Icc 0 1) t₀ :=
          (hW_cont.comp hγ_cont.continuousOn fun t ht ↦ (hγ_mem t ht).1) t₀ ht₀_mem
        have hWγ_tend : Tendsto (fun t ↦ W (γ t)) (𝓝[>] t₀) (𝓝 (W (γ t₀))) :=
          hWγ_cont.tendsto.mono_left hle_nhds
        have hev : ∀ᶠ t in 𝓝[>] t₀, t ∈ Ioc t₀ 1 ∧ W (γ t) < T :=
          Filter.Eventually.and (Ioc_mem_nhdsGT ht₀_lt)
            (hWγ_tend.eventually (Iio_mem_nhds hWt₀_lt))
        obtain ⟨t, ht_ioc, hWt_lt⟩ := hev.exists
        have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht₀_mem.1 ht_ioc.1.le, ht_ioc.2⟩
        exact hno_bridge (γ t) (hγ_mem t ht_icc).1 (hγ_mem t ht_icc).2 hWt_lt (hgt_after t ht_ioc)
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · have hcont_M : ContinuousAt h M := hh_cont.continuousAt (isOpen_Ioi.mem_nhds hM_pos)
      have htend : Tendsto h (𝓝[<] M) (𝓝 (h M)) :=
        hcont_M.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ s in 𝓝[<] M, h s = cBar :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT hM_pos) fun s hs ↦
          hIoo_const s ⟨hs.1, lt_of_lt_of_le hs.2 hM_le_T⟩
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    · exact hIoo_const t ⟨ht.1, lt_of_lt_of_le ht_lt hM_le_T⟩
  · intro t ht
    rw [not_bddAbove_iff] at hS_bdd
    obtain ⟨t', ht'S, htt'⟩ := hS_bdd t
    exact ht'S.2 t ⟨ht.1, htt'.le⟩

private theorem quotientNonlinearity_eq_of_component_sym [NeZero n] (hn : 3 ≤ n) {b lam : ℝ}
    (hb : 0 < b) (hlam : 0 < lam) {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    {w z : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ∀ x ∈ upperHalfSpace n,
      IntegrableOn
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b *
          kelvinSourceTerm b (quotientNonlinearity n b f) z y)
        (upperHalfSpace n) volume ∧
      w x = ∫ y in upperHalfSpace n,
        greenKernelK b x y * y (lastIdx n) ^ b *
          kelvinSourceTerm b (quotientNonlinearity n b f) z y)
    (hz_cont : ContinuousOn z (upperHalfSpace n))
    (hz_pos : ∀ y ∈ upperHalfSpace n, 0 < z y)
    (hw_sym : ∀ x ∈ movingHalfSpace lam, w x = reflectedFun lam w x)
    (hz_sym : ∀ x ∈ movingHalfSpace lam, z x = reflectedFun lam z x) :
    ∀ y ∈ upperHalfSpace n, lam < y 0 →
      quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) =
        quotientNonlinearity n b f (z y * ‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2)) := by
  have hn2 : 2 ≤ n := by omega
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hexp_pos : (0 : ℝ) < (n : ℝ) + b - 2 := by linarith
  let h := quotientNonlinearity n b f
  have hh_anti : AntitoneOn h (Ioi 0) := (isAdmissibleNonlinearity_iff n b f).mp hf |>.2.2
  have hh_cont : ContinuousOn h (Ioi 0) := by
    have hf_cont : ContinuousOn f (Ioi 0) :=
      ((isAdmissibleNonlinearity_iff n b f).mp hf).1.mono Ioi_subset_Ici_self
    have hfun : h = fun t ↦ f t / t ^ critExp n b := funext (quotientNonlinearity_apply n b f)
    rw [hfun]
    exact hf_cont.div (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne')
      fun _ ht ↦ (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _).ne'
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx n) (1 : ℝ)
  let x : EuclideanSpace ℝ (Fin n) := (lam + 1) • e₀ + eₙ
  have hx_up : x ∈ upperHalfSpace n := by
    rw [mem_upperHalfSpace_iff]
    simp [x, e₀, eₙ, (zero_ne_lastIdx hn2).symm]
  have hx0 : lam < x 0 := by
    simp [x, e₀, eₙ, zero_ne_lastIdx hn2]
  have hx_half : x ∈ movingHalfSpace lam :=
    mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hx_up, hx0.le⟩
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) * y (lastIdx n) ^ b *
      (kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y))
  have hΦ_int : IntegrableOn Φ (movingHalfSpace lam) volume :=
    integrableOn_movingHalfSpace_component_reflection_diff hn2 b lam h w z hw hx_up
  have hΦ_zero : ∫ y in movingHalfSpace lam, (-Φ y) = 0 := by
    have hEq := component_reflection_identity hn b lam h w z hw hx_up
    rw [hw_sym x hx_half, sub_self] at hEq
    rw [integral_neg]
    linarith
  have hsrc_eq : ∀ y ∈ movingHalfSpace lam,
      kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y) =
        (h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) -
          h (z y * ‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2))) * (z y) ^ critExp n b := by
    intro y hy
    have hz_eq : z (reflectCoord1 lam y) = z y := by
      simpa [reflectedFun_apply] using (hz_sym y hy).symm
    rw [kelvinSourceTerm_apply, kelvinSourceTerm_apply, hz_eq]
    ring
  have harg_le : ∀ y ∈ movingHalfSpace lam,
      h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ h (z y * ‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2)) := by
    intro y hy
    have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy
    have hzy : 0 < z y := hz_pos y hy_up
    have href_pos : 0 < ‖reflectCoord1 lam y‖ :=
      norm_pos_of_mem_upperHalfSpace (reflectCoord1_mem_upperHalfSpace hn2 lam hy_up)
    have hle_norm : ‖reflectCoord1 lam y‖ ≤ ‖y‖ := norm_reflectCoord1_le_norm hlam.le hy
    exact hh_anti (mul_pos hzy (Real.rpow_pos_of_pos href_pos _))
      (mul_pos hzy (Real.rpow_pos_of_pos (norm_pos_of_mem_upperHalfSpace hy_up) _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hle_norm hexp_pos.le) hzy.le)
  have hnn : 0 ≤ᵐ[volume.restrict (movingHalfSpace lam)] (fun y ↦ -Φ y) := by
    have hae_ne : ∀ᵐ y ∂volume, y ≠ x := compl_mem_ae_iff.mpr (measure_singleton x)
    filter_upwards [ae_restrict_of_ae hae_ne,
      ae_restrict_mem (measurableSet_movingHalfSpace lam)] with y hyx hy_half
    have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
    have hK_nn : 0 ≤ greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y :=
      sub_nonneg.mpr (greenKernelK_reflectCoord1_le hn hb hx_half hy_half hyx.symm)
    have hyn_nn : 0 ≤ y (lastIdx n) ^ b :=
      Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy_up).le b
    have hsrc_np : kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y) ≤ 0 := by
      rw [hsrc_eq y hy_half]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (harg_le y hy_half))
        (Real.rpow_nonneg (hz_pos y hy_up).le _)
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK_nn hyn_nn) hsrc_np)
  intro y₀ hy₀_up hy₀_gt
  have hy₀_half : y₀ ∈ movingHalfSpace lam :=
    mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hy₀_up, hy₀_gt.le⟩
  refine le_antisymm (harg_le y₀ hy₀_half) ?_
  by_contra hlt
  push Not at hlt
  let D : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    h (z y * ‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2)) - h (z y * ‖y‖ ^ ((n : ℝ) + b - 2))
  have hD_cont : ContinuousOn D (upperHalfSpace n) := by
    have h1 : ContinuousOn (fun y ↦ z y * ‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2))
        (upperHalfSpace n) :=
      hz_cont.mul ((continuous_norm.comp (continuous_reflectCoord1 lam)).continuousOn.rpow_const
        fun y hy ↦ Or.inl (norm_pos_of_mem_upperHalfSpace
          (reflectCoord1_mem_upperHalfSpace hn2 lam hy)).ne')
    have h2 : ContinuousOn (fun y ↦ z y * ‖y‖ ^ ((n : ℝ) + b - 2)) (upperHalfSpace n) :=
      hz_cont.mul (continuous_norm.continuousOn.rpow_const fun y hy ↦
        Or.inl (norm_pos_of_mem_upperHalfSpace hy).ne')
    exact (hh_cont.comp h1 fun y hy ↦ mul_pos (hz_pos y hy) (Real.rpow_pos_of_pos
      (norm_pos_of_mem_upperHalfSpace (reflectCoord1_mem_upperHalfSpace hn2 lam hy)) _)).sub
      (hh_cont.comp h2 fun y hy ↦ mul_pos (hz_pos y hy)
        (Real.rpow_pos_of_pos (norm_pos_of_mem_upperHalfSpace hy) _))
  let O : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ upperHalfSpace n | lam < y 0 ∧ 0 < D y}
  have hO_open : IsOpen O := by
    have h1 : IsOpen {y : EuclideanSpace ℝ (Fin n) | lam < y 0} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    have h2 : IsOpen (upperHalfSpace n ∩ D ⁻¹' Ioi 0) :=
      hD_cont.isOpen_inter_preimage isOpen_upperHalfSpace isOpen_Ioi
    convert h1.inter h2 using 1
    ext y
    simp only [O, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi]
    tauto
  have hO_pos : 0 < volume O :=
    hO_open.measure_pos volume ⟨y₀, hy₀_up, hy₀_gt, sub_pos.mpr hlt⟩
  have hO_sub_half : O \ {x} ⊆ movingHalfSpace lam := fun y hy ↦
    mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hy.1.1, hy.1.2.1.le⟩
  have hO_sub_supp : O \ {x} ⊆ Function.support (fun y ↦ -Φ y) := by
    intro y hy
    have hy_half : y ∈ movingHalfSpace lam := hO_sub_half hy
    have hK_pos : 0 < greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y :=
      sub_pos.mpr (greenKernelK_reflectCoord1_lt hn hb hx_half hy_half hx0 hy.1.2.1
        (Ne.symm hy.2))
    have hyn_pos : 0 < y (lastIdx n) ^ b :=
      Real.rpow_pos_of_pos (mem_upperHalfSpace_iff.mp hy.1.1) b
    have hsrc_lt : kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y) < 0 := by
      rw [hsrc_eq y hy_half]
      have hDpos : 0 < D y := hy.1.2.2
      exact mul_neg_of_neg_of_pos (by dsimp [D] at hDpos; linarith)
        (Real.rpow_pos_of_pos (hz_pos y hy.1.1) _)
    have hneg_pos : 0 < -Φ y := by
      have : Φ y < 0 := mul_neg_of_pos_of_neg (mul_pos hK_pos hyn_pos) hsrc_lt
      linarith
    exact hneg_pos.ne'
  have hsupp_pos :
      0 < (volume.restrict (movingHalfSpace lam)) (Function.support (fun y ↦ -Φ y)) := by
    have hvol : volume (O \ {x}) = volume O := measure_sdiff_null (measure_singleton x)
    calc
      (0 : ℝ≥0∞) < volume O := hO_pos
      _ = volume (O \ {x}) := hvol.symm
      _ = (volume.restrict (movingHalfSpace lam)) (O \ {x}) := by
        rw [Measure.restrict_apply (hO_open.sdiff isClosed_singleton).measurableSet,
          inter_eq_left.mpr hO_sub_half]
      _ ≤ (volume.restrict (movingHalfSpace lam)) (Function.support (fun y ↦ -Φ y)) :=
        measure_mono hO_sub_supp
  have hint_pos : 0 < ∫ y in movingHalfSpace lam, (-Φ y) :=
    (integral_pos_iff_support_of_nonneg_ae hnn hΦ_int.neg).mpr hsupp_pos
  linarith

/-- **Case-1 Constancy and Decay for the Coupled System**:
If the Kelvin transforms of a positive solution pair $(u, v)$ are symmetric across $x_1 = \lambda$
for some $\lambda > 0$, then both $u$ and $v$ decay as $O(|x|^{-(n+b-2)})$, are bounded above on
$\overline{\mathbb{R}^n_+}$, and the quotient nonlinearities $h = f(t)/t^{\tilde{\tau}}$ and
$k = g(t)/t^{\tilde{\tau}}$ are strictly positive constants $c_1, c_2 > 0$ on $(0, \sup v]$ and
$(0, \sup u]$, respectively. -/
theorem system_quotientNonlinearity_const_and_decay_of_critical_symmetry [NeZero n] (hn : 3 ≤ n)
    {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) {f g : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : IsPositiveIntegralSystemSolution b f g u v)
    (hsym : ∀ x ∈ movingHalfSpace lam,
      anisotropicKelvin b u x = reflectedFun lam (anisotropicKelvin b u) x ∧
        anisotropicKelvin b v x = reflectedFun lam (anisotropicKelvin b v) x) :
    (∃ C R, 0 < C ∧ 0 < R ∧ ∀ x ∈ closedUpperHalfSpace n, R < ‖x‖ →
      u x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2)) ∧ v x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2))) ∧
      BddAbove (u '' closedUpperHalfSpace n) ∧
      BddAbove (v '' closedUpperHalfSpace n) ∧
      ∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧
        (∀ t ∈ Set.Ioc 0 (sSup (v '' closedUpperHalfSpace n)),
          quotientNonlinearity n b f t = c₁) ∧
        (∀ t ∈ Set.Ioc 0 (sSup (u '' closedUpperHalfSpace n)),
          quotientNonlinearity n b g t = c₂) ∧
        (∀ x ∈ closedUpperHalfSpace n, f (v x) = c₁ * (v x) ^ critExp n b) ∧
        (∀ x ∈ closedUpperHalfSpace n, g (u x) = c₂ * (u x) ^ critExp n b) := by
  have hwz_eq := satisfiesKelvinIntegralSystem_anisotropicKelvin hn hb huv
  rw [satisfiesKelvinIntegralSystem_def] at hwz_eq
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def] at huv
  rcases huv with ⟨⟨hu_cont, hv_cont, _, hu_eq, hv_eq⟩, huv_pos⟩
  have hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x := fun x hx ↦ (huv_pos x hx).1
  have hv_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < v x := fun x hx ↦ (huv_pos x hx).2
  have hsym_w : ∀ x ∈ movingHalfSpace lam,
      anisotropicKelvin b u x = reflectedFun lam (anisotropicKelvin b u) x :=
    fun x hx ↦ (hsym x hx).1
  have hsym_z : ∀ x ∈ movingHalfSpace lam,
      anisotropicKelvin b v x = reflectedFun lam (anisotropicKelvin b v) x :=
    fun x hx ↦ (hsym x hx).2
  obtain ⟨⟨C_u, hCu_pos, hdecay_u⟩, hu_bdd⟩ :=
    decay_and_bddAbove_of_kelvin_sym hn hb hlam hu_cont hsym_w
  obtain ⟨⟨C_v, hCv_pos, hdecay_v⟩, hv_bdd⟩ :=
    decay_and_bddAbove_of_kelvin_sym hn hb hlam hv_cont hsym_z
  have hC_pos : 0 < max C_u C_v := lt_of_lt_of_le hCu_pos (le_max_left _ _)
  have hdecay : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ x ∈ closedUpperHalfSpace n, R < ‖x‖ →
      u x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2)) ∧ v x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2)) := by
    refine ⟨max C_u C_v, 2 / lam, hC_pos, by positivity, fun x hx hnorm ↦ ?_⟩
    have hpow_nn : 0 ≤ ‖x‖ ^ (-((n : ℝ) + b - 2)) := Real.rpow_nonneg (norm_nonneg _) _
    exact ⟨(hdecay_u x hx hnorm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn),
      (hdecay_v x hx hnorm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nn)⟩
  have hh_cont : ContinuousOn (quotientNonlinearity n b f) (Ioi 0) := by
    have hf_cont : ContinuousOn f (Ioi 0) :=
      ((isAdmissibleNonlinearity_iff n b f).mp hf).1.mono Ioi_subset_Ici_self
    have hfun : quotientNonlinearity n b f = fun t ↦ f t / t ^ critExp n b :=
      funext (quotientNonlinearity_apply n b f)
    rw [hfun]
    exact hf_cont.div (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne')
      fun _ ht ↦ (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _).ne'
  have hk_cont : ContinuousOn (quotientNonlinearity n b g) (Ioi 0) := by
    have hg_cont : ContinuousOn g (Ioi 0) :=
      ((isAdmissibleNonlinearity_iff n b g).mp hg).1.mono Ioi_subset_Ici_self
    have hfun : quotientNonlinearity n b g = fun t ↦ g t / t ^ critExp n b :=
      funext (quotientNonlinearity_apply n b g)
    rw [hfun]
    exact hg_cont.div (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne')
      fun _ ht ↦ (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _).ne'
  have hh_eq := quotientNonlinearity_eq_of_component_sym hn hb hlam hf hwz_eq.1
    (continuousOn_anisotropicKelvin_upperHalfSpace b hv_cont)
    (fun y hy ↦ anisotropicKelvin_pos_of_mem_upperHalfSpace b hv_pos hy) hsym_w hsym_z
  have hk_eq := quotientNonlinearity_eq_of_component_sym hn hb hlam hg hwz_eq.2
    (continuousOn_anisotropicKelvin_upperHalfSpace b hu_cont)
    (fun y hy ↦ anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hy) hsym_z hsym_w
  obtain ⟨c₁, hc₁_eq⟩ := const_on_Ioc_sSup_of_sym_eq hn hb hlam hv_cont hv_pos hv_bdd hsym_z
    hh_cont ((isAdmissibleNonlinearity_iff n b f).mp hf).2.2 hh_eq
  obtain ⟨c₂, hc₂_eq⟩ := const_on_Ioc_sSup_of_sym_eq hn hb hlam hu_cont hu_pos hu_bdd hsym_w
    hk_cont ((isAdmissibleNonlinearity_iff n b g).mp hg).2.2 hk_eq
  have hf_eq : ∀ x ∈ closedUpperHalfSpace n, f (v x) = c₁ * (v x) ^ critExp n b := by
    intro x hx
    have hvx_pos : 0 < v x := hv_pos x hx
    have hq := hc₁_eq (v x) ⟨hvx_pos, le_csSup hv_bdd ⟨x, hx, rfl⟩⟩
    rw [← quotientNonlinearity_mul_rpow f hvx_pos, hq]
  have hg_eq : ∀ x ∈ closedUpperHalfSpace n, g (u x) = c₂ * (u x) ^ critExp n b := by
    intro x hx
    have hux_pos : 0 < u x := hu_pos x hx
    have hq := hc₂_eq (u x) ⟨hux_pos, le_csSup hu_bdd ⟨x, hx, rfl⟩⟩
    rw [← quotientNonlinearity_mul_rpow g hux_pos, hq]
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx n) (1 : ℝ)
  have hx₀_up : x₀ ∈ upperHalfSpace n := by
    rw [mem_upperHalfSpace_iff]
    simp [x₀]
  have hx₀_cl : x₀ ∈ closedUpperHalfSpace n := upperHalfSpace_subset_closedUpperHalfSpace hx₀_up
  have hc₁_pos : 0 < c₁ := by
    have hc₁_nn : 0 ≤ c₁ := by
      have hvx₀_pos : 0 < v x₀ := hv_pos x₀ hx₀_cl
      have hq := hc₁_eq (v x₀) ⟨hvx₀_pos, le_csSup hv_bdd ⟨x₀, hx₀_cl, rfl⟩⟩
      exact hq ▸ quotientNonlinearity_nonneg hn hb hf hvx₀_pos
    refine lt_of_le_of_ne hc₁_nn fun hzero ↦ ?_
    have hux₀_pos : 0 < u x₀ := hu_pos x₀ hx₀_cl
    have hux₀_zero : u x₀ = 0 := by
      rw [(hu_eq x₀ hx₀_up).2]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      rw [hf_eq y (upperHalfSpace_subset_closedUpperHalfSpace hy), ← hzero, zero_mul, mul_zero]
    linarith
  have hc₂_pos : 0 < c₂ := by
    have hc₂_nn : 0 ≤ c₂ := by
      have hux₀_pos : 0 < u x₀ := hu_pos x₀ hx₀_cl
      have hq := hc₂_eq (u x₀) ⟨hux₀_pos, le_csSup hu_bdd ⟨x₀, hx₀_cl, rfl⟩⟩
      exact hq ▸ quotientNonlinearity_nonneg hn hb hg hux₀_pos
    refine lt_of_le_of_ne hc₂_nn fun hzero ↦ ?_
    have hvx₀_pos : 0 < v x₀ := hv_pos x₀ hx₀_cl
    have hvx₀_zero : v x₀ = 0 := by
      rw [(hv_eq x₀ hx₀_up).2]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      rw [hg_eq y (upperHalfSpace_subset_closedUpperHalfSpace hy), ← hzero, zero_mul, mul_zero]
    linarith
  exact ⟨hdecay, hu_bdd, hv_bdd, c₁, c₂, hc₁_pos, hc₂_pos, hc₁_eq, hc₂_eq, hf_eq, hg_eq⟩

/-- **Case-1 Constancy and Decay for the Scalar Equation**:
If the Kelvin transform of a positive solution $u$ is symmetric across $x_1 = \lambda$ for some
$\lambda > 0$, then $u$ decays as $O(|x|^{-(n+b-2)})$, is bounded above on
$\overline{\mathbb{R}^n_+}$, and the quotient nonlinearity $g(t) = f(t)/t^{\tilde{\tau}}$ is a
strictly positive constant $\bar{c} > 0$ on $(0, \sup u]$. -/
theorem quotientNonlinearity_const_and_decay_of_critical_symmetry [NeZero n] (hn : 3 ≤ n)
    {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsPositiveIntegralSolution b f u)
    (hsym : ∀ x ∈ movingHalfSpace lam,
      anisotropicKelvin b u x = reflectedFun lam (anisotropicKelvin b u) x) :
    (∃ C R, 0 < C ∧ 0 < R ∧ ∀ x ∈ closedUpperHalfSpace n, R < ‖x‖ →
      u x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2))) ∧
      BddAbove (u '' closedUpperHalfSpace n) ∧
      ∃ cBar > 0,
        (∀ t ∈ Set.Ioc 0 (sSup (u '' closedUpperHalfSpace n)),
          quotientNonlinearity n b f t = cBar) ∧
        ∀ x ∈ closedUpperHalfSpace n, f (u x) = cBar * (u x) ^ critExp n b := by
  have huu : IsPositiveIntegralSystemSolution b f f u u := by
    rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu
    rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def]
    exact ⟨⟨hu.1.1, hu.1.1, fun x hx ↦ ⟨hu.1.2.1 x hx, hu.1.2.1 x hx⟩, hu.1.2.2, hu.1.2.2⟩,
      fun x hx ↦ ⟨hu.2 x hx, hu.2 x hx⟩⟩
  obtain ⟨⟨C, R, hC, hR, hdec⟩, hu_bdd, _, c₁, _, hc₁_pos, _, hc₁_eq, _, hf_eq, _⟩ :=
    system_quotientNonlinearity_const_and_decay_of_critical_symmetry hn hb hlam hf hf huu
      fun x hx ↦ ⟨hsym x hx, hsym x hx⟩
  exact ⟨⟨C, R, hC, hR, fun x hx hnorm ↦ (hdec x hx hnorm).1⟩, hu_bdd, c₁, hc₁_pos, hc₁_eq, hf_eq⟩

end Papers.arxiv_2107_03902
