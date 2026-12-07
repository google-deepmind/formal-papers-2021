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
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Section 2: Critical Moving-Plane Parameter and Lemma 2.3

This module defines the critical moving-plane parameter
$$\lambda_1 = \inf\{\lambda \ge 0 \mid \forall \mu \ge \lambda,\;
  \forall x \in \Sigma_\mu,\; v(x) \le v_\mu(x)\},$$
proves the limiting inequality at $\lambda_1$ and the strict interior inequality when
$v \not\equiv v_\lambda$ on $\Sigma_\lambda$, and establishes **Lemma 2.3** (`\label{lem3}`,
lines 337–389) of Yating Niu, *Liouville type theorem of integral equation with anisotropic
structure* (`arXiv:2107.03902v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {n : ℕ}

/-! ### Critical Moving-Plane Parameter -/

/-- The critical moving-plane parameter
$$\lambda_1 = \inf\{\lambda \ge 0 \mid \forall \mu \ge \lambda,\;
  \forall x \in \Sigma_\mu,\; v(x) \le v_\mu(x)\}$$
from Section 2 (line 336). -/
noncomputable def movingPlaneCritParam [NeZero n]
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf {lam : ℝ | 0 ≤ lam ∧ ∀ μ ≥ lam, ∀ x ∈ movingHalfSpace μ, v x ≤ reflectedFun μ v x}

theorem movingPlaneCritParam_def [NeZero n] (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    movingPlaneCritParam v =
      sInf {lam : ℝ |
        0 ≤ lam ∧ ∀ μ ≥ lam, ∀ x ∈ movingHalfSpace μ, v x ≤ reflectedFun μ v x} := by
  rfl

/-- The critical moving-plane parameter is nonnegative. -/
theorem movingPlaneCritParam_nonneg [NeZero n] (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ movingPlaneCritParam v := by
  rw [movingPlaneCritParam_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1

private theorem reflectCoord1_eq_self_of_apply_zero_eq [NeZero n] {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = lam) :
    reflectCoord1 lam x = x := by
  ext i
  by_cases hi : i = 0
  · subst hi
    simp [hx0]
    ring
  · simp [hi]

private theorem continuous_reflectCoord1_uncurry [NeZero n] :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ reflectCoord1 p.1 p.2) := by
  have hfun :
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ reflectCoord1 p.1 p.2) =
        fun p ↦ reflectCoord1 0 p.2 + (2 * p.1) • EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
    ext ⟨lam, x⟩ i
    rw [reflectCoord1_eq_zero_add_single, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    by_cases hi : i = 0
    · subst hi
      simp
    · simp [hi]
  rw [hfun]
  exact ((continuous_reflectCoord1 0).comp continuous_snd).add
    ((continuous_const.mul continuous_fst).smul continuous_const)

private theorem forall_pos_of_isPositiveIntegralSolution [NeZero n] (hn : 3 ≤ n) {b : ℝ}
    (hb : 0 < b) {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsPositiveIntegralSolution b f u) :
    ∀ t > 0, 0 < f t := by
  rcases eq_zero_or_forall_pos_of_isAdmissibleNonlinearity hn hb hf with hzero | hpos
  · exfalso
    rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu
    rcases hu with ⟨⟨_, hu_nn, hu_eq⟩, hu_pos⟩
    let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx n) 1
    have hx₀_up : x₀ ∈ upperHalfSpace n := by
      rw [mem_upperHalfSpace_iff]
      simp [x₀]
    have hux₀_pos : 0 < u x₀ := hu_pos x₀ (upperHalfSpace_subset_closedUpperHalfSpace hx₀_up)
    have hux₀_eq : u x₀ =
        ∫ y in upperHalfSpace n, greenKernelK b x₀ y * y (lastIdx n) ^ b * f (u y) :=
      (hu_eq x₀ hx₀_up).2
    have hux₀_zero : u x₀ = 0 := by
      rw [hux₀_eq]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have huy_nn : 0 ≤ u y := hu_nn y (upperHalfSpace_subset_closedUpperHalfSpace hy)
      rw [hzero (u y) huy_nn, mul_zero]
    linarith
  · exact hpos

private theorem le_reflectedFun_of_gt_movingPlaneCritParam [NeZero n] (hn : 3 ≤ n) {b : ℝ}
    (hb : 0 < b) {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsPositiveIntegralSolution b f u)
    {μ : ℝ} (hμ : movingPlaneCritParam (anisotropicKelvin b u) < μ) :
    ∀ x ∈ movingHalfSpace μ,
      anisotropicKelvin b u x ≤ reflectedFun μ (anisotropicKelvin b u) x := by
  let v := anisotropicKelvin b u
  let S : Set ℝ :=
    {lam : ℝ | 0 ≤ lam ∧ ∀ ν ≥ lam, ∀ x ∈ movingHalfSpace ν, v x ≤ reflectedFun ν v x}
  obtain ⟨lam₀, hlam₀_pos, hstart⟩ := lemma_2_2_moving_plane_start hn hb hf hu
  have hS_ne : S.Nonempty := ⟨lam₀, hlam₀_pos.le, fun ν hν ↦ hstart hν⟩
  have hS_lt : sInf S < μ := by
    simpa [movingPlaneCritParam_def, v, S] using hμ
  obtain ⟨lam, hlam_S, hlam_lt⟩ := exists_lt_of_csInf_lt hS_ne hS_lt
  exact hlam_S.2 μ hlam_lt.le

/-- At the critical parameter $\lambda_1 \ge 0$, the moving-plane inequality
$v(x) \le v_{\lambda_1}(x)$ persists for all $x \in \Sigma_{\lambda_1}$. -/
theorem le_reflectedFun_at_movingPlaneCritParam [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsPositiveIntegralSolution b f u) :
    0 ≤ movingPlaneCritParam (anisotropicKelvin b u) ∧
      ∀ x ∈ movingHalfSpace (movingPlaneCritParam (anisotropicKelvin b u)),
        anisotropicKelvin b u x ≤
          reflectedFun (movingPlaneCritParam (anisotropicKelvin b u))
            (anisotropicKelvin b u) x := by
  let v := anisotropicKelvin b u
  let lam₁ := movingPlaneCritParam v
  refine ⟨movingPlaneCritParam_nonneg v, fun x hx ↦ ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hx_up : x ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam₁ hx
  have hx0_ge : lam₁ ≤ x 0 := (mem_movingHalfSpace_iff.mp hx).2
  rcases eq_or_lt_of_le hx0_ge with hx0_eq | hx0_gt
  · rw [reflectedFun_apply, reflectCoord1_eq_self_of_apply_zero_eq hx0_eq.symm]
  · have hu_cont : ContinuousOn u (closedUpperHalfSpace n) := by
      rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu
      exact hu.1.1
    have hv_cont : ContinuousOn v (upperHalfSpace n) :=
      continuousOn_anisotropicKelvin_upperHalfSpace b hu_cont
    let μ : ℕ → ℝ := fun k ↦ lam₁ + 1 / ((k : ℝ) + 1)
    have hμ_tendsto : Tendsto μ atTop (𝓝 lam₁) := by
      have h := (tendsto_const_nhds (x := lam₁)).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [μ] using h
    have href_tendsto :
        Tendsto (fun k ↦ reflectCoord1 (μ k) x) atTop (𝓝 (reflectCoord1 lam₁ x)) :=
      (continuous_reflectCoord1_uncurry.tendsto (lam₁, x)).comp
        (hμ_tendsto.prodMk_nhds tendsto_const_nhds)
    have href_up : reflectCoord1 lam₁ x ∈ upperHalfSpace n :=
      reflectCoord1_mem_upperHalfSpace hn2 lam₁ hx_up
    have hv_at : ContinuousAt v (reflectCoord1 lam₁ x) :=
      hv_cont.continuousAt (isOpen_upperHalfSpace.mem_nhds href_up)
    have hv_tendsto :
        Tendsto (fun k ↦ reflectedFun (μ k) v x) atTop (𝓝 (reflectedFun lam₁ v x)) := by
      have hcomp : Tendsto (fun k ↦ v (reflectCoord1 (μ k) x)) atTop
          (𝓝 (v (reflectCoord1 lam₁ x))) := hv_at.tendsto.comp href_tendsto
      rw [reflectedFun_apply]
      exact hcomp.congr fun k ↦ (reflectedFun_apply (μ k) v x).symm
    have hev_lt : ∀ᶠ k in atTop, μ k < x 0 := hμ_tendsto.eventually (gt_mem_nhds hx0_gt)
    have hev_le : ∀ᶠ k in atTop, v x ≤ reflectedFun (μ k) v x := by
      filter_upwards [hev_lt] with k hk
      have hμ_gt : lam₁ < μ k := by
        dsimp [μ]
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      have hx_mem : x ∈ movingHalfSpace (μ k) :=
        mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hx_up, hk.le⟩
      exact le_reflectedFun_of_gt_movingPlaneCritParam hn hb hf hu hμ_gt x hx_mem
    exact ge_of_tendsto hv_tendsto hev_le

/-! ### Strict Interior Inequality -/

/-- If $\lambda > 0$, $v \le v_\lambda$ on $\Sigma_\lambda$, and $v \not\equiv v_\lambda$ on
$\Sigma_\lambda$, then $v(x) < v_\lambda(x)$ strictly in the interior
$\{x \in \mathbb{R}^n_+ \mid x_1 > \lambda\}$.

*Source correspondence*: Proof of Lemma 2.3 (`\label{lem3}`), line 354 of
`arXiv:2107.03902v2`. -/
theorem lt_reflectedFun_interior_of_ne [NeZero n] (hn : 3 ≤ n) {b lam : ℝ} (hb : 0 < b)
    (hlam : 0 < lam) {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsPositiveIntegralSolution b f u)
    (hle : ∀ x ∈ movingHalfSpace lam,
      anisotropicKelvin b u x ≤ reflectedFun lam (anisotropicKelvin b u) x)
    (hne : ∃ x₀ ∈ movingHalfSpace lam,
      anisotropicKelvin b u x₀ ≠ reflectedFun lam (anisotropicKelvin b u) x₀) :
    ∀ x ∈ upperHalfSpace n, lam < x 0 →
      anisotropicKelvin b u x < reflectedFun lam (anisotropicKelvin b u) x := by
  have hn2 : 2 ≤ n := by omega
  let v := anisotropicKelvin b u
  let g := quotientNonlinearity n b f
  have hv_eq : SatisfiesKelvinIntegralEq b g v :=
    satisfiesKelvinIntegralEq_anisotropicKelvin hn hb hu
  have hf_pos : ∀ t > 0, 0 < f t := forall_pos_of_isPositiveIntegralSolution hn hb hf hu
  have hu_cont : ContinuousOn u (closedUpperHalfSpace n) := by
    rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu
    exact hu.1.1
  have hu_pos : ∀ z ∈ closedUpperHalfSpace n, 0 < u z := by
    rw [isPositiveIntegralSolution_def] at hu
    exact hu.2
  have hv_cont : ContinuousOn v (upperHalfSpace n) :=
    continuousOn_anisotropicKelvin_upperHalfSpace b hu_cont
  have hv_pos : ∀ z ∈ upperHalfSpace n, 0 < v z :=
    fun z hz ↦ anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hz
  obtain ⟨x₀, hx₀_half, hx₀_ne⟩ := hne
  have hx₀_lt : v x₀ < reflectedFun lam v x₀ := lt_of_le_of_ne (hle x₀ hx₀_half) hx₀_ne
  have hx₀_gt : lam < x₀ 0 := by
    rcases eq_or_lt_of_le (mem_movingHalfSpace_iff.mp hx₀_half).2 with hEq | hLt
    · exfalso
      apply hx₀_ne
      rw [reflectedFun_apply, reflectCoord1_eq_self_of_apply_zero_eq hEq.symm]
    · exact hLt
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ upperHalfSpace n | lam < y 0 ∧ v y < reflectedFun lam v y}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {y : EuclideanSpace ℝ (Fin n) | lam < y 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin n)).continuous
    have h2 : IsOpen (upperHalfSpace n ∩ {y | lam < y 0}) := isOpen_upperHalfSpace.inter h1
    have hdiff_cont : ContinuousOn (fun y ↦ reflectedFun lam v y - v y) (upperHalfSpace n) :=
      (continuousOn_reflectedFun hn2 lam hv_cont).sub hv_cont
    have h3 : IsOpen {y ∈ upperHalfSpace n | 0 < reflectedFun lam v y - v y} :=
      hdiff_cont.isOpen_inter_preimage isOpen_upperHalfSpace isOpen_Ioi
    have hU_eq :
        U = (upperHalfSpace n ∩ {y | lam < y 0}) ∩
          {y ∈ upperHalfSpace n | 0 < reflectedFun lam v y - v y} := by
      ext y
      simp only [U, mem_inter_iff, mem_ofPred_eq, sub_pos]
      tauto
    rw [hU_eq]
    exact h2.inter h3
  have hx₀_U : x₀ ∈ U := ⟨movingHalfSpace_subset_upperHalfSpace lam hx₀_half, hx₀_gt, hx₀_lt⟩
  intro x hx_up hx0
  have hx_half : x ∈ movingHalfSpace lam :=
    mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hx_up, hx0.le⟩
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) * y (lastIdx n) ^ b *
      (kelvinSourceTerm b g v (reflectCoord1 lam y) - kelvinSourceTerm b g v y)
  have hΦ_eq_neg :
      Φ = fun y ↦ -((greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
        y (lastIdx n) ^ b *
        (kelvinSourceTerm b g v y - kelvinSourceTerm b g v (reflectCoord1 lam y))) := by
    ext y
    dsimp [Φ]
    ring
  have hΦ_int : IntegrableOn Φ (movingHalfSpace lam) volume := by
    rw [hΦ_eq_neg]
    exact (integrableOn_movingHalfSpace_reflection_diff hn2 b lam g v hv_eq hx_up).neg
  have hdiff_eq : reflectedFun lam v x - v x = ∫ y in movingHalfSpace lam, Φ y := by
    have hlem := lemma_2_1_reflection_identity hn b lam g v hv_eq hx_up
    rw [reflectedFun_apply, hΦ_eq_neg, integral_neg]
    linarith
  have hΦ_nn : 0 ≤ᵐ[volume.restrict (movingHalfSpace lam)] Φ := by
    have hcompl_ae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), y ≠ x := by
      rw [ae_iff]
      have hset : {y : EuclideanSpace ℝ (Fin n) | ¬y ≠ x} = {x} := by
        ext y
        simp
      rw [hset]
      exact measure_singleton x
    have hcompl_res : ∀ᵐ y ∂(volume.restrict (movingHalfSpace lam)), y ≠ x :=
      ae_restrict_of_ae hcompl_ae
    filter_upwards [ae_restrict_mem (measurableSet_movingHalfSpace lam), hcompl_res] with
      y hy_half hy_ne
    have hK_nn : 0 ≤ greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y :=
      sub_nonneg.mpr (greenKernelK_reflectCoord1_le hn hb hx_half hy_half hy_ne.symm)
    have hyn_nn : 0 ≤ y (lastIdx n) ^ b :=
      Real.rpow_nonneg
        (mem_upperHalfSpace_iff.mp (movingHalfSpace_subset_upperHalfSpace lam hy_half)).le _
    have hy_not : y ∉ movingViolationSet lam v := by
      rw [mem_movingViolationSet_iff, not_and_or, not_lt]
      exact Or.inr (hle y hy_half)
    have hS_nn :
        0 ≤ kelvinSourceTerm b g v (reflectCoord1 lam y) - kelvinSourceTerm b g v y :=
      sub_nonneg.mpr (kelvinSourceTerm_le_on_compl_movingViolationSet hn hb hlam hf hy_half hy_not
        (hv_pos y (movingHalfSpace_subset_upperHalfSpace lam hy_half)))
    exact mul_nonneg (mul_nonneg hK_nn hyn_nn) hS_nn
  let W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ ({x} : Set (EuclideanSpace ℝ (Fin n)))ᶜ
  have hW_open : IsOpen W := hU_open.inter isClosed_singleton.isOpen_compl
  have hW_ne : W.Nonempty := by
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀_U
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    let z₁ := x₀ + (ρ / 2) • e₀
    let z₂ := x₀ - (ρ / 2) • e₀
    have hz₁_ball : z₁ ∈ Metric.ball x₀ ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : z₁ - x₀ = (ρ / 2) • e₀ := by simp [z₁]
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
      linarith
    have hz₂_ball : z₂ ∈ Metric.ball x₀ ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : z₂ - x₀ = -((ρ / 2) • e₀) := by simp [z₂, sub_eq_add_neg]
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
      linarith
    by_cases hz₁x : z₁ = x
    · refine ⟨z₂, hball hz₂_ball, ?_⟩
      intro hz₂x
      have hsub : z₁ - z₂ = ρ • e₀ := by
        dsimp [z₁, z₂]
        rw [add_sub_sub_cancel, ← add_smul]
        ring_nf
      have hzero : z₁ - z₂ = 0 := by rw [hz₁x, hz₂x, sub_self]
      have hnorm0 : ‖ρ • e₀‖ = 0 := by rw [← hsub, hzero, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, he₀_norm, mul_one] at hnorm0
      linarith
    · exact ⟨z₁, hball hz₁_ball, hz₁x⟩
  have hW_sub : W ⊆ Function.support Φ ∩ movingHalfSpace lam := by
    intro y hy
    rcases hy with ⟨⟨hy_up, hy0, hy_lt⟩, hy_ne⟩
    have hy_half : y ∈ movingHalfSpace lam :=
      mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hy_up, hy0.le⟩
    have hK_pos : 0 < greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y :=
      sub_pos.mpr (greenKernelK_reflectCoord1_lt hn hb hx_half hy_half hx0 hy0 (Ne.symm hy_ne))
    have hyn_pos : 0 < y (lastIdx n) ^ b :=
      Real.rpow_pos_of_pos (mem_upperHalfSpace_iff.mp hy_up) _
    have hS_pos :
        0 < kelvinSourceTerm b g v (reflectCoord1 lam y) - kelvinSourceTerm b g v y :=
      sub_pos.mpr (kelvinSourceTerm_lt_of_lt_on_movingHalfSpace hn hb hlam hf hf_pos hy_half hy0
        (hv_pos y hy_up) hy_lt)
    have hΦ_pos : 0 < Φ y := mul_pos (mul_pos hK_pos hyn_pos) hS_pos
    exact ⟨hΦ_pos.ne', hy_half⟩
  have hvol_pos : 0 < volume (Function.support Φ ∩ movingHalfSpace lam) :=
    lt_of_lt_of_le (hW_open.measure_pos volume hW_ne) (measure_mono hW_sub)
  have hint_pos : 0 < ∫ y in movingHalfSpace lam, Φ y :=
    (setIntegral_pos_iff_support_of_nonneg_ae hΦ_nn hΦ_int).mpr hvol_pos
  linarith

/-! ### Lemma 2.3: Critical Moving-Plane Symmetry -/

private theorem exists_tail_setIntegral_le [NeZero n] (hn : 3 ≤ n) {b r lam₁ δ : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hlam₁ : r < lam₁) (hδ : 0 < δ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x) :
    ∃ R : ℝ, lam₁ + 1 ≤ R ∧
      ∫ y in upperHalfSpace n \ Metric.closedBall 0 R,
        ((anisotropicKelvin b u y) ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) ≤ δ := by
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ((anisotropicKelvin b u y) ^ (critExp n b - 1)) ^ ((n : ℝ) / 2)
  let S₀ := upperHalfSpace n \ Metric.closedBall 0 r
  have hS₀_meas : MeasurableSet S₀ :=
    measurableSet_upperHalfSpace.diff measurableSet_closedBall
  have hψ_int₀ : IntegrableOn ψ S₀ volume :=
    integrableOn_anisotropicKelvin_rpow_critExp_sub_one_dim_half hn hb hr hu_cont hu_pos
  have hbound_int : Integrable (S₀.indicator ψ) volume :=
    (integrable_indicator_iff hS₀_meas).mpr hψ_int₀
  let Rseq : ℕ → ℝ := fun k ↦ (k : ℝ) + lam₁ + 1
  let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k ↦ (upperHalfSpace n \ Metric.closedBall 0 (Rseq k)).indicator ψ
  have hmeas_k : ∀ k : ℕ, MeasurableSet (upperHalfSpace n \ Metric.closedBall 0 (Rseq k)) :=
    fun _ ↦ measurableSet_upperHalfSpace.diff measurableSet_closedBall
  have hsub_k : ∀ k : ℕ, upperHalfSpace n \ Metric.closedBall 0 (Rseq k) ⊆ S₀ := by
    intro k y hy
    refine ⟨hy.1, ?_⟩
    intro hyr
    apply hy.2
    rw [mem_closedBall_zero_iff] at hyr ⊢
    have hle : r ≤ Rseq k := by
      dsimp [Rseq]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hyr.trans hle
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) volume := by
    intro k
    have hint_k : IntegrableOn ψ (upperHalfSpace n \ Metric.closedBall 0 (Rseq k)) volume :=
      hψ_int₀.mono_set (hsub_k k)
    exact ((integrable_indicator_iff (hmeas_k k)).mpr hint_k).aestronglyMeasurable
  have hψ_nn : ∀ y ∈ S₀, 0 ≤ ψ y := by
    intro y hy
    have hv_pos : 0 < anisotropicKelvin b u y :=
      anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hy.1
    exact Real.rpow_nonneg (Real.rpow_nonneg hv_pos.le _) _
  have hF_bound : ∀ k : ℕ, ∀ᵐ y ∂volume, ‖F k y‖ ≤ S₀.indicator ψ y := by
    intro k
    refine Filter.Eventually.of_forall fun y ↦ ?_
    dsimp only [F]
    by_cases hy : y ∈ upperHalfSpace n \ Metric.closedBall 0 (Rseq k)
    · have hyS₀ : y ∈ S₀ := hsub_k k hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hyS₀, Real.norm_of_nonneg (hψ_nn y hyS₀)]
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact Set.indicator_nonneg hψ_nn y
  have hF_lim : ∀ᵐ y ∂volume, Tendsto (fun k ↦ F k y) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hy_ball : y ∈ Metric.closedBall 0 (Rseq k) := by
      rw [mem_closedBall_zero_iff]
      have hk' : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      dsimp [Rseq]
      linarith
    have hy_not : y ∉ upperHalfSpace n \ Metric.closedBall 0 (Rseq k) := fun h ↦ h.2 hy_ball
    dsimp only [F]
    exact (Set.indicator_of_notMem hy_not ψ).symm
  have htendsto :
      Tendsto (fun k ↦ ∫ y, F k y) atTop (𝓝 (∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence (S₀.indicator ψ) hF_meas hbound_int hF_bound hF_lim
  rw [integral_zero] at htendsto
  have hev : ∀ᶠ k in atTop, ∫ y, F k y < δ := htendsto.eventually (gt_mem_nhds hδ)
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨Rseq k, by dsimp [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
  rw [← integral_indicator (hmeas_k k)]
  exact hk.le

private theorem exists_small_violation_measure_inter_closedBall [NeZero n] (hn : 3 ≤ n)
    {lam₁ η : ℝ} (R : ℝ) (hlam₁ : 0 < lam₁) (hη : 0 < η)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_cont : ContinuousOn v (upperHalfSpace n))
    (hlt : ∀ x ∈ upperHalfSpace n, lam₁ < x 0 → v x < reflectedFun lam₁ v x) :
    ∃ ε > 0, ε ≤ lam₁ / 2 ∧
      ∀ lam ∈ Icc (lam₁ - ε) lam₁,
        volume (movingViolationSet lam v ∩ Metric.closedBall 0 R) ≤ ENNReal.ofReal η := by
  have hn2 : 2 ≤ n := by omega
  let A : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ Metric.closedBall 0 R | 0 < x (lastIdx n) ∧ lam₁ < x 0}
  have hA_meas : MeasurableSet A := by
    have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastIdx n)} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx n)).continuous).measurableSet
    have h2 : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | lam₁ < x 0} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin n)).continuous).measurableSet
    have hEq : A = Metric.closedBall 0 R ∩
        ({x | 0 < x (lastIdx n)} ∩ {x | lam₁ < x 0}) := by
      ext x
      simp only [A, mem_inter_iff, mem_ofPred_eq]
    rw [hEq]
    exact measurableSet_closedBall.inter (h1.inter h2)
  let K : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {x ∈ Metric.closedBall 0 R |
      1 / ((k : ℝ) + 1) ≤ x (lastIdx n) ∧ lam₁ + 1 / ((k : ℝ) + 1) ≤ x 0}
  have hK_compact : ∀ k : ℕ, IsCompact (K k) := by
    intro k
    have h1 : IsClosed {x : EuclideanSpace ℝ (Fin n) | 1 / ((k : ℝ) + 1) ≤ x (lastIdx n)} :=
      isClosed_le continuous_const (EuclideanSpace.proj (lastIdx n)).continuous
    have h2 : IsClosed {x : EuclideanSpace ℝ (Fin n) | lam₁ + 1 / ((k : ℝ) + 1) ≤ x 0} :=
      isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin n)).continuous
    have hEq : K k = Metric.closedBall 0 R ∩
        ({x | 1 / ((k : ℝ) + 1) ≤ x (lastIdx n)} ∩ {x | lam₁ + 1 / ((k : ℝ) + 1) ≤ x 0}) := by
      ext x
      simp only [K, mem_inter_iff, mem_ofPred_eq]
    rw [hEq]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).inter_right (h1.inter h2)
  have hK_meas : ∀ k : ℕ, MeasurableSet (K k) := fun k ↦ (hK_compact k).measurableSet
  have hK_sub_A : ∀ k : ℕ, K k ⊆ A := by
    intro k x hx
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact ⟨hx.1, lt_of_lt_of_le hpos hx.2.1, by linarith [hx.2.2]⟩
  have hA_diff_anti : Antitone (fun k ↦ A \ K k) := by
    intro i j hij x hx
    refine ⟨hx.1, fun hxj ↦ hx.2 ?_⟩
    have hfrac : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
      exact one_div_le_one_div_of_le hi hij'
    exact ⟨hxj.1, hfrac.trans hxj.2.1, by linarith [hxj.2.2]⟩
  have hA_diff_inter : (⋂ k : ℕ, A \ K k) = ∅ := by
    ext x
    simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall, not_and,
      not_not]
    by_cases hxA : x ∈ A
    · have hmin_pos : 0 < min (x (lastIdx n)) (x 0 - lam₁) :=
        lt_min hxA.2.1 (sub_pos.mpr hxA.2.2)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hmin_pos
      refine ⟨k, fun _ ↦ ⟨hxA.1, ?_, ?_⟩⟩
      · exact (hk.trans_le (min_le_left _ _)).le
      · linarith [hk.trans_le (min_le_right _ _)]
    · exact ⟨0, fun h ↦ False.elim (hxA h)⟩
  have hA_diff_fin : volume (A \ K 0) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (sdiff_subset.trans fun _ hx ↦ hx.1))
      measure_closedBall_lt_top)
  have hA_diff_tendsto : Tendsto (fun k ↦ volume (A \ K k)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop
      (fun k ↦ (hA_meas.diff (hK_meas k)).nullMeasurableSet) hA_diff_anti ⟨0, hA_diff_fin⟩
    rw [hA_diff_inter, measure_empty] at h
    exact h
  have hη2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.mpr (half_pos hη)
  obtain ⟨k₀, hk₀⟩ := (hA_diff_tendsto.eventually (gt_mem_nhds hη2_pos)).exists
  -- Step 2: Uniform strict separation on the compact set `K k₀`.
  have hexists_eps1 : ∃ ε₁ > 0, ∀ lam ∈ Icc (lam₁ / 2) lam₁, lam₁ - lam < ε₁ →
      ∀ x ∈ K k₀, v x ≤ reflectedFun lam v x := by
    by_cases hKne : (K k₀).Nonempty
    · have hK_up : K k₀ ⊆ upperHalfSpace n :=
        fun x hx ↦ mem_upperHalfSpace_iff.mpr (hK_sub_A k₀ hx).2.1
      have hgap_cont : ContinuousOn (fun x ↦ reflectedFun lam₁ v x - v x) (K k₀) :=
        ((continuousOn_reflectedFun hn2 lam₁ hv_cont).sub hv_cont).mono hK_up
      obtain ⟨x_min, hxmin_K, hxmin_min⟩ := (hK_compact k₀).exists_isMinOn hKne hgap_cont
      let m : ℝ := reflectedFun lam₁ v x_min - v x_min
      have hm_pos : 0 < m :=
        sub_pos.mpr (hlt x_min (hK_up hxmin_K) (hK_sub_A k₀ hxmin_K).2.2)
      let P : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc (lam₁ / 2) lam₁ ×ˢ K k₀
      have hP_compact : IsCompact P := isCompact_Icc.prod (hK_compact k₀)
      have hF_cont :
          ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ v (reflectCoord1 p.1 p.2)) P := by
        refine hv_cont.comp continuous_reflectCoord1_uncurry.continuousOn ?_
        intro p hp
        exact reflectCoord1_mem_upperHalfSpace hn2 p.1 (hK_up hp.2)
      have hF_ucont :
          UniformContinuousOn
            (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ v (reflectCoord1 p.1 p.2)) P :=
        hP_compact.uniformContinuousOn_of_continuous hF_cont
      obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.uniformContinuousOn_iff.mp hF_ucont m hm_pos
      refine ⟨ε₁, hε₁_pos, fun lam hlam hdist x hxK ↦ ?_⟩
      have hp1 : (lam, x) ∈ P := ⟨hlam, hxK⟩
      have hp2 : (lam₁, x) ∈ P := ⟨⟨by linarith, le_rfl⟩, hxK⟩
      have hp_dist : dist (lam, x) (lam₁, x) < ε₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_of_nonpos
          (sub_nonpos.mpr hlam.2), neg_sub]
        exact hdist
      have hval_dist : |reflectedFun lam v x - reflectedFun lam₁ v x| < m := by
        simpa [Real.dist_eq, reflectedFun_apply] using hε₁ (lam, x) hp1 (lam₁, x) hp2 hp_dist
      have hm_le : m ≤ reflectedFun lam₁ v x - v x := hxmin_min hxK
      linarith [(abs_lt.mp hval_dist).1]
    · refine ⟨1, one_pos, fun _ _ _ x hxK ↦ False.elim (hKne ⟨x, hxK⟩)⟩
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hexists_eps1
  -- Step 3: Thin vertical slab near `x 0 = lam₁` has arbitrarily small measure.
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
    {x ∈ Metric.closedBall 0 R |
      0 < x (lastIdx n) ∧ lam₁ - 1 / ((j : ℝ) + 1) ≤ x 0 ∧ x 0 ≤ lam₁}
  have hB_meas : ∀ j : ℕ, MeasurableSet (B j) := by
    intro j
    have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastIdx n)} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx n)).continuous).measurableSet
    have h2 : MeasurableSet
        {x : EuclideanSpace ℝ (Fin n) | lam₁ - 1 / ((j : ℝ) + 1) ≤ x 0} :=
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin n)).continuous).measurableSet
    have h3 : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | x 0 ≤ lam₁} :=
      (isClosed_le (EuclideanSpace.proj (0 : Fin n)).continuous continuous_const).measurableSet
    have hEq : B j = Metric.closedBall 0 R ∩
        ({x | 0 < x (lastIdx n)} ∩
          ({x | lam₁ - 1 / ((j : ℝ) + 1) ≤ x 0} ∩ {x | x 0 ≤ lam₁})) := by
      ext x
      simp only [B, mem_inter_iff, mem_ofPred_eq]
    rw [hEq]
    exact measurableSet_closedBall.inter (h1.inter (h2.inter h3))
  have hB_anti : Antitone B := by
    intro i j hij x hx
    have hfrac : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
      exact one_div_le_one_div_of_le hi hij'
    exact ⟨hx.1, hx.2.1, by linarith [hx.2.2.1], hx.2.2.2⟩
  have hB_inter_sub : (⋂ j : ℕ, B j) ⊆ movingHyperplane lam₁ := by
    intro x hx
    rw [mem_iInter] at hx
    have hx0_up : 0 < x (lastIdx n) := (hx 0).2.1
    have hx0_le : x 0 ≤ lam₁ := (hx 0).2.2.2
    have hx0_ge : lam₁ ≤ x 0 := by
      by_contra hlt'
      push Not at hlt'
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt')
      linarith [(hx j).2.2.1]
    exact mem_movingHyperplane_iff.mpr ⟨hx0_up, le_antisymm hx0_le hx0_ge⟩
  have hB_inter_zero : volume (⋂ j : ℕ, B j) = 0 :=
    measure_mono_null hB_inter_sub (volume_movingHyperplane lam₁)
  have hB_fin : volume (B 0) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono fun _ hx ↦ hx.1) measure_closedBall_lt_top)
  have hB_tendsto : Tendsto (fun j ↦ volume (B j)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop
      (fun j ↦ (hB_meas j).nullMeasurableSet) hB_anti ⟨0, hB_fin⟩
    rw [hB_inter_zero] at h
    exact h
  obtain ⟨j₀, hj₀⟩ := (hB_tendsto.eventually (gt_mem_nhds hη2_pos)).exists
  -- Step 4: Combine `A \ K k₀` and `B j₀`.
  let ε : ℝ := min (lam₁ / 2) (min (ε₁ / 2) (1 / ((j₀ : ℝ) + 1)))
  have hε_pos : 0 < ε := lt_min (half_pos hlam₁) (lt_min (half_pos hε₁_pos) (by positivity))
  have hε_half : ε ≤ lam₁ / 2 := min_le_left _ _
  refine ⟨ε, hε_pos, hε_half, fun lam hlam ↦ ?_⟩
  have hsub : movingViolationSet lam v ∩ Metric.closedBall 0 R ⊆ (A \ K k₀) ∪ B j₀ := by
    intro x hx
    rcases hx with ⟨hx_viol, hx_ball⟩
    have hx_half : x ∈ movingHalfSpace lam :=
      movingViolationSet_subset_movingHalfSpace lam v hx_viol
    have hx_up : 0 < x (lastIdx n) := (mem_movingHalfSpace_iff.mp hx_half).1
    have hx_ge : lam ≤ x 0 := (mem_movingHalfSpace_iff.mp hx_half).2
    have hx_lt : reflectedFun lam v x < v x := (mem_movingViolationSet_iff.mp hx_viol).2
    rcases le_or_gt (x 0) lam₁ with hx_le | hx_gt
    · refine Or.inr ⟨hx_ball, hx_up, ?_, hx_le⟩
      have hε_j₀ : ε ≤ 1 / ((j₀ : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
      linarith [hlam.1]
    · refine Or.inl ⟨⟨hx_ball, hx_up, hx_gt⟩, fun hxK ↦ ?_⟩
      have hlam_icc : lam ∈ Icc (lam₁ / 2) lam₁ := ⟨by linarith [hlam.1, hε_half], hlam.2⟩
      have hdist : lam₁ - lam < ε₁ := by
        have hε_e1 : ε ≤ ε₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith [hlam.1]
      have hle' := hε₁ lam hlam_icc hdist x hxK
      linarith
  calc
    volume (movingViolationSet lam v ∩ Metric.closedBall 0 R) ≤
        volume ((A \ K k₀) ∪ B j₀) := measure_mono hsub
    _ ≤ volume (A \ K k₀) + volume (B j₀) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hk₀.le hj₀.le
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le]
      ring_nf

/-- **Lemma 2.3** (`\label{lem3}`, lines 337–389):
If $\lambda_1 > 0$, then $v(x) = v_{\lambda_1}(x)$ for all $x \in \Sigma_{\lambda_1}$, where
$v = \mathrm{anisotropicKelvin}\, b\, u$.

*Source correspondence*: Lemma 2.3 (`\label{lem3}`), lines 337–389 of `arXiv:2107.03902v2`. -/
theorem lemma_2_3_critical_symmetry [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsPositiveIntegralSolution b f u)
    (hlam1 : 0 < movingPlaneCritParam (anisotropicKelvin b u)) :
    ∀ x ∈ movingHalfSpace (movingPlaneCritParam (anisotropicKelvin b u)),
      anisotropicKelvin b u x =
        reflectedFun (movingPlaneCritParam (anisotropicKelvin b u))
          (anisotropicKelvin b u) x := by
  have hn2 : 2 ≤ n := by omega
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let v := anisotropicKelvin b u
  let lam₁ := movingPlaneCritParam v
  have hle_crit : ∀ x ∈ movingHalfSpace lam₁, v x ≤ reflectedFun lam₁ v x :=
    (le_reflectedFun_at_movingPlaneCritParam hn hb hf hu).2
  by_contra hnot_eq
  push Not at hnot_eq
  have hlt_int : ∀ x ∈ upperHalfSpace n, lam₁ < x 0 → v x < reflectedFun lam₁ v x :=
    lt_reflectedFun_interior_of_ne hn hb hlam1 hf hu hle_crit hnot_eq
  have hv_eq : SatisfiesKelvinIntegralEq b (quotientNonlinearity n b f) v :=
    satisfiesKelvinIntegralEq_anisotropicKelvin hn hb hu
  have hu_cont : ContinuousOn u (closedUpperHalfSpace n) := by
    rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu
    exact hu.1.1
  have hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x := by
    rw [isPositiveIntegralSolution_def] at hu
    exact hu.2
  have hv_cont : ContinuousOn v (upperHalfSpace n) :=
    continuousOn_anisotropicKelvin_upperHalfSpace b hu_cont
  have hv_pos : ∀ x ∈ upperHalfSpace n, 0 < v x :=
    fun x hx ↦ anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hx
  let r : ℝ := lam₁ / 4
  have hr_pos : 0 < r := by dsimp [r]; linarith
  obtain ⟨c_r, hcr_pos, M_r, hMr_pos, hbounds⟩ :=
    exists_anisotropicKelvin_bounds_of_norm_ge b hr_pos hu_cont hu_pos
  let M_g : ℝ := quotientNonlinearity n b f c_r
  have hMg_nn : 0 ≤ M_g := quotientNonlinearity_nonneg hn hb hf hcr_pos
  obtain ⟨C_MP, hC_MP_pos, hcontr⟩ := exists_movingPlane_hls_contraction (n := n) hn hb
  let δ : ℝ := (1 / (2 * (C_MP * M_g + 1))) ^ ((n : ℝ) / 2)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact Real.rpow_pos_of_pos (by positivity) _
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (v y ^ (critExp n b - 1)) ^ ((n : ℝ) / 2)
  have hψ_int₀ : IntegrableOn ψ (upperHalfSpace n \ Metric.closedBall 0 r) volume :=
    integrableOn_anisotropicKelvin_rpow_critExp_sub_one_dim_half hn hb hr_pos hu_cont hu_pos
  obtain ⟨R, hR_ge, hR_tail⟩ :=
    exists_tail_setIntegral_le hn hb hr_pos (lam₁ := lam₁) (by dsimp [r]; linarith)
      (half_pos hδ_pos) hu_cont hu_pos
  let C_ψ : ℝ := (M_r ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * r ^ (-2 * (n : ℝ))
  have hC_ψ_pos : 0 < C_ψ := by
    dsimp [C_ψ]
    positivity
  have hψ_le_C : ∀ y ∈ upperHalfSpace n \ Metric.closedBall 0 r, ψ y ≤ C_ψ := by
    intro y hy
    have hy_norm : r ≤ ‖y‖ := by
      have hnot : y ∉ Metric.closedBall 0 r := hy.2
      rw [mem_closedBall_zero_iff, not_le] at hnot
      exact hnot.le
    have hnorm_pos : 0 < ‖y‖ := lt_of_lt_of_le hr_pos hy_norm
    have hvy_pos : 0 < v y := hv_pos y hy.1
    have hle4 := anisotropicKelvin_rpow_critExp_sub_one_le hn hb hMr_pos hvy_pos hnorm_pos
      (hbounds y hy.1 hy_norm).2.2
    have hnorm_rpow : ‖y‖ ^ (-2 * (n : ℝ)) ≤ r ^ (-2 * (n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hr_pos hy_norm (by linarith)
    calc
      ψ y ≤ (M_r ^ (critExp n b - 1) * ‖y‖ ^ (-4 : ℝ)) ^ ((n : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hle4 (by positivity)
      _ = (M_r ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * (‖y‖ ^ (-4 : ℝ)) ^ ((n : ℝ) / 2) :=
        Real.mul_rpow (by positivity) (by positivity)
      _ = (M_r ^ (critExp n b - 1)) ^ ((n : ℝ) / 2) * ‖y‖ ^ (-2 * (n : ℝ)) := by
        congr 1
        rw [← Real.rpow_mul hnorm_pos.le]
        congr 1
        ring
      _ ≤ C_ψ := mul_le_mul_of_nonneg_left hnorm_rpow (by positivity)
  let η : ℝ := δ / (2 * C_ψ)
  have hη_pos : 0 < η := by positivity
  obtain ⟨ε, hε_pos, hε_half, hvol_small⟩ :=
    exists_small_violation_measure_inter_closedBall hn R hlam1 hη_pos hv_cont hlt_int
  have hmove :
      ∀ lam ∈ Icc (lam₁ - ε) lam₁, ∀ x ∈ movingHalfSpace lam, v x ≤ reflectedFun lam v x := by
    intro lam hlam
    have hlam_ge_half : lam₁ / 2 ≤ lam := by linarith [hlam.1, hε_half]
    have hlam_pos : 0 < lam := by linarith
    have hr_lt_lam : r < lam := by dsimp [r]; linarith
    let S := movingViolationSet lam v
    have hS_meas : MeasurableSet S := measurableSet_movingViolationSet hn2 lam hv_cont
    have hS_sub₀ : S ⊆ upperHalfSpace n \ Metric.closedBall 0 r :=
      (movingViolationSet_subset_movingHalfSpace lam v).trans
        (movingHalfSpace_subset_diff_closedBall hr_lt_lam)
    have hMg_bound :
        ∀ y ∈ S, quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ M_g := by
      intro y hy
      have hy₀ := hS_sub₀ hy
      have hnorm : r ≤ ‖y‖ := by
        have hnot : y ∉ Metric.closedBall 0 r := hy₀.2
        rw [mem_closedBall_zero_iff, not_le] at hnot
        exact hnot.le
      exact quotientNonlinearity_anisotropicKelvin_le_of_le hcr_pos hf (hbounds y hy₀.1 hnorm).1
    have hstep := hcontr hlam_pos hMg_nn hf hv_eq hv_cont hv_pos hMg_bound
    have hψ_int_S : IntegrableOn ψ S volume := hψ_int₀.mono_set hS_sub₀
    have hS_eq : S = (S ∩ Metric.closedBall 0 R) ∪ (S \ Metric.closedBall 0 R) :=
      (Set.inter_union_sdiff S (Metric.closedBall 0 R)).symm
    have hint_split :
        ∫ y in S, ψ y =
          (∫ y in S ∩ Metric.closedBall 0 R, ψ y) + (∫ y in S \ Metric.closedBall 0 R, ψ y) := by
      conv_lhs => rw [hS_eq]
      exact setIntegral_union disjoint_inf_sdiff (hS_meas.diff measurableSet_closedBall)
        (hψ_int_S.mono_set inter_subset_left) (hψ_int_S.mono_set sdiff_subset)
    have hfin_ball : volume (S ∩ Metric.closedBall 0 R) < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top
    have hint_bdd : ∫ y in S ∩ Metric.closedBall 0 R, ψ y ≤ δ / 2 := by
      have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ C_ψ)
          (S ∩ Metric.closedBall 0 R) volume :=
        integrableOn_const hfin_ball.ne
      have hmono :
          ∫ y in S ∩ Metric.closedBall 0 R, ψ y ≤
            ∫ _ in S ∩ Metric.closedBall 0 R, C_ψ :=
        setIntegral_mono_on (hψ_int_S.mono_set inter_subset_left) hconst_int
          (hS_meas.inter measurableSet_closedBall) fun y hy ↦ hψ_le_C y (hS_sub₀ hy.1)
      have hreal_le : (volume (S ∩ Metric.closedBall 0 R)).toReal ≤ η := by
        calc
          (volume (S ∩ Metric.closedBall 0 R)).toReal ≤ (ENNReal.ofReal η).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvol_small lam hlam)
          _ = η := ENNReal.toReal_ofReal hη_pos.le
      calc
        ∫ y in S ∩ Metric.closedBall 0 R, ψ y ≤ ∫ _ in S ∩ Metric.closedBall 0 R, C_ψ := hmono
        _ = (volume (S ∩ Metric.closedBall 0 R)).toReal * C_ψ := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul]
        _ ≤ η * C_ψ := mul_le_mul_of_nonneg_right hreal_le hC_ψ_pos.le
        _ = δ / 2 := by
          dsimp [η]
          field_simp [hC_ψ_pos.ne']
    have hint_tail : ∫ y in S \ Metric.closedBall 0 R, ψ y ≤ δ / 2 := by
      have hsub_tail : S \ Metric.closedBall 0 R ⊆ upperHalfSpace n \ Metric.closedBall 0 R :=
        fun y hy ↦ ⟨(hS_sub₀ hy.1).1, hy.2⟩
      have hR_sub₀ : upperHalfSpace n \ Metric.closedBall 0 R ⊆
          upperHalfSpace n \ Metric.closedBall 0 r := by
        intro y hy
        refine ⟨hy.1, fun hyr ↦ hy.2 ?_⟩
        rw [mem_closedBall_zero_iff] at hyr ⊢
        have hr_le_R : r ≤ R := by dsimp [r]; linarith
        exact hyr.trans hr_le_R
      have htail_int : IntegrableOn ψ (upperHalfSpace n \ Metric.closedBall 0 R) volume :=
        hψ_int₀.mono_set hR_sub₀
      have htail_nn :
          0 ≤ᵐ[volume.restrict (upperHalfSpace n \ Metric.closedBall 0 R)] ψ := by
        have htail_meas : MeasurableSet (upperHalfSpace n \ Metric.closedBall 0 R) :=
          measurableSet_upperHalfSpace.diff measurableSet_closedBall
        filter_upwards [ae_restrict_mem htail_meas] with y hy
        exact Real.rpow_nonneg (Real.rpow_nonneg (hv_pos y hy.1).le _) _
      have hmono_tail :
          ∫ y in S \ Metric.closedBall 0 R, ψ y ≤
            ∫ y in upperHalfSpace n \ Metric.closedBall 0 R, ψ y :=
        setIntegral_mono_set htail_int htail_nn (Filter.Eventually.of_forall hsub_tail)
      exact hmono_tail.trans hR_tail
    have hint_le_δ : ∫ y in S, ψ y ≤ δ := by linarith
    have hp0 : ((n : ℝ≥0∞) / 2) ≠ 0 :=
      ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr (by omega), by norm_num⟩
    have hpt : ((n : ℝ≥0∞) / 2) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top n) (by norm_num)
    have htoReal : ((n : ℝ≥0∞) / 2).toReal = (n : ℝ) / 2 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    have hφ_cont : ContinuousOn (fun y ↦ v y ^ (critExp n b - 1)) S :=
      (hv_cont.mono (hS_sub₀.trans sdiff_subset)).rpow_const fun y hy ↦
        Or.inl (hv_pos y (hS_sub₀ hy).1).ne'
    have hLp_eq :
        eLpNorm (fun y ↦ v y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2) (volume.restrict S) =
          (ENNReal.ofReal (∫ y in S, ψ y)) ^ (2 / (n : ℝ)) := by
      have hφ_int' : IntegrableOn
          (fun y ↦ (v y ^ (critExp n b - 1)) ^ ((n : ℝ≥0∞) / 2).toReal) S volume := by
        rw [htoReal]
        exact hψ_int_S
      rw [eLpNorm_restrict_eq_ofReal_setIntegral_rpow hS_meas hp0 hpt
        (hφ_cont.aestronglyMeasurable hS_meas)
        (fun y hy ↦ Real.rpow_nonneg (hv_pos y (hS_sub₀ hy).1).le _) hφ_int', htoReal]
      congr 1
      field_simp [hn_pos.ne']
    have hα_le :
        ENNReal.ofReal (C_MP * M_g) *
          eLpNorm (fun y ↦ v y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2) (volume.restrict S) ≤
        ENNReal.ofReal (1 / 2) := by
      rw [hLp_eq]
      calc
        ENNReal.ofReal (C_MP * M_g) * (ENNReal.ofReal (∫ y in S, ψ y)) ^ (2 / (n : ℝ)) ≤
            ENNReal.ofReal (C_MP * M_g) * (ENNReal.ofReal δ) ^ (2 / (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_le_δ) (by positivity)
        _ = ENNReal.ofReal (C_MP * M_g * δ ^ (2 / (n : ℝ))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hδ_pos.le (by positivity),
            ← ENNReal.ofReal_mul (mul_nonneg hC_MP_pos.le hMg_nn)]
        _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hδ_pow : δ ^ (2 / (n : ℝ)) = 1 / (2 * (C_MP * M_g + 1)) := by
            dsimp [δ]
            rw [← Real.rpow_mul (by positivity)]
            have hexp1 : ((n : ℝ) / 2) * (2 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
            rw [hexp1, Real.rpow_one]
          rw [hδ_pow]
          have hden_pos : 0 < C_MP * M_g + 1 := by positivity
          have hmul : C_MP * M_g * (1 / (2 * (C_MP * M_g + 1))) =
              (C_MP * M_g) / (2 * (C_MP * M_g + 1)) := by ring
          rw [hmul, div_le_div_iff₀ (by positivity) two_pos]
          linarith
    have hlt_top :=
      eLpNorm_sub_reflectedFun_movingViolationSet_lt_top hn hb hlam_pos hu_cont hu_pos
    exact (movingViolationSet_eq_empty_of_eLpNorm_contraction hn2 lam hv_cont hlt_top hα_le
      hstep).2
  -- Contradict the definition of `lam₁ = movingPlaneCritParam v`.
  let S_crit : Set ℝ :=
    {lam : ℝ | 0 ≤ lam ∧ ∀ μ ≥ lam, ∀ x ∈ movingHalfSpace μ, v x ≤ reflectedFun μ v x}
  have hmem : lam₁ - ε ∈ S_crit := by
    refine ⟨by linarith [hε_half], fun μ hμ ↦ ?_⟩
    rcases le_or_gt μ lam₁ with hle_μ | hgt_μ
    · exact hmove μ ⟨hμ, hle_μ⟩
    · exact le_reflectedFun_of_gt_movingPlaneCritParam hn hb hf hu hgt_μ
  have hbdd : BddBelow S_crit := ⟨0, fun _ h ↦ h.1⟩
  have hle_inf : lam₁ ≤ lam₁ - ε := by
    change sInf S_crit ≤ lam₁ - ε
    exact csInf_le hbdd hmem
  linarith

end Papers.arxiv_2107_03902
