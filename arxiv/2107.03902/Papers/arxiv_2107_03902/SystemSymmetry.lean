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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Compact

/-!
# Section 4: Moving-Plane Lemmas 4.2 and 4.3 for the Integral System

This module formalizes the moving-plane start lemma, critical moving-plane parameter, and
critical-plane symmetry lemma of Section 4 (*Integral system*, lines 740–789) of Yating Niu,
*Liouville type theorem of integral equation with anisotropic structure* (`arXiv:2107.03902v2`),
under standard Lean axioms:

- **Lemma 4.2** (`\label{lem5}`, `lemma_4_2_system_moving_plane_start`): starting the moving planes
  for the Kelvin-transformed solution pair $(w, z)$ at sufficiently large $\lambda \ge \lambda_0$.
- The critical moving-plane parameter $\lambda_1$ (`systemMovingPlaneCritParam`) and continuity
  of the comparison inequalities $w \le w_\mu$, $z \le z_\mu$ down to $\mu = \lambda_1$.
- **Lemma 4.3** (`\label{lem6}`, `lemma_4_3_system_critical_symmetry`): if $\lambda_1 > 0$, then
  $w \equiv w_{\lambda_1}$ and $z \equiv z_{\lambda_1}$ on $\Sigma_{\lambda_1}$.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {n : ℕ}

/-! ### Lemma 4.2 (`\label{lem5}`): Starting the Moving Planes for the System -/

/-- **Lemma 4.2** (`\label{lem5}`, lines 740–769):
Under the conditions of Theorem 1.2 (`\label{thm1}`), there exists $\lambda_0 > 0$ such that for
all $\lambda \ge \lambda_0$, $w_\lambda(x) \ge w(x)$ and $z_\lambda(x) \ge z(x)$ for all
$x \in \Sigma_\lambda$, where $w = \text{anisotropicKelvin } b\, u$ and
$z = \text{anisotropicKelvin } b\, v$.

*Source correspondence*: Lemma 4.2 (`\label{lem5}`), lines 740–769 of `arXiv:2107.03902v2`. -/
theorem lemma_4_2_system_moving_plane_start [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    {f g : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : IsPositiveIntegralSystemSolution b f g u v) :
    ∃ lam₀ > 0, ∀ {lam : ℝ}, lam₀ ≤ lam →
      ∀ x ∈ movingHalfSpace lam,
        anisotropicKelvin b u x ≤ reflectedFun lam (anisotropicKelvin b u) x ∧
          anisotropicKelvin b v x ≤ reflectedFun lam (anisotropicKelvin b v) x := by
  have hn2 : 2 ≤ n := by omega
  have hwz_eq :
      SatisfiesKelvinIntegralSystem b (quotientNonlinearity n b f) (quotientNonlinearity n b g)
        (anisotropicKelvin b u) (anisotropicKelvin b v) :=
    satisfiesKelvinIntegralSystem_anisotropicKelvin hn hb huv
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def] at huv
  rcases huv with ⟨⟨hu_cont, hv_cont, _, _, _⟩, huv_pos⟩
  have hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x := fun x hx ↦ (huv_pos x hx).1
  have hv_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < v x := fun x hx ↦ (huv_pos x hx).2
  let w := anisotropicKelvin b u
  let z := anisotropicKelvin b v
  have hw_cont : ContinuousOn w (upperHalfSpace n) :=
    continuousOn_anisotropicKelvin_upperHalfSpace b hu_cont
  have hz_cont : ContinuousOn z (upperHalfSpace n) :=
    continuousOn_anisotropicKelvin_upperHalfSpace b hv_cont
  have hw_pos : ∀ x ∈ upperHalfSpace n, 0 < w x :=
    fun x hx ↦ anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hx
  have hz_pos : ∀ x ∈ upperHalfSpace n, 0 < z x :=
    fun x hx ↦ anisotropicKelvin_pos_of_mem_upperHalfSpace b hv_pos hx
  obtain ⟨c_u, hcu_pos, _, _, hbounds_u⟩ :=
    exists_anisotropicKelvin_bounds_of_norm_ge b one_pos hu_cont hu_pos
  obtain ⟨c_v, hcv_pos, _, _, hbounds_v⟩ :=
    exists_anisotropicKelvin_bounds_of_norm_ge b one_pos hv_cont hv_pos
  let M_h : ℝ := quotientNonlinearity n b f c_v
  let M_k : ℝ := quotientNonlinearity n b g c_u
  have hMh_nn : 0 ≤ M_h := quotientNonlinearity_nonneg hn hb hf hcv_pos
  have hMk_nn : 0 ≤ M_k := quotientNonlinearity_nonneg hn hb hg hcu_pos
  obtain ⟨C_SYS, hC_SYS_pos, hcontr⟩ := exists_system_movingPlane_hls_contraction (n := n) hn hb
  obtain ⟨C_w, hC_w_pos, hdecay_w⟩ :=
    exists_eLpNorm_anisotropicKelvin_movingHalfSpace_decay hn hb hu_cont hu_pos
  obtain ⟨C_z, hC_z_pos, hdecay_z⟩ :=
    exists_eLpNorm_anisotropicKelvin_movingHalfSpace_decay hn hb hv_cont hv_pos
  let lam₀ : ℝ := max 1 (2 * (C_SYS * M_h * M_k * C_w * C_z) + 1)
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨lam₀, hlam₀_pos, fun {lam} hlam ↦ ?_⟩
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam1
  have hlam_large : 2 * (C_SYS * M_h * M_k * C_w * C_z) ≤ lam := by
    have : 2 * (C_SYS * M_h * M_k * C_w * C_z) + 1 ≤ lam := (le_max_right _ _).trans hlam
    linarith
  have hMh_bound :
      ∀ y ∈ movingViolationSet lam z,
        quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ M_h := by
    intro y hy
    have hy_half : y ∈ movingHalfSpace lam := movingViolationSet_subset_movingHalfSpace lam z hy
    have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
    have hnorm : 1 ≤ ‖y‖ := hlam1.trans (norm_ge_of_mem_movingHalfSpace hy_half)
    exact quotientNonlinearity_anisotropicKelvin_le_of_le hcv_pos hf (hbounds_v y hy_up hnorm).1
  have hMk_bound :
      ∀ y ∈ movingViolationSet lam w,
        quotientNonlinearity n b g (w y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ M_k := by
    intro y hy
    have hy_half : y ∈ movingHalfSpace lam := movingViolationSet_subset_movingHalfSpace lam w hy
    have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
    have hnorm : 1 ≤ ‖y‖ := hlam1.trans (norm_ge_of_mem_movingHalfSpace hy_half)
    exact quotientNonlinearity_anisotropicKelvin_le_of_le hcu_pos hg (hbounds_u y hy_up hnorm).1
  obtain ⟨hstep_w, hstep_z⟩ :=
    hcontr hlam_pos hMh_nn hMk_nn hf hg hwz_eq hw_cont hz_cont hw_pos hz_pos hMh_bound hMk_bound
  have hle_w :
      eLpNorm (fun y ↦ w y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
        (volume.restrict (movingViolationSet lam w)) ≤
      ENNReal.ofReal (C_w * lam ^ (-1 : ℝ)) :=
    (eLpNorm_mono_measure _
      (Measure.restrict_mono (movingViolationSet_subset_movingHalfSpace lam w) le_rfl)).trans
      (hdecay_w hlam1)
  have hle_z :
      eLpNorm (fun y ↦ z y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
        (volume.restrict (movingViolationSet lam z)) ≤
      ENNReal.ofReal (C_z * lam ^ (-1 : ℝ)) :=
    (eLpNorm_mono_measure _
      (Measure.restrict_mono (movingViolationSet_subset_movingHalfSpace lam z) le_rfl)).trans
      (hdecay_z hlam1)
  have hα_le :
      ENNReal.ofReal (C_SYS * M_h * M_k) *
        eLpNorm (fun y ↦ w y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
          (volume.restrict (movingViolationSet lam w)) *
        eLpNorm (fun y ↦ z y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
          (volume.restrict (movingViolationSet lam z)) ≤
      ENNReal.ofReal (1 / 2) := by
    calc
      ENNReal.ofReal (C_SYS * M_h * M_k) *
          eLpNorm (fun y ↦ w y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam w)) *
          eLpNorm (fun y ↦ z y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam z)) ≤
        ENNReal.ofReal (C_SYS * M_h * M_k) *
          ENNReal.ofReal (C_w * lam ^ (-1 : ℝ)) *
          ENNReal.ofReal (C_z * lam ^ (-1 : ℝ)) := by gcongr
      _ = ENNReal.ofReal
            (C_SYS * M_h * M_k * (C_w * lam ^ (-1 : ℝ)) * (C_z * lam ^ (-1 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (1 / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_neg_one]
        have hinv_le : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam1
        have hprod_le :
            C_SYS * M_h * M_k * (C_w * lam⁻¹) * (C_z * lam⁻¹) ≤
              (C_SYS * M_h * M_k * C_w * C_z) / lam := by
          have hrew :
              C_SYS * M_h * M_k * (C_w * lam⁻¹) * (C_z * lam⁻¹) =
                ((C_SYS * M_h * M_k * C_w * C_z) / lam) * lam⁻¹ := by
            rw [div_eq_mul_inv]
            ring
          rw [hrew]
          exact mul_le_of_le_one_right (by positivity) hinv_le
        refine hprod_le.trans ?_
        rw [div_le_iff₀ hlam_pos]
        linarith
  have hlt_top_w :=
    eLpNorm_sub_reflectedFun_movingViolationSet_lt_top hn hb hlam_pos hu_cont hu_pos
  have hlt_top_z :=
    eLpNorm_sub_reflectedFun_movingViolationSet_lt_top hn hb hlam_pos hv_cont hv_pos
  have hw_le :=
    (movingViolationSet_eq_empty_of_eLpNorm_contraction hn2 lam hw_cont hlt_top_w hα_le hstep_w).2
  have hz_le :=
    (movingViolationSet_eq_empty_of_eLpNorm_contraction hn2 lam hz_cont hlt_top_z hα_le hstep_z).2
  exact fun x hx ↦ ⟨hw_le x hx, hz_le x hx⟩

/-! ### System Critical Moving-Plane Parameter $\lambda_1$ (Line 771) -/

/-- Critical moving-plane parameter $\lambda_1$ for the coupled system (line 771):
$$\lambda_1 = \inf \{ \lambda \ge 0 \mid \forall \mu \ge \lambda,\ \forall x \in \Sigma_\mu,\
  w(x) \le w_\mu(x) \land z(x) \le z_\mu(x) \}.$$ -/
noncomputable def systemMovingPlaneCritParam [NeZero n]
    (w z : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf {lam : ℝ | 0 ≤ lam ∧ ∀ μ ≥ lam, ∀ x ∈ movingHalfSpace μ,
    w x ≤ reflectedFun μ w x ∧ z x ≤ reflectedFun μ z x}

theorem systemMovingPlaneCritParam_def [NeZero n] (w z : EuclideanSpace ℝ (Fin n) → ℝ) :
    systemMovingPlaneCritParam w z =
      sInf {lam : ℝ | 0 ≤ lam ∧ ∀ μ ≥ lam, ∀ x ∈ movingHalfSpace μ,
        w x ≤ reflectedFun μ w x ∧ z x ≤ reflectedFun μ z x} := by rfl

theorem systemMovingPlaneCritParam_nonneg [NeZero n] (w z : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ systemMovingPlaneCritParam w z := by
  rw [systemMovingPlaneCritParam_def]
  exact Real.sInf_nonneg fun _ hlam ↦ hlam.1

theorem le_reflectedFun_of_systemMovingPlaneCritParam_lt [NeZero n]
    {w z : EuclideanSpace ℝ (Fin n) → ℝ}
    (hstart : ∃ lam₀ ≥ 0, ∀ μ ≥ lam₀, ∀ x ∈ movingHalfSpace μ,
      w x ≤ reflectedFun μ w x ∧ z x ≤ reflectedFun μ z x)
    {μ : ℝ} (hμ : systemMovingPlaneCritParam w z < μ) :
    ∀ x ∈ movingHalfSpace μ, w x ≤ reflectedFun μ w x ∧ z x ≤ reflectedFun μ z x := by
  rw [systemMovingPlaneCritParam_def] at hμ
  obtain ⟨lam₀, hlam₀_nn, hlam₀⟩ := hstart
  have hne :
      {lam : ℝ | 0 ≤ lam ∧ ∀ μ ≥ lam, ∀ x ∈ movingHalfSpace μ,
        w x ≤ reflectedFun μ w x ∧ z x ≤ reflectedFun μ z x}.Nonempty :=
    ⟨lam₀, hlam₀_nn, hlam₀⟩
  obtain ⟨lam, hlam_mem, hlam_lt⟩ := exists_lt_of_csInf_lt hne hμ
  exact hlam_mem.2 μ hlam_lt.le

private theorem continuous_reflectCoord1_left [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun μ : ℝ ↦ reflectCoord1 μ x) := by
  have hfun :
      (fun μ : ℝ ↦ reflectCoord1 μ x) =
        fun μ : ℝ ↦ reflectCoord1 0 x + (2 * μ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
    ext μ i
    rw [reflectCoord1_eq_zero_add_single, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    by_cases hi : i = 0
    · subst hi
      simp
    · simp [hi]
  rw [hfun]
  exact continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)

private theorem continuous_reflectCoord1_prod [NeZero n] :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ reflectCoord1 p.1 p.2) := by
  have hfun :
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ reflectCoord1 p.1 p.2) =
        fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          reflectCoord1 0 p.2 + (2 * p.1) • EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
    ext p i
    rw [reflectCoord1_eq_zero_add_single, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    by_cases hi : i = 0
    · subst hi
      simp
    · simp [hi]
  rw [hfun]
  exact ((continuous_reflectCoord1 0).comp continuous_snd).add
    ((continuous_const.mul continuous_fst).smul continuous_const)

theorem le_reflectedFun_at_systemMovingPlaneCritParam [NeZero n] (hn : 2 ≤ n)
    {w z : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_cont : ContinuousOn w (upperHalfSpace n))
    (hz_cont : ContinuousOn z (upperHalfSpace n))
    (hstart : ∃ lam₀ ≥ 0, ∀ μ ≥ lam₀, ∀ x ∈ movingHalfSpace μ,
      w x ≤ reflectedFun μ w x ∧ z x ≤ reflectedFun μ z x) :
    ∀ x ∈ movingHalfSpace (systemMovingPlaneCritParam w z),
      w x ≤ reflectedFun (systemMovingPlaneCritParam w z) w x ∧
        z x ≤ reflectedFun (systemMovingPlaneCritParam w z) z x := by
  let lam₁ := systemMovingPlaneCritParam w z
  intro x hx
  change w x ≤ reflectedFun lam₁ w x ∧ z x ≤ reflectedFun lam₁ z x
  have hx_up : x ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam₁ hx
  have hx0 : lam₁ ≤ x 0 := (mem_movingHalfSpace_iff.mp hx).2
  rcases eq_or_lt_of_le hx0 with hEq | hlt
  · have href : reflectCoord1 lam₁ x = x := by
      ext i
      by_cases hi : i = 0
      · subst hi
        simp [← hEq]
        ring
      · simp [hi]
    rw [reflectedFun_apply, reflectedFun_apply, href]
    exact ⟨le_rfl, le_rfl⟩
  · have hmem_nhds : Ioo lam₁ (x 0) ∈ 𝓝[>] lam₁ :=
      Ioo_mem_nhdsGT hlt
    have hev : ∀ᶠ μ in 𝓝[>] lam₁, w x ≤ reflectedFun μ w x ∧ z x ≤ reflectedFun μ z x := by
      filter_upwards [hmem_nhds] with μ hμ
      have hx_μ : x ∈ movingHalfSpace μ :=
        mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hx_up, hμ.2.le⟩
      exact le_reflectedFun_of_systemMovingPlaneCritParam_lt hstart hμ.1 x hx_μ
    have hcomp_w : Continuous (fun μ : ℝ ↦ reflectedFun μ w x) := by
      have hfun : (fun μ : ℝ ↦ reflectedFun μ w x) = w ∘ fun μ : ℝ ↦ reflectCoord1 μ x :=
        funext fun μ ↦ reflectedFun_apply μ w x
      rw [hfun]
      exact hw_cont.comp_continuous (continuous_reflectCoord1_left x) fun μ ↦
        reflectCoord1_mem_upperHalfSpace hn μ hx_up
    have hcomp_z : Continuous (fun μ : ℝ ↦ reflectedFun μ z x) := by
      have hfun : (fun μ : ℝ ↦ reflectedFun μ z x) = z ∘ fun μ : ℝ ↦ reflectCoord1 μ x :=
        funext fun μ ↦ reflectedFun_apply μ z x
      rw [hfun]
      exact hz_cont.comp_continuous (continuous_reflectCoord1_left x) fun μ ↦
        reflectCoord1_mem_upperHalfSpace hn μ hx_up
    have htend_w : Tendsto (fun μ : ℝ ↦ reflectedFun μ w x) (𝓝[>] lam₁)
        (𝓝 (reflectedFun lam₁ w x)) :=
      hcomp_w.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend_z : Tendsto (fun μ : ℝ ↦ reflectedFun μ z x) (𝓝[>] lam₁)
        (𝓝 (reflectedFun lam₁ z x)) :=
      hcomp_z.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ⟨ge_of_tendsto htend_w (hev.mono fun _ h ↦ h.1),
      ge_of_tendsto htend_z (hev.mono fun _ h ↦ h.2)⟩

theorem le_reflectedFun_of_systemMovingPlaneCritParam_le [NeZero n] (hn : 2 ≤ n)
    {w z : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_cont : ContinuousOn w (upperHalfSpace n))
    (hz_cont : ContinuousOn z (upperHalfSpace n))
    (hstart : ∃ lam₀ ≥ 0, ∀ μ ≥ lam₀, ∀ x ∈ movingHalfSpace μ,
      w x ≤ reflectedFun μ w x ∧ z x ≤ reflectedFun μ z x)
    {μ : ℝ} (hμ : systemMovingPlaneCritParam w z ≤ μ) :
    ∀ x ∈ movingHalfSpace μ, w x ≤ reflectedFun μ w x ∧ z x ≤ reflectedFun μ z x := by
  rcases eq_or_lt_of_le hμ with rfl | hlt
  · exact le_reflectedFun_at_systemMovingPlaneCritParam hn hw_cont hz_cont hstart
  · exact le_reflectedFun_of_systemMovingPlaneCritParam_lt hstart hlt

/-! ### Helper Lemmas for Lemma 4.3 (`\label{lem6}`) -/

private theorem forall_pos_of_isPositiveIntegralSystemSolution [NeZero n] (hn : 3 ≤ n)
    {b : ℝ} (hb : 0 < b) {f g : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : IsPositiveIntegralSystemSolution b f g u v) :
    (∀ t > 0, 0 < f t) ∧ (∀ t > 0, 0 < g t) := by
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def] at huv
  rcases huv with ⟨⟨_, _, _, hu_eq, hv_eq⟩, huv_pos⟩
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx n) (1 : ℝ)
  have hx₀_up : x₀ ∈ upperHalfSpace n := by
    rw [mem_upperHalfSpace_iff]
    simp [x₀]
  have hx₀_cl : x₀ ∈ closedUpperHalfSpace n := upperHalfSpace_subset_closedUpperHalfSpace hx₀_up
  constructor
  · rcases eq_zero_or_forall_pos_of_isAdmissibleNonlinearity hn hb hf with hf0 | hf_pos
    · exfalso
      have hux₀_pos : 0 < u x₀ := (huv_pos x₀ hx₀_cl).1
      have hux₀_eq : u x₀ = 0 := by
        rw [(hu_eq x₀ hx₀_up).2]
        have hzero :
            EqOn (fun y ↦ greenKernelK b x₀ y * y (lastIdx n) ^ b * f (v y)) (fun _ ↦ (0 : ℝ))
              (upperHalfSpace n) := by
          intro y hy
          have hvy_pos : 0 < v y :=
            (huv_pos y (upperHalfSpace_subset_closedUpperHalfSpace hy)).2
          simp [hf0 (v y) hvy_pos.le]
        rw [setIntegral_congr_fun measurableSet_upperHalfSpace hzero, integral_zero]
      linarith
    · exact hf_pos
  · rcases eq_zero_or_forall_pos_of_isAdmissibleNonlinearity hn hb hg with hg0 | hg_pos
    · exfalso
      have hvx₀_pos : 0 < v x₀ := (huv_pos x₀ hx₀_cl).2
      have hvx₀_eq : v x₀ = 0 := by
        rw [(hv_eq x₀ hx₀_up).2]
        have hzero :
            EqOn (fun y ↦ greenKernelK b x₀ y * y (lastIdx n) ^ b * g (u y)) (fun _ ↦ (0 : ℝ))
              (upperHalfSpace n) := by
          intro y hy
          have huy_pos : 0 < u y :=
            (huv_pos y (upperHalfSpace_subset_closedUpperHalfSpace hy)).1
          simp [hg0 (u y) huy_pos.le]
        rw [setIntegral_congr_fun measurableSet_upperHalfSpace hzero, integral_zero]
      linarith
    · exact hg_pos

private theorem strict_lt_interior_of_component_eq [NeZero n] (hn : 3 ≤ n) {b lam : ℝ}
    (hb : 0 < b) (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) (hf_pos : ∀ t > 0, 0 < f t)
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
    (hz_le : ∀ y ∈ movingHalfSpace lam, z y ≤ reflectedFun lam z y)
    (hstrict_pt : ∃ y₀ ∈ movingHalfSpace lam, z y₀ < reflectedFun lam z y₀) :
    ∀ x ∈ upperHalfSpace n, lam < x 0 → w x < reflectedFun lam w x := by
  have hn2 : 2 ≤ n := by omega
  let h := quotientNonlinearity n b f
  obtain ⟨y₀, hy₀_half, hy₀_lt⟩ := hstrict_pt
  have hy₀_up : y₀ ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy₀_half
  have hy₀_gt : lam < y₀ 0 := by
    refine lt_of_le_of_ne (mem_movingHalfSpace_iff.mp hy₀_half).2 ?_
    intro hEq
    have href : reflectCoord1 lam y₀ = y₀ := by
      ext i
      by_cases hi : i = 0
      · subst hi
        simp [← hEq]
        ring
      · simp [hi]
    rw [reflectedFun_apply, href] at hy₀_lt
    exact lt_irrefl _ hy₀_lt
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ upperHalfSpace n | lam < y 0 ∧ z y < reflectedFun lam z y}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {y : EuclideanSpace ℝ (Fin n) | lam < y 0} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    have h2 :
        IsOpen (upperHalfSpace n ∩ (fun y ↦ reflectedFun lam z y - z y) ⁻¹' Ioi 0) :=
      ((continuousOn_reflectedFun hn2 lam hz_cont).sub hz_cont).isOpen_inter_preimage
        isOpen_upperHalfSpace isOpen_Ioi
    convert h1.inter h2 using 1
    ext y
    simp only [U, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos]
    tauto
  have hU_ne : U.Nonempty := ⟨y₀, hy₀_up, hy₀_gt, hy₀_lt⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  intro x hx_up hx0
  have hx_half : x ∈ movingHalfSpace lam :=
    mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hx_up, hx0.le⟩
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) * y (lastIdx n) ^ b *
      (kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y))
  have hΦ_int : IntegrableOn Φ (movingHalfSpace lam) volume :=
    integrableOn_movingHalfSpace_component_reflection_diff hn2 b lam h w z hw hx_up
  have hEq := component_reflection_identity hn b lam h w z hw hx_up
  have hae_ne_x : ∀ᵐ y ∂volume, y ≠ x := compl_mem_ae_iff.mpr (measure_singleton x)
  have hnn : 0 ≤ᵐ[volume.restrict (movingHalfSpace lam)] (fun y ↦ -Φ y) := by
    filter_upwards [ae_restrict_of_ae hae_ne_x,
      ae_restrict_mem (measurableSet_movingHalfSpace lam)] with y hyx hy_half
    have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
    have hK_nn : 0 ≤ greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y :=
      sub_nonneg.mpr (greenKernelK_reflectCoord1_le hn hb hx_half hy_half hyx.symm)
    have hyn_nn : 0 ≤ y (lastIdx n) ^ b :=
      Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy_up).le b
    have hy_not : y ∉ movingViolationSet lam z := by
      intro hmem
      exact not_lt_of_ge (hz_le y hy_half) (mem_movingViolationSet_iff.mp hmem).2
    have hsrc_le : kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y) ≤ 0 :=
      sub_nonpos.mpr (kelvinSourceTerm_le_on_compl_movingViolationSet hn hb hlam hf
        hy_half hy_not (hz_pos y hy_up))
    have hΦ_nonpos : Φ y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK_nn hyn_nn) hsrc_le
    exact neg_nonneg.mpr hΦ_nonpos
  have hU_sub_half : U \ {x} ⊆ movingHalfSpace lam := fun y hy ↦
    mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hy.1.1, hy.1.2.1.le⟩
  have hU_sub_supp : U \ {x} ⊆ Function.support (fun y ↦ -Φ y) := by
    intro y hy
    have hy_up : y ∈ upperHalfSpace n := hy.1.1
    have hy0 : lam < y 0 := hy.1.2.1
    have hy_lt : z y < reflectedFun lam z y := hy.1.2.2
    have hyx : y ≠ x := hy.2
    have hy_half : y ∈ movingHalfSpace lam := hU_sub_half hy
    have hK_pos : 0 < greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y :=
      sub_pos.mpr (greenKernelK_reflectCoord1_lt hn hb hx_half hy_half hx0 hy0 hyx.symm)
    have hyn_pos : 0 < y (lastIdx n) ^ b :=
      Real.rpow_pos_of_pos (mem_upperHalfSpace_iff.mp hy_up) b
    have hsrc_lt : kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y) < 0 :=
      sub_neg.mpr (kelvinSourceTerm_lt_of_lt_on_movingHalfSpace hn hb hlam hf hf_pos
        hy_half hy0 (hz_pos y hy_up) hy_lt)
    have hneg_pos : 0 < -Φ y := by
      have hΦ_neg : Φ y < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hK_pos hyn_pos) hsrc_lt
      linarith
    exact hneg_pos.ne'
  have hsupp_pos : 0 < (volume.restrict (movingHalfSpace lam))
      (Function.support (fun y ↦ -Φ y)) := by
    have hvol_diff : volume (U \ {x}) = volume U :=
      measure_sdiff_null (measure_singleton x)
    calc
      (0 : ℝ≥0∞) < volume U := hU_pos
      _ = volume (U \ {x}) := hvol_diff.symm
      _ = (volume.restrict (movingHalfSpace lam)) (U \ {x}) := by
        rw [Measure.restrict_apply ((hU_open.sdiff isClosed_singleton).measurableSet),
          inter_eq_left.mpr hU_sub_half]
      _ ≤ (volume.restrict (movingHalfSpace lam)) (Function.support (fun y ↦ -Φ y)) :=
        measure_mono hU_sub_supp
  have hint_pos : 0 < ∫ y in movingHalfSpace lam, (-Φ y) :=
    (integral_pos_iff_support_of_nonneg_ae hnn hΦ_int.neg).mpr hsupp_pos
  rw [integral_neg] at hint_pos
  have hdiff_neg : w x - reflectedFun lam w x < 0 := by
    rw [hEq]
    linarith
  linarith

private theorem exists_eps_eLpNorm_movingViolationSet_le [NeZero n] (hn : 3 ≤ n)
    {b lam₁ δ : ℝ} (hb : 0 < b) (hlam1 : 0 < lam₁) (hδ : 0 < δ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x)
    (hstrict : ∀ x ∈ upperHalfSpace n, lam₁ < x 0 →
      anisotropicKelvin b u x < reflectedFun lam₁ (anisotropicKelvin b u) x) :
    ∃ ε > 0, ε < lam₁ / 2 ∧ ∀ lam ∈ Icc (lam₁ - ε) lam₁,
      eLpNorm (fun y ↦ (anisotropicKelvin b u y) ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
        (volume.restrict (movingViolationSet lam (anisotropicKelvin b u))) ≤
      ENNReal.ofReal δ := by
  have hn2 : 2 ≤ n := by omega
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let w := anisotropicKelvin b u
  have hw_cont : ContinuousOn w (upperHalfSpace n) :=
    continuousOn_anisotropicKelvin_upperHalfSpace b hu_cont
  have hw_pos : ∀ x ∈ upperHalfSpace n, 0 < w x :=
    fun x hx ↦ anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hx
  let r : ℝ := lam₁ / 4
  have hr_pos : 0 < r := by positivity
  let Ω : Set (EuclideanSpace ℝ (Fin n)) := upperHalfSpace n \ Metric.closedBall 0 r
  have hΩ_meas : MeasurableSet Ω := measurableSet_upperHalfSpace.diff measurableSet_closedBall
  let φ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (w y ^ (critExp n b - 1)) ^ ((n : ℝ) / 2)
  have hφ_int : IntegrableOn φ Ω volume :=
    integrableOn_anisotropicKelvin_rpow_critExp_sub_one_dim_half hn hb hr_pos hu_cont hu_pos
  let a : ℕ → ℝ := fun k ↦ lam₁ - lam₁ / (2 * ((k : ℝ) + 2))
  let K : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + lam₁ + 1) ∩
      {x | 1 / ((k : ℝ) + 1) ≤ x (lastIdx n)} ∩
      {x | lam₁ + 1 / ((k : ℝ) + 1) ≤ x 0}
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ movingHalfSpace (a k) \ K k
  have ha_ge : ∀ k : ℕ, 3 * lam₁ / 4 ≤ a k := by
    intro k
    have hk : (4 : ℝ) ≤ 2 * ((k : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : lam₁ / (2 * ((k : ℝ) + 2)) ≤ lam₁ / 4 :=
      div_le_div_of_nonneg_left hlam1.le (by norm_num) hk
    dsimp [a]
    linarith
  have hK_compact : ∀ k : ℕ, IsCompact (K k) := fun k ↦
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + lam₁ + 1)).inter_right
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ (lastIdx n)))).inter_right
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))
  have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := fun k ↦
    (measurableSet_movingHalfSpace (a k)).diff (hK_compact k).isClosed.measurableSet
  have hB_sub : ∀ k : ℕ, B k ⊆ Ω := fun k ↦ by
    have hlt : r < a k := by
      dsimp [r]
      linarith [ha_ge k]
    exact sdiff_subset.trans (movingHalfSpace_subset_diff_closedBall hlt)
  have ha_tendsto : Tendsto a atTop (𝓝 lam₁) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ ?_
      dsimp only [Function.comp_apply]
      push_cast
      ring_nf
    have h2 : Tendsto (fun k : ℕ ↦ lam₁ / (2 * ((k : ℝ) + 2))) atTop (𝓝 0) := by
      have hrew : (fun k : ℕ ↦ lam₁ / (2 * ((k : ℝ) + 2))) =
          fun k : ℕ ↦ (lam₁ / 2) * (1 / ((k : ℝ) + 2)) := by
        ext k
        rw [div_eq_mul_inv, mul_inv]
        ring
      rw [hrew]
      simpa using h1.const_mul (lam₁ / 2)
    simpa [a] using tendsto_const_nhds.sub h2
  have hlim_ae :
      ∀ᵐ y ∂(volume.restrict Ω), Tendsto (fun k ↦ (B k).indicator φ y) atTop (𝓝 0) := by
    have hae_not_hyp : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, y ∉ movingHyperplane lam₁ :=
      compl_mem_ae_iff.mpr (volume_movingHyperplane (n := n) lam₁)
    filter_upwards [ae_restrict_of_ae hae_not_hyp, ae_restrict_mem hΩ_meas] with y hy_nhyp hy_Ω
    have hy_up : y ∈ upperHalfSpace n := hy_Ω.1
    have hyn_pos : 0 < y (lastIdx n) := mem_upperHalfSpace_iff.mp hy_up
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
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / y (lastIdx n))
      obtain ⟨N₃, hN₃⟩ := exists_nat_gt (1 / (y 0 - lam₁))
      let N := max N₁ (max N₂ N₃)
      have hev : ∀ᶠ k in atTop, y ∈ K k := by
        refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
        have hk1 : (N₁ : ℝ) ≤ (k : ℝ) :=
          Nat.cast_le.mpr ((le_max_left _ _).trans hk)
        have hk2 : (N₂ : ℝ) ≤ (k : ℝ) :=
          Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hk)
        have hk3 : (N₃ : ℝ) ≤ (k : ℝ) :=
          Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hk)
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [mem_closedBall_zero_iff]
          linarith
        · change 1 / ((k : ℝ) + 1) ≤ y (lastIdx n)
          rw [div_le_iff₀ hk1_pos]
          have hlt2 : 1 / y (lastIdx n) < (k : ℝ) + 1 := by linarith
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
      MeasureTheory.tendsto_integral_of_dominated_convergence (μ := volume.restrict Ω)
        (F := fun k y ↦ (B k).indicator φ y) (f := fun _ ↦ (0 : ℝ)) (bound := φ)
        (fun k ↦ hφ_int.aestronglyMeasurable.indicator (hB_meas k))
        hφ_int
        (fun k ↦ by
          filter_upwards [ae_restrict_mem hΩ_meas] with y hy
          have hφy_nn : 0 ≤ φ y :=
            Real.rpow_nonneg (Real.rpow_nonneg (hw_pos y hy.1).le _) _
          by_cases hyB : y ∈ B k
          · rw [indicator_of_mem hyB, Real.norm_of_nonneg hφy_nn]
          · rw [indicator_of_notMem hyB, norm_zero]
            exact hφy_nn)
        hlim_ae
    rw [integral_zero] at hdom
    refine hdom.congr fun k ↦ ?_
    rw [setIntegral_indicator (hB_meas k), inter_eq_right.mpr (hB_sub k)]
  let η : ℝ := δ ^ ((n : ℝ) / 2)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hδ _
  obtain ⟨k, hk_int⟩ := (hint_tendsto.eventually (Iio_mem_nhds hη_pos)).exists
  -- Tube lemma on {lam₁} ×ˢ K k
  let G : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ reflectedFun p.1 w p.2 - w p.2
  have hG_cont : ContinuousOn G (univ ×ˢ upperHalfSpace n) := by
    have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ reflectedFun p.1 w p.2)
        (univ ×ˢ upperHalfSpace n) := by
      have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ reflectedFun p.1 w p.2) =
          w ∘ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ reflectCoord1 p.1 p.2 :=
        funext fun p ↦ reflectedFun_apply p.1 w p.2
      rw [hfun]
      exact hw_cont.comp continuous_reflectCoord1_prod.continuousOn fun p hp ↦
        reflectCoord1_mem_upperHalfSpace hn2 p.1 hp.2
    have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ w p.2)
        (univ ×ˢ upperHalfSpace n) :=
      hw_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    exact h1.sub h2
  have hW_open : IsOpen ((univ ×ˢ upperHalfSpace n) ∩ G ⁻¹' Ioi 0) :=
    hG_cont.isOpen_inter_preimage (isOpen_univ.prod isOpen_upperHalfSpace) isOpen_Ioi
  have hprod_sub : ({lam₁} : Set ℝ) ×ˢ K k ⊆ (univ ×ˢ upperHalfSpace n) ∩ G ⁻¹' Ioi 0 := by
    rintro ⟨μ, x⟩ ⟨hμ, hxK⟩
    have hμ_eq : μ = lam₁ := mem_singleton_iff.mp hμ
    have hx_up : x ∈ upperHalfSpace n := by
      rw [mem_upperHalfSpace_iff]
      have h1 : 1 / ((k : ℝ) + 1) ≤ x (lastIdx n) := hxK.1.2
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
  let ε : ℝ := min (δ₁ / 2) (lam₁ / (2 * ((k : ℝ) + 2)))
  have hε_pos : 0 < ε := lt_min (half_pos hδ₁_pos) (by positivity)
  have hε_lt : ε < lam₁ / 2 := by
    calc
      ε ≤ lam₁ / (2 * ((k : ℝ) + 2)) := min_le_right _ _
      _ < lam₁ / 2 := by
        refine div_lt_div_of_pos_left hlam1 two_pos ?_
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
  refine ⟨ε, hε_pos, hε_lt, fun lam hlam ↦ ?_⟩
  have hlam_mem_U : lam ∈ U_lam := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlam.2)]
    have hle1 : lam₁ - lam ≤ ε := by linarith [hlam.1]
    have hle2 : ε ≤ δ₁ / 2 := min_le_left _ _
    linarith
  have ha_le_lam : a k ≤ lam := by
    have hle2 : ε ≤ lam₁ / (2 * ((k : ℝ) + 2)) := min_le_right _ _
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
    have hmem_G : (lam, y) ∈ G ⁻¹' Ioi 0 := (htube hmem_prod).2
    have hpos_G : 0 < G (lam, y) := mem_Ioi.mp (mem_preimage.mp hmem_G)
    have hlt_y : reflectedFun lam w y < w y := (mem_movingViolationSet_iff.mp hy).2
    dsimp only [G] at hpos_G
    linarith
  have hS_meas : MeasurableSet (movingViolationSet lam w) :=
    measurableSet_movingViolationSet hn2 lam hw_cont
  have hS_sub_Ω : movingViolationSet lam w ⊆ Ω := hS_sub_B.trans (hB_sub k)
  have hp0 : ((n : ℝ≥0∞) / 2) ≠ 0 := by
    refine ENNReal.div_ne_zero.mpr ⟨?_, by norm_num⟩
    exact Nat.cast_ne_zero.mpr (by omega)
  have hpt : ((n : ℝ≥0∞) / 2) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top n) (by norm_num)
  have htoReal : ((n : ℝ≥0∞) / 2).toReal = (n : ℝ) / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  have hψ_cont : ContinuousOn (fun y ↦ w y ^ (critExp n b - 1)) (movingViolationSet lam w) :=
    (hw_cont.mono (hS_sub_Ω.trans sdiff_subset)).rpow_const fun y hy ↦
      Or.inl (hw_pos y (hS_sub_Ω hy).1).ne'
  have hφ_int_S :
      IntegrableOn (fun y ↦ (w y ^ (critExp n b - 1)) ^ ((n : ℝ≥0∞) / 2).toReal)
        (movingViolationSet lam w) volume := by
    rw [htoReal]
    exact hφ_int.mono_set hS_sub_Ω
  rw [eLpNorm_restrict_eq_ofReal_setIntegral_rpow hS_meas hp0 hpt
    (hψ_cont.aestronglyMeasurable hS_meas)
    (fun y hy ↦ Real.rpow_nonneg (hw_pos y (hS_sub_Ω hy).1).le _) hφ_int_S,
    htoReal, one_div_div]
  have hint_le : (∫ y in movingViolationSet lam w, φ y) ≤ η := by
    have hmono : (∫ y in movingViolationSet lam w, φ y) ≤ ∫ y in B k, φ y :=
      setIntegral_mono_set (hφ_int.mono_set (hB_sub k))
        (ae_restrict_of_forall_mem (hB_meas k) fun y hy ↦
          Real.rpow_nonneg (Real.rpow_nonneg (hw_pos y (hB_sub k hy).1).le _) _)
        (Eventually.of_forall hS_sub_B)
    exact hmono.trans hk_int.le
  have hRHS_eq : (ENNReal.ofReal η) ^ (2 / (n : ℝ)) = ENNReal.ofReal δ := by
    rw [ENNReal.ofReal_rpow_of_pos hη_pos]
    congr 1
    dsimp [η]
    rw [← Real.rpow_mul hδ.le]
    have hexp : (n : ℝ) / 2 * (2 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
    rw [hexp, Real.rpow_one]
  rw [← hRHS_eq]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_le) (by positivity)

/-! ### Lemma 4.3 (`\label{lem6}`): Symmetry at the Critical Plane $\lambda_1 > 0$ -/

/-- **Lemma 4.3** (`\label{lem6}`, lines 772–789):
Under the conditions of Theorem 1.2 (`\label{thm1}`), if the critical moving-plane parameter
$\lambda_1 = \text{systemMovingPlaneCritParam } w\, z$ is strictly positive, then
$w(x) = w_{\lambda_1}(x)$ and $z(x) = z_{\lambda_1}(x)$ for all $x \in \Sigma_{\lambda_1}$, where
$w = \text{anisotropicKelvin } b\, u$ and $z = \text{anisotropicKelvin } b\, v$.

*Source correspondence*: Lemma 4.3 (`\label{lem6}`), lines 772–789 of `arXiv:2107.03902v2`. -/
theorem lemma_4_3_system_critical_symmetry [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    {f g : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : IsPositiveIntegralSystemSolution b f g u v)
    (hlam1 : 0 < systemMovingPlaneCritParam (anisotropicKelvin b u) (anisotropicKelvin b v)) :
    ∀ x ∈ movingHalfSpace
        (systemMovingPlaneCritParam (anisotropicKelvin b u) (anisotropicKelvin b v)),
      anisotropicKelvin b u x =
          reflectedFun
            (systemMovingPlaneCritParam (anisotropicKelvin b u) (anisotropicKelvin b v))
            (anisotropicKelvin b u) x ∧
        anisotropicKelvin b v x =
          reflectedFun
            (systemMovingPlaneCritParam (anisotropicKelvin b u) (anisotropicKelvin b v))
            (anisotropicKelvin b v) x := by
  have hn2 : 2 ≤ n := by omega
  let w := anisotropicKelvin b u
  let z := anisotropicKelvin b v
  let lam₁ := systemMovingPlaneCritParam w z
  change 0 < lam₁ at hlam1
  change ∀ x ∈ movingHalfSpace lam₁, w x = reflectedFun lam₁ w x ∧ z x = reflectedFun lam₁ z x
  have hwz_eq :
      SatisfiesKelvinIntegralSystem b (quotientNonlinearity n b f) (quotientNonlinearity n b g)
        w z :=
    satisfiesKelvinIntegralSystem_anisotropicKelvin hn hb huv
  obtain ⟨hf_pos, hg_pos⟩ := forall_pos_of_isPositiveIntegralSystemSolution hn hb hf hg huv
  obtain ⟨lam₀, hlam₀_pos, hstart_raw⟩ := lemma_4_2_system_moving_plane_start hn hb hf hg huv
  have hstart : ∃ lam₀ ≥ 0, ∀ μ ≥ lam₀, ∀ x ∈ movingHalfSpace μ,
      w x ≤ reflectedFun μ w x ∧ z x ≤ reflectedFun μ z x :=
    ⟨lam₀, hlam₀_pos.le, fun _ hμ ↦ hstart_raw hμ⟩
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def] at huv
  rcases huv with ⟨⟨hu_cont, hv_cont, _, _, _⟩, huv_pos⟩
  have hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x := fun x hx ↦ (huv_pos x hx).1
  have hv_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < v x := fun x hx ↦ (huv_pos x hx).2
  have hw_cont : ContinuousOn w (upperHalfSpace n) :=
    continuousOn_anisotropicKelvin_upperHalfSpace b hu_cont
  have hz_cont : ContinuousOn z (upperHalfSpace n) :=
    continuousOn_anisotropicKelvin_upperHalfSpace b hv_cont
  have hw_pos : ∀ x ∈ upperHalfSpace n, 0 < w x :=
    fun x hx ↦ anisotropicKelvin_pos_of_mem_upperHalfSpace b hu_pos hx
  have hz_pos : ∀ x ∈ upperHalfSpace n, 0 < z x :=
    fun x hx ↦ anisotropicKelvin_pos_of_mem_upperHalfSpace b hv_pos hx
  have hle_at_lam1 :=
    le_reflectedFun_at_systemMovingPlaneCritParam hn2 hw_cont hz_cont hstart
  have hle_ge_lam1 : ∀ μ ≥ lam₁, ∀ x ∈ movingHalfSpace μ,
      w x ≤ reflectedFun μ w x ∧ z x ≤ reflectedFun μ z x :=
    fun _ hμ ↦ le_reflectedFun_of_systemMovingPlaneCritParam_le hn2 hw_cont hz_cont hstart hμ
  by_contra hnot
  push Not at hnot
  obtain ⟨x₀, hx₀_half, hx₀_ne⟩ := hnot
  have hx₀_le := hle_at_lam1 x₀ hx₀_half
  have hlt_or : w x₀ < reflectedFun lam₁ w x₀ ∨ z x₀ < reflectedFun lam₁ z x₀ := by
    by_cases hw_eq : w x₀ = reflectedFun lam₁ w x₀
    · exact Or.inr (lt_of_le_of_ne hx₀_le.2 (hx₀_ne hw_eq))
    · exact Or.inl (lt_of_le_of_ne hx₀_le.1 hw_eq)
  have hx₀_up : x₀ ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam₁ hx₀_half
  have hx₀_gt : lam₁ < x₀ 0 := by
    refine lt_of_le_of_ne (mem_movingHalfSpace_iff.mp hx₀_half).2 ?_
    intro hEq
    have href : reflectCoord1 lam₁ x₀ = x₀ := by
      ext i
      by_cases hi : i = 0
      · subst hi
        simp [← hEq]
        ring
      · simp [hi]
    rcases hlt_or with h | h <;> rw [reflectedFun_apply, href] at h <;> exact lt_irrefl _ h
  have hwz_pair := (satisfiesKelvinIntegralSystem_def b (quotientNonlinearity n b f)
    (quotientNonlinearity n b g) w z).mp hwz_eq
  have hstrict_both :
      (∀ x ∈ upperHalfSpace n, lam₁ < x 0 → w x < reflectedFun lam₁ w x) ∧
        (∀ x ∈ upperHalfSpace n, lam₁ < x 0 → z x < reflectedFun lam₁ z x) := by
    rcases hlt_or with hw_lt | hz_lt
    · have hz_strict : ∀ x ∈ upperHalfSpace n, lam₁ < x 0 → z x < reflectedFun lam₁ z x :=
        strict_lt_interior_of_component_eq hn hb hlam1 hg hg_pos hwz_pair.2 hw_cont hw_pos
          (fun y hy ↦ (hle_at_lam1 y hy).1) ⟨x₀, hx₀_half, hw_lt⟩
      have hw_strict : ∀ x ∈ upperHalfSpace n, lam₁ < x 0 → w x < reflectedFun lam₁ w x :=
        strict_lt_interior_of_component_eq hn hb hlam1 hf hf_pos hwz_pair.1 hz_cont hz_pos
          (fun y hy ↦ (hle_at_lam1 y hy).2) ⟨x₀, hx₀_half, hz_strict x₀ hx₀_up hx₀_gt⟩
      exact ⟨hw_strict, hz_strict⟩
    · have hw_strict : ∀ x ∈ upperHalfSpace n, lam₁ < x 0 → w x < reflectedFun lam₁ w x :=
        strict_lt_interior_of_component_eq hn hb hlam1 hf hf_pos hwz_pair.1 hz_cont hz_pos
          (fun y hy ↦ (hle_at_lam1 y hy).2) ⟨x₀, hx₀_half, hz_lt⟩
      have hz_strict : ∀ x ∈ upperHalfSpace n, lam₁ < x 0 → z x < reflectedFun lam₁ z x :=
        strict_lt_interior_of_component_eq hn hb hlam1 hg hg_pos hwz_pair.2 hw_cont hw_pos
          (fun y hy ↦ (hle_at_lam1 y hy).1) ⟨x₀, hx₀_half, hw_strict x₀ hx₀_up hx₀_gt⟩
      exact ⟨hw_strict, hz_strict⟩
  let r : ℝ := lam₁ / 4
  have hr_pos : 0 < r := by positivity
  obtain ⟨c_u, hcu_pos, _, _, hbounds_u⟩ :=
    exists_anisotropicKelvin_bounds_of_norm_ge b hr_pos hu_cont hu_pos
  obtain ⟨c_v, hcv_pos, _, _, hbounds_v⟩ :=
    exists_anisotropicKelvin_bounds_of_norm_ge b hr_pos hv_cont hv_pos
  let M_h : ℝ := quotientNonlinearity n b f c_v
  let M_k : ℝ := quotientNonlinearity n b g c_u
  have hMh_nn : 0 ≤ M_h := quotientNonlinearity_nonneg hn hb hf hcv_pos
  have hMk_nn : 0 ≤ M_k := quotientNonlinearity_nonneg hn hb hg hcu_pos
  obtain ⟨C_SYS, hC_SYS_pos, hcontr⟩ := exists_system_movingPlane_hls_contraction (n := n) hn hb
  let A : ℝ := C_SYS * M_h * M_k
  have hA_nn : 0 ≤ A := by positivity
  let δ : ℝ := 1 / (2 * (A + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨ε_w, hεw_pos, hεw_lt, hnorm_w⟩ :=
    exists_eps_eLpNorm_movingViolationSet_le hn hb hlam1 hδ_pos hu_cont hu_pos hstrict_both.1
  obtain ⟨ε_z, hεz_pos, hεz_lt, hnorm_z⟩ :=
    exists_eps_eLpNorm_movingViolationSet_le hn hb hlam1 hδ_pos hv_cont hv_pos hstrict_both.2
  let ε : ℝ := min ε_w ε_z
  have hε_pos : 0 < ε := lt_min hεw_pos hεz_pos
  have hε_lt : ε < lam₁ / 2 := lt_of_le_of_lt (min_le_left _ _) hεw_lt
  have hpush : ∀ lam ∈ Icc (lam₁ - ε) lam₁,
      ∀ x ∈ movingHalfSpace lam, w x ≤ reflectedFun lam w x ∧ z x ≤ reflectedFun lam z x := by
    intro lam hlam
    have hlam_pos : 0 < lam := by linarith [hlam.1]
    have hr_le_lam : r ≤ lam := by
      dsimp [r]
      linarith [hlam.1]
    have hMh_bound :
        ∀ y ∈ movingViolationSet lam z,
          quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ M_h := by
      intro y hy
      have hy_half : y ∈ movingHalfSpace lam := movingViolationSet_subset_movingHalfSpace lam z hy
      have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
      have hnorm : r ≤ ‖y‖ := hr_le_lam.trans (norm_ge_of_mem_movingHalfSpace hy_half)
      exact quotientNonlinearity_anisotropicKelvin_le_of_le hcv_pos hf (hbounds_v y hy_up hnorm).1
    have hMk_bound :
        ∀ y ∈ movingViolationSet lam w,
          quotientNonlinearity n b g (w y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ M_k := by
      intro y hy
      have hy_half : y ∈ movingHalfSpace lam := movingViolationSet_subset_movingHalfSpace lam w hy
      have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
      have hnorm : r ≤ ‖y‖ := hr_le_lam.trans (norm_ge_of_mem_movingHalfSpace hy_half)
      exact quotientNonlinearity_anisotropicKelvin_le_of_le hcu_pos hg (hbounds_u y hy_up hnorm).1
    obtain ⟨hstep_w, hstep_z⟩ :=
      hcontr hlam_pos hMh_nn hMk_nn hf hg hwz_eq hw_cont hz_cont hw_pos hz_pos hMh_bound hMk_bound
    have hlam_w : lam ∈ Icc (lam₁ - ε_w) lam₁ :=
      ⟨by linarith [hlam.1, min_le_left ε_w ε_z], hlam.2⟩
    have hlam_z : lam ∈ Icc (lam₁ - ε_z) lam₁ :=
      ⟨by linarith [hlam.1, min_le_right ε_w ε_z], hlam.2⟩
    have hα_le :
        ENNReal.ofReal (C_SYS * M_h * M_k) *
          eLpNorm (fun y ↦ w y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam w)) *
          eLpNorm (fun y ↦ z y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam z)) ≤
        ENNReal.ofReal (1 / 2) := by
      calc
        ENNReal.ofReal (C_SYS * M_h * M_k) *
            eLpNorm (fun y ↦ w y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
              (volume.restrict (movingViolationSet lam w)) *
            eLpNorm (fun y ↦ z y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
              (volume.restrict (movingViolationSet lam z)) ≤
          ENNReal.ofReal A * ENNReal.ofReal δ * ENNReal.ofReal δ := by
            gcongr
            · exact hnorm_w lam hlam_w
            · exact hnorm_z lam hlam_z
        _ = ENNReal.ofReal (A * δ * δ) := by
          rw [← ENNReal.ofReal_mul hA_nn, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hδ_le_one : δ ≤ 1 := by
            dsimp [δ]
            rw [div_le_one (by positivity)]
            linarith
          have hAδ : (A + 1) * δ = 1 / 2 := by
            dsimp [δ]
            field_simp [show A + 1 ≠ 0 by linarith]
          nlinarith
    have hlt_top_w :=
      eLpNorm_sub_reflectedFun_movingViolationSet_lt_top hn hb hlam_pos hu_cont hu_pos
    have hlt_top_z :=
      eLpNorm_sub_reflectedFun_movingViolationSet_lt_top hn hb hlam_pos hv_cont hv_pos
    have hw_le :=
      (movingViolationSet_eq_empty_of_eLpNorm_contraction hn2 lam hw_cont hlt_top_w hα_le hstep_w).2
    have hz_le :=
      (movingViolationSet_eq_empty_of_eLpNorm_contraction hn2 lam hz_cont hlt_top_z hα_le hstep_z).2
    exact fun x hx ↦ ⟨hw_le x hx, hz_le x hx⟩
  have hmem_S :
      lam₁ - ε ∈ {lam : ℝ | 0 ≤ lam ∧ ∀ μ ≥ lam, ∀ x ∈ movingHalfSpace μ,
        w x ≤ reflectedFun μ w x ∧ z x ≤ reflectedFun μ z x} := by
    refine ⟨by linarith, fun μ hμ ↦ ?_⟩
    rcases le_or_gt μ lam₁ with hle | hgt
    · exact hpush μ ⟨hμ, hle⟩
    · exact hle_ge_lam1 μ hgt.le
  have hle_crit : lam₁ ≤ lam₁ - ε := by
    dsimp [lam₁]
    rw [systemMovingPlaneCritParam_def]
    exact csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem_S
  linarith

end Papers.arxiv_2107_03902
