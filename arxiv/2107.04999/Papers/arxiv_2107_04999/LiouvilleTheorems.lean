module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foued Mtiri, Abdelbaki Selmi, Cherif Zaidi,
   "On the Classification of Stable Solutions of some elliptic equations in half-space",
   arXiv:2107.04999, https://arxiv.org/abs/2107.04999. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04999.Defs
public import Papers.arxiv_2107_04999.EnergyEstimates
public import Papers.arxiv_2107_04999.Pohozaev
public import Papers.arxiv_2107_04999.SupercriticalBlowdown
import PaperLib.Analysis.PDE.HalfBallDivergence
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Liouville Classification Theorems for Stable Solutions in the Half-Space

Formalizes the main classification theorems — Theorem 1.1, the exponent remarks
following Theorem 1.1, Theorem 1.2, and Theorem 1.3 — from
Sections 1, 3, and 4 of Mtiri–Selmi–Zaidi (`arXiv:2107.04999`).

## Main declarations

* `Papers.arxiv_2107_04999.stable_eq_zero`: Theorem 1.1, nonexistence of
  nontrivial globally stable classical solutions for $N = 2$ ($p, q > 1$) and $N \ge 3$
  ($1 < p \le \frac{N+2}{N-2}$ with $q > 1$, or $p > \frac{N+2}{N-2}$ with $2q - p - 1 \ge 0$).
* `Papers.arxiv_2107_04999.two_q_sub_p_sub_one_nonneg_of_le`,
  `Papers.arxiv_2107_04999.q_gt_critical_trace_of_supercritical`: exponent remarks following
  Theorem 1.1.
* `Papers.arxiv_2107_04999.subcritical_stableOutsideCompact_eq_zero`: Theorem 1.2,
  nonexistence of nontrivial subcritical solutions stable outside a compact set under the
  $L^\infty(\mathbb{R}^N_+)$ smallness threshold.
* `supercritical_stableOutsideCompact_eq_zero`: Theorem 1.3, nonexistence of nontrivial
  solutions stable outside a compact set when
  $N \ge 3$, $p \ge \frac{N+2}{N-2}$, and $2q - p - 1 \ge 0$.

## Source correspondence

From `main.tex`:

* Theorem 1.1 — `stable_eq_zero`.
* Remark after Theorem 1.1 (lines 240–242) — `two_q_sub_p_sub_one_nonneg_of_le`,
  `q_gt_critical_trace_of_supercritical`.
* Theorem 1.2 — `subcritical_stableOutsideCompact_eq_zero`.
* Theorem 1.3 — `supercritical_stableOutsideCompact_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2107_04999

/-! ### Shared Vanishing, Global Integrability, and Exhaustion Helpers -/

section Helpers

private lemma measurableSet_sigmaOne_local {N : ℕ} (hN : 2 ≤ N) :
    MeasurableSet (sigmaOne hN) :=
  ((isClosed_eq (EuclideanSpace.proj (lastIdx hN)).continuous continuous_const).measurableSet).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (firstIdx hN)).continuous).measurableSet

private lemma integrableOn_sigmaOneBall_of_cont {N : ℕ} (hN : 2 ≤ N) (R : ℝ)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g) :
    IntegrableOn g (sigmaOneBall hN R) μHE[N - 1] := by
  obtain ⟨_, _, hcut⟩ :=
    EllipticPDE.exists_smooth_radial_ball_cutoff (E := EuclideanSpace ℝ (Fin N))
  obtain ⟨χ, hχ_cd, hχ_supp, _, _, hχ_one, _, _⟩ :=
    hcut (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1 = N - 1 := by simp
  have hint_flat : IntegrableOn (fun x ↦ χ x * g x) (flatBoundary hN) μHE[N - 1] := by
    rw [flatBoundary_eq_setOf_inner_zero hN, ← hdim]
    exact TauCeti.integrableOn_setOf_inner_eq (norm_inwardUnitNormal hN) 0
      (hχ_cd.continuous.mul hg) hχ_supp.mul_right
  refine (hint_flat.mono_set
    fun x (hx : x ∈ sigmaOneBall hN R) ↦ ((mem_sigmaOne_iff hN).mp hx.2).1).congr_fun
    (fun x hx ↦ ?_) (measurableSet_ball.inter (measurableSet_sigmaOne_local hN))
  have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
  change χ x * g x = g x
  rw [hχ_one x (hxR.le.trans (le_max_left R 1)), one_mul]

private lemma eq_zero_of_upperHalfSpace_ae_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : ContinuousOn u (closedUpperHalfSpace hN))
    (hae : u =ᵐ[volume.restrict (upperHalfSpace hN)] 0) :
    ∀ x ∈ closedUpperHalfSpace hN, u x = 0 := by
  have hu_upper : ∀ x ∈ upperHalfSpace hN, u x = 0 := fun x hx ↦
    (Measure.eqOn_open_of_ae_eq hae (isOpen_upperHalfSpace hN)
      (hu_cont.mono (upperHalfSpace_subset_closedUpperHalfSpace hN)) continuousOn_const) hx
  intro y hy
  have hy0 : 0 ≤ y (lastIdx hN) := (mem_closedUpperHalfSpace_iff hN).mp hy
  have hseq_mem : ∀ n : ℕ, y + ((n + 1 : ℝ)⁻¹) • inwardUnitNormal hN ∈ upperHalfSpace hN := by
    intro n
    rw [mem_upperHalfSpace_iff, ← inner_inwardUnitNormal, inner_add_left,
      inner_smul_left, inner_inwardUnitNormal, real_inner_self_eq_norm_sq,
      norm_inwardUnitNormal, RCLike.conj_to_real]
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have htend_y : Tendsto (fun n : ℕ ↦ y + ((n + 1 : ℝ)⁻¹) • inwardUnitNormal hN) atTop (𝓝 y) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • inwardUnitNormal hN)
        atTop (𝓝 ((0 : ℝ) • inwardUnitNormal hN)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).smul_const
        (inwardUnitNormal hN)
    rw [zero_smul] at h0
    simpa using tendsto_const_nhds.add h0
  have hu_seq : (fun n : ℕ ↦ u (y + ((n + 1 : ℝ)⁻¹) • inwardUnitNormal hN)) = fun _ ↦ 0 :=
    funext fun n ↦ hu_upper _ (hseq_mem n)
  have hcont_u : Tendsto (fun n : ℕ ↦ u (y + ((n + 1 : ℝ)⁻¹) • inwardUnitNormal hN))
      atTop (𝓝 (u y)) :=
    (hu_cont y hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_y
        (Eventually.of_forall fun n ↦ upperHalfSpace_subset_closedUpperHalfSpace hN (hseq_mem n)))
  rw [hu_seq] at hcont_u
  exact tendsto_nhds_unique hcont_u tendsto_const_nhds

private lemma eq_zero_of_setIntegral_sq_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : ContinuousOn u (closedUpperHalfSpace hN))
    (hint : IntegrableOn (fun x ↦ u x ^ 2) (upperHalfSpace hN))
    (hint_zero : ∫ x in upperHalfSpace hN, u x ^ 2 = 0) :
    ∀ x ∈ closedUpperHalfSpace hN, u x = 0 := by
  have hae_sq : (fun x ↦ u x ^ 2) =ᵐ[volume.restrict (upperHalfSpace hN)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp hint_zero
  have hae : u =ᵐ[volume.restrict (upperHalfSpace hN)] 0 :=
    hae_sq.mono fun _ hx ↦ sq_eq_zero_iff.mp hx
  exact eq_zero_of_upperHalfSpace_ae_eq_zero hN hu_cont hae

private lemma eq_zero_of_halfBall_rpow_tendsto_zero {N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : ContinuousOn u (closedUpperHalfSpace hN))
    (htend : Tendsto (fun R : ℝ ↦ ∫ x in halfBall hN R, |u x| ^ (p + 1)) atTop (𝓝 0)) :
    ∀ x ∈ closedUpperHalfSpace hN, u x = 0 := by
  have hp_cont : ContinuousOn (fun x ↦ |u x| ^ (p + 1)) (closedUpperHalfSpace hN) :=
    hu_cont.abs.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hzero_ball : ∀ {R : ℝ}, 0 < R → ∫ x in halfBall hN R, |u x| ^ (p + 1) = 0 := by
    intro R _
    have h_ev : ∀ᶠ S in atTop,
        ∫ x in halfBall hN R, |u x| ^ (p + 1) ≤ ∫ x in halfBall hN S, |u x| ^ (p + 1) := by
      filter_upwards [eventually_ge_atTop R] with S hRS
      have hsub : halfBall hN R ⊆ halfBall hN S := fun x hx ↦ by
        rw [mem_halfBall_iff] at hx ⊢
        exact ⟨hx.1.trans_le hRS, hx.2⟩
      exact setIntegral_mono_set
        (integrableOn_halfBall_of_continuousOn hN S hp_cont)
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsub.eventuallySubset
    have hle : ∫ x in halfBall hN R, |u x| ^ (p + 1) ≤ 0 := ge_of_tendsto htend h_ev
    have hge : 0 ≤ ∫ x in halfBall hN R, |u x| ^ (p + 1) :=
      setIntegral_nonneg (measurableSet_halfBall hN R)
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    linarith
  have hae : u =ᵐ[volume.restrict (upperHalfSpace hN)] 0 := by
    have hunion : upperHalfSpace hN = ⋃ n : ℕ, halfBall hN ((n : ℝ) + 1) := by
      ext x
      simp only [mem_upperHalfSpace_iff, mem_iUnion, mem_halfBall_iff]
      refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx⟩ ↦ hx⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact ⟨n, ⟨by linarith, hx⟩⟩
    rw [hunion, Filter.EventuallyEq, ae_restrict_iUnion_iff]
    intro n
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hae_n : (fun x ↦ |u x| ^ (p + 1)) =ᵐ[volume.restrict (halfBall hN ((n : ℝ) + 1))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (integrableOn_halfBall_of_continuousOn hN ((n : ℝ) + 1) hp_cont)).mp (hzero_ball hR)
    refine hae_n.mono fun x hx ↦ ?_
    simp only [Pi.zero_apply] at hx
    have habs : |u x| = 0 :=
      (Real.rpow_eq_zero (abs_nonneg _) (by linarith : p + 1 ≠ 0)).mp hx
    exact abs_eq_zero.mp habs
  exact eq_zero_of_upperHalfSpace_ae_eq_zero hN hu_cont hae

private lemma integrableOn_upperHalfSpace_of_halfBall_bound {N : ℕ} (hN : 2 ≤ N)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f (closedUpperHalfSpace hN))
    (hf_nn : ∀ x ∈ upperHalfSpace hN, 0 ≤ f x)
    {M R_min : ℝ} (_hR_min : 0 < R_min)
    (hbound : ∀ {R : ℝ}, R_min < R → ∫ x in halfBall hN R, f x ≤ M) :
    IntegrableOn f (upperHalfSpace hN) := by
  let R : ℕ → ℝ := fun n ↦ R_min + 1 + (n : ℝ)
  have hR_gt : ∀ n : ℕ, R_min < R n := fun n ↦ by
    dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_mono : Monotone R := fun m n hmn ↦ by dsimp [R]; gcongr
  have hunion : (⋃ n : ℕ, halfBall hN (R n)) = upperHalfSpace hN := by
    ext x
    simp only [mem_iUnion, mem_halfBall_iff, mem_upperHalfSpace_iff]
    refine ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ - R_min - 1)
    exact ⟨n, ⟨by dsimp [R]; linarith, hx⟩⟩
  let g : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
    fun n ↦ (halfBall hN (R n)).indicator fun x ↦ ENNReal.ofReal (f x)
  have hg_aemeas : ∀ n : ℕ, AEMeasurable (g n) volume := fun n ↦
    (aemeasurable_indicator_iff (measurableSet_halfBall hN (R n))).mpr
      ((hf_cont.mono (inter_subset_right.trans
        (upperHalfSpace_subset_closedUpperHalfSpace hN))).aemeasurable
        (measurableSet_halfBall hN (R n))).ennreal_ofReal
  have hg_mono : ∀ᵐ x ∂volume, Monotone fun n ↦ g n x := by
    refine Eventually.of_forall fun x m n hmn ↦ ?_
    by_cases hx : x ∈ halfBall hN (R m)
    · have hx' : x ∈ halfBall hN (R n) := by
        rw [mem_halfBall_iff] at hx ⊢
        exact ⟨hx.1.trans_le (hR_mono hmn), hx.2⟩
      simp [g, hx, hx']
    · simp [g, hx]
  have hsup_eq : (fun x ↦ ⨆ n : ℕ, g n x) =
      (upperHalfSpace hN).indicator fun x ↦ ENNReal.ofReal (f x) := by
    ext x
    by_cases hx : x ∈ upperHalfSpace hN
    · rw [← hunion, mem_iUnion] at hx
      obtain ⟨n₀, hn₀⟩ := hx
      have hle_sup : ENNReal.ofReal (f x) ≤ ⨆ n : ℕ, g n x :=
        le_iSup_of_le n₀ (by simp [g, hn₀])
      have hsup_le : (⨆ n : ℕ, g n x) ≤ ENNReal.ofReal (f x) :=
        iSup_le fun n ↦ by
          by_cases hxn : x ∈ halfBall hN (R n) <;> simp [g, hxn]
      rw [indicator_of_mem (hunion ▸ mem_iUnion.mpr ⟨n₀, hn₀⟩)]
      exact le_antisymm hsup_le hle_sup
    · have hnot_mem : ∀ n : ℕ, x ∉ halfBall hN (R n) := fun n hxn ↦
        hx (hunion ▸ mem_iUnion.mpr ⟨n, hxn⟩)
      simp [g, hx, hnot_mem]
  have hlint_lt : ∫⁻ x in upperHalfSpace hN, ENNReal.ofReal (f x) < ⊤ := by
    rw [← lintegral_indicator (isOpen_upperHalfSpace hN).measurableSet, ← hsup_eq,
      lintegral_iSup' hg_aemeas hg_mono]
    refine lt_of_le_of_lt (b := ENNReal.ofReal M) (iSup_le fun n ↦ ?_) ENNReal.ofReal_lt_top
    dsimp only [g]
    rw [lintegral_indicator (measurableSet_halfBall hN (R n))]
    have hint_n := integrableOn_halfBall_of_continuousOn hN (R n) hf_cont
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n
      (ae_restrict_of_forall_mem (measurableSet_halfBall hN (R n)) fun x hx ↦ hf_nn x hx.2)]
    exact ENNReal.ofReal_le_ofReal (hbound (hR_gt n))
  refine ⟨(hf_cont.mono (upperHalfSpace_subset_closedUpperHalfSpace hN)).aestronglyMeasurable
    (isOpen_upperHalfSpace hN).measurableSet, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlint_lt
  filter_upwards [ae_restrict_mem (isOpen_upperHalfSpace hN).measurableSet] with x hx
  rw [← ofReal_norm (f x), Real.norm_of_nonneg (hf_nn x hx)]

private lemma integrableOn_sigmaOne_of_sigmaOneBall_bound {N : ℕ} (hN : 2 ≤ N)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ x ∈ sigmaOne hN, 0 ≤ f x)
    {M R_min : ℝ} (_hR_min : 0 < R_min)
    (hbound : ∀ {R : ℝ}, R_min < R → ∫ x in sigmaOneBall hN R, f x ∂μHE[N - 1] ≤ M) :
    IntegrableOn f (sigmaOne hN) μHE[N - 1] := by
  let R : ℕ → ℝ := fun n ↦ R_min + 1 + (n : ℝ)
  have hR_gt : ∀ n : ℕ, R_min < R n := fun n ↦ by
    dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_mono : Monotone R := fun m n hmn ↦ by dsimp [R]; gcongr
  have hunion : (⋃ n : ℕ, sigmaOneBall hN (R n)) = sigmaOne hN := by
    ext x
    simp only [mem_iUnion, mem_sigmaOneBall_iff, mem_sigmaOne_iff]
    refine ⟨fun ⟨_, _, hx1, hx2⟩ ↦ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ - R_min - 1)
    exact ⟨n, ⟨by dsimp [R]; linarith, hx1, hx2⟩⟩
  let g : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
    fun n ↦ (sigmaOneBall hN (R n)).indicator fun x ↦ ENNReal.ofReal (f x)
  have hg_aemeas : ∀ n : ℕ, AEMeasurable (g n) μHE[N - 1] := fun n ↦
    (hf_cont.aemeasurable.ennreal_ofReal).indicator
      (measurableSet_ball.inter (measurableSet_sigmaOne_local hN))
  have hg_mono : ∀ᵐ x ∂μHE[N - 1], Monotone fun n ↦ g n x := by
    refine Eventually.of_forall fun x m n hmn ↦ ?_
    by_cases hx : x ∈ sigmaOneBall hN (R m)
    · have hx' : x ∈ sigmaOneBall hN (R n) := by
        rw [mem_sigmaOneBall_iff] at hx ⊢
        exact ⟨hx.1.trans_le (hR_mono hmn), hx.2⟩
      simp [g, hx, hx']
    · simp [g, hx]
  have hsup_eq : (fun x ↦ ⨆ n : ℕ, g n x) =
      (sigmaOne hN).indicator fun x ↦ ENNReal.ofReal (f x) := by
    ext x
    by_cases hx : x ∈ sigmaOne hN
    · rw [← hunion, mem_iUnion] at hx
      obtain ⟨n₀, hn₀⟩ := hx
      have hle_sup : ENNReal.ofReal (f x) ≤ ⨆ n : ℕ, g n x :=
        le_iSup_of_le n₀ (by simp [g, hn₀])
      have hsup_le : (⨆ n : ℕ, g n x) ≤ ENNReal.ofReal (f x) :=
        iSup_le fun n ↦ by
          by_cases hxn : x ∈ sigmaOneBall hN (R n) <;> simp [g, hxn]
      rw [indicator_of_mem (hunion ▸ mem_iUnion.mpr ⟨n₀, hn₀⟩)]
      exact le_antisymm hsup_le hle_sup
    · have hnot_mem : ∀ n : ℕ, x ∉ sigmaOneBall hN (R n) := fun n hxn ↦
        hx (hunion ▸ mem_iUnion.mpr ⟨n, hxn⟩)
      simp [g, hx, hnot_mem]
  have hlint_lt : ∫⁻ x in sigmaOne hN, ENNReal.ofReal (f x) ∂μHE[N - 1] < ⊤ := by
    rw [← lintegral_indicator (measurableSet_sigmaOne_local hN), ← hsup_eq,
      lintegral_iSup' hg_aemeas hg_mono]
    refine lt_of_le_of_lt (b := ENNReal.ofReal M) (iSup_le fun n ↦ ?_) ENNReal.ofReal_lt_top
    dsimp only [g]
    rw [lintegral_indicator (s := sigmaOneBall hN (R n))
      (measurableSet_ball.inter (measurableSet_sigmaOne_local hN))]
    have hint_n := integrableOn_sigmaOneBall_of_cont hN (R n) hf_cont
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n
      (ae_restrict_of_forall_mem
        (measurableSet_ball.inter (measurableSet_sigmaOne_local hN)) fun x hx ↦ hf_nn x hx.2)]
    exact ENNReal.ofReal_le_ofReal (hbound (hR_gt n))
  refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlint_lt
  filter_upwards [ae_restrict_mem (measurableSet_sigmaOne_local hN)] with x hx
  rw [← ofReal_norm (f x), Real.norm_of_nonneg (hf_nn x hx)]

private lemma integrableOn_all_of_halfBall_bound {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u)
    {M R_min : ℝ} (hR_min : 0 < R_min)
    (hbound : ∀ {R : ℝ}, R_min < R →
      (∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
        (∫ x in halfBall hN R, lam * u x ^ 2) +
        (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
        (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤ M) :
    IntegrableOn (fun x ↦ ‖gradient u x‖ ^ 2) (upperHalfSpace hN) ∧
    IntegrableOn (fun x ↦ u x ^ 2) (upperHalfSpace hN) ∧
    IntegrableOn (fun x ↦ |u x| ^ (p + 1)) (upperHalfSpace hN) ∧
    IntegrableOn (fun x ↦ |u x| ^ (q + 1)) (sigmaOne hN) μHE[N - 1] := by
  have hu_cont : ContinuousOn u (closedUpperHalfSpace hN) := hu.contDiffOn.continuousOn
  obtain ⟨guExt, hgu_cont, hgu_eq⟩ :=
    exists_continuous_gradient_ext hN (hu.contDiffOn.of_le one_le_two)
  obtain ⟨uExt, huExt, huExt_eq⟩ := exists_global_contDiff_two hN hu.contDiffOn
  have hle_terms : ∀ {R : ℝ}, R_min < R →
      (∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) ≤ M ∧
      (∫ x in halfBall hN R, u x ^ 2) ≤ M / lam ∧
      (∫ x in halfBall hN R, |u x| ^ (p + 1)) ≤ M ∧
      (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤ M := by
    intro R hR
    have h1 : 0 ≤ ∫ x in halfBall hN R, ‖gradient u x‖ ^ 2 :=
      setIntegral_nonneg (measurableSet_halfBall hN R) fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x in halfBall hN R, lam * u x ^ 2 :=
      setIntegral_nonneg (measurableSet_halfBall hN R) fun _ _ ↦ by positivity
    have h3 : 0 ≤ ∫ x in halfBall hN R, |u x| ^ (p + 1) :=
      setIntegral_nonneg (measurableSet_halfBall hN R)
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have h4 : 0 ≤ ∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1] :=
      setIntegral_nonneg (μ := μHE[N - 1]) (measurableSet_sigmaOneBall hN R)
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hb := hbound hR
    have hlam_eq : lam * ∫ x in halfBall hN R, u x ^ 2 = ∫ x in halfBall hN R, lam * u x ^ 2 :=
      (integral_const_mul _ _).symm
    refine ⟨by linarith, ?_, by linarith, by linarith⟩
    rw [le_div_iff₀' hlam]; linarith
  have hint_gradExt : IntegrableOn (fun x ↦ ‖guExt x‖ ^ 2) (upperHalfSpace hN) :=
    integrableOn_upperHalfSpace_of_halfBall_bound hN (hgu_cont.norm.pow 2).continuousOn
      (fun _ _ ↦ sq_nonneg _) hR_min fun {R} hR ↦ by
        have hcongr : (∫ x in halfBall hN R, ‖guExt x‖ ^ 2) =
            ∫ x in halfBall hN R, ‖gradient u x‖ ^ 2 :=
          setIntegral_congr_fun (measurableSet_halfBall hN R) fun x hx ↦ by rw [hgu_eq x hx.2]
        rw [hcongr]
        exact (hle_terms hR).1
  have hint_uqExt : IntegrableOn (fun x ↦ |uExt x| ^ (q + 1)) (sigmaOne hN) μHE[N - 1] :=
    integrableOn_sigmaOne_of_sigmaOneBall_bound hN
      ((Continuous.abs huExt.continuous).rpow_const fun _ ↦ Or.inr (by linarith))
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hR_min fun {R} hR ↦ by
        have hcongr : (∫ x in sigmaOneBall hN R, |uExt x| ^ (q + 1) ∂μHE[N - 1]) =
            ∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1] :=
          setIntegral_congr_fun (measurableSet_sigmaOneBall hN R) fun x hx ↦ by
            rw [huExt_eq (sigmaOne_subset_closedUpperHalfSpace hN hx.2)]
        rw [hcongr]
        exact (hle_terms hR).2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hint_gradExt.congr_fun (fun x hx ↦ by dsimp only; rw [hgu_eq x hx])
      (isOpen_upperHalfSpace hN).measurableSet
  · exact integrableOn_upperHalfSpace_of_halfBall_bound hN (hu_cont.pow 2)
      (fun _ _ ↦ sq_nonneg _) hR_min fun {R} hR ↦ (hle_terms hR).2.1
  · exact integrableOn_upperHalfSpace_of_halfBall_bound hN
      (hu_cont.abs.rpow_const fun _ _ ↦ Or.inr (by linarith))
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hR_min fun {R} hR ↦ (hle_terms hR).2.2.1
  · exact hint_uqExt.congr_fun
      (fun x hx ↦ by dsimp only; rw [huExt_eq (sigmaOne_subset_closedUpperHalfSpace hN hx)])
      (measurableSet_sigmaOne_local hN)

private lemma tendsto_setIntegral_halfBall_atTop {N : ℕ} (hN : 2 ≤ N)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_nn : ∀ x ∈ upperHalfSpace hN, 0 ≤ f x)
    (hint : IntegrableOn f (upperHalfSpace hN)) :
    Tendsto (fun R : ℝ ↦ ∫ x in halfBall hN R, f x) atTop
      (𝓝 (∫ x in upperHalfSpace hN, f x)) := by
  have hunion : (⋃ n : ℕ, halfBall hN ((n : ℝ) + 1)) = upperHalfSpace hN := by
    ext x
    simp only [mem_iUnion, mem_halfBall_iff, mem_upperHalfSpace_iff]
    refine ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, ⟨by linarith, hx⟩⟩
  have hmono_set : Monotone (fun n : ℕ ↦ halfBall hN ((n : ℝ) + 1)) := fun m n hmn x hx ↦ by
    rw [mem_halfBall_iff] at hx ⊢
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact ⟨hx.1.trans_le hmn', hx.2⟩
  have htend_nat : Tendsto (fun n : ℕ ↦ ∫ x in halfBall hN ((n : ℝ) + 1), f x) atTop
      (𝓝 (∫ x in upperHalfSpace hN, f x)) := by
    rw [← hunion]
    exact tendsto_setIntegral_of_monotone
      (fun n ↦ measurableSet_halfBall hN ((n : ℝ) + 1)) hmono_set (hunion ▸ hint)
  rw [Metric.tendsto_atTop] at htend_nat ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := htend_nat ε hε
  refine ⟨(N₀ : ℝ) + 2, fun R hR ↦ ?_⟩
  have hR_nonneg : 0 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) N₀]
  have hfloor_ge : N₀ + 2 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hR)
  let m := ⌊R⌋₊ - 1
  have hm_ge : N₀ ≤ m := by omega
  have hm1_le : (m : ℝ) + 1 ≤ R := by
    have hm_cast : (m : ℝ) + 1 = (⌊R⌋₊ : ℝ) := by
      have : m + 1 = ⌊R⌋₊ := by omega
      exact_mod_cast this
    rw [hm_cast]
    exact Nat.floor_le hR_nonneg
  have hR_lt_m2 : R < ((m + 1 : ℕ) : ℝ) + 1 := by
    have hm_cast : ((m + 1 : ℕ) : ℝ) = (⌊R⌋₊ : ℝ) := by
      have : m + 1 = ⌊R⌋₊ := by omega
      exact_mod_cast this
    rw [hm_cast]
    exact Nat.lt_floor_add_one R
  have hae_nn : ∀ᵐ x ∂(volume.restrict (upperHalfSpace hN)), 0 ≤ f x :=
    ae_restrict_of_forall_mem (isOpen_upperHalfSpace hN).measurableSet hf_nn
  have hsub1 : halfBall hN ((m : ℝ) + 1) ⊆ halfBall hN R := fun x hx ↦ by
    rw [mem_halfBall_iff] at hx ⊢
    exact ⟨hx.1.trans_le hm1_le, hx.2⟩
  have hsub2 : halfBall hN R ⊆ halfBall hN (((m + 1 : ℕ) : ℝ) + 1) := fun x hx ↦ by
    rw [mem_halfBall_iff] at hx ⊢
    exact ⟨hx.1.trans hR_lt_m2, hx.2⟩
  have hint_R : IntegrableOn f (halfBall hN R) := hint.mono_set inter_subset_right
  have hint_m2 : IntegrableOn f (halfBall hN (((m + 1 : ℕ) : ℝ) + 1)) :=
    hint.mono_set inter_subset_right
  have hle1 : ∫ x in halfBall hN ((m : ℝ) + 1), f x ≤ ∫ x in halfBall hN R, f x :=
    setIntegral_mono_set hint_R
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right hae_nn) hsub1.eventuallySubset
  have hle2 : ∫ x in halfBall hN R, f x ≤ ∫ x in halfBall hN (((m + 1 : ℕ) : ℝ) + 1), f x :=
    setIntegral_mono_set hint_m2
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right hae_nn) hsub2.eventuallySubset
  have hd1 := hN₀ m hm_ge
  have hd2 := hN₀ (m + 1) (by omega)
  rw [Real.dist_eq, abs_lt] at hd1 hd2 ⊢
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_setIntegral_halfAnnulus_zero {N : ℕ} (hN : 2 ≤ N)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_nn : ∀ x ∈ upperHalfSpace hN, 0 ≤ f x)
    (hint : IntegrableOn f (upperHalfSpace hN)) :
    Tendsto (fun R : ℝ ↦ ∫ x in halfAnnulus hN R, f x) atTop (𝓝 0) := by
  have ht1 := tendsto_setIntegral_halfBall_atTop hN hf_nn hint
  have ht2 := ht1.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hdiff : Tendsto (fun R : ℝ ↦ (∫ x in halfBall hN (2 * R), f x) -
      ∫ x in halfBall hN R, f x) atTop (𝓝 0) := by
    simpa using ht2.sub ht1
  refine squeeze_zero' (Eventually.of_forall fun R ↦ ?_) ?_ hdiff
  · exact setIntegral_nonneg (measurableSet_halfAnnulus hN R) fun x hx ↦ hf_nn x hx.1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hsub_ball : halfBall hN R ⊆ halfBall hN (2 * R) := fun x hx ↦ by
      rw [mem_halfBall_iff] at hx ⊢
      exact ⟨by linarith [hx.1], hx.2⟩
    have hsub_ann : halfAnnulus hN R ⊆ halfBall hN (2 * R) \ halfBall hN R := fun x hx ↦ by
      rw [mem_halfAnnulus_iff] at hx
      rw [Set.mem_sdiff, mem_halfBall_iff, mem_halfBall_iff]
      exact ⟨⟨hx.2.2, hx.1⟩, fun h ↦ not_lt.mpr h.1.le hx.2.1⟩
    have hint_2R : IntegrableOn f (halfBall hN (2 * R)) := hint.mono_set inter_subset_right
    have hae_nn : ∀ᵐ x ∂(volume.restrict (upperHalfSpace hN)), 0 ≤ f x :=
      ae_restrict_of_forall_mem (isOpen_upperHalfSpace hN).measurableSet hf_nn
    have hle_diff : ∫ x in halfAnnulus hN R, f x ≤
        ∫ x in halfBall hN (2 * R) \ halfBall hN R, f x :=
      setIntegral_mono_set (hint_2R.mono_set Set.sdiff_subset)
        (ae_restrict_of_ae_restrict_of_subset (Set.sdiff_subset.trans inter_subset_right) hae_nn)
        hsub_ann.eventuallySubset
    rw [setIntegral_sdiff (measurableSet_halfBall hN R) hint_2R hsub_ball] at hle_diff
    exact hle_diff

end Helpers

/-! ### Theorem 1.1 and Exponent Remarks -/

section Theorem1_1

/-- **Remark after Theorem 1.1 (part 1, `main.tex:241`).** When $p > \frac{N+2}{N-2}$ ($N \ge 3$),
the condition $2q - p - 1 \ge 0$ holds automatically whenever $p \le q$. -/
theorem two_q_sub_p_sub_one_nonneg_of_le {N : ℕ} (hN : 3 ≤ N) {p q : ℝ}
    (hp : (N + 2 : ℝ) / (N - 2) < p) (hpq : p ≤ q) :
    0 ≤ 2 * q - p - 1 := by
  have hN2 : (0 : ℝ) < N - 2 := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hp1 : 1 < p := by
    rw [div_lt_iff₀ hN2] at hp
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  linarith

/-- **Remark after Theorem 1.1 (part 2, `main.tex:241`).** When $N \ge 3$, $p > \frac{N+2}{N-2}$,
$p > q$, and $2q - p - 1 \ge 0$, necessarily $q > \frac{N}{N-2}$. -/
theorem q_gt_critical_trace_of_supercritical {N : ℕ} (hN : 3 ≤ N) {p q : ℝ}
    (hp : (N + 2 : ℝ) / (N - 2) < p) (hpq_cond : 0 ≤ 2 * q - p - 1) :
    (N : ℝ) / (N - 2) < q := by
  have hN2 : (0 : ℝ) < N - 2 := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [div_lt_iff₀ hN2] at hp ⊢
  nlinarith

private lemma critical_holder_annulus_tendsto_zero {N : ℕ} (hN : 3 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : ContinuousOn u (closedUpperHalfSpace (by omega : 2 ≤ N)))
    (hint_up : IntegrableOn (fun x ↦ |u x| ^ (((N + 2 : ℝ) / (N - 2)) + 1))
      (upperHalfSpace (by omega : 2 ≤ N))) :
    Tendsto (fun R : ℝ ↦ R ^ (-2 : ℝ) *
      ∫ x in halfAnnulus (by omega : 2 ≤ N) R, u x ^ 2) atTop (𝓝 0) := by
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_sub2 : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  let p : ℝ := (N + 2 : ℝ) / (N - 2)
  have hp_add : p + 1 = 2 * (N : ℝ) / ((N : ℝ) - 2) := by
    dsimp [p]; field_simp; ring
  let w₁ : ℝ := ((N : ℝ) - 2) / N
  let w₂ : ℝ := (2 : ℝ) / N
  have hw₁_pos : 0 < w₁ := by dsimp [w₁]; positivity
  have hw₂_pos : 0 < w₂ := by dsimp [w₂]; positivity
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp; ring
  have hpw₁ : (p + 1) * w₁ = 2 := by dsimp [w₁]; rw [hp_add]; field_simp
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let C_vol : ℝ := ((2 : ℝ) ^ N * V₁) ^ w₂
  have hC_vol_nn : 0 ≤ C_vol := Real.rpow_nonneg (by positivity) _
  have hR_bound : ∀ {R : ℝ}, 0 < R →
      R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN2 R, u x ^ 2 ≤
        C_vol * (∫ x in halfAnnulus hN2 R, |u x| ^ (p + 1)) ^ w₁ := by
    intro R hR
    have hsub_ball : halfAnnulus hN2 R ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R) := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      exact hx.2.2
    have hsub_2R : halfAnnulus hN2 R ⊆ halfBall hN2 (2 * R) := fun x hx ↦
      ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hx.2.2, hx.1⟩
    have hfin : volume (halfAnnulus hN2 R) < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub_ball)
        (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin N))) (r := 2 * R))
    have hint_p_ann : IntegrableOn (fun x ↦ |u x| ^ (p + 1)) (halfAnnulus hN2 R) :=
      hint_up.mono_set fun _ hx ↦ hx.1
    have hint_2_ann : IntegrableOn (fun x ↦ u x ^ 2) (halfAnnulus hN2 R) :=
      (integrableOn_halfBall_of_continuousOn hN2 (2 * R) (hu_cont.pow 2)).mono_set hsub_2R
    let Ip : ℝ := ∫ x in halfAnnulus hN2 R, |u x| ^ (p + 1)
    let V : ℝ := volume.real (halfAnnulus hN2 R)
    have hIp_nn : 0 ≤ Ip := setIntegral_nonneg (measurableSet_halfAnnulus hN2 R)
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hIp_nn with hIp0 | hIp_pos
    · have hae_p : (fun x ↦ |u x| ^ (p + 1)) =ᵐ[volume.restrict (halfAnnulus hN2 R)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint_p_ann).mp hIp0.symm
      have hae_2 : (fun x ↦ u x ^ 2) =ᵐ[volume.restrict (halfAnnulus hN2 R)] 0 :=
        hae_p.mono fun x hx ↦ by
          simp only [Pi.zero_apply] at hx
          have hux : u x = 0 :=
            abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) (by positivity)).mp hx)
          simp [hux]
      rw [integral_congr_ae hae_2]
      simp only [Pi.zero_apply, integral_zero, mul_zero]
      exact mul_nonneg hC_vol_nn (Real.rpow_nonneg
        (setIntegral_nonneg (measurableSet_halfAnnulus hN2 R)
          fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    · rcases eq_or_lt_of_le hV_nn with hV0 | hV_pos
      · exfalso
        have hmeas0 : volume (halfAnnulus hN2 R) = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp hV0.symm).resolve_right hfin.ne
        simp only [Ip, Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure,
          lt_self_iff_false] at hIp_pos
      · let K : ℝ := Ip ^ w₁ * V ^ w₂
        have hK_pos : 0 < K :=
          mul_pos (Real.rpow_pos_of_pos hIp_pos _) (Real.rpow_pos_of_pos hV_pos _)
        have hpt : ∀ x, u x ^ 2 ≤
            K * (w₁ * (|u x| ^ (p + 1) / Ip) + w₂ * (1 / V)) := by
          intro x
          have hy := Real.geom_mean_le_arith_mean2_weighted hw₁_pos.le hw₂_pos.le
            (div_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) (p + 1)) hIp_nn)
            (div_nonneg zero_le_one hV_nn) hw_sum
          have h1 : (|u x| ^ (p + 1) / Ip) ^ w₁ = u x ^ 2 / Ip ^ w₁ := by
            rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hIp_nn,
              ← Real.rpow_mul (abs_nonneg _), hpw₁, Real.rpow_two, sq_abs]
          have h2 : (1 / V) ^ w₂ = 1 / V ^ w₂ := by
            rw [Real.div_rpow zero_le_one hV_nn, Real.one_rpow]
          rw [h1, h2, div_mul_div_comm, mul_one, div_le_iff₀ hK_pos, mul_comm _ K] at hy
          exact hy
        have hconst_ann : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ w₂ * (1 / V))
            (halfAnnulus hN2 R) := integrableOn_const (hs := hfin.ne)
        have hp_div : IntegrableOn (fun x ↦ w₁ * (|u x| ^ (p + 1) / Ip))
            (halfAnnulus hN2 R) := by
          have hfun : (fun x ↦ w₁ * (|u x| ^ (p + 1) / Ip)) =
              fun x ↦ (w₁ / Ip) * |u x| ^ (p + 1) := by ext x; ring
          rw [hfun]
          exact hint_p_ann.const_mul (w₁ / Ip)
        have hint_rhs : IntegrableOn
            (fun x ↦ K * (w₁ * (|u x| ^ (p + 1) / Ip) + w₂ * (1 / V)))
            (halfAnnulus hN2 R) :=
          (hp_div.add hconst_ann).const_mul K
        have h_int_le : ∫ x in halfAnnulus hN2 R, u x ^ 2 ≤ K := by
          calc ∫ x in halfAnnulus hN2 R, u x ^ 2
              ≤ ∫ x in halfAnnulus hN2 R,
                  K * (w₁ * (|u x| ^ (p + 1) / Ip) + w₂ * (1 / V)) :=
                setIntegral_mono_on hint_2_ann hint_rhs (measurableSet_halfAnnulus hN2 R)
                  fun x _ ↦ hpt x
            _ = K * ((w₁ / Ip) * Ip + (w₂ * (1 / V)) * V) := by
                rw [integral_const_mul, integral_add hp_div hconst_ann,
                  setIntegral_const, smul_eq_mul, mul_comm V]
                have hp_int_eq : (∫ x in halfAnnulus hN2 R, w₁ * (|u x| ^ (p + 1) / Ip)) =
                    (w₁ / Ip) * Ip := by
                  have hfun : (fun x ↦ w₁ * (|u x| ^ (p + 1) / Ip)) =
                      fun x ↦ (w₁ / Ip) * |u x| ^ (p + 1) := by ext x; ring
                  rw [hfun, integral_const_mul]
                rw [hp_int_eq]
            _ = K := by
                have hsum1 : (w₁ / Ip) * Ip + (w₂ * (1 / V)) * V = 1 := by
                  rw [div_mul_cancel₀ _ hIp_pos.ne', mul_one_div, div_mul_cancel₀ _ hV_pos.ne']
                  exact hw_sum
                rw [hsum1, mul_one]
        have hvol_le : V ≤ (2 * R) ^ N * V₁ := by
          have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
            ⟨⟨0, inwardUnitNormal hN2, fun h ↦ by
              have hnorm := norm_inwardUnitNormal hN2
              simp [← h] at hnorm⟩⟩
          calc V ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R)) :=
                measureReal_mono hsub_ball measure_ball_lt_top.ne
            _ = (2 * R) ^ N * V₁ := by
                simp only [V₁, Measure.real,
                  Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin N))
                    (mul_pos two_pos hR).le,
                  finrank_euclideanSpace_fin, ENNReal.toReal_mul,
                  ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * R) ^ N)]
        have hvol_pow : V ^ w₂ ≤ C_vol * R ^ 2 := by
          calc V ^ w₂ ≤ ((2 * R) ^ N * V₁) ^ w₂ :=
                Real.rpow_le_rpow hV_nn hvol_le hw₂_pos.le
            _ = ((2 : ℝ) ^ N * V₁ * R ^ N) ^ w₂ := by ring_nf
            _ = C_vol * (R ^ N) ^ w₂ := Real.mul_rpow (by positivity) (by positivity)
            _ = C_vol * R ^ 2 := by
                rw [← Real.rpow_natCast R N, ← Real.rpow_mul hR.le]
                have hexp : (N : ℝ) * w₂ = 2 := by dsimp [w₂]; field_simp
                rw [hexp, Real.rpow_two]
        have hprod : ∫ x in halfAnnulus hN2 R, u x ^ 2 ≤ (C_vol * Ip ^ w₁) * R ^ 2 := by
          calc ∫ x in halfAnnulus hN2 R, u x ^ 2
              ≤ Ip ^ w₁ * V ^ w₂ := h_int_le
            _ ≤ Ip ^ w₁ * (C_vol * R ^ 2) :=
                mul_le_mul_of_nonneg_left hvol_pow (Real.rpow_nonneg hIp_nn _)
            _ = (C_vol * Ip ^ w₁) * R ^ 2 := by ring
        calc R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN2 R, u x ^ 2
            ≤ R ^ (-2 : ℝ) * ((C_vol * Ip ^ w₁) * R ^ 2) :=
              mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hR.le _)
          _ = C_vol * Ip ^ w₁ := by
              have hcancel : R ^ (-2 : ℝ) * R ^ 2 = 1 := by
                rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]
                norm_num
              calc R ^ (-2 : ℝ) * ((C_vol * Ip ^ w₁) * R ^ 2)
                  = (C_vol * Ip ^ w₁) * (R ^ (-2 : ℝ) * R ^ 2) := by ring
                _ = C_vol * Ip ^ w₁ := by rw [hcancel, mul_one]
  have hann_t0 := tendsto_setIntegral_halfAnnulus_zero hN2
    (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint_up
  have hrpow_t0 : Tendsto
      (fun R : ℝ ↦ C_vol * (∫ x in halfAnnulus hN2 R, |u x| ^ (p + 1)) ^ w₁)
      atTop (𝓝 0) := by
    have h0 : Tendsto
        (fun R : ℝ ↦ (∫ x in halfAnnulus hN2 R, |u x| ^ (p + 1)) ^ w₁)
        atTop (𝓝 ((0 : ℝ) ^ w₁)) :=
      hann_t0.rpow_const (Or.inr hw₁_pos.le)
    rw [Real.zero_rpow hw₁_pos.ne'] at h0
    simpa using h0.const_mul C_vol
  refine squeeze_zero' (Eventually.of_forall fun R ↦ ?_) ?_ hrpow_t0
  · have hr2_nn : 0 ≤ R ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      positivity
    exact mul_nonneg hr2_nn
      (setIntegral_nonneg (measurableSet_halfAnnulus hN2 R) fun _ _ ↦ sq_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact hR_bound hR

/-- **Theorem 1.1.** Let $u \in C^2(\overline{\mathbb{R}^N_+})$ be a globally
stable classical solution of the mixed Neumann problem Eq. (1.2) or the mixed
Dirichlet–Neumann problem Eq. (1.3) with $\lambda > 0$. Assume:
1. $p > 1$ and $q > 1$ if $N = 2$;
2. $1 < p \le \frac{N+2}{N-2}$ and $q > 1$, or $p > \frac{N+2}{N-2}$ and $2q - p - 1 \ge 0$, if
   $N \ge 3$.

Then $u \equiv 0$ on $\overline{\mathbb{R}^N_+}$. -/
theorem stable_eq_zero {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 < lam)
    (hexp : N = 2 ∨ (3 ≤ N ∧ (p ≤ (N + 2 : ℝ) / (N - 2) ∨ 0 ≤ 2 * q - p - 1)))
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsStableSol hN p q lam u) :
    ∀ x ∈ closedUpperHalfSpace hN, u x = 0 := by
  have hu_sol := hu.isHalfSpaceMixedSol
  have hu_cont := hu_sol.contDiffOn.continuousOn
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h_subcrit_aux : ((N : ℝ) - 2 * ((p + 1) / (p - 1)) < 0) →
      ∀ x ∈ closedUpperHalfSpace hN, u x = 0 := by
    intro hneg
    obtain ⟨C, hC, hest_all⟩ := integral_estimate_radius_of_isStableSol hN hp hq
    have htend : Tendsto (fun R : ℝ ↦ ∫ x in halfBall hN R, |u x| ^ (p + 1)) atTop (𝓝 0) := by
      have hrpow_t0 : Tendsto (fun R : ℝ ↦ C * R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1))))
          atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (neg_pos.mpr hneg)).const_mul C
      refine squeeze_zero' (Eventually.of_forall fun R ↦ ?_) ?_ hrpow_t0
      · exact setIntegral_nonneg (measurableSet_halfBall hN R)
          fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have h1 : 0 ≤ ∫ x in halfBall hN R, ‖gradient u x‖ ^ 2 :=
          setIntegral_nonneg (measurableSet_halfBall hN R) fun _ _ ↦ sq_nonneg _
        have h2 : 0 ≤ ∫ x in halfBall hN R, lam * u x ^ 2 :=
          setIntegral_nonneg (measurableSet_halfBall hN R) fun _ _ ↦ by positivity
        have h4 : 0 ≤ ∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1] :=
          setIntegral_nonneg (μ := μHE[N - 1]) (measurableSet_sigmaOneBall hN R)
            fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        linarith [hest_all hlam hu hR]
    exact eq_zero_of_halfBall_rpow_tendsto_zero hN hp hu_cont htend
  rcases hexp with rfl | ⟨hN3, hcase⟩
  · apply h_subcrit_aux
    rw [Nat.cast_ofNat, sub_lt_zero, ← mul_div_assoc, lt_div_iff₀ hp1]
    linarith
  · have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      linarith
    rcases hcase with hp_le | hpq
    · rcases lt_or_eq_of_le hp_le with hp_lt | rfl
      · apply h_subcrit_aux
        rw [lt_div_iff₀ hN2_pos] at hp_lt
        rw [sub_lt_zero, ← mul_div_assoc, lt_div_iff₀ hp1]
        nlinarith
      · obtain ⟨C₁, hC₁, hest1_all⟩ := integral_estimate_annulus_of_isStableSol hN hp hq
        obtain ⟨C₂, hC₂, hest2_all⟩ := integral_estimate_radius_of_isStableSol hN hp hq
        have hexp_zero : (N : ℝ) - 2 * (((N + 2 : ℝ) / (N - 2) + 1) /
            ((N + 2 : ℝ) / (N - 2) - 1)) = 0 := by field_simp; ring
        obtain ⟨_, _, hint_up, _⟩ := integrableOn_all_of_halfBall_bound hN hp hq hlam hu_sol
          zero_lt_one (M := C₂) fun {R} hR ↦ by
            have hb := hest2_all hlam hu (by linarith : 0 < R)
            rw [hexp_zero, Real.rpow_zero, mul_one] at hb
            exact hb
        have h_ann_t0 := critical_holder_annulus_tendsto_zero hN3 hu_cont hint_up
        have htend : Tendsto (fun R : ℝ ↦
            ∫ x in halfBall hN R, |u x| ^ (((N + 2 : ℝ) / (N - 2)) + 1)) atTop (𝓝 0) := by
          refine squeeze_zero' (Eventually.of_forall fun R ↦ ?_) ?_
            (by simpa only [mul_zero] using h_ann_t0.const_mul C₁)
          · exact setIntegral_nonneg (measurableSet_halfBall hN R)
              fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
            have h1 : 0 ≤ ∫ x in halfBall hN R, ‖gradient u x‖ ^ 2 :=
              setIntegral_nonneg (measurableSet_halfBall hN R) fun _ _ ↦ sq_nonneg _
            have h2 : 0 ≤ ∫ x in halfBall hN R, lam * u x ^ 2 :=
              setIntegral_nonneg (measurableSet_halfBall hN R) fun _ _ ↦ by positivity
            have h4 : 0 ≤ ∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1] :=
              setIntegral_nonneg (μ := μHE[N - 1]) (measurableSet_sigmaOneBall hN R)
                fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
            have hb := hest1_all hlam hu hR
            linarith [mul_assoc C₁ (R ^ (-2 : ℝ)) (∫ x in halfAnnulus hN R, u x ^ 2)]
        exact eq_zero_of_halfBall_rpow_tendsto_zero hN hp hu_cont htend
    · by_cases hp_le : p ≤ (N + 2 : ℝ) / (N - 2)
      · rcases lt_or_eq_of_le hp_le with hp_lt | rfl
        · apply h_subcrit_aux
          rw [lt_div_iff₀ hN2_pos] at hp_lt
          rw [sub_lt_zero, ← mul_div_assoc, lt_div_iff₀ hp1]
          nlinarith
        · obtain ⟨C₁, hC₁, hest1_all⟩ := integral_estimate_annulus_of_isStableSol hN hp hq
          obtain ⟨C₂, hC₂, hest2_all⟩ := integral_estimate_radius_of_isStableSol hN hp hq
          have hexp_zero : (N : ℝ) - 2 * (((N + 2 : ℝ) / (N - 2) + 1) /
              ((N + 2 : ℝ) / (N - 2) - 1)) = 0 := by field_simp; ring
          obtain ⟨_, _, hint_up, _⟩ := integrableOn_all_of_halfBall_bound hN hp hq hlam hu_sol
            zero_lt_one (M := C₂) fun {R} hR ↦ by
              have hb := hest2_all hlam hu (by linarith : 0 < R)
              rw [hexp_zero, Real.rpow_zero, mul_one] at hb
              exact hb
          have h_ann_t0 := critical_holder_annulus_tendsto_zero hN3 hu_cont hint_up
          have htend : Tendsto (fun R : ℝ ↦
              ∫ x in halfBall hN R, |u x| ^ (((N + 2 : ℝ) / (N - 2)) + 1)) atTop (𝓝 0) := by
            refine squeeze_zero' (Eventually.of_forall fun R ↦ ?_) ?_
              (by simpa only [mul_zero] using h_ann_t0.const_mul C₁)
            · exact setIntegral_nonneg (measurableSet_halfBall hN R)
                fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
            · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
              have h1 : 0 ≤ ∫ x in halfBall hN R, ‖gradient u x‖ ^ 2 :=
                setIntegral_nonneg (measurableSet_halfBall hN R) fun _ _ ↦ sq_nonneg _
              have h2 : 0 ≤ ∫ x in halfBall hN R, lam * u x ^ 2 :=
                setIntegral_nonneg (measurableSet_halfBall hN R) fun _ _ ↦ by positivity
              have h4 : 0 ≤ ∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1] :=
                setIntegral_nonneg (μ := μHE[N - 1]) (measurableSet_sigmaOneBall hN R)
                  fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
              have hb := hest1_all hlam hu hR
              linarith [mul_assoc C₁ (R ^ (-2 : ℝ)) (∫ x in halfAnnulus hN R, u x ^ 2)]
          exact eq_zero_of_halfBall_rpow_tendsto_zero hN hp hu_cont htend
      · push Not at hp_le
        obtain ⟨C₁, hC₁, hest1_all⟩ := integral_estimate_annulus_of_isStableSol hN hp hq
        obtain ⟨C₂, hC₂, hest2_all⟩ := integral_estimate_radius_of_isStableSol hN hp hq
        let C := max C₁ C₂
        have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left C₁ C₂)
        refine eq_zero_of_supercritical_integral_estimates hN3 hu_sol hp hq hlam hp_le hpq
          le_rfl hC zero_lt_one (fun R hR ↦ ?_) (fun R hR ↦ ?_)
        · have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
          have hann_nn : 0 ≤ R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2 :=
            mul_nonneg (Real.rpow_nonneg hR_pos.le _)
              (setIntegral_nonneg (measurableSet_halfAnnulus hN R) fun _ _ ↦ sq_nonneg _)
          calc (∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
                (∫ x in halfBall hN R, lam * u x ^ 2) +
                (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
                (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1])
              ≤ C₁ * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2 := hest1_all hlam hu hR_pos
            _ ≤ C * (R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2) := by
                rw [mul_assoc C₁]
                exact mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hann_nn
            _ = 0 + C * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2 := by ring
        · have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
          have hr_nn : 0 ≤ R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1))) :=
            Real.rpow_nonneg hR_pos.le _
          calc (∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
                (∫ x in halfBall hN R, lam * u x ^ 2) +
                (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
                (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1])
              ≤ C₂ * R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1))) := hest2_all hlam hu hR_pos
            _ ≤ C * R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1))) :=
                mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hr_nn
            _ = 0 + C * R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1))) := by ring

end Theorem1_1

/-! ### Theorems 1.2 and 1.3: Exterior Stability Classification for $N \ge 3$ -/

section ExteriorTheorems

/-- **Theorem 1.2.** Let $N \ge 3$, $\lambda > 0$, $p \in (1, \frac{N+2}{N-2})$,
$q > \frac{N}{N-2}$, and let $u \in C^2(\overline{\mathbb{R}^N_+})$ be a classical solution of
Eq. (1.2) or Eq. (1.3) that is stable outside a compact set $\mathcal{K}$. Assume
$$\|u\|_{L^\infty(\mathbb{R}^N_+)}^{p-1}
  < \lambda \left(\frac{N}{2} - \frac{N-1}{q+1}\right)
    \left(\frac{N}{p+1} - \frac{N-1}{q+1}\right)^{-1}.$$
Then $u \equiv 0$ on $\overline{\mathbb{R}^N_+}$. -/
theorem subcritical_stableOutsideCompact_eq_zero {N : ℕ} (hN : 3 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hp_sub : p < (N + 2 : ℝ) / (N - 2)) (hq : (N : ℝ) / (N - 2) < q)
    (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hu : IsStableOutsideCompact (by omega : 2 ≤ N) p q lam u K)
    (hlinf_fin : eLpNorm u ⊤ (volume.restrict (upperHalfSpace (by omega : 2 ≤ N))) ≠ ⊤)
    (hlinf_lt :
      (eLpNorm u ⊤ (volume.restrict (upperHalfSpace (by omega : 2 ≤ N)))).toReal ^ (p - 1) <
        lam * ((N : ℝ) / 2 - ((N : ℝ) - 1) / (q + 1)) *
          ((N : ℝ) / (p + 1) - ((N : ℝ) - 1) / (q + 1))⁻¹) :
    ∀ x ∈ closedUpperHalfSpace (by omega : 2 ≤ N), u x = 0 := by
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_sub2 : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hq1 : 1 < q := by
    rw [div_lt_iff₀ hN_sub2] at hq
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq_pos : 0 < q + 1 := by linarith
  have hp_pos : 0 < p + 1 := by linarith
  have hq_ineq : 2 * ((N : ℝ) - 1) < (q + 1) * ((N : ℝ) - 2) := by
    rw [div_lt_iff₀ hN_sub2] at hq; linarith
  have hp_ineq : (p + 1) * ((N : ℝ) - 2) < 2 * (N : ℝ) := by
    rw [lt_div_iff₀ hN_sub2] at hp_sub; linarith
  have hc_grad : 0 < ((N : ℝ) - 2) / 2 - ((N : ℝ) - 1) / (q + 1) := by
    rw [sub_pos, div_lt_div_iff₀ hq_pos two_pos]; linarith
  have hc_mass : 0 < (N : ℝ) / 2 - ((N : ℝ) - 1) / (q + 1) := by linarith
  have hc_pow : 0 < (N : ℝ) / (p + 1) - ((N : ℝ) - 1) / (q + 1) := by
    have h1 : ((N : ℝ) - 2) / 2 < (N : ℝ) / (p + 1) := by
      rw [div_lt_div_iff₀ two_pos hp_pos]; linarith
    linarith
  obtain ⟨R, hK_sub⟩ := hu.1.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  let R₀ : ℝ := max R 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hK_ball : K ⊆ Metric.ball 0 (R₀ + 1) :=
    hK_sub.trans (Metric.closedBall_subset_ball (by dsimp [R₀]; linarith [le_max_left R 1]))
  obtain ⟨C, hC, hest_all⟩ := integral_estimate_radius_of_isStableOutsideCompact hN2 hp hq1
  obtain ⟨C₀, hC₀, hest⟩ := hest_all hlam (by positivity) hu hK_ball
  let R_min : ℝ := 2 * (R₀ + 1) + 1
  have hexp_neg : (N : ℝ) - 2 * ((p + 1) / (p - 1)) < 0 := by
    rw [sub_lt_zero, ← mul_div_assoc, lt_div_iff₀ hp1]; nlinarith
  have hu_sol := hu.isHalfSpaceMixedSol
  have hu_cont := hu_sol.contDiffOn.continuousOn
  obtain ⟨hint_grad, hint_u2, hint_up, hint_uq⟩ :=
    integrableOn_all_of_halfBall_bound hN2 hp hq1 hlam hu_sol
      (R_min := R_min) (M := C₀ + C * R_min ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1)))) (by positivity)
      fun {r} hr ↦ by
        have hr_gt : 2 * (R₀ + 1) < r := by linarith
        have hr_rpow : r ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1))) ≤
            R_min ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1))) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hr.le hexp_neg.le
        have hmul := mul_le_mul_of_nonneg_left hr_rpow hC.le
        linarith [hest hr_gt]
  have hcomb := combined_pohozaev_energy_identity hN2 hp hq1 hlam hu_sol
    hint_grad hint_u2 hint_up hint_uq
  have hgrad_nn : 0 ≤ ∫ x in upperHalfSpace hN2, ‖gradient u x‖ ^ 2 :=
    setIntegral_nonneg (isOpen_upperHalfSpace hN2).measurableSet fun _ _ ↦ sq_nonneg _
  have h_ineq1 :
      (((N : ℝ) / 2) - ((N : ℝ) - 1) / (q + 1)) * lam *
        (∫ x in upperHalfSpace hN2, u x ^ 2) ≤
      (((N : ℝ) / (p + 1)) - ((N : ℝ) - 1) / (q + 1)) *
        (∫ x in upperHalfSpace hN2, |u x| ^ (p + 1)) := by
    have h1 : 0 ≤ (((N : ℝ) - 2) / 2 - ((N : ℝ) - 1) / (q + 1)) *
        (∫ x in upperHalfSpace hN2, ‖gradient u x‖ ^ 2) :=
      mul_nonneg hc_grad.le hgrad_nn
    linarith
  let M : ℝ := (eLpNorm u ⊤ (volume.restrict (upperHalfSpace hN2))).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hu_le_M : ∀ x ∈ upperHalfSpace hN2, |u x| ≤ M := by
    have hae_le : ∀ᵐ x ∂(volume.restrict (upperHalfSpace hN2)), |u x| ≤ M := by
      have hu_aemeas : AEStronglyMeasurable u (volume.restrict (upperHalfSpace hN2)) :=
        (hu_cont.mono (upperHalfSpace_subset_closedUpperHalfSpace hN2)).aestronglyMeasurable
          (isOpen_upperHalfSpace hN2).measurableSet
      have h := ae_le_eLpNormEssSup (f := u) (μ := volume.restrict (upperHalfSpace hN2))
      refine h.mono fun x hx ↦ ?_
      rw [eLpNorm_exponent_top hu_aemeas] at hlinf_fin
      dsimp [M]
      rw [eLpNorm_exponent_top hu_aemeas, ← Real.norm_eq_abs]
      refine (ENNReal.ofReal_le_iff_le_toReal hlinf_fin).mp ?_
      rw [ofReal_norm]
      exact hx
    let S_exc : Set (EuclideanSpace ℝ (Fin N)) :=
      upperHalfSpace hN2 ∩ (fun y ↦ |u y|) ⁻¹' Set.Ioi M
    have hopen : IsOpen S_exc :=
      ((hu_cont.mono (upperHalfSpace_subset_closedUpperHalfSpace hN2)).abs).isOpen_inter_preimage
        (isOpen_upperHalfSpace hN2) isOpen_Ioi
    have hdiff : S_exc = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have hpos_meas : 0 < volume.restrict (upperHalfSpace hN2) S_exc := by
        rw [Measure.restrict_apply hopen.measurableSet, inter_eq_left.mpr inter_subset_left]
        exact hopen.measure_pos volume ⟨x, hx⟩
      have hzero_meas : volume.restrict (upperHalfSpace hN2) S_exc = 0 := by
        rw [ae_iff] at hae_le
        rw [Measure.restrict_apply' (isOpen_upperHalfSpace hN2).measurableSet] at hae_le ⊢
        have hset_eq : S_exc ∩ upperHalfSpace hN2 =
            {y | ¬|u y| ≤ M} ∩ upperHalfSpace hN2 := by
          ext y
          simp only [S_exc, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq,
            not_le]
          tauto
        rw [hset_eq]
        exact hae_le
      exact hpos_meas.ne' hzero_meas
    intro x hx
    by_contra hnot
    have hxS : x ∈ S_exc := ⟨hx, not_le.mp hnot⟩
    rw [hdiff] at hxS
    exact hxS
  have hint_up_le : (∫ x in upperHalfSpace hN2, |u x| ^ (p + 1)) ≤
      M ^ (p - 1) * (∫ x in upperHalfSpace hN2, u x ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_up (hint_u2.const_mul _)
      (isOpen_upperHalfSpace hN2).measurableSet fun x hx ↦ ?_
    by_cases hu0 : u x = 0
    · simp [hu0, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
    · have habs_pos : 0 < |u x| := abs_pos.mpr hu0
      have hpow_eq : |u x| ^ (p + 1) = |u x| ^ (p - 1) * u x ^ 2 := by
        calc |u x| ^ (p + 1) = |u x| ^ ((p - 1) + 2) := by ring_nf
          _ = |u x| ^ (p - 1) * |u x| ^ (2 : ℝ) := Real.rpow_add habs_pos _ _
          _ = |u x| ^ (p - 1) * u x ^ 2 := by simp [sq_abs]
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) (hu_le_M x hx) hp1.le) (sq_nonneg _)
  have hu2_nn : 0 ≤ ∫ x in upperHalfSpace hN2, u x ^ 2 :=
    setIntegral_nonneg (isOpen_upperHalfSpace hN2).measurableSet fun _ _ ↦ sq_nonneg _
  have h_ineq2 :
      (((N : ℝ) / 2) - ((N : ℝ) - 1) / (q + 1)) * lam *
        (∫ x in upperHalfSpace hN2, u x ^ 2) ≤
      (((N : ℝ) / (p + 1)) - ((N : ℝ) - 1) / (q + 1)) * M ^ (p - 1) *
        (∫ x in upperHalfSpace hN2, u x ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hint_up_le hc_pow.le
    linarith
  have hcoeff_lt :
      (((N : ℝ) / (p + 1)) - ((N : ℝ) - 1) / (q + 1)) * M ^ (p - 1) <
      (((N : ℝ) / 2) - ((N : ℝ) - 1) / (q + 1)) * lam := by
    have h1 := mul_lt_mul_of_pos_left hlinf_lt hc_pow
    have hne : ((N : ℝ) / (p + 1) - ((N : ℝ) - 1) / (q + 1)) ≠ 0 := hc_pow.ne'
    have hcancel : (((N : ℝ) / (p + 1)) - ((N : ℝ) - 1) / (q + 1)) *
        (lam * ((N : ℝ) / 2 - ((N : ℝ) - 1) / (q + 1)) *
          ((N : ℝ) / (p + 1) - ((N : ℝ) - 1) / (q + 1))⁻¹) =
        (((N : ℝ) / 2) - ((N : ℝ) - 1) / (q + 1)) * lam := by
      calc (((N : ℝ) / (p + 1)) - ((N : ℝ) - 1) / (q + 1)) *
            (lam * ((N : ℝ) / 2 - ((N : ℝ) - 1) / (q + 1)) *
              ((N : ℝ) / (p + 1) - ((N : ℝ) - 1) / (q + 1))⁻¹)
          = (lam * ((N : ℝ) / 2 - ((N : ℝ) - 1) / (q + 1))) *
              ((((N : ℝ) / (p + 1)) - ((N : ℝ) - 1) / (q + 1)) *
                ((N : ℝ) / (p + 1) - ((N : ℝ) - 1) / (q + 1))⁻¹) := by ring
        _ = (lam * ((N : ℝ) / 2 - ((N : ℝ) - 1) / (q + 1))) * 1 := by
              rw [mul_inv_cancel₀ hne]
        _ = (((N : ℝ) / 2) - ((N : ℝ) - 1) / (q + 1)) * lam := by ring
    linarith
  have hu2_zero : ∫ x in upperHalfSpace hN2, u x ^ 2 = 0 := by nlinarith
  exact eq_zero_of_setIntegral_sq_eq_zero hN2 hu_sol.contDiffOn.continuousOn hint_u2 hu2_zero

/-- **Theorem 1.3.** Let $N \ge 3$, $\lambda > 0$, and let
$u \in C^2(\overline{\mathbb{R}^N_+})$ be a classical solution of Eq. (1.2) or Eq. (1.3)
that is stable outside a compact set $\mathcal{K}$. Assume $p \ge \frac{N+2}{N-2}$ with
$2q - p - 1 \ge 0$. Then $u \equiv 0$ on $\overline{\mathbb{R}^N_+}$. -/
theorem supercritical_stableOutsideCompact_eq_zero {N : ℕ} (hN : 3 ≤ N) {p q lam : ℝ}
    (hp_ge : (N + 2 : ℝ) / (N - 2) ≤ p) (hpq : 0 ≤ 2 * q - p - 1) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hu : IsStableOutsideCompact (by omega : 2 ≤ N) p q lam u K) :
    ∀ x ∈ closedUpperHalfSpace (by omega : 2 ≤ N), u x = 0 := by
  have hN2 : 2 ≤ N := by omega
  have hN_sub2 : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hp : 1 < p := by
    have h1 : 1 < (N + 2 : ℝ) / (N - 2) := by
      rw [one_lt_div hN_sub2]; linarith
    exact lt_of_lt_of_le h1 hp_ge
  have hq : 1 < q := by linarith
  obtain ⟨R, hK_sub⟩ := hu.1.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  let R₀ : ℝ := max R 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hK_ball : K ⊆ Metric.ball 0 (R₀ + 1) :=
    hK_sub.trans (Metric.closedBall_subset_ball (by dsimp [R₀]; linarith [le_max_left R 1]))
  have hu_sol := hu.isHalfSpaceMixedSol
  rcases eq_or_lt_of_le hp_ge with rfl | hp_gt
  · obtain ⟨C, hC, hest_all⟩ := integral_estimate_radius_of_isStableOutsideCompact hN2 hp hq
    obtain ⟨C₀, hC₀, hest⟩ := hest_all hlam (by positivity) hu hK_ball
    have hexp_zero : (N : ℝ) - 2 * (((N + 2 : ℝ) / (N - 2) + 1) /
        ((N + 2 : ℝ) / (N - 2) - 1)) = 0 := by field_simp; ring
    obtain ⟨hint_grad, hint_u2, hint_up, hint_uq⟩ :=
      integrableOn_all_of_halfBall_bound hN2 hp hq hlam hu_sol
        (R_min := 2 * (R₀ + 1) + 1) (M := C₀ + C) (by positivity) fun {r} hr ↦ by
          have hb := hest (by linarith : 2 * (R₀ + 1) < r)
          rw [hexp_zero, Real.rpow_zero, mul_one] at hb
          exact hb
    have hpoh := pohozaev_halfSpace_identity hN2 hp hq hlam hu_sol
      hint_grad hint_u2 hint_up hint_uq
    have henr := energy_halfSpace_identity hN2 hp hq hlam hu_sol
      hint_grad hint_u2 hint_up hint_uq
    have hp_id : (N : ℝ) / (((N + 2 : ℝ) / (N - 2)) + 1) = ((N : ℝ) - 2) / 2 := by
      field_simp; ring
    rw [hp_id] at hpoh
    have h_ident : lam * (∫ x in upperHalfSpace hN2, u x ^ 2) =
        (((N : ℝ) - 1) / (q + 1) - ((N : ℝ) - 2) / 2) *
          (∫ x in sigmaOne hN2, |u x| ^ (q + 1) ∂μHE[N - 1]) := by
      linear_combination hpoh - (((N : ℝ) - 2) / 2) * henr
    have hq_ineq : 2 * ((N : ℝ) - 1) ≤ (q + 1) * ((N : ℝ) - 2) := by
      have hpq' : ((N : ℝ) + 2) / ((N : ℝ) - 2) ≤ 2 * q - 1 := by linarith
      rw [div_le_iff₀ hN_sub2] at hpq'
      linarith
    have hcoeff_nonpos : ((N : ℝ) - 1) / (q + 1) - ((N : ℝ) - 2) / 2 ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ (by linarith) two_pos]
      linarith
    have hsig_nn : 0 ≤ ∫ x in sigmaOne hN2, |u x| ^ (q + 1) ∂μHE[N - 1] :=
      setIntegral_nonneg (μ := μHE[N - 1]) (measurableSet_sigmaOne_local hN2)
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hu2_nn : 0 ≤ ∫ x in upperHalfSpace hN2, u x ^ 2 :=
      setIntegral_nonneg (isOpen_upperHalfSpace hN2).measurableSet fun _ _ ↦ sq_nonneg _
    have hu2_zero : ∫ x in upperHalfSpace hN2, u x ^ 2 = 0 := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos hsig_nn]
    exact eq_zero_of_setIntegral_sq_eq_zero hN2 hu_sol.contDiffOn.continuousOn hint_u2 hu2_zero
  · obtain ⟨C₁, hC₁, hest1_all⟩ := integral_estimate_annulus_of_isStableOutsideCompact hN2 hp hq
    obtain ⟨C₀₁, hC₀₁, hest1⟩ := hest1_all hlam (by positivity) hu hK_ball
    obtain ⟨C₂, hC₂, hest2_all⟩ := integral_estimate_radius_of_isStableOutsideCompact hN2 hp hq
    obtain ⟨C₀₂, hC₀₂, hest2⟩ := hest2_all hlam (by positivity) hu hK_ball
    let C := max C₁ C₂
    let C₀ := max C₀₁ C₀₂
    let R_min : ℝ := 2 * (R₀ + 1) + 1
    have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left C₁ C₂)
    have hC₀ : 0 ≤ C₀ := le_trans hC₀₁.le (le_max_left C₀₁ C₀₂)
    refine eq_zero_of_supercritical_integral_estimates hN hu_sol hp hq hlam hp_gt hpq
      hC₀ hC (R_min := R_min) (by positivity) (fun R hR ↦ ?_) (fun R hR ↦ ?_)
    · have hR_gt : 2 * (R₀ + 1) < R := by linarith
      have hR_pos : 0 < R := lt_trans (by positivity) hR_gt
      have hann_nn : 0 ≤ R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN2 R, u x ^ 2 :=
        mul_nonneg (Real.rpow_nonneg hR_pos.le _)
          (setIntegral_nonneg (measurableSet_halfAnnulus hN2 R) fun _ _ ↦ sq_nonneg _)
      have hb := hest1 hR_gt
      have hC_le : C₁ * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN2 R, u x ^ 2 ≤
          C * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN2 R, u x ^ 2 := by
        rw [mul_assoc C₁, mul_assoc C]
        exact mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hann_nn
      linarith [le_max_left C₀₁ C₀₂]
    · have hR_gt : 2 * (R₀ + 1) < R := by linarith
      have hR_pos : 0 < R := lt_trans (by positivity) hR_gt
      have hr_nn : 0 ≤ R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1))) :=
        Real.rpow_nonneg hR_pos.le _
      have hb := hest2 hR_gt
      have hC_le : C₂ * R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1))) ≤
          C * R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1))) :=
        mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hr_nn
      linarith [le_max_right C₀₁ C₀₂]

end ExteriorTheorems

end Papers.arxiv_2107_04999

end
