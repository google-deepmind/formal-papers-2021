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
public import Papers.arxiv_2107_03902.HarmonicKernel1D
public import Papers.arxiv_2107_03902.NewtonShell
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Volterra Reduction and Radial Bubble Classification

This module builds on the Newton shell integral identity (`radial_integral_eq_1d` from
`Papers.«arxiv-2107.03902».NewtonShell`) to establish:
- Decay at infinity, 1D Volterra differentiation, monotonicity, and the Volterra integral identity
  for radial solutions of the anisotropic integral equation.
- The exact Volterra identity for the explicit anisotropic bubble profile `anisotropicBubble`.
- Radial bubble classification for positive continuous radial solutions of both the critical scalar
  anisotropic integral equation (`radial_critical_solution_eq_bubble`) and the critical anisotropic
  integral system (`radial_critical_system_eq_bubbles`) in Yating Niu, *Liouville type theorem of
  integral equation with anisotropic structure* (`arXiv:2107.03902v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {n : ℕ}

/-! ### Part 1: 1D Volterra Identity and Decay at Infinity -/

/-- Continuity of the Volterra flux $t \mapsto t^{-(N-1)} \int_0^t s^{N-1} h(s)\,ds$ on
$[0, \infty)$ for any $N > 2$ and continuous $h$ on $[0, \infty)$. -/
private theorem continuousOn_volterraFlux {N : ℝ} (hN : 2 < N) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Ici 0)) :
    ContinuousOn (fun t : ℝ ↦ t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h s) (Ici 0) := by
  have hN1 : 0 < N - 1 := by linarith
  have hsh_cont : ContinuousOn (fun s : ℝ ↦ s ^ (N - 1) * h s) (Ici 0) :=
    ContinuousOn.mul
      (fun s _ ↦ (continuousAt_id.rpow_const (Or.inr hN1.le)).continuousWithinAt) hh_cont
  intro t₀ ht₀
  rcases eq_or_lt_of_le (mem_Ici.mp ht₀) with rfl | ht₀_pos
  · -- Continuity from the right at 0 using |G t| ≤ M * t on (0, 1]
    have hval0 : (0 : ℝ) ^ (-(N - 1)) * ∫ s in (0 : ℝ)..0, s ^ (N - 1) * h s = 0 := by simp
    rw [ContinuousWithinAt, hval0]
    obtain ⟨M, hM_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hh_cont.mono (fun s (hs : s ∈ Icc (0 : ℝ) 1) ↦ hs.1))
    have hM_nn : 0 ≤ max M 0 := le_max_right M 0
    set C := max M 0
    have hbound : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
        ‖t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h s‖ ≤ C * t := by
      have hmem : Ico (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Ico_mem_nhdsGE zero_lt_one
      filter_upwards [hmem] with t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp
      · have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ (N - 1) * h s) volume 0 t :=
          (hsh_cont.mono (fun s (hs : s ∈ Icc (0 : ℝ) t) ↦ hs.1)).intervalIntegrable_of_Icc ht.1
        have hle : ‖∫ s in (0 : ℝ)..t, s ^ (N - 1) * h s‖ ≤
            ∫ s in (0 : ℝ)..t, t ^ (N - 1) * C := by
          refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
          refine intervalIntegral.integral_mono_on ht.1 hint.norm intervalIntegrable_const
            fun s hs ↦ ?_
          rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1 _)]
          have hhs : ‖h s‖ ≤ C := (hM_bound s ⟨hs.1, hs.2.trans ht.2.le⟩).trans (le_max_left M 0)
          exact mul_le_mul (Real.rpow_le_rpow hs.1 hs.2 hN1.le) hhs (norm_nonneg _)
            (Real.rpow_nonneg ht.1 _)
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1 _)]
        calc t ^ (-(N - 1)) * ‖∫ s in (0 : ℝ)..t, s ^ (N - 1) * h s‖
            ≤ t ^ (-(N - 1)) * (t * (t ^ (N - 1) * C)) :=
              mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht.1 _)
          _ = (t ^ (-(N - 1)) * t ^ (N - 1)) * (C * t) := by ring
          _ = C * t := by
              rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hlim : Tendsto (fun t : ℝ ↦ C * t) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ C * t) (𝓝 (0 : ℝ)) (𝓝 (C * 0)) :=
        (continuous_const.mul continuous_id).tendsto (0 : ℝ)
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbound hlim
  · -- Continuity at t₀ > 0 via FTC for the integral factor
    have hpow_cont : ContinuousAt (fun t : ℝ ↦ t ^ (-(N - 1))) t₀ :=
      continuousAt_id.rpow_const (Or.inl ht₀_pos.ne')
    have hint_at : IntervalIntegrable (fun s : ℝ ↦ s ^ (N - 1) * h s) volume 0 t₀ :=
      (hsh_cont.mono (fun s (hs : s ∈ Icc (0 : ℝ) t₀) ↦ hs.1)).intervalIntegrable_of_Icc ht₀_pos.le
    have hmeas_at : StronglyMeasurableAtFilter (fun s : ℝ ↦ s ^ (N - 1) * h s) (𝓝 t₀) volume :=
      (hsh_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t₀ ht₀_pos
    have hcont_at : ContinuousAt (fun s : ℝ ↦ s ^ (N - 1) * h s) t₀ :=
      hsh_cont.continuousAt (Ici_mem_nhds ht₀_pos)
    have hint_cont : ContinuousAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h s) t₀ :=
      (intervalIntegral.integral_hasDerivAt_right hint_at hmeas_at hcont_at).continuousAt
    exact (hpow_cont.mul hint_cont).continuousWithinAt

/-- Decay at infinity for a continuous radial profile $\phi$ satisfying the 1D Newton shell
integral equation. -/
theorem radial_volterra_tendsto_zero {N : ℝ} (hN : 2 < N) {φ h : ℝ → ℝ}
    (hh_nonneg : ∀ r ≥ 0, 0 ≤ h r)
    (hφ_eq : ∀ ρ > 0,
      IntegrableOn (fun r ↦ (max ρ r) ^ (2 - N) * r ^ (N - 1) * h r) (Ioi 0) volume ∧
      φ ρ = (N - 2)⁻¹ * ∫ r in Ioi (0 : ℝ), (max ρ r) ^ (2 - N) * r ^ (N - 1) * h r) :
    Tendsto φ atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun ρ r ↦ (max ρ r) ^ (2 - N) * r ^ (N - 1) * h r
  let bound : ℝ → ℝ := F 1
  have hbound_int : Integrable bound μ := (hφ_eq 1 one_pos).1
  have hmeas : ∀ᶠ ρ in atTop, AEStronglyMeasurable (F ρ) μ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    exact (hφ_eq ρ hρ).1.aestronglyMeasurable
  have hdom : ∀ᶠ ρ in atTop, ∀ᵐ r ∂μ, ‖F ρ r‖ ≤ bound r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hM1 : 0 < max 1 r := lt_max_of_lt_left one_pos
    have hMρ : 0 < max ρ r := lt_max_of_lt_left (by linarith)
    have hle : max 1 r ≤ max ρ r := max_le_max_right r hρ
    have hnn : 0 ≤ F ρ r :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hMρ.le _) (Real.rpow_nonneg hr0.le _))
        (hh_nonneg r hr0.le)
    rw [Real.norm_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le _)) (hh_nonneg r hr0.le)
    have hexp : 2 - N = -(N - 2) := by ring
    rw [hexp, Real.rpow_neg hMρ.le, Real.rpow_neg hM1.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hM1 _) (Real.rpow_le_rpow hM1.le hle (by linarith))
  have hpt : ∀ᵐ r ∂μ, Tendsto (fun ρ ↦ F ρ r) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    have hpow : Tendsto (fun ρ : ℝ ↦ ρ ^ (2 - N)) atTop (𝓝 0) := by
      have : (fun ρ : ℝ ↦ ρ ^ (2 - N)) = fun ρ ↦ ρ ^ (-(N - 2)) := by ext ρ; congr 1; ring
      rw [this]; exact tendsto_rpow_neg_atTop (by linarith)
    have hmul : Tendsto (fun ρ : ℝ ↦ ρ ^ (2 - N) * r ^ (N - 1) * h r) atTop (𝓝 0) := by
      simpa using (hpow.mul_const (r ^ (N - 1))).mul_const (h r)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop r] with ρ hρ
    simp [F, max_eq_left hρ]
  have hint_lim : Tendsto (fun ρ ↦ ∫ r in Ioi (0 : ℝ), F ρ r) atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int hpt
  have hscaled : Tendsto (fun ρ ↦ (N - 2)⁻¹ * ∫ r in Ioi (0 : ℝ), F ρ r) atTop (𝓝 0) := by
    simpa using hint_lim.const_mul (N - 2)⁻¹
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  exact (hφ_eq ρ hρ).2.symm

/-- Differentiability of a radial solution of the 1D Newton shell integral equation on
$(0, \infty)$:
$$\phi'(\rho) = -\rho^{-(N-1)} \int_0^\rho r^{N-1} h(r)\,dr.$$ -/
theorem radial_volterra_hasDerivAt {N : ℝ} (hN : 2 < N) {φ h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Ici 0))
    (hφ_eq : ∀ ρ > 0,
      IntegrableOn (fun r ↦ (max ρ r) ^ (2 - N) * r ^ (N - 1) * h r) (Ioi 0) volume ∧
      φ ρ = (N - 2)⁻¹ * ∫ r in Ioi (0 : ℝ), (max ρ r) ^ (2 - N) * r ^ (N - 1) * h r)
    {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt φ (-ρ ^ (-(N - 1)) * ∫ r in (0 : ℝ)..ρ, r ^ (N - 1) * h r) ρ := by
  have hN1 : 0 < N - 1 := by linarith
  have hN2 : N - 2 ≠ 0 := by linarith
  have hrh_cont : ContinuousOn (fun r : ℝ ↦ r * h r) (Ici 0) :=
    continuousOn_id.mul hh_cont
  have hsh_cont : ContinuousOn (fun r : ℝ ↦ r ^ (N - 1) * h r) (Ici 0) :=
    ContinuousOn.mul
      (fun r _ ↦ (continuousAt_id.rpow_const (Or.inr hN1.le)).continuousWithinAt) hh_cont
  -- Show r ↦ r * h r is integrable on (0, ∞) by splitting into (0, 1] and (1, ∞)
  have hrh_int : IntegrableOn (fun r : ℝ ↦ r * h r) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun r : ℝ ↦ r * h r) (Ioc 0 1) volume :=
      (hrh_cont.mono (fun s (hs : s ∈ Icc (0 : ℝ) 1) ↦ hs.1)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun r : ℝ ↦ r * h r) (Ioi 1) volume := by
      have hsub : IntegrableOn (fun r ↦ (max 1 r) ^ (2 - N) * r ^ (N - 1) * h r)
          (Ioi 1) volume := (hφ_eq 1 one_pos).1.mono_set (Ioi_subset_Ioi zero_le_one)
      refine hsub.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
      have hr1 : 1 < r := hr
      have hr0 : 0 < r := zero_lt_one.trans hr1
      dsimp only
      rw [max_eq_right hr1.le, ← Real.rpow_add hr0]
      have : 2 - N + (N - 1) = 1 := by ring
      rw [this, Real.rpow_one]
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]
    exact h1.union h2
  -- Rewrite φ(t) for t > 0 using splitting at t
  set C := ∫ r in Ioi (0 : ℝ), r * h r
  have hφ_split : ∀ t > 0,
      φ t = (N - 2)⁻¹ * (t ^ (2 - N) * (∫ r in (0 : ℝ)..t, r ^ (N - 1) * h r) +
        (C - ∫ r in (0 : ℝ)..t, r * h r)) := by
    intro t ht
    obtain ⟨hint_t, heq_t⟩ := hφ_eq t ht
    rw [heq_t]; congr 1
    have hunion : Ioi (0 : ℝ) = Ioc 0 t ∪ Ioi t := (Ioc_union_Ioi_eq_Ioi ht.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioi t) := Ioc_disjoint_Ioi_same
    have hsplit_int :
        (∫ r in Ioi (0 : ℝ), (max t r) ^ (2 - N) * r ^ (N - 1) * h r) =
        (∫ r in Ioc (0 : ℝ) t, (max t r) ^ (2 - N) * r ^ (N - 1) * h r) +
        (∫ r in Ioi t, (max t r) ^ (2 - N) * r ^ (N - 1) * h r) := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi
        (hint_t.mono_set (by rw [hunion]; exact subset_union_left))
        (hint_t.mono_set (by rw [hunion]; exact subset_union_right))]
    have hpart1 :
        (∫ r in Ioc (0 : ℝ) t, (max t r) ^ (2 - N) * r ^ (N - 1) * h r) =
        t ^ (2 - N) * ∫ r in (0 : ℝ)..t, r ^ (N - 1) * h r := by
      rw [intervalIntegral.integral_of_le ht.le, ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [max_eq_left hr.2, mul_assoc]
    have hpart2 :
        (∫ r in Ioi t, (max t r) ^ (2 - N) * r ^ (N - 1) * h r) =
        C - ∫ r in (0 : ℝ)..t, r * h r := by
      have hcongr : (∫ r in Ioi t, (max t r) ^ (2 - N) * r ^ (N - 1) * h r) =
          ∫ r in Ioi t, r * h r := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        have hr0 : 0 < r := ht.trans hr
        rw [max_eq_right hr.out.le, ← Real.rpow_add hr0]
        have : 2 - N + (N - 1) = 1 := by ring
        rw [this, Real.rpow_one]
      have hC_split : C = (∫ r in Ioc (0 : ℝ) t, r * h r) + (∫ r in Ioi t, r * h r) := by
        dsimp only [C]
        rw [hunion, setIntegral_union hdisj measurableSet_Ioi
          (hrh_int.mono_set (by rw [hunion]; exact subset_union_left))
          (hrh_int.mono_set (by rw [hunion]; exact subset_union_right))]
      rw [hcongr, intervalIntegral.integral_of_le ht.le]
      linarith
    rw [hsplit_int, hpart1, hpart2]
  -- Differentiate the explicit expression at ρ > 0
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (2 - N)) ((2 - N) * ρ ^ (2 - N - 1)) ρ := by
    simpa using (hasDerivAt_id' ρ).rpow_const (p := 2 - N) (Or.inl hρ.ne')
  have hd_A : HasDerivAt (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, r ^ (N - 1) * h r)
      (ρ ^ (N - 1) * h ρ) ρ := by
    have hcont_at : ContinuousAt (fun r : ℝ ↦ r ^ (N - 1) * h r) ρ :=
      hsh_cont.continuousAt (Ici_mem_nhds hρ)
    exact intervalIntegral.integral_hasDerivAt_right
      ((hsh_cont.mono (fun s (hs : s ∈ Icc (0 : ℝ) ρ) ↦ hs.1)).intervalIntegrable_of_Icc hρ.le)
      ((hsh_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi ρ hρ) hcont_at
  have hd_B : HasDerivAt (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, r * h r) (ρ * h ρ) ρ := by
    have hcont_at : ContinuousAt (fun r : ℝ ↦ r * h r) ρ :=
      hrh_cont.continuousAt (Ici_mem_nhds hρ)
    exact intervalIntegral.integral_hasDerivAt_right
      ((hrh_cont.mono (fun s (hs : s ∈ Icc (0 : ℝ) ρ) ↦ hs.1)).intervalIntegrable_of_Icc hρ.le)
      ((hrh_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi ρ hρ) hcont_at
  have hd_rhs := ((hd_pow.mul hd_A).add ((hasDerivAt_const ρ C).sub hd_B)).const_mul (N - 2)⁻¹
  have hev : φ =ᶠ[𝓝 ρ] fun t : ℝ ↦
      (N - 2)⁻¹ * (t ^ (2 - N) * (∫ r in (0 : ℝ)..t, r ^ (N - 1) * h r) +
        (C - ∫ r in (0 : ℝ)..t, r * h r)) := by
    filter_upwards [Ioi_mem_nhds hρ] with t ht
    exact hφ_split t ht
  refine (hd_rhs.congr_of_eventuallyEq hev).congr_deriv ?_
  have hρ_comb : ρ ^ (2 - N) * ρ ^ (N - 1) = ρ := by
    rw [← Real.rpow_add hρ]
    have : 2 - N + (N - 1) = 1 := by ring
    rw [this, Real.rpow_one]
  have hexp : 2 - N - 1 = -(N - 1) := by ring
  rw [hexp]
  calc (N - 2)⁻¹ * ((2 - N) * ρ ^ (-(N - 1)) * (∫ r in (0 : ℝ)..ρ, r ^ (N - 1) * h r) +
        ρ ^ (2 - N) * (ρ ^ (N - 1) * h ρ) + (0 - ρ * h ρ))
      = (N - 2)⁻¹ * ((2 - N) * ρ ^ (-(N - 1)) * (∫ r in (0 : ℝ)..ρ, r ^ (N - 1) * h r) +
        (ρ ^ (2 - N) * ρ ^ (N - 1)) * h ρ - ρ * h ρ) := by ring
    _ = (N - 2)⁻¹ * ((2 - N) * ρ ^ (-(N - 1)) * (∫ r in (0 : ℝ)..ρ, r ^ (N - 1) * h r)) := by
        rw [hρ_comb]; ring
    _ = -ρ ^ (-(N - 1)) * ∫ r in (0 : ℝ)..ρ, r ^ (N - 1) * h r := by
        field_simp [hN2]; ring

/-- Volterra integral identity on $[T, \rho]$ ($0 \le T \le \rho$) for a continuous radial
function $\phi$ satisfying the 1D Volterra derivative equation on $(0, \infty)$. -/
theorem volterra_eq_sub_integral_of_hasDerivAt {N : ℝ} (hN : 2 < N) {φ h : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Ici 0)) (hh_cont : ContinuousOn h (Ici 0))
    (hderiv : ∀ ρ > 0,
      HasDerivAt φ (-ρ ^ (-(N - 1)) * ∫ s in (0 : ℝ)..ρ, s ^ (N - 1) * h s) ρ)
    {T ρ : ℝ} (hT : 0 ≤ T) (hTρ : T ≤ ρ) :
    φ ρ = φ T - ∫ t in T..ρ, t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h s := by
  have hflux_cont := continuousOn_volterraFlux hN hh_cont
  have hneg_cont : ContinuousOn
      (fun t : ℝ ↦ -t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h s) (Ici 0) :=
    hflux_cont.neg.congr fun t _ ↦ by simp only [Pi.neg_apply]; ring
  have hIcc_sub : Icc T ρ ⊆ Ici (0 : ℝ) := fun t ht ↦ hT.trans ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTρ
    (hφ_cont.mono hIcc_sub)
    (fun t ht ↦ hderiv t (lt_of_le_of_lt hT ht.1))
    ((hneg_cont.mono hIcc_sub).intervalIntegrable_of_Icc hTρ)
  have hneg : (∫ t in T..ρ, -(t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h s)) =
      -(∫ t in T..ρ, t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h s) :=
    intervalIntegral.integral_neg
  have hcongr :
      (∫ t in T..ρ, -t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h s) =
      ∫ t in T..ρ, -(t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h s) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hcongr, hneg] at hftc
  linarith

/-- Any continuous radial solution of the 1D Newton shell integral equation with nonnegative source
$h$ is non-increasing on $[0, \infty)$ and satisfies the Volterra integral identity. -/
theorem radial_volterra_antitoneOn {N : ℝ} (hN : 2 < N) {φ h : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Ici 0)) (hh_cont : ContinuousOn h (Ici 0))
    (hh_nonneg : ∀ r ≥ 0, 0 ≤ h r)
    (hφ_eq : ∀ ρ > 0,
      IntegrableOn (fun r ↦ (max ρ r) ^ (2 - N) * r ^ (N - 1) * h r) (Ioi 0) volume ∧
      φ ρ = (N - 2)⁻¹ * ∫ r in Ioi (0 : ℝ), (max ρ r) ^ (2 - N) * r ^ (N - 1) * h r) :
    AntitoneOn φ (Ici 0) := by
  intro T hT ρ hρ hTρ
  have hvol := volterra_eq_sub_integral_of_hasDerivAt hN hφ_cont hh_cont
    (fun r hr ↦ radial_volterra_hasDerivAt hN hh_cont hφ_eq hr) hT hTρ
  have hflux_nn : ∀ t ∈ Icc T ρ,
      0 ≤ t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h s := fun t ht ↦ by
    have ht0 : 0 ≤ t := hT.trans ht.1
    refine mul_nonneg (Real.rpow_nonneg ht0 _) ?_
    exact intervalIntegral.integral_nonneg ht0 fun s hs ↦
      mul_nonneg (Real.rpow_nonneg hs.1 _) (hh_nonneg s hs.1)
  have hint_nn : 0 ≤ ∫ t in T..ρ, t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h s :=
    intervalIntegral.integral_nonneg hTρ hflux_nn
  linarith

/-! ### Part 2: Explicit Bubble Profile Volterra Identity -/

/-- Radial profile $\psi_{c,a}(r) = (c a / (a^2 + r^2))^{(n + b - 2)/2}$ of the anisotropic
bubble solution. -/
private noncomputable def radialBubbleProfile (n : ℕ) (b c a r : ℝ) : ℝ :=
  (c * a / (a ^ 2 + r ^ 2)) ^ (((n : ℝ) + b - 2) / 2)

private theorem radialBubbleProfile_continuousOn {b c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ContinuousOn (radialBubbleProfile n b c a) (Ici 0) := by
  intro r _
  have hden : 0 < a ^ 2 + r ^ 2 := by positivity
  have hbase : 0 < c * a / (a ^ 2 + r ^ 2) := by positivity
  unfold radialBubbleProfile
  exact ((continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2))
    hden.ne').rpow_const (Or.inl hbase.ne')).continuousWithinAt

private theorem radialBubbleProfile_pos {b c a : ℝ} (hc : 0 < c) (ha : 0 < a) (r : ℝ) :
    0 < radialBubbleProfile n b c a r := by
  unfold radialBubbleProfile
  have hden : 0 < a ^ 2 + r ^ 2 := by positivity
  exact Real.rpow_pos_of_pos (by positivity) _

private theorem radialBubbleProfile_antitoneOn (hn : 3 ≤ n) {b c a : ℝ} (hb : 0 < b)
    (hc : 0 < c) (ha : 0 < a) :
    AntitoneOn (radialBubbleProfile n b c a) (Ici 0) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  intro r₁ hr₁ r₂ hr₂ hle
  unfold radialBubbleProfile
  have hden1 : 0 < a ^ 2 + r₁ ^ 2 := by positivity
  have hden2 : 0 < a ^ 2 + r₂ ^ 2 := by positivity
  have hsq : a ^ 2 + r₁ ^ 2 ≤ a ^ 2 + r₂ ^ 2 := by nlinarith [mem_Ici.mp hr₁, mem_Ici.mp hr₂]
  have hdiv : c * a / (a ^ 2 + r₂ ^ 2) ≤ c * a / (a ^ 2 + r₁ ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hden1 hsq
  exact Real.rpow_le_rpow (by positivity) hdiv (by linarith)

private theorem radialBubbleProfile_hasDerivAt_volterra (hn : 3 ≤ n) {b cBar a : ℝ}
    (hb : 0 < b) (hcBar : 0 < cBar) (ha : 0 < a) {ρ : ℝ} (hρ : 0 < ρ) :
    let c := bubbleScaleConst n b cBar
    let N := (n : ℝ) + b
    HasDerivAt (radialBubbleProfile n b c a)
      (-ρ ^ (-(N - 1)) *
        ∫ r in (0 : ℝ)..ρ, r ^ (N - 1) * (cBar * (radialBubbleProfile n b c a r) ^ critExp n b))
      ρ := by
  intro c N
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hN : 2 < N := by dsimp only [N]; linarith
  have hN2 : 0 < N - 2 := by linarith
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [bubbleScaleConst_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = N * (N - 2) / cBar := by
    dsimp only [c, N]; rw [bubbleScaleConst_def]
    exact Real.sq_sqrt (by positivity)
  -- First compute direct derivative of radialBubbleProfile at any r
  have hψ_deriv : ∀ r : ℝ,
      HasDerivAt (radialBubbleProfile n b c a)
        (-(N - 2) * (c * a) ^ ((N - 2) / 2) * r * (a ^ 2 + r ^ 2) ^ (-(N / 2))) r := by
    intro r
    have hden : 0 < a ^ 2 + r ^ 2 := by positivity
    have hbase : 0 < c * a / (a ^ 2 + r ^ 2) := by positivity
    have hq : HasDerivAt (fun x : ℝ ↦ c * a / (a ^ 2 + x ^ 2))
        (-(c * a * (2 * r)) / (a ^ 2 + r ^ 2) ^ 2) r := by
      have hd_den : HasDerivAt (fun x : ℝ ↦ a ^ 2 + x ^ 2) (0 + 2 * r ^ (2 - 1)) r :=
        (hasDerivAt_const r (a ^ 2)).add (hasDerivAt_pow 2 r)
      convert (hasDerivAt_const r (c * a)).div hd_den hden.ne' using 1
      ring
    have hd := hq.rpow_const (p := (N - 2) / 2) (Or.inl hbase.ne')
    refine hd.congr_deriv ?_
    rw [Real.div_rpow (by positivity) hden.le]
    have hca : (c * a) ^ ((N - 2) / 2 - 1) * (c * a) = (c * a) ^ ((N - 2) / 2) := by
      rw [← Real.rpow_add_one (by positivity : c * a ≠ 0)]
      congr 1; ring
    have hden_pow : ((a ^ 2 + r ^ 2) ^ ((N - 2) / 2 - 1))⁻¹ * ((a ^ 2 + r ^ 2) ^ 2)⁻¹ =
        (a ^ 2 + r ^ 2) ^ (-(N / 2)) := by
      rw [← Real.rpow_neg hden.le, ← Real.rpow_natCast (a ^ 2 + r ^ 2) 2,
        ← Real.rpow_neg hden.le, ← Real.rpow_add hden]
      congr 1; push_cast; ring
    calc -(c * a * (2 * r)) / (a ^ 2 + r ^ 2) ^ 2 * ((N - 2) / 2) *
          ((c * a) ^ ((N - 2) / 2 - 1) / (a ^ 2 + r ^ 2) ^ ((N - 2) / 2 - 1))
        = -(N - 2) * ((c * a) ^ ((N - 2) / 2 - 1) * (c * a)) * r *
          (((a ^ 2 + r ^ 2) ^ ((N - 2) / 2 - 1))⁻¹ * ((a ^ 2 + r ^ 2) ^ 2)⁻¹) := by
            simp only [div_eq_mul_inv]; ring
      _ = -(N - 2) * (c * a) ^ ((N - 2) / 2) * r * (a ^ 2 + r ^ 2) ^ (-(N / 2)) := by
            rw [hca, hden_pow]
  -- Define H(r) = -(N - 2) * (c * a)^((N-2)/2) * r^N * (a^2 + r^2)^(-N/2) and apply FTC on [0, ρ]
  let H : ℝ → ℝ := fun r ↦
    -(N - 2) * (c * a) ^ ((N - 2) / 2) * r ^ N * (a ^ 2 + r ^ 2) ^ (-(N / 2))
  have hH_cont : ContinuousOn H (Icc 0 ρ) := fun r _ ↦ by
    have hden : 0 < a ^ 2 + r ^ 2 := by positivity
    have h1 : ContinuousAt (fun x : ℝ ↦ -(N - 2) * (c * a) ^ ((N - 2) / 2) * x ^ N) r :=
      (continuousAt_id.rpow_const (Or.inr (by linarith : (0 : ℝ) ≤ N))).const_mul _
    have h2 : ContinuousAt (fun x : ℝ ↦ (a ^ 2 + x ^ 2) ^ (-(N / 2))) r :=
      (continuousAt_const.add (continuousAt_id.pow 2)).rpow_const (Or.inl hden.ne')
    exact (h1.mul h2).continuousWithinAt
  have hH_deriv : ∀ r ∈ Ioo (0 : ℝ) ρ,
      HasDerivAt H (-r ^ (N - 1) * (cBar * (radialBubbleProfile n b c a r) ^ critExp n b)) r := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hden : 0 < a ^ 2 + r ^ 2 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ N) (N * r ^ (N - 1)) r := by
      simpa using (hasDerivAt_id' r).rpow_const (p := N) (Or.inl hr0.ne')
    have hd2 : HasDerivAt (fun x : ℝ ↦ (a ^ 2 + x ^ 2) ^ (-(N / 2)))
        (-(N / 2) * (a ^ 2 + r ^ 2) ^ (-(N / 2) - 1) * (2 * r)) r := by
      have hd_den : HasDerivAt (fun x : ℝ ↦ a ^ 2 + x ^ 2) (0 + 2 * r ^ (2 - 1)) r :=
        (hasDerivAt_const r (a ^ 2)).add (hasDerivAt_pow 2 r)
      convert hd_den.rpow_const (p := -(N / 2)) (Or.inl hden.ne') using 1
      ring
    have hdH := (hd1.mul hd2).const_mul (-(N - 2) * (c * a) ^ ((N - 2) / 2))
    have hHev : H =ᶠ[𝓝 r] fun y ↦ -(N - 2) * (c * a) ^ ((N - 2) / 2) *
        ((fun x : ℝ ↦ x ^ N) * fun x : ℝ ↦ (a ^ 2 + x ^ 2) ^ (-(N / 2))) y :=
      Eventually.of_forall fun x ↦ by dsimp only [H, Pi.mul_apply]; ring
    refine (hdH.congr_of_eventuallyEq hHev).congr_deriv ?_
    have hden_split : (a ^ 2 + r ^ 2) ^ (-(N / 2)) =
        (a ^ 2 + r ^ 2) ^ (-(N / 2) - 1) * (a ^ 2 + r ^ 2) := by
      rw [← Real.rpow_add_one hden.ne']; congr 1; ring
    have hr_split : r ^ N * r = r ^ (N - 1) * r ^ 2 := by
      rw [← Real.rpow_add_one hr0.ne', ← Real.rpow_natCast r 2, ← Real.rpow_add hr0]
      congr 1; push_cast; ring
    have hψ_crit : (radialBubbleProfile n b c a r) ^ critExp n b =
        (c * a) ^ ((N + 2) / 2) * (a ^ 2 + r ^ 2) ^ (-((N + 2) / 2)) := by
      unfold radialBubbleProfile
      rw [← Real.rpow_mul (by positivity), critExp_def]
      have hnb : (n : ℝ) + b - 2 ≠ 0 := by linarith
      have hexp : ((n : ℝ) + b - 2) / 2 * (((n : ℝ) + b + 2) / ((n : ℝ) + b - 2)) =
          (N + 2) / 2 := by dsimp only [N]; field_simp [hnb]
      rw [hexp, Real.div_rpow (by positivity) hden.le, div_eq_mul_inv,
        ← Real.rpow_neg hden.le]
    have hca_split : (c * a) ^ ((N + 2) / 2) = (c * a) ^ ((N - 2) / 2) * (c ^ 2 * a ^ 2) := by
      have : c ^ 2 * a ^ 2 = (c * a) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [this, ← Real.rpow_add (by positivity)]; congr 1; ring
    have hexp_den : -(N / 2) - 1 = -((N + 2) / 2) := by ring
    rw [hψ_crit, hca_split, hc_sq, hden_split, hexp_den]
    calc -(N - 2) * (c * a) ^ ((N - 2) / 2) *
          (N * r ^ (N - 1) * ((a ^ 2 + r ^ 2) ^ (-((N + 2) / 2)) * (a ^ 2 + r ^ 2)) +
            r ^ N * (-(N / 2) * (a ^ 2 + r ^ 2) ^ (-((N + 2) / 2)) * (2 * r)))
        = -(N - 2) * (c * a) ^ ((N - 2) / 2) * N * (a ^ 2 + r ^ 2) ^ (-((N + 2) / 2)) *
          (r ^ (N - 1) * (a ^ 2 + r ^ 2) - r ^ N * r) := by ring
      _ = -(N - 2) * (c * a) ^ ((N - 2) / 2) * N * (a ^ 2 + r ^ 2) ^ (-((N + 2) / 2)) *
          (r ^ (N - 1) * a ^ 2) := by rw [hr_split]; ring
      _ = -r ^ (N - 1) *
          (cBar * ((c * a) ^ ((N - 2) / 2) * (N * (N - 2) / cBar * a ^ 2) *
            (a ^ 2 + r ^ 2) ^ (-((N + 2) / 2)))) := by field_simp [hcBar.ne']
  have hrhs_cont : ContinuousOn
      (fun r : ℝ ↦ -r ^ (N - 1) * (cBar * (radialBubbleProfile n b c a r) ^ critExp n b))
      (Icc 0 ρ) := by
    have hpow : ContinuousOn (fun r : ℝ ↦ r ^ (N - 1)) (Icc 0 ρ) :=
      fun r _ ↦ (continuousAt_id.rpow_const (Or.inr (by linarith))).continuousWithinAt
    have hcrit : ContinuousOn (fun r : ℝ ↦ (radialBubbleProfile n b c a r) ^ critExp n b)
        (Icc 0 ρ) := fun r hr ↦
      ((radialBubbleProfile_continuousOn hc_pos ha r hr.1).rpow_const
        (Or.inl (radialBubbleProfile_pos hc_pos ha r).ne')).mono (fun s hs ↦ hs.1)
    exact (hpow.neg).mul (continuousOn_const.mul hcrit)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ.le hH_cont hH_deriv
    (hrhs_cont.intervalIntegrable_of_Icc hρ.le)
  have hH0 : H 0 = 0 := by simp [H, Real.zero_rpow (by linarith : N ≠ 0)]
  rw [hH0, sub_zero] at hftc
  have hneg_int :
      (∫ r in (0 : ℝ)..ρ, -r ^ (N - 1) * (cBar * (radialBubbleProfile n b c a r) ^ critExp n b)) =
      -(∫ r in (0 : ℝ)..ρ,
        r ^ (N - 1) * (cBar * (radialBubbleProfile n b c a r) ^ critExp n b)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  rw [hneg_int] at hftc
  refine (hψ_deriv ρ).congr_deriv ?_
  have hHρ_eq : -(N - 2) * (c * a) ^ ((N - 2) / 2) * ρ * (a ^ 2 + ρ ^ 2) ^ (-(N / 2)) =
      ρ ^ (-(N - 1)) * H ρ := by
    dsimp only [H]
    have hρ_pow : ρ ^ (-(N - 1)) * ρ ^ N = ρ := by
      rw [← Real.rpow_add hρ]
      have : -(N - 1) + N = 1 := by ring
      rw [this, Real.rpow_one]
    calc -(N - 2) * (c * a) ^ ((N - 2) / 2) * ρ * (a ^ 2 + ρ ^ 2) ^ (-(N / 2))
        = -(N - 2) * (c * a) ^ ((N - 2) / 2) * (ρ ^ (-(N - 1)) * ρ ^ N) *
          (a ^ 2 + ρ ^ 2) ^ (-(N / 2)) := by rw [hρ_pow]
      _ = _ := by ring
  rw [hHρ_eq, ← hftc]; ring

/-! ### Part 3: Power Lipschitz Estimate and Volterra Contraction Bootstrap -/

private theorem abs_rpow_sub_rpow_le {p M x y : ℝ} (hp : 1 < p) (hx0 : 0 ≤ x) (hxM : x ≤ M)
    (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    |x ^ p - y ^ p| ≤ p * M ^ (p - 1) * |x - y| := by
  have hM0 : 0 ≤ M := hx0.trans hxM
  have hordered : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ M →
      b ^ p - a ^ p ≤ p * M ^ (p - 1) * (b - a) := by
    intro a b ha0 hab hbM
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc a b) :=
        fun t _ ↦ (continuousAt_id.rpow_const (Or.inr (by linarith))).continuousWithinAt
      have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ p) (p * t ^ (p - 1)) t :=
        fun t ht ↦ by
          simpa using (hasDerivAt_id' t).rpow_const (p := p) (Or.inl (lt_of_le_of_lt ha0 ht.1).ne')
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t ↦ p * t ^ (p - 1)) hlt hcont hderiv
      have hba : 0 < b - a := sub_pos.mpr hlt
      have heq : b ^ p - a ^ p = p * ξ ^ (p - 1) * (b - a) := by
        have := (eq_div_iff hba.ne').mp hslope; linarith
      rw [heq]
      have hξ0 : 0 ≤ ξ := ha0.trans hξ.1.le
      have hξM : ξ ≤ M := hξ.2.le.trans hbM
      have hpow_le : ξ ^ (p - 1) ≤ M ^ (p - 1) := Real.rpow_le_rpow hξ0 hξM (by linarith)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (by linarith)) hba.le
  rcases le_total x y with hxy | hyx
  · have hpow : x ^ p ≤ y ^ p := Real.rpow_le_rpow hx0 hxy (by linarith)
    rw [abs_sub_comm (x ^ p), abs_of_nonneg (sub_nonneg.mpr hpow),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hordered x y hx0 hxy hyM
  · have hpow : y ^ p ≤ x ^ p := Real.rpow_le_rpow hy0 hyx (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hpow), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hordered y x hy0 hyx hxM

/-- General Volterra contraction bootstrap on $[0, \infty)$: if two continuous functions
$f_1, f_2$ agree at $0$ and satisfy the 1D Volterra equation with Lipschitz-coupled sources
$|h_1(s) - h_2(s)| \le K |f_1(s) - f_2(s)|$, then $f_1(r) = f_2(r)$ for all $r \ge 0$. -/
private theorem volterra_uniqueness {N K : ℝ} (hN : 2 < N) (hK : 0 ≤ K)
    {f₁ f₂ h₁ h₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Ici 0)) (hf₂ : ContinuousOn f₂ (Ici 0))
    (hh₁ : ContinuousOn h₁ (Ici 0)) (hh₂ : ContinuousOn h₂ (Ici 0))
    (h0 : f₁ 0 = f₂ 0)
    (hvolt₁ : ∀ T ρ, 0 ≤ T → T ≤ ρ →
      f₁ ρ = f₁ T - ∫ t in T..ρ, t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h₁ s)
    (hvolt₂ : ∀ T ρ, 0 ≤ T → T ≤ ρ →
      f₂ ρ = f₂ T - ∫ t in T..ρ, t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h₂ s)
    (hlip : ∀ s ≥ 0, |h₁ s - h₂ s| ≤ K * |f₁ s - f₂ s|) :
    ∀ r ≥ 0, f₁ r = f₂ r := by
  have hN1 : 0 < N - 1 := by linarith
  set ε : ℝ := (K + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by linarith)
  have hKε : K * ε ^ 2 / 2 < 1 := by
    have hK1 : 0 < K + 1 := by linarith
    have h1 : K * ε ^ 2 = K / (K + 1) ^ 2 := by simp only [ε]; field_simp [hK1.ne']
    rw [h1, div_lt_one two_pos]
    rw [div_lt_iff₀ (sq_pos_of_pos hK1)]
    nlinarith
  have hflux₁ := continuousOn_volterraFlux hN hh₁
  have hflux₂ := continuousOn_volterraFlux hN hh₂
  have hsh₁ : ContinuousOn (fun s : ℝ ↦ s ^ (N - 1) * h₁ s) (Ici 0) :=
    ContinuousOn.mul
      (fun s _ ↦ (continuousAt_id.rpow_const (Or.inr hN1.le)).continuousWithinAt) hh₁
  have hsh₂ : ContinuousOn (fun s : ℝ ↦ s ^ (N - 1) * h₂ s) (Ici 0) :=
    ContinuousOn.mul
      (fun s _ ↦ (continuousAt_id.rpow_const (Or.inr hN1.le)).continuousWithinAt) hh₂
  -- Single-step bootstrap: equality on [0, T] implies equality on [0, T + ε]
  have hstep : ∀ T ≥ 0, (∀ s ∈ Icc 0 T, f₁ s = f₂ s) → ∀ s ∈ Icc 0 (T + ε), f₁ s = f₂ s := by
    intro T hT heqT
    have hcont_diff : ContinuousOn (fun s : ℝ ↦ |f₁ s - f₂ s|) (Icc T (T + ε)) :=
      ((hf₁.sub hf₂).abs).mono (fun s hs ↦ hT.trans hs.1)
    obtain ⟨ρ₀, hρ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith)) hcont_diff
    set S := |f₁ ρ₀ - f₂ ρ₀|
    have hS_nn : 0 ≤ S := abs_nonneg _
    have hS_le : S ≤ K * ε ^ 2 / 2 * S := by
      have hTρ₀ : T ≤ ρ₀ := hρ₀.1
      have hIcc_sub : Icc T ρ₀ ⊆ Ici (0 : ℝ) := fun t ht ↦ hT.trans ht.1
      have hfT : f₁ T = f₂ T := heqT T ⟨hT, le_refl T⟩
      have hdiff_eq : f₁ ρ₀ - f₂ ρ₀ =
          -(∫ t in T..ρ₀,
            (t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h₁ s) -
            (t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h₂ s)) := by
        rw [hvolt₁ T ρ₀ hT hTρ₀, hvolt₂ T ρ₀ hT hTρ₀, hfT,
          intervalIntegral.integral_sub
            ((hflux₁.mono hIcc_sub).intervalIntegrable_of_Icc hTρ₀)
            ((hflux₂.mono hIcc_sub).intervalIntegrable_of_Icc hTρ₀)]
        ring
      have hbound_outer : S ≤ ∫ t in T..ρ₀, K * S * (t - T) := by
        have hS_norm : S = ‖∫ t in T..ρ₀,
            (t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h₁ s) -
            (t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h₂ s)‖ := by
          dsimp only [S]
          rw [hdiff_eq, abs_neg, ← Real.norm_eq_abs]
        refine hS_norm.le.trans ((intervalIntegral.norm_integral_le_integral_norm hTρ₀).trans ?_)
        have hint_diff : IntervalIntegrable
            (fun t : ℝ ↦ (t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h₁ s) -
              (t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h₂ s)) volume T ρ₀ :=
          ((hflux₁.mono hIcc_sub).intervalIntegrable_of_Icc hTρ₀).sub
            ((hflux₂.mono hIcc_sub).intervalIntegrable_of_Icc hTρ₀)
        have hint_lin : IntervalIntegrable (fun t : ℝ ↦ K * S * (t - T)) volume T ρ₀ :=
          (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable T ρ₀
        refine intervalIntegral.integral_mono_on hTρ₀ hint_diff.norm hint_lin fun t ht ↦ ?_
        have ht0 : 0 ≤ t := hT.trans ht.1
        rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
        · have hT0 : T = 0 := by linarith [ht.1]
          simp [← ht_zero, hT0]
        · have hi₁ : IntervalIntegrable (fun s : ℝ ↦ s ^ (N - 1) * h₁ s) volume 0 t :=
            (hsh₁.mono (fun s (hs : s ∈ Icc (0 : ℝ) t) ↦ hs.1)).intervalIntegrable_of_Icc ht0
          have hi₂ : IntervalIntegrable (fun s : ℝ ↦ s ^ (N - 1) * h₂ s) volume 0 t :=
            (hsh₂.mono (fun s (hs : s ∈ Icc (0 : ℝ) t) ↦ hs.1)).intervalIntegrable_of_Icc ht0
          have hi_sub2 : IntervalIntegrable (fun s : ℝ ↦ s ^ (N - 1) * (h₁ s - h₂ s)) volume T t :=
            (((hsh₁.sub hsh₂).mono
              (fun s (hs : s ∈ Icc T t) ↦ hT.trans hs.1)).intervalIntegrable_of_Icc ht.1).congr
              fun s _ ↦ by simp only [Pi.sub_apply]; ring
          have hsub_in :
              (t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h₁ s) -
                (t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h₂ s) =
              t ^ (-(N - 1)) * ∫ s in T..t, s ^ (N - 1) * (h₁ s - h₂ s) := by
            rw [← mul_sub, ← intervalIntegral.integral_sub hi₁ hi₂]
            congr 1
            have hcongr :
                (∫ s in (0 : ℝ)..t, s ^ (N - 1) * h₁ s - s ^ (N - 1) * h₂ s) =
                ∫ s in (0 : ℝ)..t, s ^ (N - 1) * (h₁ s - h₂ s) :=
              intervalIntegral.integral_congr fun s _ ↦ by ring
            rw [hcongr]
            have hi_sub :
                IntervalIntegrable (fun s : ℝ ↦ s ^ (N - 1) * (h₁ s - h₂ s)) volume 0 T :=
              (((hsh₁.sub hsh₂).mono
                (fun s (hs : s ∈ Icc (0 : ℝ) T) ↦ hs.1)).intervalIntegrable_of_Icc hT).congr
                fun s _ ↦ by simp only [Pi.sub_apply]; ring
            rw [← intervalIntegral.integral_add_adjacent_intervals hi_sub hi_sub2]
            have hzero : ∫ s in (0 : ℝ)..T, s ^ (N - 1) * (h₁ s - h₂ s) = 0 := by
              have h0 : ∫ s in (0 : ℝ)..T, s ^ (N - 1) * (h₁ s - h₂ s) =
                  ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
                refine intervalIntegral.integral_congr fun s hs ↦ ?_
                have hsI : s ∈ Icc 0 T := by rwa [Set.uIcc_of_le hT] at hs
                have hlip_s := hlip s hsI.1
                rw [heqT s hsI, sub_self, abs_zero, mul_zero] at hlip_s
                have hhs : h₁ s - h₂ s = 0 := abs_nonpos_iff.mp hlip_s
                rw [hhs, mul_zero]
              rw [h0, intervalIntegral.integral_zero]
            rw [hzero, zero_add]
          rw [hsub_in, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]
          have hle_in : ‖∫ s in T..t, s ^ (N - 1) * (h₁ s - h₂ s)‖ ≤
              ∫ s in T..t, t ^ (N - 1) * (K * S) := by
            refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
            refine intervalIntegral.integral_mono_on ht.1 hi_sub2.norm intervalIntegrable_const
              fun s hs ↦ ?_
            have hs0 : 0 ≤ s := hT.trans hs.1
            have hsI : s ∈ Icc T (T + ε) := ⟨hs.1, (hs.2.trans ht.2).trans hρ₀.2⟩
            rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs0 _), Real.norm_eq_abs]
            have hlip_s : |h₁ s - h₂ s| ≤ K * S :=
              (hlip s hs0).trans (mul_le_mul_of_nonneg_left (hmax hsI) hK)
            exact mul_le_mul (Real.rpow_le_rpow hs0 hs.2 hN1.le) hlip_s (abs_nonneg _)
              (Real.rpow_nonneg ht0 _)
          rw [intervalIntegral.integral_const, smul_eq_mul] at hle_in
          calc t ^ (-(N - 1)) * ‖∫ s in T..t, s ^ (N - 1) * (h₁ s - h₂ s)‖
              ≤ t ^ (-(N - 1)) * ((t - T) * (t ^ (N - 1) * (K * S))) :=
                mul_le_mul_of_nonneg_left hle_in (Real.rpow_nonneg ht0 _)
            _ = (t ^ (-(N - 1)) * t ^ (N - 1)) * (K * S * (t - T)) := by ring
            _ = K * S * (t - T) := by
                rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      have hlin_eval : ∫ t in T..ρ₀, K * S * (t - T) = K * S * ((ρ₀ - T) ^ 2 / 2) := by
        have hderiv_sq : ∀ t ∈ uIcc T ρ₀,
            HasDerivAt (fun x : ℝ ↦ K * S * ((x - T) ^ 2 / 2)) (K * S * (t - T)) t := fun t _ ↦ by
          have hd := (((hasDerivAt_id' t).sub_const T).pow 2).div_const 2 |>.const_mul (K * S)
          convert hd using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sq
          ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable T ρ₀)]
        ring
      have hρT_le : (ρ₀ - T) ^ 2 ≤ ε ^ 2 := by nlinarith [hρ₀.1, hρ₀.2]
      calc S ≤ K * S * ((ρ₀ - T) ^ 2 / 2) := hbound_outer.trans_eq hlin_eval
        _ ≤ K * S * (ε ^ 2 / 2) := by
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hρT_le zero_le_two)
              (mul_nonneg hK hS_nn)
        _ = K * ε ^ 2 / 2 * S := by ring
    have hS0 : S = 0 := by nlinarith
    intro s hs
    rcases le_or_gt s T with hsT | hTs
    · exact heqT s ⟨hs.1, hsT⟩
    · have hsI : s ∈ Icc T (T + ε) := ⟨hTs.le, hs.2⟩
      have hle : |f₁ s - f₂ s| ≤ 0 := (hmax hsI).trans_eq hS0
      linarith [abs_nonpos_iff.mp hle]
  -- Induction on k : ℕ covering [0, k * ε]
  have hind : ∀ k : ℕ, ∀ s ∈ Icc 0 ((k : ℝ) * ε), f₁ s = f₂ s := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hs0 : s = 0 := le_antisymm (by simpa using hs.2) hs.1
      rw [hs0]; exact h0
    | succ k ih =>
      have hk_nn : 0 ≤ (k : ℝ) * ε := by positivity
      have heq_succ : ((k + 1 : ℕ) : ℝ) * ε = (k : ℝ) * ε + ε := by push_cast; ring
      rw [heq_succ]
      exact hstep ((k : ℝ) * ε) hk_nn ih
  intro r hr
  obtain ⟨k, hk⟩ := exists_nat_gt (r / ε)
  have hr_le : r ≤ (k : ℝ) * ε := ((div_lt_iff₀ hε).mp hk).le
  exact hind k r ⟨hr, hr_le⟩

/-! ### Part 4: Scalar and System Radial Bubble Classification -/

/-- Radial slice helper: for a radial function $u$ on $\overline{\mathbb{R}^n_+}$,
$\phi(r) := u(\mathrm{joinLast}\; n\; 0\; r)$ satisfies $u(x) = \phi(\|x\|)$ on
$\overline{\mathbb{R}^n_+}$ and inherits continuity on $[0, \infty)$. -/
private theorem radial_slice_properties [NeZero n] {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hrad : ∀ x ∈ closedUpperHalfSpace n, ∀ y ∈ closedUpperHalfSpace n,
      ‖x‖ = ‖y‖ → u x = u y) :
    ContinuousOn (fun r ↦ u (joinLast n 0 r)) (Ici 0) ∧
      ∀ x ∈ closedUpperHalfSpace n, u x = u (joinLast n 0 ‖x‖) := by
  have hjoin_cont : Continuous (fun r : ℝ ↦ joinLast n 0 r) := by
    have hpi : Continuous (fun r : ℝ ↦ fun i : Fin n ↦
        if h : i.val < n - 1 then (0 : EuclideanSpace ℝ (Fin (n - 1))) ⟨i.val, h⟩ else r) := by
      refine continuous_pi fun i ↦ ?_
      by_cases h : i.val < n - 1
      · simp only [h, ↓reduceDIte]; exact continuous_const
      · simp only [h, ↓reduceDIte]; exact continuous_id
    have heq : (fun r : ℝ ↦ joinLast n 0 r) =
        fun r ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦
          if h : i.val < n - 1 then (0 : EuclideanSpace ℝ (Fin (n - 1))) ⟨i.val, h⟩ else r) := by
      funext r; rw [joinLast_def]; rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp hpi
  have hmaps : MapsTo (fun r : ℝ ↦ joinLast n 0 r) (Ici 0) (closedUpperHalfSpace n) := by
    intro r hr; rw [mem_closedUpperHalfSpace_iff, joinLast_lastIdx]; exact hr
  refine ⟨hu_cont.comp hjoin_cont.continuousOn hmaps, fun x hx ↦ ?_⟩
  have hmem : joinLast n 0 ‖x‖ ∈ closedUpperHalfSpace n := hmaps (norm_nonneg x)
  exact hrad x hx (joinLast n 0 ‖x‖) hmem (norm_joinLast_zero (norm_nonneg x)).symm

/-- **Scalar Radial Bubble Classification**: any positive continuous radial solution of the
critical anisotropic integral equation (1.1) with $f(t) = \bar{c} t^{\tilde{\tau}}$ ($\bar{c} > 0$)
equals an explicit anisotropic bubble centered at $0$ with scale constant
`bubbleScaleConst n b cBar`. -/
theorem radial_critical_solution_eq_bubble [NeZero n] (hn : 3 ≤ n) {b cBar : ℝ}
    (hb : 0 < b) (hcBar : 0 < cBar) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsPositiveIntegralSolution b (fun t ↦ cBar * t ^ critExp n b) u)
    (hrad : ∀ x ∈ closedUpperHalfSpace n, ∀ y ∈ closedUpperHalfSpace n,
      ‖x‖ = ‖y‖ → u x = u y) :
    ∃ a > 0, ∀ x ∈ closedUpperHalfSpace n,
      u x = anisotropicBubble b (bubbleScaleConst n b cBar) a 0 x := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  set N : ℝ := (n : ℝ) + b
  have hN : 2 < N := by dsimp only [N]; linarith
  have hN2 : 0 < N - 2 := by linarith
  have hτ : 1 < critExp n b := one_lt_critExp hn hb
  rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu
  rcases hu with ⟨⟨hu_cont, hu_nn, hu_eq⟩, hu_pos⟩
  let φ : ℝ → ℝ := fun r ↦ u (joinLast n 0 r)
  obtain ⟨hφ_cont, hu_eq_φ'⟩ := radial_slice_properties hu_cont hrad
  have hu_eq_φ : ∀ x ∈ closedUpperHalfSpace n, u x = φ ‖x‖ := hu_eq_φ'
  have hφ_pos : ∀ r ≥ 0, 0 < φ r := fun r hr ↦ by
    have hmem : joinLast n 0 r ∈ closedUpperHalfSpace n := by
      rw [mem_closedUpperHalfSpace_iff, joinLast_lastIdx]; exact hr
    exact hu_pos _ hmem
  let h : ℝ → ℝ := fun r ↦ cBar * (φ r) ^ critExp n b
  have hh_cont : ContinuousOn h (Ici 0) :=
    continuousOn_const.mul
      (fun r hr ↦ (hφ_cont r hr).rpow_const (Or.inl (hφ_pos r hr).ne'))
  have hh_nn : ∀ r ≥ 0, 0 ≤ h r := fun r hr ↦
    mul_nonneg hcBar.le (Real.rpow_nonneg (hφ_pos r hr).le _)
  have hu_eq_rad : ∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * h ‖y‖)
        (upperHalfSpace n) volume ∧
      φ ‖x‖ = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * h ‖y‖ := by
    intro x hx
    obtain ⟨hint, heq⟩ := hu_eq x hx
    have hx_cl : x ∈ closedUpperHalfSpace n := upperHalfSpace_subset_closedUpperHalfSpace hx
    have hcongr : ∀ y ∈ upperHalfSpace n,
        greenKernelK b x y * y (lastIdx n) ^ b * (cBar * u y ^ critExp n b) =
        greenKernelK b x y * y (lastIdx n) ^ b * h ‖y‖ := fun y hy ↦ by
      dsimp only [h]; rw [hu_eq_φ y (upperHalfSpace_subset_closedUpperHalfSpace hy)]
    have hU_meas : MeasurableSet (upperHalfSpace n) := by
      rw [upperHalfSpace_def]
      exact (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx n)).continuous).measurableSet
    refine ⟨hint.congr_fun hcongr hU_meas, ?_⟩
    rw [← hu_eq_φ x hx_cl, heq]
    exact setIntegral_congr_fun hU_meas hcongr
  have h1d := radial_integral_eq_1d hn hb hφ_cont hh_cont hh_nn hu_eq_rad
  have h1d_N : ∀ ρ > 0,
      IntegrableOn (fun r ↦ (max ρ r) ^ (2 - N) * r ^ (N - 1) * h r) (Ioi 0) volume ∧
      φ ρ = (N - 2)⁻¹ * ∫ r in Ioi (0 : ℝ), (max ρ r) ^ (2 - N) * r ^ (N - 1) * h r := by
    intro ρ hρ
    have h := h1d ρ hρ
    have h1 : 2 - (n : ℝ) - b = 2 - N := by dsimp only [N]; ring
    have h2 : (n : ℝ) + b - 1 = N - 1 := rfl
    have h3 : (n : ℝ) + b - 2 = N - 2 := rfl
    rwa [h1, h2, h3] at h
  have hφ_anti : AntitoneOn φ (Ici 0) := radial_volterra_antitoneOn hN hφ_cont hh_cont hh_nn h1d_N
  have hφ_volt : ∀ T ρ, 0 ≤ T → T ≤ ρ →
      φ ρ = φ T - ∫ t in T..ρ, t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h s :=
    fun T ρ hT hTρ ↦ volterra_eq_sub_integral_of_hasDerivAt hN hφ_cont hh_cont
      (fun r hr ↦ radial_volterra_hasDerivAt hN hh_cont h1d_N hr) hT hTρ
  -- Choose bubble parameter a > 0 matching φ 0
  set c := bubbleScaleConst n b cBar
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [bubbleScaleConst_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hφ0_pos : 0 < φ 0 := hφ_pos 0 (le_refl 0)
  set a : ℝ := c * (φ 0) ^ (-(2 / (N - 2)))
  have ha_pos : 0 < a := by positivity
  let ψ : ℝ → ℝ := radialBubbleProfile n b c a
  have hψ_cont : ContinuousOn ψ (Ici 0) := radialBubbleProfile_continuousOn hc_pos ha_pos
  have hψ_pos : ∀ r ≥ 0, 0 < ψ r := fun r _ ↦ radialBubbleProfile_pos hc_pos ha_pos r
  have hψ_anti : AntitoneOn ψ (Ici 0) := radialBubbleProfile_antitoneOn hn hb hc_pos ha_pos
  have hψ0 : ψ 0 = φ 0 := by
    dsimp only [ψ, radialBubbleProfile]
    have hdiv : c * a / (a ^ 2 + (0 : ℝ) ^ 2) = c / a := by
      field_simp [ha_pos.ne']; ring
    rw [hdiv]
    have hca : c / a = (φ 0) ^ (2 / (N - 2)) := by
      dsimp only [a]
      rw [div_mul_eq_div_div, div_self hc_pos.ne', one_div, Real.rpow_neg hφ0_pos.le, inv_inv]
    rw [hca, ← Real.rpow_mul hφ0_pos.le]
    have hnb : (n : ℝ) + b - 2 ≠ 0 := by linarith
    have hexp : 2 / (N - 2) * (((n : ℝ) + b - 2) / 2) = 1 := by
      dsimp only [N]; field_simp [hnb]
    rw [hexp, Real.rpow_one]
  let hψ : ℝ → ℝ := fun r ↦ cBar * (ψ r) ^ critExp n b
  have hhψ_cont : ContinuousOn hψ (Ici 0) :=
    continuousOn_const.mul (fun r hr ↦ (hψ_cont r hr).rpow_const (Or.inl (hψ_pos r hr).ne'))
  have hψ_volt : ∀ T ρ, 0 ≤ T → T ≤ ρ →
      ψ ρ = ψ T - ∫ t in T..ρ, t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * hψ s :=
    fun T ρ hT hTρ ↦ volterra_eq_sub_integral_of_hasDerivAt hN hψ_cont hhψ_cont
      (fun r hr ↦ radialBubbleProfile_hasDerivAt_volterra hn hb hcBar ha_pos hr) hT hTρ
  -- Both φ and ψ lie in [0, φ 0], so h and hψ are Lipschitz-coupled
  set K := cBar * (critExp n b * (φ 0) ^ (critExp n b - 1))
  have hK_nn : 0 ≤ K := by positivity
  have hlip : ∀ s ≥ 0, |h s - hψ s| ≤ K * |φ s - ψ s| := by
    intro s hs
    dsimp only [h, hψ]
    rw [← mul_sub, abs_mul, abs_of_pos hcBar, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcBar.le
    have hφs_le : φ s ≤ φ 0 := hφ_anti (le_refl 0) hs hs
    have hψs_le : ψ s ≤ φ 0 := (hψ_anti (le_refl 0) hs hs).trans_eq hψ0
    exact abs_rpow_sub_rpow_le hτ (hφ_pos s hs).le hφs_le (hψ_pos s hs).le hψs_le
  have hφ_eq_ψ : ∀ r ≥ 0, φ r = ψ r :=
    volterra_uniqueness hN hK_nn hφ_cont hψ_cont hh_cont hhψ_cont hψ0.symm hφ_volt hψ_volt hlip
  refine ⟨a, ha_pos, fun x hx ↦ ?_⟩
  rw [hu_eq_φ x hx, hφ_eq_ψ ‖x‖ (norm_nonneg x), anisotropicBubble_apply, sub_zero]
  rfl

/-- Initial-value coincidence for a symmetric coupled radial Volterra system decaying at infinity:
if $f, g \ge 0$ are continuous on $[0, \infty)$, decay to $0$ at $\infty$, and satisfy the coupled
Volterra ODEs $f'(r) = -r^{-(N-1)} \int_0^r s^{N-1} \bar{c} g(s)^\tau\,ds$ and
$g'(r) = -r^{-(N-1)} \int_0^r s^{N-1} \bar{c} f(s)^\tau\,ds$, then $f(0) = g(0)$. -/
private theorem system_rescaled_eq_at_zero {N τ cBar : ℝ} (hN : 2 < N) (hτ : 1 < τ)
    (hcBar : 0 < cBar) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hf_nn : ∀ r ≥ 0, 0 ≤ f r) (hg_nn : ∀ r ≥ 0, 0 ≤ g r)
    (hf_lim : Tendsto f atTop (𝓝 0)) (hg_lim : Tendsto g atTop (𝓝 0))
    (hf_deriv : ∀ r > 0,
      HasDerivAt f (-r ^ (-(N - 1)) * ∫ s in (0 : ℝ)..r, s ^ (N - 1) * (cBar * g s ^ τ)) r)
    (hg_deriv : ∀ r > 0,
      HasDerivAt g (-r ^ (-(N - 1)) * ∫ s in (0 : ℝ)..r, s ^ (N - 1) * (cBar * f s ^ τ)) r) :
    f 0 = g 0 := by
  -- Helper proving ¬(g 0 < f 0) for any symmetric pair
  have hnot_lt : ∀ (p q : ℝ → ℝ),
      ContinuousOn p (Ici 0) → ContinuousOn q (Ici 0) →
      (∀ r ≥ 0, 0 ≤ p r) → (∀ r ≥ 0, 0 ≤ q r) →
      Tendsto p atTop (𝓝 0) → Tendsto q atTop (𝓝 0) →
      (∀ r > 0, HasDerivAt p
        (-r ^ (-(N - 1)) * ∫ s in (0 : ℝ)..r, s ^ (N - 1) * (cBar * q s ^ τ)) r) →
      (∀ r > 0, HasDerivAt q
        (-r ^ (-(N - 1)) * ∫ s in (0 : ℝ)..r, s ^ (N - 1) * (cBar * p s ^ τ)) r) →
      ¬ (q 0 < p 0) := by
    intro p q hp_c hq_c hp_nn hq_nn hp_l hq_l hp_d hq_d hlt
    let d : ℝ → ℝ := fun r ↦ p r - q r
    have hd_cont : ContinuousOn d (Ici 0) := hp_c.sub hq_c
    have hd0 : 0 < d 0 := sub_pos.mpr hlt
    have hd_deriv : ∀ r > 0, HasDerivAt d
        (r ^ (-(N - 1)) * ∫ s in (0 : ℝ)..r, s ^ (N - 1) * (cBar * (p s ^ τ - q s ^ τ))) r := by
      intro r hr
      have hN1 : 0 < N - 1 := by linarith
      have hp_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (N - 1) * (cBar * p s ^ τ)) volume 0 r := by
        have hc : ContinuousOn (fun s : ℝ ↦ s ^ (N - 1) * (cBar * p s ^ τ)) (Ici 0) :=
          (ContinuousOn.mul
            (fun s _ ↦ (continuousAt_id.rpow_const (Or.inr hN1.le)).continuousWithinAt)
            (continuousOn_const.mul
              (fun s hs ↦ (hp_c s hs).rpow_const (Or.inr (by linarith)))))
        exact (hc.mono (fun s (hs : s ∈ Icc (0 : ℝ) r) ↦ hs.1)).intervalIntegrable_of_Icc hr.le
      have hq_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (N - 1) * (cBar * q s ^ τ)) volume 0 r := by
        have hc : ContinuousOn (fun s : ℝ ↦ s ^ (N - 1) * (cBar * q s ^ τ)) (Ici 0) :=
          (ContinuousOn.mul
            (fun s _ ↦ (continuousAt_id.rpow_const (Or.inr hN1.le)).continuousWithinAt)
            (continuousOn_const.mul
              (fun s hs ↦ (hq_c s hs).rpow_const (Or.inr (by linarith)))))
        exact (hc.mono (fun s (hs : s ∈ Icc (0 : ℝ) r) ↦ hs.1)).intervalIntegrable_of_Icc hr.le
      refine ((hp_d r hr).sub (hq_d r hr)).congr_deriv ?_
      have hsub_eq :
          (∫ s in (0 : ℝ)..r, s ^ (N - 1) * (cBar * p s ^ τ)) -
            (∫ s in (0 : ℝ)..r, s ^ (N - 1) * (cBar * q s ^ τ)) =
          ∫ s in (0 : ℝ)..r, s ^ (N - 1) * (cBar * (p s ^ τ - q s ^ τ)) := by
        rw [← intervalIntegral.integral_sub hp_int hq_int]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [← hsub_eq]; ring
    -- First show d(r) > 0 for all r ≥ 0
    have hd_pos : ∀ r ≥ 0, 0 < d r := by
      by_contra hnot
      push Not at hnot
      obtain ⟨r₁, hr₁, hdr₁⟩ := hnot
      let S : Set ℝ := {r ∈ Ici (0 : ℝ) | d r ≤ 0}
      have hS_ne : S.Nonempty := ⟨r₁, hr₁, hdr₁⟩
      have hS_bdd : BddBelow S := ⟨0, fun r hr ↦ hr.1⟩
      have hS_closed : IsClosed S := by
        rw [← closure_subset_iff_isClosed]
        intro x hx
        have hS_sub : S ⊆ Ici (0 : ℝ) := fun r hr ↦ hr.1
        have hx0 : x ∈ Ici (0 : ℝ) := isClosed_Ici.closure_subset (closure_mono hS_sub hx)
        have hmem_cl : x ∈ closure S := hx
        rw [mem_closure_iff_seq_limit] at hmem_cl
        obtain ⟨u, huS, hu_lim⟩ := hmem_cl
        have hdu_lim : Tendsto (fun k ↦ d (u k)) atTop (𝓝 (d x)) :=
          (hd_cont x hx0).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall fun k ↦ (huS k).1⟩)
        exact ⟨hx0, le_of_tendsto' hdu_lim fun k ↦ (huS k).2⟩
      set r₀ := sInf S
      have hr₀_mem : r₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hr₀_pos : 0 < r₀ := by
        rcases eq_or_lt_of_le hr₀_mem.1 with h0 | hpos
        · exfalso; rw [← h0] at hr₀_mem; linarith [hr₀_mem.2]
        · exact hpos
      have hd_nonneg_lt : ∀ t ∈ Ico (0 : ℝ) r₀, 0 ≤ d t := by
        intro t ht
        by_contra hlt_t
        push Not at hlt_t
        have htS : t ∈ S := ⟨ht.1, hlt_t.le⟩
        have := csInf_le hS_bdd htS
        linarith [ht.2]
      have hd_mvt : d 0 ≤ d r₀ := by
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope d
          (fun r ↦ r ^ (-(N - 1)) * ∫ s in (0 : ℝ)..r, s ^ (N - 1) * (cBar * (p s ^ τ - q s ^ τ)))
          hr₀_pos (hd_cont.mono fun s hs ↦ hs.1) (fun t ht ↦ hd_deriv t ht.1)
        have hderiv_nn : 0 ≤ ξ ^ (-(N - 1)) *
            ∫ s in (0 : ℝ)..ξ, s ^ (N - 1) * (cBar * (p s ^ τ - q s ^ τ)) := by
          refine mul_nonneg (Real.rpow_nonneg hξ.1.le _) ?_
          refine intervalIntegral.integral_nonneg hξ.1.le fun s hs ↦ ?_
          have hds : 0 ≤ d s := hd_nonneg_lt s ⟨hs.1, lt_of_le_of_lt hs.2 hξ.2⟩
          have hqp : q s ≤ p s := sub_nonneg.mp hds
          have hpow : q s ^ τ ≤ p s ^ τ := Real.rpow_le_rpow (hq_nn s hs.1) hqp (by linarith)
          exact mul_nonneg (Real.rpow_nonneg hs.1 _) (mul_nonneg hcBar.le (sub_nonneg.mpr hpow))
        rw [hslope, sub_zero, div_nonneg_iff] at hderiv_nn
        rcases hderiv_nn with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
      linarith [hr₀_mem.2]
    -- Now d'(r) ≥ 0 everywhere on (0, ∞), so d(r) ≥ d(0) > 0 for all r ≥ 0
    have hd_ge : ∀ r ≥ 0, d 0 ≤ d r := by
      intro r hr
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · exact le_refl _
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope d
          (fun t ↦ t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * (cBar * (p s ^ τ - q s ^ τ)))
          hr_pos (hd_cont.mono fun s hs ↦ hs.1) (fun t ht ↦ hd_deriv t ht.1)
        have hderiv_nn : 0 ≤ ξ ^ (-(N - 1)) *
            ∫ s in (0 : ℝ)..ξ, s ^ (N - 1) * (cBar * (p s ^ τ - q s ^ τ)) := by
          refine mul_nonneg (Real.rpow_nonneg hξ.1.le _) ?_
          refine intervalIntegral.integral_nonneg hξ.1.le fun s hs ↦ ?_
          have hqp : q s ≤ p s := sub_nonneg.mp (hd_pos s hs.1).le
          have hpow : q s ^ τ ≤ p s ^ τ := Real.rpow_le_rpow (hq_nn s hs.1) hqp (by linarith)
          exact mul_nonneg (Real.rpow_nonneg hs.1 _) (mul_nonneg hcBar.le (sub_nonneg.mpr hpow))
        rw [hslope, sub_zero, div_nonneg_iff] at hderiv_nn
        rcases hderiv_nn with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
    have hd_lim : Tendsto d atTop (𝓝 0) := by
      simpa using hp_l.sub hq_l
    have hd0_le : d 0 ≤ 0 :=
      ge_of_tendsto hd_lim (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
        exact hd_ge r hr)
    linarith
  rcases lt_trichotomy (f 0) (g 0) with hlt | heq | hgt
  · exact False.elim (hnot_lt g f hg_cont hf_cont hg_nn hf_nn hg_lim hf_lim hg_deriv hf_deriv hlt)
  · exact heq
  · exact False.elim (hnot_lt f g hf_cont hg_cont hf_nn hg_nn hf_lim hg_lim hf_deriv hg_deriv hgt)

/-- **System Radial Bubble Classification**: any positive continuous radial solution $(u, v)$ of
the critical anisotropic integral system (1.2) with $f(t) = c_1 t^{\tilde{\tau}}$ and
$g(t) = c_2 t^{\tilde{\tau}}$ ($c_1, c_2 > 0$) consists of two explicit anisotropic bubbles with
the same center $0$ and the same scale parameter $a > 0$. -/
theorem radial_critical_system_eq_bubbles [NeZero n] (hn : 3 ≤ n) {b c₁ c₂ : ℝ}
    (hb : 0 < b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : IsPositiveIntegralSystemSolution b (fun t ↦ c₁ * t ^ critExp n b)
      (fun t ↦ c₂ * t ^ critExp n b) u v)
    (hurad : ∀ x ∈ closedUpperHalfSpace n, ∀ y ∈ closedUpperHalfSpace n,
      ‖x‖ = ‖y‖ → u x = u y)
    (hvrad : ∀ x ∈ closedUpperHalfSpace n, ∀ y ∈ closedUpperHalfSpace n,
      ‖x‖ = ‖y‖ → v x = v y) :
    ∃ c cTilde a, 0 < c ∧ 0 < cTilde ∧ 0 < a ∧
      (∀ x ∈ closedUpperHalfSpace n, u x = anisotropicBubble b c a 0 x) ∧
      (∀ x ∈ closedUpperHalfSpace n, v x = anisotropicBubble b cTilde a 0 x) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  set N : ℝ := (n : ℝ) + b
  have hN : 2 < N := by dsimp only [N]; linarith
  have hN2 : 0 < N - 2 := by linarith
  set τ : ℝ := critExp n b
  have hτ : 1 < τ := one_lt_critExp hn hb
  have hτ1 : 0 < τ + 1 := by linarith
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def] at huv
  rcases huv with ⟨⟨hu_cont, hv_cont, huv_nn, hu_eq, hv_eq⟩, huv_pos⟩
  let φ : ℝ → ℝ := fun r ↦ u (joinLast n 0 r)
  let ψ : ℝ → ℝ := fun r ↦ v (joinLast n 0 r)
  obtain ⟨hφ_cont, hu_eq_φ'⟩ := radial_slice_properties hu_cont hurad
  obtain ⟨hψ_cont, hv_eq_ψ'⟩ := radial_slice_properties hv_cont hvrad
  have hu_eq_φ : ∀ x ∈ closedUpperHalfSpace n, u x = φ ‖x‖ := hu_eq_φ'
  have hv_eq_ψ : ∀ x ∈ closedUpperHalfSpace n, v x = ψ ‖x‖ := hv_eq_ψ'
  have hφ_pos : ∀ r ≥ 0, 0 < φ r := fun r hr ↦
    (huv_pos (joinLast n 0 r) (by rw [mem_closedUpperHalfSpace_iff, joinLast_lastIdx]; exact hr)).1
  have hψ_pos : ∀ r ≥ 0, 0 < ψ r := fun r hr ↦
    (huv_pos (joinLast n 0 r) (by rw [mem_closedUpperHalfSpace_iff, joinLast_lastIdx]; exact hr)).2
  -- Rescale φ̃ = c₂^(1/(τ+1)) * φ, ψ̃ = c₁^(1/(τ+1)) * ψ, cBar = (c₁ * c₂)^(1/(τ+1))
  set α₂ : ℝ := c₂ ^ (1 / (τ + 1))
  set α₁ : ℝ := c₁ ^ (1 / (τ + 1))
  set cBar : ℝ := (c₁ * c₂) ^ (1 / (τ + 1))
  have hα₁ : 0 < α₁ := Real.rpow_pos_of_pos hc₁ _
  have hα₂ : 0 < α₂ := Real.rpow_pos_of_pos hc₂ _
  have hcBar : 0 < cBar := Real.rpow_pos_of_pos (mul_pos hc₁ hc₂) _
  let φT : ℝ → ℝ := fun r ↦ α₂ * φ r
  let ψT : ℝ → ℝ := fun r ↦ α₁ * ψ r
  have hφT_cont : ContinuousOn φT (Ici 0) := continuousOn_const.mul hφ_cont
  have hψT_cont : ContinuousOn ψT (Ici 0) := continuousOn_const.mul hψ_cont
  have hφT_pos : ∀ r ≥ 0, 0 < φT r := fun r hr ↦ mul_pos hα₂ (hφ_pos r hr)
  have hψT_pos : ∀ r ≥ 0, 0 < ψT r := fun r hr ↦ mul_pos hα₁ (hψ_pos r hr)
  have hscale_u : ∀ r ≥ 0, α₂ * (c₁ * (ψ r) ^ τ) = cBar * (ψT r) ^ τ := by
    intro r hr
    dsimp only [ψT, α₁, α₂, cBar]
    rw [Real.mul_rpow (Real.rpow_nonneg hc₁.le _) (hψ_pos r hr).le,
      Real.mul_rpow hc₁.le hc₂.le, ← Real.rpow_mul hc₁.le]
    have hc1_eq : c₁ = c₁ ^ (1 / (τ + 1)) * c₁ ^ (1 / (τ + 1) * τ) := by
      rw [← Real.rpow_add hc₁]
      have : 1 / (τ + 1) + 1 / (τ + 1) * τ = 1 := by field_simp [hτ1.ne']; ring
      rw [this, Real.rpow_one]
    nth_rw 1 [hc1_eq]; ring
  have hscale_v : ∀ r ≥ 0, α₁ * (c₂ * (φ r) ^ τ) = cBar * (φT r) ^ τ := by
    intro r hr
    dsimp only [φT, α₁, α₂, cBar]
    rw [Real.mul_rpow (Real.rpow_nonneg hc₂.le _) (hφ_pos r hr).le,
      Real.mul_rpow hc₁.le hc₂.le, ← Real.rpow_mul hc₂.le]
    have hc2_eq : c₂ = c₂ ^ (1 / (τ + 1)) * c₂ ^ (1 / (τ + 1) * τ) := by
      rw [← Real.rpow_add hc₂]
      have : 1 / (τ + 1) + 1 / (τ + 1) * τ = 1 := by field_simp [hτ1.ne']; ring
      rw [this, Real.rpow_one]
    nth_rw 1 [hc2_eq]; ring
  let h₁ : ℝ → ℝ := fun r ↦ cBar * (ψT r) ^ τ
  let h₂ : ℝ → ℝ := fun r ↦ cBar * (φT r) ^ τ
  have hh₁_cont : ContinuousOn h₁ (Ici 0) :=
    continuousOn_const.mul (fun r hr ↦ (hψT_cont r hr).rpow_const (Or.inl (hψT_pos r hr).ne'))
  have hh₂_cont : ContinuousOn h₂ (Ici 0) :=
    continuousOn_const.mul (fun r hr ↦ (hφT_cont r hr).rpow_const (Or.inl (hφT_pos r hr).ne'))
  have hh₁_nn : ∀ r ≥ 0, 0 ≤ h₁ r := fun r hr ↦
    mul_nonneg hcBar.le (Real.rpow_nonneg (hψT_pos r hr).le _)
  have hh₂_nn : ∀ r ≥ 0, 0 ≤ h₂ r := fun r hr ↦
    mul_nonneg hcBar.le (Real.rpow_nonneg (hφT_pos r hr).le _)
  have hU_meas : MeasurableSet (upperHalfSpace n) := by
    rw [upperHalfSpace_def]
    exact (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx n)).continuous).measurableSet
  -- Apply radial_integral_eq_1d to φT and ψT
  have hφT_1d : ∀ ρ > 0,
      IntegrableOn (fun r ↦ (max ρ r) ^ (2 - N) * r ^ (N - 1) * h₁ r) (Ioi 0) volume ∧
      φT ρ = (N - 2)⁻¹ * ∫ r in Ioi (0 : ℝ), (max ρ r) ^ (2 - N) * r ^ (N - 1) * h₁ r := by
    have hrad_u : ∀ x ∈ upperHalfSpace n,
        IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * h₁ ‖y‖)
          (upperHalfSpace n) volume ∧
        φT ‖x‖ = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * h₁ ‖y‖ := by
      intro x hx
      obtain ⟨hint, heq⟩ := hu_eq x hx
      have hcongr : ∀ y ∈ upperHalfSpace n,
          α₂ * (greenKernelK b x y * y (lastIdx n) ^ b * (c₁ * v y ^ τ)) =
          greenKernelK b x y * y (lastIdx n) ^ b * h₁ ‖y‖ := fun y hy ↦ by
        dsimp only [h₁]
        rw [hv_eq_ψ y (upperHalfSpace_subset_closedUpperHalfSpace hy),
          ← hscale_u ‖y‖ (norm_nonneg y)]
        ring
      refine ⟨IntegrableOn.congr_fun (hint.const_mul α₂) hcongr hU_meas, ?_⟩
      dsimp only [φT]
      rw [← hu_eq_φ x (upperHalfSpace_subset_closedUpperHalfSpace hx), heq,
        ← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun hU_meas hcongr
    intro ρ hρ
    have h := radial_integral_eq_1d hn hb hφT_cont hh₁_cont hh₁_nn hrad_u ρ hρ
    have h1 : 2 - (n : ℝ) - b = 2 - N := by dsimp only [N]; ring
    have h2 : (n : ℝ) + b - 1 = N - 1 := rfl
    have h3 : (n : ℝ) + b - 2 = N - 2 := rfl
    rwa [h1, h2, h3] at h
  have hψT_1d : ∀ ρ > 0,
      IntegrableOn (fun r ↦ (max ρ r) ^ (2 - N) * r ^ (N - 1) * h₂ r) (Ioi 0) volume ∧
      ψT ρ = (N - 2)⁻¹ * ∫ r in Ioi (0 : ℝ), (max ρ r) ^ (2 - N) * r ^ (N - 1) * h₂ r := by
    have hrad_v : ∀ x ∈ upperHalfSpace n,
        IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * h₂ ‖y‖)
          (upperHalfSpace n) volume ∧
        ψT ‖x‖ = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * h₂ ‖y‖ := by
      intro x hx
      obtain ⟨hint, heq⟩ := hv_eq x hx
      have hcongr : ∀ y ∈ upperHalfSpace n,
          α₁ * (greenKernelK b x y * y (lastIdx n) ^ b * (c₂ * u y ^ τ)) =
          greenKernelK b x y * y (lastIdx n) ^ b * h₂ ‖y‖ := fun y hy ↦ by
        dsimp only [h₂]
        rw [hu_eq_φ y (upperHalfSpace_subset_closedUpperHalfSpace hy),
          ← hscale_v ‖y‖ (norm_nonneg y)]
        ring
      refine ⟨IntegrableOn.congr_fun (hint.const_mul α₁) hcongr hU_meas, ?_⟩
      dsimp only [ψT]
      rw [← hv_eq_ψ x (upperHalfSpace_subset_closedUpperHalfSpace hx), heq,
        ← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun hU_meas hcongr
    intro ρ hρ
    have h := radial_integral_eq_1d hn hb hψT_cont hh₂_cont hh₂_nn hrad_v ρ hρ
    have h1 : 2 - (n : ℝ) - b = 2 - N := by dsimp only [N]; ring
    have h2 : (n : ℝ) + b - 1 = N - 1 := rfl
    have h3 : (n : ℝ) + b - 2 = N - 2 := rfl
    rwa [h1, h2, h3] at h
  -- Step 1: Prove φT 0 = ψT 0 using decay at infinity and monotonicity of φT - ψT
  have hφT_lim := radial_volterra_tendsto_zero hN hh₁_nn hφT_1d
  have hψT_lim := radial_volterra_tendsto_zero hN hh₂_nn hψT_1d
  have hφT_deriv : ∀ r > 0, HasDerivAt φT
      (-r ^ (-(N - 1)) * ∫ s in (0 : ℝ)..r, s ^ (N - 1) * (cBar * ψT s ^ τ)) r :=
    fun r hr ↦ radial_volterra_hasDerivAt hN hh₁_cont hφT_1d hr
  have hψT_deriv : ∀ r > 0, HasDerivAt ψT
      (-r ^ (-(N - 1)) * ∫ s in (0 : ℝ)..r, s ^ (N - 1) * (cBar * φT s ^ τ)) r :=
    fun r hr ↦ radial_volterra_hasDerivAt hN hh₂_cont hψT_1d hr
  have h0_eq : φT 0 = ψT 0 :=
    system_rescaled_eq_at_zero hN hτ hcBar hφT_cont hψT_cont
      (fun r hr ↦ (hφT_pos r hr).le) (fun r hr ↦ (hψT_pos r hr).le)
      hφT_lim hψT_lim hφT_deriv hψT_deriv
  -- Step 2: Prove φT = ψT on [0, ∞) via the Volterra contraction bootstrap
  have hφT_anti : AntitoneOn φT (Ici 0) :=
    radial_volterra_antitoneOn hN hφT_cont hh₁_cont hh₁_nn hφT_1d
  have hψT_anti : AntitoneOn ψT (Ici 0) :=
    radial_volterra_antitoneOn hN hψT_cont hh₂_cont hh₂_nn hψT_1d
  have hφT_volt : ∀ T ρ, 0 ≤ T → T ≤ ρ →
      φT ρ = φT T - ∫ t in T..ρ, t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h₁ s :=
    fun T ρ hT hTρ ↦ volterra_eq_sub_integral_of_hasDerivAt hN hφT_cont hh₁_cont hφT_deriv hT hTρ
  have hψT_volt : ∀ T ρ, 0 ≤ T → T ≤ ρ →
      ψT ρ = ψT T - ∫ t in T..ρ, t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * h₂ s :=
    fun T ρ hT hTρ ↦ volterra_eq_sub_integral_of_hasDerivAt hN hψT_cont hh₂_cont hψT_deriv hT hTρ
  set K := cBar * (τ * (φT 0) ^ (τ - 1))
  have hφT0_pos : 0 < φT 0 := hφT_pos 0 (le_refl 0)
  have hK_nn : 0 ≤ K := by positivity
  have hlip_sys : ∀ s ≥ 0, |h₁ s - h₂ s| ≤ K * |φT s - ψT s| := by
    intro s hs
    dsimp only [h₁, h₂]
    rw [← mul_sub, abs_mul, abs_of_pos hcBar, mul_assoc, abs_sub_comm (ψT s ^ τ)]
    refine mul_le_mul_of_nonneg_left ?_ hcBar.le
    have h1 : φT s ≤ φT 0 := hφT_anti (le_refl 0) hs hs
    have h2 : ψT s ≤ φT 0 := (hψT_anti (le_refl 0) hs hs).trans_eq h0_eq.symm
    exact abs_rpow_sub_rpow_le hτ (hφT_pos s hs).le h1 (hψT_pos s hs).le h2
  have hφT_eq_ψT : ∀ r ≥ 0, φT r = ψT r :=
    volterra_uniqueness hN hK_nn hφT_cont hψT_cont hh₁_cont hh₂_cont
      h0_eq hφT_volt hψT_volt hlip_sys
  -- Step 3: Compare φT with the scalar bubble profile and unscale u and v
  set c₀ := bubbleScaleConst n b cBar
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]; rw [bubbleScaleConst_def]; exact Real.sqrt_pos.mpr (by positivity)
  set a : ℝ := c₀ * (φT 0) ^ (-(2 / (N - 2)))
  have ha_pos : 0 < a := by positivity
  let B : ℝ → ℝ := radialBubbleProfile n b c₀ a
  have hB_cont : ContinuousOn B (Ici 0) := radialBubbleProfile_continuousOn hc₀_pos ha_pos
  have hB_pos : ∀ r ≥ 0, 0 < B r := fun r _ ↦ radialBubbleProfile_pos hc₀_pos ha_pos r
  have hB_anti : AntitoneOn B (Ici 0) := radialBubbleProfile_antitoneOn hn hb hc₀_pos ha_pos
  have hnb : (n : ℝ) + b - 2 ≠ 0 := by linarith
  have hexp_N : 2 / (N - 2) * (((n : ℝ) + b - 2) / 2) = 1 := by
    dsimp only [N]; field_simp [hnb]
  have hB0 : B 0 = φT 0 := by
    dsimp only [B, radialBubbleProfile]
    have hdiv : c₀ * a / (a ^ 2 + (0 : ℝ) ^ 2) = c₀ / a := by field_simp [ha_pos.ne']; ring
    rw [hdiv]
    have hca : c₀ / a = (φT 0) ^ (2 / (N - 2)) := by
      dsimp only [a]
      rw [div_mul_eq_div_div, div_self hc₀_pos.ne', one_div, Real.rpow_neg hφT0_pos.le, inv_inv]
    rw [hca, ← Real.rpow_mul hφT0_pos.le, hexp_N, Real.rpow_one]
  let hB : ℝ → ℝ := fun r ↦ cBar * (B r) ^ τ
  have hhB_cont : ContinuousOn hB (Ici 0) :=
    continuousOn_const.mul (fun r hr ↦ (hB_cont r hr).rpow_const (Or.inl (hB_pos r hr).ne'))
  have hB_volt : ∀ T ρ, 0 ≤ T → T ≤ ρ →
      B ρ = B T - ∫ t in T..ρ, t ^ (-(N - 1)) * ∫ s in (0 : ℝ)..t, s ^ (N - 1) * hB s :=
    fun T ρ hT hTρ ↦ volterra_eq_sub_integral_of_hasDerivAt hN hB_cont hhB_cont
      (fun r hr ↦ radialBubbleProfile_hasDerivAt_volterra hn hb hcBar ha_pos hr) hT hTρ
  have hlip_B : ∀ s ≥ 0, |h₁ s - hB s| ≤ K * |φT s - B s| := by
    intro s hs
    dsimp only [h₁, hB]
    rw [← hφT_eq_ψT s hs, ← mul_sub, abs_mul, abs_of_pos hcBar, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcBar.le
    have h1 : φT s ≤ φT 0 := hφT_anti (le_refl 0) hs hs
    have h2 : B s ≤ φT 0 := (hB_anti (le_refl 0) hs hs).trans_eq hB0
    exact abs_rpow_sub_rpow_le hτ (hφT_pos s hs).le h1 (hB_pos s hs).le h2
  have hφT_eq_B : ∀ r ≥ 0, φT r = B r :=
    volterra_uniqueness hN hK_nn hφT_cont hB_cont hh₁_cont hhB_cont hB0.symm hφT_volt hB_volt hlip_B
  -- Unscale c and cTilde so u = bubble(c, a) and v = bubble(cTilde, a)
  set c : ℝ := α₂⁻¹ ^ (2 / (N - 2)) * c₀
  set cTilde : ℝ := α₁⁻¹ ^ (2 / (N - 2)) * c₀
  have hc_pos : 0 < c := by positivity
  have hcT_pos : 0 < cTilde := by positivity
  refine ⟨c, cTilde, a, hc_pos, hcT_pos, ha_pos, ?_, ?_⟩
  · intro x hx
    have h1 : φ ‖x‖ = α₂⁻¹ * B ‖x‖ := by
      have := hφT_eq_B ‖x‖ (norm_nonneg x)
      dsimp only [φT] at this
      rw [← this, inv_mul_cancel_left₀ hα₂.ne']
    rw [hu_eq_φ x hx, h1, anisotropicBubble_apply, sub_zero]
    dsimp only [B, radialBubbleProfile, c]
    have hden : 0 < a ^ 2 + ‖x‖ ^ 2 := by positivity
    have hfac : α₂⁻¹ ^ (2 / (N - 2)) * c₀ * a / (a ^ 2 + ‖x‖ ^ 2) =
        α₂⁻¹ ^ (2 / (N - 2)) * (c₀ * a / (a ^ 2 + ‖x‖ ^ 2)) := by ring
    rw [hfac, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      hexp_N, Real.rpow_one]
  · intro x hx
    have h1 : ψ ‖x‖ = α₁⁻¹ * B ‖x‖ := by
      have := (hφT_eq_ψT ‖x‖ (norm_nonneg x)).symm.trans (hφT_eq_B ‖x‖ (norm_nonneg x))
      dsimp only [ψT] at this
      rw [← this, inv_mul_cancel_left₀ hα₁.ne']
    rw [hv_eq_ψ x hx, h1, anisotropicBubble_apply, sub_zero]
    dsimp only [B, radialBubbleProfile, cTilde]
    have hden : 0 < a ^ 2 + ‖x‖ ^ 2 := by positivity
    have hfac : α₁⁻¹ ^ (2 / (N - 2)) * c₀ * a / (a ^ 2 + ‖x‖ ^ 2) =
        α₁⁻¹ ^ (2 / (N - 2)) * (c₀ * a / (a ^ 2 + ‖x‖ ^ 2)) := by ring
    rw [hfac, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      hexp_N, Real.rpow_one]

end Papers.arxiv_2107_03902
