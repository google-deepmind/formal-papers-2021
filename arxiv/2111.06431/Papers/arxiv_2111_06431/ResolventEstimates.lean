module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathi Hassine, "Stabilization for
   Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping",
   arXiv:2111.06431 (v1), https://arxiv.org/abs/2111.06431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06431.BeamOperator
public import Papers.arxiv_2111_06431.DecayRateOptimization

import Papers.arxiv_2111_06431.BeamRegularity
import Papers.arxiv_2111_06431.BeamWeightedHardy
import Papers.arxiv_2111_06431.ContradictionEstimates
import Papers.arxiv_2111_06431.InterfaceEstimates
import Papers.arxiv_2111_06431.InterfacePointBounds
import Papers.arxiv_2111_06431.RiccatiVolterra
import Papers.arxiv_2111_06431.RightHeadBound

/-!
# High-Frequency Imaginary-Axis Resolvent Bound (Sections 4 and 5)

This module proves the high-frequency imaginary-axis resolvent lower bound
`‖U‖_ℋ ≤ C lam^γ ‖(i lam I - 𝒜) U‖_ℋ` for `lam ≥ Λ₀` and `γ > 2 / τ(α)` in Section 4
and Section 5 of Fathi Hassine, *Stabilization for
Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping*
(`arXiv:2111.06431v1`, `Beam_KV.tex`).

## Main declarations

* `Papers.«arxiv-2111.06431».exists_resolvent_lower_bound_high_freq`: high-frequency resolvent
  lower bound `‖U‖_ℋ ≤ C lam^γ ‖(i lam I - 𝒜) U‖_ℋ` for `lam ≥ Λ₀` and `γ > 2 / τ(α)`.

## Source correspondence

* `Beam_KV.tex` (`arXiv:2111.06431v1`, Section 4, `(4.41)`–`(4.86)`, and Section 5, `(5.1)`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology InnerProductSpace

/-! ### Section 1: Energy components, trace bounds, and interval decompositions -/

section Helpers

private lemma rpow_le_one_of_one_le_of_nonpos {x p : ℝ} (hx : 1 ≤ x) (hp : p ≤ 0) :
    x ^ p ≤ 1 := by
  calc x ^ p ≤ x ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hp
    _ = 1 := Real.rpow_zero x

private lemma Ioo_neg_one_one_ae_two :
    Ioo (-1 : ℝ) 1 =ᵐ[volume] Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton 0),
    measure_mono_null (fun x hx ↦ ?_) measure_empty⟩
  · simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and, not_lt] at hx
    exact le_antisymm (not_lt.mp fun hlt ↦ not_lt_of_ge (hx.2.2 hlt) hx.1.2) (hx.2.1 hx.1.1)
  · simp only [Set.mem_sdiff, mem_union, mem_Ioo, not_and, not_lt] at hx
    rcases hx.1 with h1 | h2
    · exact False.elim (not_lt_of_ge (hx.2 h1.1) (h1.2.trans zero_lt_one))
    · exact False.elim (not_lt_of_ge (hx.2 (by linarith [h2.1])) h2.2)

private lemma integral_Ioo_neg_one_one_eq_two_parts {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (-1 : ℝ) 1) volume) :
    ∫ x in Ioo (-1 : ℝ) 1, f x =
      (∫ x in Ioo (-1 : ℝ) 0, f x) + (∫ x in Ioo 0 1, f x) := by
  have hdisj : Disjoint (Ioo (-1 : ℝ) 0) (Ioo 0 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1
  rw [setIntegral_congr_set Ioo_neg_one_one_ae_two,
    setIntegral_union hdisj measurableSet_Ioo
      (hf.mono_set (Ioo_subset_Ioo_right zero_le_one))
      (hf.mono_set (Ioo_subset_Ioo_left (by norm_num)))]

private lemma integral_Ioo_zero_one_eq_two_parts {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    ∫ x in Ioo (0 : ℝ) 1, f x =
      (∫ x in Ioo 0 ξ, f x) + (∫ x in Ioo ξ 1, f x) := by
  have hae : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioo 0 ξ ∪ Ioo ξ 1 := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton ξ),
      measure_mono_null (fun x hx ↦ ?_) measure_empty⟩
    · simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and, not_lt] at hx
      exact le_antisymm (not_lt.mp fun hlt ↦ not_lt_of_ge (hx.2.2 hlt) hx.1.2) (hx.2.1 hx.1.1)
    · simp only [Set.mem_sdiff, mem_union, mem_Ioo, not_and, not_lt] at hx
      rcases hx.1 with h1 | h2
      · exact False.elim (not_lt_of_ge (hx.2 h1.1) (h1.2.trans hξ.2))
      · exact False.elim (not_lt_of_ge (hx.2 (hξ.1.trans h2.1)) h2.2)
  have hdisj : Disjoint (Ioo (0 : ℝ) ξ) (Ioo ξ 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1
  rw [setIntegral_congr_set hae,
    setIntegral_union hdisj measurableSet_Ioo
      (hf.mono_set (Ioo_subset_Ioo_right hξ.2.le))
      (hf.mono_set (Ioo_subset_Ioo_left hξ.1.le))]

private lemma integral_Ioo_neg_one_one_eq_three_parts {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (-1 : ℝ) 1) volume) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    ∫ x in Ioo (-1 : ℝ) 1, f x =
      (∫ x in Ioo (-1 : ℝ) 0, f x) + (∫ x in Ioo 0 ξ, f x) + (∫ x in Ioo ξ 1, f x) := by
  rw [integral_Ioo_neg_one_one_eq_two_parts hf,
    integral_Ioo_zero_one_eq_two_parts (hf.mono_set (Ioo_subset_Ioo_left (by norm_num))) hξ,
    add_assoc]

private lemma integrableOn_beamL2_norm_sq (g : BeamL2) :
    IntegrableOn (fun x : ℝ ↦ ‖g x‖ ^ 2) (Ioo (-1 : ℝ) 1) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)

private lemma amgm_energy_le_of_sq_le {E R K₁ : ℝ} (hE : 0 ≤ E) (hR : 0 ≤ R) (hK₁ : 0 < K₁)
    (hsq : E ^ 2 ≤ K₁ * (E * R + R ^ 2 + E * Real.sqrt (E * R))) :
    E ≤ Real.sqrt (2 * (K₁ + K₁ ^ 2 + (K₁ + K₁ ^ 2) ^ 2)) * R := by
  have h1 : K₁ * Real.sqrt (E * R) ≤ (1 / 4 : ℝ) * E + K₁ ^ 2 * R := by
    have h_nn : 0 ≤ (Real.sqrt E - 2 * K₁ * Real.sqrt R) ^ 2 := sq_nonneg _
    have h_alg : (Real.sqrt E - 2 * K₁ * Real.sqrt R) ^ 2 =
        Real.sqrt E ^ 2 - 4 * K₁ * (Real.sqrt E * Real.sqrt R) + 4 * K₁ ^ 2 * Real.sqrt R ^ 2 := by
      ring
    rw [Real.sq_sqrt hE, Real.sq_sqrt hR, ← Real.sqrt_mul hE R] at h_alg
    linarith
  have h2 : K₁ * (E * Real.sqrt (E * R)) ≤ (1 / 4 : ℝ) * E ^ 2 + K₁ ^ 2 * (E * R) := by
    calc K₁ * (E * Real.sqrt (E * R))
        = E * (K₁ * Real.sqrt (E * R)) := by ring
      _ ≤ E * ((1 / 4 : ℝ) * E + K₁ ^ 2 * R) := mul_le_mul_of_nonneg_left h1 hE
      _ = (1 / 4 : ℝ) * E ^ 2 + K₁ ^ 2 * (E * R) := by ring
  have h3 : (K₁ + K₁ ^ 2) * (E * R) ≤ (1 / 4 : ℝ) * E ^ 2 + (K₁ + K₁ ^ 2) ^ 2 * R ^ 2 := by
    have h_nn : 0 ≤ (E - 2 * (K₁ + K₁ ^ 2) * R) ^ 2 := sq_nonneg _
    have h_alg : (E - 2 * (K₁ + K₁ ^ 2) * R) ^ 2 =
        E ^ 2 - 4 * (K₁ + K₁ ^ 2) * (E * R) + 4 * (K₁ + K₁ ^ 2) ^ 2 * R ^ 2 := by ring
    linarith
  have h4 : E ^ 2 ≤ (2 * (K₁ + K₁ ^ 2 + (K₁ + K₁ ^ 2) ^ 2)) * R ^ 2 := by
    have h_exp : K₁ * (E * R + R ^ 2 + E * Real.sqrt (E * R)) =
        K₁ * (E * R) + K₁ * R ^ 2 + K₁ * (E * Real.sqrt (E * R)) := by ring
    have h3_exp : (K₁ + K₁ ^ 2) * (E * R) = K₁ * (E * R) + K₁ ^ 2 * (E * R) := by ring
    have h4_exp : (2 * (K₁ + K₁ ^ 2 + (K₁ + K₁ ^ 2) ^ 2)) * R ^ 2 =
        2 * K₁ * R ^ 2 + 2 * K₁ ^ 2 * R ^ 2 + 2 * (K₁ + K₁ ^ 2) ^ 2 * R ^ 2 := by ring
    have hnn_r2 : 0 ≤ 2 * K₁ ^ 2 * R ^ 2 := by positivity
    linarith
  have h5 : (2 * (K₁ + K₁ ^ 2 + (K₁ + K₁ ^ 2) ^ 2)) * R ^ 2 =
      (Real.sqrt (2 * (K₁ + K₁ ^ 2 + (K₁ + K₁ ^ 2) ^ 2)) * R) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [h5] at h4
  nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * (K₁ + K₁ ^ 2 + (K₁ + K₁ ^ 2) ^ 2))) hR]

private lemma norm_derivFun_zero_sq_le (u : BeamH2Zero) :
    ‖u.derivFun 0‖ ^ 2 ≤ ∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ ^ 2 := by
  have hu_int : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖) (Ioo (-1 : ℝ) 0) volume :=
    IntegrableOn.mono_set (((Lp.memLp u.1).integrable one_le_two).norm)
      (Ioo_subset_Ioo_right zero_le_one)
  have hsq_int : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo (-1 : ℝ) 0) volume :=
    (integrableOn_beamL2_norm_sq u.1).mono_set (Ioo_subset_Ioo_right zero_le_one)
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ) ^ 2) (Ioo (-1 : ℝ) 0) volume :=
    integrableOn_const (by simp)
  have hcs := l2_cauchy_schwarz_Ioo h1_int hsq_int (hu_int.const_mul 1)
  have h1_eq : ∫ _ in Ioo (-1 : ℝ) 0, (1 : ℝ) ^ 2 = 1 := by simp
  simp only [one_mul, h1_eq] at hcs
  have hle : ‖u.derivFun 0‖ ≤ ∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ := by
    rw [BeamH2Zero.derivFun_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num)]
    exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans hcs

end Helpers

/-! ### Section 2: High-frequency resolvent bound (`(4.41)`–`(5.1)`) -/

section HighFreqBound

/-- **High-frequency imaginary-axis resolvent lower bound**:
under `DampingAssumption a α κ`, for every `γ > 2 / τ(α)`, there exist `Λ₀ ≥ 1` and `C > 0` such
that `‖U‖_ℋ ≤ C lam^γ ‖(i lam I - 𝒜) U‖_ℋ` for all `lam ≥ Λ₀` and `U ∈ 𝒟(𝒜)`. -/
theorem exists_resolvent_lower_bound_high_freq
    {a : ℝ → ℝ} {α κ γ : ℝ} (ha : DampingAssumption a α κ) (hγ : 2 / decayRate α < γ) :
    ∃ Λ₀ ≥ (1 : ℝ), ∃ C > (0 : ℝ),
      ∀ {lam : ℝ}, Λ₀ ≤ lam →
      ∀ U : (beamGenerator a).domain,
        ‖(U : BeamEnergySpace)‖ ≤
          C * lam ^ γ * ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ := by
  have hα₀ : 0 < α := ha.1
  have hα₅ : α < 5 := ha.2.1
  have ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x := ha.2.2.2.1
  have ha_cont : ContinuousOn a (Ico (0 : ℝ) 1) := ha.2.2.2.2.2.2.1
  obtain ⟨M_a, _, ha_bdd⟩ := ha.exists_upper_bound
  obtain ⟨c_a, hc_a, ha_low⟩ := ha.exists_rpow_lower_bound
  set ε : ℝ := γ - 2 / decayRate α
  have hε : 0 < ε := sub_pos.mpr hγ
  obtain ⟨δ, β₀, β', β'', β, βBar, hparam, hp₀_lt, hδ_wkb⟩ :=
    exists_isAdmissibleParams_strict_of_gt ⟨hα₀, hα₅⟩ hε
  have hγε : 2 / decayRate α + ε = γ := by dsimp [ε]; ring
  rw [hγε] at hparam hp₀_lt
  obtain ⟨Λ₁, hΛ₁_ge1, C_ric, hC_ric, h_ric⟩ :=
    exists_lam_lower_bound_interface_zero_le ha ha_bdd hparam hδ_wkb
  rcases hparam with
    ⟨hγ_pos, hδ_pos, _, hβ_gt, hβ_lt, hβ₀_exp, hβ'_pair, hβ_pair, _, _, hαδ_le, hβγ_le⟩
  obtain ⟨C_pt, hC_pt, h_pt⟩ :=
    exists_interface_point_bound (γ := γ) ha hβ₀_exp hβ'_pair hδ_pos
  obtain ⟨C_left, hC_left, h_left⟩ := left_energy_le_interface_terms (a := a)
  have h_gt4_exp : 4 < α → 1 - (1 - max 0 (α - 4)) / 2 * δ - γ / 2 ≤ 0 := by
    intro hα₄
    have h1 : α - 2 ≤ βBar := hβ_pair.2.2.1 (by linarith)
    have h2 : βBar - 2 ≤ β := hβ_pair.2.2.2.2.2.1 (by linarith)
    have hmax : max 0 (α - 4) = α - 4 := max_eq_right (by linarith)
    rw [hmax]
    nlinarith
  obtain ⟨C_head, hC_head, h_head⟩ := highFreq_head_u_bound (δ := δ) ha hγ_pos h_gt4_exp
  set C_tail : ℝ := 2 ^ α * c_a⁻¹ * (4 * max 1 M_a)
  set C_iface : ℝ := (1 + 2 * C_pt + C_ric * (1 + 2 * C_pt)) ^ 2
  set K₁ : ℝ := 2 * (C_left / 2 + 7 * C_iface + 2 * C_head * (3 + 2 * C_iface) + C_tail) + 1
  have hK₁_pos : 0 < K₁ := by positivity
  set C_tot : ℝ := Real.sqrt (2 * (K₁ + K₁ ^ 2 + (K₁ + K₁ ^ 2) ^ 2))
  refine ⟨max Λ₁ 2, (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right Λ₁ 2),
    C_tot, Real.sqrt_pos.mpr (by positivity), fun {lam} hlam U ↦ ?_⟩
  have hlam_ge_Λ₁ : Λ₁ ≤ lam := (le_max_left Λ₁ 2).trans hlam
  have hlam_ge2 : (2 : ℝ) ≤ lam := (le_max_right Λ₁ 2).trans hlam
  have hlam1 : 1 ≤ lam := (by norm_num : (1 : ℝ) ≤ 2).trans hlam_ge2
  have hlam_pos : 0 < lam := by linarith
  obtain ⟨vH, M, M', hv, hp, hM_ae⟩ := mem_beamGenerator_domain_iff.mp U.2
  obtain ⟨ξ, hξ_mem, hξ_bound⟩ := h_pt U hlam1 hv hp hM_ae
  have hξ_pos : 0 < ξ := lt_of_lt_of_le (half_pos (Real.rpow_pos_of_pos hlam_pos _)) hξ_mem.1
  have hξ_lt1 : ξ < 1 := by
    calc ξ ≤ lam ^ (-δ) := hξ_mem.2
      _ ≤ (2 : ℝ) ^ (-δ) := by
          rw [Real.rpow_neg hlam_pos.le, Real.rpow_neg (by norm_num)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
            (Real.rpow_le_rpow (by norm_num) hlam_ge2 hδ_pos.le)
      _ < 1 := by
          rw [Real.rpow_neg (by norm_num)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hδ_pos)
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  set v : BeamL2 := (WithLp.ofLp (U : BeamEnergySpace)).2
  set F : BeamEnergySpace := ((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  set E : ℝ := ‖(U : BeamEnergySpace)‖
  set R : ℝ := lam ^ γ * ‖F‖
  have hE_nn : 0 ≤ E := norm_nonneg _
  have hF_nn : 0 ≤ ‖F‖ := norm_nonneg _
  have hR_nn : 0 ≤ R := mul_nonneg (Real.rpow_nonneg hlam_pos.le _) hF_nn
  have hlamγ_ge1 : 1 ≤ lam ^ γ := Real.one_le_rpow hlam1 hγ_pos.le
  have hF_le_R : ‖F‖ ≤ R := by
    calc ‖F‖ = 1 * ‖F‖ := (one_mul _).symm
      _ ≤ lam ^ γ * ‖F‖ := mul_le_mul_of_nonneg_right hlamγ_ge1 hF_nn
  have hFE_le_ER : ‖F‖ * E ≤ E * R := by
    calc ‖F‖ * E = E * ‖F‖ := mul_comm _ _
      _ ≤ E * R := mul_le_mul_of_nonneg_left hF_le_R hE_nn
  have hF2_le_R2 : ‖F‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hF_nn hF_le_R 2
  have hBξ_le : ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖ ≤
      2 * C_pt * (Real.sqrt (E * R) + R) := by
    have hp0_le1 : lam ^ pZero α δ β₀ β' γ ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos hlam1 hp₀_lt.le
    have hsqrt_le : lam ^ (γ / 2) * Real.sqrt (‖F‖ * E + ‖F‖ ^ 2) ≤ Real.sqrt (E * R) + R := by
      have h1 : lam ^ (γ / 2) * Real.sqrt (‖F‖ * E + ‖F‖ ^ 2) =
          Real.sqrt (lam ^ γ * (‖F‖ * E + ‖F‖ ^ 2)) := by
        rw [← Real.sqrt_sq (Real.rpow_nonneg hlam_pos.le (γ / 2)),
          ← Real.sqrt_mul (sq_nonneg _), ← Real.rpow_natCast (lam ^ (γ / 2)) 2,
          ← Real.rpow_mul hlam_pos.le]
        congr 2; norm_num
      have h2 : lam ^ γ * (‖F‖ * E + ‖F‖ ^ 2) ≤ (Real.sqrt (E * R) + R) ^ 2 := by
        have hlam_negγ : lam ^ γ * ‖F‖ ^ 2 ≤ R ^ 2 := by
          calc lam ^ γ * ‖F‖ ^ 2 = R * ‖F‖ := by dsimp only [R]; ring
            _ ≤ R * R := mul_le_mul_of_nonneg_left hF_le_R hR_nn
            _ = R ^ 2 := (sq R).symm
        have hexp : (Real.sqrt (E * R) + R) ^ 2 =
            E * R + R ^ 2 + 2 * Real.sqrt (E * R) * R := by
          rw [add_sq, Real.sq_sqrt (mul_nonneg hE_nn hR_nn)]; ring
        have hnn : 0 ≤ 2 * Real.sqrt (E * R) * R := by positivity
        have h_lhs : lam ^ γ * (‖F‖ * E + ‖F‖ ^ 2) = E * R + lam ^ γ * ‖F‖ ^ 2 := by
          dsimp only [R]; ring
        linarith
      rw [h1]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
    calc ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖
        ≤ C_pt * lam ^ pZero α δ β₀ β' γ *
            (lam ^ (γ / 2) * Real.sqrt (‖F‖ * E + ‖F‖ ^ 2) + lam ^ γ * ‖F‖) := hξ_bound
      _ ≤ C_pt * 1 * (Real.sqrt (E * R) + R + R) := by
            have hsum : lam ^ (γ / 2) * Real.sqrt (‖F‖ * E + ‖F‖ ^ 2) + lam ^ γ * ‖F‖ ≤
                Real.sqrt (E * R) + R + R := by dsimp only [R]; linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_left hp0_le1 hC_pt.le) hsum
              (by positivity) (by positivity)
      _ ≤ 2 * C_pt * (Real.sqrt (E * R) + R) := by
            linarith [mul_nonneg hC_pt.le (Real.sqrt_nonneg (E * R))]
  obtain ⟨hv0_raw, hM'0_raw, hM0_raw⟩ := h_ric hlam_ge_Λ₁ U hv hp hM_ae hξ_mem
  set S_er : ℝ := Real.sqrt (E * R) + R
  have hSer_nn : 0 ≤ S_er := by dsimp only [S_er]; positivity
  have h0_bound : ∀ z : ℝ,
      z ≤ C_ric * (Real.sqrt (E * R) + R + (‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖)) →
      z ≤ C_ric * (1 + 2 * C_pt) * S_er := fun z hz ↦ by
    calc z ≤ C_ric * (S_er + 2 * C_pt * S_er) :=
          hz.trans (mul_le_mul_of_nonneg_left (by dsimp only [S_er]; linarith) hC_ric.le)
      _ = C_ric * (1 + 2 * C_pt) * S_er := by ring
  have hv0_le : ‖vH.toFun 0‖ ≤ C_ric * (1 + 2 * C_pt) * S_er := h0_bound _ hv0_raw
  have hM'0_le : ‖M' 0‖ ≤ C_ric * (1 + 2 * C_pt) * S_er := h0_bound _ hM'0_raw
  have hM0_le : ‖M 0‖ ≤ C_ric * (1 + 2 * C_pt) * S_er := h0_bound _ hM0_raw
  have h_sum4_le : ‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖ ≤
      2 * (1 + 2 * C_pt + C_ric * (1 + 2 * C_pt)) * S_er := by
    have hMξ : ‖M ξ‖ ≤ 2 * C_pt * S_er := by
      dsimp only [S_er] at hBξ_le ⊢
      linarith [norm_nonneg (vH.toFun ξ), norm_nonneg (vH.derivFun ξ), norm_nonneg (M' ξ)]
    have hM'ξ : ‖M' ξ‖ ≤ 2 * C_pt * S_er := by
      dsimp only [S_er] at hBξ_le ⊢
      linarith [norm_nonneg (vH.toFun ξ), norm_nonneg (vH.derivFun ξ), norm_nonneg (M ξ)]
    have hsum_coeff : 4 * C_pt + 2 * C_ric * (1 + 2 * C_pt) ≤
        2 * (1 + 2 * C_pt + C_ric * (1 + 2 * C_pt)) := by linarith
    have hle1 : ‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖ ≤
        (4 * C_pt + 2 * C_ric * (1 + 2 * C_pt)) * S_er := by linarith
    exact hle1.trans (mul_le_mul_of_nonneg_right hsum_coeff hSer_nn)
  have hSer_sq : S_er ^ 2 ≤ 2 * (E * R + R ^ 2) := by
    dsimp only [S_er]
    have h_alg : (Real.sqrt (E * R) + R) ^ 2 + (Real.sqrt (E * R) - R) ^ 2 =
        2 * (Real.sqrt (E * R) ^ 2 + R ^ 2) := by ring
    rw [Real.sq_sqrt (mul_nonneg hE_nn hR_nn)] at h_alg
    have h_nn : 0 ≤ (Real.sqrt (E * R) - R) ^ 2 := sq_nonneg _
    linarith
  have h_ci : (C_ric * (1 + 2 * C_pt)) ^ 2 ≤ C_iface := by
    dsimp only [C_iface]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h_left_u : ∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
      (C_left / 2 + 7 * C_iface) * (E * R + R ^ 2) := by
    have h1 := h_left hlam_pos U hv hp hM_ae
    have h_v_nn : 0 ≤ (1 / 2 : ℝ) * ∫ x in Ioo (-1 : ℝ) 0, ‖vH.toFun x‖ ^ 2 :=
      mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
    have hud0_sq : ‖u.derivFun 0‖ ^ 2 ≤ ∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ ^ 2 :=
      norm_derivFun_zero_sq_le u
    have h_cross_u : 2 * (‖M' 0‖ + ‖M 0‖) * ‖u.derivFun 0‖ ≤
        8 * C_iface * (E * R + R ^ 2) + ∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ ^ 2 := by
      have hprod : 2 * (‖M' 0‖ + ‖M 0‖) * ‖u.derivFun 0‖ ≤
          (4 * (C_ric * (1 + 2 * C_pt)) * S_er) * ‖u.derivFun 0‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h_alg : (4 * (C_ric * (1 + 2 * C_pt)) * S_er) * ‖u.derivFun 0‖ +
          (2 * (C_ric * (1 + 2 * C_pt)) * S_er - ‖u.derivFun 0‖) ^ 2 =
        4 * (C_ric * (1 + 2 * C_pt)) ^ 2 * S_er ^ 2 + ‖u.derivFun 0‖ ^ 2 := by ring
      have h_nn : 0 ≤ (2 * (C_ric * (1 + 2 * C_pt)) * S_er - ‖u.derivFun 0‖) ^ 2 := sq_nonneg _
      have h_s : 4 * (C_ric * (1 + 2 * C_pt)) ^ 2 * S_er ^ 2 ≤ 8 * C_iface * (E * R + R ^ 2) := by
        calc 4 * (C_ric * (1 + 2 * C_pt)) ^ 2 * S_er ^ 2
            ≤ 4 * C_iface * (2 * (E * R + R ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h_ci zero_le_four) hSer_sq (sq_nonneg _)
                (by positivity)
          _ = 8 * C_iface * (E * R + R ^ 2) := by ring
      linarith
    have h_v0_m0 : 2 * ‖vH.toFun 0‖ ^ 2 + ‖M 0‖ ^ 2 ≤ 6 * C_iface * (E * R + R ^ 2) := by
      have hv0_sq : ‖vH.toFun 0‖ ^ 2 ≤ (C_ric * (1 + 2 * C_pt) * S_er) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv0_le 2
      have hM0_sq : ‖M 0‖ ^ 2 ≤ (C_ric * (1 + 2 * C_pt) * S_er) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hM0_le 2
      have h1' : 3 * (C_ric * (1 + 2 * C_pt) * S_er) ^ 2 ≤ 6 * C_iface * (E * R + R ^ 2) := by
        calc 3 * (C_ric * (1 + 2 * C_pt) * S_er) ^ 2
            = 3 * (C_ric * (1 + 2 * C_pt)) ^ 2 * S_er ^ 2 := by ring
          _ ≤ 3 * C_iface * (2 * (E * R + R ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h_ci (by norm_num)) hSer_sq (sq_nonneg _)
                (by positivity)
          _ = 6 * C_iface * (E * R + R ^ 2) := by ring
      linarith
    have h_f_term : C_left * (‖F‖ * E + ‖F‖ ^ 2) ≤ C_left * (E * R + R ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hFE_le_ER hF2_le_R2) hC_left.le
    change 3 * (∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ ^ 2) +
        (1 / 2 : ℝ) * ∫ x in Ioo (-1 : ℝ) 0, ‖vH.toFun x‖ ^ 2 ≤
      2 * ‖vH.toFun 0‖ ^ 2 + ‖M 0‖ ^ 2 + 2 * (‖M' 0‖ + ‖M 0‖) * ‖u.derivFun 0‖ +
        C_left * (‖F‖ * E + ‖F‖ ^ 2) at h1
    linarith only [h1, h_v_nn, h_cross_u, h_v0_m0, h_f_term]
  have h_head_u : ∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
      2 * C_head * (3 + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
    have h_lin : 1 + 2 * C_pt + C_ric * (1 + 2 * C_pt) ≤ C_iface := by
      have hpos : 0 < C_ric * (1 + 2 * C_pt) := by positivity
      dsimp only [C_iface]
      exact le_self_pow₀ (by linarith) two_ne_zero
    have h_sum4_iface : ‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖ ≤ 2 * C_iface * S_er :=
      h_sum4_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h_lin zero_le_two) hSer_nn)
    have h_raw := h_head hlam1 hξ_pos hξ_lt1 hξ_mem.2 U hv hp hM_ae
    have hb_le : (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * E ≤
        2 * C_iface * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
      have h1' : (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * E ≤
          2 * C_iface * (E * Real.sqrt (E * R) + E * R) := by
        calc (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * E
            ≤ (2 * C_iface * S_er) * E := mul_le_mul_of_nonneg_right h_sum4_iface hE_nn
          _ = 2 * C_iface * (E * Real.sqrt (E * R) + E * R) := by dsimp only [S_er]; ring
      have hnn2 : 0 ≤ 2 * C_iface * R ^ 2 := by positivity
      linarith [show 2 * C_iface * (E * R + R ^ 2 + E * Real.sqrt (E * R)) =
        2 * C_iface * (E * Real.sqrt (E * R) + E * R) + 2 * C_iface * R ^ 2 by ring]
    have h_comb : 2 * (E * R + R ^ 2) + E * Real.sqrt (E * R) +
          (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * E ≤
        (2 + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
      have hnn_er : 0 ≤ 2 * (E * Real.sqrt (E * R)) := by positivity
      linarith [show (2 + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) =
        2 * (E * R + R ^ 2) + E * Real.sqrt (E * R) +
          2 * C_iface * (E * R + R ^ 2 + E * Real.sqrt (E * R)) + E * Real.sqrt (E * R) by ring]
    have hstep1 : ∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
        C_head * ((2 + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R))) :=
      h_raw.trans (mul_le_mul_of_nonneg_left h_comb hC_head.le)
    have hnn : 0 ≤ E * R + R ^ 2 + E * Real.sqrt (E * R) := by positivity
    have hexp : 2 * C_head * (3 + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) =
        C_head * ((2 + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R))) +
          C_head * (4 + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by ring
    have hnonneg : 0 ≤ C_head * (4 + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
      positivity
    linarith
  have h_tail_u : ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2 ≤ C_tail * (E * R + R ^ 2) := by
    have htail := right_u_secondDeriv_tail_sq_le hα₀ hc_a ha_nn ha_cont ha_bdd ha_low
      ⟨hξ_pos, hξ_lt1⟩ U
    have hdu := damping_u_secondDeriv_sq_le ha_nn ha_cont ha_bdd U hlam_pos hv
    have hdv := damping_v_secondDeriv_sq_le ha_nn ha_cont U lam hv
    have hKa : 1 ≤ max 1 M_a := le_max_left 1 M_a
    have hMa : max M_a 0 ≤ max 1 M_a := max_le (le_max_right 1 M_a) (zero_le_one.trans hKa)
    have hdu_le : lam ^ 2 * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 ≤
        (4 * max 1 M_a) * (‖F‖ * E + ‖F‖ ^ 2) := by
      have h1' : 2 * (∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) ≤
          (4 * max 1 M_a) * (‖F‖ * E) := by
        calc 2 * (∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2)
            ≤ 2 * (‖F‖ * E) := mul_le_mul_of_nonneg_left hdv zero_le_two
          _ ≤ (4 * max 1 M_a) * (‖F‖ * E) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2' : 2 * max M_a 0 * ‖F‖ ^ 2 ≤ (4 * max 1 M_a) * ‖F‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have h_exp : (4 * max 1 M_a) * (‖F‖ * E + ‖F‖ ^ 2) =
          (4 * max 1 M_a) * (‖F‖ * E) + (4 * max 1 M_a) * ‖F‖ ^ 2 := by ring
      linarith
    have hξα_ge : (2 ^ α)⁻¹ * lam ^ (-α * δ) ≤ ξ ^ α := by
      have h1 : (lam ^ (-δ) / 2) ^ α ≤ ξ ^ α :=
        Real.rpow_le_rpow (by positivity) hξ_mem.1 hα₀.le
      have h2 : (lam ^ (-δ) / 2) ^ α = (2 ^ α)⁻¹ * lam ^ (-α * δ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hlam_pos.le _) (by positivity),
          Real.inv_rpow (by norm_num), ← Real.rpow_mul hlam_pos.le, mul_comm]
        congr 2; ring
      rwa [h2] at h1
    have h_int_nn : 0 ≤ ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    have h_comb : (c_a * ((2 ^ α)⁻¹ * lam ^ (-α * δ))) *
          ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
        lam ^ (-2 : ℝ) * ((4 * max 1 M_a) * (‖F‖ * E + ‖F‖ ^ 2)) := by
      have h_lhs : (c_a * ((2 ^ α)⁻¹ * lam ^ (-α * δ))) *
            ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
          c_a * ξ ^ α * ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξα_ge hc_a.le) h_int_nn
      have h_rhs : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 ≤
          lam ^ (-2 : ℝ) * ((4 * max 1 M_a) * (‖F‖ * E + ‖F‖ ^ 2)) := by
        have hinv : (lam ^ 2)⁻¹ = lam ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast lam 2, ← Real.rpow_neg hlam_pos.le]; norm_num
        have hmul := mul_le_mul_of_nonneg_left hdu_le (inv_nonneg.mpr (sq_nonneg lam))
        have hcancel : (lam ^ 2)⁻¹ * (lam ^ 2 * ∫ x in Ioo (0 : ℝ) 1,
            a x * ‖(u.1 : BeamL2) x‖ ^ 2) =
            ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hlam_pos 2).ne', one_mul]
        rwa [hcancel, hinv] at hmul
      exact h_lhs.trans (htail.trans h_rhs)
    have h_scale_pos : 0 < c_a * ((2 ^ α)⁻¹ * lam ^ (-α * δ)) := by positivity
    have h_inv_scale : (c_a * ((2 ^ α)⁻¹ * lam ^ (-α * δ)))⁻¹ =
        2 ^ α * c_a⁻¹ * lam ^ (α * δ) := by
      rw [mul_inv, mul_inv, inv_inv, show -α * δ = -(α * δ) by ring,
        Real.rpow_neg hlam_pos.le, inv_inv]
      ring
    have h_after_inv : ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
        2 ^ α * c_a⁻¹ * (4 * max 1 M_a) * (lam ^ (α * δ - 2) * (‖F‖ * E + ‖F‖ ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_left h_comb (inv_nonneg.mpr h_scale_pos.le)
      have hcancel : (c_a * ((2 ^ α)⁻¹ * lam ^ (-α * δ)))⁻¹ *
          ((c_a * ((2 ^ α)⁻¹ * lam ^ (-α * δ))) * ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2) =
          ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ h_scale_pos.ne', one_mul]
      rw [hcancel, h_inv_scale] at hmul
      have hpow2 : lam ^ (α * δ) * lam ^ (-2 : ℝ) = lam ^ (α * δ - 2) := by
        rw [← Real.rpow_add hlam_pos]; congr 1
      calc ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2
          ≤ 2 ^ α * c_a⁻¹ * lam ^ (α * δ) *
              (lam ^ (-2 : ℝ) * ((4 * max 1 M_a) * (‖F‖ * E + ‖F‖ ^ 2))) := hmul
        _ = 2 ^ α * c_a⁻¹ * (4 * max 1 M_a) *
              ((lam ^ (α * δ) * lam ^ (-2 : ℝ)) * (‖F‖ * E + ‖F‖ ^ 2)) := by ring
        _ = 2 ^ α * c_a⁻¹ * (4 * max 1 M_a) * (lam ^ (α * δ - 2) * (‖F‖ * E + ‖F‖ ^ 2)) := by
              rw [hpow2]
    have hpow_le1 : lam ^ (α * δ - 2) ≤ lam ^ γ :=
      Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith)
    have h_lam_fe : lam ^ (α * δ - 2) * (‖F‖ * E + ‖F‖ ^ 2) ≤ E * R + R ^ 2 := by
      have h1' : lam ^ (α * δ - 2) * (‖F‖ * E) ≤ E * R := by
        calc lam ^ (α * δ - 2) * (‖F‖ * E) ≤ lam ^ γ * (‖F‖ * E) :=
              mul_le_mul_of_nonneg_right hpow_le1 (by positivity)
          _ = E * R := by dsimp only [R]; ring
      have h2' : lam ^ (α * δ - 2) * ‖F‖ ^ 2 ≤ R ^ 2 := by
        calc lam ^ (α * δ - 2) * ‖F‖ ^ 2 ≤ lam ^ γ * ‖F‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hpow_le1 (sq_nonneg _)
          _ = R * ‖F‖ := by dsimp only [R]; ring
          _ ≤ R * R := mul_le_mul_of_nonneg_left hF_le_R hR_nn
          _ = R ^ 2 := (sq R).symm
      rw [mul_add]
      exact add_le_add h1' h2'
    exact h_after_inv.trans (mul_le_mul_of_nonneg_left h_lam_fe (by positivity))
  have hu_sq_tot : ‖u‖ ^ 2 ≤
      (C_left / 2 + 7 * C_iface + 2 * C_head * (3 + 2 * C_iface) + C_tail) *
        (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
    change ‖(u.1 : BeamL2)‖ ^ 2 ≤
      (C_left / 2 + 7 * C_iface + 2 * C_head * (3 + 2 * C_iface) + C_tail) *
        (E * R + R ^ 2 + E * Real.sqrt (E * R))
    rw [beamL2_norm_sq u.1,
      integral_Ioo_neg_one_one_eq_three_parts (integrableOn_beamL2_norm_sq u.1) ⟨hξ_pos, hξ_lt1⟩]
    have hnn_er : 0 ≤ E * Real.sqrt (E * R) := by positivity
    have h_add : (∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ ^ 2) +
          (∫ x in Ioo 0 ξ, ‖(u.1 : BeamL2) x‖ ^ 2) +
          (∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2) ≤
        (C_left / 2 + 7 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) +
          2 * C_head * (3 + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) +
          C_tail * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
      have h1' : (C_left / 2 + 7 * C_iface) * (E * R + R ^ 2) ≤
          (C_left / 2 + 7 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn_er) (by positivity)
      have h3' : C_tail * (E * R + R ^ 2) ≤ C_tail * (E * R + R ^ 2 + E * Real.sqrt (E * R)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn_er) (by positivity)
      linarith
    exact h_add.trans_eq (by ring)
  have hv_sub_u : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 + E * R := by
    have h_eq := norm_sq_v_sub_norm_sq_u_le ha_nn ha_cont ha_bdd U hlam_pos
    have habs : ‖v‖ ^ 2 - ‖u‖ ^ 2 ≤ |‖v‖ ^ 2 - ‖u‖ ^ 2| := le_abs_self _
    have h1' : ‖v‖ ^ 2 - ‖u‖ ^ 2 ≤ ‖F‖ * E := by
      calc ‖v‖ ^ 2 - ‖u‖ ^ 2 ≤ |‖v‖ ^ 2 - ‖u‖ ^ 2| := habs
        _ = 1 * |‖v‖ ^ 2 - ‖u‖ ^ 2| := (one_mul _).symm
        _ ≤ lam * |‖v‖ ^ 2 - ‖u‖ ^ 2| :=
            mul_le_mul_of_nonneg_right hlam1 (abs_nonneg _)
        _ ≤ ‖F‖ * E := h_eq
    linarith
  have hE_sq : E ^ 2 ≤ K₁ * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
    have hprod : E ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      have hp := WithLp.prod_norm_sq_eq_of_L2 (U : BeamEnergySpace)
      exact hp
    have h_2u : 2 * ‖u‖ ^ 2 + E * R ≤ K₁ * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
      have hnn : 0 ≤ E * R + R ^ 2 + E * Real.sqrt (E * R) := by positivity
      have h_er_le : E * R ≤ E * R + R ^ 2 + E * Real.sqrt (E * R) := by
        have : 0 ≤ R ^ 2 + E * Real.sqrt (E * R) := by positivity
        linarith
      calc 2 * ‖u‖ ^ 2 + E * R
          ≤ 2 * ((C_left / 2 + 7 * C_iface + 2 * C_head * (3 + 2 * C_iface) + C_tail) *
              (E * R + R ^ 2 + E * Real.sqrt (E * R))) +
              1 * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by linarith
        _ = K₁ * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by dsimp only [K₁]; ring
    linarith
  dsimp only [C_tot, R]
  exact (amgm_energy_le_of_sq_le hE_nn hR_nn hK₁_pos hE_sq).trans_eq (by ring)

end HighFreqBound

end Papers.arxiv_2111_06431

end
