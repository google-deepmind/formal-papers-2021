module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.StationaryGibbsKolmogorov

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Stationary Gibbs Invariance and Global `L_p` Diffusion Bounds

Completes the proof that `uldGibbs u f` is an invariant probability measure for the underdamped
Langevin diffusion `(x_t, v_t)` (`Section 2.2`, `thm:global_bounds`) for every `C^1` strongly
convex `M`-smooth potential `HasC1ULDBounds m M f`, `γ > 0`, `u > 0`, and `t ≥ 0`:

* `hasLaw_uldFlow_uldGibbs`: invariance when `(x_0, v_0) ~ uldGibbs u f` is independent of `W` on
  `ℝ≥0`.
* `hasLaw_uldFlow_uldGibbs_filtered`: invariance for `IsFilteredBrownianVec` and `ℱ_0`-measurable
  initial states `(x_0, v_0) ~ uldGibbs u f`.
* `hasLaw_uldX_posGibbs`, `hasLaw_uldV_velGibbs`: stationary position and velocity marginals at all
  times `t ≥ 0`.
* `lpNorm_uldV_eq`, `lpNorm_grad_uldX_two_le`, `lpNorm_grad_uldX_four_le`: global stationary `L_p`
  diffusion bounds (`eq:global_v_bound`, `eq:global_fx_bound_1`, `eq:global_fx_bound_2` in
  `thm:global_bounds`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped Convolution InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section RieszMarkovLift

private noncomputable def eulerApproxStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ₁ : E → E) (w : ℝ → E) (z₀ : E) (t : ℝ) (N : ℕ) : ℕ → E
  | 0 => z₀
  | k + 1 =>
      let δ := t / (N + 1 : ℝ)
      let xk := eulerApproxStep φ₁ w z₀ t N k
      xk + δ • φ₁ xk + (w ((k + 1 : ℝ) * δ) - w ((k : ℝ) * δ))

private lemma tendsto_eulerApproxStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ₁ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ₁)
    {w : ℝ → E} (hw : Continuous w) (z₀ : E) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ ↦ eulerApproxStep φ₁ w z₀ t N (N + 1)) atTop
      (𝓝 (ProbabilityTheory.pathwiseFlow φ₁ w z₀ t)) := by
  let γ : ℝ → E := ProbabilityTheory.pathwiseFlow φ₁ w z₀
  have hγ_cont : Continuous γ := ProbabilityTheory.continuous_pathwiseFlow φ₁ hw z₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := ε / (2 * Real.exp ((K : ℝ) * t))
  have hε' : 0 < ε' := by positivity
  obtain ⟨η, hη, hη_bd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont.continuousOn) ε' hε'
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / η)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let δ : ℝ := t / (N + 1 : ℝ)
  have hδ_lt : δ < η := by
    have hN' : (N₀ : ℝ) < (N : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have h1 : t < (N₀ : ℝ) * η := (div_lt_iff₀ hη).mp hN₀
    have h2 : t < ((N : ℝ) + 1) * η := lt_of_lt_of_le h1 (by gcongr)
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).2 (by linarith [h2])
  have herr_ind : ∀ j ≤ N + 1,
      ‖eulerApproxStep φ₁ w z₀ t N j - γ (j * δ)‖ + ε' ≤ (1 + (K : ℝ) * δ) ^ j * ε' := by
    intro j hj
    induction j with
    | zero => simp [eulerApproxStep, γ, ProbabilityTheory.pathwiseFlow_zero]
    | succ k ih =>
      have hk : k ≤ N := Nat.le_of_add_le_add_right hj
      have ihk := ih (hk.trans (Nat.le_succ N))
      let ak : ℝ := (k : ℝ) * δ
      let bk : ℝ := ((k + 1 : ℕ) : ℝ) * δ
      have hak_mem : ak ∈ Icc 0 t := by
        refine ⟨by positivity, ?_⟩
        have hle : (k : ℝ) ≤ N + 1 := by exact_mod_cast (hk.trans (Nat.le_succ N))
        calc (k : ℝ) * (t / (N + 1 : ℝ)) ≤ (N + 1 : ℝ) * (t / (N + 1 : ℝ)) := by gcongr
          _ = t := by field_simp
      have hbk_mem : bk ∈ Icc 0 t := by
        refine ⟨by positivity, ?_⟩
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ N + 1 := by exact_mod_cast hj
        calc ((k + 1 : ℕ) : ℝ) * (t / (N + 1 : ℝ)) ≤ (N + 1 : ℝ) * (t / (N + 1 : ℝ)) := by gcongr
          _ = t := by field_simp
      have hsub := ProbabilityTheory.pathwiseFlow_sub_eq_integral hφ hw z₀ ak bk
      have hdiff_eq : eulerApproxStep φ₁ w z₀ t N (k + 1) - γ ((k + 1 : ℕ) * δ) =
          (eulerApproxStep φ₁ w z₀ t N k - γ ak) +
            ∫ r in ak..bk, (φ₁ (eulerApproxStep φ₁ w z₀ t N k) - φ₁ (γ r)) := by
        have hint_const : ∫ _r in ak..bk, φ₁ (eulerApproxStep φ₁ w z₀ t N k) =
            δ • φ₁ (eulerApproxStep φ₁ w z₀ t N k) := by
          rw [intervalIntegral.integral_const, show bk - ak = δ by dsimp [ak, bk]; push_cast; ring]
        have hint_diff : ∫ r in ak..bk, (φ₁ (eulerApproxStep φ₁ w z₀ t N k) - φ₁ (γ r)) =
            δ • φ₁ (eulerApproxStep φ₁ w z₀ t N k) - ∫ r in ak..bk, φ₁ (γ r) := by
          rw [intervalIntegral.integral_sub
            (f := fun _ ↦ φ₁ (eulerApproxStep φ₁ w z₀ t N k)) (g := fun r ↦ φ₁ (γ r))
            intervalIntegrable_const ((hφ.continuous.comp hγ_cont).intervalIntegrable ak bk),
            hint_const]
        have hsub' : γ bk = γ ak + (∫ r in ak..bk, φ₁ (γ r)) + (w bk - w ak) := by
          have := congrArg (· + γ ak) hsub
          simpa [γ, add_comm, add_assoc, add_left_comm] using this
        have hbk_coe : ((k + 1 : ℕ) : ℝ) * δ = bk := rfl
        have hak_coe : (k : ℝ) * δ = ak := rfl
        have hk1_coe : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
        rw [hint_diff]; dsimp only [eulerApproxStep]
        rw [hk1_coe, hbk_coe, hak_coe, hsub']; abel
      have hab_le : ak ≤ bk := by dsimp [ak, bk]; gcongr; linarith
      have hint_bd : ‖∫ r in ak..bk, (φ₁ (eulerApproxStep φ₁ w z₀ t N k) - φ₁ (γ r))‖ ≤
          (K : ℝ) * δ * (‖eulerApproxStep φ₁ w z₀ t N k - γ ak‖ + ε') := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le hab_le
          (.of_forall fun r hr ↦ by
            have hr_mem : r ∈ Icc 0 t := ⟨hak_mem.1.trans hr.1.le, hr.2.trans hbk_mem.2⟩
            have hr_dist : dist r ak < η := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
              have hlen : bk - ak = δ := by dsimp [ak, bk]; push_cast; ring
              linarith [hr.2]
            have hγ_bd : ‖γ ak - γ r‖ ≤ ε' := by
              rw [← dist_eq_norm, dist_comm]; exact (hη_bd r hr_mem ak hak_mem hr_dist).le
            calc ‖φ₁ (eulerApproxStep φ₁ w z₀ t N k) - φ₁ (γ r)‖
                ≤ (K : ℝ) * ‖eulerApproxStep φ₁ w z₀ t N k - γ r‖ := hφ.norm_sub_le _ _
              _ ≤ (K : ℝ) * (‖eulerApproxStep φ₁ w z₀ t N k - γ ak‖ + ‖γ ak - γ r‖) := by
                  gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ (γ ak) _
              _ ≤ (K : ℝ) * (‖eulerApproxStep φ₁ w z₀ t N k - γ ak‖ + ε') := by gcongr)
          (intervalIntegrable_const (μ := volume))
        simpa [show bk - ak = δ by dsimp [ak, bk]; push_cast; ring, smul_eq_mul, mul_add,
          mul_assoc, mul_left_comm, mul_comm] using h1
      have htri : ‖eulerApproxStep φ₁ w z₀ t N (k + 1) - γ ((k + 1 : ℕ) * δ)‖ ≤
          ‖eulerApproxStep φ₁ w z₀ t N k - γ ak‖ +
            (K : ℝ) * δ * (‖eulerApproxStep φ₁ w z₀ t N k - γ ak‖ + ε') := by
        rw [hdiff_eq]; exact (norm_add_le _ _).trans (add_le_add le_rfl hint_bd)
      calc ‖eulerApproxStep φ₁ w z₀ t N (k + 1) - γ ((k + 1 : ℕ) * δ)‖ + ε'
          ≤ (1 + (K : ℝ) * δ) * (‖eulerApproxStep φ₁ w z₀ t N k - γ ak‖ + ε') := by linarith
        _ ≤ (1 + (K : ℝ) * δ) * ((1 + (K : ℝ) * δ) ^ k * ε') := by gcongr
        _ = (1 + (K : ℝ) * δ) ^ (k + 1) * ε' := by rw [pow_succ']; ring
  have hmain := herr_ind (N + 1) le_rfl
  have hNt : ((N + 1 : ℕ) : ℝ) * δ = t := by dsimp [δ]; push_cast; field_simp
  have hexp_pow : (1 + (K : ℝ) * δ) ^ (N + 1) ≤ Real.exp ((K : ℝ) * t) := by
    have h1 : 1 + (K : ℝ) * δ ≤ Real.exp ((K : ℝ) * δ) := by
      linarith [Real.add_one_le_exp ((K : ℝ) * δ)]
    calc (1 + (K : ℝ) * δ) ^ (N + 1)
        ≤ (Real.exp ((K : ℝ) * δ)) ^ (N + 1) := by gcongr
      _ = Real.exp (((N + 1 : ℕ) : ℝ) * ((K : ℝ) * δ)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((K : ℝ) * (((N + 1 : ℕ) : ℝ) * δ)) := by ring_nf
      _ = Real.exp ((K : ℝ) * t) := by rw [hNt]
  rw [hNt] at hmain
  rw [dist_eq_norm]
  have hbound : ‖eulerApproxStep φ₁ w z₀ t N (N + 1) - γ t‖ ≤ ε / 2 := by
    have hmul : (1 + (K : ℝ) * δ) ^ (N + 1) * ε' ≤ Real.exp ((K : ℝ) * t) * ε' := by gcongr
    have hval : Real.exp ((K : ℝ) * t) * ε' = ε / 2 := by
      dsimp [ε']; field_simp [(Real.exp_pos ((K : ℝ) * t)).ne']
    linarith
  exact hbound.trans_lt (half_lt_self hε)

private lemma exists_measurable_uldFlow_nonneg {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u : ℝ} (_hγ : 0 ≤ γ) (_hu : 0 ≤ u) {t : ℝ} (ht : 0 ≤ t) :
    ∃ G : Euc2 d × (ℝ≥0 → Euc d) → Euc2 d,
      Measurable G ∧
      ∀ (z : Euc2 d) (w : ℝ → Euc d), w 0 = 0 → Continuous w →
        uldFlow γ u f w z t = G (z, fun s : ℝ≥0 ↦ w s) := by
  let extNoise : (ℝ≥0 → Euc d) → (ℝ → Euc2 d) :=
    fun g r ↦ vec2 0 (sigmaVal γ u • g r.toNNReal)
  let Fn : ℕ → Euc2 d × (ℝ≥0 → Euc d) → Euc2 d := fun N p ↦
    eulerApproxStep (uldDrift γ u f) (extNoise p.2) p.1 t N (N + 1)
  have hFn_meas : ∀ N : ℕ, Measurable (Fn N) := fun N ↦ by
    have hext_at : ∀ r : ℝ, Measurable (fun p : Euc2 d × (ℝ≥0 → Euc d) ↦ extNoise p.2 r) :=
      fun r ↦ continuous_vec2.measurable.comp (measurable_const.prodMk
        (((measurable_pi_apply r.toNNReal).comp measurable_snd).const_smul (sigmaVal γ u)))
    have hstep : ∀ k : ℕ, Measurable (fun p : Euc2 d × (ℝ≥0 → Euc d) ↦
        eulerApproxStep (uldDrift γ u f) (extNoise p.2) p.1 t N k) := by
      intro k
      induction k with
      | zero => exact measurable_fst
      | succ k ih =>
        let δ := t / (N + 1 : ℝ)
        have hinc : Measurable (fun p : Euc2 d × (ℝ≥0 → Euc d) ↦
            extNoise p.2 ((k + 1 : ℝ) * δ) - extNoise p.2 ((k : ℝ) * δ)) :=
          (hext_at ((k + 1 : ℝ) * δ)).sub (hext_at ((k : ℝ) * δ))
        exact (ih.add (((lipschitzWith_uldDrift hf γ u).continuous.measurable.comp ih).const_smul
          δ)).add hinc
    exact hstep (N + 1)
  have hconv : ∀ (z : Euc2 d) (w : ℝ → Euc d), w 0 = 0 → Continuous w →
      Tendsto (fun N ↦ Fn N (z, fun s : ℝ≥0 ↦ w s)) atTop (𝓝 (uldFlow γ u f w z t)) := by
    intro z w _ hw
    have hFn_eq : ∀ N : ℕ, Fn N (z, fun s : ℝ≥0 ↦ w s) =
        eulerApproxStep (uldDrift γ u f) (uldNoisePath γ u w) z t N (N + 1) := fun N ↦ by
      have hstep_eq : ∀ k : ℕ,
          eulerApproxStep (uldDrift γ u f) (extNoise fun s : ℝ≥0 ↦ w s) z t N k =
            eulerApproxStep (uldDrift γ u f) (uldNoisePath γ u w) z t N k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          have h1 : (0 : ℝ) ≤ (k + 1 : ℝ) * (t / (N + 1 : ℝ)) := by positivity
          have h2 : (0 : ℝ) ≤ (k : ℝ) * (t / (N + 1 : ℝ)) := by positivity
          dsimp only [eulerApproxStep, extNoise]
          rw [ih]
          simp only [uldNoisePath_def, Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2]
      exact hstep_eq (N + 1)
    simp_rw [hFn_eq, uldFlow_def]
    exact tendsto_eulerApproxStep (lipschitzWith_uldDrift hf γ u)
      (continuous_uldNoisePath γ u hw) z ht
  classical
  let G : Euc2 d × (ℝ≥0 → Euc d) → Euc2 d := fun p ↦
    if ∃ v : Euc2 d, Tendsto (fun n ↦ Fn n p) atTop (𝓝 v) then
      limUnder atTop (fun n ↦ Fn n p)
    else 0
  have hFn_lim : Tendsto (fun n (p : Euc2 d × (ℝ≥0 → Euc d)) ↦
      if ∃ v : Euc2 d, Tendsto (fun m ↦ Fn m p) atTop (𝓝 v) then Fn n p else 0)
      atTop (𝓝 G) := by
    rw [tendsto_pi_nhds]
    intro p
    by_cases hp : ∃ v : Euc2 d, Tendsto (fun m ↦ Fn m p) atTop (𝓝 v)
    · have hval : G p = limUnder atTop (fun m ↦ Fn m p) := by simp only [G, hp, ite_true]
      have hseq : (fun n ↦ if ∃ v : Euc2 d, Tendsto (fun m ↦ Fn m p) atTop (𝓝 v) then
          Fn n p else 0) = fun n ↦ Fn n p :=
        funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ (h hp).elim
      obtain ⟨v, hv⟩ := hp
      rw [hval, hv.limUnder_eq, hseq]
      exact hv
    · have hval : G p = 0 := by simp only [G, hp, ite_false]
      rw [hval]
      simpa only [hp, ite_false] using tendsto_const_nhds
  have hset_meas : MeasurableSet {p : Euc2 d × (ℝ≥0 → Euc d) |
      ∃ v : Euc2 d, Tendsto (fun m ↦ Fn m p) atTop (𝓝 v)} := by
    have hcauchy : {p : Euc2 d × (ℝ≥0 → Euc d) |
        ∃ v : Euc2 d, Tendsto (fun m ↦ Fn m p) atTop (𝓝 v)} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ n : ℕ,
          if m ≥ N ∧ n ≥ N then
            {p | dist (Fn m p) (Fn n p) ≤ (1 : ℝ) / ((k : ℝ) + 1)}
          else univ := by
      ext p; simp only [mem_ofPred, mem_iInter, mem_iUnion]
      constructor
      · rintro ⟨v, hv⟩ k
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv ((1 / ((k : ℝ) + 1)) / 2) (by positivity)
        refine ⟨N, fun m n ↦ ?_⟩
        split_ifs with hmn
        · rw [mem_ofPred]
          have hd1 := hN m hmn.1
          have hd2 := hN n hmn.2
          rw [dist_comm] at hd2
          linarith [dist_triangle (Fn m p) v (Fn n p)]
        · exact mem_univ p
      · intro hc
        refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
        have hle : 1 / ((k : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          linarith [(div_lt_iff₀ hε).mp hk]
        obtain ⟨N, hN⟩ := hc k
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hmem := hN m n
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hm, hn⟩).elim, mem_ofPred] at hmem
        exact hmem.trans_lt hle
    rw [hcauchy]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun n ↦ ?_
    split_ifs
    · exact measurableSet_le ((hFn_meas m).dist (hFn_meas n)) measurable_const
    · exact MeasurableSet.univ
  have hG_meas : Measurable G :=
    measurable_of_tendsto_metrizable
      (fun n ↦ Measurable.ite hset_meas (hFn_meas n) measurable_const) hFn_lim
  refine ⟨G, hG_meas, fun z w hw0 hw ↦ ?_⟩
  have hex : ∃ v : Euc2 d, Tendsto (fun n ↦ Fn n (z, fun s : ℝ≥0 ↦ w s)) atTop (𝓝 v) :=
    ⟨_, hconv z w hw0 hw⟩
  simp only [G, hex, ite_true, (hconv z w hw0 hw).limUnder_eq]

/-- Two finite Borel measures on `Euc2 d` that agree on all `C_c^∞(Euc2 d)` functions are equal. -/
private lemma measure_ext_of_integral_eq_on_contDiff_hasCompactSupport {d : ℕ}
    {μ ν : Measure (Euc2 d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ₀ : Euc2 d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ₀ → HasCompactSupport φ₀ →
      ∫ z, φ₀ z ∂μ = ∫ z, φ₀ z ∂ν) :
    μ = ν := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
  let ψ : ℕ → ContDiffBump (0 : Euc2 d) := fun n ↦
    { rIn := (2 * ((n : ℝ) + 1))⁻¹
      rOut := ((n : ℝ) + 1)⁻¹
      rIn_pos := by positivity
      rIn_lt_rOut := by
        refine inv_strictAnti₀ (by positivity) ?_
        linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n] }
  have hrOut_lim : Tendsto (fun n : ℕ ↦ (ψ n).rOut) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let gn : ℕ → Euc2 d → ℝ := fun n ↦ ((ψ n).normed volume ⋆[lsmul ℝ ℝ, volume] (g : Euc2 d → ℝ))
  have : (volume : Measure (Euc2 d)).IsNegInvariant :=
    ⟨by
      have hm := Measure.map_addHaar_smul (volume : Measure (Euc2 d)) (r := -1) (by norm_num)
      have hfn : (fun z : Euc2 d ↦ (-1 : ℝ) • z) = Neg.neg := funext fun z ↦ neg_one_smul ℝ z
      rw [hfn, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, ENNReal.ofReal_one,
        one_smul] at hm
      exact hm⟩
  have hgn_smooth : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (gn n) := fun n ↦
    ((ψ n).hasCompactSupport_normed).contDiff_convolution_left (lsmul ℝ ℝ)
      (ψ n).contDiff_normed g.continuous.locallyIntegrable
  have hgn_cpt : ∀ n : ℕ, HasCompactSupport (gn n) := fun n ↦
    ((ψ n).hasCompactSupport_normed).convolution (lsmul ℝ ℝ) g.hasCompactSupport
  obtain ⟨M₀, hM₀⟩ := g.hasCompactSupport.exists_bound_of_continuous g.continuous
  let C := max M₀ 0
  have hgn_bd3 : ∀ n : ℕ, ∀ z : Euc2 d, ‖gn n z‖ ≤ 3 * C := fun n z ↦ by
    have hd := (ψ n).dist_normed_convolution_le (μ := volume) (x₀ := z) (ε := 2 * C)
      g.continuous.aestronglyMeasurable fun x _ ↦ by
        rw [Real.dist_eq]
        calc |g x - g z| ≤ |g x| + |g z| := abs_sub _ _
          _ ≤ C + C := add_le_add ((Real.norm_eq_abs (g x) ▸ hM₀ x).trans (le_max_left _ _))
              ((Real.norm_eq_abs (g z) ▸ hM₀ z).trans (le_max_left _ _))
          _ = 2 * C := by ring
    change dist (gn n z) (g z) ≤ 2 * C at hd
    rw [Real.dist_eq] at hd
    have hgz : |g z| ≤ C := (Real.norm_eq_abs (g z) ▸ hM₀ z).trans (le_max_left _ _)
    have htri : |gn n z| - |g z| ≤ |gn n z - g z| := abs_sub_abs_le_abs_sub (gn n z) (g z)
    rw [Real.norm_eq_abs]
    linarith
  have hgn_lim : ∀ z : Euc2 d, Tendsto (fun n : ℕ ↦ gn n z) atTop (𝓝 (g z)) := fun z ↦
    ContDiffBump.convolution_tendsto_right_of_continuous hrOut_lim g.continuous z
  have hμ_lim : Tendsto (fun n : ℕ ↦ ∫ z, gn n z ∂μ) atTop (𝓝 (∫ z, g z ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ 3 * C)
      (fun n ↦ (hgn_smooth n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun z ↦ hgn_bd3 n z) (.of_forall hgn_lim)
  have hν_lim : Tendsto (fun n : ℕ ↦ ∫ z, gn n z ∂ν) atTop (𝓝 (∫ z, g z ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ 3 * C)
      (fun n ↦ (hgn_smooth n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun z ↦ hgn_bd3 n z) (.of_forall hgn_lim)
  have heq : (fun n : ℕ ↦ ∫ z, gn n z ∂μ) = fun n ↦ ∫ z, gn n z ∂ν :=
    funext fun n ↦ h (gn n) (hgn_smooth n) (hgn_cpt n)
  rw [heq] at hμ_lim
  exact tendsto_nhds_unique hμ_lim hν_lim

end RieszMarkovLift

section StationaryInvariance

/-- **Stationary Gibbs invariance of the underdamped Langevin diffusion** (`Section 2.2`):
if `(x_0, v_0) ~ uldGibbs u f` is independent of the driving Brownian motion `W` on `[0, ∞)`,
then `(x_t, v_t) ~ uldGibbs u f` for every `t ≥ 0`. -/
theorem hasLaw_uldFlow_uldGibbs {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {W : ℝ → Ω → Euc d} (hW : IsStandardBrownianVec W P)
    {Z₀ : Ω → Euc2 d} (hZ₀_law : HasLaw Z₀ (uldGibbs u f) P)
    (hindep : IndepFun Z₀ (fun a (s : ℝ≥0) ↦ W s a) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun a ↦ uldFlow γ u f (fun r ↦ W r a) (Z₀ a) t) (uldGibbs u f) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have : IsProbabilityMeasure (uldGibbs u f) := isProbabilityMeasure_uldGibbs hu hf
  have hWbot := isStandardBrownianVec_canonBotBM d
  let P₂ := canonicalBrownianMeasure (d + d)
  have : IsProbabilityMeasure P₂ := hWbot.isProbabilityMeasure
  obtain ⟨G, hG_meas, hG_eq⟩ := exists_measurable_uldFlow_nonneg hf hγ.le hu.le ht
  let W_nn : Ω → (ℝ≥0 → Euc d) := fun a s ↦ W s a
  let Wbot_nn : canonicalBrownianSpace (d + d) → (ℝ≥0 → Euc d) := fun a s ↦ canonBotBM d s a
  have hW_nn_meas : Measurable W_nn := measurable_pi_iff.mpr fun s ↦ hW.measurable_eval s
  have hWbot_nn_meas : Measurable Wbot_nn :=
    measurable_pi_iff.mpr fun s ↦ hWbot.measurable_eval s
  have hid_W : IdentDistrib W_nn Wbot_nn P P₂ := hW.identDistrib_nonneg hWbot
  have hflow_eq_G : (fun a ↦ uldFlow γ u f (fun r ↦ W r a) (Z₀ a) t) =
      fun a ↦ G (Z₀ a, W_nn a) :=
    funext fun a ↦ hG_eq (Z₀ a) (fun r ↦ W r a) (hW.init_zero a) (hW.continuous_path a)
  have hflow_aem : AEMeasurable (fun a ↦ uldFlow γ u f (fun r ↦ W r a) (Z₀ a) t) P := by
    rw [hflow_eq_G]
    exact hG_meas.comp_aemeasurable (hZ₀_law.aemeasurable.prodMk hW_nn_meas.aemeasurable)
  refine ⟨hflow_aem, ?_⟩
  let μ₁ := P.map (fun a ↦ uldFlow γ u f (fun r ↦ W r a) (Z₀ a) t)
  have : IsProbabilityMeasure μ₁ := (Measure.isProbabilityMeasure_map_iff hflow_aem).mpr ‹_›
  refine measure_ext_of_integral_eq_on_contDiff_hasCompactSupport fun φ₀ hφ₀_c hφ₀_cpt ↦ ?_
  obtain ⟨M₀, hM₀⟩ := hφ₀_cpt.exists_bound_of_continuous hφ₀_c.continuous
  let C := max M₀ 0
  have hφ₀_bd : ∀ z : Euc2 d, ‖φ₀ z‖ ≤ C := fun z ↦ (hM₀ z).trans (le_max_left _ _)
  have hint_μ₁ : ∫ z, φ₀ z ∂μ₁ = ∫ a, φ₀ (G (Z₀ a, W_nn a)) ∂P := by
    rw [integral_map hflow_aem hφ₀_c.continuous.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun a ↦ congrArg φ₀ (congrFun hflow_eq_G a))
  have hprod_law : P.map (fun a ↦ (Z₀ a, W_nn a)) = (uldGibbs u f).prod (P₂.map Wbot_nn) := by
    rw [hindep.map_prod_eq_prod_map_map hZ₀_law.aemeasurable hW_nn_meas.aemeasurable,
      hZ₀_law.map_eq, hid_W.map_eq]
  have hφG_meas : Measurable (φ₀ ∘ G) := hφ₀_c.continuous.measurable.comp hG_meas
  have hint_prod : ∫ a, φ₀ (G (Z₀ a, W_nn a)) ∂P =
      ∫ p : Euc2 d × (ℝ≥0 → Euc d), φ₀ (G p) ∂((uldGibbs u f).prod (P₂.map Wbot_nn)) := by
    have hmap := integral_map (hZ₀_law.aemeasurable.prodMk hW_nn_meas.aemeasurable)
      hφG_meas.aestronglyMeasurable
    rw [hprod_law] at hmap
    exact hmap.symm
  have : IsProbabilityMeasure (P₂.map Wbot_nn) :=
    (Measure.isProbabilityMeasure_map_iff hWbot_nn_meas.aemeasurable).mpr ‹_›
  have hint_bdd : Integrable (φ₀ ∘ G) ((uldGibbs u f).prod (P₂.map Wbot_nn)) :=
    (integrable_const C).mono' hφG_meas.aestronglyMeasurable (.of_forall fun p ↦ hφ₀_bd (G p))
  have hfub : ∫ p : Euc2 d × (ℝ≥0 → Euc d), φ₀ (G p) ∂((uldGibbs u f).prod (P₂.map Wbot_nn)) =
      ∫ z : Euc2 d, (∫ w, φ₀ (G (z, w)) ∂(P₂.map Wbot_nn)) ∂(uldGibbs u f) :=
    integral_prod (φ₀ ∘ G) hint_bdd
  have hinner_eq : ∀ z : Euc2 d,
      ∫ w, φ₀ (G (z, w)) ∂(P₂.map Wbot_nn) =
        ∫ a, φ₀ (uldFlow γ u f (fun r ↦ canonBotBM d r a) z t) ∂P₂ := fun z ↦ by
    have hm_z : Measurable (fun w : ℝ≥0 → Euc d ↦ φ₀ (G (z, w))) :=
      hφG_meas.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hWbot_nn_meas.aemeasurable hm_z.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    exact congrArg φ₀
      (hG_eq z (fun r ↦ canonBotBM d r a) (hWbot.init_zero a) (hWbot.continuous_path a)).symm
  rw [hint_μ₁, hint_prod, hfub, integral_congr_ae (.of_forall hinner_eq)]
  exact integral_uldGibbs_uldFlow_eq_of_smooth hγ hu hf hφ₀_c hφ₀_cpt ht

/-- **Stationary Gibbs invariance in the filtered probability setup** (`IsFilteredBrownianVec`):
any `ℱ_0`-strongly measurable initial state `Z₀ ~ uldGibbs u f` remains distributed according to
`uldGibbs u f` under the underdamped Langevin flow at every time `t ≥ 0`. -/
theorem hasLaw_uldFlow_uldGibbs_filtered {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {W : ℝ → Ω → Euc d} (hW : IsFilteredBrownianVec ℱ W P)
    {Z₀ : Ω → Euc2 d} (hZ₀_meas : StronglyMeasurable[ℱ 0] Z₀)
    (hZ₀_law : HasLaw Z₀ (uldGibbs u f) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun a ↦ uldFlow γ u f (fun r ↦ W r a) (Z₀ a) t) (uldGibbs u f) P := by
  have hindep : IndepFun Z₀ (fun a (s : ℝ≥0) ↦ W s a) P := by
    have hshift := (hW.indepFun_comp_shift 0 measurable_id hZ₀_meas.measurable).symm
    refine hshift.congr Filter.EventuallyEq.rfl (.of_forall fun a ↦ ?_)
    ext s
    simp [hW.init_zero a]
  exact hasLaw_uldFlow_uldGibbs hγ hu hf hW.toIsStandardBrownianVec hZ₀_law hindep ht

/-- Position marginal invariance: under stationary initialization `Z₀ ~ uldGibbs u f`,
`x_t ~ posGibbs f` for every `t ≥ 0`. -/
theorem hasLaw_uldX_posGibbs {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {W : ℝ → Ω → Euc d} (hW : IsStandardBrownianVec W P)
    {Z₀ : Ω → Euc2 d} (hZ₀_law : HasLaw Z₀ (uldGibbs u f) P)
    (hindep : IndepFun Z₀ (fun a (s : ℝ≥0) ↦ W s a) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun a ↦ uldX γ u f (fun r ↦ W r a) (Z₀ a) t) (posGibbs f) P := by
  have : IsProbabilityMeasure (posGibbs f) := isProbabilityMeasure_posGibbs hf
  have : IsProbabilityMeasure (velGibbs d u) := isProbabilityMeasure_velGibbs d hu
  have hflow := hasLaw_uldFlow_uldGibbs hγ hu hf hW hZ₀_law hindep ht
  have hm_fst : Measurable (fun z : Euc2 d ↦ z 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).measurable
  refine ⟨hm_fst.comp_aemeasurable hflow.aemeasurable, ?_⟩
  change Measure.map ((fun z : Euc2 d ↦ z 0) ∘ fun a ↦ uldFlow γ u f (fun r ↦ W r a) (Z₀ a) t) P =
    posGibbs f
  rw [← AEMeasurable.map_map_of_aemeasurable hm_fst.aemeasurable hflow.aemeasurable,
    hflow.map_eq, uldGibbs_eq_map_prod hu hf, Measure.map_map hm_fst measurable_vec2]
  have hcomp : ((fun z : Euc2 d ↦ z 0) ∘ fun p : Euc d × Euc d ↦ vec2 p.1 p.2) = Prod.fst := rfl
  rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]

/-- Velocity marginal invariance: under stationary initialization `Z₀ ~ uldGibbs u f`,
`v_t ~ velGibbs d u = N(0, u I_d)` for every `t ≥ 0`. -/
theorem hasLaw_uldV_velGibbs {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {W : ℝ → Ω → Euc d} (hW : IsStandardBrownianVec W P)
    {Z₀ : Ω → Euc2 d} (hZ₀_law : HasLaw Z₀ (uldGibbs u f) P)
    (hindep : IndepFun Z₀ (fun a (s : ℝ≥0) ↦ W s a) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun a ↦ uldV γ u f (fun r ↦ W r a) (Z₀ a) t) (velGibbs d u) P := by
  have hflow := hasLaw_uldFlow_uldGibbs hγ hu hf hW hZ₀_law hindep ht
  exact hasLaw_vel_of_hasLaw_uldGibbs hu hf hflow

/-- Filtered position marginal invariance: `x_t ~ posGibbs f` for every `t ≥ 0`. -/
theorem hasLaw_uldX_posGibbs_filtered {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {W : ℝ → Ω → Euc d} (hW : IsFilteredBrownianVec ℱ W P)
    {Z₀ : Ω → Euc2 d} (hZ₀_meas : StronglyMeasurable[ℱ 0] Z₀)
    (hZ₀_law : HasLaw Z₀ (uldGibbs u f) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun a ↦ uldX γ u f (fun r ↦ W r a) (Z₀ a) t) (posGibbs f) P := by
  have hindep : IndepFun Z₀ (fun a (s : ℝ≥0) ↦ W s a) P := by
    have hshift := (hW.indepFun_comp_shift 0 measurable_id hZ₀_meas.measurable).symm
    refine hshift.congr Filter.EventuallyEq.rfl (.of_forall fun a ↦ ?_)
    ext s; simp [hW.init_zero a]
  exact hasLaw_uldX_posGibbs hγ hu hf hW.toIsStandardBrownianVec hZ₀_law hindep ht

/-- Filtered velocity marginal invariance: `v_t ~ velGibbs d u` for every `t ≥ 0`. -/
theorem hasLaw_uldV_velGibbs_filtered {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {W : ℝ → Ω → Euc d} (hW : IsFilteredBrownianVec ℱ W P)
    {Z₀ : Ω → Euc2 d} (hZ₀_meas : StronglyMeasurable[ℱ 0] Z₀)
    (hZ₀_law : HasLaw Z₀ (uldGibbs u f) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun a ↦ uldV γ u f (fun r ↦ W r a) (Z₀ a) t) (velGibbs d u) P := by
  have hflow := hasLaw_uldFlow_uldGibbs_filtered hγ hu hf hW hZ₀_meas hZ₀_law ht
  exact hasLaw_vel_of_hasLaw_uldGibbs hu hf hflow

end StationaryInvariance

section GlobalStationaryBounds

/-- Global stationary velocity bound (`eq:global_v_bound`, `thm:global_bounds`):
for `(x_0, v_0) ~ uldGibbs u f` independent of `W` and `t ≥ 0`,
`‖v_t‖_{L_p} = C_{|v|}(p) √d = C(p) √u √d` for `p ∈ {2, 4, 8}`. -/
theorem lpNorm_uldV_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {W : ℝ → Ω → Euc d} (hW : IsStandardBrownianVec W P)
    {Z₀ : Ω → Euc2 d} (hZ₀_law : HasLaw Z₀ (uldGibbs u f) P)
    (hindep : IndepFun Z₀ (fun a (s : ℝ≥0) ↦ W s a) P)
    {t : ℝ} (ht : 0 ≤ t) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) :
    lpNorm P p (fun a ↦ uldV γ u f (fun r ↦ W r a) (Z₀ a) t) =
      constCAbsV d p u * √(d : ℝ) :=
  lpNorm_vel_of_hasLaw_velGibbs hu (hasLaw_uldV_velGibbs hγ hu hf hW hZ₀_law hindep ht) hp

/-- Filtered global stationary velocity bound (`eq:global_v_bound`, `thm:global_bounds`). -/
theorem lpNorm_uldV_eq_filtered {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {W : ℝ → Ω → Euc d} (hW : IsFilteredBrownianVec ℱ W P)
    {Z₀ : Ω → Euc2 d} (hZ₀_meas : StronglyMeasurable[ℱ 0] Z₀)
    (hZ₀_law : HasLaw Z₀ (uldGibbs u f) P)
    {t : ℝ} (ht : 0 ≤ t) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) :
    lpNorm P p (fun a ↦ uldV γ u f (fun r ↦ W r a) (Z₀ a) t) =
      constCAbsV d p u * √(d : ℝ) :=
  lpNorm_vel_of_hasLaw_velGibbs hu
    (hasLaw_uldV_velGibbs_filtered hγ hu hf hW hZ₀_meas hZ₀_law ht) hp

/-- First global stationary gradient bound (`eq:global_fx_bound_1`, `thm:global_bounds`):
`‖∇f(x_t)‖_{L_2} ≤ √(M d)` for all `t ≥ 0` when `(x_0, v_0) ~ uldGibbs u f`. -/
theorem lpNorm_grad_uldX_two_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {W : ℝ → Ω → Euc d} (hW : IsStandardBrownianVec W P)
    {Z₀ : Ω → Euc2 d} (hZ₀_law : HasLaw Z₀ (uldGibbs u f) P)
    (hindep : IndepFun Z₀ (fun a (s : ℝ≥0) ↦ W s a) P)
    {t : ℝ} (ht : 0 ≤ t) :
    lpNorm P 2 (fun a ↦ gradient f (uldX γ u f (fun r ↦ W r a) (Z₀ a) t)) ≤ √(M * (d : ℝ)) := by
  have hx := hasLaw_uldX_posGibbs hγ hu hf hW hZ₀_law hindep ht
  have hm : AEStronglyMeasurable (fun x : Euc d ↦ ‖gradient f x‖ ^ 2) (posGibbs f) :=
    (hf.lipschitzWith_gradient.continuous.norm.pow 2).aestronglyMeasurable
  have hint_map : ∫ a, ‖gradient f (uldX γ u f (fun r ↦ W r a) (Z₀ a) t)‖ ^ 2 ∂P =
      ∫ x : Euc d, ‖gradient f x‖ ^ 2 ∂(posGibbs f) := by
    have h1 := integral_map hx.aemeasurable (μ := P)
      (f := fun x : Euc d ↦ ‖gradient f x‖ ^ 2) (by rw [hx.map_eq]; exact hm)
    rw [hx.map_eq] at h1
    exact h1.symm
  rw [lpNorm_eq_sqrt_integral, hint_map]
  exact Real.sqrt_le_sqrt (integral_grad_sq_posGibbs hf)

/-- Filtered first global stationary gradient bound (`eq:global_fx_bound_1`). -/
theorem lpNorm_grad_uldX_two_le_filtered {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {W : ℝ → Ω → Euc d} (hW : IsFilteredBrownianVec ℱ W P)
    {Z₀ : Ω → Euc2 d} (hZ₀_meas : StronglyMeasurable[ℱ 0] Z₀)
    (hZ₀_law : HasLaw Z₀ (uldGibbs u f) P)
    {t : ℝ} (ht : 0 ≤ t) :
    lpNorm P 2 (fun a ↦ gradient f (uldX γ u f (fun r ↦ W r a) (Z₀ a) t)) ≤ √(M * (d : ℝ)) := by
  have hindep : IndepFun Z₀ (fun a (s : ℝ≥0) ↦ W s a) P := by
    have hshift := (hW.indepFun_comp_shift 0 measurable_id hZ₀_meas.measurable).symm
    refine hshift.congr Filter.EventuallyEq.rfl (.of_forall fun a ↦ ?_)
    ext s; simp [hW.init_zero a]
  exact lpNorm_grad_uldX_two_le hγ hu hf hW.toIsStandardBrownianVec hZ₀_law hindep ht

/-- Second global stationary gradient bound (`eq:global_fx_bound_2`, `thm:global_bounds`):
`‖∇f(x_t)‖_{L_4} ≤ 3^{1/4} √(M d)` for all `t ≥ 0` when `(x_0, v_0) ~ uldGibbs u f`. -/
theorem lpNorm_grad_uldX_four_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {W : ℝ → Ω → Euc d} (hW : IsStandardBrownianVec W P)
    {Z₀ : Ω → Euc2 d} (hZ₀_law : HasLaw Z₀ (uldGibbs u f) P)
    (hindep : IndepFun Z₀ (fun a (s : ℝ≥0) ↦ W s a) P)
    {t : ℝ} (ht : 0 ≤ t) :
    lpNorm P 4 (fun a ↦ gradient f (uldX γ u f (fun r ↦ W r a) (Z₀ a) t)) ≤
      (3 : ℝ) ^ ((1 : ℝ) / 4) * √(M * (d : ℝ)) := by
  have hM : 0 ≤ M := hf.hM
  have hx := hasLaw_uldX_posGibbs hγ hu hf hW hZ₀_law hindep ht
  have hm : AEStronglyMeasurable (fun x : Euc d ↦ ‖gradient f x‖ ^ 4) (posGibbs f) :=
    (hf.lipschitzWith_gradient.continuous.norm.pow 4).aestronglyMeasurable
  have hint_map : ∫ a, ‖gradient f (uldX γ u f (fun r ↦ W r a) (Z₀ a) t)‖ ^ (4 : ℝ) ∂P =
      ∫ x : Euc d, ‖gradient f x‖ ^ 4 ∂(posGibbs f) := by
    have hpow : (fun a ↦ ‖gradient f (uldX γ u f (fun r ↦ W r a) (Z₀ a) t)‖ ^ (4 : ℝ)) =
        fun a ↦ ‖gradient f (uldX γ u f (fun r ↦ W r a) (Z₀ a) t)‖ ^ (4 : ℕ) := by
      ext a; exact Real.rpow_natCast _ 4
    rw [hpow]
    have h1 := integral_map hx.aemeasurable (μ := P)
      (f := fun x : Euc d ↦ ‖gradient f x‖ ^ 4) (by rw [hx.map_eq]; exact hm)
    rw [hx.map_eq] at h1
    exact h1.symm
  rw [lpNorm_def, hint_map]
  simp only [one_div]
  have hnn : 0 ≤ ∫ x : Euc d, ‖gradient f x‖ ^ 4 ∂(posGibbs f) :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4
  have hbd := integral_grad_norm_four_posGibbs hf
  calc (∫ x : Euc d, ‖gradient f x‖ ^ 4 ∂(posGibbs f)) ^ (4⁻¹ : ℝ)
      ≤ (3 * M ^ 2 * (d : ℝ) ^ 2) ^ (4⁻¹ : ℝ) :=
        Real.rpow_le_rpow hnn hbd (by positivity)
    _ = (3 : ℝ) ^ (4⁻¹ : ℝ) * ((M * (d : ℝ)) ^ 2) ^ (4⁻¹ : ℝ) := by
        have hmul : 3 * M ^ 2 * (d : ℝ) ^ 2 = 3 * (M * (d : ℝ)) ^ 2 := by ring
        rw [hmul, Real.mul_rpow (by positivity) (sq_nonneg _)]
    _ = (3 : ℝ) ^ (4⁻¹ : ℝ) * √(M * (d : ℝ)) := by
        congr 1
        have hMd : 0 ≤ M * (d : ℝ) := by positivity
        rw [← Real.rpow_natCast (M * (d : ℝ)) 2, ← Real.rpow_mul hMd, Real.sqrt_eq_rpow]
        norm_num

/-- Filtered second global stationary gradient bound (`eq:global_fx_bound_2`). -/
theorem lpNorm_grad_uldX_four_le_filtered {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {W : ℝ → Ω → Euc d} (hW : IsFilteredBrownianVec ℱ W P)
    {Z₀ : Ω → Euc2 d} (hZ₀_meas : StronglyMeasurable[ℱ 0] Z₀)
    (hZ₀_law : HasLaw Z₀ (uldGibbs u f) P)
    {t : ℝ} (ht : 0 ≤ t) :
    lpNorm P 4 (fun a ↦ gradient f (uldX γ u f (fun r ↦ W r a) (Z₀ a) t)) ≤
      (3 : ℝ) ^ ((1 : ℝ) / 4) * √(M * (d : ℝ)) := by
  have hindep : IndepFun Z₀ (fun a (s : ℝ≥0) ↦ W s a) P := by
    have hshift := (hW.indepFun_comp_shift 0 measurable_id hZ₀_meas.measurable).symm
    refine hshift.congr Filter.EventuallyEq.rfl (.of_forall fun a ↦ ?_)
    ext s; simp [hW.init_zero a]
  exact lpNorm_grad_uldX_four_le hγ hu hf hW.toIsStandardBrownianVec hZ₀_law hindep ht

end GlobalStationaryBounds

end Papers.arxiv_2101_03446
