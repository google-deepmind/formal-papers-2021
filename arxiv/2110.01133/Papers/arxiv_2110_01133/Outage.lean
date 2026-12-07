module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Na Tang, Hongying Tang, Tho Le-Ngoc,
   Baoqing Li, and Xiaobing Yuan, "Lifetime Maximization for UAV-Enabled Cognitive-NOMA IoT
   Networks: Joint Location, Power, and Decoding Order Optimization", arXiv:2110.01133 (v2),
   https://arxiv.org/abs/2110.01133. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01133.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Notation

/-!
# Primary-User Outage Constraint, Sufficiency, and Channel-Gain Model Discrepancy

Formalization of the probabilistic interference outage constraint for the primary user, the
sufficient instantaneous allowable-power bound under an additive exponential channel-gain error
model, conditional and unconditional counterexamples showing that the literal complex-Gaussian
amplitude error model violates Eq. (9), and a sharp repaired sufficient bound for the genuine
complex-Gaussian MMSE model.

## Main declarations

* `Papers.arxiv_2110_01133.IsFeasibleP1Outage`, `isFeasibleP1Outage_def`: feasibility predicate
  for the max-min lifetime problem with the primary-user interference outage constraint.
* `Papers.arxiv_2110_01133.expMeasure_real_Ici`: upper tail probability
  `exp(−r * x)` for an exponential distribution of rate `r > 0` at `x ≥ 0`.
* `Papers.arxiv_2110_01133.outage_of_le_allowablePower`,
  `isFeasibleP1_implies_isFeasibleP1Outage`: sufficiency of `allowablePower` under additive
  exponential power-gain uncertainty.
* `Papers.arxiv_2110_01133.outage_complex_gaussian_counterexample`,
  `outage_complex_gaussian_unconditional_counterexample`: conditional and unconditional
  counterexamples for the literal complex-Gaussian amplitude decomposition.
* `Papers.arxiv_2110_01133.complexGaussian_norm_sq_tail`,
  `allowablePowerComplexGaussian`, `outage_complex_gaussian_sufficient`,
  `isFeasibleP1_complexGaussian_implies_isFeasibleP1Outage`: Rayleigh-squared exponential tail law
  and repaired sufficient power bound under the genuine complex-Gaussian MMSE model.
* `Papers.arxiv_2110_01133.exists_intended_feasibleP1Outage_fin2`,
  `exists_intended_feasibleP1Outage_complexGaussian_fin2`: non-vacuous two-device witnesses for
  `IsFeasibleP1Outage` under additive exponential and genuine complex-Gaussian MMSE errors.

## Source correspondence

Read against `IEEEtran.tex` (`arXiv:2110.01133v2`):

* Eq. (7) (`IEEEtran.tex:361`), Problem (8) (`IEEEtran.tex:370–377`): `IsFeasibleP1Outage`.
* Eq. (9) (`IEEEtran.tex:412`), Problem (11) (`IEEEtran.tex:420–428`):
  `outage_of_le_allowablePower`, `isFeasibleP1_implies_isFeasibleP1Outage`.
* Channel uncertainty model (`IEEEtran.tex:342–350`) vs. sufficient bound (`IEEEtran.tex:407–413`):
  `outage_complex_gaussian_counterexample`, `outage_complex_gaussian_unconditional_counterexample`,
  `outage_complex_gaussian_sufficient`.

## Formalization Notes

See `README.md#formalization-notes`: under the literal additive complex-Gaussian amplitude error
model `c_{p,k} = č_{p,k} + Δc_{p,k}` with `z_k = |c_{p,k}|^2`, `z̃_k = |č_{p,k}|^2`, the
cross-term `2 Re(č_{p,k} conj(Δc_{p,k}))` prevents `Δz_k = z_k - z̃_k` from being
exponentially distributed; `outage_complex_gaussian_counterexample` and
`outage_complex_gaussian_unconditional_counterexample` show that `allowablePower` violates the
outage constraint Eq. (7) both conditionally and unconditionally. Under the additive exponential
power-gain error model `z_k = ẑ_k + Δz_k` with `Δz_k ~ Exp(ε_p^{-2})`, Eq. (9) implies Eq. (7)
(`outage_of_le_allowablePower`, `isFeasibleP1_implies_isFeasibleP1Outage`). Alternatively, under
the genuine complex-Gaussian MMSE model `c_k = č_k + Δc_k`, the tightened bound
`allowablePowerComplexGaussian` (`I_th / ((1 + δ) |č_k|^2 - (1 + δ⁻¹) ε_p^2 ln ϱ)`) enforces
Eq. (7) (`outage_complex_gaussian_sufficient`,
`isFeasibleP1_complexGaussian_implies_isFeasibleP1Outage`).
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2110_01133

/-! ### 1. Outage-Constrained Problem Feasibility -/

section OutageFeasibility

/-- Feasibility predicate for the max-min lifetime problem with the probabilistic primary-user
interference outage constraint `(μ {ω | I_th ≤ p (π m) * Z (π m) ω}).toReal ≤ ϱ` on a
probability space `(Ω, μ)`. -/
def IsFeasibleP1Outage {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Fin K → Ω → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E : Fin K → ℝ) (P_max I_th ϱ P_c r_star : ℝ)
    (η : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ m : Fin K, η ≤ lifetime (E (π m)) P_c (p (π m))) ∧
    (∀ m : Fin K, 0 ≤ p (π m) ∧ p (π m) ≤ P_max) ∧
    (∀ m : Fin K, r_star ≤ Real.logb 2 (1 + sinr w H ρ₀ sigmaSq q p π m)) ∧
    IsChannelSorted w H ρ₀ q π ∧
    (∀ m : Fin K, (μ {ω | I_th ≤ p (π m) * Z (π m) ω}).toReal ≤ ϱ)

/-- Defining equivalence for `IsFeasibleP1Outage`. -/
theorem isFeasibleP1Outage_def {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Fin K → Ω → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E : Fin K → ℝ) (P_max I_th ϱ P_c r_star : ℝ)
    (η : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) :
    IsFeasibleP1Outage μ Z w H ρ₀ sigmaSq E P_max I_th ϱ P_c r_star η q p π ↔
      IsProbabilityMeasure μ ∧
      (∀ m : Fin K, η ≤ lifetime (E (π m)) P_c (p (π m))) ∧
      (∀ m : Fin K, 0 ≤ p (π m) ∧ p (π m) ≤ P_max) ∧
      (∀ m : Fin K, r_star ≤ Real.logb 2 (1 + sinr w H ρ₀ sigmaSq q p π m)) ∧
      IsChannelSorted w H ρ₀ q π ∧
      (∀ m : Fin K, (μ {ω | I_th ≤ p (π m) * Z (π m) ω}).toReal ≤ ϱ) := by
  rfl

end OutageFeasibility

/-! ### 2. Exponential Tail Probability -/

section ExponentialTail

private lemma expMeasure_singleton_eq_zero (r x : ℝ) :
    (ProbabilityTheory.expMeasure r) {x} = 0 := by
  have hac : ProbabilityTheory.expMeasure r ≪ volume := by
    change ProbabilityTheory.gammaMeasure 1 r ≪ volume
    exact withDensity_absolutelyContinuous _ _
  exact hac Real.volume_singleton

/-- Upper tail probability of an exponential distribution of rate `r > 0` at `x ≥ 0`. -/
theorem expMeasure_real_Ici {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    (ProbabilityTheory.expMeasure r).real (Set.Ici x) = Real.exp (-(r * x)) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hnull : (ProbabilityTheory.expMeasure r) {x} = 0 := expMeasure_singleton_eq_zero r x
  have hIci_eq : (ProbabilityTheory.expMeasure r) (Set.Ici x) =
      (ProbabilityTheory.expMeasure r) (Set.Ioi x) := by
    have hset : Set.Ici x = {x} ∪ Set.Ioi x := by
      ext y
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
      exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
    rw [hset, measure_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ioi,
      hnull, zero_add]
  rw [measureReal_def, hIci_eq, ← Set.compl_Iic,
    ← measureReal_def, measureReal_compl measurableSet_Iic, probReal_univ,
    ← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq hr x,
    ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
  ring

end ExponentialTail

/-! ### 3. Outage Sufficiency Under Additive Exponential Power-Gain Error -/

section OutageSufficiency

/-- Under an additive exponential channel-gain error `Z ω = z_hat + ΔZ ω` with `ΔZ ~ Exp(ε_sq⁻¹)`,
any transmit power `0 ≤ p ≤ allowablePower P_max I_th ε_sq ϱ z_hat` satisfies the outage bound
`Pr{I_th ≤ p * Z} ≤ ϱ`. -/
theorem outage_of_le_allowablePower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z ΔZ : Ω → ℝ) {z_hat ε_sq ϱ I_th P_max p : ℝ}
    (hmap : Measure.map ΔZ μ = ProbabilityTheory.expMeasure (ε_sq⁻¹))
    (hZ : ∀ ω, Z ω = z_hat + ΔZ ω)
    (hz : 0 ≤ z_hat) (hε : 0 < ε_sq) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1)
    (hIth : 0 < I_th) (hp0 : 0 ≤ p)
    (hp_le : p ≤ allowablePower P_max I_th ε_sq ϱ z_hat) :
    μ.real {ω | I_th ≤ p * Z ω} ≤ ϱ := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · have hemp : {ω | I_th ≤ 0 * Z ω} = ∅ := by
      ext ω
      simp [not_le.mpr hIth]
    rw [hemp, measureReal_empty]
    exact hϱ0.le
  · have hlog_neg : Real.log ϱ < 0 := Real.log_neg hϱ0 hϱ1
    have hden_pos : 0 < z_hat - ε_sq * Real.log ϱ := by
      have : 0 < -(ε_sq * Real.log ϱ) := neg_pos.mpr (mul_neg_of_pos_of_neg hε hlog_neg)
      linarith
    have hp_allow : p ≤ I_th / (z_hat - ε_sq * Real.log ϱ) := by
      rw [allowablePower_apply] at hp_le
      exact hp_le.trans (min_le_right _ _)
    have hmul_le : p * (z_hat - ε_sq * Real.log ϱ) ≤ I_th :=
      (le_div_iff₀ hden_pos).mp hp_allow
    have hdiv_ge : z_hat - ε_sq * Real.log ϱ ≤ I_th / p :=
      (le_div_iff₀' hp_pos).mpr hmul_le
    let thresh : ℝ := I_th / p - z_hat
    have hthresh_ge : -(ε_sq * Real.log ϱ) ≤ thresh := by
      dsimp [thresh]
      linarith
    have hthresh_nonneg : 0 ≤ thresh := by
      have : 0 < -(ε_sq * Real.log ϱ) := neg_pos.mpr (mul_neg_of_pos_of_neg hε hlog_neg)
      linarith
    have hset : {ω | I_th ≤ p * Z ω} = ΔZ ⁻¹' Set.Ici thresh := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, hZ ω, thresh]
      constructor
      · intro h
        have : I_th / p ≤ z_hat + ΔZ ω := (div_le_iff₀' hp_pos).mpr h
        linarith
      · intro h
        have : I_th / p ≤ z_hat + ΔZ ω := by linarith
        exact (div_le_iff₀' hp_pos).mp this
    have hae : AEMeasurable ΔZ μ := by
      by_contra hnot
      by_cases hμ0 : μ = 0
      · have h0 : Measure.map ΔZ μ = 0 := by simp [hμ0]
        rw [hmap] at h0
        have hprob := ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hε)
        have huniv : (ProbabilityTheory.expMeasure (ε_sq⁻¹)) Set.univ = 1 := measure_univ
        rw [h0] at huniv
        simp at huniv
      · have hdir := Measure.map_of_not_aemeasurable_of_ne_zero hnot hμ0
        rw [hmap] at hdir
        have hval := congrArg (fun ν : Measure ℝ ↦ ν {Classical.ofNonempty}) hdir
        rw [expMeasure_singleton_eq_zero,
          Measure.dirac_apply_of_mem (Set.mem_singleton _)] at hval
        exact zero_ne_one hval
    rw [hset, ← map_measureReal_apply_of_aemeasurable hae measurableSet_Ici, hmap,
      expMeasure_real_Ici (inv_pos.mpr hε) hthresh_nonneg]
    calc
      Real.exp (-(ε_sq⁻¹ * thresh)) ≤ Real.exp (Real.log ϱ) := by
        apply Real.exp_le_exp.mpr
        have hmul : ε_sq⁻¹ * (-(ε_sq * Real.log ϱ)) ≤ ε_sq⁻¹ * thresh :=
          mul_le_mul_of_nonneg_left hthresh_ge (inv_pos.mpr hε).le
        have hsimpl : ε_sq⁻¹ * (-(ε_sq * Real.log ϱ)) = -Real.log ϱ := by
          field_simp [hε.ne']
        linarith
      _ = ϱ := Real.exp_log hϱ0

/-- Any solution to `IsFeasibleP1` with `P_tilde k = allowablePower P_max I_th ε_sq ϱ (z_hat k)`
satisfies the probabilistic outage-constrained formulation `IsFeasibleP1Outage` under additive
exponential channel-gain uncertainty. -/
theorem isFeasibleP1_implies_isFeasibleP1Outage {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z ΔZ : Fin K → Ω → ℝ) (z_hat : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_max I_th ϱ ε_sq P_c r_star : ℝ)
    (η : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K))
    (hP_tilde : ∀ k, P_tilde k = allowablePower P_max I_th ε_sq ϱ (z_hat k))
    (hmap : ∀ k, Measure.map (ΔZ k) μ = ProbabilityTheory.expMeasure (ε_sq⁻¹))
    (hZ : ∀ k ω, Z k ω = z_hat k + ΔZ k ω)
    (hz : ∀ k, 0 ≤ z_hat k) (hε : 0 < ε_sq) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1) (hIth : 0 < I_th)
    (hfeas : IsFeasibleP1 w H ρ₀ sigmaSq E P_tilde P_c r_star η q p π) :
    IsFeasibleP1Outage μ Z w H ρ₀ sigmaSq E P_max I_th ϱ P_c r_star η q p π := by
  rw [isFeasibleP1_def] at hfeas
  rw [isFeasibleP1Outage_def]
  rcases hfeas with ⟨hlife, hp, hqos, hsort⟩
  refine ⟨inferInstance, hlife, fun m ↦ ?_, hqos, hsort, fun m ↦ ?_⟩
  · refine ⟨(hp m).1, ?_⟩
    have hle := (hp m).2
    rw [hP_tilde (π m), allowablePower_apply] at hle
    exact hle.trans (min_le_left _ _)
  · have hle := (hp m).2
    rw [hP_tilde (π m)] at hle
    exact outage_of_le_allowablePower μ (Z (π m)) (ΔZ (π m))
      (hmap (π m)) (hZ (π m)) (hz (π m)) hε hϱ0 hϱ1 hIth (hp m).1 hle

end OutageSufficiency

/-! ### 4. Counterexample for the Literal Complex-Gaussian Amplitude Model -/

section ComplexGaussianCounterexample

/-- Under the literal complex-Gaussian amplitude decomposition `c = c_hat + Δc` with
`Δc ~ CN(0, ε_sq)` (modeled by independent real/imaginary parts `N(0, ε_sq / 2)`), choosing
`p = allowablePower P_max I_th ε_sq ϱ (‖c_hat‖^2)` does not guarantee the outage bound
`Pr{I_th ≤ p * ‖c‖^2} ≤ ϱ`. -/
theorem outage_complex_gaussian_counterexample :
    let v : ℝ≥0 := 1 / 200
    let μ : Measure (ℝ × ℝ) :=
      (ProbabilityTheory.gaussianReal 0 v).prod (ProbabilityTheory.gaussianReal 0 v)
    let c_hat : ℂ := 10
    let ε_sq : ℝ := 1 / 100
    let ϱ : ℝ := 1 / 1000
    let I_th : ℝ := 1
    let P_max : ℝ := 1
    let p : ℝ := allowablePower P_max I_th ε_sq ϱ (‖c_hat‖ ^ 2)
    0 < p ∧ p ≤ allowablePower P_max I_th ε_sq ϱ (‖c_hat‖ ^ 2) ∧
      ϱ < μ.real {ω : ℝ × ℝ | I_th ≤ p * ‖c_hat + (⟨ω.1, ω.2⟩ : ℂ)‖ ^ 2} := by
  intro v μ c_hat ε_sq ϱ I_th P_max p
  have hlog_pos : 0 < -Real.log ϱ := by
    have hϱ0 : 0 < ϱ := by dsimp [ϱ]; norm_num
    have hϱ1 : ϱ < 1 := by dsimp [ϱ]; norm_num
    exact neg_pos.mpr (Real.log_neg hϱ0 hϱ1)
  have hlog_lt : -Real.log ϱ < 10 := by
    have h1000 : -Real.log ϱ = Real.log 1000 := by
      dsimp [ϱ]
      rw [one_div, Real.log_inv, neg_neg]
    rw [h1000, Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hexp10 : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hexp10
    have h1000_lt : (1000 : ℝ) < (2 : ℝ) ^ 10 := by norm_num
    have hexp_eq : Real.exp ((10 : ℕ) * (1 : ℝ)) = Real.exp 10 := by norm_num
    rw [hexp_eq] at hexp10
    exact h1000_lt.trans hexp10
  have hnorm_sq : ‖c_hat‖ ^ 2 = 100 := by
    dsimp [c_hat]
    norm_num
  have hden_gt : 100 < ‖c_hat‖ ^ 2 - ε_sq * Real.log ϱ := by
    rw [hnorm_sq]
    have : 0 < ε_sq * (-Real.log ϱ) := mul_pos (by dsimp [ε_sq]; norm_num) hlog_pos
    linarith
  have hden_lt : ‖c_hat‖ ^ 2 - ε_sq * Real.log ϱ < 100 + 1 / 10 := by
    rw [hnorm_sq]
    dsimp [ε_sq]
    linarith
  have hp_eq : p = 1 / (‖c_hat‖ ^ 2 - ε_sq * Real.log ϱ) := by
    dsimp [p]
    rw [allowablePower_apply]
    dsimp [P_max, I_th]
    have hdiv_le : 1 / (‖c_hat‖ ^ 2 - ε_sq * Real.log ϱ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    exact min_eq_right hdiv_le
  have hp_pos : 0 < p := by
    rw [hp_eq]
    exact div_pos zero_lt_one (by linarith)
  refine ⟨hp_pos, le_rfl, ?_⟩
  let S : Set (ℝ × ℝ) := Set.Icc (1 / 100 : ℝ) (1 / 10) ×ˢ Set.univ
  have hsub : S ⊆ {ω : ℝ × ℝ | I_th ≤ p * ‖c_hat + (⟨ω.1, ω.2⟩ : ℂ)‖ ^ 2} := by
    rintro ⟨x, y⟩ ⟨⟨hx1, _⟩, _⟩
    have hre : (10 + x) ^ 2 ≤ ‖c_hat + (⟨x, y⟩ : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [c_hat]
      nlinarith [sq_nonneg y]
    have hlow : 100 + 1 / 5 ≤ (10 + x) ^ 2 := by
      nlinarith
    have hden_pos : 0 < ‖c_hat‖ ^ 2 - ε_sq * Real.log ϱ := by linarith
    have hge : ‖c_hat‖ ^ 2 - ε_sq * Real.log ϱ ≤ ‖c_hat + (⟨x, y⟩ : ℂ)‖ ^ 2 :=
      le_of_lt <| calc
        ‖c_hat‖ ^ 2 - ε_sq * Real.log ϱ < 100 + 1 / 10 := hden_lt
        _ ≤ 100 + 1 / 5 := by norm_num
        _ ≤ (10 + x) ^ 2 := hlow
        _ ≤ ‖c_hat + (⟨x, y⟩ : ℂ)‖ ^ 2 := hre
    dsimp [I_th]
    rw [hp_eq, one_div, inv_mul_eq_div, le_div_iff₀ hden_pos]
    linarith
  have hg_prob : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v
  have hprod_prob : IsProbabilityMeasure μ := inferInstance
  have hμ_mono : μ.real S ≤ μ.real {ω : ℝ × ℝ | I_th ≤ p * ‖c_hat + (⟨ω.1, ω.2⟩ : ℂ)‖ ^ 2} :=
    measureReal_mono hsub
  have hμ_S :
      μ.real S = (ProbabilityTheory.gaussianReal 0 v).real (Set.Icc (1 / 100 : ℝ) (1 / 10)) := by
    dsimp [S, μ]
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  have hv_ne : v ≠ 0 := by
    dsimp [v]
    norm_num
  have hv_coe : (v : ℝ) = 1 / 200 := rfl
  have hgauss_eq :
      (ProbabilityTheory.gaussianReal 0 v).real (Set.Icc (1 / 100 : ℝ) (1 / 10)) =
        ∫ x in Set.Icc (1 / 100 : ℝ) (1 / 10), ProbabilityTheory.gaussianPDFReal 0 v x := by
    rw [measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv_ne,
      ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Icc fun x _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg 0 v x
  have hpdf_lb : ∀ x ∈ Set.Icc (1 / 100 : ℝ) (1 / 10),
      (5 / 3 : ℝ) ≤ ProbabilityTheory.gaussianPDFReal 0 v x := by
    intro x ⟨hx1, hx2⟩
    rw [ProbabilityTheory.gaussianPDFReal]
    have h2pv : (2 : ℝ) * Real.pi * v = Real.pi / 100 := by
      rw [hv_coe]
      ring
    have hsqrt_lt : Real.sqrt (2 * Real.pi * v) < 1 / 5 := by
      rw [h2pv, show (Real.pi / 100 : ℝ) = Real.pi * (1 / 10) ^ 2 by ring,
        Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq (by norm_num)]
      have hpi_sqrt : Real.sqrt Real.pi < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
        exact Real.pi_lt_four
      linarith
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * v) := by
      rw [Real.sqrt_pos, hv_coe]
      have := Real.pi_pos
      positivity
    have hinv_gt : (5 : ℝ) < (Real.sqrt (2 * Real.pi * v))⁻¹ := by
      rw [show (5 : ℝ) = (1 / 5 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (by norm_num) hsqrt_pos).mpr hsqrt_lt
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(x - 0) ^ 2 / (2 * v)) := by
      have harg : -1 ≤ -(x - 0) ^ 2 / (2 * v) := by
        rw [hv_coe, sub_zero, show -x ^ 2 / (2 * (1 / 200 : ℝ)) = -100 * x ^ 2 by ring]
        have hxsq : x ^ 2 ≤ 1 / 100 := by nlinarith
        linarith
      have hexp_inv : (1 / 3 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr Real.exp_one_lt_three
      exact hexp_inv.le.trans (Real.exp_le_exp.mpr harg)
    nlinarith [Real.exp_pos (-(x - 0) ^ 2 / (2 * v))]
  have hint_lb : (5 / 3 : ℝ) * volume.real (Set.Icc (1 / 100 : ℝ) (1 / 10)) ≤
      ∫ x in Set.Icc (1 / 100 : ℝ) (1 / 10), ProbabilityTheory.gaussianPDFReal 0 v x :=
    setIntegral_ge_of_const_le_real measurableSet_Icc (by simp [Real.volume_Icc])
      hpdf_lb (ProbabilityTheory.integrable_gaussianPDFReal 0 v).integrableOn
  have hvol : volume.real (Set.Icc (1 / 100 : ℝ) (1 / 10)) = 9 / 100 := by
    rw [Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  rw [hvol] at hint_lb
  have hfinal : ϱ < (5 / 3 : ℝ) * (9 / 100) := by
    dsimp [ϱ]
    norm_num
  calc
    ϱ < (5 / 3 : ℝ) * (9 / 100) := hfinal
    _ ≤ ∫ x in Set.Icc (1 / 100 : ℝ) (1 / 10), ProbabilityTheory.gaussianPDFReal 0 v x := hint_lb
    _ = (ProbabilityTheory.gaussianReal 0 v).real (Set.Icc (1 / 100 : ℝ) (1 / 10)) := hgauss_eq.symm
    _ = μ.real S := hμ_S.symm
    _ ≤ μ.real {ω : ℝ × ℝ | I_th ≤ p * ‖c_hat + (⟨ω.1, ω.2⟩ : ℂ)‖ ^ 2} := hμ_mono

private lemma gaussianReal_zero_real_Ici_zero {v : ℝ≥0} (hv : v ≠ 0) :
    (ProbabilityTheory.gaussianReal 0 v).real (Set.Ici 0) = 1 / 2 := by
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v
  have hneg_map :
      (ProbabilityTheory.gaussianReal 0 v).map (fun x : ℝ ↦ -x) =
        ProbabilityTheory.gaussianReal 0 v := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v)
  have hsymm :
      (ProbabilityTheory.gaussianReal 0 v) (Set.Ici 0) =
        (ProbabilityTheory.gaussianReal 0 v) (Set.Iic 0) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by
      ext x
      simp
    rw [← hneg_map, Measure.map_apply (by fun_prop) measurableSet_Ici, hpre]
    simp [hneg_map]
  have hnull : (ProbabilityTheory.gaussianReal 0 v) {0} = 0 := by
    have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) hv
    exact measure_singleton 0
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ := by
    ext x
    simp
  have hinter : Set.Iic (0 : ℝ) ∩ Set.Ici 0 = ({0} : Set ℝ) := by
    ext x
    simp [le_antisymm_iff]
  have hsum_enn :
      (ProbabilityTheory.gaussianReal 0 v) (Set.Iic 0) +
          (ProbabilityTheory.gaussianReal 0 v) (Set.Ici 0) = 1 := by
    rw [← measure_union_add_inter (s := Set.Iic 0) (t := Set.Ici 0) measurableSet_Ici,
      hunion, hinter, measure_univ, hnull, add_zero]
  have hsum :
      (ProbabilityTheory.gaussianReal 0 v).real (Set.Iic 0) +
          (ProbabilityTheory.gaussianReal 0 v).real (Set.Ici 0) = 1 := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum_enn,
      ENNReal.toReal_one]
  have hsymm_real :
      (ProbabilityTheory.gaussianReal 0 v).real (Set.Ici 0) =
        (ProbabilityTheory.gaussianReal 0 v).real (Set.Iic 0) := by
    simp only [measureReal_def, hsymm]
  linarith

/-- Unconditional complex-Gaussian counterexample matching the joint MMSE distribution
`c_breve ~ CN(0, 1 - ε_sq)` and `Δc ~ CN(0, ε_sq)` independent (`IEEEtran.tex:344–349`):
even when `p` is chosen adaptively as `allowablePower P_max I_th ε_sq ϱ (‖c_breve‖^2)`,
the unconditional outage probability `Pr{I_th ≤ p(c_breve) * ‖c_breve + Δc‖^2}` strictly
exceeds `ϱ`. -/
theorem outage_complex_gaussian_unconditional_counterexample :
    let ε_sq : ℝ := 1 / 10000
    let v₁ : ℝ≥0 := 9999 / 20000
    let v₂ : ℝ≥0 := 1 / 20000
    let μ₁ : Measure (ℝ × ℝ) :=
      (ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₁)
    let μ₂ : Measure (ℝ × ℝ) :=
      (ProbabilityTheory.gaussianReal 0 v₂).prod (ProbabilityTheory.gaussianReal 0 v₂)
    let μ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := μ₁.prod μ₂
    let ϱ : ℝ := 1 / 1000
    let I_th : ℝ := 1 / 4
    let P_max : ℝ := 1
    let c_breve : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun ω ↦ ⟨ω.1.1, ω.1.2⟩
    let Δc : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun ω ↦ ⟨ω.2.1, ω.2.2⟩
    let p : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
      fun ω ↦ allowablePower P_max I_th ε_sq ϱ (‖c_breve ω‖ ^ 2)
    (∀ ω, 0 < p ω ∧ p ω ≤ allowablePower P_max I_th ε_sq ϱ (‖c_breve ω‖ ^ 2)) ∧
      ϱ < μ.real {ω | I_th ≤ p ω * ‖c_breve ω + Δc ω‖ ^ 2} := by
  intro ε_sq v₁ v₂ μ₁ μ₂ μ ϱ I_th P_max c_breve Δc p
  have hlog_pos : 0 < -Real.log ϱ :=
    neg_pos.mpr (Real.log_neg (by dsimp [ϱ]; norm_num) (by dsimp [ϱ]; norm_num))
  have hlog_lt : -Real.log ϱ < 10 := by
    have h1000 : -Real.log ϱ = Real.log 1000 := by
      dsimp [ϱ]; rw [one_div, Real.log_inv, neg_neg]
    rw [h1000, Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hexp10 : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hexp10
    have h1000_lt : (1000 : ℝ) < (2 : ℝ) ^ 10 := by norm_num
    have hexp_eq : Real.exp ((10 : ℕ) * (1 : ℝ)) = Real.exp 10 := by norm_num
    rw [hexp_eq] at hexp10
    exact h1000_lt.trans hexp10
  have heps_log_pos : 0 < -(ε_sq * Real.log ϱ) := by
    have hε0 : 0 < ε_sq := by dsimp [ε_sq]; norm_num
    nlinarith
  have heps_log_lt : -(ε_sq * Real.log ϱ) < 1 / 1000 := by
    dsimp [ε_sq]
    linarith
  refine ⟨fun ω ↦ ⟨?_, le_rfl⟩, ?_⟩
  · dsimp [p]
    rw [allowablePower_apply]
    have hden : 0 < ‖c_breve ω‖ ^ 2 - ε_sq * Real.log ϱ := by
      linarith [sq_nonneg ‖c_breve ω‖]
    have hdiv : 0 < I_th / (‖c_breve ω‖ ^ 2 - ε_sq * Real.log ϱ) :=
      div_pos (by dsimp [I_th]; norm_num) hden
    exact lt_min (by dsimp [P_max]; norm_num) hdiv
  let A₁ : Set ℝ := Set.Icc (1 / 2 : ℝ) (9 / 10)
  let A₂ : Set ℝ := Set.Ici (0 : ℝ)
  let B₁ : Set ℝ := Set.Icc (1 / 1000 : ℝ) (1 / 100)
  let B₂ : Set ℝ := Set.Ici (0 : ℝ)
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)
  have hsub : S ⊆ {ω | I_th ≤ p ω * ‖c_breve ω + Δc ω‖ ^ 2} := by
    rintro ⟨⟨u₁, u₂⟩, ⟨x₁, x₂⟩⟩ ⟨⟨hu₁, hu₂⟩, ⟨hx₁, hx₂⟩⟩
    have hu₁_ge : (1 / 2 : ℝ) ≤ u₁ := hu₁.1
    have hu₂_ge : (0 : ℝ) ≤ u₂ := hu₂
    have hx₁_ge : (1 / 1000 : ℝ) ≤ x₁ := hx₁.1
    have hx₂_ge : (0 : ℝ) ≤ x₂ := hx₂
    have hc_sq : (1 / 4 : ℝ) ≤ ‖c_breve ((u₁, u₂), (x₁, x₂))‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [c_breve]
      nlinarith [sq_nonneg u₂]
    have hden_pos : 0 < ‖c_breve ((u₁, u₂), (x₁, x₂))‖ ^ 2 - ε_sq * Real.log ϱ := by
      linarith
    have hp_eq :
        p ((u₁, u₂), (x₁, x₂)) =
          I_th / (‖c_breve ((u₁, u₂), (x₁, x₂))‖ ^ 2 - ε_sq * Real.log ϱ) := by
      dsimp [p]
      rw [allowablePower_apply]
      apply min_eq_right
      rw [div_le_one hden_pos]
      dsimp [I_th, P_max]
      linarith
    have hsum_sq :
        ‖c_breve ((u₁, u₂), (x₁, x₂))‖ ^ 2 + 1 / 1000 ≤
          ‖c_breve ((u₁, u₂), (x₁, x₂)) + Δc ((u₁, u₂), (x₁, x₂))‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      dsimp [c_breve, Δc]
      nlinarith [sq_nonneg x₁, sq_nonneg x₂]
    have hge :
        ‖c_breve ((u₁, u₂), (x₁, x₂))‖ ^ 2 - ε_sq * Real.log ϱ ≤
          ‖c_breve ((u₁, u₂), (x₁, x₂)) + Δc ((u₁, u₂), (x₁, x₂))‖ ^ 2 := by
      calc
        ‖c_breve ((u₁, u₂), (x₁, x₂))‖ ^ 2 - ε_sq * Real.log ϱ
            = ‖c_breve ((u₁, u₂), (x₁, x₂))‖ ^ 2 + -(ε_sq * Real.log ϱ) := sub_eq_add_neg _ _
        _ ≤ ‖c_breve ((u₁, u₂), (x₁, x₂))‖ ^ 2 + 1 / 1000 := by linarith [heps_log_lt]
        _ ≤ ‖c_breve ((u₁, u₂), (x₁, x₂)) + Δc ((u₁, u₂), (x₁, x₂))‖ ^ 2 := hsum_sq
    dsimp [Set.mem_ofPred_eq]
    rw [hp_eq, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    dsimp [I_th]
    nlinarith
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v₁) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v₁
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v₂) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v₂
  have : IsProbabilityMeasure μ₁ := inferInstance
  have : IsProbabilityMeasure μ₂ := inferInstance
  have : IsProbabilityMeasure μ := inferInstance
  have hμ_mono : μ.real S ≤ μ.real {ω | I_th ≤ p ω * ‖c_breve ω + Δc ω‖ ^ 2} :=
    measureReal_mono hsub
  have hμ_S :
      μ.real S =
        (ProbabilityTheory.gaussianReal 0 v₁).real A₁ *
          (ProbabilityTheory.gaussianReal 0 v₁).real A₂ *
          ((ProbabilityTheory.gaussianReal 0 v₂).real B₁ *
            (ProbabilityTheory.gaussianReal 0 v₂).real B₂) := by
    dsimp [S, μ, μ₁, μ₂]
    simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  have hv₁_ne : v₁ ≠ 0 := by dsimp [v₁]; norm_num
  have hv₂_ne : v₂ ≠ 0 := by dsimp [v₂]; norm_num
  have hv₁_coe : (v₁ : ℝ) = 9999 / 20000 := rfl
  have hv₂_coe : (v₂ : ℝ) = 1 / 20000 := rfl
  have hA₁_lb : (1 / 15 : ℝ) ≤ (ProbabilityTheory.gaussianReal 0 v₁).real A₁ := by
    rw [measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv₁_ne,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        ProbabilityTheory.gaussianPDFReal_nonneg 0 v₁ x)]
    have hpdf : ∀ x ∈ A₁, (1 / 6 : ℝ) ≤ ProbabilityTheory.gaussianPDFReal 0 v₁ x := by
      intro x hx
      rw [ProbabilityTheory.gaussianPDFReal]
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * v₁) := by
        rw [Real.sqrt_pos, hv₁_coe]
        have := Real.pi_pos
        positivity
      have hsqrt_lt : Real.sqrt (2 * Real.pi * v₁) < 2 := by
        rw [Real.sqrt_lt' (by norm_num), hv₁_coe]
        linarith [Real.pi_lt_four]
      have hinv_gt : (1 / 2 : ℝ) < (Real.sqrt (2 * Real.pi * v₁))⁻¹ := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
        exact (inv_lt_inv₀ (by norm_num) hsqrt_pos).mpr hsqrt_lt
      have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(x - 0) ^ 2 / (2 * v₁)) := by
        have hx_le : x ≤ 9 / 10 := hx.2
        have hx_ge : 0 ≤ x := by linarith [hx.1]
        have harg : -1 ≤ -(x - 0) ^ 2 / (2 * v₁) := by
          rw [hv₁_coe, sub_zero,
            show -x ^ 2 / (2 * (9999 / 20000 : ℝ)) = -(10000 / 9999) * x ^ 2 by ring]
          have hxsq : x ^ 2 ≤ 81 / 100 := by nlinarith
          nlinarith
        have hexp_inv : (1 / 3 : ℝ) < Real.exp (-1) := by
          rw [Real.exp_neg, one_div]
          exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr Real.exp_one_lt_three
        exact hexp_inv.le.trans (Real.exp_le_exp.mpr harg)
      nlinarith [Real.exp_pos (-(x - 0) ^ 2 / (2 * v₁))]
    have hint := setIntegral_ge_of_const_le_real measurableSet_Icc (by simp [Real.volume_Icc])
      hpdf (ProbabilityTheory.integrable_gaussianPDFReal 0 v₁).integrableOn
    have hvol : volume.real A₁ = 2 / 5 := by
      dsimp [A₁]; rw [Real.volume_real_Icc_of_le (by norm_num)]; norm_num
    rw [hvol] at hint
    linarith
  have hA₂_eq : (ProbabilityTheory.gaussianReal 0 v₁).real A₂ = 1 / 2 :=
    gaussianReal_zero_real_Ici_zero hv₁_ne
  have hB₁_lb : (3 / 20 : ℝ) ≤ (ProbabilityTheory.gaussianReal 0 v₂).real B₁ := by
    rw [measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv₂_ne,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        ProbabilityTheory.gaussianPDFReal_nonneg 0 v₂ x)]
    have hpdf : ∀ x ∈ B₁, (50 / 3 : ℝ) ≤ ProbabilityTheory.gaussianPDFReal 0 v₂ x := by
      intro x hx
      rw [ProbabilityTheory.gaussianPDFReal]
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * v₂) := by
        rw [Real.sqrt_pos, hv₂_coe]
        have := Real.pi_pos
        positivity
      have hsqrt_lt : Real.sqrt (2 * Real.pi * v₂) < 1 / 50 := by
        rw [Real.sqrt_lt' (by norm_num), hv₂_coe]
        linarith [Real.pi_lt_four]
      have hinv_gt : (50 : ℝ) < (Real.sqrt (2 * Real.pi * v₂))⁻¹ := by
        rw [show (50 : ℝ) = (1 / 50 : ℝ)⁻¹ by norm_num]
        exact (inv_lt_inv₀ (by norm_num) hsqrt_pos).mpr hsqrt_lt
      have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(x - 0) ^ 2 / (2 * v₂)) := by
        have hx_le : x ≤ 1 / 100 := hx.2
        have hx_ge : 0 ≤ x := by linarith [hx.1]
        have harg : -1 ≤ -(x - 0) ^ 2 / (2 * v₂) := by
          rw [hv₂_coe, sub_zero,
            show -x ^ 2 / (2 * (1 / 20000 : ℝ)) = -10000 * x ^ 2 by ring]
          have hxsq : x ^ 2 ≤ 1 / 10000 := by nlinarith
          linarith
        have hexp_inv : (1 / 3 : ℝ) < Real.exp (-1) := by
          rw [Real.exp_neg, one_div]
          exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr Real.exp_one_lt_three
        exact hexp_inv.le.trans (Real.exp_le_exp.mpr harg)
      nlinarith [Real.exp_pos (-(x - 0) ^ 2 / (2 * v₂))]
    have hint := setIntegral_ge_of_const_le_real measurableSet_Icc (by simp [Real.volume_Icc])
      hpdf (ProbabilityTheory.integrable_gaussianPDFReal 0 v₂).integrableOn
    have hvol : volume.real B₁ = 9 / 1000 := by
      dsimp [B₁]; rw [Real.volume_real_Icc_of_le (by norm_num)]; norm_num
    rw [hvol] at hint
    linarith
  have hB₂_eq : (ProbabilityTheory.gaussianReal 0 v₂).real B₂ = 1 / 2 :=
    gaussianReal_zero_real_Ici_zero hv₂_ne
  have hprod_lb : (1 / 400 : ℝ) ≤ μ.real S := by
    rw [hμ_S, hA₂_eq, hB₂_eq]
    nlinarith
  have hϱ_lt : ϱ < 1 / 400 := by
    dsimp [ϱ]; norm_num
  exact hϱ_lt.trans_le (hprod_lb.trans hμ_mono)

end ComplexGaussianCounterexample

/-! ### 5. Repaired Sufficiency Under the Genuine Complex-Gaussian MMSE Model -/

section ComplexGaussianSufficiency

/-- Upper tail probability of `‖Δc‖^2 = ω.1^2 + ω.2^2` for a zero-mean circularly symmetric
complex Gaussian `Δc ~ CN(0, ε_sq)` modeled as `(gaussianReal 0 (ε_sq / 2)).prod ...`. -/
theorem complexGaussian_norm_sq_tail {ε_sq r : ℝ} (hε : 0 < ε_sq) (hr : 0 ≤ r) :
    let v : ℝ≥0 := ⟨ε_sq / 2, by positivity⟩
    let μ : Measure (ℝ × ℝ) :=
      (ProbabilityTheory.gaussianReal 0 v).prod (ProbabilityTheory.gaussianReal 0 v)
    μ.real {ω : ℝ × ℝ | r ≤ ω.1 ^ 2 + ω.2 ^ 2} = Real.exp (-(ε_sq⁻¹ * r)) := by
  intro v μ
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp (ne_of_gt (by change 0 < ε_sq / 2; positivity))
  have hv_coe : (v : ℝ) = ε_sq / 2 := rfl
  have h2v : (2 : ℝ) * (v : ℝ) = ε_sq := by rw [hv_coe]; ring
  have hμ_eq :
      μ = (volume : Measure (ℝ × ℝ)).withDensity
        (fun z : ℝ × ℝ ↦ ProbabilityTheory.gaussianPDF 0 v z.1 *
          ProbabilityTheory.gaussianPDF 0 v z.2) := by
    dsimp [μ]
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv_ne,
      MeasureTheory.prod_withDensity (ProbabilityTheory.measurable_gaussianPDF 0 v)
        (ProbabilityTheory.measurable_gaussianPDF 0 v)]
    rfl
  let S : Set (ℝ × ℝ) := {ω : ℝ × ℝ | r ≤ ω.1 ^ 2 + ω.2 ^ 2}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)).measurable
  have hμ_S :
      μ S = ∫⁻ z : ℝ × ℝ, S.indicator (fun z ↦
        ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 v z.1 *
          ProbabilityTheory.gaussianPDFReal 0 v z.2)) z := by
    rw [hμ_eq, withDensity_apply _ hS_meas, ← lintegral_indicator hS_meas]
    congr 1
    ext z
    by_cases hz : z ∈ S
    · simp only [Set.indicator_of_mem hz, ProbabilityTheory.gaussianPDF,
        ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg 0 v z.1)]
    · simp [Set.indicator_of_notMem hz]
  rw [measureReal_def, hμ_S, ← lintegral_comp_polarCoord_symm]
  have hpolar_eq :
      ∫⁻ (p : ℝ × ℝ) in polarCoord.target,
        ENNReal.ofReal p.1 • S.indicator (fun z ↦
          ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 v z.1 *
            ProbabilityTheory.gaussianPDFReal 0 v z.2)) (polarCoord.symm p) =
      ∫⁻ (p : ℝ × ℝ) in polarCoord.target,
        (Set.Ici (Real.sqrt r)).indicator (fun ρ ↦
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((ρ / v) * Real.exp (-(ρ ^ 2) / (2 * v))))) p.1 := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      simp only [polarCoord_symm_apply]
      calc
        (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hmem : polarCoord.symm p ∈ S ↔ p.1 ∈ Set.Ici (Real.sqrt r) := by
      change r ≤ (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 ↔ Real.sqrt r ≤ p.1
      rw [hnorm, Real.sqrt_le_iff]
      exact ⟨fun h ↦ ⟨hp1.le, h⟩, fun h ↦ h.2⟩
    by_cases hmem_p : p.1 ∈ Set.Ici (Real.sqrt r)
    · have hmem_s : polarCoord.symm p ∈ S := hmem.mpr hmem_p
      dsimp only
      rw [Set.indicator_of_mem hmem_s, Set.indicator_of_mem hmem_p, smul_eq_mul,
        ← ENNReal.ofReal_mul hp1.le]
      congr 1
      rw [ProbabilityTheory.gaussianPDFReal, ProbabilityTheory.gaussianPDFReal]
      have hsqrt_sq : Real.sqrt (2 * Real.pi * v) * Real.sqrt (2 * Real.pi * v) =
          2 * Real.pi * v := by
        rw [Real.mul_self_sqrt]
        have := Real.pi_pos
        positivity
      have hexp :
          Real.exp (-((polarCoord.symm p).1 - 0) ^ 2 / (2 * v)) *
              Real.exp (-((polarCoord.symm p).2 - 0) ^ 2 / (2 * v)) =
            Real.exp (-(p.1 ^ 2) / (2 * v)) := by
        rw [← Real.exp_add]
        congr 1
        simp only [sub_zero]
        calc
          -(polarCoord.symm p).1 ^ 2 / (2 * v) + -(polarCoord.symm p).2 ^ 2 / (2 * v)
              = -((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) / (2 * v) := by ring
          _ = -(p.1 ^ 2) / (2 * v) := by rw [hnorm]
      calc
        p.1 * ((Real.sqrt (2 * Real.pi * v))⁻¹ *
            Real.exp (-((polarCoord.symm p).1 - 0) ^ 2 / (2 * v)) *
            ((Real.sqrt (2 * Real.pi * v))⁻¹ *
              Real.exp (-((polarCoord.symm p).2 - 0) ^ 2 / (2 * v))))
            = p.1 * ((Real.sqrt (2 * Real.pi * v) * Real.sqrt (2 * Real.pi * v))⁻¹ *
                (Real.exp (-((polarCoord.symm p).1 - 0) ^ 2 / (2 * v)) *
                  Real.exp (-((polarCoord.symm p).2 - 0) ^ 2 / (2 * v)))) := by ring
        _ = p.1 * ((2 * Real.pi * v)⁻¹ * Real.exp (-(p.1 ^ 2) / (2 * v))) := by
              rw [hsqrt_sq, hexp]
        _ = (2 * Real.pi)⁻¹ * ((p.1 / v) * Real.exp (-(p.1 ^ 2) / (2 * v))) := by
              have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
              have hv_pos : (0 : ℝ) < v := by rw [hv_coe]; linarith
              field_simp [hpi_ne, hv_pos.ne']
    · have hmem_ns : polarCoord.symm p ∉ S := fun h ↦ hmem_p (hmem.mp h)
      dsimp only
      rw [Set.indicator_of_notMem hmem_ns, Set.indicator_of_notMem hmem_p, smul_zero]
  rw [hpolar_eq]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  let F : ℝ → ℝ≥0∞ := (Set.Ici (Real.sqrt r)).indicator fun ρ ↦
    ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((ρ / v) * Real.exp (-(ρ ^ 2) / (2 * v))))
  have hF_meas : Measurable F := Measurable.indicator (by fun_prop) measurableSet_Ici
  have hprod_split :
      ∫⁻ (p : ℝ × ℝ) in polarCoord.target, F p.1 =
        ENNReal.ofReal (2 * Real.pi) * ∫⁻ ρ in Set.Ioi (0 : ℝ), F ρ := by
    rw [htarget, Measure.volume_eq_prod,
      setLIntegral_prod (fun p : ℝ × ℝ ↦ F p.1) (hF_meas.comp measurable_fst).aemeasurable]
    simp only [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
    rw [lintegral_mul_const _ hF_meas, mul_comm]
  change (∫⁻ (p : ℝ × ℝ) in polarCoord.target, F p.1).toReal = Real.exp (-(ε_sq⁻¹ * r))
  rw [hprod_split]
  have hcancel :
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ ρ in Set.Ioi (0 : ℝ), F ρ =
        ∫⁻ ρ in Set.Ioi (0 : ℝ),
          (Set.Ici (Real.sqrt r)).indicator (fun ρ ↦
            ENNReal.ofReal ((ρ / v) * Real.exp (-(ρ ^ 2) / (2 * v)))) ρ := by
    rw [← lintegral_const_mul _ hF_meas]
    congr 1
    ext ρ
    by_cases hρ : ρ ∈ Set.Ici (Real.sqrt r)
    · dsimp [F]
      simp only [Set.indicator_of_mem hρ,
        ← ENNReal.ofReal_mul (by linarith [Real.pi_pos] : 0 ≤ 2 * Real.pi)]
      congr 1
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi_ne]
    · dsimp [F]
      simp [Set.indicator_of_notMem hρ]
  rw [hcancel, setLIntegral_indicator measurableSet_Ici]
  have hI_ae :
      (Set.Ici (Real.sqrt r) ∩ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Ioi (Real.sqrt r) := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [Real.sqrt_zero, Set.inter_eq_right.mpr Set.Ioi_subset_Ici_self]
    · have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
      have hinter : Set.Ici (Real.sqrt r) ∩ Set.Ioi (0 : ℝ) = Set.Ici (Real.sqrt r) :=
        Set.inter_eq_left.mpr (fun x hx ↦ hsq_pos.trans_le hx)
      rw [hinter]
      exact Ioi_ae_eq_Ici.symm
  rw [setLIntegral_congr hI_ae]
  let g : ℝ → ℝ := fun ρ ↦ -Real.exp (-(ρ ^ 2) / (2 * v))
  let g' : ℝ → ℝ := fun ρ ↦ (ρ / v) * Real.exp (-(ρ ^ 2) / (2 * v))
  have hderiv : ∀ ρ ∈ Set.Ici (Real.sqrt r), HasDerivAt g (g' ρ) ρ := by
    intro ρ _
    have hinner : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / (2 * v)) (-(2 * ρ) / (2 * v)) ρ :=
      ((hasDerivAt_pow 2 ρ).neg.div_const (2 * v)).congr_deriv (by ring)
    have hexp := (hinner.exp).neg
    refine hexp.congr_deriv ?_
    have hv_pos : (0 : ℝ) < v := by rw [hv_coe]; linarith
    dsimp [g']
    field_simp [hv_pos.ne']
  have hg'_nonneg : ∀ ρ ∈ Set.Ioi (Real.sqrt r), 0 ≤ g' ρ := by
    intro ρ hρ
    have hρ0 : 0 ≤ ρ := (Real.sqrt_nonneg r).trans hρ.le
    have hv_pos : (0 : ℝ) < v := by rw [hv_coe]; linarith
    dsimp [g']
    positivity
  have htend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun ρ : ℝ ↦ -(ρ ^ 2) / (2 * v)) Filter.atTop Filter.atBot := by
      have hsq : Filter.Tendsto (fun ρ : ℝ ↦ ρ ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num)
      have hdiv : Filter.Tendsto (fun ρ : ℝ ↦ ρ ^ 2 / (2 * v)) Filter.atTop Filter.atTop :=
        hsq.atTop_div_const (by rw [hv_coe]; linarith)
      simpa only [neg_div, Function.comp_def] using Filter.tendsto_neg_atTop_atBot.comp hdiv
    simpa [g] using (Real.tendsto_exp_atBot.comp hlim).neg
  have hint_eq : ∫ ρ in Set.Ioi (Real.sqrt r), g' ρ = Real.exp (-r / (2 * v)) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nonneg htend]
    dsimp [g]
    rw [zero_sub, neg_neg, Real.sq_sqrt hr]
  have hint_on : IntegrableOn g' (Set.Ioi (Real.sqrt r)) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nonneg htend
  have hnonneg_ae : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioi (Real.sqrt r))] g' :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun ρ hρ ↦ hg'_nonneg ρ hρ
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnonneg_ae, hint_eq,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, h2v]
  congr 1
  ring

/-- Tightened allowable transmit power bound under the genuine complex-Gaussian MMSE model
`c = c_hat + Δc`: `min P_max (I_th / ((1 + δ) * z_hat - (1 + δ⁻¹) * ε_sq * log ϱ))` for any
parameter `δ > 0`. -/
def allowablePowerComplexGaussian (P_max I_th ε_sq ϱ δ z_hat : ℝ) : ℝ :=
  min P_max (I_th / ((1 + δ) * z_hat - (1 + δ⁻¹) * ε_sq * Real.log ϱ))

/-- Defining formula for `allowablePowerComplexGaussian`. -/
theorem allowablePowerComplexGaussian_def (P_max I_th ε_sq ϱ δ z_hat : ℝ) :
    allowablePowerComplexGaussian P_max I_th ε_sq ϱ δ z_hat =
      min P_max (I_th / ((1 + δ) * z_hat - (1 + δ⁻¹) * ε_sq * Real.log ϱ)) := by rfl

/-- Evaluation lemma for `allowablePowerComplexGaussian`. -/
@[simp, grind =]
theorem allowablePowerComplexGaussian_apply (P_max I_th ε_sq ϱ δ z_hat : ℝ) :
    allowablePowerComplexGaussian P_max I_th ε_sq ϱ δ z_hat =
      min P_max (I_th / ((1 + δ) * z_hat - (1 + δ⁻¹) * ε_sq * Real.log ϱ)) := by rfl

/-- Under the genuine complex-Gaussian MMSE model `c = c_hat + Δc` with `Δc ~ CN(0, ε_sq)`,
for any `δ > 0`, any transmit power `0 ≤ p ≤ allowablePowerComplexGaussian P_max I_th ε_sq ϱ δ
(‖c_hat‖^2)` strictly enforces the outage constraint `Pr{I_th ≤ p * ‖c_hat + Δc‖^2} ≤ ϱ`. -/
theorem outage_complex_gaussian_sufficient {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Δc : Ω → ℂ) (c_hat : ℂ) {ε_sq ϱ I_th P_max δ p : ℝ}
    (hε : 0 < ε_sq) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1) (hIth : 0 < I_th) (hδ : 0 < δ)
    (hmap : Measure.map (fun ω ↦ ((Δc ω).re, (Δc ω).im)) μ =
      (ProbabilityTheory.gaussianReal 0 ⟨ε_sq / 2, by positivity⟩).prod
        (ProbabilityTheory.gaussianReal 0 ⟨ε_sq / 2, by positivity⟩))
    (hp0 : 0 ≤ p)
    (hp_le : p ≤ allowablePowerComplexGaussian P_max I_th ε_sq ϱ δ (‖c_hat‖ ^ 2)) :
    μ.real {ω | I_th ≤ p * ‖c_hat + Δc ω‖ ^ 2} ≤ ϱ := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · have hemp : {ω | I_th ≤ 0 * ‖c_hat + Δc ω‖ ^ 2} = ∅ := by
      ext ω
      simp [not_le.mpr hIth]
    rw [hemp, measureReal_empty]
    exact hϱ0.le
  · have hlog_neg : Real.log ϱ < 0 := Real.log_neg hϱ0 hϱ1
    have h1δ_pos : 0 < 1 + δ⁻¹ := by positivity
    have hden_pos : 0 < (1 + δ) * ‖c_hat‖ ^ 2 - (1 + δ⁻¹) * ε_sq * Real.log ϱ := by
      have h1 : 0 ≤ (1 + δ) * ‖c_hat‖ ^ 2 := by positivity
      have h2 : 0 < -((1 + δ⁻¹) * ε_sq * Real.log ϱ) :=
        neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos h1δ_pos hε) hlog_neg)
      linarith
    have hp_allow : p ≤ I_th / ((1 + δ) * ‖c_hat‖ ^ 2 - (1 + δ⁻¹) * ε_sq * Real.log ϱ) := by
      rw [allowablePowerComplexGaussian_apply] at hp_le
      exact hp_le.trans (min_le_right _ _)
    have hmul_le : p * ((1 + δ) * ‖c_hat‖ ^ 2 - (1 + δ⁻¹) * ε_sq * Real.log ϱ) ≤ I_th :=
      (le_div_iff₀ hden_pos).mp hp_allow
    have hdiv_ge : (1 + δ) * ‖c_hat‖ ^ 2 - (1 + δ⁻¹) * ε_sq * Real.log ϱ ≤ I_th / p :=
      (le_div_iff₀' hp_pos).mpr hmul_le
    let thresh : ℝ := -(ε_sq * Real.log ϱ)
    have hthresh_nonneg : 0 ≤ thresh := by
      dsimp [thresh]
      exact (neg_pos.mpr (mul_neg_of_pos_of_neg hε hlog_neg)).le
    have hsub :
        {ω | I_th ≤ p * ‖c_hat + Δc ω‖ ^ 2} ⊆
          (fun ω ↦ ((Δc ω).re, (Δc ω).im)) ⁻¹' {z : ℝ × ℝ | thresh ≤ z.1 ^ 2 + z.2 ^ 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
      have hI_le : I_th / p ≤ ‖c_hat + Δc ω‖ ^ 2 := (div_le_iff₀' hp_pos).mpr hω
      have htri : ‖c_hat + Δc ω‖ ^ 2 ≤ (‖c_hat‖ + ‖Δc ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le c_hat (Δc ω)) 2
      have hyoung :
          (‖c_hat‖ + ‖Δc ω‖) ^ 2 ≤
            (1 + δ) * ‖c_hat‖ ^ 2 + (1 + δ⁻¹) * ‖Δc ω‖ ^ 2 := by
        have hsq : 0 ≤ (δ * ‖c_hat‖ - ‖Δc ω‖) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
        have hid :
            (1 + δ) * ‖c_hat‖ ^ 2 + (1 + δ⁻¹) * ‖Δc ω‖ ^ 2 - (‖c_hat‖ + ‖Δc ω‖) ^ 2 =
              (δ * ‖c_hat‖ - ‖Δc ω‖) ^ 2 / δ := by
          field_simp [hδ.ne']
          ring
        linarith
      have hnorm_sq : (Δc ω).re ^ 2 + (Δc ω).im ^ 2 = ‖Δc ω‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hnorm_sq]
      have hineq : (1 + δ⁻¹) * thresh ≤ (1 + δ⁻¹) * ‖Δc ω‖ ^ 2 := by
        dsimp [thresh]
        linarith
      exact le_of_mul_le_mul_left hineq h1δ_pos
    have hae : AEMeasurable (fun ω ↦ ((Δc ω).re, (Δc ω).im)) μ := by
      by_contra hnot
      by_cases hμ0 : μ = 0
      · have h0 : Measure.map (fun ω ↦ ((Δc ω).re, (Δc ω).im)) μ = 0 := by simp [hμ0]
        rw [hmap] at h0
        have := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨ε_sq / 2, by positivity⟩
        have huniv :
            ((ProbabilityTheory.gaussianReal 0 ⟨ε_sq / 2, by positivity⟩).prod
              (ProbabilityTheory.gaussianReal 0 ⟨ε_sq / 2, by positivity⟩)) Set.univ = 1 :=
          measure_univ
        rw [h0] at huniv
        simp at huniv
      · have hdir := Measure.map_of_not_aemeasurable_of_ne_zero hnot hμ0
        rw [hmap] at hdir
        let pt : ℝ × ℝ := Classical.ofNonempty
        have hval := congrArg (fun ν : Measure (ℝ × ℝ) ↦ ν {pt}) hdir
        have hzero :
            ((ProbabilityTheory.gaussianReal 0 ⟨ε_sq / 2, by positivity⟩).prod
              (ProbabilityTheory.gaussianReal 0 ⟨ε_sq / 2, by positivity⟩)) {pt} = 0 := by
          have hv_ne : (⟨ε_sq / 2, by positivity⟩ : ℝ≥0) ≠ 0 :=
            NNReal.coe_ne_zero.mp (ne_of_gt (by change 0 < ε_sq / 2; positivity))
          have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) hv_ne
          have : IsProbabilityMeasure
              (ProbabilityTheory.gaussianReal 0 ⟨ε_sq / 2, by positivity⟩) :=
            ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨ε_sq / 2, by positivity⟩
          rw [show ({pt} : Set (ℝ × ℝ)) = ({pt.1} ×ˢ {pt.2}) by ext x; simp [Prod.ext_iff],
            Measure.prod_prod, measure_singleton, zero_mul]
        rw [hzero, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at hval
        exact zero_ne_one hval
    have : IsProbabilityMeasure μ := ⟨by
      rw [← Set.preimage_univ (f := fun ω ↦ ((Δc ω).re, (Δc ω).im)),
        ← Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, hmap]
      have := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨ε_sq / 2, by positivity⟩
      exact measure_univ⟩
    have hS_meas : MeasurableSet {z : ℝ × ℝ | thresh ≤ z.1 ^ 2 + z.2 ^ 2} :=
      measurableSet_le measurable_const
        ((continuous_fst.pow 2).add (continuous_snd.pow 2)).measurable
    calc
      μ.real {ω | I_th ≤ p * ‖c_hat + Δc ω‖ ^ 2}
          ≤ μ.real ((fun ω ↦ ((Δc ω).re, (Δc ω).im)) ⁻¹'
              {z : ℝ × ℝ | thresh ≤ z.1 ^ 2 + z.2 ^ 2}) := measureReal_mono hsub
      _ = ((ProbabilityTheory.gaussianReal 0 ⟨ε_sq / 2, by positivity⟩).prod
            (ProbabilityTheory.gaussianReal 0 ⟨ε_sq / 2, by positivity⟩)).real
            {z : ℝ × ℝ | thresh ≤ z.1 ^ 2 + z.2 ^ 2} := by
          rw [← map_measureReal_apply_of_aemeasurable hae hS_meas, hmap]
      _ = Real.exp (-(ε_sq⁻¹ * thresh)) := complexGaussian_norm_sq_tail hε hthresh_nonneg
      _ = ϱ := by
          dsimp [thresh]
          rw [show -(ε_sq⁻¹ * -(ε_sq * Real.log ϱ)) = Real.log ϱ by field_simp [hε.ne'],
            Real.exp_log hϱ0]

/-- Any solution to `IsFeasibleP1` with `P_tilde k = allowablePowerComplexGaussian P_max I_th
ε_sq ϱ δ (‖c_hat k‖^2)` satisfies the outage-constrained formulation `IsFeasibleP1Outage` under
the genuine complex-Gaussian MMSE model `c_k = c_hat_k + Δc_k`. -/
theorem isFeasibleP1_complexGaussian_implies_isFeasibleP1Outage {K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Δc : Fin K → Ω → ℂ) (c_hat : Fin K → ℂ)
    (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_max I_th ϱ ε_sq δ P_c r_star : ℝ)
    (η : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K))
    (hε : 0 < ε_sq) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1) (hIth : 0 < I_th) (hδ : 0 < δ)
    (hP_tilde :
      ∀ k, P_tilde k = allowablePowerComplexGaussian P_max I_th ε_sq ϱ δ (‖c_hat k‖ ^ 2))
    (hmap : ∀ k, Measure.map (fun ω ↦ ((Δc k ω).re, (Δc k ω).im)) μ =
      (ProbabilityTheory.gaussianReal 0 ⟨ε_sq / 2, by positivity⟩).prod
        (ProbabilityTheory.gaussianReal 0 ⟨ε_sq / 2, by positivity⟩))
    (hfeas : IsFeasibleP1 w H ρ₀ sigmaSq E P_tilde P_c r_star η q p π) :
    IsFeasibleP1Outage μ (fun k ω ↦ ‖c_hat k + Δc k ω‖ ^ 2)
      w H ρ₀ sigmaSq E P_max I_th ϱ P_c r_star η q p π := by
  rw [isFeasibleP1_def] at hfeas
  rw [isFeasibleP1Outage_def]
  rcases hfeas with ⟨hlife, hp, hqos, hsort⟩
  refine ⟨inferInstance, hlife, fun m ↦ ?_, hqos, hsort, fun m ↦ ?_⟩
  · refine ⟨(hp m).1, ?_⟩
    have hle := (hp m).2
    rw [hP_tilde (π m), allowablePowerComplexGaussian_apply] at hle
    exact hle.trans (min_le_left _ _)
  · have hle := (hp m).2
    rw [hP_tilde (π m)] at hle
    exact outage_complex_gaussian_sufficient μ (Δc (π m)) (c_hat (π m))
      hε hϱ0 hϱ1 hIth hδ (hmap (π m)) (hp m).1 hle

end ComplexGaussianSufficiency

/-! ### 6. Concrete Non-Vacuity Witness for `IsFeasibleP1Outage` -/

section NonVacuity

private def outageWitnessPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma outageWitnessPt_norm_sq (x₀ y₀ x₁ y₁ : ℝ) :
    ‖outageWitnessPt x₀ y₀ - outageWitnessPt x₁ y₁‖ ^ 2 = (x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [outageWitnessPt, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma witness_feasibleP1_fin2 :
    let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![outageWitnessPt 0 0, outageWitnessPt 1 0]
    let q : EuclideanSpace ℝ (Fin 2) := outageWitnessPt 0 0
    let E : Fin 2 → ℝ := ![10, 10]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let π : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    IsFeasibleP1 w 1 10 1 E (fun _ ↦ 1) (1 / 2) 1 1 q p π := by
  intro w q E p π
  have hsq0 : ‖q - w 0‖ ^ 2 = 0 := by
    dsimp [q, w]; rw [outageWitnessPt_norm_sq]; norm_num
  have hsq1 : ‖q - w 1‖ ^ 2 = 1 := by
    dsimp [q, w]; rw [outageWitnessPt_norm_sq]; norm_num
  rw [isFeasibleP1_def, isChannelSorted_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    simp [π, lifetime_apply, E, p]
    norm_num
  · rw [Fin.forall_fin_two]
    simp [π, p]
    norm_num
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · have hint : interferencePower w 1 10 q p π 0 = 5 / 2 := by
        rw [interferencePower_apply, Fin.sum_univ_two]
        simp [π, p, channelGain_apply, distSq_apply, hsq1]
        norm_num
      have hsinr : sinr w 1 10 1 q p π 0 = 10 / 7 := by
        rw [sinr_apply, hint]
        simp [π, p, channelGain_apply, distSq_apply, hsq0]
        norm_num
      rw [hsinr, Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
      norm_num
    · have hint : interferencePower w 1 10 q p π 1 = 0 := by
        rw [interferencePower_apply, Fin.sum_univ_two]
        simp
      have hsinr : sinr w 1 10 1 q p π 1 = 5 / 2 := by
        rw [sinr_apply, hint]
        simp [π, p, channelGain_apply, distSq_apply, hsq1]
        norm_num
      rw [hsinr, Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
      norm_num
  · rw [Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two]
    · refine ⟨fun _ ↦ le_rfl, fun _ ↦ ?_⟩
      simp [π, channelGain_apply, distSq_apply, hsq0, hsq1]
      norm_num
    · refine ⟨fun h ↦ False.elim (by simp at h), fun _ ↦ le_rfl⟩

/-- Non-vacuous intended-domain witness with two distinct ground devices (`w 0 ≠ w 1`), strictly
positive system parameters, `0 < ϱ < 1`, and a product exponential uncertainty law satisfying
`IsFeasibleP1Outage`. -/
theorem exists_intended_feasibleP1Outage_fin2 :
    ∃ (μ : Measure (ℝ × ℝ)) (Z : Fin 2 → (ℝ × ℝ) → ℝ)
      (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
      (E : Fin 2 → ℝ) (P_max I_th ϱ P_c r_star η : ℝ)
      (q : EuclideanSpace ℝ (Fin 2)) (p : Fin 2 → ℝ) (π : Equiv.Perm (Fin 2)),
      w 0 ≠ w 1 ∧ 0 < H ∧ 0 < ρ₀ ∧ 0 < sigmaSq ∧ (∀ k, 0 < E k) ∧ 0 < P_max ∧
      0 < I_th ∧ 0 < ϱ ∧ ϱ < 1 ∧ 0 < P_c ∧ 0 < r_star ∧ 0 < η ∧
      IsFeasibleP1Outage μ Z w H ρ₀ sigmaSq E P_max I_th ϱ P_c r_star η q p π := by
  have hexp_prob : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  let μ : Measure (ℝ × ℝ) :=
    (ProbabilityTheory.expMeasure (1 : ℝ)).prod (ProbabilityTheory.expMeasure (1 : ℝ))
  let ΔZ : Fin 2 → (ℝ × ℝ) → ℝ := ![Prod.fst, Prod.snd]
  let z_hat : Fin 2 → ℝ := ![0, 0]
  let Z : Fin 2 → (ℝ × ℝ) → ℝ := fun k ω ↦ z_hat k + ΔZ k ω
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![outageWitnessPt 0 0, outageWitnessPt 1 0]
  let q : EuclideanSpace ℝ (Fin 2) := outageWitnessPt 0 0
  let E : Fin 2 → ℝ := ![10, 10]
  let P_tilde : Fin 2 → ℝ := fun k ↦ allowablePower 1 100 1 (1 / 2) (z_hat k)
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let π : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
  refine ⟨μ, Z, w, 1, 10, 1, E, 1, 100, 1 / 2, 1 / 2, 1, 1, q, p, π,
    ?_, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro h
    have h0 : ‖w 0 - w 1‖ ^ 2 = (0 : ℝ) := by simp [h]
    have h1 : ‖w 0 - w 1‖ ^ 2 = (1 : ℝ) := by
      dsimp [w]
      rw [outageWitnessPt_norm_sq]
      norm_num
    linarith
  · rw [Fin.forall_fin_two]
    simp [E]
  have hP_tilde_one : ∀ k : Fin 2, P_tilde k = 1 := by
    have hz_eq : ∀ k : Fin 2, z_hat k = 0 := by
      rw [Fin.forall_fin_two]
      simp [z_hat]
    intro k
    rw [show P_tilde k = allowablePower 1 100 1 (1 / 2) (z_hat k) from rfl,
      hz_eq k, allowablePower_apply]
    have hlog2_pos : 0 < -Real.log (1 / 2 : ℝ) :=
      neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
    have hlog2_lt : -Real.log (1 / 2 : ℝ) < 1 := by
      rw [one_div, Real.log_inv, neg_neg, Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hdiv : (1 : ℝ) ≤ 100 / (0 - 1 * Real.log (1 / 2)) := by
      rw [one_le_div (by linarith)]
      linarith
    exact min_eq_left hdiv
  have hP1 : IsFeasibleP1 w 1 10 1 E P_tilde (1 / 2) 1 1 q p π := by
    simpa only [show P_tilde = (fun _ ↦ 1) from funext hP_tilde_one] using witness_feasibleP1_fin2
  have hmap : ∀ k : Fin 2,
      Measure.map (ΔZ k) μ = ProbabilityTheory.expMeasure ((1 : ℝ)⁻¹) := by
    rw [Fin.forall_fin_two, inv_one]
    exact ⟨Measure.fst_prod, Measure.snd_prod⟩
  have hz0 : ∀ k : Fin 2, 0 ≤ z_hat k := by
    rw [Fin.forall_fin_two]
    simp [z_hat]
  exact isFeasibleP1_implies_isFeasibleP1Outage μ Z ΔZ z_hat w 1 10 1 E P_tilde
    1 100 (1 / 2) (1 : ℝ) (1 / 2) 1 1 q p π (fun _ ↦ rfl) (by simpa using hmap)
    (fun _ _ ↦ rfl) hz0 zero_lt_one (by norm_num) (by norm_num) (by norm_num) hP1

/-- Non-vacuous intended-domain witness with two distinct ground devices (`w 0 ≠ w 1`), strictly
positive system parameters, `0 < ϱ < 1`, and genuine complex-Gaussian MMSE errors `Δc_k ~ CN(0, 1)`
satisfying `IsFeasibleP1Outage` via `allowablePowerComplexGaussian`. -/
theorem exists_intended_feasibleP1Outage_complexGaussian_fin2 :
    ∃ (μ : Measure ((ℝ × ℝ) × (ℝ × ℝ))) (Δc : Fin 2 → ((ℝ × ℝ) × (ℝ × ℝ)) → ℂ)
      (c_hat : Fin 2 → ℂ) (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
      (E : Fin 2 → ℝ) (P_max I_th ϱ ε_sq δ P_c r_star η : ℝ)
      (q : EuclideanSpace ℝ (Fin 2)) (p : Fin 2 → ℝ) (π : Equiv.Perm (Fin 2)),
      w 0 ≠ w 1 ∧ 0 < H ∧ 0 < ρ₀ ∧ 0 < sigmaSq ∧ (∀ k, 0 < E k) ∧ 0 < P_max ∧
      0 < I_th ∧ 0 < ϱ ∧ ϱ < 1 ∧ 0 < ε_sq ∧ 0 < δ ∧ 0 < P_c ∧ 0 < r_star ∧ 0 < η ∧
      IsFeasibleP1 w H ρ₀ sigmaSq E
        (fun k ↦ allowablePowerComplexGaussian P_max I_th ε_sq ϱ δ (‖c_hat k‖ ^ 2))
        P_c r_star η q p π ∧
      IsFeasibleP1Outage μ (fun k ω ↦ ‖c_hat k + Δc k ω‖ ^ 2)
        w H ρ₀ sigmaSq E P_max I_th ϱ P_c r_star η q p π := by
  let v : ℝ≥0 := 1 / 2
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v
  let μ₀ : Measure (ℝ × ℝ) :=
    (ProbabilityTheory.gaussianReal 0 v).prod (ProbabilityTheory.gaussianReal 0 v)
  let μ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := μ₀.prod μ₀
  let Δc : Fin 2 → ((ℝ × ℝ) × (ℝ × ℝ)) → ℂ :=
    ![fun ω ↦ ⟨ω.1.1, ω.1.2⟩, fun ω ↦ ⟨ω.2.1, ω.2.2⟩]
  let c_hat : Fin 2 → ℂ := ![0, 0]
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![outageWitnessPt 0 0, outageWitnessPt 1 0]
  let q : EuclideanSpace ℝ (Fin 2) := outageWitnessPt 0 0
  let E : Fin 2 → ℝ := ![10, 10]
  let P_tilde : Fin 2 → ℝ :=
    fun k ↦ allowablePowerComplexGaussian 1 100 1 (1 / 2) 1 (‖c_hat k‖ ^ 2)
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let π : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
  have hP_tilde_one : ∀ k : Fin 2, P_tilde k = 1 := by
    have hc_eq : ∀ k : Fin 2, c_hat k = 0 := by
      rw [Fin.forall_fin_two]
      simp [c_hat]
    intro k
    rw [show P_tilde k = allowablePowerComplexGaussian 1 100 1 (1 / 2) 1 (‖c_hat k‖ ^ 2)
      from rfl, hc_eq k, allowablePowerComplexGaussian_apply]
    have hlog2_pos : 0 < -Real.log (1 / 2 : ℝ) :=
      neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
    have hlog2_lt : -Real.log (1 / 2 : ℝ) < 1 := by
      rw [one_div, Real.log_inv, neg_neg, Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hden_pos : 0 < (1 + 1) * ‖(0 : ℂ)‖ ^ 2 - (1 + (1 : ℝ)⁻¹) * 1 * Real.log (1 / 2) := by
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_sub, inv_one, mul_one]
      linarith
    have hdiv : (1 : ℝ) ≤ 100 / ((1 + 1) * ‖(0 : ℂ)‖ ^ 2 -
        (1 + (1 : ℝ)⁻¹) * 1 * Real.log (1 / 2)) := by
      rw [one_le_div hden_pos]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_sub, inv_one, mul_one]
      linarith
    exact min_eq_left hdiv
  have hP1 : IsFeasibleP1 w 1 10 1 E P_tilde (1 / 2) 1 1 q p π := by
    simpa only [show P_tilde = (fun _ ↦ 1) from funext hP_tilde_one] using witness_feasibleP1_fin2
  have hmap : ∀ k : Fin 2,
      Measure.map (fun ω ↦ ((Δc k ω).re, (Δc k ω).im)) μ =
        (ProbabilityTheory.gaussianReal 0 ⟨(1 : ℝ) / 2, by positivity⟩).prod
          (ProbabilityTheory.gaussianReal 0 ⟨(1 : ℝ) / 2, by positivity⟩) := by
    have hv_eq : (⟨(1 : ℝ) / 2, by positivity⟩ : ℝ≥0) = v := by ext; norm_num [v]
    rw [hv_eq, Fin.forall_fin_two]
    exact ⟨Measure.fst_prod, Measure.snd_prod⟩
  refine ⟨μ, Δc, c_hat, w, 1, 10, 1, E, 1, 100, 1 / 2, 1, 1, 1 / 2, 1, 1, q, p, π,
    ?_, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hP1, isFeasibleP1_complexGaussian_implies_isFeasibleP1Outage μ Δc c_hat w 1 10 1 E P_tilde
      1 100 (1 / 2) 1 1 (1 / 2) 1 1 q p π zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      zero_lt_one (fun _ ↦ rfl) hmap hP1⟩
  · intro h
    have h0 : ‖w 0 - w 1‖ ^ 2 = (0 : ℝ) := by simp [h]
    have h1 : ‖w 0 - w 1‖ ^ 2 = (1 : ℝ) := by
      dsimp [w]
      rw [outageWitnessPt_norm_sq]
      norm_num
    linarith
  · rw [Fin.forall_fin_two]
    simp [E]

end NonVacuity

end Papers.arxiv_2110_01133
