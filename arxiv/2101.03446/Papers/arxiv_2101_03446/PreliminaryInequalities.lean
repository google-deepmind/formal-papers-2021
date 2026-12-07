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

public import Papers.arxiv_2101_03446.Notation
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Kernel.Condexp

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Function.L2Space
import PaperLib.Probability.Kernel.CondExpKernel

/-!
# Preliminary Inequalities and Moment Estimates (Appendices A and D.1)

Formalizes Appendix A (`thm:triangle_ineq`, `thm:integral_ineq`, `thm:mink_ineq`,
`thm:mink_integral_ineq` in both unconditional and conditional forms, `thm:cond_lp_estimate`,
`thm:globalestimatetrick`), Appendix D.1 (`thm:M2_lip_estimate`, `thm:M3_lip_estimate`), and exact
power-law interval-integral evaluations (`integral_sub_rpow`, `integral_sub_half`,
`integral_sub_three_halves`, `integral_sub_five_halves`) used throughout Appendices B–D.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section ElementaryBounds

/-- **Power-sum triangle inequality (`thm:triangle_ineq`)**: For `p ≥ 1` and `a : Fin k → E`,
`‖∑ i, a i‖ ^ p ≤ k ^ (p - 1) * ∑ i, ‖a i‖ ^ p`. -/
theorem norm_sum_rpow_le {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (a : Fin k → E) {p : ℝ} (hp : 1 ≤ p) :
    ‖∑ i, a i‖ ^ p ≤ (k : ℝ) ^ (p - 1) * ∑ i, ‖a i‖ ^ p := by
  by_cases hk : k = 0
  · subst hk
    have hp0 : p ≠ 0 := by linarith
    simp [Real.zero_rpow hp0]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow (s := Finset.univ)
    (w := fun _ : Fin k ↦ (k : ℝ)⁻¹) (z := fun i : Fin k ↦ ‖a i‖)
    (fun _ _ ↦ inv_nonneg.2 hk_pos.le)
    (by simp [hk_pos.ne'])
    (fun _ _ ↦ norm_nonneg _)
    hp
  have htri : ‖∑ i, a i‖ ≤ ∑ i, ‖a i‖ := norm_sum_le _ _
  have hdiv : (k : ℝ)⁻¹ * ‖∑ i, a i‖ ≤ ∑ i, (k : ℝ)⁻¹ * ‖a i‖ := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left htri (inv_nonneg.2 hk_pos.le)
  have hrpow := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.2 hk_pos.le) (norm_nonneg _)) hdiv
    hp_pos.le
  have h1 := hrpow.trans hmean
  rw [Real.mul_rpow (inv_nonneg.2 hk_pos.le) (norm_nonneg _), ← Finset.mul_sum] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hk_pos.le p)
  have hkinv : (k : ℝ) ^ p * ((k : ℝ)⁻¹) ^ p = 1 := by
    rw [← Real.mul_rpow hk_pos.le (inv_nonneg.2 hk_pos.le), mul_inv_cancel₀ hk_pos.ne',
      Real.one_rpow]
  have hpow : (k : ℝ) ^ p * (k : ℝ)⁻¹ = (k : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub hk_pos, Real.rpow_one, div_eq_mul_inv]
  calc
    ‖∑ i, a i‖ ^ p = ((k : ℝ) ^ p * ((k : ℝ)⁻¹) ^ p) * ‖∑ i, a i‖ ^ p := by rw [hkinv, one_mul]
    _ = (k : ℝ) ^ p * (((k : ℝ)⁻¹) ^ p * ‖∑ i, a i‖ ^ p) := by ring
    _ ≤ (k : ℝ) ^ p * ((k : ℝ)⁻¹ * ∑ i, ‖a i‖ ^ p) := hmul
    _ = ((k : ℝ) ^ p * (k : ℝ)⁻¹) * ∑ i, ‖a i‖ ^ p := by ring
    _ = (k : ℝ) ^ (p - 1) * ∑ i, ‖a i‖ ^ p := by rw [hpow]

/-- **Power-integral inequality (`thm:integral_ineq`)**: For `s ≤ t`, `p ≥ 1`, and an integrable
path `z`, `‖∫ r in s..t, z r‖ ^ p ≤ (t - s) ^ (p - 1) * ∫ r in s..t, ‖z r‖ ^ p`. -/
theorem norm_integral_rpow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t p : ℝ} (hst : s ≤ t) (hp : 1 ≤ p) {z : ℝ → E}
    (hz : IntervalIntegrable z volume s t)
    (hzp : IntervalIntegrable (fun r ↦ ‖z r‖ ^ p) volume s t) :
    ‖∫ r in s..t, z r‖ ^ p ≤ (t - s) ^ (p - 1) * ∫ r in s..t, ‖z r‖ ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp [Real.zero_rpow hp_pos.ne']
  have hlen : 0 < t - s := sub_pos.mpr hlt
  let μ : Measure ℝ := (ENNReal.ofReal (t - s))⁻¹ • volume.restrict (Ioc s t)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, smul_apply, Real.volume_Ioc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hlen).ne' ENNReal.ofReal_ne_top]
  have hfi : Integrable (fun r ↦ ‖z r‖) μ := by
    refine Integrable.smul_measure ?_ (by simp [hlt])
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).1 hz.norm
  have hgi : Integrable (fun r ↦ ‖z r‖ ^ p) μ := by
    refine Integrable.smul_measure ?_ (by simp [hlt])
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).1 hzp
  have hjen := (convexOn_rpow hp).map_integral_le
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp_pos.le)
    isClosed_Ici (ae_of_all μ fun _ ↦ norm_nonneg _) hfi hgi
  have hnorm_int : ‖∫ r in s..t, z r‖ ≤ ∫ r in s..t, ‖z r‖ :=
    intervalIntegral.norm_integral_le_integral_norm hlt.le
  have hμ_eval : ∀ g : ℝ → ℝ, ∫ r, g r ∂μ = (t - s)⁻¹ * ∫ r in s..t, g r := fun g ↦ by
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hlen.le, smul_eq_mul,
      intervalIntegral.integral_of_le hlt.le]
  rw [hμ_eval, hμ_eval] at hjen
  have hdiv : (t - s)⁻¹ * ‖∫ r in s..t, z r‖ ≤ (t - s)⁻¹ * ∫ r in s..t, ‖z r‖ :=
    mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.2 hlen.le)
  have hrpow := Real.rpow_le_rpow
    (mul_nonneg (inv_nonneg.2 hlen.le) (norm_nonneg _)) hdiv hp_pos.le
  have h1 := hrpow.trans hjen
  rw [Real.mul_rpow (inv_nonneg.2 hlen.le) (norm_nonneg _)] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hlen.le p)
  have hinv : (t - s) ^ p * ((t - s)⁻¹) ^ p = 1 := by
    rw [← Real.mul_rpow hlen.le (inv_nonneg.2 hlen.le), mul_inv_cancel₀ hlen.ne', Real.one_rpow]
  have hpow : (t - s) ^ p * (t - s)⁻¹ = (t - s) ^ (p - 1) := by
    rw [Real.rpow_sub hlen, Real.rpow_one, div_eq_mul_inv]
  calc
    ‖∫ r in s..t, z r‖ ^ p = ((t - s) ^ p * ((t - s)⁻¹) ^ p) * ‖∫ r in s..t, z r‖ ^ p := by
      rw [hinv, one_mul]
    _ = (t - s) ^ p * (((t - s)⁻¹) ^ p * ‖∫ r in s..t, z r‖ ^ p) := by ring
    _ ≤ (t - s) ^ p * ((t - s)⁻¹ * ∫ r in s..t, ‖z r‖ ^ p) := hmul
    _ = ((t - s) ^ p * (t - s)⁻¹) * ∫ r in s..t, ‖z r‖ ^ p := by ring
    _ = (t - s) ^ (p - 1) * ∫ r in s..t, ‖z r‖ ^ p := by rw [hpow]

end ElementaryBounds

section LpAndMinkowski

private lemma integrable_norm_rpow' {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ} (hp : 0 < p) {X : Ω → E}
    (hX : MemLp X (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ ‖X ω‖ ^ p) P := by
  have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  simpa [ENNReal.toReal_ofReal hp.le] using hX.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top

private lemma memLp_finset_sum_fun' {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ≥0∞} (s : Finset ι) (X : ι → Ω → E)
    (hX : ∀ i ∈ s, MemLp (X i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, X i ω) p P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, X i ω) = fun ω ↦ X a ω + ∑ i ∈ s, X i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hX a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))

private lemma aestronglyMeasurable_clm_apply {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} {T : Ω → (E →L[ℝ] F)} {Y : Ω → E}
    (hT : AEStronglyMeasurable T P) (hY : AEStronglyMeasurable Y P) :
    AEStronglyMeasurable (fun ω ↦ T ω (Y ω)) P :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hT.prodMk hY)

/-- Bridge between `lpNorm P p X` and `(eLpNorm X (ENNReal.ofReal p) P).toReal`. -/
lemma lpNorm_eq_eLpNorm_toReal {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ} (hp : 0 < p) {X : Ω → E}
    (hX : MemLp X (ENNReal.ofReal p) P) :
    lpNorm P p X = (eLpNorm X (ENNReal.ofReal p) P).toReal := by
  have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : (ENNReal.ofReal p) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdef : eLpNorm X (ENNReal.ofReal p) P = eLpNorm' X p P := by
    rw [eLpNorm_eq_eLpNorm' hp0 hptop hX.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  have hlint : ∫⁻ ω, ‖X ω‖ₑ ^ p ∂P = eLpNorm' X p P ^ p :=
    lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp
  have hint : Integrable (fun ω ↦ ‖X ω‖ ^ p) P := integrable_norm_rpow' hp hX
  have hint_eq : ENNReal.ofReal (∫ ω, ‖X ω‖ ^ p ∂P) = ∫⁻ ω, ‖X ω‖ₑ ^ p ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all P fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    refine lintegral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
  have hrpow : ENNReal.ofReal (lpNorm P p X) ^ p = ENNReal.ofReal (∫ ω, ‖X ω‖ ^ p ∂P) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (lpNorm_nonneg P p X) hp.le, lpNorm_rpow_eq_integral P hp X]
  have heq : ENNReal.ofReal (lpNorm P p X) ^ p = eLpNorm' X p P ^ p := by
    rw [hrpow, hint_eq, hlint]
  have h_enn : ENNReal.ofReal (lpNorm P p X) = eLpNorm' X p P := by
    have h1 := congrArg (fun x : ℝ≥0∞ ↦ x ^ (1 / p)) heq
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.rpow_one] at h1
    exact h1
  rw [hdef, ← h_enn, ENNReal.toReal_ofReal (lpNorm_nonneg P p X)]

lemma memLp_iff_lpNorm_lt_top {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ} (hp : 0 < p) {X : Ω → E}
    (hXm : AEStronglyMeasurable X P) (hXi : Integrable (fun ω ↦ ‖X ω‖ ^ p) P) :
    MemLp X (ENNReal.ofReal p) P := by
  have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  refine (integrable_norm_rpow_iff hXm hp0 ENNReal.ofReal_ne_top).1 ?_
  simpa [ENNReal.toReal_ofReal hp.le] using hXi

lemma lpNorm_le_of_norm_le_ae {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {P : Measure Ω} {p : ℝ} (hp : 0 < p)
    {X : Ω → E} {Y : Ω → F} (hXY : ∀ᵐ ω ∂P, ‖X ω‖ ≤ ‖Y ω‖)
    (hYi : Integrable (fun ω ↦ ‖Y ω‖ ^ p) P) (hXm : AEStronglyMeasurable X P) :
    lpNorm P p X ≤ lpNorm P p Y := by
  have hXi : Integrable (fun ω ↦ ‖X ω‖ ^ p) P := by
    refine hYi.mono' (hXm.norm.aemeasurable.pow_const p).aestronglyMeasurable ?_
    filter_upwards [hXY] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact Real.rpow_le_rpow (norm_nonneg _) hω hp.le
  change (∫ ω, ‖X ω‖ ^ p ∂P) ^ (1 / p) ≤ (∫ ω, ‖Y ω‖ ^ p ∂P) ^ (1 / p)
  refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) ?_
    (by positivity)
  refine integral_mono_ae hXi hYi ?_
  filter_upwards [hXY] with ω hω
  exact Real.rpow_le_rpow (norm_nonneg _) hω hp.le

/-- Monotonicity of `L_p` norms on a probability space: `lpNorm P p X ≤ lpNorm P q X`
for `0 < p ≤ q`. -/
lemma lpNorm_le_lpNorm_of_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {X : Ω → E} (hX : MemLp X (ENNReal.ofReal q) P) :
    lpNorm P p X ≤ lpNorm P q X := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hXp : MemLp X (ENNReal.ofReal p) P :=
    hX.mono_exponent (ENNReal.ofReal_le_ofReal hpq)
  rw [lpNorm_eq_eLpNorm_toReal hp hXp, lpNorm_eq_eLpNorm_toReal hq hX]
  refine ENNReal.toReal_mono hX.eLpNorm_lt_top.ne ?_
  exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)

/-- **Minkowski's inequality (`thm:mink_ineq`)**: Triangle inequality for `lpNorm`:
`lpNorm P p (X + Y) ≤ lpNorm P p X + lpNorm P p Y` for `p ≥ 1`. -/
theorem lpNorm_add_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p) {X Y : Ω → E}
    (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal p) P) :
    lpNorm P p (fun ω ↦ X ω + Y ω) ≤ lpNorm P p X + lpNorm P p Y := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hXY : MemLp (fun ω ↦ X ω + Y ω) (ENNReal.ofReal p) P := hX.add hY
  rw [lpNorm_eq_eLpNorm_toReal hp_pos hXY, lpNorm_eq_eLpNorm_toReal hp_pos hX,
    lpNorm_eq_eLpNorm_toReal hp_pos hY,
    ← ENNReal.toReal_add hX.eLpNorm_lt_top.ne hY.eLpNorm_lt_top.ne]
  refine ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨hX.eLpNorm_lt_top.ne, hY.eLpNorm_lt_top.ne⟩) ?_
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  exact eLpNorm_add_le hp_enn

/-- Finite-sum Minkowski inequality `lpNorm P p (∑ i, X i) ≤ ∑ i, lpNorm P p (X i)`. -/
lemma lpNorm_sum_le {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p) (s : Finset ι)
    (X : ι → Ω → E) (hX : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    lpNorm P p (fun ω ↦ ∑ i ∈ s, X i ω) ≤ ∑ i ∈ s, lpNorm P p (X i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [lpNorm_zero P (lt_of_lt_of_le zero_lt_one hp)]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hXa : MemLp (X a) (ENNReal.ofReal p) P := hX a (Finset.mem_insert_self a s)
    have hXs : MemLp (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) P :=
      memLp_finset_sum_fun' s X fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
    have hadd := lpNorm_add_le hp hXa hXs
    have ih' := ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
    linarith

/-- **Minkowski's inequality for integrals (`thm:mink_integral_ineq`)**: Unconditional form,
`lpNorm P p (fun ω ↦ ∫ r in s..t, z r ω) ≤ ∫ r in s..t, lpNorm P p (z r)`. -/
theorem lpNorm_integral_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} [SFinite P]
    {s t p : ℝ} (hst : s ≤ t) (hp : 1 ≤ p) {z : ℝ → Ω → E}
    (hz_meas : AEStronglyMeasurable (Function.uncurry z) ((volume.restrict (Ioc s t)).prod P))
    (hz_int : ∀ᵐ ω ∂P, IntervalIntegrable (fun r ↦ z r ω) volume s t)
    (hz_lp : MemLp (fun ω ↦ ∫ r in s..t, z r ω) (ENNReal.ofReal p) P)
    (hz_r_lp : ∀ r ∈ Ioc s t, MemLp (z r) (ENNReal.ofReal p) P)
    (hz_r_int : IntervalIntegrable (fun r ↦ lpNorm P p (z r)) volume s t) :
    lpNorm P p (fun ω ↦ ∫ r in s..t, z r ω) ≤ ∫ r in s..t, lpNorm P p (z r) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let ν : Measure ℝ := volume.restrict (Ioc s t)
  have hf_meas : AEMeasurable (Function.uncurry fun ω r ↦ ‖z r ω‖ₑ) (P.prod ν) := by
    have hs : AEStronglyMeasurable (Function.uncurry fun ω r ↦ z r ω) (P.prod ν) :=
      hz_meas.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
    exact hs.eNorm
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := P) (ν := ν) hf_meas hp
  have hlhs : ENNReal.ofReal (lpNorm P p (fun ω ↦ ∫ r in s..t, z r ω)) ≤
      (∫⁻ ω, (∫⁻ r, ‖z r ω‖ₑ ∂ν) ^ p ∂P) ^ (1 / p) := by
    rw [lpNorm_eq_eLpNorm_toReal hp_pos hz_lp]
    have hpt : eLpNorm (fun ω ↦ ∫ r in s..t, z r ω) (ENNReal.ofReal p) P =
        (∫⁻ ω, ‖∫ r in s..t, z r ω‖ₑ ^ p ∂P) ^ (1 / p) := by
      have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
      rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hz_lp.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp_pos.le]
      calc
        eLpNorm' (fun ω ↦ ∫ r in s..t, z r ω) p P
          = ((eLpNorm' (fun ω ↦ ∫ r in s..t, z r ω) p P) ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
        _ = (∫⁻ ω, ‖∫ r in s..t, z r ω‖ₑ ^ p ∂P) ^ (1 / p) := by
            rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp_pos]
    rw [ENNReal.ofReal_toReal hz_lp.eLpNorm_lt_top.ne, hpt]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
    filter_upwards [hz_int] with ω hω
    refine ENNReal.rpow_le_rpow ?_ hp_pos.le
    rw [intervalIntegral.integral_of_le hst]
    exact eNorm_integral_le_lintegral_eNorm _
  have hrhs : ∫⁻ r, (∫⁻ ω, ‖z r ω‖ₑ ^ p ∂P) ^ (1 / p) ∂ν ≤
      ENNReal.ofReal (∫ r in s..t, lpNorm P p (z r)) := by
    have hcongr : ∫⁻ r, (∫⁻ ω, ‖z r ω‖ₑ ^ p ∂P) ^ (1 / p) ∂ν =
        ∫⁻ r in Ioc s t, ENNReal.ofReal (lpNorm P p (z r)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hzr := hz_r_lp r hr
      rw [lpNorm_eq_eLpNorm_toReal hp_pos hzr, ENNReal.ofReal_toReal hzr.eLpNorm_lt_top.ne]
      have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
      rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hzr.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp_pos.le]
      calc
        (∫⁻ ω, ‖z r ω‖ₑ ^ p ∂P) ^ (1 / p)
          = (eLpNorm' (z r) p P ^ p) ^ (1 / p) := by
            rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp_pos]
        _ = eLpNorm' (z r) p P := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    rw [hcongr, intervalIntegral.integral_of_le hst]
    have hnonneg : 0 ≤ᵐ[ν] fun r ↦ lpNorm P p (z r) :=
      ae_of_all ν fun r ↦ lpNorm_nonneg P p (z r)
    rw [ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hz_r_int) hnonneg]
  have hle := (hlhs.trans hmink).trans hrhs
  have hnonneg_int : 0 ≤ ∫ r in s..t, lpNorm P p (z r) :=
    intervalIntegral.integral_nonneg hst fun r _ ↦ lpNorm_nonneg P p (z r)
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg_int).1 hle

end LpAndMinkowski

section ConditionalLp

/-- Conditional Hölder inequality: for `1 < p`, `q = p / (p - 1)`, and `A ∈ L_p`, `B ∈ L_q`,
`𝔼[‖A‖ ‖B‖ | m] ≤ ‖A‖_{L_p(m)} ‖B‖_{L_q(m)}` almost surely. -/
theorem condExp_mul_le_condLpNorm {Ω E F : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {P : Measure Ω} (hm : m ≤ m₀) {p : ℝ} (hp : 1 < p)
    {A : Ω → E} {B : Ω → F} (hA : MemLp A (ENNReal.ofReal p) P)
    (hB : MemLp B (ENNReal.ofReal (p / (p - 1))) P) :
    P[fun ω ↦ ‖A ω‖ * ‖B ω‖ | m] ≤ᵐ[P]
      fun ω ↦ condLpNorm P m p A ω * condLpNorm P m (p / (p - 1)) B ω := by
  let q : ℝ := p / (p - 1)
  have hconj : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hq : 1 < q := (Real.holderConjugate_iff.1 hconj.symm).1
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hAp : Integrable (fun ω ↦ ‖A ω‖ ^ p) P := integrable_norm_rpow' hp_pos hA
  have hBq : Integrable (fun ω ↦ ‖B ω‖ ^ q) P := integrable_norm_rpow' hq_pos hB
  have hAB : Integrable (fun ω ↦ ‖A ω‖ * ‖B ω‖) P := by
    have hAn : MemLp (fun ω ↦ ‖A ω‖) (ENNReal.ofReal p) P := hA.norm
    have hBn : MemLp (fun ω ↦ ‖B ω‖) (ENNReal.ofReal q) P := hB.norm
    have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := by
      refine ⟨?_⟩
      have h1 : (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹ = 1 := by
        rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
          ← ENNReal.ofReal_add (inv_nonneg.2 hp_pos.le) (inv_nonneg.2 hq_pos.le),
          hconj.inv_add_inv_eq_one, ENNReal.ofReal_one]
      simpa using h1
    exact hAn.integrable_mul hBn
  have hceA : (fun ω ↦ condLpNorm P m p A ω ^ p) =ᵐ[P] P[fun ω' ↦ ‖A ω'‖ ^ p | m] :=
    condLpNorm_rpow_eq_ae hp_pos A
  have hceB : (fun ω ↦ condLpNorm P m q B ω ^ q) =ᵐ[P] P[fun ω' ↦ ‖B ω'‖ ^ q | m] :=
    condLpNorm_rpow_eq_ae hq_pos B
  have hε : ∀ n : ℕ, P[fun ω ↦ ‖A ω‖ * ‖B ω‖ | m] ≤ᵐ[P]
      fun ω ↦ (condLpNorm P m p A ω + ((n + 1 : ℝ)⁻¹)) *
        (condLpNorm P m q B ω + ((n + 1 : ℝ)⁻¹)) := by
    intro n
    set ε : ℝ := ((n + 1 : ℝ)⁻¹)
    have hε_pos : 0 < ε := by positivity
    let U : Ω → ℝ := fun ω ↦ condLpNorm P m p A ω + ε
    let V : Ω → ℝ := fun ω ↦ condLpNorm P m q B ω + ε
    have hU_m : StronglyMeasurable[m] U :=
      ((measurable_condLpNorm P m p A).add measurable_const).stronglyMeasurable
    have hV_m : StronglyMeasurable[m] V :=
      ((measurable_condLpNorm P m q B).add measurable_const).stronglyMeasurable
    have hU_ge : ∀ ω, ε ≤ U ω := fun ω ↦ le_add_of_nonneg_left (condLpNorm_nonneg P m p A ω)
    have hV_ge : ∀ ω, ε ≤ V ω := fun ω ↦ le_add_of_nonneg_left (condLpNorm_nonneg P m q B ω)
    have hU_pos : ∀ ω, 0 < U ω := fun ω ↦ lt_of_lt_of_le hε_pos (hU_ge ω)
    have hV_pos : ∀ ω, 0 < V ω := fun ω ↦ lt_of_lt_of_le hε_pos (hV_ge ω)
    let wUV : Ω → ℝ := fun ω ↦ (U ω)⁻¹ * (V ω)⁻¹
    let wUp : Ω → ℝ := fun ω ↦ (U ω) ^ (-p) / p
    let wVq : Ω → ℝ := fun ω ↦ (V ω) ^ (-q) / q
    have hwUV_m : StronglyMeasurable[m] wUV :=
      (hU_m.measurable.inv.mul hV_m.measurable.inv).stronglyMeasurable
    have hwUp_m : StronglyMeasurable[m] wUp :=
      ((hU_m.measurable.pow_const (-p)).div_const p).stronglyMeasurable
    have hwVq_m : StronglyMeasurable[m] wVq :=
      ((hV_m.measurable.pow_const (-q)).div_const q).stronglyMeasurable
    have hwUV_int : Integrable (fun ω ↦ wUV ω * (‖A ω‖ * ‖B ω‖)) P := by
      refine hAB.bdd_mul (c := ε⁻¹ * ε⁻¹) (hwUV_m.mono hm).aestronglyMeasurable
        (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (hU_pos ω).le)
        (inv_nonneg.2 (hV_pos ω).le))]
      exact mul_le_mul (inv_anti₀ hε_pos (hU_ge ω)) (inv_anti₀ hε_pos (hV_ge ω))
        (inv_nonneg.2 (hV_pos ω).le) (inv_nonneg.2 hε_pos.le)
    have hwUp_int : Integrable (fun ω ↦ wUp ω * ‖A ω‖ ^ p) P := by
      refine hAp.bdd_mul (c := ε ^ (-p) / p) (hwUp_m.mono hm).aestronglyMeasurable
        (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (hU_pos ω).le _) hp_pos.le)]
      have h1 : (U ω) ^ (-p) ≤ ε ^ (-p) := by
        rw [Real.rpow_neg (hU_pos ω).le, Real.rpow_neg hε_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hε_pos p)
          (Real.rpow_le_rpow hε_pos.le (hU_ge ω) hp_pos.le)
      exact div_le_div_of_nonneg_right h1 hp_pos.le
    have hwVq_int : Integrable (fun ω ↦ wVq ω * ‖B ω‖ ^ q) P := by
      refine hBq.bdd_mul (c := ε ^ (-q) / q) (hwVq_m.mono hm).aestronglyMeasurable
        (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (hV_pos ω).le _) hq_pos.le)]
      have h1 : (V ω) ^ (-q) ≤ ε ^ (-q) := by
        rw [Real.rpow_neg (hV_pos ω).le, Real.rpow_neg hε_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hε_pos q)
          (Real.rpow_le_rpow hε_pos.le (hV_ge ω) hq_pos.le)
      exact div_le_div_of_nonneg_right h1 hq_pos.le
    have hpt : ∀ ω, wUV ω * (‖A ω‖ * ‖B ω‖) ≤
        wUp ω * ‖A ω‖ ^ p + wVq ω * ‖B ω‖ ^ q := fun ω ↦ by
      have hy := Real.young_inequality_of_nonneg
        (div_nonneg (norm_nonneg (A ω)) (hU_pos ω).le)
        (div_nonneg (norm_nonneg (B ω)) (hV_pos ω).le) hconj
      have hl : (‖A ω‖ / U ω) * (‖B ω‖ / V ω) = wUV ω * (‖A ω‖ * ‖B ω‖) := by
        simp [wUV, div_eq_mul_inv]; ring
      have hr1 : (‖A ω‖ / U ω) ^ p / p = wUp ω * ‖A ω‖ ^ p := by
        dsimp only [wUp]
        rw [Real.div_rpow (norm_nonneg _) (hU_pos ω).le, Real.rpow_neg (hU_pos ω).le]
        ring
      have hr2 : (‖B ω‖ / V ω) ^ q / q = wVq ω * ‖B ω‖ ^ q := by
        dsimp only [wVq]
        rw [Real.div_rpow (norm_nonneg _) (hV_pos ω).le, Real.rpow_neg (hV_pos ω).le]
        ring
      linarith
    have hmono := condExp_mono (m := m) hwUV_int (hwUp_int.add hwVq_int) (ae_of_all P hpt)
    have hadd := condExp_add hwUp_int hwVq_int m
    have hpullL := condExp_mul_of_stronglyMeasurable_left hwUV_m hwUV_int hAB
    have hpullR1 := condExp_mul_of_stronglyMeasurable_left hwUp_m hwUp_int hAp
    have hpullR2 := condExp_mul_of_stronglyMeasurable_left hwVq_m hwVq_int hBq
    filter_upwards [hmono, hadd, hpullL, hpullR1, hpullR2, hceA, hceB] with ω
      hω_m hω_add hω_L hω_R1 hω_R2 hω_A hω_B
    have hle1 : wUV ω * P[fun ω' ↦ ‖A ω'‖ * ‖B ω'‖ | m] ω ≤
        wUp ω * condLpNorm P m p A ω ^ p + wVq ω * condLpNorm P m q B ω ^ q := by
      calc wUV ω * P[fun ω' ↦ ‖A ω'‖ * ‖B ω'‖ | m] ω
          = P[wUV * fun ω' ↦ ‖A ω'‖ * ‖B ω'‖ | m] ω := hω_L.symm
        _ = P[fun ω' ↦ wUV ω' * (‖A ω'‖ * ‖B ω'‖) | m] ω := rfl
        _ ≤ P[(fun ω' ↦ wUp ω' * ‖A ω'‖ ^ p) + fun ω' ↦ wVq ω' * ‖B ω'‖ ^ q | m] ω := hω_m
        _ = P[wUp * fun ω' ↦ ‖A ω'‖ ^ p | m] ω +
              P[wVq * fun ω' ↦ ‖B ω'‖ ^ q | m] ω := hω_add
        _ = wUp ω * condLpNorm P m p A ω ^ p + wVq ω * condLpNorm P m q B ω ^ q := by
            dsimp only [Pi.mul_apply] at hω_R1 hω_R2 hω_A hω_B
            rw [hω_R1, hω_R2, ← hω_A, ← hω_B]
    have hUp_le : wUp ω * condLpNorm P m p A ω ^ p ≤ 1 / p := by
      have hc1 : condLpNorm P m p A ω ^ p ≤ U ω ^ p :=
        Real.rpow_le_rpow (condLpNorm_nonneg P m p A ω) (by dsimp [U]; linarith) hp_pos.le
      calc
        wUp ω * condLpNorm P m p A ω ^ p ≤ wUp ω * U ω ^ p :=
          mul_le_mul_of_nonneg_left hc1 (div_nonneg (Real.rpow_nonneg (hU_pos ω).le _) hp_pos.le)
        _ = 1 / p := by
          dsimp [wUp]; rw [Real.rpow_neg (hU_pos ω).le]
          have hne : U ω ^ p ≠ 0 := (Real.rpow_pos_of_pos (hU_pos ω) p).ne'
          field_simp [hp_pos.ne', hne]
    have hVq_le : wVq ω * condLpNorm P m q B ω ^ q ≤ 1 / q := by
      have hc2 : condLpNorm P m q B ω ^ q ≤ V ω ^ q :=
        Real.rpow_le_rpow (condLpNorm_nonneg P m q B ω) (by dsimp [V]; linarith) hq_pos.le
      calc
        wVq ω * condLpNorm P m q B ω ^ q ≤ wVq ω * V ω ^ q :=
          mul_le_mul_of_nonneg_left hc2 (div_nonneg (Real.rpow_nonneg (hV_pos ω).le _) hq_pos.le)
        _ = 1 / q := by
          dsimp [wVq]; rw [Real.rpow_neg (hV_pos ω).le]
          have hne : V ω ^ q ≠ 0 := (Real.rpow_pos_of_pos (hV_pos ω) q).ne'
          field_simp [hq_pos.ne', hne]
    have hsum1 : 1 / p + 1 / q = 1 := by simpa [one_div] using hconj.inv_add_inv_eq_one
    have hdiv_le : wUV ω * P[fun ω' ↦ ‖A ω'‖ * ‖B ω'‖ | m] ω ≤ 1 := by linarith
    have hmul_UV := mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg (hU_pos ω).le (hV_pos ω).le)
    have hid : (U ω * V ω) * (wUV ω * P[fun ω' ↦ ‖A ω'‖ * ‖B ω'‖ | m] ω) =
        P[fun ω' ↦ ‖A ω'‖ * ‖B ω'‖ | m] ω := by
      dsimp [wUV]; field_simp [(hU_pos ω).ne', (hV_pos ω).ne']
    rw [hid, mul_one] at hmul_UV
    exact hmul_UV
  filter_upwards [ae_all_iff.2 hε] with ω hω
  have htend : Filter.Tendsto (fun n : ℕ ↦ (condLpNorm P m p A ω + ((n + 1 : ℝ)⁻¹)) *
      (condLpNorm P m q B ω + ((n + 1 : ℝ)⁻¹))) Filter.atTop
      (𝓝 (condLpNorm P m p A ω * condLpNorm P m q B ω)) := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [one_div] at ht
    simpa using ((tendsto_const_nhds.add ht).mul (tendsto_const_nhds.add ht))
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hω)

/-- **Conditional Minkowski inequality (`Remark` after `thm:mink_integral_ineq`)**:
`condLpNorm P m p (X + Y) ≤ᵐ[P] condLpNorm P m p X + condLpNorm P m p Y` for `p ≥ 1`. -/
theorem condLpNorm_add_le {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} (hm : m ≤ m₀)
    {p : ℝ} (hp : 1 ≤ p) {X Y : Ω → E}
    (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal p) P) :
    condLpNorm P m p (fun ω ↦ X ω + Y ω) ≤ᵐ[P]
      fun ω ↦ condLpNorm P m p X ω + condLpNorm P m p Y ω := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have hXi : Integrable (fun ω ↦ ‖X ω‖ ^ (1 : ℝ)) P := integrable_norm_rpow' one_pos hX
    have hYi : Integrable (fun ω ↦ ‖Y ω‖ ^ (1 : ℝ)) P := integrable_norm_rpow' one_pos hY
    have hXYi : Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ (1 : ℝ)) P :=
      integrable_norm_rpow' one_pos (hX.add hY)
    have hmono := condExp_mono (m := m) hXYi (hXi.add hYi) (ae_of_all P fun ω ↦ by
      simpa using norm_add_le (X ω) (Y ω))
    have hadd := condExp_add hXi hYi m
    have hA := condLpNorm_eq_of_nonneg (P := P) (m := m) 1 (fun ω ↦ X ω + Y ω)
    have hB := condLpNorm_eq_of_nonneg (P := P) (m := m) 1 X
    have hC := condLpNorm_eq_of_nonneg (P := P) (m := m) 1 Y
    filter_upwards [hmono, hadd, hA, hB, hC] with ω h1 h2 ha hb hc
    rw [← ha, ← hb, ← hc]
    simp only [div_one, Real.rpow_one, Pi.add_apply] at h1 h2 ⊢
    linarith [h1, h2]
  let q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := by positivity
  have hS_lp : MemLp (fun ω ↦ X ω + Y ω) (ENNReal.ofReal p) P := hX.add hY
  let G : Ω → ℝ := fun ω ↦ ‖X ω + Y ω‖ ^ (p - 1)
  have hG_lp : MemLp G (ENNReal.ofReal q) P := by
    have hSm : AEStronglyMeasurable G P :=
      (hS_lp.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 1)).aestronglyMeasurable
    refine memLp_iff_lpNorm_lt_top hq_pos hSm ?_
    have hpow_eq : (fun ω ↦ ‖G ω‖ ^ q) = fun ω ↦ ‖X ω + Y ω‖ ^ p := by
      ext ω; dsimp [G]
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
      have hp_sub : (p - 1) * q = p := by dsimp [q]; field_simp [sub_ne_zero.mpr hp1.ne']
      rw [hp_sub]
    rw [hpow_eq]; exact integrable_norm_rpow' hp_pos hS_lp
  have hconj := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := by
    refine ⟨?_⟩
    have h1 : (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
        ← ENNReal.ofReal_add (inv_nonneg.2 hp_pos.le) (inv_nonneg.2 hq_pos.le),
        hconj.inv_add_inv_eq_one, ENNReal.ofReal_one]
    simpa using h1
  have hXG : Integrable (fun ω ↦ ‖X ω‖ * ‖G ω‖) P := hX.norm.integrable_mul hG_lp.norm
  have hYG : Integrable (fun ω ↦ ‖Y ω‖ * ‖G ω‖) P := hY.norm.integrable_mul hG_lp.norm
  have hSp : Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ p) P := integrable_norm_rpow' hp_pos hS_lp
  have hpt : ∀ ω, ‖X ω + Y ω‖ ^ p ≤ ‖X ω‖ * ‖G ω‖ + ‖Y ω‖ * ‖G ω‖ := fun ω ↦ by
    have h1 : ‖X ω + Y ω‖ ^ p = ‖X ω + Y ω‖ * ‖G ω‖ := by
      dsimp [G]
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_one_add' (norm_nonneg _) (by linarith)]
      congr 1; ring
    rw [h1]
    have hadd := mul_le_mul_of_nonneg_right (norm_add_le (X ω) (Y ω)) (norm_nonneg (G ω))
    linarith
  have hmono := condExp_mono (m := m) hSp (hXG.add hYG) (ae_of_all P hpt)
  have hadd_ce := condExp_add hXG hYG m
  have hholdX := condExp_mul_le_condLpNorm hm hp1 hX hG_lp
  have hholdY := condExp_mul_le_condLpNorm hm hp1 hY hG_lp
  have hceS := condLpNorm_rpow_eq_ae (P := P) (m := m) hp_pos (fun ω ↦ X ω + Y ω)
  have hceG := condLpNorm_rpow_eq_ae (P := P) (m := m) hq_pos G
  have hG_pow : (fun ω ↦ ‖G ω‖ ^ q) = fun ω ↦ ‖X ω + Y ω‖ ^ p := by
    ext ω; dsimp [G]
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
    have hp_sub : (p - 1) * q = p := by dsimp [q]; field_simp [sub_ne_zero.mpr hp1.ne']
    rw [hp_sub]
  filter_upwards [hmono, hadd_ce, hholdX, hholdY, hceS, hceG] with ω h1 h2 hx hy hs hg
  have hG_eq : condLpNorm P m q G ω = condLpNorm P m p (fun ω ↦ X ω + Y ω) ω ^ (p - 1) := by
    have hGq : condLpNorm P m q G ω ^ q = condLpNorm P m p (fun ω ↦ X ω + Y ω) ω ^ p := by
      change condLpNorm P m q G ω ^ q = P[fun ω' ↦ ‖G ω'‖ ^ q | m] ω at hg
      rw [hg, hG_pow]; exact hs.symm
    have h1 : condLpNorm P m q G ω = (condLpNorm P m q G ω ^ q) ^ (1 / q) := by
      rw [← Real.rpow_mul (condLpNorm_nonneg P m q G ω), mul_one_div_cancel hq_pos.ne',
        Real.rpow_one]
    have h2 : 1 / q = (p - 1) / p := by dsimp [q]; field_simp [hp_pos.ne', sub_ne_zero.mpr hp1.ne']
    rw [h1, hGq, h2, ← Real.rpow_mul (condLpNorm_nonneg P m p _ ω), mul_div_cancel₀ _ hp_pos.ne']
  rw [hG_eq] at hx hy
  have hbound : condLpNorm P m p (fun ω ↦ X ω + Y ω) ω ^ p ≤
      (condLpNorm P m p X ω + condLpNorm P m p Y ω) *
        condLpNorm P m p (fun ω ↦ X ω + Y ω) ω ^ (p - 1) := by
    have lhs_eq : condLpNorm P m p (fun ω ↦ X ω + Y ω) ω ^ p =
        P[fun ω' ↦ ‖X ω' + Y ω'‖ ^ p | m] ω := hs
    simp only [Pi.add_apply] at h2
    rw [lhs_eq]; linarith
  set Sω := condLpNorm P m p (fun ω ↦ X ω + Y ω) ω
  by_cases hS0 : Sω = 0
  · rw [hS0]; exact add_nonneg (condLpNorm_nonneg P m p X ω) (condLpNorm_nonneg P m p Y ω)
  · have hSpos : 0 < Sω := lt_of_le_of_ne (condLpNorm_nonneg P m p _ ω) (Ne.symm hS0)
    have hSpow : Sω ^ p = Sω * Sω ^ (p - 1) := by
      rw [← Real.rpow_one_add' hSpos.le (by linarith)]; congr 1; ring
    rw [hSpow] at hbound
    exact le_of_mul_le_mul_right hbound (Real.rpow_pos_of_pos hSpos _)

@[simp]
lemma condLpNorm_zero {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] (P : Measure Ω) {p : ℝ} (hp : 0 < p) :
    condLpNorm P m p (fun _ : Ω ↦ (0 : E)) =ᵐ[P] fun _ ↦ 0 := by
  filter_upwards [condLpNorm_eq_of_nonneg (P := P) (m := m) p (fun _ : Ω ↦ (0 : E))] with ω hω
  change condLpNorm P m p (fun _ : Ω ↦ (0 : E)) ω = 0
  have hce : P[fun _ : Ω ↦ ‖(0 : E)‖ ^ p | m] ω = 0 := by
    simp [Real.zero_rpow hp.ne']
  rw [← hω, hce, Real.zero_rpow (by positivity)]

lemma condLpNorm_const_smul {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    {X : Ω → E} :
    condLpNorm P m p (fun ω ↦ c • X ω) =ᵐ[P] fun ω ↦ c * condLpNorm P m p X ω := by
  have hsmul : (fun ω ↦ ‖c • X ω‖ ^ p) = fun ω ↦ c ^ p * ‖X ω‖ ^ p := by
    ext ω; rw [norm_smul, Real.norm_of_nonneg hc, Real.mul_rpow hc (norm_nonneg _)]
  have hce : P[fun ω ↦ c ^ p • ‖X ω‖ ^ p | m] =ᵐ[P]
      fun ω ↦ c ^ p • P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω :=
    condExp_smul (c ^ p) (fun ω ↦ ‖X ω‖ ^ p) m
  have hnn : (0 : Ω → ℝ) ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω :=
    condExp_nonneg (ae_of_all P fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  filter_upwards [hce, hnn] with ω hω hω_nn
  change 0 ≤ P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω at hω_nn
  change (max 0 (P[fun ω' ↦ ‖c • X ω'‖ ^ p | m] ω)) ^ (1 / p) =
    c * (max 0 (P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω)) ^ (1 / p)
  simp_rw [hsmul]
  have hω' : P[fun ω' ↦ c ^ p * ‖X ω'‖ ^ p | m] ω = c ^ p * P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω := by
    simpa [smul_eq_mul] using hω
  rw [hω', max_eq_right (mul_nonneg (Real.rpow_nonneg hc p) hω_nn), max_eq_right hω_nn,
    Real.mul_rpow (Real.rpow_nonneg hc p) hω_nn, one_div, Real.rpow_rpow_inv hc hp.ne']

lemma condLpNorm_sum_le {Ω E ι : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} (hm : m ≤ m₀)
    {p : ℝ} (hp : 1 ≤ p) (s : Finset ι) (X : ι → Ω → E)
    (hX : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    condLpNorm P m p (fun ω ↦ ∑ i ∈ s, X i ω) ≤ᵐ[P] fun ω ↦ ∑ i ∈ s, condLpNorm P m p (X i) ω := by
  classical
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  induction s using Finset.induction with
  | empty =>
    simpa using (condLpNorm_zero (E := E) P (m := m) hp_pos).le
  | insert a s ha ih =>
    have hXa : MemLp (X a) (ENNReal.ofReal p) P := hX a (Finset.mem_insert_self a s)
    have hXs : MemLp (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) P :=
      memLp_finset_sum_fun' s X fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
    have hadd := condLpNorm_add_le hm hp hXa hXs
    have ih' := ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
    filter_upwards [hadd, ih'] with ω h1 h2
    simp only [Finset.sum_insert ha] at h1 ⊢
    exact h1.trans (by linarith)

/-- Uniform Riemann sums converge to the Bochner interval integral for continuous functions on a
compact interval `[s, t]`. -/
lemma tendsto_riemannSum_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {s t : ℝ} (hst : s < t) {f : ℝ → F} (hf : ContinuousOn f (Icc s t)) :
    Tendsto (fun N : ℕ ↦ ((t - s) / (N + 1 : ℝ)) •
        ∑ k ∈ Finset.range (N + 1), f (s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))))
      atTop (𝓝 (∫ r in s..t, f r)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn f (Icc s t) := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  have hlen : 0 < t - s := sub_pos.2 hst
  have hε' : 0 < ε / (2 * (t - s)) := by positivity
  rcases huc (ε / (2 * (t - s))) hε' with ⟨δ, hδ_pos, hδ⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (by positivity : 0 < δ / (t - s))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  set hN_step : ℝ := (t - s) / (N + 1 : ℝ)
  have hhN_pos : 0 < hN_step := by positivity
  have hhN_lt : hN_step < δ := by
    have hinv : (1 : ℝ) / (N + 1 : ℝ) ≤ 1 / (N₀ + 1 : ℝ) := by gcongr
    have hdiv : hN_step = (t - s) * (1 / (N + 1 : ℝ)) := by simp [hN_step, div_eq_mul_inv]
    rw [hdiv]
    calc
      (t - s) * (1 / (N + 1 : ℝ)) ≤ (t - s) * (1 / (N₀ + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv hlen.le
      _ < (t - s) * (δ / (t - s)) := mul_lt_mul_of_pos_left hN₀ hlen
      _ = δ := mul_div_cancel₀ δ hlen.ne'
  let a : ℕ → ℝ := fun k ↦ s + (k : ℝ) * hN_step
  have ha0 : a 0 = s := by simp [a]
  have haN : a (N + 1) = t := by simp [a, hN_step]; field_simp; ring
  have ha_mem : ∀ k ≤ N + 1, a k ∈ Icc s t := fun k hk ↦ by
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hhN_pos.le), ?_⟩
    have hkle : (k : ℝ) ≤ N + 1 := by exact_mod_cast hk
    have hmul : (k : ℝ) * hN_step ≤ (N + 1 : ℝ) * hN_step :=
      mul_le_mul_of_nonneg_right hkle hhN_pos.le
    have htop : (N + 1 : ℝ) * hN_step = t - s := by simp [hN_step]; field_simp
    linarith
  have hsubI : ∀ k < N + 1, IntervalIntegrable f volume (a k) (a (k + 1)) := fun k hk ↦ by
    refine (hf.mono ?_).intervalIntegrable
    rw [uIcc_of_le (by simp [a]; linarith [hhN_pos])]
    exact Icc_subset_Icc (ha_mem k hk.le).1 (ha_mem (k + 1) hk).2
  have hint_eq : ∫ r in s..t, f r =
      ∑ k ∈ Finset.range (N + 1), ∫ r in a k..a (k + 1), f r := by
    rw [← ha0, ← haN]
    exact (intervalIntegral.sum_integral_adjacent_intervals hsubI).symm
  have hrsum_eq : hN_step • ∑ k ∈ Finset.range (N + 1), f (a k) =
      ∑ k ∈ Finset.range (N + 1), ∫ _ in a k..a (k + 1), f (a k) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiff : a (k + 1) - a k = hN_step := by simp [a]; ring
    rw [intervalIntegral.integral_const, hdiff]
  rw [dist_eq_norm, hrsum_eq, hint_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ‖(∫ _ in a k..a (k + 1), f (a k)) - ∫ r in a k..a (k + 1), f r‖ ≤
        (ε / (2 * (t - s))) * hN_step := fun k hk ↦ by
    have hk_lt : k < N + 1 := Finset.mem_range.1 hk
    have hale : a k ≤ a (k + 1) := by simp [a]; linarith [hhN_pos]
    have hdiff : a (k + 1) - a k = hN_step := by simp [a]; ring
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hsubI k hk_lt)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (t - s)))
      fun r hr ↦ ?_).trans_eq ?_
    · rw [Set.uIoc_of_le hale] at hr
      have hrI : r ∈ Icc s t :=
        ⟨(ha_mem k hk_lt.le).1.trans hr.1.le, hr.2.trans (ha_mem (k + 1) hk_lt).2⟩
      have hdist : dist (a k) r < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hr.1.le), neg_sub]
        linarith [hr.2]
      rw [← dist_eq_norm]
      exact (hδ (a k) (ha_mem k hk_lt.le) r hrI hdist).le
    · rw [hdiff, abs_of_nonneg hhN_pos.le, mul_comm]
  calc
    ‖∑ k ∈ Finset.range (N + 1),
        ((∫ _ in a k..a (k + 1), f (a k)) - ∫ r in a k..a (k + 1), f r)‖
      ≤ ∑ k ∈ Finset.range (N + 1),
          ‖(∫ _ in a k..a (k + 1), f (a k)) - ∫ r in a k..a (k + 1), f r‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (N + 1), (ε / (2 * (t - s))) * hN_step := Finset.sum_le_sum hterm
    _ = ε / 2 := by
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hN_step]
      field_simp [hlen.ne']
    _ < ε := half_lt_self hε

/-- **Minkowski's inequality for integrals (`thm:mink_integral_ineq`, conditional envelope
form)**: For `s ≤ t`, `p ≥ 1`, any pathwise-continuous process `z` dominated by `B ∈ L_p`, and
any pathwise-continuous envelope `C` satisfying `condLpNorm P m p (z r) ≤ᵐ[P] C r` for each
`r ∈ Icc s t`, `condLpNorm P m p (∫ r in s..t, z r) ≤ᵐ[P] fun ω ↦ ∫ r in s..t, C r ω`. -/
theorem condLpNorm_integral_le_of_bound {Ω E : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {s t p : ℝ} (hst : s ≤ t)
    (hp : 1 ≤ p) {z : ℝ → Ω → E}
    (hz_cont : ∀ ω, ContinuousOn (fun r ↦ z r ω) (Icc s t))
    (hz_meas : ∀ r ∈ Icc s t, AEStronglyMeasurable (z r) P)
    (hz_unc : AEStronglyMeasurable (Function.uncurry z) ((volume.restrict (Ioc s t)).prod P))
    {B : Ω → ℝ} (hB_mem : MemLp B (ENNReal.ofReal p) P)
    (hz_bd : ∀ r ∈ Icc s t, ∀ ω, ‖z r ω‖ ≤ B ω)
    {C : ℝ → Ω → ℝ}
    (hC_cont : ∀ᵐ ω ∂P, ContinuousOn (fun r ↦ C r ω) (Icc s t))
    (hC_bd : ∀ r ∈ Icc s t, condLpNorm P m p (z r) ≤ᵐ[P] C r) :
    condLpNorm P m p (fun ω ↦ ∫ r in s..t, z r ω) ≤ᵐ[P]
      fun ω ↦ ∫ r in s..t, C r ω := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp only [intervalIntegral.integral_same]
    exact (condLpNorm_zero (E := E) P (m := m) hp_pos).le
  have hlen : 0 < t - s := sub_pos.2 hlt
  have hB_nn : ∀ ω, 0 ≤ B ω := fun ω ↦ (norm_nonneg (z s ω)).trans (hz_bd s ⟨le_rfl, hlt.le⟩ ω)
  have hz_r_mem : ∀ r ∈ Icc s t, MemLp (z r) (ENNReal.ofReal p) P := fun r hr ↦ by
    refine hB_mem.mono' (hz_meas r hr) (ae_of_all P fun ω ↦ ?_)
    simpa [Real.norm_of_nonneg (hB_nn ω)] using hz_bd r hr ω
  let rPt : ℕ → ℕ → ℝ := fun N k ↦ s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))
  have hrPt_mem : ∀ N, ∀ k ∈ Finset.range (N + 1), rPt N k ∈ Icc s t := fun N k hk ↦ by
    have hk_le : (k : ℝ) ≤ N + 1 := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) (by positivity)), ?_⟩
    have hmul : (k : ℝ) * ((t - s) / (N + 1 : ℝ)) ≤ (N + 1 : ℝ) * ((t - s) / (N + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_right hk_le (by positivity)
    have htop : (N + 1 : ℝ) * ((t - s) / (N + 1 : ℝ)) = t - s := by field_simp
    linarith
  let S : ℕ → Ω → E := fun N ω ↦
    ((t - s) / (N + 1 : ℝ)) • ∑ k ∈ Finset.range (N + 1), z (rPt N k) ω
  let R : ℕ → Ω → ℝ := fun N ω ↦
    ((t - s) / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1), C (rPt N k) ω
  have hS_bd : ∀ N ω, ‖S N ω‖ ≤ (t - s) * B ω := fun N ω ↦ by
    dsimp [S]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (t - s) / (N + 1 : ℝ) * ‖∑ k ∈ Finset.range (N + 1), z (rPt N k) ω‖
        ≤ (t - s) / (N + 1 : ℝ) * ∑ k ∈ Finset.range (N + 1), ‖z (rPt N k) ω‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (t - s) / (N + 1 : ℝ) * ∑ _k ∈ Finset.range (N + 1), B ω :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k hk ↦ hz_bd _ (hrPt_mem N k hk) ω) (by positivity)
      _ = (t - s) * B ω := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hZ_bd : ∀ ω, ‖∫ r in s..t, z r ω‖ ≤ (t - s) * B ω := fun ω ↦ by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm hlt.le (f := fun r ↦ z r ω)
      (μ := volume)
    have hzi : IntervalIntegrable (fun r ↦ z r ω) volume s t :=
      (hz_cont ω).intervalIntegrable_of_Icc hlt.le
    have hle : ∫ r in s..t, ‖z r ω‖ ≤ ∫ _ in s..t, B ω := by
      refine intervalIntegral.integral_mono_on hlt.le hzi.norm intervalIntegrable_const ?_
      intro r hr; exact hz_bd r hr ω
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hnorm.trans hle
  have hS_mem : ∀ N, MemLp (S N) (ENNReal.ofReal p) P := fun N ↦
    (memLp_finset_sum_fun' _ _ fun k hk ↦ hz_r_mem _ (hrPt_mem N k hk)).const_smul _
  have hS_norm_p : ∀ N, Integrable (fun ω ↦ ‖S N ω‖ ^ p) P := fun N ↦
    integrable_norm_rpow' hp_pos (hS_mem N)
  have hZ_mem : MemLp (fun ω ↦ ∫ r in s..t, z r ω) (ENNReal.ofReal p) P := by
    refine (hB_mem.const_mul (t - s)).mono' ?_ (ae_of_all P fun ω ↦ ?_)
    · have heq : (fun ω ↦ ∫ r in s..t, z r ω) = fun ω ↦ ∫ r in Ioc s t, z r ω := by
        ext ω; exact intervalIntegral.integral_of_le hlt.le
      rw [heq]
      exact (hz_unc.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
    · exact hZ_bd ω
  have hZ_norm_p : Integrable (fun ω ↦ ‖∫ r in s..t, z r ω‖ ^ p) P :=
    integrable_norm_rpow' hp_pos hZ_mem
  have hS_ae_le : ∀ᵐ ω ∂P, ∀ N : ℕ, condLpNorm P m p (S N) ω ≤ R N ω := by
    rw [ae_all_iff]
    intro N
    have hsmul := condLpNorm_const_smul (P := P) (m := m) hp_pos (c := (t - s) / (N + 1 : ℝ))
      (by positivity) (X := fun ω ↦ ∑ k ∈ Finset.range (N + 1), z (rPt N k) ω)
    have hsum := condLpNorm_sum_le hm hp (Finset.range (N + 1)) (fun k ω ↦ z (rPt N k) ω)
      (fun k hk ↦ hz_r_mem _ (hrPt_mem N k hk))
    have hpt : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (N + 1),
        condLpNorm P m p (z (rPt N k)) ω ≤ C (rPt N k) ω := by
      rw [Finset.eventually_all]
      exact fun k hk ↦ hC_bd _ (hrPt_mem N k hk)
    filter_upwards [hsmul, hsum, hpt] with ω hω₁ hω₂ hω₃
    have hSω : condLpNorm P m p (S N) ω = ((t - s) / (N + 1 : ℝ)) *
        condLpNorm P m p (fun ω' ↦ ∑ k ∈ Finset.range (N + 1), z (rPt N k) ω') ω := hω₁
    rw [hSω]
    exact mul_le_mul_of_nonneg_left (hω₂.trans (Finset.sum_le_sum hω₃)) (by positivity)
  have hL1_norm : Tendsto (fun N : ℕ ↦
      ∫ ω, ‖‖S N ω‖ ^ p - ‖∫ r in s..t, z r ω‖ ^ p‖ ∂P) atTop (𝓝 0) := by
    have hB_pow : Integrable (fun ω ↦ ((t - s) * B ω) ^ p) P := by
      refine (integrable_norm_rpow' hp_pos (hB_mem.const_mul (t - s))).congr
        (ae_of_all P fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg hlen.le (hB_nn ω))]
    have hdom_int : Integrable (fun ω ↦ 2 * ((t - s) * B ω) ^ p) P := hB_pow.const_mul 2
    have hlim0 : Tendsto (fun N : ℕ ↦ ∫ ω, ‖‖S N ω‖ ^ p - ‖∫ r in s..t, z r ω‖ ^ p‖ ∂P)
        atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * ((t - s) * B ω) ^ p)
        (fun N ↦ ((hS_norm_p N).sub hZ_norm_p).norm.aestronglyMeasurable) hdom_int
        (fun N ↦ ae_of_all P fun ω ↦ ?_) (ae_of_all P fun ω ↦ ?_)
      · rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_le]
        have h1 : ‖S N ω‖ ^ p ≤ ((t - s) * B ω) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (hS_bd N ω) hp_pos.le
        have h2 : ‖∫ r in s..t, z r ω‖ ^ p ≤ ((t - s) * B ω) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (hZ_bd ω) hp_pos.le
        have h3 : 0 ≤ ‖S N ω‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
        have h4 : 0 ≤ ‖∫ r in s..t, z r ω‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
        constructor <;> linarith
      · have hS_tend := tendsto_riemannSum_integral hlt (hz_cont ω)
        have hpow_tend : Tendsto (fun N : ℕ ↦ ‖S N ω‖ ^ p) atTop
            (𝓝 (‖∫ r in s..t, z r ω‖ ^ p)) :=
          (hS_tend.norm.rpow_const (Or.inr hp_pos.le))
        simpa using (hpow_tend.sub (tendsto_const_nhds (x := ‖∫ r in s..t, z r ω‖ ^ p))).norm
    simpa using hlim0
  have heLp_ce : Tendsto (fun N : ℕ ↦
      eLpNorm (fun ω ↦ P[fun ω' ↦ ‖S N ω'‖ ^ p | m] ω -
        P[fun ω' ↦ ‖∫ r in s..t, z r ω'‖ ^ p | m] ω) 1 P) atTop (𝓝 0) := by
    have hle_seq : ∀ N : ℕ,
        eLpNorm (fun ω ↦ P[fun ω' ↦ ‖S N ω'‖ ^ p | m] ω -
          P[fun ω' ↦ ‖∫ r in s..t, z r ω'‖ ^ p | m] ω) 1 P ≤
          ENNReal.ofReal (∫ ω, ‖‖S N ω‖ ^ p - ‖∫ r in s..t, z r ω‖ ^ p‖ ∂P) := by
      intro N
      have hsub_ae : (fun ω ↦ P[fun ω' ↦ ‖S N ω'‖ ^ p | m] ω -
          P[fun ω' ↦ ‖∫ r in s..t, z r ω'‖ ^ p | m] ω) =ᵐ[P]
          P[fun ω' ↦ ‖S N ω'‖ ^ p - ‖∫ r in s..t, z r ω'‖ ^ p | m] :=
        (condExp_sub (hS_norm_p N) hZ_norm_p m).symm
      have hint_ce : Integrable
          (P[fun ω' ↦ ‖S N ω'‖ ^ p - ‖∫ r in s..t, z r ω'‖ ^ p | m]) P :=
        integrable_condExp
      rw [eLpNorm_congr_ae hsub_ae, eLpNorm_one_eq_lintegral_eNorm hint_ce.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint_ce]
      exact ENNReal.ofReal_le_ofReal
        (integral_norm_condExp_le (fun ω' ↦ ‖S N ω'‖ ^ p - ‖∫ r in s..t, z r ω'‖ ^ p))
    have hzero : Tendsto (fun N : ℕ ↦
        ENNReal.ofReal (∫ ω, ‖‖S N ω‖ ^ p - ‖∫ r in s..t, z r ω‖ ^ p‖ ∂P)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hL1_norm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ bot_le) hle_seq
  have hInMeas := tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero heLp_ce
  rcases hInMeas.exists_seq_tendsto_ae with ⟨ns, hns_mono, hns_ae⟩
  filter_upwards [hns_ae, hS_ae_le, hC_cont] with ω hω_lim hω_le hω_C
  have hcond_lim : Tendsto (fun j ↦ condLpNorm P m p (S (ns j)) ω) atTop
      (𝓝 (condLpNorm P m p (fun ω' ↦ ∫ r in s..t, z r ω') ω)) := by
    have hcont_pow : Continuous (fun x : ℝ ↦ (max 0 x) ^ (1 / p)) :=
      (continuous_const.max continuous_id).rpow_const (fun _ ↦ Or.inr (by positivity))
    exact (hcont_pow.tendsto _).comp hω_lim
  have hR_lim : Tendsto (fun j ↦ R (ns j) ω) atTop (𝓝 (∫ r in s..t, C r ω)) :=
    (tendsto_riemannSum_integral hlt hω_C).comp hns_mono.tendsto_atTop
  exact le_of_tendsto_of_tendsto' hcond_lim hR_lim fun j ↦ hω_le (ns j)

/-- Regular-conditional-kernel `L_p` norm on a standard Borel space `Ω`, giving a canonical
path-integrable representative of `condLpNorm P m p`. -/
noncomputable def condKernelLpNorm {Ω E : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [NormedAddCommGroup E] (P : Measure Ω) [IsFiniteMeasure P]
    (p : ℝ) (X : Ω → E) (ω : Ω) : ℝ :=
  lpNorm (ProbabilityTheory.condExpKernel P m ω) p X

lemma condLpNorm_ae_eq_condKernelLpNorm {Ω E : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {p : ℝ} (hp : 0 < p) {X : Ω → E}
    (hX : MemLp X (ENNReal.ofReal p) P) :
    condLpNorm P m p X =ᵐ[P] condKernelLpNorm m P p X := by
  have hint : Integrable (fun ω ↦ ‖X ω‖ ^ p) P := integrable_norm_rpow' hp hX
  have hker := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hm hint
  filter_upwards [condLpNorm_eq_of_nonneg (P := P) (m := m) p X, hker] with ω hω₁ hω₂
  change condLpNorm P m p X ω = (∫ y, ‖X y‖ ^ p ∂(ProbabilityTheory.condExpKernel P m ω)) ^ (1 / p)
  rw [← hω₁, hω₂]

lemma continuousOn_condKernelLpNorm {Ω E : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] {s t p : ℝ} (hst : s ≤ t) (hp : 1 ≤ p)
    {z : ℝ → Ω → E} (hz_cont : ∀ ω', ContinuousOn (fun r ↦ z r ω') (Icc s t))
    (hz_meas : ∀ r ∈ Icc s t, StronglyMeasurable (z r))
    {B : Ω → ℝ} (hB_mem : MemLp B (ENNReal.ofReal p) P)
    (hz_bd : ∀ r ∈ Icc s t, ∀ ω', ‖z r ω'‖ ≤ B ω') :
    ∀ᵐ ω ∂P, ContinuousOn (fun r ↦ condKernelLpNorm m P p (z r) ω) (Icc s t) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hB_nn : ∀ ω', 0 ≤ B ω' := fun ω' ↦ (norm_nonneg (z s ω')).trans (hz_bd s ⟨le_rfl, hst⟩ ω')
  have hBp_int : Integrable (fun ω' ↦ B ω' ^ p) P := by
    refine (integrable_norm_rpow' hp_pos hB_mem).congr (ae_of_all P fun ω' ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hB_nn ω')]
  filter_upwards [hBp_int.condExpKernel_ae (m := m)] with ω hB_ker
  have hint_ker : ContinuousOn
      (fun r ↦ ∫ ω', ‖z r ω'‖ ^ p ∂(ProbabilityTheory.condExpKernel P m ω)) (Icc s t) := by
    intro r hr
    refine continuousWithinAt_of_dominated (F := fun r' ω' ↦ ‖z r' ω'‖ ^ p)
      (bound := fun ω' ↦ B ω' ^ p)
      (eventually_nhdsWithin_of_forall fun r' hr' ↦
        ((hz_meas r' hr').norm.measurable.pow_const p).stronglyMeasurable.aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun r' hr' ↦ ae_of_all _ fun ω' ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hz_bd r' hr' ω') hp_pos.le)
      hB_ker
      (ae_of_all _ fun ω' ↦ (hz_cont ω' r hr).norm.rpow_const (Or.inr hp_pos.le))
  exact hint_ker.rpow_const fun _ _ ↦ Or.inr (by positivity)

/-- **Minkowski's inequality for integrals (`thm:mink_integral_ineq`, regular conditional kernel
form)**: For `s ≤ t`, `p ≥ 1`, and a jointly strongly measurable pathwise-continuous process `z`
dominated by `B ∈ L_p`,
`condKernelLpNorm m P p (∫ r in s..t, z r) ≤ᵐ[P] ∫ r in s..t, condKernelLpNorm m P p (z r)`. -/
theorem condKernelLpNorm_integral_le {Ω E : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {s t p : ℝ} (hst : s ≤ t) (hp : 1 ≤ p) {z : ℝ → Ω → E}
    (hz_cont : ∀ ω', ContinuousOn (fun r ↦ z r ω') (Icc s t))
    (hz_unc : StronglyMeasurable (Function.uncurry z))
    {B : Ω → ℝ} (hB_mem : MemLp B (ENNReal.ofReal p) P)
    (hz_bd : ∀ r ∈ Icc s t, ∀ ω', ‖z r ω'‖ ≤ B ω') :
    ∀ᵐ ω ∂P, condKernelLpNorm m P p (fun ω' ↦ ∫ r in s..t, z r ω') ω ≤
      ∫ r in s..t, condKernelLpNorm m P p (z r) ω := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hz_meas : ∀ r ∈ Icc s t, StronglyMeasurable (z r) := fun r _ ↦
    hz_unc.comp_measurable (measurable_const.prodMk measurable_id)
  have hB_nn : ∀ ω', 0 ≤ B ω' := fun ω' ↦ (norm_nonneg (z s ω')).trans (hz_bd s ⟨le_rfl, hst⟩ ω')
  have hBp_int : Integrable (fun ω' ↦ B ω' ^ p) P := by
    refine (integrable_norm_rpow' hp_pos hB_mem).congr (ae_of_all P fun ω' ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hB_nn ω')]
  filter_upwards [continuousOn_condKernelLpNorm hst hp hz_cont hz_meas hB_mem hz_bd,
    hBp_int.condExpKernel_ae (m := m),
    ae_of_ae_trim hm
      (ProbabilityTheory.aestronglyMeasurable_trim_condExpKernel hm hB_mem.aestronglyMeasurable)]
    with ω hω_cont hB_ker hB_meas
  let Q : Measure Ω := ProbabilityTheory.condExpKernel P m ω
  have hB_Q_meas : AEStronglyMeasurable B Q :=
    (hB_mem.aestronglyMeasurable.stronglyMeasurable_mk).aestronglyMeasurable.congr hB_meas.symm
  have hB_ker' : Integrable (fun ω' ↦ ‖B ω'‖ ^ p) Q :=
    hB_ker.congr (ae_of_all Q fun ω' ↦ by dsimp only; rw [Real.norm_of_nonneg (hB_nn ω')])
  have hB_Q_mem : MemLp B (ENNReal.ofReal p) Q := memLp_iff_lpNorm_lt_top hp_pos hB_Q_meas hB_ker'
  have hz_r_lp : ∀ r ∈ Ioc s t, MemLp (z r) (ENNReal.ofReal p) Q := fun r hr ↦ by
    refine hB_Q_mem.mono' (hz_meas r ⟨hr.1.le, hr.2⟩).aestronglyMeasurable (ae_of_all Q fun ω' ↦ ?_)
    simpa [Real.norm_of_nonneg (hB_nn ω')] using hz_bd r ⟨hr.1.le, hr.2⟩ ω'
  have hz_lp : MemLp (fun ω' ↦ ∫ r in s..t, z r ω') (ENNReal.ofReal p) Q := by
    refine (hB_Q_mem.const_mul (t - s)).mono' ?_ (ae_of_all Q fun ω' ↦ ?_)
    · have heq : (fun ω' ↦ ∫ r in s..t, z r ω') = fun ω' ↦ ∫ r in Ioc s t, z r ω' := by
        ext ω'; exact intervalIntegral.integral_of_le hst
      rw [heq]
      exact (hz_unc.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
    · have hnorm := intervalIntegral.norm_integral_le_integral_norm hst (f := fun r ↦ z r ω')
        (μ := volume)
      have hzi : IntervalIntegrable (fun r ↦ z r ω') volume s t :=
        (hz_cont ω').intervalIntegrable_of_Icc hst
      have hle : ∫ r in s..t, ‖z r ω'‖ ≤ ∫ _ in s..t, B ω' := by
        refine intervalIntegral.integral_mono_on hst hzi.norm intervalIntegrable_const ?_
        intro r hr; exact hz_bd r hr ω'
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hnorm.trans hle
  exact lpNorm_integral_le hst hp hz_unc.aestronglyMeasurable
    (ae_of_all Q fun ω' ↦ (hz_cont ω').intervalIntegrable_of_Icc hst)
    hz_lp hz_r_lp (hω_cont.intervalIntegrable_of_Icc hst)

end ConditionalLp

section ConditionalAndGlobalEstimates

/-- **Conditional expectation `L_p` contraction (`thm:cond_lp_estimate`)**: Conditional
expectation is a contraction in `L_p` for `p ≥ 1`: `lpNorm P p (P[Z | m]) ≤ lpNorm P p Z`. -/
theorem lpNorm_condExp_le {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P : Measure Ω}
    (_hm : m ≤ m₀) {p : ℝ} (hp : 1 ≤ p) {Z : Ω → E} (hZ : MemLp Z (ENNReal.ofReal p) P) :
    lpNorm P p (P[Z | m]) ≤ lpNorm P p Z := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hce_mem : MemLp (P[Z | m]) (ENNReal.ofReal p) P := hZ.condExp hp_enn
  rw [lpNorm_eq_eLpNorm_toReal hp_pos hce_mem, lpNorm_eq_eLpNorm_toReal hp_pos hZ]
  exact ENNReal.toReal_mono hZ.eLpNorm_lt_top.ne (eLpNorm_condExp_le_eLpNorm Z hp_enn)

private lemma integral_inner_le_lpNorm_mul {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} {A B : Ω → E}
    (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    |∫ ω, ⟪A ω, B ω⟫_ℝ ∂P| ≤ lpNorm P 2 A * lpNorm P 2 B := by
  have hconj : (2 : ℝ).HolderConjugate 2 :=
    (Real.holderConjugate_iff_eq_conjExponent one_lt_two).2 (by norm_num)
  have hAn : MemLp (fun ω ↦ ‖A ω‖) (ENNReal.ofReal 2) P := by simpa using hA.norm
  have hBn : MemLp (fun ω ↦ ‖B ω‖) (ENNReal.ofReal 2) P := by simpa using hB.norm
  have hint : Integrable (fun ω ↦ ⟪A ω, B ω⟫_ℝ) P := hA.integrable_inner hB
  have hhol := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all P fun _ ↦ norm_nonneg _) (ae_of_all P fun _ ↦ norm_nonneg _) hAn hBn
  have hAB : Integrable (fun ω ↦ ‖A ω‖ * ‖B ω‖) P := by
    have : ENNReal.HolderTriple (ENNReal.ofReal 2) (ENNReal.ofReal 2) 1 :=
      ⟨by rw [← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity), inv_one]; norm_num⟩
    exact hAn.integrable_mul hBn
  calc
    |∫ ω, ⟪A ω, B ω⟫_ℝ ∂P|
      = ‖∫ ω, ⟪A ω, B ω⟫_ℝ ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖⟪A ω, B ω⟫_ℝ‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖A ω‖ * ‖B ω‖ ∂P := by
        refine integral_mono hint.norm hAB fun ω ↦ ?_
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (A ω) (B ω)
    _ ≤ (∫ ω, ‖A ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) *
          (∫ ω, ‖B ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := hhol
    _ = lpNorm P 2 A * lpNorm P 2 B := rfl

/-- **Global `L_2` orthogonal-decomposition estimate (`thm:globalestimatetrick`)**: For
`X, Y, Z ∈ L_2(P; E)` on a real Hilbert space `E` with `Z` measurable wrt `m ≤ m₀` and constants
`c, h > 0`, `lpNorm P 2 (X + Y)^2 ≤ lpNorm P 2 X^2 + 2 ‖X - P[X|m]‖_{L_2} ‖Y - Z‖_{L_2}`
`+ (c / h) ‖P[X|m]‖_{L_2}^2 + (1 + h / c) ‖Y‖_{L_2}^2`. -/
theorem lpNorm_add_sq_trick {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    {X Y Z : Ω → E} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P)
    (hZ_m : AEStronglyMeasurable[m] Z P) :
    lpNorm P 2 (fun ω ↦ X ω + Y ω) ^ 2 ≤
      lpNorm P 2 X ^ 2 +
        2 * lpNorm P 2 (fun ω ↦ X ω - P[X | m] ω) * lpNorm P 2 (fun ω ↦ Y ω - Z ω) +
        (c / h) * lpNorm P 2 (P[X | m]) ^ 2 + (1 + h / c) * lpNorm P 2 Y ^ 2 := by
  have hceX : MemLp (P[X | m]) 2 P := hX.condExp one_le_two
  have hXce : MemLp (fun ω ↦ X ω - P[X | m] ω) 2 P := hX.sub hceX
  have hYZ : MemLp (fun ω ↦ Y ω - Z ω) 2 P := hY.sub hZ
  have horth : ∫ ω, ⟪X ω - P[X | m] ω, Z ω⟫_ℝ ∂P = 0 := by
    have h1 := hX.integrable_inner (𝕜 := ℝ) hZ
    have h2 := hceX.integrable_inner (𝕜 := ℝ) hZ
    have heq : ∫ ω, ⟪P[X | m] ω, Z ω⟫_ℝ ∂P = ∫ ω, ⟪X ω, Z ω⟫_ℝ ∂P :=
      ProbabilityTheory.integral_condExp_inner_eq hm hX hZ hZ_m
    have hsub : (fun ω ↦ ⟪X ω - P[X | m] ω, Z ω⟫_ℝ) =
        fun ω ↦ ⟪X ω, Z ω⟫_ℝ - ⟪P[X | m] ω, Z ω⟫_ℝ := by
      ext ω; exact inner_sub_left (X ω) (P[X | m] ω) (Z ω)
    rw [hsub, integral_sub h1 h2, heq, sub_self]
  have hsplit : ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂P =
      ∫ ω, ⟪X ω - P[X | m] ω, Y ω - Z ω⟫_ℝ ∂P + ∫ ω, ⟪P[X | m] ω, Y ω⟫_ℝ ∂P := by
    have hpt : (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) =
        fun ω ↦ (⟪X ω - P[X | m] ω, Y ω - Z ω⟫_ℝ + ⟪X ω - P[X | m] ω, Z ω⟫_ℝ) +
          ⟪P[X | m] ω, Y ω⟫_ℝ := by
      ext ω; rw [inner_sub_right, inner_sub_left, inner_sub_left]; ring
    have hint1 : Integrable (fun ω ↦ ⟪X ω - P[X | m] ω, Y ω - Z ω⟫_ℝ) P :=
      hXce.integrable_inner (𝕜 := ℝ) hYZ
    have hint2 : Integrable (fun ω ↦ ⟪X ω - P[X | m] ω, Z ω⟫_ℝ) P :=
      hXce.integrable_inner (𝕜 := ℝ) hZ
    have hint12 : Integrable
        (fun ω ↦ ⟪X ω - P[X | m] ω, Y ω - Z ω⟫_ℝ + ⟪X ω - P[X | m] ω, Z ω⟫_ℝ) P :=
      hint1.add hint2
    have hint3 : Integrable (fun ω ↦ ⟪P[X | m] ω, Y ω⟫_ℝ) P :=
      hceX.integrable_inner (𝕜 := ℝ) hY
    rw [hpt, integral_add hint12 hint3, integral_add hint1 hint2, horth, add_zero]
  have hcs1 : ∫ ω, ⟪X ω - P[X | m] ω, Y ω - Z ω⟫_ℝ ∂P ≤
      lpNorm P 2 (fun ω ↦ X ω - P[X | m] ω) * lpNorm P 2 (fun ω ↦ Y ω - Z ω) :=
    (le_abs_self _).trans (integral_inner_le_lpNorm_mul hXce hYZ)
  have hcs2 : ∫ ω, ⟪P[X | m] ω, Y ω⟫_ℝ ∂P ≤ lpNorm P 2 (P[X | m]) * lpNorm P 2 Y :=
    (le_abs_self _).trans (integral_inner_le_lpNorm_mul hceX hY)
  have hyoung : 2 * (lpNorm P 2 (P[X | m]) * lpNorm P 2 Y) ≤
      (c / h) * lpNorm P 2 (P[X | m]) ^ 2 + (h / c) * lpNorm P 2 Y ^ 2 := by
    have hsq : 0 ≤ (√(c / h) * lpNorm P 2 (P[X | m]) - √(h / c) * lpNorm P 2 Y) ^ 2 :=
      sq_nonneg _
    have hch : √(c / h) * √(h / c) = 1 := by
      rw [← Real.sqrt_mul (div_pos hc hh).le, show (c / h) * (h / c) = 1 by field_simp,
        Real.sqrt_one]
    have h1 : (√(c / h)) ^ 2 = c / h := Real.sq_sqrt (div_pos hc hh).le
    have h2 : (√(h / c)) ^ 2 = h / c := Real.sq_sqrt (div_pos hh hc).le
    rw [sub_sq, mul_pow, mul_pow, h1, h2] at hsq
    have hprod : 2 * (√(c / h) * lpNorm P 2 (P[X | m])) * (√(h / c) * lpNorm P 2 Y) =
        2 * (lpNorm P 2 (P[X | m]) * lpNorm P 2 Y) := by
      linear_combination 2 * lpNorm P 2 (P[X | m]) * lpNorm P 2 Y * hch
    linarith
  have hexp : lpNorm P 2 (fun ω ↦ X ω + Y ω) ^ 2 =
      lpNorm P 2 X ^ 2 + 2 * ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂P + lpNorm P 2 Y ^ 2 := by
    rw [lpNorm_sq_eq_integral, lpNorm_sq_eq_integral, lpNorm_sq_eq_integral]
    have hpt : (fun ω ↦ ‖X ω + Y ω‖ ^ 2) =
        fun ω ↦ (‖X ω‖ ^ 2 + 2 * ⟪X ω, Y ω⟫_ℝ) + ‖Y ω‖ ^ 2 := by
      ext ω; rw [norm_add_sq_real]
    have hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := hX.integrable_norm_pow two_ne_zero
    have hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY.integrable_norm_pow two_ne_zero
    have hXY : Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) P := hX.integrable_inner (𝕜 := ℝ) hY
    have h12 : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + 2 * ⟪X ω, Y ω⟫_ℝ) P := hX2.add (hXY.const_mul 2)
    rw [hpt, integral_add h12 hY2, integral_add hX2 (hXY.const_mul 2), integral_const_mul]
  linarith

end ConditionalAndGlobalEstimates

section OperatorMomentBounds

private lemma memLp_norm_rpow_two {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ} (hp : 0 < p) {X : Ω → E}
    (hX : MemLp X (ENNReal.ofReal (2 * p)) P) :
    MemLp (fun ω ↦ ‖X ω‖ ^ p) (ENNReal.ofReal 2) P := by
  refine memLp_iff_lpNorm_lt_top (by norm_num)
    (hX.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable ?_
  have heq : (fun ω ↦ ‖‖X ω‖ ^ p‖ ^ (2 : ℝ)) = fun ω ↦ ‖X ω‖ ^ (2 * p) := by
    ext ω; rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
      ← Real.rpow_mul (norm_nonneg _), mul_comm]
  rw [heq]; exact integrable_norm_rpow' (by positivity) hX

private lemma integrable_norm_mul_norm_rpow {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {P : Measure Ω} {p : ℝ} (hp : 0 < p)
    {A : Ω → E} {B : Ω → F} (hA : MemLp A (ENNReal.ofReal (2 * p)) P)
    (hB : MemLp B (ENNReal.ofReal (2 * p)) P) :
    Integrable (fun ω ↦ (‖A ω‖ * ‖B ω‖) ^ p) P := by
  have heq : (fun ω ↦ (‖A ω‖ * ‖B ω‖) ^ p) = fun ω ↦ ‖A ω‖ ^ p * ‖B ω‖ ^ p := by
    ext ω; exact Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  rw [heq]
  have : ENNReal.HolderTriple (ENNReal.ofReal 2) (ENNReal.ofReal 2) 1 :=
    ⟨by rw [← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), inv_one]; norm_num⟩
  exact (memLp_norm_rpow_two hp hA).integrable_mul (memLp_norm_rpow_two hp hB)

private lemma lpNorm_const_mul_nonneg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    lpNorm P p (fun ω ↦ c * f ω) = c * (∫ ω, (f ω) ^ p ∂P) ^ (1 / p) := by
  change (∫ ω, ‖c * f ω‖ ^ p ∂P) ^ (1 / p) = c * (∫ ω, (f ω) ^ p ∂P) ^ (1 / p)
  have heq : (fun ω ↦ ‖c * f ω‖ ^ p) = fun ω ↦ c ^ p * (f ω) ^ p := by
    ext ω; rw [Real.norm_of_nonneg (mul_nonneg hc (hf ω)), Real.mul_rpow hc (hf ω)]
  rw [heq, integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg hc p)
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (hf ω) _),
    one_div, Real.rpow_rpow_inv hc hp.ne']

/-- Cauchy–Schwarz inequality in `L_p` for norms: for `p > 0`,
`lpNorm P p (‖A‖ * ‖B‖) ≤ lpNorm P (2 * p) A * lpNorm P (2 * p) B`. -/
lemma lpNorm_norm_mul_norm_le {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {P : Measure Ω} {p : ℝ} (hp : 0 < p) {A : Ω → E} {B : Ω → F}
    (hA : MemLp A (ENNReal.ofReal (2 * p)) P) (hB : MemLp B (ENNReal.ofReal (2 * p)) P) :
    (∫ ω, (‖A ω‖ * ‖B ω‖) ^ p ∂P) ^ (1 / p) ≤ lpNorm P (2 * p) A * lpNorm P (2 * p) B := by
  have hconj : (2 : ℝ).HolderConjugate 2 :=
    (Real.holderConjugate_iff_eq_conjExponent one_lt_two).2 (by norm_num)
  have hhol := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all P fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (ae_of_all P fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (memLp_norm_rpow_two hp hA) (memLp_norm_rpow_two hp hB)
  have hint_eq : (fun ω ↦ (‖A ω‖ * ‖B ω‖) ^ p) = fun ω ↦ ‖A ω‖ ^ p * ‖B ω‖ ^ p := by
    ext ω; exact Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  have hA2p : (fun ω ↦ (‖A ω‖ ^ p) ^ (2 : ℝ)) = fun ω ↦ ‖A ω‖ ^ (2 * p) := by
    ext ω; rw [← Real.rpow_mul (norm_nonneg _), mul_comm]
  have hB2p : (fun ω ↦ (‖B ω‖ ^ p) ^ (2 : ℝ)) = fun ω ↦ ‖B ω‖ ^ (2 * p) := by
    ext ω; rw [← Real.rpow_mul (norm_nonneg _), mul_comm]
  rw [hint_eq]; rw [hA2p, hB2p] at hhol
  have hrpow := Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (norm_nonneg _) p))
    hhol (by positivity : 0 ≤ 1 / p)
  have hmul : (((∫ ω, ‖A ω‖ ^ (2 * p) ∂P) ^ (1 / (2 : ℝ))) *
      ((∫ ω, ‖B ω‖ ^ (2 * p) ∂P) ^ (1 / (2 : ℝ)))) ^ (1 / p) =
      lpNorm P (2 * p) A * lpNorm P (2 * p) B := by
    have hnnA : 0 ≤ (∫ ω, ‖A ω‖ ^ (2 * p) ∂P) ^ (1 / (2 : ℝ)) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    have hnnB : 0 ≤ (∫ ω, ‖B ω‖ ^ (2 * p) ∂P) ^ (1 / (2 : ℝ)) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    rw [Real.mul_rpow hnnA hnnB,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    have hexp : (1 / (2 : ℝ)) * (1 / p) = 1 / (2 * p) := by ring
    rw [hexp]; rfl
  exact hrpow.trans_eq hmul

/-- **Lipschitz linear-operator moment estimate (`thm:M2_lip_estimate`)**: For an `M₂`-Lipschitz
linear-operator map `T : E → (F →L[ℝ] G)` and `p > 0`,
`‖(T(X₁) - T(X₂)) Y‖_{L_p} ≤ M₂ ‖X₁ - X₂‖_{L_{2p}} ‖Y‖_{L_{2p}}`. -/
theorem lpNorm_linearMap_sub_mul_le {Ω E F G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {P : Measure Ω} {p M₂ : ℝ} (hp : 0 < p)
    (hM₂ : 0 ≤ M₂) {T : E → (F →L[ℝ] G)} (hT : ∀ x y, ‖T x - T y‖ ≤ M₂ * ‖x - y‖)
    {X₁ X₂ : Ω → E} {Y : Ω → F}
    (hX : MemLp (fun ω ↦ X₁ ω - X₂ ω) (ENNReal.ofReal (2 * p)) P)
    (hY : MemLp Y (ENNReal.ofReal (2 * p)) P)
    (hm : AEStronglyMeasurable (fun ω ↦ (T (X₁ ω) - T (X₂ ω)) (Y ω)) P) :
    lpNorm P p (fun ω ↦ (T (X₁ ω) - T (X₂ ω)) (Y ω)) ≤
      M₂ * lpNorm P (2 * p) (fun ω ↦ X₁ ω - X₂ ω) * lpNorm P (2 * p) Y := by
  have hprod_int := integrable_norm_mul_norm_rpow hp hX hY
  have hle := lpNorm_le_of_norm_le_ae (E := G) (F := ℝ) hp
    (X := fun ω ↦ (T (X₁ ω) - T (X₂ ω)) (Y ω))
    (Y := fun ω ↦ M₂ * (‖X₁ ω - X₂ ω‖ * ‖Y ω‖)) (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hM₂ (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
      calc
        ‖(T (X₁ ω) - T (X₂ ω)) (Y ω)‖ ≤ ‖T (X₁ ω) - T (X₂ ω)‖ * ‖Y ω‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M₂ * ‖X₁ ω - X₂ ω‖) * ‖Y ω‖ :=
          mul_le_mul_of_nonneg_right (hT (X₁ ω) (X₂ ω)) (norm_nonneg _)
        _ = M₂ * (‖X₁ ω - X₂ ω‖ * ‖Y ω‖) := by ring)
    ((hprod_int.const_mul (M₂ ^ p)).congr (ae_of_all P fun ω ↦ by
      dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg hM₂ (mul_nonneg (norm_nonneg _) (norm_nonneg _))),
        Real.mul_rpow hM₂ (mul_nonneg (norm_nonneg _) (norm_nonneg _))])) hm
  have hrhs := lpNorm_const_mul_nonneg_eq (P := P) hp hM₂
    (fun ω ↦ ‖X₁ ω - X₂ ω‖ * ‖Y ω‖) (fun ω ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    lpNorm P p (fun ω ↦ (T (X₁ ω) - T (X₂ ω)) (Y ω))
      ≤ M₂ * (∫ ω, (‖X₁ ω - X₂ ω‖ * ‖Y ω‖) ^ p ∂P) ^ (1 / p) := hle.trans_eq hrhs
    _ ≤ M₂ * (lpNorm P (2 * p) (fun ω ↦ X₁ ω - X₂ ω) * lpNorm P (2 * p) Y) :=
        mul_le_mul_of_nonneg_left (lpNorm_norm_mul_norm_le hp hX hY) hM₂
    _ = M₂ * lpNorm P (2 * p) (fun ω ↦ X₁ ω - X₂ ω) * lpNorm P (2 * p) Y := by ring

/-- Hessian specialization of `thm:M2_lip_estimate`. -/
lemma lpNorm_hessian_sub_mul_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p M₂ : ℝ} (hp : 0 < p) {f : Euc d → ℝ} (hf : HasLipschitzHessian M₂ f)
    {X₁ X₂ Y : Ω → Euc d}
    (hX₁ : AEStronglyMeasurable X₁ P) (hX₂ : AEStronglyMeasurable X₂ P)
    (hX : MemLp (fun ω ↦ X₁ ω - X₂ ω) (ENNReal.ofReal (2 * p)) P)
    (hY : MemLp Y (ENNReal.ofReal (2 * p)) P)
    (hcont : Continuous (hessianOperator f)) :
    lpNorm P p (fun ω ↦ (hessianOperator f (X₁ ω) - hessianOperator f (X₂ ω)) (Y ω)) ≤
      M₂ * lpNorm P (2 * p) (fun ω ↦ X₁ ω - X₂ ω) * lpNorm P (2 * p) Y :=
  lpNorm_linearMap_sub_mul_le hp hf.hM₂ hf.lipHess hX hY
    (aestronglyMeasurable_clm_apply
      ((hcont.comp_aestronglyMeasurable hX₁).sub (hcont.comp_aestronglyMeasurable hX₂))
      hY.aestronglyMeasurable)

/-- **Bounded bilinear-operator moment estimate (`thm:M3_lip_estimate`, part 1)**: For an
`M₂`-bounded bilinear-operator map `T : E → (F →L[ℝ] (F →L[ℝ] G))` and `p > 0`,
`‖T(X₁)(Y₁, Y₂)‖_{L_p} ≤ M₂ ‖Y₁‖_{L_{2p}} ‖Y₂‖_{L_{2p}}`. -/
theorem lpNorm_bilinearMap_apply_le {Ω E F G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {P : Measure Ω} {p M₂ : ℝ} (hp : 0 < p)
    (hM₂ : 0 ≤ M₂) {T : E → (F →L[ℝ] (F →L[ℝ] G))} (hT : ∀ x, ‖T x‖ ≤ M₂)
    {X₁ : Ω → E} {Y₁ Y₂ : Ω → F}
    (hY₁ : MemLp Y₁ (ENNReal.ofReal (2 * p)) P) (hY₂ : MemLp Y₂ (ENNReal.ofReal (2 * p)) P)
    (hm : AEStronglyMeasurable (fun ω ↦ T (X₁ ω) (Y₁ ω) (Y₂ ω)) P) :
    lpNorm P p (fun ω ↦ T (X₁ ω) (Y₁ ω) (Y₂ ω)) ≤
      M₂ * lpNorm P (2 * p) Y₁ * lpNorm P (2 * p) Y₂ := by
  have hprod_int := integrable_norm_mul_norm_rpow hp hY₁ hY₂
  have hle := lpNorm_le_of_norm_le_ae (E := G) (F := ℝ) hp
    (X := fun ω ↦ T (X₁ ω) (Y₁ ω) (Y₂ ω)) (Y := fun ω ↦ M₂ * (‖Y₁ ω‖ * ‖Y₂ ω‖))
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hM₂ (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
      calc
        ‖T (X₁ ω) (Y₁ ω) (Y₂ ω)‖ ≤ ‖T (X₁ ω) (Y₁ ω)‖ * ‖Y₂ ω‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖T (X₁ ω)‖ * ‖Y₁ ω‖) * ‖Y₂ ω‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M₂ * ‖Y₁ ω‖) * ‖Y₂ ω‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hT (X₁ ω)) (norm_nonneg _)) (norm_nonneg _)
        _ = M₂ * (‖Y₁ ω‖ * ‖Y₂ ω‖) := by ring)
    ((hprod_int.const_mul (M₂ ^ p)).congr (ae_of_all P fun ω ↦ by
      dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg hM₂ (mul_nonneg (norm_nonneg _) (norm_nonneg _))),
        Real.mul_rpow hM₂ (mul_nonneg (norm_nonneg _) (norm_nonneg _))])) hm
  have hrhs := lpNorm_const_mul_nonneg_eq (P := P) hp hM₂
    (fun ω ↦ ‖Y₁ ω‖ * ‖Y₂ ω‖) (fun ω ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    lpNorm P p (fun ω ↦ T (X₁ ω) (Y₁ ω) (Y₂ ω))
      ≤ M₂ * (∫ ω, (‖Y₁ ω‖ * ‖Y₂ ω‖) ^ p ∂P) ^ (1 / p) := hle.trans_eq hrhs
    _ ≤ M₂ * (lpNorm P (2 * p) Y₁ * lpNorm P (2 * p) Y₂) :=
        mul_le_mul_of_nonneg_left (lpNorm_norm_mul_norm_le hp hY₁ hY₂) hM₂
    _ = M₂ * lpNorm P (2 * p) Y₁ * lpNorm P (2 * p) Y₂ := by ring

/-- **Lipschitz bilinear-operator moment estimate (`thm:M3_lip_estimate`, part 2)**: For an
`M₃`-Lipschitz bilinear-operator map `T : E → (F →L[ℝ] (F →L[ℝ] G))` and `p > 0`,
`‖(T(X₁) - T(X₂))(Y₁, Y₂)‖_{L_p} ≤ M₃ ‖X₁ - X₂‖_{L_{2p}} ‖Y₁‖_{L_{4p}} ‖Y₂‖_{L_{4p}}`. -/
theorem lpNorm_bilinearMap_sub_apply_le {Ω E F G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {P : Measure Ω} {p M₃ : ℝ} (hp : 0 < p)
    (hM₃ : 0 ≤ M₃) {T : E → (F →L[ℝ] (F →L[ℝ] G))} (hT : ∀ x y, ‖T x - T y‖ ≤ M₃ * ‖x - y‖)
    {X₁ X₂ : Ω → E} {Y₁ Y₂ : Ω → F}
    (hX : MemLp (fun ω ↦ X₁ ω - X₂ ω) (ENNReal.ofReal (2 * p)) P)
    (hY₁ : MemLp Y₁ (ENNReal.ofReal (4 * p)) P) (hY₂ : MemLp Y₂ (ENNReal.ofReal (4 * p)) P)
    (hm : AEStronglyMeasurable (fun ω ↦ (T (X₁ ω) - T (X₂ ω)) (Y₁ ω) (Y₂ ω)) P) :
    lpNorm P p (fun ω ↦ (T (X₁ ω) - T (X₂ ω)) (Y₁ ω) (Y₂ ω)) ≤
      M₃ * lpNorm P (2 * p) (fun ω ↦ X₁ ω - X₂ ω) * lpNorm P (4 * p) Y₁ * lpNorm P (4 * p) Y₂ := by
  let Yprod : Ω → ℝ := fun ω ↦ ‖Y₁ ω‖ * ‖Y₂ ω‖
  have hmul4 : 2 * (2 * p) = 4 * p := by ring
  have hY₁' : MemLp Y₁ (ENNReal.ofReal (2 * (2 * p))) P := hmul4 ▸ hY₁
  have hY₂' : MemLp Y₂ (ENNReal.ofReal (2 * (2 * p))) P := hmul4 ▸ hY₂
  have hYprod_mem : MemLp Yprod (ENNReal.ofReal (2 * p)) P := by
    refine memLp_iff_lpNorm_lt_top (by positivity)
      (hY₁.aestronglyMeasurable.norm.mul hY₂.aestronglyMeasurable.norm) ?_
    have heq : (fun ω ↦ ‖Yprod ω‖ ^ (2 * p)) =
        fun ω ↦ (‖Y₁ ω‖ * ‖Y₂ ω‖) ^ (2 * p) := by
      ext ω; dsimp only [Yprod]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [heq]; exact integrable_norm_mul_norm_rpow (by positivity) hY₁' hY₂'
  have hprod_int := integrable_norm_mul_norm_rpow hp hX hYprod_mem
  have hle := lpNorm_le_of_norm_le_ae (E := G) (F := ℝ) hp
    (X := fun ω ↦ (T (X₁ ω) - T (X₂ ω)) (Y₁ ω) (Y₂ ω))
    (Y := fun ω ↦ M₃ * (‖X₁ ω - X₂ ω‖ * ‖Yprod ω‖))
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hM₃ (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
      have hY_norm : ‖Yprod ω‖ = ‖Y₁ ω‖ * ‖Y₂ ω‖ :=
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      calc
        ‖(T (X₁ ω) - T (X₂ ω)) (Y₁ ω) (Y₂ ω)‖
          ≤ ‖(T (X₁ ω) - T (X₂ ω)) (Y₁ ω)‖ * ‖Y₂ ω‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖T (X₁ ω) - T (X₂ ω)‖ * ‖Y₁ ω‖) * ‖Y₂ ω‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M₃ * ‖X₁ ω - X₂ ω‖ * ‖Y₁ ω‖) * ‖Y₂ ω‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hT (X₁ ω) (X₂ ω)) (norm_nonneg _)) (norm_nonneg _)
        _ = M₃ * (‖X₁ ω - X₂ ω‖ * ‖Yprod ω‖) := by rw [hY_norm]; ring)
    ((hprod_int.const_mul (M₃ ^ p)).congr (ae_of_all P fun ω ↦ by
      dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg hM₃ (mul_nonneg (norm_nonneg _) (norm_nonneg _))),
        Real.mul_rpow hM₃ (mul_nonneg (norm_nonneg _) (norm_nonneg _))])) hm
  have hrhs := lpNorm_const_mul_nonneg_eq (P := P) hp hM₃
    (fun ω ↦ ‖X₁ ω - X₂ ω‖ * ‖Yprod ω‖) (fun ω ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hstep1 := (hle.trans_eq hrhs).trans
    (mul_le_mul_of_nonneg_left (lpNorm_norm_mul_norm_le hp hX hYprod_mem) hM₃)
  have hYprod_le : lpNorm P (2 * p) Yprod ≤ lpNorm P (4 * p) Y₁ * lpNorm P (4 * p) Y₂ := by
    have heq : lpNorm P (2 * p) Yprod = (∫ ω, (‖Y₁ ω‖ * ‖Y₂ ω‖) ^ (2 * p) ∂P) ^ (1 / (2 * p)) := by
      change (∫ ω, ‖Yprod ω‖ ^ (2 * p) ∂P) ^ (1 / (2 * p)) = _
      congr 1; refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
      dsimp only [Yprod]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [heq]
    simpa [hmul4] using lpNorm_norm_mul_norm_le (P := P) (p := 2 * p) (by positivity) hY₁' hY₂'
  calc
    lpNorm P p (fun ω ↦ (T (X₁ ω) - T (X₂ ω)) (Y₁ ω) (Y₂ ω))
      ≤ M₃ * (lpNorm P (2 * p) (fun ω ↦ X₁ ω - X₂ ω) * lpNorm P (2 * p) Yprod) := hstep1
    _ ≤ M₃ * (lpNorm P (2 * p) (fun ω ↦ X₁ ω - X₂ ω) *
          (lpNorm P (4 * p) Y₁ * lpNorm P (4 * p) Y₂)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hYprod_le (lpNorm_nonneg _ _ _)) hM₃
    _ = M₃ * lpNorm P (2 * p) (fun ω ↦ X₁ ω - X₂ ω) *
          lpNorm P (4 * p) Y₁ * lpNorm P (4 * p) Y₂ := by
        ring

lemma lpNorm_thirdDeriv_apply_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p M₂ : ℝ} (hp : 0 < p) {f : Euc d → ℝ} (hf : HasLipschitzHessian M₂ f)
    {X₁ Y₁ Y₂ : Ω → Euc d} (hX₁ : AEStronglyMeasurable X₁ P)
    (hY₁ : MemLp Y₁ (ENNReal.ofReal (2 * p)) P) (hY₂ : MemLp Y₂ (ENNReal.ofReal (2 * p)) P)
    (hcont : Continuous (thirdDerivMap f)) :
    lpNorm P p (fun ω ↦ thirdDerivMap f (X₁ ω) (Y₁ ω) (Y₂ ω)) ≤
      M₂ * lpNorm P (2 * p) Y₁ * lpNorm P (2 * p) Y₂ :=
  lpNorm_bilinearMap_apply_le hp hf.hM₂ hf.norm_thirdDerivMap_le hY₁ hY₂
    (aestronglyMeasurable_clm_apply
      (aestronglyMeasurable_clm_apply (hcont.comp_aestronglyMeasurable hX₁)
        hY₁.aestronglyMeasurable)
      hY₂.aestronglyMeasurable)

lemma lpNorm_thirdDeriv_sub_apply_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p M₃ : ℝ} (hp : 0 < p) {f : Euc d → ℝ} (hf : HasLipschitzThirdDeriv M₃ f)
    {X₁ X₂ Y₁ Y₂ : Ω → Euc d}
    (hX₁ : AEStronglyMeasurable X₁ P) (hX₂ : AEStronglyMeasurable X₂ P)
    (hX : MemLp (fun ω ↦ X₁ ω - X₂ ω) (ENNReal.ofReal (2 * p)) P)
    (hY₁ : MemLp Y₁ (ENNReal.ofReal (4 * p)) P) (hY₂ : MemLp Y₂ (ENNReal.ofReal (4 * p)) P) :
    lpNorm P p (fun ω ↦ (thirdDerivMap f (X₁ ω) - thirdDerivMap f (X₂ ω)) (Y₁ ω) (Y₂ ω)) ≤
      M₃ * lpNorm P (2 * p) (fun ω ↦ X₁ ω - X₂ ω) * lpNorm P (4 * p) Y₁ * lpNorm P (4 * p) Y₂ :=
  lpNorm_bilinearMap_sub_apply_le hp hf.hM₃ hf.lipThird hX hY₁ hY₂
    (aestronglyMeasurable_clm_apply
      (aestronglyMeasurable_clm_apply
        ((hf.continuous_thirdDerivMap.comp_aestronglyMeasurable hX₁).sub
          (hf.continuous_thirdDerivMap.comp_aestronglyMeasurable hX₂))
        hY₁.aestronglyMeasurable)
      hY₂.aestronglyMeasurable)

end OperatorMomentBounds

section PolynomialIntegrals

/-- Exact power-law interval integral `∫ r in s..t, (r - s) ^ q = (t - s) ^ (q + 1) / (q + 1)`
for `s ≤ t` and `q > -1`. -/
lemma integral_sub_rpow {s t q : ℝ} (_hst : s ≤ t) (hq : -1 < q) :
    ∫ r in s..t, (r - s) ^ q = (t - s) ^ (q + 1) / (q + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ q) s, sub_self,
    integral_rpow (Or.inl hq), Real.zero_rpow (by linarith), sub_zero]

lemma integral_sub_half {s t : ℝ} (hst : s ≤ t) :
    ∫ r in s..t, (r - s) ^ ((1 : ℝ) / 2) = (2 / 3) * (t - s) ^ ((3 : ℝ) / 2) := by
  rw [integral_sub_rpow hst (by norm_num)]; ring_nf

lemma integral_sub_three_halves {s t : ℝ} (hst : s ≤ t) :
    ∫ r in s..t, (r - s) ^ ((3 : ℝ) / 2) = (2 / 5) * (t - s) ^ ((5 : ℝ) / 2) := by
  rw [integral_sub_rpow hst (by norm_num)]; ring_nf

lemma integral_sub_five_halves {s t : ℝ} (hst : s ≤ t) :
    ∫ r in s..t, (r - s) ^ ((5 : ℝ) / 2) = (2 / 7) * (t - s) ^ ((7 : ℝ) / 2) := by
  rw [integral_sub_rpow hst (by norm_num)]; ring_nf

end PolynomialIntegrals

end Papers.arxiv_2101_03446
