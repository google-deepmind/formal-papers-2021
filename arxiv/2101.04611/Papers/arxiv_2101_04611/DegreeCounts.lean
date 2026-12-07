module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiandong Wang, Panpan Zhang, "Directed
   Hybrid Random Networks Mixing Preferential Attachment with Uniform Attachment Mechanisms",
   arXiv:2101.04611 (v2), https://arxiv.org/abs/2101.04611. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2101_04611.DegreeCoupling
public import Papers.arxiv_2101_04611.ExpectedDegreeCounts
public import Papers.arxiv_2101_04611.LimitDistribution
public import Papers.arxiv_2101_04611.Model
public import Papers.arxiv_2101_04611.VertexProcess

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.Filtered.Basic

/-!
# Variance Bound and Convergence in Probability of Empirical Degree Counts

This module formalizes the $O(n \log^2(n + 2))$ variance bound for empirical in-degree counts and
the convergence in probability of normalized empirical in-degree and out-degree counts in directed
hybrid random networks (Theorem 3 of Wang and Zhang) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04611».exists_const_variance_inDegCount_le`: uniform $O(n \log^2(n + 2))$
  upper bound on $\mathrm{Var}(N_m^{\mathrm{in}}(n))$ for $\beta < 1$, proved via martingale
  differences along the natural filtration and the finite-atom pair coupling bound from
  `Papers.«arxiv-2101.04611».DegreeCoupling`.
* `Papers.«arxiv-2101.04611».tendstoInMeasure_inDegCount_sub_integral`: concentration of
  $N_m^{\mathrm{in}}(n) / n$ around its expectation $\mathbb{E}[N_m^{\mathrm{in}}(n)] / n$ in
  probability via Chebyshev's inequality.
* `Papers.«arxiv-2101.04611».tendstoInMeasure_inDegCount_div`: convergence in probability
  $N_m^{\mathrm{in}}(n) / n \xrightarrow{p} \tilde{\psi}_m^{\mathrm{in}}$.
* `Papers.«arxiv-2101.04611».tendstoInMeasure_outDegCount_div`: convergence in probability
  $N_m^{\mathrm{out}}(n) / n \xrightarrow{p} \tilde{\psi}_m^{\mathrm{out}}$ via edge-reversal
  duality (`hrnPathLaw_map_reverse` and `limitDegreeProbOut_eq_swapInOut`).
* `Papers.«arxiv-2101.04611».thm_degnum`: joint convergence in probability of both empirical
  in-degree and out-degree proportions.
* `Papers.«arxiv-2101.04611».not_tendstoInMeasure_outDegCount_div_limitDegreeProbOutPrinted_zero`,
  `not_tendstoInMeasure_outDegCount_div_limitDegreeProbOutPrinted_table1Config2`:
  non-convergence witnesses showing $N_0^{\mathrm{out}}(n)/n$ does not converge in probability
  to the verbatim printed value `limitDegreeProbOutPrinted θ 0` whenever $\alpha \ne \gamma$.

## Source correspondence

* Section 3.3 (Theorem 3), Equations (8)–(9), Table 1 (line 917), and Appendix C in
  `HRN-arxiv.tex` (`arXiv:2101.04611v2`).

## Source discrepancies

* As documented in `Papers.«arxiv-2101.04611».LimitDistribution`, Equation (9) (lines 502–509)
  swaps the Scenario 1 weight $\alpha$ and Scenario 3 weight $\gamma$.
  `tendstoInMeasure_outDegCount_div` and `thm_degnum` state the limit using the corrected
  stationary out-degree distribution `limitDegreeProbOut`, while
  `not_tendstoInMeasure_outDegCount_div_limitDegreeProbOutPrinted_zero` and
  `not_tendstoInMeasure_outDegCount_div_limitDegreeProbOutPrinted_table1Config2` prove that
  convergence to the verbatim printed limit at $m = 0$ fails.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### Truncated Degree-Count Observables and Kernel Support Bounds -/

private def fTrunc (n m : ℕ) (s : HRNState) : ℝ :=
  min (s.inDegCount m : ℝ) ((n : ℝ) + 1)

private lemma fTrunc_nonneg (n m : ℕ) (s : HRNState) : 0 ≤ fTrunc n m s :=
  le_min (Nat.cast_nonneg _) (by positivity)

private lemma fTrunc_le (n m : ℕ) (s : HRNState) : fTrunc n m s ≤ (n : ℝ) + 1 :=
  min_le_right _ _

private lemma measurable_fTrunc (n m : ℕ) : Measurable (fTrunc n m) :=
  measurable_of_countable _

private lemma fTrunc_eq_of_vertexCount_le {n m : ℕ} {s : HRNState}
    (hs : s.vertexCount ≤ n + 1) : fTrunc n m s = (s.inDegCount m : ℝ) := by
  have hle : (s.inDegCount m : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (s.inDegCount_le_vertexCount m).trans hs
  exact min_eq_left hle

private lemma ae_hrnKernel_exists_applyStep (θ : HRNParams) (s : HRNState) :
    ∀ᵐ s' ∂(hrnKernel θ s), ∃ c : StepChoice s, s' = applyStep s c := by
  rw [ae_iff_of_countable]
  intro s' hs'
  rw [hrnKernel_apply, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton s'),
    hrnStepPMF_def, PMF.map_apply] at hs'
  by_contra hno
  push Not at hno
  refine hs' ?_
  rw [tsum_fintype]
  exact Finset.sum_eq_zero fun c _ => by simp [hno c]

private lemma ae_hrnKernel_pow_vertexCount_le (θ : HRNParams) (s : HRNState) :
    ∀ k : ℕ, ∀ᵐ s' ∂((hrnKernel θ ^ k) s), s'.vertexCount ≤ s.vertexCount + k
  | 0 => by
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      ae_dirac_iff (Set.to_countable _).measurableSet]
    exact le_rfl
  | k + 1 => by
    have hpow : (hrnKernel θ ^ (k + 1)) s = (hrnKernel θ ^ k) ∘ₘ (hrnKernel θ s) := by
      rw [pow_succ]; rfl
    rw [hpow, ae_iff,
      Measure.bind_apply (Set.to_countable _).measurableSet
        (Kernel.measurable _).aemeasurable,
      lintegral_eq_zero_iff (measurable_of_countable _)]
    filter_upwards [ae_hrnKernel_exists_applyStep θ s] with s₁ ⟨c, hc⟩
    rw [Pi.zero_apply, ← ae_iff, hc]
    filter_upwards [ae_hrnKernel_pow_vertexCount_le θ (applyStep s c) k] with s' hs'
    have hstep : (applyStep s c).vertexCount ≤ s.vertexCount + 1 := by
      cases c <;> simp
    omega

/-! ### Conditional Expectation Representation Along the Natural Filtration -/

private def condFun (θ : HRNParams) (n m k : ℕ) (s : HRNState) : ℝ :=
  ∫ s', fTrunc n m s' ∂((hrnKernel θ ^ k) s)

private lemma measurable_condFun (θ : HRNParams) (n m k : ℕ) : Measurable (condFun θ n m k) :=
  measurable_of_countable _

private lemma condFun_eq_integral_inDegCount (θ : HRNParams) {n m t k : ℕ} (htk : t + k = n)
    {s : HRNState} (hs : s.vertexCount ≤ t + 1) :
    condFun θ n m k s = ∫ s', (s'.inDegCount m : ℝ) ∂((hrnKernel θ ^ k) s) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_hrnKernel_pow_vertexCount_le θ s k] with s' hs'
  exact fTrunc_eq_of_vertexCount_le (by omega)

private lemma condFun_succ (θ : HRNParams) (n m k : ℕ) (s : HRNState) :
    condFun θ n m (k + 1) s =
      ∑ c : StepChoice s, (stepWeight θ s c : ℝ) * condFun θ n m k (applyStep s c) := by
  have hint_f : Integrable (fTrunc n m) ((hrnKernel θ ^ (k + 1)) s) :=
    (integrable_const ((n : ℝ) + 1)).mono' (measurable_fTrunc n m).aestronglyMeasurable
      (Eventually.of_forall fun s' => by
        rw [Real.norm_of_nonneg (fTrunc_nonneg n m s')]; exact fTrunc_le n m s')
  have hpow : (hrnKernel θ ^ (k + 1)) s = (hrnKernel θ ^ k) ∘ₘ (hrnKernel θ s) := by
    rw [pow_succ]; rfl
  rw [hpow] at hint_f
  have hbind : condFun θ n m (k + 1) s =
      ∫ s₁, condFun θ n m k s₁ ∂(hrnKernel θ s) := by
    dsimp only [condFun]
    rw [hpow, Measure.integral_bind (Kernel.measurable _).aemeasurable hint_f]
  have hm_app : Measurable (applyStep s) := measurable_of_countable _
  rw [hbind, hrnKernel_apply, hrnStepPMF_def,
    ← PMF.toMeasure_map (applyStep s) (stepChoicePMF θ s) hm_app,
    integral_map hm_app.aemeasurable (measurable_condFun θ n m k).aestronglyMeasurable,
    PMF.integral_eq_tsum _ _ (Integrable.of_finite), tsum_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [stepChoicePMF_apply, ENNReal.coe_toReal]; rfl

private lemma abs_condFun_step_sub_le (θ : HRNParams) {K : ℝ}
    (hK : ∀ (n t : ℕ) (_ : t < n) (s : HRNState) (c₁ c₂ : StepChoice s) (m : ℕ),
      |(∫ s', (s'.inDegCount m : ℝ) ∂((hrnKernel θ ^ (n - (t + 1))) (applyStep s c₁))) -
        (∫ s', (s'.inDegCount m : ℝ) ∂((hrnKernel θ ^ (n - (t + 1))) (applyStep s c₂)))| ≤
        K * (1 + Real.log ((n : ℝ) + 2)))
    {n t m : ℕ} (ht : t < n) {s : HRNState} (hs : s.vertexCount ≤ t + 1)
    (c₀ : StepChoice s) :
    |condFun θ n m (n - (t + 1)) (applyStep s c₀) - condFun θ n m (n - t) s| ≤
      K * (1 + Real.log ((n : ℝ) + 2)) := by
  have hnt : n - t = (n - (t + 1)) + 1 := by omega
  rw [hnt, condFun_succ]
  have hsum_one : ∑ c : StepChoice s, (stepWeight θ s c : ℝ) = 1 := by
    have h1 := congrArg NNReal.toReal (sum_stepWeight θ s)
    push_cast at h1
    exact h1
  have hdiff :
      condFun θ n m (n - (t + 1)) (applyStep s c₀) -
        ∑ c : StepChoice s, (stepWeight θ s c : ℝ) *
          condFun θ n m (n - (t + 1)) (applyStep s c) =
      ∑ c : StepChoice s, (stepWeight θ s c : ℝ) *
        (condFun θ n m (n - (t + 1)) (applyStep s c₀) -
          condFun θ n m (n - (t + 1)) (applyStep s c)) := by
    calc
      condFun θ n m (n - (t + 1)) (applyStep s c₀) -
          ∑ c : StepChoice s, (stepWeight θ s c : ℝ) *
            condFun θ n m (n - (t + 1)) (applyStep s c)
        = (∑ c : StepChoice s, (stepWeight θ s c : ℝ)) *
            condFun θ n m (n - (t + 1)) (applyStep s c₀) -
          ∑ c : StepChoice s, (stepWeight θ s c : ℝ) *
            condFun θ n m (n - (t + 1)) (applyStep s c) := by
          rw [hsum_one, one_mul]
      _ = ∑ c : StepChoice s, (stepWeight θ s c : ℝ) *
            (condFun θ n m (n - (t + 1)) (applyStep s c₀) -
              condFun θ n m (n - (t + 1)) (applyStep s c)) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => by ring
  rw [hdiff]
  calc
    |∑ c : StepChoice s, (stepWeight θ s c : ℝ) *
        (condFun θ n m (n - (t + 1)) (applyStep s c₀) -
          condFun θ n m (n - (t + 1)) (applyStep s c))|
      ≤ ∑ c : StepChoice s, |(stepWeight θ s c : ℝ) *
          (condFun θ n m (n - (t + 1)) (applyStep s c₀) -
            condFun θ n m (n - (t + 1)) (applyStep s c))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c : StepChoice s, (stepWeight θ s c : ℝ) *
          |condFun θ n m (n - (t + 1)) (applyStep s c₀) -
            condFun θ n m (n - (t + 1)) (applyStep s c)| := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg (stepWeight θ s c))]
    _ ≤ ∑ c : StepChoice s, (stepWeight θ s c : ℝ) * (K * (1 + Real.log ((n : ℝ) + 2))) := by
        refine Finset.sum_le_sum fun c _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg (stepWeight θ s c))
        have hvc0 : (applyStep s c₀).vertexCount ≤ (t + 1) + 1 := by
          cases c₀ <;> simp <;> omega
        have hvcc : (applyStep s c).vertexCount ≤ (t + 1) + 1 := by
          cases c <;> simp <;> omega
        rw [condFun_eq_integral_inDegCount θ (by omega) hvc0,
          condFun_eq_integral_inDegCount θ (by omega) hvcc]
        exact hK n t ht s c₀ c m
    _ = K * (1 + Real.log ((n : ℝ) + 2)) := by
        rw [← Finset.sum_mul, hsum_one, one_mul]

/-! ### Martingale Difference Orthogonality and $O(n \log^2(n + 2))$ Variance Bound -/

private abbrev hrnFiltration :
    MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (ℕ → HRNState)) :=
  MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)

private def martDiff (θ : HRNParams) (n m t : ℕ) (ω : ℕ → HRNState) : ℝ :=
  (hrnPathLaw θ)[fun ω' : ℕ → HRNState => fTrunc n m (ω' n) | hrnFiltration (t + 1)] ω -
    (hrnPathLaw θ)[fun ω' : ℕ → HRNState => fTrunc n m (ω' n) | hrnFiltration t] ω

private lemma stronglyMeasurable_martDiff (θ : HRNParams) (n m t : ℕ) :
    StronglyMeasurable[hrnFiltration (t + 1)] (martDiff θ n m t) :=
  stronglyMeasurable_condExp.sub
    (stronglyMeasurable_condExp.mono (hrnFiltration.mono (Nat.le_succ t)))

private lemma memLp_martDiff (θ : HRNParams) (n m t : ℕ) :
    MemLp (martDiff θ n m t) 2 (hrnPathLaw θ) := by
  let Y : (ℕ → HRNState) → ℝ := fun ω => fTrunc n m (ω n)
  have hY_meas : AEStronglyMeasurable Y (hrnPathLaw θ) :=
    ((measurable_fTrunc n m).comp (measurable_pi_apply n)).aestronglyMeasurable
  have hY_mem : MemLp Y 2 (hrnPathLaw θ) := by
    rw [memLp_two_iff_integrable_sq hY_meas]
    refine (integrable_const (((n : ℝ) + 1) ^ 2)).mono' (hY_meas.pow 2)
      (Eventually.of_forall fun ω => ?_)
    have h0 := fTrunc_nonneg n m (ω n)
    have h1 := fTrunc_le n m (ω n)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  exact (hY_mem.condExp one_le_two).sub (hY_mem.condExp one_le_two)

private lemma condExp_martDiff_eq_zero (θ : HRNParams) (n m t : ℕ) :
    (hrnPathLaw θ)[martDiff θ n m t | hrnFiltration t] =ᵐ[hrnPathLaw θ] 0 := by
  let Y : (ℕ → HRNState) → ℝ := fun ω => fTrunc n m (ω n)
  have hsub := condExp_sub
    (integrable_condExp (μ := hrnPathLaw θ) (m := hrnFiltration (t + 1)) (f := Y))
    (integrable_condExp (μ := hrnPathLaw θ) (m := hrnFiltration t) (f := Y))
    (hrnFiltration t)
  have htower1 : (hrnPathLaw θ)[(hrnPathLaw θ)[Y | hrnFiltration (t + 1)] | hrnFiltration t] =ᵐ[
      hrnPathLaw θ] (hrnPathLaw θ)[Y | hrnFiltration t] :=
    condExp_condExp_of_le (hrnFiltration.mono (Nat.le_succ t)) (hrnFiltration.le (t + 1))
  have htower2 : (hrnPathLaw θ)[(hrnPathLaw θ)[Y | hrnFiltration t] | hrnFiltration t] =ᵐ[
      hrnPathLaw θ] (hrnPathLaw θ)[Y | hrnFiltration t] :=
    condExp_condExp_of_le le_rfl (hrnFiltration.le t)
  filter_upwards [hsub, htower1, htower2] with ω hω ht1 ht2
  change (hrnPathLaw θ)[(hrnPathLaw θ)[Y | hrnFiltration (t + 1)] -
    (hrnPathLaw θ)[Y | hrnFiltration t] | hrnFiltration t] ω = 0
  rw [hω, Pi.sub_apply, ht1, ht2, sub_self]

private lemma integral_martDiff_mul_eq_zero (θ : HRNParams) (n m : ℕ) {s t : ℕ} (hst : s < t) :
    ∫ ω, martDiff θ n m s ω * martDiff θ n m t ω ∂(hrnPathLaw θ) = 0 := by
  have hs_meas : StronglyMeasurable[hrnFiltration t] (martDiff θ n m s) :=
    (stronglyMeasurable_martDiff θ n m s).mono (hrnFiltration.mono (by omega))
  have hprod_int : Integrable (fun ω => martDiff θ n m s ω * martDiff θ n m t ω) (hrnPathLaw θ) :=
    (memLp_martDiff θ n m s).integrable_mul (memLp_martDiff θ n m t)
  have hpull := condExp_mul_of_stronglyMeasurable_left hs_meas hprod_int
    ((memLp_martDiff θ n m t).integrable one_le_two)
  calc
    ∫ ω, martDiff θ n m s ω * martDiff θ n m t ω ∂(hrnPathLaw θ)
      = ∫ ω, (hrnPathLaw θ)[fun ω' => martDiff θ n m s ω' * martDiff θ n m t ω' |
          hrnFiltration t] ω ∂(hrnPathLaw θ) := (integral_condExp (hrnFiltration.le t)).symm
    _ = ∫ ω, martDiff θ n m s ω * (hrnPathLaw θ)[martDiff θ n m t | hrnFiltration t] ω
          ∂(hrnPathLaw θ) := integral_congr_ae hpull
    _ = ∫ ω, martDiff θ n m s ω * (0 : ℝ) ∂(hrnPathLaw θ) := by
        refine integral_congr_ae ?_
        filter_upwards [condExp_martDiff_eq_zero θ n m t] with ω hω
        rw [hω, Pi.zero_apply]
    _ = 0 := by simp

private lemma integrable_sum_martDiff_mul (θ : HRNParams) (n m k : ℕ) :
    ∀ j : ℕ,
      Integrable (fun ω => ∑ t ∈ Finset.range j, martDiff θ n m t ω * martDiff θ n m k ω)
        (hrnPathLaw θ)
  | 0 => by simp
  | j + 1 => by
    simp_rw [Finset.sum_range_succ]
    exact (integrable_sum_martDiff_mul θ n m k j).add
      ((memLp_martDiff θ n m j).integrable_mul (memLp_martDiff θ n m k))

private lemma integral_sum_martDiff_mul (θ : HRNParams) (n m k : ℕ) :
    ∀ j : ℕ,
      ∫ ω, (∑ t ∈ Finset.range j, martDiff θ n m t ω * martDiff θ n m k ω) ∂(hrnPathLaw θ) =
        ∑ t ∈ Finset.range j, ∫ ω, martDiff θ n m t ω * martDiff θ n m k ω ∂(hrnPathLaw θ)
  | 0 => by simp
  | j + 1 => by
    simp_rw [Finset.sum_range_succ]
    rw [integral_add
        (f := fun ω => ∑ t ∈ Finset.range j, martDiff θ n m t ω * martDiff θ n m k ω)
        (g := fun ω => martDiff θ n m j ω * martDiff θ n m k ω)
        (integrable_sum_martDiff_mul θ n m k j)
        ((memLp_martDiff θ n m j).integrable_mul (memLp_martDiff θ n m k)),
      integral_sum_martDiff_mul θ n m k j]

private lemma integral_sum_martDiff_sq (θ : HRNParams) (n m : ℕ) :
    ∀ k : ℕ,
      ∫ ω, (∑ t ∈ Finset.range k, martDiff θ n m t ω) ^ 2 ∂(hrnPathLaw θ) =
        ∑ t ∈ Finset.range k, ∫ ω, (martDiff θ n m t ω) ^ 2 ∂(hrnPathLaw θ)
  | 0 => by simp
  | k + 1 => by
    have hsum_mem : MemLp (fun ω => ∑ t ∈ Finset.range k, martDiff θ n m t ω) 2 (hrnPathLaw θ) :=
      memLp_finsetSum (Finset.range k) fun t _ => memLp_martDiff θ n m t
    have hk_mem := memLp_martDiff θ n m k
    have hexp :
        ∀ ω, (∑ t ∈ Finset.range (k + 1), martDiff θ n m t ω) ^ 2 =
          ((∑ t ∈ Finset.range k, martDiff θ n m t ω) ^ 2 +
            2 * ∑ t ∈ Finset.range k, martDiff θ n m t ω * martDiff θ n m k ω) +
            (martDiff θ n m k ω) ^ 2 := by
      intro ω
      rw [Finset.sum_range_succ, ← Finset.sum_mul]
      ring
    simp_rw [hexp]
    have hint_cross := integrable_sum_martDiff_mul θ n m k k
    rw [integral_add
        (f := fun ω => (∑ t ∈ Finset.range k, martDiff θ n m t ω) ^ 2 +
          2 * ∑ t ∈ Finset.range k, martDiff θ n m t ω * martDiff θ n m k ω)
        (g := fun ω => (martDiff θ n m k ω) ^ 2)
        (hsum_mem.integrable_sq.add (hint_cross.const_mul 2))
        hk_mem.integrable_sq,
      integral_add
        (f := fun ω => (∑ t ∈ Finset.range k, martDiff θ n m t ω) ^ 2)
        (g := fun ω => 2 * ∑ t ∈ Finset.range k, martDiff θ n m t ω * martDiff θ n m k ω)
        hsum_mem.integrable_sq (hint_cross.const_mul 2),
      integral_const_mul, integral_sum_martDiff_mul θ n m k k]
    have hzero :
        ∑ t ∈ Finset.range k, ∫ ω, martDiff θ n m t ω * martDiff θ n m k ω ∂(hrnPathLaw θ) = 0 :=
      Finset.sum_eq_zero fun t ht =>
        integral_martDiff_mul_eq_zero θ n m (Finset.mem_range.mp ht)
    rw [hzero, mul_zero, add_zero, integral_sum_martDiff_sq θ n m k, Finset.sum_range_succ]

private lemma sum_martDiff_ae_eq (θ : HRNParams) (n m : ℕ) :
    (fun ω => ∑ t ∈ Finset.range n, martDiff θ n m t ω) =ᵐ[hrnPathLaw θ]
      fun ω => fTrunc n m (ω n) - ∫ ω', fTrunc n m (ω' n) ∂(hrnPathLaw θ) := by
  let μ := hrnPathLaw θ
  let Y : (ℕ → HRNState) → ℝ := fun ω => fTrunc n m (ω n)
  have htele : ∀ (k : ℕ) (ω : ℕ → HRNState),
      ∑ t ∈ Finset.range k, martDiff θ n m t ω =
        μ[Y | hrnFiltration k] ω - μ[Y | hrnFiltration 0] ω := by
    intro k ω
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [martDiff, Y]
      ring
  have hY_meas : StronglyMeasurable[hrnFiltration n] Y :=
    ((measurable_fTrunc n m).comp
      (MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ => HRNState) n)).stronglyMeasurable
  have htop : μ[Y | hrnFiltration n] = Y :=
    condExp_of_stronglyMeasurable (hrnFiltration.le n) hY_meas
      ((integrable_const ((n : ℝ) + 1)).mono'
        ((measurable_fTrunc n m).comp (measurable_pi_apply n)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (fTrunc_nonneg n m (ω n))]; exact fTrunc_le n m (ω n)))
  have hMC : TauCeti.Probability.IsMarkovChain hrnFiltration (fun k (ω : ℕ → HRNState) => ω k)
      (hrnKernel θ) μ := by
    change TauCeti.Probability.IsMarkovChain hrnFiltration (fun k (ω : ℕ → HRNState) => ω k)
      (hrnKernel θ) (hrnPathLaw θ)
    rw [hrnPathLaw_def]
    exact TauCeti.Probability.isMarkovChain_markovChainLaw
      (Measure.dirac hrnInitialState) (hrnKernel θ)
  have h0_mc : μ[Y | hrnFiltration 0] =ᵐ[μ] fun ω => condFun θ n m n (ω 0) := by
    have h := hMC.condExp_add 0 n (measurable_fTrunc n m)
      ⟨(n : ℝ) + 1, fun s => by
        rw [Real.norm_of_nonneg (fTrunc_nonneg n m s)]; exact fTrunc_le n m s⟩
    simpa [Y, condFun] using h
  have h0_const : μ[Y | hrnFiltration 0] =ᵐ[μ] fun _ => condFun θ n m n hrnInitialState := by
    filter_upwards [h0_mc, ae_isHRNTraj θ] with ω hω htraj
    rw [hω, htraj.1]
  have hc0_eq : condFun θ n m n hrnInitialState = ∫ ω', Y ω' ∂μ := by
    have h1 := integral_congr_ae h0_const
    rw [integral_condExp (hrnFiltration.le 0), integral_const, probReal_univ, one_smul] at h1
    exact h1.symm
  filter_upwards [h0_const] with ω hω
  rw [htele n ω, htop, hω, hc0_eq]

private lemma ae_abs_martDiff_le (θ : HRNParams)
    {K : ℝ} (hK : ∀ (n t : ℕ) (_ : t < n) (s : HRNState) (c₁ c₂ : StepChoice s) (m : ℕ),
      |(∫ s', (s'.inDegCount m : ℝ) ∂((hrnKernel θ ^ (n - (t + 1))) (applyStep s c₁))) -
        (∫ s', (s'.inDegCount m : ℝ) ∂((hrnKernel θ ^ (n - (t + 1))) (applyStep s c₂)))| ≤
        K * (1 + Real.log ((n : ℝ) + 2)))
    {n m t : ℕ} (ht : t < n) :
    ∀ᵐ ω ∂(hrnPathLaw θ), |martDiff θ n m t ω| ≤ K * (1 + Real.log ((n : ℝ) + 2)) := by
  let μ := hrnPathLaw θ
  let Y : (ℕ → HRNState) → ℝ := fun ω => fTrunc n m (ω n)
  have hMC : TauCeti.Probability.IsMarkovChain hrnFiltration (fun k (ω : ℕ → HRNState) => ω k)
      (hrnKernel θ) μ := by
    change TauCeti.Probability.IsMarkovChain hrnFiltration (fun k (ω : ℕ → HRNState) => ω k)
      (hrnKernel θ) (hrnPathLaw θ)
    rw [hrnPathLaw_def]
    exact TauCeti.Probability.isMarkovChain_markovChainLaw
      (Measure.dirac hrnInitialState) (hrnKernel θ)
  have hb : ∃ C : ℝ, ∀ s : HRNState, ‖fTrunc n m s‖ ≤ C :=
    ⟨(n : ℝ) + 1, fun s => by
      rw [Real.norm_of_nonneg (fTrunc_nonneg n m s)]; exact fTrunc_le n m s⟩
  have h1 : μ[Y | hrnFiltration (t + 1)] =ᵐ[μ]
      fun ω => condFun θ n m (n - (t + 1)) (ω (t + 1)) := by
    have h := hMC.condExp_add (t + 1) (n - (t + 1)) (measurable_fTrunc n m) hb
    have hidx : (t + 1) + (n - (t + 1)) = n := by omega
    simpa [Y, condFun, hidx] using h
  have h2 : μ[Y | hrnFiltration t] =ᵐ[μ] fun ω => condFun θ n m (n - t) (ω t) := by
    have h := hMC.condExp_add t (n - t) (measurable_fTrunc n m) hb
    have hidx : t + (n - t) = n := by omega
    simpa [Y, condFun, hidx] using h
  filter_upwards [h1, h2, ae_isHRNTraj θ] with ω hω1 hω2 htraj
  dsimp only [martDiff]
  rw [hω1, hω2]
  obtain ⟨c, hc⟩ := htraj.2 t
  rw [hc]
  exact abs_condFun_step_sub_le θ hK ht (htraj.vertexCount_le t) c

/-- Uniform $O(n \log^2(n + 2))$ upper bound on the variance of the empirical in-degree count
$N_m^{\mathrm{in}}(n)$ when $\beta < 1$. -/
theorem exists_const_variance_inDegCount_le (θ : HRNParams) (hβ : θ.beta < 1) :
    ∃ C > 0, ∀ (n m : ℕ),
      ProbabilityTheory.variance (fun ω : ℕ → HRNState => ((ω n).inDegCount m : ℝ))
        (hrnPathLaw θ) ≤ C * (n : ℝ) * (1 + Real.log ((n : ℝ) + 2)) ^ 2 := by
  obtain ⟨K, hK_pos, hK⟩ := exists_const_abs_integral_pow_inDegCount_sub_le θ hβ
  refine ⟨K ^ 2, sq_pos_of_pos hK_pos, fun n m => ?_⟩
  let μ := hrnPathLaw θ
  let X : (ℕ → HRNState) → ℝ := fun ω => ((ω n).inDegCount m : ℝ)
  let Y : (ℕ → HRNState) → ℝ := fun ω => fTrunc n m (ω n)
  have hXY : X =ᵐ[μ] Y := by
    filter_upwards [ae_isHRNTraj θ] with ω htraj
    exact (fTrunc_eq_of_vertexCount_le (htraj.vertexCount_le n)).symm
  have hY_meas : Measurable Y := (measurable_fTrunc n m).comp (measurable_pi_apply n)
  have hvar_eq : ProbabilityTheory.variance X μ =
      ∫ ω, (∑ t ∈ Finset.range n, martDiff θ n m t ω) ^ 2 ∂μ := by
    rw [ProbabilityTheory.variance_congr hXY,
      ProbabilityTheory.variance_eq_integral hY_meas.aemeasurable]
    refine integral_congr_ae ?_
    filter_upwards [sum_martDiff_ae_eq θ n m] with ω hω
    rw [hω]
  rw [hvar_eq, integral_sum_martDiff_sq θ n m n]
  let B : ℝ := K * (1 + Real.log ((n : ℝ) + 2))
  have hterm : ∀ t ∈ Finset.range n, ∫ ω, (martDiff θ n m t ω) ^ 2 ∂μ ≤ B ^ 2 := by
    intro t ht
    have ht_lt : t < n := Finset.mem_range.mp ht
    have hsq_le : ∀ᵐ ω ∂μ, (martDiff θ n m t ω) ^ 2 ≤ B ^ 2 := by
      filter_upwards [ae_abs_martDiff_le θ hK ht_lt] with ω hω
      nlinarith [abs_nonneg (martDiff θ n m t ω), abs_le.mp hω]
    have h1 := integral_mono_ae ((memLp_martDiff θ n m t).integrable_sq)
      (integrable_const (B ^ 2)) hsq_le
    simpa using h1
  calc
    ∑ t ∈ Finset.range n, ∫ ω, (martDiff θ n m t ω) ^ 2 ∂μ
      ≤ ∑ _ ∈ Finset.range n, B ^ 2 := Finset.sum_le_sum hterm
    _ = (n : ℝ) * B ^ 2 := by simp
    _ = K ^ 2 * (n : ℝ) * (1 + Real.log ((n : ℝ) + 2)) ^ 2 := by
        dsimp only [B]; ring

/-! ### Concentration and Convergence in Probability (Theorem 3) -/

/-- Concentration of the normalized empirical in-degree count $N_m^{\mathrm{in}}(n) / n$ around
its expectation $\mathbb{E}[N_m^{\mathrm{in}}(n)] / n$ in probability. -/
theorem tendstoInMeasure_inDegCount_sub_integral (θ : HRNParams) (hβ : θ.beta < 1) (m : ℕ) :
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) =>
        ((ω n).inDegCount m : ℝ) / (n : ℝ) -
          (∫ ω', ((ω' n).inDegCount m : ℝ) ∂(hrnPathLaw θ)) / (n : ℝ))
      Filter.atTop (fun _ => (0 : ℝ)) := by
  obtain ⟨C, _, hvar⟩ := exists_const_variance_inDegCount_le θ hβ
  rw [MeasureTheory.tendstoInMeasure_iff_dist]
  intro ε hε
  let μ := hrnPathLaw θ
  let B : ℕ → ℝ := fun n => C * (1 + Real.log ((n : ℝ) + 2)) ^ 2 / ((n : ℝ) * ε ^ 2)
  have hB_tendsto : Tendsto B atTop (nhds 0) := by
    have hlog_sub : Tendsto
        (fun n : ℕ => (1 + Real.log ((n : ℝ) + 2)) ^ 2 / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have hshift : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
      have hcomp0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num)).comp hshift
      have hcomp : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) ^ 2 / ((n : ℝ) + 2))
          atTop (nhds 0) := by
        simpa [Function.comp_def] using hcomp0
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hshift
      have h20 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp hshift
      have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) atTop (nhds 0) := by
        simpa [Function.comp_def] using h20
      have hcomb : Tendsto (fun n : ℕ =>
          1 / ((n : ℝ) + 2) + 2 * (Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) +
            Real.log ((n : ℝ) + 2) ^ 2 / ((n : ℝ) + 2)) atTop (nhds 0) := by
        simpa using (h1.add (h2.const_mul 2)).add hcomp
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      field_simp [hpos.ne']
      ring
    have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / (n : ℝ)) atTop (nhds 1) := by
      have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul 2)
      rw [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      field_simp [hpos.ne']
    have hmul := (hlog_sub.mul hratio).const_mul (C / ε ^ 2)
    rw [zero_mul, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    dsimp only [B]
    field_simp [hn_pos.ne', hn2_pos.ne', hε.ne']
  have hB_enn : Tendsto (fun n => ENNReal.ofReal (B n)) atTop (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal hB_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_enn
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let X : (ℕ → HRNState) → ℝ := fun ω => ((ω n).inDegCount m : ℝ)
  have hX_meas : AEStronglyMeasurable X μ :=
    ((measurable_of_countable (fun s : HRNState => (s.inDegCount m : ℝ))).comp
      (measurable_pi_apply n)).aestronglyMeasurable
  have hX_mem : MemLp X 2 μ := by
    rw [memLp_two_iff_integrable_sq hX_meas]
    refine (integrable_const (((n : ℝ) + 1) ^ 2)).mono' (hX_meas.pow 2) ?_
    filter_upwards [ae_isHRNTraj θ] with ω htraj
    have hd_le : (ω n).inDegCount m ≤ n + 1 :=
      ((ω n).inDegCount_le_vertexCount m).trans (htraj.vertexCount_le n)
    have hr_le : ((ω n).inDegCount m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hd_le
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [X]
    nlinarith [Nat.cast_nonneg (α := ℝ) ((ω n).inDegCount m)]
  have hsub_eq :
      {ω : ℕ → HRNState | ε ≤ dist (X ω / (n : ℝ) - (∫ ω', X ω' ∂μ) / (n : ℝ)) 0} =
        {ω : ℕ → HRNState | (n : ℝ) * ε ≤ |X ω - ∫ ω', X ω' ∂μ|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, ← sub_div, abs_div,
      abs_of_pos hn_pos]
    rw [le_div_iff₀ hn_pos, mul_comm ε (n : ℝ)]
  rw [hsub_eq]
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hX_mem (mul_pos hn_pos hε)
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hden_pos : 0 < ((n : ℝ) * ε) ^ 2 := sq_pos_of_pos (mul_pos hn_pos hε)
  calc
    ProbabilityTheory.variance X μ / ((n : ℝ) * ε) ^ 2
      ≤ (C * (n : ℝ) * (1 + Real.log ((n : ℝ) + 2)) ^ 2) / ((n : ℝ) * ε) ^ 2 :=
        div_le_div_of_nonneg_right (hvar n m) hden_pos.le
    _ = B n := by
        dsimp only [B]
        field_simp [hn_pos.ne', hε.ne']

/-- Convergence in probability of the normalized empirical in-degree count
$N_m^{\mathrm{in}}(n) / n \xrightarrow{p} \tilde{\psi}_m^{\mathrm{in}}$ as $n \to \infty$. -/
theorem tendstoInMeasure_inDegCount_div (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) (m : ℕ) :
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => ((ω n).inDegCount m : ℝ) / (n : ℝ))
      Filter.atTop (fun _ => limitDegreeProbIn θ m) := by
  let μ := hrnPathLaw θ
  let a : ℕ → ℝ := fun n => (∫ ω', ((ω' n).inDegCount m : ℝ) ∂μ) / (n : ℝ)
  have ha_tendsto : Tendsto a atTop (nhds (limitDegreeProbIn θ m)) :=
    tendsto_integral_inDegCount_div θ hp hab hβ m
  have hsub := (MeasureTheory.tendstoInMeasure_iff_dist.mp
    (tendstoInMeasure_inDegCount_sub_integral θ hβ m))
  rw [MeasureTheory.tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_tendsto (ε / 2) (half_pos hε)
  have hhalf := hsub (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  have h1 : |a n - limitDegreeProbIn θ m| < ε / 2 := by
    simpa [Real.dist_eq] using hN n hn
  have htri : |((ω n).inDegCount m : ℝ) / (n : ℝ) - limitDegreeProbIn θ m| ≤
      |((ω n).inDegCount m : ℝ) / (n : ℝ) - a n| + |a n - limitDegreeProbIn θ m| := by
    simpa using abs_sub_le (((ω n).inDegCount m : ℝ) / (n : ℝ)) (a n) (limitDegreeProbIn θ m)
  dsimp only [a] at htri h1
  linarith

/-- Convergence in probability of the normalized empirical out-degree count
$N_m^{\mathrm{out}}(n) / n \xrightarrow{p} \tilde{\psi}_m^{\mathrm{out}}$ as $n \to \infty$,
obtained from `tendstoInMeasure_inDegCount_div` by edge-reversal duality. -/
theorem tendstoInMeasure_outDegCount_div (θ : HRNParams) (hp : 0 < θ.p)
    (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) (m : ℕ) :
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => ((ω n).outDegCount m : ℝ) / (n : ℝ))
      Filter.atTop (fun _ => limitDegreeProbOut θ m) := by
  have h_in := tendstoInMeasure_inDegCount_div θ.swapInOut
    (by simpa using hp) (by simpa [add_comm] using hbg) (by simpa using hβ) m
  let revPath : (ℕ → HRNState) → (ℕ → HRNState) := fun ω k => (ω k).reverse
  have hrev_meas : Measurable revPath :=
    measurable_pi_iff.mpr fun k =>
      (measurable_of_countable HRNState.reverse).comp (measurable_pi_apply k)
  rw [MeasureTheory.tendstoInMeasure_iff_dist] at h_in ⊢
  intro ε hε
  have h1 := h_in ε hε
  refine h1.congr fun n => ?_
  have hset_meas :
      MeasurableSet {ω : ℕ → HRNState | ε ≤ dist (((ω n).inDegCount m : ℝ) / (n : ℝ))
        (limitDegreeProbIn θ.swapInOut m)} :=
    measurableSet_le measurable_const
      (((measurable_of_countable (fun s : HRNState => (s.inDegCount m : ℝ) / (n : ℝ))).comp
        (measurable_pi_apply n)).dist measurable_const)
  rw [← hrnPathLaw_map_reverse θ, Measure.map_apply hrev_meas hset_meas]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, revPath, HRNState.inDegCount_reverse,
    ← limitDegreeProbOut_eq_swapInOut]

/-- **Theorem 3**: for any HRN parameter vector $\bm{\theta}$ with $p > 0$,
$\alpha + \beta > 0$, $\beta + \gamma > 0$, and $\beta < 1$, the normalized empirical in-degree
and out-degree counts converge in probability to $\tilde{\psi}_m^{\mathrm{in}}$ and
$\tilde{\psi}_m^{\mathrm{out}}$ respectively for every $m \ge 0$. -/
theorem thm_degnum (θ : HRNParams) (hp : 0 < θ.p) (hab : 0 < θ.alpha + θ.beta)
    (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) (m : ℕ) :
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => ((ω n).inDegCount m : ℝ) / (n : ℝ))
      Filter.atTop (fun _ => limitDegreeProbIn θ m) ∧
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => ((ω n).outDegCount m : ℝ) / (n : ℝ))
      Filter.atTop (fun _ => limitDegreeProbOut θ m) :=
  ⟨tendstoInMeasure_inDegCount_div θ hp hab hβ m,
   tendstoInMeasure_outDegCount_div θ hp hbg hβ m⟩

/-- Whenever $\alpha \ne \gamma$, $p > 0$, $\beta + \gamma > 0$, and $\beta < 1$, the normalized
empirical out-degree counts $N_0^{\mathrm{out}}(n) / n$ do **not** converge in probability to
the verbatim printed value `limitDegreeProbOutPrinted θ 0` (Equation (9)). -/
theorem not_tendstoInMeasure_outDegCount_div_limitDegreeProbOutPrinted_zero (θ : HRNParams)
    (hp : 0 < θ.p) (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) (hne : θ.alpha ≠ θ.gamma) :
    ¬ MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => ((ω n).outDegCount 0 : ℝ) / (n : ℝ))
      Filter.atTop (fun _ => limitDegreeProbOutPrinted θ 0) := by
  intro hprinted
  have htrue := tendstoInMeasure_outDegCount_div θ hp hbg hβ 0
  have hdiff := limitDegreeProbOutPrinted_zero_ne_limitDegreeProbOut_zero θ hp hbg hβ hne
  let δ : ℝ := dist (limitDegreeProbOutPrinted θ 0) (limitDegreeProbOut θ 0) / 3
  have hδ : 0 < δ := div_pos (dist_pos.mpr hdiff) (by norm_num)
  have h1 := (MeasureTheory.tendstoInMeasure_iff_dist.mp hprinted) δ hδ
  have h2 := (MeasureTheory.tendstoInMeasure_iff_dist.mp htrue) δ hδ
  have hsum := h1.add h2
  rw [add_zero] at hsum
  have hle : ∀ n : ℕ, (1 : ℝ≥0∞) ≤
      (hrnPathLaw θ) {ω | δ ≤ dist (((ω n).outDegCount 0 : ℝ) / (n : ℝ))
        (limitDegreeProbOutPrinted θ 0)} +
      (hrnPathLaw θ) {ω | δ ≤ dist (((ω n).outDegCount 0 : ℝ) / (n : ℝ))
        (limitDegreeProbOut θ 0)} := by
    intro n
    let A := {ω : ℕ → HRNState | δ ≤ dist (((ω n).outDegCount 0 : ℝ) / (n : ℝ))
      (limitDegreeProbOutPrinted θ 0)}
    let B := {ω : ℕ → HRNState | δ ≤ dist (((ω n).outDegCount 0 : ℝ) / (n : ℝ))
      (limitDegreeProbOut θ 0)}
    have huniv : Set.univ ⊆ A ∪ B := by
      intro ω _
      by_contra hnot
      simp only [Set.mem_union, not_or, A, B, Set.mem_ofPred_eq, not_le] at hnot
      have htri : dist (limitDegreeProbOutPrinted θ 0) (limitDegreeProbOut θ 0) ≤
          dist (((ω n).outDegCount 0 : ℝ) / (n : ℝ)) (limitDegreeProbOutPrinted θ 0) +
          dist (((ω n).outDegCount 0 : ℝ) / (n : ℝ)) (limitDegreeProbOut θ 0) :=
        dist_triangle_left _ _ _
      have hdp : 0 < dist (limitDegreeProbOutPrinted θ 0) (limitDegreeProbOut θ 0) :=
        dist_pos.mpr hdiff
      dsimp only [δ] at hnot
      linarith
    calc
      (1 : ℝ≥0∞) = (hrnPathLaw θ) Set.univ := measure_univ.symm
      _ ≤ (hrnPathLaw θ) (A ∪ B) := measure_mono huniv
      _ ≤ (hrnPathLaw θ) A + (hrnPathLaw θ) B := measure_union_le A B
  have hle_lim : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto hsum (Eventually.of_forall hle)
  exact not_le_of_gt zero_lt_one hle_lim

/-- Concrete refutation on the Table 1 configuration `table1Config2` ($\alpha = 0.8$, $\beta = 0.1$,
$\gamma = 0.1$, $p = 0.8$, $\delta_{\mathrm{in}} = 1.3$, $\delta_{\mathrm{out}} = 0.7$): the
empirical zero-out-degree proportion $N_0^{\mathrm{out}}(n) / n$ does not converge in
probability to the verbatim printed Equation (9) limit. -/
theorem not_tendstoInMeasure_outDegCount_div_limitDegreeProbOutPrinted_table1Config2 :
    ¬ MeasureTheory.TendstoInMeasure (hrnPathLaw table1Config2)
      (fun (n : ℕ) (ω : ℕ → HRNState) => ((ω n).outDegCount 0 : ℝ) / (n : ℝ))
      Filter.atTop (fun _ => limitDegreeProbOutPrinted table1Config2 0) := by
  have hp : 0 < table1Config2.p := by rw [table1Config2_p]; norm_num
  have hbg : 0 < table1Config2.beta + table1Config2.gamma := by
    rw [table1Config2_beta, table1Config2_gamma]; norm_num
  have hβ : table1Config2.beta < 1 := by rw [table1Config2_beta]; norm_num
  have hne : table1Config2.alpha ≠ table1Config2.gamma := by
    rw [table1Config2_alpha, table1Config2_gamma]; norm_num
  exact not_tendstoInMeasure_outDegCount_div_limitDegreeProbOutPrinted_zero table1Config2
    hp hbg hβ hne

end

end Papers.arxiv_2101_04611
