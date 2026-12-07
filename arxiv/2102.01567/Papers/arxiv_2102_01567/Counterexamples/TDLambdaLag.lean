module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "A Lyapunov Theory for Finite-Sample Guarantees of
   Asynchronous Q-Learning and TD-Learning Variants", arXiv:2102.01567 (v4),
   https://arxiv.org/abs/2102.01567. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2102_01567.RL.TDLambda
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2102_01567.Counterexamples.TDLambdaLagMatrix

/-!
# Counterexample to Literal Lemma E.2(2) Lag and Random RHS (`arXiv:2102.01567v4`)

Constructs an explicit 2-state, 1-action ergodic MDP satisfying every hypothesis of Theorem 3.4
(`τ = 0`, `t_α = 1`, `k = 2^21 ≥ t_α + 2τ + 1`, `α (t_α + 2τ + 1) ≤ (1/782)(1 - β₄)(1 - γλ)^2`),
where the expected drift `𝔼[②] ≥ 19000 α^2`, while on a positive-probability cylinder event `E`,
the literal Lemma E.2(2) (`\label{le:TDlambda1}`, line 1840) right-hand side with lag `t_α + τ`
and un-expected `‖V_k - V_π‖_2^2` is strictly smaller than `2100 α^2 / (1 - γλ)^2`.

## Main declarations
* `lagP`, `lagPi`, `lagR`: explicit 2-state, 1-action ergodic counterexample MDP.
* `tdLambda_erratum_lag_counterexample`: full Theorem 3.4-admissible counterexample to literal
  `\label{le:TDlambda1}` (2) (`arXiv.tex` line 1840).

## Source correspondence
`arXiv.tex` (`arXiv:2102.01567v4`): `\label{le:TDlambda1}` (2) (line 1840), `\label{thm:TDlambda}`
(line 707).
-/

@[expose] public section
namespace Papers.arxiv_2102_01567
open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal

section MDPCounterexample

/-- Two-state, single-action transition kernel with probability `1/10` to `true` and
`9/10` to `false`. -/
noncomputable def lagP (_ : Bool) (_ : Fin 1) (s' : Bool) : ℝ := if s' then 1 / 10 else 9 / 10

/-- Deterministic single-action policy `lagPi ≡ 1` on `Bool × Fin 1`. -/
def lagPi : Matrix Bool (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Constant zero reward function `lagR ≡ 0` on `Bool × Fin 1`. -/
def lagR (_ : Bool) (_ : Fin 1) : ℝ := 0

private noncomputable def lagStat (s : Bool) : ℝ := if s then 1 / 10 else 9 / 10

private noncomputable def lagV₀ : EuclideanSpace ℝ Bool :=
  WithLp.toLp 2 (fun _ ↦ (10 ^ 5 : ℝ))

private noncomputable def lagU {Ω : Type*} (S_seq : ℕ → Ω → Bool)
    (A_seq : ℕ → Ω → Fin 1) : ℕ → Ω → EuclideanSpace ℝ Bool :=
  tdLambdaIterate lagR (1 / 2) 0 (fun _ ↦ 1 / 40000) S_seq A_seq lagV₀

private noncomputable def lagV {Ω : Type*} (S_seq : ℕ → Ω → Bool)
    (A_seq : ℕ → Ω → Fin 1) : ℕ → Ω → EuclideanSpace ℝ Bool :=
  tdLambdaIterate lagR (1 / 2) (1 / (10 : ℝ) ^ 100) (fun _ ↦ 1 / 40000) S_seq A_seq lagV₀

private lemma lagP_isMDP : IsMDPTransitionKernel lagP :=
  fun _ ↦ ⟨fun _ s' ↦ by cases s' <;> norm_num [lagP],
   fun _ ↦ by simp [lagP]; norm_num⟩

private lemma lagPi_isStoch : IsStochasticMatrix lagPi :=
  ⟨fun _ _ ↦ by simp [lagPi], fun _ ↦ by simp [lagPi]⟩

private lemma lag_isOnPolicyErgodic : IsOnPolicyErgodic lagP lagPi := by
  have hM (s s' : Bool) : 0 < mdpPolicyTransitionMatrix lagP lagPi s s' := by
    cases s' <;> simp [mdpPolicyTransitionMatrix_apply, lagP, lagPi]
  have hp : (mdpPolicyTransitionMatrix lagP lagPi).IsPrimitive :=
    ⟨fun i j ↦ (hM i j).le, 1, one_pos, fun i j ↦ by simpa using hM i j⟩
  exact ⟨lagP_isMDP, lagPi_isStoch, hp.isIrreducible,
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp hp).2⟩

private lemma lag_policyMat_apply (s s' : Bool) :
    mdpPolicyTransitionMatrix lagP lagPi s s' = lagStat s' := by
  simp [mdpPolicyTransitionMatrix_apply, lagP, lagPi, lagStat]

private lemma lag_onPolicyStationary_eq :
    onPolicyStationary lagP lagPi = lagStat := by
  ext s
  have h := congr_fun (isStationaryMeasure_onPolicyStationary lag_isOnPolicyErgodic) s
  simp only [vecMul, dotProduct, lag_policyMat_apply, ← sum_mul,
    (isProbDist_onPolicyStationary lag_isOnPolicyErgodic).sum_eq_one, one_mul] at h
  exact h.symm

private lemma lag_maxTv_zero :
    (mdpPolicyTransitionMatrix lagP lagPi).maxTvDist lagStat 0 = 9 / 10 := by
  refine le_antisymm (maxTvDist_le_of_forall (by norm_num) fun ν hν ↦ ?_) ?_
  · rw [pow_zero, vecMul_one, tvDistVec_apply, Fintype.sum_bool]
    have h0 := hν.nonneg false; have h1 := hν.nonneg true
    have hs : ν true + ν false = 1 := by simpa [Fintype.sum_bool] using hν.sum_eq_one
    rw [show lagStat true = 1 / 10 from rfl, show lagStat false = 9 / 10 from rfl]
    rcases le_or_gt (ν true) (1 / 10) with ht | ht <;>
      [rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)];
       rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]] <;> linarith
  · have hν : IsProbDist (fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
      ⟨fun b ↦ by cases b <;> norm_num, by simp⟩
    have htv := tvDistVec_vecMul_pow_le_maxTvDist
      (mdpPolicyTransitionMatrix lagP lagPi) lagStat 0 hν
    have heq : tvDistVec ((fun b : Bool ↦ if b then (1 : ℝ) else 0) ᵥ*
        (mdpPolicyTransitionMatrix lagP lagPi) ^ 0) lagStat = 9 / 10 := by
      rw [pow_zero, vecMul_one, tvDistVec_apply, Fintype.sum_bool]
      simp [lagStat]; norm_num
    linarith

private lemma lag_mixingTime_eq_one :
    (mdpPolicyTransitionMatrix lagP lagPi).mixingTime (onPolicyStationary lagP lagPi) (1 / 40000) =
      1 := by
  rw [lag_onPolicyStationary_eq]
  have h1 : (mdpPolicyTransitionMatrix lagP lagPi).maxTvDist lagStat 1 ≤ 1 / 40000 :=
    maxTvDist_le_of_forall (by norm_num) fun ν hν ↦ by
      have hrow : ν ᵥ* mdpPolicyTransitionMatrix lagP lagPi ^ 1 = lagStat := by
        ext s; simp only [pow_one, vecMul, dotProduct, lag_policyMat_apply, ← sum_mul,
          hν.sum_eq_one, one_mul]
      rw [hrow, tvDistVec_self]; norm_num
  refine le_antisymm (mixingTime_le_of_le h1) ?_
  by_contra! hlt
  have h0 : (mdpPolicyTransitionMatrix lagP lagPi).mixingTime lagStat (1 / 40000) = 0 := by omega
  have hm := h0 ▸ maxTvDist_mixingTime_le ⟨1, h1⟩
  linarith [lag_maxTv_zero]

private lemma lag_truncLevel_eq_zero :
    tdLambdaTruncLevel (1 / 2) (1 / (10 : ℝ) ^ 100) (1 / 40000) = 0 := by
  rw [tdLambdaTruncLevel_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (by norm_num))

private lemma sm_tdLambda {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → Bool} {A_seq : ℕ → Ω → Fin 1} (hS : ∀ k, Measurable[𝒢 k] (S_seq k))
    (lam : ℝ) (V₀ : EuclideanSpace ℝ Bool) :
    ∀ m : ℕ, StronglyMeasurable[𝒢 m] (tdLambdaIterate lagR (1 / 2) lam (fun _ ↦ 1 / 40000)
      S_seq A_seq V₀ m) := by
  intro m
  induction m with
  | zero => exact stronglyMeasurable_const
  | succ m ih =>
    have hm := ih.mono (𝒢.mono (Nat.le_succ m))
    let U := tdLambdaIterate lagR (1 / 2) lam (fun _ ↦ 1 / 40000) S_seq A_seq V₀
    have hcoord (s : Bool) : StronglyMeasurable[𝒢 (m + 1)] (fun ω ↦ (U (m + 1) ω).ofLp s) := by
      have hu (b : Bool) : StronglyMeasurable[𝒢 (m + 1)] (fun ω ↦ (U m ω).ofLp b) :=
        ((PiLp.continuous_apply 2 (fun _ : Bool ↦ ℝ) b).measurable.comp
          hm.measurable).stronglyMeasurable
      have huS (S_f : Ω → Bool) (hSf : Measurable[𝒢 (m + 1)] S_f) :
          StronglyMeasurable[𝒢 (m + 1)] (fun ω ↦ (U m ω).ofLp (S_f ω)) := by
        have heq : (fun ω ↦ (U m ω).ofLp (S_f ω)) =
            fun ω ↦ if S_f ω then (U m ω).ofLp true else (U m ω).ofLp false := by
          ext ω; cases S_f ω <;> rfl
        exact heq ▸ StronglyMeasurable.ite ((MeasurableSet.of_discrete (s := {true})).preimage hSf)
          (hu true) (hu false)
      have hetr : StronglyMeasurable[𝒢 (m + 1)]
          (fun ω ↦ eligibilityTrace (1 / 2) lam S_seq m ω s) := by
        have heq : (fun ω ↦ eligibilityTrace (1 / 2) lam S_seq m ω s) =
            fun ω ↦ ∑ i ∈ range (m + 1),
              ((1 / 2 : ℝ) * lam) ^ (m - i) * (if S_seq i ω = s then (1 : ℝ) else 0) := by
          ext ω; rw [eligibilityTrace_apply]
        rw [heq]
        refine Finset.stronglyMeasurable_fun_sum (range (m + 1)) fun i hi ↦ ?_
        have hi' : i ≤ m + 1 := (mem_range.mp hi).le
        have hf : StronglyMeasurable[𝒢 (m + 1)]
            (fun ω ↦ if S_seq i ω = s then (1 : ℝ) else 0) :=
          Measurable.stronglyMeasurable
            ((Measurable.of_discrete (f := fun b : Bool ↦ if b = s then (1 : ℝ) else 0)).comp
              ((hS i).mono (𝒢.mono hi') le_rfl))
        exact hf.const_mul _
      have heq : (fun ω ↦ (U (m + 1) ω).ofLp s) = fun ω ↦
          (U m ω).ofLp s + (1 / 40000 : ℝ) * eligibilityTrace (1 / 2) lam S_seq m ω s *
            ((1 / 2 : ℝ) * (U m ω).ofLp (S_seq (m + 1) ω) - (U m ω).ofLp (S_seq m ω)) := by
        ext ω
        dsimp only [U]; rw [tdLambdaIterate_succ, WithLp.ofLp_toLp, tdTemporalDiff_apply]
        simp [lagR]
      rw [heq]
      exact (hu s).add ((hetr.const_mul _).mul (((huS _ (hS (m + 1))).const_mul _).sub
        (huS _ ((hS m).mono (𝒢.mono (Nat.le_succ m)) le_rfl))))
    exact ((PiLp.continuous_toLp 2 (fun _ : Bool ↦ ℝ)).measurable.comp
      ((@measurable_pi_iff _ _ _ (𝒢 (m + 1)) _ _).mpr fun s ↦
        (hcoord s).measurable)).stronglyMeasurable

private lemma hetr_tdZero {Ω : Type*} (S_seq : ℕ → Ω → Bool) (m : ℕ) (ω : Ω) (s : Bool) :
    eligibilityTrace (1 / 2) 0 S_seq m ω s = if S_seq m ω = s then 1 else 0 := by
  rw [eligibilityTrace_apply, sum_range_succ]
  have h0 : ∑ i ∈ range m, ((1 / 2 : ℝ) * 0) ^ (m - i) *
      (if S_seq i ω = s then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun i hi ↦ by
      have hne : m - i ≠ 0 := by have := mem_range.mp hi; omega
      simp [mul_zero, zero_pow hne]
  rw [h0]
  simp

private lemma tdZero_bounds {Ω : Type*} (S_seq : ℕ → Ω → Bool) (A_seq : ℕ → Ω → Fin 1) :
    ∀ m ω s, 0 ≤ (lagU S_seq A_seq m ω).ofLp s ∧ (lagU S_seq A_seq m ω).ofLp s ≤ 10 ^ 5 := by
  intro m
  induction m with
  | zero =>
    intro ω s; dsimp only [lagU, lagV₀]
    rw [tdLambdaIterate_zero, WithLp.ofLp_toLp]; norm_num
  | succ m ih =>
    intro ω s
    dsimp only [lagU]
    rw [tdLambdaIterate_succ, WithLp.ofLp_toLp, hetr_tdZero, tdTemporalDiff_apply]
    simp only [lagR, zero_add]
    obtain ⟨h0s, h1s⟩ := ih ω s
    obtain ⟨h0S, h1S⟩ := ih ω (S_seq m ω)
    obtain ⟨h0N, h1N⟩ := ih ω (S_seq (m + 1) ω)
    dsimp only [lagU] at h0s h1s h0S h1S h0N h1N
    by_cases hs : S_seq m ω = s
    · subst hs; simp only [↓reduceIte]; constructor <;> nlinarith
    · simp only [hs, ↓reduceIte, mul_zero, zero_mul, add_zero]; exact ⟨h0s, h1s⟩

private lemma tdLambda_sub_tdZero_le {Ω : Type*} (S_seq : ℕ → Ω → Bool) (A_seq : ℕ → Ω → Fin 1) :
    ∀ m ≤ 2 ^ 21, ∀ ω s,
      |(lagV S_seq A_seq m ω).ofLp s - (lagU S_seq A_seq m ω).ofLp s| ≤
        (m : ℝ) / (10 : ℝ) ^ 95 := by
  intro m hm ω s
  induction m generalizing s with
  | zero => simp [lagU, lagV]
  | succ m ih =>
    have ih' : ∀ b, |(lagV S_seq A_seq m ω).ofLp b - (lagU S_seq A_seq m ω).ofLp b| ≤
        (m : ℝ) / (10 : ℝ) ^ 95 := fun b ↦ ih (Nat.le_of_succ_le hm) b
    have hm_le : (m : ℝ) / (10 : ℝ) ^ 95 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (m : ℝ) ≤ (2 ^ 21 : ℕ) := by exact_mod_cast Nat.le_of_succ_le hm
      norm_num at this ⊢; linarith
    have hU_bd (b : Bool) : |(lagU S_seq A_seq m ω).ofLp b| ≤ 10 ^ 5 := by
      obtain ⟨h0, h1⟩ := tdZero_bounds S_seq A_seq m ω b
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hV_bd (b : Bool) : |(lagV S_seq A_seq m ω).ofLp b| ≤ 10 ^ 5 + 1 := by
      have htri := abs_sub_abs_le_abs_sub ((lagV S_seq A_seq m ω).ofLp b)
        ((lagU S_seq A_seq m ω).ofLp b)
      linarith [hU_bd b, ih' b]
    have hV_td : |(1 / 2 : ℝ) * (lagV S_seq A_seq m ω).ofLp (S_seq (m + 1) ω) -
        (lagV S_seq A_seq m ω).ofLp (S_seq m ω)| ≤ 2 * 10 ^ 5 := by
      have ht := abs_sub_le ((1 / 2 : ℝ) * (lagV S_seq A_seq m ω).ofLp (S_seq (m + 1) ω)) 0
        ((lagV S_seq A_seq m ω).ofLp (S_seq m ω))
      simp only [sub_zero, zero_sub, abs_neg] at ht
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      linarith [hV_bd (S_seq (m + 1) ω), hV_bd (S_seq m ω)]
    have hetr_U := hetr_tdZero S_seq m ω s
    have hetr_V : eligibilityTrace (1 / 2) (1 / (10 : ℝ) ^ 100) S_seq m ω s =
        (if S_seq m ω = s then 1 else 0) +
          ∑ i ∈ range m, ((1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100)) ^ (m - i) *
            (if S_seq i ω = s then 1 else 0) := by
      rw [eligibilityTrace_apply, sum_range_succ, add_comm]; simp
    have htail_bd : |∑ i ∈ range m, ((1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100)) ^ (m - i) *
        (if S_seq i ω = s then 1 else 0)| ≤ 1 / (10 : ℝ) ^ 100 := by
      have hnn : 0 ≤ ∑ i ∈ range m, ((1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100)) ^ (m - i) *
          (if S_seq i ω = s then 1 else 0) := sum_nonneg fun i _ ↦ by
        refine mul_nonneg (pow_nonneg (by norm_num) _) ?_; split_ifs <;> norm_num
      rw [abs_of_nonneg hnn]
      have hterm (i : ℕ) (hi : i ∈ range m) :
          ((1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100)) ^ (m - i) * (if S_seq i ω = s then 1 else 0) ≤
            (1 / 2 : ℝ) ^ (m - 1 - i) * ((1 / 2 : ℝ) / (10 : ℝ) ^ 100) := by
        have hi' : i < m := mem_range.mp hi
        have h1 : (if S_seq i ω = s then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have hexp : m - i = (m - 1 - i) + 1 := by omega
        have hpow : ((1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100)) ^ (m - i) ≤
            (1 / 2 : ℝ) ^ (m - 1 - i) * ((1 / 2 : ℝ) / (10 : ℝ) ^ 100) := by
          rw [hexp, pow_succ, mul_pow]
          have hp1 : (1 / (10 : ℝ) ^ 100) ^ (m - 1 - i) ≤ 1 :=
            pow_le_one₀ (by positivity) (by norm_num)
          have h10 : 0 ≤ (1 / 2 : ℝ) ^ (m - 1 - i) := by positivity
          have ha : (1 / 2 : ℝ) ^ (m - 1 - i) * (1 / (10 : ℝ) ^ 100) ^ (m - 1 - i) ≤
              (1 / 2 : ℝ) ^ (m - 1 - i) := mul_le_of_le_one_right h10 hp1
          nlinarith [show 0 ≤ (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100) by positivity]
        exact (mul_le_of_le_one_right (pow_nonneg (by positivity) _) h1).trans hpow
      refine (sum_le_sum hterm).trans ?_
      rw [← sum_mul, sum_range_reflect (fun r ↦ (1 / 2 : ℝ) ^ r) m]
      have hgeom : ∑ r ∈ range m, (1 / 2 : ℝ) ^ r ≤ 2 := by
        have hsum := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).sum_le_tsum (range m) fun _ _ ↦ by positivity
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum
        linarith
      nlinarith
    set tail := ∑ i ∈ range m, ((1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100)) ^ (m - i) *
      (if S_seq i ω = s then 1 else 0)
    have hdiff_eq : (lagV S_seq A_seq (m + 1) ω).ofLp s - (lagU S_seq A_seq (m + 1) ω).ofLp s =
        (if S_seq m ω = s then
          (1 - 1 / 40000 : ℝ) *
              ((lagV S_seq A_seq m ω).ofLp s - (lagU S_seq A_seq m ω).ofLp s) +
            (1 / 80000 : ℝ) *
              ((lagV S_seq A_seq m ω).ofLp (S_seq (m + 1) ω) -
                (lagU S_seq A_seq m ω).ofLp (S_seq (m + 1) ω))
        else (lagV S_seq A_seq m ω).ofLp s - (lagU S_seq A_seq m ω).ofLp s) +
        (1 / 40000 : ℝ) * tail *
          ((1 / 2 : ℝ) * (lagV S_seq A_seq m ω).ofLp (S_seq (m + 1) ω) -
            (lagV S_seq A_seq m ω).ofLp (S_seq m ω)) := by
      dsimp only [lagV, lagU]
      rw [tdLambdaIterate_succ, tdLambdaIterate_succ]
      simp only [hetr_V, hetr_U, tdTemporalDiff_apply, lagR, zero_add]
      by_cases hs : S_seq m ω = s
      · subst hs; simp only [↓reduceIte]; ring
      · simp only [hs, ↓reduceIte]; ring
    have hmain_bd : |if S_seq m ω = s then
        (1 - 1 / 40000 : ℝ) *
            ((lagV S_seq A_seq m ω).ofLp s - (lagU S_seq A_seq m ω).ofLp s) +
          (1 / 80000 : ℝ) *
            ((lagV S_seq A_seq m ω).ofLp (S_seq (m + 1) ω) -
              (lagU S_seq A_seq m ω).ofLp (S_seq (m + 1) ω))
      else (lagV S_seq A_seq m ω).ofLp s - (lagU S_seq A_seq m ω).ofLp s| ≤
        (m : ℝ) / (10 : ℝ) ^ 95 := by
      have hmn : (0 : ℝ) ≤ (m : ℝ) / (10 : ℝ) ^ 95 := by positivity
      split_ifs
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 40000), abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 80000)]
        linarith [ih' s, ih' (S_seq (m + 1) ω), hmn]
      · exact ih' s
    have hres_bd : |(1 / 40000 : ℝ) * tail *
        ((1 / 2 : ℝ) * (lagV S_seq A_seq m ω).ofLp (S_seq (m + 1) ω) -
          (lagV S_seq A_seq m ω).ofLp (S_seq m ω))| ≤ 1 / (10 : ℝ) ^ 95 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      have h1 := mul_le_mul_of_nonneg_left htail_bd (by norm_num : (0 : ℝ) ≤ 1 / 40000)
      have hmul := mul_le_mul h1 hV_td (by positivity) (by positivity)
      linarith [show (1 / 40000 : ℝ) * (1 / (10 : ℝ) ^ 100) * (2 * 10 ^ 5) ≤
        1 / (10 : ℝ) ^ 95 by norm_num]
    rw [hdiff_eq]
    refine (abs_add_le _ _).trans ?_
    rw [Nat.cast_add, Nat.cast_one, add_div]
    exact add_le_add hmain_bd hres_bd

private noncomputable def quadProd {Ω : Type*} (S_seq : ℕ → Ω → Bool) (A_seq : ℕ → Ω → Fin 1)
    (m : ℕ) (r : Fin 8) (ω : Ω) : ℝ :=
  (if S_seq m ω = bS r then (1 : ℝ) else 0) *
    (lagU S_seq A_seq m ω).ofLp (bI r) * (lagU S_seq A_seq m ω).ofLp (bJ r)

private lemma quadProd_stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ} {S_seq : ℕ → Ω → Bool} (hS : ∀ k, Measurable[𝒢 k] (S_seq k))
    (A_seq : ℕ → Ω → Fin 1) (m : ℕ) (r : Fin 8) :
    StronglyMeasurable[𝒢 m] (quadProd S_seq A_seq m r) := by
  have hsmU := sm_tdLambda (A_seq := A_seq) hS 0 lagV₀ m
  have hi : StronglyMeasurable[𝒢 m] (fun ω ↦ if S_seq m ω = bS r then (1 : ℝ) else 0) :=
    ((Measurable.of_discrete (f := fun b : Bool ↦ if b = bS r then (1 : ℝ) else 0)).comp
      (hS m)).stronglyMeasurable
  have h1 : StronglyMeasurable[𝒢 m] (fun ω ↦ (lagU S_seq A_seq m ω).ofLp (bI r)) :=
    ((PiLp.continuous_apply 2 (fun _ : Bool ↦ ℝ) (bI r)).measurable.comp
      hsmU.measurable).stronglyMeasurable
  have h2 : StronglyMeasurable[𝒢 m] (fun ω ↦ (lagU S_seq A_seq m ω).ofLp (bJ r)) :=
    ((PiLp.continuous_apply 2 (fun _ : Bool ↦ ℝ) (bJ r)).measurable.comp
      hsmU.measurable).stronglyMeasurable
  exact (hi.mul h1).mul h2

private lemma quadProd_abs_le {Ω : Type*} (S_seq : ℕ → Ω → Bool) (A_seq : ℕ → Ω → Fin 1)
    (m : ℕ) (r : Fin 8) (ω : Ω) : |quadProd S_seq A_seq m r ω| ≤ 10 ^ 10 := by
  have hbd1 := tdZero_bounds S_seq A_seq m ω (bI r)
  have hbd2 := tdZero_bounds S_seq A_seq m ω (bJ r)
  dsimp only [quadProd]
  rw [abs_mul, abs_mul, abs_of_nonneg hbd1.1, abs_of_nonneg hbd2.1]
  have h0 : |if S_seq m ω = bS r then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
  have h1 := mul_le_mul h0 hbd1.2 hbd1.1 zero_le_one
  have h2 := mul_le_mul h1 hbd2.2 hbd2.1 (by norm_num)
  linarith

private lemma tdZero_step_eq {Ω : Type*} (S_seq : ℕ → Ω → Bool) (A_seq : ℕ → Ω → Fin 1)
    (m : ℕ) (ω : Ω) (i' : Bool) :
    (lagU S_seq A_seq (m + 1) ω).ofLp i' = ∑ i : Bool,
      ((stepNat (S_seq m ω) (S_seq (m + 1) ω) i' i : ℝ) / 80000) *
        (lagU S_seq A_seq m ω).ofLp i := by
  dsimp only [lagU]; rw [tdLambdaIterate_succ, WithLp.ofLp_toLp, hetr_tdZero, tdTemporalDiff_apply]
  simp only [lagR, zero_add]
  rw [← lag_tdZero_step_arith (S_seq m ω) (S_seq (m + 1) ω) i'
    (fun b ↦ (tdLambdaIterate lagR (1 / 2) 0 (fun _ ↦ 1 / 40000) S_seq A_seq lagV₀ m ω).ofLp b)]
  split_ifs <;> ring

private lemma v_rec_eq {μ : Measure (ℕ → Fin 1 × Bool)} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory lagP lagPi (Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool))
      (fun k ω ↦ (ω k).2) (fun k ω ↦ (ω (k + 1)).1) μ)
    (hInit : ∀ s : Bool, μ.real {ω | (ω 0).2 = s} = lagStat s) :
    let S_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2
    let A_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1
    let v (m : ℕ) (r : Fin 8) : ℝ := ∫ ω, quadProd S_seq A_seq m r ω ∂μ
    (∀ m r, v m r = ((mExact ^ m) *ᵥ ((10 ^ 9 : ℝ) • c0Real)) r) := by
  intro S_seq A_seq v m
  have hS : ∀ k, Measurable[Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool) k] (S_seq k) := hT.1
  let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool)
  induction m with
  | zero =>
    intro r
    have heq : quadProd S_seq A_seq 0 r = fun ω ↦
        (10 ^ 10 : ℝ) * ({ω' | (ω' 0).2 = bS r}).indicator (1 : (ℕ → Fin 1 × Bool) → ℝ) ω := by
      ext ω; dsimp only [quadProd, S_seq, lagU, lagV₀]
      rw [tdLambdaIterate_zero, WithLp.ofLp_toLp]
      simp [Set.indicator_apply]; split_ifs <;> ring
    have hind_m : MeasurableSet {ω' : ℕ → Fin 1 × Bool | (ω' 0).2 = bS r} :=
      (ℱ.le 0) _ ((MeasurableSet.of_discrete (s := {bS r})).preimage (hS 0))
    dsimp only [v]; rw [heq, integral_const_mul, integral_indicator_one hind_m, hInit (bS r)]
    simpa [lagStat] using lag_mExact_base_eq r
  | succ m ih =>
    intro r
    let ind (s' : Bool) : (ℕ → Fin 1 × Bool) → ℝ :=
      ({ω | A_seq m ω = 0 ∧ S_seq (m + 1) ω = s'}).indicator 1
    have hind_m (s' : Bool) :
        MeasurableSet {ω : ℕ → Fin 1 × Bool | A_seq m ω = 0 ∧ S_seq (m + 1) ω = s'} :=
      ((ℱ.le (m + 1)) _ ((MeasurableSet.of_discrete (s := {0})).preimage (hT.2.1 m))).inter
        ((ℱ.le (m + 1)) _ ((MeasurableSet.of_discrete (s := {s'})).preimage (hS (m + 1))))
    have hind_int (s' : Bool) : Integrable (ind s') μ :=
      (integrable_const (1 : ℝ)).indicator (hind_m s')
    let coeff (s' : Bool) (c : Fin 8) : ℝ := lagMCoeff r s' c
    have hdecomp (ω : ℕ → Fin 1 × Bool) : quadProd S_seq A_seq (m + 1) r ω =
        ∑ s' : Bool, ∑ c : Fin 8, coeff s' c * quadProd S_seq A_seq m c ω * ind s' ω := by
      have ha0 : A_seq m ω = 0 := Subsingleton.elim _ _
      have hs1_sum : ∀ f : Bool → ℝ, (∑ s' : Bool, f s' * ind s' ω) = f (S_seq (m + 1) ω) :=
        fun f ↦ by
          cases hs : S_seq (m + 1) ω <;> simp [ind, Set.indicator_apply, ha0, hs]
      simp_rw [← sum_mul]; rw [hs1_sum]
      by_cases hr : S_seq (m + 1) ω = bS r
      · simp only [hr]
        have hstep1 := tdZero_step_eq S_seq A_seq m ω (bI r)
        have hstep2 := tdZero_step_eq S_seq A_seq m ω (bJ r)
        rw [hr] at hstep1 hstep2
        dsimp only [quadProd]
        simp only [hr, ↓reduceIte, one_mul]
        rw [hstep1, hstep2]
        have hsum_c : (∑ c : Fin 8, coeff (bS r) c *
              ((if S_seq m ω = bS c then (1 : ℝ) else 0) *
                (lagU S_seq A_seq m ω).ofLp (bI c) * (lagU S_seq A_seq m ω).ofLp (bJ c))) =
            ∑ s : Bool, ∑ i : Bool, ∑ j : Bool, (if S_seq m ω = s then (1 : ℝ) else 0) *
              (((stepNat s (bS r) (bI r) i : ℝ) / 80000) * (lagU S_seq A_seq m ω).ofLp i) *
              (((stepNat s (bS r) (bJ r) j : ℝ) / 80000) * (lagU S_seq A_seq m ω).ofLp j) := by
          rw [← Equiv.sum_comp lagBEquiv.symm]
          simp only [Fintype.sum_prod_type]
          refine sum_congr rfl fun s _ ↦ sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
          dsimp only [coeff]
          rw [lagMCoeff_eq_of_eq rfl, lagBEquiv_symm_bS, lagBEquiv_symm_bI, lagBEquiv_symm_bJ]
          ring
        rw [hsum_c]
        cases S_seq m ω <;> simp <;> ring
      · dsimp only [quadProd]; simp only [hr, ↓reduceIte, zero_mul]
        symm; exact sum_eq_zero fun c _ ↦ by
          simp [coeff, lagMCoeff_eq_zero_of_ne hr c]
    have hterm_int (s' : Bool) (c : Fin 8) :
        Integrable (fun ω ↦ coeff s' c * quadProd S_seq A_seq m c ω * ind s' ω) μ := by
      have hsm : StronglyMeasurable[ℱ m] (fun ω ↦ coeff s' c * quadProd S_seq A_seq m c ω) :=
        (quadProd_stronglyMeasurable hS A_seq m c).const_mul (coeff s' c)
      have hbdd : ∀ ω, ‖coeff s' c * quadProd S_seq A_seq m c ω‖ ≤ |coeff s' c| * 10 ^ 10 := by
        intro ω
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (quadProd_abs_le S_seq A_seq m c ω) (abs_nonneg _)
      exact (hind_int s').bdd_mul (hsm.mono (ℱ.le m)).aestronglyMeasurable
        (Eventually.of_forall hbdd)
    have hce_term (s' : Bool) (c : Fin 8) :
        μ[fun ω ↦ coeff s' c * quadProd S_seq A_seq m c ω * ind s' ω | ℱ m] =ᵐ[μ]
          fun ω ↦ coeff s' c * quadProd S_seq A_seq m c ω * lagStat s' := by
      have hsm : StronglyMeasurable[ℱ m] (fun ω ↦ coeff s' c * quadProd S_seq A_seq m c ω) :=
        (quadProd_stronglyMeasurable hS A_seq m c).const_mul (coeff s' c)
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hsm (hterm_int s' c) (hind_int s'),
        hT.2.2 m 0 s'] with ω h1 h2
      rw [Pi.mul_apply] at h1
      change μ[(fun x ↦ coeff s' c * quadProd S_seq A_seq m c x) * ind s' | ℱ m] ω = _
      rw [h1, h2]
      cases s' <;> simp [lagPi, lagP, lagStat]
    have hint_term (s' : Bool) (c : Fin 8) :
        ∫ ω, coeff s' c * quadProd S_seq A_seq m c ω * ind s' ω ∂μ =
          coeff s' c * lagStat s' * v m c := by
      rw [← integral_condExp (ℱ.le m), integral_congr_ae (hce_term s' c)]
      simp_rw [show ∀ ω, coeff s' c * quadProd S_seq A_seq m c ω * lagStat s' =
          (coeff s' c * lagStat s') * quadProd S_seq A_seq m c ω from fun _ ↦ by ring]
      rw [integral_const_mul]
    have hcoeff_stat (c : Fin 8) : ∑ s' : Bool, coeff s' c * lagStat s' = mExact r c := by
      simpa [coeff, lagStat] using lagMCoeff_stat_sum r c
    have hsum_int (s' : Bool) :
        Integrable (fun ω ↦ ∑ c : Fin 8, coeff s' c * quadProd S_seq A_seq m c ω * ind s' ω) μ :=
      integrable_finsetSum univ fun c _ ↦ hterm_int s' c
    dsimp only [v]
    simp_rw [hdecomp]
    rw [integral_finsetSum univ fun s' _ ↦ hsum_int s']
    have hinner : (∑ s' : Bool,
        ∫ ω, ∑ c : Fin 8, coeff s' c * quadProd S_seq A_seq m c ω * ind s' ω ∂μ) =
        ∑ s' : Bool, ∑ c : Fin 8, coeff s' c * lagStat s' * v m c :=
      sum_congr rfl fun s' _ ↦
        (integral_finsetSum univ fun c _ ↦ hterm_int s' c).trans
          (sum_congr rfl fun c _ ↦ hint_term s' c)
    rw [hinner, sum_comm]
    calc ∑ c : Fin 8, ∑ s' : Bool, coeff s' c * lagStat s' * v m c
        = ∑ c : Fin 8, (∑ s' : Bool, coeff s' c * lagStat s') * v m c := by
          refine sum_congr rfl fun c _ ↦ by rw [← sum_mul]
      _ = ∑ c : Fin 8, mExact r c * ((mExact ^ m) *ᵥ ((10 ^ 9 : ℝ) • c0Real)) c := by
          refine sum_congr rfl fun c _ ↦ by rw [hcoeff_stat c, ih c]
      _ = (mExact *ᵥ ((mExact ^ m) *ᵥ ((10 ^ 9 : ℝ) • c0Real))) r := rfl
      _ = ((mExact ^ (m + 1)) *ᵥ ((10 ^ 9 : ℝ) • c0Real)) r := by
          rw [mulVec_mulVec, ← pow_succ']

private lemma lag_mdpPolicyValue_zero : mdpPolicyValue lagP lagR (1 / 2) lagPi = 0 := by
  refine (eq_mdpPolicyValue_of_fixedPt lagP_isMDP lagR (by norm_num) (by norm_num) lagPi_isStoch
    (funext fun s ↦ ?_)).symm
  simp [mdpPolicyBellmanOp_apply, mdpPolicyCost_apply, mdpPolicyTransitionMatrix_apply,
    lagR, lagPi, lagP]

private lemma lag_truncOp_zero_eq (lam : ℝ) :
    tdLambdaTruncOp lagR (1 / 2) lam 0 = tdLambdaTruncOp lagR (1 / 2) 0 0 := by
  ext W y s
  simp [tdLambdaTruncOp_apply]

private lemma lag_traceStat0 (q : Fin 1 → Bool) (a : Fin 1) (s₁ : Bool) :
    traceWindowStationary lagP lagPi lagStat 0 (q, a, s₁) = lagStat (q 0) * lagStat s₁ := by
  have ha : a = 0 := Subsingleton.elim a 0
  subst ha
  change lagStat (q 0) * ((∏ _ : Fin 0, _) * (lagPi (q 0) 0 * lagP (q 0) 0 s₁)) = _
  simp [lagPi, lagP, lagStat]

private lemma lag_barF0_sub_false (W : EuclideanSpace ℝ Bool) :
    (expectedOp (tdLambdaTruncOp lagR (1 / 2) 0 0)
        (traceWindowStationary lagP lagPi lagStat 0) W - W).ofLp false =
      (-99 / 200 : ℝ) * W.ofLp false + (9 / 200 : ℝ) * W.ofLp true := by
  rw [WithLp.ofLp_sub, Pi.sub_apply, expectedOp_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, lag_traceStat0]
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp [lagStat, tdLambdaTruncOp_apply, tdTemporalDiff_apply, lagR]
  ring

private lemma lag_barF0_sub_true (W : EuclideanSpace ℝ Bool) :
    (expectedOp (tdLambdaTruncOp lagR (1 / 2) 0 0)
        (traceWindowStationary lagP lagPi lagStat 0) W - W).ofLp true =
      (9 / 200 : ℝ) * W.ofLp false - (19 / 200 : ℝ) * W.ofLp true := by
  rw [WithLp.ofLp_sub, Pi.sub_apply, expectedOp_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, lag_traceStat0]
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp [lagStat, tdLambdaTruncOp_apply, tdTemporalDiff_apply, lagR]
  ring

private lemma fin_zero_add_one_eq_zero (i : Fin (0 + 1)) : i = 0 :=
  Fin.ext (by omega)

private lemma sum_fin_zero_add_one {M : Type*} [AddCommMonoid M] (f : Fin (0 + 1) → M) :
    ∑ i : Fin (0 + 1), f i = f 0 :=
  Finset.sum_eq_single 0 (fun b _ hb ↦ absurd (fin_zero_add_one_eq_zero b) hb)
    (fun h ↦ absurd (Finset.mem_univ 0) h)

private lemma lag_F0_sub_apply (W : EuclideanSpace ℝ Bool) (s₀ s' b : Bool) :
    (tdLambdaTruncOp lagR (1 / 2) 0 0 W (fun _ ↦ s₀, 0, s') - W).ofLp b =
      if s₀ = b then (1 / 2 : ℝ) * W.ofLp s' - W.ofLp s₀ else 0 := by
  simp only [WithLp.ofLp_sub, Pi.sub_apply, tdLambdaTruncOp_apply, tdTemporalDiff_apply, lagR]
  rw [sum_fin_zero_add_one]
  simp only [Fin.val_zero, tsub_self, pow_zero, one_mul, zero_add]
  split_ifs with h <;> [rw [h]; skip] <;> ring

private lemma lag_qCond_sum_eq (W : EuclideanSpace ℝ Bool) (s₀ : Bool) :
    let F₀ := tdLambdaTruncOp lagR (1 / 2) 0 0
    let barF₀ := expectedOp F₀ (traceWindowStationary lagP lagPi lagStat 0)
    ∑ s' : Bool, inner ℝ W (F₀ W (fun _ ↦ s₀, 0, s') - barF₀ W) * lagStat s' =
      (1 / 200 : ℝ) * ∑ r : Fin 8, qCoeffReal r *
        ((if s₀ = bS r then (1 : ℝ) else 0) * W.ofLp (bI r) * W.ofLp (bJ r)) := by
  intro F₀ barF₀
  have hdiff (s' : Bool) (s : Bool) :
      (F₀ W (fun _ ↦ s₀, 0, s') - barF₀ W).ofLp s =
        (F₀ W (fun _ ↦ s₀, 0, s') - W).ofLp s - (barF₀ W - W).ofLp s := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
  have hF (s' : Bool) (s : Bool) :
      (F₀ W (fun _ ↦ s₀, 0, s') - W).ofLp s =
        if s₀ = s then (1 / 2 : ℝ) * W.ofLp s' - W.ofLp s₀ else 0 :=
    lag_F0_sub_apply W s₀ s' s
  have hbar (s : Bool) :
      (barF₀ W - W).ofLp s =
        if s then (9 / 200 : ℝ) * W.ofLp false - (19 / 200 : ℝ) * W.ofLp true
        else (-99 / 200 : ℝ) * W.ofLp false + (9 / 200 : ℝ) * W.ofLp true := by
    cases s <;> [exact lag_barF0_sub_false W; exact lag_barF0_sub_true W]
  have hterm (s' : Bool) : inner ℝ W (F₀ W (fun _ ↦ s₀, 0, s') - barF₀ W) =
      ∑ s : Bool, W.ofLp s * (F₀ W (fun _ ↦ s₀, 0, s') - barF₀ W).ofLp s := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine sum_congr rfl fun s _ ↦ ?_
    simp [star_trivial, mul_comm]
  simp_rw [hterm, hdiff, hF, hbar, lagStat]
  exact lag_qCond_arith s₀ W.ofLp

private lemma e_drift_tdZero_at {μ : Measure (ℕ → Fin 1 × Bool)} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory lagP lagPi (Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool))
      (fun k ω ↦ (ω k).2) (fun k ω ↦ (ω (k + 1)).1) μ) (k : ℕ)
    (hmarg : (50 : ℝ) ≤ ∑ r : Fin 8, qCoeffReal r *
      ∫ ω, quadProd (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2)
        (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1) k r ω ∂μ) :
    let S_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2
    let A_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1
    let F₀ := tdLambdaTruncOp lagR (1 / 2) 0 0
    let barF₀ := expectedOp F₀ (traceWindowStationary lagP lagPi lagStat 0)
    20000 * (1 / 40000 : ℝ) ^ 2 ≤
      ∫ ω, 2 * (1 / 40000 : ℝ) *
        inner ℝ (lagU S_seq A_seq k ω)
          (F₀ (lagU S_seq A_seq k ω) (trajTraceWindow S_seq A_seq 0 k ω) -
            barF₀ (lagU S_seq A_seq k ω)) ∂μ := by
  intro S_seq A_seq F₀ barF₀
  let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool)
  let U := lagU S_seq A_seq
  have hU_eq : U = lagU S_seq A_seq := rfl
  have hS := hT.1
  have hsmU : StronglyMeasurable[ℱ k] (U k) := sm_tdLambda (A_seq := A_seq) hS 0 lagV₀ k
  let g (s' : Bool) (ω : ℕ → Fin 1 × Bool) : ℝ :=
    2 * (1 / 40000 : ℝ) * inner ℝ (U k ω) (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - barF₀ (U k ω))
  let ind (s' : Bool) : (ℕ → Fin 1 × Bool) → ℝ :=
    ({ω | A_seq k ω = 0 ∧ S_seq (k + 1) ω = s'}).indicator 1
  have hind_m (s' : Bool) :
      MeasurableSet {ω : ℕ → Fin 1 × Bool | A_seq k ω = 0 ∧ S_seq (k + 1) ω = s'} :=
    ((ℱ.le (k + 1)) _ ((MeasurableSet.of_discrete (s := {0})).preimage (hT.2.1 k))).inter
      ((ℱ.le (k + 1)) _ ((MeasurableSet.of_discrete (s := {s'})).preimage (hS (k + 1))))
  have hind_int (s' : Bool) : Integrable (ind s') μ :=
    (integrable_const (1 : ℝ)).indicator (hind_m s')
  have hg_sm (s' : Bool) : StronglyMeasurable[ℱ k] (g s') := by
    have hu (b : Bool) : StronglyMeasurable[ℱ k] (fun ω ↦ (U k ω).ofLp b) :=
      ((PiLp.continuous_apply 2 (fun _ : Bool ↦ ℝ) b).measurable.comp
        hsmU.measurable).stronglyMeasurable
    have hS0 (b : Bool) : StronglyMeasurable[ℱ k] (fun ω ↦ if S_seq k ω = b then (1 : ℝ) else 0) :=
      ((Measurable.of_discrete (f := fun c : Bool ↦ if c = b then (1 : ℝ) else 0)).comp
        (hS k)).stronglyMeasurable
    have hdiff_s (b : Bool) : StronglyMeasurable[ℱ k] (fun ω ↦
        (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - barF₀ (U k ω)).ofLp b) := by
      have heq : (fun ω ↦ (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - barF₀ (U k ω)).ofLp b) =
          fun ω ↦ (if S_seq k ω = b then (1 : ℝ) else 0) *
            ((1 / 2 : ℝ) * (U k ω).ofLp s' - (U k ω).ofLp b) -
            (if b then (9 / 200 : ℝ) * (U k ω).ofLp false - (19 / 200 : ℝ) * (U k ω).ofLp true
            else (-99 / 200 : ℝ) * (U k ω).ofLp false + (9 / 200 : ℝ) * (U k ω).ofLp true) := by
        ext ω
        have h1 : (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - barF₀ (U k ω)).ofLp b =
            (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - U k ω).ofLp b -
            (barF₀ (U k ω) - U k ω).ofLp b := by
          simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
        rw [h1]
        have h2 : (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - U k ω).ofLp b =
            (if S_seq k ω = b then (1 : ℝ) else 0) *
              ((1 / 2 : ℝ) * (U k ω).ofLp s' - (U k ω).ofLp b) := by
          change (tdLambdaTruncOp lagR (1 / 2) 0 0 (U k ω) (fun _ ↦ S_seq k ω, 0, s') -
            U k ω).ofLp b = _
          rw [lag_F0_sub_apply]; split_ifs with h <;> [rw [h]; skip] <;> ring
        rw [h2]
        cases b
        · rw [lag_barF0_sub_false]; simp
        · rw [lag_barF0_sub_true]; simp
      rw [heq]
      refine ((hS0 b).mul (((hu s').const_mul _).sub (hu b))).sub ?_
      cases b <;> dsimp
      · exact ((hu false).const_mul _).add ((hu true).const_mul _)
      · exact ((hu false).const_mul _).sub ((hu true).const_mul _)
    have heq_g : g s' = fun ω ↦ 2 * (1 / 40000 : ℝ) *
        ((U k ω).ofLp true * (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - barF₀ (U k ω)).ofLp true +
        (U k ω).ofLp false *
          (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - barF₀ (U k ω)).ofLp false) := by
      ext ω; dsimp [g]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
      simp [star_trivial]; ring
    rw [heq_g]
    exact (((hu true).mul (hdiff_s true)).add ((hu false).mul (hdiff_s false))).const_mul _
  have hg_bd (s' : Bool) (ω : ℕ → Fin 1 × Bool) : |g s' ω| ≤ 10 ^ 6 := by
    have hUt := tdZero_bounds S_seq A_seq k ω true
    have hUf := tdZero_bounds S_seq A_seq k ω false
    have hUs := tdZero_bounds S_seq A_seq k ω s'
    rw [← hU_eq] at hUt hUf hUs
    have hf :
        |(F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - barF₀ (U k ω)).ofLp false| ≤ 10 ^ 5 := by
      have h1 : (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - barF₀ (U k ω)).ofLp false =
          (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - U k ω).ofLp false -
            (barF₀ (U k ω) - U k ω).ofLp false := by
        simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
      rw [h1, show (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - U k ω).ofLp false =
          (tdLambdaTruncOp lagR (1 / 2) 0 0 (U k ω) (fun _ ↦ S_seq k ω, 0, s') - U k ω).ofLp false
          from rfl,
        lag_F0_sub_apply, lag_barF0_sub_false]
      split_ifs with hs <;> [rw [hs]; skip] <;> rw [abs_le] <;> constructor <;> linarith
    have ht : |(F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - barF₀ (U k ω)).ofLp true| ≤ 10 ^ 5 := by
      have h1 : (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - barF₀ (U k ω)).ofLp true =
          (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - U k ω).ofLp true -
            (barF₀ (U k ω) - U k ω).ofLp true := by
        simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
      rw [h1, show (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - U k ω).ofLp true =
          (tdLambdaTruncOp lagR (1 / 2) 0 0 (U k ω) (fun _ ↦ S_seq k ω, 0, s') - U k ω).ofLp true
          from rfl,
        lag_F0_sub_apply, lag_barF0_sub_true]
      split_ifs with hs <;> [rw [hs]; skip] <;> rw [abs_le] <;> constructor <;> linarith
    have hinner : |inner ℝ (U k ω) (F₀ (U k ω) (fun _ ↦ S_seq k ω, 0, s') - barF₀ (U k ω))| ≤
        2 * 10 ^ 10 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool, star_trivial]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hUt.1, abs_of_nonneg hUf.1]
      have h1 := mul_le_mul ht hUt.2 hUt.1 (by norm_num)
      have h2 := mul_le_mul hf hUf.2 hUf.1 (by norm_num)
      linarith
    dsimp [g]; rw [abs_mul, abs_of_nonneg (by norm_num)]
    nlinarith [hinner]
  have hprod_int (s' : Bool) : Integrable (fun ω ↦ g s' ω * ind s' ω) μ :=
    (hind_int s').bdd_mul ((hg_sm s').mono (ℱ.le k)).aestronglyMeasurable
      (Eventually.of_forall (hg_bd s'))
  have hce (s' : Bool) :
      μ[fun ω ↦ g s' ω * ind s' ω | ℱ k] =ᵐ[μ] fun ω ↦ g s' ω * lagStat s' := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hg_sm s') (hprod_int s') (hind_int s'),
      hT.2.2 k 0 s'] with ω h1 h2
    rw [Pi.mul_apply] at h1
    change μ[(fun x ↦ g s' x) * ind s' | ℱ k] ω = _
    rw [h1, h2]
    cases s' <;> simp [lagPi, lagP, lagStat]
  have hint_s' (s' : Bool) : ∫ ω, g s' ω * ind s' ω ∂μ = ∫ ω, g s' ω * lagStat s' ∂μ := by
    rw [← integral_condExp (ℱ.le k), integral_congr_ae (hce s')]
  have hg_stat_int (s' : Bool) : Integrable (fun ω ↦ g s' ω * lagStat s') μ :=
    Integrable.of_bound
      ((((hg_sm s').mono (ℱ.le k)).mul_const _).aestronglyMeasurable) (10 ^ 6)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hl : |lagStat s'| ≤ 1 := by cases s' <;> norm_num [lagStat]
        nlinarith [hg_bd s' ω, abs_nonneg (g s' ω)])
  have hwin_eq (ω : ℕ → Fin 1 × Bool) :
      trajTraceWindow S_seq A_seq 0 k ω = (fun _ ↦ S_seq k ω, 0, S_seq (k + 1) ω) :=
    Prod.ext (funext fun i ↦ by rw [fin_zero_add_one_eq_zero i]; rfl)
      (Prod.ext (Subsingleton.elim _ _) rfl)
  have hdecomp_pt (ω : ℕ → Fin 1 × Bool) :
      2 * (1 / 40000 : ℝ) *
        inner ℝ (U k ω) (F₀ (U k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (U k ω)) =
        ∑ s' : Bool, g s' ω * ind s' ω := by
    have ha0 : A_seq k ω = 0 := Subsingleton.elim _ _
    rw [hwin_eq]
    cases hs : S_seq (k + 1) ω <;> simp [ind, Set.indicator_apply, ha0, hs, g]
  have hqp_int (r : Fin 8) : Integrable (fun ω ↦ quadProd S_seq A_seq k r ω) μ :=
    Integrable.of_bound
      ((quadProd_stronglyMeasurable hS A_seq k r).mono (ℱ.le k)).aestronglyMeasurable
      (10 ^ 10) (Eventually.of_forall fun ω ↦ quadProd_abs_le S_seq A_seq k r ω)
  have hstat_sum (ω : ℕ → Fin 1 × Bool) :
      (∑ s' : Bool, g s' ω * lagStat s') =
        (2 * (1 / 40000 : ℝ) * (1 / 200 : ℝ)) *
          ∑ r : Fin 8, qCoeffReal r * quadProd S_seq A_seq k r ω := by
    have hl := lag_qCond_sum_eq (U k ω) (S_seq k ω)
    dsimp only [g]
    simp_rw [mul_assoc (2 * (1 / 40000 : ℝ)), ← mul_sum]
    rw [hl]
    simp only [quadProd, ← hU_eq]
  simp_rw [← hU_eq]
  rw [show (fun ω ↦ 2 * (1 / 40000 : ℝ) *
        inner ℝ (U k ω) (F₀ (U k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (U k ω))) =
      fun ω ↦ ∑ s' : Bool, g s' ω * ind s' ω from funext hdecomp_pt,
    integral_finsetSum univ fun s' _ ↦ hprod_int s']
  simp_rw [hint_s']
  rw [← integral_finsetSum univ fun s' _ ↦ hg_stat_int s']
  simp_rw [hstat_sum]
  rw [integral_const_mul, integral_finsetSum univ fun r _ ↦ (hqp_int r).const_mul (qCoeffReal r)]
  simp_rw [integral_const_mul]
  nlinarith [hmarg]

private lemma lag_hmarg {μ : Measure (ℕ → Fin 1 × Bool)} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory lagP lagPi (Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool))
      (fun k ω ↦ (ω k).2) (fun k ω ↦ (ω (k + 1)).1) μ)
    (hInit : ∀ s : Bool, μ.real {ω | (ω 0).2 = s} = lagStat s) (m : ℕ) (hm : m = 2 ^ 21) :
    (50 : ℝ) ≤ ∑ r : Fin 8, qCoeffReal r *
      ∫ ω, quadProd (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2)
        (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1) m r ω ∂μ := by
  subst hm
  have hsm : ∑ r : Fin 8, qCoeffReal r *
      ∫ ω, quadProd (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2)
        (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1) (2 ^ 21) r ω ∂μ =
      (10 ^ 9 : ℝ) * ∑ r : Fin 8, qCoeffReal r * ((mExact ^ (2 ^ 21)) *ᵥ c0Real) r := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    have hvr : ∫ ω, quadProd (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2)
        (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1) (2 ^ 21) r ω ∂μ =
        ((mExact ^ (2 ^ 21)) *ᵥ ((10 ^ 9 : ℝ) • c0Real)) r := v_rec_eq hT hInit (2 ^ 21) r
    rw [hvr, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsm]
  exact lag_margin_mExact

private lemma e_drift_tdZero {μ : Measure (ℕ → Fin 1 × Bool)} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory lagP lagPi (Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool))
      (fun k ω ↦ (ω k).2) (fun k ω ↦ (ω (k + 1)).1) μ)
    (hInit : ∀ s : Bool, μ.real {ω | (ω 0).2 = s} = lagStat s) :
    let S_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2
    let A_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1
    let F₀ := tdLambdaTruncOp lagR (1 / 2) 0 0
    let barF₀ := expectedOp F₀ (traceWindowStationary lagP lagPi lagStat 0)
    let k : ℕ := 2 ^ 21
    20000 * (1 / 40000 : ℝ) ^ 2 ≤
      ∫ ω, 2 * (1 / 40000 : ℝ) *
        inner ℝ (lagU S_seq A_seq k ω)
          (F₀ (lagU S_seq A_seq k ω) (trajTraceWindow S_seq A_seq 0 k ω) -
            barF₀ (lagU S_seq A_seq k ω)) ∂μ := by
  intro S_seq A_seq F₀ barF₀ k
  have hgen (m : ℕ) (hm : m = 2 ^ 21) : 20000 * (1 / 40000 : ℝ) ^ 2 ≤
      ∫ ω, 2 * (1 / 40000 : ℝ) *
        inner ℝ (lagU S_seq A_seq m ω)
          (F₀ (lagU S_seq A_seq m ω) (trajTraceWindow S_seq A_seq 0 m ω) -
            barF₀ (lagU S_seq A_seq m ω)) ∂μ :=
    e_drift_tdZero_at hT m (lag_hmarg hT hInit m hm)
  exact hgen k rfl

private lemma e_drift_tdLambda_at {μ : Measure (ℕ → Fin 1 × Bool)} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory lagP lagPi (Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool))
      (fun k ω ↦ (ω k).2) (fun k ω ↦ (ω (k + 1)).1) μ) (k : ℕ)
    (hk_bd : (k : ℝ) / (10 : ℝ) ^ 95 ≤ 1 / (10 : ℝ) ^ 88) (hk_le : k ≤ 2 ^ 21)
    (he0 : 20000 * (1 / 40000 : ℝ) ^ 2 ≤
      ∫ ω, 2 * (1 / 40000 : ℝ) *
        inner ℝ (lagU (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2)
            (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1) k ω)
          (tdLambdaTruncOp lagR (1 / 2) 0 0
              (lagU (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2)
                (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1) k ω)
              (trajTraceWindow (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2)
                (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1) 0 k ω) -
            expectedOp (tdLambdaTruncOp lagR (1 / 2) 0 0)
              (traceWindowStationary lagP lagPi lagStat 0)
              (lagU (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2)
                (fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1) k ω)) ∂μ) :
    let S_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2
    let A_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1
    let γ : ℝ := 1 / 2
    let lam : ℝ := 1 / (10 : ℝ) ^ 100
    let α : ℝ := 1 / 40000
    let V₀ : EuclideanSpace ℝ Bool := WithLp.toLp 2 (fun _ ↦ (10 ^ 5 : ℝ))
    let V := tdLambdaIterate lagR γ lam (fun _ ↦ α) S_seq A_seq V₀
    let Vπ : EuclideanSpace ℝ Bool := WithLp.toLp 2 (mdpPolicyValue lagP lagR γ lagPi)
    let F := tdLambdaTruncOp lagR γ lam (tdLambdaTruncLevel γ lam α)
    let barF := expectedOp F (traceWindowStationary lagP lagPi (onPolicyStationary lagP lagPi)
      (tdLambdaTruncLevel γ lam α))
    19000 * α ^ 2 ≤ ∫ ω, 2 * α *
      inner ℝ (V k ω - Vπ) (F (V k ω) (trajTraceWindow S_seq A_seq
        (tdLambdaTruncLevel γ lam α) k ω) - barF (V k ω)) ∂μ := by
  intro S_seq A_seq γ lam α V₀ V Vπ F barF
  let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool)
  let U := tdLambdaIterate lagR (1 / 2) 0 (fun _ ↦ 1 / 40000) S_seq A_seq V₀
  have hV_eq : V = lagV S_seq A_seq := rfl
  have hU_eq : U = lagU S_seq A_seq := rfl
  let F₀ := tdLambdaTruncOp lagR (1 / 2) 0 0
  let barF₀ := expectedOp F₀ (traceWindowStationary lagP lagPi lagStat 0)
  have hτ : tdLambdaTruncLevel γ lam α = 0 := lag_truncLevel_eq_zero
  have hVπ : Vπ = 0 := by
    dsimp only [Vπ, γ]; rw [lag_mdpPolicyValue_zero]; ext s; simp
  have hτ_pt (ω : ℕ → Fin 1 × Bool) :
      F (V k ω) (trajTraceWindow S_seq A_seq (tdLambdaTruncLevel γ lam α) k ω) - barF (V k ω) =
        F₀ (V k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (V k ω) := by
    have haux (t : ℕ) (ht : t = 0) (W : EuclideanSpace ℝ Bool) :
        tdLambdaTruncOp lagR γ lam t W (trajTraceWindow S_seq A_seq t k ω) -
          expectedOp (tdLambdaTruncOp lagR γ lam t)
            (traceWindowStationary lagP lagPi (onPolicyStationary lagP lagPi) t) W =
          F₀ W (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ W := by
      subst ht
      dsimp only [γ, F₀, barF₀]
      rw [lag_truncOp_zero_eq lam, lag_onPolicyStationary_eq]
    exact haux (tdLambdaTruncLevel γ lam α) hτ (V k ω)
  have hγ : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by norm_num [lam]⟩
  have hF_0 (y : TraceWindow Bool (Fin 1) 0) : F₀ 0 y = 0 := by
    ext s; simp [F₀, tdLambdaTruncOp_apply, tdTemporalDiff_apply, lagR]
  have hbarF_0 : barF₀ 0 = 0 := by
    ext s; simp [barF₀, expectedOp_apply, hF_0]
  have hU_norm (ω : ℕ → Fin 1 × Bool) : ‖U k ω‖ ≤ 2 * 10 ^ 5 := by
    have h0 := tdZero_bounds S_seq A_seq k ω true
    have h1 := tdZero_bounds S_seq A_seq k ω false
    rw [← hU_eq] at h0 h1
    have hsq : ‖U k ω‖ ^ 2 ≤ (2 * 10 ^ 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [h0.1, h0.2, h1.1, h1.2]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hVU_norm (ω : ℕ → Fin 1 × Bool) : ‖V k ω - U k ω‖ ≤ 2 / (10 : ℝ) ^ 88 := by
    have ht := tdLambda_sub_tdZero_le S_seq A_seq k hk_le ω true
    have hf := tdLambda_sub_tdZero_le S_seq A_seq k hk_le ω false
    rw [← hV_eq, ← hU_eq] at ht hf
    have hsq : ‖V k ω - U k ω‖ ^ 2 ≤ (2 / (10 : ℝ) ^ 88 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      have ht' : |(V k ω).ofLp true - (U k ω).ofLp true| ≤ 1 / (10 : ℝ) ^ 88 :=
        ht.trans hk_bd
      have hf' : |(V k ω).ofLp false - (U k ω).ofLp false| ≤ 1 / (10 : ℝ) ^ 88 :=
        hf.trans hk_bd
      have ht2 : ((V k ω).ofLp true - (U k ω).ofLp true) ^ 2 ≤ (1 / (10 : ℝ) ^ 88) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht' 2
      have hf2 : ((V k ω).ofLp false - (U k ω).ofLp false) ^ 2 ≤ (1 / (10 : ℝ) ^ 88) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hf' 2
      linarith [ht2, hf2, show (0 : ℝ) ≤ (1 / (10 : ℝ) ^ 88) ^ 2 by positivity]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hV_norm (ω : ℕ → Fin 1 × Bool) : ‖V k ω‖ ≤ 3 * 10 ^ 5 := by
    have htri := norm_add_le (V k ω - U k ω) (U k ω)
    rw [sub_add_cancel] at htri
    linarith [htri, hU_norm ω, hVU_norm ω,
      show (2 : ℝ) / (10 : ℝ) ^ 88 ≤ 10 ^ 5 by norm_num]
  have hΔ_lip (W₁ W₂ : EuclideanSpace ℝ Bool) (y : TraceWindow Bool (Fin 1) 0) :
      ‖(F₀ W₁ y - barF₀ W₁) - (F₀ W₂ y - barF₀ W₂)‖ ≤ 7 * ‖W₁ - W₂‖ := by
    have h1 : ‖F₀ W₁ y - F₀ W₂ y‖ ≤ 6 * ‖W₁ - W₂‖ := by
      have hraw := norm_tdLambdaTruncOp_sub_le (R := lagR) hγ hlam 0 W₁ W₂ y
      dsimp only [γ] at hraw
      rw [lag_truncOp_zero_eq lam] at hraw
      have hden : 3 / (1 - (1 / 2 : ℝ) * lam) ≤ 6 := by
        rw [div_le_iff₀ (by norm_num [lam])]; norm_num [lam]
      exact hraw.trans (mul_le_mul_of_nonneg_right hden (norm_nonneg _))
    have h2 : ‖barF₀ W₁ - barF₀ W₂‖ ≤ 1 * ‖W₁ - W₂‖ := by
      have hraw :=
        norm_expectedOp_tdLambdaTruncOp_sub_le lag_isOnPolicyErgodic lagR hγ hlam 0 W₁ W₂
      have hβ := (tdLambdaContractionFactor_mem_Ioo lag_isOnPolicyErgodic hγ hlam 0).2
      dsimp only [γ] at hraw
      rw [lag_truncOp_zero_eq lam, lag_onPolicyStationary_eq] at hraw
      exact hraw.trans (mul_le_mul_of_nonneg_right hβ.le (norm_nonneg _))
    rw [show (F₀ W₁ y - barF₀ W₁) - (F₀ W₂ y - barF₀ W₂) =
        (F₀ W₁ y - F₀ W₂ y) - (barF₀ W₁ - barF₀ W₂) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hpt_diff (ω : ℕ → Fin 1 × Bool) :
      |2 * α * inner ℝ (V k ω) (F₀ (V k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (V k ω)) -
        2 * α * inner ℝ (U k ω) (F₀ (U k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (U k ω))| ≤
        1000 * α ^ 2 := by
    let y := trajTraceWindow S_seq A_seq 0 k ω
    let ΔV := F₀ (V k ω) y - barF₀ (V k ω)
    let ΔU := F₀ (U k ω) y - barF₀ (U k ω)
    have hΔV : ‖ΔV‖ ≤ 21 * 10 ^ 5 := by
      have h1 := hΔ_lip (V k ω) 0 y
      rw [hF_0, hbarF_0, sub_zero, sub_zero, sub_zero] at h1
      linarith [hV_norm ω]
    have hΔVU : ‖ΔV - ΔU‖ ≤ 7 * ‖V k ω - U k ω‖ := hΔ_lip (V k ω) (U k ω) y
    have hid : inner ℝ (V k ω) ΔV - inner ℝ (U k ω) ΔU =
        inner ℝ (V k ω - U k ω) ΔV + inner ℝ (U k ω) (ΔV - ΔU) := by
      simp only [inner_sub_left, inner_sub_right]; ring
    have hcs1 : |inner ℝ (V k ω - U k ω) ΔV| ≤ (2 / (10 : ℝ) ^ 88) * (21 * 10 ^ 5) :=
      (abs_real_inner_le_norm (V k ω - U k ω) ΔV).trans
        (mul_le_mul (hVU_norm ω) hΔV (norm_nonneg _) (by positivity))
    have hcs2 : |inner ℝ (U k ω) (ΔV - ΔU)| ≤ (2 * 10 ^ 5) * (7 * (2 / (10 : ℝ) ^ 88)) :=
      (abs_real_inner_le_norm (U k ω) (ΔV - ΔU)).trans
        (mul_le_mul (hU_norm ω) (hΔVU.trans (mul_le_mul_of_nonneg_left (hVU_norm ω) (by norm_num)))
          (norm_nonneg _) (by positivity))
    have hin : |inner ℝ (V k ω) ΔV - inner ℝ (U k ω) ΔU| ≤ 1 / (10 : ℝ) ^ 80 := by
      rw [hid]
      have ht := (abs_add_le _ _).trans (add_le_add hcs1 hcs2)
      linarith [show (2 / (10 : ℝ) ^ 88) * (21 * 10 ^ 5) +
          (2 * 10 ^ 5) * (7 * (2 / (10 : ℝ) ^ 88)) ≤ 1 / (10 : ℝ) ^ 80 by norm_num]
    rw [show 2 * α * inner ℝ (V k ω) ΔV - 2 * α * inner ℝ (U k ω) ΔU =
        2 * α * (inner ℝ (V k ω) ΔV - inner ℝ (U k ω) ΔU) by ring,
      abs_mul, abs_of_nonneg (by norm_num [α])]
    exact (mul_le_mul_of_nonneg_left hin (by norm_num [α])).trans (by norm_num [α])
  have hcont (a b : Bool) : Continuous (fun w : EuclideanSpace ℝ Bool ↦
      2 * α * inner ℝ w (F₀ w (fun _ ↦ a, 0, b) - barF₀ w)) :=
    continuous_const.mul (continuous_id.inner
      (LipschitzWith.of_dist_le_mul (K := ⟨7, by norm_num⟩) fun w₁ w₂ ↦
        hΔ_lip w₁ w₂ (fun _ ↦ a, 0, b)).continuous)
  have hsm_drift (l : ℝ) : StronglyMeasurable (fun ω ↦ 2 * α * inner ℝ
      (tdLambdaIterate lagR γ l (fun _ ↦ α) S_seq A_seq V₀ k ω)
      (F₀ (tdLambdaIterate lagR γ l (fun _ ↦ α) S_seq A_seq V₀ k ω)
        (trajTraceWindow S_seq A_seq 0 k ω) -
        barF₀ (tdLambdaIterate lagR γ l (fun _ ↦ α) S_seq A_seq V₀ k ω))) := by
    let W := tdLambdaIterate lagR γ l (fun _ ↦ α) S_seq A_seq V₀ k
    have hsmW : StronglyMeasurable W := (sm_tdLambda (A_seq := A_seq) hT.1 l V₀ k).mono (ℱ.le k)
    have hwin_eq (ω : ℕ → Fin 1 × Bool) :
        trajTraceWindow S_seq A_seq 0 k ω = (fun _ ↦ S_seq k ω, 0, S_seq (k + 1) ω) :=
      Prod.ext (funext fun i ↦ by rw [fin_zero_add_one_eq_zero i]; rfl)
        (Prod.ext (Subsingleton.elim _ _) rfl)
    have heq : (fun ω ↦ 2 * α * inner ℝ (W ω) (F₀ (W ω) (trajTraceWindow S_seq A_seq 0 k ω) -
        barF₀ (W ω))) = fun ω ↦ if S_seq k ω then
          (if S_seq (k + 1) ω then
            2 * α * inner ℝ (W ω) (F₀ (W ω) (fun _ ↦ true, 0, true) - barF₀ (W ω))
          else 2 * α * inner ℝ (W ω) (F₀ (W ω) (fun _ ↦ true, 0, false) - barF₀ (W ω)))
        else
          (if S_seq (k + 1) ω then
            2 * α * inner ℝ (W ω) (F₀ (W ω) (fun _ ↦ false, 0, true) - barF₀ (W ω))
          else 2 * α * inner ℝ (W ω) (F₀ (W ω) (fun _ ↦ false, 0, false) - barF₀ (W ω))) := by
      ext ω; rw [hwin_eq]
      cases S_seq k ω <;> cases S_seq (k + 1) ω <;> simp
    rw [heq]
    have hm1 : MeasurableSet {ω : ℕ → Fin 1 × Bool | S_seq k ω = true} :=
      (ℱ.le k) _ ((MeasurableSet.of_discrete (s := {true})).preimage (hT.1 k))
    have hm2 : MeasurableSet {ω : ℕ → Fin 1 × Bool | S_seq (k + 1) ω = true} :=
      (ℱ.le (k + 1)) _ ((MeasurableSet.of_discrete (s := {true})).preimage (hT.1 (k + 1)))
    exact StronglyMeasurable.ite hm1
      (StronglyMeasurable.ite hm2 ((hcont true true).comp_stronglyMeasurable hsmW)
        ((hcont true false).comp_stronglyMeasurable hsmW))
      (StronglyMeasurable.ite hm2 ((hcont false true).comp_stronglyMeasurable hsmW)
        ((hcont false false).comp_stronglyMeasurable hsmW))
  have hint_V : Integrable (fun ω ↦ 2 * α *
      inner ℝ (V k ω) (F₀ (V k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (V k ω))) μ := by
    refine Integrable.of_bound (hsm_drift lam).aestronglyMeasurable
      (2 * α * (3 * 10 ^ 5) * (21 * 10 ^ 5)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num [α])]
    have hΔ : ‖F₀ (V k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (V k ω)‖ ≤ 21 * 10 ^ 5 := by
      have h1 := hΔ_lip (V k ω) 0 (trajTraceWindow S_seq A_seq 0 k ω)
      rw [hF_0, hbarF_0, sub_zero, sub_zero, sub_zero] at h1
      linarith [hV_norm ω]
    have hcs := abs_real_inner_le_norm (V k ω)
      (F₀ (V k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (V k ω))
    have hmul := mul_le_mul (hV_norm ω) hΔ (norm_nonneg _) (by positivity)
    linarith [mul_le_mul_of_nonneg_left (hcs.trans hmul) (show 0 ≤ 2 * α by norm_num [α])]
  have hint_U : Integrable (fun ω ↦ 2 * α *
      inner ℝ (U k ω) (F₀ (U k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (U k ω))) μ := by
    refine Integrable.of_bound (hsm_drift 0).aestronglyMeasurable
      (2 * α * (2 * 10 ^ 5) * (14 * 10 ^ 5)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num [α])]
    have hΔ : ‖F₀ (U k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (U k ω)‖ ≤ 14 * 10 ^ 5 := by
      have h1 := hΔ_lip (U k ω) 0 (trajTraceWindow S_seq A_seq 0 k ω)
      rw [hF_0, hbarF_0, sub_zero, sub_zero, sub_zero] at h1
      linarith [hU_norm ω]
    have hcs := abs_real_inner_le_norm (U k ω)
      (F₀ (U k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (U k ω))
    have hmul := mul_le_mul (hU_norm ω) hΔ (norm_nonneg _) (by positivity)
    linarith [mul_le_mul_of_nonneg_left (hcs.trans hmul) (show 0 ≤ 2 * α by norm_num [α])]
  have hmono : (∫ ω, (2 * α * inner ℝ (U k ω)
        (F₀ (U k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (U k ω)) - 1000 * α ^ 2) ∂μ) ≤
      ∫ ω, 2 * α *
        inner ℝ (V k ω) (F₀ (V k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (V k ω)) ∂μ :=
    integral_mono (hint_U.sub (integrable_const (1000 * α ^ 2))) hint_V fun ω ↦ by
      have h := (abs_le.mp (hpt_diff ω)).1
      dsimp only [Pi.sub_apply]
      linarith
  rw [integral_sub hint_U (integrable_const _), integral_const, probReal_univ, one_smul] at hmono
  have hα_eq : α = 1 / 40000 := rfl
  have he0' : 20000 * α ^ 2 ≤ ∫ ω, 2 * α *
      inner ℝ (U k ω) (F₀ (U k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (U k ω)) ∂μ := by
    rw [hα_eq, hU_eq]
    exact he0
  have heq_target : (fun ω ↦ 2 * α * inner ℝ (V k ω - Vπ)
      (F (V k ω) (trajTraceWindow S_seq A_seq (tdLambdaTruncLevel γ lam α) k ω) - barF (V k ω))) =
      fun ω ↦ 2 * α *
        inner ℝ (V k ω) (F₀ (V k ω) (trajTraceWindow S_seq A_seq 0 k ω) - barF₀ (V k ω)) := by
    ext ω; rw [hVπ, sub_zero, hτ_pt ω]
  rw [heq_target]
  linarith

private lemma e_drift_tdLambda {μ : Measure (ℕ → Fin 1 × Bool)} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory lagP lagPi (Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool))
      (fun k ω ↦ (ω k).2) (fun k ω ↦ (ω (k + 1)).1) μ)
    (hInit : ∀ s : Bool, μ.real {ω | (ω 0).2 = s} = lagStat s) :
    let S_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2
    let A_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1
    let γ : ℝ := 1 / 2
    let lam : ℝ := 1 / (10 : ℝ) ^ 100
    let α : ℝ := 1 / 40000
    let V₀ : EuclideanSpace ℝ Bool := WithLp.toLp 2 (fun _ ↦ (10 ^ 5 : ℝ))
    let V := tdLambdaIterate lagR γ lam (fun _ ↦ α) S_seq A_seq V₀
    let Vπ : EuclideanSpace ℝ Bool := WithLp.toLp 2 (mdpPolicyValue lagP lagR γ lagPi)
    let F := tdLambdaTruncOp lagR γ lam (tdLambdaTruncLevel γ lam α)
    let barF := expectedOp F (traceWindowStationary lagP lagPi (onPolicyStationary lagP lagPi)
      (tdLambdaTruncLevel γ lam α))
    let k : ℕ := 2 ^ 21
    19000 * α ^ 2 ≤ ∫ ω, 2 * α *
      inner ℝ (V k ω - Vπ) (F (V k ω) (trajTraceWindow S_seq A_seq
        (tdLambdaTruncLevel γ lam α) k ω) - barF (V k ω)) ∂μ := by
  intro S_seq A_seq γ lam α V₀ V Vπ F barF k
  have hgen (m : ℕ) (hm : m = 2 ^ 21) : 19000 * α ^ 2 ≤ ∫ ω, 2 * α *
      inner ℝ (V m ω - Vπ) (F (V m ω) (trajTraceWindow S_seq A_seq
        (tdLambdaTruncLevel γ lam α) m ω) - barF (V m ω)) ∂μ :=
    e_drift_tdLambda_at hT m (by rw [hm]; norm_num) hm.le
      (e_drift_tdZero_at hT m (lag_hmarg hT hInit m hm))
  exact hgen k rfl

private lemma tdLambda_erratum_lag_counterexample_at (k : ℕ) (hk : k = 2 ^ 21) :
    ∃ μ : Measure (ℕ → Fin 1 × Bool), IsProbabilityMeasure μ ∧
      let S_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2
      let A_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1
      let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool)
      let γ : ℝ := 1 / 2
      let lam : ℝ := 1 / (10 : ℝ) ^ 100
      let α : ℝ := 1 / 40000
      let V₀ : EuclideanSpace ℝ Bool := WithLp.toLp 2 (fun _ ↦ (10 ^ 5 : ℝ))
      let τ := tdLambdaTruncLevel γ lam α
      let t_α := (mdpPolicyTransitionMatrix lagP lagPi).mixingTime
        (onPolicyStationary lagP lagPi) α
      let β₄ := tdLambdaContractionFactor lagP lagPi γ lam τ
      IsOnPolicyErgodic lagP lagPi ∧ IsMDPTrajectory lagP lagPi ℱ S_seq A_seq μ ∧
      τ = 0 ∧ t_α = 1 ∧ t_α + 2 * τ + 1 ≤ k ∧
      α * ((t_α + 2 * τ + 1 : ℕ) : ℝ) ≤ (1 / 782) * (1 - β₄) * (1 - γ * lam) ^ 2 ∧
      let E : Set (ℕ → Fin 1 × Bool) := {ω | ∀ i ≤ k + 1, (ω i).2 = decide (i % 2 = 1)}
      0 < μ.real E ∧ ∀ ω ∈ E,
        let V := tdLambdaIterate lagR γ lam (fun _ ↦ α) S_seq A_seq V₀
        let Vπ : EuclideanSpace ℝ Bool := WithLp.toLp 2 (mdpPolicyValue lagP lagR γ lagPi)
        let Ftrunc := tdLambdaTruncOp lagR γ lam τ
        let barF := expectedOp Ftrunc
          (traceWindowStationary lagP lagPi (onPolicyStationary lagP lagPi) τ)
        (662 * α ^ 2 * ((t_α + τ : ℕ) : ℝ) / (1 - γ * lam) ^ 2) * ‖V k ω - Vπ‖ ^ 2 +
          (102 * α ^ 2 * ((t_α + τ : ℕ) : ℝ) / (1 - γ * lam) ^ 2) * (4 * ‖Vπ‖ + 1) ^ 2 <
          ∫ ω', 2 * α * inner ℝ (V k ω' - Vπ)
            (Ftrunc (V k ω') (trajTraceWindow S_seq A_seq τ k ω') - barF (V k ω')) ∂μ := by
  have hStatProb : IsProbDist lagStat :=
    ⟨fun s ↦ by cases s <;> norm_num [lagStat], by simp [lagStat]; norm_num⟩
  obtain ⟨μ, hμ, hT, hInit⟩ := exists_canonical_mdpTrajectory lagP_isMDP lagPi_isStoch hStatProb
  let S_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2
  let A_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1
  let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool)
  let γ : ℝ := 1 / 2
  let lam : ℝ := 1 / (10 : ℝ) ^ 100
  let α : ℝ := 1 / 40000
  let V₀ : EuclideanSpace ℝ Bool := WithLp.toLp 2 (fun _ ↦ (10 ^ 5 : ℝ))
  have hτ : tdLambdaTruncLevel γ lam α = 0 := lag_truncLevel_eq_zero
  have ht_α : (mdpPolicyTransitionMatrix lagP lagPi).mixingTime
      (onPolicyStationary lagP lagPi) α = 1 := lag_mixingTime_eq_one
  have hKmin : onPolicyMinStationary lagP lagPi = 1 / 10 := by
    change univ.inf' univ_nonempty (onPolicyStationary lagP lagPi) = 1 / 10
    simp only [lag_onPolicyStationary_eq, Fintype.univ_bool]
    norm_num [lagStat]
  have hstep : α * ((1 + 2 * tdLambdaTruncLevel γ lam α + 1 : ℕ) : ℝ) ≤
      (1 / 782) * (1 - tdLambdaContractionFactor lagP lagPi γ lam (tdLambdaTruncLevel γ lam α)) *
        (1 - γ * lam) ^ 2 := by
    rw [hτ]
    change α * ((1 + 2 * 0 + 1 : ℕ) : ℝ) ≤ (1 / 782) * (1 - (1 - onPolicyMinStationary lagP lagPi
      * ((1 - γ) * (1 - (γ * lam) ^ (0 + 1)) / (1 - γ * lam)))) * (1 - γ * lam) ^ 2
    rw [hKmin]
    have hlam_nn : 0 ≤ lam := by positivity
    have hgl_lt : γ * lam ≤ 1 / 100 := by norm_num [γ, lam]
    have h1 : (1 / 2 : ℝ) * (1 - (γ * lam) ^ (0 + 1)) / (1 - γ * lam) = 1 / 2 := by
      rw [zero_add, pow_one, mul_div_cancel_right₀ _ (by norm_num [γ, lam])]
    rw [show (1 - (1 / 2 : ℝ)) * (1 - (γ * lam) ^ (0 + 1)) / (1 - γ * lam) = 1 / 2 by
      nlinarith [h1]]
    nlinarith [sq_nonneg (γ * lam)]
  have hE_meas (m : ℕ) :
      MeasurableSet[ℱ m] {ω : ℕ → Fin 1 × Bool | ∀ i ≤ m, (ω i).2 = decide (i % 2 = 1)} := by
    have hfin : {ω : ℕ → Fin 1 × Bool | ∀ i ≤ m, (ω i).2 = decide (i % 2 = 1)} =
        ⋂ i ∈ Icc 0 m, {ω | (ω i).2 = decide (i % 2 = 1)} := by
      ext ω; simp
    rw [hfin]
    refine MeasurableSet.biInter (Icc 0 m).countable_toSet fun i hi ↦ ?_
    have him : i ≤ m := (Finset.mem_Icc.mp hi).2
    exact (ℱ.mono him) _
      ((MeasurableSet.of_discrete (s := {decide (i % 2 = 1)})).preimage (hT.1 i))
  have hE_prob (m : ℕ) :
      (1 / 10 : ℝ) ^ (m + 1) ≤
        μ.real {ω : ℕ → Fin 1 × Bool | ∀ i ≤ m, (ω i).2 = decide (i % 2 = 1)} := by
    induction m with
    | zero =>
      have hset : {ω : ℕ → Fin 1 × Bool | ∀ i ≤ 0, (ω i).2 = decide (i % 2 = 1)} =
          {ω | (ω 0).2 = false} := by ext ω; simp
      rw [hset, hInit false, lagStat]; norm_num
    | succ m ih =>
      let b : Bool := decide ((m + 1) % 2 = 1)
      let Am : Set (ℕ → Fin 1 × Bool) := {ω | ∀ i ≤ m, (ω i).2 = decide (i % 2 = 1)}
      let Bm : Set (ℕ → Fin 1 × Bool) := {ω | A_seq m ω = 0 ∧ S_seq (m + 1) ω = b}
      let bInd : (ℕ → Fin 1 × Bool) → ℝ := Bm.indicator 1
      have hBm_eq : Bm = {ω | (ω (m + 1)).2 = b} := by
        ext ω; simp [Bm, A_seq, S_seq, Subsingleton.elim ((ω (m + 1)).1) 0]
      have hset : {ω : ℕ → Fin 1 × Bool | ∀ i ≤ m + 1, (ω i).2 = decide (i % 2 = 1)} =
          Am ∩ Bm := by
        ext ω; rw [hBm_eq]; simp [Am, b, Nat.le_succ_iff_eq_or_le, and_comm]
      have hAm_meas : MeasurableSet[ℱ m] Am := hE_meas m
      have hAm_mΩ : MeasurableSet Am := (ℱ.le m) _ hAm_meas
      have hBm_mΩ : MeasurableSet Bm :=
        hBm_eq ▸ (ℱ.le (m + 1)) _
          ((MeasurableSet.of_discrete (s := {b})).preimage (hT.1 (m + 1)))
      have hBm_int : Integrable bInd μ := (integrable_const (1 : ℝ)).indicator hBm_mΩ
      have hind_eq : μ.real (Am ∩ Bm) = ∫ ω in Am, bInd ω ∂μ := by
        simp only [bInd, setIntegral_indicator hBm_mΩ, Pi.one_apply, setIntegral_const,
          smul_eq_mul, mul_one]
      have hce : ∫ ω in Am, μ[bInd | ℱ m] ω ∂μ = ∫ ω in Am, lagStat b ∂μ := by
        refine setIntegral_congr_ae hAm_mΩ ?_
        filter_upwards [hT.2.2 m 0 b] with ω hω _
        rw [hω]; cases b <;> simp [lagPi, lagP, lagStat]
      have hge : (1 / 10 : ℝ) ≤ lagStat b := by cases b <;> norm_num [lagStat]
      rw [hset, hind_eq, ← setIntegral_condExp (ℱ.le m) hBm_int hAm_meas, hce,
        setIntegral_const, smul_eq_mul, pow_succ]
      nlinarith [ih, hge, measureReal_nonneg (μ := μ) (s := Am)]
  have hE_pos : 0 < μ.real {ω : ℕ → Fin 1 × Bool | ∀ i ≤ k + 1, (ω i).2 = decide (i % 2 = 1)} :=
    lt_of_lt_of_le (by positivity) (hE_prob (k + 1))
  refine ⟨μ, hμ, lag_isOnPolicyErgodic, hT, hτ, ht_α, by rw [hτ, ht_α, hk]; norm_num,
    by rwa [ht_α], hE_pos, fun ω hω ↦ ?_⟩
  intro V Vπ Ftrunc barF
  let U := tdLambdaIterate lagR (1 / 2) 0 (fun _ ↦ 1 / 40000) S_seq A_seq V₀
  have hV_eq : V = lagV S_seq A_seq := rfl
  have hU_eq : U = lagU S_seq A_seq := rfl
  have hVπ : Vπ = 0 := by
    dsimp only [Vπ]; rw [lag_mdpPolicyValue_zero]; ext s; simp
  have hk2 : k = 2 * 2 ^ 20 := by rw [hk]; norm_num
  have hU_contract (j : ℕ) (hj : j ≤ 2 ^ 20) :
      max ((U (2 * j) ω).ofLp false) ((U (2 * j) ω).ofLp true) ≤
        (10 ^ 5 : ℝ) * (1 - 1 / 80000 : ℝ) ^ j := by
    induction j with
    | zero => simp [U, V₀]
    | succ j ih =>
      have hj' : j ≤ 2 ^ 20 := Nat.le_of_succ_le hj
      have hih := ih hj'
      have hs2j : S_seq (2 * j) ω = false := by
        have := hω (2 * j) (by omega)
        dsimp [S_seq]; rw [this]; simp
      have hs2j1 : S_seq (2 * j + 1) ω = true := by
        have := hω (2 * j + 1) (by omega)
        dsimp [S_seq]; rw [this]; simp
      have hs2j2 : S_seq (2 * j + 2) ω = false := by
        have := hω (2 * j + 2) (by omega)
        dsimp [S_seq]; rw [this]; simp
      have hetr0 (s : Bool) :
          eligibilityTrace (1 / 2) 0 S_seq (2 * j) ω s = if s = false then 1 else 0 := by
        rw [hetr_tdZero, hs2j]; cases s <;> simp
      have hetr1 (s : Bool) :
          eligibilityTrace (1 / 2) 0 S_seq (2 * j + 1) ω s = if s = true then 1 else 0 := by
        rw [hetr_tdZero, hs2j1]; cases s <;> simp
      have hu1_f : (U (2 * j + 1) ω).ofLp false =
          (1 - 1 / 40000 : ℝ) * (U (2 * j) ω).ofLp false +
            (1 / 80000 : ℝ) * (U (2 * j) ω).ofLp true := by
        dsimp only [U]; rw [tdLambdaIterate_succ, WithLp.ofLp_toLp, hetr0 false,
          tdTemporalDiff_apply, hs2j, hs2j1]
        simp [lagR]; ring
      have hu1_t : (U (2 * j + 1) ω).ofLp true = (U (2 * j) ω).ofLp true := by
        dsimp only [U]; rw [tdLambdaIterate_succ, WithLp.ofLp_toLp, hetr0 true]
        simp [lagR]
      have hu2_f : (U (2 * (j + 1)) ω).ofLp false = (U (2 * j + 1) ω).ofLp false := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
        dsimp only [U]; rw [tdLambdaIterate_succ, WithLp.ofLp_toLp, hetr1 false]
        simp [lagR]
      have hu2_t : (U (2 * (j + 1)) ω).ofLp true =
          (1 - 1 / 40000 : ℝ) * (U (2 * j + 1) ω).ofLp true +
            (1 / 80000 : ℝ) * (U (2 * j + 1) ω).ofLp false := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
        dsimp only [U]; rw [tdLambdaIterate_succ, WithLp.ofLp_toLp, hetr1 true,
          tdTemporalDiff_apply, hs2j1, show S_seq (2 * j + 1 + 1) ω = false from hs2j2]
        simp [lagR]; ring
      let M := max ((U (2 * j) ω).ofLp false) ((U (2 * j) ω).ofLp true)
      have h0f := (tdZero_bounds S_seq A_seq (2 * j) ω false).1
      rw [← hU_eq] at h0f
      have hM0 : 0 ≤ M := le_trans h0f (le_max_left _ _)
      have huf : (U (2 * j) ω).ofLp false ≤ M := le_max_left _ _
      have hut : (U (2 * j) ω).ofLp true ≤ M := le_max_right _ _
      have h1f : (U (2 * j + 1) ω).ofLp false ≤ (1 - 1 / 80000 : ℝ) * M := by
        rw [hu1_f]; nlinarith
      have h1t : (U (2 * j + 1) ω).ofLp true ≤ M := hu1_t ▸ hut
      have h2f : (U (2 * (j + 1)) ω).ofLp false ≤ (1 - 1 / 80000 : ℝ) * M := hu2_f ▸ h1f
      have h2t : (U (2 * (j + 1)) ω).ofLp true ≤ (1 - 1 / 80000 : ℝ) * M := by
        rw [hu2_t]; nlinarith
      rw [pow_succ' _ j]
      exact max_le (h2f.trans (by nlinarith)) (h2t.trans (by nlinarith))
  have hexp13 : (400000 : ℝ) < Real.exp 13 := by
    have he1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
      have hval : ∑ i ∈ range 6, (1 : ℝ) ^ i / (i.factorial : ℝ) = 163 / 60 := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      linarith
    have hp13 : (400000 : ℝ) < (271 / 100 : ℝ) ^ 13 := by norm_num
    have he13 : (271 / 100 : ℝ) ^ 13 ≤ (Real.exp 1) ^ 13 :=
      pow_le_pow_left₀ (by norm_num) he1 13
    rw [← Real.exp_nat_mul] at he13
    simpa using hp13.trans_le he13
  have hU_k_le (s : Bool) : (U k ω).ofLp s ≤ 1 / 4 := by
    have hm := hU_contract (2 ^ 20) le_rfl
    rw [← hk2] at hm
    have hus : (U k ω).ofLp s ≤ max ((U k ω).ofLp false) ((U k ω).ofLp true) := by
      cases s <;> [exact le_max_left _ _; exact le_max_right _ _]
    have hstep1 : (1 - 1 / 80000 : ℝ) ≤ Real.exp (-(1 / 80000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 80000 : ℝ))]
    have hpow : (1 - 1 / 80000 : ℝ) ^ (2 ^ 20) ≤ Real.exp (-13) := by
      have h1 := pow_le_pow_left₀ (by norm_num) hstep1 (2 ^ 20)
      rw [← Real.exp_nat_mul] at h1
      exact h1.trans (Real.exp_le_exp.mpr (by norm_num))
    have hrec : (10 ^ 5 : ℝ) * Real.exp (-13) < 1 / 4 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 13)]
      linarith
    have h2 : (10 ^ 5 : ℝ) * (1 - 1 / 80000 : ℝ) ^ (2 ^ 20) ≤
        (10 ^ 5 : ℝ) * Real.exp (-13) :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    exact (hus.trans hm).trans (h2.trans hrec.le)
  have hV_k_bd (s : Bool) : |(V k ω).ofLp s| < 1 / 2 := by
    have h0 := (tdZero_bounds S_seq A_seq k ω s).1
    have h1 := hU_k_le s
    have hdiff := (tdLambda_sub_tdZero_le S_seq A_seq k hk.le ω s).trans_lt
      (by rw [hk]; norm_num : (k : ℝ) / (10 : ℝ) ^ 95 < 1 / 4)
    rw [← hU_eq] at h0 hdiff
    rw [← hV_eq] at hdiff
    rw [abs_lt]; constructor <;> linarith [abs_lt.mp hdiff]
  have hV_sq : ‖V k ω - Vπ‖ ^ 2 < 1 / 2 := by
    rw [hVπ, sub_zero, EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [Real.norm_eq_abs, sq_abs]
    have ht := pow_lt_pow_left₀ (hV_k_bd true) (abs_nonneg _) two_ne_zero
    have hf := pow_lt_pow_left₀ (hV_k_bd false) (abs_nonneg _) two_ne_zero
    norm_num at ht hf
    linarith
  have h_rhs_lt :
      (662 * α ^ 2 * (((mdpPolicyTransitionMatrix lagP lagPi).mixingTime
        (onPolicyStationary lagP lagPi) α + tdLambdaTruncLevel γ lam α : ℕ) : ℝ) /
        (1 - γ * lam) ^ 2) * ‖V k ω - Vπ‖ ^ 2 +
        (102 * α ^ 2 * (((mdpPolicyTransitionMatrix lagP lagPi).mixingTime
          (onPolicyStationary lagP lagPi) α + tdLambdaTruncLevel γ lam α : ℕ) : ℝ) /
          (1 - γ * lam) ^ 2) * (4 * ‖Vπ‖ + 1) ^ 2 <
        2100 * α ^ 2 := by
    have hden : (1 / 2 : ℝ) ≤ (1 - γ * lam) ^ 2 := by norm_num [γ, lam]
    have hden_pos : 0 < (1 - γ * lam) ^ 2 := lt_of_lt_of_le (by norm_num) hden
    have h1 : (662 * α ^ 2 * (((mdpPolicyTransitionMatrix lagP lagPi).mixingTime
        (onPolicyStationary lagP lagPi) α + tdLambdaTruncLevel γ lam α : ℕ) : ℝ) /
        (1 - γ * lam) ^ 2) * ‖V k ω - Vπ‖ ^ 2 ≤ 662 * α ^ 2 := by
      rw [ht_α, hτ, Nat.add_zero, Nat.cast_one, mul_one]
      have hpos : 0 ≤ 662 * α ^ 2 / (1 - γ * lam) ^ 2 := by positivity
      have hm1 := mul_le_mul_of_nonneg_left hV_sq.le hpos
      have hm2 : 662 * α ^ 2 / (1 - γ * lam) ^ 2 * (1 / 2) ≤ 662 * α ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
        exact mul_le_mul_of_nonneg_left hden (by positivity)
      exact hm1.trans hm2
    have h2 : (102 * α ^ 2 * (((mdpPolicyTransitionMatrix lagP lagPi).mixingTime
        (onPolicyStationary lagP lagPi) α + tdLambdaTruncLevel γ lam α : ℕ) : ℝ) /
        (1 - γ * lam) ^ 2) ≤ 204 * α ^ 2 := by
      rw [ht_α, hτ, Nat.add_zero, Nat.cast_one, mul_one, div_le_iff₀ hden_pos]
      exact (show (102 : ℝ) * α ^ 2 = 204 * α ^ 2 * (1 / 2) by ring) ▸
        mul_le_mul_of_nonneg_left hden (by positivity)
    have hVpi_norm : (4 * ‖Vπ‖ + 1) ^ 2 = 1 := by
      rw [hVπ, norm_zero, mul_zero, zero_add, one_pow]
    rw [hVpi_norm, mul_one]
    have hα_pos : 0 < α ^ 2 := by norm_num [α]
    linarith
  have hdrift : 19000 * α ^ 2 ≤ ∫ ω', 2 * α * inner ℝ (V k ω' - Vπ)
      (Ftrunc (V k ω') (trajTraceWindow S_seq A_seq (tdLambdaTruncLevel γ lam α) k ω') -
        barF (V k ω')) ∂μ :=
    e_drift_tdLambda_at hT k (by rw [hk]; norm_num) hk.le
      (e_drift_tdZero_at hT k (lag_hmarg hT hInit k hk))
  have hlt : (2100 : ℝ) * α ^ 2 < 19000 * α ^ 2 := by norm_num [α]
  exact h_rhs_lt.trans_le (hlt.le.trans hdrift)

/-- Compiling counterexample for `\label{le:TDlambda1}` (2) (`arXiv.tex` line 1840): on the 2-state,
1-action ergodic MDP `(lagP, lagPi, lagR)` with $\gamma = 1/2$, $\lambda = 10^{-100}$,
$\alpha = 1 / 40000$, $V_0 \equiv 10^5$, $\tau = 0$, $t_\alpha = 1$, and $k = 2^{21}$, every
constant-step horizon and step-size condition holds and
$\mathbb{E}[\circled{2}] \ge 19000\,\alpha^2$,
while on the positive-probability alternating cylinder event $E$ ($S_i = (i \bmod 2 = 1)$ for
$i \le k + 1$), the literal un-expected lag-$(t_\alpha + \tau)$ right-hand side is strictly
smaller than $\mathbb{E}[\circled{2}]$. -/
theorem tdLambda_erratum_lag_counterexample :
    ∃ μ : Measure (ℕ → Fin 1 × Bool), IsProbabilityMeasure μ ∧
      let S_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2
      let A_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1
      let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool)
      let γ : ℝ := 1 / 2
      let lam : ℝ := 1 / (10 : ℝ) ^ 100
      let α : ℝ := 1 / 40000
      let V₀ : EuclideanSpace ℝ Bool := WithLp.toLp 2 (fun _ ↦ (10 ^ 5 : ℝ))
      let τ := tdLambdaTruncLevel γ lam α
      let t_α := (mdpPolicyTransitionMatrix lagP lagPi).mixingTime
        (onPolicyStationary lagP lagPi) α
      let β₄ := tdLambdaContractionFactor lagP lagPi γ lam τ
      let k : ℕ := 2 ^ 21
      IsOnPolicyErgodic lagP lagPi ∧ IsMDPTrajectory lagP lagPi ℱ S_seq A_seq μ ∧
      τ = 0 ∧ t_α = 1 ∧ t_α + 2 * τ + 1 ≤ k ∧
      α * ((t_α + 2 * τ + 1 : ℕ) : ℝ) ≤ (1 / 782) * (1 - β₄) * (1 - γ * lam) ^ 2 ∧
      let E : Set (ℕ → Fin 1 × Bool) := {ω | ∀ i ≤ k + 1, (ω i).2 = decide (i % 2 = 1)}
      0 < μ.real E ∧ ∀ ω ∈ E,
        let V := tdLambdaIterate lagR γ lam (fun _ ↦ α) S_seq A_seq V₀
        let Vπ : EuclideanSpace ℝ Bool := WithLp.toLp 2 (mdpPolicyValue lagP lagR γ lagPi)
        let Ftrunc := tdLambdaTruncOp lagR γ lam τ
        let barF := expectedOp Ftrunc
          (traceWindowStationary lagP lagPi (onPolicyStationary lagP lagPi) τ)
        (662 * α ^ 2 * ((t_α + τ : ℕ) : ℝ) / (1 - γ * lam) ^ 2) * ‖V k ω - Vπ‖ ^ 2 +
          (102 * α ^ 2 * ((t_α + τ : ℕ) : ℝ) / (1 - γ * lam) ^ 2) * (4 * ‖Vπ‖ + 1) ^ 2 <
          ∫ ω', 2 * α * inner ℝ (V k ω' - Vπ)
            (Ftrunc (V k ω') (trajTraceWindow S_seq A_seq τ k ω') - barF (V k ω')) ∂μ :=
  tdLambda_erratum_lag_counterexample_at (2 ^ 21) rfl

end MDPCounterexample
end Papers.arxiv_2102_01567
end
