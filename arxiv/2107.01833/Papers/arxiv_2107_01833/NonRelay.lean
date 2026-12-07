module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jixiang Zhang and Yinfei Xu, "Age of Information in Relay-Assisted Status Updating Systems",
arXiv:2107.01833 (v2), https://arxiv.org/abs/2107.01833. Original paper copyright (c) 2021 Jixiang
Zhang and Yinfei Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2107_01833.Defs

/-!
# Non-Relay Status Updating System: One-Dimensional AoI Markov Chain, Distribution, and Moments

This module formalizes the one-dimensional discrete-time Age of Information (AoI) Markov chain,
unique geometric stationary distribution, and closed-form mean, second moment, and variance of the
baseline status updating system without an intermediate relay in Section VI (Equations (29)–(30)
and Figure 2) of `arXiv:2107.01833v2` under standard Lean axioms.

When no intermediate relay is present, status updates traverse only the direct
source-to-destination link $s \to d$ with Bernoulli packet generation probability $p$, channel
success probability $P_1$, and propagation delay $1$ slot. From current destination age $n \ge 1$,
the AoI resets to $1$ with probability $p P_1$ and increments to $n + 1$ with probability
$1 - p P_1$, defining a homogeneous Markov chain on `State1D = {n : ℕ // IsValidState1D n}`.

## Main declarations

* Microscopic two-bit direct-link outcomes and canonical `Kernel State1D State1D`:
  `channelOutcomeProb2D`, `sum_channelOutcomeProb2D`, `sum_channelOutcomeProb_marginal2D`,
  `channelOutcomeWeight2D`, `channelOutcomeWeightsValid2D`, `nextStateNonRelay`,
  `isValidState1D_nextStateNonRelay`, `stepNonRelay`, `stepNonRelay4D`, `transProbNonRelay`,
  `transProbNonRelay_eq_sum_channelOutcomeProb2D`,
  `innovationTransition_stepNonRelay_eq_transProbNonRelay`,
  `innovationTransition_stepNonRelay4D_eq_transProbNonRelay`, `hasSum_transProbNonRelay`,
  `tsum_transProbNonRelay`, `kernelNonRelay`, `instIsMarkovKernelNonRelay`,
  `kernelNonRelay_apply_singleton`, `kernelNonRelay_real_singleton`.
* Stationary balance equations and canonical `Kernel.Invariant` / `markovChainLaw` bridges:
  `IsStationaryNonRelay`, `isStationaryNonRelay_def`, `isStationaryNonRelay_iff_markov_balance`,
  `invariant_kernelNonRelay_iff_isStationaryNonRelay`,
  `measurePreserving_shift_markovChainLaw_kernelNonRelay_iff`.
* Geometric stationary AoI distribution (Equation (29)), uniqueness, and canonical `PMF` carriers:
  `aoiPMFNonRelay`, `aoiPMFNonRelay_zero`, `aoiPMFNonRelay_of_one_le`, `aoiPMFNonRelay_one`,
  `aoiPMFNonRelay_pos`, `aoiPMFNonRelay_nonneg`, `hasSum_aoiPMFNonRelay`, `tsum_aoiPMFNonRelay`,
  `hasSum_aoiPMFNonRelay_state1D`, `isStationaryNonRelay_aoiPMFNonRelay`,
  `eq_aoiPMFNonRelay_of_isStationaryNonRelay`, `stationaryPMFNonRelay`,
  `invariant_kernelNonRelay_stationaryPMFNonRelay`,
  `measurePreserving_shift_markovChainLaw_stationaryPMFNonRelay`,
  `eq_stationaryPMFNonRelay_of_invariant`, `aoiDistributionNonRelay`,
  `map_val_stationaryPMFNonRelay`, `map_val_toMeasure_stationaryPMFNonRelay`.
* Mean, second moment, variance (Equation (30)), Bochner integral / `ProbabilityTheory.variance`
  bridges, and benchmark evaluation:
  `hasSum_aoiMean_aoiPMFNonRelay`, `summable_aoiMean_aoiPMFNonRelay`,
  `hasSum_aoiSecondMoment_aoiPMFNonRelay`, `summable_aoiSecondMoment_aoiPMFNonRelay`,
  `aoiMean_aoiPMFNonRelay`, `aoiSecondMoment_aoiPMFNonRelay`, `aoiVariance_aoiPMFNonRelay`,
  `integral_aoiDistributionNonRelay_eq`, `integral_stationaryPMFNonRelay_eq`,
  `integral_sq_aoiDistributionNonRelay_eq`, `integral_sq_stationaryPMFNonRelay_eq`,
  `variance_aoiDistributionNonRelay_eq`, `variance_stationaryPMFNonRelay_eq`,
  `aoiPMFNonRelay_benchmark`, `aoiMean_nonRelay_benchmark`, `aoiVariance_nonRelay_benchmark`.

## Source correspondence

* Section VI (lines 1492–1499), Equation (29): one-dimensional AoI Markov dynamics without a
  relay and steady-state geometric distribution $\Pr\{\Delta = n\} = p P_1 (1 - p P_1)^{n - 1}$
  ($n \ge 1$).
* Section VI (lines 1501–1506), Equation (30): closed-form expectation
  $\mathbb{E}[\Delta] = \frac{1}{p P_1}$ and variance
  $\mathrm{Var}[\Delta] = \frac{1 - p P_1}{(p P_1)^2}$.
* Section VI (line 1533, Figure 2 `\label{fig_dis}`): benchmark parameters $p = 2/5$ and
  $P_1 = 1/4$, yielding $\mathbb{E}[\Delta] = 10$ and $\mathrm{Var}[\Delta] = 90$.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2107_01833

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Microscopic Direct-Link Outcomes and Canonical `Kernel State1D State1D` (Section VI) -/

/-- Joint probability of a two-bit slot outcome `(A, T_sd)` consisting of independent Bernoulli
packet generation at the source with parameter `p` and direct source-to-destination channel
success with parameter `P₁`. -/
def channelOutcomeProb2D (p P₁ : ℝ) (A T_sd : Bool) : ℝ :=
  (if A then p else 1 - p) * (if T_sd then P₁ else 1 - P₁)

/-- Definitional unfolding of `channelOutcomeProb2D`. -/
lemma channelOutcomeProb2D_def (p P₁ : ℝ) (A T_sd : Bool) :
    channelOutcomeProb2D p P₁ A T_sd =
      (if A then p else 1 - p) * (if T_sd then P₁ else 1 - P₁) := by rfl

/-- The two-bit direct-link outcome probabilities sum to $1$ over all $4$ Boolean pairs. -/
theorem sum_channelOutcomeProb2D (p P₁ : ℝ) :
    (∑ x : Bool × Bool, channelOutcomeProb2D p P₁ x.1 x.2) = 1 := by
  unfold channelOutcomeProb2D
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]; ring

/-- Marginalizing the four-bit relay-system slot distribution `channelOutcomeProb p P₁ P₂ P₃` over
the relay indicators `(T_sR, T_Rd)` recovers `channelOutcomeProb2D p P₁` for any `(P₂, P₃)`. -/
theorem sum_channelOutcomeProb_marginal2D (p P₁ P₂ P₃ : ℝ) (A T_sd : Bool) :
    (∑ y : Bool × Bool, channelOutcomeProb p P₁ P₂ P₃ A T_sd y.1 y.2) =
      channelOutcomeProb2D p P₁ A T_sd := by
  simp only [channelOutcomeProb_def, channelOutcomeProb2D_def, Fintype.sum_prod_type,
    Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]; ring

/-- Bundled two-bit weight function on `Bool × Bool` for direct use with
`ProbabilityTheory.innovationKernel`. -/
def channelOutcomeWeight2D (p P₁ : ℝ) (x : Bool × Bool) : ℝ :=
  channelOutcomeProb2D p P₁ x.1 x.2

/-- Pointwise unfolding of `channelOutcomeWeight2D`. -/
@[simp, grind =]
lemma channelOutcomeWeight2D_apply (p P₁ : ℝ) (x : Bool × Bool) :
    channelOutcomeWeight2D p P₁ x = channelOutcomeProb2D p P₁ x.1 x.2 := by rfl

/-- Nonnegativity and total-mass normalization of `channelOutcomeWeight2D` on $[0, 1]^2$,
discharging the weight hypothesis of `ProbabilityTheory.innovationKernel`. -/
lemma channelOutcomeWeightsValid2D {p P₁ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) :
    (∀ x, 0 ≤ channelOutcomeWeight2D p P₁ x) ∧
      (∑ x, channelOutcomeWeight2D p P₁ x) = 1 := by
  refine ⟨fun ⟨A, T₁⟩ ↦ ?_, sum_channelOutcomeProb2D p P₁⟩
  rw [channelOutcomeWeight2D_apply, channelOutcomeProb2D_def]
  have hA : 0 ≤ if A then p else 1 - p := by cases A <;> simp <;> linarith
  have h1 : 0 ≤ if T₁ then P₁ else 1 - P₁ := by cases T₁ <;> simp <;> linarith
  positivity

/-- One-slot microscopic destination-AoI transition $n \mapsto n'$ of the non-relay updating
system given packet-generation indicator `A` and direct-link transmission indicator `T_sd`: the
age resets to $1$ when a fresh packet is generated and succeeds on $s \to d$, and increments to
$n + 1$ otherwise. -/
def nextStateNonRelay (n : ℕ) (A T_sd : Bool) : ℕ :=
  if A && T_sd then 1 else n + 1

/-- Definitional unfolding of `nextStateNonRelay`. -/
lemma nextStateNonRelay_def (n : ℕ) (A T_sd : Bool) :
    nextStateNonRelay n A T_sd = if A && T_sd then 1 else n + 1 := by rfl

/-- `nextStateNonRelay` always produces a valid positive destination age in `State1D`. -/
theorem isValidState1D_nextStateNonRelay (n : ℕ) (A T_sd : Bool) :
    IsValidState1D (nextStateNonRelay n A T_sd) := by
  rw [isValidState1D_iff, nextStateNonRelay_def]
  cases A <;> cases T_sd <;> simp

/-- Bundled one-slot transition map on the canonical state space `State1D` driven by two-bit
direct-link outcomes `(A, T_sd)`. -/
def stepNonRelay (s : State1D) (x : Bool × Bool) : State1D :=
  ⟨nextStateNonRelay s.1 x.1 x.2, isValidState1D_nextStateNonRelay s.1 x.1 x.2⟩

/-- Definitional unfolding of `stepNonRelay`. -/
lemma stepNonRelay_def (s : State1D) (x : Bool × Bool) :
    stepNonRelay s x =
      ⟨nextStateNonRelay s.1 x.1 x.2, isValidState1D_nextStateNonRelay s.1 x.1 x.2⟩ := by rfl

/-- Coercion of `stepNonRelay` to `ℕ` evaluates to `nextStateNonRelay`. -/
@[simp, grind =]
lemma stepNonRelay_coe (s : State1D) (x : Bool × Bool) :
    (stepNonRelay s x : ℕ) = nextStateNonRelay s.1 x.1 x.2 := by rfl

/-- Coupled one-slot transition map on `State1D` driven by the four-bit relay-system outcome space
`Bool × Bool × Bool × Bool` via its first two coordinates `(A, T_sd)`. -/
def stepNonRelay4D (s : State1D) (x : Bool × Bool × Bool × Bool) : State1D :=
  stepNonRelay s (x.1, x.2.1)

/-- Coercion of `stepNonRelay4D` to `ℕ` evaluates to `nextStateNonRelay`. -/
@[simp, grind =]
lemma stepNonRelay4D_coe (s : State1D) (x : Bool × Bool × Bool × Bool) :
    (stepNonRelay4D s x : ℕ) = nextStateNonRelay s.1 x.1 x.2.1 := by rfl

/-- Single-step Markov transition probability $P_{n, k}$ of the one-dimensional non-relay AoI
process, guarded to vanish on the invalid boundary $n = 0$. -/
def transProbNonRelay (p P₁ : ℝ) (n k : ℕ) : ℝ :=
  if 1 ≤ n then
    if k = 1 then p * P₁
    else if k = n + 1 then 1 - p * P₁
    else 0
  else 0

/-- Definitional unfolding of `transProbNonRelay`. -/
lemma transProbNonRelay_def (p P₁ : ℝ) (n k : ℕ) :
    transProbNonRelay p P₁ n k =
      if 1 ≤ n then
        if k = 1 then p * P₁
        else if k = n + 1 then 1 - p * P₁
        else 0
      else 0 := by rfl

private lemma transProbNonRelay_eq_add_ite {n : ℕ} (hn : IsValidState1D n) (p P₁ : ℝ) (k : ℕ) :
    transProbNonRelay p P₁ n k =
      (if k = 1 then p * P₁ else 0) + (if k = n + 1 then 1 - p * P₁ else 0) := by
  rw [isValidState1D_iff] at hn
  rw [transProbNonRelay_def]
  split_ifs <;> first | omega | ring

private def indEqNat (k a : ℕ) : ℝ := if k = a then 1 else 0

private lemma ite_eq_mul_indEqNat (k a : ℕ) (x : ℝ) :
    (if k = a then x else 0) = indEqNat k a * x := by
  unfold indEqNat
  by_cases h : k = a <;> simp [h]

private lemma indEqNat_comm (a k : ℕ) : indEqNat a k = indEqNat k a := by
  unfold indEqNat
  by_cases h : a = k
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- For every valid current age $n \ge 1$, `transProbNonRelay p P₁ n k` equals the total
probability of all two-bit direct-link outcomes `(A, T_sd)` transitioning from `n` to `k`. -/
theorem transProbNonRelay_eq_sum_channelOutcomeProb2D {n : ℕ} (hn : IsValidState1D n)
    (p P₁ : ℝ) (k : ℕ) :
    transProbNonRelay p P₁ n k =
      ∑ x : Bool × Bool with nextStateNonRelay n x.1 x.2 = k,
        channelOutcomeProb2D p P₁ x.1 x.2 := by
  rw [transProbNonRelay_eq_add_ite hn, Finset.sum_filter]
  simp only [nextStateNonRelay_def, channelOutcomeProb2D_def, Fintype.sum_prod_type,
    Fintype.sum_bool, Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, ite_eq_mul_indEqNat, indEqNat_comm _ k]; ring

/-- Agreement between `ProbabilityTheory.innovationTransition` for `stepNonRelay` under
`channelOutcomeWeight2D` and the explicit transition matrix `transProbNonRelay`. -/
theorem innovationTransition_stepNonRelay_eq_transProbNonRelay (p P₁ : ℝ) (s t : State1D) :
    innovationTransition stepNonRelay (channelOutcomeWeight2D p P₁) s t =
      transProbNonRelay p P₁ s.1 t.1 := by
  rw [innovationTransition_eq_sum_ite, transProbNonRelay_eq_sum_channelOutcomeProb2D s.2,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by
    simp only [Subtype.ext_iff, stepNonRelay_coe, channelOutcomeWeight2D_apply]

/-- Agreement between the coupled four-bit `ProbabilityTheory.innovationTransition` for
`stepNonRelay4D` under `channelOutcomeWeight p P₁ P₂ P₃` and `transProbNonRelay p P₁` for any
relay link parameters `(P₂, P₃)`. -/
theorem innovationTransition_stepNonRelay4D_eq_transProbNonRelay (p P₁ P₂ P₃ : ℝ)
    (s t : State1D) :
    innovationTransition stepNonRelay4D (channelOutcomeWeight p P₁ P₂ P₃) s t =
      transProbNonRelay p P₁ s.1 t.1 := by
  rw [innovationTransition_eq_sum_ite, transProbNonRelay_eq_add_ite s.2]
  simp only [Subtype.ext_iff, stepNonRelay4D_coe, nextStateNonRelay_def,
    channelOutcomeWeight_apply, channelOutcomeProb_def, Fintype.sum_prod_type, Fintype.sum_bool,
    Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    ite_eq_mul_indEqNat, indEqNat_comm _ t.1]; ring

/-- Outgoing transition probabilities `transProbNonRelay p P₁ n k` from any valid age $n \ge 1$
sum to $1$ over all target states $k \in \mathbb{N}$. -/
theorem hasSum_transProbNonRelay {n : ℕ} (hn : IsValidState1D n) (p P₁ : ℝ) :
    HasSum (fun k : ℕ ↦ transProbNonRelay p P₁ n k) 1 := by
  have hsum := (hasSum_ite_eq (1 : ℕ) (p * P₁)).add (hasSum_ite_eq (n + 1) (1 - p * P₁))
  rw [show p * P₁ + (1 - p * P₁) = 1 by ring] at hsum
  exact hsum.congr_fun (transProbNonRelay_eq_add_ite hn p P₁)

/-- `tsum` version of `hasSum_transProbNonRelay`. -/
theorem tsum_transProbNonRelay {n : ℕ} (hn : IsValidState1D n) (p P₁ : ℝ) :
    (∑' k : ℕ, transProbNonRelay p P₁ n k) = 1 :=
  (hasSum_transProbNonRelay hn p P₁).tsum_eq

/-- Canonical Markov transition kernel on `State1D` for the one-dimensional non-relay AoI process
with packet generation probability `p` and direct-link success probability `P₁`. -/
noncomputable def kernelNonRelay {p P₁ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) : Kernel State1D State1D :=
  innovationKernel stepNonRelay (channelOutcomeWeight2D p P₁)
    (channelOutcomeWeightsValid2D hp₀ hp₁ hP₁₀ hP₁₁)

/-- Definitional unfolding of `kernelNonRelay`. -/
lemma kernelNonRelay_def {p P₁ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) :
    kernelNonRelay hp₀ hp₁ hP₁₀ hP₁₁ =
      innovationKernel stepNonRelay (channelOutcomeWeight2D p P₁)
        (channelOutcomeWeightsValid2D hp₀ hp₁ hP₁₀ hP₁₁) := by rfl

/-- `kernelNonRelay` is a Markov transition kernel on `State1D`. -/
instance instIsMarkovKernelNonRelay {p P₁ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) :
    IsMarkovKernel (kernelNonRelay hp₀ hp₁ hP₁₀ hP₁₁) := by
  delta kernelNonRelay; infer_instance

/-- Extended-real singleton transition mass of `kernelNonRelay`. -/
@[simp, grind =]
lemma kernelNonRelay_apply_singleton {p P₁ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (s t : State1D) :
    kernelNonRelay hp₀ hp₁ hP₁₀ hP₁₁ s {t} =
      ENNReal.ofReal (transProbNonRelay p P₁ s.1 t.1) := by
  rw [kernelNonRelay_def, innovationKernel_apply_singleton,
    innovationTransition_stepNonRelay_eq_transProbNonRelay]

/-- Real singleton transition probability of `kernelNonRelay`. -/
@[simp, grind =]
lemma kernelNonRelay_real_singleton {p P₁ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (s t : State1D) :
    (kernelNonRelay hp₀ hp₁ hP₁₀ hP₁₁ s).real {t} = transProbNonRelay p P₁ s.1 t.1 := by
  rw [kernelNonRelay_def, innovationKernel_real_singleton,
    innovationTransition_stepNonRelay_eq_transProbNonRelay]

/-! ### Stationary Balance Equations and `Kernel.Invariant` / `markovChainLaw` Equivalences -/

/-- Stationary balance system for a distribution $\pi : \mathbb{N} \to \mathbb{R}$ of the
one-dimensional non-relay AoI Markov chain, together with support condition $\pi(0) = 0$. -/
def IsStationaryNonRelay (p P₁ : ℝ) (π : ℕ → ℝ) : Prop :=
  π 0 = 0 ∧
  (∀ n, 2 ≤ n → π n = π (n - 1) * (1 - p * P₁)) ∧
  π 1 = (∑' n : ℕ, π (n + 1)) * (p * P₁)

/-- Definitional characterization of `IsStationaryNonRelay`. -/
lemma isStationaryNonRelay_def (p P₁ : ℝ) (π : ℕ → ℝ) :
    IsStationaryNonRelay p P₁ π ↔
      π 0 = 0 ∧
      (∀ n, 2 ≤ n → π n = π (n - 1) * (1 - p * P₁)) ∧
      π 1 = (∑' n : ℕ, π (n + 1)) * (p * P₁) := Iff.rfl

private lemma tsum_mul_transProbNonRelay_one (p P₁ : ℝ) (π : ℕ → ℝ) :
    (∑' m : ℕ, π m * transProbNonRelay p P₁ m 1) = (∑' n : ℕ, π (n + 1)) * (p * P₁) := by
  have hinj : (∑' n : ℕ, π (n + 1) * transProbNonRelay p P₁ (n + 1) 1) =
      ∑' m : ℕ, π m * transProbNonRelay p P₁ m 1 := by
    refine Nat.succ_injective.tsum_eq
      (f := fun m : ℕ ↦ π m * transProbNonRelay p P₁ m 1) fun m hm ↦ ?_
    rcases m with _ | k
    · exact False.elim (hm (by simp [transProbNonRelay_def]))
    · exact ⟨k, rfl⟩
  have hcongr : (fun n : ℕ ↦ π (n + 1) * transProbNonRelay p P₁ (n + 1) 1) =
      fun n ↦ π (n + 1) * (p * P₁) := by ext n; simp [transProbNonRelay_def]
  rw [← hinj, hcongr, tsum_mul_right]

private lemma tsum_mul_transProbNonRelay_of_two_le (p P₁ : ℝ) (π : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (∑' m : ℕ, π m * transProbNonRelay p P₁ m k) = π (k - 1) * (1 - p * P₁) := by
  have hcongr : (fun m : ℕ ↦ π m * transProbNonRelay p P₁ m k) =
      fun m ↦ if m = k - 1 then π (k - 1) * (1 - p * P₁) else 0 := by
    ext m; rw [transProbNonRelay_def]
    have hk1 : k ≠ 1 := by omega
    by_cases hm : m = k - 1
    · subst hm
      have h1 : 1 ≤ k - 1 := by omega
      have h2 : k = k - 1 + 1 := by omega
      simp [h1, hk1, ← h2]
    · have hne : k ≠ m + 1 := by omega
      by_cases h1 : 1 ≤ m <;> simp [hm, h1, hk1, hne]
  rw [hcongr, tsum_ite_eq]

/-- For any function $\pi : \mathbb{N} \to \mathbb{R}$ vanishing at $0$, `IsStationaryNonRelay`
holds if and only if $\pi$ satisfies the global Markov balance equations
$\pi(k) = \sum_{m=0}^{\infty} \pi(m) P_{m, k}$ for every valid age $k \ge 1$. -/
theorem isStationaryNonRelay_iff_markov_balance (p P₁ : ℝ) {π : ℕ → ℝ} (hπ₀ : π 0 = 0) :
    IsStationaryNonRelay p P₁ π ↔
      ∀ k : ℕ, IsValidState1D k → π k = ∑' m : ℕ, π m * transProbNonRelay p P₁ m k := by
  rw [isStationaryNonRelay_def]
  constructor
  · rintro ⟨_, hrec, h1⟩ k hk
    rw [isValidState1D_iff] at hk
    by_cases hk1 : k = 1
    · subst hk1; rw [tsum_mul_transProbNonRelay_one, h1]
    · rw [tsum_mul_transProbNonRelay_of_two_le p P₁ π (by omega), hrec k (by omega)]
  · intro hbal
    refine ⟨hπ₀, fun n hn ↦ ?_, ?_⟩
    · rw [hbal n (by rw [isValidState1D_iff]; omega),
        tsum_mul_transProbNonRelay_of_two_le p P₁ π hn]
    · rw [hbal 1 (by rw [isValidState1D_iff]), tsum_mul_transProbNonRelay_one]

private lemma not_mem_range_subtype_state1D {n : ℕ}
    (hn : n ∉ Set.range (Subtype.val : State1D → ℕ)) : ¬IsValidState1D n :=
  fun hv ↦ hn ⟨⟨n, hv⟩, rfl⟩

private def extendState1D (f : State1D → ℝ) (n : ℕ) : ℝ :=
  if h : IsValidState1D n then f ⟨n, h⟩ else 0

private lemma extendState1D_of_valid (f : State1D → ℝ) {n : ℕ} (hn : IsValidState1D n) :
    extendState1D f n = f ⟨n, hn⟩ := by unfold extendState1D; split_ifs; rfl

private lemma extendState1D_of_not_valid (f : State1D → ℝ) {n : ℕ} (hn : ¬IsValidState1D n) :
    extendState1D f n = 0 := by unfold extendState1D; split_ifs; rfl

private lemma extendState1D_zero (f : State1D → ℝ) : extendState1D f 0 = 0 :=
  extendState1D_of_not_valid f (by simp)

private lemma extendState1D_comp_val (f : State1D → ℝ) :
    extendState1D f ∘ (Subtype.val : State1D → ℕ) = f := by
  ext ⟨n, hn⟩; exact extendState1D_of_valid f hn

private lemma tsum_mul_transProbNonRelay_extendState1D (p P₁ : ℝ) (f : State1D → ℝ) (k : ℕ) :
    (∑' s : State1D, f s * transProbNonRelay p P₁ s.1 k) =
      ∑' m : ℕ, extendState1D f m * transProbNonRelay p P₁ m k := by
  have hlhs : (∑' s : State1D, f s * transProbNonRelay p P₁ s.1 k) =
      ∑' s : State1D, extendState1D f s.1 * transProbNonRelay p P₁ s.1 k :=
    tsum_congr fun ⟨n, hn⟩ ↦ by rw [extendState1D_of_valid f hn]
  rw [hlhs]
  exact Subtype.val_injective.tsum_eq
    (f := fun m ↦ extendState1D f m * transProbNonRelay p P₁ m k) fun m hm ↦ by
      by_contra hnr
      exact hm (by
        dsimp only
        rw [extendState1D_of_not_valid f (not_mem_range_subtype_state1D hnr), zero_mul])

/-- Canonical `Kernel.Invariant` characterization: a finite measure `ν` on `State1D` is invariant
under `kernelNonRelay` if and only if its zero-extended real singleton masses satisfy
`IsStationaryNonRelay`. -/
theorem invariant_kernelNonRelay_iff_isStationaryNonRelay {p P₁ : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1)
    (ν : Measure State1D) [IsFiniteMeasure ν] :
    (kernelNonRelay hp₀ hp₁ hP₁₀ hP₁₁).Invariant ν ↔
      IsStationaryNonRelay p P₁
        (fun n ↦ if h : IsValidState1D n then ν.real {⟨n, h⟩} else 0) := by
  change (kernelNonRelay hp₀ hp₁ hP₁₀ hP₁₁).Invariant ν ↔
    IsStationaryNonRelay p P₁ (extendState1D fun s ↦ ν.real {s})
  rw [kernelNonRelay_def, invariant_innovationKernel_iff_tsum,
    isStationaryNonRelay_iff_markov_balance p P₁ (extendState1D_zero _)]
  constructor
  · intro hbal k hk
    have hbal_k := hbal ⟨k, hk⟩
    simp_rw [innovationTransition_stepNonRelay_eq_transProbNonRelay] at hbal_k
    rw [← tsum_mul_transProbNonRelay_extendState1D, hbal_k, extendState1D_of_valid _ hk]
  · intro hbal ⟨k, hk⟩
    simp_rw [innovationTransition_stepNonRelay_eq_transProbNonRelay]
    rw [tsum_mul_transProbNonRelay_extendState1D, ← hbal k hk, extendState1D_of_valid _ hk]

/-- Shift-invariance characterization on canonical trajectory space: `markovChainLaw` started from
a finite measure `ν` on `State1D` is preserved by `shift State1D` if and only if the zero-extended
singleton masses of `ν` satisfy `IsStationaryNonRelay`. -/
theorem measurePreserving_shift_markovChainLaw_kernelNonRelay_iff {p P₁ : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1)
    (ν : Measure State1D) [IsFiniteMeasure ν] :
    MeasurePreserving (shift State1D)
      (markovChainLaw ν (kernelNonRelay hp₀ hp₁ hP₁₀ hP₁₁))
      (markovChainLaw ν (kernelNonRelay hp₀ hp₁ hP₁₀ hP₁₁)) ↔
      IsStationaryNonRelay p P₁
        (fun n ↦ if h : IsValidState1D n then ν.real {⟨n, h⟩} else 0) := by
  rw [Measure.measurePreserving_shift_markovChainLaw_iff,
    invariant_kernelNonRelay_iff_isStationaryNonRelay]

/-! ### Geometric Stationary AoI Distribution (Section VI, Equation (29)) and Uniqueness -/

/-- Steady-state geometric Age of Information probability mass function
$\Pr\{\Delta = n\} = p P_1 (1 - p P_1)^{n - 1}$ ($n \ge 1$) of the non-relay status updating
system, extended by $0$ at $n = 0$. -/
def aoiPMFNonRelay (p P₁ : ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ n then p * P₁ * (1 - p * P₁) ^ (n - 1) else 0

/-- Definitional unfolding of `aoiPMFNonRelay`. -/
lemma aoiPMFNonRelay_def (p P₁ : ℝ) (n : ℕ) :
    aoiPMFNonRelay p P₁ n = if 1 ≤ n then p * P₁ * (1 - p * P₁) ^ (n - 1) else 0 := by rfl

/-- `aoiPMFNonRelay` vanishes at age $0$. -/
@[simp, grind =]
lemma aoiPMFNonRelay_zero (p P₁ : ℝ) : aoiPMFNonRelay p P₁ 0 = 0 := by
  simp [aoiPMFNonRelay_def]

/-- Geometric closed form $\Pr\{\Delta = n\} = p P_1 (1 - p P_1)^{n - 1}$ for all $n \ge 1$. -/
theorem aoiPMFNonRelay_of_one_le (p P₁ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    aoiPMFNonRelay p P₁ n = p * P₁ * (1 - p * P₁) ^ (n - 1) := by
  simp [aoiPMFNonRelay_def, hn]

/-- Boundary evaluation $\Pr\{\Delta = 1\} = p P_1$. -/
@[simp, grind =]
theorem aoiPMFNonRelay_one (p P₁ : ℝ) : aoiPMFNonRelay p P₁ 1 = p * P₁ := by
  simp [aoiPMFNonRelay_def]

/-- Strict positivity of `aoiPMFNonRelay p P₁ n` for all $n \ge 1$ and $(p, P_1) \in (0, 1)^2$. -/
theorem aoiPMFNonRelay_pos {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < aoiPMFNonRelay p P₁ n := by
  rw [aoiPMFNonRelay_of_one_le p P₁ hn]
  exact mul_pos (mul_pos hp₀ hP₁₀) (pow_pos (one_sub_p_mul_pos hp₀ hp₁ hP₁₁) (n - 1))

/-- Nonnegativity of `aoiPMFNonRelay p P₁ n` for all $n \in \mathbb{N}$ and
$(p, P_1) \in [0, 1]^2$. -/
theorem aoiPMFNonRelay_nonneg {p P₁ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (n : ℕ) :
    0 ≤ aoiPMFNonRelay p P₁ n := by
  rw [aoiPMFNonRelay_def]
  split_ifs with hn
  · have hq : 0 ≤ 1 - p * P₁ := by nlinarith
    positivity
  · exact le_rfl

/-- Under $0 < p \le 1$ and $0 < P_1 \le 1$, the direct-link non-update factor satisfies
$|1 - p P_1| < 1$. -/
lemma abs_one_sub_p_mul_lt_one_of_le {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) : |1 - p * P₁| < 1 := by
  have hq : 0 ≤ 1 - p * P₁ := by nlinarith
  rw [abs_of_nonneg hq]
  exact one_sub_p_mul_lt_one hp₀ hP₁₀

/-- Normalization $\sum_{m=0}^{\infty} \mathrm{aoiPMFNonRelay}(p, P_1, m + 1) = 1$ for all
$(p, P_1) \in (0, 1]^2$. -/
theorem hasSum_aoiPMFNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    HasSum (fun m : ℕ ↦ aoiPMFNonRelay p P₁ (m + 1)) 1 := by
  have hpP₁ : p * P₁ ≠ 0 := (mul_pos hp₀ hP₁₀).ne'
  have hx : |1 - p * P₁| < 1 := abs_one_sub_p_mul_lt_one_of_le hp₀ hp₁ hP₁₀ hP₁₁
  have hgeom := (hasSum_pow_of_abs_lt_one hx).mul_left (p * P₁)
  have hval : p * P₁ * (1 / (1 - (1 - p * P₁))) = 1 := by
    field_simp
    ring
  rw [hval] at hgeom
  refine hgeom.congr_fun fun m ↦ ?_
  rw [aoiPMFNonRelay_of_one_le p P₁ (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]

/-- `tsum` version of `hasSum_aoiPMFNonRelay`:
$\sum_{m=0}^{\infty} \mathrm{aoiPMFNonRelay}(p, P_1, m + 1) = 1$ for $(p, P_1) \in (0, 1]^2$. -/
theorem tsum_aoiPMFNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    (∑' m : ℕ, aoiPMFNonRelay p P₁ (m + 1)) = 1 :=
  (hasSum_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).tsum_eq

/-- Normalization of `aoiPMFNonRelay` directly over the canonical countable state space `State1D`.
-/
theorem hasSum_aoiPMFNonRelay_state1D {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    HasSum (fun s : State1D ↦ aoiPMFNonRelay p P₁ s.1) 1 := by
  have hnat : HasSum (aoiPMFNonRelay p P₁) 1 := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [aoiPMFNonRelay_zero] using hasSum_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁
  refine (Subtype.val_injective.hasSum_iff ?_).mpr hnat
  intro n hn
  have hnot : ¬IsValidState1D n := not_mem_range_subtype_state1D hn
  rw [isValidState1D_iff] at hnot
  have hn0 : n = 0 := by omega
  subst hn0
  exact aoiPMFNonRelay_zero p P₁

/-- The geometric distribution `aoiPMFNonRelay p P₁` satisfies the stationary balance equations
`IsStationaryNonRelay p P₁` for all $(p, P_1) \in (0, 1]^2$. -/
theorem isStationaryNonRelay_aoiPMFNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    IsStationaryNonRelay p P₁ (aoiPMFNonRelay p P₁) := by
  rw [isStationaryNonRelay_def]
  refine ⟨aoiPMFNonRelay_zero p P₁, fun n hn ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [aoiPMFNonRelay_of_one_le p P₁ (by omega : 1 ≤ 2 + k),
      aoiPMFNonRelay_of_one_le p P₁ (by omega : 1 ≤ 2 + k - 1)]
    have h1 : 2 + k - 1 = k + 1 := by omega
    have h2 : k + 1 - 1 = k := by omega
    rw [h1, h2, pow_succ]
    ring
  · rw [aoiPMFNonRelay_one, tsum_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁, one_mul]

/-- Uniqueness of the normalized stationary distribution: any solution
$\pi : \mathbb{N} \to \mathbb{R}$ of `IsStationaryNonRelay p P₁ π` with
$\sum_{m=0}^{\infty} \pi(m + 1) = 1$ equals `aoiPMFNonRelay p P₁`. -/
theorem eq_aoiPMFNonRelay_of_isStationaryNonRelay {p P₁ : ℝ} {π : ℕ → ℝ}
    (hstat : IsStationaryNonRelay p P₁ π) (htot : (∑' m : ℕ, π (m + 1)) = 1) :
    π = aoiPMFNonRelay p P₁ := by
  rcases hstat with ⟨h0, hrec, h1⟩
  rw [htot, one_mul] at h1
  have hsucc : ∀ k : ℕ, π (k + 1) = p * P₁ * (1 - p * P₁) ^ k := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ m ih =>
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hrec (m + 2) (by omega), hsub, ih, pow_succ]
      ring
  ext n
  rcases n with _ | k
  · rw [h0, aoiPMFNonRelay_zero]
  · rw [hsucc k, aoiPMFNonRelay_of_one_le p P₁ (by omega : 1 ≤ k + 1), Nat.add_sub_cancel]

/-- Canonical stationary probability mass function `PMF State1D` of the one-dimensional non-relay
AoI Markov chain for $(p, P_1) \in (0, 1]^2$. -/
noncomputable def stationaryPMFNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) : PMF State1D :=
  pmfOfWeights (fun s : State1D ↦ aoiPMFNonRelay p P₁ s.1)
    (fun s ↦ aoiPMFNonRelay_nonneg hp₀.le hp₁ hP₁₀.le hP₁₁ s.1)
    (hasSum_aoiPMFNonRelay_state1D hp₀ hp₁ hP₁₀ hP₁₁)

/-- Definitional unfolding of `stationaryPMFNonRelay`. -/
lemma stationaryPMFNonRelay_def {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    stationaryPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁ =
      pmfOfWeights (fun s : State1D ↦ aoiPMFNonRelay p P₁ s.1)
        (fun s ↦ aoiPMFNonRelay_nonneg hp₀.le hp₁ hP₁₀.le hP₁₁ s.1)
        (hasSum_aoiPMFNonRelay_state1D hp₀ hp₁ hP₁₀ hP₁₁) := by rfl

/-- Pointwise evaluation of `stationaryPMFNonRelay`. -/
@[simp, grind =]
lemma stationaryPMFNonRelay_apply {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) (s : State1D) :
    stationaryPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁ s =
      ENNReal.ofReal (aoiPMFNonRelay p P₁ s.1) := by
  rw [stationaryPMFNonRelay_def, pmfOfWeights_apply]

/-- Real singleton mass of `(stationaryPMFNonRelay ...).toMeasure`. -/
@[simp, grind =]
lemma toMeasure_stationaryPMFNonRelay_real_singleton {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) (s : State1D) :
    (stationaryPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure.real {s} = aoiPMFNonRelay p P₁ s.1 := by
  rw [stationaryPMFNonRelay_def, toMeasure_pmfOfWeights_real_singleton]

/-- `(stationaryPMFNonRelay ...).toMeasure` is invariant under `kernelNonRelay`. -/
theorem invariant_kernelNonRelay_stationaryPMFNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    (kernelNonRelay hp₀.le hp₁ hP₁₀.le hP₁₁).Invariant
      (stationaryPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure := by
  rw [invariant_kernelNonRelay_iff_isStationaryNonRelay]
  have heq : (fun n ↦ if h : IsValidState1D n then
      (stationaryPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure.real {⟨n, h⟩}
    else 0) = aoiPMFNonRelay p P₁ := by
    ext n
    split_ifs with h
    · exact toMeasure_stationaryPMFNonRelay_real_singleton hp₀ hp₁ hP₁₀ hP₁₁ ⟨n, h⟩
    · rw [isValidState1D_iff] at h
      have hn0 : n = 0 := by omega
      subst hn0
      exact (aoiPMFNonRelay_zero p P₁).symm
  rw [heq]
  exact isStationaryNonRelay_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁

/-- The homogeneous Markov chain on `State1D` started from `(stationaryPMFNonRelay ...).toMeasure`
has a shift-invariant trajectory law under `markovChainLaw`. -/
theorem measurePreserving_shift_markovChainLaw_stationaryPMFNonRelay {p P₁ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    MeasurePreserving (shift State1D)
      (markovChainLaw (stationaryPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure
        (kernelNonRelay hp₀.le hp₁ hP₁₀.le hP₁₁))
      (markovChainLaw (stationaryPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure
        (kernelNonRelay hp₀.le hp₁ hP₁₀.le hP₁₁)) :=
  (invariant_kernelNonRelay_stationaryPMFNonRelay
    hp₀ hp₁ hP₁₀ hP₁₁).measurePreserving_shift_markovChainLaw

/-- `(stationaryPMFNonRelay ...).toMeasure` is the unique `kernelNonRelay`-invariant probability
measure on `State1D` for all $(p, P_1) \in (0, 1]^2$. -/
theorem eq_stationaryPMFNonRelay_of_invariant {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) {ν : Measure State1D} [IsProbabilityMeasure ν]
    (hinv : (kernelNonRelay hp₀.le hp₁ hP₁₀.le hP₁₁).Invariant ν) :
    ν = (stationaryPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure := by
  rw [stationaryPMFNonRelay_def]
  rw [kernelNonRelay_def] at hinv
  refine eq_toMeasure_pmfOfWeights_of_invariant stepNonRelay
    (channelOutcomeWeightsValid2D hp₀.le hp₁ hP₁₀.le hP₁₁)
    (fun s ↦ aoiPMFNonRelay_nonneg hp₀.le hp₁ hP₁₀.le hP₁₁ s.1)
    (hasSum_aoiPMFNonRelay_state1D hp₀ hp₁ hP₁₀ hP₁₁)
    (fun f _ hf_sum hf_bal ↦ ?_) hinv
  have hπ_hasSum : HasSum (extendState1D f) 1 := by
    rw [← Subtype.val_injective.hasSum_iff fun n hn ↦
      extendState1D_of_not_valid f (not_mem_range_subtype_state1D hn), extendState1D_comp_val]
    exact hf_sum
  have hstat : IsStationaryNonRelay p P₁ (extendState1D f) := by
    rw [isStationaryNonRelay_iff_markov_balance p P₁ (extendState1D_zero f)]
    intro k hk
    have hbal_k := hf_bal ⟨k, hk⟩
    simp_rw [innovationTransition_stepNonRelay_eq_transProbNonRelay] at hbal_k
    rw [← tsum_mul_transProbNonRelay_extendState1D, hbal_k, extendState1D_of_valid f hk]
  have htot : (∑' m : ℕ, extendState1D f (m + 1)) = 1 := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hπ_hasSum
    simpa [extendState1D_zero f] using hshift.tsum_eq
  have hπ_eq := eq_aoiPMFNonRelay_of_isStationaryNonRelay hstat htot
  ext ⟨n, hn⟩
  have hn_eq := congrFun hπ_eq n
  rwa [extendState1D_of_valid f hn] at hn_eq

/-- Canonical stationary destination-AoI probability mass function `PMF ℕ` for the non-relay
status updating system on $(p, P_1) \in (0, 1]^2$. -/
noncomputable def aoiDistributionNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) : PMF ℕ :=
  aoiPMFOfSeries (aoiPMFNonRelay p P₁) (aoiPMFNonRelay_zero p P₁)
    (aoiPMFNonRelay_nonneg hp₀.le hp₁ hP₁₀.le hP₁₁)
    (hasSum_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁)

/-- Definitional unfolding of `aoiDistributionNonRelay`. -/
lemma aoiDistributionNonRelay_def {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    aoiDistributionNonRelay hp₀ hp₁ hP₁₀ hP₁₁ =
      aoiPMFOfSeries (aoiPMFNonRelay p P₁) (aoiPMFNonRelay_zero p P₁)
        (aoiPMFNonRelay_nonneg hp₀.le hp₁ hP₁₀.le hP₁₁)
        (hasSum_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁) := by rfl

/-- Pointwise evaluation of `aoiDistributionNonRelay`. -/
@[simp, grind =]
lemma aoiDistributionNonRelay_apply {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) (n : ℕ) :
    aoiDistributionNonRelay hp₀ hp₁ hP₁₀ hP₁₁ n = ENNReal.ofReal (aoiPMFNonRelay p P₁ n) := by
  rw [aoiDistributionNonRelay_def, aoiPMFOfSeries_apply]

/-- Real singleton mass of `(aoiDistributionNonRelay ...).toMeasure`. -/
@[simp, grind =]
lemma toMeasure_aoiDistributionNonRelay_real_singleton {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) (n : ℕ) :
    (aoiDistributionNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure.real {n} = aoiPMFNonRelay p P₁ n := by
  rw [aoiDistributionNonRelay_def, toMeasure_aoiPMFOfSeries_real_singleton]

private lemma tsum_ite_val_aoiPMFNonRelay (p P₁ : ℝ) (n : ℕ) :
    (∑' s : State1D, if s.1 = n then aoiPMFNonRelay p P₁ s.1 else 0) = aoiPMFNonRelay p P₁ n := by
  by_cases hn : IsValidState1D n
  · have hcongr : (fun s : State1D ↦ if s.1 = n then aoiPMFNonRelay p P₁ s.1 else 0) =
        fun s ↦ if s = ⟨n, hn⟩ then aoiPMFNonRelay p P₁ n else 0 := by
      ext ⟨k, hk⟩
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [hkn, Subtype.ext_iff]
    rw [hcongr, tsum_ite_eq]
  · have hzero : (fun s : State1D ↦ if s.1 = n then aoiPMFNonRelay p P₁ s.1 else 0) =
        fun _ ↦ 0 := by
      ext ⟨k, hk⟩; simp [show k ≠ n from fun hEq ↦ hn (hEq ▸ hk)]
    rw [isValidState1D_iff] at hn
    have hn0 : n = 0 := by omega
    subst hn0; simp [hzero]

/-- Pushing forward `stationaryPMFNonRelay` on `State1D` along `Subtype.val : State1D → ℕ` yields
`aoiDistributionNonRelay`. -/
theorem map_val_stationaryPMFNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    (stationaryPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).map Subtype.val =
      aoiDistributionNonRelay hp₀ hp₁ hP₁₀ hP₁₁ := by
  rw [stationaryPMFNonRelay_def, aoiDistributionNonRelay_def]
  exact eq_map_pmfOfWeights_of_tsum_ite Subtype.val
    (fun s ↦ aoiPMFNonRelay_nonneg hp₀.le hp₁ hP₁₀.le hP₁₁ s.1)
    (hasSum_aoiPMFNonRelay_state1D hp₀ hp₁ hP₁₀ hP₁₁)
    (aoiPMFNonRelay_zero p P₁)
    (aoiPMFNonRelay_nonneg hp₀.le hp₁ hP₁₀.le hP₁₁)
    (hasSum_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁)
    (tsum_ite_val_aoiPMFNonRelay p P₁)

/-- Pushing forward `(stationaryPMFNonRelay ...).toMeasure` along `Subtype.val : State1D → ℕ`
yields `(aoiDistributionNonRelay ...).toMeasure`. -/
theorem map_val_toMeasure_stationaryPMFNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    (stationaryPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure.map Subtype.val =
      (aoiDistributionNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure := by
  rw [PMF.toMeasure_map (f := (Subtype.val : State1D → ℕ)) _ measurable_subtype_coe,
    map_val_stationaryPMFNonRelay]

/-! ### Mean, Second Moment, and Variance of Non-Relay AoI (Section VI, Equation (30)) -/

/-- Exact `HasSum` evaluation
$\sum_{m=0}^{\infty} (m + 1) \Pr\{\Delta = m + 1\} = \frac{1}{p P_1}$ for $(p, P_1) \in (0, 1]^2$.
-/
theorem hasSum_aoiMean_aoiPMFNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * aoiPMFNonRelay p P₁ (m + 1)) (1 / (p * P₁)) := by
  have hpP₁ : p * P₁ ≠ 0 := (mul_pos hp₀ hP₁₀).ne'
  have hx : |1 - p * P₁| < 1 := abs_one_sub_p_mul_lt_one_of_le hp₀ hp₁ hP₁₀ hP₁₁
  have hsum := (hasSum_succ_mul_pow hx).mul_left (p * P₁)
  have hval : p * P₁ * (1 / (1 - (1 - p * P₁)) ^ 2) = 1 / (p * P₁) := by field_simp; ring
  rw [hval] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [aoiPMFNonRelay_of_one_le p P₁ (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]; ring

/-- Summability of the first-moment series of `aoiPMFNonRelay` on $(p, P_1) \in (0, 1]^2$. -/
theorem summable_aoiMean_aoiPMFNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * aoiPMFNonRelay p P₁ (m + 1)) :=
  (hasSum_aoiMean_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).summable

/-- Exact `HasSum` evaluation
$\sum_{m=0}^{\infty} (m + 1)^2 \Pr\{\Delta = m + 1\} = \frac{2 - p P_1}{(p P_1)^2}$ for
$(p, P_1) \in (0, 1]^2$. -/
theorem hasSum_aoiSecondMoment_aoiPMFNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * aoiPMFNonRelay p P₁ (m + 1))
      ((2 - p * P₁) / (p * P₁) ^ 2) := by
  have hpP₁ : p * P₁ ≠ 0 := (mul_pos hp₀ hP₁₀).ne'
  have hx : |1 - p * P₁| < 1 := abs_one_sub_p_mul_lt_one_of_le hp₀ hp₁ hP₁₀ hP₁₁
  have hsum := (hasSum_succ_sq_mul_pow hx).mul_left (p * P₁)
  have hval : p * P₁ * ((1 + (1 - p * P₁)) / (1 - (1 - p * P₁)) ^ 3) =
      (2 - p * P₁) / (p * P₁) ^ 2 := by field_simp; ring
  rw [hval] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [aoiPMFNonRelay_of_one_le p P₁ (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]; ring

/-- Summability of the second-moment series of `aoiPMFNonRelay` on $(p, P_1) \in (0, 1]^2$. -/
theorem summable_aoiSecondMoment_aoiPMFNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * aoiPMFNonRelay p P₁ (m + 1)) :=
  (hasSum_aoiSecondMoment_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).summable

/-- Closed-form average Age of Information $\mathbb{E}[\Delta] = \frac{1}{p P_1}$ of the non-relay
status updating system for $(p, P_1) \in (0, 1]^2$. -/
theorem aoiMean_aoiPMFNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    aoiMean (aoiPMFNonRelay p P₁) = 1 / (p * P₁) := by
  rw [aoiMean_def]; exact (hasSum_aoiMean_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).tsum_eq

/-- Closed-form second moment $\mathbb{E}[\Delta^2] = \frac{2 - p P_1}{(p P_1)^2}$ of the
non-relay status updating system for $(p, P_1) \in (0, 1]^2$. -/
theorem aoiSecondMoment_aoiPMFNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    aoiSecondMoment (aoiPMFNonRelay p P₁) = (2 - p * P₁) / (p * P₁) ^ 2 := by
  rw [aoiSecondMoment_def]
  exact (hasSum_aoiSecondMoment_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).tsum_eq

/-- Closed-form AoI variance $\mathrm{Var}[\Delta] = \frac{1 - p P_1}{(p P_1)^2}$ of the non-relay
status updating system for $(p, P_1) \in (0, 1]^2$. -/
theorem aoiVariance_aoiPMFNonRelay {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    aoiVariance (aoiPMFNonRelay p P₁) = (1 - p * P₁) / (p * P₁) ^ 2 := by
  rw [aoiVariance_def, aoiSecondMoment_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁,
    aoiMean_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁]; ring

/-- Canonical Bochner expectation of `aoiDistributionNonRelay`:
$\int n \, d\mu = \frac{1}{p P_1}$ for $(p, P_1) \in (0, 1]^2$. -/
theorem integral_aoiDistributionNonRelay_eq {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    (∫ n : ℕ, (n : ℝ) ∂(aoiDistributionNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure) = 1 / (p * P₁) := by
  rw [aoiDistributionNonRelay_def,
    integral_aoiPMFOfSeries_eq_aoiMean _ _ _ (summable_aoiMean_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁),
    aoiMean_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁]

/-- Canonical Bochner expectation of destination age directly on `(stationaryPMFNonRelay ...)`
over `State1D`: $\int s.1 \, d\mu = \frac{1}{p P_1}$ for $(p, P_1) \in (0, 1]^2$. -/
theorem integral_stationaryPMFNonRelay_eq {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    (∫ s : State1D, (s.1 : ℝ) ∂(stationaryPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure) =
      1 / (p * P₁) := by
  rw [← integral_map measurable_subtype_coe.aemeasurable
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable,
    map_val_toMeasure_stationaryPMFNonRelay, integral_aoiDistributionNonRelay_eq]

/-- Canonical Bochner second moment of `aoiDistributionNonRelay`:
$\int n^2 \, d\mu = \frac{2 - p P_1}{(p P_1)^2}$ for $(p, P_1) \in (0, 1]^2$. -/
theorem integral_sq_aoiDistributionNonRelay_eq {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    (∫ n : ℕ, (n : ℝ) ^ 2 ∂(aoiDistributionNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure) =
      (2 - p * P₁) / (p * P₁) ^ 2 := by
  rw [aoiDistributionNonRelay_def,
    integral_sq_aoiPMFOfSeries_eq_aoiSecondMoment _ _ _
      (summable_aoiSecondMoment_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁),
    aoiSecondMoment_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁]

/-- Canonical Bochner second moment of destination age directly on `(stationaryPMFNonRelay ...)`
over `State1D`. -/
theorem integral_sq_stationaryPMFNonRelay_eq {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    (∫ s : State1D, (s.1 : ℝ) ^ 2 ∂(stationaryPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure) =
      (2 - p * P₁) / (p * P₁) ^ 2 := by
  rw [← integral_map measurable_subtype_coe.aemeasurable
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable,
    map_val_toMeasure_stationaryPMFNonRelay, integral_sq_aoiDistributionNonRelay_eq]

/-- Canonical `ProbabilityTheory.variance` of `aoiDistributionNonRelay`:
$\mathrm{Var}[n; \mu] = \frac{1 - p P_1}{(p P_1)^2}$ for $(p, P_1) \in (0, 1]^2$. -/
theorem variance_aoiDistributionNonRelay_eq {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    variance (fun n : ℕ ↦ (n : ℝ)) (aoiDistributionNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure =
      (1 - p * P₁) / (p * P₁) ^ 2 := by
  rw [aoiDistributionNonRelay_def,
    variance_aoiPMFOfSeries_eq_aoiVariance _ _ _
      (summable_aoiSecondMoment_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁),
    aoiVariance_aoiPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁]

/-- Canonical `ProbabilityTheory.variance` of destination age directly on
`(stationaryPMFNonRelay ...)` over `State1D`:
$\mathrm{Var}[s.1; \mu] = \frac{1 - p P_1}{(p P_1)^2}$ for $(p, P_1) \in (0, 1]^2$. -/
theorem variance_stationaryPMFNonRelay_eq {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ ≤ 1) :
    variance (fun s : State1D ↦ (s.1 : ℝ))
      (stationaryPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure =
      (1 - p * P₁) / (p * P₁) ^ 2 := by
  change variance ((fun n : ℕ ↦ (n : ℝ)) ∘ Subtype.val)
    (stationaryPMFNonRelay hp₀ hp₁ hP₁₀ hP₁₁).toMeasure = _
  rw [← variance_map (measurable_of_countable _).aemeasurable measurable_subtype_coe.aemeasurable,
    map_val_toMeasure_stationaryPMFNonRelay, variance_aoiDistributionNonRelay_eq]

/-! ### Benchmark Parameter Evaluation at $(p, P_1) = (2/5, 1/4)$ (Section VI, Figure 2) -/

/-- At the benchmark parameters $(p, P_1) = (2/5, 1/4)$, the steady-state non-relay AoI mass
function is $\Pr\{\Delta = n\} = \frac{1}{10} \left(\frac{9}{10}\right)^{n - 1}$ ($n \ge 1$). -/
theorem aoiPMFNonRelay_benchmark {n : ℕ} (hn : 1 ≤ n) :
    aoiPMFNonRelay (2 / 5) (1 / 4) n = (1 / 10 : ℝ) * (9 / 10 : ℝ) ^ (n - 1) := by
  rw [aoiPMFNonRelay_of_one_le _ _ hn]; norm_num

/-- At the benchmark parameters $(p, P_1) = (2/5, 1/4)$, the non-relay average AoI equals $10$. -/
theorem aoiMean_nonRelay_benchmark :
    aoiMean (aoiPMFNonRelay (2 / 5) (1 / 4)) = 10 := by
  rw [aoiMean_aoiPMFNonRelay (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- At benchmark parameters $(p, P_1) = (2/5, 1/4)$, the non-relay AoI variance equals $90$. -/
theorem aoiVariance_nonRelay_benchmark :
    aoiVariance (aoiPMFNonRelay (2 / 5) (1 / 4)) = 90 := by
  rw [aoiVariance_aoiPMFNonRelay (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Papers.arxiv_2107_01833

end
