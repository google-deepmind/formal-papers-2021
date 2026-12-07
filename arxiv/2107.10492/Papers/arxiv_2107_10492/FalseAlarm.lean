module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Gopalan, Venkatesh Saligrama,
   Braghadeesh Lakshminarayanan, "Bandit Quickest Changepoint Detection", arXiv:2107.10492 (v3),
   https://arxiv.org/abs/2107.10492. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import PaperLib.Statistics.Sequential.Ville
public import Papers.arxiv_2107_10492.Algorithm

import Mathlib.Probability.Independence.Integration

/-!
# Bandit Quickest Changepoint Detection: Likelihood-Ratio Martingales and False-Alarm Bounds

This module formalizes the measure-theoretic consequences of the sub-Gaussian log-likelihood-ratio
assumption, the unit-mean martingale property of the exponentiated exploitation likelihood-ratio
process for arbitrary causal detectors, Ville's maximal inequality bounds, and the false-alarm
admissibility guarantees for both the exploration-MLE and full-data-MLE variants of the
$\epsilon$-Greedy Change Detector ($\epsilon$-GCD) in Gopalan, Saligrama, and Lakshminarayanan,
*Bandit Quickest Changepoint Detection* (`arXiv:2107.10492v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_10492.HasSubgaussianLLR.integrable_llr`,
  `HasSubgaussianLLR.ae_exp_llr_eq_rnDeriv`, `HasSubgaussianLLR.integrable_exp_llr`,
  `HasSubgaussianLLR.integral_exp_llr_eq_one`, `HasSubgaussianLLR.marginalKL_ne_top`,
  `HasSubgaussianLLR.maxMarginalKL_ne_top`, `HasSubgaussianLLR.integral_llr_eq_marginalKLReal`,
  `HasSubgaussianLLR.ae_llr_add_llr`, `HasSubgaussianLLR.integral_llr_base_eq_sub_marginalKLReal`,
  `HasSubgaussianLLR.integral_llr_sub_integral_llr_eq_marginalKLReal`: integrability, Radon–Nikodym
  identities, unit-mean exponential moments, and Kullback–Leibler expectation formulas under the
  standing sub-Gaussian log-likelihood-ratio hypothesis.
- `Papers.arxiv_2107_10492.shiftedTrajFiltration`, `exploitLRMartingale`,
  `martingale_exploitLRMartingale`, `integral_exploitLRMartingale_eq_one`: shifted causal
  filtration and unit-mean martingale property of the exponentiated exploitation likelihood-ratio
  process under $\mathbb{P}^{(\infty)}$.
- `Papers.arxiv_2107_10492.measureReal_exists_ge_exploitLRMartingale_le`,
  `measureReal_exists_le_ge_exploitLRMartingale_le`,
  `EpsGreedyDetector.noChangeMeasure_stoppingTime_lt_le`,
  `EpsGreedyDetector.noChangeMeasure_stoppingTime_lt_le_fullData`,
  `EpsGreedyDetector.isFalseAlarmAdmissible`,
  `EpsGreedyDetector.isFalseAlarmAdmissible_fullData`: Ville maximal inequalities and $(m, \alpha)$
  false-alarm admissibility guarantees for $\epsilon$-GCD and its full-data MLE variant.

## Source correspondence

- `bqcd_arxiv.tex:587-590`: consequences of Assumption 4 for log-likelihood
  ratios and marginal Kullback–Leibler divergences (`bqcd_arxiv.tex:1109`).
- `bqcd_arxiv.tex:1024-1047`: Lemma 3 (unit-mean martingale property
  of the exploitation likelihood-ratio process under $\mathbb{P}^{(\infty)}$).
- `bqcd_arxiv.tex:616-621`, `1010-1023`, `1048-1056` (`\label{thm:epsgreedygenchange}` (1)):
  Theorem 3 Part 1 (time-to-false-alarm bound $\mathbb{P}^{(\infty)}[\tau < m] \leq
  m |\Theta^{(1)}| / \beta$ and admissibility in $\mathcal{D}_{m, \alpha}$).
- `bqcd_arxiv.tex:1274-1301`: false-alarm admissibility for the
  full-data MLE $\epsilon$-GCD variant.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2107_10492

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

universe u v

public section

/-! ### Consequences of the sub-Gaussian log-likelihood-ratio assumption -/

section SubgaussianLLR

variable {Θ : Type v} {A X : Type u} [MeasurableSpace X]
  {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
  {θ₀ : Θ} {Θ₁ : Finset Θ} {r : ℝ}

/-- Under `HasSubgaussianLLR`, every log-likelihood ratio `llr (Pobs θ' a) (Pobs θ'' a)` is
integrable with respect to `Pobs θ a` for all `θ, θ', θ'' ∈ insert θ₀ (Θ₁ : Set Θ)` and `a : A`. -/
theorem HasSubgaussianLLR.integrable_llr (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r) {θ θ' θ'' : Θ}
    (hθ : θ ∈ insert θ₀ (Θ₁ : Set Θ)) (hθ' : θ' ∈ insert θ₀ (Θ₁ : Set Θ))
    (hθ'' : θ'' ∈ insert θ₀ (Θ₁ : Set Θ)) (a : A) :
    Integrable (llr (Pobs θ' a) (Pobs θ'' a)) (Pobs θ a) := by
  let c : ℝ := ∫ y, llr (Pobs θ' a) (Pobs θ'' a) y ∂Pobs θ a
  have hint := ((hasSubgaussianLLR_iff.mp hSG).2.2 θ hθ θ' hθ' θ'' hθ'' a).integrable
  exact (hint.add (integrable_const c)).congr
    (Filter.Eventually.of_forall fun _ ↦ sub_add_cancel _ _)

/-- Under `HasSubgaussianLLR`, `Real.exp (llr (Pobs θ₁ a) (Pobs θ₂ a) x)` agrees `Pobs θ₂ a`-almost
everywhere with the real Radon–Nikodym derivative `((Pobs θ₁ a).rnDeriv (Pobs θ₂ a) x).toReal`. -/
theorem HasSubgaussianLLR.ae_exp_llr_eq_rnDeriv (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    {θ₁ θ₂ : Θ} (hθ₁ : θ₁ ∈ insert θ₀ (Θ₁ : Set Θ)) (hθ₂ : θ₂ ∈ insert θ₀ (Θ₁ : Set Θ))
    (a : A) :
    ∀ᵐ x ∂Pobs θ₂ a,
      Real.exp (llr (Pobs θ₁ a) (Pobs θ₂ a) x) =
        ((Pobs θ₁ a).rnDeriv (Pobs θ₂ a) x).toReal := by
  have hac₁₂ : Pobs θ₁ a ≪ Pobs θ₂ a := (hasSubgaussianLLR_iff.mp hSG).2.1 θ₁ hθ₁ θ₂ hθ₂ a
  have hac₂₁ : Pobs θ₂ a ≪ Pobs θ₁ a := (hasSubgaussianLLR_iff.mp hSG).2.1 θ₂ hθ₂ θ₁ hθ₁ a
  filter_upwards [hac₂₁ (Measure.rnDeriv_pos hac₁₂),
    Measure.rnDeriv_lt_top (Pobs θ₁ a) (Pobs θ₂ a)] with x hx_pos hx_lt
  rw [llr_def]
  exact Real.exp_log (ENNReal.toReal_pos hx_pos.ne' hx_lt.ne)

/-- Under `HasSubgaussianLLR`, the exponentiated log-likelihood ratio
`fun x ↦ Real.exp (llr (Pobs θ₁ a) (Pobs θ₂ a) x)` is `Pobs θ₂ a`-integrable. -/
theorem HasSubgaussianLLR.integrable_exp_llr (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r) {θ₁ θ₂ : Θ}
    (hθ₁ : θ₁ ∈ insert θ₀ (Θ₁ : Set Θ)) (hθ₂ : θ₂ ∈ insert θ₀ (Θ₁ : Set Θ)) (a : A) :
    Integrable (fun x ↦ Real.exp (llr (Pobs θ₁ a) (Pobs θ₂ a) x)) (Pobs θ₂ a) :=
  Measure.integrable_toReal_rnDeriv.congr
    (Filter.EventuallyEq.symm (hSG.ae_exp_llr_eq_rnDeriv hθ₁ hθ₂ a))

/-- Under `HasSubgaussianLLR`, the exponentiated log-likelihood ratio
`fun x ↦ Real.exp (llr (Pobs θ₁ a) (Pobs θ₂ a) x)` has unit expectation under `Pobs θ₂ a`. -/
theorem HasSubgaussianLLR.integral_exp_llr_eq_one (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    {θ₁ θ₂ : Θ} (hθ₁ : θ₁ ∈ insert θ₀ (Θ₁ : Set Θ)) (hθ₂ : θ₂ ∈ insert θ₀ (Θ₁ : Set Θ))
    (a : A) :
    ∫ x, Real.exp (llr (Pobs θ₁ a) (Pobs θ₂ a) x) ∂Pobs θ₂ a = 1 := by
  have hac₁₂ : Pobs θ₁ a ≪ Pobs θ₂ a := (hasSubgaussianLLR_iff.mp hSG).2.1 θ₁ hθ₁ θ₂ hθ₂ a
  rw [integral_congr_ae (hSG.ae_exp_llr_eq_rnDeriv hθ₁ hθ₂ a),
    Measure.integral_toReal_rnDeriv hac₁₂]
  simp

/-- Under `HasSubgaussianLLR`, every marginal Kullback–Leibler divergence
`marginalKL Pobs θ₁ θ₂ a` between parameters in `insert θ₀ (Θ₁ : Set Θ)` is finite. -/
theorem HasSubgaussianLLR.marginalKL_ne_top (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r) {θ₁ θ₂ : Θ}
    (hθ₁ : θ₁ ∈ insert θ₀ (Θ₁ : Set Θ)) (hθ₂ : θ₂ ∈ insert θ₀ (Θ₁ : Set Θ)) (a : A) :
    marginalKL Pobs θ₁ θ₂ a ≠ ⊤ := by
  rw [marginalKL_def]
  exact klDiv_ne_top ((hasSubgaussianLLR_iff.mp hSG).2.1 θ₁ hθ₁ θ₂ hθ₂ a)
    (hSG.integrable_llr hθ₁ hθ₁ hθ₂ a)

/-- Under `HasSubgaussianLLR`, the oracle maximum marginal Kullback–Leibler divergence
`maxMarginalKL Pobs θ₁ θ₂` over a finite nonempty action space is finite. -/
theorem HasSubgaussianLLR.maxMarginalKL_ne_top [Fintype A] [Nonempty A]
    (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r) {θ₁ θ₂ : Θ}
    (hθ₁ : θ₁ ∈ insert θ₀ (Θ₁ : Set Θ)) (hθ₂ : θ₂ ∈ insert θ₀ (Θ₁ : Set Θ)) :
    maxMarginalKL Pobs θ₁ θ₂ ≠ ⊤ := by
  obtain ⟨a, ha⟩ := exists_eq_maxMarginalKL Pobs θ₁ θ₂
  rw [← ha]
  exact hSG.marginalKL_ne_top hθ₁ hθ₂ a

/-- Under `HasSubgaussianLLR`, the expectation of `llr (Pobs θ₁ a) (Pobs θ₂ a)` under `Pobs θ₁ a`
equals the real marginal Kullback–Leibler divergence `marginalKLReal Pobs θ₁ θ₂ a`. -/
theorem HasSubgaussianLLR.integral_llr_eq_marginalKLReal (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    {θ₁ θ₂ : Θ} (hθ₁ : θ₁ ∈ insert θ₀ (Θ₁ : Set Θ)) (hθ₂ : θ₂ ∈ insert θ₀ (Θ₁ : Set Θ))
    (a : A) :
    ∫ x, llr (Pobs θ₁ a) (Pobs θ₂ a) x ∂Pobs θ₁ a = marginalKLReal Pobs θ₁ θ₂ a := by
  have hac₁₂ : Pobs θ₁ a ≪ Pobs θ₂ a := (hasSubgaussianLLR_iff.mp hSG).2.1 θ₁ hθ₁ θ₂ hθ₂ a
  rw [marginalKLReal_def, toReal_klDiv_of_measure_eq hac₁₂ (by simp)]

/-- Chain rule for log-likelihood ratios under `HasSubgaussianLLR`: almost everywhere under
`Pobs θ₁ a`, `llr (Pobs θ₁ a) (Pobs θ₂ a) + llr (Pobs θ₂ a) (Pobs θ₃ a)` equals
`llr (Pobs θ₁ a) (Pobs θ₃ a)`. -/
theorem HasSubgaussianLLR.ae_llr_add_llr (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r) {θ₁ θ₂ θ₃ : Θ}
    (hθ₁ : θ₁ ∈ insert θ₀ (Θ₁ : Set Θ)) (hθ₂ : θ₂ ∈ insert θ₀ (Θ₁ : Set Θ))
    (hθ₃ : θ₃ ∈ insert θ₀ (Θ₁ : Set Θ)) (a : A) :
    ∀ᵐ x ∂Pobs θ₁ a,
      llr (Pobs θ₁ a) (Pobs θ₂ a) x + llr (Pobs θ₂ a) (Pobs θ₃ a) x =
        llr (Pobs θ₁ a) (Pobs θ₃ a) x := by
  have hac₁₂ : Pobs θ₁ a ≪ Pobs θ₂ a := (hasSubgaussianLLR_iff.mp hSG).2.1 θ₁ hθ₁ θ₂ hθ₂ a
  have hac₁₃ : Pobs θ₁ a ≪ Pobs θ₃ a := (hasSubgaussianLLR_iff.mp hSG).2.1 θ₁ hθ₁ θ₃ hθ₃ a
  filter_upwards [hac₁₂ (hSG.ae_exp_llr_eq_rnDeriv hθ₁ hθ₂ a),
    hac₁₃ (hSG.ae_exp_llr_eq_rnDeriv hθ₂ hθ₃ a),
    hac₁₃ (hSG.ae_exp_llr_eq_rnDeriv hθ₁ hθ₃ a),
    hac₁₃ (Measure.rnDeriv_mul_rnDeriv hac₁₂ (κ := Pobs θ₃ a))] with x hx₁₂ hx₂₃ hx₁₃ hxmul
  apply Real.exp_injective
  rw [Real.exp_add, hx₁₂, hx₂₃, ← ENNReal.toReal_mul, ← Pi.mul_apply, hxmul, ← hx₁₃]

/-- Under `HasSubgaussianLLR`, the expectation under `Pobs θ₁ a` of the log-likelihood ratio
`llr (Pobs θ₂ a) (Pobs θ₀ a)` relative to the pre-change parameter `θ₀` equals the KL difference
`marginalKLReal Pobs θ₁ θ₀ a - marginalKLReal Pobs θ₁ θ₂ a`. -/
theorem HasSubgaussianLLR.integral_llr_base_eq_sub_marginalKLReal
    (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r) {θ₁ θ₂ : Θ}
    (hθ₁ : θ₁ ∈ insert θ₀ (Θ₁ : Set Θ)) (hθ₂ : θ₂ ∈ insert θ₀ (Θ₁ : Set Θ)) (a : A) :
    ∫ x, llr (Pobs θ₂ a) (Pobs θ₀ a) x ∂Pobs θ₁ a =
      marginalKLReal Pobs θ₁ θ₀ a - marginalKLReal Pobs θ₁ θ₂ a := by
  have hθ₀ : θ₀ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert θ₀ _
  have h_add := integral_congr_ae (hSG.ae_llr_add_llr hθ₁ hθ₂ hθ₀ a)
  rw [integral_add (hSG.integrable_llr hθ₁ hθ₁ hθ₂ a) (hSG.integrable_llr hθ₁ hθ₂ hθ₀ a),
    hSG.integral_llr_eq_marginalKLReal hθ₁ hθ₂ a,
    hSG.integral_llr_eq_marginalKLReal hθ₁ hθ₀ a] at h_add
  linarith

/-- Under `HasSubgaussianLLR`, subtracting the `Pobs θ₁ a`-expectations of the log-likelihood
ratios relative to `θ₀` recovers `marginalKLReal Pobs θ₁ θ₂ a`. -/
theorem HasSubgaussianLLR.integral_llr_sub_integral_llr_eq_marginalKLReal
    (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r) {θ₁ θ₂ : Θ}
    (hθ₁ : θ₁ ∈ insert θ₀ (Θ₁ : Set Θ)) (hθ₂ : θ₂ ∈ insert θ₀ (Θ₁ : Set Θ)) (a : A) :
    ∫ x, llr (Pobs θ₁ a) (Pobs θ₀ a) x ∂Pobs θ₁ a -
        ∫ x, llr (Pobs θ₂ a) (Pobs θ₀ a) x ∂Pobs θ₁ a =
      marginalKLReal Pobs θ₁ θ₂ a := by
  have hθ₀ : θ₀ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert θ₀ _
  rw [hSG.integral_llr_eq_marginalKLReal hθ₁ hθ₀ a,
    hSG.integral_llr_base_eq_sub_marginalKLReal hθ₁ hθ₂ a]
  ring

end SubgaussianLLR

/-! ### Shifted causal filtration and exploitation likelihood-ratio martingale -/

section ShiftedFiltration

variable {V A X : Type u} [MeasurableSpace V] [MeasurableSpace A]
  [Countable A] [MeasurableSingletonClass A] [MeasurableSpace X]

/-- Shifted causal trajectory filtration `(𝒢_{s + k})_{k ∈ ℕ}` starting at round `s + 1`. -/
def shiftedTrajFiltration (D : BanditChangeDetector V A X) (s : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (TrajSpace V A X)) where
  seq k := trajFiltration D (s + k)
  mono' _ _ hij := (trajFiltration D).mono (Nat.add_le_add_left hij s)
  le' k := (trajFiltration D).le (s + k)

@[simp]
theorem shiftedTrajFiltration_apply (D : BanditChangeDetector V A X) (s k : ℕ) :
    shiftedTrajFiltration D s k = trajFiltration D (s + k) := by
  rw [shiftedTrajFiltration]

end ShiftedFiltration

section ExploitLRDef

variable {Θ : Type v} {A X : Type u} [MeasurableSpace A] [MeasurableSpace X]

/-- Exponentiated exploitation likelihood-ratio process
$\prod_{\ell = s + 1}^{s + k} \left(\frac{f_\theta(X_\ell \mid A_\ell)}{f_{\theta_0}(X_\ell \mid
A_\ell)}\right)^{1 - E_\ell}$ starting at `0`-indexed step `s` for a causal detector `D`. -/
noncomputable def exploitLRMartingale (Pobs : Θ → A → Measure X) (θ₀ θ : Θ)
    (D : BanditChangeDetector (Bool × A) A X) (s k : ℕ)
    (ω : TrajSpace (Bool × A) A X) : ℝ :=
  Real.exp (∑ l ∈ Finset.Ico s (s + k),
    if exploreCoin l ω then 0
    else llr (Pobs θ (actionAt D l ω)) (Pobs θ₀ (actionAt D l ω)) (obsAt D l ω))

theorem exploitLRMartingale_def (Pobs : Θ → A → Measure X) (θ₀ θ : Θ)
    (D : BanditChangeDetector (Bool × A) A X) (s k : ℕ)
    (ω : TrajSpace (Bool × A) A X) :
    exploitLRMartingale Pobs θ₀ θ D s k ω =
      Real.exp (∑ l ∈ Finset.Ico s (s + k),
        if exploreCoin l ω then 0
        else llr (Pobs θ (actionAt D l ω)) (Pobs θ₀ (actionAt D l ω)) (obsAt D l ω)) := by
  rw [exploitLRMartingale]

@[simp]
theorem exploitLRMartingale_zero (Pobs : Θ → A → Measure X) (θ₀ θ : Θ)
    (D : BanditChangeDetector (Bool × A) A X) (s : ℕ)
    (ω : TrajSpace (Bool × A) A X) :
    exploitLRMartingale Pobs θ₀ θ D s 0 ω = 1 := by
  simp [exploitLRMartingale]

/-- Every coordinate of `exploitLRMartingale` is nonnegative. -/
theorem exploitLRMartingale_nonneg (Pobs : Θ → A → Measure X) (θ₀ θ : Θ)
    (D : BanditChangeDetector (Bool × A) A X) (s k : ℕ)
    (ω : TrajSpace (Bool × A) A X) :
    0 ≤ exploitLRMartingale Pobs θ₀ θ D s k ω :=
  Real.exp_nonneg _

private noncomputable def exploitLRStep (Pobs : Θ → A → Measure X) (θ₀ θ : Θ)
    (D : BanditChangeDetector (Bool × A) A X) (n : ℕ)
    (ω : TrajSpace (Bool × A) A X) : ℝ :=
  Real.exp (if exploreCoin n ω then 0
    else llr (Pobs θ (actionAt D n ω)) (Pobs θ₀ (actionAt D n ω)) (obsAt D n ω))

private theorem exploitLRMartingale_succ (Pobs : Θ → A → Measure X) (θ₀ θ : Θ)
    (D : BanditChangeDetector (Bool × A) A X) (s k : ℕ)
    (ω : TrajSpace (Bool × A) A X) :
    exploitLRMartingale Pobs θ₀ θ D s (k + 1) ω =
      exploitLRMartingale Pobs θ₀ θ D s k ω * exploitLRStep Pobs θ₀ θ D (s + k) ω := by
  rw [exploitLRMartingale, exploitLRMartingale, exploitLRStep, ← Nat.add_assoc,
    Finset.sum_Ico_succ_top (Nat.le_add_right s k), Real.exp_add]

end ExploitLRDef

section LLRMartingale

private theorem measurable_exploreCoin_trajFiltration {A X : Type u} [MeasurableSpace A]
    [Countable A] [MeasurableSingletonClass A] [MeasurableSpace X]
    (D : BanditChangeDetector (Bool × A) A X) (n : ℕ) :
    Measurable[trajFiltration D n] (exploreCoin (A := A) (X := X) n) := by
  have heq : exploreCoin (A := A) (X := X) n = Prod.fst ∘ randAt n :=
    funext fun ω ↦ exploreCoin_def n ω
  rw [heq]
  exact measurable_fst.comp (measurable_randAt_trajFiltration D n)

private theorem measurable_exploitLRMartingale_trajFiltration {Θ : Type v} {A X : Type u}
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [MeasurableSpace X]
    (Pobs : Θ → A → Measure X) (θ₀ θ : Θ)
    (D : BanditChangeDetector (Bool × A) A X) (s k : ℕ) :
    Measurable[trajFiltration D (s + k)] (exploitLRMartingale Pobs θ₀ θ D s k) := by
  induction k with
  | zero =>
      rw [funext (exploitLRMartingale_zero Pobs θ₀ θ D s)]
      exact @measurable_const _ _ _ (trajFiltration D (s + 0)) 1
  | succ k ih =>
      rw [funext (exploitLRMartingale_succ Pobs θ₀ θ D s k)]
      have hmono : trajFiltration D (s + k) ≤ trajFiltration D (s + (k + 1)) :=
        (trajFiltration D).mono (by omega)
      have hprev : Measurable[trajFiltration D (s + (k + 1))]
          (exploitLRMartingale Pobs θ₀ θ D s k) := ih.mono hmono le_rfl
      have he : Measurable[trajFiltration D (s + (k + 1))]
          (exploreCoin (A := A) (X := X) (s + k)) :=
        (measurable_exploreCoin_trajFiltration D (s + k)).mono hmono le_rfl
      have hact : Measurable[trajFiltration D (s + (k + 1))] (actionAt D (s + k)) :=
        (measurable_actionAt_trajFiltration D (s + k)).mono hmono le_rfl
      have hobs : Measurable[trajFiltration D (s + (k + 1))] (obsAt D (s + k)) := by
        simpa only [Nat.add_assoc] using measurable_obsAt_trajFiltration_succ D (s + k)
      let _ : MeasurableSpace (TrajSpace (Bool × A) A X) := trajFiltration D (s + (k + 1))
      have hfam : Measurable (fun (ω : TrajSpace (Bool × A) A X) (a : A) ↦
          llr (Pobs θ a) (Pobs θ₀ a) (obsAt D (s + k) ω)) :=
        measurable_pi_iff.mpr fun a ↦ (measurable_llr (Pobs θ a) (Pobs θ₀ a)).comp hobs
      have hllr : Measurable (fun ω ↦
          llr (Pobs θ (actionAt D (s + k) ω)) (Pobs θ₀ (actionAt D (s + k) ω))
            (obsAt D (s + k) ω)) :=
        measurable_eval_action
          (f := fun ω a ↦ llr (Pobs θ a) (Pobs θ₀ a) (obsAt D (s + k) ω))
          (g := actionAt D (s + k)) hfam hact
      have hstep : Measurable (exploitLRStep Pobs θ₀ θ D (s + k)) :=
        Real.continuous_exp.measurable.comp
          (Measurable.ite (he (measurableSet_singleton true)) measurable_const hllr)
      exact hprev.mul hstep

private theorem indicator_partition_coin_action {A X : Type u} [MeasurableSpace A]
    [Fintype A] [MeasurableSpace X] (D : BanditChangeDetector (Bool × A) A X) (n : ℕ)
    (Z : TrajSpace (Bool × A) A X → ℝ) (ω : TrajSpace (Bool × A) A X) :
    {ω' | exploreCoin n ω' = true}.indicator Z ω +
      (∑ a : A, {ω' | exploreCoin n ω' = false ∧ actionAt D n ω' = a}.indicator Z ω) = Z ω := by
  classical
  cases he : exploreCoin n ω with
  | false =>
      have h1 : {ω' | exploreCoin n ω' = true}.indicator Z ω = 0 :=
        Set.indicator_of_notMem (by simp [he]) Z
      rw [h1, zero_add, Finset.sum_eq_single (actionAt D n ω)]
      · exact Set.indicator_of_mem (by simp [he]) Z
      · intro a _ hne
        exact Set.indicator_of_notMem (by simp [he, Ne.symm hne]) Z
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  | true =>
      have h1 : {ω' | exploreCoin n ω' = true}.indicator Z ω = Z ω :=
        Set.indicator_of_mem (by simp [he]) Z
      have hsum :
          (∑ a : A, {ω' | exploreCoin n ω' = false ∧ actionAt D n ω' = a}.indicator Z ω) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ Set.indicator_of_notMem (by simp [he]) Z
      rw [h1, hsum, add_zero]

private theorem mul_exploitLRStep_eq_sum {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [MeasurableSpace X] (Pobs : Θ → A → Measure X) (θ₀ θ : Θ)
    (D : BanditChangeDetector (Bool × A) A X) (n : ℕ)
    (Z : TrajSpace (Bool × A) A X → ℝ) (ω : TrajSpace (Bool × A) A X) :
    Z ω * exploitLRStep Pobs θ₀ θ D n ω =
      {ω' | exploreCoin n ω' = true}.indicator Z ω +
        ∑ a : A, {ω' | exploreCoin n ω' = false ∧ actionAt D n ω' = a}.indicator Z ω *
          Real.exp (llr (Pobs θ a) (Pobs θ₀ a) (armObsAt n ω a)) := by
  classical
  cases he : exploreCoin n ω with
  | false =>
      have h1 : {ω' | exploreCoin n ω' = true}.indicator Z ω = 0 :=
        Set.indicator_of_notMem (by simp [he]) Z
      rw [h1, zero_add, exploitLRStep, obsAt_def]
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      symm
      rw [Finset.sum_eq_single (actionAt D n ω)]
      · rw [Set.indicator_of_mem (by simp [he]) Z]
      · intro a _ hne
        rw [Set.indicator_of_notMem (by simp [he, Ne.symm hne]) Z, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  | true =>
      have h1 : {ω' | exploreCoin n ω' = true}.indicator Z ω = Z ω :=
        Set.indicator_of_mem (by simp [he]) Z
      have hsum : (∑ a : A, {ω' | exploreCoin n ω' = false ∧ actionAt D n ω' = a}.indicator Z ω *
          Real.exp (llr (Pobs θ a) (Pobs θ₀ a) (armObsAt n ω a))) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [Set.indicator_of_notMem (by simp [he]) Z, zero_mul]
      rw [h1, hsum, add_zero, exploitLRStep]
      simp [he]

private theorem integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
      have ha : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
      have ht := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω :=
        funext fun ω ↦ Finset.sum_insert hat
      rw [heq, Finset.sum_insert hat]
      exact ⟨ha.add ht.1, (integral_add ha ht.1).trans (congrArg (∫ ω, f a ω ∂μ + ·) ht.2)⟩

variable {Θ : Type v} {A X : Type u} [MeasurableSpace A] [Fintype A]
  [MeasurableSingletonClass A] [MeasurableSpace X]
  {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
  {θ₀ : Θ} {Θ₁ : Finset Θ} {r : ℝ}

private theorem integrable_and_integral_mul_exploitLRStep (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    {θ : Θ} (hθ : θ ∈ insert θ₀ (Θ₁ : Set Θ))
    (D : BanditChangeDetector (Bool × A) A X) (n : ℕ)
    {Z : TrajSpace (Bool × A) A X → ℝ}
    (hZ_meas : Measurable[trajFiltration D n] Z)
    (hZ_int : Integrable Z (noChangeMeasure Pobs θ₀ D)) :
    Integrable (fun ω ↦ Z ω * exploitLRStep Pobs θ₀ θ D n ω) (noChangeMeasure Pobs θ₀ D) ∧
      (∫ ω, Z ω * exploitLRStep Pobs θ₀ θ D n ω ∂noChangeMeasure Pobs θ₀ D) =
        ∫ ω, Z ω ∂noChangeMeasure Pobs θ₀ D := by
  let μ₀ := noChangeMeasure Pobs θ₀ D
  have hθ₀ : θ₀ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert θ₀ _
  have he_meas := measurable_exploreCoin_trajFiltration D n
  have ha_meas := measurable_actionAt_trajFiltration D n
  let Et : Set (TrajSpace (Bool × A) A X) := {ω | exploreCoin n ω = true}
  let Ef : A → Set (TrajSpace (Bool × A) A X) :=
    fun a ↦ {ω | exploreCoin n ω = false ∧ actionAt D n ω = a}
  have hEt_Gn : MeasurableSet[trajFiltration D n] Et :=
    he_meas (measurableSet_singleton true)
  have hEf_Gn (a : A) : MeasurableSet[trajFiltration D n] (Ef a) :=
    (he_meas (measurableSet_singleton false)).inter (ha_meas (measurableSet_singleton a))
  have hEt : MeasurableSet Et := (trajFiltration D).le n _ hEt_Gn
  have hEf (a : A) : MeasurableSet (Ef a) := (trajFiltration D).le n _ (hEf_Gn a)
  let Ya : A → TrajSpace (Bool × A) A X → ℝ :=
    fun a ω ↦ Real.exp (llr (Pobs θ a) (Pobs θ₀ a) (armObsAt n ω a))
  have hind_base : Indep (trajFiltration D n)
      (MeasurableSpace.comap (armObsAt (V := Bool × A) (A := A) (X := X) n) inferInstance) μ₀ := by
    rw [show μ₀ = _ from noChangeMeasure_def Pobs θ₀ D]
    exact indep_trajFiltration_armObsAt Pobs D (fun _ ↦ θ₀) n
  have h_arm (a : A) :
      Integrable (fun ω ↦ (Ef a).indicator Z ω * Ya a ω) μ₀ ∧
      (∫ ω, (Ef a).indicator Z ω * Ya a ω ∂μ₀) = ∫ ω, (Ef a).indicator Z ω ∂μ₀ := by
    have hZa_Gn : Measurable[trajFiltration D n] ((Ef a).indicator Z) := by
      let _ : MeasurableSpace (TrajSpace (Bool × A) A X) := trajFiltration D n
      exact hZ_meas.indicator (hEf_Gn a)
    have hYa_comap : Measurable[MeasurableSpace.comap
        (armObsAt (V := Bool × A) (A := A) (X := X) n) inferInstance] (Ya a) := by
      have hcomp : Ya a = (fun x ↦ Real.exp (llr (Pobs θ a) (Pobs θ₀ a) x)) ∘
          (fun y : A → X ↦ y a) ∘ armObsAt n := rfl
      rw [hcomp]
      exact (Real.continuous_exp.measurable.comp (measurable_llr (Pobs θ a) (Pobs θ₀ a))).comp
        ((measurable_pi_apply a).comp (comap_measurable _))
    have hind : IndepFun ((Ef a).indicator Z) (Ya a) μ₀ := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left
        (indep_of_indep_of_le_right hind_base hYa_comap.comap_le) hZa_Gn.comap_le
    have hmap : μ₀.map (fun ω ↦ armObsAt n ω a) = Pobs θ₀ a := by
      rw [show μ₀ = _ from noChangeMeasure_def Pobs θ₀ D]
      exact map_armObsAt_eval_infinitePi Pobs D (fun _ ↦ θ₀) n a
    have hg_meas : Measurable (fun x ↦ Real.exp (llr (Pobs θ a) (Pobs θ₀ a) x)) :=
      Real.continuous_exp.measurable.comp (measurable_llr (Pobs θ a) (Pobs θ₀ a))
    have heval_meas : Measurable (fun ω : TrajSpace (Bool × A) A X ↦ armObsAt n ω a) :=
      (measurable_pi_apply a).comp (measurable_armObsAt n)
    have hYa_int : Integrable (Ya a) μ₀ := by
      have hf_int : Integrable (fun x ↦ Real.exp (llr (Pobs θ a) (Pobs θ₀ a) x))
          (μ₀.map (fun ω ↦ armObsAt n ω a)) := by
        rw [hmap]
        exact hSG.integrable_exp_llr hθ hθ₀ a
      exact hf_int.comp_measurable heval_meas
    have hYa_mean : ∫ ω, Ya a ω ∂μ₀ = 1 := by
      calc ∫ ω, Ya a ω ∂μ₀
          = ∫ x, Real.exp (llr (Pobs θ a) (Pobs θ₀ a) x) ∂μ₀.map (fun ω ↦ armObsAt n ω a) :=
            (integral_map heval_meas.aemeasurable hg_meas.aestronglyMeasurable).symm
        _ = ∫ x, Real.exp (llr (Pobs θ a) (Pobs θ₀ a) x) ∂Pobs θ₀ a := by rw [hmap]
        _ = 1 := hSG.integral_exp_llr_eq_one hθ hθ₀ a
    have hZa_int : Integrable ((Ef a).indicator Z) μ₀ := hZ_int.indicator (hEf a)
    have hmul_int : Integrable ((Ef a).indicator Z * Ya a) μ₀ :=
      ProbabilityTheory.IndepFun.integrable_mul hind hZa_int hYa_int
    have hmul_eq : (∫ ω, (Ef a).indicator Z ω * Ya a ω ∂μ₀) =
        ∫ ω, (Ef a).indicator Z ω ∂μ₀ := by
      change ∫ ω, ((Ef a).indicator Z * Ya a) ω ∂μ₀ = _
      rw [ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind hZa_int.aestronglyMeasurable
        hYa_int.aestronglyMeasurable, hYa_mean, mul_one]
    exact ⟨hmul_int, hmul_eq⟩
  have hdecomp : (fun ω ↦ Z ω * exploitLRStep Pobs θ₀ θ D n ω) =
      fun ω ↦ Et.indicator Z ω + ∑ a : A, (Ef a).indicator Z ω * Ya a ω :=
    funext (mul_exploitLRStep_eq_sum Pobs θ₀ θ D n Z)
  have hint_Et : Integrable (Et.indicator Z) μ₀ := hZ_int.indicator hEt
  have hsum_mul := integrable_and_integral_finset_sum Finset.univ
    (f := fun a ω ↦ (Ef a).indicator Z ω * Ya a ω) (fun a _ ↦ (h_arm a).1)
  have hsum_Z := integrable_and_integral_finset_sum Finset.univ
    (f := fun a ↦ (Ef a).indicator Z) (fun a _ ↦ hZ_int.indicator (hEf a))
  have hint_total : Integrable (fun ω ↦ Z ω * exploitLRStep Pobs θ₀ θ D n ω) μ₀ := by
    rw [hdecomp]
    exact hint_Et.add hsum_mul.1
  refine ⟨hint_total, ?_⟩
  rw [hdecomp, integral_add hint_Et hsum_mul.1, hsum_mul.2]
  simp_rw [fun a ↦ (h_arm a).2]
  rw [← hsum_Z.2, ← integral_add hint_Et hsum_Z.1]
  exact integral_congr_ae
    (Filter.Eventually.of_forall (indicator_partition_coin_action D n Z))

/-- Under `HasSubgaussianLLR` and any candidate post-change parameter `θ ∈ Θ₁`, the exponentiated
exploitation likelihood-ratio process `exploitLRMartingale Pobs θ₀ θ D s` is a martingale with
respect to `shiftedTrajFiltration D s` under `noChangeMeasure Pobs θ₀ D`. -/
theorem martingale_exploitLRMartingale (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    {θ : Θ} (hθ : θ ∈ Θ₁) (D : BanditChangeDetector (Bool × A) A X) (s : ℕ) :
    Martingale (exploitLRMartingale Pobs θ₀ θ D s)
      (shiftedTrajFiltration D s) (noChangeMeasure Pobs θ₀ D) := by
  have hθ_mem : θ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert_of_mem θ₀ hθ
  have hadp : StronglyAdapted (shiftedTrajFiltration D s)
      (exploitLRMartingale Pobs θ₀ θ D s) := fun k ↦ by
    rw [shiftedTrajFiltration_apply]
    exact (measurable_exploitLRMartingale_trajFiltration Pobs θ₀ θ D s k).stronglyMeasurable
  have hint : ∀ k, Integrable (exploitLRMartingale Pobs θ₀ θ D s k)
      (noChangeMeasure Pobs θ₀ D) := by
    intro k
    induction k with
    | zero =>
        rw [funext (exploitLRMartingale_zero Pobs θ₀ θ D s)]
        exact integrable_const 1
    | succ k ih =>
        rw [funext (exploitLRMartingale_succ Pobs θ₀ θ D s k)]
        exact (integrable_and_integral_mul_exploitLRStep hSG hθ_mem D (s + k)
          (measurable_exploitLRMartingale_trajFiltration Pobs θ₀ θ D s k) ih).1
  refine martingale_of_setIntegral_eq_succ hadp hint fun k B hB ↦ ?_
  rw [shiftedTrajFiltration_apply] at hB
  have hBM : MeasurableSet B := (trajFiltration D).le (s + k) B hB
  have hZ_meas : Measurable[trajFiltration D (s + k)]
      (B.indicator (exploitLRMartingale Pobs θ₀ θ D s k)) := by
    let _ : MeasurableSpace (TrajSpace (Bool × A) A X) := trajFiltration D (s + k)
    exact (measurable_exploitLRMartingale_trajFiltration Pobs θ₀ θ D s k).indicator hB
  have hZ_int : Integrable (B.indicator (exploitLRMartingale Pobs θ₀ θ D s k))
      (noChangeMeasure Pobs θ₀ D) := (hint k).indicator hBM
  have hstep_eq := (integrable_and_integral_mul_exploitLRStep hSG hθ_mem D (s + k)
    hZ_meas hZ_int).2
  have hind_mul : (fun ω ↦ B.indicator (exploitLRMartingale Pobs θ₀ θ D s k) ω *
      exploitLRStep Pobs θ₀ θ D (s + k) ω) =
      B.indicator (exploitLRMartingale Pobs θ₀ θ D s (k + 1)) := by
    ext ω
    by_cases hω : ω ∈ B <;> simp [hω, exploitLRMartingale_succ]
  rw [← integral_indicator hBM, ← integral_indicator hBM, ← hind_mul, hstep_eq]

/-- Under `HasSubgaussianLLR` and `θ ∈ Θ₁`, `exploitLRMartingale Pobs θ₀ θ D s k` has expectation
`1` at every horizon `k` under `noChangeMeasure Pobs θ₀ D`. -/
theorem integral_exploitLRMartingale_eq_one (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    {θ : Θ} (hθ : θ ∈ Θ₁) (D : BanditChangeDetector (Bool × A) A X) (s k : ℕ) :
    ∫ ω, exploitLRMartingale Pobs θ₀ θ D s k ω ∂noChangeMeasure Pobs θ₀ D = 1 := by
  have hmart := martingale_exploitLRMartingale hSG hθ D s
  have heq := (hmart.setIntegral_eq (Nat.zero_le k) MeasurableSet.univ).symm
  simpa only [Measure.restrict_univ, exploitLRMartingale_zero, integral_const, probReal_univ,
    smul_eq_mul, mul_one] using heq

/-! ### Ville maximal bounds and false-alarm guarantees for $\epsilon$-GCD -/

/-- Infinite-horizon Ville maximal inequality for `exploitLRMartingale` under
`noChangeMeasure Pobs θ₀ D`: for every `θ ∈ Θ₁`, start index `s`, and threshold `c > 0`,
`ℙ^{(∞)}(∃ k, c ≤ exploitLRMartingale Pobs θ₀ θ D s k) ≤ 1 / c`. -/
theorem measureReal_exists_ge_exploitLRMartingale_le (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    {θ : Θ} (hθ : θ ∈ Θ₁) (D : BanditChangeDetector (Bool × A) A X) (s : ℕ)
    {c : ℝ} (hc : 0 < c) :
    (noChangeMeasure Pobs θ₀ D).real
      {ω | ∃ k : ℕ, c ≤ exploitLRMartingale Pobs θ₀ θ D s k ω} ≤ 1 / c := by
  have hsup := (martingale_exploitLRMartingale hSG hθ D s).supermartingale
  have hnn : ∀ k, 0 ≤ᵐ[noChangeMeasure Pobs θ₀ D] exploitLRMartingale Pobs θ₀ θ D s k :=
    fun k ↦ Filter.Eventually.of_forall (exploitLRMartingale_nonneg Pobs θ₀ θ D s k)
  have hbound := hsup.measureReal_exists_ge_le_div hnn hc
  rwa [integral_exploitLRMartingale_eq_one hSG hθ D s 0] at hbound

/-- Finite-horizon Ville maximal inequality for `exploitLRMartingale` under
`noChangeMeasure Pobs θ₀ D`: for every `θ ∈ Θ₁`, start index `s`, horizon `N`, and `c > 0`,
`ℙ^{(∞)}(∃ k ≤ N, c ≤ exploitLRMartingale Pobs θ₀ θ D s k) ≤ 1 / c`. -/
theorem measureReal_exists_le_ge_exploitLRMartingale_le (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    {θ : Θ} (hθ : θ ∈ Θ₁) (D : BanditChangeDetector (Bool × A) A X) (s N : ℕ)
    {c : ℝ} (hc : 0 < c) :
    (noChangeMeasure Pobs θ₀ D).real
      {ω | ∃ k ≤ N, c ≤ exploitLRMartingale Pobs θ₀ θ D s k ω} ≤ 1 / c := by
  have hsub : {ω | ∃ k ≤ N, c ≤ exploitLRMartingale Pobs θ₀ θ D s k ω} ⊆
      {ω | ∃ k : ℕ, c ≤ exploitLRMartingale Pobs θ₀ θ D s k ω} :=
    fun _ ⟨k, _, hk⟩ ↦ ⟨k, hk⟩
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_exists_ge_exploitLRMartingale_le hSG hθ D s hc)

private theorem noChangeMeasure_stoppingTime_lt_le_of_stop_imp
    (hSG : HasSubgaussianLLR Pobs θ₀ Θ₁ r) {β : ℝ} (hβ : 1 ≤ β)
    (D : BanditChangeDetector (Bool × A) A X)
    (hstop : ∀ t ω, stopDecision D t ω = true →
      ∃ θ ∈ Θ₁, ∃ s ≤ t, β ≤ exploitLRMartingale Pobs θ₀ θ D s (t - s) ω)
    (m : ℕ) :
    (noChangeMeasure Pobs θ₀ D).real {ω | stoppingTime D ω < (m : WithTop ℕ)} ≤
      ((m : ℝ) * (Θ₁.card : ℝ)) / β := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hsub : {ω | stoppingTime D ω < (m : WithTop ℕ)} ⊆
      ⋃ θ ∈ Θ₁, ⋃ s ∈ Finset.range m,
        {ω | ∃ k ≤ m - s, β ≤ exploitLRMartingale Pobs θ₀ θ D s k ω} := by
    intro ω hω
    obtain ⟨t, ht, hd⟩ := stoppingTime_lt_coe_iff.mp hω
    obtain ⟨θ, hθ, s, hst, hge⟩ := hstop t ω hd
    refine Set.mem_biUnion hθ (Set.mem_biUnion ?_ ⟨t - s, ?_, hge⟩)
    · exact Finset.mem_range.mpr (by omega)
    · omega
  calc (noChangeMeasure Pobs θ₀ D).real {ω | stoppingTime D ω < (m : WithTop ℕ)}
      ≤ (noChangeMeasure Pobs θ₀ D).real
          (⋃ θ ∈ Θ₁, ⋃ s ∈ Finset.range m,
            {ω | ∃ k ≤ m - s, β ≤ exploitLRMartingale Pobs θ₀ θ D s k ω}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ θ ∈ Θ₁, (noChangeMeasure Pobs θ₀ D).real
          (⋃ s ∈ Finset.range m,
            {ω | ∃ k ≤ m - s, β ≤ exploitLRMartingale Pobs θ₀ θ D s k ω}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ θ ∈ Θ₁, ∑ s ∈ Finset.range m,
          (noChangeMeasure Pobs θ₀ D).real
            {ω | ∃ k ≤ m - s, β ≤ exploitLRMartingale Pobs θ₀ θ D s k ω} :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _θ ∈ Θ₁, ∑ _s ∈ Finset.range m, (1 / β) :=
        Finset.sum_le_sum fun θ hθ ↦ Finset.sum_le_sum fun s _ ↦
          measureReal_exists_le_ge_exploitLRMartingale_le hSG hθ D s (m - s) hβ_pos
    _ = ((m : ℝ) * (Θ₁.card : ℝ)) / β := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end LLRMartingale

section FalseAlarmBounds

private theorem stop_imp_exploitLRMartingale_of_queue {Θ : Type v} {A X : Type u}
    [MeasurableSpace A] [MeasurableSpace X]
    {Pobs : Θ → A → Measure X} {θ₀ : Θ} (G : EpsGreedyDetector Θ A X)
    (D : BanditChangeDetector (Bool × A) A X)
    (inc : Θ → ℕ → TrajSpace (Bool × A) A X → ℝ)
    (queue : Θ → ℕ → TrajSpace (Bool × A) A X → ℝ)
    (hstop_iff : ∀ t ω, stopDecision D t ω = true ↔
      Real.log G.β ≤ G.Θ₁.sup' G.hΘ₁ (fun θ ↦ queue θ t ω))
    (hqueue : ∀ θ t ω, queue θ t ω =
      (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one
        (fun s ↦ ∑ l ∈ Finset.Ico s t, inc θ l ω))
    (hinc : ∀ θ ∈ G.Θ₁, ∀ l ω, inc θ l ω =
      if exploreCoin l ω then 0
      else llr (Pobs θ (actionAt D l ω)) (Pobs θ₀ (actionAt D l ω)) (obsAt D l ω)) :
    ∀ t ω, stopDecision D t ω = true →
      ∃ θ ∈ G.Θ₁, ∃ s ≤ t, G.β ≤ exploitLRMartingale Pobs θ₀ θ D s (t - s) ω := by
  intro t ω hdec
  have hlog := (hstop_iff t ω).mp hdec
  obtain ⟨θ, hθ, hsup_θ⟩ := Finset.exists_mem_eq_sup' G.hΘ₁ (fun θ ↦ queue θ t ω)
  rw [hsup_θ, hqueue θ t ω] at hlog
  obtain ⟨s, hs_mem, hsup_s⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun s ↦ ∑ l ∈ Finset.Ico s t, inc θ l ω)
  rw [hsup_s] at hlog
  have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem)
  have hβ_pos : 0 < G.β := lt_of_lt_of_le zero_lt_one G.hβ
  refine ⟨θ, hθ, s, hst, ?_⟩
  have hexp : G.β ≤ Real.exp (∑ l ∈ Finset.Ico s t, inc θ l ω) := by
    rw [← Real.exp_log hβ_pos]
    exact Real.exp_le_exp.mpr hlog
  refine hexp.trans_eq ?_
  rw [exploitLRMartingale_def, Nat.add_sub_of_le hst]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ hinc θ hθ l ω

variable {Θ : Type v} {A X : Type u} [MeasurableSpace A] [Fintype A]
  [MeasurableSingletonClass A] [MeasurableSpace X]
  {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]

/-- For any `EpsGreedyDetector` run with the log-likelihood-ratio observation function
`llr (Pobs θ a) (Pobs θ₀ a)` under `HasSubgaussianLLR`, the pre-change false-alarm probability
before round `m` satisfies `ℙ^{(∞)}(τ < m) ≤ (m * |G.Θ₁|) / G.β`. -/
theorem EpsGreedyDetector.noChangeMeasure_stoppingTime_lt_le
    {θ₀ : Θ} (G : EpsGreedyDetector Θ A X) {r : ℝ}
    (hSG : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r)
    (hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    (m : ℕ) :
    (noChangeMeasure Pobs θ₀ G.toDetector).real
      {ω | stoppingTime G.toDetector ω < (m : WithTop ℕ)} ≤
      ((m : ℝ) * (G.Θ₁.card : ℝ)) / G.β := by
  refine noChangeMeasure_stoppingTime_lt_le_of_stop_imp hSG G.hβ G.toDetector ?_ m
  refine stop_imp_exploitLRMartingale_of_queue G G.toDetector
    (exploitIncrement G) (exploitQueue G) (stopDecision_epsGreedy_iff G)
    (exploitQueue_eq_sup'_sum_Ico G) fun θ hθ l ω ↦ ?_
  rw [exploitIncrement_def, hobs θ hθ]

/-- For the full-data MLE variant `G.toFullDataDetector` run with the log-likelihood-ratio
observation function `llr (Pobs θ a) (Pobs θ₀ a)` under `HasSubgaussianLLR`, the pre-change
false-alarm probability before round `m` satisfies `ℙ^{(∞)}(τ < m) ≤ (m * |G.Θ₁|) / G.β`. -/
theorem EpsGreedyDetector.noChangeMeasure_stoppingTime_lt_le_fullData
    {θ₀ : Θ} (G : EpsGreedyDetector Θ A X) {r : ℝ}
    (hSG : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r)
    (hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    (m : ℕ) :
    (noChangeMeasure Pobs θ₀ G.toFullDataDetector).real
      {ω | stoppingTime G.toFullDataDetector ω < (m : WithTop ℕ)} ≤
      ((m : ℝ) * (G.Θ₁.card : ℝ)) / G.β := by
  refine noChangeMeasure_stoppingTime_lt_le_of_stop_imp hSG G.hβ G.toFullDataDetector ?_ m
  refine stop_imp_exploitLRMartingale_of_queue G G.toFullDataDetector
    (fullDataExploitIncrement G) (fullDataExploitQueue G) (stopDecision_fullData_iff G)
    (fullDataExploitQueue_eq_sup'_sum_Ico G) fun θ hθ l ω ↦ ?_
  rw [fullDataExploitIncrement_def, hobs θ hθ]

/-- False-alarm admissibility of `G.toDetector`: whenever `0 < α` and the stopping threshold
satisfies `(m * |G.Θ₁|) / α ≤ G.β`, `G.toDetector` belongs to the false-alarm constrained class
`IsFalseAlarmAdmissible Pobs θ₀ G.toDetector m α`. -/
theorem EpsGreedyDetector.isFalseAlarmAdmissible
    {θ₀ : Θ} (G : EpsGreedyDetector Θ A X) {r : ℝ}
    (hSG : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r)
    (hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    {m : ℕ} {α : ℝ} (hα : 0 < α)
    (hβ : ((m : ℝ) * (G.Θ₁.card : ℝ)) / α ≤ G.β) :
    IsFalseAlarmAdmissible Pobs θ₀ G.toDetector m α := by
  rw [isFalseAlarmAdmissible_iff]
  have hβ_pos : 0 < G.β := lt_of_lt_of_le zero_lt_one G.hβ
  refine (G.noChangeMeasure_stoppingTime_lt_le hSG hobs m).trans ?_
  rw [div_le_iff₀ hβ_pos]
  linarith [(div_le_iff₀ hα).mp hβ]

/-- False-alarm admissibility of the full-data MLE variant `G.toFullDataDetector`: whenever
`0 < α` and `(m * |G.Θ₁|) / α ≤ G.β`, `G.toFullDataDetector` satisfies
`IsFalseAlarmAdmissible Pobs θ₀ G.toFullDataDetector m α`. -/
theorem EpsGreedyDetector.isFalseAlarmAdmissible_fullData
    {θ₀ : Θ} (G : EpsGreedyDetector Θ A X) {r : ℝ}
    (hSG : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r)
    (hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    {m : ℕ} {α : ℝ} (hα : 0 < α)
    (hβ : ((m : ℝ) * (G.Θ₁.card : ℝ)) / α ≤ G.β) :
    IsFalseAlarmAdmissible Pobs θ₀ G.toFullDataDetector m α := by
  rw [isFalseAlarmAdmissible_iff]
  have hβ_pos : 0 < G.β := lt_of_lt_of_le zero_lt_one G.hβ
  refine (G.noChangeMeasure_stoppingTime_lt_le_fullData hSG hobs m).trans ?_
  rw [div_le_iff₀ hβ_pos]
  linarith [(div_le_iff₀ hα).mp hβ]

end FalseAlarmBounds

end

end Papers.arxiv_2107_10492
