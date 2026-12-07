module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanna Okrasińska-Płociniczak, Łukasz
   Płociniczak, "Second order scheme for self-similar solutions of a time-fractional porous
   medium equation on the half-line", arXiv:2106.05138v2, https://arxiv.org/abs/2106.05138, DOI:
   https://doi.org/10.1016/j.amc.2022.127033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.HarmonicGronwall
public import Papers.arxiv_2106_05138.InitialSteps

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Convergence of the Second-Order Quadrature Scheme

Formalizes the harmonic-weight discrete Grönwall–Bellman inequality, the
repaired two-sided scheme boundedness for nonnegative-weight explicit Volterra methods, the
automatic constant lower bound for strictly positive peeled Volterra
solutions, the full three-regime convergence analysis of the repaired second-order quadrature
scheme, and concrete non-constant $C^2$ solution witnesses across all
three regimes (`arXiv:2106.05138v2`).

## Main declarations

* `Papers.arxiv_2106_05138.lemma1_gronwall_le`,
  `Papers.arxiv_2106_05138.lemma1_gronwall_bellman`,
  `Papers.arxiv_2106_05138.lemma1_gronwall_lt_one`,
  `Papers.arxiv_2106_05138.lemma1_gronwall_eq_one`,
  `Papers.arxiv_2106_05138.lemma1_gronwall_gt_one`:
  1-to-1 recalls of Lemma 1 from `HarmonicGronwall` with the repaired
  $\Gamma(\mu)$ asymptotic denominator.
* `Papers.arxiv_2106_05138.explicitVolterraSeq1_bounds_of_nonneg_weights`,
  `Papers.arxiv_2106_05138.explicitVolterraSeq_bounds_of_nonneg_weights`,
  `Papers.arxiv_2106_05138.exactConstRect_sum_weights_bounds`,
  `Papers.arxiv_2106_05138.exactConstRect_explicitVolterraSeq1_bounds`,
  `Papers.arxiv_2106_05138.exactConstRect_explicitVolterraSeq_bounds`:
  repaired two-sided discrete boundedness for nonnegative-weight schemes and instantiation on
  `exactConstRectWeight`.
* `Papers.arxiv_2106_05138.IsPeeledVolterraSolOn.bounds_of_pos`,
  `Papers.arxiv_2106_05138.IsPeeledVolterraSolOn.ge_const_of_pos`:
  automatic two-sided constant bounds and strict positive lower bound on $[0, 1]$ for peeled
  Volterra solutions strictly positive on $(0, 1]$.
* `Papers.arxiv_2106_05138.theorem2_secondOrder_gronwall_bound`,
  `Papers.arxiv_2106_05138.theorem2_secondOrder_lt_one`,
  `Papers.arxiv_2106_05138.theorem2_secondOrder_eq_one`,
  `Papers.arxiv_2106_05138.theorem2_secondOrder_gt_one_at_node`,
  `Papers.arxiv_2106_05138.theorem2_secondOrder_gt_one`,
  `Papers.arxiv_2106_05138.theorem2_secondOrder_convergence`:
  simultaneous lower-bound and harmonic Grönwall error estimates, regime-specific rates for
  $\mu_m < 1$, $\mu_m = 1$, and $1 < \mu_m < 3$, and unified uniform grid convergence.
* `Papers.arxiv_2106_05138.theorem2_nonconstant_c2_witness`,
  `Papers.arxiv_2106_05138.theorem2_nonconstant_c2_witness_eq_one`:
  concrete non-constant $C^2$ solution witnesses verifying all convergence hypotheses in the
  subcritical ($\mu_m = 9 / 17 < 1$), critical ($\mu_m = 1$), and supercritical
  ($1 < \mu_m = 32 / 17 < 3$) regimes.

## Source correspondence

* `arXiv:2106.05138v2` (`main3.tex`, Section 3.1–3.2):
  - `\label{lem:GB}`: `lemma1_gronwall_le`, `lemma1_gronwall_bellman`,
    `lemma1_gronwall_lt_one`, `lemma1_gronwall_eq_one`, `lemma1_gronwall_gt_one`.
  - `\label{lem:BoundV}`: `explicitVolterraSeq1_bounds_of_nonneg_weights`,
    `explicitVolterraSeq_bounds_of_nonneg_weights`, `exactConstRect_sum_weights_bounds`,
    `exactConstRect_explicitVolterraSeq1_bounds`, `exactConstRect_explicitVolterraSeq_bounds`.
  - `\label{eqn:BoundsV}`: `IsPeeledVolterraSolOn.bounds_of_pos`,
    `IsPeeledVolterraSolOn.ge_const_of_pos`.
  - `\label{thm:Covergence}`: `theorem2_secondOrder_gronwall_bound`,
    `theorem2_secondOrder_lt_one`, `theorem2_secondOrder_eq_one`,
    `theorem2_secondOrder_gt_one_at_node`, `theorem2_secondOrder_gt_one`,
    `theorem2_secondOrder_convergence`.

## Formalization Notes

* `\label{lem:BoundV}`: the upper bound in the source repeats $K_-$ in
  place of $K_+$, and the positivity argument in the proof requires nonnegative quadrature weights
  (valid for `exactConstRectWeight`, whereas `secondOrderWeight` changes sign near subinterval
  right endpoints).
* `\label{thm:Covergence}`: in the proof of the supercritical regime $\mu_m > 1$ (`main3.tex`
  line 702), the source writes the correct factor $\Gamma(\mu_m)$ from the proof of Lemma 1 (line
  600), whereas Lemma 1's statement (`\label{eqn:LemmaBoundF}`, line 536) printed
  $\Gamma(\mu + 1)$. Using `HarmonicGronwall` directly establishes the asymptotic bound cleanly,
  and simultaneous induction with `V_minus < powerVolterraBetaConst K_minus γ m` proves the
  numerical lower bound $v_n \ge V_-^{1/m}$ without assuming nonnegative weights.
-/

@[expose] public section

namespace Papers.arxiv_2106_05138

open Asymptotics Filter MeasureTheory NumericalAnalysis ProbabilityTheory Set
open scoped Topology

/-! ### 1. Harmonic-Weight Discrete Grönwall–Bellman Lemma -/

section Lemma1Recall

/-- General harmonic-weight discrete Grönwall–Bellman inequality. -/
theorem lemma1_gronwall_le {e : ℕ → ℝ} {μ δ : ℝ} {N : ℕ} (hμ : 0 < μ)
    (he : ∀ n ∈ Finset.Icc 1 N, e n ≤ μ / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, e i + δ) :
    ∀ n ∈ Finset.Icc 1 N, e n ≤ δ * harmonicGronwallFactor μ n :=
  harmonic_gronwall_le hμ he

/-- **Lemma 1**: general harmonic-weight discrete Grönwall–Bellman inequality
and three-regime bounds for `harmonicGronwallFactor` with the repaired $\Gamma(\mu)$ asymptotic
denominator. -/
theorem lemma1_gronwall_bellman {e : ℕ → ℝ} {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ)
    (he : ∀ n : ℕ, 1 ≤ n → e n ≤ μ / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, e i + δ) :
    (∀ n : ℕ, 1 ≤ n → e n ≤ δ * harmonicGronwallFactor μ n) ∧
    (μ < 1 → ∀ n : ℕ, 1 ≤ n → harmonicGronwallFactor μ n ≤ 1 / (1 - μ)) ∧
    (μ = 1 → ∀ n : ℕ, 1 ≤ n → harmonicGronwallFactor μ n ≤ Real.log n + 1) ∧
    (1 < μ → (fun n : ℕ ↦ harmonicGronwallFactor μ n) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (μ - 1) / ((μ - 1) * Real.Gamma μ)) :=
  ⟨fun n hn ↦ by
      have hnorm : ∀ k ∈ Finset.Icc 1 n, e k / δ ≤
          μ / (k : ℝ) * ∑ i ∈ Finset.Ico 1 k, (e i / δ) + 1 := by
        intro k hk
        have hk1 := (div_le_div_iff_of_pos_right hδ).mpr (he k (Finset.mem_Icc.mp hk).1)
        simpa only [← Finset.sum_div, add_div, div_self hδ.ne', mul_div_assoc] using hk1
      have hle := harmonic_gronwall_le hμ hnorm n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
      rw [one_mul, div_le_iff₀ hδ, mul_comm] at hle
      exact hle,
    fun hμ1 _ _ ↦ harmonicGronwallFactor_le_of_lt_one hμ hμ1 _,
    fun hμ1 _ hn ↦ hμ1 ▸ harmonicGronwallFactor_le_log_add_one hn,
    fun hμ1 ↦ isEquivalent_harmonicGronwallFactor_atTop hμ1⟩

/-- Subcritical ($0 < \mu < 1$) regime of Lemma 1. -/
theorem lemma1_gronwall_lt_one {e : ℕ → ℝ} {μ δ : ℝ} {N : ℕ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 ≤ δ)
    (he : ∀ n ∈ Finset.Icc 1 N, e n ≤ μ / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, e i + δ) :
    ∀ n ∈ Finset.Icc 1 N, e n ≤ δ / (1 - μ) :=
  harmonic_gronwall_le_of_lt_one hμ0 hμ1 hδ he

/-- Critical ($\mu = 1$) regime of Lemma 1. -/
theorem lemma1_gronwall_eq_one {e : ℕ → ℝ} {μ δ : ℝ} {N : ℕ}
    (hμ : μ = 1) (hδ : 0 ≤ δ)
    (he : ∀ n ∈ Finset.Icc 1 N, e n ≤ μ / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, e i + δ) :
    ∀ n ∈ Finset.Icc 1 N, e n ≤ δ * (Real.log n + 1) :=
  harmonic_gronwall_le_of_eq_one hμ hδ he

/-- Supercritical ($\mu > 1$) regime of Lemma 1. -/
theorem lemma1_gronwall_gt_one {e : ℕ → ℝ} {μ δ : ℝ} {N : ℕ}
    (hμ : 1 < μ) (hδ : 0 ≤ δ)
    (he : ∀ n ∈ Finset.Icc 1 N, e n ≤ μ / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, e i + δ) :
    ∃ C > 0, ∀ n ∈ Finset.Icc 1 N, e n ≤ C * δ * (n : ℝ) ^ (μ - 1) := by
  obtain ⟨C, hC, h⟩ := exists_const_harmonic_gronwall_of_gt_one hμ
  exact ⟨C, hC, h hδ he⟩

end Lemma1Recall

/-! ### 2. Boundedness for Nonnegative-Weight Schemes -/

section NonnegWeightBounds

private lemma rpow_one_div_mul_self {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    x ^ (1 / m) * x = (x ^ (1 / m)) ^ (m + 1) := by
  have h1 : 0 < x ^ (1 / m) := Real.rpow_pos_of_pos hx _
  have hpow : (x ^ (1 / m)) ^ m = x := by
    rw [← Real.rpow_mul hx.le, one_div_mul_cancel hm.ne', Real.rpow_one]
  rw [Real.rpow_add h1, Real.rpow_one, hpow, mul_comm]

private lemma explicitSchemeNext_bounds_of_nonneg {w : ℕ → ℕ → ℝ → ℝ}
    {m γ V_minus V_plus : ℝ} {N n : ℕ} {v : ℕ → ℝ}
    (hm : 0 < m) (hVm : 0 < V_minus) (hVp : 0 < V_plus)
    (hw_nn : ∀ i ∈ Finset.range n, 0 ≤ w n i (gridStep N))
    (hsum_lo : V_minus ≤ (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
      ∑ i ∈ Finset.range n, w n i (gridStep N))
    (hsum_hi : (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
      ∑ i ∈ Finset.range n, w n i (gridStep N) ≤ V_plus)
    (hv : ∀ i ∈ Finset.range n, V_minus ^ (1 / m) ≤ v i ∧ v i ≤ V_plus ^ (1 / m)) :
    V_minus ^ (1 / m) ≤ explicitSchemeNext m γ w N v n ∧
      explicitSchemeNext m γ w N v n ≤ V_plus ^ (1 / m) := by
  have hm1 : 0 < m + 1 := by linarith
  have hcm_pos : 0 < V_minus ^ (1 / m) := Real.rpow_pos_of_pos hVm _
  have hcp_pos : 0 < V_plus ^ (1 / m) := Real.rpow_pos_of_pos hVp _
  have hz_nn : 0 ≤ (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) :=
    Real.rpow_nonneg (gridNode_nonneg N n) _
  let S := (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
    ∑ i ∈ Finset.range n, w n i (gridStep N) * v i
  have hS_lo : (V_minus ^ (1 / m)) ^ (m + 1) ≤ S := by
    have hs : (∑ i ∈ Finset.range n, w n i (gridStep N)) * V_minus ^ (1 / m) ≤
        ∑ i ∈ Finset.range n, w n i (gridStep N) * v i := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hv i hi).1 (hw_nn i hi)
    refine ((rpow_one_div_mul_self hVm hm).symm.le.trans
      ((mul_le_mul_of_nonneg_left hsum_lo hcm_pos.le).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_left hs hz_nn)
  have hS_hi : S ≤ (V_plus ^ (1 / m)) ^ (m + 1) := by
    have hs : ∑ i ∈ Finset.range n, w n i (gridStep N) * v i ≤
        (∑ i ∈ Finset.range n, w n i (gridStep N)) * V_plus ^ (1 / m) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hv i hi).2 (hw_nn i hi)
    exact ((mul_le_mul_of_nonneg_left hs hz_nn).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left hsum_hi hcp_pos.le).trans (rpow_one_div_mul_self hVp hm).le)
  rw [explicitSchemeNext_def]
  have hmax_lo : (V_minus ^ (1 / m)) ^ (m + 1) ≤ max 0 S := le_max_of_le_right hS_lo
  have hmax_hi : max 0 S ≤ (V_plus ^ (1 / m)) ^ (m + 1) :=
    max_le (Real.rpow_nonneg hcp_pos.le _) hS_hi
  refine ⟨?_, ?_⟩
  · have hr := Real.rpow_le_rpow (Real.rpow_nonneg hcm_pos.le _) hmax_lo
      (by positivity : 0 ≤ 1 / (m + 1))
    rwa [← Real.rpow_mul hcm_pos.le, mul_one_div_cancel hm1.ne', Real.rpow_one] at hr
  · have hr := Real.rpow_le_rpow (le_max_left _ _) hmax_hi (by positivity : 0 ≤ 1 / (m + 1))
    rwa [← Real.rpow_mul hcp_pos.le, mul_one_div_cancel hm1.ne', Real.rpow_one] at hr

/-- Repaired two-sided boundedness for `explicitVolterraSeq1` with nonnegative weights. -/
theorem explicitVolterraSeq1_bounds_of_nonneg_weights
    {w : ℕ → ℕ → ℝ → ℝ} {m γ K_minus K_plus ε v₀ : ℝ} {N : ℕ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus) (hKmp : K_minus ≤ K_plus)
    (hε0 : 0 < ε) (hε_lt : ε < ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1))
    (hw_nn : ∀ n ∈ Finset.Icc 1 N, ∀ i ∈ Finset.range n, 0 ≤ w n i (gridStep N))
    (hsum : ∀ n ∈ Finset.Icc 1 N,
      K_minus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) - ε) ≤
        (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) * ∑ i ∈ Finset.range n, w n i (gridStep N) ∧
      (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) * ∑ i ∈ Finset.range n, w n i (gridStep N) ≤
        K_plus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) + ε))
    (hv₀_lo : (K_minus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) - ε)) ^ (1 / m) ≤ v₀)
    (hv₀_hi :
      v₀ ≤ (K_plus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) + ε)) ^ (1 / m)) :
    ∀ n ≤ N,
      (K_minus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) - ε)) ^ (1 / m) ≤
        explicitVolterraSeq1 m γ w N v₀ n ∧
      explicitVolterraSeq1 m γ w N v₀ n ≤
        (K_plus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) + ε)) ^ (1 / m) := by
  have hβ : 0 < ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) :=
    ProbabilityTheory.beta_pos (by linarith) (by positivity)
  have hVm := mul_pos hKm (sub_pos.mpr hε_lt)
  have hVp := mul_pos (hKm.trans_le hKmp) (add_pos hβ hε0)
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · simpa only [explicitVolterraSeq1_zero] using ⟨hv₀_lo, hv₀_hi⟩
    · have hk1 : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hn⟩
      rw [explicitVolterraSeq1_succ]
      exact explicitSchemeNext_bounds_of_nonneg hm hVm hVp (hw_nn (k + 1) hk1)
        (hsum (k + 1) hk1).1 (hsum (k + 1) hk1).2 fun i hi ↦
        ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).le.trans hn)

/-- Repaired two-sided boundedness for `explicitVolterraSeq` with nonnegative weights. -/
theorem explicitVolterraSeq_bounds_of_nonneg_weights
    {w : ℕ → ℕ → ℝ → ℝ} {m γ K_minus K_plus ε v₀ v₁ : ℝ} {N : ℕ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus) (hKmp : K_minus ≤ K_plus)
    (hε0 : 0 < ε) (hε_lt : ε < ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1))
    (hw_nn : ∀ n ∈ Finset.Icc 2 N, ∀ i ∈ Finset.range n, 0 ≤ w n i (gridStep N))
    (hsum : ∀ n ∈ Finset.Icc 2 N,
      K_minus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) - ε) ≤
        (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) * ∑ i ∈ Finset.range n, w n i (gridStep N) ∧
      (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) * ∑ i ∈ Finset.range n, w n i (gridStep N) ≤
        K_plus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) + ε))
    (hv₀_lo : (K_minus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) - ε)) ^ (1 / m) ≤ v₀)
    (hv₀_hi : v₀ ≤ (K_plus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) + ε)) ^ (1 / m))
    (hv₁_lo : (K_minus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) - ε)) ^ (1 / m) ≤ v₁)
    (hv₁_hi :
      v₁ ≤ (K_plus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) + ε)) ^ (1 / m)) :
    ∀ n ≤ N,
      (K_minus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) - ε)) ^ (1 / m) ≤
        explicitVolterraSeq m γ w N v₀ v₁ n ∧
      explicitVolterraSeq m γ w N v₀ v₁ n ≤
        (K_plus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) + ε)) ^ (1 / m) := by
  have hβ : 0 < ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) :=
    ProbabilityTheory.beta_pos (by linarith) (by positivity)
  have hVm := mul_pos hKm (sub_pos.mpr hε_lt)
  have hVp := mul_pos (hKm.trans_le hKmp) (add_pos hβ hε0)
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa only [explicitVolterraSeq_zero] using ⟨hv₀_lo, hv₀_hi⟩
    | 1 => simpa only [explicitVolterraSeq_one] using ⟨hv₁_lo, hv₁_hi⟩
    | k + 2 =>
      have hk2 : k + 2 ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨by omega, hn⟩
      rw [explicitVolterraSeq_succ_succ]
      exact explicitSchemeNext_bounds_of_nonneg hm hVm hVp (hw_nn (k + 2) hk2)
        (hsum (k + 2) hk2).1 (hsum (k + 2) hk2).2 fun i hi ↦
        ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).le.trans hn)

private lemma intervalIntegrable_kernel_rpow_local {K : ℝ → ℝ → ℝ} {p z a b : ℝ}
    (hp : 0 ≤ p) (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hz : z ∈ Icc 0 1) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    IntervalIntegrable (fun s ↦ K z s * s ^ p) volume a b :=
  (((hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hz, hs⟩).mono
    (uIcc_subset_Icc ha hb)).mul (Real.continuous_rpow_const hp).continuousOn).intervalIntegrable

private lemma intervalIntegrable_sub_rpow_mul_rpow_local {γ p z a b : ℝ}
    (hγ : 0 ≤ γ) (hp : 0 ≤ p) :
    IntervalIntegrable (fun s : ℝ ↦ (z - s) ^ γ * s ^ p) volume a b :=
  (((Real.continuous_rpow_const hγ).comp (continuous_const.sub continuous_id)).mul
    (Real.continuous_rpow_const hp)).intervalIntegrable a b

/-- Nonnegativity and exact Beta-interval bounds for the normalized sum of `exactConstRectWeight`
under two-sided kernel bounds $K_- (z - s)^\gamma \le K(z, s) \le K_+ (z - s)^\gamma$. -/
theorem exactConstRect_sum_weights_bounds
    {K : ℝ → ℝ → ℝ} {m γ K_minus K_plus : ℝ} {N : ℕ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 ≤ K_minus) (hN : 1 ≤ N)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_lo : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ) :
    (∀ n ∈ Finset.Icc 1 N, ∀ i ∈ Finset.range n,
      0 ≤ exactConstRectWeight K m γ N n i (gridStep N)) ∧
    ∀ n ∈ Finset.Icc 1 N,
      K_minus * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) ≤
        (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
          ∑ i ∈ Finset.range n, exactConstRectWeight K m γ N n i (gridStep N) ∧
      (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
          ∑ i ∈ Finset.range n, exactConstRectWeight K m γ N n i (gridStep N) ≤
        K_plus * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) := by
  have hp : 0 ≤ (γ + 1) / m := by positivity
  have hh := gridStep_pos hN
  refine ⟨fun n hn i hi ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨_, hnN⟩ := Finset.mem_Icc.mp hn
    have hin : i + 1 ≤ n := Finset.mem_range.mp hi
    have hz : gridNode N n ∈ Icc 0 1 := ⟨gridNode_nonneg N n, gridNode_le_one hnN⟩
    rw [exactConstRectWeight_def]
    refine intervalIntegral.integral_nonneg
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hh.le) fun s hs ↦ ?_
    have hsn : s ≤ gridNode N n := hs.2.trans (by
      rw [gridNode_eq_mul_gridStep]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hin) hh.le)
    have hs_nn : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg i) hh.le).trans hs.1
    exact mul_nonneg ((mul_nonneg hKm (Real.rpow_nonneg (sub_nonneg.mpr hsn) _)).trans
      (hK_lo _ hz s ⟨hs_nn, hsn⟩)) (Real.rpow_nonneg hs_nn _)
  · obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hz : gridNode N n ∈ Icc 0 1 := ⟨gridNode_nonneg N n, gridNode_le_one hnN⟩
    have hz_pos : 0 < gridNode N n := div_pos (Nat.cast_pos.mpr hn1) (Nat.cast_pos.mpr hN)
    have hsum_int : ∑ i ∈ Finset.range n, exactConstRectWeight K m γ N n i (gridStep N) =
        ∫ s in (0 : ℝ)..gridNode N n, K (gridNode N n) s * s ^ ((γ + 1) / m) := by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun s : ℝ ↦ K (gridNode N n) s * s ^ ((γ + 1) / m)) (μ := volume)
        (a := gridNode N) (n := n) fun k hk ↦ intervalIntegrable_kernel_rpow_local hp hK_cont hz
          ⟨gridNode_nonneg N k, gridNode_le_one (by omega)⟩
          ⟨gridNode_nonneg N (k + 1), gridNode_le_one (by omega)⟩
      simpa [exactConstRectWeight_def, gridNode_eq_mul_gridStep, gridNode_zero] using hadj
    have hK_int := intervalIntegrable_kernel_rpow_local (K := K) hp hK_cont hz
      ⟨le_rfl, zero_le_one⟩ hz
    have hpow_int : IntervalIntegrable (fun s : ℝ ↦ (gridNode N n - s) ^ γ * s ^ ((γ + 1) / m))
        volume 0 (gridNode N n) := intervalIntegrable_sub_rpow_mul_rpow_local hγ hp
    have hval := integral_sub_rpow_mul_rpow_eq_beta hm hγ hz_pos.le
    have hlo : K_minus * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) *
          (gridNode N n) ^ ((m + 1) * ((γ + 1) / m)) ≤
        ∫ s in (0 : ℝ)..gridNode N n, K (gridNode N n) s * s ^ ((γ + 1) / m) := by
      have hm_i := intervalIntegral.integral_mono_on hz_pos.le (hpow_int.const_mul K_minus) hK_int
        fun s hs ↦ ((mul_le_mul_of_nonneg_right (hK_lo _ hz s hs)
          (Real.rpow_nonneg hs.1 _)).trans_eq' (by ring))
      rw [intervalIntegral.integral_const_mul, hval] at hm_i; exact hm_i.trans_eq' (by ring)
    have hhi : ∫ s in (0 : ℝ)..gridNode N n, K (gridNode N n) s * s ^ ((γ + 1) / m) ≤
        K_plus * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) *
          (gridNode N n) ^ ((m + 1) * ((γ + 1) / m)) := by
      have hm_i := intervalIntegral.integral_mono_on hz_pos.le hK_int (hpow_int.const_mul K_plus)
        fun s hs ↦ ((mul_le_mul_of_nonneg_right (hK_hi _ hz s hs)
          (Real.rpow_nonneg hs.1 _)).trans_eq (by ring))
      rw [intervalIntegral.integral_const_mul, hval] at hm_i; exact hm_i.trans_eq (by ring)
    have hcancel : (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
        (gridNode N n) ^ ((m + 1) * ((γ + 1) / m)) = 1 := by
      rw [← Real.rpow_add hz_pos, neg_add_cancel, Real.rpow_zero]
    have hz_pow_nn : 0 ≤ (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) :=
      Real.rpow_nonneg hz_pos.le _
    have h1 := mul_le_mul_of_nonneg_left hlo hz_pow_nn
    have h2 := mul_le_mul_of_nonneg_left hhi hz_pow_nn
    rw [mul_comm (K_minus * _), ← mul_assoc, hcancel, one_mul] at h1
    rw [mul_comm (K_plus * _), ← mul_assoc, hcancel, one_mul] at h2
    rw [hsum_int]; exact ⟨h1, h2⟩

/-- Instantiation of two-sided boundedness for `explicitVolterraSeq1` with
`exactConstRectWeight`. -/
theorem exactConstRect_explicitVolterraSeq1_bounds
    {K : ℝ → ℝ → ℝ} {m γ K_minus K_plus ε v₀ : ℝ} {N : ℕ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus) (hKmp : K_minus ≤ K_plus)
    (hε0 : 0 < ε) (hε_lt : ε < ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1)) (hN : 1 ≤ N)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_lo : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hv₀_lo : (K_minus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) - ε)) ^ (1 / m) ≤ v₀)
    (hv₀_hi :
      v₀ ≤ (K_plus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) + ε)) ^ (1 / m)) :
    ∀ n ≤ N,
      (K_minus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) - ε)) ^ (1 / m) ≤
        explicitVolterraSeq1 m γ (exactConstRectWeight K m γ N) N v₀ n ∧
      explicitVolterraSeq1 m γ (exactConstRectWeight K m γ N) N v₀ n ≤
        (K_plus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) + ε)) ^ (1 / m) := by
  obtain ⟨hw_nn, hsum⟩ := exactConstRect_sum_weights_bounds hm hγ hKm.le hN hK_cont hK_lo hK_hi
  exact explicitVolterraSeq1_bounds_of_nonneg_weights hm hγ hKm hKmp hε0 hε_lt hw_nn
    (fun n hn ↦ ⟨(mul_le_mul_of_nonneg_left (by linarith) hKm.le).trans (hsum n hn).1,
      (hsum n hn).2.trans (mul_le_mul_of_nonneg_left (by linarith) (hKm.trans_le hKmp).le)⟩)
    hv₀_lo hv₀_hi

/-- Instantiation of two-sided boundedness for `explicitVolterraSeq` with
`exactConstRectWeight`. -/
theorem exactConstRect_explicitVolterraSeq_bounds
    {K : ℝ → ℝ → ℝ} {m γ K_minus K_plus ε v₀ v₁ : ℝ} {N : ℕ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus) (hKmp : K_minus ≤ K_plus)
    (hε0 : 0 < ε) (hε_lt : ε < ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1)) (hN : 1 ≤ N)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_lo : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hv₀_lo : (K_minus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) - ε)) ^ (1 / m) ≤ v₀)
    (hv₀_hi : v₀ ≤ (K_plus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) + ε)) ^ (1 / m))
    (hv₁_lo : (K_minus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) - ε)) ^ (1 / m) ≤ v₁)
    (hv₁_hi :
      v₁ ≤ (K_plus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) + ε)) ^ (1 / m)) :
    ∀ n ≤ N,
      (K_minus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) - ε)) ^ (1 / m) ≤
        explicitVolterraSeq m γ (exactConstRectWeight K m γ N) N v₀ v₁ n ∧
      explicitVolterraSeq m γ (exactConstRectWeight K m γ N) N v₀ v₁ n ≤
        (K_plus * (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) + ε)) ^ (1 / m) := by
  obtain ⟨hw_nn, hsum⟩ := exactConstRect_sum_weights_bounds hm hγ hKm.le hN hK_cont hK_lo hK_hi
  exact explicitVolterraSeq_bounds_of_nonneg_weights hm hγ hKm hKmp hε0 hε_lt
    (fun n hn ↦ hw_nn n (Finset.Icc_subset_Icc_left (by decide) hn))
    (fun n hn ↦ ⟨(mul_le_mul_of_nonneg_left (by linarith) hKm.le).trans
      (hsum n (Finset.Icc_subset_Icc_left (by decide) hn)).1,
      (hsum n (Finset.Icc_subset_Icc_left (by decide) hn)).2.trans
        (mul_le_mul_of_nonneg_left (by linarith) (hKm.trans_le hKmp).le)⟩)
    hv₀_lo hv₀_hi hv₁_lo hv₁_hi

end NonnegWeightBounds

/-! ### 3. Automatic Lower Bound for Peeled Volterra Solutions -/

section PeeledLowerBound

/-- Two-sided constant a priori bounds on $[0, 1]$ for every continuous peeled Volterra solution
strictly positive on $(0, 1]$ under two-sided power-kernel bounds. -/
theorem IsPeeledVolterraSolOn.bounds_of_pos {K : ℝ → ℝ → ℝ} {m γ K_minus K_plus : ℝ} {v : ℝ → ℝ}
    (hv : IsPeeledVolterraSolOn K m γ 1 v) (hm : 0 < m) (hγ : 0 ≤ γ)
    (hKm : 0 < K_minus) (hKmp : K_minus ≤ K_plus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_lo : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hv_pos : ∀ z ∈ Ioc 0 1, 0 < v z) :
    ∀ z ∈ Icc 0 1,
      (powerVolterraBetaConst K_minus γ m) ^ (1 / m) ≤ v z ∧
        v z ≤ (powerVolterraBetaConst K_plus γ m) ^ (1 / m) := by
  have hy := isPowerVolterraSolOn_peeledProfile hm hγ hv
  have hy_pos : ∀ z ∈ Ioc 0 1, 0 < peeledProfile m γ v z := fun z hz ↦ by
    rw [peeledProfile_apply]; exact mul_pos (Real.rpow_pos_of_pos hz.1 _) (hv_pos z hz)
  have hbd := hy.rpow_bounds_of_pos zero_lt_one hm hγ hKm hKmp hK_cont hK_lo hK_hi hy_pos
  have hIoc : ∀ z ∈ Ioc 0 1,
      (powerVolterraBetaConst K_minus γ m) ^ (1 / m) ≤ v z ∧
        v z ≤ (powerVolterraBetaConst K_plus γ m) ^ (1 / m) := fun z hz ↦ by
    have hzpow : 0 < z ^ ((γ + 1) / m) := Real.rpow_pos_of_pos hz.1 _
    have hzb := hbd z ⟨hz.1.le, hz.2⟩
    rw [peeledProfile_apply] at hzb
    exact ⟨le_of_mul_le_mul_right (hzb.1.trans_eq (mul_comm _ _)) hzpow,
      le_of_mul_le_mul_right ((mul_comm _ _).trans_le hzb.2) hzpow⟩
  intro z hz
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · let seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hseq_mem : ∀ k : ℕ, seq k ∈ Ioc (0 : ℝ) 1 := fun k ↦
      ⟨one_div_pos.mpr (by positivity), div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by positivity)⟩
    have hv_lim : Tendsto (fun k : ℕ ↦ v (seq k)) atTop (𝓝 (v 0)) :=
      (hv.continuousOn 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Eventually.of_forall fun k ↦ ⟨(hseq_mem k).1.le, (hseq_mem k).2⟩⟩)
    exact ⟨ge_of_tendsto hv_lim (Eventually.of_forall fun k ↦ (hIoc (seq k) (hseq_mem k)).1),
      le_of_tendsto hv_lim (Eventually.of_forall fun k ↦ (hIoc (seq k) (hseq_mem k)).2)⟩
  · exact hIoc z ⟨hz0, hz.2⟩

/-- Automatic constant lower bound `(powerVolterraBetaConst K_minus γ m) ^ (1 / m) ≤ v z`
throughout $[0, 1]$ for every continuous peeled Volterra solution strictly positive on $(0, 1]$. -/
theorem IsPeeledVolterraSolOn.ge_const_of_pos {K : ℝ → ℝ → ℝ} {m γ K_minus K_plus : ℝ} {v : ℝ → ℝ}
    (hv : IsPeeledVolterraSolOn K m γ 1 v) (hm : 0 < m) (hγ : 0 ≤ γ)
    (hKm : 0 < K_minus) (hKmp : K_minus ≤ K_plus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_lo : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hv_pos : ∀ z ∈ Ioc 0 1, 0 < v z) :
    ∀ z ∈ Icc 0 1, (powerVolterraBetaConst K_minus γ m) ^ (1 / m) ≤ v z :=
  fun z hz ↦ (hv.bounds_of_pos hm hγ hKm hKmp hK_cont hK_lo hK_hi hv_pos z hz).1

end PeeledLowerBound

/-! ### 4. Second-Order Convergence Analysis -/

section SecondOrderConvergence

private lemma log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ (1 / δ) * x ^ δ := by
  have h1 : δ * Real.log x ≤ x ^ δ := by
    rw [← Real.log_rpow hx δ]; linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)]
  calc Real.log x = (1 / δ) * (δ * Real.log x) := by field_simp [hδ.ne']
    _ ≤ (1 / δ) * x ^ δ := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma gridStep_sq_eq_rpow {N : ℕ} (hN : 0 < N) : (gridStep N) ^ 2 = (N : ℝ) ^ (-2 : ℝ) := by
  rw [gridStep_def, one_div, inv_pow, ← Real.rpow_natCast (N : ℝ) 2,
    Real.rpow_neg (Nat.cast_pos.mpr hN).le]; norm_cast

private lemma tendsto_gridStep_sq_mul_harmonicGronwallFactor {μ : ℝ} (hμ0 : 0 < μ) (hμ3 : μ < 3) :
    Tendsto (fun N : ℕ ↦ (gridStep N) ^ 2 * harmonicGronwallFactor μ N) atTop (𝓝 0) := by
  have hsq : Tendsto (fun N : ℕ ↦ (gridStep N) ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [gridStep_def, sq, mul_zero] using hinv.mul hinv
  rcases lt_trichotomy μ 1 with hμ1 | rfl | hμ1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hsq.const_mul (1 / (1 - μ)))
      (Eventually.of_forall fun N ↦ by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp [harmonicGronwallFactor_zero]
        · exact mul_nonneg (sq_nonneg _) (harmonicGronwallFactor_pos hμ0 hN).le)
      (Eventually.of_forall fun N ↦ by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · rw [harmonicGronwallFactor_zero, mul_zero]
          exact mul_nonneg (div_nonneg zero_le_one (sub_pos.mpr hμ1).le) (sq_nonneg _)
        · rw [mul_comm (1 / (1 - μ))]
          exact mul_le_mul_of_nonneg_left (harmonicGronwallFactor_le_of_lt_one hμ0 hμ1 N)
            (sq_nonneg _))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop
        (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_natCast_atTop_atTop).const_mul 3)
      (eventually_atTop.mpr ⟨1, fun N hN ↦
        mul_nonneg (sq_nonneg _) (harmonicGronwallFactor_pos zero_lt_one hN).le⟩)
      (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlog : Real.log (N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      simpa using log_le_rpow_div hN_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hN) (by norm_num)
    have hF : harmonicGronwallFactor 1 N ≤ 3 * (N : ℝ) ^ (1 / 2 : ℝ) :=
      (harmonicGronwallFactor_le_log_add_one hN).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left hF (sq_nonneg _)).trans_eq (by
      rw [gridStep_sq_eq_rpow hN, show (3 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) =
        3 * ((N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) by
          rw [← Real.rpow_add hN_pos]; norm_num]; ring)
  · obtain ⟨C_F, _, hCF⟩ := exists_const_mul_rpow_ge_harmonicGronwallFactor hμ1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop
        (sub_pos.mpr hμ3)).comp tendsto_natCast_atTop_atTop).const_mul C_F)
      (eventually_atTop.mpr ⟨1, fun N hN ↦
        mul_nonneg (sq_nonneg _) (harmonicGronwallFactor_pos hμ0 hN).le⟩)
      (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact (mul_le_mul_of_nonneg_left (hCF N hN) (sq_nonneg _)).trans_eq (by
      rw [gridStep_sq_eq_rpow hN, show C_F * (N : ℝ) ^ (-(3 - μ)) =
        C_F * ((N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ (μ - 1)) by
          rw [← Real.rpow_add hN_pos, show -2 + (μ - 1) = -(3 - μ) by ring]]; ring)

private lemma gridStep_rpow_le {N : ℕ} (hN : 1 ≤ N) {r p : ℝ} (hrp : r ≤ p) :
    (gridStep N) ^ p ≤ (gridStep N) ^ r := by
  have hh1 : gridStep N ≤ 1 := by
    rw [gridStep_def]; exact div_le_one_of_le₀ (Nat.one_le_cast.mpr hN) (by positivity)
  exact Real.rpow_le_rpow_of_exponent_ge (gridStep_pos hN) hh1 hrp

private lemma theorem2_step_n {K : ℝ → ℝ → ℝ} {v v' v'' : ℝ → ℝ}
    {m γ K_minus K_plus V_minus M₂ C_δ : ℝ} {N n : ℕ} {v₁ : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus) (hKmp : K_minus ≤ K_plus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_lo : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hv : IsPeeledVolterraSolOn K m γ 1 v) (hv_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt v' (v'' s) s) (hv''_le : ∀ s ∈ Ioo 0 1, |v'' s| ≤ M₂)
    (hVm_pos : 0 < V_minus) (hVm_lt : V_minus < powerVolterraBetaConst K_minus γ m)
    (hN : 1 ≤ N) (hn2 : 2 ≤ n) (hnN : n ≤ N) (hCδ_pos : 0 < C_δ)
    (hCδ_ge : K_plus * M₂ * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m) / ((m + 1) * V_minus) ≤
      C_δ)
    (hv_ge : ∀ z ∈ Icc 0 1, (powerVolterraBetaConst K_minus γ m) ^ (1 / m) ≤ v z)
    (hgap1 : K_plus * M₂ * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m) * (gridStep N) ^ 2 ≤
      ((powerVolterraBetaConst K_minus γ m) ^ ((m + 1) / m) - V_minus ^ ((m + 1) / m)) / 2)
    (hgap2 : 4 * K_plus * (C_δ * (gridStep N) ^ 2 *
        harmonicGronwallFactor (4 * K_plus / ((m + 1) * V_minus)) N) ≤
      ((powerVolterraBetaConst K_minus γ m) ^ ((m + 1) / m) - V_minus ^ ((m + 1) / m)) / 2)
    (ih : ∀ i < n,
      |v (gridNode N i) -
          explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ i| ≤
        C_δ * (gridStep N) ^ 2 * harmonicGronwallFactor (4 * K_plus / ((m + 1) * V_minus)) i) :
    V_minus ^ (1 / m) ≤ explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n ∧
      |v (gridNode N n) -
          explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
        C_δ * (gridStep N) ^ 2 * harmonicGronwallFactor (4 * K_plus / ((m + 1) * V_minus)) n := by
  let μ := 4 * K_plus / ((m + 1) * V_minus)
  let C₂ := K_plus * M₂ * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m)
  let w := secondOrderWeight K m γ N
  let v_num := explicitVolterraSeq m γ w N (v 0) v₁
  let h := gridStep N; let z_n := gridNode N n; let p_exp := (m + 1) * ((γ + 1) / m)
  let S_num := z_n ^ (-p_exp) * ∑ i ∈ Finset.range n, w n i h * v_num i
  have hKp : 0 < K_plus := hKm.trans_le hKmp
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hK_nn : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s := fun z hz s hs ↦
    (mul_nonneg hKm.le (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)).trans (hK_lo z hz s hs)
  have hzn_pos : 0 < z_n := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hN)
  have hzn_mem : z_n ∈ Icc 0 1 := ⟨gridNode_nonneg N n, gridNode_le_one hnN⟩
  have hzn_cancel : z_n ^ (-p_exp) * z_n ^ p_exp = 1 := by
    rw [← Real.rpow_add hzn_pos, neg_add_cancel, Real.rpow_zero]
  have htrunc := secondOrder_truncation_le (K := K) (v := v) (v' := v') (v'' := v'') hm hγ hN
    hn2 hnN hK_cont hK_nn hK_hi hv.continuousOn hv_deriv hv'_deriv hv''_le
  change |(z_n) ^ (-p_exp) * ((∫ s in (0 : ℝ)..z_n, K z_n s * s ^ ((γ + 1) / m) * v s) -
    ∑ i ∈ Finset.range n, w n i h * v (gridNode N i))| ≤ C₂ * h ^ 2 at htrunc
  have hsum_ico : ∑ i ∈ Finset.range n, w n i h * (v (gridNode N i) - v_num i) =
      ∑ i ∈ Finset.Ico 1 n, w n i h * (v (gridNode N i) - v_num i) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
    simp [v_num, gridNode_zero, explicitVolterraSeq_zero]
  have herr_sum_le :
      |z_n ^ (-p_exp) * ∑ i ∈ Finset.range n, w n i h * (v (gridNode N i) - v_num i)| ≤
        4 * K_plus / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, |v (gridNode N i) - v_num i| := by
    rw [hsum_ico, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hzn_pos _)]
    have hterm : ∑ i ∈ Finset.Ico 1 n, |w n i h * (v (gridNode N i) - v_num i)| ≤
        ∑ i ∈ Finset.Ico 1 n, (4 * K_plus / (n : ℝ) * z_n ^ p_exp) *
          |v (gridNode N i) - v_num i| := Finset.sum_le_sum fun i hi ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_secondOrderWeight_le hm hγ hN hn2 hnN
        (Finset.mem_Ico.mp hi).2 hK_cont hK_nn hK_hi) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hterm)
      (Real.rpow_nonneg hzn_pos.le _)).trans_eq ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (z_n ^ (-p_exp)), mul_assoc _ (z_n ^ p_exp),
      mul_comm (z_n ^ p_exp), hzn_cancel, mul_one]
  have hdiff_S : v z_n ^ (m + 1) - S_num = z_n ^ (-p_exp) *
        ((∫ s in (0 : ℝ)..z_n, K z_n s * s ^ ((γ + 1) / m) * v s) -
          ∑ i ∈ Finset.range n, w n i h * v (gridNode N i)) +
      z_n ^ (-p_exp) * ∑ i ∈ Finset.range n, w n i h * (v (gridNode N i) - v_num i) := by
    rw [hv.integral_eq ⟨hzn_pos, hzn_mem.2⟩]
    dsimp only [S_num, p_exp]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
  have hico_le : 4 * K_plus / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, |v (gridNode N i) - v_num i| ≤
      4 * K_plus * (C_δ * h ^ 2 * harmonicGronwallFactor μ N) := by
    have hsum_F : ∑ i ∈ Finset.Ico 1 n, |v (gridNode N i) - v_num i| ≤
        ∑ i ∈ Finset.Ico 1 n, C_δ * h ^ 2 * harmonicGronwallFactor μ N :=
      Finset.sum_le_sum fun i hi ↦ (ih i (Finset.mem_Ico.mp hi).2).trans
        (mul_le_mul_of_nonneg_left (harmonicGronwallFactor_mono hμ_pos (Finset.mem_Ico.mp hi).1
          ((Finset.mem_Ico.mp hi).2.le.trans hnN)) (mul_nonneg hCδ_pos.le (sq_nonneg _)))
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hcard : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    refine (mul_le_mul_of_nonneg_left hsum_F (by positivity)).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    calc 4 * K_plus / (n : ℝ) * (((n - 1 : ℕ) : ℝ) * (C_δ * h ^ 2 * harmonicGronwallFactor μ N))
        ≤ 4 * K_plus / (n : ℝ) * ((n : ℝ) * (C_δ * h ^ 2 * harmonicGronwallFactor μ N)) := by
          gcongr; exact mul_nonneg (mul_nonneg hCδ_pos.le (sq_nonneg _))
            (harmonicGronwallFactor_pos hμ_pos hN).le
      _ = 4 * K_plus * (C_δ * h ^ 2 * harmonicGronwallFactor μ N) := by field_simp [hn_pos.ne']
  have hS_ge : V_minus ^ ((m + 1) / m) ≤ S_num := by
    have hCm_pos := powerVolterraBetaConst_pos hKm hγ hm
    have hv_pow_lo : (powerVolterraBetaConst K_minus γ m) ^ ((m + 1) / m) ≤ v z_n ^ (m + 1) := by
      have hbase := Real.rpow_le_rpow (Real.rpow_nonneg hCm_pos.le _) (hv_ge z_n hzn_mem)
        (by positivity : 0 ≤ m + 1)
      rwa [← Real.rpow_mul hCm_pos.le, show 1 / m * (m + 1) = (m + 1) / m by ring] at hbase
    have hdiff_le : |v z_n ^ (m + 1) - S_num| ≤
        (powerVolterraBetaConst K_minus γ m) ^ ((m + 1) / m) - V_minus ^ ((m + 1) / m) :=
      (congrArg abs hdiff_S).trans_le ((abs_add_le _ _).trans
        ((add_le_add htrunc (herr_sum_le.trans hico_le)).trans (by linarith [hgap1, hgap2])))
    linarith [(abs_le.mp hdiff_le).2]
  have hS_nn : 0 ≤ S_num := (Real.rpow_pos_of_pos hVm_pos _).le.trans hS_ge
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hvnum_eq : v_num (k + 2) = S_num ^ (1 / (m + 1)) := by
    change explicitVolterraSeq m γ w N (v 0) v₁ (k + 2) = S_num ^ (1 / (m + 1))
    rw [explicitVolterraSeq_succ_succ, explicitSchemeNext_def]
    change (max 0 S_num) ^ (1 / (m + 1)) = S_num ^ (1 / (m + 1)); rw [max_eq_right hS_nn]
  have hvnum_ge : V_minus ^ (1 / m) ≤ v_num (k + 2) := by
    rw [hvnum_eq]
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hVm_pos.le _) hS_ge
      (by positivity : 0 ≤ 1 / (m + 1))
    rwa [← Real.rpow_mul hVm_pos.le, show (m + 1) / m * (1 / (m + 1)) = 1 / m by
      field_simp [hm.ne', (by linarith : m + 1 ≠ 0)]] at hr
  have hv_zn_ge : V_minus ^ (1 / m) ≤ v z_n :=
    (Real.rpow_le_rpow hVm_pos.le hVm_lt.le (by positivity)).trans (hv_ge z_n hzn_mem)
  have hmul_abs : (m + 1) * V_minus * |v z_n - v_num (k + 2)| ≤ 4 * K_plus / ((k + 2 : ℕ) : ℝ) *
      ∑ i ∈ Finset.Ico 1 (k + 2), |v (gridNode N i) - v_num i| + C₂ * h ^ 2 := by
    have hvnum_pow : v_num (k + 2) ^ (m + 1) = S_num := by
      rw [hvnum_eq, ← Real.rpow_mul hS_nn, one_div_mul_cancel (by linarith : m + 1 ≠ 0),
        Real.rpow_one]
    have hpow_diff : |v z_n ^ (m + 1) - v_num (k + 2) ^ (m + 1)| ≤ C₂ * h ^ 2 + 4 * K_plus /
        ((k + 2 : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 1 (k + 2), |v (gridNode N i) - v_num i| := by
      rw [hvnum_pow, hdiff_S]; exact (abs_add_le _ _).trans (add_le_add htrunc herr_sum_le)
    linarith [rpow_sub_rpow_ge_mul_abs hm hVm_pos hv_zn_ge hvnum_ge, hpow_diff]
  have herr_rec : |v z_n - v_num (k + 2)| ≤ μ / ((k + 2 : ℕ) : ℝ) *
      ∑ i ∈ Finset.Ico 1 (k + 2), |v (gridNode N i) - v_num i| + C_δ * h ^ 2 := by
    have hdiv := (le_div_iff₀' (by positivity : 0 < (m + 1) * V_minus)).mpr hmul_abs
    rw [add_div] at hdiv
    exact hdiv.trans (add_le_add (le_of_eq (by dsimp [μ]; ring))
      (by rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hCδ_ge (sq_nonneg _)))
  refine ⟨hvnum_ge, herr_rec.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i hi ↦ ih i (Finset.mem_Ico.mp hi).2)
    (div_nonneg hμ_pos.le (Nat.cast_nonneg _))) le_rfl).trans_eq ?_)⟩
  rw [← Finset.mul_sum, harmonicGronwallFactor_rec hμ_pos (by omega : 1 ≤ k + 2)]; ring

section Theorem2

variable {K : ℝ → ℝ → ℝ} {v v' v'' : ℝ → ℝ} {m γ K_minus K_plus V_minus M₂ : ℝ}
  (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus) (hKmp : K_minus ≤ K_plus)
  (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
  (hK_lo : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
  (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
  (hv : IsPeeledVolterraSolOn K m γ 1 v) (hv_pos : ∀ z ∈ Ioc 0 1, 0 < v z)
  (hv_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt v (v' s) s)
  (hv'_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt v' (v'' s) s) (hv''_le : ∀ s ∈ Ioo 0 1, |v'' s| ≤ M₂)
  (hVm_pos : 0 < V_minus) (hVm_lt : V_minus < powerVolterraBetaConst K_minus γ m)

include hm hγ hKm hKmp hK_cont hK_lo hK_hi hv hv_pos hv_deriv hv'_deriv hv''_le hVm_pos hVm_lt

/-- **Simultaneous lower bound and harmonic Grönwall error bound** for the repaired second-order
quadrature scheme: for every $0 < V_- < C_-$ with $\mu_m := \frac{4 K_+}{(m + 1) V_-} < 3$, there
exist $C_\delta > 0$ and $N_0 \ge 1$ such that for all $N \ge N_0$, every initial pair $(v(0), v_1)$
with $v_1$ solving `IsInitialStepOne` yields $v_n \ge V_-^{1/m}$ and
$|v(z_n) - v_n| \le C_\delta h^2 F_{\mu_m}(n)$ for all $n \le N$. -/
theorem theorem2_secondOrder_gronwall_bound
    (hμ_lt : 4 * K_plus / ((m + 1) * V_minus) < 3) :
    ∃ C_δ > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁ →
        ∀ n ≤ N,
          V_minus ^ (1 / m) ≤
            explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n ∧
          |v (gridNode N n) -
            explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
            C_δ * (gridStep N) ^ 2 *
              harmonicGronwallFactor (4 * K_plus / ((m + 1) * V_minus)) n := by
  have hKp : 0 < K_plus := hKm.trans_le hKmp
  have hμ_pos : 0 < 4 * K_plus / ((m + 1) * V_minus) := by positivity
  have hstab : K_plus / 2 < (m + 1) * V_minus := by
    have h4 := (div_lt_iff₀ (by positivity : 0 < (m + 1) * V_minus)).mp hμ_lt; linarith
  let C_minus := powerVolterraBetaConst K_minus γ m
  let C₂ := K_plus * M₂ * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m)
  let C_δ := max C₂ 1 / ((m + 1) * V_minus - K_plus / 2)
  have hCδ_pos : 0 < C_δ :=
    div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (sub_pos.mpr hstab)
  have hCδ_ge : C₂ / ((m + 1) * V_minus) ≤ C_δ :=
    div_le_div₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le (le_max_left _ _)
      (sub_pos.mpr hstab) (by linarith)
  have hv_ge := hv.ge_const_of_pos hm hγ hKm hKmp hK_cont hK_lo hK_hi hv_pos
  have hCm_pos := powerVolterraBetaConst_pos hKm hγ hm
  have hgap_pos : 0 < (C_minus ^ ((m + 1) / m) - V_minus ^ ((m + 1) / m)) / 2 :=
    half_pos (sub_pos.mpr (Real.rpow_lt_rpow hVm_pos.le hVm_lt (by positivity)))
  have hlim1 : Tendsto (fun N : ℕ ↦ C₂ * (gridStep N) ^ 2) atTop (𝓝 0) := by
    have hinv := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (1 : ℝ))
    simpa only [gridStep_def, sq, mul_zero] using (hinv.mul hinv).const_mul C₂
  have hlim2 : Tendsto (fun N : ℕ ↦ 4 * K_plus * (C_δ * (gridStep N) ^ 2 *
      harmonicGronwallFactor (4 * K_plus / ((m + 1) * V_minus)) N)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using ((tendsto_gridStep_sq_mul_harmonicGronwallFactor
      hμ_pos hμ_lt).const_mul C_δ).const_mul (4 * K_plus)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim1 (Iic_mem_nhds hgap_pos))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlim2 (Iic_mem_nhds hgap_pos))
  refine ⟨C_δ, hCδ_pos, max (max N₁ N₂) 1, le_max_right _ _, fun N hN v₁ hv₁ n hn ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hgap1 := hN₁ N (((le_max_left _ _).trans (le_max_left _ _)).trans hN)
  have hgap2 := hN₂ N (((le_max_right _ _).trans (le_max_left _ _)).trans hN)
  have hv0_ge := hv_ge 0 ⟨le_rfl, zero_le_one⟩
  have hv0_pos : 0 < v 0 := (Real.rpow_pos_of_pos hCm_pos _).trans_le hv0_ge
  have hv0_m : V_minus ≤ v 0 ^ m := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hCm_pos.le _) hv0_ge hm.le
    rw [← Real.rpow_mul hCm_pos.le, one_div_mul_cancel hm.ne', Real.rpow_one] at hp
    exact hVm_lt.le.trans hp
  have hK_nn : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s := fun z hz s hs ↦
    (mul_nonneg hKm.le (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)).trans (hK_lo z hz s hs)
  have hh0 := gridStep_pos hN1
  have hh1 : gridStep N ≤ 1 := by
    rw [gridStep_def]; exact div_le_one_of_le₀ (Nat.one_le_cast.mpr hN1) (by positivity)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [gridNode_zero, explicitVolterraSeq_zero, harmonicGronwallFactor_zero]
      exact ⟨(Real.rpow_le_rpow hVm_pos.le hVm_lt.le (by positivity)).trans hv0_ge, by simp⟩
    | 1 =>
      have hv1_ge := isInitialStepOne_ge_min hm hγ hKm hh0 hh1 hv0_pos hK_cont hK_lo hv₁ hVm_pos
        hv0_m hVm_lt.le
      have hvh_ge : V_minus ^ (1 / m) ≤ v (gridStep N) :=
        (Real.rpow_le_rpow hVm_pos.le hVm_lt.le (by positivity)).trans (hv_ge _ ⟨hh0.le, hh1⟩)
      have herr1 := isInitialStepOne_error_div_le hm hγ hh0 hh1 hK_cont hK_nn hK_hi hv
        (fun s hs ↦ hv_deriv s ⟨hs.1, hs.2.trans_le hh1⟩)
        (fun s hs ↦ hv'_deriv s ⟨hs.1, hs.2.trans_le hh1⟩)
        (fun s hs ↦ hv''_le s ⟨hs.1, hs.2.trans_le hh1⟩) hv₁ hVm_pos hvh_ge hv1_ge hstab
      simp only [sub_self, abs_zero, mul_zero, add_zero] at herr1
      refine ⟨by simpa only [explicitVolterraSeq_one] using hv1_ge, ?_⟩
      rw [gridNode_eq_mul_gridStep, Nat.cast_one, one_mul, explicitVolterraSeq_one,
        harmonicGronwallFactor_one hμ_pos, mul_one]
      refine herr1.trans ?_; rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _)
        (sub_pos.mpr hstab).le) (sq_nonneg _)
    | k + 2 =>
      exact theorem2_step_n hm hγ hKm hKmp hK_cont hK_lo hK_hi hv hv_deriv hv'_deriv hv''_le
        hVm_pos hVm_lt hN1 (by omega) hn hCδ_pos hCδ_ge hv_ge hgap1 hgap2
        fun i hi ↦ (ih i hi (hi.le.trans hn)).2

/-- Uniform $O(h^2)$ convergence in the subcritical regime $0 < \mu_m < 1$. -/
theorem theorem2_secondOrder_lt_one (hμ_lt : 4 * K_plus / ((m + 1) * V_minus) < 1) :
    ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁ → ∀ n ≤ N,
        |v (gridNode N n) - explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
          C * (gridStep N) ^ 2 := by
  have hKp : 0 < K_plus := hKm.trans_le hKmp
  have hμ_pos : 0 < 4 * K_plus / ((m + 1) * V_minus) := by positivity
  obtain ⟨C_δ, hCδ_pos, N₀, hN₀, hbd⟩ := theorem2_secondOrder_gronwall_bound hm hγ hKm hKmp
    hK_cont hK_lo hK_hi hv hv_pos hv_deriv hv'_deriv hv''_le hVm_pos hVm_lt (by linarith)
  exact ⟨C_δ / (1 - 4 * K_plus / ((m + 1) * V_minus)), div_pos hCδ_pos (sub_pos.mpr hμ_lt),
    N₀, hN₀, fun N hN v₁ hv₁ n hn ↦ (hbd N hN v₁ hv₁ n hn).2.trans ((mul_le_mul_of_nonneg_left
      (harmonicGronwallFactor_le_of_lt_one hμ_pos hμ_lt n)
      (mul_nonneg hCδ_pos.le (sq_nonneg _))).trans_eq (by ring))⟩

/-- Logarithmic $O(h^2 (\log N + 1))$ convergence in the critical regime $\mu_m = 1$. -/
theorem theorem2_secondOrder_eq_one (hμ_eq : 4 * K_plus / ((m + 1) * V_minus) = 1) :
    ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁ → ∀ n ≤ N,
        |v (gridNode N n) - explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
          C * (gridStep N) ^ 2 * (Real.log (N : ℝ) + 1) := by
  obtain ⟨C_δ, hCδ_pos, N₀, hN₀, hbd⟩ := theorem2_secondOrder_gronwall_bound hm hγ hKm hKmp
    hK_cont hK_lo hK_hi hv hv_pos hv_deriv hv'_deriv hv''_le hVm_pos hVm_lt (by linarith)
  refine ⟨C_δ, hCδ_pos, N₀, hN₀, fun N hN v₁ hv₁ n hn ↦ ?_⟩
  have hle := (hbd N hN v₁ hv₁ n hn).2; rw [hμ_eq] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCδ_pos.le (sq_nonneg _)))
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [harmonicGronwallFactor_zero]
    linarith [Real.log_nonneg (Nat.one_le_cast.mpr (hN₀.trans hN))]
  · exact (harmonicGronwallFactor_le_log_add_one hn0).trans
      (add_le_add (Real.log_le_log (Nat.cast_pos.mpr hn0) (Nat.cast_le.mpr hn)) le_rfl)

/-- Node-wise error bound $C\,z_n^{\mu_m - 1} h^{3 - \mu_m}$ in the supercritical regime
$1 < \mu_m < 3$. -/
theorem theorem2_secondOrder_gt_one_at_node
    (hμ_gt : 1 < 4 * K_plus / ((m + 1) * V_minus))
    (hμ_lt : 4 * K_plus / ((m + 1) * V_minus) < 3) :
    ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁ → ∀ n ≤ N,
        |v (gridNode N n) - explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
          C * (gridNode N n) ^ (4 * K_plus / ((m + 1) * V_minus) - 1) *
            (gridStep N) ^ (3 - 4 * K_plus / ((m + 1) * V_minus)) := by
  let μ := 4 * K_plus / ((m + 1) * V_minus)
  obtain ⟨C_δ, hCδ_pos, N₀, hN₀, hbd⟩ := theorem2_secondOrder_gronwall_bound hm hγ hKm hKmp
    hK_cont hK_lo hK_hi hv hv_pos hv_deriv hv'_deriv hv''_le hVm_pos hVm_lt hμ_lt
  obtain ⟨C_F, hCF_pos, hCF⟩ := exists_const_mul_rpow_ge_harmonicGronwallFactor hμ_gt
  refine ⟨C_δ * C_F, mul_pos hCδ_pos hCF_pos, N₀, hN₀, fun N hN v₁ hv₁ n hn ↦ ?_⟩
  have hle := (hbd N hN v₁ hv₁ n hn).2
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [gridNode_zero, explicitVolterraSeq_zero, Real.zero_rpow (sub_ne_zero.mpr hμ_gt.ne')]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hh_pos := gridStep_pos (hN₀.trans hN)
    have hpow_eq : (gridNode N n) ^ (μ - 1) * (gridStep N) ^ (3 - μ) =
        (n : ℝ) ^ (μ - 1) * (gridStep N) ^ 2 := by
      rw [gridNode_eq_mul_gridStep, Real.mul_rpow hn_pos.le hh_pos.le, mul_assoc,
        ← Real.rpow_add hh_pos, show μ - 1 + (3 - μ) = (2 : ℝ) by ring, Real.rpow_two]
    exact (hle.trans (mul_le_mul_of_nonneg_left (hCF n hn0)
      (mul_nonneg hCδ_pos.le (sq_nonneg _)))).trans_eq
      (by rw [mul_assoc (C_δ * C_F), hpow_eq]; ring)

/-- Uniform $O(h^{3 - \mu_m})$ convergence in the supercritical regime $1 < \mu_m < 3$. -/
theorem theorem2_secondOrder_gt_one
    (hμ_gt : 1 < 4 * K_plus / ((m + 1) * V_minus))
    (hμ_lt : 4 * K_plus / ((m + 1) * V_minus) < 3) :
    ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁ → ∀ n ≤ N,
        |v (gridNode N n) - explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
          C * (gridStep N) ^ (3 - 4 * K_plus / ((m + 1) * V_minus)) := by
  obtain ⟨C, hC_pos, N₀, hN₀, hbd⟩ := theorem2_secondOrder_gt_one_at_node hm hγ hKm hKmp
    hK_cont hK_lo hK_hi hv hv_pos hv_deriv hv'_deriv hv''_le hVm_pos hVm_lt hμ_gt hμ_lt
  refine ⟨C, hC_pos, N₀, hN₀, fun N hN v₁ hv₁ n hn ↦ (hbd N hN v₁ hv₁ n hn).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC_pos.le
      (Real.rpow_le_one (gridNode_nonneg N n) (gridNode_le_one hn) (sub_nonneg.mpr hμ_gt.le)))
      (Real.rpow_nonneg (gridStep_pos (hN₀.trans hN)).le _))⟩

/-- **Unified convergence theorem** for the repaired second-order quadrature scheme across the full
parameter range $0 < \mu_m < 3$: unique existence of `IsInitialStepOne`, uniform convergence of the
supremum grid error to $0$, convergence rate $O(h^r)$ for every $r < \min(2, 3 - \mu_m)$, and
exact rate $O(h^{\min(2, 3 - \mu_m)})$ whenever $\mu_m \ne 1$. -/
theorem theorem2_secondOrder_convergence (hμ_lt : 4 * K_plus / ((m + 1) * V_minus) < 3) :
    (∀ N : ℕ, 1 ≤ N → ∃! v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁) ∧
    (∀ v₁ : ℕ → ℝ, (∀ N : ℕ, 1 ≤ N → IsInitialStepOne K m γ (gridStep N) (v 0) (v₁ N)) →
      Tendsto (fun N : ℕ ↦ (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        fun n ↦ |v (gridNode N n) -
          explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) (v₁ N) n|)
        atTop (𝓝 0)) ∧
    (∀ r : ℝ, r < min 2 (3 - 4 * K_plus / ((m + 1) * V_minus)) →
      ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁ → ∀ n ≤ N,
          |v (gridNode N n) - explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
            C * (gridStep N) ^ r) ∧
    (4 * K_plus / ((m + 1) * V_minus) ≠ 1 →
      ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁ → ∀ n ≤ N,
          |v (gridNode N n) - explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
            C * (gridStep N) ^ min 2 (3 - 4 * K_plus / ((m + 1) * V_minus))) := by
  have hKp : 0 < K_plus := hKm.trans_le hKmp
  have hμ_pos : 0 < 4 * K_plus / ((m + 1) * V_minus) := by positivity
  have hv0_pos : 0 < v 0 := (Real.rpow_pos_of_pos (powerVolterraBetaConst_pos hKm hγ hm) _).trans_le
    (hv.ge_const_of_pos hm hγ hKm hKmp hK_cont hK_lo hK_hi hv_pos 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨fun N hN ↦ ?_, fun v₁ hv₁ ↦ ?_, fun r hr ↦ ?_, fun hne1 ↦ ?_⟩
  · have hh1 : gridStep N ≤ 1 := by
      rw [gridStep_def]; exact div_le_one_of_le₀ (Nat.one_le_cast.mpr hN) (by positivity)
    exact existsUnique_isInitialStepOne hm hγ hKm (gridStep_pos hN) hh1 hv0_pos hK_cont hK_lo
  · obtain ⟨C_δ, hCδ_pos, N₀, hN₀, hbd⟩ := theorem2_secondOrder_gronwall_bound hm hγ hKm hKmp
      hK_cont hK_lo hK_hi hv hv_pos hv_deriv hv'_deriv hv''_le hVm_pos hVm_lt hμ_lt
    have hlim : Tendsto (fun N : ℕ ↦ C_δ * ((gridStep N) ^ 2 *
        harmonicGronwallFactor (4 * K_plus / ((m + 1) * V_minus)) N)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_gridStep_sq_mul_harmonicGronwallFactor hμ_pos hμ_lt).const_mul C_δ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun N ↦ (abs_nonneg _).trans (Finset.le_sup' (fun n ↦
        |v (gridNode N n) -
          explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) (v₁ N) n|)
        (Finset.mem_range.mpr (Nat.succ_pos N))))
      (eventually_atTop.mpr ⟨N₀, fun N hN ↦ Finset.sup'_le _ _ fun n hn ↦ ?_⟩)
    have hN1 := hN₀.trans hN; have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hF_le : harmonicGronwallFactor (4 * K_plus / ((m + 1) * V_minus)) n ≤
        harmonicGronwallFactor (4 * K_plus / ((m + 1) * V_minus)) N := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · rw [harmonicGronwallFactor_zero]; exact (harmonicGronwallFactor_pos hμ_pos hN1).le
      · exact harmonicGronwallFactor_mono hμ_pos hn0 hnN
    exact (hbd N hN (v₁ N) (hv₁ N hN1) n hnN).2.trans
      ((mul_le_mul_of_nonneg_left hF_le (mul_nonneg hCδ_pos.le (sq_nonneg _))).trans_eq (by ring))
  · rcases lt_trichotomy (4 * K_plus / ((m + 1) * V_minus)) 1 with hlt1 | heq1 | hgt1
    · obtain ⟨C, hC_pos, N₀, hN₀, hbd⟩ := theorem2_secondOrder_lt_one hm hγ hKm hKmp
        hK_cont hK_lo hK_hi hv hv_pos hv_deriv hv'_deriv hv''_le hVm_pos hVm_lt hlt1
      refine ⟨C, hC_pos, N₀, hN₀, fun N hN v₁ hv₁ n hn ↦ (hbd N hN v₁ hv₁ n hn).trans
        (mul_le_mul_of_nonneg_left ?_ hC_pos.le)⟩
      simpa only [Real.rpow_two] using
        gridStep_rpow_le (hN₀.trans hN) (hr.trans_le (min_le_left _ _)).le
    · have hr2 : r < 2 := by rw [heq1] at hr; linarith [min_le_left (2 : ℝ) (3 - 1)]
      obtain ⟨C, hC_pos, N₀, hN₀, hbd⟩ := theorem2_secondOrder_eq_one hm hγ hKm hKmp
        hK_cont hK_lo hK_hi hv hv_pos hv_deriv hv'_deriv hv''_le hVm_pos hVm_lt heq1
      let δ := 2 - r; have hδ : 0 < δ := sub_pos.mpr hr2
      refine ⟨C * (1 / δ + 1), mul_pos hC_pos (by positivity), N₀, hN₀,
        fun N hN v₁ hv₁ n hn ↦ ?_⟩
      have hN1 := hN₀.trans hN; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hlog := log_le_rpow_div hN_pos hδ
      have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (Nat.one_le_cast.mpr hN1) hδ.le
      have hstep : (gridStep N) ^ 2 * (Real.log (N : ℝ) + 1) ≤ (1 / δ + 1) * (gridStep N) ^ r := by
        rw [gridStep_sq_eq_rpow hN1, show (gridStep N) ^ r = (N : ℝ) ^ (-r) by
          rw [gridStep_def, one_div, Real.inv_rpow hN_pos.le, Real.rpow_neg hN_pos.le]]
        calc (N : ℝ) ^ (-2 : ℝ) * (Real.log (N : ℝ) + 1)
            ≤ (N : ℝ) ^ (-2 : ℝ) * ((1 / δ + 1) * (N : ℝ) ^ δ) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hN_pos.le _)
          _ = (1 / δ + 1) * ((N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ δ) := by ring
          _ = (1 / δ + 1) * (N : ℝ) ^ (-r) := by
              rw [← Real.rpow_add hN_pos, show (-2 : ℝ) + δ = -r by dsimp [δ]; ring]
      exact (hbd N hN v₁ hv₁ n hn).trans (((mul_le_mul_of_nonneg_left hstep hC_pos.le).trans_eq
        (by ring)).trans_eq' (by ring))
    · rw [min_eq_right (by linarith)] at hr
      obtain ⟨C, hC_pos, N₀, hN₀, hbd⟩ := theorem2_secondOrder_gt_one hm hγ hKm hKmp
        hK_cont hK_lo hK_hi hv hv_pos hv_deriv hv'_deriv hv''_le hVm_pos hVm_lt hgt1 hμ_lt
      exact ⟨C, hC_pos, N₀, hN₀, fun N hN v₁ hv₁ n hn ↦ (hbd N hN v₁ hv₁ n hn).trans
        (mul_le_mul_of_nonneg_left (gridStep_rpow_le (hN₀.trans hN) hr.le) hC_pos.le)⟩
  · rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · simpa only [min_eq_left (by linarith : 2 ≤ 3 - 4 * K_plus / ((m + 1) * V_minus)),
        Real.rpow_two] using theorem2_secondOrder_lt_one hm hγ hKm hKmp hK_cont hK_lo hK_hi
          hv hv_pos hv_deriv hv'_deriv hv''_le hVm_pos hVm_lt hlt1
    · rw [min_eq_right (by linarith : 3 - 4 * K_plus / ((m + 1) * V_minus) ≤ 2)]
      exact theorem2_secondOrder_gt_one hm hγ hKm hKmp hK_cont hK_lo hK_hi hv hv_pos
        hv_deriv hv'_deriv hv''_le hVm_pos hVm_lt hgt1 hμ_lt

end Theorem2

end SecondOrderConvergence

/-! ### 5. Non-Constant C² Witnesses -/

section NonconstantWitness

private lemma witness_integral_eq {z : ℝ} (hz : 0 < z) :
    ∫ s in (0 : ℝ)..z,
        ((1 + (1 / 64 : ℝ) * z ^ 2) ^ (17 : ℕ) / (16 / 17 + (16 / (49 * 64 : ℝ)) * z ^ 2)) *
          s ^ ((0 + 1 : ℝ) / 16) * (1 + (1 / 64 : ℝ) * s ^ 2) =
      z ^ ((16 + 1 : ℝ) * ((0 + 1 : ℝ) / 16)) * (1 + (1 / 64 : ℝ) * z ^ 2) ^ (17 : ℕ) := by
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (1 / 16 : ℝ)) volume 0 z :=
    (Real.continuous_rpow_const (by norm_num)).intervalIntegrable 0 z
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ (1 / 64 : ℝ) * s ^ (33 / 16 : ℝ)) volume 0 z :=
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).intervalIntegrable 0 z
  have hcongr : ∫ s in (0 : ℝ)..z, s ^ ((0 + 1 : ℝ) / 16) * (1 + (1 / 64 : ℝ) * s ^ 2) =
      (∫ s in (0 : ℝ)..z, s ^ (1 / 16 : ℝ)) +
        (1 / 64 : ℝ) * ∫ s in (0 : ℝ)..z, s ^ (33 / 16 : ℝ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hz.le] at hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp [Real.zero_rpow (by norm_num : (33 / 16 : ℝ) ≠ 0)]
    · rw [show (0 + 1 : ℝ) / 16 = 1 / 16 by norm_num, show s ^ (33 / 16 : ℝ) =
        s ^ (1 / 16 : ℝ) * s ^ 2 by rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs0]; norm_num]
      ring
  have hint1 := integral_sub_rpow_mul_rpow_eq_beta (m := 16) (γ := 0) (by norm_num) le_rfl hz.le
  have hint2 := integral_sub_rpow_mul_rpow_eq_beta (m := 16 / 33) (γ := 0)
    (by norm_num) le_rfl hz.le
  simp only [zero_add, Real.rpow_zero, one_mul, show (1 : ℝ) / (16 / 33) = 33 / 16 by norm_num,
    ProbabilityTheory.beta_one_left (by norm_num : (0 : ℝ) < 1 / 16 + 1),
    ProbabilityTheory.beta_one_left (by norm_num : (0 : ℝ) < 33 / 16 + 1)] at hint1 hint2
  norm_num at hint1 hint2
  have hz_49 : z ^ (49 / 16 : ℝ) = z ^ (17 / 16 : ℝ) * z ^ 2 := by
    rw [← Real.rpow_natCast z 2, ← Real.rpow_add hz]; norm_num
  have hden_pos : 0 < 16 / 17 + (16 / (49 * 64 : ℝ)) * z ^ 2 := by positivity
  rw [show ∫ s in (0 : ℝ)..z,
      ((1 + (1 / 64 : ℝ) * z ^ 2) ^ (17 : ℕ) / (16 / 17 + (16 / (49 * 64 : ℝ)) * z ^ 2)) *
        s ^ ((0 + 1 : ℝ) / 16) * (1 + (1 / 64 : ℝ) * s ^ 2) =
      ((1 + (1 / 64 : ℝ) * z ^ 2) ^ (17 : ℕ) / (16 / 17 + (16 / (49 * 64 : ℝ)) * z ^ 2)) *
        ∫ s in (0 : ℝ)..z, s ^ ((0 + 1 : ℝ) / 16) * (1 + (1 / 64 : ℝ) * s ^ 2) by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring]
  rw [hcongr, hint1, hint2, hz_49, show (16 + 1 : ℝ) * ((0 + 1 : ℝ) / 16) = 17 / 16 by norm_num]
  field_simp [hden_pos.ne']

private lemma witness_kernel_and_sol
    {m γ : ℝ} {v v' v'' : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {K_minus K_plus : ℝ}
    (hm : m = 16) (hγ : γ = 0)
    (hv : v = fun z ↦ 1 + (1 / 64 : ℝ) * z ^ 2)
    (hv' : v' = fun z ↦ (1 / 32 : ℝ) * z) (hv'' : v'' = fun _ ↦ (1 / 32 : ℝ))
    (hK : K = fun z _ ↦
      (1 + (1 / 64 : ℝ) * z ^ 2) ^ (17 : ℕ) / (16 / 17 + (16 / (49 * 64 : ℝ)) * z ^ 2))
    (hKm : K_minus = 1) (hKp : K_plus = 2) :
    ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z,
      K_minus * (z - s) ^ γ ≤ K z s ∧ K z s ≤ K_plus * (z - s) ^ γ) ∧
    IsPeeledVolterraSolOn K m γ 1 v ∧
    (∀ s ∈ Ioo 0 1, HasDerivAt v (v' s) s ∧ HasDerivAt v' (v'' s) s) ∧
    powerVolterraBetaConst K_minus γ m = 16 / 17 := by
  have hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1) := by
    rw [hK]
    exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (1 + (1 / 64 : ℝ) * p.1 ^ 2) ^ (17 : ℕ)).div
      (by fun_prop) fun p ↦ by positivity).continuousOn
  have hK_bd : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 z,
      K_minus * (z - s) ^ γ ≤ K z s ∧ K z s ≤ K_plus * (z - s) ^ γ := by
    intro z hz s _
    have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
    have hden_le : 16 / 17 + (16 / (49 * 64 : ℝ)) * z ^ 2 ≤ 1 := by nlinarith
    have hnum_le : (1 + (1 / 64 : ℝ) * z ^ 2) ^ (17 : ℕ) ≤ 32 / 17 :=
      (pow_le_pow_left₀ (by positivity)
        (by linarith : 1 + (1 / 64 : ℝ) * z ^ 2 ≤ 65 / 64) 17).trans (by norm_num)
    have hden_ge : 16 / 17 ≤ 16 / 17 + (16 / (49 * 64 : ℝ)) * z ^ 2 :=
      le_add_of_nonneg_right (by positivity)
    simp only [hKm, hKp, hγ, Real.rpow_zero, mul_one, hK]
    exact ⟨(one_le_div (by positivity)).mpr (hden_le.trans (one_le_pow₀ (by nlinarith))),
      (div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge).trans (by norm_num)⟩
  have hv_sol : IsPeeledVolterraSolOn K m γ 1 v := by
    rw [hv, hK, hm, hγ]
    refine ⟨(by fun_prop : Continuous fun z : ℝ ↦ 1 + (1 / 64 : ℝ) * z ^ 2).continuousOn,
      fun z _ ↦ by positivity, fun z hz ↦ ?_⟩
    rw [witness_integral_eq hz.1, show (1 + (1 / 64 : ℝ) * z ^ 2) ^ ((16 : ℝ) + 1) =
        (1 + (1 / 64 : ℝ) * z ^ 2) ^ (17 : ℕ) by
      rw [show (16 : ℝ) + 1 = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
      ← mul_assoc, ← Real.rpow_add hz.1, neg_add_cancel, Real.rpow_zero, one_mul]
  have hv_d : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt v (v' s) s ∧ HasDerivAt v' (v'' s) s := by
    rw [hv, hv', hv'']
    exact fun s _ ↦
      ⟨(((hasDerivAt_pow 2 s).const_mul (1 / 64 : ℝ)).const_add 1).congr_deriv (by ring),
        ((hasDerivAt_id s).const_mul (1 / 32 : ℝ)).congr_deriv (by ring)⟩
  have hbeta : powerVolterraBetaConst K_minus γ m = 16 / 17 := by
    rw [powerVolterraBetaConst_def, hKm, hγ, hm]
    simp only [zero_add, one_mul,
      ProbabilityTheory.beta_one_left (by norm_num : (0 : ℝ) < 1 / 16 + 1)]
    norm_num
  exact ⟨hK_cont, hK_bd, hv_sol, hv_d, hbeta⟩

private lemma witness_convergence_for
    {m γ : ℝ} {v v' v'' : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {K_minus K_plus M₂ V_minus : ℝ}
    (hm : m = 16) (hγ : γ = 0)
    (hv : v = fun z ↦ 1 + (1 / 64 : ℝ) * z ^ 2)
    (hv' : v' = fun z ↦ (1 / 32 : ℝ) * z) (hv'' : v'' = fun _ ↦ (1 / 32 : ℝ))
    (hK : K = fun z _ ↦
      (1 + (1 / 64 : ℝ) * z ^ 2) ^ (17 : ℕ) / (16 / 17 + (16 / (49 * 64 : ℝ)) * z ^ 2))
    (hKm : K_minus = 1) (hKp : K_plus = 2) (hM₂ : M₂ = 1 / 32)
    (hVm_pos : 0 < V_minus) (hVm_lt : V_minus < 16 / 17)
    (hμ_lt : 4 * K_plus / ((m + 1) * V_minus) < 3) :
    V_minus < powerVolterraBetaConst K_minus γ m ∧
      (∀ v₁ : ℕ → ℝ,
        (∀ N : ℕ, 1 ≤ N → IsInitialStepOne K m γ (gridStep N) (v 0) (v₁ N)) →
        Tendsto (fun N : ℕ ↦
          (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
            fun n ↦ |v (gridNode N n) -
              explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) (v₁ N) n|)
          atTop (𝓝 0)) ∧
      (∀ r : ℝ, r < min 2 (3 - 4 * K_plus / ((m + 1) * V_minus)) →
        ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          ∀ v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁ → ∀ n ≤ N,
            |v (gridNode N n) -
              explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
              C * (gridStep N) ^ r) ∧
      (4 * K_plus / ((m + 1) * V_minus) ≠ 1 →
        ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          ∀ v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁ → ∀ n ≤ N,
            |v (gridNode N n) -
              explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
              C * (gridStep N) ^ min 2 (3 - 4 * K_plus / ((m + 1) * V_minus))) ∧
      (4 * K_plus / ((m + 1) * V_minus) = 1 →
        ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          ∀ v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁ → ∀ n ≤ N,
            |v (gridNode N n) -
              explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
              C * (gridStep N) ^ 2 * (Real.log (N : ℝ) + 1)) := by
  obtain ⟨hK_cont, hK_bd, hv_sol, hv_d, hbeta⟩ :=
    witness_kernel_and_sol hm hγ hv hv' hv'' hK hKm hKp
  have hm0 : 0 < m := by rw [hm]; norm_num
  have hγ0 : 0 ≤ γ := by rw [hγ]
  have hKm0 : 0 < K_minus := by rw [hKm]; norm_num
  have hKmp : K_minus ≤ K_plus := by rw [hKm, hKp]; norm_num
  have hv_pos : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < v z := by rw [hv]; intro z _; positivity
  have hv''_le : ∀ s ∈ Ioo (0 : ℝ) 1, |v'' s| ≤ M₂ := by
    rw [hv'', hM₂]; intro s _; norm_num
  have hVm_beta : V_minus < powerVolterraBetaConst K_minus γ m := by rw [hbeta]; exact hVm_lt
  have hconv := theorem2_secondOrder_convergence hm0 hγ0 hKm0 hKmp hK_cont
    (fun z hz s hs ↦ (hK_bd z hz s hs).1) (fun z hz s hs ↦ (hK_bd z hz s hs).2)
    hv_sol hv_pos (fun s hs ↦ (hv_d s hs).1) (fun s hs ↦ (hv_d s hs).2)
    hv''_le hVm_pos hVm_beta hμ_lt
  refine ⟨hVm_beta, hconv.2.1, hconv.2.2.1, hconv.2.2.2, fun hμ_eq ↦
    theorem2_secondOrder_eq_one hm0 hγ0 hKm0 hKmp hK_cont
      (fun z hz s hs ↦ (hK_bd z hz s hs).1) (fun z hz s hs ↦ (hK_bd z hz s hs).2)
      hv_sol hv_pos (fun s hs ↦ (hv_d s hs).1) (fun s hs ↦ (hv_d s hs).2)
      hv''_le hVm_pos hVm_beta hμ_eq⟩

/-- **Non-constant $C^2$ intended-domain witness** for `theorem2_secondOrder_convergence`: with
$m = 16$, $\gamma = 0$, $v(z) = 1 + z^2 / 64$ ($v(1) \ne v(0)$, $v'' \equiv 1 / 32 \ne 0$),
$K_- = 1$, and $K_+ = 2$, every hypothesis of `theorem2_secondOrder_convergence` holds for both
$V_- = 8 / 9$ (subcritical $\mu_m = 9 / 17 < 1$, exact $O(h^2)$ rate) and $V_-' = 1 / 4$
(supercritical $1 < \mu_m' = 32 / 17 < 3$, $O(h^{19/17})$ rate). -/
theorem theorem2_nonconstant_c2_witness :
    let m : ℝ := 16; let γ : ℝ := 0
    let v : ℝ → ℝ := fun z ↦ 1 + (1 / 64 : ℝ) * z ^ 2
    let v' : ℝ → ℝ := fun z ↦ (1 / 32 : ℝ) * z; let v'' : ℝ → ℝ := fun _ ↦ (1 / 32 : ℝ)
    let K : ℝ → ℝ → ℝ := fun z _ ↦
      (1 + (1 / 64 : ℝ) * z ^ 2) ^ (17 : ℕ) / (16 / 17 + (16 / (49 * 64 : ℝ)) * z ^ 2)
    let K_minus : ℝ := 1; let K_plus : ℝ := 2
    let V_minus : ℝ := 8 / 9; let V_minus' : ℝ := 1 / 4; let M₂ : ℝ := 1 / 32
    v 1 ≠ v 0 ∧ (∀ z : ℝ, v'' z ≠ 0) ∧
    (0 < m ∧ 0 ≤ γ ∧ 0 < K_minus ∧ K_minus ≤ K_plus ∧
      ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s) ∧
      (∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ) ∧
      IsPeeledVolterraSolOn K m γ 1 v ∧ (∀ z ∈ Ioc 0 1, 0 < v z) ∧
      (∀ s ∈ Ioo 0 1, HasDerivAt v (v' s) s) ∧
      (∀ s ∈ Ioo 0 1, HasDerivAt v' (v'' s) s) ∧ (∀ s ∈ Ioo 0 1, |v'' s| ≤ M₂)) ∧
    (0 < V_minus ∧ V_minus < powerVolterraBetaConst K_minus γ m ∧
      4 * K_plus / ((m + 1) * V_minus) = 9 / 17 ∧
      4 * K_plus / ((m + 1) * V_minus) < 1) ∧
    (0 < V_minus' ∧ V_minus' < powerVolterraBetaConst K_minus γ m ∧
      4 * K_plus / ((m + 1) * V_minus') = 32 / 17 ∧
      1 < 4 * K_plus / ((m + 1) * V_minus') ∧ 4 * K_plus / ((m + 1) * V_minus') < 3) ∧
    (∀ v₁ : ℕ → ℝ, (∀ N : ℕ, 1 ≤ N → IsInitialStepOne K m γ (gridStep N) (v 0) (v₁ N)) →
      Tendsto (fun N : ℕ ↦ (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        fun n ↦ |v (gridNode N n) -
          explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) (v₁ N) n|)
        atTop (𝓝 0)) ∧
    (∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁ → ∀ n ≤ N,
        |v (gridNode N n) - explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
          C * (gridStep N) ^ (2 : ℝ)) ∧
    (∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁ → ∀ n ≤ N,
        |v (gridNode N n) - explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
          C * (gridStep N) ^ (3 - 4 * K_plus / ((m + 1) * V_minus'))) := by
  intro m γ v v' v'' K K_minus K_plus V_minus V_minus' M₂
  obtain ⟨hK_cont, hK_bd, hv_sol, hv_d, _⟩ :=
    witness_kernel_and_sol rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨hVm1_lt, hconv1_tend, _, hconv1_ne, _⟩ := witness_convergence_for
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num : 0 < V_minus) (by norm_num) (by norm_num)
  obtain ⟨hVm2_lt, _, _, hconv2_ne, _⟩ := witness_convergence_for
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num : 0 < V_minus') (by norm_num) (by norm_num)
  have hmin1 : min (2 : ℝ) (3 - 4 * 2 / ((16 + 1) * V_minus)) = 2 := by norm_num
  have hmin2 : min (2 : ℝ) (3 - 4 * 2 / ((16 + 1) * V_minus')) =
      3 - 4 * K_plus / ((m + 1) * V_minus') := by norm_num
  refine ⟨by norm_num [v], fun _ ↦ by norm_num [v''],
    ⟨by norm_num, le_rfl, by norm_num, by norm_num, hK_cont,
      fun z hz s hs ↦ (hK_bd z hz s hs).1, fun z hz s hs ↦ (hK_bd z hz s hs).2, hv_sol,
      fun z _ ↦ by positivity, fun s hs ↦ (hv_d s hs).1, fun s hs ↦ (hv_d s hs).2,
      fun s _ ↦ by dsimp [v'', M₂]; norm_num⟩,
    ⟨by norm_num, hVm1_lt, by norm_num, by norm_num⟩,
    ⟨by norm_num, hVm2_lt, by norm_num, by norm_num, by norm_num⟩, hconv1_tend,
    by simpa only [hmin1] using hconv1_ne (by norm_num),
    by simpa only [hmin2] using hconv2_ne (by norm_num)⟩

/-- **Non-constant $C^2$ marginal witness** ($\mu_m = 1$) for `theorem2_secondOrder_eq_one` and
`theorem2_secondOrder_convergence`: with $m = 16$, $\gamma = 0$, $v(z) = 1 + z^2 / 64$
($v(1) \ne v(0)$, $v'' \equiv 1 / 32 \ne 0$), $K_- = 1$, $K_+ = 2$, and
$V_- = 8 / 17 < 16 / 17 = \text{powerVolterraBetaConst } 1\ 0\ 16$, we have
$\mu_m = 4 K_+ / ((m + 1) V_-) = 1$ and the critical $O(h^2 (\log N + 1))$ convergence bound. -/
theorem theorem2_nonconstant_c2_witness_eq_one :
    let m : ℝ := 16; let γ : ℝ := 0
    let v : ℝ → ℝ := fun z ↦ 1 + (1 / 64 : ℝ) * z ^ 2
    let v' : ℝ → ℝ := fun z ↦ (1 / 32 : ℝ) * z; let v'' : ℝ → ℝ := fun _ ↦ (1 / 32 : ℝ)
    let K : ℝ → ℝ → ℝ := fun z _ ↦
      (1 + (1 / 64 : ℝ) * z ^ 2) ^ (17 : ℕ) / (16 / 17 + (16 / (49 * 64 : ℝ)) * z ^ 2)
    let K_minus : ℝ := 1; let K_plus : ℝ := 2
    let V_minus : ℝ := 8 / 17; let M₂ : ℝ := 1 / 32
    v 1 ≠ v 0 ∧ (∀ z : ℝ, v'' z ≠ 0) ∧
    (0 < m ∧ 0 ≤ γ ∧ 0 < K_minus ∧ K_minus ≤ K_plus ∧
      ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s) ∧
      (∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ) ∧
      IsPeeledVolterraSolOn K m γ 1 v ∧ (∀ z ∈ Ioc 0 1, 0 < v z) ∧
      (∀ s ∈ Ioo 0 1, HasDerivAt v (v' s) s) ∧
      (∀ s ∈ Ioo 0 1, HasDerivAt v' (v'' s) s) ∧ (∀ s ∈ Ioo 0 1, |v'' s| ≤ M₂)) ∧
    (0 < V_minus ∧ V_minus < powerVolterraBetaConst K_minus γ m ∧
      4 * K_plus / ((m + 1) * V_minus) = 1) ∧
    (∀ v₁ : ℕ → ℝ, (∀ N : ℕ, 1 ≤ N → IsInitialStepOne K m γ (gridStep N) (v 0) (v₁ N)) →
      Tendsto (fun N : ℕ ↦ (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        fun n ↦ |v (gridNode N n) -
          explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) (v₁ N) n|)
        atTop (𝓝 0)) ∧
    (∀ r : ℝ, r < 2 → ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁ → ∀ n ≤ N,
        |v (gridNode N n) - explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
          C * (gridStep N) ^ r) ∧
    (∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ v₁ : ℝ, IsInitialStepOne K m γ (gridStep N) (v 0) v₁ → ∀ n ≤ N,
        |v (gridNode N n) - explicitVolterraSeq m γ (secondOrderWeight K m γ N) N (v 0) v₁ n| ≤
          C * (gridStep N) ^ 2 * (Real.log (N : ℝ) + 1)) := by
  intro m γ v v' v'' K K_minus K_plus V_minus M₂
  obtain ⟨hK_cont, hK_bd, hv_sol, hv_d, _⟩ :=
    witness_kernel_and_sol rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨hVm_lt, hconv_tend, hconv_r, _, heq1⟩ := witness_convergence_for
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num : 0 < V_minus) (by norm_num) (by norm_num)
  have hmin : min (2 : ℝ) (3 - 4 * 2 / ((16 + 1) * V_minus)) = 2 := by norm_num
  refine ⟨by norm_num [v], fun _ ↦ by norm_num [v''],
    ⟨by norm_num, le_rfl, by norm_num, by norm_num, hK_cont,
      fun z hz s hs ↦ (hK_bd z hz s hs).1, fun z hz s hs ↦ (hK_bd z hz s hs).2, hv_sol,
      fun z _ ↦ by positivity, fun s hs ↦ (hv_d s hs).1, fun s hs ↦ (hv_d s hs).2,
      fun s _ ↦ by dsimp [v'', M₂]; norm_num⟩,
    ⟨by norm_num, hVm_lt, by norm_num⟩, hconv_tend,
    fun r hr ↦ hconv_r r (hmin.symm ▸ hr), heq1 (by norm_num)⟩

end NonconstantWitness

end Papers.arxiv_2106_05138
