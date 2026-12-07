module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Fangyu Zou, Wei
   Liu, "Towards Practical Adam: Non-Convexity, Convergence Theory, and Mini-Batch
   Acceleration", arXiv:2101.05471 (v1), https://arxiv.org/abs/2101.05471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05471.PotentialRecurrence

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Stochastic Potential and Gradient-Norm Lemmas for Practical Adam (`arXiv:2101.05471v2`)

This module proves the cumulative stochastic bounds of Section 2 and Appendix A of Chen, Shen, Zou,
and Liu (`arXiv:2101.05471v2`) under standard Lean axioms:

1. Cumulative potential bound `∑ M_t` (`lem1-006`, Eq. `1-037`, `sample.tex:1468-1552`).
2. Expected normalized gradient sum bound (`lem1-007`, Eq. `1-044`, `sample.tex:1557-1638`).
3. Weighted expected normalized gradient sum bound (unnamed Appendix A lemma, `sample.tex:1642`).
4. Combined descent-potential bound (`lemma2`, `sample.tex:316-325`).
5. Expected uniform gradient norm bound (`lem1-008` / `lemma3`, `sample.tex:329-336, 1693-1748`).
-/

namespace Papers.arxiv_2101_05471

open MeasureTheory Filter Topology BigOperators
open scoped RealInnerProductSpace

noncomputable section

public section

variable {d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-! ### Private Finset and Geometric Sum Helpers -/

private theorem Icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem Ioc_succ_of_le {i n : ℕ} (hin : i ≤ n) :
    Finset.Ioc i (n + 1) = insert (n + 1) (Finset.Ioc i n) := by
  ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega

private theorem thetaProd_pos {θ : ℕ → ℝ} (hθ0 : ∀ j ≥ 1, 0 < θ j) (t i : ℕ) :
    0 < thetaProd θ t i := by
  rw [thetaProd_def]
  exact Finset.prod_pos fun j hj => hθ0 j (Nat.one_le_of_lt (Finset.mem_Ioc.mp hj).1)

private theorem betaProd_nonneg {β : ℕ → ℝ} (hβ0 : ∀ j ≥ 1, 0 ≤ β j) (t i : ℕ) :
    0 ≤ betaProd β t i := by
  rw [betaProd_def]
  exact Finset.prod_nonneg fun j hj => hβ0 j (Nat.one_le_of_lt (Finset.mem_Ioc.mp hj).1)

private theorem geom_sum_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq (ne_of_lt hr1)]
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr1)
  have h2 : 1 - r ≠ 0 := ne_of_gt hpos
  rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) hpos.le

private theorem sum_Icc_pow_sub_left_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (i T : ℕ) :
    ∑ t ∈ Finset.Icc i T, r ^ (t - i) ≤ 1 / (1 - r) := by
  by_cases hiT : i ≤ T
  · have hsum : ∑ t ∈ Finset.Icc i T, r ^ (t - i) = ∑ k ∈ Finset.range (T - i + 1), r ^ k :=
      Finset.sum_bij (fun t _ => t - i)
        (fun t ht => by rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega)
        (fun t₁ ht₁ t₂ ht₂ heq => by rw [Finset.mem_Icc] at ht₁ ht₂; omega)
        (fun k hk => by
          rw [Finset.mem_range] at hk
          exact ⟨i + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ => rfl)
    rw [hsum]; exact geom_sum_range_le hr0 hr1 (T - i + 1)
  · rw [Finset.Icc_eq_empty hiT, Finset.sum_empty]
    exact div_nonneg zero_le_one (sub_pos.mpr hr1).le

private theorem cumWeight_ge_one {θ : ℕ → ℝ} (hθ0 : ∀ t ≥ 1, 0 < θ t)
    (hθ1 : ∀ t ≥ 1, θ t < 1) (t : ℕ) : 1 ≤ cumWeight θ t := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [cumWeight_succ]
    have hinv : 1 ≤ (θ (n + 1))⁻¹ :=
      (one_le_inv₀ (hθ0 (n + 1) (Nat.succ_pos n))).mpr (hθ1 (n + 1) (Nat.succ_pos n)).le
    nlinarith

section StochasticBounds

variable {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω}
variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G ε βMax θLim C₀ θ' : ℝ}
variable {α β θ a : ℕ → ℝ} {N : ℕ} {x₁ : EuclideanSpace ℝ (Fin d)}
variable {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-! ### 1. Lemma `lem1-006`: Cumulative Potential Bound (`sample.tex:1468-1552`) -/

/-- Lemma `lem1-006`, Eq. (`1-037`) (`sample.tex:1468-1552`): cumulative potential bound. -/
theorem sum_MVal_le [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) (T : ℕ) :
    let C₁ := constC1 θ θ' N
    let γ := gammaVal βMax θ'
    let C₃ := constC3 C₀ C₁ γ (chiSeq α θ 1) L βMax (θ 1) G
    ∑ t ∈ Finset.Icc 1 T, MVal μ f L α β θ ε x₁ g t ≤
      C₃ * ∫ ω, (∑ t ∈ Finset.Icc 1 T,
        chiSeq α θ t * ‖normalizedGradSeq θ ε g t ω‖ ^ 2) ∂μ -
      (1 - βMax) / 2 * ∫ ω, (∑ t ∈ Finset.Icc 1 T,
        weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
          (gradient f (xSeq α β θ ε x₁ g t ω))) ∂μ := by
  intro C₁ γ C₃
  set C₂ := constC2 βMax C₁ γ (θ 1)
  set NVal : ℕ → ℝ := fun t =>
    L * ∫ ω, ‖deltaSeq α β θ ε g t ω‖ ^ 2 ∂μ +
      C₂ * G * chiSeq α θ t * ∫ ω, ‖normalizedGradSeq θ ε g t ω‖ ^ 2 ∂μ
  set WVal : ℕ → ℝ := fun t =>
    ∫ ω, weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω) (gradient f (xSeq α β θ ε x₁ g t ω)) ∂μ
  have hC₁_pos : 0 < C₁ := hC.constC1_pos hR.theta_pos
  have hsγ0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  have hsγ1 : Real.sqrt γ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hC.gammaVal_nonneg hC.gammaVal_lt_one
  have h1sγ : 0 < 1 - Real.sqrt γ := sub_pos.mpr hsγ1
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; rw [constC2_def]; positivity
  have hN_nn : ∀ t ≥ 1, 0 ≤ NVal t := fun t ht =>
    add_nonneg (mul_nonneg hA.lipschitz_grad.nonneg (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg hC₂_nn hA.G_nonneg) (hR.chi_pos ht).le)
        (integral_nonneg fun _ => sq_nonneg _))
  have hW_nn : ∀ t ≥ 1, 0 ≤ WVal t := fun t ht =>
    integral_weightedNormSq_nonneg (f := f) (β := β) (θ := θ) (ε := ε) (x₁ := x₁) (g := g)
      ℱ μ hR.alpha_pos ht
  have h1β_nn : 0 ≤ (1 - βMax) / 2 := by linarith [hR.betaMax_lt_one]
  have hind : ∀ t, 1 ≤ t →
      MVal μ f L α β θ ε x₁ g t ≤
        (∑ i ∈ Finset.Icc 1 t,
          (α t * betaProd β t i / (α i * Real.sqrt (thetaProd θ t i))) * NVal i) -
        (1 - βMax) / 2 * WVal t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, betaProd_self, thetaProd_self,
        Real.sqrt_one, mul_one, div_self (ne_of_gt (hR.alpha_pos 1 le_rfl)), one_mul]
      exact MVal_one_le_sharp hR hC hA
    | succ n hn ih =>
      have hrec := MVal_recurrence_le hR hC hA (by omega : 2 ≤ n + 1)
      rw [Nat.add_sub_cancel] at hrec
      have hMn : MVal μ f L α β θ ε x₁ g n ≤
          ∑ i ∈ Finset.Icc 1 n,
            (α n * betaProd β n i / (α i * Real.sqrt (thetaProd θ n i))) * NVal i := by
        linarith [mul_nonneg h1β_nn (hW_nn n hn)]
      set c := β (n + 1) * α (n + 1) / (Real.sqrt (θ (n + 1)) * α n)
      have hc_nn : 0 ≤ c :=
        div_nonneg (mul_nonneg (hR.beta_nonneg (n + 1) (Nat.succ_pos n))
          (hR.alpha_pos (n + 1) (Nat.succ_pos n)).le)
          (mul_nonneg (Real.sqrt_nonneg _) (hR.alpha_pos n hn).le)
      have hcmul : c * ∑ i ∈ Finset.Icc 1 n,
            (α n * betaProd β n i / (α i * Real.sqrt (thetaProd θ n i))) * NVal i =
          ∑ i ∈ Finset.Icc 1 n,
            (α (n + 1) * betaProd β (n + 1) i / (α i * Real.sqrt (thetaProd θ (n + 1) i))) *
              NVal i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
        have hbp : betaProd β (n + 1) i = β (n + 1) * betaProd β n i := by
          rw [betaProd_def, betaProd_def, Ioc_succ_of_le hin, Finset.prod_insert (by simp)]
        have htp : thetaProd θ (n + 1) i = θ (n + 1) * thetaProd θ n i := by
          rw [thetaProd_def, thetaProd_def, Ioc_succ_of_le hin, Finset.prod_insert (by simp)]
        rw [hbp, htp, Real.sqrt_mul (hR.theta_pos (n + 1) (Nat.succ_pos n)).le]
        dsimp only [c]
        have h1 := ne_of_gt (hR.alpha_pos n hn)
        have h2 := ne_of_gt (hR.alpha_pos i hi1)
        have h3 := ne_of_gt (Real.sqrt_pos.mpr (hR.theta_pos (n + 1) (Nat.succ_pos n)))
        have h4 := ne_of_gt (Real.sqrt_pos.mpr (thetaProd_pos hR.theta_pos n i))
        field_simp
      rw [Icc_one_succ n, Finset.sum_insert (by simp), betaProd_self, thetaProd_self,
        Real.sqrt_one, mul_one, div_self (ne_of_gt (hR.alpha_pos (n + 1) (Nat.succ_pos n))),
        one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hMn hc_nn]
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      MVal μ f L α β θ ε x₁ g t ≤
        (C₀ / Real.sqrt C₁) * ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * NVal i -
          (1 - βMax) / 2 * WVal t := by
    intro t ht
    refine le_trans (hind t (Finset.mem_Icc.mp ht).1) ?_
    have hsum_le : ∑ i ∈ Finset.Icc 1 t,
          (α t * betaProd β t i / (α i * Real.sqrt (thetaProd θ t i))) * NVal i ≤
        (C₀ / Real.sqrt C₁) * ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * NVal i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi1, hit⟩ := Finset.mem_Icc.mp hi
      have hα_le : α t / α i ≤ C₀ := (div_le_iff₀ (hR.alpha_pos i hi1)).mpr
        (alpha_le_mul_of_le hR hi1 hit)
      have hθ_ge : Real.sqrt C₁ * Real.sqrt θ' ^ (t - i) ≤ Real.sqrt (thetaProd θ t i) := by
        have hpow : Real.sqrt (θ' ^ (t - i)) = Real.sqrt θ' ^ (t - i) := by
          clear hα_le
          induction (t - i) with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, Real.sqrt_mul (pow_nonneg hC.theta'_pos.le m), ihm, pow_succ]
        rw [← hpow, ← Real.sqrt_mul hC₁_pos.le]
        exact Real.sqrt_le_sqrt (thetaProd_ge_constC1_mul_pow hR.theta_pos hC hit)
      have hsγ_eq : βMax / Real.sqrt θ' = Real.sqrt γ := by
        dsimp only [γ]
        rw [gammaVal_def, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hR.betaMax_nonneg]
      have hcoeff : α t * betaProd β t i / (α i * Real.sqrt (thetaProd θ t i)) ≤
          C₀ / Real.sqrt C₁ * Real.sqrt γ ^ (t - i) := by
        have hden_pos : 0 < Real.sqrt C₁ * Real.sqrt θ' ^ (t - i) :=
          mul_pos (Real.sqrt_pos.mpr hC₁_pos) (pow_pos (Real.sqrt_pos.mpr hC.theta'_pos) _)
        calc α t * betaProd β t i / (α i * Real.sqrt (thetaProd θ t i))
            = (α t / α i) * (betaProd β t i / Real.sqrt (thetaProd θ t i)) := by ring
          _ ≤ C₀ * (βMax ^ (t - i) / (Real.sqrt C₁ * Real.sqrt θ' ^ (t - i))) :=
              mul_le_mul hα_le
                (div_le_div₀ (pow_nonneg hR.betaMax_nonneg _)
                  (betaProd_le_pow hR.beta_nonneg hR.beta_le hit) hden_pos hθ_ge)
                (div_nonneg (betaProd_nonneg hR.beta_nonneg t i) (Real.sqrt_nonneg _)) hR.C₀_pos.le
          _ = C₀ / Real.sqrt C₁ * Real.sqrt γ ^ (t - i) := by rw [← hsγ_eq, div_pow]; ring
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff (hN_nn i hi1)
    linarith
  have hswap : ∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * NVal i =
      ∑ i ∈ Finset.Icc 1 T, (∑ t ∈ Finset.Icc i T, Real.sqrt γ ^ (t - i)) * NVal i := by
    classical
    trans ∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Icc 1 T,
        if i ≤ t then Real.sqrt γ ^ (t - i) * NVal i else 0
    · refine Finset.sum_congr rfl fun t ht => ?_
      have htT := (Finset.mem_Icc.mp ht).2; rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
        (fun _ _ => rfl)
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 := (Finset.mem_Icc.mp hi).1; rw [← Finset.sum_filter, Finset.sum_mul]
      exact Finset.sum_congr (by ext t; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
        (fun _ _ => rfl)
  have hsum_M : ∑ t ∈ Finset.Icc 1 T, MVal μ f L α β θ ε x₁ g t ≤
      (C₀ / (Real.sqrt C₁ * (1 - Real.sqrt γ))) * ∑ i ∈ Finset.Icc 1 T, NVal i -
        (1 - βMax) / 2 * ∑ t ∈ Finset.Icc 1 T, WVal t := by
    have h1 := Finset.sum_le_sum hstep
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hswap] at h1
    have h2 : ∑ i ∈ Finset.Icc 1 T, (∑ t ∈ Finset.Icc i T, Real.sqrt γ ^ (t - i)) * NVal i ≤
        (1 / (1 - Real.sqrt γ)) * ∑ i ∈ Finset.Icc 1 T, NVal i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (sum_Icc_pow_sub_left_le hsγ0 hsγ1 i T)
          (hN_nn i (Finset.mem_Icc.mp hi).1)
    have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hR.C₀_pos.le (Real.sqrt_nonneg C₁))
    have h4 : C₀ / Real.sqrt C₁ * ((1 / (1 - Real.sqrt γ)) * ∑ i ∈ Finset.Icc 1 T, NVal i) =
        C₀ / (Real.sqrt C₁ * (1 - Real.sqrt γ)) * ∑ i ∈ Finset.Icc 1 T, NVal i := by
      rw [← mul_assoc, div_mul_div_comm, mul_one]
    linarith
  have hsum_N : ∑ i ∈ Finset.Icc 1 T, NVal i ≤
      (C₀ ^ 2 * chiSeq α θ 1 * L / (C₁ * (1 - Real.sqrt γ) ^ 2) + C₂ * G) *
        ∫ ω, (∑ t ∈ Finset.Icc 1 T, chiSeq α θ t * ‖normalizedGradSeq θ ε g t ω‖ ^ 2) ∂μ := by
    dsimp only [NVal]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hΔ_int : ∑ i ∈ Finset.Icc 1 T, ∫ ω, ‖deltaSeq α β θ ε g i ω‖ ^ 2 ∂μ =
        ∫ ω, (∑ i ∈ Finset.Icc 1 T, ‖deltaSeq α β θ ε g i ω‖ ^ 2) ∂μ :=
      (integral_finsetSum _ fun i _ => integrable_norm_deltaSeq_sq hR hC hA i).symm
    have hχ_int : ∑ i ∈ Finset.Icc 1 T,
          chiSeq α θ i * ∫ ω, ‖normalizedGradSeq θ ε g i ω‖ ^ 2 ∂μ =
        ∫ ω, (∑ i ∈ Finset.Icc 1 T, chiSeq α θ i * ‖normalizedGradSeq θ ε g i ω‖ ^ 2) ∂μ := by
      simp_rw [← integral_const_mul]
      exact (integral_finsetSum _ fun i hi =>
        (integrable_norm_normalizedGradSeq_sq hR hA (Finset.mem_Icc.mp hi).1).const_mul _).symm
    have hlem5 : ∫ ω, (∑ i ∈ Finset.Icc 1 T, ‖deltaSeq α β θ ε g i ω‖ ^ 2) ∂μ ≤
        C₀ ^ 2 * chiSeq α θ 1 / (C₁ * (1 - Real.sqrt γ) ^ 2) *
          ∫ ω, (∑ i ∈ Finset.Icc 1 T, chiSeq α θ i * ‖normalizedGradSeq θ ε g i ω‖ ^ 2) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono
        (integrable_finsetSum _ fun i _ => integrable_norm_deltaSeq_sq hR hC hA i)
        ((integrable_finsetSum _ fun i hi =>
          (integrable_norm_normalizedGradSeq_sq hR hA
            (Finset.mem_Icc.mp hi).1).const_mul _).const_mul _)
        fun ω => ?_
      have h := sum_norm_adamDelta_sq_le hR hC hA.eps_pos (fun s => g s ω) T
      simp_rw [deltaSeq_def, normalizedGradSeq_eq_normalizedGrad]; exact h
    have hsum_chi : ∑ i ∈ Finset.Icc 1 T,
          C₂ * G * chiSeq α θ i * ∫ ω, ‖normalizedGradSeq θ ε g i ω‖ ^ 2 ∂μ =
        C₂ * G * ∫ ω,
          (∑ i ∈ Finset.Icc 1 T, chiSeq α θ i * ‖normalizedGradSeq θ ε g i ω‖ ^ 2) ∂μ := by
      rw [← hχ_int, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hΔ_int, hsum_chi]
    have hL_mul := mul_le_mul_of_nonneg_left hlem5 hA.lipschitz_grad.nonneg
    rw [← mul_assoc, show L * (C₀ ^ 2 * chiSeq α θ 1 / (C₁ * (1 - Real.sqrt γ) ^ 2)) =
      C₀ ^ 2 * chiSeq α θ 1 * L / (C₁ * (1 - Real.sqrt γ) ^ 2) by ring] at hL_mul
    linarith
  have hsum_W : ∑ t ∈ Finset.Icc 1 T, WVal t =
      ∫ ω, (∑ t ∈ Finset.Icc 1 T, weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
        (gradient f (xSeq α β θ ε x₁ g t ω))) ∂μ :=
    (integral_finsetSum _ fun t ht =>
      integrable_weightedNormSq_grad_etaHat hR hC hA (Finset.mem_Icc.mp ht).1).symm
  have hC3_eq : C₃ = C₀ / (Real.sqrt C₁ * (1 - Real.sqrt γ)) *
      (C₀ ^ 2 * chiSeq α θ 1 * L / (C₁ * (1 - Real.sqrt γ) ^ 2) + C₂ * G) :=
    constC3_def _ _ _ _ _ _ _ _
  have hmul : C₀ / (Real.sqrt C₁ * (1 - Real.sqrt γ)) * ∑ i ∈ Finset.Icc 1 T, NVal i ≤
      C₃ * ∫ ω, (∑ t ∈ Finset.Icc 1 T, chiSeq α θ t * ‖normalizedGradSeq θ ε g t ω‖ ^ 2) ∂μ := by
    calc C₀ / (Real.sqrt C₁ * (1 - Real.sqrt γ)) * ∑ i ∈ Finset.Icc 1 T, NVal i
        ≤ C₀ / (Real.sqrt C₁ * (1 - Real.sqrt γ)) *
            ((C₀ ^ 2 * chiSeq α θ 1 * L / (C₁ * (1 - Real.sqrt γ) ^ 2) + C₂ * G) *
              ∫ ω, (∑ t ∈ Finset.Icc 1 T,
                chiSeq α θ t * ‖normalizedGradSeq θ ε g t ω‖ ^ 2) ∂μ) :=
          mul_le_mul_of_nonneg_left hsum_N
            (div_nonneg hR.C₀_pos.le (mul_nonneg (Real.sqrt_nonneg _) h1sγ.le))
      _ = C₃ * ∫ ω, (∑ t ∈ Finset.Icc 1 T,
            chiSeq α θ t * ‖normalizedGradSeq θ ε g t ω‖ ^ 2) ∂μ := by
          rw [← mul_assoc, ← hC3_eq]
  rw [hsum_W] at hsum_M
  exact le_trans hsum_M (sub_le_sub_right hmul _)

/-! ### 2. Lemma `lem1-007`, Unnamed Lemma, and Lemma `lemma2` (`sample.tex:316-325, 1557-1688`) -/

/-- Lemma `lem1-007`, Eq. (`1-044`) (`sample.tex:1557-1638`):
`E[∑_{i=1}^t ‖√(1-θ_i) g_i / √v_i‖^2] ≤ d (log(1 + G^2/(ε d)) + ∑_{i=1}^t log(θ_i⁻¹))`. -/
theorem expected_sum_normalizedGrad_sq_le (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) (t : ℕ) :
    ∫ ω, (∑ i ∈ Finset.Icc 1 t, ‖normalizedGradSeq θ ε g i ω‖ ^ 2) ∂μ ≤
      (d : ℝ) * (Real.log (1 + G ^ 2 / (ε * d)) +
        ∑ i ∈ Finset.Icc 1 t, Real.log ((θ i)⁻¹)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set X : Ω → ℝ := fun ω =>
    1 + (ε * d)⁻¹ * ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * ‖g i ω‖ ^ 2
  have hX1 : ∀ ω, 1 ≤ X ω := fun ω => by
    dsimp only [X]
    have hnn : 0 ≤ ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * ‖g i ω‖ ^ 2 :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (stepWeight_nonneg hR.theta_pos hR.theta_lt_one (Finset.mem_Icc.mp hi).1)
          (sq_nonneg _)
    linarith [mul_nonneg (inv_nonneg.mpr (mul_pos hA.eps_pos hd_pos).le) hnn]
  have hX_int : Integrable X μ :=
    (integrable_const (1 : ℝ)).add
      ((integrable_finsetSum _ fun i hi =>
        (hA.g_sq_integrable i (Finset.mem_Icc.mp hi).1).const_mul _).const_mul _)
  have hlogX_int : Integrable (fun ω => Real.log (X ω)) μ := by
    refine hX_int.mono'
      (Real.measurable_log.comp_aemeasurable hX_int.aemeasurable).aestronglyMeasurable ?_
    filter_upwards with ω
    have hpos : 0 < X ω := lt_of_lt_of_le zero_lt_one (hX1 ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (hX1 ω))]
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hstep1 : ∫ ω, (∑ i ∈ Finset.Icc 1 t, ‖normalizedGradSeq θ ε g i ω‖ ^ 2) ∂μ ≤
      (d : ℝ) * ∫ ω, Real.log (X ω) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun i hi =>
      integrable_norm_normalizedGradSeq_sq hR hA (Finset.mem_Icc.mp hi).1)
      (hlogX_int.const_mul _) fun ω => ?_
    simp_rw [normalizedGradSeq_eq_normalizedGrad]
    exact sum_norm_normalizedGrad_sq_le_log hd hR.theta_pos hR.theta_lt_one hA.eps_pos
      (fun s => g s ω) t
  have hEX_le : ∫ ω, X ω ∂μ ≤ (1 + G ^ 2 / (ε * d)) * cumWeight θ t := by
    have hEX_eq : ∫ ω, X ω ∂μ =
        1 + (ε * d)⁻¹ * ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * ∫ ω, ‖g i ω‖ ^ 2 ∂μ := by
      dsimp only [X]
      rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun i hi =>
          (hA.g_sq_integrable i (Finset.mem_Icc.mp hi).1).const_mul _).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_finsetSum _ fun i hi =>
          (hA.g_sq_integrable i (Finset.mem_Icc.mp hi).1).const_mul _]
      congr 2; exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    have hsum_le : ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * ∫ ω, ‖g i ω‖ ^ 2 ∂μ ≤
        (cumWeight θ t - 1) * G ^ 2 := by
      calc ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * ∫ ω, ‖g i ω‖ ^ 2 ∂μ
          ≤ ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * G ^ 2 :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left (expected_norm_g_sq_le hA (Finset.mem_Icc.mp hi).1)
                (stepWeight_nonneg hR.theta_pos hR.theta_lt_one (Finset.mem_Icc.mp hi).1)
        _ = (∑ i ∈ Finset.Icc 1 t, stepWeight θ i) * G ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = (cumWeight θ t - 1) * G ^ 2 := by rw [sum_stepWeight_eq hR.theta_pos t]
    have hW_ge1 : 1 ≤ cumWeight θ t := cumWeight_ge_one hR.theta_pos hR.theta_lt_one t
    rw [hEX_eq]
    have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (mul_pos hA.eps_pos hd_pos).le)
    have h2 : 0 ≤ G ^ 2 / (ε * d) := div_nonneg (sq_nonneg _) (mul_pos hA.eps_pos hd_pos).le
    have h3 : (ε * d)⁻¹ * ((cumWeight θ t - 1) * G ^ 2) =
        G ^ 2 / (ε * d) * (cumWeight θ t - 1) := by ring
    nlinarith
  have hEX_pos : 0 < ∫ ω, X ω ∂μ := by
    have h1 : 1 ≤ ∫ ω, X ω ∂μ := by
      simpa [integral_const, probReal_univ] using
        integral_mono (integrable_const (1 : ℝ)) hX_int hX1
    linarith
  have hlog_W : Real.log (cumWeight θ t) = ∑ i ∈ Finset.Icc 1 t, Real.log ((θ i)⁻¹) := by
    rw [cumWeight_def]
    exact Real.log_prod fun i hi =>
      ne_of_gt (inv_pos.mpr (hR.theta_pos i (Finset.mem_Icc.mp hi).1))
  calc ∫ ω, (∑ i ∈ Finset.Icc 1 t, ‖normalizedGradSeq θ ε g i ω‖ ^ 2) ∂μ
      ≤ (d : ℝ) * ∫ ω, Real.log (X ω) ∂μ := hstep1
    _ ≤ (d : ℝ) * Real.log (∫ ω, X ω ∂μ) :=
        mul_le_mul_of_nonneg_left (integral_log_le_log_integral hX_int hX1) hd_pos.le
    _ ≤ (d : ℝ) * Real.log ((1 + G ^ 2 / (ε * d)) * cumWeight θ t) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hEX_pos hEX_le) hd_pos.le
    _ = (d : ℝ) * (Real.log (1 + G ^ 2 / (ε * d)) +
          ∑ i ∈ Finset.Icc 1 t, Real.log ((θ i)⁻¹)) := by
        rw [Real.log_mul
          (ne_of_gt (by linarith [div_nonneg (sq_nonneg G) (mul_pos hA.eps_pos hd_pos).le]))
          (ne_of_gt (cumWeight_pos hR.theta_pos t)), hlog_W]

/-- Unnamed lemma of Appendix A (`sample.tex:1642-1688`):
`E[∑_{t=1}^T χ_t ‖√(1-θ_t) g_t / √v_t‖^2] ≤
C₀ d [χ₁ log(1 + G^2/(ε d)) + θ₁⁻¹ ∑_{t=1}^T α_t √(1-θ_t)]`. -/
theorem expected_sum_chi_normalizedGrad_sq_le (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (∑ t ∈ Finset.Icc 1 T,
      chiSeq α θ t * ‖normalizedGradSeq θ ε g t ω‖ ^ 2) ∂μ ≤
      C₀ * (d : ℝ) * (chiSeq α θ 1 * Real.log (1 + G ^ 2 / (ε * d)) +
        (θ 1)⁻¹ * ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ha_pos : ∀ t ≥ 1, 0 < a t := fun t ht => by
    nlinarith [hR.chi_pos ht, hR.chi_le_mul_a t ht, hR.C₀_pos]
  set Eω : ℕ → ℝ := fun t => ∫ ω, ‖normalizedGradSeq θ ε g t ω‖ ^ 2 ∂μ
  set S₀ : ℝ := Real.log (1 + G ^ 2 / (ε * d))
  set S : ℕ → ℝ := fun t => S₀ + ∑ i ∈ Finset.Icc 1 t, Real.log ((θ i)⁻¹)
  have hS₀_nn : 0 ≤ S₀ := Real.log_nonneg (by
    linarith [div_nonneg (sq_nonneg G) (mul_pos hA.eps_pos hd_pos).le])
  have hstep1 : ∫ ω, (∑ t ∈ Finset.Icc 1 T,
        chiSeq α θ t * ‖normalizedGradSeq θ ε g t ω‖ ^ 2) ∂μ ≤
      C₀ * ∑ t ∈ Finset.Icc 1 T, a t * Eω t := by
    rw [integral_finsetSum _ fun t ht =>
      (integrable_norm_normalizedGradSeq_sq hR hA (Finset.mem_Icc.mp ht).1).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [integral_const_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hR.chi_le_mul_a t (Finset.mem_Icc.mp ht).1)
      (integral_nonneg fun _ => sq_nonneg _)
  have hΩ_le : ∀ t : ℕ, ∑ i ∈ Finset.Icc 1 t, Eω i ≤ (d : ℝ) * S t := fun t => by
    have hEq : ∑ i ∈ Finset.Icc 1 t, Eω i =
        ∫ ω, (∑ i ∈ Finset.Icc 1 t, ‖normalizedGradSeq θ ε g i ω‖ ^ 2) ∂μ :=
      (integral_finsetSum _ fun i hi =>
        integrable_norm_normalizedGradSeq_sq hR hA (Finset.mem_Icc.mp hi).1).symm
    rw [hEq]; exact expected_sum_normalizedGrad_sq_le hd hR hA t
  have habel_S : (∑ t ∈ Finset.Icc 1 (T - 1), (a t - a (t + 1)) * S t) + a T * S T =
      a 1 * S₀ + ∑ t ∈ Finset.Icc 1 T, a t * Real.log ((θ t)⁻¹) := by
    have htele : (∑ t ∈ Finset.Icc 1 (T - 1), (a t - a (t + 1)) * S₀) + a T * S₀ = a 1 * S₀ := by
      have h := abel_summation_by_parts a (fun i => if i = 1 then S₀ else 0) hT
      have hL : ∑ t ∈ Finset.Icc 1 T, a t * (if t = 1 then S₀ else 0) = a 1 * S₀ := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro b _ hb; simp [hb]
        · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩) h1
      have hS1 : ∀ m, 1 ≤ m → ∑ i ∈ Finset.Icc 1 m, (if i = 1 then S₀ else 0) = S₀ := fun m hm => by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro b _ hb; simp [hb]
        · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) h1
      rw [hL, hS1 T hT] at h; rw [h]
      congr 1; exact Finset.sum_congr rfl fun t ht => by rw [hS1 t (Finset.mem_Icc.mp ht).1]
    have hlog := abel_summation_by_parts a (fun i => Real.log ((θ i)⁻¹)) hT
    dsimp only [S]; simp_rw [mul_add, Finset.sum_add_distrib]; linarith
  have hsum_aE : ∑ t ∈ Finset.Icc 1 T, a t * Eω t ≤
      (d : ℝ) * (chiSeq α θ 1 * S₀ +
        (θ 1)⁻¹ * ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t)) := by
    rw [abel_summation_by_parts a Eω hT]
    have h1 : (∑ t ∈ Finset.Icc 1 (T - 1), (a t - a (t + 1)) * ∑ i ∈ Finset.Icc 1 t, Eω i) +
          a T * ∑ i ∈ Finset.Icc 1 T, Eω i ≤
        (d : ℝ) * ((∑ t ∈ Finset.Icc 1 (T - 1), (a t - a (t + 1)) * S t) + a T * S T) := by
      rw [mul_add, Finset.mul_sum (a := (d : ℝ))]
      refine add_le_add (Finset.sum_le_sum fun t ht => ?_) ?_
      · have ht1 := (Finset.mem_Icc.mp ht).1
        have hdiff : 0 ≤ a t - a (t + 1) := sub_nonneg.mpr (hR.a_antitone ht1 (Nat.le_succ t))
        calc (a t - a (t + 1)) * ∑ i ∈ Finset.Icc 1 t, Eω i
            ≤ (a t - a (t + 1)) * ((d : ℝ) * S t) := mul_le_mul_of_nonneg_left (hΩ_le t) hdiff
          _ = (d : ℝ) * ((a t - a (t + 1)) * S t) := by ring
      · calc a T * ∑ i ∈ Finset.Icc 1 T, Eω i
            ≤ a T * ((d : ℝ) * S T) := mul_le_mul_of_nonneg_left (hΩ_le T) (ha_pos T hT).le
          _ = (d : ℝ) * (a T * S T) := by ring
    rw [habel_S] at h1
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hd_pos.le)
    refine add_le_add (mul_le_mul_of_nonneg_right (hR.a_le_chi 1 le_rfl) hS₀_nn) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht1 := (Finset.mem_Icc.mp ht).1
    have hθ_pos := hR.theta_pos t ht1
    have hθ1_pos := hR.theta_pos 1 le_rfl
    have h1θ := sub_pos.mpr (hR.theta_lt_one t ht1)
    have hlog_le : Real.log ((θ t)⁻¹) ≤ (1 - θ t) / θ 1 := by
      calc Real.log ((θ t)⁻¹) ≤ (θ t)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hθ_pos)
        _ = (1 - θ t) / θ t := by have hne := ne_of_gt hθ_pos; field_simp
        _ ≤ (1 - θ t) / θ 1 := div_le_div_of_nonneg_left h1θ.le hθ1_pos (hR.theta_mono le_rfl ht1)
    have hlog_nn : 0 ≤ Real.log ((θ t)⁻¹) :=
      Real.log_nonneg ((one_le_inv₀ hθ_pos).mpr (hR.theta_lt_one t ht1).le)
    have hsq : 1 - θ t = Real.sqrt (1 - θ t) * Real.sqrt (1 - θ t) :=
      (Real.mul_self_sqrt h1θ.le).symm
    calc a t * Real.log ((θ t)⁻¹)
        ≤ chiSeq α θ t * ((1 - θ t) / θ 1) :=
          mul_le_mul (hR.a_le_chi t ht1) hlog_le hlog_nn (hR.chi_pos ht1).le
      _ = (θ 1)⁻¹ * (α t * Real.sqrt (1 - θ t)) := by
          rw [chiSeq_def]
          conv_lhs => rhs; rw [hsq]
          have hne1 := ne_of_gt (Real.sqrt_pos.mpr h1θ)
          have hne2 := ne_of_gt hθ1_pos
          field_simp
  calc _ ≤ C₀ * ∑ t ∈ Finset.Icc 1 T, a t * Eω t := hstep1
    _ ≤ C₀ * ((d : ℝ) * (chiSeq α θ 1 * S₀ +
          (θ 1)⁻¹ * ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t))) :=
        mul_le_mul_of_nonneg_left hsum_aE hR.C₀_pos.le
    _ = _ := by ring

/-- Lemma `lemma2` (`sample.tex:316-325`): combined descent-potential bound with explicit constants
`ζ₀ = C₃ C₀ d` and `ζ₁ = C₃ C₀ d χ₁ log(1 + G^2/(ε d))`. -/
theorem sum_MVal_le_main (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {T : ℕ} (hT : 1 ≤ T) :
    let C₁ := constC1 θ θ' N
    let γ := gammaVal βMax θ'
    let C₃ := constC3 C₀ C₁ γ (chiSeq α θ 1) L βMax (θ 1) G
    let ζ₀ := C₃ * C₀ * (d : ℝ)
    let ζ₁ := C₃ * C₀ * (d : ℝ) * chiSeq α θ 1 * Real.log (1 + G ^ 2 / (ε * d))
    ∑ t ∈ Finset.Icc 1 T, MVal μ f L α β θ ε x₁ g t ≤
      -((1 - βMax) / 2) * ∫ ω, (∑ t ∈ Finset.Icc 1 T,
        weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
          (gradient f (xSeq α β θ ε x₁ g t ω))) ∂μ +
      (ζ₀ / θ 1) * ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t) + ζ₁ := by
  intro C₁ γ C₃ ζ₀ ζ₁
  have h1 := sum_MVal_le hR hC hA T
  have h2 := expected_sum_chi_normalizedGrad_sq_le hd hR hA hT
  have hC₃_nn : 0 ≤ C₃ := by
    dsimp only [C₃]; rw [constC3_def, constC2_def]
    have hC₁ := hC.constC1_pos hR.theta_pos
    have h1sγ : 0 < 1 - Real.sqrt γ := by
      rw [sub_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hC.gammaVal_nonneg hC.gammaVal_lt_one
    have hL := hA.lipschitz_grad.nonneg
    have hG := hA.G_nonneg
    have hχ := (hR.chi_pos le_rfl).le
    have hC₀ := hR.C₀_pos.le
    positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hC₃_nn
  have h4 : C₃ * (C₀ * (d : ℝ) * (chiSeq α θ 1 * Real.log (1 + G ^ 2 / (ε * d)) +
      (θ 1)⁻¹ * ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t))) =
      (ζ₀ / θ 1) * ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t) + ζ₁ := by
    dsimp only [ζ₀, ζ₁]; ring
  linarith

/-! ### 3. Lemma `lem1-008` / `lemma3`: Expected Uniform Gradient Norm (`sample.tex:329-336`) -/

/-- Lemma `lem1-008` / `lemma3` (`sample.tex:329-336, 1693-1748`):
`E[‖∇f(x_τ)‖] ≤ √((C₀ √(G^2 + ε d) / (T α_T)) E[∑_{t=1}^T ‖∇f(x_t)‖_{η̂_t}^2])`. -/
theorem expectedUniformGradNorm_le (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {T : ℕ} (hT : 1 ≤ T) :
    expectedUniformGradNorm μ f α β θ ε x₁ g T ≤
      Real.sqrt (C₀ * Real.sqrt (G ^ 2 + ε * d) / ((T : ℝ) * α T) *
        ∫ ω, (∑ t ∈ Finset.Icc 1 T,
          weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
            (gradient f (xSeq α β θ ε x₁ g t ω))) ∂μ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hαT_pos : 0 < α T := hR.alpha_pos T hT
  have hstep_sq : ∀ t ∈ Finset.Icc 1 T,
      (∫ ω, ‖gradient f (xSeq α β θ ε x₁ g t ω)‖ ∂μ) ^ 2 ≤
        (C₀ * Real.sqrt (G ^ 2 + ε * d) / α T) *
          ∫ ω, weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
            (gradient f (xSeq α β θ ε x₁ g t ω)) ∂μ := by
    intro t ht
    obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
    set U : Ω → ℝ := fun ω => ‖gradient f (xSeq α β θ ε x₁ g t ω)‖
    set W : Ω → ℝ := fun ω => Real.sqrt (l1Norm (vHatSeq ℱ μ θ ε g t ω))
    have hl1_pos : ∀ ω, 0 < l1Norm (vHatSeq ℱ μ θ ε g t ω) := fun ω => by
      rw [l1Norm_def]
      exact Finset.sum_pos (fun k _ => abs_pos.mpr (ne_of_gt
        (vHatSeq_pos ℱ μ hR.theta_pos hR.theta_lt_one hA.eps_pos g ht1 ω k)))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hW_pos : ∀ ω, 0 < W ω := fun ω => Real.sqrt_pos.mpr (hl1_pos ω)
    have hU_int : Integrable U μ := integrable_norm_grad_xSeq hR hC hA ht1
    have hl1_int : Integrable (fun ω => l1Norm (vHatSeq ℱ μ θ ε g t ω)) μ :=
      integrable_l1Norm_vHatSeq hR hA ht1
    have hW_int : Integrable W μ := by
      refine ((integrable_const (1 : ℝ)).add hl1_int).mono'
        (Real.continuous_sqrt.comp_aestronglyMeasurable hl1_int.aestronglyMeasurable) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_pos (hW_pos ω), Pi.add_apply]
      nlinarith [sq_nonneg (W ω - 1), Real.sq_sqrt (hl1_pos ω).le]
    have hdom : ∀ ω, U ω ^ 2 / W ω ≤
        (α t)⁻¹ * weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
          (gradient f (xSeq α β θ ε x₁ g t ω)) := fun ω => by
      dsimp only [U, W]
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_div, weightedNormSq_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Real.norm_eq_abs, sq_abs, etaHatSeq_apply]
      have hvh_pos := vHatSeq_pos ℱ μ hR.theta_pos hR.theta_lt_one hA.eps_pos g ht1 ω k
      have hvh_le : vHatSeq ℱ μ θ ε g t ω k ≤ l1Norm (vHatSeq ℱ μ θ ε g t ω) := by
        rw [l1Norm_def]
        have hmem := Finset.single_le_sum (f := fun j : Fin d => |vHatSeq ℱ μ θ ε g t ω j|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
        rwa [abs_of_pos hvh_pos] at hmem
      have hinv_le : 1 / Real.sqrt (l1Norm (vHatSeq ℱ μ θ ε g t ω)) ≤
          1 / Real.sqrt (vHatSeq ℱ μ θ ε g t ω k) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hvh_pos) (Real.sqrt_le_sqrt hvh_le)
      have hαne := ne_of_gt (hR.alpha_pos t ht1)
      have hmul := mul_le_mul_of_nonneg_left hinv_le
        (sq_nonneg (gradient f (xSeq α β θ ε x₁ g t ω) k))
      calc (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2 /
              Real.sqrt (l1Norm (vHatSeq ℱ μ θ ε g t ω))
          = (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2 *
              (1 / Real.sqrt (l1Norm (vHatSeq ℱ μ θ ε g t ω))) := by ring
        _ ≤ (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2 *
              (1 / Real.sqrt (vHatSeq ℱ μ θ ε g t ω k)) := hmul
        _ = (α t)⁻¹ * (α t / Real.sqrt (vHatSeq ℱ μ θ ε g t ω k) *
              (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2) := by field_simp
    have hUW_int : Integrable (fun ω => U ω ^ 2 / W ω) μ := by
      refine ((integrable_weightedNormSq_grad_etaHat hR hC hA ht1).const_mul (α t)⁻¹).mono'
        ((hU_int.aemeasurable.pow_const 2).div hW_int.aemeasurable).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hW_pos ω).le)]
      exact hdom ω
    have hcs := sq_integral_le_integral_div_mul_integral (fun _ => norm_nonneg _) hW_pos
      hU_int hUW_int hW_int
    have hEW : ∫ ω, W ω ∂μ ≤ Real.sqrt (G ^ 2 + ε * d) :=
      le_trans (integral_sqrt_le_sqrt_integral hl1_int fun ω => (hl1_pos ω).le)
        (Real.sqrt_le_sqrt (expected_l1Norm_vHatSeq_le hR hA ht1))
    have hEUW : ∫ ω, U ω ^ 2 / W ω ∂μ ≤
        (α t)⁻¹ * ∫ ω, weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
          (gradient f (xSeq α β θ ε x₁ g t ω)) ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono hUW_int
        ((integrable_weightedNormSq_grad_etaHat hR hC hA ht1).const_mul _) hdom
    have hα_inv : (α t)⁻¹ ≤ C₀ / α T := by
      rw [inv_eq_one_div, div_le_div_iff₀ (hR.alpha_pos t ht1) hαT_pos, one_mul]
      exact alpha_le_mul_of_le hR ht1 htT
    have hw_nn := integral_weightedNormSq_nonneg (f := f) (β := β) (θ := θ) (ε := ε) (x₁ := x₁)
      (g := g) ℱ μ hR.alpha_pos ht1
    calc (∫ ω, U ω ∂μ) ^ 2
        ≤ (∫ ω, U ω ^ 2 / W ω ∂μ) * (∫ ω, W ω ∂μ) := hcs
      _ ≤ ((α t)⁻¹ * ∫ ω, weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
            (gradient f (xSeq α β θ ε x₁ g t ω)) ∂μ) * Real.sqrt (G ^ 2 + ε * d) :=
          mul_le_mul hEUW hEW (integral_nonneg fun ω => (hW_pos ω).le)
            (mul_nonneg (inv_nonneg.mpr (hR.alpha_pos t ht1).le) hw_nn)
      _ ≤ ((C₀ / α T) * ∫ ω, weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
            (gradient f (xSeq α β θ ε x₁ g t ω)) ∂μ) * Real.sqrt (G ^ 2 + ε * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_inv hw_nn) (Real.sqrt_nonneg _)
      _ = (C₀ * Real.sqrt (G ^ 2 + ε * d) / α T) *
            ∫ ω, weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
              (gradient f (xSeq α β θ ε x₁ g t ω)) ∂μ := by ring
  have hsum_sq : (expectedUniformGradNorm μ f α β θ ε x₁ g T) ^ 2 ≤
      C₀ * Real.sqrt (G ^ 2 + ε * d) / ((T : ℝ) * α T) *
        ∫ ω, (∑ t ∈ Finset.Icc 1 T,
          weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
            (gradient f (xSeq α β θ ε x₁ g t ω))) ∂μ := by
    rw [expectedUniformGradNorm_def, mul_pow]
    have hcs_fin := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 T) (fun _ => (1 : ℝ))
      (fun t => ∫ ω, ‖gradient f (xSeq α β θ ε x₁ g t ω)‖ ∂μ)
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one] at hcs_fin
    have hsum_le : ∑ t ∈ Finset.Icc 1 T, (∫ ω, ‖gradient f (xSeq α β θ ε x₁ g t ω)‖ ∂μ) ^ 2 ≤
        (C₀ * Real.sqrt (G ^ 2 + ε * d) / α T) *
          ∫ ω, (∑ t ∈ Finset.Icc 1 T,
            weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
              (gradient f (xSeq α β θ ε x₁ g t ω))) ∂μ := by
      rw [integral_finsetSum _ fun t ht =>
        integrable_weightedNormSq_grad_etaHat hR hC hA (Finset.mem_Icc.mp ht).1, Finset.mul_sum]
      exact Finset.sum_le_sum hstep_sq
    calc ((T : ℝ)⁻¹) ^ 2 *
          (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (xSeq α β θ ε x₁ g t ω)‖ ∂μ) ^ 2
        ≤ ((T : ℝ)⁻¹) ^ 2 *
            ((T : ℝ) * ∑ t ∈ Finset.Icc 1 T,
              (∫ ω, ‖gradient f (xSeq α β θ ε x₁ g t ω)‖ ∂μ) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_fin (sq_nonneg _)
      _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (∫ ω, ‖gradient f (xSeq α β θ ε x₁ g t ω)‖ ∂μ) ^ 2 := by
          have hTne := ne_of_gt hT_pos; field_simp
      _ ≤ (T : ℝ)⁻¹ * ((C₀ * Real.sqrt (G ^ 2 + ε * d) / α T) *
            ∫ ω, (∑ t ∈ Finset.Icc 1 T,
              weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
                (gradient f (xSeq α β θ ε x₁ g t ω))) ∂μ) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hT_pos.le)
      _ = C₀ * Real.sqrt (G ^ 2 + ε * d) / ((T : ℝ) * α T) *
            ∫ ω, (∑ t ∈ Finset.Icc 1 T,
              weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
                (gradient f (xSeq α β θ ε x₁ g t ω))) ∂μ := by
          have hTne := ne_of_gt hT_pos; have hαne := ne_of_gt hαT_pos; field_simp
  have heug_nn : 0 ≤ expectedUniformGradNorm μ f α β θ ε x₁ g T := by
    rw [expectedUniformGradNorm_def]
    exact mul_nonneg (inv_nonneg.mpr hT_pos.le)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
  have hroot := Real.sqrt_le_sqrt hsum_sq
  rwa [Real.sqrt_sq heug_nn] at hroot

end StochasticBounds

end

end

end Papers.arxiv_2101_05471
