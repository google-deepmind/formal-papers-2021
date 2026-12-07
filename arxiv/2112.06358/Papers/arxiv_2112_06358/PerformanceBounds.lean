module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Zhao, Hao Wang, Jianwei Huang,
   Xiaojun Lin, "Time-of-use Pricing for Energy Storage Investment", arXiv:2112.06358 (v3),
   https://arxiv.org/abs/2112.06358. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_06358.PlannerBenchmark
public import Papers.arxiv_2112_06358.Stage1Pricing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Cost and High-Cost Performance Bounds

Formalization under standard Lean axioms of Section VI-C (Propositions 6 and 7) and Appendix D of
Dongwei Zhao, Hao Wang, Jianwei Huang, and Xiaojun Lin, *"Time-of-use Pricing for Energy Storage
Investment"* (`arXiv:2112.06358v3`).

## Main declarations

* `zeroCostRatioBound`, `one_lt_zeroCostRatioBound`, `zeroCostRatioBound_le_two`,
  `zeroCostRatioBound_eq_two_iff`, `kappaPI`, `kappaPT`: performance ratios and worst-case
  duration bound.
* `noStorage_le_mul_flattened`, `fullShift_le_mul_flattened`,
  `kappaPI_le_zeroCostRatioBound_of_zero`, `kappaPI_scale_le`, `eventually_kappaPI_scale_le`,
  `eventually_kappaPT_scale_le_of_collinear`, `eventually_kappaPT_scale_le_of_singleton`:
  zero-storage-cost ratio upper bounds.
* `oneHotPeakDemand`, `tendsto_kappaPT_oneHotPeakDemand`: `K`-type one-hot tightness construction
  achieving `zeroCostRatioBound Hp Ho`.
* `negCorrPeakDemand`, `prop_zerocost_pt_uncorrelated_counterexample`: finite-probability
  counterexample under negative within-type peak-demand correlation.
* `highCostThreshold`, `periodSupplyCost_saving_le`, `optCapRV_user_eq_zero_of_aggType_eq_zero`,
  `prop_highcost`: high-storage-cost exactness `kappaPT = kappaPI = 1`.

## Source correspondence

* Section VI-C, Proposition 6 and Appendix D in
  `Appendix.tex`: `zeroCostRatioBound`, `kappaPI`, `kappaPT`,
  `eventually_kappaPI_scale_le`, `eventually_kappaPT_scale_le_of_collinear`,
  `tendsto_kappaPT_oneHotPeakDemand`, `prop_zerocost_pt_uncorrelated_counterexample`.
* Section VI-C, Proposition 7 in
  `Appendix.tex`: `highCostThreshold`, `prop_highcost`.

## Formalization Notes

* Proposition 6 (`\label{prop:zerocost}`, `arXiv:2112.06358v3`): Appendix D.1 establishes the
  upper bound `zeroCostRatioBound Hp Ho` unconditionally for `kappaPI` and hence for `kappaPT`
  under within-type positive collinearity or singleton types; when users inside a type have
  negatively correlated peak demands (`negCorrPeakDemand`), `kappaPT` can strictly exceed
  `zeroCostRatioBound Hp Ho` for arbitrarily small positive storage costs
  (`prop_zerocost_pt_uncorrelated_counterexample`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_06358

/-! ### 1. Performance ratios and worst-case duration bound -/

/-- Asymptotic zero-storage-cost ratio bound `min ((Hp + Ho) / Ho) ((Hp + Ho) / Hp)`. -/
noncomputable def zeroCostRatioBound (Hp Ho : ℝ) : ℝ := min ((Hp + Ho) / Ho) ((Hp + Ho) / Hp)
theorem zeroCostRatioBound_def (Hp Ho : ℝ) :
    zeroCostRatioBound Hp Ho = min ((Hp + Ho) / Ho) ((Hp + Ho) / Hp) := by rfl
@[simp, grind =] theorem zeroCostRatioBound_apply (Hp Ho : ℝ) :
    zeroCostRatioBound Hp Ho = min ((Hp + Ho) / Ho) ((Hp + Ho) / Hp) := by rfl

/-- For positive period durations `Hp, Ho > 0`, `1 < zeroCostRatioBound Hp Ho`. -/
theorem one_lt_zeroCostRatioBound {Hp Ho : ℝ} (hHp : 0 < Hp) (hHo : 0 < Ho) :
    1 < zeroCostRatioBound Hp Ho := by
  rw [zeroCostRatioBound_apply, lt_min_iff, one_lt_div hHo, one_lt_div hHp]
  exact ⟨by linarith, by linarith⟩

/-- For positive period durations `Hp, Ho > 0`, `zeroCostRatioBound Hp Ho ≤ 2`. -/
theorem zeroCostRatioBound_le_two {Hp Ho : ℝ} (hHp : 0 < Hp) (hHo : 0 < Ho) :
    zeroCostRatioBound Hp Ho ≤ 2 := by
  rw [zeroCostRatioBound_apply]; rcases le_total Hp Ho with h | h
  · exact (min_le_left _ _).trans ((div_le_iff₀ hHo).mpr (by linarith))
  · exact (min_le_right _ _).trans ((div_le_iff₀ hHp).mpr (by linarith))

/-- For positive period durations `Hp, Ho > 0`, `zeroCostRatioBound Hp Ho = 2` iff `Hp = Ho`. -/
theorem zeroCostRatioBound_eq_two_iff {Hp Ho : ℝ} (hHp : 0 < Hp) (hHo : 0 < Ho) :
    zeroCostRatioBound Hp Ho = 2 ↔ Hp = Ho := by
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ by
    subst hEq; rw [zeroCostRatioBound_apply, min_self]; have hNe := hHp.ne'; field_simp; ring⟩
  rw [zeroCostRatioBound_apply] at hEq
  linarith [(le_div_iff₀ hHo).mp (hEq ▸ (le_min_iff.mp le_rfl).1),
    (le_div_iff₀ hHp).mp (hEq ▸ (le_min_iff.mp le_rfl).2)]

/-- Performance ratio `scPI / scSO` of individual-information pricing (`PI`) to `SO`. -/
noncomputable def kappaPI {I K Ω : Type*} [Fintype I] [Fintype Ω] (α β γ Hp Ho : ℝ)
    (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) : ℝ :=
  scPI α β γ Hp Ho τ θ w Dp Do / scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do
theorem kappaPI_def {I K Ω : Type*} [Fintype I] [Fintype Ω] (α β γ Hp Ho : ℝ) (τ : I → K)
    (θ : K → ℝ) (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) : kappaPI α β γ Hp Ho τ θ w Dp Do =
      scPI α β γ Hp Ho τ θ w Dp Do / scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do := by rfl
@[simp, grind =] theorem kappaPI_apply {I K Ω : Type*} [Fintype I] [Fintype Ω] (α β γ Hp Ho : ℝ)
    (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) : kappaPI α β γ Hp Ho τ θ w Dp Do =
      scPI α β γ Hp Ho τ θ w Dp Do / scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do := by rfl

/-- Performance ratio `scPT / scSO` of type-based pricing (`PT`) to `SO`. -/
noncomputable def kappaPT {I K Ω : Type*} [Fintype I] [Fintype K] [Fintype Ω] (α β γ Hp Ho : ℝ)
    (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) : ℝ :=
  scPT α β γ Hp Ho τ θ w Dp Do / scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do
theorem kappaPT_def {I K Ω : Type*} [Fintype I] [Fintype K] [Fintype Ω] (α β γ Hp Ho : ℝ)
    (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) : kappaPT α β γ Hp Ho τ θ w Dp Do =
      scPT α β γ Hp Ho τ θ w Dp Do / scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do := by rfl
@[simp, grind =] theorem kappaPT_apply {I K Ω : Type*} [Fintype I] [Fintype K] [Fintype Ω]
    (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) :
    kappaPT α β γ Hp Ho τ θ w Dp Do =
      scPT α β γ Hp Ho τ θ w Dp Do / scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do := by rfl

/-! ### 2. Zero-storage-cost upper bound -/
section ZeroCostUpperBound
/-- Pointwise no-storage supply-cost bound relative to flattened supply cost. -/
theorem noStorage_le_mul_flattened {α β γ Hp Ho Dap Dao : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hHp : 0 < Hp) (hHo : 0 < Ho) (hDap : 0 ≤ Dap) (hDao : 0 ≤ Dao)
    (hSpread : 0 ≤ Ho * Dap - Hp * Dao) :
    periodSupplyCost α β γ Hp Dap + periodSupplyCost α β γ Ho Dao ≤ ((Hp + Ho) / Hp) *
      (α * (Hp + Ho) * ((Dap + Dao) / (Hp + Ho)) ^ 2 + β * (Dap + Dao) + γ * (Hp + Ho)) := by
  have hHpNe := hHp.ne'; have hHoNe := hHo.ne'; have hSumNe := (add_pos hHp hHo).ne'
  rw [periodSupplyCost_eq_div hHpNe, periodSupplyCost_eq_div hHoNe, ← sub_nonneg]
  convert (by positivity : 0 ≤ (α * Dao / (Hp * Ho)) * ((Ho * Dap - Hp * Dao) + Ho * Dap +
    Ho * Dao) + (Ho / Hp) * (β * (Dap + Dao) + γ * (Hp + Ho))) using 1
  field_simp; ring

/-- Pointwise full-shift supply-cost bound relative to the flattened supply cost. -/
theorem fullShift_le_mul_flattened (α : ℝ) {β γ Hp Ho Dap Dao : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hHp : 0 < Hp) (hHo : 0 < Ho) (hDap : 0 ≤ Dap) (hDao : 0 ≤ Dao) :
    periodSupplyCost α β γ Hp 0 + periodSupplyCost α β γ Ho (Dap + Dao) ≤ ((Hp + Ho) / Ho) *
      (α * (Hp + Ho) * ((Dap + Dao) / (Hp + Ho)) ^ 2 + β * (Dap + Dao) + γ * (Hp + Ho)) := by
  have hHpNe := hHp.ne'; have hHoNe := hHo.ne'; have hSumNe := (add_pos hHp hHo).ne'
  rw [periodSupplyCost_eq_div hHpNe, periodSupplyCost_eq_div hHoNe, ← sub_nonneg]
  convert (by positivity : 0 ≤ (Hp / Ho) * (β * (Dap + Dao) + γ * (Hp + Ho))) using 1
  field_simp; ring
variable {I K Ω : Type*} [Fintype I] [Fintype Ω] {α β γ Hp Ho : ℝ}
/-- Zero-cost social optimum `scSO` is strictly positive under positive-probability demand. -/
theorem scSO_zero_pos_of_pos_demand {w : Ω → ℝ} {Dp Do : I → Ω → ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hHp : 0 < Hp) (hHo : 0 < Ho) (hw : Optimization.IsProbWeights w)
    (hDp : ∀ i ω, 0 ≤ Dp i ω) (hDo : ∀ i ω, 0 ≤ Do i ω)
    (hPos : ∃ ω, 0 < w ω ∧ 0 < (∑ i, Dp i ω) + ∑ i, Do i ω) :
    0 < scSO α β γ Hp Ho (fun _ ↦ 0) w Dp Do := by
  obtain ⟨cStar, hcStar, _, hEq⟩ :=
    exists_isMinOn_soObjective β γ Do hα hHp hHo hw (fun _ ↦ le_rfl) hDp
  rw [hEq, soObjective_apply, show (∑ i : I, (0 : ℝ) * cStar i) = 0 by simp, zero_add]
  rcases hPos with ⟨ω₀, hw₀, hDem₀⟩
  have hSumPos : 0 < ∑ ω, w ω * (α * (Hp + Ho) * (((∑ i, Dp i ω) + ∑ i, Do i ω) / (Hp + Ho)) ^ 2 +
      β * ((∑ i, Dp i ω) + ∑ i, Do i ω) + γ * (Hp + Ho)) := by
    refine Finset.sum_pos' (fun ω _ ↦ ?_) ⟨ω₀, Finset.mem_univ ω₀, by positivity⟩
    have hDem : 0 ≤ (∑ i, Dp i ω) + ∑ i, Do i ω :=
      add_nonneg (Finset.sum_nonneg fun i _ ↦ hDp i ω) (Finset.sum_nonneg fun i _ ↦ hDo i ω)
    have hwNonneg := hw.nonneg ω; positivity
  exact hSumPos.trans_le (Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
    (flattened_le_soPeriod2Value hα hHp hHo (mem_soFeasible.mp hcStar) (fun i ↦ hDp i ω))
    (hw.nonneg ω))

private lemma scSO_mono_theta {θ₁ θ₂ : I → ℝ} {w : Ω → ℝ} {Dp Do : I → Ω → ℝ} (hα : 0 < α)
    (hHp : 0 < Hp) (hHo : 0 < Ho) (hw : Optimization.IsProbWeights w) (hθ₁ : ∀ i, 0 ≤ θ₁ i)
    (hθLe : ∀ i, θ₁ i ≤ θ₂ i) (hDp : ∀ i ω, 0 ≤ Dp i ω) :
    scSO α β γ Hp Ho θ₁ w Dp Do ≤ scSO α β γ Hp Ho θ₂ w Dp Do := by
  obtain ⟨cStar, hcStar, _, hEq₂⟩ :=
    exists_isMinOn_soObjective β γ Do hα hHp hHo hw (fun i ↦ (hθ₁ i).trans (hθLe i)) hDp
  rw [hEq₂]; refine (scSO_le_soObjective hα hHp hHo hw hθ₁ hDp hcStar).trans ?_
  rw [soObjective_apply, soObjective_apply]
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_right (hθLe i) (mem_soFeasible.mp hcStar i)]
private lemma exists_sortedPeakVal_eq (w : Ω → ℝ) (Dp : Ω → ℝ) {x : ℝ}
    (hx : x ∈ sortedPeakFinset w Dp) : ∃ m : Fin (sortedCard w Dp), sortedPeakVal w Dp m = x := by
  let e := (sortedPeakFinset w Dp).orderIsoOfFin (sortedCard_def w Dp).symm
  exact ⟨e.symm ⟨x, hx⟩, by rw [sortedPeakVal_apply, ← Finset.coe_orderIsoOfFin_apply]
                            exact congr_arg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
private lemma scPI_le_fullShift (α β γ Hp Ho : ℝ) (τ : I → K) {θ : K → ℝ} {w : Ω → ℝ}
    (Dp Do : I → Ω → ℝ) {dMax : I → ℝ} (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 ≤ θ k)
    (hdMax : ∀ i ω, Dp i ω ≤ dMax i) : scPI α β γ Hp Ho τ θ w Dp Do ≤ (∑ i, θ (τ i) * dMax i) +
      ∑ ω, w ω * (periodSupplyCost α β γ Hp 0 +
        periodSupplyCost α β γ Ho ((∑ i, Dp i ω) + ∑ i, Do i ω)) := by
  let θU : I → ℝ := fun i ↦ θ (τ i); have h0Mem := zero_mem_allThresholdsFinset θU w Dp
  let pHi := (allThresholdsFinset θU w Dp).max' ⟨0, h0Mem⟩ + 1
  have hCap : ∀ i, optCapRV (θU i) pHi w (Dp i) = sortedPeakVal w (Dp i)
      ⟨sortedCard w (Dp i) - 1, Nat.sub_lt (sortedCard_pos hw (Dp i)) zero_lt_one⟩ := fun i ↦ by
    let last : Fin (sortedCard w (Dp i)) :=
      ⟨sortedCard w (Dp i) - 1, Nat.sub_lt (sortedCard_pos hw (Dp i)) zero_lt_one⟩
    have hLt : ∀ m, discreteThreshold (θU i) (sortedPeakProb w (Dp i)) m < pHi := fun m ↦ by
      have hMem : discreteThreshold (θU i) (sortedPeakProb w (Dp i)) m ∈
          allThresholdsFinset θU w Dp := subset_allThresholdsFinset θU w Dp i <| by
        rw [thresholdFinsetRV_apply, discreteThresholdFinset_apply]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m))
      linarith [Finset.le_max' _ _ hMem]
    have hpGt : θU i < pHi := (discreteThreshold_zero (sortedCard_pos hw (Dp i)) (θU i)
      (sum_sortedPeakProb_eq_one hw (Dp i))) ▸ hLt ⟨0, sortedCard_pos hw (Dp i)⟩
    have hs : (Finset.univ : Finset (Fin (sortedCard w (Dp i)))).Nonempty :=
      ⟨last, Finset.mem_univ _⟩
    rw [optCapRV_apply, optCapTable_apply]; simp only [not_le_of_gt hpGt, ↓reduceIte,
      Finset.filter_true_of_mem fun m _ ↦ hLt m, hs, ↓reduceDIte]
    exact congr_arg _ (le_antisymm (Finset.max'_le _ hs last fun m _ ↦
      Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt m.isLt)) (Finset.le_max' _ last (Finset.mem_univ _)))
  refine (scPI_le_userInducedSocialCost α β γ Hp Ho τ Dp Do hw hθ
    (by linarith [Finset.le_max' _ 0 h0Mem] : 0 ≤ pHi)).trans ?_
  rw [userInducedSocialCost_apply, stage1SocialCost_apply]
  have hOpEq : (∑ ω, w ω * systemSupplyCost α β γ Hp Ho (fun i ↦ Dp i ω) (fun i ↦ Do i ω)
      (fun i ↦ min (optCapRV (θU i) pHi w (Dp i)) (Dp i ω))) = ∑ ω, w ω *
        (periodSupplyCost α β γ Hp 0 +
          periodSupplyCost α β γ Ho ((∑ i, Dp i ω) + ∑ i, Do i ω)) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rcases eq_or_lt_of_le (hw.nonneg ω) with hw0 | hwPos
    · rw [← hw0, zero_mul, zero_mul]
    · congr 1; rw [systemSupplyCost_apply]
      have hMin : ∀ i, min (optCapRV (θU i) pHi w (Dp i)) (Dp i ω) = Dp i ω := fun i ↦ by
        have hMem : Dp i ω ∈ sortedPeakFinset w (Dp i) := by
          rw [sortedPeakFinset_apply]
          exact Finset.mem_image_of_mem (Dp i) (by rw [supportFinset_apply]; simp [hwPos])
        obtain ⟨m, hmEq⟩ := exists_sortedPeakVal_eq w (Dp i) hMem
        exact hCap i ▸ min_eq_right (hmEq ▸ (strictMono_sortedPeakVal w (Dp i)).monotone
          (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt m.isLt)))
      simp only [hMin, sub_self, Finset.sum_const_zero, Finset.sum_add_distrib, add_comm]
  rw [hOpEq]; linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hCap i ▸ sortedPeakVal_le w (hdMax i) _) (hθ (τ i))]
private lemma socialCost_le_mul_scSO_zero {w : Ω → ℝ} {Dp Do : I → Ω → ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hHp : 0 < Hp) (hHo : 0 < Ho) (hw : Optimization.IsProbWeights w)
    (hDp : ∀ i ω, 0 ≤ Dp i ω) (hDo : ∀ i ω, 0 ≤ Do i ω)
    (hSpread : ∀ ω, 0 ≤ Ho * (∑ i, Dp i ω) - Hp * (∑ i, Do i ω)) :
    noStorageSocialCost α β γ Hp Ho w Dp Do ≤
        ((Hp + Ho) / Hp) * scSO α β γ Hp Ho (fun _ ↦ 0) w Dp Do ∧
      (∑ ω, w ω * (periodSupplyCost α β γ Hp 0 +
          periodSupplyCost α β γ Ho ((∑ i, Dp i ω) + ∑ i, Do i ω))) ≤
        ((Hp + Ho) / Ho) * scSO α β γ Hp Ho (fun _ ↦ 0) w Dp Do := by
  have hSO := scSO_eq_flattened_of_theta_eq_zero (β := β) (γ := γ) hα hHp hHo hw (fun _ ↦ rfl)
    hDp hDo hSpread; refine ⟨?_, ?_⟩
  · rw [noStorageSocialCost_apply, hSO, Finset.mul_sum]; refine Finset.sum_le_sum fun ω _ ↦ ?_
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (noStorage_le_mul_flattened hα hβ hγ hHp
      hHo (Finset.sum_nonneg fun i _ ↦ hDp i ω) (Finset.sum_nonneg fun i _ ↦ hDo i ω) (hSpread ω))
      (hw.nonneg ω)
  · rw [hSO, Finset.mul_sum]; refine Finset.sum_le_sum fun ω _ ↦ ?_; rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (fullShift_le_mul_flattened α hβ hγ hHp hHo
      (Finset.sum_nonneg fun i _ ↦ hDp i ω) (Finset.sum_nonneg fun i _ ↦ hDo i ω)) (hw.nonneg ω)

/-- Exact zero-storage-cost bound (`∀ k, θ k = 0`): `kappaPI ≤ zeroCostRatioBound Hp Ho`. -/
theorem kappaPI_le_zeroCostRatioBound_of_zero (τ : I → K) {θ : K → ℝ} {w : Ω → ℝ}
    {Dp Do : I → Ω → ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hw : Optimization.IsProbWeights w) (hθ0 : ∀ k, θ k = 0) (hDp : ∀ i ω, 0 ≤ Dp i ω)
    (hDo : ∀ i ω, 0 ≤ Do i ω) (hSpread : ∀ ω, 0 ≤ Ho * (∑ i, Dp i ω) - Hp * (∑ i, Do i ω))
    (hPosSO : 0 < scSO α β γ Hp Ho (fun _ ↦ 0) w Dp Do) :
    kappaPI α β γ Hp Ho τ θ w Dp Do ≤ zeroCostRatioBound Hp Ho := by
  have hθNonneg : ∀ k, 0 ≤ θ k := fun k ↦ (hθ0 k).symm.le
  obtain ⟨hNoLe, hFullLe⟩ := socialCost_le_mul_scSO_zero hα hβ hγ hHp hHo hw hDp hDo hSpread
  let dMax : I → ℝ := fun i ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hw.nonempty) (Dp i)
  rw [kappaPI_apply, show (fun i : I ↦ θ (τ i)) = fun _ ↦ 0 from funext fun i ↦ hθ0 (τ i),
    zeroCostRatioBound_apply, le_min_iff]
  refine ⟨(div_le_iff₀ hPosSO).mpr ?_, (div_le_iff₀ hPosSO).mpr ?_⟩
  · refine (scPI_le_fullShift α β γ Hp Ho τ Dp Do hw hθNonneg (dMax := dMax)
      (fun i ω ↦ Finset.le_sup' (Dp i) (Finset.mem_univ ω))).trans ?_
    rwa [show (∑ i, θ (τ i) * dMax i) = 0 from
      Finset.sum_eq_zero fun i _ ↦ by rw [hθ0 (τ i), zero_mul], zero_add]
  · refine (scPI_le_userInducedSocialCost α β γ Hp Ho τ Dp Do hw hθNonneg le_rfl).trans ?_
    rwa [userInducedSocialCost_apply,
      stage1SocialCost_zero α β γ Hp Ho w Do (fun i ↦ hθNonneg (τ i)) hDp]

/-- Quantitative `ε > 0` scaling bound for `kappaPI`. -/
theorem kappaPI_scale_le {ε : ℝ} (τ : I → K) {θ : K → ℝ} {w : Ω → ℝ} {Dp Do : I → Ω → ℝ}
    {dMax : I → ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 < θ k) (hε : 0 < ε)
    (hDp : ∀ i ω, 0 ≤ Dp i ω) (hDo : ∀ i ω, 0 ≤ Do i ω) (hdMax : ∀ i ω, Dp i ω ≤ dMax i)
    (hSpread : ∀ ω, 0 ≤ Ho * (∑ i, Dp i ω) - Hp * (∑ i, Do i ω))
    (hPosSO : 0 < scSO α β γ Hp Ho (fun _ ↦ 0) w Dp Do) :
    kappaPI α β γ Hp Ho τ (fun k ↦ ε * θ k) w Dp Do ≤ zeroCostRatioBound Hp Ho +
      ε * (∑ i, θ (τ i) * dMax i) / scSO α β γ Hp Ho (fun _ ↦ 0) w Dp Do := by
  set SO₀ := scSO α β γ Hp Ho (fun _ ↦ 0) w Dp Do
  set SOε := scSO α β γ Hp Ho (fun i ↦ ε * θ (τ i)) w Dp Do
  have hθε : ∀ k, 0 ≤ ε * θ k := fun k ↦ (mul_pos hε (hθ k)).le
  have hSO₀Le : SO₀ ≤ SOε :=
    scSO_mono_theta hα hHp hHo hw (fun _ ↦ le_rfl) (fun i ↦ hθε (τ i)) hDp
  have hSOεPos : 0 < SOε := hPosSO.trans_le hSO₀Le; rcases hw.nonempty with ⟨ω₀⟩
  have hMNonneg : 0 ≤ ∑ i, θ (τ i) * dMax i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ (τ i)).le ((hDp i ω₀).trans (hdMax i ω₀))
  have hErrNonneg : 0 ≤ ε * (∑ i, θ (τ i) * dMax i) / SO₀ :=
    div_nonneg (mul_nonneg hε.le hMNonneg) hPosSO.le
  obtain ⟨hNoLe, hOpLe⟩ := socialCost_le_mul_scSO_zero hα hβ hγ hHp hHo hw hDp hDo hSpread
  rw [kappaPI_apply, zeroCostRatioBound_apply]
  rcases le_total ((Hp + Ho) / Ho) ((Hp + Ho) / Hp) with hMin | hMin
  · rw [min_eq_left hMin]; have hHi := scPI_le_fullShift α β γ Hp Ho τ Dp Do hw hθε hdMax
    rw [show (∑ i, (ε * θ (τ i)) * dMax i) = ε * ∑ i, θ (τ i) * dMax i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hHi
    have hDiv1 : scPI α β γ Hp Ho τ (fun k ↦ ε * θ k) w Dp Do / SOε ≤
        ((Hp + Ho) / Ho) + (ε * ∑ i, θ (τ i) * dMax i) / SOε := by
      rw [div_le_iff₀ hSOεPos, add_mul, div_mul_cancel₀ _ hSOεPos.ne']
      linarith [mul_le_mul_of_nonneg_left hSO₀Le (by positivity : 0 ≤ (Hp + Ho) / Ho)]
    linarith [div_le_div_of_nonneg_left (mul_nonneg hε.le hMNonneg) hPosSO hSO₀Le]
  · rw [min_eq_right hMin]
    have hLo : scPI α β γ Hp Ho τ (fun k ↦ ε * θ k) w Dp Do ≤
        noStorageSocialCost α β γ Hp Ho w Dp Do :=
      (scPI_le_userInducedSocialCost α β γ Hp Ho τ Dp Do hw hθε le_rfl).trans_eq <| by
        rw [userInducedSocialCost_apply]
        exact stage1SocialCost_zero α β γ Hp Ho w Do (fun i ↦ hθε (τ i)) hDp
    linarith [(div_le_iff₀ hSOεPos).mpr (hLo.trans (hNoLe.trans
      (mul_le_mul_of_nonneg_left hSO₀Le (by positivity : 0 ≤ (Hp + Ho) / Hp))))]

/-- Asymptotic zero-storage-cost upper bound for `kappaPI` as `ε → 0⁺`. -/
theorem eventually_kappaPI_scale_le (τ : I → K) {θ : K → ℝ} {w : Ω → ℝ} {Dp Do : I → Ω → ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 < θ k) (hDp : ∀ i ω, 0 ≤ Dp i ω)
    (hDo : ∀ i ω, 0 ≤ Do i ω) (hSpread : ∀ ω, 0 ≤ Ho * (∑ i, Dp i ω) - Hp * (∑ i, Do i ω))
    (hPosSO : 0 < scSO α β γ Hp Ho (fun _ ↦ 0) w Dp Do) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      kappaPI α β γ Hp Ho τ (fun k ↦ ε * θ k) w Dp Do ≤ zeroCostRatioBound Hp Ho + δ := by
  let dMax : I → ℝ := fun i ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hw.nonempty) (Dp i)
  have hdMax : ∀ i ω, Dp i ω ≤ dMax i := fun i ω ↦ Finset.le_sup' (Dp i) (Finset.mem_univ ω)
  rcases hw.nonempty with ⟨ω₀⟩; set C := (∑ i, θ (τ i) * dMax i) /
    scSO α β γ Hp Ho (fun _ ↦ 0) w Dp Do
  have hCNonneg : 0 ≤ C := div_nonneg (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hθ (τ i)).le ((hDp i ω₀).trans (hdMax i ω₀))) hPosSO.le
  have hDenPos : 0 < C + 1 := by linarith
  have hEvPos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  refine (hEvPos.and (nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hδ hDenPos)))).mono
    fun ε ⟨hε0, hεLt⟩ ↦ ?_
  have hBound := kappaPI_scale_le τ hα hβ hγ hHp hHo hw hθ hε0 hDp hDo hdMax hSpread hPosSO
  have hMulLt : ε * C < δ := (by nlinarith : ε * C ≤ ε * (C + 1)).trans_lt
    ((mul_lt_mul_of_pos_right hεLt hDenPos).trans_eq (div_mul_cancel₀ δ hDenPos.ne'))
  linarith [mul_div_assoc ε (∑ i, θ (τ i) * dMax i) (scSO α β γ Hp Ho (fun _ ↦ 0) w Dp Do)]

private lemma scPT_eq_scPI_of_collinear [Fintype K] (α β γ Hp Ho : ℝ) (τ : I → K) {θ : K → ℝ}
    {w : Ω → ℝ} (Dp Do : I → Ω → ℝ) {a : I → ℝ} {Z : K → Ω → ℝ}
    (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 < θ k) (ha : ∀ i, 0 ≤ a i)
    (hCol : ∀ i ω, Dp i ω = a i * Z (τ i) ω) :
    scPT α β γ Hp Ho τ θ w Dp Do = scPI α β γ Hp Ho τ θ w Dp Do := by
  classical
  have hCostEq : ∀ p, userInducedSocialCost α β γ Hp Ho τ θ w Dp Do p =
      typeStage1SocialCost α β γ Hp Ho τ θ w Dp Do p := fun p ↦ by
    let A : K → ℝ := fun k ↦ ∑ i : I, if τ i = k then a i else 0
    have hANonneg : ∀ k, 0 ≤ A k :=
      fun k ↦ Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [ha i, le_rfl]
    have hAggEq : ∀ k, aggTypeDemand τ Dp k = fun ω ↦ A k * Z k ω := fun k ↦ by
      funext ω; rw [aggTypeDemand_apply]; dsimp only [A]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hτ : τ i = k <;> simp [hτ, hCol i ω]
    have hUserCap : ∀ i, optCapRV (θ (τ i)) p w (Dp i) = a i * optCapRV (θ (τ i)) p w (Z (τ i)) :=
      fun i ↦ by rw [funext (hCol i), optCapRV_smul_nonneg _ _ w (Z (τ i)) (ha i)]
    have hTypeCap : ∀ k, optCapRV (θ k) p w (aggTypeDemand τ Dp k) =
        A k * optCapRV (θ k) p w (Z k) :=
      fun k ↦ by rw [hAggEq k, optCapRV_smul_nonneg _ _ w (Z k) (hANonneg k)]
    have hGroup : ∀ g : K → ℝ, (∑ i : I, a i * g (τ i)) = ∑ k : K, A k * g k := fun g ↦ by
      rw [show (∑ i : I, a i * g (τ i)) = ∑ k : K, ∑ i : I, if τ i = k then a i * g k else 0 by
        rw [← Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by simp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [A]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    have hShiftEq : ∀ ω, (∑ i : I, min (optCapRV (θ (τ i)) p w (Dp i)) (Dp i ω)) =
        ∑ k : K, min (optCapRV (θ k) p w (aggTypeDemand τ Dp k)) (aggTypeDemand τ Dp k ω) :=
      fun ω ↦ by
        rw [Finset.sum_congr rfl fun i _ ↦ show min (optCapRV (θ (τ i)) p w (Dp i)) (Dp i ω) =
            a i * min (optCapRV (θ (τ i)) p w (Z (τ i))) (Z (τ i) ω) by
              rw [hUserCap i, hCol i ω, ← mul_min_of_nonneg _ _ (ha i)],
          hGroup fun k ↦ min (optCapRV (θ k) p w (Z k)) (Z k ω)]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hTypeCap k, congr_fun (hAggEq k) ω, ← mul_min_of_nonneg _ _ (hANonneg k)]
    rw [userInducedSocialCost_apply, typeStage1SocialCost_apply, stage1SocialCost_apply,
      stage1SocialCost_apply, show (∑ i : I, θ (τ i) * optCapRV (θ (τ i)) p w (Dp i)) =
          ∑ k : K, θ k * optCapRV (θ k) p w (aggTypeDemand τ Dp k) by
        rw [Finset.sum_congr rfl fun i _ ↦ show θ (τ i) * optCapRV (θ (τ i)) p w (Dp i) =
            a i * (θ (τ i) * optCapRV (θ (τ i)) p w (Z (τ i))) by rw [hUserCap i]; ring,
          hGroup fun k ↦ θ k * optCapRV (θ k) p w (Z k)]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hTypeCap k]; ring]
    congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_; congr 1
    rw [systemSupplyCost_apply, systemSupplyCost_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_aggTypeDemand_eq_sum τ Dp ω, sum_aggTypeDemand_eq_sum τ Do ω, hShiftEq ω]
  have hMinUser : IsMinOn (userInducedSocialCost α β γ Hp Ho τ θ w Dp Do) (Set.Ici 0)
      (ptOptPrice α β γ Hp Ho τ θ w Dp Do) := by
    rw [funext hCostEq]; exact isMinOn_typeStage1SocialCost_ptOptPrice α β γ Hp Ho τ Dp Do hw hθ
  rw [scPT_apply, (scPI_eq_of_isMinOn α β γ Hp Ho τ θ w Dp Do
    (ptOptPrice_nonneg α β γ Hp Ho τ w Dp Do (fun k ↦ (hθ k).le)) hMinUser).symm]

/-- Zero-storage-cost asymptotic upper bound for `kappaPT` under within-type collinearity. -/
theorem eventually_kappaPT_scale_le_of_collinear [Fintype K] (τ : I → K) {θ : K → ℝ} {w : Ω → ℝ}
    {Dp Do : I → Ω → ℝ} {a : I → ℝ} {Z : K → Ω → ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hHp : 0 < Hp) (hHo : 0 < Ho) (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 < θ k)
    (ha : ∀ i, 0 ≤ a i) (hCol : ∀ i ω, Dp i ω = a i * Z (τ i) ω) (hDp : ∀ i ω, 0 ≤ Dp i ω)
    (hDo : ∀ i ω, 0 ≤ Do i ω) (hSpread : ∀ ω, 0 ≤ Ho * (∑ i, Dp i ω) - Hp * (∑ i, Do i ω))
    (hPosSO : 0 < scSO α β γ Hp Ho (fun _ ↦ 0) w Dp Do) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      kappaPT α β γ Hp Ho τ (fun k ↦ ε * θ k) w Dp Do ≤ zeroCostRatioBound Hp Ho + δ := by
  have hEvPos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  refine (hEvPos.and (eventually_kappaPI_scale_le τ hα hβ hγ hHp hHo hw hθ hDp hDo hSpread hPosSO
    hδ)).mono fun ε ⟨hε0, hPI⟩ ↦ ?_
  rwa [kappaPT_apply, scPT_eq_scPI_of_collinear α β γ Hp Ho τ Dp Do hw
    (fun k ↦ mul_pos hε0 (hθ k)) ha hCol, ← kappaPI_apply]

/-- Singleton-type zero-storage-cost asymptotic upper bound for `kappaPT` (`I = K`, `τ = id`). -/
theorem eventually_kappaPT_scale_le_of_singleton [Fintype K] {θ : K → ℝ} {w : Ω → ℝ}
    {Dp Do : K → Ω → ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 < θ k) (hDp : ∀ k ω, 0 ≤ Dp k ω)
    (hDo : ∀ k ω, 0 ≤ Do k ω) (hSpread : ∀ ω, 0 ≤ Ho * (∑ k, Dp k ω) - Hp * (∑ k, Do k ω))
    (hPosSO : 0 < scSO α β γ Hp Ho (fun _ ↦ 0) w Dp Do) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      kappaPT α β γ Hp Ho id (fun k ↦ ε * θ k) w Dp Do ≤ zeroCostRatioBound Hp Ho + δ :=
  eventually_kappaPT_scale_le_of_collinear id hα hβ hγ hHp hHo hw hθ (a := fun _ ↦ 1) (Z := Dp)
    (fun _ ↦ zero_le_one) (fun _ _ ↦ (one_mul _).symm) hDp hDo hSpread hPosSO hδ
end ZeroCostUpperBound
/-! ### 3. Tightness of the zero-storage-cost upper bound -/
/-- One-hot `K`-type peak demand profile on `Fin K × Fin K`: `d` on the diagonal, `0` off it. -/
def oneHotPeakDemand (K : ℕ) (d : ℝ) (i ω : Fin K) : ℝ := if i = ω then d else 0
theorem oneHotPeakDemand_def (K : ℕ) (d : ℝ) (i ω : Fin K) :
    oneHotPeakDemand K d i ω = if i = ω then d else 0 := by rfl
@[simp, grind =] theorem oneHotPeakDemand_apply (K : ℕ) (d : ℝ) (i ω : Fin K) :
    oneHotPeakDemand K d i ω = if i = ω then d else 0 := by rfl
private lemma optCapRV_oneHotPeakDemand_eq_zero_or_eq (K : ℕ) {d θ pDelta : ℝ} (k : Fin K) :
    optCapRV θ pDelta (Optimization.uniformWeights (Fin K)) (oneHotPeakDemand K d k) = 0 ∨
      optCapRV θ pDelta (Optimization.uniformWeights (Fin K)) (oneHotPeakDemand K d k) = d := by
  let w := Optimization.uniformWeights (Fin K); rw [optCapRV_apply, optCapTable_apply]
  by_cases hp : pDelta ≤ θ; · exact Or.inl (by simp [hp])
  simp only [hp, ↓reduceIte]
  set s := Finset.univ.filter (fun m : Fin (sortedCard w (oneHotPeakDemand K d k)) ↦
    discreteThreshold θ (sortedPeakProb w (oneHotPeakDemand K d k)) m < pDelta)
  split_ifs with hs; swap; · exact Or.inl rfl
  have hMem := sortedPeakVal_mem w (oneHotPeakDemand K d k) (s.max' hs)
  rw [sortedPeakFinset_apply, Finset.mem_image] at hMem; rcases hMem with ⟨ω, _, hEq⟩
  rw [oneHotPeakDemand_apply] at hEq; by_cases hkω : k = ω <;> simp only [hkω, ↓reduceIte] at hEq
  exacts [Or.inr hEq.symm, Or.inl hEq.symm]

/-- Tightness of `zeroCostRatioBound Hp Ho`: `kappaPT` on `oneHotPeakDemand K d` converges to
`zeroCostRatioBound Hp Ho` as `ε → 0⁺`. -/
theorem tendsto_kappaPT_oneHotPeakDemand (K : ℕ) [NeZero K] {α d Hp Ho : ℝ} {θ : Fin K → ℝ}
    (hα : 0 < α) (hd : 0 < d) (hHp : 0 < Hp) (hHo : 0 < Ho) (hθ : ∀ k, 0 < θ k) :
    Filter.Tendsto (fun ε : ℝ ↦ kappaPT α 0 0 Hp Ho id (fun k ↦ ε * θ k)
      (Optimization.uniformWeights (Fin K)) (oneHotPeakDemand K d) (fun _ _ ↦ 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (zeroCostRatioBound Hp Ho)) := by
  have _ : Nonempty (Fin K) := ⟨⟨0, NeZero.pos K⟩⟩; let w := Optimization.uniformWeights (Fin K)
  have hw : Optimization.IsProbWeights w := Optimization.isProbWeights_uniformWeights (Fin K)
  let Dp := oneHotPeakDemand K d; let Do : Fin K → Fin K → ℝ := fun _ _ ↦ 0
  have hDpNonneg : ∀ i ω, 0 ≤ Dp i ω := fun i ω ↦ by
    dsimp only [Dp]; rw [oneHotPeakDemand_apply]; split_ifs; exacts [hd.le, le_rfl]
  have hDoNonneg : ∀ i ω, 0 ≤ Do i ω := fun _ _ ↦ le_rfl
  have hDpLe : ∀ i ω, Dp i ω ≤ d := fun i ω ↦ by
    dsimp only [Dp]; rw [oneHotPeakDemand_apply]; split_ifs; exacts [le_rfl, hd.le]
  have hSumDp : ∀ ω : Fin K, (∑ i : Fin K, Dp i ω) = d :=
    fun ω ↦ by dsimp only [Dp]; simp [oneHotPeakDemand_apply]
  have hSpread : ∀ ω : Fin K, 0 ≤ Ho * (∑ i, Dp i ω) - Hp * (∑ i, Do i ω) := fun ω ↦ by
    rw [hSumDp ω]; dsimp only [Do]; simp only [Finset.sum_const_zero, mul_zero, sub_zero]
    positivity
  set SO₀ : ℝ := α * d ^ 2 / (Hp + Ho); have hSO₀Pos : 0 < SO₀ := by positivity
  have hSumHpHoNe : Hp + Ho ≠ 0 := (add_pos hHp hHo).ne'
  have hFlatEach : ∀ ω : Fin K, α * (Hp + Ho) * (((∑ i, Dp i ω) + ∑ i, Do i ω) / (Hp + Ho)) ^ 2 +
      0 * ((∑ i, Dp i ω) + ∑ i, Do i ω) + 0 * (Hp + Ho) = SO₀ := fun ω ↦ by
    rw [hSumDp ω]; dsimp only [Do, SO₀]; simp only [Finset.sum_const_zero]; field_simp; ring
  have hSOZeroEq : scSO α 0 0 Hp Ho (fun _ ↦ 0) w Dp Do = SO₀ := by
    rw [scSO_eq_flattened_of_theta_eq_zero hα hHp hHo hw (fun _ ↦ rfl) hDpNonneg hDoNonneg
      hSpread]; simp_rw [hFlatEach, ← Finset.sum_mul, hw.sum_eq_one, one_mul]
  set M : ℝ := ∑ k : Fin K, θ k * d; set vMin : ℝ := min (α * d ^ 2 / Ho) (α * d ^ 2 / Hp)
  have hvMinNonneg : 0 ≤ vMin := le_min (by positivity) (by positivity)
  have hvMinDiv : vMin / SO₀ = zeroCostRatioBound Hp Ho := by
    rw [zeroCostRatioBound_apply, ← mul_div_cancel_left₀ (min _ _) hSO₀Pos.ne',
      mul_min_of_nonneg _ _ hSO₀Pos.le]
    congr 1; dsimp only [vMin, SO₀]; have := hHo.ne'; have := hHp.ne'; congr 1 <;> field_simp
  have hBounds : ∀ {ε : ℝ}, 0 < ε →
      vMin / (SO₀ + ε * M) ≤ kappaPT α 0 0 Hp Ho id (fun k ↦ ε * θ k) w Dp Do ∧
        kappaPT α 0 0 Hp Ho id (fun k ↦ ε * θ k) w Dp Do ≤
          zeroCostRatioBound Hp Ho + ε * M / SO₀ := fun {ε} hε ↦ by
    have hθε : ∀ k, 0 < ε * θ k := fun k ↦ mul_pos hε (hθ k)
    have hSOLo : SO₀ ≤ scSO α 0 0 Hp Ho (fun k ↦ ε * θ k) w Dp Do :=
      hSOZeroEq ▸ scSO_mono_theta hα hHp hHo hw (fun _ ↦ le_rfl) (fun k ↦ (hθε k).le) hDpNonneg
    have hSOHi : scSO α 0 0 Hp Ho (fun k ↦ ε * θ k) w Dp Do ≤ SO₀ + ε * M := by
      refine (scSO_le_soObjective hα hHp hHo hw (fun k ↦ (hθε k).le) hDpNonneg
        (mem_soFeasible.mpr fun _ ↦ hd.le)).trans_eq ?_
      rw [soObjective_apply, show (∑ k : Fin K, (ε * θ k) * d) = ε * M by
        dsimp only [M]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      simp_rw [fun ω ↦ (soPeriod2Value_eq_flattened_of_dp_le hα hHp hHo (fun i ↦ hDpNonneg i ω)
        (fun i ↦ hDoNonneg i ω) (fun i ↦ hDpLe i ω) (hSpread ω)).trans (hFlatEach ω),
        ← Finset.sum_mul, hw.sum_eq_one, one_mul, add_comm]
    have hPTEqPI := scPT_eq_scPI_of_collinear α 0 0 Hp Ho id Dp Do hw hθε (a := fun _ ↦ 1)
      (Z := Dp) (fun _ ↦ zero_le_one) (fun _ _ ↦ (one_mul _).symm)
    have hPILo : vMin ≤ scPI α 0 0 Hp Ho id (fun k ↦ ε * θ k) w Dp Do := by
      obtain ⟨pStar, hpStar, hMinP⟩ :=
        exists_isMinOn_userInducedSocialCost α 0 0 Hp Ho id Dp Do hw (fun k ↦ (hθε k).le)
      rw [scPI_eq_of_isMinOn α 0 0 Hp Ho id (fun k ↦ ε * θ k) w Dp Do hpStar hMinP,
        userInducedSocialCost_apply, stage1SocialCost_apply]; dsimp only [id]
      have hcNonneg : ∀ k, 0 ≤ optCapRV (ε * θ k) pStar w (Dp k) :=
        fun k ↦ optCapRV_nonneg _ pStar hw (hDpNonneg k)
      have hScenGe : ∀ ω : Fin K, vMin ≤ systemSupplyCost α 0 0 Hp Ho (fun i ↦ Dp i ω)
          (fun i ↦ Do i ω) (fun i ↦ min (optCapRV (ε * θ i) pStar w (Dp i)) (Dp i ω)) :=
        fun ω ↦ by
          have hShiftEq : (∑ i : Fin K, min (optCapRV (ε * θ i) pStar w (Dp i)) (Dp i ω)) =
              min (optCapRV (ε * θ ω) pStar w (Dp ω)) d := by
            rw [Finset.sum_eq_single ω (fun i _ hi ↦ by
                dsimp only [Dp]; rw [oneHotPeakDemand_apply]; simp only [hi, ↓reduceIte]
                exact min_eq_right (hcNonneg i)) (fun h ↦ absurd (Finset.mem_univ ω) h)]
            dsimp only [Dp]; simp [oneHotPeakDemand_apply]
          rw [systemSupplyCost_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, hSumDp ω,
            hShiftEq]; dsimp only [Do]; simp only [Finset.sum_const_zero, zero_add]
          rw [periodSupplyCost_eq_div hHp.ne', periodSupplyCost_eq_div hHo.ne']
          rcases optCapRV_oneHotPeakDemand_eq_zero_or_eq K ω (d := d) (θ := ε * θ ω)
              (pDelta := pStar) with hc0 | hcd
          · rw [hc0, min_eq_left hd.le]; exact (min_le_right _ _).trans_eq (by ring)
          · rw [hcd, min_self]; exact (min_le_left _ _).trans_eq (by ring)
      refine le_add_of_nonneg_of_le
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hθε k).le (hcNonneg k)) ?_
      rw [show vMin = ∑ ω : Fin K, w ω * vMin by rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]]
      exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hScenGe ω) (hw.nonneg ω)
    have hSODenPos : 0 < scSO α 0 0 Hp Ho (fun k ↦ ε * θ k) w Dp Do := hSO₀Pos.trans_le hSOLo
    have hUpper := kappaPI_scale_le id hα le_rfl le_rfl hHp hHo hw hθ hε hDpNonneg hDoNonneg
      (dMax := fun _ ↦ d) hDpLe hSpread (hSOZeroEq.symm ▸ hSO₀Pos)
    rw [hSOZeroEq] at hUpper; rw [kappaPT_apply, hPTEqPI, ← kappaPI_apply]
    refine ⟨?_, hUpper⟩; rw [kappaPI_apply]; dsimp only [id]
    exact (div_le_div_of_nonneg_left hvMinNonneg hSODenPos hSOHi).trans
      (div_le_div_of_nonneg_right hPILo hSODenPos.le)
  have hTendstoLo : Filter.Tendsto (fun ε : ℝ ↦ vMin / (SO₀ + ε * M))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (zeroCostRatioBound Hp Ho)) := by
    have hCont : ContinuousAt (fun ε : ℝ ↦ vMin / (SO₀ + ε * M)) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
        (by linarith : SO₀ + (0 : ℝ) * M ≠ 0)
    have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) hCont.tendsto
    rwa [zero_mul, add_zero, hvMinDiv] at h
  have hTendstoHi : Filter.Tendsto (fun ε : ℝ ↦ zeroCostRatioBound Hp Ho + ε * M / SO₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (zeroCostRatioBound Hp Ho)) := by
    have hCont : ContinuousAt (fun ε : ℝ ↦ zeroCostRatioBound Hp Ho + ε * M / SO₀) 0 :=
      continuousAt_const.add ((continuousAt_id.mul continuousAt_const).div
        continuousAt_const hSO₀Pos.ne')
    have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) hCont.tendsto
    rwa [zero_mul, zero_div, add_zero] at h
  have hEvPos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hTendstoLo hTendstoHi
    (hEvPos.mono fun _ hε ↦ (hBounds hε).1) (hEvPos.mono fun _ hε ↦ (hBounds hε).2)

/-! ### 4. Negative-correlation counterexample for uncorrelated `PT` -/

private lemma optCapRV_eq_of_prob_gt_mul_le {Ω : Type*} [Fintype Ω] {θ pDelta d₀ : ℝ}
    {w : Ω → ℝ} {Dp : Ω → ℝ} (hw : Optimization.IsProbWeights w) (hθ : 0 ≤ θ) (hpGt : θ < pDelta)
    (hdMin : ∀ ω, d₀ ≤ Dp ω) (hMem : d₀ ∈ sortedPeakFinset w Dp)
    (hProb : (∑ ω, w ω * if d₀ < Dp ω then (1 : ℝ) else 0) * pDelta ≤ θ) :
    optCapRV θ pDelta w Dp = d₀ := by
  let hM := sortedCard_pos hw Dp
  have hd0Eq : sortedPeakVal w Dp ⟨0, hM⟩ = d₀ := by
    refine le_antisymm ?_ (le_sortedPeakVal w hdMin ⟨0, hM⟩)
    obtain ⟨u, huEq⟩ := exists_sortedPeakVal_eq w Dp hMem
    exact huEq ▸ (strictMono_sortedPeakVal w Dp).monotone (Fin.mk_le_mk.mpr (Nat.zero_le u.val))
  rw [optCapRV_apply, optCapTable_apply]; simp only [not_le_of_gt hpGt, ↓reduceIte]
  set s := Finset.univ.filter
    (fun m : Fin (sortedCard w Dp) ↦ discreteThreshold θ (sortedPeakProb w Dp) m < pDelta)
  have h0Mem : (⟨0, hM⟩ : Fin (sortedCard w Dp)) ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [discreteThreshold_zero hM θ (sum_sortedPeakProb_eq_one hw Dp)]
  have hs : s.Nonempty := ⟨⟨0, hM⟩, h0Mem⟩; simp only [hs, ↓reduceDIte]
  have hMaxEq : s.max' hs = ⟨0, hM⟩ := by
    refine le_antisymm (Finset.max'_le s hs ⟨0, hM⟩ fun m hm ↦ ?_)
      (Finset.le_max' s ⟨0, hM⟩ h0Mem)
    by_contra hNotLe0
    have hmPos : 0 < m.val := Nat.pos_of_ne_zero fun h0 ↦ hNotLe0 (Fin.mk_le_mk.mpr (by omega))
    have hmLt := (Finset.mem_filter.mp hm).2
    rw [discreteThreshold_apply, div_lt_iff₀ (tailProb_pos (sortedPeakProb_pos w Dp) m)] at hmLt
    have hTailLe : tailProb (sortedPeakProb w Dp) m.val ≤
        ∑ ω, w ω * if d₀ < Dp ω then (1 : ℝ) else 0 := by
      rw [sum_w_mul_comp_eq_sorted hw Dp (fun x ↦ if d₀ < x then (1 : ℝ) else 0), tailProb_apply]
      refine Finset.sum_le_sum fun j _ ↦ ?_; by_cases hmj : m.val ≤ j.val
      · simp [hmj, hd0Eq ▸ strictMono_sortedPeakVal w Dp
          (Fin.mk_lt_mk.mpr (lt_of_lt_of_le hmPos hmj))]
      · simp only [hmj, ↓reduceIte]
        exact mul_nonneg (sortedPeakProb_pos w Dp j).le (by split_ifs <;> norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hTailLe (hθ.trans_lt hpGt).le]
  rw [hMaxEq, hd0Eq]

/-- Five-user, six-scenario peak demand profile with negative within-type correlation: aggregate
demand is `120` in scenarios `0..4` (`116` for user `ω`, `1` for others) and `110` in `5`. -/
def negCorrPeakDemand (i : Fin 5) (ω : Fin 6) : ℝ :=
  if ω.val < 5 then (if i.val = ω.val then 116 else 1) else (if i.val = 0 then 106 else 1)
theorem negCorrPeakDemand_def (i : Fin 5) (ω : Fin 6) : negCorrPeakDemand i ω =
    if ω.val < 5 then (if i.val = ω.val then 116 else 1)
    else (if i.val = 0 then 106 else 1) := by rfl
@[simp, grind =] theorem negCorrPeakDemand_apply (i : Fin 5) (ω : Fin 6) : negCorrPeakDemand i ω =
    if ω.val < 5 then (if i.val = ω.val then 116 else 1)
    else (if i.val = 0 then 106 else 1) := by rfl
private lemma one_le_negCorrPeakDemand (i : Fin 5) (ω : Fin 6) : 1 ≤ negCorrPeakDemand i ω := by
  rw [negCorrPeakDemand_apply]; split_ifs <;> norm_num
private lemma sum_negCorrPeakDemand (ω : Fin 6) :
    (∑ i : Fin 5, negCorrPeakDemand i ω) = if ω.val < 5 then 120 else 110 := by
  fin_cases ω <;> simp only [Fin.sum_univ_five, negCorrPeakDemand_apply, Fin.isValue] <;> norm_num
private lemma typeStage1SocialCost_negCorrPeakDemand {ε : ℝ} (hε : 0 < ε) :
    let τ : Fin 5 → Fin 1 := fun _ ↦ 0; let w := Optimization.uniformWeights (Fin 6)
    let Do : Fin 5 → Fin 6 → ℝ := fun _ _ ↦ 0
    let f := typeStage1SocialCost 1 0 0 2 22 τ (fun _ ↦ ε) w negCorrPeakDemand Do
    (∀ p ≤ ε, f p = 42050 / 6) ∧ (∀ p ∈ Set.Ioc ε (6 * ε / 5), f p = 110 * ε + 3550 / 6) ∧
      (∀ p > 6 * ε / 5, f p = 120 * ε + 42050 / 66) := by
  intro τ w Do f
  have hw : Optimization.IsProbWeights w := Optimization.isProbWeights_uniformWeights (Fin 6)
  set aggD := aggTypeDemand τ negCorrPeakDemand 0
  have hAggVal : ∀ ω : Fin 6, aggD ω = if ω.val < 5 then 120 else 110 := fun ω ↦ by
    dsimp only [aggD]; rw [aggTypeDemand_apply]; simp only [τ, ↓reduceIte]
    exact sum_negCorrPeakDemand ω
  have h110Le : ∀ ω, 110 ≤ aggD ω := fun ω ↦ by rw [hAggVal ω]; split_ifs <;> norm_num
  have hEvalOfCap : ∀ {p C : ℝ}, optCapRV ε p w aggD = C →
      f p = ε * C + (1 / 6) * (5 * ((120 - min C 120) ^ 2 / 2 + (min C 120) ^ 2 / 22) +
        ((110 - min C 110) ^ 2 / 2 + (min C 110) ^ 2 / 22)) := fun {p C} hCap ↦ by
    dsimp only [f]; rw [typeStage1SocialCost_apply, stage1SocialCost_apply, Fin.sum_univ_one]
    have hAggDo : ∀ ω, aggTypeDemand τ Do 0 ω = 0 :=
      fun ω ↦ by rw [aggTypeDemand_apply]; simp [Do]
    have hScen : ∀ ω : Fin 6, w ω * systemSupplyCost 1 0 0 2 22
        (fun k ↦ aggTypeDemand τ negCorrPeakDemand k ω) (fun k ↦ aggTypeDemand τ Do k ω)
        (fun k ↦ min (optCapRV ε p w (aggTypeDemand τ negCorrPeakDemand k))
          (aggTypeDemand τ negCorrPeakDemand k ω)) = (1 / 6) *
        (periodSupplyCost 1 0 0 2 (aggD ω - min C (aggD ω)) +
          periodSupplyCost 1 0 0 22 (min C (aggD ω))) := fun ω ↦ by
      rw [systemSupplyCost_apply, Fin.sum_univ_one, Fin.sum_univ_one, hAggDo ω, zero_add]
      change w ω * (periodSupplyCost 1 0 0 2 (aggD ω - min (optCapRV ε p w aggD) (aggD ω)) +
        periodSupplyCost 1 0 0 22 (min (optCapRV ε p w aggD) (aggD ω))) = _
      rw [hCap, show w ω = 1 / 6 by simp [w, Optimization.uniformWeights_apply]]
    change ε * optCapRV ε p w aggD + _ = _; rw [hCap]; congr 1
    simp_rw [hScen, periodSupplyCost_eq_div (by norm_num : (2 : ℝ) ≠ 0),
      periodSupplyCost_eq_div (by norm_num : (22 : ℝ) ≠ 0), hAggVal]
    rw [Fin.sum_univ_six]; norm_num; ring
  refine ⟨fun p hp ↦ by rw [hEvalOfCap (optCapRV_eq_zero_of_le w aggD hp)]; norm_num,
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have h110Mem : (110 : ℝ) ∈ sortedPeakFinset w aggD := by
      rw [sortedPeakFinset_apply, Finset.mem_image]
      exact ⟨5, by rw [supportFinset_apply]; norm_num [w, Optimization.uniformWeights_apply],
        by rw [hAggVal 5]; norm_num⟩
    have hProb : (∑ ω : Fin 6, w ω * if 110 < aggD ω then (1 : ℝ) else 0) = 5 / 6 := by
      rw [Fin.sum_univ_six]; simp only [hAggVal, w, Optimization.uniformWeights_apply,
        Fintype.card_fin, Fin.isValue]; norm_num
    rw [hEvalOfCap (optCapRV_eq_of_prob_gt_mul_le hw hε.le hp.1 h110Le h110Mem
      (by rw [hProb]; linarith [hp.2]))]; norm_num; ring
  · have hpGt : ε < p := by linarith
    have hCapOr : optCapRV ε p w aggD = 120 ∨ optCapRV ε p w aggD = 110 := by
      rw [optCapRV_apply, optCapTable_apply]; simp only [not_le_of_gt hpGt, ↓reduceIte]
      set s := Finset.univ.filter
        (fun m : Fin (sortedCard w aggD) ↦ discreteThreshold ε (sortedPeakProb w aggD) m < p)
      have hs : s.Nonempty := ⟨⟨0, sortedCard_pos hw aggD⟩, by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [discreteThreshold_zero (sortedCard_pos hw aggD) ε
          (sum_sortedPeakProb_eq_one hw aggD)]⟩
      simp only [hs, ↓reduceDIte]; have hMem := sortedPeakVal_mem w aggD (s.max' hs)
      rw [sortedPeakFinset_apply, Finset.mem_image] at hMem; rcases hMem with ⟨ω, _, hEq⟩
      rw [hAggVal ω] at hEq; by_cases hω : ω.val < 5 <;> simp only [hω, ↓reduceIte] at hEq
      exacts [Or.inl hEq.symm, Or.inr hEq.symm]
    have hCap : optCapRV ε p w aggD = 120 := hCapOr.resolve_right fun h110 ↦ by
      have hMin := isMinOn_iff.mp (isMinOn_rvStage2ReducedCost_optCapRV ε p hw hε
        fun ω ↦ (by norm_num : (0 : ℝ) ≤ 110).trans (h110Le ω)) 120
        (Set.mem_Ici.mpr (by norm_num))
      rw [h110, rvStage2ReducedCost_apply, rvStage2ReducedCost_apply, Fin.sum_univ_six,
        Fin.sum_univ_six] at hMin
      simp only [hAggVal, w, Optimization.uniformWeights_apply, Fintype.card_fin,
        Fin.isValue] at hMin; norm_num at hMin; linarith
    rw [hEvalOfCap hCap]; norm_num; ring
private lemma optCapRV_negCorrPeakDemand_eq_one {ε p : ℝ} (hε : 0 < ε)
    (hp : p ∈ Set.Ioc ε (6 * ε / 5)) (i : Fin 5) :
    optCapRV ε p (Optimization.uniformWeights (Fin 6)) (negCorrPeakDemand i) = 1 := by
  let w := Optimization.uniformWeights (Fin 6)
  have hw : Optimization.IsProbWeights w := Optimization.isProbWeights_uniformWeights (Fin 6)
  have h1Mem : (1 : ℝ) ∈ sortedPeakFinset w (negCorrPeakDemand i) := by
    rw [sortedPeakFinset_apply, Finset.mem_image]; by_cases hi1 : i.val = 1
    · refine ⟨5, by rw [supportFinset_apply]; norm_num [w, Optimization.uniformWeights_apply], ?_⟩
      rw [negCorrPeakDemand_apply]; norm_num [show i.val ≠ 0 by omega]
    · refine ⟨1, by rw [supportFinset_apply]; norm_num [w, Optimization.uniformWeights_apply], ?_⟩
      rw [negCorrPeakDemand_apply]; simp [hi1]
  have hLHSLe : (∑ ω : Fin 6, w ω * if 1 < negCorrPeakDemand i ω then (1 : ℝ) else 0) ≤
      1 / 3 := by
    fin_cases i <;> simp only [Fin.sum_univ_six, negCorrPeakDemand_apply, w,
      Optimization.uniformWeights_apply, Fintype.card_fin, Fin.isValue] <;> norm_num
  have hpPos : 0 < p := hε.trans hp.1
  exact optCapRV_eq_of_prob_gt_mul_le hw hε.le hp.1 (one_le_negCorrPeakDemand i) h1Mem
    (by nlinarith [hp.2])

/-- Under `negCorrPeakDemand`, every `PT`-optimal spread induces a social-cost ratio exceeding
`zeroCostRatioBound 2 22 = 12 / 11` for all `ε ∈ (0, 1 / 10)`. -/
theorem prop_zerocost_pt_uncorrelated_counterexample :
    let τ : Fin 5 → Fin 1 := fun _ ↦ 0; let w := Optimization.uniformWeights (Fin 6)
    let Do : Fin 5 → Fin 6 → ℝ := fun _ _ ↦ 0
    (∀ i ω, 1 ≤ negCorrPeakDemand i ω) ∧ Function.Surjective τ ∧
      (∀ ω, 0 ≤ 22 * (∑ i, negCorrPeakDemand i ω) - 2 * ∑ i, Do i ω) ∧
      zeroCostRatioBound 2 22 = 12 / 11 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 10),
        (∀ pPT ∈ Set.Ici 0,
          IsMinOn (typeStage1SocialCost 1 0 0 2 22 τ (fun _ ↦ ε) w negCorrPeakDemand Do)
            (Set.Ici 0) pPT → pPT ∈ Set.Ioc ε (6 * ε / 5) ∧ zeroCostRatioBound 2 22 <
              userInducedSocialCost 1 0 0 2 22 τ (fun _ ↦ ε) w negCorrPeakDemand Do pPT /
                scSO 1 0 0 2 22 (fun _ ↦ ε) w negCorrPeakDemand Do) ∧
        zeroCostRatioBound 2 22 < kappaPT 1 0 0 2 22 τ (fun _ ↦ ε) w negCorrPeakDemand Do := by
  intro τ w Do
  have hw : Optimization.IsProbWeights w := Optimization.isProbWeights_uniformWeights (Fin 6)
  have hSurj : Function.Surjective τ := fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  have hSpread : ∀ ω : Fin 6, 0 ≤ 22 * (∑ i, negCorrPeakDemand i ω) - 2 * ∑ i, Do i ω :=
    fun ω ↦ by rw [sum_negCorrPeakDemand ω]; dsimp only [Do]; split_ifs <;> norm_num
  have hRatio : zeroCostRatioBound 2 22 = 12 / 11 := by rw [zeroCostRatioBound_apply]; norm_num
  refine ⟨one_le_negCorrPeakDemand, hSurj, hSpread, hRatio, fun ε ⟨hε0, hεHi⟩ ↦ ?_⟩
  obtain ⟨hLow, hMid, hHigh⟩ := typeStage1SocialCost_negCorrPeakDemand hε0
  have hDpNonneg : ∀ i ω, 0 ≤ negCorrPeakDemand i ω :=
    fun i ω ↦ zero_le_one.trans (one_le_negCorrPeakDemand i ω)
  have hDoNonneg : ∀ i ω, 0 ≤ Do i ω := fun _ _ ↦ le_rfl
  have hSOPos : 0 < scSO 1 0 0 2 22 (fun _ ↦ ε) w negCorrPeakDemand Do :=
    (scSO_zero_pos_of_pos_demand zero_lt_one le_rfl le_rfl (by norm_num) (by norm_num) hw
      hDpNonneg hDoNonneg ⟨0, by norm_num [w, Optimization.uniformWeights_apply],
        by rw [sum_negCorrPeakDemand 0]; norm_num [Do]⟩).trans_le
      (scSO_mono_theta zero_lt_one (by norm_num) (by norm_num) hw (fun _ ↦ le_rfl)
        (fun _ ↦ hε0.le) hDpNonneg)
  have hSOLe : scSO 1 0 0 2 22 (fun _ ↦ ε) w negCorrPeakDemand Do ≤ 600 * ε + 84100 / 144 := by
    refine (scSO_le_soObjective zero_lt_one (by norm_num) (by norm_num) hw (fun _ ↦ hε0.le)
      hDpNonneg (mem_soFeasible.mpr fun _ ↦ (by norm_num : (0 : ℝ) ≤ 120))).trans_eq ?_
    rw [soObjective_apply, show (∑ _i : Fin 5, ε * (120 : ℝ)) = 600 * ε by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring]
    congr 1; have hEach : ∀ ω : Fin 6, soPeriod2Value 1 0 0 2 22 (fun i ↦ negCorrPeakDemand i ω)
        (fun i ↦ Do i ω) (fun _ ↦ 120) = (if ω.val < 5 then 600 else 12100 / 24) := fun ω ↦ by
      rw [soPeriod2Value_eq_flattened_of_dp_le zero_lt_one (by norm_num) (by norm_num)
        (fun i ↦ hDpNonneg i ω) (fun i ↦ hDoNonneg i ω)
        (fun i ↦ by rw [negCorrPeakDemand_apply]; split_ifs <;> norm_num) (hSpread ω),
        sum_negCorrPeakDemand]; dsimp only [Do]; simp only [Finset.sum_const_zero]
      split_ifs <;> norm_num
    simp_rw [hEach]; rw [Fin.sum_univ_six]; norm_num [w, Optimization.uniformWeights_apply]
  have hMinCharacterization : ∀ pPT ∈ Set.Ici 0,
      IsMinOn (typeStage1SocialCost 1 0 0 2 22 τ (fun _ ↦ ε) w negCorrPeakDemand Do)
        (Set.Ici 0) pPT → pPT ∈ Set.Ioc ε (6 * ε / 5) ∧ zeroCostRatioBound 2 22 <
          userInducedSocialCost 1 0 0 2 22 τ (fun _ ↦ ε) w negCorrPeakDemand Do pPT /
            scSO 1 0 0 2 22 (fun _ ↦ ε) w negCorrPeakDemand Do := fun pPT _ hMin ↦ by
    have hValLeMid := isMinOn_iff.mp hMin (11 * ε / 10) (Set.mem_Ici.mpr (by positivity))
    rw [hMid (11 * ε / 10) ⟨by linarith, by linarith⟩] at hValLeMid
    have hpPTIoc : pPT ∈ Set.Ioc ε (6 * ε / 5) := ⟨by
      by_contra hNotGt; rw [hLow pPT (not_lt.mp hNotGt)] at hValLeMid; linarith, by
      by_contra hNotLe; rw [hHigh pPT (lt_of_not_ge hNotLe)] at hValLeMid; linarith⟩
    have hUserVal : userInducedSocialCost 1 0 0 2 22 τ (fun _ ↦ ε) w negCorrPeakDemand Do pPT =
        5 * ε + 848800 / 132 := by
      rw [userInducedSocialCost_apply, stage1SocialCost_apply]
      have hCaps : ∀ i : Fin 5, optCapRV ε pPT w (negCorrPeakDemand i) = 1 :=
        optCapRV_negCorrPeakDemand_eq_one hε0 hpPTIoc
      simp only [hCaps]; rw [show (∑ _i : Fin 5, ε * (1 : ℝ)) = 5 * ε by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring]
      congr 1; have hMinOne : ∀ i ω, min (1 : ℝ) (negCorrPeakDemand i ω) = 1 :=
        fun i ω ↦ min_eq_left (one_le_negCorrPeakDemand i ω)
      simp only [hMinOne, systemSupplyCost_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp_rw [show (∑ _i : Fin 5, (1 : ℝ)) = 5 by norm_num,
        show ∀ ω, (∑ i : Fin 5, Do i ω) = 0 from fun _ ↦ by simp [Do], sum_negCorrPeakDemand]
      rw [Fin.sum_univ_six]; simp only [periodSupplyCost_eq_div (by norm_num : (2 : ℝ) ≠ 0),
        periodSupplyCost_eq_div (by norm_num : (22 : ℝ) ≠ 0), w,
        Optimization.uniformWeights_apply, Fintype.card_fin, Fin.isValue]; norm_num
    exact ⟨hpPTIoc, by rw [hRatio, lt_div_iff₀ hSOPos, hUserVal]; linarith⟩
  refine ⟨hMinCharacterization, ?_⟩; rw [kappaPT_apply, scPT_apply]
  exact (hMinCharacterization (ptOptPrice 1 0 0 2 22 τ (fun _ ↦ ε) w negCorrPeakDemand Do)
    (ptOptPrice_nonneg 1 0 0 2 22 τ w negCorrPeakDemand Do (fun _ ↦ hε0.le))
    (isMinOn_typeStage1SocialCost_ptOptPrice 1 0 0 2 22 τ negCorrPeakDemand Do hw
      (fun _ ↦ hε0))).2

/-! ### 5. High-storage-cost exactness (`κ^{PT} = κ^{PI} = 1`) -/
section HighStorageCost
/-- High storage investment cost threshold `∑ ω, w ω * ((2 * α / Hp) * ∑ i, Dp i ω)`. -/
noncomputable def highCostThreshold (α Hp : ℝ) {I Ω : Type*} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (Dp : I → Ω → ℝ) : ℝ := ∑ ω, w ω * ((2 * α / Hp) * ∑ i, Dp i ω)
theorem highCostThreshold_def (α Hp : ℝ) {I Ω : Type*} [Fintype I] [Fintype Ω] (w : Ω → ℝ)
    (Dp : I → Ω → ℝ) :
    highCostThreshold α Hp w Dp = ∑ ω, w ω * ((2 * α / Hp) * ∑ i, Dp i ω) := by rfl
@[simp, grind =] theorem highCostThreshold_apply (α Hp : ℝ) {I Ω : Type*} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (Dp : I → Ω → ℝ) :
    highCostThreshold α Hp w Dp = ∑ ω, w ω * ((2 * α / Hp) * ∑ i, Dp i ω) := by rfl

/-- Generation cost saving from shifting `S ≥ 0` load is at most `(2 * α / Hp) * Dap * S`. -/
theorem periodSupplyCost_saving_le (β γ Dap : ℝ) {α Hp Ho Dao S : ℝ} (hα : 0 < α) (hHp : 0 < Hp)
    (hHo : 0 < Ho) (hDao : 0 ≤ Dao) (hS : 0 ≤ S) :
    (periodSupplyCost α β γ Hp Dap + periodSupplyCost α β γ Ho Dao) -
      (periodSupplyCost α β γ Hp (Dap - S) + periodSupplyCost α β γ Ho (Dao + S)) ≤
      (2 * α / Hp) * Dap * S := by
  rw [periodSupplyCost_eq_div hHp.ne', periodSupplyCost_eq_div hHo.ne',
    periodSupplyCost_eq_div hHp.ne', periodSupplyCost_eq_div hHo.ne', ← sub_nonneg]
  convert (by positivity : 0 ≤ (α / Hp) * S ^ 2 + (α / Ho) * (2 * Dao * S + S ^ 2)) using 1; ring
variable {I K Ω : Type*} [Fintype I] [Fintype Ω]
/-- Zero optimal capacity for `aggTypeDemand τ Dp (τ i)` implies zero optimal capacity for `i`. -/
theorem optCapRV_user_eq_zero_of_aggType_eq_zero {τ : I → K} {θ : K → ℝ} {pDelta : ℝ}
    {w : Ω → ℝ} {Dp : I → Ω → ℝ} {i : I} (hw : Optimization.IsProbWeights w)
    (hθ : 0 < θ (τ i)) (hDp : ∀ j ω, 0 ≤ Dp j ω)
    (hAgg : optCapRV (θ (τ i)) pDelta w (aggTypeDemand τ Dp (τ i)) = 0) :
    optCapRV (θ (τ i)) pDelta w (Dp i) = 0 := by
  classical
  set θ₀ := θ (τ i); set Dagg := aggTypeDemand τ Dp (τ i); set Di := Dp i
  set ci := optCapRV θ₀ pDelta w Di; by_contra hNe
  have hci : 0 < ci := lt_of_le_of_ne (optCapRV_nonneg θ₀ pDelta hw (hDp i)) (Ne.symm hNe)
  have hpGt : θ₀ < pDelta := lt_of_not_ge fun hp ↦ hNe (optCapRV_eq_zero_of_le w Di hp)
  have hLeAgg : ∀ ω, Di ω ≤ Dagg ω := fun ω ↦ by
    dsimp only [Di, Dagg]
    rw [aggTypeDemand_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase i) ↦
      show (0 : ℝ) ≤ if τ j = τ i then Dp j ω else 0 by split_ifs; exacts [hDp j ω, le_rfl]]
  have hciEq : ci = optCapRV θ₀ pDelta w Di := rfl
  rw [optCapRV_apply, optCapTable_apply] at hciEq
  simp only [not_le_of_gt hpGt, ↓reduceIte] at hciEq
  set s := Finset.univ.filter
    (fun m : Fin (sortedCard w Di) ↦ discreteThreshold θ₀ (sortedPeakProb w Di) m < pDelta)
  have hs : s.Nonempty := ⟨⟨0, sortedCard_pos hw Di⟩, by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [discreteThreshold_zero (sortedCard_pos hw Di) θ₀ (sum_sortedPeakProb_eq_one hw Di)]⟩
  simp only [hs, ↓reduceDIte] at hciEq; let m := s.max' hs
  change ci = sortedPeakVal w Di m at hciEq
  have hmLt : θ₀ < tailProb (sortedPeakProb w Di) m.val * pDelta := by
    have h := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
    rwa [discreteThreshold_apply, div_lt_iff₀ (tailProb_pos (sortedPeakProb_pos w Di) m),
      mul_comm] at h
  have hTailEq : tailProb (sortedPeakProb w Di) m.val =
      ∑ ω, w ω * if ci ≤ Di ω then (1 : ℝ) else 0 := by
    rw [sum_w_mul_comp_eq_sorted hw Di (fun x ↦ if ci ≤ x then (1 : ℝ) else 0), tailProb_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hciEq, (strictMono_sortedPeakVal w Di).le_iff_le, Fin.le_def]; split_ifs <;> ring
  have hShort : tailProb (sortedPeakProb w Di) m.val * ci ≤ ∑ ω, w ω * min ci (Dagg ω) := by
    rw [hTailEq, Finset.sum_mul]; refine Finset.sum_le_sum fun ω _ ↦ ?_; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg ω); split_ifs with hGe
    · rw [one_mul, min_eq_left (hGe.trans (hLeAgg ω))]
    · rw [zero_mul]; exact le_min hci.le (aggTypeDemand_nonneg τ hDp (τ i) ω)
  have hMin := isMinOn_iff.mp (isMinOn_rvStage2ReducedCost_optCapRV θ₀ pDelta hw hθ
    (aggTypeDemand_nonneg τ hDp (τ i))) ci hci.le
  rw [hAgg, rvStage2ReducedCost_apply, rvStage2ReducedCost_apply, mul_zero,
    show (∑ ω, w ω * min (0 : ℝ) (Dagg ω)) = 0 from Finset.sum_eq_zero fun ω _ ↦ by
      rw [min_eq_left (aggTypeDemand_nonneg τ hDp (τ i) ω), mul_zero], mul_zero, sub_zero] at hMin
  nlinarith [mul_le_mul_of_nonneg_left hShort (hθ.trans hpGt).le]

/-- High-storage-cost exactness: above `highCostThreshold α Hp w Dp`, zero storage investment
uniquely minimizes `soObjective`, `PT` induces zero investment, and `kappaPT = kappaPI = 1`. -/
theorem prop_highcost [Fintype K] {α β γ Hp Ho : ℝ} (τ : I → K) {θ : K → ℝ} {w : Ω → ℝ}
    {Dp Do : I → Ω → ℝ} (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hw : Optimization.IsProbWeights w) (hDp : ∀ i ω, 0 ≤ Dp i ω) (hDo : ∀ i ω, 0 ≤ Do i ω)
    (hNoPos : 0 < noStorageSocialCost α β γ Hp Ho w Dp Do)
    (hHigh : ∀ k, highCostThreshold α Hp w Dp < θ k) :
    (IsMinOn (soObjective α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do) (soFeasible I) 0 ∧
      (∀ c ∈ soFeasible I, c ≠ 0 → soObjective α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do 0 <
        soObjective α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do c) ∧
      scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do = noStorageSocialCost α β γ Hp Ho w Dp Do) ∧
    (∀ pPT ∈ Set.Ici 0,
      IsMinOn (typeStage1SocialCost α β γ Hp Ho τ θ w Dp Do) (Set.Ici 0) pPT →
      (∀ k, optCapRV (θ k) pPT w (aggTypeDemand τ Dp k) = 0) ∧
        ∀ i, optCapRV (θ (τ i)) pPT w (Dp i) = 0) ∧
    scPT α β γ Hp Ho τ θ w Dp Do = scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do ∧
    scPI α β γ Hp Ho τ θ w Dp Do = scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do ∧
    kappaPT α β γ Hp Ho τ θ w Dp Do = 1 ∧ kappaPI α β γ Hp Ho τ θ w Dp Do = 1 := by
  have hThreshNonneg : 0 ≤ highCostThreshold α Hp w Dp := by
    rw [highCostThreshold_apply]; exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hw.nonneg ω)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hDp i ω))
  have hθPos : ∀ k, 0 < θ k := fun k ↦ hThreshNonneg.trans_lt (hHigh k)
  have hSO0Eq : soObjective α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do 0 =
      noStorageSocialCost α β γ Hp Ho w Dp Do := by
    rw [soObjective_apply, noStorageSocialCost_apply,
      show (∑ i : I, θ (τ i) * (0 : I → ℝ) i) = 0 by simp, zero_add]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_; congr 1
    rw [soPeriod2Value_eq_clamped (c := 0) hα hHp hHo (fun _ ↦ le_rfl) (fun i ↦ hDp i ω),
      show (∑ i : I, min ((0 : I → ℝ) i) (Dp i ω)) = 0 from
        Finset.sum_eq_zero fun i _ ↦ min_eq_left (hDp i ω),
      show clampedShift Hp Ho (∑ i, Dp i ω) (∑ i, Do i ω) 0 = 0 by
        rw [clampedShift_apply]
        exact le_antisymm (max_le le_rfl (min_le_left _ _)) (le_max_left _ _), sub_zero, add_zero]
  have hBoundShift : ∀ {B : ℝ} (S : Ω → ℝ), (∀ ω, 0 ≤ S ω ∧ S ω ≤ B) →
      noStorageSocialCost α β γ Hp Ho w Dp Do -
        ∑ ω, w ω * (periodSupplyCost α β γ Hp ((∑ i, Dp i ω) - S ω) +
          periodSupplyCost α β γ Ho ((∑ i, Do i ω) + S ω)) ≤
      highCostThreshold α Hp w Dp * B := fun {B} S hS ↦ by
    rw [noStorageSocialCost_apply, ← Finset.sum_sub_distrib, highCostThreshold_apply,
      Finset.sum_mul]; refine Finset.sum_le_sum fun ω _ ↦ ?_; rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((periodSupplyCost_saving_le β γ (∑ i, Dp i ω)
      (Dao := ∑ i, Do i ω) hα hHp hHo (Finset.sum_nonneg fun i _ ↦ hDo i ω) (hS ω).1).trans
      (mul_le_mul_of_nonneg_left (hS ω).2
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hDp i ω)))) (hw.nonneg ω)
  have hSODiff : ∀ c ∈ soFeasible I, (∑ i, (θ (τ i) - highCostThreshold α Hp w Dp) * c i) ≤
      soObjective α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do c -
        soObjective α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do 0 := fun c hc ↦ by
    rw [mem_soFeasible] at hc; rw [hSO0Eq, soObjective_apply]
    let S : Ω → ℝ := fun ω ↦
      clampedShift Hp Ho (∑ i, Dp i ω) (∑ i, Do i ω) (∑ i, min (c i) (Dp i ω))
    have hOpEq : (∑ ω, w ω * soPeriod2Value α β γ Hp Ho (fun i ↦ Dp i ω) (fun i ↦ Do i ω) c) =
        ∑ ω, w ω * (periodSupplyCost α β γ Hp ((∑ i, Dp i ω) - S ω) +
          periodSupplyCost α β γ Ho ((∑ i, Do i ω) + S ω)) :=
      Finset.sum_congr rfl fun ω _ ↦ by
        rw [soPeriod2Value_eq_clamped hα hHp hHo hc (fun i ↦ hDp i ω)]
    have hSave := hBoundShift S fun ω ↦ by
      have hM := clampedShift_mem_Icc Hp Ho (∑ i, Dp i ω) (∑ i, Do i ω)
        (U := ∑ i, min (c i) (Dp i ω)) (Finset.sum_nonneg fun i _ ↦ le_min (hc i) (hDp i ω))
      exact ⟨hM.1, hM.2.trans (Finset.sum_le_sum fun i _ ↦ min_le_left _ _)⟩
    linarith [hOpEq, show (∑ i, (θ (τ i) - highCostThreshold α Hp w Dp) * c i) =
      (∑ i, θ (τ i) * c i) - highCostThreshold α Hp w Dp * ∑ i, c i by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hSOMin : IsMinOn (soObjective α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do) (soFeasible I) 0 :=
    isMinOn_iff.mpr fun c hc ↦ by
      linarith [hSODiff c hc, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        mul_nonneg (sub_nonneg.mpr (hHigh (τ i)).le) (mem_soFeasible.mp hc i)]
  have hSOStrict : ∀ c ∈ soFeasible I, c ≠ 0 →
      soObjective α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do 0 <
        soObjective α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do c := fun c hc hcNe ↦ by
    have hcNonneg := mem_soFeasible.mp hc
    have hExists : ∃ i₀, c i₀ ≠ 0 := by by_contra hAll; push Not at hAll; exact hcNe (funext hAll)
    rcases hExists with ⟨i₀, hi₀Ne⟩
    have hPosSum : 0 < ∑ i, (θ (τ i) - highCostThreshold α Hp w Dp) * c i :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hHigh (τ i)).le) (hcNonneg i))
        ⟨i₀, Finset.mem_univ i₀,
          mul_pos (sub_pos.mpr (hHigh (τ i₀))) (lt_of_le_of_ne (hcNonneg i₀) (Ne.symm hi₀Ne))⟩
    linarith [hSODiff c hc]
  have hSOEq : scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do =
      noStorageSocialCost α β γ Hp Ho w Dp Do :=
    (scSO_eq_of_isMinOn (zero_mem_soFeasible I) hSOMin).trans hSO0Eq
  have hPTZero : ∀ pPT ∈ Set.Ici 0,
      IsMinOn (typeStage1SocialCost α β γ Hp Ho τ θ w Dp Do) (Set.Ici 0) pPT →
      (∀ k, optCapRV (θ k) pPT w (aggTypeDemand τ Dp k) = 0) ∧
        ∀ i, optCapRV (θ (τ i)) pPT w (Dp i) = 0 := fun pPT _ hMinPT ↦ by
    let C : K → ℝ := fun k ↦ optCapRV (θ k) pPT w (aggTypeDemand τ Dp k)
    have hCNonneg : ∀ k, 0 ≤ C k :=
      fun k ↦ optCapRV_nonneg (θ k) pPT hw (aggTypeDemand_nonneg τ hDp k)
    have hPTLe0 := isMinOn_iff.mp hMinPT 0 le_rfl
    have hType0 : typeStage1SocialCost α β γ Hp Ho τ θ w Dp Do 0 =
        noStorageSocialCost α β γ Hp Ho w Dp Do := by
      rw [typeStage1SocialCost_apply, stage1SocialCost_zero α β γ Hp Ho w (aggTypeDemand τ Do)
        (fun k ↦ (hθPos k).le) (aggTypeDemand_nonneg τ hDp),
        noStorageSocialCost_apply, noStorageSocialCost_apply]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        rw [sum_aggTypeDemand_eq_sum τ Dp ω, sum_aggTypeDemand_eq_sum τ Do ω]
    let S : Ω → ℝ := fun ω ↦ ∑ k : K, min (C k) (aggTypeDemand τ Dp k ω)
    have hOpEq : (∑ ω, w ω * systemSupplyCost α β γ Hp Ho (fun k ↦ aggTypeDemand τ Dp k ω)
          (fun k ↦ aggTypeDemand τ Do k ω) (fun k ↦ min (C k) (aggTypeDemand τ Dp k ω))) =
        ∑ ω, w ω * (periodSupplyCost α β γ Hp ((∑ i, Dp i ω) - S ω) +
          periodSupplyCost α β γ Ho ((∑ i, Do i ω) + S ω)) :=
      Finset.sum_congr rfl fun ω _ ↦ by
        rw [systemSupplyCost_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          sum_aggTypeDemand_eq_sum τ Dp ω, sum_aggTypeDemand_eq_sum τ Do ω]
    have hSave := hBoundShift S fun ω ↦
      ⟨Finset.sum_nonneg fun k _ ↦ le_min (hCNonneg k) (aggTypeDemand_nonneg τ hDp k ω),
        Finset.sum_le_sum fun _ _ ↦ min_le_left _ _⟩
    rw [hType0, typeStage1SocialCost_apply, stage1SocialCost_apply] at hPTLe0
    change (∑ k, θ k * C k) + _ ≤ _ at hPTLe0
    have hAllZero : ∀ k, C k = 0 := fun k₀ ↦ by
      by_contra hk₀Ne
      have hPosSum : 0 < ∑ k : K, (θ k - highCostThreshold α Hp w Dp) * C k :=
        Finset.sum_pos' (fun k _ ↦ mul_nonneg (sub_nonneg.mpr (hHigh k).le) (hCNonneg k))
          ⟨k₀, Finset.mem_univ k₀,
            mul_pos (sub_pos.mpr (hHigh k₀)) (lt_of_le_of_ne (hCNonneg k₀) (Ne.symm hk₀Ne))⟩
      linarith [hOpEq, show (∑ k : K, (θ k - highCostThreshold α Hp w Dp) * C k) =
        (∑ k, θ k * C k) - highCostThreshold α Hp w Dp * ∑ k, C k by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact ⟨hAllZero, fun i ↦ optCapRV_user_eq_zero_of_aggType_eq_zero hw (hθPos (τ i)) hDp
      (hAllZero (τ i))⟩
  have hScPTEq : scPT α β γ Hp Ho τ θ w Dp Do = scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do := by
    set pOpt := ptOptPrice α β γ Hp Ho τ θ w Dp Do
    have hUserZero : ∀ i, optCapRV (θ (τ i)) pOpt w (Dp i) = 0 :=
      (hPTZero pOpt (ptOptPrice_nonneg α β γ Hp Ho τ w Dp Do (fun k ↦ (hθPos k).le))
        (isMinOn_typeStage1SocialCost_ptOptPrice α β γ Hp Ho τ Dp Do hw hθPos)).2
    rw [scPT_apply]; change userInducedSocialCost α β γ Hp Ho τ θ w Dp Do pOpt = _
    rw [userInducedSocialCost_apply, stage1SocialCost_apply, hSOEq, noStorageSocialCost_apply,
      show (∑ i : I, θ (τ i) * optCapRV (θ (τ i)) pOpt w (Dp i)) = 0 from
        Finset.sum_eq_zero fun i _ ↦ by rw [hUserZero i, mul_zero], zero_add]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_; congr 1; rw [systemSupplyCost_apply]
    have hMin0 : ∀ i, min (optCapRV (θ (τ i)) pOpt w (Dp i)) (Dp i ω) = 0 :=
      fun i ↦ by rw [hUserZero i, min_eq_left (hDp i ω)]
    simp only [hMin0, sub_zero, add_zero]
  have hScPIEq : scPI α β γ Hp Ho τ θ w Dp Do = scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do :=
    le_antisymm ((scPI_le_userInducedSocialCost α β γ Hp Ho τ Dp Do hw (fun k ↦ (hθPos k).le)
      le_rfl).trans_eq <| by rw [userInducedSocialCost_apply,
        stage1SocialCost_zero α β γ Hp Ho w Do (fun i ↦ (hθPos (τ i)).le) hDp, hSOEq])
      (by obtain ⟨pStar, hpStar, hMinPI⟩ :=
            exists_isMinOn_userInducedSocialCost α β γ Hp Ho τ Dp Do hw (fun k ↦ (hθPos k).le)
          rw [scPI_eq_of_isMinOn α β γ Hp Ho τ θ w Dp Do hpStar hMinPI]
          let c : I → ℝ := fun i ↦ optCapRV (θ (τ i)) pStar w (Dp i)
          have hcNonneg : ∀ i, 0 ≤ c i := fun i ↦ optCapRV_nonneg (θ (τ i)) pStar hw (hDp i)
          refine (scSO_le_of_feasible_dispatch hα hHp hHo hw (fun i ↦ (hθPos (τ i)).le) hDp
            (mem_soFeasible.mpr hcNonneg) fun ω ↦ mem_soPeriod2Feasible.mpr fun i ↦
              ⟨le_min (hcNonneg i) (hDp i ω), min_le_left _ _, min_le_right _ _⟩).trans_eq ?_
          rw [userInducedSocialCost_apply, stage1SocialCost_apply]; congr 1
          exact Finset.sum_congr rfl fun ω _ ↦ by
            rw [soPeriod2Cost_apply, systemSupplyCost_apply])
  have hSOPos : 0 < scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do := hSOEq.symm ▸ hNoPos
  exact ⟨⟨hSOMin, hSOStrict, hSOEq⟩, hPTZero, hScPTEq, hScPIEq,
    by rw [kappaPT_apply, hScPTEq, div_self hSOPos.ne'],
    by rw [kappaPI_apply, hScPIEq, div_self hSOPos.ne']⟩
end HighStorageCost
end Papers.arxiv_2112_06358
