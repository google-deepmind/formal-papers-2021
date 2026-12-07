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

public import Mathlib.Data.Finset.Prod
public import Papers.arxiv_2112_06358.SupportGrouping

import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage-I Time-of-Use Pricing, Step-Wise Social Cost, and Perturbed Threshold Search

Formalization under standard Lean axioms of Stage-I Time-of-Use (ToU) pricing, the step-wise
constancy of social cost across Stage-II threshold prices, the finite perturbed threshold search
algorithm, and individual-user (`PI`) versus aggregate-type (`PT`) pricing social costs from
Sections IV-A, IV-C, V-B, VI-A, and Appendix B of Dongwei Zhao, Hao Wang, Jianwei Huang, and
Xiaojun Lin, *"Time-of-use Pricing for Energy Storage Investment"* (`arXiv:2112.06358v3`).

## Main declarations

* `systemSupplyCost`, `stage1SocialCost`, `stage1SocialCost_price_pair_eq`, `noStorageSocialCost`,
  `stage1SocialCost_eq_noStorageSocialCost_of_forall_le`, `stage1SocialCost_zero`,
  `stage1SocialCost_nonneg`: Stage-I social cost and no-storage baseline.
* `allThresholdsFinset`, `card_allThresholdsFinset_le`, `optCapRV_eq_of_disjoint_Ico`,
  `stage1SocialCost_eq_of_disjoint_Ico`, `sortedAllThresholds`, `stage1SocialCost_const_on_Ioc`,
  `stage1SocialCost_const_on_Ioi`: union threshold finset and step-wise constancy of social cost.
* `minThresholdGap`, `algCandidateFinset`, `card_algCandidateFinset_le`,
  `eq_optCapRV_of_isMinOn_of_mem_algCandidateFinset`,
  `exists_mem_algCandidateFinset_stage1SocialCost_eq`, `ptCanonicalStep`, `stage1OptPrice`,
  `isMinOn_stage1SocialCost_stage1OptPrice`, `exists_isMinOn_stage1SocialCost_of_nonneg_cost`:
  perturbed threshold search, Stage-II uniqueness, and global Stage-I attainment.
* `aggTypeDemand`, `sum_aggTypeDemand_eq_sum`, `userInducedSocialCost`, `typeStage1SocialCost`,
  `scPI`, `scPI_le_userInducedSocialCost`, `scPI_eq_of_isMinOn`,
  `exists_isMinOn_userInducedSocialCost`, `ptOptPrice`, `isMinOn_typeStage1SocialCost_ptOptPrice`,
  `scPT`: multi-user demand aggregation and `PI` versus `PT` pricing social costs.

## Source correspondence

* Section IV-C, Eq. (8), Section V-B2, Theorem 1,
  Algorithm 1, Appendix B, and Sections IV-A and VI-A in
  `Appendix.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_06358

/-! ### 1. System supply cost and Stage-I social cost -/

section Stage1Cost

/-- Aggregate daily generation supply cost across peak (`Hp`) and off-peak (`Ho`) periods. -/
noncomputable def systemSupplyCost (α β γ Hp Ho : ℝ) {K : Type*} [Fintype K]
    (Dp Do s : K → ℝ) : ℝ :=
  periodSupplyCost α β γ Hp (∑ k, (Dp k - s k)) + periodSupplyCost α β γ Ho (∑ k, (Do k + s k))

theorem systemSupplyCost_def (α β γ Hp Ho : ℝ) {K : Type*} [Fintype K] (Dp Do s : K → ℝ) :
    systemSupplyCost α β γ Hp Ho Dp Do s =
      periodSupplyCost α β γ Hp (∑ k, (Dp k - s k)) +
        periodSupplyCost α β γ Ho (∑ k, (Do k + s k)) := by rfl
@[simp, grind =] theorem systemSupplyCost_apply (α β γ Hp Ho : ℝ) {K : Type*} [Fintype K]
    (Dp Do s : K → ℝ) :
    systemSupplyCost α β γ Hp Ho Dp Do s =
      periodSupplyCost α β γ Hp (∑ k, (Dp k - s k)) +
        periodSupplyCost α β γ Ho (∑ k, (Do k + s k)) := by rfl

variable {K Ω : Type*} [Fintype K] [Fintype Ω]

/-- Stage-I expected daily social cost combining Stage-II storage investment and supply cost. -/
noncomputable def stage1SocialCost (α β γ Hp Ho : ℝ) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : K → Ω → ℝ) (pDelta : ℝ) : ℝ :=
  (∑ k, θ k * optCapRV (θ k) pDelta w (Dp k)) +
    ∑ ω, w ω * systemSupplyCost α β γ Hp Ho (fun k ↦ Dp k ω) (fun k ↦ Do k ω)
      (fun k ↦ min (optCapRV (θ k) pDelta w (Dp k)) (Dp k ω))

theorem stage1SocialCost_def (α β γ Hp Ho : ℝ) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : K → Ω → ℝ) (pDelta : ℝ) :
    stage1SocialCost α β γ Hp Ho θ w Dp Do pDelta =
      (∑ k, θ k * optCapRV (θ k) pDelta w (Dp k)) +
        ∑ ω, w ω * systemSupplyCost α β γ Hp Ho (fun k ↦ Dp k ω) (fun k ↦ Do k ω)
          (fun k ↦ min (optCapRV (θ k) pDelta w (Dp k)) (Dp k ω)) := by rfl
@[simp, grind =] theorem stage1SocialCost_apply (α β γ Hp Ho : ℝ) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : K → Ω → ℝ) (pDelta : ℝ) :
    stage1SocialCost α β γ Hp Ho θ w Dp Do pDelta =
      (∑ k, θ k * optCapRV (θ k) pDelta w (Dp k)) +
        ∑ ω, w ω * systemSupplyCost α β γ Hp Ho (fun k ↦ Dp k ω) (fun k ↦ Do k ω)
          (fun k ↦ min (optCapRV (θ k) pDelta w (Dp k)) (Dp k ω)) := by rfl

/-- ToU price pairs with equal spread `pp₁ - po₁ = pp₂ - po₂` induce equal capacities and cost. -/
theorem stage1SocialCost_price_pair_eq (α β γ Hp Ho : ℝ) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : K → Ω → ℝ) {pp₁ po₁ pp₂ po₂ : ℝ} (hSpread : pp₁ - po₁ = pp₂ - po₂) :
    stage1SocialCost α β γ Hp Ho θ w Dp Do (pp₁ - po₁) =
      stage1SocialCost α β γ Hp Ho θ w Dp Do (pp₂ - po₂) ∧
      ∀ k, optCapRV (θ k) (pp₁ - po₁) w (Dp k) = optCapRV (θ k) (pp₂ - po₂) w (Dp k) := by
  rw [hSpread]; exact ⟨rfl, fun _ ↦ rfl⟩

/-- Nonnegativity of `stage1SocialCost` under nonnegative costs, weights, and demands. -/
theorem stage1SocialCost_nonneg {α β γ Hp Ho : ℝ} {θ : K → ℝ} {w : Ω → ℝ} {Dp Do : K → Ω → ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 ≤ θ k)
    (hDp : ∀ k ω, 0 ≤ Dp k ω) (hDo : ∀ k ω, 0 ≤ Do k ω) (pDelta : ℝ) :
    0 ≤ stage1SocialCost α β γ Hp Ho θ w Dp Do pDelta := by
  rw [stage1SocialCost_apply]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hθ k) (optCapRV_nonneg (θ k) pDelta hw (hDp k)))
    (Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hw.nonneg ω) ?_)
  rw [systemSupplyCost_apply]
  refine add_nonneg
    (periodSupplyCost_nonneg hα hβ hγ hHp (Finset.sum_nonneg fun _ _ ↦
      sub_nonneg.mpr (min_le_right _ _)))
    (periodSupplyCost_nonneg hα hβ hγ hHo (Finset.sum_nonneg fun k _ ↦
      add_nonneg (hDo k ω) (le_min (optCapRV_nonneg (θ k) pDelta hw (hDp k)) (hDp k ω))))

/-- Baseline expected daily social cost without energy storage investment (`c_k = 0, s_k = 0`). -/
noncomputable def noStorageSocialCost (α β γ Hp Ho : ℝ) (w : Ω → ℝ) (Dp Do : K → Ω → ℝ) : ℝ :=
  ∑ ω, w ω * (periodSupplyCost α β γ Hp (∑ k, Dp k ω) + periodSupplyCost α β γ Ho (∑ k, Do k ω))

theorem noStorageSocialCost_def (α β γ Hp Ho : ℝ) (w : Ω → ℝ) (Dp Do : K → Ω → ℝ) :
    noStorageSocialCost α β γ Hp Ho w Dp Do =
      ∑ ω, w ω * (periodSupplyCost α β γ Hp (∑ k, Dp k ω) +
        periodSupplyCost α β γ Ho (∑ k, Do k ω)) := by rfl
@[simp, grind =] theorem noStorageSocialCost_apply (α β γ Hp Ho : ℝ) (w : Ω → ℝ)
    (Dp Do : K → Ω → ℝ) :
    noStorageSocialCost α β γ Hp Ho w Dp Do =
      ∑ ω, w ω * (periodSupplyCost α β γ Hp (∑ k, Dp k ω) +
        periodSupplyCost α β γ Ho (∑ k, Do k ω)) := by rfl

/-- When `pDelta ≤ θ k` for all `k` and peak demands are nonnegative, `stage1SocialCost` equals
`noStorageSocialCost`. -/
theorem stage1SocialCost_eq_noStorageSocialCost_of_forall_le (α β γ Hp Ho : ℝ) {θ : K → ℝ}
    (w : Ω → ℝ) {Dp : K → Ω → ℝ} (Do : K → Ω → ℝ) {pDelta : ℝ}
    (hp : ∀ k, pDelta ≤ θ k) (hDp : ∀ k ω, 0 ≤ Dp k ω) :
    stage1SocialCost α β γ Hp Ho θ w Dp Do pDelta = noStorageSocialCost α β γ Hp Ho w Dp Do := by
  have hCap : ∀ k, optCapRV (θ k) pDelta w (Dp k) = 0 :=
    fun k ↦ optCapRV_eq_zero_of_le w (Dp k) (hp k)
  rw [stage1SocialCost_apply, noStorageSocialCost_apply]
  have hInv : (∑ k, θ k * optCapRV (θ k) pDelta w (Dp k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hCap k, mul_zero]
  rw [hInv, zero_add]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [systemSupplyCost_apply]
  have hMin : ∀ k, min (optCapRV (θ k) pDelta w (Dp k)) (Dp k ω) = 0 := fun k ↦ by
    rw [hCap k, min_eq_left (hDp k ω)]
  congr 1; simp only [hMin, sub_zero, add_zero]

/-- At `pDelta = 0` under `0 ≤ θ k` and nonnegative peak demands, `stage1SocialCost` equals
`noStorageSocialCost`. -/
theorem stage1SocialCost_zero (α β γ Hp Ho : ℝ) {θ : K → ℝ} (w : Ω → ℝ) {Dp : K → Ω → ℝ}
    (Do : K → Ω → ℝ) (hθ : ∀ k, 0 ≤ θ k) (hDp : ∀ k ω, 0 ≤ Dp k ω) :
    stage1SocialCost α β γ Hp Ho θ w Dp Do 0 = noStorageSocialCost α β γ Hp Ho w Dp Do :=
  stage1SocialCost_eq_noStorageSocialCost_of_forall_le α β γ Hp Ho w Do hθ hDp

end Stage1Cost

/-! ### 2. Union threshold set and step-wise constancy of social cost -/

section StepwiseSocialCost

variable {K Ω : Type*} [Fintype K] [Fintype Ω]

/-- Union threshold price-spread finset `{0} ∪ ⋃ k, thresholdFinsetRV (θ k) w (Dp k)`. -/
noncomputable def allThresholdsFinset (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) : Finset ℝ :=
  insert 0 (Finset.univ.biUnion fun k ↦ thresholdFinsetRV (θ k) w (Dp k))

theorem allThresholdsFinset_def (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    allThresholdsFinset θ w Dp =
      insert 0 (Finset.univ.biUnion fun k ↦ thresholdFinsetRV (θ k) w (Dp k)) := by rfl
@[simp, grind =] theorem allThresholdsFinset_apply (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    allThresholdsFinset θ w Dp =
      insert 0 (Finset.univ.biUnion fun k ↦ thresholdFinsetRV (θ k) w (Dp k)) := by rfl

/-- Zero belongs to `allThresholdsFinset θ w Dp`. -/
theorem zero_mem_allThresholdsFinset (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    (0 : ℝ) ∈ allThresholdsFinset θ w Dp := by
  rw [allThresholdsFinset_apply]; exact Finset.mem_insert_self 0 _

/-- Each type's `thresholdFinsetRV` is contained in `allThresholdsFinset θ w Dp`. -/
theorem subset_allThresholdsFinset (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) (k : K) :
    thresholdFinsetRV (θ k) w (Dp k) ⊆ allThresholdsFinset θ w Dp := fun _ ht ↦ by
  rw [allThresholdsFinset_apply]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ht⟩)

private lemma nonneg_of_mem_allThresholdsFinset {θ : K → ℝ} (w : Ω → ℝ) (Dp : K → Ω → ℝ)
    (hθ : ∀ k, 0 ≤ θ k) {t : ℝ} (ht : t ∈ allThresholdsFinset θ w Dp) : 0 ≤ t := by
  rw [allThresholdsFinset_apply, Finset.mem_insert, Finset.mem_biUnion] at ht
  rcases ht with rfl | ⟨k, _, htk⟩
  · exact le_rfl
  · rw [thresholdFinsetRV_apply, discreteThresholdFinset_apply, Finset.mem_insert,
      Finset.mem_image] at htk
    rcases htk with rfl | ⟨m, _, rfl⟩
    · exact le_rfl
    · rw [discreteThreshold_apply]
      exact div_nonneg (hθ k) (tailProb_pos (sortedPeakProb_pos w (Dp k)) m).le

/-- `allThresholdsFinset θ w Dp` contains at most `Fintype.card K * Fintype.card Ω + 1` points. -/
theorem card_allThresholdsFinset_le (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    (allThresholdsFinset θ w Dp).card ≤ Fintype.card K * Fintype.card Ω + 1 := by
  have hEq : allThresholdsFinset θ w Dp = insert 0 (Finset.univ.biUnion fun k ↦
      Finset.univ.image (discreteThreshold (θ k) (sortedPeakProb w (Dp k)))) := by
    ext x
    simp only [allThresholdsFinset_apply, thresholdFinsetRV_apply, discreteThresholdFinset_apply,
      Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨by rintro (rfl | ⟨k, rfl | hx⟩); exacts [Or.inl rfl, Or.inl rfl, Or.inr ⟨k, hx⟩],
      by rintro (rfl | ⟨k, hx⟩); exacts [Or.inl rfl, Or.inr ⟨k, Or.inr hx⟩]⟩
  rw [hEq]; refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine Finset.card_biUnion_le.trans ?_
  calc
    (∑ k : K, (Finset.univ.image (discreteThreshold (θ k) (sortedPeakProb w (Dp k)))).card) ≤
        ∑ _k : K, Fintype.card Ω := Finset.sum_le_sum fun k _ ↦
      Finset.card_image_le.trans (by simpa using sortedCard_le w (Dp k))
    _ = Fintype.card K * Fintype.card Ω := by simp

/-- Step-wise constancy of `optCapRV` when `0 < θ` and `(thresholdFinsetRV θ w Dp).erase 0` is
disjoint from `Set.Ico p₁ p₂`. -/
theorem optCapRV_eq_of_disjoint_Ico {θ p₁ p₂ : ℝ} {w : Ω → ℝ} (Dp : Ω → ℝ)
    (hw : Optimization.IsProbWeights w) (hθ : 0 < θ) (hp : p₁ ≤ p₂)
    (hDisj : ∀ t ∈ (thresholdFinsetRV θ w Dp).erase 0, t ∉ Set.Ico p₁ p₂) :
    optCapRV θ p₁ w Dp = optCapRV θ p₂ w Dp := by
  let hM := sortedCard_pos hw Dp
  let ρ := sortedPeakProb w Dp
  have hMemErase : ∀ m, discreteThreshold θ ρ m ∈ (thresholdFinsetRV θ w Dp).erase 0 := fun m ↦ by
    rw [Finset.mem_erase, thresholdFinsetRV_apply, discreteThresholdFinset_apply]
    exact ⟨(discreteThreshold_pos hθ (sortedPeakProb_pos w Dp) m).ne',
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m))⟩
  have hIff : ∀ m, discreteThreshold θ ρ m < p₁ ↔ discreteThreshold θ ρ m < p₂ := fun m ↦
    ⟨fun hLt ↦ hLt.trans_le hp, fun hLt ↦ by
      by_contra hNotLt; exact hDisj _ (hMemErase m) ⟨not_lt.mp hNotLt, hLt⟩⟩
  have hθIff : p₁ ≤ θ ↔ p₂ ≤ θ := by
    have h0 := hIff ⟨0, hM⟩
    rw [discreteThreshold_zero hM θ (sum_sortedPeakProb_eq_one hw Dp)] at h0
    exact not_lt.symm.trans (not_congr h0 |>.trans not_lt)
  rw [optCapRV_apply, optCapRV_apply, optCapTable_apply, optCapTable_apply]
  by_cases hp₁ : p₁ ≤ θ
  · simp [hp₁, hθIff.mp hp₁]
  · have hp₂ : ¬ p₂ ≤ θ := fun h ↦ hp₁ (hθIff.mpr h)
    have hFilterEq : Finset.univ.filter (fun m ↦ discreteThreshold θ ρ m < p₁) =
        Finset.univ.filter (fun m ↦ discreteThreshold θ ρ m < p₂) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hIff m
    simp only [hp₁, hp₂, ↓reduceIte]; rw [hFilterEq]

private lemma optCapRV_eq_of_disjoint_Ico_nonneg {θ p₁ p₂ : ℝ} {w : Ω → ℝ} (Dp : Ω → ℝ)
    (hw : Optimization.IsProbWeights w) (hθ : 0 ≤ θ) (hp : p₁ ≤ p₂)
    (hDisj : ∀ t ∈ thresholdFinsetRV θ w Dp, t ∉ Set.Ico p₁ p₂) :
    optCapRV θ p₁ w Dp = optCapRV θ p₂ w Dp := by
  rcases eq_or_lt_of_le hθ with rfl | hθPos
  · have h0NotMem : (0 : ℝ) ∉ Set.Ico p₁ p₂ := hDisj 0 (zero_mem_thresholdFinsetRV 0 w Dp)
    by_cases hp₂ : p₂ ≤ 0
    · rw [optCapRV_eq_zero_of_le w Dp (hp.trans hp₂), optCapRV_eq_zero_of_le w Dp hp₂]
    · have hp₂Pos : 0 < p₂ := lt_of_not_ge hp₂
      have hp₁Pos : 0 < p₁ := lt_of_not_ge fun hp₁Le ↦ h0NotMem ⟨hp₁Le, hp₂Pos⟩
      have hFilter : ∀ {p : ℝ}, 0 < p →
          Finset.univ.filter (fun m ↦ discreteThreshold 0 (sortedPeakProb w Dp) m < p) =
            Finset.univ := fun hp ↦ by ext m; simp [discreteThreshold_apply, hp]
      rw [optCapRV_apply, optCapRV_apply, optCapTable_apply, optCapTable_apply]
      simp only [not_le_of_gt hp₁Pos, not_le_of_gt hp₂Pos, ↓reduceIte,
        hFilter hp₁Pos, hFilter hp₂Pos]
  · exact optCapRV_eq_of_disjoint_Ico Dp hw hθPos hp fun t ht ↦
      hDisj t (Finset.mem_of_mem_erase ht)

/-- Step-wise constancy of `stage1SocialCost` when `∀ k, 0 < θ k` and no nonzero threshold in
`allThresholdsFinset θ w Dp` lies in `Set.Ico p₁ p₂`. -/
theorem stage1SocialCost_eq_of_disjoint_Ico (α β γ Hp Ho : ℝ) {θ : K → ℝ} {w : Ω → ℝ}
    (Dp Do : K → Ω → ℝ) {p₁ p₂ : ℝ} (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 < θ k)
    (hp : p₁ ≤ p₂) (hDisj : ∀ t ∈ (allThresholdsFinset θ w Dp).erase 0, t ∉ Set.Ico p₁ p₂) :
    stage1SocialCost α β γ Hp Ho θ w Dp Do p₁ = stage1SocialCost α β γ Hp Ho θ w Dp Do p₂ := by
  have hCap : ∀ k, optCapRV (θ k) p₁ w (Dp k) = optCapRV (θ k) p₂ w (Dp k) := fun k ↦
    optCapRV_eq_of_disjoint_Ico (Dp k) hw (hθ k) hp fun t ht ↦ hDisj t <| by
      rw [Finset.mem_erase] at ht ⊢; exact ⟨ht.1, subset_allThresholdsFinset θ w Dp k ht.2⟩
  simp only [stage1SocialCost_apply, hCap]

private lemma stage1SocialCost_eq_of_disjoint_Ico_nonneg (α β γ Hp Ho : ℝ) {θ : K → ℝ}
    {w : Ω → ℝ} (Dp Do : K → Ω → ℝ) {p₁ p₂ : ℝ} (hw : Optimization.IsProbWeights w)
    (hθ : ∀ k, 0 ≤ θ k) (hp : p₁ ≤ p₂)
    (hDisj : ∀ t ∈ allThresholdsFinset θ w Dp, t ∉ Set.Ico p₁ p₂) :
    stage1SocialCost α β γ Hp Ho θ w Dp Do p₁ = stage1SocialCost α β γ Hp Ho θ w Dp Do p₂ := by
  have hCap : ∀ k, optCapRV (θ k) p₁ w (Dp k) = optCapRV (θ k) p₂ w (Dp k) := fun k ↦
    optCapRV_eq_of_disjoint_Ico_nonneg (Dp k) hw (hθ k) hp fun t ht ↦
      hDisj t (subset_allThresholdsFinset θ w Dp k ht)
  simp only [stage1SocialCost_apply, hCap]

/-- Strictly positive cardinality of `allThresholdsFinset θ w Dp`. -/
theorem card_allThresholdsFinset_pos (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    0 < (allThresholdsFinset θ w Dp).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_allThresholdsFinset θ w Dp⟩

/-- Strictly increasing enumeration of `allThresholdsFinset θ w Dp`. -/
noncomputable def sortedAllThresholds (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    Fin (allThresholdsFinset θ w Dp).card → ℝ := (allThresholdsFinset θ w Dp).orderEmbOfFin rfl

theorem sortedAllThresholds_def (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    sortedAllThresholds θ w Dp = ⇑((allThresholdsFinset θ w Dp).orderEmbOfFin rfl) := by rfl
theorem sortedAllThresholds_apply (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ)
    (r : Fin (allThresholdsFinset θ w Dp).card) :
    sortedAllThresholds θ w Dp r = (allThresholdsFinset θ w Dp).orderEmbOfFin rfl r := by rfl

/-- `sortedAllThresholds θ w Dp` is strictly increasing. -/
theorem strictMono_sortedAllThresholds (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    StrictMono (sortedAllThresholds θ w Dp) :=
  ((allThresholdsFinset θ w Dp).orderEmbOfFin rfl).strictMono

/-- Every value of `sortedAllThresholds θ w Dp` belongs to `allThresholdsFinset θ w Dp`. -/
theorem sortedAllThresholds_mem (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ)
    (r : Fin (allThresholdsFinset θ w Dp).card) :
    sortedAllThresholds θ w Dp r ∈ allThresholdsFinset θ w Dp :=
  Finset.orderEmbOfFin_mem (allThresholdsFinset θ w Dp) rfl r

private lemma exists_sortedAllThresholds_eq (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) {t : ℝ}
    (ht : t ∈ allThresholdsFinset θ w Dp) :
    ∃ u : Fin (allThresholdsFinset θ w Dp).card, sortedAllThresholds θ w Dp u = t := by
  let e := (allThresholdsFinset θ w Dp).orderIsoOfFin rfl
  refine ⟨e.symm ⟨t, ht⟩, ?_⟩; rw [sortedAllThresholds_apply, ← Finset.coe_orderIsoOfFin_apply]
  exact congr_arg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)

/-- `stage1SocialCost` is constant on every consecutive half-open threshold interval
`Set.Ioc (sortedAllThresholds θ w Dp r) (sortedAllThresholds θ w Dp r')`
where `r'.val = r.val + 1`. -/
theorem stage1SocialCost_const_on_Ioc (α β γ Hp Ho : ℝ) {θ : K → ℝ} {w : Ω → ℝ}
    (Dp Do : K → Ω → ℝ) (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 ≤ θ k)
    (r r' : Fin (allThresholdsFinset θ w Dp).card) (hr' : r'.val = r.val + 1) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Ioc (sortedAllThresholds θ w Dp r) (sortedAllThresholds θ w Dp r'))
    (hp₂ : p₂ ∈ Set.Ioc (sortedAllThresholds θ w Dp r) (sortedAllThresholds θ w Dp r')) :
    stage1SocialCost α β γ Hp Ho θ w Dp Do p₁ = stage1SocialCost α β γ Hp Ho θ w Dp Do p₂ := by
  have hEq : stage1SocialCost α β γ Hp Ho θ w Dp Do (min p₁ p₂) =
      stage1SocialCost α β γ Hp Ho θ w Dp Do (max p₁ p₂) := by
    refine stage1SocialCost_eq_of_disjoint_Ico_nonneg α β γ Hp Ho Dp Do hw hθ min_le_max ?_
    rintro t ht ⟨hxt, hty⟩; obtain ⟨u, rfl⟩ := exists_sortedAllThresholds_eq θ w Dp ht
    have hru : r < u := (strictMono_sortedAllThresholds θ w Dp).lt_iff_lt.mp
      ((lt_min hp₁.1 hp₂.1).trans_le hxt)
    have hur' : u < r' := (strictMono_sortedAllThresholds θ w Dp).lt_iff_lt.mp
      (hty.trans_le (max_le hp₁.2 hp₂.2))
    omega
  rcases le_total p₁ p₂ with h | h
  · rwa [min_eq_left h, max_eq_right h] at hEq
  · rw [min_eq_right h, max_eq_left h] at hEq; exact hEq.symm

/-- `stage1SocialCost` is constant on `Set.Ioi (sortedAllThresholds θ w Dp last)` above the
largest threshold price spread. -/
theorem stage1SocialCost_const_on_Ioi (α β γ Hp Ho : ℝ) {θ : K → ℝ} {w : Ω → ℝ}
    (Dp Do : K → Ω → ℝ) (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 ≤ θ k) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Ioi (sortedAllThresholds θ w Dp ⟨(allThresholdsFinset θ w Dp).card - 1,
      Nat.sub_lt (card_allThresholdsFinset_pos θ w Dp) zero_lt_one⟩))
    (hp₂ : p₂ ∈ Set.Ioi (sortedAllThresholds θ w Dp ⟨(allThresholdsFinset θ w Dp).card - 1,
      Nat.sub_lt (card_allThresholdsFinset_pos θ w Dp) zero_lt_one⟩)) :
    stage1SocialCost α β γ Hp Ho θ w Dp Do p₁ = stage1SocialCost α β γ Hp Ho θ w Dp Do p₂ := by
  let last : Fin (allThresholdsFinset θ w Dp).card := ⟨(allThresholdsFinset θ w Dp).card - 1,
    Nat.sub_lt (card_allThresholdsFinset_pos θ w Dp) zero_lt_one⟩
  have hEq : stage1SocialCost α β γ Hp Ho θ w Dp Do (min p₁ p₂) =
      stage1SocialCost α β γ Hp Ho θ w Dp Do (max p₁ p₂) := by
    refine stage1SocialCost_eq_of_disjoint_Ico_nonneg α β γ Hp Ho Dp Do hw hθ min_le_max ?_
    rintro t ht ⟨hxt, _⟩; obtain ⟨u, rfl⟩ := exists_sortedAllThresholds_eq θ w Dp ht
    have huLe : u ≤ last := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt u.isLt)
    linarith [lt_min hp₁ hp₂, (strictMono_sortedAllThresholds θ w Dp).monotone huLe]
  rcases le_total p₁ p₂ with h | h
  · rwa [min_eq_left h, max_eq_right h] at hEq
  · rw [min_eq_right h, max_eq_left h] at hEq; exact hEq.symm

end StepwiseSocialCost

/-! ### 3. Perturbed threshold search and global Stage-I attainment -/

section PerturbedSearch

/-- Minimum positive gap between distinct elements of `S : Finset ℝ` (or `1` if `S.card ≤ 1`). -/
noncomputable def minThresholdGap (S : Finset ℝ) : ℝ :=
  let gaps := ((S ×ˢ S).filter (fun p ↦ p.1 < p.2)).image (fun p ↦ p.2 - p.1)
  if hg : gaps.Nonempty then gaps.min' hg else 1

theorem minThresholdGap_def (S : Finset ℝ) : minThresholdGap S =
    let gaps := ((S ×ˢ S).filter (fun p ↦ p.1 < p.2)).image (fun p ↦ p.2 - p.1)
    if hg : gaps.Nonempty then gaps.min' hg else 1 := by rfl
@[simp, grind =] theorem minThresholdGap_apply (S : Finset ℝ) : minThresholdGap S =
    let gaps := ((S ×ˢ S).filter (fun p ↦ p.1 < p.2)).image (fun p ↦ p.2 - p.1)
    if hg : gaps.Nonempty then gaps.min' hg else 1 := by rfl

/-- `minThresholdGap S` is strictly positive for every `S : Finset ℝ`. -/
theorem minThresholdGap_pos (S : Finset ℝ) : 0 < minThresholdGap S := by
  rw [minThresholdGap_apply]; dsimp only; split_ifs with hg
  · have hMem := Finset.min'_mem _ hg
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hMem
    rcases hMem with ⟨⟨a, b⟩, ⟨_, hab⟩, hEq⟩; linarith
  · exact zero_lt_one

/-- Every ordered pair `x < y` in `S` has difference at least `minThresholdGap S`. -/
theorem minThresholdGap_le_sub {S : Finset ℝ} {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) :
    minThresholdGap S ≤ y - x := by
  rw [minThresholdGap_apply]; dsimp only
  set gaps := ((S ×ˢ S).filter (fun p ↦ p.1 < p.2)).image (fun p ↦ p.2 - p.1)
  have hMem : y - x ∈ gaps :=
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mk_mem_product hx hy, hxy⟩, rfl⟩
  have hg : gaps.Nonempty := ⟨y - x, hMem⟩
  simp only [hg, ↓reduceDIte]; exact Finset.min'_le gaps (y - x) hMem

variable {K Ω : Type*} [Fintype K] [Fintype Ω]

/-- Perturbed candidate price-spread finset `{p + ε | p ∈ allThresholdsFinset θ w Dp}`. -/
noncomputable def algCandidateFinset (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) (ε : ℝ) :
    Finset ℝ := (allThresholdsFinset θ w Dp).image (fun p ↦ p + ε)

theorem algCandidateFinset_def (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) (ε : ℝ) :
    algCandidateFinset θ w Dp ε = (allThresholdsFinset θ w Dp).image (fun p ↦ p + ε) := by rfl
@[simp, grind =] theorem algCandidateFinset_apply (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ)
    (ε : ℝ) :
    algCandidateFinset θ w Dp ε = (allThresholdsFinset θ w Dp).image (fun p ↦ p + ε) := by rfl

/-- `algCandidateFinset θ w Dp ε` is always nonempty. -/
theorem algCandidateFinset_nonempty (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) (ε : ℝ) :
    (algCandidateFinset θ w Dp ε).Nonempty := by
  rw [algCandidateFinset_apply]
  exact ⟨0 + ε, Finset.mem_image_of_mem _ (zero_mem_allThresholdsFinset θ w Dp)⟩

/-- `algCandidateFinset θ w Dp ε` has at most `Fintype.card K * Fintype.card Ω + 1` points. -/
theorem card_algCandidateFinset_le (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) (ε : ℝ) :
    (algCandidateFinset θ w Dp ε).card ≤ Fintype.card K * Fintype.card Ω + 1 := by
  rw [algCandidateFinset_apply]
  exact Finset.card_image_le.trans (card_allThresholdsFinset_le θ w Dp)

/-- Under `∀ k, 0 ≤ θ k` and `0 < ε`, every `q ∈ algCandidateFinset θ w Dp ε` is positive. -/
theorem pos_of_mem_algCandidateFinset {θ : K → ℝ} {w : Ω → ℝ} {Dp : K → Ω → ℝ} {ε q : ℝ}
    (hθ : ∀ k, 0 ≤ θ k) (hε0 : 0 < ε) (hq : q ∈ algCandidateFinset θ w Dp ε) : 0 < q := by
  rw [algCandidateFinset_apply, Finset.mem_image] at hq
  rcases hq with ⟨p, hp, rfl⟩; linarith [nonneg_of_mem_allThresholdsFinset w Dp hθ hp]

/-- When `0 < ε < minThresholdGap (allThresholdsFinset θ w Dp)`, every candidate
`q ∈ algCandidateFinset θ w Dp ε` avoids `allThresholdsFinset θ w Dp`. -/
theorem notMem_allThresholdsFinset_of_mem_algCandidateFinset {θ : K → ℝ} {w : Ω → ℝ}
    {Dp : K → Ω → ℝ} {ε q : ℝ} (hε0 : 0 < ε)
    (hεGap : ε < minThresholdGap (allThresholdsFinset θ w Dp))
    (hq : q ∈ algCandidateFinset θ w Dp ε) : q ∉ allThresholdsFinset θ w Dp := by
  rw [algCandidateFinset_apply, Finset.mem_image] at hq; rcases hq with ⟨p, hp, rfl⟩
  exact fun hMem ↦ by linarith [minThresholdGap_le_sub hp hMem (lt_add_of_pos_right p hε0)]

private lemma eq_optCapRV_of_isMinOn_of_notMem_thresholdFinsetRV {θ q c : ℝ} {w : Ω → ℝ}
    {Dp : Ω → ℝ} (hw : Optimization.IsProbWeights w) (hθ : 0 < θ) (hDp : ∀ ω, 0 ≤ Dp ω)
    (hq : q ∉ thresholdFinsetRV θ w Dp) (hc : c ∈ Set.Ici 0)
    (hMin : IsMinOn (rvStage2ReducedCost θ q w Dp) (Set.Ici 0) c) :
    c = optCapRV θ q w Dp := by
  let hM := sortedCard_pos hw Dp
  let d := sortedPeakVal w Dp
  let ρ := sortedPeakProb w Dp
  have hd0 : 0 ≤ d ⟨0, hM⟩ := sortedPeakVal_nonneg w hDp ⟨0, hM⟩
  have hdMono : Monotone d := (strictMono_sortedPeakVal w Dp).monotone
  have hPos : ∀ m, 0 < ρ m := sortedPeakProb_pos w Dp
  have hSum : ∑ m, ρ m = 1 := sum_sortedPeakProb_eq_one hw Dp
  have hNotThresh : ∀ m, q ≠ discreteThreshold θ ρ m := fun m hEq ↦ hq <| by
    rw [thresholdFinsetRV_apply, discreteThresholdFinset_apply, hEq]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  have hMinDisc : IsMinOn (discreteStage2ReducedCost θ q d ρ) (Set.Ici 0) c := by
    rw [isMinOn_iff] at hMin ⊢; intro y hy
    rw [← rvStage2ReducedCost_eq_discreteStage2ReducedCost θ q hw Dp,
      ← rvStage2ReducedCost_eq_discreteStage2ReducedCost θ q hw Dp]
    exact hMin y hy
  have hMinOpt : IsMinOn (discreteStage2ReducedCost θ q d ρ) (Set.Ici 0) (optCapRV θ q w Dp) := by
    rw [optCapRV_apply]; exact isMinOn_discreteStage2_optCapTable hM θ q hθ hd0 hdMono hPos hSum
  have hOptNonneg : optCapRV θ q w Dp ∈ Set.Ici 0 := optCapRV_nonneg θ q hw hDp
  rcases lt_trichotomy q θ with hLt | hEq | hGt
  · have hc0 := eq_zero_of_isMinOn_discreteStage2_of_lt hM hθ hd0 hdMono hPos hSum hLt hc hMinDisc
    exact hc0.trans (eq_zero_of_isMinOn_discreteStage2_of_lt hM hθ hd0 hdMono hPos hSum hLt
      hOptNonneg hMinOpt).symm
  · exact absurd (hEq.trans (discreteThreshold_zero hM θ hSum).symm) (hNotThresh ⟨0, hM⟩)
  · obtain ⟨m, hStrict | hEq⟩ := exists_discrete_regime_of_le hM hθ hPos hSum hGt.le
    · exact (eq_of_isMinOn_discreteStage2_of_strict_between m hd0 hdMono hPos hStrict.1 hStrict.2
        hc hMinDisc).trans (eq_of_isMinOn_discreteStage2_of_strict_between m hd0 hdMono hPos
        hStrict.1 hStrict.2 hOptNonneg hMinOpt).symm
    · exact absurd hEq (hNotThresh m)

/-- At every `q ∈ algCandidateFinset θ w Dp ε` with `0 < ε < minThresholdGap ...`, `optCapRV` is
the unique Stage-II minimizer of `rvStage2ReducedCost (θ k) q w (Dp k)` on `Set.Ici 0`. -/
theorem eq_optCapRV_of_isMinOn_of_mem_algCandidateFinset {θ : K → ℝ} {w : Ω → ℝ}
    {Dp : K → Ω → ℝ} {ε q c : ℝ} (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 < θ k)
    (hDp : ∀ k ω, 0 ≤ Dp k ω) (hε0 : 0 < ε)
    (hεGap : ε < minThresholdGap (allThresholdsFinset θ w Dp))
    (hq : q ∈ algCandidateFinset θ w Dp ε) (k : K) (hc : c ∈ Set.Ici 0)
    (hMin : IsMinOn (rvStage2ReducedCost (θ k) q w (Dp k)) (Set.Ici 0) c) :
    c = optCapRV (θ k) q w (Dp k) :=
  eq_optCapRV_of_isMinOn_of_notMem_thresholdFinsetRV hw (hθ k) (hDp k)
    (fun hMem ↦ notMem_allThresholdsFinset_of_mem_algCandidateFinset hε0 hεGap hq
      (subset_allThresholdsFinset θ w Dp k hMem)) hc hMin

private lemma exists_mem_algCandidateFinset_stage1SocialCost_eq_of_pos (α β γ Hp Ho : ℝ)
    {θ : K → ℝ} {w : Ω → ℝ} (Dp Do : K → Ω → ℝ) {ε p : ℝ} (hw : Optimization.IsProbWeights w)
    (hθ : ∀ k, 0 ≤ θ k) (hε0 : 0 < ε)
    (hεGap : ε < minThresholdGap (allThresholdsFinset θ w Dp)) (hp : 0 < p) :
    ∃ q ∈ algCandidateFinset θ w Dp ε,
      stage1SocialCost α β γ Hp Ho θ w Dp Do q = stage1SocialCost α β γ Hp Ho θ w Dp Do p := by
  let S := allThresholdsFinset θ w Dp
  let Slt := S.filter (fun u ↦ u < p)
  have hSlt : Slt.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨zero_mem_allThresholdsFinset θ w Dp, hp⟩⟩
  let t := Slt.max' hSlt
  have htMem : t ∈ S := (Finset.mem_filter.mp (Finset.max'_mem Slt hSlt)).1
  have htp : t < p := (Finset.mem_filter.mp (Finset.max'_mem Slt hSlt)).2
  let q := t + ε
  refine ⟨q, by rw [algCandidateFinset_apply]; exact Finset.mem_image_of_mem _ htMem, ?_⟩
  have hDisj : ∀ u ∈ S, u ∉ Set.Ico (min q p) (max q p) := by
    rintro u hu ⟨hLo, hHi⟩
    have htu : t < u := (lt_min (lt_add_of_pos_right t hε0) htp).trans_le hLo
    have hqu : q < u := by linarith [minThresholdGap_le_sub htMem hu htu]
    have hpu : p ≤ u := le_of_not_gt fun hLt ↦
      not_le_of_gt htu (Finset.le_max' Slt u (Finset.mem_filter.mpr ⟨hu, hLt⟩))
    exact not_le_of_gt hHi (max_le hqu.le hpu)
  rcases le_total q p with hqp | hpq
  · rw [min_eq_left hqp, max_eq_right hqp] at hDisj
    exact stage1SocialCost_eq_of_disjoint_Ico_nonneg α β γ Hp Ho Dp Do hw hθ hqp hDisj
  · rw [min_eq_right hpq, max_eq_left hpq] at hDisj
    exact (stage1SocialCost_eq_of_disjoint_Ico_nonneg α β γ Hp Ho Dp Do hw hθ hpq hDisj).symm

/-- Representative coverage: under `∀ k, 0 < θ k` and `0 < ε < minThresholdGap ...`, every
`p ∈ Set.Ici 0` attains the same `stage1SocialCost` as some `q ∈ algCandidateFinset θ w Dp ε`. -/
theorem exists_mem_algCandidateFinset_stage1SocialCost_eq (α β γ Hp Ho : ℝ) {θ : K → ℝ}
    {w : Ω → ℝ} (Dp Do : K → Ω → ℝ) {ε p : ℝ} (hw : Optimization.IsProbWeights w)
    (hθ : ∀ k, 0 < θ k) (hε0 : 0 < ε)
    (hεGap : ε < minThresholdGap (allThresholdsFinset θ w Dp)) (hp : p ∈ Set.Ici 0) :
    ∃ q ∈ algCandidateFinset θ w Dp ε,
      stage1SocialCost α β γ Hp Ho θ w Dp Do q = stage1SocialCost α β γ Hp Ho θ w Dp Do p := by
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hp) with rfl | hpPos
  · refine ⟨0 + ε, by
      rw [algCandidateFinset_apply]
      exact Finset.mem_image_of_mem _ (zero_mem_allThresholdsFinset θ w Dp), ?_⟩
    symm
    refine stage1SocialCost_eq_of_disjoint_Ico α β γ Hp Ho Dp Do hw hθ (by linarith) ?_
    rintro u hu ⟨_, huLt⟩
    obtain ⟨hne0, huMem⟩ := Finset.mem_erase.mp hu
    have huPos : 0 < u :=
      lt_of_le_of_ne (nonneg_of_mem_allThresholdsFinset w Dp (fun k ↦ (hθ k).le) huMem) hne0.symm
    linarith [minThresholdGap_le_sub (zero_mem_allThresholdsFinset θ w Dp) huMem huPos]
  · exact exists_mem_algCandidateFinset_stage1SocialCost_eq_of_pos α β γ Hp Ho Dp Do hw
      (fun k ↦ (hθ k).le) hε0 hεGap hpPos

/-- Any minimizer `pStar` of `stage1SocialCost` over `algCandidateFinset θ w Dp ε`
(`0 < ε < minThresholdGap ...`) globally minimizes `stage1SocialCost` over `Set.Ici 0`. -/
theorem isMinOn_stage1SocialCost_of_mem_algCandidateFinset (α β γ Hp Ho : ℝ) {θ : K → ℝ}
    {w : Ω → ℝ} (Dp Do : K → Ω → ℝ) {ε pStar : ℝ} (hw : Optimization.IsProbWeights w)
    (hθ : ∀ k, 0 < θ k) (hε0 : 0 < ε)
    (hεGap : ε < minThresholdGap (allThresholdsFinset θ w Dp))
    (hpStar : pStar ∈ algCandidateFinset θ w Dp ε)
    (hMinFin : ∀ q ∈ algCandidateFinset θ w Dp ε,
      stage1SocialCost α β γ Hp Ho θ w Dp Do pStar ≤
        stage1SocialCost α β γ Hp Ho θ w Dp Do q) :
    pStar ∈ Set.Ici 0 ∧ IsMinOn (stage1SocialCost α β γ Hp Ho θ w Dp Do) (Set.Ici 0) pStar := by
  refine ⟨(pos_of_mem_algCandidateFinset (fun k ↦ (hθ k).le) hε0 hpStar).le,
    isMinOn_iff.mpr fun p hp ↦ ?_⟩
  obtain ⟨q, hqMem, hqEq⟩ :=
    exists_mem_algCandidateFinset_stage1SocialCost_eq α β γ Hp Ho Dp Do hw hθ hε0 hεGap hp
  exact (hMinFin q hqMem).trans_eq hqEq

/-- Canonical perturbation step size `minThresholdGap (allThresholdsFinset θ w Dp) / 2`. -/
noncomputable def ptCanonicalStep (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) : ℝ :=
  minThresholdGap (allThresholdsFinset θ w Dp) / 2

theorem ptCanonicalStep_def (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    ptCanonicalStep θ w Dp = minThresholdGap (allThresholdsFinset θ w Dp) / 2 := by rfl
@[simp, grind =] theorem ptCanonicalStep_apply (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    ptCanonicalStep θ w Dp = minThresholdGap (allThresholdsFinset θ w Dp) / 2 := by rfl

/-- `ptCanonicalStep θ w Dp` is strictly positive. -/
theorem ptCanonicalStep_pos (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    0 < ptCanonicalStep θ w Dp := by
  rw [ptCanonicalStep_apply]; exact half_pos (minThresholdGap_pos _)

/-- `ptCanonicalStep θ w Dp` is strictly below `minThresholdGap (allThresholdsFinset θ w Dp)`. -/
theorem ptCanonicalStep_lt_minThresholdGap (θ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    ptCanonicalStep θ w Dp < minThresholdGap (allThresholdsFinset θ w Dp) := by
  rw [ptCanonicalStep_apply]; exact half_lt_self (minThresholdGap_pos _)

/-- Canonical Stage-I optimal price spread minimizing `stage1SocialCost` over
`algCandidateFinset θ w Dp (ptCanonicalStep θ w Dp)`. -/
noncomputable def stage1OptPrice (α β γ Hp Ho : ℝ) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : K → Ω → ℝ) : ℝ :=
  ((algCandidateFinset θ w Dp (ptCanonicalStep θ w Dp)).exists_min_image
    (stage1SocialCost α β γ Hp Ho θ w Dp Do)
    (algCandidateFinset_nonempty θ w Dp (ptCanonicalStep θ w Dp))).choose

theorem stage1OptPrice_def (α β γ Hp Ho : ℝ) (θ : K → ℝ) (w : Ω → ℝ) (Dp Do : K → Ω → ℝ) :
    stage1OptPrice α β γ Hp Ho θ w Dp Do =
      ((algCandidateFinset θ w Dp (ptCanonicalStep θ w Dp)).exists_min_image
        (stage1SocialCost α β γ Hp Ho θ w Dp Do)
        (algCandidateFinset_nonempty θ w Dp (ptCanonicalStep θ w Dp))).choose := by rfl

/-- `stage1OptPrice` belongs to `algCandidateFinset θ w Dp (ptCanonicalStep θ w Dp)`. -/
theorem stage1OptPrice_mem_algCandidateFinset (α β γ Hp Ho : ℝ) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : K → Ω → ℝ) :
    stage1OptPrice α β γ Hp Ho θ w Dp Do ∈
      algCandidateFinset θ w Dp (ptCanonicalStep θ w Dp) :=
  ((algCandidateFinset θ w Dp (ptCanonicalStep θ w Dp)).exists_min_image
    (stage1SocialCost α β γ Hp Ho θ w Dp Do)
    (algCandidateFinset_nonempty θ w Dp (ptCanonicalStep θ w Dp))).choose_spec.1

/-- `stage1OptPrice` is nonnegative whenever `∀ k, 0 ≤ θ k`. -/
theorem stage1OptPrice_nonneg (α β γ Hp Ho : ℝ) {θ : K → ℝ} (w : Ω → ℝ) (Dp Do : K → Ω → ℝ)
    (hθ : ∀ k, 0 ≤ θ k) : 0 ≤ stage1OptPrice α β γ Hp Ho θ w Dp Do :=
  (pos_of_mem_algCandidateFinset hθ (ptCanonicalStep_pos θ w Dp)
    (stage1OptPrice_mem_algCandidateFinset α β γ Hp Ho θ w Dp Do)).le

/-- Under `Optimization.IsProbWeights w` and `∀ k, 0 < θ k`, `stage1OptPrice` globally minimizes
`stage1SocialCost` over `Set.Ici 0`. -/
theorem isMinOn_stage1SocialCost_stage1OptPrice (α β γ Hp Ho : ℝ) {θ : K → ℝ} {w : Ω → ℝ}
    (Dp Do : K → Ω → ℝ) (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 < θ k) :
    IsMinOn (stage1SocialCost α β γ Hp Ho θ w Dp Do) (Set.Ici 0)
      (stage1OptPrice α β γ Hp Ho θ w Dp Do) := by
  have hSpec := ((algCandidateFinset θ w Dp (ptCanonicalStep θ w Dp)).exists_min_image
    (stage1SocialCost α β γ Hp Ho θ w Dp Do)
    (algCandidateFinset_nonempty θ w Dp (ptCanonicalStep θ w Dp))).choose_spec
  exact (isMinOn_stage1SocialCost_of_mem_algCandidateFinset α β γ Hp Ho Dp Do hw hθ
    (ptCanonicalStep_pos θ w Dp) (ptCanonicalStep_lt_minThresholdGap θ w Dp)
    hSpec.1 hSpec.2).2

/-- Global Stage-I attainment under nonnegative storage costs `∀ k, 0 ≤ θ k`. -/
theorem exists_isMinOn_stage1SocialCost_of_nonneg_cost (α β γ Hp Ho : ℝ) {θ : K → ℝ} {w : Ω → ℝ}
    (Dp Do : K → Ω → ℝ) (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 ≤ θ k) :
    ∃ pStar ∈ Set.Ici 0, IsMinOn (stage1SocialCost α β γ Hp Ho θ w Dp Do) (Set.Ici 0) pStar := by
  let C : Finset ℝ := insert 0 (algCandidateFinset θ w Dp (ptCanonicalStep θ w Dp))
  obtain ⟨pStar, hpStarMem, hMinC⟩ := C.exists_min_image
    (stage1SocialCost α β γ Hp Ho θ w Dp Do) (Finset.insert_nonempty 0 _)
  have hpStarNonneg : pStar ∈ Set.Ici 0 := by
    rcases Finset.mem_insert.mp hpStarMem with rfl | hCand
    · exact le_rfl
    · exact (pos_of_mem_algCandidateFinset hθ (ptCanonicalStep_pos θ w Dp) hCand).le
  refine ⟨pStar, hpStarNonneg, isMinOn_iff.mpr fun p hp ↦ ?_⟩
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hp) with rfl | hpPos
  · exact hMinC 0 (Finset.mem_insert_self 0 _)
  · obtain ⟨q, hqMem, hqEq⟩ := exists_mem_algCandidateFinset_stage1SocialCost_eq_of_pos
      α β γ Hp Ho Dp Do hw hθ (ptCanonicalStep_pos θ w Dp)
      (ptCanonicalStep_lt_minThresholdGap θ w Dp) hpPos
    exact (hMinC q (Finset.mem_insert_of_mem hqMem)).trans_eq hqEq

end PerturbedSearch

/-! ### 4. Aggregate type demand and PI versus PT social costs -/

section InformationSchemes

/-- Aggregate demand `∑ i : I, if τ i = k then D i ω else 0` of type `k` in scenario `ω`. -/
noncomputable def aggTypeDemand {I K Ω : Type*} [Fintype I] (τ : I → K) (D : I → Ω → ℝ)
    (k : K) (ω : Ω) : ℝ := ∑ i : I, @ite ℝ (τ i = k) (Classical.propDecidable _) (D i ω) 0

theorem aggTypeDemand_def {I K Ω : Type*} [Fintype I] (τ : I → K) (D : I → Ω → ℝ) (k : K)
    (ω : Ω) : aggTypeDemand τ D k ω =
      ∑ i : I, @ite ℝ (τ i = k) (Classical.propDecidable _) (D i ω) 0 := by rfl
@[simp, grind =] theorem aggTypeDemand_apply {I K Ω : Type*} [Fintype I] (τ : I → K)
    (D : I → Ω → ℝ) (k : K) (ω : Ω) : aggTypeDemand τ D k ω =
      ∑ i : I, @ite ℝ (τ i = k) (Classical.propDecidable _) (D i ω) 0 := by rfl

/-- Nonnegativity of `aggTypeDemand` when individual user demands `D i ω` are nonnegative. -/
theorem aggTypeDemand_nonneg {I K Ω : Type*} [Fintype I] (τ : I → K) {D : I → Ω → ℝ}
    (hD : ∀ i ω, 0 ≤ D i ω) (k : K) (ω : Ω) : 0 ≤ aggTypeDemand τ D k ω := by
  classical rw [aggTypeDemand_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_; split_ifs; exacts [hD i ω, le_rfl]

/-- Summing `aggTypeDemand τ D k ω` over `k : K` recovers total system demand `∑ i : I, D i ω`. -/
theorem sum_aggTypeDemand_eq_sum {I K Ω : Type*} [Fintype I] [Fintype K] (τ : I → K)
    (D : I → Ω → ℝ) (ω : Ω) : ∑ k : K, aggTypeDemand τ D k ω = ∑ i : I, D i ω := by
  classical
  simp only [aggTypeDemand_apply]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp

variable {I K Ω : Type*} [Fintype I] [Fintype Ω]

/-- Actual social cost induced when users `i : I` respond optimally to price spread `pDelta`. -/
noncomputable def userInducedSocialCost (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : I → Ω → ℝ) (pDelta : ℝ) : ℝ :=
  stage1SocialCost α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do pDelta

theorem userInducedSocialCost_def (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : I → Ω → ℝ) (pDelta : ℝ) : userInducedSocialCost α β γ Hp Ho τ θ w Dp Do pDelta =
      stage1SocialCost α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do pDelta := by rfl
@[simp, grind =] theorem userInducedSocialCost_apply (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ)
    (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) (pDelta : ℝ) :
    userInducedSocialCost α β γ Hp Ho τ θ w Dp Do pDelta =
      stage1SocialCost α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do pDelta := by rfl

/-- Optimal social cost `sInf (userInducedSocialCost ... '' Set.Ici 0)` under scheme `PI`. -/
noncomputable def scPI (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : I → Ω → ℝ) : ℝ := sInf (userInducedSocialCost α β γ Hp Ho τ θ w Dp Do '' Set.Ici 0)

theorem scPI_def (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) :
    scPI α β γ Hp Ho τ θ w Dp Do =
      sInf (userInducedSocialCost α β γ Hp Ho τ θ w Dp Do '' Set.Ici 0) := by rfl
@[simp, grind =] theorem scPI_apply (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : I → Ω → ℝ) : scPI α β γ Hp Ho τ θ w Dp Do =
      sInf (userInducedSocialCost α β γ Hp Ho τ θ w Dp Do '' Set.Ici 0) := by rfl

/-- Global attainment of `userInducedSocialCost` on `Set.Ici 0` when `∀ k, 0 ≤ θ k`. -/
theorem exists_isMinOn_userInducedSocialCost (α β γ Hp Ho : ℝ) (τ : I → K) {θ : K → ℝ}
    {w : Ω → ℝ} (Dp Do : I → Ω → ℝ) (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 ≤ θ k) :
    ∃ pStar ∈ Set.Ici 0,
      IsMinOn (userInducedSocialCost α β γ Hp Ho τ θ w Dp Do) (Set.Ici 0) pStar := by
  rw [funext (userInducedSocialCost_apply α β γ Hp Ho τ θ w Dp Do)]
  exact exists_isMinOn_stage1SocialCost_of_nonneg_cost α β γ Hp Ho Dp Do hw (fun i ↦ hθ (τ i))

/-- When `pStar ∈ Set.Ici 0` minimizes `userInducedSocialCost` on `Set.Ici 0`, `scPI` equals its
value at `pStar`. -/
theorem scPI_eq_of_isMinOn (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : I → Ω → ℝ) {pStar : ℝ} (hpStar : pStar ∈ Set.Ici 0)
    (hMin : IsMinOn (userInducedSocialCost α β γ Hp Ho τ θ w Dp Do) (Set.Ici 0) pStar) :
    scPI α β γ Hp Ho τ θ w Dp Do = userInducedSocialCost α β γ Hp Ho τ θ w Dp Do pStar := by
  rw [scPI_apply]; refine IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ hpStar, ?_⟩
  rintro _ ⟨p, hp, rfl⟩; exact hMin hp

/-- For any `0 ≤ pDelta`, `scPI` is bounded above by `userInducedSocialCost ... pDelta` under
probability weights `w` and nonnegative storage costs. -/
theorem scPI_le_userInducedSocialCost (α β γ Hp Ho : ℝ) (τ : I → K) {θ : K → ℝ} {w : Ω → ℝ}
    (Dp Do : I → Ω → ℝ) {pDelta : ℝ} (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 ≤ θ k)
    (hp : 0 ≤ pDelta) :
    scPI α β γ Hp Ho τ θ w Dp Do ≤ userInducedSocialCost α β γ Hp Ho τ θ w Dp Do pDelta := by
  obtain ⟨pStar, hpStar, hMin⟩ := exists_isMinOn_userInducedSocialCost α β γ Hp Ho τ Dp Do hw hθ
  rw [scPI_eq_of_isMinOn α β γ Hp Ho τ θ w Dp Do hpStar hMin]; exact hMin hp

/-- Nonnegativity of `scPI` under nonnegative storage costs, weights, and demands. -/
theorem scPI_nonneg {α β γ Hp Ho : ℝ} (τ : I → K) {θ : K → ℝ} {w : Ω → ℝ} {Dp Do : I → Ω → ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 ≤ θ k)
    (hDp : ∀ i ω, 0 ≤ Dp i ω) (hDo : ∀ i ω, 0 ≤ Do i ω) :
    0 ≤ scPI α β γ Hp Ho τ θ w Dp Do := by
  obtain ⟨pStar, hpStar, hMin⟩ := exists_isMinOn_userInducedSocialCost α β γ Hp Ho τ Dp Do hw hθ
  rw [scPI_eq_of_isMinOn α β γ Hp Ho τ θ w Dp Do hpStar hMin, userInducedSocialCost_apply]
  exact stage1SocialCost_nonneg hα hβ hγ hHp hHo hw (fun i ↦ hθ (τ i)) hDp hDo pStar

end InformationSchemes

section TypeBasedScheme

variable {I K Ω : Type*} [Fintype I] [Fintype K] [Fintype Ω]

/-- Surrogate type-level Stage-I social cost optimized under type-based pricing (`PT`). -/
noncomputable def typeStage1SocialCost (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : I → Ω → ℝ) (pDelta : ℝ) : ℝ :=
  stage1SocialCost α β γ Hp Ho θ w (aggTypeDemand τ Dp) (aggTypeDemand τ Do) pDelta

theorem typeStage1SocialCost_def (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : I → Ω → ℝ) (pDelta : ℝ) : typeStage1SocialCost α β γ Hp Ho τ θ w Dp Do pDelta =
      stage1SocialCost α β γ Hp Ho θ w (aggTypeDemand τ Dp) (aggTypeDemand τ Do) pDelta := by rfl
@[simp, grind =] theorem typeStage1SocialCost_apply (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ)
    (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) (pDelta : ℝ) :
    typeStage1SocialCost α β γ Hp Ho τ θ w Dp Do pDelta =
      stage1SocialCost α β γ Hp Ho θ w (aggTypeDemand τ Dp) (aggTypeDemand τ Do) pDelta := by rfl

/-- Canonical Stage-I price spread selected by the type-based pricing scheme (`PT`). -/
noncomputable def ptOptPrice (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : I → Ω → ℝ) : ℝ :=
  stage1OptPrice α β γ Hp Ho θ w (aggTypeDemand τ Dp) (aggTypeDemand τ Do)

theorem ptOptPrice_def (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : I → Ω → ℝ) : ptOptPrice α β γ Hp Ho τ θ w Dp Do =
      stage1OptPrice α β γ Hp Ho θ w (aggTypeDemand τ Dp) (aggTypeDemand τ Do) := by rfl
@[simp, grind =] theorem ptOptPrice_apply (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : I → Ω → ℝ) : ptOptPrice α β γ Hp Ho τ θ w Dp Do =
      stage1OptPrice α β γ Hp Ho θ w (aggTypeDemand τ Dp) (aggTypeDemand τ Do) := by rfl

/-- `ptOptPrice` is nonnegative whenever `∀ k, 0 ≤ θ k`. -/
theorem ptOptPrice_nonneg (α β γ Hp Ho : ℝ) (τ : I → K) {θ : K → ℝ} (w : Ω → ℝ)
    (Dp Do : I → Ω → ℝ) (hθ : ∀ k, 0 ≤ θ k) : 0 ≤ ptOptPrice α β γ Hp Ho τ θ w Dp Do := by
  rw [ptOptPrice_apply]
  exact stage1OptPrice_nonneg α β γ Hp Ho w (aggTypeDemand τ Dp) (aggTypeDemand τ Do) hθ

/-- Under `Optimization.IsProbWeights w` and `∀ k, 0 < θ k`, `ptOptPrice` globally minimizes
`typeStage1SocialCost` over `Set.Ici 0`. -/
theorem isMinOn_typeStage1SocialCost_ptOptPrice (α β γ Hp Ho : ℝ) (τ : I → K) {θ : K → ℝ}
    {w : Ω → ℝ} (Dp Do : I → Ω → ℝ) (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 < θ k) :
    IsMinOn (typeStage1SocialCost α β γ Hp Ho τ θ w Dp Do) (Set.Ici 0)
      (ptOptPrice α β γ Hp Ho τ θ w Dp Do) := by
  rw [ptOptPrice_apply, isMinOn_iff]; intro p hp
  rw [typeStage1SocialCost_apply, typeStage1SocialCost_apply]
  exact isMinOn_stage1SocialCost_stage1OptPrice α β γ Hp Ho (aggTypeDemand τ Dp)
    (aggTypeDemand τ Do) hw hθ hp

/-- Realized user-level social cost induced by scheme `PT` at `ptOptPrice`. -/
noncomputable def scPT (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : I → Ω → ℝ) : ℝ :=
  userInducedSocialCost α β γ Hp Ho τ θ w Dp Do (ptOptPrice α β γ Hp Ho τ θ w Dp Do)

theorem scPT_def (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) :
    scPT α β γ Hp Ho τ θ w Dp Do =
      userInducedSocialCost α β γ Hp Ho τ θ w Dp Do (ptOptPrice α β γ Hp Ho τ θ w Dp Do) := by rfl
@[simp, grind =] theorem scPT_apply (α β γ Hp Ho : ℝ) (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : I → Ω → ℝ) : scPT α β γ Hp Ho τ θ w Dp Do =
      userInducedSocialCost α β γ Hp Ho τ θ w Dp Do (ptOptPrice α β γ Hp Ho τ θ w Dp Do) := by rfl

end TypeBasedScheme

end Papers.arxiv_2112_06358
