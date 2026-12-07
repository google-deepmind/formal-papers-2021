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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Social-Cost Comparison and Storage Investment Structure (`SO`, `PI`, and `PT`)

Formalization under standard Lean axioms of the social-cost ordering across type-based pricing
(`PT`), individual-based pricing (`PI`), and the centralized planner benchmark (`SO`), the
perfect positive within-type peak-demand correlation equivalence `PT = PI`, and the optimal
storage investment structures of `SO` and `PI` from Sections VI-A, VI-B1, VI-B2, and Appendix C
of Dongwei Zhao, Hao Wang, Jianwei Huang, and Xiaojun Lin, *"Time-of-use Pricing for Energy
Storage Investment"* (`arXiv:2112.06358v3`).

## Main declarations

* `scSO_le_userInducedSocialCost`, `scSO_le_scPI`, `scPI_le_userInducedSocialCost_of_nonneg`,
  `scPI_le_scPT`, `prop_social_cost_comparison`: social-cost inequalities `scSO ≤ scPI ≤ scPT`.
* `typeWeightSum`, `aggTypeDemand_eq_of_perfect_corr`,
  `userInducedSocialCost_eq_typeStage1SocialCost_of_perfect_corr`,
  `userInducedSocialCost_eq_scPI_of_isMinOn_typeStage1SocialCost`,
  `scPT_eq_scPI_of_perfect_corr`: lossless type aggregation under perfect positive within-type
  peak-demand correlation.
* `so_optimal_le_dMax`, `dMin_le_so_optimal_of_cost_lt`, `soInvestingUsers`, `soInvestingTypes`,
  `prop_so_investment_structure`: prefix type-investment property and three-class user partition
  under Benchmark `SO`.
* `piInvestingUsers`, `piInvestingTypes`, `pi_threshold_prefix_structure`, `optCapRV_pos_iff_lt`,
  `prop_pi_investment_structure`, `prop_pi_zero_lower_support_counterexample`,
  `so_pi_positive_support_witness`: unconditional price-threshold prefix structure,
  positive-investment structure under positive lower peak-demand support, two-user counterexample
  when `dMin = 0`, and positive-support witness.

## Source correspondence

* Section VI-A, Proposition 3 in
  `Appendix.tex`: `scSO_le_userInducedSocialCost`, `scSO_le_scPI`,
  `scPI_le_userInducedSocialCost_of_nonneg`, `scPI_le_scPT`, `prop_social_cost_comparison`.
* Section I-B, Section VI-B1, Appendix D.2 (Assumption A2), and Appendix F (Observation 4) in
  `Appendix.tex`: `typeWeightSum`,
  `aggTypeDemand_eq_of_perfect_corr`,
  `userInducedSocialCost_eq_typeStage1SocialCost_of_perfect_corr`,
  `scPT_eq_scPI_of_perfect_corr`.
* Section VI-B2, Proposition 4, Proposition 5, and Appendix C in `Appendix.tex`:
  `so_optimal_le_dMax`, `dMin_le_so_optimal_of_cost_lt`, `soInvestingUsers`, `soInvestingTypes`,
  `prop_so_investment_structure`, `piInvestingUsers`, `piInvestingTypes`,
  `pi_threshold_prefix_structure`, `prop_pi_investment_structure`,
  `prop_pi_zero_lower_support_counterexample`.

## Formalization Notes

* In `arXiv:2112.06358v3`, Section VI-B2, Proposition 5, the
  positive lower peak-demand support hypothesis `∀ i, 0 < dMin i` stated explicitly in
  Proposition 4 is omitted from the display statement of
  Proposition 5. Without `0 < dMin i`, a low-cost user whose peak demand takes value `0` with
  high probability can have `optCapRV (θ (τ i)) pDelta w (Dp i) = 0` even when `θ (τ i) < pDelta`,
  so the set of types with strictly positive storage investment need not form a prefix of the
  lowest-cost types (`prop_pi_zero_lower_support_counterexample`). We formalize both the
  unconditional price-threshold prefix structure (`pi_threshold_prefix_structure`) and
  Proposition 5 with `∀ i, 0 < dMin i` and `Function.Surjective τ` made explicit
  (`prop_pi_investment_structure`).
-/

public section

namespace Papers.arxiv_2112_06358

/-! ### 1. Social-cost comparison across `SO`, `PI`, and `PT` -/

section SocialCostComparison

variable {I K Ω : Type*} [Fintype I] [Fintype Ω]

/-- Every Stage-I price spread `pDelta` induces individual Stage-II capacities and Period-2
dispatches that are feasible for the centralized planner benchmark, so `scSO` never exceeds
`userInducedSocialCost ... pDelta`. -/
theorem scSO_le_userInducedSocialCost {α β γ Hp Ho : ℝ} (τ : I → K) {θ : K → ℝ} {w : Ω → ℝ}
    {Dp : I → Ω → ℝ} (Do : I → Ω → ℝ) (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 ≤ θ k) (hDp : ∀ i ω, 0 ≤ Dp i ω)
    (pDelta : ℝ) :
    scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do ≤
      userInducedSocialCost α β γ Hp Ho τ θ w Dp Do pDelta := by
  let c : I → ℝ := fun i ↦ optCapRV (θ (τ i)) pDelta w (Dp i)
  let s : Ω → I → ℝ := fun ω i ↦ min (c i) (Dp i ω)
  have hcNonneg : ∀ i, 0 ≤ c i := fun i ↦ optCapRV_nonneg (θ (τ i)) pDelta hw (hDp i)
  have hsFeas : ∀ ω, s ω ∈ soPeriod2Feasible c (fun i ↦ Dp i ω) := fun ω ↦
    mem_soPeriod2Feasible.mpr fun i ↦
      ⟨le_min (hcNonneg i) (hDp i ω), min_le_left _ _, min_le_right _ _⟩
  refine (scSO_le_of_feasible_dispatch hα hHp hHo hw (fun i ↦ hθ (τ i)) hDp
    (mem_soFeasible.mpr hcNonneg) hsFeas).trans_eq ?_
  rw [userInducedSocialCost_apply, stage1SocialCost_apply]
  congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [soPeriod2Cost_apply, systemSupplyCost_apply]

/-- Centralized planner optimal social cost `scSO` never exceeds individual-pricing optimal social
cost `scPI`. -/
theorem scSO_le_scPI {α β γ Hp Ho : ℝ} (τ : I → K) {θ : K → ℝ} {w : Ω → ℝ}
    {Dp : I → Ω → ℝ} (Do : I → Ω → ℝ) (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 ≤ θ k) (hDp : ∀ i ω, 0 ≤ Dp i ω) :
    scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do ≤ scPI α β γ Hp Ho τ θ w Dp Do := by
  obtain ⟨pStar, hpStar, hMin⟩ := exists_isMinOn_userInducedSocialCost α β γ Hp Ho τ Dp Do hw hθ
  rw [scPI_eq_of_isMinOn α β γ Hp Ho τ θ w Dp Do hpStar hMin]
  exact scSO_le_userInducedSocialCost τ Do hα hHp hHo hw hθ hDp pStar

/-- Individual-pricing optimal social cost `scPI` never exceeds the user-induced social cost at
any nonnegative candidate price spread `pPT ∈ Set.Ici 0`. -/
theorem scPI_le_userInducedSocialCost_of_nonneg (α β γ Hp Ho : ℝ) (τ : I → K) {θ : K → ℝ}
    {w : Ω → ℝ} (Dp Do : I → Ω → ℝ) {pPT : ℝ} (hw : Optimization.IsProbWeights w)
    (hθ : ∀ k, 0 ≤ θ k) (hpPT : pPT ∈ Set.Ici 0) :
    scPI α β γ Hp Ho τ θ w Dp Do ≤ userInducedSocialCost α β γ Hp Ho τ θ w Dp Do pPT :=
  scPI_le_userInducedSocialCost α β γ Hp Ho τ Dp Do hw hθ (Set.mem_Ici.mp hpPT)

/-- Individual-pricing optimal social cost `scPI` never exceeds type-based pricing social cost
`scPT`. -/
theorem scPI_le_scPT [Fintype K] (α β γ Hp Ho : ℝ) (τ : I → K) {θ : K → ℝ} {w : Ω → ℝ}
    (Dp Do : I → Ω → ℝ) (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 ≤ θ k) :
    scPI α β γ Hp Ho τ θ w Dp Do ≤ scPT α β γ Hp Ho τ θ w Dp Do := by
  rw [scPT_apply]
  exact scPI_le_userInducedSocialCost α β γ Hp Ho τ Dp Do hw hθ
    (ptOptPrice_nonneg α β γ Hp Ho τ w Dp Do hθ)

/-- Combined social-cost comparison `scSO ≤ scPI ≤ scPT` across centralized benchmark `SO`,
individual-based ToU pricing `PI`, and type-based ToU pricing `PT`. -/
theorem prop_social_cost_comparison [Fintype K] {α β γ Hp Ho : ℝ} (τ : I → K) {θ : K → ℝ}
    {w : Ω → ℝ} {Dp : I → Ω → ℝ} (Do : I → Ω → ℝ) (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 ≤ θ k) (hDp : ∀ i ω, 0 ≤ Dp i ω) :
    scSO α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do ≤ scPI α β γ Hp Ho τ θ w Dp Do ∧
      scPI α β γ Hp Ho τ θ w Dp Do ≤ scPT α β γ Hp Ho τ θ w Dp Do :=
  ⟨scSO_le_scPI τ Do hα hHp hHo hw hθ hDp, scPI_le_scPT α β γ Hp Ho τ Dp Do hw hθ⟩

end SocialCostComparison

/-! ### 2. Perfect positive within-type peak-demand correlation (`PT = PI`) -/

section PerfectCorrelation

/-- Sum of user demand-share weights `a i` assigned to storage type `k` under `τ : I → K`. -/
noncomputable def typeWeightSum {I K : Type*} [Fintype I] (τ : I → K) (a : I → ℝ) (k : K) : ℝ :=
  ∑ i : I, @ite ℝ (τ i = k) (Classical.propDecidable _) (a i) 0

theorem typeWeightSum_def {I K : Type*} [Fintype I] (τ : I → K) (a : I → ℝ) (k : K) :
    typeWeightSum τ a k =
      ∑ i : I, @ite ℝ (τ i = k) (Classical.propDecidable _) (a i) 0 := by rfl
@[simp, grind =] theorem typeWeightSum_apply {I K : Type*} [Fintype I] (τ : I → K) (a : I → ℝ)
    (k : K) :
    typeWeightSum τ a k =
      ∑ i : I, @ite ℝ (τ i = k) (Classical.propDecidable _) (a i) 0 := by rfl

/-- On a type carrier with decidable equality, `typeWeightSum τ a k` equals the sum of `a i` over
the fiber `Finset.univ.filter (fun i ↦ τ i = k)`. -/
theorem typeWeightSum_eq_sum_filter {I K : Type*} [Fintype I] [DecidableEq K] (τ : I → K)
    (a : I → ℝ) (k : K) :
    typeWeightSum τ a k = ∑ i ∈ Finset.univ.filter (fun i ↦ τ i = k), a i := by
  rw [typeWeightSum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl

private lemma sum_mul_comp_eq_sum_typeWeightSum {I K : Type*} [Fintype I] [Fintype K]
    (τ : I → K) (a : I → ℝ) (g : K → ℝ) :
    (∑ i : I, a i * g (τ i)) = ∑ k : K, typeWeightSum τ a k * g k := by
  classical
  have hFiber : ∀ k : K, typeWeightSum τ a k * g k =
      ∑ i : I, if τ i = k then a i * g (τ i) else 0 := fun k ↦ by
    rw [typeWeightSum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hτ; exacts [by rw [hτ], by rw [zero_mul]]
  simp_rw [hFiber]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- When each user's peak demand satisfies `Dp i ω = a i * DpBase (τ i) ω` with normalized
within-type shares `typeWeightSum τ a k = 1`, `aggTypeDemand τ Dp` recovers `DpBase`. -/
theorem aggTypeDemand_eq_of_perfect_corr {I K Ω : Type*} [Fintype I] {τ : I → K}
    {Dp : I → Ω → ℝ} {DpBase : K → Ω → ℝ} {a : I → ℝ}
    (haSum : ∀ k, typeWeightSum τ a k = 1)
    (hDpScale : ∀ i ω, Dp i ω = a i * DpBase (τ i) ω) (k : K) (ω : Ω) :
    aggTypeDemand τ Dp k ω = DpBase k ω := by
  rw [aggTypeDemand_apply]
  have hTerm : ∀ i : I,
      @ite ℝ (τ i = k) (Classical.propDecidable _) (Dp i ω) 0 =
        @ite ℝ (τ i = k) (Classical.propDecidable _) (a i) 0 * DpBase k ω := fun i ↦ by
    split_ifs with hτ; exacts [by rw [hDpScale i ω, hτ], by rw [zero_mul]]
  simp_rw [hTerm, ← Finset.sum_mul, ← typeWeightSum_apply, haSum k, one_mul]

/-- Under perfect positive within-type peak-demand correlation (`Dp i ω = a i * DpBase (τ i) ω`
with `0 ≤ a i` and `typeWeightSum τ a k = 1`), `userInducedSocialCost` coincides identically with
`typeStage1SocialCost` at every price spread `pDelta`. -/
theorem userInducedSocialCost_eq_typeStage1SocialCost_of_perfect_corr
    {I K Ω : Type*} [Fintype I] [Fintype K] [Fintype Ω] (α β γ Hp Ho : ℝ) {τ : I → K}
    (θ : K → ℝ) (w : Ω → ℝ) {Dp : I → Ω → ℝ} (Do : I → Ω → ℝ) {DpBase : K → Ω → ℝ}
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (haSum : ∀ k, typeWeightSum τ a k = 1)
    (hDpScale : ∀ i ω, Dp i ω = a i * DpBase (τ i) ω) (pDelta : ℝ) :
    userInducedSocialCost α β γ Hp Ho τ θ w Dp Do pDelta =
      typeStage1SocialCost α β γ Hp Ho τ θ w Dp Do pDelta := by
  have hAggDp : aggTypeDemand τ Dp = DpBase := by
    ext k ω; exact aggTypeDemand_eq_of_perfect_corr haSum hDpScale k ω
  have hCapScale : ∀ i : I, optCapRV (θ (τ i)) pDelta w (Dp i) =
      a i * optCapRV (θ (τ i)) pDelta w (DpBase (τ i)) := fun i ↦ by
    rw [funext (hDpScale i), optCapRV_smul_nonneg (θ (τ i)) pDelta w (DpBase (τ i)) (ha i)]
  rw [userInducedSocialCost_apply, typeStage1SocialCost_apply, hAggDp,
    stage1SocialCost_apply, stage1SocialCost_apply]
  have hInv : (∑ i : I, θ (τ i) * optCapRV (θ (τ i)) pDelta w (Dp i)) =
      ∑ k : K, θ k * optCapRV (θ k) pDelta w (DpBase k) := by
    have hStep : ∀ i : I, θ (τ i) * optCapRV (θ (τ i)) pDelta w (Dp i) =
        a i * (θ (τ i) * optCapRV (θ (τ i)) pDelta w (DpBase (τ i))) := fun i ↦ by
      rw [hCapScale i]; ring
    simp_rw [hStep]
    rw [sum_mul_comp_eq_sum_typeWeightSum τ a (fun k ↦ θ k * optCapRV (θ k) pDelta w (DpBase k))]
    simp_rw [haSum, one_mul]
  rw [hInv]; congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  congr 1
  rw [systemSupplyCost_apply, systemSupplyCost_apply, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hMinSum : (∑ i : I, min (optCapRV (θ (τ i)) pDelta w (Dp i)) (Dp i ω)) =
      ∑ k : K, min (optCapRV (θ k) pDelta w (DpBase k)) (DpBase k ω) := by
    have hMinUser : ∀ i : I, min (optCapRV (θ (τ i)) pDelta w (Dp i)) (Dp i ω) =
        a i * min (optCapRV (θ (τ i)) pDelta w (DpBase (τ i))) (DpBase (τ i) ω) := fun i ↦ by
      rw [hCapScale i, hDpScale i ω, mul_min_of_nonneg _ _ (ha i)]
    simp_rw [hMinUser]
    rw [sum_mul_comp_eq_sum_typeWeightSum τ a
      (fun k ↦ min (optCapRV (θ k) pDelta w (DpBase k)) (DpBase k ω))]
    simp_rw [haSum, one_mul]
  have hSumDp : (∑ i : I, Dp i ω) = ∑ k : K, DpBase k ω := by
    rw [← sum_aggTypeDemand_eq_sum τ Dp ω, hAggDp]
  rw [hMinSum, hSumDp, (sum_aggTypeDemand_eq_sum τ Do ω).symm]

/-- Under perfect positive within-type peak-demand correlation, any price spread `pPT ∈ Set.Ici 0`
globally minimizing `typeStage1SocialCost` over `Set.Ici 0` achieves `scPI`. -/
theorem userInducedSocialCost_eq_scPI_of_isMinOn_typeStage1SocialCost
    {I K Ω : Type*} [Fintype I] [Fintype K] [Fintype Ω] (α β γ Hp Ho : ℝ) {τ : I → K}
    (θ : K → ℝ) (w : Ω → ℝ) {Dp : I → Ω → ℝ} (Do : I → Ω → ℝ) {DpBase : K → Ω → ℝ}
    {a : I → ℝ} {pPT : ℝ} (ha : ∀ i, 0 ≤ a i) (haSum : ∀ k, typeWeightSum τ a k = 1)
    (hDpScale : ∀ i ω, Dp i ω = a i * DpBase (τ i) ω) (hpPT : pPT ∈ Set.Ici 0)
    (hMin : IsMinOn (typeStage1SocialCost α β γ Hp Ho τ θ w Dp Do) (Set.Ici 0) pPT) :
    userInducedSocialCost α β γ Hp Ho τ θ w Dp Do pPT = scPI α β γ Hp Ho τ θ w Dp Do := by
  have hEqFun : userInducedSocialCost α β γ Hp Ho τ θ w Dp Do =
      typeStage1SocialCost α β γ Hp Ho τ θ w Dp Do :=
    funext (userInducedSocialCost_eq_typeStage1SocialCost_of_perfect_corr α β γ Hp Ho θ w Do
      ha haSum hDpScale)
  have hMinUser : IsMinOn (userInducedSocialCost α β γ Hp Ho τ θ w Dp Do) (Set.Ici 0) pPT := by
    rwa [hEqFun]
  exact (scPI_eq_of_isMinOn α β γ Hp Ho τ θ w Dp Do hpPT hMinUser).symm

/-- Under perfect positive within-type peak-demand correlation, probability weights `w`, and
strictly positive storage costs `∀ k, 0 < θ k`, type-based pricing `PT` achieves the exact same
social cost as individual-based pricing `PI` (`scPT = scPI`). -/
theorem scPT_eq_scPI_of_perfect_corr
    {I K Ω : Type*} [Fintype I] [Fintype K] [Fintype Ω] (α β γ Hp Ho : ℝ) {τ : I → K}
    {θ : K → ℝ} {w : Ω → ℝ} {Dp : I → Ω → ℝ} (Do : I → Ω → ℝ) {DpBase : K → Ω → ℝ}
    {a : I → ℝ} (hw : Optimization.IsProbWeights w) (hθ : ∀ k, 0 < θ k)
    (ha : ∀ i, 0 ≤ a i) (haSum : ∀ k, typeWeightSum τ a k = 1)
    (hDpScale : ∀ i ω, Dp i ω = a i * DpBase (τ i) ω) :
    scPT α β γ Hp Ho τ θ w Dp Do = scPI α β γ Hp Ho τ θ w Dp Do := by
  rw [scPT_apply]
  exact userInducedSocialCost_eq_scPI_of_isMinOn_typeStage1SocialCost α β γ Hp Ho θ w Do
    ha haSum hDpScale (ptOptPrice_nonneg α β γ Hp Ho τ w Dp Do fun k ↦ (hθ k).le)
    (isMinOn_typeStage1SocialCost_ptOptPrice α β γ Hp Ho τ Dp Do hw hθ)

end PerfectCorrelation

/-! ### 3. Storage investment structure of Benchmark `SO` -/

section BenchmarkSOStructure

private lemma card_fin_filter_lt_of_le {K m : ℕ} (hm : m ≤ K) :
    (Finset.univ.filter (fun k : Fin K ↦ k.val < m)).card = m := by
  calc
    (Finset.univ.filter (fun k : Fin K ↦ k.val < m)).card = Fintype.card (Fin m) := by
      symm; refine Finset.card_bij
        (fun (i : Fin m) _ ↦ (⟨i.val, i.isLt.trans_le hm⟩ : Fin K))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h)) fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
    _ = m := Fintype.card_fin m

private lemma finset_eq_filter_lt_card_of_downward {K : ℕ} (S : Finset (Fin K))
    (hDown : ∀ ⦃a b : Fin K⦄, a < b → b ∈ S → a ∈ S) :
    S = Finset.univ.filter (fun k : Fin K ↦ k.val < S.card) := by
  let T := Finset.univ.filter (fun k : Fin K ↦ k.val < S.card)
  have hCardLeK : S.card ≤ K := (Finset.card_le_univ S).trans_eq (Fintype.card_fin K)
  refine Finset.eq_of_subset_of_card_le (fun b hb ↦ ?_) (card_fin_filter_lt_of_le hCardLeK).le
  let Lb := Finset.univ.filter (fun a : Fin K ↦ a ≤ b)
  have hLbSub : Lb ⊆ S := fun a ha ↦ by
    simp only [Lb, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases eq_or_lt_of_le ha with rfl | hLt; exacts [hb, hDown hLt hb]
  have hLbCard : Lb.card = b.val + 1 := by
    have hEqFilter : Lb = Finset.univ.filter (fun a : Fin K ↦ a.val < b.val + 1) := by
      ext a
      simp only [Lb, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff]
    rw [hEqFilter]; exact card_fin_filter_lt_of_le (Nat.succ_le_of_lt b.isLt)
  have hLe := Finset.card_le_card hLbSub
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, by omega⟩

/-- Under positive storage costs `0 < θ k` and upper peak-demand support bounds `Dp r ω ≤ dMax r`,
every Benchmark `SO` optimal capacity vector `cStar` satisfies `cStar i ∈ Set.Icc 0 (dMax i)`. -/
theorem so_optimal_le_dMax {I K Ω : Type*} [Fintype I] [Fintype Ω]
    {α β γ Hp Ho : ℝ} {τ : I → K} {θ : K → ℝ} {w : Ω → ℝ}
    {Dp Do : I → Ω → ℝ} {dMax cStar : I → ℝ}
    (hw : Optimization.IsProbWeights w) (hθPos : ∀ k, 0 < θ k)
    (hDpNonneg : ∀ r ω, 0 ≤ Dp r ω) (hDpHi : ∀ r ω, Dp r ω ≤ dMax r)
    (hcStar : cStar ∈ soFeasible I)
    (hMin : IsMinOn (soObjective α β γ Hp Ho (fun r ↦ θ (τ r)) w Dp Do) (soFeasible I) cStar)
    (i : I) :
    cStar i ∈ Set.Icc 0 (dMax i) := by
  have hcNonneg : ∀ r, 0 ≤ cStar r := mem_soFeasible.mp hcStar
  refine ⟨hcNonneg i, le_of_not_gt fun hGt ↦ ?_⟩
  rcases hw.nonempty with ⟨ω₀⟩
  let c' : I → ℝ := fun r ↦ min (cStar r) (dMax r)
  have hc'Feas : c' ∈ soFeasible I :=
    mem_soFeasible.mpr fun r ↦ le_min (hcNonneg r) ((hDpNonneg r ω₀).trans (hDpHi r ω₀))
  have hOpEq : (∑ ω, w ω * soPeriod2Value α β γ Hp Ho (fun r ↦ Dp r ω) (fun r ↦ Do r ω) c') =
      ∑ ω, w ω * soPeriod2Value α β γ Hp Ho (fun r ↦ Dp r ω) (fun r ↦ Do r ω) cStar :=
    Finset.sum_congr rfl fun ω _ ↦ by rw [soPeriod2Value_min_cap_eq (fun r ↦ hDpHi r ω)]
  have hInvLt : (∑ r, θ (τ r) * c' r) < ∑ r, θ (τ r) * cStar r := by
    refine Finset.sum_lt_sum
      (fun r _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (hθPos (τ r)).le)
      ⟨i, Finset.mem_univ i, ?_⟩
    change θ (τ i) * min (cStar i) (dMax i) < θ (τ i) * cStar i
    rw [min_eq_right hGt.le]; exact mul_lt_mul_of_pos_left hGt (hθPos (τ i))
  have hObjLt : soObjective α β γ Hp Ho (fun r ↦ θ (τ r)) w Dp Do c' <
      soObjective α β γ Hp Ho (fun r ↦ θ (τ r)) w Dp Do cStar := by
    rw [soObjective_apply, soObjective_apply, hOpEq]; linarith
  exact not_le_of_gt hObjLt (hMin hc'Feas)

/-- Marginal capacity-transfer optimality property of Benchmark `SO`: if user `i` invests positive
capacity `0 < cStar i` at an `SO`-optimal solution `cStar` and user `j` has strictly lower unit
storage cost `θ (τ j) < θ (τ i)`, then `cStar j` covers at least user `j`'s lower peak-demand
support `dMin j`. -/
theorem dMin_le_so_optimal_of_cost_lt {I K Ω : Type*} [Fintype I] [Fintype Ω]
    {α β γ Hp Ho : ℝ} {τ : I → K} {θ : K → ℝ} {w : Ω → ℝ}
    {Dp Do : I → Ω → ℝ} {dMin cStar : I → ℝ}
    (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho) (hw : Optimization.IsProbWeights w)
    (hdMinNonneg : ∀ r, 0 ≤ dMin r) (hDpLo : ∀ r ω, dMin r ≤ Dp r ω)
    (hcStar : cStar ∈ soFeasible I)
    (hMin : IsMinOn (soObjective α β γ Hp Ho (fun r ↦ θ (τ r)) w Dp Do) (soFeasible I) cStar)
    {i j : I} (hcPos : 0 < cStar i) (hCostLt : θ (τ j) < θ (τ i)) :
    dMin j ≤ cStar j := by
  classical
  by_contra hNotLe
  have hLt : cStar j < dMin j := lt_of_not_ge hNotLe
  have hne : i ≠ j := fun hEq ↦ (hEq ▸ hCostLt).false
  have hcNonneg : ∀ r, 0 ≤ cStar r := mem_soFeasible.mp hcStar
  have hDpNonneg : ∀ r ω, 0 ≤ Dp r ω := fun r ω ↦ (hdMinNonneg r).trans (hDpLo r ω)
  let ε : ℝ := min (cStar i) (dMin j - cStar j)
  have hεPos : 0 < ε := lt_min hcPos (sub_pos.mpr hLt)
  have hεLeI : ε ≤ cStar i := min_le_left _ _
  have hεLeJ : cStar j + ε ≤ dMin j := by linarith [min_le_right (cStar i) (dMin j - cStar j)]
  let c' : I → ℝ := fun r ↦
    if r = i then cStar i - ε else if r = j then cStar j + ε else cStar r
  have hc'Nonneg : ∀ r, 0 ≤ c' r := fun r ↦ by
    by_cases hri : r = i
    · subst hri; simp only [c', ↓reduceIte]; linarith
    · by_cases hrj : r = j
      · subst hrj; simp only [c', hri, ↓reduceIte]; linarith [hcNonneg r]
      · simp only [c', hri, hrj, ↓reduceIte]; exact hcNonneg r
  have hInvEq : (∑ r : I, θ (τ r) * c' r) =
      (∑ r : I, θ (τ r) * cStar r) - θ (τ i) * ε + θ (τ j) * ε := by
    have hPoint : ∀ r : I, θ (τ r) * c' r =
        θ (τ r) * cStar r - (if r = i then θ (τ i) * ε else 0) +
          (if r = j then θ (τ j) * ε else 0) := fun r ↦ by
      by_cases hri : r = i
      · subst hri; simp only [c', ↓reduceIte, hne]; ring
      · by_cases hrj : r = j
        · subst hrj; simp only [c', hri, ↓reduceIte]; ring
        · simp only [c', hri, hrj, ↓reduceIte]; ring
    simp_rw [hPoint]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  have hInvLt : (∑ r : I, θ (τ r) * c' r) < ∑ r : I, θ (τ r) * cStar r := by
    linarith [mul_pos (sub_pos.mpr hCostLt) hεPos]
  have hSumMinLe : ∀ ω : Ω,
      (∑ r : I, min (cStar r) (Dp r ω)) ≤ ∑ r : I, min (c' r) (Dp r ω) := fun ω ↦ by
    have hPointMin : ∀ r : I,
        min (cStar r) (Dp r ω) - (if r = i then ε else 0) + (if r = j then ε else 0) ≤
          min (c' r) (Dp r ω) := fun r ↦ by
      by_cases hri : r = i
      · subst hri; simp only [c', ↓reduceIte, hne, add_zero]
        exact le_min (by linarith [min_le_left (cStar r) (Dp r ω)])
          (by linarith [min_le_right (cStar r) (Dp r ω)])
      · by_cases hrj : r = j
        · subst hrj; simp only [c', hri, ↓reduceIte, sub_zero]
          rw [min_eq_left (hLt.le.trans (hDpLo r ω)), min_eq_left (hεLeJ.trans (hDpLo r ω))]
        · simp [c', hri, hrj]
    calc
      (∑ r : I, min (cStar r) (Dp r ω)) =
          ∑ r : I, (min (cStar r) (Dp r ω) - (if r = i then ε else 0) +
            (if r = j then ε else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']
        simp
      _ ≤ ∑ r : I, min (c' r) (Dp r ω) := Finset.sum_le_sum fun r _ ↦ hPointMin r
  have hOpLe : (∑ ω : Ω, w ω * soPeriod2Value α β γ Hp Ho (fun r ↦ Dp r ω) (fun r ↦ Do r ω) c') ≤
      ∑ ω : Ω, w ω * soPeriod2Value α β γ Hp Ho (fun r ↦ Dp r ω) (fun r ↦ Do r ω) cStar :=
    Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
      (soPeriod2Value_antitone_sum_min hcNonneg hc'Nonneg (fun r ↦ hDpNonneg r ω)
        hα hHp hHo (hSumMinLe ω)) (hw.nonneg ω)
  have hObjLt : soObjective α β γ Hp Ho (fun r ↦ θ (τ r)) w Dp Do c' <
      soObjective α β γ Hp Ho (fun r ↦ θ (τ r)) w Dp Do cStar := by
    rw [soObjective_apply, soObjective_apply]; linarith
  exact not_le_of_gt hObjLt (hMin (mem_soFeasible.mpr hc'Nonneg))

/-- Finset of users `{i : I | 0 < c i}` investing strictly positive storage capacity under `c`. -/
noncomputable def soInvestingUsers {I : Type*} [Fintype I] (c : I → ℝ) : Finset I :=
  Finset.univ.filter (fun i ↦ 0 < c i)

theorem soInvestingUsers_def {I : Type*} [Fintype I] (c : I → ℝ) :
    soInvestingUsers c = Finset.univ.filter (fun i ↦ 0 < c i) := by rfl
@[simp, grind =] theorem soInvestingUsers_apply {I : Type*} [Fintype I] (c : I → ℝ) :
    soInvestingUsers c = Finset.univ.filter (fun i ↦ 0 < c i) := by rfl

/-- Finset of storage types represented among users investing strictly positive capacity `c`. -/
noncomputable def soInvestingTypes {I K : Type*} [Fintype I] [DecidableEq K]
    (τ : I → K) (c : I → ℝ) : Finset K := (soInvestingUsers c).image τ

theorem soInvestingTypes_def {I K : Type*} [Fintype I] [DecidableEq K] (τ : I → K) (c : I → ℝ) :
    soInvestingTypes τ c = (soInvestingUsers c).image τ := by rfl
@[simp, grind =] theorem soInvestingTypes_apply {I K : Type*} [Fintype I] [DecidableEq K]
    (τ : I → K) (c : I → ℝ) : soInvestingTypes τ c = (soInvestingUsers c).image τ := by rfl

/-- Storage investment structure of Benchmark `SO`: when every user has positive lower peak-demand
support `0 < dMin i`, `dMin i ≤ Dp i ω ≤ dMax i`, storage type costs `θ : Fin K → ℝ` are positive
and strictly increasing, and `τ : I → Fin K` is surjective, the `M'` investing types at any
`SO`-optimal solution `cStar` satisfy `M' ≤ M`, form the prefix `{k : Fin K | k.val < M'}` of
lowest-cost types, and partition all users into full-support low-cost investors
(`[dMin i, dMax i]`), boundary-type users (`[0, dMax i]`), and zero-investment high-cost users. -/
theorem prop_so_investment_structure {I Ω : Type*} [Fintype I] [Fintype Ω] {K : ℕ}
    {α β γ Hp Ho : ℝ} {τ : I → Fin K} {θ : Fin K → ℝ} {w : Ω → ℝ}
    {Dp Do : I → Ω → ℝ} {dMin dMax cStar : I → ℝ}
    (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho) (hw : Optimization.IsProbWeights w)
    (hθPos : ∀ k, 0 < θ k) (hθMono : StrictMono θ) (hτ : Function.Surjective τ)
    (hdMinPos : ∀ i, 0 < dMin i) (hDpLo : ∀ i ω, dMin i ≤ Dp i ω)
    (hDpHi : ∀ i ω, Dp i ω ≤ dMax i) (hcStar : cStar ∈ soFeasible I)
    (hMin : IsMinOn (soObjective α β γ Hp Ho (fun i ↦ θ (τ i)) w Dp Do) (soFeasible I) cStar) :
    (soInvestingTypes τ cStar).card ≤ (soInvestingUsers cStar).card ∧
      soInvestingTypes τ cStar =
        Finset.univ.filter (fun k : Fin K ↦ k.val < (soInvestingTypes τ cStar).card) ∧
      ∀ i : I,
        ((τ i).val + 1 < (soInvestingTypes τ cStar).card →
          cStar i ∈ Set.Icc (dMin i) (dMax i)) ∧
        ((τ i).val + 1 = (soInvestingTypes τ cStar).card →
          cStar i ∈ Set.Icc 0 (dMax i)) ∧
        ((soInvestingTypes τ cStar).card ≤ (τ i).val → cStar i = 0) := by
  have hdMinNonneg : ∀ r, 0 ≤ dMin r := fun r ↦ (hdMinPos r).le
  have hDpNonneg : ∀ r ω, 0 ≤ Dp r ω := fun r ω ↦ (hdMinNonneg r).trans (hDpLo r ω)
  have hCardLe : (soInvestingTypes τ cStar).card ≤ (soInvestingUsers cStar).card := by
    rw [soInvestingTypes_apply]; exact Finset.card_image_le
  have hPrefix : soInvestingTypes τ cStar =
      Finset.univ.filter (fun k : Fin K ↦ k.val < (soInvestingTypes τ cStar).card) := by
    refine finset_eq_filter_lt_card_of_downward (soInvestingTypes τ cStar) ?_
    intro k₁ k₂ hkLt hk₂Mem
    rw [soInvestingTypes_apply, Finset.mem_image] at hk₂Mem ⊢
    rcases hk₂Mem with ⟨i₂, hi₂Mem, rfl⟩
    rw [soInvestingUsers_apply, Finset.mem_filter] at hi₂Mem
    obtain ⟨i₁, rfl⟩ := hτ k₁
    have hc₁Le := dMin_le_so_optimal_of_cost_lt hα hHp hHo hw hdMinNonneg hDpLo hcStar hMin
      hi₂Mem.2 (hθMono hkLt)
    refine ⟨i₁, ?_, rfl⟩
    rw [soInvestingUsers_apply]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, (hdMinPos i₁).trans_le hc₁Le⟩
  refine ⟨hCardLe, hPrefix, fun i ↦ ?_⟩
  have hiIcc0 := so_optimal_le_dMax hw hθPos hDpNonneg hDpHi hcStar hMin i
  refine ⟨fun hLow ↦ ?_, fun _ ↦ hiIcc0, fun hHigh ↦ ?_⟩
  · set M' := (soInvestingTypes τ cStar).card
    have hM'LeK : M' ≤ K :=
      (Finset.card_le_univ (soInvestingTypes τ cStar)).trans_eq (Fintype.card_fin K)
    let kTop : Fin K := ⟨M' - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hM'LeK⟩
    have hkTopMem : kTop ∈ soInvestingTypes τ cStar := by
      rw [hPrefix, Finset.mem_filter]
      exact ⟨Finset.mem_univ kTop, Nat.sub_lt (by omega) zero_lt_one⟩
    rw [soInvestingTypes_apply, Finset.mem_image] at hkTopMem
    rcases hkTopMem with ⟨iTop, hiTopMem, hτTop⟩
    rw [soInvestingUsers_apply, Finset.mem_filter] at hiTopMem
    have hτLt : τ i < τ iTop := by rw [hτTop, Fin.lt_def]; change (τ i).val < M' - 1; omega
    exact ⟨dMin_le_so_optimal_of_cost_lt hα hHp hHo hw hdMinNonneg hDpLo hcStar hMin hiTopMem.2
      (hθMono hτLt), hiIcc0.2⟩
  · refine le_antisymm (le_of_not_gt fun hcPos ↦ ?_) hiIcc0.1
    have hMem : τ i ∈ soInvestingTypes τ cStar := by
      rw [soInvestingTypes_apply]
      exact Finset.mem_image_of_mem τ
        (by rw [soInvestingUsers_apply]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcPos⟩)
    rw [hPrefix, Finset.mem_filter] at hMem; exact not_lt_of_ge hHigh hMem.2

end BenchmarkSOStructure

/-! ### 4. Storage investment structure of `PI` and `dMin = 0` counterexample -/

section PricingInvestmentStructure

/-- Finset of users investing strictly positive Stage-II capacity `optCapRV` at price spread
`pDelta`. -/
noncomputable def piInvestingUsers {I K Ω : Type*} [Fintype I] [Fintype Ω]
    (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ) (Dp : I → Ω → ℝ) (pDelta : ℝ) : Finset I :=
  Finset.univ.filter (fun i ↦ 0 < optCapRV (θ (τ i)) pDelta w (Dp i))

theorem piInvestingUsers_def {I K Ω : Type*} [Fintype I] [Fintype Ω]
    (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ) (Dp : I → Ω → ℝ) (pDelta : ℝ) :
    piInvestingUsers τ θ w Dp pDelta =
      Finset.univ.filter (fun i ↦ 0 < optCapRV (θ (τ i)) pDelta w (Dp i)) := by rfl
@[simp, grind =] theorem piInvestingUsers_apply {I K Ω : Type*} [Fintype I] [Fintype Ω]
    (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ) (Dp : I → Ω → ℝ) (pDelta : ℝ) :
    piInvestingUsers τ θ w Dp pDelta =
      Finset.univ.filter (fun i ↦ 0 < optCapRV (θ (τ i)) pDelta w (Dp i)) := by rfl

/-- Finset of storage types represented among users investing strictly positive Stage-II capacity
at price spread `pDelta`. -/
noncomputable def piInvestingTypes {I K Ω : Type*} [Fintype I] [DecidableEq K] [Fintype Ω]
    (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ) (Dp : I → Ω → ℝ) (pDelta : ℝ) : Finset K :=
  (piInvestingUsers τ θ w Dp pDelta).image τ

theorem piInvestingTypes_def {I K Ω : Type*} [Fintype I] [DecidableEq K] [Fintype Ω]
    (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ) (Dp : I → Ω → ℝ) (pDelta : ℝ) :
    piInvestingTypes τ θ w Dp pDelta = (piInvestingUsers τ θ w Dp pDelta).image τ := by rfl
@[simp, grind =] theorem piInvestingTypes_apply {I K Ω : Type*} [Fintype I] [DecidableEq K]
    [Fintype Ω] (τ : I → K) (θ : K → ℝ) (w : Ω → ℝ) (Dp : I → Ω → ℝ) (pDelta : ℝ) :
    piInvestingTypes τ θ w Dp pDelta = (piInvestingUsers τ θ w Dp pDelta).image τ := by rfl

/-- Unconditional ToU price-threshold prefix structure: for strictly increasing type costs
`θ : Fin K → ℝ`, probability weights `w`, peak-demand bounds `dMin i ≤ Dp i ω ≤ dMax i`, and any
price spread `pDelta`, the types satisfying `θ k < pDelta` form a prefix `{k | k.val < N'}`,
users in types `< N'` invest within `[dMin i, dMax i]`, and users in types `≥ N'` invest `0`. -/
theorem pi_threshold_prefix_structure {I Ω : Type*} [Fintype Ω] {K : ℕ}
    (τ : I → Fin K) {θ : Fin K → ℝ} {w : Ω → ℝ} {Dp : I → Ω → ℝ} {dMin dMax : I → ℝ}
    (hw : Optimization.IsProbWeights w) (hθMono : StrictMono θ)
    (hDpLo : ∀ i ω, dMin i ≤ Dp i ω) (hDpHi : ∀ i ω, Dp i ω ≤ dMax i) (pDelta : ℝ) :
    let S := Finset.univ.filter (fun k : Fin K ↦ θ k < pDelta)
    S = Finset.univ.filter (fun k : Fin K ↦ k.val < S.card) ∧
      ∀ i : I,
        ((τ i).val < S.card →
          optCapRV (θ (τ i)) pDelta w (Dp i) ∈ Set.Icc (dMin i) (dMax i)) ∧
        (S.card ≤ (τ i).val → optCapRV (θ (τ i)) pDelta w (Dp i) = 0) := by
  intro S
  have hPrefix : S = Finset.univ.filter (fun k : Fin K ↦ k.val < S.card) := by
    refine finset_eq_filter_lt_card_of_downward S fun k₁ k₂ hkLt hk₂Mem ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk₂Mem ⊢
    exact (hθMono hkLt).trans hk₂Mem
  refine ⟨hPrefix, fun i ↦ ⟨fun hLt ↦ ?_, fun hGe ↦ ?_⟩⟩
  · have hMem : τ i ∈ S := by rw [hPrefix]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLt⟩
    exact optCapRV_mem_Icc_of_gt hw (Finset.mem_filter.mp hMem).2 (hDpLo i) (hDpHi i)
  · have hNotMem : τ i ∉ S := by
      rw [hPrefix, Finset.mem_filter]; exact fun h ↦ not_lt_of_ge hGe h.2
    exact optCapRV_eq_zero_of_le w (Dp i)
      (not_lt.mp fun hLt ↦ hNotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLt⟩))

/-- Under a strictly positive lower peak-demand bound `0 < dMin` (`∀ ω, dMin ≤ Dp ω`) and
probability weights `w`, `optCapRV θ pDelta w Dp` is strictly positive if and only if
`θ < pDelta`. -/
theorem optCapRV_pos_iff_lt {Ω : Type*} [Fintype Ω] {θ pDelta dMin : ℝ} {w : Ω → ℝ}
    {Dp : Ω → ℝ} (hw : Optimization.IsProbWeights w) (hdMinPos : 0 < dMin)
    (hDpLo : ∀ ω, dMin ≤ Dp ω) :
    0 < optCapRV θ pDelta w Dp ↔ θ < pDelta := by
  refine ⟨fun hPos ↦ by_contra fun hNotLt ↦
    hPos.ne' (optCapRV_eq_zero_of_le w Dp (not_lt.mp hNotLt)), fun hLt ↦ ?_⟩
  have hUnivNe : (Finset.univ : Finset Ω).Nonempty := Finset.univ_nonempty_iff.mpr hw.nonempty
  have hDpHi : ∀ ω, Dp ω ≤ Finset.univ.sup' hUnivNe Dp :=
    fun ω ↦ Finset.le_sup' Dp (Finset.mem_univ ω)
  exact hdMinPos.trans_le (optCapRV_mem_Icc_of_gt hw hLt hDpLo hDpHi).1

/-- Storage investment structure under ToU pricing (`PI` and `PT`): when every user has positive
lower peak-demand support `0 < dMin i`, `dMin i ≤ Dp i ω ≤ dMax i`, `θ : Fin K → ℝ` is strictly
increasing, and `τ : I → Fin K` is surjective, the `N'` investing types at any price spread
`pDelta` satisfy `N' ≤ N`, form the prefix `{k : Fin K | k.val < N'}` of lowest-cost types, and
partition all users into `[dMin i, dMax i]` investors (`(τ i).val < N'`) and zero-investment
users (`N' ≤ (τ i).val`). -/
theorem prop_pi_investment_structure {I Ω : Type*} [Fintype I] [Fintype Ω] {K : ℕ}
    {τ : I → Fin K} {θ : Fin K → ℝ} {w : Ω → ℝ} {Dp : I → Ω → ℝ} {dMin dMax : I → ℝ}
    (hw : Optimization.IsProbWeights w) (hθMono : StrictMono θ) (hτ : Function.Surjective τ)
    (hdMinPos : ∀ i, 0 < dMin i) (hDpLo : ∀ i ω, dMin i ≤ Dp i ω)
    (hDpHi : ∀ i ω, Dp i ω ≤ dMax i) (pDelta : ℝ) :
    (piInvestingTypes τ θ w Dp pDelta).card ≤ (piInvestingUsers τ θ w Dp pDelta).card ∧
      piInvestingTypes τ θ w Dp pDelta =
        Finset.univ.filter
          (fun k : Fin K ↦ k.val < (piInvestingTypes τ θ w Dp pDelta).card) ∧
      ∀ i : I,
        ((τ i).val < (piInvestingTypes τ θ w Dp pDelta).card →
          optCapRV (θ (τ i)) pDelta w (Dp i) ∈ Set.Icc (dMin i) (dMax i)) ∧
        ((piInvestingTypes τ θ w Dp pDelta).card ≤ (τ i).val →
          optCapRV (θ (τ i)) pDelta w (Dp i) = 0) := by
  let S := Finset.univ.filter (fun k : Fin K ↦ θ k < pDelta)
  have hTypesEqS : piInvestingTypes τ θ w Dp pDelta = S := by
    ext k
    simp only [piInvestingTypes_apply, piInvestingUsers_apply, S, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hiPos, hEq⟩ ↦ hEq ▸ (optCapRV_pos_iff_lt hw (hdMinPos i) (hDpLo i)).mp hiPos,
      fun hkLt ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hτ k
    exact ⟨i, (optCapRV_pos_iff_lt hw (hdMinPos i) (hDpLo i)).mpr hkLt, rfl⟩
  have hCardLe :
      (piInvestingTypes τ θ w Dp pDelta).card ≤ (piInvestingUsers τ θ w Dp pDelta).card := by
    rw [piInvestingTypes_apply]; exact Finset.card_image_le
  obtain ⟨hSPrefix, hSClass⟩ := pi_threshold_prefix_structure τ hw hθMono hDpLo hDpHi pDelta
  rw [hTypesEqS]; exact ⟨hTypesEqS ▸ hCardLe, hSPrefix, hSClass⟩

/-! ### 5. Counterexample when `dMin = 0` and positive-support witness -/

private lemma isProbWeights_ce : Optimization.IsProbWeights (![9 / 10, 1 / 10] : Fin 2 → ℝ) := by
  rw [Optimization.isProbWeights_iff]
  refine ⟨fun ω ↦ by fin_cases ω <;> norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

private lemma counterexample_optCap_user0 (pDelta : ℝ) :
    let w : Fin 2 → ℝ := ![9 / 10, 1 / 10]
    let Dp0 : Fin 2 → ℝ := ![0, 10]
    (pDelta ≤ 10 → optCapRV 1 pDelta w Dp0 = 0) ∧
      (10 < pDelta → optCapRV 1 pDelta w Dp0 = 10) := by
  intro w Dp0
  have hw : Optimization.IsProbWeights w := isProbWeights_ce
  have hSupp : supportFinset w = Finset.univ := by
    ext ω; fin_cases ω <;> norm_num [supportFinset_apply, w]
  have hPeak : sortedPeakFinset w Dp0 = ({0, 10} : Finset ℝ) := by
    rw [sortedPeakFinset_apply, hSupp]; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton, Dp0]
    tauto
  have hCard : sortedCard w Dp0 = 2 := by rw [sortedCard_apply, hPeak]; norm_num
  let i₀ : Fin (sortedCard w Dp0) := ⟨0, by rw [hCard]; exact Nat.zero_lt_two⟩
  let i₁ : Fin (sortedCard w Dp0) := ⟨1, by rw [hCard]; exact Nat.one_lt_two⟩
  have hi₀Lt : i₀ < i₁ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  have hVal0 : sortedPeakVal w Dp0 i₀ = 0 := by
    have hMem0 := sortedPeakVal_mem w Dp0 i₀
    have hMem1 := sortedPeakVal_mem w Dp0 i₁
    have hLt := strictMono_sortedPeakVal w Dp0 hi₀Lt
    rw [hPeak] at hMem0 hMem1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMem0 hMem1
    rcases hMem0 with h0 | h0 <;> rcases hMem1 with h1 | h1 <;> linarith
  have hVal1 : sortedPeakVal w Dp0 i₁ = 10 := by
    have hMem1 := sortedPeakVal_mem w Dp0 i₁
    have hLt := strictMono_sortedPeakVal w Dp0 hi₀Lt
    rw [hPeak] at hMem1; simp only [Finset.mem_insert, Finset.mem_singleton] at hMem1
    rcases hMem1 with h1 | h1; exacts [by linarith, h1]
  have hProb0 : sortedPeakProb w Dp0 i₀ = 9 / 10 := by
    rw [sortedPeakProb_apply, hSupp, hVal0, Fin.sum_univ_two]; norm_num [w, Dp0]
  have hTail1 : tailProb (sortedPeakProb w Dp0) 1 = 1 / 10 := by
    have hRec := tailProb_eq_add_succ (sortedPeakProb w Dp0) i₀
    have hTail0 := tailProb_zero (sum_sortedPeakProb_eq_one hw Dp0)
    change tailProb (sortedPeakProb w Dp0) 0 =
      sortedPeakProb w Dp0 i₀ + tailProb (sortedPeakProb w Dp0) 1 at hRec
    linarith
  have hThresh0 : discreteThreshold 1 (sortedPeakProb w Dp0) i₀ = 1 :=
    discreteThreshold_zero (sortedCard_pos hw Dp0) 1 (sum_sortedPeakProb_eq_one hw Dp0)
  have hThresh1 : discreteThreshold 1 (sortedPeakProb w Dp0) i₁ = 10 := by
    rw [discreteThreshold_apply]; change 1 / tailProb (sortedPeakProb w Dp0) 1 = 10
    rw [hTail1]; norm_num
  refine ⟨fun hpLe10 ↦ ?_, fun hpGt10 ↦ ?_⟩
  · by_cases hpLe1 : pDelta ≤ 1
    · exact optCapRV_eq_zero_of_le w Dp0 hpLe1
    · rw [optCapRV_apply]
      exact (optCapTable_eq_of_Ioc (sortedCard_pos hw Dp0) (sortedPeakVal w Dp0)
        zero_lt_one (sortedPeakProb_pos w Dp0) (sum_sortedPeakProb_eq_one hw Dp0)
        i₀ i₁ rfl (by rw [hThresh0]; exact lt_of_not_ge hpLe1)
        (by rw [hThresh1]; exact hpLe10)).trans hVal0
  · rw [optCapRV_apply]
    let iLast : Fin (sortedCard w Dp0) :=
      ⟨sortedCard w Dp0 - 1, Nat.sub_lt (sortedCard_pos hw Dp0) zero_lt_one⟩
    have hLastEq : iLast = i₁ := Fin.ext (by change sortedCard w Dp0 - 1 = 1; rw [hCard])
    have hGtLast : discreteThreshold 1 (sortedPeakProb w Dp0) iLast < pDelta := by
      rw [hLastEq, hThresh1]; exact hpGt10
    refine (optCapTable_eq_last_of_gt (sortedCard_pos hw Dp0) (sortedPeakVal w Dp0)
      zero_lt_one (sortedPeakProb_pos w Dp0) (sum_sortedPeakProb_eq_one hw Dp0)
      hGtLast).trans ?_
    change sortedPeakVal w Dp0 iLast = 10; rw [hLastEq, hVal1]

private lemma counterexample_optCap_user1 (pDelta : ℝ) :
    let w : Fin 2 → ℝ := ![9 / 10, 1 / 10]
    let Dp1 : Fin 2 → ℝ := ![10, 10]
    (pDelta ≤ 2 → optCapRV 2 pDelta w Dp1 = 0) ∧
      (2 < pDelta → optCapRV 2 pDelta w Dp1 = 10) := by
  intro w Dp1
  refine ⟨fun hpLe ↦ optCapRV_eq_zero_of_le w Dp1 hpLe, fun hpGt ↦ ?_⟩
  have hMem := optCapRV_mem_Icc_of_gt (dMin := 10) (dMax := 10) (Dp := Dp1) isProbWeights_ce hpGt
    (fun ω ↦ by fin_cases ω <;> norm_num [Dp1]) (fun ω ↦ by fin_cases ω <;> norm_num [Dp1])
  exact le_antisymm hMem.2 hMem.1

private lemma counterexample_socialCost_eval {c0 c1 : ℝ}
    (hc0 : c0 = 0 ∨ c0 = 10) (hc1 : c1 = 0 ∨ c1 = 10) :
    let w : Fin 2 → ℝ := ![9 / 10, 1 / 10]
    let θ : Fin 2 → ℝ := ![1, 2]
    let Dp : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then ![0, 10] else ![10, 10]
    let Do : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let c : Fin 2 → ℝ := ![c0, c1]
    (∑ i : Fin 2, θ i * c i) +
      (∑ ω : Fin 2, w ω * systemSupplyCost 24 0 0 12 12 (fun i ↦ Dp i ω) (fun i ↦ Do i ω)
        (fun i ↦ min (c i) (Dp i ω))) =
      if c1 = 0 ∧ c0 = 0 then 260 else if c0 = 0 ∧ c1 = 10 then 240
      else if c0 = 10 ∧ c1 = 10 then 290 else 230 := by
  intro w θ Dp Do c
  have hPeriod : ∀ L : ℝ, periodSupplyCost 24 0 0 12 L = 2 * L ^ 2 := fun L ↦ by
    rw [periodSupplyCost_eq_div (by norm_num : (12 : ℝ) ≠ 0)]; ring
  rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;>
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      systemSupplyCost_apply, hPeriod, w, θ, Dp, Do, c] <;> norm_num

/-- Two-user, two-type, two-scenario counterexample showing that when `dMin 0 = 0` (`Dp 0 =
![0, 10]`), every global `PI`-optimal price spread `pStar ∈ Set.Ici 0` lies in `Set.Ioc 2 10`,
where User `0` (`θ 0 = 1`) invests `0` while User `1` (`θ 1 = 2`) invests `10 > 0`, so
`piInvestingTypes id θ w Dp pStar = {1}` is not a prefix `{k : Fin 2 | k.val < N'}`. -/
theorem prop_pi_zero_lower_support_counterexample :
    let τ : Fin 2 → Fin 2 := id
    let θ : Fin 2 → ℝ := ![1, 2]
    let w : Fin 2 → ℝ := ![9 / 10, 1 / 10]
    let Dp : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then ![0, 10] else ![10, 10]
    let Do : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    Function.Surjective τ ∧ StrictMono θ ∧ (∀ k, 0 < θ k) ∧
      Optimization.IsProbWeights w ∧ (∀ ω, 0 < w ω) ∧ (∀ i ω, 0 ≤ Dp i ω) ∧
      (∀ pDelta ≤ 2, userInducedSocialCost 24 0 0 12 12 τ θ w Dp Do pDelta = 260) ∧
      (∀ pDelta ∈ Set.Ioc 2 10, userInducedSocialCost 24 0 0 12 12 τ θ w Dp Do pDelta = 240) ∧
      (∀ pDelta, 10 < pDelta → userInducedSocialCost 24 0 0 12 12 τ θ w Dp Do pDelta = 290) ∧
      ∀ pStar ∈ Set.Ici 0,
        IsMinOn (userInducedSocialCost 24 0 0 12 12 τ θ w Dp Do) (Set.Ici 0) pStar →
          pStar ∈ Set.Ioc 2 10 ∧ optCapRV (θ 0) pStar w (Dp 0) = 0 ∧
          optCapRV (θ 1) pStar w (Dp 1) = 10 ∧ piInvestingTypes τ θ w Dp pStar = {1} ∧
          piInvestingTypes τ θ w Dp pStar ≠
            Finset.univ.filter
              (fun k : Fin 2 ↦ k.val < (piInvestingTypes τ θ w Dp pStar).card) := by
  intro τ θ w Dp Do
  have hθ0 : θ 0 = 1 := rfl
  have hθ1 : θ 1 = 2 := rfl
  have hDp0 : Dp 0 = ![0, 10] := rfl
  have hDp1 : Dp 1 = ![10, 10] := rfl
  have hθMono : StrictMono θ := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [θ]
  have hθPos : ∀ k, 0 < θ k := fun k ↦ by fin_cases k <;> norm_num [θ]
  have hwPos : ∀ ω, 0 < w ω := fun ω ↦ by fin_cases ω <;> norm_num [w]
  have hDpNonneg : ∀ i ω, 0 ≤ Dp i ω := fun i ω ↦ by fin_cases i <;> fin_cases ω <;> norm_num [Dp]
  have hCostOfCaps : ∀ (pDelta c0 c1 : ℝ),
      optCapRV 1 pDelta w ![0, 10] = c0 → optCapRV 2 pDelta w ![10, 10] = c1 →
      (c0 = 0 ∨ c0 = 10) → (c1 = 0 ∨ c1 = 10) →
      userInducedSocialCost 24 0 0 12 12 τ θ w Dp Do pDelta =
        if c1 = 0 ∧ c0 = 0 then 260 else if c0 = 0 ∧ c1 = 10 then 240
        else if c0 = 10 ∧ c1 = 10 then 290 else 230 := by
    intro pDelta c0 c1 h0 h1 hc0 hc1
    let cFn : Fin 2 → ℝ := fun i ↦ optCapRV (θ (τ i)) pDelta w (Dp i)
    have hCapVec : cFn = ![c0, c1] := by
      ext i; fin_cases i
      · change optCapRV (θ 0) pDelta w (Dp 0) = ![c0, c1] 0
        rw [hθ0, hDp0, Matrix.cons_val_zero]; exact h0
      · change optCapRV (θ 1) pDelta w (Dp 1) = ![c0, c1] 1
        rw [hθ1, hDp1, Matrix.cons_val_one]; exact h1
    rw [userInducedSocialCost_apply, stage1SocialCost_apply]
    change (∑ i : Fin 2, θ i * cFn i) +
      (∑ ω : Fin 2, w ω * systemSupplyCost 24 0 0 12 12 (fun i ↦ Dp i ω) (fun i ↦ Do i ω)
        (fun i ↦ min (cFn i) (Dp i ω))) = _
    rw [hCapVec]; exact counterexample_socialCost_eval hc0 hc1
  have hRegime1 : ∀ pDelta ≤ 2, userInducedSocialCost 24 0 0 12 12 τ θ w Dp Do pDelta = 260 :=
    fun pDelta hp ↦ by
      rw [hCostOfCaps pDelta 0 0 ((counterexample_optCap_user0 pDelta).1 (by linarith))
        ((counterexample_optCap_user1 pDelta).1 hp) (Or.inl rfl) (Or.inl rfl)]; norm_num
  have hRegime2 : ∀ pDelta ∈ Set.Ioc 2 10,
      userInducedSocialCost 24 0 0 12 12 τ θ w Dp Do pDelta = 240 := fun pDelta hp ↦ by
    rw [hCostOfCaps pDelta 0 10 ((counterexample_optCap_user0 pDelta).1 hp.2)
      ((counterexample_optCap_user1 pDelta).2 hp.1) (Or.inl rfl) (Or.inr rfl)]; norm_num
  have hRegime3 : ∀ pDelta, 10 < pDelta →
      userInducedSocialCost 24 0 0 12 12 τ θ w Dp Do pDelta = 290 := fun pDelta hp ↦ by
    rw [hCostOfCaps pDelta 10 10 ((counterexample_optCap_user0 pDelta).2 hp)
      ((counterexample_optCap_user1 pDelta).2 (by linarith)) (Or.inr rfl) (Or.inr rfl)]; norm_num
  refine ⟨Function.surjective_id, hθMono, hθPos, isProbWeights_ce, hwPos, hDpNonneg,
    hRegime1, hRegime2, hRegime3, fun pStar _ hMin ↦ ?_⟩
  have hLe240 : userInducedSocialCost 24 0 0 12 12 τ θ w Dp Do pStar ≤ 240 :=
    (hMin (by norm_num : (5 : ℝ) ∈ Set.Ici 0)).trans_eq (hRegime2 5 ⟨by norm_num, by norm_num⟩)
  have hpIoc : pStar ∈ Set.Ioc 2 10 :=
    ⟨lt_of_not_ge fun hpLe2 ↦ by linarith [hRegime1 pStar hpLe2],
      le_of_not_gt fun hpGt10 ↦ by linarith [hRegime3 pStar hpGt10]⟩
  have hCap0 : optCapRV (θ 0) pStar w (Dp 0) = 0 := by
    rw [hθ0, hDp0]; exact (counterexample_optCap_user0 pStar).1 hpIoc.2
  have hCap1 : optCapRV (θ 1) pStar w (Dp 1) = 10 := by
    rw [hθ1, hDp1]; exact (counterexample_optCap_user1 pStar).2 hpIoc.1
  have hTypes : piInvestingTypes τ θ w Dp pStar = {1} := by
    ext k
    simp only [piInvestingTypes_apply, piInvestingUsers_apply, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, τ, id_eq, exists_eq_right,
      Finset.mem_singleton]
    fin_cases k
    · change 0 < optCapRV (θ 0) pStar w (Dp 0) ↔ (0 : Fin 2) = 1; rw [hCap0]; norm_num
    · change 0 < optCapRV (θ 1) pStar w (Dp 1) ↔ (1 : Fin 2) = 1; rw [hCap1]; norm_num
  refine ⟨hpIoc, hCap0, hCap1, hTypes, ?_⟩
  rw [hTypes]; intro hEq
  have h1Mem : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := Finset.mem_singleton_self 1
  rw [hEq, Finset.mem_filter] at h1Mem; norm_num at h1Mem

/-- Joint non-vacuity witness instantiating the positive-support hypotheses of Benchmark `SO`,
`PI`, and `PT` on a two-user, two-type, two-scenario system with `dMin = ![2, 2] > 0` and
`dMax = ![6, 6]`. -/
theorem so_pi_positive_support_witness :
    let τ : Fin 2 → Fin 2 := id
    let θ : Fin 2 → ℝ := ![1, 2]
    let w : Fin 2 → ℝ := ![9 / 10, 1 / 10]
    let Dp : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![2, 6]
    let Do : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    scSO 1 0 0 1 1 (fun i ↦ θ (τ i)) w Dp Do ≤ scPI 1 0 0 1 1 τ θ w Dp Do ∧
      scPI 1 0 0 1 1 τ θ w Dp Do = scPT 1 0 0 1 1 τ θ w Dp Do ∧
      (∃ cStar ∈ soFeasible (Fin 2),
        IsMinOn (soObjective 1 0 0 1 1 (fun i ↦ θ (τ i)) w Dp Do) (soFeasible (Fin 2)) cStar ∧
        soInvestingTypes τ cStar =
          Finset.univ.filter (fun k : Fin 2 ↦ k.val < (soInvestingTypes τ cStar).card)) ∧
      ∃ pStar ∈ Set.Ici 0,
        IsMinOn (userInducedSocialCost 1 0 0 1 1 τ θ w Dp Do) (Set.Ici 0) pStar ∧
        piInvestingTypes τ θ w Dp pStar =
          Finset.univ.filter
            (fun k : Fin 2 ↦ k.val < (piInvestingTypes τ θ w Dp pStar).card) := by
  intro τ θ w Dp Do
  have hw : Optimization.IsProbWeights w := isProbWeights_ce
  have hθPos : ∀ k, 0 < θ k := fun k ↦ by fin_cases k <;> norm_num [θ]
  have hθMono : StrictMono θ := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [θ]
  have hdMinPos : ∀ _ : Fin 2, 0 < (2 : ℝ) := fun _ ↦ by norm_num
  have hDpLo : ∀ i ω, (2 : ℝ) ≤ Dp i ω := fun i ω ↦ by
    fin_cases i <;> fin_cases ω <;> norm_num [Dp]
  have hDpHi : ∀ i ω, Dp i ω ≤ (6 : ℝ) := fun i ω ↦ by
    fin_cases i <;> fin_cases ω <;> norm_num [Dp]
  have hDpNonneg : ∀ i ω, 0 ≤ Dp i ω := fun i ω ↦ (hdMinPos i).le.trans (hDpLo i ω)
  have hSO_le_PI := scSO_le_scPI (β := 0) (γ := 0) τ Do zero_lt_one zero_lt_one zero_lt_one hw
    (fun k ↦ (hθPos k).le) hDpNonneg
  have hPT_eq_PI : scPT 1 0 0 1 1 τ θ w Dp Do = scPI 1 0 0 1 1 τ θ w Dp Do :=
    scPT_eq_scPI_of_perfect_corr 1 0 0 1 1 Do (DpBase := Dp) (a := fun _ ↦ 1) hw hθPos
      (fun _ ↦ zero_le_one)
      (fun k ↦ by
        rw [typeWeightSum_eq_sum_filter]
        have hFilt : Finset.univ.filter (fun i : Fin 2 ↦ τ i = k) = {k} := by
          ext i; simp [τ, eq_comm]
        rw [hFilt]; simp)
      (fun i ω ↦ by simp [τ])
  obtain ⟨cStar, hcStar, hMinSO, _⟩ := exists_isMinOn_soObjective 0 0 Do zero_lt_one zero_lt_one
    zero_lt_one hw (fun i ↦ (hθPos (τ i)).le) hDpNonneg
  obtain ⟨_, hSOPrefix, _⟩ := prop_so_investment_structure zero_lt_one zero_lt_one zero_lt_one hw
    hθPos hθMono Function.surjective_id hdMinPos hDpLo hDpHi hcStar hMinSO
  obtain ⟨pStar, hpStar, hMinPI⟩ := exists_isMinOn_userInducedSocialCost 1 0 0 1 1 τ Dp Do hw
    fun k ↦ (hθPos k).le
  obtain ⟨_, hPIPrefix, _⟩ := prop_pi_investment_structure hw hθMono Function.surjective_id
    hdMinPos hDpLo hDpHi pStar
  exact ⟨hSO_le_PI, hPT_eq_PI.symm, ⟨cStar, hcStar, hMinSO, hSOPrefix⟩,
    ⟨pStar, hpStar, hMinPI, hPIPrefix⟩⟩

end PricingInvestmentStructure

end Papers.arxiv_2112_06358
