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

public import PaperLib.Data.Fintype.OrderStatistic
public import PaperLib.Optimization.StochasticProgramming.Basic
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2112_06358.Basic
public import Papers.arxiv_2112_06358.DiscreteStage2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Support Grouping and Finite Probability-Space Stage-II Bridge

This module bridges the sorted-outcome discrete Stage-II characterization of
`Papers.arxiv_2112_06358.DiscreteStage2` to arbitrary finite probability spaces `(Ω, w)`
(`Optimization.IsProbWeights w`) and nonnegative peak demand random variables `Dp : Ω → ℝ`,
formalizing the sample-space sorting reduction in Section V-A2 of Dongwei Zhao, Hao Wang,
Jianwei Huang, and Xiaojun Lin, *"Time-of-use Pricing for Energy Storage Investment"*
(`arXiv:2112.06358v3`), under standard Lean axioms:

1. **Support grouping and sorted distinct peak outcomes**:
   `supportFinset`, `sortedPeakFinset`, `sortedCard`, `sortedPeakVal`, and `sortedPeakProb`,
   proving strict monotonicity of `sortedPeakVal`, strict positivity and normalization of
   `sortedPeakProb`, expectation grouping `sum_w_mul_comp_eq_sorted` and `sum_w_mul_min_eq_sorted`,
   positive homogeneity of `optCapRV`, and the `Fintype.orderStatistic` bridge
   `sortedPeakVal_eq_orderStatistic_of_injective`.
2. **Finite probability-space Stage-II optimality**:
   `rvStage2ReducedCost`, `optCapRV`, `thresholdFinsetRV`, cardinality bound
   `card_thresholdFinsetRV_le`, Stage-II reduced-cost optimality
   `isMinOn_rvStage2ReducedCost_optCapRV`, full `Optimization.twoStageObjective` optimality
   `isMinOn_twoStageObjective_optCapRV` (expressed on `period2Bill` from `Basic.lean`), and a
   concrete three-scenario witness `discreteStage2_fin3_witness`.

## Main declarations

* `supportFinset`, `sortedPeakFinset`, `sortedCard`, `sortedCard_pos`, `sortedCard_le`,
  `sortedPeakVal`, `strictMono_sortedPeakVal`, `sortedPeakVal_nonneg`, `sortedPeakProb`,
  `sortedPeakProb_pos`, `sum_sortedPeakProb_eq_one`, `sum_w_mul_comp_eq_sorted`,
  `sum_w_mul_min_eq_sorted`, `sortedPeakVal_eq_orderStatistic_of_injective`: finite-support
  grouping and sorting bridge.
* `rvStage2ReducedCost`, `optCapRV`, `thresholdFinsetRV`, `card_thresholdFinsetRV_le`,
  `optCapRV_eq_zero_of_le`, `optCapRV_nonneg`, `optCapRV_smul_nonneg`,
  `isMinOn_rvStage2ReducedCost_optCapRV`, `isMinOn_twoStageObjective_optCapRV`,
  `discreteStage2_fin3_witness`: random-variable Stage-II optimality, scaling, and non-vacuity.

## Source correspondence

* Section IV-B and Section V-A2, Proposition 2 and Eq. (11) in `Appendix.tex`:
  `rvStage2ReducedCost`, `optCapRV`, `thresholdFinsetRV`, `card_thresholdFinsetRV_le`,
  `isMinOn_rvStage2ReducedCost_optCapRV`, `isMinOn_twoStageObjective_optCapRV`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_06358

/-! ### 1. Support grouping and sorting bridge on finite probability spaces -/

section SupportGroupingBridge

variable {Ω : Type*} [Fintype Ω]

/-- Positive-probability support finset `{ω : Ω | 0 < w ω}`. -/
noncomputable def supportFinset (w : Ω → ℝ) : Finset Ω :=
  Finset.univ.filter (fun ω ↦ 0 < w ω)

/-- Unfolding lemma for `supportFinset`. -/
theorem supportFinset_def (w : Ω → ℝ) :
    supportFinset w = Finset.univ.filter (fun ω ↦ 0 < w ω) := by rfl

@[simp, grind =]
theorem supportFinset_apply (w : Ω → ℝ) :
    supportFinset w = Finset.univ.filter (fun ω ↦ 0 < w ω) := by rfl

/-- Any probability weight distribution `Optimization.IsProbWeights w` has nonempty positive
support `supportFinset w`. -/
theorem supportFinset_nonempty {w : Ω → ℝ} (hw : Optimization.IsProbWeights w) :
    (supportFinset w).Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hZero : ∀ ω : Ω, w ω = 0 := by
    intro ω
    have hNotMem : ω ∉ supportFinset w := hEmpty ▸ Finset.notMem_empty ω
    simp only [supportFinset_apply, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      at hNotMem
    exact le_antisymm hNotMem (hw.nonneg ω)
  have hSum : ∑ ω : Ω, w ω = 0 := Finset.sum_eq_zero fun ω _ ↦ hZero ω
  exact absurd (hSum.symm.trans hw.sum_eq_one) zero_ne_one

/-- Finset of distinct peak demand values realized on the positive-probability support of `w`. -/
noncomputable def sortedPeakFinset (w : Ω → ℝ) (Dp : Ω → ℝ) : Finset ℝ :=
  (supportFinset w).image Dp

/-- Unfolding lemma for `sortedPeakFinset`. -/
theorem sortedPeakFinset_def (w : Ω → ℝ) (Dp : Ω → ℝ) :
    sortedPeakFinset w Dp = (supportFinset w).image Dp := by rfl

@[simp, grind =]
theorem sortedPeakFinset_apply (w : Ω → ℝ) (Dp : Ω → ℝ) :
    sortedPeakFinset w Dp = (supportFinset w).image Dp := by rfl

/-- Number of distinct positive-probability peak demand outcomes. -/
noncomputable def sortedCard (w : Ω → ℝ) (Dp : Ω → ℝ) : ℕ :=
  (sortedPeakFinset w Dp).card

/-- Unfolding lemma for `sortedCard`. -/
theorem sortedCard_def (w : Ω → ℝ) (Dp : Ω → ℝ) :
    sortedCard w Dp = (sortedPeakFinset w Dp).card := by rfl

@[simp, grind =]
theorem sortedCard_apply (w : Ω → ℝ) (Dp : Ω → ℝ) :
    sortedCard w Dp = (sortedPeakFinset w Dp).card := by rfl

/-- For probability weights `Optimization.IsProbWeights w`, `0 < sortedCard w Dp`. -/
theorem sortedCard_pos {w : Ω → ℝ} (hw : Optimization.IsProbWeights w) (Dp : Ω → ℝ) :
    0 < sortedCard w Dp :=
  Finset.Nonempty.card_pos ((supportFinset_nonempty hw).image Dp)

/-- The number of distinct positive-probability peak outcomes satisfies
`sortedCard w Dp ≤ Fintype.card Ω`. -/
theorem sortedCard_le (w : Ω → ℝ) (Dp : Ω → ℝ) :
    sortedCard w Dp ≤ Fintype.card Ω := by
  rw [sortedCard_apply, sortedPeakFinset_apply]
  exact Finset.card_image_le.trans (Finset.card_le_univ (supportFinset w))

/-- Strictly increasing enumeration of the distinct positive-probability peak demand outcomes. -/
noncomputable def sortedPeakVal (w : Ω → ℝ) (Dp : Ω → ℝ) : Fin (sortedCard w Dp) → ℝ :=
  (sortedPeakFinset w Dp).orderEmbOfFin (sortedCard_def w Dp).symm

/-- Unfolding lemma for `sortedPeakVal`. -/
theorem sortedPeakVal_def (w : Ω → ℝ) (Dp : Ω → ℝ) :
    sortedPeakVal w Dp = ⇑((sortedPeakFinset w Dp).orderEmbOfFin (sortedCard_def w Dp).symm) := by
  rfl

/-- Pointwise evaluation of `sortedPeakVal`. -/
theorem sortedPeakVal_apply (w : Ω → ℝ) (Dp : Ω → ℝ) (m : Fin (sortedCard w Dp)) :
    sortedPeakVal w Dp m =
      (sortedPeakFinset w Dp).orderEmbOfFin (sortedCard_def w Dp).symm m := by
  rfl

/-- `sortedPeakVal w Dp` is strictly increasing. -/
theorem strictMono_sortedPeakVal (w : Ω → ℝ) (Dp : Ω → ℝ) :
    StrictMono (sortedPeakVal w Dp) :=
  ((sortedPeakFinset w Dp).orderEmbOfFin (sortedCard_def w Dp).symm).strictMono

/-- Every sorted peak demand value `sortedPeakVal w Dp m` belongs to `sortedPeakFinset w Dp`. -/
theorem sortedPeakVal_mem (w : Ω → ℝ) (Dp : Ω → ℝ) (m : Fin (sortedCard w Dp)) :
    sortedPeakVal w Dp m ∈ sortedPeakFinset w Dp :=
  Finset.orderEmbOfFin_mem (sortedPeakFinset w Dp) rfl m

/-- When `∀ ω, 0 ≤ Dp ω`, every sorted peak demand value `sortedPeakVal w Dp m` is nonnegative. -/
theorem sortedPeakVal_nonneg (w : Ω → ℝ) {Dp : Ω → ℝ} (hDp : ∀ ω, 0 ≤ Dp ω)
    (m : Fin (sortedCard w Dp)) :
    0 ≤ sortedPeakVal w Dp m := by
  have hMem := sortedPeakVal_mem w Dp m
  rw [sortedPeakFinset_apply, Finset.mem_image] at hMem
  rcases hMem with ⟨ω, _, hEq⟩
  exact hEq ▸ hDp ω

/-- When `∀ ω, dMin ≤ Dp ω`, every sorted peak demand value satisfies `dMin ≤ sortedPeakVal`. -/
theorem le_sortedPeakVal (w : Ω → ℝ) {Dp : Ω → ℝ} {dMin : ℝ} (hDp : ∀ ω, dMin ≤ Dp ω)
    (m : Fin (sortedCard w Dp)) :
    dMin ≤ sortedPeakVal w Dp m := by
  have hMem := sortedPeakVal_mem w Dp m
  rw [sortedPeakFinset_apply, Finset.mem_image] at hMem
  rcases hMem with ⟨ω, _, hEq⟩
  exact hEq ▸ hDp ω

/-- When `∀ ω, Dp ω ≤ dMax`, every sorted peak demand value satisfies `sortedPeakVal ≤ dMax`. -/
theorem sortedPeakVal_le (w : Ω → ℝ) {Dp : Ω → ℝ} {dMax : ℝ} (hDp : ∀ ω, Dp ω ≤ dMax)
    (m : Fin (sortedCard w Dp)) :
    sortedPeakVal w Dp m ≤ dMax := by
  have hMem := sortedPeakVal_mem w Dp m
  rw [sortedPeakFinset_apply, Finset.mem_image] at hMem
  rcases hMem with ⟨ω, _, hEq⟩
  exact hEq ▸ hDp ω

/-- Grouped probability mass assigned to the `m`-th distinct peak demand outcome
`sortedPeakVal w Dp m`. -/
noncomputable def sortedPeakProb (w : Ω → ℝ) (Dp : Ω → ℝ)
    (m : Fin (sortedCard w Dp)) : ℝ :=
  ∑ ω ∈ supportFinset w, if Dp ω = sortedPeakVal w Dp m then w ω else 0

/-- Unfolding lemma for `sortedPeakProb`. -/
theorem sortedPeakProb_def (w : Ω → ℝ) (Dp : Ω → ℝ) (m : Fin (sortedCard w Dp)) :
    sortedPeakProb w Dp m =
      ∑ ω ∈ supportFinset w, if Dp ω = sortedPeakVal w Dp m then w ω else 0 := by rfl

@[simp, grind =]
theorem sortedPeakProb_apply (w : Ω → ℝ) (Dp : Ω → ℝ) (m : Fin (sortedCard w Dp)) :
    sortedPeakProb w Dp m =
      ∑ ω ∈ supportFinset w, if Dp ω = sortedPeakVal w Dp m then w ω else 0 := by rfl

/-- Every grouped peak outcome probability `sortedPeakProb w Dp m` is strictly positive. -/
theorem sortedPeakProb_pos (w : Ω → ℝ) (Dp : Ω → ℝ) (m : Fin (sortedCard w Dp)) :
    0 < sortedPeakProb w Dp m := by
  classical
  have hMem := sortedPeakVal_mem w Dp m
  rw [sortedPeakFinset_apply, Finset.mem_image] at hMem
  rcases hMem with ⟨ω₀, hω₀, hEq⟩
  rw [sortedPeakProb_apply, ← Finset.add_sum_erase _ _ hω₀]
  have hTermPos : 0 < if Dp ω₀ = sortedPeakVal w Dp m then w ω₀ else 0 := by
    simp only [hEq, ↓reduceIte]
    exact (Finset.mem_filter.mp hω₀).2
  have hRestNonneg : 0 ≤ ∑ ω ∈ (supportFinset w).erase ω₀,
      if Dp ω = sortedPeakVal w Dp m then w ω else 0 := by
    refine Finset.sum_nonneg fun ω hω ↦ ?_
    split_ifs
    · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hω)).2.le
    · exact le_rfl
  linarith

private lemma map_orderEmbOfFin_sortedPeakFinset (w : Ω → ℝ) (Dp : Ω → ℝ) :
    Finset.univ.map ((sortedPeakFinset w Dp).orderEmbOfFin rfl).toEmbedding =
      sortedPeakFinset w Dp := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨m, _, rfl⟩
    exact sortedPeakVal_mem w Dp m
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Expectation grouping identity: for any function `g : ℝ → ℝ` and probability weights `w`,
`∑ ω, w ω * g (Dp ω) = ∑ m, sortedPeakProb w Dp m * g (sortedPeakVal w Dp m)`. -/
theorem sum_w_mul_comp_eq_sorted {w : Ω → ℝ} (hw : Optimization.IsProbWeights w)
    (Dp : Ω → ℝ) (g : ℝ → ℝ) :
    ∑ ω : Ω, w ω * g (Dp ω) =
      ∑ m : Fin (sortedCard w Dp), sortedPeakProb w Dp m * g (sortedPeakVal w Dp m) := by
  have hSub : supportFinset w ⊆ Finset.univ := Finset.filter_subset _ _
  have hSupp : ∑ ω : Ω, w ω * g (Dp ω) = ∑ ω ∈ supportFinset w, w ω * g (Dp ω) := by
    rw [← Finset.sum_subset hSub]
    intro ω _ hNotMem
    simp only [supportFinset_apply, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      at hNotMem
    have hw0 : w ω = 0 := le_antisymm hNotMem (hw.nonneg ω)
    rw [hw0, zero_mul]
  rw [hSupp, ← Finset.sum_fiberwise_of_maps_to (s := supportFinset w)
    (t := sortedPeakFinset w Dp) (fun ω hω ↦ Finset.mem_image_of_mem Dp hω)
    (fun ω ↦ w ω * g (Dp ω))]
  have hInner : ∑ x ∈ sortedPeakFinset w Dp,
      ∑ ω ∈ (supportFinset w).filter (fun ω ↦ Dp ω = x), w ω * g (Dp ω) =
      ∑ x ∈ sortedPeakFinset w Dp,
        (∑ ω ∈ supportFinset w, if Dp ω = x then w ω else 0) * g x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    rw [(Finset.mem_filter.mp hω).2]
  rw [hInner, ← map_orderEmbOfFin_sortedPeakFinset w Dp, Finset.sum_map]
  rfl

/-- The grouped peak outcome probabilities `sortedPeakProb w Dp` sum to `1`. -/
theorem sum_sortedPeakProb_eq_one {w : Ω → ℝ} (hw : Optimization.IsProbWeights w)
    (Dp : Ω → ℝ) :
    ∑ m : Fin (sortedCard w Dp), sortedPeakProb w Dp m = 1 := by
  have h := sum_w_mul_comp_eq_sorted hw Dp (fun _ ↦ 1)
  simp only [mul_one, hw.sum_eq_one] at h
  exact h.symm

/-- Expectation reduction for `min c (Dp ω)`:
`∑ ω, w ω * min c (Dp ω) = ∑ m, sortedPeakProb w Dp m * min c (sortedPeakVal w Dp m)`. -/
theorem sum_w_mul_min_eq_sorted {w : Ω → ℝ} (hw : Optimization.IsProbWeights w)
    (Dp : Ω → ℝ) (c : ℝ) :
    ∑ ω : Ω, w ω * min c (Dp ω) =
      ∑ m : Fin (sortedCard w Dp), sortedPeakProb w Dp m * min c (sortedPeakVal w Dp m) :=
  sum_w_mul_comp_eq_sorted hw Dp (fun x ↦ min c x)

private lemma card_fin_filter_le {N : ℕ} (m : Fin N) :
    (Finset.univ.filter (fun k : Fin N ↦ k ≤ m)).card = m.val + 1 := by
  rw [← Fintype.card_fin (m.val + 1)]
  symm
  refine Finset.card_bij
    (fun (i : Fin (m.val + 1)) _ ↦
      (⟨i.val, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp i.isLt) m.isLt⟩ : Fin N))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp i.isLt)⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact ⟨⟨k.val, Nat.lt_succ_of_le hk⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma card_fin_filter_lt {N : ℕ} (m : Fin N) :
    (Finset.univ.filter (fun k : Fin N ↦ k < m)).card = m.val := by
  rw [← Fintype.card_fin m.val]
  symm
  refine Finset.card_bij
    (fun (i : Fin m.val) _ ↦ (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin N))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr i.isLt⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Bridge connecting `sortedPeakVal w Dp` to `Fintype.orderStatistic` when all weights `w ω` are
strictly positive and `Dp : Ω → ℝ` is injective. -/
theorem sortedPeakVal_eq_orderStatistic_of_injective {w : Ω → ℝ} (hwPos : ∀ ω, 0 < w ω)
    {Dp : Ω → ℝ} (hInj : Function.Injective Dp) (m : Fin (sortedCard w Dp))
    (hCard : sortedCard w Dp = Fintype.card Ω) :
    sortedPeakVal w Dp m = Fintype.orderStatistic (m.cast hCard) Dp := by
  have hSuppUniv : supportFinset w = Finset.univ := by
    ext ω
    simp [supportFinset_apply, hwPos ω]
  have hPeakImg : sortedPeakFinset w Dp = Finset.univ.image Dp := by
    rw [sortedPeakFinset_apply, hSuppUniv]
  have hMapEq := map_orderEmbOfFin_sortedPeakFinset w Dp
  have hCardLe : (Finset.univ.filter fun ω : Ω ↦ Dp ω ≤ sortedPeakVal w Dp m).card =
      m.val + 1 := by
    have hImgFilter : (Finset.univ.filter fun ω : Ω ↦ Dp ω ≤ sortedPeakVal w Dp m).image Dp =
        (sortedPeakFinset w Dp).filter (· ≤ sortedPeakVal w Dp m) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hPeakImg]
      exact ⟨by rintro ⟨ω, hle, rfl⟩; exact ⟨⟨ω, rfl⟩, hle⟩,
        by rintro ⟨⟨ω, rfl⟩, hle⟩; exact ⟨ω, hle, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ hInj, hImgFilter, ← hMapEq, Finset.filter_map,
      Finset.card_map]
    have hFilterFin : Finset.univ.filter (fun k : Fin (sortedCard w Dp) ↦
        sortedPeakVal w Dp k ≤ sortedPeakVal w Dp m) =
        Finset.univ.filter (fun k : Fin (sortedCard w Dp) ↦ k ≤ m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (strictMono_sortedPeakVal w Dp).le_iff_le
    change (Finset.univ.filter (fun k : Fin (sortedCard w Dp) ↦
      sortedPeakVal w Dp k ≤ sortedPeakVal w Dp m)).card = m.val + 1
    rw [hFilterFin, card_fin_filter_le]
  have hCardLt : (Finset.univ.filter fun ω : Ω ↦ Dp ω < sortedPeakVal w Dp m).card = m.val := by
    have hImgFilter : (Finset.univ.filter fun ω : Ω ↦ Dp ω < sortedPeakVal w Dp m).image Dp =
        (sortedPeakFinset w Dp).filter (· < sortedPeakVal w Dp m) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hPeakImg]
      exact ⟨by rintro ⟨ω, hlt, rfl⟩; exact ⟨⟨ω, rfl⟩, hlt⟩,
        by rintro ⟨⟨ω, rfl⟩, hlt⟩; exact ⟨ω, hlt, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ hInj, hImgFilter, ← hMapEq, Finset.filter_map,
      Finset.card_map]
    have hFilterFin : Finset.univ.filter (fun k : Fin (sortedCard w Dp) ↦
        sortedPeakVal w Dp k < sortedPeakVal w Dp m) =
        Finset.univ.filter (fun k : Fin (sortedCard w Dp) ↦ k < m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (strictMono_sortedPeakVal w Dp).lt_iff_lt
    change (Finset.univ.filter (fun k : Fin (sortedCard w Dp) ↦
      sortedPeakVal w Dp k < sortedPeakVal w Dp m)).card = m.val
    rw [hFilterFin, card_fin_filter_lt]
  refine ((Fintype.orderStatistic_eq_iff (m.cast hCard) Dp (sortedPeakVal w Dp m)).mpr ?_).symm
  rw [Fin.val_cast, hCardLe, hCardLt]
  exact ⟨Nat.lt_succ_self m.val, le_rfl⟩

/-- Reduced Stage-II expected cost objective over an arbitrary finite probability space `(Ω, w)`:
`c ↦ θ * c - pDelta * ∑ ω : Ω, w ω * min c (Dp ω)`. -/
noncomputable def rvStage2ReducedCost (θ pDelta : ℝ) (w : Ω → ℝ) (Dp : Ω → ℝ) (c : ℝ) : ℝ :=
  θ * c - pDelta * ∑ ω : Ω, w ω * min c (Dp ω)

/-- Unfolding lemma for `rvStage2ReducedCost`. -/
theorem rvStage2ReducedCost_def (θ pDelta : ℝ) (w : Ω → ℝ) (Dp : Ω → ℝ) (c : ℝ) :
    rvStage2ReducedCost θ pDelta w Dp c = θ * c - pDelta * ∑ ω : Ω, w ω * min c (Dp ω) := by rfl

@[simp, grind =]
theorem rvStage2ReducedCost_apply (θ pDelta : ℝ) (w : Ω → ℝ) (Dp : Ω → ℝ) (c : ℝ) :
    rvStage2ReducedCost θ pDelta w Dp c = θ * c - pDelta * ∑ ω : Ω, w ω * min c (Dp ω) := by rfl

/-- `rvStage2ReducedCost` expresses the expected shortfall savings via
`Optimization.recourseObjective`. -/
theorem rvStage2ReducedCost_eq_recourseObjective (θ pDelta : ℝ) (w : Ω → ℝ)
    (Dp : Ω → ℝ) (c : ℝ) :
    rvStage2ReducedCost θ pDelta w Dp c =
      θ * c - pDelta * Optimization.recourseObjective w (fun ω x ↦ min x (Dp ω)) c := by
  rw [rvStage2ReducedCost_apply, Optimization.recourseObjective_apply]

/-- For probability weights `Optimization.IsProbWeights w`, `rvStage2ReducedCost` coincides
identically with `discreteStage2ReducedCost` on the sorted support outcomes
`(sortedPeakVal w Dp, sortedPeakProb w Dp)`. -/
theorem rvStage2ReducedCost_eq_discreteStage2ReducedCost (θ pDelta : ℝ)
    {w : Ω → ℝ} (hw : Optimization.IsProbWeights w) (Dp : Ω → ℝ) (c : ℝ) :
    rvStage2ReducedCost θ pDelta w Dp c =
      discreteStage2ReducedCost θ pDelta (sortedPeakVal w Dp) (sortedPeakProb w Dp) c := by
  rw [rvStage2ReducedCost_apply, discreteStage2ReducedCost_apply, sum_w_mul_min_eq_sorted hw Dp c]

/-- Canonical Stage-II optimal storage capacity for a finite probability space `(Ω, w)` and peak
demand random variable `Dp : Ω → ℝ`. -/
noncomputable def optCapRV (θ pDelta : ℝ) (w : Ω → ℝ) (Dp : Ω → ℝ) : ℝ :=
  optCapTable θ pDelta (sortedPeakVal w Dp) (sortedPeakProb w Dp)

/-- Unfolding lemma for `optCapRV`. -/
theorem optCapRV_def (θ pDelta : ℝ) (w : Ω → ℝ) (Dp : Ω → ℝ) :
    optCapRV θ pDelta w Dp = optCapTable θ pDelta (sortedPeakVal w Dp) (sortedPeakProb w Dp) := by
  rfl

@[simp, grind =]
theorem optCapRV_apply (θ pDelta : ℝ) (w : Ω → ℝ) (Dp : Ω → ℝ) :
    optCapRV θ pDelta w Dp = optCapTable θ pDelta (sortedPeakVal w Dp) (sortedPeakProb w Dp) := by
  rfl

/-- Threshold price spread finset associated with `(Ω, w, Dp)`. -/
noncomputable def thresholdFinsetRV (θ : ℝ) (w : Ω → ℝ) (Dp : Ω → ℝ) : Finset ℝ :=
  discreteThresholdFinset θ (sortedPeakProb w Dp)

/-- Unfolding lemma for `thresholdFinsetRV`. -/
theorem thresholdFinsetRV_def (θ : ℝ) (w : Ω → ℝ) (Dp : Ω → ℝ) :
    thresholdFinsetRV θ w Dp = discreteThresholdFinset θ (sortedPeakProb w Dp) := by rfl

@[simp, grind =]
theorem thresholdFinsetRV_apply (θ : ℝ) (w : Ω → ℝ) (Dp : Ω → ℝ) :
    thresholdFinsetRV θ w Dp = discreteThresholdFinset θ (sortedPeakProb w Dp) := by rfl

/-- Zero belongs to `thresholdFinsetRV θ w Dp`. -/
theorem zero_mem_thresholdFinsetRV (θ : ℝ) (w : Ω → ℝ) (Dp : Ω → ℝ) :
    (0 : ℝ) ∈ thresholdFinsetRV θ w Dp := by
  rw [thresholdFinsetRV_apply, discreteThresholdFinset_apply]
  exact Finset.mem_insert_self 0 _

/-- The threshold price finset `thresholdFinsetRV θ w Dp` has cardinality at most
`Fintype.card Ω + 1`. -/
theorem card_thresholdFinsetRV_le (θ : ℝ) (w : Ω → ℝ) (Dp : Ω → ℝ) :
    (thresholdFinsetRV θ w Dp).card ≤ Fintype.card Ω + 1 := by
  rw [thresholdFinsetRV_apply]
  exact (card_discreteThresholdFinset_le θ (sortedPeakProb w Dp)).trans
    (Nat.add_le_add_right (sortedCard_le w Dp) 1)

/-- When `pDelta ≤ θ`, `optCapRV θ pDelta w Dp = 0`. -/
theorem optCapRV_eq_zero_of_le {θ pDelta : ℝ} (w : Ω → ℝ) (Dp : Ω → ℝ) (hp : pDelta ≤ θ) :
    optCapRV θ pDelta w Dp = 0 :=
  optCapTable_eq_zero_of_le (sortedPeakVal w Dp) (sortedPeakProb w Dp) hp

/-- For probability weights `Optimization.IsProbWeights w` and nonnegative peak demand
`∀ ω, 0 ≤ Dp ω`, `optCapRV θ pDelta w Dp` is nonnegative. -/
theorem optCapRV_nonneg (θ pDelta : ℝ) {w : Ω → ℝ} (hw : Optimization.IsProbWeights w)
    {Dp : Ω → ℝ} (hDp : ∀ ω, 0 ≤ Dp ω) :
    0 ≤ optCapRV θ pDelta w Dp :=
  optCapTable_nonneg (sortedCard_pos hw Dp) θ pDelta (sortedPeakProb w Dp)
    (sortedPeakVal_nonneg w hDp ⟨0, sortedCard_pos hw Dp⟩)
    (strictMono_sortedPeakVal w Dp).monotone

/-- When `θ < pDelta` and `dMin ≤ Dp ω ≤ dMax` for all `ω`, `optCapRV θ pDelta w Dp` lies in
`Set.Icc dMin dMax`. -/
theorem optCapRV_mem_Icc_of_gt {θ pDelta dMin dMax : ℝ} {w : Ω → ℝ}
    (hw : Optimization.IsProbWeights w) {Dp : Ω → ℝ} (hp : θ < pDelta)
    (hLo : ∀ ω, dMin ≤ Dp ω) (hHi : ∀ ω, Dp ω ≤ dMax) :
    optCapRV θ pDelta w Dp ∈ Set.Icc dMin dMax := by
  rw [optCapRV_apply, optCapTable_apply]
  have hNotLe : ¬ pDelta ≤ θ := not_le_of_gt hp
  simp only [hNotLe, ↓reduceIte]
  set s := Finset.univ.filter
    (fun m : Fin (sortedCard w Dp) ↦ discreteThreshold θ (sortedPeakProb w Dp) m < pDelta)
  have h0Mem : (⟨0, sortedCard_pos hw Dp⟩ : Fin (sortedCard w Dp)) ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [discreteThreshold_zero (sortedCard_pos hw Dp) θ (sum_sortedPeakProb_eq_one hw Dp)]
  have hs : s.Nonempty := ⟨⟨0, sortedCard_pos hw Dp⟩, h0Mem⟩
  simp only [hs, ↓reduceDIte]
  exact ⟨le_sortedPeakVal w hLo (s.max' hs), sortedPeakVal_le w hHi (s.max' hs)⟩

/-- Positive homogeneity of `optCapRV` under nonnegative scalar demand scaling `a • Dp`
(`0 ≤ a`). -/
theorem optCapRV_smul_nonneg (θ pDelta : ℝ) (w : Ω → ℝ)
    (Dp : Ω → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    optCapRV θ pDelta w (fun ω ↦ a * Dp ω) = a * optCapRV θ pDelta w Dp := by
  rcases eq_or_lt_of_le ha with rfl | haPos
  · simp only [zero_mul]
    rw [optCapRV_apply, optCapTable_apply]
    by_cases hp : pDelta ≤ θ
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      set s0 := Finset.univ.filter (fun m : Fin (sortedCard w fun _ : Ω ↦ (0 : ℝ)) ↦
        discreteThreshold θ (sortedPeakProb w fun _ : Ω ↦ 0) m < pDelta)
      by_cases hs : s0.Nonempty
      · simp only [hs, ↓reduceDIte]
        have hMem := sortedPeakVal_mem w (fun _ : Ω ↦ (0 : ℝ)) (s0.max' hs)
        rw [sortedPeakFinset_apply, Finset.mem_image] at hMem
        rcases hMem with ⟨_, _, hEq⟩
        exact hEq.symm
      · simp [hs]
  · have hImgEq : (supportFinset w).image (fun ω ↦ a * Dp ω) =
        ((supportFinset w).image Dp).image (fun x ↦ a * x) := by
      ext y
      simp
    have hCardEq : sortedCard w (fun ω ↦ a * Dp ω) = sortedCard w Dp := by
      rw [sortedCard_apply, sortedCard_apply, sortedPeakFinset_apply, sortedPeakFinset_apply,
        hImgEq]
      exact Finset.card_image_of_injective _ (mul_right_injective₀ haPos.ne')
    let e : Fin (sortedCard w (fun ω ↦ a * Dp ω)) ≃o Fin (sortedCard w Dp) :=
      Fin.castOrderIso hCardEq
    have hVal : ∀ m, sortedPeakVal w (fun ω ↦ a * Dp ω) m = a * sortedPeakVal w Dp (e m) := by
      have hMem : ∀ m, a * sortedPeakVal w Dp (e m) ∈ sortedPeakFinset w (fun ω ↦ a * Dp ω) := by
        intro m
        have hm := sortedPeakVal_mem w Dp (e m)
        rw [sortedPeakFinset_apply, Finset.mem_image] at hm ⊢
        rcases hm with ⟨ω, hω, hEq⟩
        exact ⟨ω, hω, by rw [hEq]⟩
      have hStrict : StrictMono (fun m ↦ a * sortedPeakVal w Dp (e m)) :=
        fun m₁ m₂ hm ↦ mul_lt_mul_of_pos_left (strictMono_sortedPeakVal w Dp (e.lt_iff_lt.mpr hm))
          haPos
      have hUniq := Finset.orderEmbOfFin_unique (sortedCard_def w (fun ω ↦ a * Dp ω)).symm hMem
        hStrict
      intro m
      rw [sortedPeakVal_apply, ← congr_fun hUniq m]
    have hProb : ∀ m, sortedPeakProb w (fun ω ↦ a * Dp ω) m = sortedPeakProb w Dp (e m) := by
      intro m
      rw [sortedPeakProb_apply, sortedPeakProb_apply]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hEq : Dp ω = sortedPeakVal w Dp (e m)
      · have hEq' : a * Dp ω = sortedPeakVal w (fun ω ↦ a * Dp ω) m := by rw [hVal m, hEq]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hEq' h, ite_eq_left_iff.mpr fun h ↦ absurd hEq h]
      · have hNe' : a * Dp ω ≠ sortedPeakVal w (fun ω ↦ a * Dp ω) m := by
          rw [hVal m]
          exact fun h ↦ hEq ((mul_right_injective₀ haPos.ne') h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hNe',
          ite_eq_right_iff.mpr fun h ↦ absurd h hEq]
    have hTail : ∀ m, tailProb (sortedPeakProb w (fun ω ↦ a * Dp ω)) m.val =
        tailProb (sortedPeakProb w Dp) (e m).val := by
      intro m
      rw [tailProb_apply, tailProb_apply]
      refine Fintype.sum_equiv e.toEquiv _ _ fun j ↦ ?_
      change (if m.val ≤ j.val then sortedPeakProb w (fun ω ↦ a * Dp ω) j else 0) =
        if (e m).val ≤ (e j).val then sortedPeakProb w Dp (e j) else 0
      have hej : (e j).val = j.val := rfl
      have hem : (e m).val = m.val := rfl
      rw [hej, hem, hProb j]
    have hThresh : ∀ m, discreteThreshold θ (sortedPeakProb w (fun ω ↦ a * Dp ω)) m =
        discreteThreshold θ (sortedPeakProb w Dp) (e m) := by
      intro m
      rw [discreteThreshold_apply, discreteThreshold_apply, hTail m]
    rw [optCapRV_apply, optCapRV_apply, optCapTable_apply, optCapTable_apply]
    by_cases hp : pDelta ≤ θ
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      set s1 := Finset.univ.filter (fun m ↦
        discreteThreshold θ (sortedPeakProb w (fun ω ↦ a * Dp ω)) m < pDelta)
      set s2 := Finset.univ.filter (fun k ↦
        discreteThreshold θ (sortedPeakProb w Dp) k < pDelta)
      by_cases hs1 : s1.Nonempty
      · have hs2 : s2.Nonempty := by
          rcases hs1 with ⟨m, hm⟩
          exact ⟨e m, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hThresh m) ▸ (Finset.mem_filter.mp hm).2⟩⟩
        simp only [hs1, hs2, ↓reduceDIte]
        have hMax : e (s1.max' hs1) = s2.max' hs2 := by
          refine le_antisymm (Finset.le_max' s2 _ ?_) ?_
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hThresh _) ▸ (Finset.mem_filter.mp (Finset.max'_mem s1 hs1)).2⟩
          · have hSub : ∀ k ∈ s2, e.symm k ≤ s1.max' hs1 := by
              intro k hk
              refine Finset.le_max' s1 _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
              rw [hThresh (e.symm k), e.apply_symm_apply]
              exact (Finset.mem_filter.mp hk).2
            exact (e.symm_apply_le).mp (hSub (s2.max' hs2) (Finset.max'_mem s2 hs2))
        rw [hVal (s1.max' hs1), hMax]
      · have hs2 : ¬ s2.Nonempty := by
          rintro ⟨k, hk⟩
          refine hs1 ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [hThresh (e.symm k), e.apply_symm_apply]
          exact (Finset.mem_filter.mp hk).2
        simp [hs1, hs2]

/-- Stage-II optimality of `optCapRV θ pDelta w Dp` for the reduced discrete expected cost
`rvStage2ReducedCost θ pDelta w Dp` over `Set.Ici 0`. -/
theorem isMinOn_rvStage2ReducedCost_optCapRV (θ pDelta : ℝ)
    {w : Ω → ℝ} (hw : Optimization.IsProbWeights w) {Dp : Ω → ℝ}
    (hθ : 0 < θ) (hDp : ∀ ω, 0 ≤ Dp ω) :
    IsMinOn (rvStage2ReducedCost θ pDelta w Dp) (Set.Ici 0) (optCapRV θ pDelta w Dp) := by
  rw [isMinOn_iff]
  intro c hc
  rw [rvStage2ReducedCost_eq_discreteStage2ReducedCost θ pDelta hw Dp,
    rvStage2ReducedCost_eq_discreteStage2ReducedCost θ pDelta hw Dp, optCapRV_apply]
  exact isMinOn_discreteStage2_optCapTable (sortedCard_pos hw Dp) θ pDelta hθ
    (sortedPeakVal_nonneg w hDp ⟨0, sortedCard_pos hw Dp⟩)
    (strictMono_sortedPeakVal w Dp).monotone (sortedPeakProb_pos w Dp)
    (sum_sortedPeakProb_eq_one hw Dp) hc

/-- Full two-stage Stage-II cost optimality: for peak price `pp`, off-peak price `po`, unit daily
storage cost `θ > 0`, probability weights `w`, and nonnegative peak demand `Dp`,
`optCapRV θ (pp - po) w Dp` minimizes `Optimization.twoStageObjective` combining storage investment
`θ * c` and expected `period2Bill` over `c ∈ Set.Ici 0`. -/
theorem isMinOn_twoStageObjective_optCapRV (θ pp po : ℝ)
    {w : Ω → ℝ} (hw : Optimization.IsProbWeights w) {Dp : Ω → ℝ} (Do : Ω → ℝ)
    (hθ : 0 < θ) (hDp : ∀ ω, 0 ≤ Dp ω) :
    IsMinOn
      (Optimization.twoStageObjective (fun c ↦ θ * c) w
        (fun ω c ↦ period2Bill pp po (Dp ω) (Do ω) (min c (Dp ω))))
      (Set.Ici 0) (optCapRV θ (pp - po) w Dp) := by
  have hObjEq : ∀ c : ℝ,
      Optimization.twoStageObjective (fun x ↦ θ * x) w
        (fun ω x ↦ period2Bill pp po (Dp ω) (Do ω) (min x (Dp ω))) c =
        rvStage2ReducedCost θ (pp - po) w Dp c + ∑ ω : Ω, w ω * (pp * Dp ω + po * Do ω) := by
    intro c
    rw [Optimization.twoStageObjective_apply, rvStage2ReducedCost_apply]
    have hSplit : ∑ ω : Ω, w ω * period2Bill pp po (Dp ω) (Do ω) (min c (Dp ω)) =
        (∑ ω : Ω, w ω * (pp * Dp ω + po * Do ω)) -
          (pp - po) * ∑ ω : Ω, w ω * min c (Dp ω) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [period2Bill_apply]
      ring
    rw [hSplit]
    ring
  rw [isMinOn_iff]
  intro c hc
  rw [hObjEq (optCapRV θ (pp - po) w Dp), hObjEq c]
  have hMin := isMinOn_iff.mp (isMinOn_rvStage2ReducedCost_optCapRV θ (pp - po) hw hθ hDp) c hc
  linarith

end SupportGroupingBridge

/-! ### 2. Non-vacuity and sharpness witness -/

section Witness

/-- Concrete three-scenario witness with unsorted peak demands `(10, 30, 10)` and non-uniform
weights `(1/4, 1/2, 1/4)`, verifying support grouping into `2` sorted outcomes `(10, 30)` with
probabilities `(1/2, 1/2)`, threshold set cardinality `3 ≤ 3 + 1`, and Stage-II optimality of
`optCapRV` across all pricing regimes. -/
theorem discreteStage2_fin3_witness :
    let w : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
    let Dp : Fin 3 → ℝ := ![10, 30, 10]
    Optimization.IsProbWeights w ∧
      sortedCard w Dp = 2 ∧
      (thresholdFinsetRV 2 w Dp).card ≤ Fintype.card (Fin 3) + 1 ∧
      optCapRV 2 (3 / 2) w Dp = 0 ∧
      optCapRV 2 3 w Dp = 10 ∧
      optCapRV 2 5 w Dp = 30 ∧
      IsMinOn (rvStage2ReducedCost 2 2 w Dp) (Set.Ici 0) 5 := by
  intro w Dp
  have hw : Optimization.IsProbWeights w := by
    rw [Optimization.isProbWeights_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [w]
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, w]
      norm_num
  have hSupp : supportFinset w = Finset.univ := by
    ext i
    fin_cases i <;> norm_num [supportFinset_apply, w]
  have hPeak : sortedPeakFinset w Dp = ({10, 30} : Finset ℝ) := by
    rw [sortedPeakFinset_apply, hSupp]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false,
      Finset.mem_insert, Finset.mem_singleton, Dp]
    tauto
  have hCard : sortedCard w Dp = 2 := by
    rw [sortedCard_apply, hPeak]
    norm_num
  let i₀ : Fin (sortedCard w Dp) := ⟨0, hCard ▸ Nat.zero_lt_two⟩
  let i₁ : Fin (sortedCard w Dp) := ⟨1, hCard ▸ Nat.one_lt_two⟩
  have hi₀Lt : i₀ < i₁ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  have hVal0 : sortedPeakVal w Dp i₀ = 10 := by
    have hMem0 := sortedPeakVal_mem w Dp i₀
    have hMem1 := sortedPeakVal_mem w Dp i₁
    have hLt := strictMono_sortedPeakVal w Dp hi₀Lt
    rw [hPeak] at hMem0 hMem1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMem0 hMem1
    rcases hMem0 with h0 | h0 <;> rcases hMem1 with h1 | h1 <;> linarith
  have hVal1 : sortedPeakVal w Dp i₁ = 30 := by
    have hMem1 := sortedPeakVal_mem w Dp i₁
    have hLt := strictMono_sortedPeakVal w Dp hi₀Lt
    rw [hPeak] at hMem1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMem1
    rcases hMem1 with h1 | h1
    · linarith
    · exact h1
  have hProb0 : sortedPeakProb w Dp i₀ = 1 / 2 := by
    rw [sortedPeakProb_apply, hSupp, hVal0, Fin.sum_univ_three]
    norm_num [w, Dp]
  have hTail1 : tailProb (sortedPeakProb w Dp) 1 = 1 / 2 := by
    have hRec := tailProb_eq_add_succ (sortedPeakProb w Dp) i₀
    have hTail0 : tailProb (sortedPeakProb w Dp) 0 = 1 :=
      tailProb_zero (sum_sortedPeakProb_eq_one hw Dp)
    change tailProb (sortedPeakProb w Dp) 0 =
      sortedPeakProb w Dp i₀ + tailProb (sortedPeakProb w Dp) 1 at hRec
    linarith
  have hThresh0 : discreteThreshold 2 (sortedPeakProb w Dp) i₀ = 2 :=
    discreteThreshold_zero (sortedCard_pos hw Dp) 2 (sum_sortedPeakProb_eq_one hw Dp)
  have hThresh1 : discreteThreshold 2 (sortedPeakProb w Dp) i₁ = 4 := by
    rw [discreteThreshold_apply]
    change 2 / tailProb (sortedPeakProb w Dp) 1 = 4
    rw [hTail1]
    norm_num
  refine ⟨hw, hCard, card_thresholdFinsetRV_le 2 w Dp, ?_, ?_, ?_, ?_⟩
  · exact optCapRV_eq_zero_of_le w Dp (by norm_num)
  · rw [optCapRV_apply]
    refine (optCapTable_eq_of_Ioc (sortedCard_pos hw Dp) (sortedPeakVal w Dp)
      (by norm_num) (sortedPeakProb_pos w Dp) (sum_sortedPeakProb_eq_one hw Dp)
      i₀ i₁ rfl ?_ ?_).trans hVal0
    · rw [hThresh0]; norm_num
    · rw [hThresh1]; norm_num
  · rw [optCapRV_apply]
    let iLast : Fin (sortedCard w Dp) :=
      ⟨sortedCard w Dp - 1, Nat.sub_lt (sortedCard_pos hw Dp) zero_lt_one⟩
    have hLastVal : iLast.val = i₁.val := by
      change sortedCard w Dp - 1 = 1
      rw [hCard]
    have hLastEq : iLast = i₁ := Fin.ext hLastVal
    have hGtLast : discreteThreshold 2 (sortedPeakProb w Dp) iLast < 5 := by
      rw [hLastEq, hThresh1]
      norm_num
    refine (optCapTable_eq_last_of_gt (sortedCard_pos hw Dp) (sortedPeakVal w Dp)
      (by norm_num) (sortedPeakProb_pos w Dp) (sum_sortedPeakProb_eq_one hw Dp) hGtLast).trans ?_
    change sortedPeakVal w Dp iLast = 30
    rw [hLastEq, hVal1]
  · rw [isMinOn_iff]
    intro c hc
    rw [rvStage2ReducedCost_eq_discreteStage2ReducedCost 2 2 hw Dp 5,
      rvStage2ReducedCost_eq_discreteStage2ReducedCost 2 2 hw Dp c]
    refine isMinOn_discreteStage2_of_eq_threshold i₀ (by norm_num)
      (sortedPeakVal_nonneg w (fun i ↦ by fin_cases i <;> norm_num [Dp]) _)
      (strictMono_sortedPeakVal w Dp).monotone (sortedPeakProb_pos w Dp)
      hThresh0.symm ?_ hc
    simp only [i₀, ↓reduceIte, Set.mem_Icc, hVal0]
    norm_num

end Witness

end Papers.arxiv_2112_06358
