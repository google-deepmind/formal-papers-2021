module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan K. Mishra, Gautam K. Das,
   "Approximation Algorithms For The Dispersion Problems in a Metric Space", arXiv:2105.09313v2,
   https://arxiv.org/abs/2105.09313v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for the $c$-Dispersion Problem in a Metric Space

This module defines the $c$-dispersion objective `pointDispersionCost` and `dispersionCost`,
optimal solutions `IsOptimalDispersion` and `optDispersionCost`, and the canonical dispersion ball
radius `dispersionBallRadius`, matching the Abstract and Sections 1 and 3 of
*Approximation Algorithms For The Dispersion Problems in a Metric Space* (`arXiv:2105.09313`,
`main.tex`:L70, L89, L129–L130).

## Main definitions

- `Papers.arxiv_2105_09313.pointDispersionCost`: $\mathrm{cost}_c(p, S)$, the sum of distances
  from `p` to its `c` nearest neighbors in `S \ {p}`, defined as the minimum sum over `c`-element
  subsets of `S \ {p}` (and proved equal to the sum of the first `c` entries of the sorted distance
  list in `pointDispersionCost_eq_sum_take_sort`).
- `Papers.arxiv_2105_09313.dispersionCost`: $\mathrm{cost}_c(S) = \min_{p \in S}
  \mathrm{cost}_c(p, S)$.
- `Papers.arxiv_2105_09313.IsOptimalDispersion`: optimality predicate for a `k`-element subset
  `Sstar ⊆ P`.
- `Papers.arxiv_2105_09313.optDispersionCost`: maximum of `dispersionCost c S` over all
  `k`-element subsets `S ⊆ P`.
- `Papers.arxiv_2105_09313.dispersionBallRadius`: the radius $\mathrm{cost}_c(S^*) / (2c)$ used
  in the ball analysis of Section 3.

## Main results

- `Papers.arxiv_2105_09313.pointDispersionCost_le_sum` and
  `Papers.arxiv_2105_09313.exists_card_eq_pointDispersionCost`: exact characterization of
  `pointDispersionCost`.
- `Papers.arxiv_2105_09313.pointDispersionCost_eq_sum_take_sort`: equivalence between the
  `c`-subset minimum definition and summing the `c` smallest distances in sorted order.
- `Papers.arxiv_2105_09313.dispersionCost_le_of_subset`: shrinking a subset (while keeping size
  `≥ c + 1`) can only increase `dispersionCost`.
- `Papers.arxiv_2105_09313.dispersionCost_one_insert`: exact incremental identity for `c = 1`.
- `Papers.arxiv_2105_09313.exists_isOptimalDispersion`: every finite set `P` with `k ≤ P.card`
  admits an optimal `k`-element subset.
-/

public section

namespace Papers.arxiv_2105_09313

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The point dispersion cost $\mathrm{cost}_c(p, S)$ (`main.tex`:L70, L89): the sum of distances
from `p` to the `c` nearest points in `S \ {p}`, defined as the minimum of `∑ q ∈ T, dist p q` over
all `c`-element subsets `T ⊆ S \ {p}`. Returns `0` when fewer than `c` points of `S` differ from
`p`. -/
noncomputable def pointDispersionCost (c : ℕ) (p : X) (S : Finset X) : ℝ := by
  classical
  exact if h : ((S.erase p).powersetCard c).Nonempty then
    ((S.erase p).powersetCard c).inf' h fun T ↦ ∑ q ∈ T, dist p q
  else 0

/-- The set dispersion cost $\mathrm{cost}_c(S) = \min_{p \in S} \mathrm{cost}_c(p, S)$
(`main.tex`:L70, L89). Returns `0` when `S` is empty. -/
noncomputable def dispersionCost (c : ℕ) (S : Finset X) : ℝ :=
  if h : S.Nonempty then
    S.inf' h fun p ↦ pointDispersionCost c p S
  else 0

/-- A subset `Sstar ⊆ P` of cardinality `k` is an optimal solution to the $c$-dispersion problem on
`(P, k)` (`main.tex`:L129) if it maximizes `dispersionCost c` among all `k`-element subsets of
`P`. -/
structure IsOptimalDispersion (c k : ℕ) (P Sstar : Finset X) : Prop where
  /-- `Sstar` is a subset of `P`. -/
  subset : Sstar ⊆ P
  /-- `Sstar` has cardinality `k`. -/
  card_eq : Sstar.card = k
  /-- `Sstar` maximizes `dispersionCost c` over all `k`-element subsets of `P`. -/
  le_cost : ∀ S ⊆ P, S.card = k → dispersionCost c S ≤ dispersionCost c Sstar

/-- The optimal $c$-dispersion value $\max_{S \subseteq P, |S| = k} \mathrm{cost}_c(S)$
(`main.tex`:L129). Returns `0` when `P.card < k`. -/
noncomputable def optDispersionCost (c k : ℕ) (P : Finset X) : ℝ :=
  if h : (P.powersetCard k).Nonempty then
    (P.powersetCard k).sup' h fun S ↦ dispersionCost c S
  else 0

/-- The ball radius $\mathrm{cost}_c(S^*) / (2c)$ from Section 3 (`main.tex`:L130). -/
noncomputable def dispersionBallRadius (c : ℕ) (Sstar : Finset X) : ℝ :=
  dispersionCost c Sstar / (2 * (c : ℝ))

/-- Characterization of `IsOptimalDispersion`. -/
theorem isOptimalDispersion_iff {c k : ℕ} {P Sstar : Finset X} :
    IsOptimalDispersion c k P Sstar ↔
      Sstar ⊆ P ∧ Sstar.card = k ∧
        ∀ S ⊆ P, S.card = k → dispersionCost c S ≤ dispersionCost c Sstar :=
  ⟨fun h ↦ ⟨h.subset, h.card_eq, h.le_cost⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Formula for `dispersionBallRadius`. -/
theorem dispersionBallRadius_eq (c : ℕ) (Sstar : Finset X) :
    dispersionBallRadius c Sstar = dispersionCost c Sstar / (2 * (c : ℝ)) := by
  rfl

/-- `c * (2 * dispersionBallRadius c Sstar) = dispersionCost c Sstar` for `1 ≤ c`. -/
theorem cast_mul_two_mul_dispersionBallRadius {c : ℕ} (hc : 1 ≤ c) (Sstar : Finset X) :
    (c : ℝ) * (2 * dispersionBallRadius c Sstar) = dispersionCost c Sstar := by
  have hcpos : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dispersionBallRadius_eq]
  have : (c : ℝ) * (2 * (dispersionCost c Sstar / (2 * (c : ℝ)))) =
      (2 * (c : ℝ)) * (dispersionCost c Sstar / (2 * (c : ℝ))) := by ring
  rw [this, mul_div_cancel₀ _ (by positivity)]

/-- Multiplying out the denominator in `dispersionBallRadius c Sstar ≤ y`. -/
theorem dispersionCost_le_two_mul_of_dispersionBallRadius_le {c : ℕ} (hc : 1 ≤ c)
    {Sstar : Finset X} {y : ℝ} (h : dispersionBallRadius c Sstar ≤ y) :
    dispersionCost c Sstar ≤ 2 * (c : ℝ) * y := by
  rw [dispersionBallRadius_eq] at h
  have h2c : (0 : ℝ) < 2 * (c : ℝ) := by positivity
  rwa [div_le_iff₀ h2c, mul_comm] at h

/-- `pointDispersionCost c p S` is bounded above by the distance sum over any `c`-element subset of
`S \ {p}`. -/
theorem pointDispersionCost_le_sum {c : ℕ} {p : X} {S T : Finset X}
    (hTS : T ⊆ S) (hpT : p ∉ T) (hcard : T.card = c) :
    pointDispersionCost c p S ≤ ∑ q ∈ T, dist p q := by
  classical
  have hTmem : T ∈ (S.erase p).powersetCard c := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hcard⟩
    intro q hq
    exact Finset.mem_erase.mpr ⟨fun hqp ↦ hpT (hqp ▸ hq), hTS hq⟩
  have hne : ((S.erase p).powersetCard c).Nonempty := ⟨T, hTmem⟩
  rw [pointDispersionCost, dite_eq_left hne]
  exact Finset.inf'_le _ hTmem

/-- Whenever `S` contains at least `c` points distinct from `p` (i.e., `c + 1 ≤ S.card`, or
`p ∉ S` and `c ≤ S.card`), there exists a `c`-element subset `T ⊆ S \ {p}` achieving
`pointDispersionCost c p S`. -/
theorem exists_card_eq_pointDispersionCost {c : ℕ} {p : X} {S : Finset X}
    (hcard : c + 1 ≤ S.card) :
    ∃ T ⊆ S, p ∉ T ∧ T.card = c ∧ pointDispersionCost c p S = ∑ q ∈ T, dist p q := by
  classical
  have herase : c ≤ (S.erase p).card := by
    by_cases hp : p ∈ S
    · rw [Finset.card_erase_of_mem hp]; omega
    · rw [Finset.erase_eq_of_notMem hp]; omega
  have hne : ((S.erase p).powersetCard c).Nonempty := by
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq herase
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩⟩
  obtain ⟨T, hTmem, hTeq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun T ↦ ∑ q ∈ T, dist p q)
  rw [Finset.mem_powersetCard] at hTmem
  refine ⟨T, hTmem.1.trans (Finset.erase_subset p S), fun hpT ↦
    (Finset.mem_erase.mp (hTmem.1 hpT)).1 rfl, hTmem.2, ?_⟩
  rw [pointDispersionCost, dite_eq_left hne, hTeq]

/-- Whenever `p ∉ S` and `c ≤ S.card`, there exists a `c`-element subset `T ⊆ S` achieving
`pointDispersionCost c p S`. -/
theorem exists_card_eq_pointDispersionCost_of_notMem {c : ℕ} {p : X} {S : Finset X}
    (hp : p ∉ S) (hcard : c ≤ S.card) :
    ∃ T ⊆ S, T.card = c ∧ pointDispersionCost c p S = ∑ q ∈ T, dist p q := by
  classical
  have herase : c ≤ (S.erase p).card := by
    rw [Finset.erase_eq_of_notMem hp]; exact hcard
  have hne : ((S.erase p).powersetCard c).Nonempty := by
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq herase
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩⟩
  obtain ⟨T, hTmem, hTeq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun T ↦ ∑ q ∈ T, dist p q)
  rw [Finset.mem_powersetCard] at hTmem
  refine ⟨T, hTmem.1.trans (Finset.erase_subset p S), hTmem.2, ?_⟩
  rw [pointDispersionCost, dite_eq_left hne, hTeq]

/-- Whenever `c + 1 ≤ S.card`, a lower bound holding for every `c`-element subset of `S \ {p}`
holds for `pointDispersionCost c p S`. -/
theorem le_pointDispersionCost {c : ℕ} {p : X} {S : Finset X} {r : ℝ}
    (hcard : c + 1 ≤ S.card)
    (h : ∀ T ⊆ S, p ∉ T → T.card = c → r ≤ ∑ q ∈ T, dist p q) :
    r ≤ pointDispersionCost c p S := by
  obtain ⟨T, hTS, hpT, hTcard, hTeq⟩ := exists_card_eq_pointDispersionCost hcard
  rw [hTeq]
  exact h T hTS hpT hTcard

/-- `pointDispersionCost` is always nonnegative. -/
theorem pointDispersionCost_nonneg (c : ℕ) (p : X) (S : Finset X) :
    0 ≤ pointDispersionCost c p S := by
  classical
  unfold pointDispersionCost
  split_ifs with hne
  · rw [Finset.le_inf'_iff]
    intro T _
    exact Finset.sum_nonneg fun q _ ↦ dist_nonneg
  · exact le_rfl

/-- `pointDispersionCost` is anti-monotone in the set `S` whenever `c + 1 ≤ S₁.card`. -/
theorem pointDispersionCost_le_of_subset {c : ℕ} {p : X} {S₁ S₂ : Finset X}
    (hsub : S₁ ⊆ S₂) (hcard : c + 1 ≤ S₁.card) :
    pointDispersionCost c p S₂ ≤ pointDispersionCost c p S₁ := by
  obtain ⟨T, hTS₁, hpT, hTcard, hTeq⟩ := exists_card_eq_pointDispersionCost (p := p) hcard
  rw [hTeq]
  exact pointDispersionCost_le_sum (hTS₁.trans hsub) hpT hTcard

/-- For `c = 1`, `pointDispersionCost 1 p S` is at most `dist p q` for every `q ∈ S` with
`q ≠ p`. -/
theorem pointDispersionCost_one_le {p q : X} {S : Finset X} (hq : q ∈ S) (hqp : q ≠ p) :
    pointDispersionCost 1 p S ≤ dist p q := by
  have h := pointDispersionCost_le_sum (c := 1) (p := p) (S := S) (T := {q})
    (Finset.singleton_subset_iff.mpr hq) (by simpa [eq_comm] using hqp) (Finset.card_singleton q)
  simpa only [Finset.sum_singleton] using h

/-- For `c = 1` and `2 ≤ S.card`, `pointDispersionCost 1 p S` is attained by some `q ∈ S` with
`q ≠ p`. -/
theorem exists_mem_eq_pointDispersionCost_one {p : X} {S : Finset X} (hcard : 2 ≤ S.card) :
    ∃ q ∈ S, q ≠ p ∧ pointDispersionCost 1 p S = dist p q := by
  obtain ⟨T, hTS, hpT, hTcard, hTeq⟩ :=
    exists_card_eq_pointDispersionCost (c := 1) (p := p) hcard
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hTcard
  refine ⟨q, hTS (Finset.mem_singleton_self q), fun hqp ↦ hpT (hqp ▸ Finset.mem_singleton_self q),
    ?_⟩
  simpa only [Finset.sum_singleton] using hTeq

/-- `dispersionCost c S` is at most `pointDispersionCost c p S` for every `p ∈ S`. -/
theorem dispersionCost_le_pointDispersionCost {c : ℕ} {p : X} {S : Finset X} (hp : p ∈ S) :
    dispersionCost c S ≤ pointDispersionCost c p S := by
  have hne : S.Nonempty := ⟨p, hp⟩
  rw [dispersionCost, dite_eq_left hne]
  exact Finset.inf'_le _ hp

/-- `r ≤ dispersionCost c S` whenever `S` is nonempty and `r ≤ pointDispersionCost c p S` for all
`p ∈ S`. -/
theorem le_dispersionCost {c : ℕ} {S : Finset X} {r : ℝ} (hne : S.Nonempty)
    (h : ∀ p ∈ S, r ≤ pointDispersionCost c p S) :
    r ≤ dispersionCost c S := by
  rw [dispersionCost, dite_eq_left hne, Finset.le_inf'_iff]
  exact h

/-- Whenever `S` is nonempty, `dispersionCost c S` is attained at some `p ∈ S`. -/
theorem exists_mem_eq_dispersionCost {c : ℕ} {S : Finset X} (hne : S.Nonempty) :
    ∃ p ∈ S, dispersionCost c S = pointDispersionCost c p S := by
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' hne (fun p ↦ pointDispersionCost c p S)
  exact ⟨p, hp, by rw [dispersionCost, dite_eq_left hne, hpeq]⟩

/-- `dispersionCost` is always nonnegative. -/
theorem dispersionCost_nonneg (c : ℕ) (S : Finset X) : 0 ≤ dispersionCost c S := by
  unfold dispersionCost
  split_ifs with hne
  · rw [Finset.le_inf'_iff]
    intro p _
    exact pointDispersionCost_nonneg c p S
  · exact le_rfl

/-- `dispersionBallRadius` is always nonnegative. -/
theorem dispersionBallRadius_nonneg (c : ℕ) (Sstar : Finset X) :
    0 ≤ dispersionBallRadius c Sstar := by
  unfold dispersionBallRadius
  exact div_nonneg (dispersionCost_nonneg c Sstar) (by positivity)

/-- `dispersionBallRadius c Sstar ≤ dispersionCost c Sstar` for `1 ≤ c`. -/
theorem dispersionBallRadius_le_dispersionCost {c : ℕ} (hc : 1 ≤ c) (Sstar : Finset X) :
    dispersionBallRadius c Sstar ≤ dispersionCost c Sstar := by
  rw [dispersionBallRadius_eq]
  have h2c : (1 : ℝ) ≤ 2 * (c : ℝ) := by
    have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  exact div_le_self (dispersionCost_nonneg c Sstar) h2c

/-- Anti-monotonicity of `dispersionCost`: if `S₁ ⊆ S₂` and `c + 1 ≤ S₁.card`, then
`dispersionCost c S₂ ≤ dispersionCost c S₁`. Used for the base case of Theorem 3.5
(`main.tex`:L175). -/
theorem dispersionCost_le_of_subset {c : ℕ} {S₁ S₂ : Finset X}
    (hsub : S₁ ⊆ S₂) (hcard : c + 1 ≤ S₁.card) :
    dispersionCost c S₂ ≤ dispersionCost c S₁ := by
  have hne₁ : S₁.Nonempty := Finset.card_pos.mp (by omega)
  refine le_dispersionCost hne₁ fun p hp₁ ↦ ?_
  exact (dispersionCost_le_pointDispersionCost (hsub hp₁)).trans
    (pointDispersionCost_le_of_subset hsub hcard)

/-- For `c = 1`, inserting a new point `p ∉ S` into a set `S` of size at least `2` gives
`dispersionCost 1 (insert p S) = min (dispersionCost 1 S) (pointDispersionCost 1 p (insert p S))`.
This algebraic identity enables the $O(n)$-per-iteration greedy update for `c = 1`. -/
theorem dispersionCost_one_insert {p : X} {S : Finset X} [DecidableEq X]
    (hcard : 2 ≤ S.card) (hp : p ∉ S) :
    dispersionCost 1 (insert p S) =
      min (dispersionCost 1 S) (pointDispersionCost 1 p (insert p S)) := by
  have hneIns : (insert p S).Nonempty := Finset.insert_nonempty p S
  apply le_antisymm
  · refine le_min ?_ (dispersionCost_le_pointDispersionCost (Finset.mem_insert_self p S))
    exact dispersionCost_le_of_subset (Finset.subset_insert p S) hcard
  · refine le_dispersionCost hneIns fun q hq ↦ ?_
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact min_le_right _ _
    · have hcardIns : 2 ≤ (insert p S).card := by
        rw [Finset.card_insert_of_notMem hp]; omega
      refine le_pointDispersionCost hcardIns fun T hTsub hqT hTcard ↦ ?_
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hTcard
      rw [Finset.sum_singleton]
      have hr : r ∈ insert p S := hTsub (Finset.mem_singleton_self r)
      have hrq : r ≠ q := fun h ↦ hqT (h ▸ Finset.mem_singleton_self r)
      rcases Finset.mem_insert.mp hr with hrp | hrS
      · rw [hrp]
        calc min (dispersionCost 1 S) (pointDispersionCost 1 p (insert p S))
            ≤ pointDispersionCost 1 p (insert p S) := min_le_right _ _
          _ ≤ dist p q :=
            pointDispersionCost_one_le (Finset.mem_insert_of_mem hqS) (hrp ▸ hrq).symm
          _ = dist q p := dist_comm p q
      · calc min (dispersionCost 1 S) (pointDispersionCost 1 p (insert p S))
            ≤ dispersionCost 1 S := min_le_left _ _
          _ ≤ pointDispersionCost 1 q S := dispersionCost_le_pointDispersionCost hqS
          _ ≤ dist q r := pointDispersionCost_one_le hrS hrq

private lemma sum_take_le_sum_sublist_of_sorted {c : ℕ} {l s : List ℝ}
    (hsorted : l.Pairwise (· ≤ ·)) (hsub : List.Sublist s l) (hlen : s.length = c) :
    (l.take c).sum ≤ s.sum := by
  induction hsub generalizing c with
  | slnil =>
    subst hlen
    simp
  | cons a hsub ih =>
    cases c with
    | zero =>
      simp [List.eq_nil_of_length_eq_zero hlen]
    | succ m =>
      rename_i s₀ l₂
      have hsorted' : l₂.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsorted).2
      have hle_all : ∀ x ∈ l₂, a ≤ x := (List.pairwise_cons.mp hsorted).1
      have ih_m := ih hsorted' hlen
      have hsub_len : m + 1 ≤ l₂.length := hlen ▸ hsub.length_le
      have htake_eq : (a :: l₂).take (m + 1) = a :: l₂.take m := rfl
      have htake_l₂ : l₂.take (m + 1) = l₂.take m ++ [l₂[m]] := by
        rw [List.take_succ_eq_append_getElem (by omega)]
      have ha_le : a ≤ l₂[m] := hle_all l₂[m] (List.getElem_mem (by omega))
      rw [htake_eq, List.sum_cons]
      rw [htake_l₂, List.sum_append, List.sum_singleton] at ih_m
      linarith
  | cons_cons a hsub ih =>
    cases c with
    | zero => simp at hlen
    | succ m =>
      have hsorted' := (List.pairwise_cons.mp hsorted).2
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.take_succ_cons, List.sum_cons]
      linarith [ih hsorted' hlen]

private lemma sum_take_le_of_perm_sublist {c : ℕ} {l l' s : List ℝ}
    (hsorted : l.Pairwise (· ≤ ·)) (hperm : l'.Perm l) (hsub : List.Sublist s l')
    (hlen : s.length = c) :
    (l.take c).sum ≤ s.sum := by
  obtain ⟨t, ht_perm, ht_sub⟩ := hsub.subperm.trans hperm.subperm
  rw [← ht_perm.sum_eq]
  exact sum_take_le_sum_sublist_of_sorted hsorted ht_sub (ht_perm.length_eq.trans hlen)

/-- `pointDispersionCost c p S` equals the sum of the `c` smallest distances from `p` to points in
`S \ {p}` (obtained by sorting the distance list of `S \ {p}` in non-decreasing order and taking
the first `c` entries). -/
theorem pointDispersionCost_eq_sum_take_sort {c : ℕ} {p : X} {S : Finset X}
    {l : List X} (hl_nodup : l.Nodup) (hl_mem : ∀ q, q ∈ l ↔ q ∈ S ∧ q ≠ p)
    (hcard : c ≤ l.length) :
    pointDispersionCost c p S =
      (((l.map (dist p)).mergeSort (· ≤ ·)).take c).sum := by
  classical
  have hl_toFinset : l.toFinset = S.erase p := by
    ext q
    simp [List.mem_toFinset, hl_mem, Finset.mem_erase, and_comm]
  have hcard_erase : c ≤ (S.erase p).card := by
    rw [← hl_toFinset, List.toFinset_card_of_nodup hl_nodup]
    exact hcard
  set ds : List ℝ := (l.map (dist p)).mergeSort (· ≤ ·)
  have hds_perm : ds.Perm (l.map (dist p)) := List.mergeSort_perm _ _
  have hds_sorted : ds.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
  apply le_antisymm
  · let l' : List X := l.mergeSort (fun a b ↦ decide (dist p a ≤ dist p b))
    have hl'_perm : l'.Perm l := List.mergeSort_perm _ _
    have hl'_nodup : l'.Nodup := hl'_perm.nodup_iff.mpr hl_nodup
    have hl'_len : c ≤ l'.length := by rw [hl'_perm.length_eq]; exact hcard
    have hl'_sorted : (l'.map (dist p)).Pairwise (· ≤ ·) := by
      have hpw : l'.Pairwise (fun a b ↦ dist p a ≤ dist p b) := by
        have hraw := List.pairwise_mergeSort (le := fun a b ↦ decide (dist p a ≤ dist p b))
          (by
            intro a b c hab hbc
            simp only [decide_eq_true_eq] at hab hbc ⊢
            exact hab.trans hbc)
          (by intro a b; simp [le_total]) l
        exact hraw.imp fun h ↦ by simpa only [decide_eq_true_eq] using h
      exact List.pairwise_map.mpr hpw
    have hmap_eq : l'.map (dist p) = ds :=
      ((hl'_perm.map (dist p)).trans hds_perm.symm).eq_of_pairwise' hl'_sorted hds_sorted
    let tList : List X := l'.take c
    have ht_nodup : tList.Nodup := hl'_nodup.sublist (List.take_sublist c l')
    have ht_len : tList.length = c := List.length_take_of_le hl'_len
    have ht_mem : ∀ q ∈ tList, q ∈ S ∧ q ≠ p := fun q hq ↦
      (hl_mem q).mp (hl'_perm.subset (List.mem_of_mem_take hq))
    have hT_sub : tList.toFinset ⊆ S := fun q hq ↦
      (ht_mem q (List.mem_toFinset.mp hq)).1
    have hp_not_mem : p ∉ tList.toFinset := fun hp ↦
      (ht_mem p (List.mem_toFinset.mp hp)).2 rfl
    have hT_card : tList.toFinset.card = c := by
      rw [List.toFinset_card_of_nodup ht_nodup, ht_len]
    calc pointDispersionCost c p S
        ≤ ∑ q ∈ tList.toFinset, dist p q :=
          pointDispersionCost_le_sum hT_sub hp_not_mem hT_card
      _ = (tList.map (dist p)).sum := List.sum_toFinset _ ht_nodup
      _ = ((l'.map (dist p)).take c).sum := by rw [List.map_take]
      _ = (ds.take c).sum := by rw [hmap_eq]
  · have hne : ((S.erase p).powersetCard c).Nonempty := by
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_erase
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩⟩
    rw [pointDispersionCost, dite_eq_left hne, Finset.le_inf'_iff]
    intro T hTmem
    rw [Finset.mem_powersetCard] at hTmem
    have hTS : T ⊆ S := hTmem.1.trans (Finset.erase_subset p S)
    have hpT : p ∉ T := fun hp ↦ (Finset.mem_erase.mp (hTmem.1 hp)).1 rfl
    let s : List X := l.filter (· ∈ T)
    have hs_sub : List.Sublist s l := List.filter_sublist
    have hs_nodup : s.Nodup := hl_nodup.sublist hs_sub
    have hs_toFinset : s.toFinset = T := by
      ext q
      simp only [s, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hl_mem]
      exact ⟨fun h ↦ h.2, fun hqT ↦ ⟨⟨hTS hqT, fun hqp ↦ hpT (hqp ▸ hqT)⟩, hqT⟩⟩
    have hs_len : s.length = c := by
      rw [← List.toFinset_card_of_nodup hs_nodup, hs_toFinset, hTmem.2]
    have hsum_eq : ∑ q ∈ T, dist p q = (s.map (dist p)).sum := by
      rw [← hs_toFinset, List.sum_toFinset _ hs_nodup]
    rw [hsum_eq]
    exact sum_take_le_of_perm_sublist hds_sorted hds_perm.symm (hs_sub.map (dist p))
      (by simp [hs_len])

/-- Every finite point set `P` with `k ≤ P.card` admits an optimal `k`-element subset. -/
theorem exists_isOptimalDispersion {c k : ℕ} {P : Finset X} (hk : k ≤ P.card) :
    ∃ Sstar : Finset X, IsOptimalDispersion c k P Sstar := by
  have hne : (P.powersetCard k).Nonempty := by
    obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq hk
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨hSP, hScard⟩⟩
  obtain ⟨Sstar, hSmem, hSeq⟩ := Finset.exists_mem_eq_sup' hne (fun S ↦ dispersionCost c S)
  rw [Finset.mem_powersetCard] at hSmem
  refine ⟨Sstar, ⟨hSmem.1, hSmem.2, fun S hSP hScard ↦ ?_⟩⟩
  rw [← hSeq]
  exact Finset.le_sup' (fun S ↦ dispersionCost c S) (Finset.mem_powersetCard.mpr ⟨hSP, hScard⟩)

/-- `optDispersionCost c k P` equals `dispersionCost c Sstar` for every optimal `Sstar`. -/
theorem IsOptimalDispersion.dispersionCost_eq {c k : ℕ} {P Sstar : Finset X}
    (hopt : IsOptimalDispersion c k P Sstar) :
    dispersionCost c Sstar = optDispersionCost c k P := by
  have hmem : Sstar ∈ P.powersetCard k := Finset.mem_powersetCard.mpr ⟨hopt.subset, hopt.card_eq⟩
  have hne : (P.powersetCard k).Nonempty := ⟨Sstar, hmem⟩
  rw [optDispersionCost, dite_eq_left hne]
  apply le_antisymm
  · exact Finset.le_sup' (fun S ↦ dispersionCost c S) hmem
  · rw [Finset.sup'_le_iff]
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    exact hopt.le_cost S hS.1 hS.2

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- In a genuine metric space, if `1 ≤ c` and `c + 1 ≤ S.card`, then
`0 < pointDispersionCost c p S`. -/
theorem pointDispersionCost_pos {c : ℕ} {p : X} {S : Finset X}
    (hc : 1 ≤ c) (hcard : c + 1 ≤ S.card) :
    0 < pointDispersionCost c p S := by
  obtain ⟨T, _, hpT, hTcard, hTeq⟩ := exists_card_eq_pointDispersionCost (p := p) hcard
  rw [hTeq]
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  exact Finset.sum_pos (fun q hq ↦ dist_pos.mpr fun h ↦ hpT (h ▸ hq)) hTne

/-- In a genuine metric space, if `1 ≤ c` and `c + 1 ≤ S.card`, then `0 < dispersionCost c S`. -/
theorem dispersionCost_pos {c : ℕ} {S : Finset X} (hc : 1 ≤ c) (hcard : c + 1 ≤ S.card) :
    0 < dispersionCost c S := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, _, hpeq⟩ := exists_mem_eq_dispersionCost (c := c) hne
  rw [hpeq]
  exact pointDispersionCost_pos hc hcard

/-- In a genuine metric space, if `1 ≤ c` and `c + 1 ≤ Sstar.card`, then
`0 < dispersionBallRadius c Sstar`. -/
theorem dispersionBallRadius_pos {c : ℕ} {Sstar : Finset X}
    (hc : 1 ≤ c) (hcard : c + 1 ≤ Sstar.card) :
    0 < dispersionBallRadius c Sstar := by
  unfold dispersionBallRadius
  exact div_pos (dispersionCost_pos hc hcard) (by positivity)

end Metric

end Papers.arxiv_2105_09313
