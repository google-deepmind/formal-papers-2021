module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Anil Maheshwari,
   Michiel Smid, "Exact and Approximation Algorithms for Many-To-Many Point Matching in the
   Plane", arXiv:2109.07524, https://arxiv.org/abs/2109.07524. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07524.MatchDS
public import Papers.arxiv_2109_07524.HungarianSearchDS
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gabow–Tarjan Bit-Scaling Algorithm on Bi-Clique Instances (`arXiv:2109.07524`, §5)

Implements the Gabow–Tarjan 1-feasible matching procedure (`match`, `main.tex:642-652`) and
bit-scaling wrapper (`main.tex:628-655`) directly on top of the verified `MATCH` (`MatchDS`) and
Hungarian Search (`HungarianSearchDS`) data structures, proving:

* **Lemma (`main.tex:628-630`)** (`oneOptimal_cost_bound`): any 1-optimal matching `M` satisfies
  `c(M') ≥ c(M) - n` for every perfect matching `M'`.
* **Scaling exactness** (`isMinCostPerfectMatching_of_oneOptimal_scale0`): any 1-optimal matching
  under `inst.scaleShift (nS + nT + 1) 0` is an exact minimum-cost perfect matching of `inst`.
* **Single-scale `gtMatch`** (`gtMatch_spec`): terminates in at most `4 * ⌊√n⌋ + 4` iterations
  with a 1-optimal matching (`IsOneOptimal`), verified via the potential inequality
  `(n - |M|) · Δ_tot ≤ 4 n`.
* **Bit-scaling `gtScaling`** (`gtScaling_spec`, `gtScaling_correct`, `gtScaling_visits_le`):
  computes an exact minimum-cost perfect matching of any `BicliqueInstance` in
  `O((log(n W_max) + 1) · (√n + 1) · (coverSize + n) · log(coverSize + n + 3))` total tree visits.
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.Algorithms.Lean.MaxFlow

section OneOptimalAndScaling

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- For any perfect matching `M`, summing `y u` over `L` and `z v` over `R` equals summing
`y e.1 + z e.2` over `e ∈ M`. -/
private theorem sum_duals_eq_sum_perfect {G : L × R → Bool} {M : Finset (L × R)}
    (hM : IsPerfectMatching G M) (y : L → ℤ) (z : R → ℤ) :
    (∑ u : L, y u) + (∑ v : R, z v) = ∑ e ∈ M, (y e.1 + z e.2) := by
  have h1 : ∑ u : L, y u = ∑ e ∈ M, y e.1 := by
    have hinj : Set.InjOn Prod.fst (M : Set (L × R)) := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : a₁ = a₂)
      exact Prod.ext rfl (hM.1.2.1 a₁ b₁ b₂ h₁ h₂)
    have himg : M.image Prod.fst = Finset.univ := by
      simpa [matchedLeft] using hM.2.1
    rw [← himg, Finset.sum_image hinj]
  have h2 : ∑ v : R, z v = ∑ e ∈ M, z e.2 := by
    have hinj : Set.InjOn Prod.snd (M : Set (L × R)) := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : b₁ = b₂)
      exact Prod.ext (hM.1.2.2 a₁ a₂ b₁ h₁ h₂) rfl
    have himg : M.image Prod.snd = Finset.univ := by
      simpa [matchedRight] using hM.2.2
    rw [← himg, Finset.sum_image hinj]
  rw [h1, h2, Finset.sum_add_distrib]

/-- **Lemma (`main.tex:628-630`, Gabow–Tarjan 1989)**: if `M` is a 1-optimal matching and `M'` is
any perfect matching of `G`, then `matchingCost c M - Fintype.card L ≤ matchingCost c M'`. -/
theorem oneOptimal_cost_bound {G : L × R → Bool} {c : L × R → ℤ}
    {y : L → ℤ} {z : R → ℤ} {M M' : Finset (L × R)}
    (hopt : IsOneOptimal G c y z M) (hM' : IsPerfectMatching G M') :
    matchingCost c M - (Fintype.card L : ℤ) ≤ matchingCost c M' := by
  rw [isOneOptimal_iff] at hopt
  have hfeas := isOneFeasible_iff.mp hopt.2
  have hM : IsPerfectMatching G M := hopt.1
  have hcard' : M'.card = Fintype.card L := by
    have h1 := card_matchedLeft hM'.1
    rw [hM'.2.1, Finset.card_univ] at h1
    exact h1.symm
  have hsumM : matchingCost c M = (∑ u : L, y u) + (∑ v : R, z v) := by
    rw [sum_duals_eq_sum_perfect hM y z, matchingCost]
    exact Finset.sum_congr rfl fun e he => (hfeas.2.2 e he).symm
  have hsumM' : (∑ u : L, y u) + (∑ v : R, z v) ≤ matchingCost c M' + (Fintype.card L : ℤ) := by
    rw [sum_duals_eq_sum_perfect hM' y z, matchingCost]
    calc ∑ e ∈ M', (y e.1 + z e.2)
        ≤ ∑ e ∈ M', (c e + 1) := Finset.sum_le_sum fun e he => hfeas.2.1 e.1 e.2 (hM'.1.1 e he)
      _ = (∑ e ∈ M', c e) + (M'.card : ℤ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (∑ e ∈ M', c e) + (Fintype.card L : ℤ) := by rw [hcard']
  omega

/-- **Scaling exactness (`main.tex:632-636`)**: any 1-optimal matching `M` for the `(n + 1)`-scaled
instance `inst.scaleShift (nS + nT + 1) 0` is an exact minimum-cost perfect matching of `inst`. -/
theorem isMinCostPerfectMatching_of_oneOptimal_scale0 {nS nT : ℕ}
    {inst : BicliqueInstance nS nT} {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (hopt : IsOneOptimal (inst.scaleShift (nS + nT + 1) 0).graph
      (inst.scaleShift (nS + nT + 1) 0).cost y z M) :
    IsMinCostPerfectMatching inst.graph inst.cost M := by
  have hperf_sc : IsPerfectMatching (inst.scaleShift (nS + nT + 1) 0).graph M :=
    (isOneOptimal_iff.mp hopt).1
  have hperf : IsPerfectMatching inst.graph M := by
    refine ⟨⟨fun e he => by
      have := hperf_sc.1.1 e he
      rwa [inst.graph_scaleShift] at this,
      hperf_sc.1.2.1, hperf_sc.1.2.2⟩, hperf_sc.2.1, hperf_sc.2.2⟩
  refine ⟨hperf, fun M' hM' => ?_⟩
  have hM'_sc : IsPerfectMatching (inst.scaleShift (nS + nT + 1) 0).graph M' := by
    refine ⟨⟨fun e he => by
      rw [inst.graph_scaleShift]; exact hM'.1.1 e he,
      hM'.1.2.1, hM'.1.2.2⟩, hM'.2.1, hM'.2.2⟩
  have hbound := oneOptimal_cost_bound hopt hM'_sc
  have hcost_sc : ∀ (N : Finset (LeftV nS nT × RightV nS nT)),
      IsPerfectMatching inst.graph N →
      matchingCost (inst.scaleShift (nS + nT + 1) 0).cost N =
        ((nS + nT + 1 : ℕ) : ℤ) * matchingCost inst.cost N + ((nS + nT : ℕ) : ℤ) := by
    intro N hN
    have hcardN : N.card = nS + nT := by
      have h1 := card_matchedLeft hN.1
      rw [hN.2.1, Finset.card_univ, card_leftV] at h1
      exact h1.symm
    rw [matchingCost, matchingCost, Finset.mul_sum]
    have hcongr : ∑ e ∈ N, (inst.scaleShift (nS + nT + 1) 0).cost e =
        ∑ e ∈ N, (((nS + nT + 1 : ℕ) : ℤ) * inst.cost e + 1) := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [BicliqueInstance.cost_eq_natCost, inst.natCost_scaleShift (nS + nT + 1) 0 (hN.1.1 e he),
        BicliqueInstance.cost_eq_natCost]
      simp [pow_zero]
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcardN]
  rw [hcost_sc M hperf, hcost_sc M' hM', card_leftV] at hbound
  have hdiff : ((nS + nT + 1 : ℕ) : ℤ) * (matchingCost inst.cost M - matchingCost inst.cost M') ≤
      ((nS + nT : ℕ) : ℤ) := by
    linarith
  by_contra hlt
  have hge1 : 1 ≤ matchingCost inst.cost M - matchingCost inst.cost M' := by omega
  have hmul : ((nS + nT + 1 : ℕ) : ℤ) * 1 ≤
      ((nS + nT + 1 : ℕ) : ℤ) * (matchingCost inst.cost M - matchingCost inst.cost M') :=
    mul_le_mul_of_nonneg_left hge1 (by positivity)
  omega

end OneOptimalAndScaling

section Step1Augment

variable {nS nT : ℕ}

private theorem eq_of_mem_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : f x = f y) :
    x = y := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (hxy ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hnd.1
    · exact absurd (hxy.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hnd.1
    · exact ih hnd.2 hx' hy'

/-- Step 1 of Gabow–Tarjan `match` (`main.tex:648, 693`) using an `O(1)` `MateTable`: call
`findMaximalAPsWithMate`, augment `M` along `N = paths.flatten.toFinset`, update `mate` in
`O(|N|) ≤ O(n)` single-entry writes, and decrease `z(v)` by `1` for `v ∈ matchedRight N`. -/
def gtAugmentStepWithMate (inst : BicliqueInstance nS nT)
    (y : LeftV nS nT → ℤ) (z : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT)) (mate : MateTable nS nT) :
    Finset (LeftV nS nT × RightV nS nT) × MateTable nS nT × (RightV nS nT → ℤ) × ℕ :=
  let paths := findMaximalAPsWithMate inst y z mate
  let es := paths.flatten
  let N := es.toFinset
  let M' := augment M N
  let mate' := mate.updateEdges es
  let z' := fun v => if v ∈ matchedRight N then z v - 1 else z v
  (M', mate', z', findMaximalAPsVisitsWithMate inst y z mate + es.length)

/-- Step 1 of Gabow–Tarjan `match` (`main.tex:648, 693`) parameterized by `M : Finset`. -/
def gtAugmentStep (inst : BicliqueInstance nS nT)
    (y : LeftV nS nT → ℤ) (z : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT)) :
    Finset (LeftV nS nT × RightV nS nT) × (RightV nS nT → ℤ) × ℕ :=
  let r := gtAugmentStepWithMate inst y z M (MateTable.ofMatching M)
  (r.1, r.2.2.1, r.2.2.2)

/-- Complete correctness, `MateTable` preservation, progress, dual-preservation, and maximality
specification of `gtAugmentStepWithMate` (`main.tex:648, 693`). -/
theorem gtAugmentStepWithMate_spec {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hfeas : IsOneFeasible inst.graph inst.cost y z M) (hmate : IsMateTable M mate) :
    let res := gtAugmentStepWithMate inst y z M mate
    IsOneFeasible inst.graph inst.cost y res.2.2.1 res.1 ∧
      IsMateTable res.1 res.2.1 ∧
      M.card ≤ res.1.card ∧
      ((∃ p, IsEligibleAugmentingPath inst y z M p) → M.card < res.1.card) ∧
      (∀ u, u ∉ matchedLeft res.1 → u ∉ matchedLeft M) ∧
      (∀ v, v ∉ matchedRight res.1 → v ∉ matchedRight M ∧ res.2.2.1 v = z v) ∧
      (¬ ∃ p, IsEligibleAugmentingPath inst y res.2.2.1 res.1 p) ∧
      res.2.2.2 ≤ 6 * (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) := by
  intro res
  set paths := findMaximalAPsWithMate inst y z mate
  set es := paths.flatten
  set N := es.toFinset
  set M' := augment M N
  set z' : RightV nS nT → ℤ := fun v => if v ∈ matchedRight N then z v - 1 else z v
  have hmax := isMaximalDisjointEligibleAPs_iff.mp (findMaximalAPsWithMate_correct hfeas hmate)
  have hM := (isOneFeasible_iff.mp hfeas).1
  have hfeas_e := (isOneFeasible_iff.mp hfeas).2.1
  have hfeas_m := (isOneFeasible_iff.mp hfeas).2.2
  have hN_mem : ∀ e ∈ N, ∃ p ∈ paths, e ∈ p := fun e he =>
    List.mem_flatten.mp (List.mem_toFinset.mp he)
  have hN_match : IsMatching inst.graph N := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨p, hp, hep⟩ := hN_mem e he
      exact (isEligibleAugmentingPath_iff.mp (hmax.1 p hp)).1.edge e hep
    · intro u v₁ v₂ h₁ h₂
      have heq := eq_of_mem_of_nodup_map hmax.2.1
        (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂) rfl
      exact (Prod.mk.inj heq).2
    · intro u₁ u₂ v h₁ h₂
      have heq := eq_of_mem_of_nodup_map hmax.2.2.1
        (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂) rfl
      exact (Prod.mk.inj heq).1
  have hcompat : ∀ u v, (u, v) ∈ M → (u ∈ matchedLeft N ↔ v ∈ matchedRight N) := by
    intro u v huv
    constructor
    · intro hu
      obtain ⟨v', huv'⟩ := mem_matchedLeft.mp hu
      obtain ⟨p, hp, hep⟩ := hN_mem (u, v') huv'
      have hp_aug := (isEligibleAugmentingPath_iff.mp (hmax.1 p hp)).1
      have hv_p : v ∈ matchedRight p.toFinset :=
        (hp_aug.compat_iff hM u v huv).mp (mem_matchedLeft.mpr ⟨v', List.mem_toFinset.mpr hep⟩)
      obtain ⟨u', hu'⟩ := mem_matchedRight.mp hv_p
      exact mem_matchedRight.mpr
        ⟨u', List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨p, hp, List.mem_toFinset.mp hu'⟩)⟩
    · intro hv
      obtain ⟨u', hu'v⟩ := mem_matchedRight.mp hv
      obtain ⟨p, hp, hep⟩ := hN_mem (u', v) hu'v
      have hp_aug := (isEligibleAugmentingPath_iff.mp (hmax.1 p hp)).1
      have hu_p : u ∈ matchedLeft p.toFinset :=
        (hp_aug.compat_iff hM u v huv).mpr (mem_matchedRight.mpr ⟨u', List.mem_toFinset.mpr hep⟩)
      obtain ⟨v', hv'⟩ := mem_matchedLeft.mp hu_p
      exact mem_matchedLeft.mpr
        ⟨v', List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨p, hp, List.mem_toFinset.mp hv'⟩)⟩
  have hM'_match : IsMatching inst.graph M' :=
    isMatching_augment hM hN_match (fun u v huv hv => (hcompat u v huv).mpr hv)
  have hfeas' : IsOneFeasible inst.graph inst.cost y z' M' := by
    rw [isOneFeasible_iff]
    refine ⟨hM'_match, ?_, ?_⟩
    · intro u v hG
      have h1 := hfeas_e u v hG
      dsimp only [z']
      split_ifs <;> omega
    · intro e he
      rcases mem_augment.mp he with heN | ⟨heM, heNotL⟩
      · have hvN : e.2 ∈ matchedRight N := mem_matchedRight.mpr ⟨e.1, heN⟩
        obtain ⟨p, hp, hep⟩ := hN_mem e heN
        have helig := (isEligibleAugmentingPath_iff.mp (hmax.1 p hp)).2 e hep
        simp only [z', hvN, ↓reduceIte]
        omega
      · have hvNotN : e.2 ∉ matchedRight N := fun hvN =>
          heNotL ((hcompat e.1 e.2 heM).mpr hvN)
        simp only [z', hvNotN, ↓reduceIte]
        exact hfeas_m e heM
  have hcard_eq : M'.card = M.card + (matchedLeft N \ matchedLeft M).card :=
    card_augment hM hN_match
  have hcard_le : M.card ≤ M'.card := by omega
  have hcard_lt : (∃ p, IsEligibleAugmentingPath inst y z M p) → M.card < M'.card := by
    rintro ⟨p, hp⟩
    have hpaths_ne : paths ≠ [] := by
      intro hnil
      have hnil' : findMaximalAPsWithMate inst y z mate = [] := hnil
      rcases hmax.2.2.2 p hp with ⟨u, _, hu⟩ | ⟨v, _, hv⟩
      · simp [hnil'] at hu
      · simp [hnil'] at hv
    obtain ⟨q, hq_rest, hq_eq⟩ := List.exists_cons_of_ne_nil hpaths_ne
    have hq_mem : q ∈ paths := by rw [hq_eq]; exact List.mem_cons_self
    have hq_aug := (isEligibleAugmentingPath_iff.mp (hmax.1 q hq_mem)).1
    let e₀ := q.head hq_aug.ne_nil
    have he₀_head : q.head? = some e₀ := List.head?_eq_some_head hq_aug.ne_nil
    have he₀_mem : e₀ ∈ q := List.head_mem hq_aug.ne_nil
    have he₀_N : e₀ ∈ N := List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨q, hq_mem, he₀_mem⟩)
    have hmem_sdiff : e₀.1 ∈ matchedLeft N \ matchedLeft M :=
      Finset.mem_sdiff.mpr ⟨mem_matchedLeft.mpr ⟨e₀.2, he₀_N⟩, hq_aug.head_free e₀ he₀_head⟩
    have hpos : 0 < (matchedLeft N \ matchedLeft M).card := Finset.card_pos.mpr ⟨e₀.1, hmem_sdiff⟩
    omega
  have hML' : matchedLeft M' = matchedLeft M ∪ matchedLeft N := by
    ext u
    simp only [Finset.mem_union, mem_matchedLeft, M', mem_augment]
    constructor
    · rintro ⟨v, hvN | ⟨hvM, _⟩⟩
      · exact Or.inr ⟨v, hvN⟩
      · exact Or.inl ⟨v, hvM⟩
    · rintro (⟨v, hvM⟩ | ⟨v, hvN⟩)
      · by_cases huN : u ∈ matchedLeft N
        · obtain ⟨v', hv'N⟩ := mem_matchedLeft.mp huN
          exact ⟨v', Or.inl hv'N⟩
        · exact ⟨v, Or.inr ⟨hvM, mem_matchedLeft.not.mp huN⟩⟩
      · exact ⟨v, Or.inl hvN⟩
  have hMR' : matchedRight M' = matchedRight M ∪ matchedRight N := by
    ext v
    simp only [Finset.mem_union, mem_matchedRight, M', mem_augment]
    constructor
    · rintro ⟨u, huN | ⟨huM, _⟩⟩
      · exact Or.inr ⟨u, huN⟩
      · exact Or.inl ⟨u, huM⟩
    · rintro (⟨u, huM⟩ | ⟨u, huN⟩)
      · by_cases hvN : v ∈ matchedRight N
        · obtain ⟨u', hu'N⟩ := mem_matchedRight.mp hvN
          exact ⟨u', Or.inl hu'N⟩
        · have huNotN : u ∉ matchedLeft N := fun huN => hvN ((hcompat u v huM).mp huN)
          exact ⟨u, Or.inr ⟨huM, huNotN⟩⟩
      · exact ⟨u, Or.inl huN⟩
  have hfreeL : ∀ u, u ∉ matchedLeft M' → u ∉ matchedLeft M := fun u hu huM =>
    hu (hML' ▸ Finset.mem_union_left _ huM)
  have hfreeR : ∀ v, v ∉ matchedRight M' → v ∉ matchedRight M ∧ z' v = z v := by
    intro v hv
    have hvM : v ∉ matchedRight M := fun h => hv (hMR' ▸ Finset.mem_union_left _ h)
    have hvN : v ∉ matchedRight N := fun h => hv (hMR' ▸ Finset.mem_union_right _ h)
    exact ⟨hvM, by simp only [z', hvN, ↓reduceIte]⟩
  have hno_ap : ¬ ∃ p, IsEligibleAugmentingPath inst y z' M' p := by
    rintro ⟨p, hp⟩
    rw [isEligibleAugmentingPath_iff] at hp
    have hp_notR : ∀ e ∈ p, e.2 ∉ matchedRight N := by
      intro ⟨u, v⟩ he hvN
      have helig := hp.2 (u, v) he
      have hG := hp.1.edge (u, v) he
      have hle := hfeas_e u v hG
      simp only [z', hvN, ↓reduceIte] at helig
      omega
    have hp_chain_M : ∀ (l : List (LeftV nS nT × RightV nS nT)),
        (∀ e ∈ l, e.2 ∉ matchedRight N) →
        l.IsChain (fun a b => (b.1, a.2) ∈ M') →
        (∀ e ∈ l.head?, e.1 ∉ matchedLeft N) →
        l.IsChain (fun a b => (b.1, a.2) ∈ M) ∧ ∀ e ∈ l, e.1 ∉ matchedLeft N := by
      intro l
      induction l with
      | nil => intro _ _ _; exact ⟨by simp, by simp⟩
      | cons a rest ih =>
        intro hnotR hch hhead
        have haL : a.1 ∉ matchedLeft N := hhead a rfl
        cases rest with
        | nil =>
          refine ⟨by simp, fun e he => ?_⟩
          rw [List.mem_singleton.mp he]; exact haL
        | cons b rest' =>
          rw [List.isChain_cons_cons] at hch
          have haNotR : a.2 ∉ matchedRight N := hnotR a List.mem_cons_self
          have hab_M : (b.1, a.2) ∈ M ∧ b.1 ∉ matchedLeft N := by
            rcases mem_augment.mp hch.1 with hN | hMpair
            · exact absurd (mem_matchedRight.mpr ⟨b.1, hN⟩) haNotR
            · exact hMpair
          have hih := ih (fun e he => hnotR e (List.mem_cons_of_mem _ he)) hch.2
            (fun e he => by
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
              subst he; exact hab_M.2)
          refine ⟨List.isChain_cons_cons.mpr ⟨hab_M.1, hih.1⟩, fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | he'
          · exact haL
          · exact hih.2 e he'
    have hhead_notN : ∀ e ∈ p.head?, e.1 ∉ matchedLeft N := fun e he huN =>
      hp.1.head_free e he (hML' ▸ Finset.mem_union_right _ huN)
    have ⟨hchM, hp_notL⟩ := hp_chain_M p hp_notR hp.1.chain hhead_notN
    have hp_old : IsEligibleAugmentingPath inst y z M p := by
      rw [isEligibleAugmentingPath_iff]
      refine ⟨⟨hp.1.ne_nil, hp.1.edge, hp.1.nodup_left, hp.1.nodup_right,
        fun e he => hfreeL e.1 (hp.1.head_free e he),
        fun e he => (hfreeR e.2 (hp.1.last_free e he)).1, hchM⟩, ?_⟩
      intro e he
      have helig := hp.2 e he
      have hvN := hp_notR e he
      simp only [z', hvN, ↓reduceIte] at helig
      exact helig
    rcases hmax.2.2.2 p hp_old with ⟨u, hu_p, hu_flat⟩ | ⟨v, hv_p, hv_flat⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu_p
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hu_flat
      exact hp_notL e he (mem_matchedLeft.mpr ⟨e'.2, heq ▸ List.mem_toFinset.mpr he'⟩)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv_p
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hv_flat
      exact hp_notR e he (mem_matchedRight.mpr ⟨e'.1, heq ▸ List.mem_toFinset.mpr he'⟩)
  have hmate' : IsMateTable M' (mate.updateEdges es) :=
    isMateTable_updateEdges hmate hmax.2.1 hmax.2.2.1 hcompat
  have hes_len : es.length ≤ nS + nT := by
    have hcard : (es.map Prod.fst).toFinset.card = es.length := by
      have hnd := hmax.2.1.dedup
      have := List.card_toFinset (es.map Prod.fst)
      rw [hnd, List.length_map] at this
      exact this
    have huniv : (es.map Prod.fst).toFinset.card ≤ Fintype.card (LeftV nS nT) :=
      Finset.card_le_univ _
    rw [card_leftV] at huniv
    omega
  have hvis_bound : findMaximalAPsVisitsWithMate inst y z mate + es.length ≤
      6 * (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) := by
    have hv := findMaximalAPsWithMate_time_bound hfeas hmate
    have h2 : 2 ≤ 2 * Nat.log 2 (nS + nT + 1) + 2 := by omega
    have hes_le : es.length ≤
        (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) := by
      calc es.length ≤ nS + nT := hes_len
        _ ≤ inst.coverSize + (nS + nT) := by omega
        _ ≤ (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  exact ⟨hfeas', hmate', hcard_le, hcard_lt, hfreeL, hfreeR, hno_ap, hvis_bound⟩

/-- Complete correctness, progress, dual-preservation, and maximality specification of
`gtAugmentStep` (`main.tex:648, 693`). -/
theorem gtAugmentStep_spec {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (hfeas : IsOneFeasible inst.graph inst.cost y z M) :
    let res := gtAugmentStep inst y z M
    IsOneFeasible inst.graph inst.cost y res.2.1 res.1 ∧
      M.card ≤ res.1.card ∧
      ((∃ p, IsEligibleAugmentingPath inst y z M p) → M.card < res.1.card) ∧
      (∀ u, u ∉ matchedLeft res.1 → u ∉ matchedLeft M) ∧
      (∀ v, v ∉ matchedRight res.1 → v ∉ matchedRight M ∧ res.2.1 v = z v) ∧
      (¬ ∃ p, IsEligibleAugmentingPath inst y res.2.1 res.1 p) ∧
      res.2.2 ≤ 6 * (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) := by
  have h := gtAugmentStepWithMate_spec hfeas
    (isMateTable_ofMatching (isOneFeasible_iff.mp hfeas).1)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end Step1Augment

section SingleScaleMatch

variable {nS nT : ℕ}

/-- State of one scale of Gabow–Tarjan `match` (`main.tex:642-655`). -/
structure GTMatchState (nS nT : ℕ) where
  /-- Current 1-feasible matching `M`. -/
  M : Finset (LeftV nS nT × RightV nS nT)
  /-- Two-sided `O(1)` mate table synchronized with `M`. -/
  mate : MateTable nS nT
  /-- Current left dual `y`. -/
  y : LeftV nS nT → ℤ
  /-- Current right dual `z`. -/
  z : RightV nS nT → ℤ
  /-- Cumulative Hungarian-search dual shift `Δ_tot ≥ 0`. -/
  Δtot : ℤ
  /-- Exact accumulated tree visits across all `MATCH` and Hungarian Search calls. -/
  visits : ℕ

/-- One phase of Gabow–Tarjan `match` (Step 2 Hungarian search followed by Step 1 maximal
augmentation; no-op once `M` is already perfect). -/
def gtMatchStep (inst : BicliqueInstance nS nT) (st : GTMatchState nS nT) : GTMatchState nS nT :=
  if st.M.card = nS + nT then st
  else
    let hs := gtHungarianSearchWithMate inst st.y st.z st.mate
    let hsV := gtHungarianSearchVisitsWithMate inst st.y st.z st.mate
    let aug := gtAugmentStepWithMate inst hs.1 hs.2.1 st.M st.mate
    { M := aug.1
      mate := aug.2.1
      y := hs.1
      z := aug.2.2.1
      Δtot := st.Δtot + hs.2.2
      visits := st.visits + hsV + aug.2.2.2 }

/-- Execute `gtMatchStep` for `fuel` phases. -/
def runGTMatchFuel (inst : BicliqueInstance nS nT) :
    ℕ → GTMatchState nS nT → GTMatchState nS nT
  | 0, st => st
  | fuel + 1, st => runGTMatchFuel inst fuel (gtMatchStep inst st)

/-- Single-scale Gabow–Tarjan `match` procedure (`main.tex:642-655`): runs an initial
`gtAugmentStepWithMate` from `(∅, MateTable.empty)` followed by `4 * Nat.sqrt (nS + nT) + 4`
phases of `gtMatchStep`. -/
def gtMatch (inst : BicliqueInstance nS nT)
    (yInit : LeftV nS nT → ℤ) (zInit : RightV nS nT → ℤ) : GTMatchState nS nT :=
  let aug0 := gtAugmentStepWithMate inst yInit zInit ∅ (MateTable.empty nS nT)
  let st0 : GTMatchState nS nT :=
    { M := aug0.1
      mate := aug0.2.1
      y := yInit
      z := aug0.2.2.1
      Δtot := 0
      visits := aug0.2.2.2 }
  runGTMatchFuel inst (4 * Nat.sqrt (nS + nT) + 4) st0

/-- Exact per-phase visit bound combining `findMaximalAPs` (`lem:match-time`) and
`gtHungarianSearch` (`lem:hstime`). -/
def gtPhaseVisitBound (inst : BicliqueInstance nS nT) : ℕ :=
  (17 * inst.coverSize + 31 * (nS + nT) + 3) *
    (2 * Nat.log 2 (inst.coverSize + nS + nT + 3) + 2)

theorem gtPhaseVisitBound_eq (inst : BicliqueInstance nS nT) :
    gtPhaseVisitBound inst =
      (17 * inst.coverSize + 31 * (nS + nT) + 3) *
        (2 * Nat.log 2 (inst.coverSize + nS + nT + 3) + 2) := by rfl

/-- Inductive invariant maintained across every phase of `gtMatch`. -/
private structure GTMatchInv (inst : BicliqueInstance nS nT)
    (yInit : LeftV nS nT → ℤ) (zInit : RightV nS nT → ℤ)
    (st : GTMatchState nS nT) : Prop where
  oneFeas : IsOneFeasible inst.graph inst.cost st.y st.z st.M
  mate_inv : IsMateTable st.M st.mate
  delta_nonneg : 0 ≤ st.Δtot
  free_left : ∀ u, u ∉ matchedLeft st.M → st.y u = yInit u + st.Δtot
  free_right : ∀ v, v ∉ matchedRight st.M → st.z v = zInit v
  no_ap : ¬ ∃ p, IsEligibleAugmentingPath inst st.y st.z st.M p

/-- **Potential bound (`main.tex:654`)**: whenever `(yInit, zInit)` is 0-feasible on `inst` and
has slack at most `4` on some reference perfect matching `MPrev`, every state satisfying
`GTMatchInv` obeys `(n - |M|) · Δ_tot ≤ 4 n`. -/
private theorem gtMatch_potential_bound {inst : BicliqueInstance nS nT}
    {yInit : LeftV nS nT → ℤ} {zInit : RightV nS nT → ℤ}
    {MPrev : Finset (LeftV nS nT × RightV nS nT)}
    (hPrev : IsPerfectMatching inst.graph MPrev)
    (hZeroFeas : ∀ u v, inst.graph (u, v) = true → yInit u + zInit v ≤ inst.cost (u, v))
    (hGap : ∀ e ∈ MPrev, inst.cost e + 1 - (yInit e.1 + zInit e.2) ≤ 4)
    {st : GTMatchState nS nT} (hinv : GTMatchInv inst yInit zInit st) :
    (((nS + nT - st.M.card : ℕ) : ℤ)) * st.Δtot ≤ 4 * ((nS + nT : ℕ) : ℤ) := by
  have hfeas := isOneFeasible_iff.mp hinv.oneFeas
  have hM := hfeas.1
  have hcard_le : st.M.card ≤ nS + nT := by
    have := hM.card_le_card_left
    rwa [card_leftV] at this
  -- Upper bound on S = ∑ u, (y u - yInit u) + ∑ v, (z v - zInit v) via MPrev.
  have hupper : (∑ u : LeftV nS nT, (st.y u - yInit u)) +
      (∑ v : RightV nS nT, (st.z v - zInit v)) ≤ 4 * ((nS + nT : ℕ) : ℤ) := by
    rw [sum_duals_eq_sum_perfect hPrev]
    have hcardPrev : MPrev.card = nS + nT := by
      have h1 := card_matchedLeft hPrev.1
      rw [hPrev.2.1, Finset.card_univ, card_leftV] at h1
      exact h1.symm
    calc ∑ e ∈ MPrev, (st.y e.1 - yInit e.1 + (st.z e.2 - zInit e.2))
        ≤ ∑ _e ∈ MPrev, (4 : ℤ) := by
          refine Finset.sum_le_sum fun ⟨u, v⟩ he => ?_
          have h1 := hfeas.2.1 u v (hPrev.1.1 (u, v) he)
          have h2 := hGap (u, v) he
          dsimp only at h2 ⊢
          omega
      _ = 4 * ((nS + nT : ℕ) : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardPrev]; ring
  -- Split L into matchedLeft M and free left vertices.
  have hsplitL : ∑ u : LeftV nS nT, (st.y u - yInit u) =
      (∑ u ∈ matchedLeft st.M, (st.y u - yInit u)) +
        (∑ u ∈ Finset.univ \ matchedLeft st.M, (st.y u - yInit u)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    congr 1; ext u; simp
  have hsplitR : ∑ v : RightV nS nT, (st.z v - zInit v) =
      (∑ v ∈ matchedRight st.M, (st.z v - zInit v)) +
        (∑ v ∈ Finset.univ \ matchedRight st.M, (st.z v - zInit v)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    congr 1; ext v; simp
  have hmatched_sum : (∑ u ∈ matchedLeft st.M, (st.y u - yInit u)) +
      (∑ v ∈ matchedRight st.M, (st.z v - zInit v)) =
      ∑ e ∈ st.M, (st.y e.1 - yInit e.1 + (st.z e.2 - zInit e.2)) := by
    have hinjL : Set.InjOn Prod.fst (st.M : Set (LeftV nS nT × RightV nS nT)) := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : a₁ = a₂)
      exact Prod.ext rfl (hM.2.1 a₁ b₁ b₂ h₁ h₂)
    have hinjR : Set.InjOn Prod.snd (st.M : Set (LeftV nS nT × RightV nS nT)) := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : b₁ = b₂)
      exact Prod.ext (hM.2.2 a₁ a₂ b₁ h₁ h₂) rfl
    rw [matchedLeft, matchedRight, Finset.sum_image hinjL, Finset.sum_image hinjR,
      Finset.sum_add_distrib]
  have hmatched_nn : 0 ≤ ∑ e ∈ st.M, (st.y e.1 - yInit e.1 + (st.z e.2 - zInit e.2)) := by
    refine Finset.sum_nonneg fun ⟨u, v⟩ he => ?_
    have h1 := hfeas.2.2 (u, v) he
    have h2 := hZeroFeas u v (hM.1 (u, v) he)
    dsimp only at h1 ⊢
    omega
  have hfreeL_sum : ∑ u ∈ Finset.univ \ matchedLeft st.M, (st.y u - yInit u) =
      ((nS + nT - st.M.card : ℕ) : ℤ) * st.Δtot := by
    have hcongr : ∑ u ∈ Finset.univ \ matchedLeft st.M, (st.y u - yInit u) =
        ∑ _u ∈ Finset.univ \ matchedLeft st.M, st.Δtot := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hinv.free_left u (Finset.mem_sdiff.mp hu).2]
      ring
    have hcard_free : (Finset.univ \ matchedLeft st.M).card = nS + nT - st.M.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (matchedLeft st.M))
      rw [card_matchedLeft hM, Finset.card_univ, card_leftV] at h1
      omega
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard_free]
  have hfreeR_sum : ∑ v ∈ Finset.univ \ matchedRight st.M, (st.z v - zInit v) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [hinv.free_right v (Finset.mem_sdiff.mp hv).2, sub_self]
  linarith

private theorem gtMatchStep_spec {inst : BicliqueInstance nS nT}
    {yInit : LeftV nS nT → ℤ} {zInit : RightV nS nT → ℤ}
    {st : GTMatchState nS nT} (hinv : GTMatchInv inst yInit zInit st) :
    let st' := gtMatchStep inst st
    GTMatchInv inst yInit zInit st' ∧
      st'.visits ≤ st.visits + gtPhaseVisitBound inst ∧
      (st.M.card = nS + nT → st' = st) ∧
      (st.M.card < nS + nT → st.M.card + 1 ≤ st'.M.card ∧ st.Δtot + 1 ≤ st'.Δtot) := by
  intro st'
  by_cases hperf : st.M.card = nS + nT
  · have hst' : st' = st := by simp [st', gtMatchStep, hperf]
    rw [hst']
    exact ⟨hinv, Nat.le_add_right _ _, fun _ => rfl, fun hlt => by omega⟩
  · have hM := (isOneFeasible_iff.mp hinv.oneFeas).1
    have hcard_le : st.M.card ≤ nS + nT := by
      have := hM.card_le_card_left; rwa [card_leftV] at this
    have hnotPerf : st.M.card < nS + nT := by omega
    have hhs := gtHungarianSearchWithMate_spec hinv.oneFeas hinv.mate_inv hnotPerf
    set hs := gtHungarianSearchWithMate inst st.y st.z st.mate
    have haug := gtAugmentStepWithMate_spec hhs.1 hinv.mate_inv
    set aug := gtAugmentStepWithMate inst hs.1 hs.2.1 st.M st.mate
    have hst' : st' = {
        M := aug.1
        mate := aug.2.1
        y := hs.1
        z := aug.2.2.1
        Δtot := st.Δtot + hs.2.2
        visits := st.visits + gtHungarianSearchVisitsWithMate inst st.y st.z st.mate +
          aug.2.2.2 } := by
      simp [st', gtMatchStep, hperf, hs, aug]
    have hinv' : GTMatchInv inst yInit zInit st' := by
      rw [hst']
      refine
        { oneFeas := haug.1
          mate_inv := haug.2.1
          delta_nonneg := by dsimp only; have := hinv.delta_nonneg; have := hhs.2.1; omega
          free_left := fun u hu => by
            dsimp only at hu ⊢
            have huM := haug.2.2.2.2.1 u hu
            rw [hhs.2.2.1 u huM, hinv.free_left u huM]
            ring
          free_right := fun v hv => by
            dsimp only at hv ⊢
            have ⟨hvM, hzEq⟩ := haug.2.2.2.2.2.1 v hv
            rw [hzEq, hhs.2.2.2.1 v hvM, hinv.free_right v hvM]
          no_ap := haug.2.2.2.2.2.2.1 }
    have hΔ1 : 1 ≤ hs.2.2 := hhs.2.2.2.2.2.1 hinv.no_ap
    have hcard_inc : st.M.card < aug.1.card := haug.2.2.2.1 hhs.2.2.2.2.1
    have hlog_le : Nat.log 2 (nS + nT + 1) ≤ Nat.log 2 (inst.coverSize + nS + nT + 3) :=
      Nat.log_mono_right (by omega)
    have haug_v : aug.2.2.2 ≤
        6 * (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (inst.coverSize + nS + nT + 3) + 2) :=
      haug.2.2.2.2.2.2.2.trans (Nat.mul_le_mul_left _ (by omega))
    have hhs_v := hhs.2.2.2.2.2.2
    have hv_le : st'.visits ≤ st.visits + gtPhaseVisitBound inst := by
      rw [hst', gtPhaseVisitBound_eq]
      dsimp only
      nlinarith
    exact ⟨hinv', hv_le, fun h => absurd h hperf, fun _ => by rw [hst']; dsimp only; omega⟩

private theorem runGTMatchFuel_inv {inst : BicliqueInstance nS nT}
    {yInit : LeftV nS nT → ℤ} {zInit : RightV nS nT → ℤ} :
    ∀ (fuel : ℕ) (st : GTMatchState nS nT),
      GTMatchInv inst yInit zInit st →
      let stF := runGTMatchFuel inst fuel st
      GTMatchInv inst yInit zInit stF ∧
        stF.visits ≤ st.visits + fuel * gtPhaseVisitBound inst ∧
        (stF.M.card = nS + nT ∨
          (st.M.card + fuel ≤ stF.M.card ∧ st.Δtot + (fuel : ℤ) ≤ stF.Δtot)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv
    exact ⟨hinv, by simp [runGTMatchFuel],
      Or.inr ⟨by simp [runGTMatchFuel], by simp [runGTMatchFuel]⟩⟩
  | succ fuel ih =>
    intro st hinv
    dsimp only [runGTMatchFuel]
    have ⟨hinv1, hv1, hperf1, hinc1⟩ := gtMatchStep_spec hinv
    have ⟨hinvF, hvF, hprogF⟩ := ih (gtMatchStep inst st) hinv1
    refine ⟨hinvF, ?_, ?_⟩
    · have : (fuel + 1) * gtPhaseVisitBound inst =
          gtPhaseVisitBound inst + fuel * gtPhaseVisitBound inst := by ring
      omega
    · by_cases hp : st.M.card = nS + nT
      · have hnoop : ∀ k s, s.M.card = nS + nT → runGTMatchFuel inst k s = s := by
          intro k
          induction k with
          | zero => intro _ _; rfl
          | succ k ihk =>
            intro s hs
            simp [runGTMatchFuel, gtMatchStep, hs, ihk s hs]
        rw [hperf1 hp, hnoop fuel st hp]
        exact Or.inl hp
      · have hM := (isOneFeasible_iff.mp hinv.oneFeas).1
        have hcard_le : st.M.card ≤ nS + nT := by
          have := hM.card_le_card_left; rwa [card_leftV] at this
        have ⟨hM1, hΔ1⟩ := hinc1 (by omega)
        rcases hprogF with hdone | ⟨hMf, hΔf⟩
        · exact Or.inl hdone
        · exact Or.inr ⟨by omega, by push_cast; omega⟩

private theorem runGTMatchFuel_add (inst : BicliqueInstance nS nT) (a b : ℕ)
    (st : GTMatchState nS nT) :
    runGTMatchFuel inst (a + b) st = runGTMatchFuel inst b (runGTMatchFuel inst a st) := by
  induction a generalizing st with
  | zero => simp [runGTMatchFuel]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (gtMatchStep inst st)

/-- **Complete specification of single-scale Gabow–Tarjan `match` (`main.tex:642-655`)**:
given any 0-feasible initial duals `(yInit, zInit)` with gap at most `4` on a reference perfect
matching `MPrev`, `gtMatch` produces a 1-optimal matching in at most `4 * √n + 4` phases and
`(4 * √n + 5) * gtPhaseVisitBound inst` total tree visits. -/
theorem gtMatch_spec {inst : BicliqueInstance nS nT}
    {yInit : LeftV nS nT → ℤ} {zInit : RightV nS nT → ℤ}
    {MPrev : Finset (LeftV nS nT × RightV nS nT)}
    (hPrev : IsPerfectMatching inst.graph MPrev)
    (hZeroFeas : ∀ u v, inst.graph (u, v) = true → yInit u + zInit v ≤ inst.cost (u, v))
    (hGap : ∀ e ∈ MPrev, inst.cost e + 1 - (yInit e.1 + zInit e.2) ≤ 4) :
    let stF := gtMatch inst yInit zInit
    IsOneOptimal inst.graph inst.cost stF.y stF.z stF.M ∧
      stF.visits ≤ (4 * Nat.sqrt (nS + nT) + 5) * gtPhaseVisitBound inst := by
  intro stF
  have hfeas_empty : IsOneFeasible inst.graph inst.cost yInit zInit ∅ := by
    rw [isOneFeasible_iff]
    refine ⟨⟨by simp, by simp, by simp⟩, fun u v hG => ?_, by simp⟩
    have := hZeroFeas u v hG; omega
  have haug0 := gtAugmentStepWithMate_spec hfeas_empty (isMateTable_empty nS nT)
  set aug0 := gtAugmentStepWithMate inst yInit zInit ∅ (MateTable.empty nS nT)
  set st0 : GTMatchState nS nT :=
    { M := aug0.1, mate := aug0.2.1, y := yInit, z := aug0.2.2.1, Δtot := 0, visits := aug0.2.2.2 }
  have hinv0 : GTMatchInv inst yInit zInit st0 :=
    { oneFeas := haug0.1
      mate_inv := haug0.2.1
      delta_nonneg := le_rfl
      free_left := fun u _ => by simp [st0]
      free_right := fun v hv => (haug0.2.2.2.2.2.1 v hv).2
      no_ap := haug0.2.2.2.2.2.2.1 }
  set k₀ := 2 * Nat.sqrt (nS + nT) + 2
  have hfuel_eq : 4 * Nat.sqrt (nS + nT) + 4 = k₀ + k₀ := by omega
  set stMid := runGTMatchFuel inst k₀ st0
  have ⟨hinvMid, hvMid, hprogMid⟩ := runGTMatchFuel_inv k₀ st0 hinv0
  change GTMatchInv inst yInit zInit stMid at hinvMid
  change stMid.visits ≤ st0.visits + k₀ * gtPhaseVisitBound inst at hvMid
  change stMid.M.card = nS + nT ∨
    (st0.M.card + k₀ ≤ stMid.M.card ∧ st0.Δtot + (k₀ : ℤ) ≤ stMid.Δtot) at hprogMid
  have ⟨hinvF, hvF, hprogF⟩ := runGTMatchFuel_inv k₀ stMid hinvMid
  have hstF_eq : stF = runGTMatchFuel inst k₀ stMid := by
    change runGTMatchFuel inst (4 * Nat.sqrt (nS + nT) + 4) st0 = _
    rw [hfuel_eq, runGTMatchFuel_add]
  have hcardF : stF.M.card = nS + nT := by
    rw [hstF_eq]
    rcases hprogF with hdone | ⟨hMf, _⟩
    · exact hdone
    · rcases hprogMid with hdoneMid | ⟨_, hΔMid⟩
      · have hM := (isOneFeasible_iff.mp hinvF.oneFeas).1
        have hle := hM.card_le_card_left
        rw [card_leftV] at hle
        omega
      · have hpot := gtMatch_potential_bound hPrev hZeroFeas hGap hinvMid
        have hΔk : (k₀ : ℤ) ≤ stMid.Δtot := by
          have : st0.Δtot = 0 := rfl
          omega
        have hmul_le : ((nS + nT - stMid.M.card : ℕ) : ℤ) * (k₀ : ℤ) ≤
            4 * ((nS + nT : ℕ) : ℤ) := by
          have h1 : ((nS + nT - stMid.M.card : ℕ) : ℤ) * (k₀ : ℤ) ≤
              ((nS + nT - stMid.M.card : ℕ) : ℤ) * stMid.Δtot :=
            mul_le_mul_of_nonneg_left hΔk (by positivity)
          exact h1.trans hpot
        have hmul_nat : (nS + nT - stMid.M.card) * k₀ ≤ 4 * (nS + nT) := by
          exact_mod_cast hmul_le
        have hsqrt : nS + nT < (Nat.sqrt (nS + nT) + 1) * (Nat.sqrt (nS + nT) + 1) :=
          Nat.lt_succ_sqrt (nS + nT)
        have hkk : 4 * (nS + nT) < k₀ * k₀ := by
          have : k₀ * k₀ = 4 * ((Nat.sqrt (nS + nT) + 1) * (Nat.sqrt (nS + nT) + 1)) := by
            dsimp only [k₀]; ring
          omega
        have hrem_lt : nS + nT - stMid.M.card < k₀ := by
          by_contra hge
          push Not at hge
          have : k₀ * k₀ ≤ (nS + nT - stMid.M.card) * k₀ := Nat.mul_le_mul_right k₀ hge
          omega
        have hM := (isOneFeasible_iff.mp hinvF.oneFeas).1
        have hle := hM.card_le_card_left
        rw [card_leftV] at hle
        omega
  have hfeasF : IsOneFeasible inst.graph inst.cost stF.y stF.z stF.M := by
    rw [hstF_eq]; exact hinvF.oneFeas
  have hMF := (isOneFeasible_iff.mp hfeasF).1
  have hperfF : IsPerfectMatching inst.graph stF.M := by
    refine ⟨hMF, ?_, ?_⟩
    · exact Finset.eq_univ_of_card _ (by rw [card_matchedLeft hMF, hcardF, card_leftV])
    · exact Finset.eq_univ_of_card _ (by rw [card_matchedRight hMF, hcardF, card_rightV])
  have hoptF : IsOneOptimal inst.graph inst.cost stF.y stF.z stF.M :=
    isOneOptimal_iff.mpr ⟨hperfF, hfeasF⟩
  have hlog_le : Nat.log 2 (nS + nT + 1) ≤ Nat.log 2 (inst.coverSize + nS + nT + 3) :=
    Nat.log_mono_right (by omega)
  have hv0_le : st0.visits ≤ gtPhaseVisitBound inst := by
    have h1 : st0.visits ≤ 6 * (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) :=
      haug0.2.2.2.2.2.2.2
    have h2 : 6 * (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) ≤
        6 * (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (inst.coverSize + nS + nT + 3) + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [gtPhaseVisitBound_eq]
    have h3 : 6 * (inst.coverSize + (nS + nT)) ≤ 17 * inst.coverSize + 31 * (nS + nT) + 3 := by
      omega
    exact h1.trans (h2.trans (Nat.mul_le_mul_right _ h3))
  have hv_tot : stF.visits ≤ (4 * Nat.sqrt (nS + nT) + 5) * gtPhaseVisitBound inst := by
    rw [hstF_eq]
    have h4 : (k₀ + k₀ + 1) * gtPhaseVisitBound inst =
        (4 * Nat.sqrt (nS + nT) + 5) * gtPhaseVisitBound inst := by
      dsimp only [k₀]; ring
    have hsum : (runGTMatchFuel inst k₀ stMid).visits ≤
        st0.visits + (k₀ + k₀) * gtPhaseVisitBound inst := by
      have : (k₀ + k₀) * gtPhaseVisitBound inst =
          k₀ * gtPhaseVisitBound inst + k₀ * gtPhaseVisitBound inst := by ring
      omega
    calc (runGTMatchFuel inst k₀ stMid).visits
        ≤ st0.visits + (k₀ + k₀) * gtPhaseVisitBound inst := hsum
      _ ≤ gtPhaseVisitBound inst + (k₀ + k₀) * gtPhaseVisitBound inst :=
          Nat.add_le_add_right hv0_le _
      _ = (k₀ + k₀ + 1) * gtPhaseVisitBound inst := by ring
      _ = (4 * Nat.sqrt (nS + nT) + 5) * gtPhaseVisitBound inst := h4
  exact ⟨hoptF, hv_tot⟩

end SingleScaleMatch

section BitScaling

variable {nS nT : ℕ}

/-- Output state of Gabow–Tarjan bit-scaling across shifts `K, K - 1, ..., 0`. -/
structure GTScalingResult (nS nT : ℕ) where
  /-- Exact minimum-cost perfect matching at the final scale. -/
  M : Finset (LeftV nS nT × RightV nS nT)
  /-- Final 1-optimal left dual at shift `0`. -/
  y : LeftV nS nT → ℤ
  /-- Final 1-optimal right dual at shift `0`. -/
  z : RightV nS nT → ℤ
  /-- Exact accumulated tree visits across all bit scales. -/
  visits : ℕ

/-- Recursive descent from bit shift `s` down to `0` (`main.tex:632-636`): given 1-optimal duals
`(yPrev, zPrev)` at shift `s`, if `s = s' + 1`, re-initializes `(yInit, zInit) = (2y - 2, 2z - 1)`
at shift `s'`, runs `gtMatch`, and continues to `0`. -/
def gtScalingDown (inst : BicliqueInstance nS nT) :
    ℕ → Finset (LeftV nS nT × RightV nS nT) →
    (LeftV nS nT → ℤ) → (RightV nS nT → ℤ) → ℕ → GTScalingResult nS nT
  | 0, M, y, z, vis => { M := M, y := y, z := z, visits := vis }
  | s + 1, _, yPrev, zPrev, vis =>
    let instS := inst.scaleShift (nS + nT + 1) s
    let st := gtMatch instS (fun u => 2 * yPrev u - 2) (fun v => 2 * zPrev v - 1)
    gtScalingDown inst s st.M st.y st.z (vis + st.visits)

/-- Full Gabow–Tarjan bit-scaling algorithm on any `BicliqueInstance` (`main.tex:632-655`). -/
def gtScaling (inst : BicliqueInstance nS nT) : GTScalingResult nS nT :=
  let K := Nat.log 2 ((nS + nT + 1) * inst.wMax) + 1
  let instK := inst.scaleShift (nS + nT + 1) K
  let stK := gtMatch instK (fun _ => 0) (fun _ => 0)
  gtScalingDown inst K stK.M stK.y stK.z stK.visits

private theorem gtScalingDown_spec (inst : BicliqueInstance nS nT) :
    ∀ (s : ℕ) (M : Finset (LeftV nS nT × RightV nS nT))
      (y : LeftV nS nT → ℤ) (z : RightV nS nT → ℤ) (vis : ℕ),
      IsOneOptimal (inst.scaleShift (nS + nT + 1) s).graph
        (inst.scaleShift (nS + nT + 1) s).cost y z M →
      let res := gtScalingDown inst s M y z vis
      IsOneOptimal (inst.scaleShift (nS + nT + 1) 0).graph
        (inst.scaleShift (nS + nT + 1) 0).cost res.y res.z res.M ∧
        res.visits ≤ vis + s * ((4 * Nat.sqrt (nS + nT) + 5) * gtPhaseVisitBound inst) := by
  intro s
  induction s with
  | zero =>
    intro M y z vis hopt
    exact ⟨hopt, by simp [gtScalingDown]⟩
  | succ s ih =>
    intro M y z vis hopt
    dsimp only [gtScalingDown]
    set instPrev := inst.scaleShift (nS + nT + 1) (s + 1)
    set instCurr := inst.scaleShift (nS + nT + 1) s
    have hopt' := isOneOptimal_iff.mp hopt
    have hfeasPrev := isOneFeasible_iff.mp hopt'.2
    have hM_curr : IsPerfectMatching instCurr.graph M := by
      refine ⟨⟨fun e he => ?_, hopt'.1.1.2.1, hopt'.1.1.2.2⟩, hopt'.1.2.1, hopt'.1.2.2⟩
      have h1 := hopt'.1.1.1 e he
      rw [inst.graph_scaleShift] at h1 ⊢
      exact h1
    -- Relate costs between shift `s + 1` and shift `s`: `2 c_prev - 1 ≤ c_curr ≤ 2 c_prev`.
    have hcost_rel : ∀ e, inst.graph e = true →
        2 * instPrev.cost e - 1 ≤ instCurr.cost e ∧ instCurr.cost e ≤ 2 * instPrev.cost e := by
      intro e he
      rw [BicliqueInstance.cost_eq_natCost, BicliqueInstance.cost_eq_natCost,
        inst.natCost_scaleShift (nS + nT + 1) (s + 1) he,
        inst.natCost_scaleShift (nS + nT + 1) s he]
      have hdiv : (nS + nT + 1) * inst.natCost e / 2 ^ (s + 1) =
          ((nS + nT + 1) * inst.natCost e / 2 ^ s) / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [hdiv]
      set b := (nS + nT + 1) * inst.natCost e / 2 ^ s
      omega
    have hZeroFeas : ∀ u v, instCurr.graph (u, v) = true →
        (2 * y u - 2) + (2 * z v - 1) ≤ instCurr.cost (u, v) := by
      intro u v hG
      have hG0 : inst.graph (u, v) = true := by rwa [inst.graph_scaleShift] at hG
      have hGPrev : instPrev.graph (u, v) = true := by rw [inst.graph_scaleShift]; exact hG0
      have h1 := hfeasPrev.2.1 u v hGPrev
      have h2 := (hcost_rel (u, v) hG0).1
      omega
    have hGap : ∀ e ∈ M, instCurr.cost e + 1 - ((2 * y e.1 - 2) + (2 * z e.2 - 1)) ≤ 4 := by
      intro e he
      have hG0 : inst.graph e = true := by
        have := hopt'.1.1.1 e he
        rwa [inst.graph_scaleShift] at this
      have h1 := hfeasPrev.2.2 e he
      have h2 := (hcost_rel e hG0).2
      omega
    have ⟨hoptS, hvS⟩ := gtMatch_spec hM_curr hZeroFeas hGap
    have hbound_eq : gtPhaseVisitBound instCurr = gtPhaseVisitBound inst := by
      rw [gtPhaseVisitBound_eq, gtPhaseVisitBound_eq, inst.coverSize_scaleShift]
    rw [hbound_eq] at hvS
    set st := gtMatch instCurr (fun u => 2 * y u - 2) (fun v => 2 * z v - 1)
    have ⟨hopt0, hv0⟩ := ih st.M st.y st.z (vis + st.visits) hoptS
    refine ⟨hopt0, ?_⟩
    have hring : (s + 1) * ((4 * Nat.sqrt (nS + nT) + 5) * gtPhaseVisitBound inst) =
        (4 * Nat.sqrt (nS + nT) + 5) * gtPhaseVisitBound inst +
          s * ((4 * Nat.sqrt (nS + nT) + 5) * gtPhaseVisitBound inst) := by
      ring
    omega

/-- **Complete specification of Gabow–Tarjan bit-scaling on a `BicliqueInstance`
(`main.tex:632-655, 715-717`)**: computes an exact minimum-cost perfect matching of `inst` in at
most `(log₂((n + 1) W_max) + 2) · (4 √n + 5) · (17 coverSize + 31 n + 3) ·`
`(2 log₂(coverSize + n + 3) + 2)` tree visits. -/
theorem gtScaling_spec (inst : BicliqueInstance nS nT) :
    let res := gtScaling inst
    IsMinCostPerfectMatching inst.graph inst.cost res.M ∧
      res.visits ≤
        (Nat.log 2 ((nS + nT + 1) * inst.wMax) + 2) *
          (4 * Nat.sqrt (nS + nT) + 5) *
          ((17 * inst.coverSize + 31 * (nS + nT) + 3) *
            (2 * Nat.log 2 (inst.coverSize + nS + nT + 3) + 2)) := by
  intro res
  set K := Nat.log 2 ((nS + nT + 1) * inst.wMax) + 1
  set instK := inst.scaleShift (nS + nT + 1) K
  have hcostK_one : ∀ e, inst.graph e = true → instK.cost e = 1 := by
    intro e he
    rw [BicliqueInstance.cost_eq_natCost, inst.natCost_scaleShift (nS + nT + 1) K he]
    have hle : (nS + nT + 1) * inst.natCost e ≤ (nS + nT + 1) * inst.wMax :=
      Nat.mul_le_mul_left _ (inst.natCost_le_wMax e)
    have hlt : (nS + nT + 1) * inst.natCost e < 2 ^ K := by
      by_cases h0 : (nS + nT + 1) * inst.wMax = 0
      · have : (nS + nT + 1) * inst.natCost e = 0 := by omega
        rw [this]; positivity
      · exact lt_of_le_of_lt hle (Nat.lt_pow_succ_log_self (by norm_num) _)
    rw [Nat.div_eq_of_lt hlt]
    rfl
  have hZeroFeas : ∀ u v, instK.graph (u, v) = true → (0 : ℤ) + 0 ≤ instK.cost (u, v) := by
    intro u v hG
    have hG0 : inst.graph (u, v) = true := by rwa [inst.graph_scaleShift] at hG
    rw [hcostK_one (u, v) hG0]; norm_num
  have hGap : ∀ e ∈ copyPerfectMatching nS nT, instK.cost e + 1 - ((0 : ℤ) + 0) ≤ 4 := by
    intro e he
    have hG0 : inst.graph e = true := inst.isPerfectMatching_copy.1.1 e he
    rw [hcostK_one e hG0]; norm_num
  have ⟨hoptK, hvK⟩ := gtMatch_spec instK.isPerfectMatching_copy hZeroFeas hGap
  have hbound_eq : gtPhaseVisitBound instK = gtPhaseVisitBound inst := by
    rw [gtPhaseVisitBound_eq, gtPhaseVisitBound_eq, inst.coverSize_scaleShift]
  rw [hbound_eq] at hvK
  set stK := gtMatch instK (fun _ => 0) (fun _ => 0)
  have ⟨hopt0, hv0⟩ := gtScalingDown_spec inst K stK.M stK.y stK.z stK.visits hoptK
  refine ⟨isMinCostPerfectMatching_of_oneOptimal_scale0 hopt0, ?_⟩
  change (gtScalingDown inst K stK.M stK.y stK.z stK.visits).visits ≤ _
  rw [← gtPhaseVisitBound_eq]
  have hring : (K + 1) * (4 * Nat.sqrt (nS + nT) + 5) * gtPhaseVisitBound inst =
      (4 * Nat.sqrt (nS + nT) + 5) * gtPhaseVisitBound inst +
        K * ((4 * Nat.sqrt (nS + nT) + 5) * gtPhaseVisitBound inst) := by
    ring
  have hK1 : Nat.log 2 ((nS + nT + 1) * inst.wMax) + 2 = K + 1 := rfl
  rw [hK1, hring]
  omega

/-- Standalone correctness theorem for `gtScaling`. -/
theorem gtScaling_correct (inst : BicliqueInstance nS nT) :
    IsMinCostPerfectMatching inst.graph inst.cost (gtScaling inst).M :=
  (gtScaling_spec inst).1

/-- Standalone tree-visit bound theorem for `gtScaling`. -/
theorem gtScaling_visits_le (inst : BicliqueInstance nS nT) :
    (gtScaling inst).visits ≤
      (Nat.log 2 ((nS + nT + 1) * inst.wMax) + 2) *
        (4 * Nat.sqrt (nS + nT) + 5) *
        ((17 * inst.coverSize + 31 * (nS + nT) + 3) *
          (2 * Nat.log 2 (inst.coverSize + nS + nT + 3) + 2)) :=
  (gtScaling_spec inst).2

end BitScaling

end Papers.arxiv_2109_07524
