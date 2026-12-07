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

public import Papers.arxiv_2109_07524.HungarianSearchDSUpdates
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1-Feasible Hungarian Search on Bi-Clique Instances (`arXiv:2109.07524`, §5 & §6.2)

Implements Gabow–Tarjan 1-feasible Hungarian search (`main.tex:642, 701-713, 801-824`) on top of
the verified multi-level `AVLTree` heap hierarchy `HSHeaps` (`HungarianSearchDSBase`,
`HungarianSearchDSUpdates`), and proves:

* **Observation (`main.tex:707-709`)** (`gtSearch_matched_edge_inv`): for every matched edge
  `(u, v) ∈ M`, `u ∈ R' ↔ v ∉ B'` (in particular, `u ∈ R' → v ∉ B'`, so every crossing edge in
  `E ∩ (R' × B')` is unmatched and shares the single 1-feasible distance `c(u, v) + 1 - σ_u - σ_v`).
* `gtHungarianSearchWithMate_spec` (`gtHungarianSearch_oneFeasible`, `gtHungarianSearch_dual_inv`,
  `gtHungarianSearch_exists_ap`, `gtHungarianSearch_delta_pos`): exact 1-feasibility preservation,
  free-vertex dual update `y' u = y₀ u + Δ_end` (`u ∈ F_R`) and `z' v = z₀ v` (`v ∈ F_B`),
  existence of a new eligible augmenting path, and strict progress `1 ≤ Δ_end`.
* **Lemma `lem:hstime` (`main.tex:818-820`)** (`gtHungarianSearchWithMate_time_bound`,
  `gtHungarianSearchWithMate_spec`): total `AVLTree` node visits with `O(1)` `MateTable` lookups
  are `O((n + coverSize) log(n + coverSize))`.
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.DataStructure

section HungarianSearchAlgorithm

variable {nS nT : ℕ}

/-- Full state of 1-feasible Hungarian search on `inst` (`main.tex:701-713, 801-824`). -/
structure GTSearchState (inst : BicliqueInstance nS nT) where
  /-- Left vertices currently in the Hungarian forest `R'`. -/
  R' : Finset (LeftV nS nT)
  /-- Right vertices outside the Hungarian forest `B' = B \ B_forest`. -/
  B' : Finset (RightV nS nT)
  /-- Cumulative dual adjustment `Δ ≥ 0`. -/
  Δ : ℤ
  /-- Frozen weights `σ_R(u) = y₀(u) - Δ_entry(u)` for `u ∈ R'`. -/
  σR : LeftV nS nT → ℤ
  /-- Frozen weights `σ_B(v) = z₀(v) + Δ_entry(v)` for `v ∉ B'`. -/
  zFrozen : RightV nS nT → ℤ
  /-- Multi-level `AVLTree` heap hierarchy for `E ∩ (R' × B')` (using `z₀` on `B'`). -/
  heaps : HSHeaps inst
  /-- Forest parent `(u*, v*)` for each matched vertex `w ∈ R'` added during the search. -/
  parent : LeftV nS nT → Option (LeftV nS nT × RightV nS nT)
  /-- Strict forest depth (`0` for free roots, `depth u* + 1` for newly added `w`). -/
  depth : LeftV nS nT → ℕ
  /-- Termination flag: set to `true` as soon as a free `v* ∈ B'` becomes eligible. -/
  done : Bool
  /-- Winning edge `(u*, v*)` reaching a free right vertex `v*` when `done = true`. -/
  winEdge : Option (LeftV nS nT × RightV nS nT)
  /-- Exact accumulated `AVLTree` node visits during search. -/
  visits : ℕ

/-- Current left dual `y(u) = σ_R(u) + Δ` for `u ∈ R'`, else `y₀(u)` (`main.tex:537-539`). -/
def gtCurY {inst : BicliqueInstance nS nT} (y₀ : LeftV nS nT → ℤ)
    (st : GTSearchState inst) (u : LeftV nS nT) : ℤ :=
  if u ∈ st.R' then st.σR u + st.Δ else y₀ u

/-- Current right dual `z(v) = z₀(v)` for `v ∈ B'`, else `zFrozen(v) - Δ` (`main.tex:537-539`). -/
def gtCurZ {inst : BicliqueInstance nS nT} (z₀ : RightV nS nT → ℤ)
    (st : GTSearchState inst) (v : RightV nS nT) : ℤ :=
  if v ∈ st.B' then z₀ v else st.zFrozen v - st.Δ

/-- Insert a list of initially free left vertices into `HSHeaps` at `Δ = 0`, `B' = univ`. -/
def initFreeHeaps (inst : BicliqueInstance nS nT) (y₀ : LeftV nS nT → ℤ) (z₀ : RightV nS nT → ℤ) :
    List (LeftV nS nT) → HSHeaps inst → HSHeaps inst × ℕ
  | [], h => (h, 0)
  | u :: us, h =>
    let r1 := h.addLeft inst Finset.univ y₀ z₀ u
    let r2 := initFreeHeaps inst y₀ z₀ us r1.1
    (r2.1, r1.2 + r2.2)

/-- Initial state of 1-feasible Hungarian search from `(y₀, z₀, mate)` using `O(1)` `mate.getL`
(`main.tex:642, 802`). -/
def gtSearchInitWithMate (inst : BicliqueInstance nS nT) (y₀ : LeftV nS nT → ℤ)
    (z₀ : RightV nS nT → ℤ) (mate : MateTable nS nT) : GTSearchState inst :=
  let freeList := (allLeftV nS nT).filter fun u => (mate.getL u).isNone
  let res := initFreeHeaps inst y₀ z₀ freeList (HSHeaps.init inst z₀)
  { R' := Finset.univ.filter fun u => (mate.getL u).isNone
    B' := Finset.univ
    Δ := 0
    σR := y₀
    zFrozen := z₀
    heaps := res.1
    parent := fun _ => none
    depth := fun _ => 0
    done := false
    winEdge := none
    visits := res.2 }

/-- Initial state of 1-feasible Hungarian search from `(y₀, z₀, M)` (`main.tex:642, 802`). -/
def gtSearchInit (inst : BicliqueInstance nS nT) (y₀ : LeftV nS nT → ℤ) (z₀ : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT)) : GTSearchState inst :=
  gtSearchInitWithMate inst y₀ z₀ (MateTable.ofMatching M)

/-- One iteration of 1-feasible Hungarian search using `O(1)` `mate.getR`
(`main.tex:701-713, 814-816`). -/
def gtSearchStepWithMate (inst : BicliqueInstance nS nT) (y₀ : LeftV nS nT → ℤ)
    (z₀ : RightV nS nT → ℤ) (mate : MateTable nS nT) (st : GTSearchState inst) :
    GTSearchState inst :=
  if st.done then st
  else
    let q := st.heaps.queryMin inst
    match q.1 with
    | none => { st with done := true, visits := st.visits + q.2 }
    | some (uStar, vStar, minVal) =>
      let Δ' := minVal + 1
      match mate.getR vStar with
      | none =>
        { st with
          Δ := Δ'
          done := true
          winEdge := some (uStar, vStar)
          visits := st.visits + q.2 }
      | some w =>
        let σR' := Function.update st.σR w (y₀ w - Δ')
        let zF' := Function.update st.zFrozen vStar (z₀ vStar + Δ')
        let upd := st.heaps.updateClosestPair inst st.R' st.B' st.σR σR' z₀ w vStar
        { st with
          R' := insert w st.R'
          B' := st.B'.erase vStar
          Δ := Δ'
          σR := σR'
          zFrozen := zF'
          heaps := upd.1
          parent := Function.update st.parent w (some (uStar, vStar))
          depth := Function.update st.depth w (st.depth uStar + 1)
          visits := st.visits + q.2 + upd.2 }

/-- One iteration of 1-feasible Hungarian search (`main.tex:701-713, 814-816`). -/
def gtSearchStep (inst : BicliqueInstance nS nT) (y₀ : LeftV nS nT → ℤ) (z₀ : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT)) (st : GTSearchState inst) : GTSearchState inst :=
  gtSearchStepWithMate inst y₀ z₀ (MateTable.ofMatching M) st

/-- Execute `gtSearchStepWithMate` for `fuel` iterations. -/
def runGTSearchFuelWithMate (inst : BicliqueInstance nS nT) (y₀ : LeftV nS nT → ℤ)
    (z₀ : RightV nS nT → ℤ) (mate : MateTable nS nT) :
    ℕ → GTSearchState inst → GTSearchState inst
  | 0, st => st
  | fuel + 1, st =>
    runGTSearchFuelWithMate inst y₀ z₀ mate fuel (gtSearchStepWithMate inst y₀ z₀ mate st)

/-- Execute `gtSearchStep` for `fuel` iterations. -/
def runGTSearchFuel (inst : BicliqueInstance nS nT) (y₀ : LeftV nS nT → ℤ) (z₀ : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT)) : ℕ → GTSearchState inst → GTSearchState inst :=
  runGTSearchFuelWithMate inst y₀ z₀ (MateTable.ofMatching M)

/-- Final state of 1-feasible Hungarian search using `MateTable`. -/
def gtHungarianSearchStateWithMate (inst : BicliqueInstance nS nT)
    (y₀ : LeftV nS nT → ℤ) (z₀ : RightV nS nT → ℤ)
    (mate : MateTable nS nT) : GTSearchState inst :=
  runGTSearchFuelWithMate inst y₀ z₀ mate (nS + nT + 1) (gtSearchInitWithMate inst y₀ z₀ mate)

/-- Final state of 1-feasible Hungarian search (runs at most `nS + nT + 1` iterations). -/
def gtHungarianSearchState (inst : BicliqueInstance nS nT)
    (y₀ : LeftV nS nT → ℤ) (z₀ : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT)) : GTSearchState inst :=
  gtHungarianSearchStateWithMate inst y₀ z₀ (MateTable.ofMatching M)

/-- Output duals `(y', z')` and dual increment `Δ` using `MateTable`. -/
def gtHungarianSearchWithMate (inst : BicliqueInstance nS nT)
    (y₀ : LeftV nS nT → ℤ) (z₀ : RightV nS nT → ℤ)
    (mate : MateTable nS nT) :
    (LeftV nS nT → ℤ) × (RightV nS nT → ℤ) × ℤ :=
  let stF := gtHungarianSearchStateWithMate inst y₀ z₀ mate
  (gtCurY y₀ stF, gtCurZ z₀ stF, stF.Δ)

/-- Output duals `(y', z')` and dual increment `Δ` of 1-feasible Hungarian search. -/
def gtHungarianSearch (inst : BicliqueInstance nS nT)
    (y₀ : LeftV nS nT → ℤ) (z₀ : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT)) :
    (LeftV nS nT → ℤ) × (RightV nS nT → ℤ) × ℤ :=
  gtHungarianSearchWithMate inst y₀ z₀ (MateTable.ofMatching M)

/-- Exact total `AVLTree` visits of 1-feasible Hungarian search using `MateTable`. -/
def gtHungarianSearchVisitsWithMate (inst : BicliqueInstance nS nT)
    (y₀ : LeftV nS nT → ℤ) (z₀ : RightV nS nT → ℤ)
    (mate : MateTable nS nT) : ℕ :=
  hsBuildVisits inst z₀ + (gtHungarianSearchStateWithMate inst y₀ z₀ mate).visits

/-- Exact total `AVLTree` visits of 1-feasible Hungarian search (including DS construction). -/
def gtHungarianSearchVisits (inst : BicliqueInstance nS nT)
    (y₀ : LeftV nS nT → ℤ) (z₀ : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT)) : ℕ :=
  gtHungarianSearchVisitsWithMate inst y₀ z₀ (MateTable.ofMatching M)

end HungarianSearchAlgorithm

section HungarianSearchProofs

variable {nS nT : ℕ}

/-- Remaining amortized visit budget of `GTSearchState` (`lem:hstime`). -/
def hsBudget (inst : BicliqueInstance nS nT) (st : GTSearchState inst) : ℕ :=
  (∑ u ∈ Finset.univ \ st.R', addLeftCharge inst u) +
    (∑ v ∈ st.B', removeRightCharge inst v) +
    if st.done then 0 else 3 * (st.B'.card + 1) * hsTreeBound inst

/-- Complete inductive invariant of `GTSearchState` throughout Hungarian search. -/
structure GTSearchInv (inst : BicliqueInstance nS nT)
    (y₀ : LeftV nS nT → ℤ) (z₀ : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT))
    (st : GTSearchState inst) : Prop where
  delta_nonneg : 0 ≤ st.Δ
  zero_delta_id : st.Δ = 0 → gtCurY y₀ st = y₀ ∧ gtCurZ z₀ st = z₀
  oneFeas : IsOneFeasible inst.graph inst.cost (gtCurY y₀ st) (gtCurZ z₀ st) M
  free_left_in_R' : ∀ u, u ∉ matchedLeft M → u ∈ st.R'
  free_left_sigma : ∀ u, u ∉ matchedLeft M → st.σR u = y₀ u
  free_right_in_B' : ∀ v, v ∉ matchedRight M → v ∈ st.B'
  matched_inv : ∀ u v, (u, v) ∈ M → (u ∈ st.R' ↔ v ∉ st.B')
  heaps_inv : HSHeapsInv inst st.R' st.B' st.σR z₀ st.heaps
  forest_parent : ∀ w ∈ st.R', w ∈ matchedLeft M →
    ∃ uPrev vPrev,
      st.parent w = some (uPrev, vPrev) ∧
      uPrev ∈ st.R' ∧ vPrev ∉ st.B' ∧
      st.depth uPrev < st.depth w ∧
      (w, vPrev) ∈ M ∧
      inst.graph (uPrev, vPrev) = true ∧
      gtCurY y₀ st uPrev + gtCurZ z₀ st vPrev = inst.cost (uPrev, vPrev) + 1
  done_win : st.done = true →
    ∃ uStar vStar,
      st.winEdge = some (uStar, vStar) ∧
      uStar ∈ st.R' ∧ vStar ∈ st.B' ∧ vStar ∉ matchedRight M ∧
      inst.graph (uStar, vStar) = true ∧
      gtCurY y₀ st uStar + gtCurZ z₀ st vStar = inst.cost (uStar, vStar) + 1

/-- **Observation (`main.tex:707-709`)**: for any matched edge `(u, v) ∈ M`, if `u ∈ R'` (already
in the Hungarian forest), then `v ∉ B'` (already in the forest as well); consequently every
crossing edge `(u, v) ∈ E ∩ (R' × B')` is unmatched. -/
theorem gtSearch_matched_edge_inv {inst : BicliqueInstance nS nT}
    {y₀ : LeftV nS nT → ℤ} {z₀ : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {st : GTSearchState inst}
    (hinv : GTSearchInv inst y₀ z₀ M st) {u : LeftV nS nT} {v : RightV nS nT}
    (huv : (u, v) ∈ M) (hu : u ∈ st.R') : v ∉ st.B' :=
  (hinv.matched_inv u v huv).mp hu

/-- Every crossing pair `(u, v) ∈ R' × B'` is unmatched (`main.tex:711`). -/
theorem gtSearch_crossing_unmatched {inst : BicliqueInstance nS nT}
    {y₀ : LeftV nS nT → ℤ} {z₀ : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {st : GTSearchState inst}
    (hinv : GTSearchInv inst y₀ z₀ M st) {u : LeftV nS nT} {v : RightV nS nT}
    (hu : u ∈ st.R') (hv : v ∈ st.B') : (u, v) ∉ M := fun huv =>
  gtSearch_matched_edge_inv hinv huv hu hv

private def copyMate : LeftV nS nT → RightV nS nT
  | Sum.inl u => Sum.inr u
  | Sum.inr v => Sum.inl v

private theorem copyMate_inj : Function.Injective (copyMate (nS := nS) (nT := nT)) := by
  intro a b h
  cases a <;> cases b
  · exact congrArg Sum.inl (Sum.inr.inj h)
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inl.inj h)

private theorem graph_copyMate (inst : BicliqueInstance nS nT) (u : LeftV nS nT) :
    inst.graph (u, copyMate u) = true := by
  cases u <;> simp [copyMate]

/-- Whenever `M` is not perfect (`M.card < nS + nT`), `E ∩ (R' × B')` is nonempty (by pigeonhole
along the copy-edge bijection `copyMate`). -/
private theorem exists_crossing_edge {inst : BicliqueInstance nS nT}
    {y₀ : LeftV nS nT → ℤ} {z₀ : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {st : GTSearchState inst}
    (hinv : GTSearchInv inst y₀ z₀ M st) (hnotPerf : M.card < nS + nT) :
    ∃ u ∈ st.R', ∃ v ∈ st.B', inst.graph (u, v) = true := by
  have hM := (isOneFeasible_iff.mp hinv.oneFeas).1
  set subM := M.filter fun e => e.1 ∈ st.R'
  have himg_fst : subM.image Prod.fst = st.R' ∩ matchedLeft M := by
    ext u
    simp only [subM, Finset.mem_image, Finset.mem_filter, Finset.mem_inter, mem_matchedLeft,
      Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨hab, haR⟩, rfl⟩; exact ⟨haR, b, hab⟩
    · rintro ⟨huR, b, hub⟩; exact ⟨u, b, ⟨hub, huR⟩, rfl⟩
  have himg_snd : subM.image Prod.snd = Finset.univ \ st.B' := by
    ext v
    simp only [subM, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨hab, haR⟩, rfl⟩
      exact (hinv.matched_inv a b hab).mp haR
    · intro hvNotB
      have hvM : v ∈ matchedRight M := by
        by_contra hfree
        exact hvNotB (hinv.free_right_in_B' v hfree)
      obtain ⟨a, hav⟩ := mem_matchedRight.mp hvM
      exact ⟨a, v, ⟨hav, (hinv.matched_inv a v hav).mpr hvNotB⟩, rfl⟩
  have hinj_fst : Set.InjOn Prod.fst (subM : Set (LeftV nS nT × RightV nS nT)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : a₁ = a₂)
    exact Prod.ext rfl (hM.2.1 a₁ b₁ b₂ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1)
  have hinj_snd : Set.InjOn Prod.snd (subM : Set (LeftV nS nT × RightV nS nT)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : b₁ = b₂)
    exact Prod.ext (hM.2.2 a₁ a₂ b₁ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1) rfl
  have hcard_eq : (st.R' ∩ matchedLeft M).card = (Finset.univ \ st.B').card := by
    rw [← himg_fst, ← himg_snd, Finset.card_image_of_injOn hinj_fst,
      Finset.card_image_of_injOn hinj_snd]
  have hfree_sub : Finset.univ \ matchedLeft M ⊆ st.R' := fun u hu =>
    hinv.free_left_in_R' u (Finset.mem_sdiff.mp hu).2
  have hfree_pos : 0 < (Finset.univ \ matchedLeft M).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (matchedLeft M))
    rw [card_matchedLeft hM, Finset.card_univ, card_leftV] at h1
    omega
  have hdisj : Disjoint (st.R' ∩ matchedLeft M) (Finset.univ \ matchedLeft M) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion_sub : (st.R' ∩ matchedLeft M) ∪ (Finset.univ \ matchedLeft M) ⊆ st.R' :=
    Finset.union_subset Finset.inter_subset_left hfree_sub
  have hcard_lt : (Finset.univ \ st.B').card < (st.R'.image copyMate).card := by
    rw [Finset.card_image_of_injective _ copyMate_inj]
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj, hcard_eq] at hle
    omega
  obtain ⟨v, hv_img, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  obtain ⟨u, huR, rfl⟩ := Finset.mem_image.mp hv_img
  have hvB : copyMate u ∈ st.B' := by
    by_contra hnotB
    exact hv_not (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotB⟩)
  exact ⟨u, huR, copyMate u, hvB, graph_copyMate inst u⟩

private theorem nodup_allLeftV (nS nT : ℕ) : (allLeftV nS nT).Nodup := by
  have hfin : (allLeftV nS nT).toFinset = Finset.univ := by
    ext u; simp [mem_allLeftV u]
  have hlen : (allLeftV nS nT).dedup.length = (allLeftV nS nT).length := by
    rw [← List.card_toFinset, hfin, Finset.card_univ, card_leftV, length_allLeftV]
  have heq : (allLeftV nS nT).dedup = allLeftV nS nT :=
    (List.dedup_sublist _).eq_of_length hlen
  rw [← heq]
  exact List.nodup_dedup _

private theorem initFreeHeaps_spec {inst : BicliqueInstance nS nT}
    {y₀ : LeftV nS nT → ℤ} {z₀ : RightV nS nT → ℤ} :
    ∀ (us : List (LeftV nS nT)) (R₀ : Finset (LeftV nS nT)) (h : HSHeaps inst),
      us.Nodup → (∀ u ∈ us, u ∉ R₀) →
      HSHeapsInv inst R₀ Finset.univ y₀ z₀ h →
      let res := initFreeHeaps inst y₀ z₀ us h
      HSHeapsInv inst (R₀ ∪ us.toFinset) Finset.univ y₀ z₀ res.1 ∧
        res.2 ≤ ∑ u ∈ us.toFinset, addLeftCharge inst u := by
  intro us
  induction us with
  | nil =>
    intro R₀ h _ _ hinv
    simpa [initFreeHeaps] using hinv
  | cons u rest ih =>
    intro R₀ h hnd hdisj hinv
    rw [List.nodup_cons] at hnd
    have h1 := hinv.addLeft_spec (u := u) (σR' := y₀) (fun _ _ => rfl)
    have hih := ih (insert u R₀) (h.addLeft inst Finset.univ y₀ z₀ u).1 hnd.2
      (fun x hx hmem => by
        rcases Finset.mem_insert.mp hmem with rfl | hxR
        · exact hnd.1 hx
        · exact hdisj x (List.mem_cons_of_mem u hx) hxR)
      h1.1
    have hunion : insert u R₀ ∪ rest.toFinset = R₀ ∪ (u :: rest).toFinset := by
      ext x; simp
    have hsum : ∑ x ∈ (u :: rest).toFinset, addLeftCharge inst x =
        addLeftCharge inst u + ∑ x ∈ rest.toFinset, addLeftCharge inst x := by
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
    refine ⟨hunion ▸ hih.1, ?_⟩
    change (h.addLeft inst Finset.univ y₀ z₀ u).2 +
        (initFreeHeaps inst y₀ z₀ rest (h.addLeft inst Finset.univ y₀ z₀ u).1).2 ≤ _
    rw [hsum]
    exact Nat.add_le_add h1.2 hih.2

private theorem gtSearchInitWithMate_spec {inst : BicliqueInstance nS nT}
    {y₀ : LeftV nS nT → ℤ} {z₀ : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hfeas : IsOneFeasible inst.graph inst.cost y₀ z₀ M) (hmate : IsMateTable M mate) :
    let st₀ := gtSearchInitWithMate inst y₀ z₀ mate
    GTSearchInv inst y₀ z₀ M st₀ ∧
      st₀.visits + hsBudget inst st₀ ≤
        (∑ u : LeftV nS nT, addLeftCharge inst u) +
          (∑ v : RightV nS nT, removeRightCharge inst v) +
          3 * (nS + nT + 1) * hsTreeBound inst := by
  intro st₀
  set freeList := (allLeftV nS nT).filter fun u => (mate.getL u).isNone
  have hnd : freeList.Nodup := (nodup_allLeftV nS nT).filter _
  have htoFin : freeList.toFinset = Finset.univ \ matchedLeft M := by
    ext u
    simp only [freeList, List.mem_toFinset, List.mem_filter, mem_allLeftV, true_and,
      Finset.mem_sdiff, Finset.mem_univ, hmate.isNone_getL_iff u]
  have hR'_eq : st₀.R' = Finset.univ \ matchedLeft M := by
    ext u
    simp only [st₀, gtSearchInitWithMate, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, hmate.isNone_getL_iff u]
  have hfh := initFreeHeaps_spec freeList ∅ (HSHeaps.init inst z₀) hnd
    (fun _ _ => Finset.notMem_empty _) (hsHeapsInv_init inst y₀ z₀)
  rw [Finset.empty_union, htoFin] at hfh
  have hcurY : gtCurY y₀ st₀ = y₀ := by
    funext u; simp [gtCurY, st₀, gtSearchInitWithMate]
  have hcurZ : gtCurZ z₀ st₀ = z₀ := by
    funext v; simp [gtCurZ, st₀, gtSearchInitWithMate]
  refine ⟨?_, ?_⟩
  · refine
      { delta_nonneg := le_rfl
        zero_delta_id := fun _ => ⟨hcurY, hcurZ⟩
        oneFeas := by rw [hcurY, hcurZ]; exact hfeas
        free_left_in_R' := fun u hu => hR'_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
        free_left_sigma := fun _ _ => rfl
        free_right_in_B' := fun v _ => Finset.mem_univ v
        matched_inv := fun u v huv => by
          rw [hR'_eq]
          simp [st₀, gtSearchInitWithMate, mem_matchedLeft.mpr ⟨v, huv⟩]
        heaps_inv := hR'_eq ▸ hfh.1
        forest_parent := fun w hw hwM => by
          exfalso
          rw [hR'_eq] at hw
          exact (Finset.mem_sdiff.mp hw).2 hwM
        done_win := fun hd => by simp [st₀, gtSearchInitWithMate] at hd }
  · have hsplit : (∑ u ∈ Finset.univ \ matchedLeft M, addLeftCharge inst u) +
        (∑ u ∈ Finset.univ \ (Finset.univ \ matchedLeft M), addLeftCharge inst u) =
        ∑ u : LeftV nS nT, addLeftCharge inst u := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1
      ext u; simp
    have hcardB : (Finset.univ : Finset (RightV nS nT)).card = nS + nT := by
      simp [add_comm]
    have hv : (initFreeHeaps inst y₀ z₀
        ((allLeftV nS nT).filter fun u => (mate.getL u).isNone)
        (HSHeaps.init inst z₀)).2 ≤
        ∑ u ∈ Finset.univ \ matchedLeft M, addLeftCharge inst u := hfh.2
    simp only [hsBudget, hR'_eq]
    have hB' : st₀.B' = Finset.univ := rfl
    have hdone : st₀.done = false := rfl
    have hvis : st₀.visits = (initFreeHeaps inst y₀ z₀
        ((allLeftV nS nT).filter fun u => (mate.getL u).isNone)
        (HSHeaps.init inst z₀)).2 := rfl
    rw [hB', hdone, hvis, hcardB]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- Single-step invariant, termination, and budget preservation theorem for
`gtSearchStepWithMate`. -/
private theorem gtSearchStepWithMate_spec {inst : BicliqueInstance nS nT}
    {y₀ : LeftV nS nT → ℤ} {z₀ : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hmate : IsMateTable M mate)
    {st : GTSearchState inst} (hinv : GTSearchInv inst y₀ z₀ M st)
    (hnotPerf : M.card < nS + nT) :
    let st' := gtSearchStepWithMate inst y₀ z₀ mate st
    GTSearchInv inst y₀ z₀ M st' ∧
      (st.done = false → st'.done = true ∨ st'.B'.card < st.B'.card) ∧
      st'.visits + hsBudget inst st' ≤ st.visits + hsBudget inst st := by
  intro st'
  by_cases hdone : st.done = true
  · have hst' : st' = st := by simp [st', gtSearchStepWithMate, hdone]
    rw [hst']
    exact ⟨hinv, fun hf => absurd hdone (by simp [hf]), le_rfl⟩
  · have hdone_f : st.done = false := Bool.eq_false_iff.mpr hdone
    have hcross := exists_crossing_edge hinv hnotPerf
    obtain ⟨uStar, vStar, minVal, hq1, huStar, hvStar, hGStar, hvalEq, hminAll, hq2⟩ :=
      hinv.heaps_inv.queryMin_spec hcross
    have hfeas' := isOneFeasible_iff.mp hinv.oneFeas
    -- Δ' = minVal + 1 ≥ st.Δ by 1-feasibility of (uStar, vStar).
    set Δ' : ℤ := minVal + 1
    have hΔ_le : st.Δ ≤ Δ' := by
      have h1 := hfeas'.2.1 uStar vStar hGStar
      simp only [gtCurY, gtCurZ, huStar, hvStar, ↓reduceIte] at h1
      omega
    have hΔ'_nn : 0 ≤ Δ' := hinv.delta_nonneg.trans hΔ_le
    -- Updating Δ → Δ' alone (before adding w / removing vStar) preserves 1-feasibility!
    have hfeas_bump : ∀ u v, inst.graph (u, v) = true →
        (if u ∈ st.R' then st.σR u + Δ' else y₀ u) +
          (if v ∈ st.B' then z₀ v else st.zFrozen v - Δ') ≤ inst.cost (u, v) + 1 := by
      intro u v hGuv
      by_cases hu : u ∈ st.R' <;> by_cases hv : v ∈ st.B' <;>
        simp only [hu, hv, ↓reduceIte]
      · have hle := hminAll u hu v hv hGuv
        omega
      · have h1 := hfeas'.2.1 u v hGuv
        simp only [gtCurY, gtCurZ, hu, hv, ↓reduceIte] at h1
        omega
      · have h1 := hfeas'.2.1 u v hGuv
        simp only [gtCurY, gtCurZ, hu, hv, ↓reduceIte] at h1
        exact h1
      · have h1 := hfeas'.2.1 u v hGuv
        simp only [gtCurY, gtCurZ, hu, hv, ↓reduceIte] at h1
        omega
    have hmatch_bump : ∀ e ∈ M,
        (if e.1 ∈ st.R' then st.σR e.1 + Δ' else y₀ e.1) +
          (if e.2 ∈ st.B' then z₀ e.2 else st.zFrozen e.2 - Δ') = inst.cost e := by
      intro e he
      have h1 := hfeas'.2.2 e he
      have hsym := hinv.matched_inv e.1 e.2 he
      by_cases hu : e.1 ∈ st.R'
      · have hv : e.2 ∉ st.B' := hsym.mp hu
        simp only [gtCurY, gtCurZ, hu, hv, ↓reduceIte] at h1 ⊢
        omega
      · have hv : e.2 ∈ st.B' := by by_contra hn; exact hu (hsym.mpr hn)
        simp only [gtCurY, gtCurZ, hu, hv, ↓reduceIte] at h1 ⊢
        exact h1
    cases hmp : mate.getR vStar with
    | none =>
      have hvFree : vStar ∉ matchedRight M := hmate.none_not_mem hmp
      have hst' : st' = { st with
          Δ := Δ'
          done := true
          winEdge := some (uStar, vStar)
          visits := st.visits + (st.heaps.queryMin inst).2 } := by
        simp [st', gtSearchStepWithMate, hdone_f, hq1, hmp, Δ']
      have hY_eq : ∀ u, gtCurY y₀ st' u = if u ∈ st.R' then st.σR u + Δ' else y₀ u := fun u => by
        simp [gtCurY, hst']
      have hZ_eq : ∀ v, gtCurZ z₀ st' v = if v ∈ st.B' then z₀ v else st.zFrozen v - Δ' := by
        intro v; simp [gtCurZ, hst']
      have hinv' : GTSearchInv inst y₀ z₀ M st' := by
        refine
          { delta_nonneg := by rw [hst']; exact hΔ'_nn
            zero_delta_id := fun hΔ0 => by
              rw [hst'] at hΔ0
              dsimp only at hΔ0
              have hstΔ0 : st.Δ = 0 := by have := hinv.delta_nonneg; omega
              have ⟨hY0, hZ0⟩ := hinv.zero_delta_id hstΔ0
              constructor
              · funext u; rw [hY_eq, hΔ0, ← hstΔ0]; exact congrFun hY0 u
              · funext v; rw [hZ_eq, hΔ0, ← hstΔ0]; exact congrFun hZ0 v
            oneFeas := isOneFeasible_iff.mpr ⟨hfeas'.1,
              fun u v hG => by rw [hY_eq, hZ_eq]; exact hfeas_bump u v hG,
              fun e he => by rw [hY_eq, hZ_eq]; exact hmatch_bump e he⟩
            free_left_in_R' := by rw [hst']; exact hinv.free_left_in_R'
            free_left_sigma := by rw [hst']; exact hinv.free_left_sigma
            free_right_in_B' := by rw [hst']; exact hinv.free_right_in_B'
            matched_inv := by rw [hst']; exact hinv.matched_inv
            heaps_inv := by rw [hst']; exact hinv.heaps_inv
            forest_parent := fun w hw hwM => by
              rw [hst'] at hw ⊢
              obtain ⟨up, vp, hp, hup, hvp, hd, hm, hG, heq⟩ := hinv.forest_parent w hw hwM
              refine ⟨up, vp, hp, hup, hvp, hd, hm, hG, ?_⟩
              simp only [gtCurY, gtCurZ, hup, hvp, ↓reduceIte] at heq ⊢
              omega
            done_win := fun _ => by
              refine ⟨uStar, vStar, by simp [hst'], by rw [hst']; exact huStar,
                by rw [hst']; exact hvStar, hvFree, hGStar, ?_⟩
              rw [hY_eq, hZ_eq]
              simp only [huStar, hvStar, ↓reduceIte]
              omega }
      refine ⟨hinv', fun _ => Or.inl (by simp [hst']), ?_⟩
      rw [hst']
      simp only [hsBudget, hdone_f, Bool.false_eq_true, ↓reduceIte]
      have h3 : 3 * hsTreeBound inst ≤ 3 * (st.B'.card + 1) * hsTreeBound inst := by
        have h1 : 3 ≤ 3 * (st.B'.card + 1) := by omega
        exact Nat.mul_le_mul_right _ h1
      omega
    | some w =>
      have hwv : (w, vStar) ∈ M := hmate.some_mem hmp
      have hwNotR : w ∉ st.R' := fun hwR => (hinv.matched_inv w vStar hwv).mp hwR hvStar
      set σR' := Function.update st.σR w (y₀ w - Δ')
      set zF' := Function.update st.zFrozen vStar (z₀ vStar + Δ')
      set upd := st.heaps.updateClosestPair inst st.R' st.B' st.σR σR' z₀ w vStar
      have hupd := hinv.heaps_inv.updateClosestPair_spec w vStar (σR' := σR')
        (fun x hx => Function.update_of_ne (fun (heq : x = w) => hwNotR (heq ▸ hx)) _ _)
      have hst' : st' = { st with
          R' := insert w st.R'
          B' := st.B'.erase vStar
          Δ := Δ'
          σR := σR'
          zFrozen := zF'
          heaps := upd.1
          parent := Function.update st.parent w (some (uStar, vStar))
          depth := Function.update st.depth w (st.depth uStar + 1)
          visits := st.visits + (st.heaps.queryMin inst).2 + upd.2 } := by
        simp [st', gtSearchStepWithMate, hdone_f, hq1, hmp, Δ', σR', zF', upd]
      -- Crucial: curY and curZ of st' equal the bumped values EVERYWHERE!
      have hY_eq : ∀ u, gtCurY y₀ st' u = if u ∈ st.R' then st.σR u + Δ' else y₀ u := fun u => by
        rw [hst']
        dsimp only [gtCurY]
        by_cases huw : u = w
        · subst huw
          simp [hwNotR, σR']
        · simp [huw, σR']
      have hZ_eq : ∀ v, gtCurZ z₀ st' v = if v ∈ st.B' then z₀ v else st.zFrozen v - Δ' := by
        intro v
        rw [hst']
        dsimp only [gtCurZ]
        by_cases hvv : v = vStar
        · subst hvv
          simp [hvStar, zF']
        · simp [hvv, zF']
      have hinv' : GTSearchInv inst y₀ z₀ M st' := by
        refine
          { delta_nonneg := by rw [hst']; exact hΔ'_nn
            zero_delta_id := fun hΔ0 => by
              rw [hst'] at hΔ0
              dsimp only at hΔ0
              have hstΔ0 : st.Δ = 0 := by have := hinv.delta_nonneg; omega
              have ⟨hY0, hZ0⟩ := hinv.zero_delta_id hstΔ0
              constructor
              · funext u; rw [hY_eq, hΔ0, ← hstΔ0]; exact congrFun hY0 u
              · funext v; rw [hZ_eq, hΔ0, ← hstΔ0]; exact congrFun hZ0 v
            oneFeas := isOneFeasible_iff.mpr ⟨hfeas'.1,
              fun u v hG => by rw [hY_eq, hZ_eq]; exact hfeas_bump u v hG,
              fun e he => by rw [hY_eq, hZ_eq]; exact hmatch_bump e he⟩
            free_left_in_R' := fun u hu => by
              rw [hst']; exact Finset.mem_insert_of_mem (hinv.free_left_in_R' u hu)
            free_left_sigma := fun u hu => by
              rw [hst']
              have hne : u ≠ w := fun h => hu (mem_matchedLeft.mpr ⟨vStar, h ▸ hwv⟩)
              simpa [σR', Function.update_of_ne hne] using hinv.free_left_sigma u hu
            free_right_in_B' := fun v hv => by
              rw [hst']
              have hne : v ≠ vStar := fun h => hv (mem_matchedRight.mpr ⟨w, h ▸ hwv⟩)
              exact Finset.mem_erase.mpr ⟨hne, hinv.free_right_in_B' v hv⟩
            matched_inv := fun a b hab => by
              rw [hst']
              simp only [Finset.mem_insert, Finset.mem_erase, not_and_or, not_not]
              constructor
              · rintro (rfl | haR)
                · exact Or.inl (hfeas'.1.2.1 a b vStar hab hwv)
                · exact Or.inr ((hinv.matched_inv a b hab).mp haR)
              · rintro (rfl | hbNotB)
                · exact Or.inl (hfeas'.1.2.2 a w b hab hwv)
                · exact Or.inr ((hinv.matched_inv a b hab).mpr hbNotB)
            heaps_inv := by rw [hst']; exact hupd.1
            forest_parent := fun x hx hxM => by
              rw [hst'] at hx ⊢
              rcases Finset.mem_insert.mp hx with rfl | hxR
              · have huNeW : uStar ≠ x := fun h => hwNotR (h ▸ huStar)
                refine ⟨uStar, vStar, by simp, Finset.mem_insert_of_mem huStar, by simp, ?_,
                  hwv, hGStar, ?_⟩
                · simp [Function.update_of_ne huNeW]
                · rw [← hst', hY_eq, hZ_eq]
                  simp only [huStar, hvStar, ↓reduceIte]
                  omega
              · have hxNeW : x ≠ w := fun h => hwNotR (h ▸ hxR)
                obtain ⟨up, vp, hp, hup, hvp, hd, hm, hG, heq⟩ := hinv.forest_parent x hxR hxM
                have hupNeW : up ≠ w := fun h => hwNotR (h ▸ hup)
                refine ⟨up, vp, by simp [Function.update_of_ne hxNeW, hp],
                  Finset.mem_insert_of_mem hup, fun h => hvp (Finset.mem_erase.mp h).2,
                  by simp [Function.update_of_ne hxNeW, Function.update_of_ne hupNeW, hd],
                  hm, hG, ?_⟩
                rw [← hst', hY_eq, hZ_eq]
                simp only [hup, hvp, ↓reduceIte]
                simp only [gtCurY, gtCurZ, hup, hvp, ↓reduceIte] at heq
                omega
            done_win := fun hd => by simp [hst', hdone_f] at hd }
      have hcardB : (st.B'.erase vStar).card + 1 = st.B'.card := Finset.card_erase_add_one hvStar
      have hsumR : (∑ u ∈ Finset.univ \ insert w st.R', addLeftCharge inst u) +
          addLeftCharge inst w = ∑ u ∈ Finset.univ \ st.R', addLeftCharge inst u := by
        have hw_mem : w ∈ Finset.univ \ st.R' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwNotR⟩
        have heq : Finset.univ \ insert w st.R' = (Finset.univ \ st.R').erase w := by ext x; simp
        rw [heq, add_comm]
        exact Finset.add_sum_erase (Finset.univ \ st.R') (addLeftCharge inst) hw_mem
      have hsumB : (∑ v ∈ st.B'.erase vStar, removeRightCharge inst v) +
          removeRightCharge inst vStar = ∑ v ∈ st.B', removeRightCharge inst v := by
        rw [add_comm]
        exact Finset.add_sum_erase st.B' (removeRightCharge inst) hvStar
      refine ⟨hinv', fun _ => Or.inr (by rw [hst']; dsimp only; omega), ?_⟩
      rw [hst']
      simp only [hsBudget, hdone_f, Bool.false_eq_true, ↓reduceIte]
      have hupd_le := hupd.2
      have hmul : 3 * ((st.B'.erase vStar).card + 1) * hsTreeBound inst + 3 * hsTreeBound inst =
          3 * (st.B'.card + 1) * hsTreeBound inst := by
        rw [← hcardB]; ring
      nlinarith

/-- Reconstruct a concrete eligible `M`-augmenting path from any vertex `u ∈ st.R'` to a free
vertex `vStar ∈ st.B'`, proving existence of an eligible augmenting path at termination. -/
private theorem exists_ap_from_forest {inst : BicliqueInstance nS nT}
    {y₀ : LeftV nS nT → ℤ} {z₀ : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {st : GTSearchState inst}
    (hinv : GTSearchInv inst y₀ z₀ M st) :
    ∀ (d : ℕ) (u : LeftV nS nT),
      u ∈ st.R' → st.depth u ≤ d →
      ∃ l : List (LeftV nS nT × RightV nS nT),
        (∀ e ∈ l, inst.graph e = true ∧ gtCurY y₀ st e.1 + gtCurZ z₀ st e.2 = inst.cost e + 1) ∧
        (∀ e ∈ l, e.1 ∈ st.R' ∧ st.depth e.1 < st.depth u ∧ e.2 ∉ st.B') ∧
        (l.map Prod.fst).Nodup ∧
        (l.map Prod.snd).Nodup ∧
        l.IsChain (fun a b => (b.1, a.2) ∈ M) ∧
        (match l with
          | [] => u ∉ matchedLeft M
          | e₀ :: _ => e₀.1 ∉ matchedLeft M) ∧
        (match l.getLast? with
          | none => True
          | some eLast => (u, eLast.2) ∈ M) := by
  intro d
  induction d with
  | zero =>
    intro u hu hd0
    have hfree : u ∉ matchedLeft M := by
      intro huM
      obtain ⟨up, _, _, _, _, hlt, _, _, _⟩ := hinv.forest_parent u hu huM
      omega
    exact ⟨[], by simp, by simp, by simp, by simp, by simp, hfree, trivial⟩
  | succ d ih =>
    intro u hu hdu
    by_cases huM : u ∈ matchedLeft M
    · obtain ⟨uPrev, vPrev, _, huPrev, hvPrev, hlt, hMuv, hGuv, hequv⟩ :=
        hinv.forest_parent u hu huM
      obtain ⟨l, helig, hdep, hndL, hndR, hch, hhead, hlast⟩ :=
        ih uPrev huPrev (by omega)
      have huPrev_not_l : uPrev ∉ l.map Prod.fst := fun h => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        have := (hdep e he).2.1
        omega
      have hvPrev_not_l : vPrev ∉ l.map Prod.snd := fun h => by
        obtain ⟨e, he, hveq⟩ := List.mem_map.mp h
        have hM := (isOneFeasible_iff.mp hinv.oneFeas).1
        -- Every `e ∈ l` has its right endpoint matched to the next left vertex or `uPrev`,
        -- all of which have depth strictly smaller than `depth u`.
        have hmem_next : ∃ w ∈ uPrev :: l.map Prod.fst, (w, vPrev) ∈ M := by
          have haux : ∀ (xs : List (LeftV nS nT × RightV nS nT)),
              xs.IsChain (fun a b => (b.1, a.2) ∈ M) →
              (match xs.getLast? with | none => True | some eLast => (uPrev, eLast.2) ∈ M) →
              ∀ x ∈ xs, ∃ w ∈ uPrev :: xs.map Prod.fst, (w, x.2) ∈ M := by
            intro xs
            induction xs with
            | nil => intro _ _ x hx; simp at hx
            | cons a rest ihr =>
              intro hchx hlastx x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · cases rest with
                | nil =>
                  simp only [List.getLast?_singleton] at hlastx
                  exact ⟨uPrev, List.mem_cons_self, hlastx⟩
                | cons b rest' =>
                  rw [List.isChain_cons_cons] at hchx
                  exact ⟨b.1, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                    hchx.1⟩
              · cases rest with
                | nil => simp at hx'
                | cons b rest' =>
                  rw [List.isChain_cons_cons] at hchx
                  rw [List.getLast?_cons_cons] at hlastx
                  obtain ⟨w, hw, hwm⟩ := ihr hchx.2 hlastx x hx'
                  refine ⟨w, ?_, hwm⟩
                  rcases List.mem_cons.mp hw with rfl | hw'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw')
          obtain ⟨w, hw, hwm⟩ := haux l hch hlast e he
          exact ⟨w, hw, hveq ▸ hwm⟩
        obtain ⟨w, hw, hwm⟩ := hmem_next
        have hwu : w = u := hM.2.2 w u vPrev hwm hMuv
        subst hwu
        rcases List.mem_cons.mp hw with rfl | hw'
        · omega
        · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hw'
          have := (hdep e' he').2.1
          omega
      refine ⟨l ++ [(uPrev, vPrev)], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he' | he'
        · exact helig e he'
        · rw [List.mem_singleton.mp he']; exact ⟨hGuv, hequv⟩
      · intro e he
        rcases List.mem_append.mp he with he' | he'
        · have hd' := hdep e he'
          exact ⟨hd'.1, lt_trans hd'.2.1 hlt, hd'.2.2⟩
        · rw [List.mem_singleton.mp he']
          exact ⟨huPrev, hlt, hvPrev⟩
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hndL, List.nodup_singleton _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        rintro rfl
        exact huPrev_not_l ha
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hndR, List.nodup_singleton _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        rintro rfl
        exact hvPrev_not_l ha
      · rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton _, fun a ha b hb => ?_⟩
        simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
        subst hb
        rw [ha] at hlast
        exact hlast
      · cases l with
        | nil => simpa using hhead
        | cons e₀ rest => simpa using hhead
      · simp [hMuv]
    · exact ⟨[], by simp, by simp, by simp, by simp, by simp, huM, trivial⟩

private theorem gtSearch_exists_ap_of_done {inst : BicliqueInstance nS nT}
    {y₀ : LeftV nS nT → ℤ} {z₀ : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {st : GTSearchState inst}
    (hinv : GTSearchInv inst y₀ z₀ M st) (hdone : st.done = true) :
    ∃ p, IsEligibleAugmentingPath inst (gtCurY y₀ st) (gtCurZ z₀ st) M p := by
  obtain ⟨uStar, vStar, _, huStar, hvStar, hvFree, hGStar, heqStar⟩ := hinv.done_win hdone
  obtain ⟨l, helig, hdep, hndL, hndR, hch, hhead, hlast⟩ :=
    exists_ap_from_forest hinv (st.depth uStar) uStar huStar le_rfl
  have huStar_not_l : uStar ∉ l.map Prod.fst := fun h => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    have := (hdep e he).2.1
    omega
  have hvStar_not_l : vStar ∉ l.map Prod.snd := fun h => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact (hdep e he).2.2 hvStar
  refine ⟨l ++ [(uStar, vStar)],
    isEligibleAugmentingPath_iff.mpr ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · simp
  · intro e he
    rcases List.mem_append.mp he with he' | he'
    · exact (helig e he').1
    · rw [List.mem_singleton.mp he']; exact hGStar
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hndL, List.nodup_singleton _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.mp hb]; rintro rfl; exact huStar_not_l ha
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hndR, List.nodup_singleton _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.mp hb]; rintro rfl; exact hvStar_not_l ha
  · intro e he
    cases l with
    | nil =>
      simp only [List.nil_append, List.head?_singleton, Option.mem_def, Option.some.injEq] at he
      subst he; exact hhead
    | cons e₀ rest =>
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at he
      subst he; exact hhead
  · intro e he
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at he
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at he
    subst he; exact hvFree
  · rw [List.isChain_append]
    refine ⟨hch, List.isChain_singleton _, fun a ha b hb => ?_⟩
    simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
    subst hb
    rw [ha] at hlast
    exact hlast
  · intro e he
    rcases List.mem_append.mp he with he' | he'
    · exact (helig e he').2
    · rw [List.mem_singleton.mp he']; exact heqStar

private theorem runGTSearchFuelWithMate_spec {inst : BicliqueInstance nS nT}
    {y₀ : LeftV nS nT → ℤ} {z₀ : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hmate : IsMateTable M mate) (hnotPerf : M.card < nS + nT) :
    ∀ (fuel : ℕ) (st : GTSearchState inst),
      GTSearchInv inst y₀ z₀ M st →
      st.B'.card < fuel →
      let stF := runGTSearchFuelWithMate inst y₀ z₀ mate fuel st
      GTSearchInv inst y₀ z₀ M stF ∧
        stF.done = true ∧
        stF.visits + hsBudget inst stF ≤ st.visits + hsBudget inst st := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; omega
  | succ fuel ih =>
    intro st hinv hlt
    dsimp only [runGTSearchFuelWithMate]
    have ⟨hinv1, hprog, hbud1⟩ := gtSearchStepWithMate_spec hmate hinv hnotPerf
    by_cases hdone1 : (gtSearchStepWithMate inst y₀ z₀ mate st).done = true
    · -- Once done = true, gtSearchStepWithMate is a no-op!
      have hnoop : ∀ k s, s.done = true →
          runGTSearchFuelWithMate inst y₀ z₀ mate k s = s := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k ihk =>
          intro s hs
          simp [runGTSearchFuelWithMate, gtSearchStepWithMate, hs, ihk s hs]
      rw [hnoop fuel _ hdone1]
      exact ⟨hinv1, hdone1, hbud1⟩
    · have hdone0 : st.done = false := by
        by_contra h
        have ht : st.done = true := by cases h' : st.done <;> simp [h'] at h ⊢
        simp [gtSearchStepWithMate, ht] at hdone1
      have hcard_lt : (gtSearchStepWithMate inst y₀ z₀ mate st).B'.card < st.B'.card :=
        (hprog hdone0).resolve_left hdone1
      have ⟨hinvF, hdoneF, hbudF⟩ := ih _ hinv1 (by omega)
      exact ⟨hinvF, hdoneF, hbudF.trans hbud1⟩

/-- **Complete specification of 1-feasible Hungarian Search (`main.tex:642, 707-713, 818-820`)**
using an `O(1)` `MateTable`. -/
theorem gtHungarianSearchWithMate_spec {inst : BicliqueInstance nS nT}
    {y₀ : LeftV nS nT → ℤ} {z₀ : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hfeas : IsOneFeasible inst.graph inst.cost y₀ z₀ M)
    (hmate : IsMateTable M mate)
    (hnotPerf : M.card < nS + nT) :
    let res := gtHungarianSearchWithMate inst y₀ z₀ mate
    IsOneFeasible inst.graph inst.cost res.1 res.2.1 M ∧
      0 ≤ res.2.2 ∧
      (∀ u, u ∉ matchedLeft M → res.1 u = y₀ u + res.2.2) ∧
      (∀ v, v ∉ matchedRight M → res.2.1 v = z₀ v) ∧
      (∃ p, IsEligibleAugmentingPath inst res.1 res.2.1 M p) ∧
      ((¬ ∃ p, IsEligibleAugmentingPath inst y₀ z₀ M p) → 1 ≤ res.2.2) ∧
      gtHungarianSearchVisitsWithMate inst y₀ z₀ mate ≤
        (11 * inst.coverSize + 25 * (nS + nT) + 3) *
          (2 * Nat.log 2 (inst.coverSize + nS + nT + 3) + 2) := by
  intro res
  set st₀ := gtSearchInitWithMate inst y₀ z₀ mate
  have ⟨hinv₀, hbud₀⟩ := gtSearchInitWithMate_spec (inst := inst) hfeas hmate
  change st₀.visits + hsBudget inst st₀ ≤ _ at hbud₀
  have hB₀ : st₀.B'.card < nS + nT + 1 := by
    simp [st₀, gtSearchInitWithMate, add_comm]
  set stF := runGTSearchFuelWithMate inst y₀ z₀ mate (nS + nT + 1) st₀
  have ⟨hinvF, hdoneF, hbudF⟩ :=
    runGTSearchFuelWithMate_spec hmate hnotPerf (nS + nT + 1) st₀ hinv₀ hB₀
  change GTSearchInv inst y₀ z₀ M stF at hinvF
  change stF.done = true at hdoneF
  change stF.visits + hsBudget inst stF ≤ st₀.visits + hsBudget inst st₀ at hbudF
  have hap := gtSearch_exists_ap_of_done hinvF hdoneF
  have hfreeY : ∀ u, u ∉ matchedLeft M → gtCurY y₀ stF u = y₀ u + stF.Δ := fun u hu => by
    simp [gtCurY, hinvF.free_left_in_R' u hu, hinvF.free_left_sigma u hu]
  have hfreeZ : ∀ v, v ∉ matchedRight M → gtCurZ z₀ stF v = z₀ v := fun v hv => by
    simp [gtCurZ, hinvF.free_right_in_B' v hv]
  have hpos_Δ : (¬ ∃ p, IsEligibleAugmentingPath inst y₀ z₀ M p) → 1 ≤ stF.Δ := by
    intro hno
    have hnn := hinvF.delta_nonneg
    by_contra hlt
    have hΔ0 : stF.Δ = 0 := by omega
    have ⟨hY0, hZ0⟩ := hinvF.zero_delta_id hΔ0
    rw [hY0, hZ0] at hap
    exact hno hap
  refine ⟨hinvF.oneFeas, hinvF.delta_nonneg, hfreeY, hfreeZ, hap, hpos_Δ, ?_⟩
  have hbuild := (hungarianSearchDS_build_space_and_time inst z₀).2
  have hsumR := sum_addLeftCharge_le inst
  have hsumB := sum_removeRightCharge_le inst
  have hrun_le : stF.visits ≤
      (∑ u : LeftV nS nT, addLeftCharge inst u) +
        (∑ v : RightV nS nT, removeRightCharge inst v) +
        3 * (nS + nT + 1) * hsTreeBound inst := by
    have := hbudF.trans hbud₀
    omega
  have hlog1 : Nat.log 2 (nS + nT + 1) ≤ Nat.log 2 (inst.coverSize + nS + nT + 3) :=
    Nat.log_mono_right (by omega)
  have hH_le : hsTreeBound inst ≤ 2 * Nat.log 2 (inst.coverSize + nS + nT + 3) + 2 := by
    rw [hsTreeBound_eq]; omega
  change hsBuildVisits inst z₀ + stF.visits ≤ _
  have h1 : hsBuildVisits inst z₀ ≤
      (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (inst.coverSize + nS + nT + 3) + 2) :=
    hbuild.trans (Nat.mul_le_mul_left _ (by omega))
  nlinarith

/-- **Lemma `lem:hstime` (`main.tex:818-820`)**: standalone timing bound statement for Hungarian
search on any bi-clique instance using `O(1)` `MateTable` lookups (`gtScaling` calls this
`WithMate` version directly). -/
theorem gtHungarianSearchWithMate_time_bound {inst : BicliqueInstance nS nT}
    {y₀ : LeftV nS nT → ℤ} {z₀ : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hfeas : IsOneFeasible inst.graph inst.cost y₀ z₀ M)
    (hmate : IsMateTable M mate)
    (hnotPerf : M.card < nS + nT) :
    gtHungarianSearchVisitsWithMate inst y₀ z₀ mate ≤
      (11 * inst.coverSize + 25 * (nS + nT) + 3) *
        (2 * Nat.log 2 (inst.coverSize + nS + nT + 3) + 2) :=
  (gtHungarianSearchWithMate_spec hfeas hmate hnotPerf).2.2.2.2.2.2

/-- Standalone `M : Finset` convenience wrapper for `gtHungarianSearchWithMate_spec` (constructs
`MateTable.ofMatching M`; the scaling algorithm `gtScaling` executes `gtHungarianSearchWithMate`
directly with threaded `O(1)` `MateTable` updates). -/
theorem gtHungarianSearch_spec {inst : BicliqueInstance nS nT}
    {y₀ : LeftV nS nT → ℤ} {z₀ : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (hfeas : IsOneFeasible inst.graph inst.cost y₀ z₀ M)
    (hnotPerf : M.card < nS + nT) :
    let res := gtHungarianSearch inst y₀ z₀ M
    IsOneFeasible inst.graph inst.cost res.1 res.2.1 M ∧
      0 ≤ res.2.2 ∧
      (∀ u, u ∉ matchedLeft M → res.1 u = y₀ u + res.2.2) ∧
      (∀ v, v ∉ matchedRight M → res.2.1 v = z₀ v) ∧
      (∃ p, IsEligibleAugmentingPath inst res.1 res.2.1 M p) ∧
      ((¬ ∃ p, IsEligibleAugmentingPath inst y₀ z₀ M p) → 1 ≤ res.2.2) ∧
      gtHungarianSearchVisits inst y₀ z₀ M ≤
        (11 * inst.coverSize + 25 * (nS + nT) + 3) *
          (2 * Nat.log 2 (inst.coverSize + nS + nT + 3) + 2) :=
  gtHungarianSearchWithMate_spec hfeas (isMateTable_ofMatching (isOneFeasible_iff.mp hfeas).1)
    hnotPerf

/-- Standalone `M : Finset` convenience wrapper for `gtHungarianSearchWithMate_time_bound`. -/
theorem gtHungarianSearch_time_bound {inst : BicliqueInstance nS nT}
    {y₀ : LeftV nS nT → ℤ} {z₀ : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (hfeas : IsOneFeasible inst.graph inst.cost y₀ z₀ M)
    (hnotPerf : M.card < nS + nT) :
    gtHungarianSearchVisits inst y₀ z₀ M ≤
      (11 * inst.coverSize + 25 * (nS + nT) + 3) *
        (2 * Nat.log 2 (inst.coverSize + nS + nT + 3) + 2) :=
  (gtHungarianSearch_spec hfeas hnotPerf).2.2.2.2.2.2

end HungarianSearchProofs

end Papers.arxiv_2109_07524

