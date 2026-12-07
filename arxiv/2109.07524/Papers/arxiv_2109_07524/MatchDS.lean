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

public import Papers.arxiv_2109_07524.MatchDSAdvance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `FIND_MAXIMAL_APS` Correctness and Time Bound (`arXiv:2109.07524`, Section 6.1)

Implements the full DFS loop `FIND_MAXIMAL_APS` (`main.tex:758-773`) over the `MATCH` data
structure (`MatchDSBase`, `MatchDSAdvance`) and proves **Lemma `lem:match-correctness`**
(`main.tex:777-779`) and **Lemma `lem:match-time`** (`main.tex:786-788`).

## Main definitions

* `matchStepWithMate`, `runMatchFuelWithMate`, `findMaximalAPsWithMate`,
  `findMaximalAPsVisitsWithMate`, and compatibility wrappers `findMaximalAPs`,
  `findMaximalAPsVisits`.

## Main results

* `findMaximalAPsWithMate_correct` (Lemma `lem:match-correctness`, `main.tex:777-779`): computes a
  valid, pairwise vertex-disjoint, maximal family of eligible `M`-augmenting paths.
* `findMaximalAPsWithMate_time_bound` (Lemma `lem:match-time`, `main.tex:786-788`): total `AVLTree`
  node visits and steps with `O(1)` `MateTable` lookups are at most
  `5 * (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2)`.
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.DataStructure

section FindMaximalAPs

variable {nS nT : ℕ}

/-- One atomic step of `FIND_MAXIMAL_APS` (`main.tex:758-773`) using an `O(1)` `MateTable`; returns
`none` when finished. -/
def matchStepWithMate (inst : BicliqueInstance nS nT) (y : LeftV nS nT → ℤ)
    (z : RightV nS nT → ℤ) (mate : MateTable nS nT) (st : MatchState inst) :
    Option (MatchState inst) :=
  match st.path with
  | none =>
    match st.freeQueue with
    | [] => none
    | r :: rs =>
      if r ∈ st.markedR then
        some { st with freeQueue := rs, visits := st.visits + 1 }
      else
        some { st with
          markedR := insert r st.markedR
          freeQueue := rs
          path := some (r, [])
          visits := st.visits + 1 }
  | some (u, revEdges) =>
    match u with
    | Sum.inl u₀ =>
      let vE2 : RightV nS nT := Sum.inr u₀
      if vE2 ∉ st.markedB ∧ y (Sum.inl u₀) + z vE2 = (inst.wE2 u₀ : ℤ) + 1 then
        some (markAndAdvanceWithMate inst z mate st (Sum.inl u₀) revEdges vE2 1)
      else
        match st.remIdx u₀ with
        | [] =>
          some { st with
            path := backtrackPath revEdges
            visits := st.visits + 1 }
        | k :: ks =>
          let (res, vis) := avlFindByKey (y (Sum.inl u₀)) (st.trees k)
          match res with
          | some m =>
            if hm : m - 1 < nT then
              let v₀ : Fin nT := ⟨m - 1, hm⟩
              some (markAndAdvanceWithMate inst z mate st (Sum.inl u₀) revEdges (Sum.inl v₀) vis)
            else
              some { st with
                remIdx := Function.update st.remIdx u₀ ks
                visits := st.visits + vis }
          | none =>
            some { st with
              remIdx := Function.update st.remIdx u₀ ks
              visits := st.visits + vis }
    | Sum.inr v₀ =>
      let vE3 : RightV nS nT := Sum.inl v₀
      if vE3 ∉ st.markedB ∧ y (Sum.inr v₀) + z vE3 = (inst.wE3 v₀ : ℤ) + 1 then
        some (markAndAdvanceWithMate inst z mate st (Sum.inr v₀) revEdges vE3 1)
      else if st.e1Failed v₀ then
        some { st with
          path := backtrackPath revEdges
          visits := st.visits + 1 }
      else
        let (res, vis) := avlFindByKey (y (Sum.inr v₀)) st.tree1
        match res with
        | some m =>
          if hm : m - 1 < nS then
            let u₀ : Fin nS := ⟨m - 1, hm⟩
            some (markAndAdvanceWithMate inst z mate st (Sum.inr v₀) revEdges (Sum.inr u₀) vis)
          else
            some { st with
              e1Failed := Function.update st.e1Failed v₀ true
              path := backtrackPath revEdges
              visits := st.visits + vis }
        | none =>
          some { st with
            e1Failed := Function.update st.e1Failed v₀ true
            path := backtrackPath revEdges
            visits := st.visits + vis }

/-- One atomic step of `FIND_MAXIMAL_APS` (`main.tex:758-773`) parameterized by `M : Finset`. -/
def matchStep (inst : BicliqueInstance nS nT) (y : LeftV nS nT → ℤ) (z : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT)) (st : MatchState inst) :
    Option (MatchState inst) :=
  matchStepWithMate inst y z (MateTable.ofMatching M) st

/-- Run `matchStepWithMate` for up to `fuel` iterations, stopping early on `none`. -/
def runMatchFuelWithMate (inst : BicliqueInstance nS nT) (y : LeftV nS nT → ℤ)
    (z : RightV nS nT → ℤ) (mate : MateTable nS nT) :
    ℕ → MatchState inst → MatchState inst
  | 0, st => st
  | fuel + 1, st =>
    match matchStepWithMate inst y z mate st with
    | none => st
    | some st' => runMatchFuelWithMate inst y z mate fuel st'

/-- Run `matchStep` for up to `fuel` iterations, stopping early when `matchStep = none`. -/
def runMatchFuel (inst : BicliqueInstance nS nT) (y : LeftV nS nT → ℤ) (z : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT)) : ℕ → MatchState inst → MatchState inst :=
  runMatchFuelWithMate inst y z (MateTable.ofMatching M)

/-- Complete `FIND_MAXIMAL_APS` (`main.tex:758-773`) using an `O(1)` `MateTable`. -/
def findMaximalAPsStateWithMate (inst : BicliqueInstance nS nT) (y : LeftV nS nT → ℤ)
    (z : RightV nS nT → ℤ) (mate : MateTable nS nT) : MatchState inst :=
  let st₀ := MatchState.initWithMate inst z mate
  runMatchFuelWithMate inst y z mate (matchPotential inst st₀) st₀

/-- Complete `FIND_MAXIMAL_APS` algorithm (`main.tex:758-773`) returning the final state (including
the maximal augmenting path family `𝒜` and exact `AVLTree` visit count). -/
def findMaximalAPsState (inst : BicliqueInstance nS nT) (y : LeftV nS nT → ℤ)
    (z : RightV nS nT → ℤ) (M : Finset (LeftV nS nT × RightV nS nT)) : MatchState inst :=
  findMaximalAPsStateWithMate inst y z (MateTable.ofMatching M)

/-- Maximal family `𝒜` of disjoint eligible augmenting paths computed via `MateTable`. -/
def findMaximalAPsWithMate (inst : BicliqueInstance nS nT) (y : LeftV nS nT → ℤ)
    (z : RightV nS nT → ℤ) (mate : MateTable nS nT) :
    List (List (LeftV nS nT × RightV nS nT)) :=
  (findMaximalAPsStateWithMate inst y z mate).paths

/-- Maximal family `𝒜` of disjoint eligible augmenting paths computed by `FIND_MAXIMAL_APS`. -/
def findMaximalAPs (inst : BicliqueInstance nS nT) (y : LeftV nS nT → ℤ)
    (z : RightV nS nT → ℤ) (M : Finset (LeftV nS nT × RightV nS nT)) :
    List (List (LeftV nS nT × RightV nS nT)) :=
  findMaximalAPsWithMate inst y z (MateTable.ofMatching M)

/-- Exact total `AVLTree` visits + step count of `FIND_MAXIMAL_APS` using `MateTable`. -/
def findMaximalAPsVisitsWithMate (inst : BicliqueInstance nS nT) (y : LeftV nS nT → ℤ)
    (z : RightV nS nT → ℤ) (mate : MateTable nS nT) : ℕ :=
  matchBuildVisits inst z + (findMaximalAPsStateWithMate inst y z mate).visits

/-- Exact total `AVLTree` visits + step count of `FIND_MAXIMAL_APS` (including `MATCH` build). -/
def findMaximalAPsVisits (inst : BicliqueInstance nS nT) (y : LeftV nS nT → ℤ)
    (z : RightV nS nT → ℤ) (M : Finset (LeftV nS nT × RightV nS nT)) : ℕ :=
  findMaximalAPsVisitsWithMate inst y z (MateTable.ofMatching M)

/-- Main single-step preservation theorem for `matchStepWithMate`. -/
private theorem matchStepWithMate_spec {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hfeas : IsOneFeasible inst.graph inst.cost y z M)
    (hmate : IsMateTable M mate)
    {st st' : MatchState inst} (hinv : MatchInv inst y z M st)
    (hstep : matchStepWithMate inst y z mate st = some st') :
    MatchInv inst y z M st' ∧
      matchPotential inst st' < matchPotential inst st ∧
      st'.visits + matchBudget inst st' ≤ st.visits + matchBudget inst st := by
  have hfeas' := isOneFeasible_iff.mp hfeas
  have hH_pos : 1 ≤ matchTreeBound nS nT := by rw [matchTreeBound_eq]; omega
  cases hpath : st.path with
  | none =>
    cases hfq : st.freeQueue with
    | nil => simp [matchStepWithMate, hpath, hfq] at hstep
    | cons r rs =>
      simp only [matchStepWithMate, hpath, hfq] at hstep
      split_ifs at hstep with hr
      · cases hstep
        set st1 : MatchState inst :=
          { st with freeQueue := rs, path := none, visits := st.visits + 1 }
        have hact0 : activePathLen st = 0 := activePathLen_eq_zero hpath
        have hact1 : activePathLen st1 = 0 := activePathLen_eq_zero rfl
        have hcur0 : curL st = ∅ := curL_eq_empty hpath
        have huL : usedL st1 = usedL st := by simp [usedL_eq, st1]
        have huR : usedR st1 = usedR st := by simp [usedR_eq, st1]
        refine ⟨?_, ?_, ?_⟩
        · exact
            { trees_valid := hinv.trees_valid
              trees_spec := hinv.trees_spec
              tree1_valid := hinv.tree1_valid
              tree1_spec := hinv.tree1_spec
              freeQueue_complete := fun u hu hum => by
                have hmem := hinv.freeQueue_complete u hu hum
                rw [hfq, List.mem_cons] at hmem
                exact hmem.resolve_left (fun h => hum (h ▸ hr))
              freeQueue_free := fun u hu =>
                hinv.freeQueue_free u (by rw [hfq]; exact List.mem_cons_of_mem r hu)
              matched_mark_symm := hinv.matched_mark_symm
              marked_free_right := by rw [huR]; exact hinv.marked_free_right
              paths_valid := hinv.paths_valid
              paths_nodup_left := hinv.paths_nodup_left
              paths_nodup_right := hinv.paths_nodup_right
              usedL_sub := by rw [huL]; exact hinv.usedL_sub
              usedR_sub := by rw [huR]; exact hinv.usedR_sub
              active_inv := trivial
              remIdx_sub := hinv.remIdx_sub
              remIdx_exhausted := hinv.remIdx_exhausted
              e1Failed_exhausted := hinv.e1Failed_exhausted
              dead_closed := fun a ha hnotU _ b hGb heqb =>
                hinv.dead_closed a ha (by rwa [← huL]) (by rw [hcur0]; simp) b hGb heqb }
        · rw [matchPotential_eq, matchPotential_eq, hact0, hact1]
          dsimp only [st1]
          rw [hfq]
          simp only [List.length_cons]
          omega
        · rw [matchBudget_eq, matchBudget_eq, hact0, hact1]
          dsimp only [st1]
          rw [hfq]
          simp only [List.length_cons]
          omega
      · cases hstep
        have hr_free : r ∉ matchedLeft M :=
          hinv.freeQueue_free r (by rw [hfq]; exact List.mem_cons_self)
        have hcardR : (Finset.univ \ insert r st.markedR).card + 1 =
            (Finset.univ \ st.markedR).card := by
          have hrmem : r ∈ Finset.univ \ st.markedR :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩
          have heq : Finset.univ \ insert r st.markedR = (Finset.univ \ st.markedR).erase r := by
            ext x; simp
          rw [heq, Finset.card_erase_add_one hrmem]
        set st1 : MatchState inst := { st with
          markedR := insert r st.markedR
          freeQueue := rs
          path := some (r, [])
          visits := st.visits + 1 }
        have hact0 : activePathLen st = 0 := activePathLen_eq_zero hpath
        have hact1 : activePathLen st1 = 1 := by
          simpa using activePathLen_eq_succ (st := st1) rfl
        have hcur0 : curL st = ∅ := curL_eq_empty hpath
        have hcur1 : curL st1 = {r} := by
          rw [curL_eq_some (st := st1) rfl]; simp
        have huL : usedL st1 = usedL st := by simp [usedL_eq, st1]
        have huR : usedR st1 = usedR st := by simp [usedR_eq, st1]
        refine ⟨?_, ?_, ?_⟩
        · exact
            { trees_valid := hinv.trees_valid
              trees_spec := hinv.trees_spec
              tree1_valid := hinv.tree1_valid
              tree1_spec := hinv.tree1_spec
              freeQueue_complete := fun u hu hum => by
                have hne : u ≠ r := fun h => hum (h ▸ Finset.mem_insert_self _ _)
                have hum' : u ∉ st.markedR := fun h => hum (Finset.mem_insert_of_mem h)
                have hmem := hinv.freeQueue_complete u hu hum'
                rw [hfq, List.mem_cons] at hmem
                exact hmem.resolve_left hne
              freeQueue_free := fun u hu =>
                hinv.freeQueue_free u (by rw [hfq]; exact List.mem_cons_of_mem r hu)
              matched_mark_symm := fun a b hab => by
                have hne : a ≠ r := fun h => hr_free (mem_matchedLeft.mpr ⟨b, h ▸ hab⟩)
                simp [st1, hne, hinv.matched_mark_symm a b hab]
              marked_free_right := by rw [huR]; exact hinv.marked_free_right
              paths_valid := hinv.paths_valid
              paths_nodup_left := hinv.paths_nodup_left
              paths_nodup_right := hinv.paths_nodup_right
              usedL_sub := fun a ha => by
                rw [huL] at ha; exact Finset.mem_insert_of_mem (hinv.usedL_sub ha)
              usedR_sub := by rw [huR]; exact hinv.usedR_sub
              active_inv :=
                { tip_marked := Finset.mem_insert_self _ _
                  tip_not_used := fun hu => hr (hinv.usedL_sub (by rwa [← huL]))
                  tip_not_in_rev := by simp
                  rev_left_marked := by simp
                  rev_right_marked := by simp
                  rev_left_not_used := by simp
                  rev_right_not_used := by simp
                  rev_nodup_left := by simp
                  rev_nodup_right := by simp
                  rev_edges_eligible := by simp
                  rev_chain := by simp
                  tip_or_matched := hr_free
                  root_free := fun h => absurd rfl h }
              remIdx_sub := hinv.remIdx_sub
              remIdx_exhausted := hinv.remIdx_exhausted
              e1Failed_exhausted := hinv.e1Failed_exhausted
              dead_closed := fun a ha hnotU hnotC b hGb heqb => by
                have hne : a ≠ r := by
                  rintro rfl
                  rw [hcur1] at hnotC
                  exact hnotC (Finset.mem_singleton_self _)
                have ha' : a ∈ st.markedR := (Finset.mem_insert.mp ha).resolve_left hne
                exact hinv.dead_closed a ha' (by rwa [← huL])
                  (by rw [hcur0]; simp) b hGb heqb }
        · rw [matchPotential_eq, matchPotential_eq, hact0, hact1]
          dsimp only [st1]
          rw [hfq]
          simp only [List.length_cons]
          omega
        · rw [matchBudget_eq, matchBudget_eq, hact0, hact1]
          dsimp only [st1]
          rw [hfq]
          simp only [List.length_cons]
          omega
  | some ur =>
    rcases ur with ⟨u, revEdges⟩
    cases u with
    | inl u₀ =>
      simp only [matchStepWithMate, hpath] at hstep
      split_ifs at hstep with hE2
      · cases hstep
        exact markAndAdvanceWithMate_spec hfeas hmate hinv hpath hE2.1 (by simp)
          (by rw [BicliqueInstance.cost_inl_inr]; exact hE2.2) hH_pos
      · cases hrem : st.remIdx u₀ with
        | nil =>
          simp only [hrem, Option.some.injEq] at hstep
          subst hstep
          have hu_closed : ∀ v, inst.graph (Sum.inl u₀, v) = true →
              y (Sum.inl u₀) + z v = inst.cost (Sum.inl u₀, v) + 1 → v ∈ st.markedB := by
            intro v hGv heqv
            cases v with
            | inl v₀ =>
              obtain ⟨b, hb_mem, huP, hvQ, hcost⟩ := inst.exists_biclique_eq_natCost hGv
              obtain ⟨k, hk_eq⟩ := List.mem_iff_get.mp hb_mem
              have huPk : u₀ ∈ (inst.cliques.get k).P := hk_eq.symm ▸ huP
              have hvQk : v₀ ∈ (inst.cliques.get k).Q := hk_eq.symm ▸ hvQ
              have hnot_rem : k ∉ st.remIdx u₀ := by simp [hrem]
              have hkey : ((inst.cliques.get k).weight : ℤ) + 1 - z (Sum.inl v₀) =
                  y (Sum.inl u₀) := by
                have hc : inst.cost (Sum.inl u₀, Sum.inl v₀) =
                    ((inst.cliques.get k).weight : ℤ) := by
                  rw [BicliqueInstance.cost_eq_natCost, hcost, hk_eq]
                omega
              exact hinv.remIdx_exhausted u₀ k huPk hnot_rem v₀ hvQk hkey
            | inr u₁ =>
              have hu1 : u₀ = u₁ := (inst.graph_inl_inr u₀ u₁).mp hGv
              subst hu1
              by_contra hnotm
              rw [BicliqueInstance.cost_inl_inr] at heqv
              exact hE2 ⟨hnotm, heqv⟩
          have hinv' := backtrack_inv hinv hpath hu_closed st.e1Failed hinv.e1Failed_exhausted
            (st.visits + 1)
          have hactlen : activePathLen { st with
              path := backtrackPath revEdges, visits := st.visits + 1 } + 1 =
              activePathLen st := activePathLen_backtrack hpath rfl
          refine ⟨hinv', ?_, ?_⟩
          · rw [matchPotential_eq, matchPotential_eq]; dsimp only; omega
          · rw [matchBudget_eq, matchBudget_eq]; dsimp only; omega
        | cons k ks =>
          simp only [hrem] at hstep
          have hvis : (avlFindByKey (y (Sum.inl u₀)) (st.trees k)).2 ≤ matchTreeBound nS nT := by
            have h1 := avlFindByKey_visits_le (y (Sum.inl u₀)) (hinv.trees_valid k)
            have h2 : Nat.log 2 ((st.trees k).elements.card + 1) ≤ Nat.log 2 (nS + nT + 1) :=
              Nat.log_mono_right (by have := card_trees_le hinv k; omega)
            rw [matchTreeBound_eq]
            omega
          have hsum_rem : (∑ a : Fin nS, (Function.update st.remIdx u₀ ks a).length) + 1 =
              ∑ a : Fin nS, (st.remIdx a).length := by
            have h1 := Finset.add_sum_erase Finset.univ
              (fun a : Fin nS => (Function.update st.remIdx u₀ ks a).length) (Finset.mem_univ u₀)
            have h2 := Finset.add_sum_erase Finset.univ
              (fun a : Fin nS => (st.remIdx a).length) (Finset.mem_univ u₀)
            have hcongr : ∑ a ∈ Finset.univ.erase u₀,
                  (Function.update st.remIdx u₀ ks a).length =
                ∑ a ∈ Finset.univ.erase u₀, (st.remIdx a).length := by
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
            rw [Function.update_self, hcongr] at h1
            rw [hrem, List.length_cons] at h2
            omega
          cases hres : (avlFindByKey (y (Sum.inl u₀)) (st.trees k)).1 with
          | some m =>
            simp only [hres] at hstep
            have hmem_t : toLex (y (Sum.inl u₀), m) ∈ (st.trees k).elements :=
              avlFindByKey_some (hinv.trees_valid k).ordered hres
            rw [hinv.trees_spec k, Finset.mem_image] at hmem_t
            obtain ⟨v₀, hv₀_filt, hv₀_eq⟩ := hmem_t
            have hm_eq : m = v₀.val + 1 := by
              have h2 := congrArg (fun x => (ofLex x).2) hv₀_eq
              simpa using h2.symm
            have hm_lt : m - 1 < nT := by omega
            have hv₀_mk : (⟨m - 1, hm_lt⟩ : Fin nT) = v₀ := Fin.ext (by dsimp only; omega)
            simp only [hm_lt, ↓reduceDIte, hv₀_mk, Option.some.injEq] at hstep
            subst hstep
            have hv₀_Q : v₀ ∈ (inst.cliques.get k).Q := (Finset.mem_filter.mp hv₀_filt).1
            have hv₀_unm : Sum.inl v₀ ∉ st.markedB := (Finset.mem_filter.mp hv₀_filt).2
            have hu₀_P : u₀ ∈ (inst.cliques.get k).P := hinv.remIdx_sub u₀ k (by simp [hrem])
            have hG : inst.graph (Sum.inl u₀, Sum.inl v₀) = true :=
              (inst.graph_inl_inl u₀ v₀).mpr ⟨inst.cliques.get k, List.get_mem _ _, hu₀_P, hv₀_Q⟩
            have hkey_eq : ((inst.cliques.get k).weight : ℤ) + 1 - z (Sum.inl v₀) =
                y (Sum.inl u₀) := by
              have h1 := congrArg (fun x => (ofLex x).1) hv₀_eq
              simpa using h1
            have helig : y (Sum.inl u₀) + z (Sum.inl v₀) =
                inst.cost (Sum.inl u₀, Sum.inl v₀) + 1 := by
              have hle1 : y (Sum.inl u₀) + z (Sum.inl v₀) ≤
                  inst.cost (Sum.inl u₀, Sum.inl v₀) + 1 := hfeas'.2.1 _ _ hG
              have hle2 : inst.cost (Sum.inl u₀, Sum.inl v₀) ≤
                  ((inst.cliques.get k).weight : ℤ) := by
                rw [BicliqueInstance.cost_eq_natCost]
                exact_mod_cast inst.natCost_inl_inl_le (List.get_mem _ _) hu₀_P hv₀_Q
              omega
            exact markAndAdvanceWithMate_spec hfeas hmate hinv hpath hv₀_unm hG helig hvis
          | none =>
            simp only [hres, Option.some.injEq] at hstep
            subst hstep
            have hpos_t : ∀ x ∈ (st.trees k).elements, 0 < (ofLex x).2 := by
              intro x hx
              rw [hinv.trees_spec k, Finset.mem_image] at hx
              obtain ⟨v', _, rfl⟩ := hx
              simp
            have hnone := avlFindByKey_none (hinv.trees_valid k).ordered hpos_t hres
            set stNext : MatchState inst := { st with
              remIdx := Function.update st.remIdx u₀ ks
              path := some (Sum.inl u₀, revEdges)
              visits := st.visits + (avlFindByKey (y (Sum.inl u₀)) (st.trees k)).2 }
            have hact_eq : activePathLen stNext = activePathLen st := by
              rw [activePathLen_eq_succ (st := stNext) rfl, activePathLen_eq_succ hpath]
            have hcur_eq : curL stNext = curL st := by
              rw [curL_eq_some (st := stNext) rfl, curL_eq_some hpath]
            have huL : usedL stNext = usedL st := by simp [usedL_eq, stNext]
            have huR : usedR stNext = usedR st := by simp [usedR_eq, stNext]
            refine ⟨?_, ?_, ?_⟩
            · exact
                { trees_valid := hinv.trees_valid
                  trees_spec := hinv.trees_spec
                  tree1_valid := hinv.tree1_valid
                  tree1_spec := hinv.tree1_spec
                  freeQueue_complete := hinv.freeQueue_complete
                  freeQueue_free := hinv.freeQueue_free
                  matched_mark_symm := hinv.matched_mark_symm
                  marked_free_right := by rw [huR]; exact hinv.marked_free_right
                  paths_valid := hinv.paths_valid
                  paths_nodup_left := hinv.paths_nodup_left
                  paths_nodup_right := hinv.paths_nodup_right
                  usedL_sub := by rw [huL]; exact hinv.usedL_sub
                  usedR_sub := by rw [huR]; exact hinv.usedR_sub
                  active_inv := by
                    have h := hinv.active_inv
                    rw [hpath] at h
                    simpa [stNext, huL, huR] using h
                  remIdx_sub := fun a k' hk' => by
                    dsimp only [stNext] at hk'
                    by_cases hau : a = u₀
                    · subst hau
                      rw [Function.update_self] at hk'
                      exact hinv.remIdx_sub a k' (by rw [hrem]; exact List.mem_cons_of_mem k hk')
                    · rw [Function.update_of_ne hau] at hk'
                      exact hinv.remIdx_sub a k' hk'
                  remIdx_exhausted := fun a k' ha hk' v' hv' heq => by
                    dsimp only [stNext] at hk' ⊢
                    by_cases hau : a = u₀
                    · subst hau
                      rw [Function.update_self] at hk'
                      by_cases hkk' : k' = k
                      · subst hkk'
                        by_contra hnotm
                        have hmem : cliqueKey inst z k' v' ∈ (st.trees k').elements := by
                          rw [hinv.trees_spec k']
                          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv', hnotm⟩)
                        exact hnone _ hmem (by simpa using heq)
                      · apply hinv.remIdx_exhausted a k' ha _ v' hv' heq
                        rw [hrem, List.mem_cons]
                        push Not
                        exact ⟨hkk', hk'⟩
                    · rw [Function.update_of_ne hau] at hk'
                      exact hinv.remIdx_exhausted a k' ha hk' v' hv' heq
                  e1Failed_exhausted := hinv.e1Failed_exhausted
                  dead_closed := fun a ha hnotU hnotC b hGb heqb =>
                    hinv.dead_closed a ha (by rwa [← huL]) (by rwa [← hcur_eq]) b hGb heqb }
            · rw [matchPotential_eq, matchPotential_eq, hact_eq]
              dsimp only [stNext]
              omega
            · rw [matchBudget_eq, matchBudget_eq, hact_eq]
              dsimp only [stNext]
              have hmul : matchTreeBound nS nT *
                  (∑ a : Fin nS, (Function.update st.remIdx u₀ ks a).length) +
                  matchTreeBound nS nT =
                  matchTreeBound nS nT * (∑ a : Fin nS, (st.remIdx a).length) := by
                rw [← hsum_rem]; ring
              nlinarith
    | inr v₀ =>
      simp only [matchStepWithMate, hpath] at hstep
      split_ifs at hstep with hE3 hfail
      · cases hstep
        exact markAndAdvanceWithMate_spec hfeas hmate hinv hpath hE3.1 (by simp)
          (by rw [BicliqueInstance.cost_inr_inl]; exact hE3.2) hH_pos
      · cases hstep
        have hu_closed : ∀ v, inst.graph (Sum.inr v₀, v) = true →
            y (Sum.inr v₀) + z v = inst.cost (Sum.inr v₀, v) + 1 → v ∈ st.markedB := by
          intro v hGv heqv
          cases v with
          | inl v₁ =>
            have hv1 : v₀ = v₁ := (inst.graph_inr_inl v₀ v₁).mp hGv
            subst hv1
            by_contra hnotm
            rw [BicliqueInstance.cost_inr_inl] at heqv
            exact hE3 ⟨hnotm, heqv⟩
          | inr u₁ =>
            rw [BicliqueInstance.cost_inr_inr] at heqv
            exact hinv.e1Failed_exhausted v₀ hfail u₁ (by omega)
        have hinv' := backtrack_inv hinv hpath hu_closed st.e1Failed hinv.e1Failed_exhausted
          (st.visits + 1)
        have hactlen : activePathLen { st with
            path := backtrackPath revEdges, visits := st.visits + 1 } + 1 =
            activePathLen st := activePathLen_backtrack hpath rfl
        refine ⟨hinv', ?_, ?_⟩
        · rw [matchPotential_eq, matchPotential_eq]; dsimp only; omega
        · rw [matchBudget_eq, matchBudget_eq]; dsimp only; omega
      · have hv₀_false : st.e1Failed v₀ = false := Bool.eq_false_iff.mpr hfail
        have hvis : (avlFindByKey (y (Sum.inr v₀)) st.tree1).2 ≤ matchTreeBound nS nT := by
          have h1 := avlFindByKey_visits_le (y (Sum.inr v₀)) hinv.tree1_valid
          have h2 : Nat.log 2 (st.tree1.elements.card + 1) ≤ Nat.log 2 (nS + nT + 1) :=
            Nat.log_mono_right (by have := card_tree1_le hinv; omega)
          rw [matchTreeBound_eq]
          omega
        cases hres : (avlFindByKey (y (Sum.inr v₀)) st.tree1).1 with
        | some m =>
          simp only [hres] at hstep
          have hmem_t : toLex (y (Sum.inr v₀), m) ∈ st.tree1.elements :=
            avlFindByKey_some hinv.tree1_valid.ordered hres
          rw [hinv.tree1_spec, Finset.mem_image] at hmem_t
          obtain ⟨u₀, hu₀_filt, hu₀_eq⟩ := hmem_t
          have hm_eq : m = u₀.val + 1 := by
            have h2 := congrArg (fun x => (ofLex x).2) hu₀_eq
            simpa using h2.symm
          have hm_lt : m - 1 < nS := by omega
          have hu₀_mk : (⟨m - 1, hm_lt⟩ : Fin nS) = u₀ := Fin.ext (by dsimp only; omega)
          simp only [hm_lt, ↓reduceDIte, hu₀_mk, Option.some.injEq] at hstep
          subst hstep
          have hu₀_unm : Sum.inr u₀ ∉ st.markedB := (Finset.mem_filter.mp hu₀_filt).2
          have hkey_eq : (inst.wE1 : ℤ) + 1 - z (Sum.inr u₀) = y (Sum.inr v₀) := by
            have h1 := congrArg (fun x => (ofLex x).1) hu₀_eq
            simpa using h1
          have helig : y (Sum.inr v₀) + z (Sum.inr u₀) =
              inst.cost (Sum.inr v₀, Sum.inr u₀) + 1 := by
            rw [BicliqueInstance.cost_inr_inr]
            omega
          exact markAndAdvanceWithMate_spec hfeas hmate hinv hpath hu₀_unm
            (inst.graph_inr_inr v₀ u₀) helig hvis
        | none =>
          simp only [hres, Option.some.injEq] at hstep
          subst hstep
          have hpos_t : ∀ x ∈ st.tree1.elements, 0 < (ofLex x).2 := by
            intro x hx
            rw [hinv.tree1_spec, Finset.mem_image] at hx
            obtain ⟨u', _, rfl⟩ := hx
            simp
          have hnone := avlFindByKey_none hinv.tree1_valid.ordered hpos_t hres
          have he1_v₀ : ∀ u' : Fin nS, (inst.wE1 : ℤ) + 1 - z (Sum.inr u') = y (Sum.inr v₀) →
              Sum.inr u' ∈ st.markedB := by
            intro u' heq
            by_contra hnotm
            have hmem : e1Key inst z u' ∈ st.tree1.elements := by
              rw [hinv.tree1_spec]
              exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u', hnotm⟩)
            exact hnone _ hmem (by simpa using heq)
          have hu_closed : ∀ v, inst.graph (Sum.inr v₀, v) = true →
              y (Sum.inr v₀) + z v = inst.cost (Sum.inr v₀, v) + 1 → v ∈ st.markedB := by
            intro v hGv heqv
            cases v with
            | inl v₁ =>
              have hv1 : v₀ = v₁ := (inst.graph_inr_inl v₀ v₁).mp hGv
              subst hv1
              by_contra hnotm
              rw [BicliqueInstance.cost_inr_inl] at heqv
              exact hE3 ⟨hnotm, heqv⟩
            | inr u₁ =>
              rw [BicliqueInstance.cost_inr_inr] at heqv
              exact he1_v₀ u₁ (by omega)
          have he1F' : ∀ v, Function.update st.e1Failed v₀ true v = true →
              ∀ u' : Fin nS, (inst.wE1 : ℤ) + 1 - z (Sum.inr u') = y (Sum.inr v) →
                Sum.inr u' ∈ st.markedB := by
            intro v hv
            by_cases hvv : v = v₀
            · subst hvv; exact he1_v₀
            · rw [Function.update_of_ne hvv] at hv
              exact hinv.e1Failed_exhausted v hv
          have hinv' := backtrack_inv hinv hpath hu_closed (Function.update st.e1Failed v₀ true)
            he1F' (st.visits + (avlFindByKey (y (Sum.inr v₀)) st.tree1).2)
          have hcard_e1 : (Finset.univ.filter fun v : Fin nT =>
                Function.update st.e1Failed v₀ true v = false).card + 1 =
              (Finset.univ.filter fun v : Fin nT => st.e1Failed v = false).card := by
            have hv₀_mem : v₀ ∈ Finset.univ.filter fun v : Fin nT => st.e1Failed v = false :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀_false⟩
            have heq : (Finset.univ.filter fun v : Fin nT =>
                  Function.update st.e1Failed v₀ true v = false) =
                (Finset.univ.filter fun v : Fin nT => st.e1Failed v = false).erase v₀ := by
              ext v
              by_cases hvv : v = v₀
              · subst hvv; simp
              · simp [hvv]
            rw [heq, Finset.card_erase_add_one hv₀_mem]
          have hactlen : activePathLen { st with
              e1Failed := Function.update st.e1Failed v₀ true
              path := backtrackPath revEdges
              visits := st.visits + (avlFindByKey (y (Sum.inr v₀)) st.tree1).2 } + 1 =
              activePathLen st := activePathLen_backtrack hpath rfl
          refine ⟨hinv', ?_, ?_⟩
          · rw [matchPotential_eq, matchPotential_eq]; dsimp only; omega
          · rw [matchBudget_eq, matchBudget_eq]
            dsimp only
            have hmul : matchTreeBound nS nT *
                (Finset.univ.filter fun v : Fin nT =>
                  Function.update st.e1Failed v₀ true v = false).card +
                matchTreeBound nS nT =
                matchTreeBound nS nT *
                  (Finset.univ.filter fun v : Fin nT => st.e1Failed v = false).card := by
              rw [← hcard_e1]; ring
            nlinarith

private theorem runMatchFuelWithMate_spec {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hfeas : IsOneFeasible inst.graph inst.cost y z M) (hmate : IsMateTable M mate) :
    ∀ (fuel : ℕ) (st : MatchState inst),
      MatchInv inst y z M st →
      matchPotential inst st ≤ fuel →
      let stF := runMatchFuelWithMate inst y z mate fuel st
      MatchInv inst y z M stF ∧
        matchStepWithMate inst y z mate stF = none ∧
        stF.visits + matchBudget inst stF ≤ st.visits + matchBudget inst st := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hpot
    cases hstep : matchStepWithMate inst y z mate st with
    | none => exact ⟨hinv, hstep, le_rfl⟩
    | some st' =>
      have ⟨_, hlt, _⟩ := matchStepWithMate_spec hfeas hmate hinv hstep
      omega
  | succ fuel ih =>
    intro st hinv hpot
    dsimp only [runMatchFuelWithMate]
    cases hstep : matchStepWithMate inst y z mate st with
    | none => exact ⟨hinv, hstep, le_rfl⟩
    | some st' =>
      have ⟨hinv', hlt, hbud⟩ := matchStepWithMate_spec hfeas hmate hinv hstep
      have ⟨hinvF, hdoneF, hbudF⟩ := ih st' hinv' (by omega)
      exact ⟨hinvF, hdoneF, hbudF.trans hbud⟩

/-- **Lemma `lem:match-correctness` (`main.tex:777-779`)**: `FIND_MAXIMAL_APS` using an `O(1)`
`MateTable` computes a valid, pairwise vertex-disjoint, maximal family of eligible `M`-augmenting
paths. -/
theorem findMaximalAPsWithMate_correct {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hfeas : IsOneFeasible inst.graph inst.cost y z M) (hmate : IsMateTable M mate) :
    IsMaximalDisjointEligibleAPs inst y z M (findMaximalAPsWithMate inst y z mate) := by
  let st₀ := MatchState.initWithMate inst z mate
  have ⟨hinvF, hdone, _⟩ := runMatchFuelWithMate_spec hfeas hmate (matchPotential inst st₀) st₀
    (matchInv_initWithMate inst y z hmate) le_rfl
  change IsMaximalDisjointEligibleAPs inst y z M
    (runMatchFuelWithMate inst y z mate (matchPotential inst st₀) st₀).paths
  set stF := runMatchFuelWithMate inst y z mate (matchPotential inst st₀) st₀
  have hpath_none : stF.path = none := by
    cases hp : stF.path with
    | none => rfl
    | some ur =>
      rcases ur with ⟨u | v, revEdges⟩
      · simp only [matchStepWithMate, hp] at hdone
        split_ifs at hdone
        cases hrem : stF.remIdx u with
        | nil => simp [hrem] at hdone
        | cons k ks =>
          simp only [hrem] at hdone
          cases hres : (avlFindByKey (y (Sum.inl u)) (stF.trees k)).1 with
          | none => simp [hres] at hdone
          | some m =>
            simp only [hres] at hdone
            split_ifs at hdone
      · simp only [matchStepWithMate, hp] at hdone
        split_ifs at hdone
        cases hres : (avlFindByKey (y (Sum.inr v)) stF.tree1).1 with
        | none => simp [hres] at hdone
        | some m =>
          simp only [hres] at hdone
          split_ifs at hdone
  have hfq_nil : stF.freeQueue = [] := by
    cases hfq : stF.freeQueue with
    | nil => rfl
    | cons r rs =>
      simp only [matchStepWithMate, hpath_none, hfq] at hdone
      split_ifs at hdone
  have hall_free_marked : ∀ u : LeftV nS nT, u ∉ matchedLeft M → u ∈ stF.markedR := by
    intro u hu
    by_contra hnotm
    have hmem := hinvF.freeQueue_complete u hu hnotm
    simp [hfq_nil] at hmem
  rw [isMaximalDisjointEligibleAPs_iff]
  refine ⟨hinvF.paths_valid, hinvF.paths_nodup_left, hinvF.paths_nodup_right, ?_⟩
  intro p hp
  rw [isEligibleAugmentingPath_iff] at hp
  by_contra hdisj
  push Not at hdisj
  have hdisjL : ∀ e ∈ p, e.1 ∉ usedL stF := fun e he hu =>
    hdisj.1 e.1 (List.mem_map.mpr ⟨e, he, rfl⟩) (List.mem_toFinset.mp (by rwa [← usedL_eq]))
  have hdisjR : ∀ e ∈ p, e.2 ∉ usedR stF := fun e he hv =>
    hdisj.2 e.2 (List.mem_map.mpr ⟨e, he, rfl⟩) (List.mem_toFinset.mp (by rwa [← usedR_eq]))
  have hcurF : curL stF = ∅ := curL_eq_empty hpath_none
  have hchain_marked : ∀ (l : List (LeftV nS nT × RightV nS nT)),
      l ≠ [] →
      (∀ e ∈ l, inst.graph e = true ∧ y e.1 + z e.2 = inst.cost e + 1) →
      (∀ e ∈ l, e.1 ∉ usedL stF) →
      l.IsChain (fun a b => (b.1, a.2) ∈ M) →
      (∀ e ∈ l.head?, e.1 ∈ stF.markedR) →
      ∀ e ∈ l.getLast?, e.2 ∈ stF.markedB := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons e₀ rest ih =>
      intro _ heligs hnotUs hch hhead e he_last
      have he₀_m : e₀.1 ∈ stF.markedR := hhead e₀ rfl
      have he₀_v : e₀.2 ∈ stF.markedB :=
        hinvF.dead_closed e₀.1 he₀_m (hnotUs e₀ List.mem_cons_self)
          (by rw [hcurF]; simp) e₀.2
          (heligs e₀ List.mem_cons_self).1 (heligs e₀ List.mem_cons_self).2
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at he_last
        subst he_last
        exact he₀_v
      | cons e₁ rest' =>
        rw [List.isChain_cons_cons] at hch
        have he₁_m : e₁.1 ∈ stF.markedR := (hinvF.matched_mark_symm e₁.1 e₀.2 hch.1).mpr he₀_v
        rw [List.getLast?_cons_cons] at he_last
        exact ih (by simp)
          (fun x hx => heligs x (List.mem_cons_of_mem _ hx))
          (fun x hx => hnotUs x (List.mem_cons_of_mem _ hx))
          hch.2
          (fun x hx => by
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
            subst hx; exact he₁_m)
          e he_last
  let eLast := p.getLast hp.1.ne_nil
  have heLast : p.getLast? = some eLast := List.getLast?_eq_some_getLast hp.1.ne_nil
  have heLast_marked : eLast.2 ∈ stF.markedB :=
    hchain_marked p hp.1.ne_nil (fun e he => ⟨hp.1.edge e he, hp.2 e he⟩) hdisjL hp.1.chain
      (fun e he => hall_free_marked e.1 (hp.1.head_free e he)) eLast heLast
  have heLast_free : eLast.2 ∉ matchedRight M := hp.1.last_free eLast heLast
  have heLast_used : eLast.2 ∈ usedR stF :=
    hinvF.marked_free_right eLast.2 heLast_marked heLast_free
  have heLast_mem : eLast ∈ p := List.mem_of_getLast? heLast
  exact hdisjR eLast heLast_mem heLast_used

/-- Standalone `M : Finset` convenience wrapper for `findMaximalAPsWithMate_correct` (builds
`MateTable.ofMatching M`; `gtScaling` executes `findMaximalAPsWithMate` directly). -/
theorem findMaximalAPs_correct {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (hfeas : IsOneFeasible inst.graph inst.cost y z M) :
    IsMaximalDisjointEligibleAPs inst y z M (findMaximalAPs inst y z M) :=
  findMaximalAPsWithMate_correct hfeas (isMateTable_ofMatching (isOneFeasible_iff.mp hfeas).1)

/-- **Lemma `lem:match-time` (`main.tex:786-788`)** for `findMaximalAPsVisitsWithMate`: total
balanced-BST visits and steps (with `O(1)` `MateTable` lookups) are at most
`5 * (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2)`. -/
theorem findMaximalAPsWithMate_time_bound {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hfeas : IsOneFeasible inst.graph inst.cost y z M) (hmate : IsMateTable M mate) :
    findMaximalAPsVisitsWithMate inst y z mate ≤
      5 * (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) := by
  let st₀ := MatchState.initWithMate inst z mate
  have ⟨_, _, hbud⟩ := runMatchFuelWithMate_spec hfeas hmate (matchPotential inst st₀) st₀
    (matchInv_initWithMate inst y z hmate) le_rfl
  have hbuild := (matchDS_build_space_and_time inst z).2
  have hrun_le : (findMaximalAPsStateWithMate inst y z mate).visits ≤ matchBudget inst st₀ := by
    have h0 : st₀.visits = 0 := MatchState.initWithMate_visits inst z mate
    change (runMatchFuelWithMate inst y z mate (matchPotential inst st₀) st₀).visits ≤ _
    omega
  have hbud₀ := matchBudget_initWithMate_le inst z mate
  unfold findMaximalAPsVisitsWithMate
  have hH_le : matchTreeBound nS nT ≤ 2 * Nat.log 2 (nS + nT + 1) + 2 := by
    rw [matchTreeBound_eq]; omega
  have h1 : matchTreeBound nS nT * (3 * (nS + nT) + inst.coverSize) ≤
      (2 * Nat.log 2 (nS + nT + 1) + 2) * (3 * (inst.coverSize + (nS + nT))) := by
    have hle1 : 3 * (nS + nT) + inst.coverSize ≤ 3 * (inst.coverSize + (nS + nT)) := by omega
    exact Nat.mul_le_mul hH_le hle1
  have h2 : 2 * (nS + nT) ≤ (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) := by
    have h2' : 2 ≤ 2 * Nat.log 2 (nS + nT + 1) + 2 := by omega
    calc 2 * (nS + nT) ≤ (inst.coverSize + (nS + nT)) * 2 := by omega
      _ ≤ (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) :=
        Nat.mul_le_mul_left _ h2'
  nlinarith

/-- Standalone `M : Finset` convenience wrapper for `findMaximalAPsWithMate_time_bound`. -/
theorem findMaximalAPs_time_bound {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (hfeas : IsOneFeasible inst.graph inst.cost y z M) :
    findMaximalAPsVisits inst y z M ≤
      6 * (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) := by
  have h := findMaximalAPsWithMate_time_bound hfeas
    (isMateTable_ofMatching (isOneFeasible_iff.mp hfeas).1)
  have hle : 5 * (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) ≤
      6 * (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  exact h.trans hle

end FindMaximalAPs

end Papers.arxiv_2109_07524
