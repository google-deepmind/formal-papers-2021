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

public import Papers.arxiv_2109_07524.MatchDSBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `MATCH` State, `AUGMENTING_PATH`, and Path Invariants (`arXiv:2109.07524`, Section 6.1)

Defines the full `MatchState` of `MATCH` during `FIND_MAXIMAL_APS`, the subroutine
`AUGMENTING_PATH(v)` (`markAndAdvance`) and backtracking (`backtrackPath`), proves **Claim**
(`main.tex:738-740`) and **Observation `obs:unmatched_only`** (`main.tex:734-736`), and proves
invariant, termination-potential, and amortized visit-budget preservation for `markAndAdvance`
and `backtrackPath`.
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.DataStructure

section MatchStateAndOps

variable {nS nT : ℕ}

/-- Full state of `MATCH` during `FIND_MAXIMAL_APS` (`main.tex:749-773`). -/
structure MatchState (inst : BicliqueInstance nS nT) where
  /-- Balanced search trees `T_k` for each bi-clique `k` in `inst.cliques`. -/
  trees : Fin inst.cliques.length → AVLTree MatchKey
  /-- Balanced search tree `T_1` for unmarked vertices in `B_1`. -/
  tree1 : AVLTree MatchKey
  /-- Remaining bi-clique indices `I(u)` for each `u ∈ R_0`. -/
  remIdx : Fin nS → List (Fin inst.cliques.length)
  /-- `E_1`-failed flag for each `v ∈ R_1`. -/
  e1Failed : Fin nT → Bool
  /-- Marked left vertices `Π ∩ R`. -/
  markedR : Finset (LeftV nS nT)
  /-- Marked right vertices `Π ∩ B`. -/
  markedB : Finset (RightV nS nT)
  /-- Remaining candidate free left vertices `R ∩ F` for starting new paths. -/
  freeQueue : List (LeftV nS nT)
  /-- Active DFS path `P`: `none` if empty, or `some (r_τ, revEdges)` where `r_τ ∈ R` is the
  current tip and `revEdges = [(r_{τ-1}, b_{τ-1}), …, (r_1, b_1)]`. -/
  path : Option (LeftV nS nT × List (LeftV nS nT × RightV nS nT))
  /-- Maximal augmenting paths `𝒜` found so far. -/
  paths : List (List (LeftV nS nT × RightV nS nT))
  /-- Exact accumulated balanced-BST node visits + step counter. -/
  visits : ℕ

/-- Initial `MATCH` state constructed from `(inst, z, mate)` using `O(1)` `mate.getL`
(`main.tex:749, 758`). -/
def MatchState.initWithMate (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (mate : MateTable nS nT) : MatchState inst where
  trees k := (buildCliqueTree inst z k).1
  tree1 := (buildE1Tree inst z).1
  remIdx u := initIdxR inst u
  e1Failed _ := false
  markedR := ∅
  markedB := ∅
  freeQueue := (allLeftV nS nT).filter fun u => (mate.getL u).isNone
  path := none
  paths := []
  visits := 0

@[simp]
theorem MatchState.initWithMate_visits (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (mate : MateTable nS nT) : (MatchState.initWithMate inst z mate).visits = 0 := by rfl

/-- Initial `MATCH` state constructed from `(inst, z, M)` (`main.tex:749, 758`). -/
def MatchState.init (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT)) : MatchState inst :=
  MatchState.initWithMate inst z (MateTable.ofMatching M)

@[simp]
theorem MatchState.init_visits (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT)) : (MatchState.init inst z M).visits = 0 := by rfl

/-- Subroutine `AUGMENTING_PATH(v)` (`main.tex:732`) using an `O(1)` `MateTable`: marks `v`
(deleting it from `T_1` or all `T_k` with `k ∈ I(v)`), and either emits the completed augmenting
path (if `v` is free) or extends `P` to the matched partner `w ∈ R` of `v` (marking `w`). -/
def markAndAdvanceWithMate (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (mate : MateTable nS nT)
    (st : MatchState inst) (u : LeftV nS nT) (revEdges : List (LeftV nS nT × RightV nS nT))
    (v : RightV nS nT) (extraVisits : ℕ) : MatchState inst :=
  let trees' := match v with
    | Sum.inl v₀ => (eraseFromCliques inst z v₀ (initIdxB inst v₀) st.trees).1
    | Sum.inr _ => st.trees
  let tree1' := match v with
    | Sum.inl _ => st.tree1
    | Sum.inr u₀ => AVLTree.erase (e1Key inst z u₀) st.tree1
  let erVisits := match v with
    | Sum.inl v₀ => (eraseFromCliques inst z v₀ (initIdxB inst v₀) st.trees).2
    | Sum.inr u₀ => AVLTree.eraseVisits (e1Key inst z u₀) st.tree1 + 1
  let markedB' := insert v st.markedB
  match mate.getR v with
  | none =>
    { st with
      trees := trees'
      tree1 := tree1'
      markedB := markedB'
      path := none
      paths := ((u, v) :: revEdges).reverse :: st.paths
      visits := st.visits + extraVisits + erVisits }
  | some w =>
    { st with
      trees := trees'
      tree1 := tree1'
      markedR := insert w st.markedR
      markedB := markedB'
      path := some (w, (u, v) :: revEdges)
      visits := st.visits + extraVisits + erVisits }

/-- Subroutine `AUGMENTING_PATH(v)` (`main.tex:732`) parameterized by `M : Finset`. -/
def markAndAdvance (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT))
    (st : MatchState inst) (u : LeftV nS nT) (revEdges : List (LeftV nS nT × RightV nS nT))
    (v : RightV nS nT) (extraVisits : ℕ) : MatchState inst :=
  markAndAdvanceWithMate inst z (MateTable.ofMatching M) st u revEdges v extraVisits

/-- Backtrack the tip `r_τ` off the active DFS path `P` (`main.tex:729, 767, 771`). -/
def backtrackPath (revEdges : List (LeftV nS nT × RightV nS nT)) :
    Option (LeftV nS nT × List (LeftV nS nT × RightV nS nT)) :=
  match revEdges with
  | [] => none
  | (rPrev, _) :: rest => some (rPrev, rest)

/-- Active path length `|P|`: `0` if empty, `revEdges.length + 1` if nonempty. -/
def activePathLen {inst : BicliqueInstance nS nT} (st : MatchState inst) : ℕ :=
  match st.path with
  | none => 0
  | some (_, revEdges) => revEdges.length + 1

theorem activePathLen_eq_zero {inst : BicliqueInstance nS nT} {st : MatchState inst}
    (h : st.path = none) : activePathLen st = 0 := by
  simp [activePathLen, h]

theorem activePathLen_eq_succ {inst : BicliqueInstance nS nT} {st : MatchState inst}
    {u : LeftV nS nT} {revEdges : List (LeftV nS nT × RightV nS nT)}
    (h : st.path = some (u, revEdges)) : activePathLen st = revEdges.length + 1 := by
  simp [activePathLen, h]

theorem activePathLen_backtrack {inst : BicliqueInstance nS nT} {st st' : MatchState inst}
    {u : LeftV nS nT} {revEdges : List (LeftV nS nT × RightV nS nT)}
    (h1 : st.path = some (u, revEdges)) (h2 : st'.path = backtrackPath revEdges) :
    activePathLen st' + 1 = activePathLen st := by
  simp only [activePathLen, h1, h2]
  cases revEdges <;> simp [backtrackPath]

/-- Strictly decreasing termination potential of `matchStep`. -/
def matchPotential (inst : BicliqueInstance nS nT) (st : MatchState inst) : ℕ :=
  st.freeQueue.length +
    2 * (Finset.univ \ st.markedR).card +
    3 * (Finset.univ \ st.markedB).card +
    (∑ u : Fin nS, (st.remIdx u).length) +
    (Finset.univ.filter fun v : Fin nT => st.e1Failed v = false).card +
    activePathLen st

theorem matchPotential_eq (inst : BicliqueInstance nS nT) (st : MatchState inst) :
    matchPotential inst st =
      st.freeQueue.length +
        2 * (Finset.univ \ st.markedR).card +
        3 * (Finset.univ \ st.markedB).card +
        (∑ u : Fin nS, (st.remIdx u).length) +
        (Finset.univ.filter fun v : Fin nT => st.e1Failed v = false).card +
        activePathLen st := by rfl

/-- Left vertices appearing in the already-emitted augmenting paths `st.paths`. -/
def usedL {inst : BicliqueInstance nS nT} (st : MatchState inst) : Finset (LeftV nS nT) :=
  (st.paths.flatten.map Prod.fst).toFinset

/-- Right vertices appearing in the already-emitted augmenting paths `st.paths`. -/
def usedR {inst : BicliqueInstance nS nT} (st : MatchState inst) : Finset (RightV nS nT) :=
  (st.paths.flatten.map Prod.snd).toFinset

theorem usedL_eq {inst : BicliqueInstance nS nT} (st : MatchState inst) :
    usedL st = (st.paths.flatten.map Prod.fst).toFinset := by rfl

theorem usedR_eq {inst : BicliqueInstance nS nT} (st : MatchState inst) :
    usedR st = (st.paths.flatten.map Prod.snd).toFinset := by rfl

/-- Left vertices currently on the active DFS path `st.path`. -/
def curL {inst : BicliqueInstance nS nT} (st : MatchState inst) : Finset (LeftV nS nT) :=
  match st.path with
  | none => ∅
  | some (u, revEdges) => insert u (revEdges.map Prod.fst).toFinset

theorem curL_eq_empty {inst : BicliqueInstance nS nT} {st : MatchState inst}
    (h : st.path = none) : curL st = ∅ := by
  simp [curL, h]

theorem curL_eq_some {inst : BicliqueInstance nS nT} {st : MatchState inst}
    {u : LeftV nS nT} {revEdges : List (LeftV nS nT × RightV nS nT)}
    (h : st.path = some (u, revEdges)) :
    curL st = insert u (revEdges.map Prod.fst).toFinset := by
  simp [curL, h]

/-- Height upper bound `H = 2 ⌊log₂(nS + nT + 1)⌋ + 1` valid for every `T_k` and `T_1`. -/
def matchTreeBound (nS nT : ℕ) : ℕ :=
  2 * Nat.log 2 (nS + nT + 1) + 1

theorem matchTreeBound_eq (nS nT : ℕ) :
    matchTreeBound nS nT = 2 * Nat.log 2 (nS + nT + 1) + 1 := by
  rfl

/-- Remaining amortized visit budget of `st` (used to prove `lem:match-time`). -/
def matchBudget (inst : BicliqueInstance nS nT) (st : MatchState inst) : ℕ :=
  let H := matchTreeBound nS nT
  st.freeQueue.length +
    (Finset.univ \ st.markedR).card +
    activePathLen st +
    H * (2 * (Finset.univ \ st.markedB).card +
      (∑ u : Fin nS, (st.remIdx u).length) +
      (∑ v ∈ (Finset.univ.filter fun v : Fin nT => Sum.inl v ∉ st.markedB),
        (initIdxB inst v).length) +
      (Finset.univ.filter fun v : Fin nT => st.e1Failed v = false).card)

theorem matchBudget_eq (inst : BicliqueInstance nS nT) (st : MatchState inst) :
    matchBudget inst st =
      st.freeQueue.length +
        (Finset.univ \ st.markedR).card +
        activePathLen st +
        matchTreeBound nS nT * (2 * (Finset.univ \ st.markedB).card +
          (∑ u : Fin nS, (st.remIdx u).length) +
          (∑ v ∈ (Finset.univ.filter fun v : Fin nT => Sum.inl v ∉ st.markedB),
            (initIdxB inst v).length) +
          (Finset.univ.filter fun v : Fin nT => st.e1Failed v = false).card) := by rfl

theorem matchBudget_initWithMate_le (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (mate : MateTable nS nT) :
    matchBudget inst (MatchState.initWithMate inst z mate) ≤
      2 * (nS + nT) + matchTreeBound nS nT * (3 * (nS + nT) + inst.coverSize) := by
  rw [matchBudget_eq]
  have hact : activePathLen (MatchState.initWithMate inst z mate) = 0 := activePathLen_eq_zero rfl
  have hfq : (MatchState.initWithMate inst z mate).freeQueue.length ≤ nS + nT :=
    (List.length_filter_le _ _).trans (by rw [length_allLeftV])
  have hcardR : (Finset.univ \ (MatchState.initWithMate inst z mate).markedR).card = nS + nT := by
    simp [MatchState.initWithMate]
  have hcardB : (Finset.univ \ (MatchState.initWithMate inst z mate).markedB).card = nS + nT := by
    simp [MatchState.initWithMate, add_comm]
  have hfiltB :
      (Finset.univ.filter fun v : Fin nT =>
        Sum.inl v ∉ (MatchState.initWithMate inst z mate).markedB) = Finset.univ := by
    ext v; simp [MatchState.initWithMate]
  have hfiltE1 :
      (Finset.univ.filter fun v : Fin nT =>
        (MatchState.initWithMate inst z mate).e1Failed v = false).card = nT := by
    simp [MatchState.initWithMate]
  have hrem : ∑ u : Fin nS, ((MatchState.initWithMate inst z mate).remIdx u).length =
      ∑ u : Fin nS, (initIdxR inst u).length := rfl
  rw [hact, hcardR, hcardB, hfiltB, hfiltE1, hrem]
  have hidx := sum_initIdx_eq_coverSize inst
  have hmul : matchTreeBound nS nT *
      (2 * (nS + nT) + (∑ u : Fin nS, (initIdxR inst u).length) +
        (∑ v : Fin nT, (initIdxB inst v).length) + nT) ≤
      matchTreeBound nS nT * (3 * (nS + nT) + inst.coverSize) := by
    apply Nat.mul_le_mul_left
    omega
  omega

theorem matchBudget_init_le (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT)) :
    matchBudget inst (MatchState.init inst z M) ≤
      2 * (nS + nT) + matchTreeBound nS nT * (3 * (nS + nT) + inst.coverSize) :=
  matchBudget_initWithMate_le inst z (MateTable.ofMatching M)

end MatchStateAndOps

section PathAndStateInvariants

variable {nS nT : ℕ}

/-- Path invariant on the active DFS stack `P = some (u, revEdges)` (**Claim**, `main.tex:738`). -/
structure ActivePathInv (inst : BicliqueInstance nS nT)
    (y : LeftV nS nT → ℤ) (z : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT))
    (markedR : Finset (LeftV nS nT)) (markedB : Finset (RightV nS nT))
    (uL : Finset (LeftV nS nT)) (uR : Finset (RightV nS nT))
    (u : LeftV nS nT) (revEdges : List (LeftV nS nT × RightV nS nT)) : Prop where
  tip_marked : u ∈ markedR
  tip_not_used : u ∉ uL
  tip_not_in_rev : u ∉ revEdges.map Prod.fst
  rev_left_marked : ∀ e ∈ revEdges, e.1 ∈ markedR
  rev_right_marked : ∀ e ∈ revEdges, e.2 ∈ markedB
  rev_left_not_used : ∀ e ∈ revEdges, e.1 ∉ uL
  rev_right_not_used : ∀ e ∈ revEdges, e.2 ∉ uR
  rev_nodup_left : (revEdges.map Prod.fst).Nodup
  rev_nodup_right : (revEdges.map Prod.snd).Nodup
  rev_edges_eligible : ∀ e ∈ revEdges, inst.graph e = true ∧ y e.1 + z e.2 = inst.cost e + 1
  rev_chain : revEdges.IsChain fun a b => (a.1, b.2) ∈ M
  tip_or_matched :
    match revEdges with
    | [] => u ∉ matchedLeft M
    | (_, vPrev) :: _ => (u, vPrev) ∈ M
  root_free : ∀ h : revEdges ≠ [], (revEdges.getLast h).1 ∉ matchedLeft M

/-- **Claim (`main.tex:738-740`)**: whenever the active DFS path `P` is extended from its tip `u`:
1. `u` lies in `R = LeftV nS nT`;
2. if `u` is not the first vertex of `P` (`revEdges ≠ []`), then the last edge `(vPrev, u)` on `P`
   is a matched edge `(u, vPrev) ∈ M`, whereas if `revEdges = []` then `u` is free. -/
theorem augmentingPath_path_invariant {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    {markedR uL : Finset (LeftV nS nT)} {markedB uR : Finset (RightV nS nT)}
    {u : LeftV nS nT} {revEdges : List (LeftV nS nT × RightV nS nT)}
    (hact : ActivePathInv inst y z M markedR markedB uL uR u revEdges) :
    (revEdges = [] → u ∉ matchedLeft M) ∧
    (∀ rPrev vPrev rest, revEdges = (rPrev, vPrev) :: rest → (u, vPrev) ∈ M) := by
  refine ⟨fun hnil => ?_, fun rPrev vPrev rest hcons => ?_⟩
  · have h := hact.tip_or_matched
    simpa [hnil] using h
  · have h := hact.tip_or_matched
    simpa [hcons] using h

/-- **Observation `obs:unmatched_only` (`main.tex:734-736`)**: when extending the active path `P`
from its tip `u` to any unmarked `v ∈ B`, the edge `(u, v)` is necessarily unmatched, and under
1-feasibility it suffices to probe unmatched eligible edges (`y u + z v = c(u, v) + 1`). -/
theorem extend_probes_unmatched_only {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (hfeas : IsOneFeasible inst.graph inst.cost y z M)
    {markedR uL : Finset (LeftV nS nT)} {markedB uR : Finset (RightV nS nT)}
    {u : LeftV nS nT} {revEdges : List (LeftV nS nT × RightV nS nT)}
    (hact : ActivePathInv inst y z M markedR markedB uL uR u revEdges)
    {v : RightV nS nT} (hv_unmarked : v ∉ markedB) :
    (u, v) ∉ M ∧
      (IsEligible inst.graph inst.cost y z M (u, v) ↔
        inst.graph (u, v) = true ∧ y u + z v = inst.cost (u, v) + 1) := by
  have hM := (isOneFeasible_iff.mp hfeas).1
  have hnotM : (u, v) ∉ M := by
    intro huv
    cases hrev : revEdges with
    | nil =>
      have hfree := (augmentingPath_path_invariant hact).1 hrev
      exact hfree (mem_matchedLeft.mpr ⟨v, huv⟩)
    | cons e rest =>
      have hm := (augmentingPath_path_invariant hact).2 e.1 e.2 rest hrev
      have heq : v = e.2 := hM.2.1 u v e.2 huv hm
      subst heq
      exact hv_unmarked (hact.rev_right_marked e (by simp [hrev]))
  refine ⟨hnotM, ?_⟩
  simpa [hnotM] using (eligible_unmatched_iff hfeas (e := (u, v))).symm

/-- Complete inductive invariant of `MatchState` preserved by every `matchStep`. -/
structure MatchInv (inst : BicliqueInstance nS nT)
    (y : LeftV nS nT → ℤ) (z : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT))
    (st : MatchState inst) : Prop where
  trees_valid : ∀ k, (st.trees k).Valid
  trees_spec : ∀ k : Fin inst.cliques.length,
    (st.trees k).elements =
      ((inst.cliques.get k).Q.filter fun v => Sum.inl v ∉ st.markedB).image
        (cliqueKey inst z k)
  tree1_valid : st.tree1.Valid
  tree1_spec :
    st.tree1.elements =
      ((Finset.univ : Finset (Fin nS)).filter fun u => Sum.inr u ∉ st.markedB).image
        (e1Key inst z)
  freeQueue_complete : ∀ u, u ∉ matchedLeft M → u ∉ st.markedR → u ∈ st.freeQueue
  freeQueue_free : ∀ u ∈ st.freeQueue, u ∉ matchedLeft M
  matched_mark_symm : ∀ u v, (u, v) ∈ M → (u ∈ st.markedR ↔ v ∈ st.markedB)
  marked_free_right : ∀ v ∈ st.markedB, v ∉ matchedRight M → v ∈ usedR st
  paths_valid : ∀ p ∈ st.paths, IsEligibleAugmentingPath inst y z M p
  paths_nodup_left : (st.paths.flatten.map Prod.fst).Nodup
  paths_nodup_right : (st.paths.flatten.map Prod.snd).Nodup
  usedL_sub : usedL st ⊆ st.markedR
  usedR_sub : usedR st ⊆ st.markedB
  active_inv : match st.path with
    | none => True
    | some (u, revEdges) =>
      ActivePathInv inst y z M st.markedR st.markedB (usedL st) (usedR st) u revEdges
  remIdx_sub : ∀ (u : Fin nS) (k : Fin inst.cliques.length),
    k ∈ st.remIdx u → u ∈ (inst.cliques.get k).P
  remIdx_exhausted : ∀ (u : Fin nS) (k : Fin inst.cliques.length),
    u ∈ (inst.cliques.get k).P → k ∉ st.remIdx u →
    ∀ v ∈ (inst.cliques.get k).Q,
      ((inst.cliques.get k).weight : ℤ) + 1 - z (Sum.inl v) = y (Sum.inl u) →
      Sum.inl v ∈ st.markedB
  e1Failed_exhausted : ∀ v : Fin nT, st.e1Failed v = true →
    ∀ u : Fin nS, (inst.wE1 : ℤ) + 1 - z (Sum.inr u) = y (Sum.inr v) →
      Sum.inr u ∈ st.markedB
  dead_closed : ∀ u ∈ st.markedR, u ∉ usedL st → u ∉ curL st →
    ∀ v, inst.graph (u, v) = true → y u + z v = inst.cost (u, v) + 1 →
      v ∈ st.markedB

theorem matchInv_initWithMate (inst : BicliqueInstance nS nT)
    (y : LeftV nS nT → ℤ) (z : RightV nS nT → ℤ)
    {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hmate : IsMateTable M mate) :
    MatchInv inst y z M (MatchState.initWithMate inst z mate) where
  trees_valid := valid_buildCliqueTree inst z
  trees_spec k := by
    simp only [MatchState.initWithMate, elements_buildCliqueTree, Finset.notMem_empty,
      not_false_eq_true, Finset.filter_true]
  tree1_valid := valid_buildE1Tree inst z
  tree1_spec := by
    simp only [MatchState.initWithMate, elements_buildE1Tree, Finset.notMem_empty,
      not_false_eq_true, Finset.filter_true]
  freeQueue_complete u hu _ := by
    simp only [MatchState.initWithMate, List.mem_filter]
    exact ⟨mem_allLeftV u, (hmate.isNone_getL_iff u).mpr hu⟩
  freeQueue_free u hu := by
    simp only [MatchState.initWithMate, List.mem_filter] at hu
    exact (hmate.isNone_getL_iff u).mp hu.2
  matched_mark_symm _ _ _ := by simp [MatchState.initWithMate]
  marked_free_right _ hv := by simp [MatchState.initWithMate] at hv
  paths_valid _ hp := by simp [MatchState.initWithMate] at hp
  paths_nodup_left := by simp [MatchState.initWithMate]
  paths_nodup_right := by simp [MatchState.initWithMate]
  usedL_sub := by simp [usedL, MatchState.initWithMate]
  usedR_sub := by simp [usedR, MatchState.initWithMate]
  active_inv := trivial
  remIdx_sub u k hk := mem_initIdxR.mp hk
  remIdx_exhausted u k hu hk := absurd (mem_initIdxR.mpr hu) hk
  e1Failed_exhausted _ hv := by simp [MatchState.initWithMate] at hv
  dead_closed _ hu := by simp [MatchState.initWithMate] at hu

theorem matchInv_init (inst : BicliqueInstance nS nT)
    (y : LeftV nS nT → ℤ) (z : RightV nS nT → ℤ)
    {M : Finset (LeftV nS nT × RightV nS nT)} (hM : IsMatching inst.graph M) :
    MatchInv inst y z M (MatchState.init inst z M) :=
  matchInv_initWithMate inst y z (isMateTable_ofMatching hM)

theorem card_trees_le {inst : BicliqueInstance nS nT} {y : LeftV nS nT → ℤ}
    {z : RightV nS nT → ℤ} {M : Finset (LeftV nS nT × RightV nS nT)}
    {st : MatchState inst} (hinv : MatchInv inst y z M st) (k : Fin inst.cliques.length) :
    (st.trees k).elements.card ≤ nT := by
  rw [hinv.trees_spec k]
  calc (((inst.cliques.get k).Q.filter _).image _).card
      ≤ ((inst.cliques.get k).Q.filter _).card := Finset.card_image_le
    _ ≤ (inst.cliques.get k).Q.card := Finset.card_filter_le _ _
    _ ≤ nT := by simpa using Finset.card_le_univ (inst.cliques.get k).Q

theorem card_tree1_le {inst : BicliqueInstance nS nT} {y : LeftV nS nT → ℤ}
    {z : RightV nS nT → ℤ} {M : Finset (LeftV nS nT × RightV nS nT)}
    {st : MatchState inst} (hinv : MatchInv inst y z M st) :
    st.tree1.elements.card ≤ nS := by
  rw [hinv.tree1_spec]
  calc (((Finset.univ : Finset (Fin nS)).filter _).image _).card
      ≤ ((Finset.univ : Finset (Fin nS)).filter _).card := Finset.card_image_le
    _ ≤ nS := by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin nS)) _

private theorem isAugmentingPath_of_active {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    {markedR uL : Finset (LeftV nS nT)} {markedB uR : Finset (RightV nS nT)}
    {u : LeftV nS nT} {revEdges : List (LeftV nS nT × RightV nS nT)}
    (hact : ActivePathInv inst y z M markedR markedB uL uR u revEdges)
    {v : RightV nS nT} (hv_unmarked : v ∉ markedB) (hv_free : v ∉ matchedRight M)
    (hG : inst.graph (u, v) = true) (helig : y u + z v = inst.cost (u, v) + 1) :
    IsEligibleAugmentingPath inst y z M ((u, v) :: revEdges).reverse := by
  have hv_not_rev : v ∉ revEdges.map Prod.snd := fun h => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact hv_unmarked (hact.rev_right_marked e he)
  rw [isEligibleAugmentingPath_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · intro e he
    rw [List.mem_reverse, List.mem_cons] at he
    rcases he with rfl | he'
    · exact hG
    · exact (hact.rev_edges_eligible e he').1
  · rw [List.map_reverse, List.nodup_reverse, List.map_cons, List.nodup_cons]
    exact ⟨hact.tip_not_in_rev, hact.rev_nodup_left⟩
  · rw [List.map_reverse, List.nodup_reverse, List.map_cons, List.nodup_cons]
    exact ⟨hv_not_rev, hact.rev_nodup_right⟩
  · intro e he
    rw [List.head?_reverse] at he
    cases hrev : revEdges with
    | nil =>
      simp only [hrev, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at he
      subst he
      exact (augmentingPath_path_invariant hact).1 hrev
    | cons e₀ rest =>
      have hne : revEdges ≠ [] := by simp [hrev]
      rw [hrev] at he
      have hlast : (((u, v) :: e₀ :: rest).getLast?) = some ((e₀ :: rest).getLast (by simp)) := by
        rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (by simp)]
      rw [hlast] at he
      simp only [Option.mem_def, Option.some.injEq] at he
      subst he
      simpa [hrev] using hact.root_free hne
  · intro e he
    rw [List.getLast?_reverse] at he
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
    subst he
    exact hv_free
  · rw [List.isChain_reverse]
    cases hrev : revEdges with
    | nil => simp
    | cons e₀ rest =>
      rw [List.isChain_cons_cons]
      refine ⟨(augmentingPath_path_invariant hact).2 e₀.1 e₀.2 rest hrev, ?_⟩
      simpa [hrev] using hact.rev_chain
  · intro e he
    rw [List.mem_reverse, List.mem_cons] at he
    rcases he with rfl | he'
    · exact helig
    · exact (hact.rev_edges_eligible e he').2

/-- Unified invariant, potential, and budget preservation theorem for `markAndAdvanceWithMate`
(`AUGMENTING_PATH(v)`). -/
theorem markAndAdvanceWithMate_spec {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hfeas : IsOneFeasible inst.graph inst.cost y z M)
    (hmate : IsMateTable M mate)
    {st : MatchState inst} (hinv : MatchInv inst y z M st)
    {u : LeftV nS nT} {revEdges : List (LeftV nS nT × RightV nS nT)}
    (hpath : st.path = some (u, revEdges))
    {v : RightV nS nT} (hv_unmarked : v ∉ st.markedB)
    (hG : inst.graph (u, v) = true) (helig : y u + z v = inst.cost (u, v) + 1)
    {extraVisits : ℕ} (hextra : extraVisits ≤ matchTreeBound nS nT) :
    let st' := markAndAdvanceWithMate inst z mate st u revEdges v extraVisits
    MatchInv inst y z M st' ∧
      matchPotential inst st' < matchPotential inst st ∧
      st'.visits + matchBudget inst st' ≤ st.visits + matchBudget inst st := by
  intro st'
  have hM := (isOneFeasible_iff.mp hfeas).1
  have hact : ActivePathInv inst y z M st.markedR st.markedB (usedL st) (usedR st) u revEdges := by
    have := hinv.active_inv
    rwa [hpath] at this
  have hlogT : Nat.log 2 (nT + 1) ≤ Nat.log 2 (nS + nT + 1) := Nat.log_mono_right (by omega)
  have hlogS : Nat.log 2 (nS + 1) ≤ Nat.log 2 (nS + nT + 1) := Nat.log_mono_right (by omega)
  let trees' := match v with
    | Sum.inl v₀ => (eraseFromCliques inst z v₀ (initIdxB inst v₀) st.trees).1
    | Sum.inr _ => st.trees
  let tree1' := match v with
    | Sum.inl _ => st.tree1
    | Sum.inr u₀ => AVLTree.erase (e1Key inst z u₀) st.tree1
  let erVisits := match v with
    | Sum.inl v₀ => (eraseFromCliques inst z v₀ (initIdxB inst v₀) st.trees).2
    | Sum.inr u₀ => AVLTree.eraseVisits (e1Key inst z u₀) st.tree1 + 1
  have htrees'_valid : ∀ k, (trees' k).Valid := by
    cases v with
    | inl v₀ => exact valid_eraseFromCliques inst z v₀ _ hinv.trees_valid
    | inr _ => exact hinv.trees_valid
  have htrees'_spec : ∀ k : Fin inst.cliques.length,
      (trees' k).elements =
        ((inst.cliques.get k).Q.filter fun v' => Sum.inl v' ∉ insert v st.markedB).image
          (cliqueKey inst z k) := by
    intro k
    cases v with
    | inl v₀ =>
      dsimp only [trees']
      rw [elements_eraseFromCliques inst z v₀ _ hinv.trees_valid k, hinv.trees_spec k]
      simp only [mem_initIdxB]
      ext x
      by_cases hv₀ : v₀ ∈ (inst.cliques.get k).Q
      · simp only [hv₀, ↓reduceIte, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
          Finset.mem_insert, Sum.inl.injEq, not_or]
        constructor
        · rintro ⟨hne, v', ⟨hv'Q, hv'm⟩, rfl⟩
          exact ⟨v', ⟨hv'Q, fun heq => hne (by rw [heq]), hv'm⟩, rfl⟩
        · rintro ⟨v', ⟨hv'Q, hne, hv'm⟩, rfl⟩
          exact ⟨fun heq => hne (cliqueKey_inj inst z k heq), v', ⟨hv'Q, hv'm⟩, rfl⟩
      · simp only [hv₀, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
          Sum.inl.injEq, not_or]
        constructor
        · rintro ⟨v', ⟨hv'Q, hv'm⟩, rfl⟩
          exact ⟨v', ⟨hv'Q, fun heq => hv₀ (heq ▸ hv'Q), hv'm⟩, rfl⟩
        · rintro ⟨v', ⟨hv'Q, _, hv'm⟩, rfl⟩
          exact ⟨v', ⟨hv'Q, hv'm⟩, rfl⟩
    | inr u₀ =>
      dsimp only [trees']
      rw [hinv.trees_spec k]
      ext x
      simp
  have htree1'_valid : tree1'.Valid := by
    cases v with
    | inl _ => exact hinv.tree1_valid
    | inr u₀ => exact AVLTree.valid_erase hinv.tree1_valid _
  have htree1'_spec : tree1'.elements =
      ((Finset.univ : Finset (Fin nS)).filter fun u' => Sum.inr u' ∉ insert v st.markedB).image
        (e1Key inst z) := by
    cases v with
    | inl v₀ =>
      dsimp only [tree1']
      rw [hinv.tree1_spec]
      ext x
      simp
    | inr u₀ =>
      dsimp only [tree1']
      rw [AVLTree.elements_erase hinv.tree1_valid.ordered, hinv.tree1_spec]
      ext x
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Sum.inr.injEq, not_or]
      constructor
      · rintro ⟨hne, u', hu'm, rfl⟩
        exact ⟨u', ⟨fun heq => hne (by rw [heq]), hu'm⟩, rfl⟩
      · rintro ⟨u', ⟨hne, hu'm⟩, rfl⟩
        exact ⟨fun heq => hne (e1Key_inj inst z heq), u', hu'm, rfl⟩
  have hcardB : (Finset.univ \ insert v st.markedB).card + 1 = (Finset.univ \ st.markedB).card := by
    have hvmem : v ∈ Finset.univ \ st.markedB :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_unmarked⟩
    have heq : Finset.univ \ insert v st.markedB = (Finset.univ \ st.markedB).erase v := by
      ext x; simp
    rw [heq, Finset.card_erase_add_one hvmem]
  have her_budget : erVisits +
      matchTreeBound nS nT *
        (∑ v' ∈ (Finset.univ.filter fun v' : Fin nT => Sum.inl v' ∉ insert v st.markedB),
          (initIdxB inst v').length) ≤
      matchTreeBound nS nT +
      matchTreeBound nS nT *
        (∑ v' ∈ (Finset.univ.filter fun v' : Fin nT => Sum.inl v' ∉ st.markedB),
          (initIdxB inst v').length) := by
    cases v with
    | inl v₀ =>
      have hv₀_mem : v₀ ∈ Finset.univ.filter fun v' : Fin nT => Sum.inl v' ∉ st.markedB :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv_unmarked⟩
      have hfilt :
          (Finset.univ.filter fun v' : Fin nT => Sum.inl v' ∉ insert (Sum.inl v₀) st.markedB) =
            (Finset.univ.filter fun v' : Fin nT => Sum.inl v' ∉ st.markedB).erase v₀ := by
        ext v'; simp
      have hsum := Finset.add_sum_erase
        (Finset.univ.filter fun v' : Fin nT => Sum.inl v' ∉ st.markedB)
        (fun v' => (initIdxB inst v').length) hv₀_mem
      have her : erVisits ≤ (initIdxB inst v₀).length * matchTreeBound nS nT := by
        dsimp only [erVisits, matchTreeBound]
        exact (visits_eraseFromCliques_le inst z v₀ _ hinv.trees_valid (card_trees_le hinv)).trans
          (Nat.mul_le_mul_left _ (by omega))
      rw [hfilt]
      have hmul : matchTreeBound nS nT * (initIdxB inst v₀).length +
          matchTreeBound nS nT *
            ∑ x ∈ (Finset.univ.filter fun v' : Fin nT => Sum.inl v' ∉ st.markedB).erase v₀,
              (initIdxB inst x).length =
          matchTreeBound nS nT *
            ∑ x ∈ Finset.univ.filter fun v' : Fin nT => Sum.inl v' ∉ st.markedB,
              (initIdxB inst x).length := by
        rw [← Nat.mul_add, hsum]
      nlinarith
    | inr u₀ =>
      have hfilt :
          (Finset.univ.filter fun v' : Fin nT => Sum.inl v' ∉ insert (Sum.inr u₀) st.markedB) =
            (Finset.univ.filter fun v' : Fin nT => Sum.inl v' ∉ st.markedB) := by
        ext v'; simp
      have her : erVisits ≤ matchTreeBound nS nT := by
        dsimp only [erVisits, matchTreeBound]
        have h1 := AVLTree.eraseVisits_le_cachedHeight hinv.tree1_valid.heightConsistent
          (e1Key inst z u₀)
        have h2 := hinv.tree1_valid.cachedHeight_le_two_mul_log
        have h3 : Nat.log 2 (st.tree1.elements.card + 1) ≤ Nat.log 2 (nS + nT + 1) :=
          Nat.log_mono_right (by have := card_tree1_le hinv; omega)
        omega
      rw [hfilt]
      omega
  cases hmp : mate.getR v with
  | none =>
    have hv_free : v ∉ matchedRight M := hmate.none_not_mem hmp
    have hst' : st' = { st with
        trees := trees'
        tree1 := tree1'
        markedB := insert v st.markedB
        path := none
        paths := ((u, v) :: revEdges).reverse :: st.paths
        visits := st.visits + extraVisits + erVisits } := by
      simp [st', markAndAdvanceWithMate, hmp, trees', tree1', erVisits]
    have hap : IsEligibleAugmentingPath inst y z M ((u, v) :: revEdges).reverse :=
      isAugmentingPath_of_active hact hv_unmarked hv_free hG helig
    have hnodupL : ((((u, v) :: revEdges).reverse :: st.paths).flatten.map Prod.fst).Nodup := by
      simp only [List.flatten_cons, List.map_append, List.nodup_append, List.map_reverse,
        List.nodup_reverse, List.map_cons, List.nodup_cons]
      refine ⟨⟨hact.tip_not_in_rev, hact.rev_nodup_left⟩, hinv.paths_nodup_left, ?_⟩
      intro x hx y' hy' hxy
      subst hxy
      rw [List.mem_reverse, List.mem_cons] at hx
      have hy'' : x ∈ usedL st := List.mem_toFinset.mpr hy'
      rcases hx with rfl | hxrev
      · exact hact.tip_not_used hy''
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxrev
        exact hact.rev_left_not_used e he hy''
    have hnodupR : ((((u, v) :: revEdges).reverse :: st.paths).flatten.map Prod.snd).Nodup := by
      have hv_not_rev : v ∉ revEdges.map Prod.snd := fun h => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact hv_unmarked (hact.rev_right_marked e he)
      simp only [List.flatten_cons, List.map_append, List.nodup_append, List.map_reverse,
        List.nodup_reverse, List.map_cons, List.nodup_cons]
      refine ⟨⟨hv_not_rev, hact.rev_nodup_right⟩, hinv.paths_nodup_right, ?_⟩
      intro x hx y' hy' hxy
      subst hxy
      rw [List.mem_reverse, List.mem_cons] at hx
      have hy'' : x ∈ usedR st := List.mem_toFinset.mpr hy'
      rcases hx with rfl | hxrev
      · exact hv_unmarked (hinv.usedR_sub hy'')
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxrev
        exact hact.rev_right_not_used e he hy''
    have hinv' : MatchInv inst y z M st' := by
      rw [hst']
      refine
        { trees_valid := htrees'_valid
          trees_spec := htrees'_spec
          tree1_valid := htree1'_valid
          tree1_spec := htree1'_spec
          freeQueue_complete := hinv.freeQueue_complete
          freeQueue_free := hinv.freeQueue_free
          matched_mark_symm := fun a b hab => by
            have hne : b ≠ v := fun h => hv_free (mem_matchedRight.mpr ⟨a, h ▸ hab⟩)
            simp [hne, hinv.matched_mark_symm a b hab]
          marked_free_right := fun b hb hbf => by
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · simp [usedR]
            · have hu := hinv.marked_free_right b hb' hbf
              simp only [usedR, List.flatten_cons, List.map_append, List.toFinset_append,
                Finset.mem_union]
              exact Or.inr hu
          paths_valid := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hap
            · exact hinv.paths_valid p hp'
          paths_nodup_left := hnodupL
          paths_nodup_right := hnodupR
          usedL_sub := fun a ha => by
            simp only [usedL, List.flatten_cons, List.map_append, List.toFinset_append,
              Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_reverse,
              List.mem_cons] at ha
            rcases ha with ⟨e, rfl | he', rfl⟩ | ha'
            · exact hact.tip_marked
            · exact hact.rev_left_marked e he'
            · exact hinv.usedL_sub (List.mem_toFinset.mpr (List.mem_map.mpr ha'))
          usedR_sub := fun b hb => by
            simp only [usedR, List.flatten_cons, List.map_append, List.toFinset_append,
              Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_reverse,
              List.mem_cons] at hb
            rcases hb with ⟨e, rfl | he', rfl⟩ | hb'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hact.rev_right_marked e he')
            · exact Finset.mem_insert_of_mem
                (hinv.usedR_sub (List.mem_toFinset.mpr (List.mem_map.mpr hb')))
          active_inv := trivial
          remIdx_sub := hinv.remIdx_sub
          remIdx_exhausted := fun a k ha hk b hb heq =>
            Finset.mem_insert_of_mem (hinv.remIdx_exhausted a k ha hk b hb heq)
          e1Failed_exhausted := fun a ha b heq =>
            Finset.mem_insert_of_mem (hinv.e1Failed_exhausted a ha b heq)
          dead_closed := fun a ha hnotU _ b hGb heqb => by
            have hnotU0 : a ∉ usedL st := fun hu => by
              apply hnotU
              simp only [usedL, List.flatten_cons, List.map_append, List.toFinset_append,
                Finset.mem_union]
              exact Or.inr hu
            have hnotC0 : a ∉ curL st := by
              rw [curL, hpath]
              intro hc
              apply hnotU
              simp only [Finset.mem_insert, List.mem_toFinset] at hc
              simp only [usedL, List.flatten_cons, List.map_append, List.toFinset_append,
                Finset.mem_union, List.mem_toFinset, List.map_reverse, List.mem_reverse,
                List.map_cons, List.mem_cons]
              exact Or.inl hc
            exact Finset.mem_insert_of_mem (hinv.dead_closed a ha hnotU0 hnotC0 b hGb heqb) }
    refine ⟨hinv', ?_, ?_⟩
    · rw [hst']
      dsimp only [matchPotential, activePathLen]
      rw [hpath]
      dsimp only
      omega
    · rw [hst']
      dsimp only [matchBudget, activePathLen]
      rw [hpath]
      dsimp only
      have hH : 2 * matchTreeBound nS nT * (Finset.univ \ insert v st.markedB).card +
          2 * matchTreeBound nS nT =
          2 * matchTreeBound nS nT * (Finset.univ \ st.markedB).card := by
        rw [← hcardB]; ring
      nlinarith
  | some w =>
    have hwv : (w, v) ∈ M := hmate.some_mem hmp
    have hw_unmarked : w ∉ st.markedR := by
      intro hwm
      exact hv_unmarked ((hinv.matched_mark_symm w v hwv).mp hwm)
    have hst' : st' = { st with
        trees := trees'
        tree1 := tree1'
        markedR := insert w st.markedR
        markedB := insert v st.markedB
        path := some (w, (u, v) :: revEdges)
        visits := st.visits + extraVisits + erVisits } := by
      simp [st', markAndAdvanceWithMate, hmp, trees', tree1', erVisits]
    have hcardR : (Finset.univ \ insert w st.markedR).card + 1 =
        (Finset.univ \ st.markedR).card := by
      have hwmem : w ∈ Finset.univ \ st.markedR :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_unmarked⟩
      have heq : Finset.univ \ insert w st.markedR = (Finset.univ \ st.markedR).erase w := by
        ext x; simp
      rw [heq, Finset.card_erase_add_one hwmem]
    have hact' : ActivePathInv inst y z M (insert w st.markedR) (insert v st.markedB)
        (usedL st) (usedR st) w ((u, v) :: revEdges) := by
      have hv_not_rev : v ∉ revEdges.map Prod.snd := fun h => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact hv_unmarked (hact.rev_right_marked e he)
      refine
        { tip_marked := Finset.mem_insert_self _ _
          tip_not_used := fun hu => hw_unmarked (hinv.usedL_sub hu)
          tip_not_in_rev := fun h => by
            rw [List.map_cons, List.mem_cons] at h
            rcases h with rfl | h'
            · exact hw_unmarked hact.tip_marked
            · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h'
              exact hw_unmarked (hact.rev_left_marked e he)
          rev_left_marked := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact Finset.mem_insert_of_mem hact.tip_marked
            · exact Finset.mem_insert_of_mem (hact.rev_left_marked e he')
          rev_right_marked := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hact.rev_right_marked e he')
          rev_left_not_used := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact hact.tip_not_used
            · exact hact.rev_left_not_used e he'
          rev_right_not_used := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact fun hu => hv_unmarked (hinv.usedR_sub hu)
            · exact hact.rev_right_not_used e he'
          rev_nodup_left := by
            rw [List.map_cons, List.nodup_cons]
            exact ⟨hact.tip_not_in_rev, hact.rev_nodup_left⟩
          rev_nodup_right := by
            rw [List.map_cons, List.nodup_cons]
            exact ⟨hv_not_rev, hact.rev_nodup_right⟩
          rev_edges_eligible := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨hG, helig⟩
            · exact hact.rev_edges_eligible e he'
          rev_chain := by
            cases hrev : revEdges with
            | nil => simp
            | cons e₀ rest =>
              rw [List.isChain_cons_cons]
              refine ⟨(augmentingPath_path_invariant hact).2 e₀.1 e₀.2 rest hrev, ?_⟩
              simpa [hrev] using hact.rev_chain
          tip_or_matched := hwv
          root_free := fun hne_cons => by
            by_cases hnil : revEdges = []
            · subst hnil
              simpa using (augmentingPath_path_invariant hact).1 rfl
            · have hlast : ((u, v) :: revEdges).getLast hne_cons = revEdges.getLast hnil :=
                List.getLast_cons hnil
              rw [hlast]
              exact hact.root_free hnil }
    have hinv' : MatchInv inst y z M st' := by
      rw [hst']
      refine
        { trees_valid := htrees'_valid
          trees_spec := htrees'_spec
          tree1_valid := htree1'_valid
          tree1_spec := htree1'_spec
          freeQueue_complete := fun a haf ham =>
            hinv.freeQueue_complete a haf (fun h => ham (Finset.mem_insert_of_mem h))
          freeQueue_free := hinv.freeQueue_free
          matched_mark_symm := fun a b hab => by
            simp only [Finset.mem_insert]
            constructor
            · rintro (rfl | ha)
              · exact Or.inl (hM.2.1 a b v hab hwv)
              · exact Or.inr ((hinv.matched_mark_symm a b hab).mp ha)
            · rintro (rfl | hb)
              · exact Or.inl (hM.2.2 a w b hab hwv)
              · exact Or.inr ((hinv.matched_mark_symm a b hab).mpr hb)
          marked_free_right := fun b hb hbf => by
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact absurd (mem_matchedRight.mpr ⟨w, hwv⟩) hbf
            · exact hinv.marked_free_right b hb' hbf
          paths_valid := hinv.paths_valid
          paths_nodup_left := hinv.paths_nodup_left
          paths_nodup_right := hinv.paths_nodup_right
          usedL_sub := fun a ha => Finset.mem_insert_of_mem (hinv.usedL_sub ha)
          usedR_sub := fun b hb => Finset.mem_insert_of_mem (hinv.usedR_sub hb)
          active_inv := hact'
          remIdx_sub := hinv.remIdx_sub
          remIdx_exhausted := fun a k ha hk b hb heq =>
            Finset.mem_insert_of_mem (hinv.remIdx_exhausted a k ha hk b hb heq)
          e1Failed_exhausted := fun a ha b heq =>
            Finset.mem_insert_of_mem (hinv.e1Failed_exhausted a ha b heq)
          dead_closed := fun a ha hnotU hnotC b hGb heqb => by
            have hne : a ≠ w := by
              rintro rfl
              exact hnotC (by simp [curL])
            have ha' : a ∈ st.markedR := (Finset.mem_insert.mp ha).resolve_left hne
            have hnotC0 : a ∉ curL st := by
              intro hc
              apply hnotC
              rw [curL, hpath] at hc
              simp only [curL, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hc ⊢
              exact Or.inr hc
            exact Finset.mem_insert_of_mem (hinv.dead_closed a ha' hnotU hnotC0 b hGb heqb) }
    refine ⟨hinv', ?_, ?_⟩
    · rw [hst']
      dsimp only [matchPotential, activePathLen]
      rw [hpath]
      dsimp only [List.length_cons]
      omega
    · rw [hst']
      dsimp only [matchBudget, activePathLen]
      rw [hpath]
      dsimp only [List.length_cons]
      have hH : 2 * matchTreeBound nS nT * (Finset.univ \ insert v st.markedB).card +
          2 * matchTreeBound nS nT =
          2 * matchTreeBound nS nT * (Finset.univ \ st.markedB).card := by
        rw [← hcardB]; ring
      nlinarith

/-- Compatibility wrapper for `markAndAdvance` using `MateTable.ofMatching M`. -/
theorem markAndAdvance_spec {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (hfeas : IsOneFeasible inst.graph inst.cost y z M)
    {st : MatchState inst} (hinv : MatchInv inst y z M st)
    {u : LeftV nS nT} {revEdges : List (LeftV nS nT × RightV nS nT)}
    (hpath : st.path = some (u, revEdges))
    {v : RightV nS nT} (hv_unmarked : v ∉ st.markedB)
    (hG : inst.graph (u, v) = true) (helig : y u + z v = inst.cost (u, v) + 1)
    {extraVisits : ℕ} (hextra : extraVisits ≤ matchTreeBound nS nT) :
    let st' := markAndAdvance inst z M st u revEdges v extraVisits
    MatchInv inst y z M st' ∧
      matchPotential inst st' < matchPotential inst st ∧
      st'.visits + matchBudget inst st' ≤ st.visits + matchBudget inst st :=
  markAndAdvanceWithMate_spec hfeas (isMateTable_ofMatching (isOneFeasible_iff.mp hfeas).1)
    hinv hpath hv_unmarked hG helig hextra

/-- Backtracking helper theorem: popping `u` from `st.path` when all eligible unmatched neighbors
of `u` are already marked preserves `MatchInv`. -/
theorem backtrack_inv {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    {st : MatchState inst} (hinv : MatchInv inst y z M st)
    {u : LeftV nS nT} {revEdges : List (LeftV nS nT × RightV nS nT)}
    (hpath : st.path = some (u, revEdges))
    (hu_closed : ∀ v, inst.graph (u, v) = true → y u + z v = inst.cost (u, v) + 1 →
      v ∈ st.markedB)
    (e1F' : Fin nT → Bool) (he1F' : ∀ v, e1F' v = true →
      ∀ u' : Fin nS, (inst.wE1 : ℤ) + 1 - z (Sum.inr u') = y (Sum.inr v) →
        Sum.inr u' ∈ st.markedB)
    (visits' : ℕ) :
    MatchInv inst y z M { st with
      e1Failed := e1F'
      path := backtrackPath revEdges
      visits := visits' } := by
  have hact : ActivePathInv inst y z M st.markedR st.markedB (usedL st) (usedR st) u revEdges := by
    have := hinv.active_inv
    rwa [hpath] at this
  have hact_back : match backtrackPath revEdges with
      | none => True
      | some (rPrev, rest) =>
        ActivePathInv inst y z M st.markedR st.markedB (usedL st) (usedR st) rPrev rest := by
    cases hrev : revEdges with
    | nil => trivial
    | cons e₀ rest =>
      dsimp only [backtrackPath]
      have he₀_mem : e₀ ∈ revEdges := by simp [hrev]
      have hndL : (e₀.1 :: rest.map Prod.fst).Nodup := by
        simpa [hrev] using hact.rev_nodup_left
      have hndR : (e₀.2 :: rest.map Prod.snd).Nodup := by
        simpa [hrev] using hact.rev_nodup_right
      have hch : (e₀ :: rest).IsChain fun a b => (a.1, b.2) ∈ M := by
        simpa [hrev] using hact.rev_chain
      refine
        { tip_marked := hact.rev_left_marked e₀ he₀_mem
          tip_not_used := hact.rev_left_not_used e₀ he₀_mem
          tip_not_in_rev := (List.nodup_cons.mp hndL).1
          rev_left_marked := fun e he => hact.rev_left_marked e (by simp [hrev, he])
          rev_right_marked := fun e he => hact.rev_right_marked e (by simp [hrev, he])
          rev_left_not_used := fun e he => hact.rev_left_not_used e (by simp [hrev, he])
          rev_right_not_used := fun e he => hact.rev_right_not_used e (by simp [hrev, he])
          rev_nodup_left := (List.nodup_cons.mp hndL).2
          rev_nodup_right := (List.nodup_cons.mp hndR).2
          rev_edges_eligible := fun e he => hact.rev_edges_eligible e (by simp [hrev, he])
          rev_chain := List.IsChain.tail hch
          tip_or_matched := by
            cases hrest : rest with
            | nil =>
              have hne : revEdges ≠ [] := by simp [hrev]
              have hrf := hact.root_free hne
              simpa [hrev, hrest] using hrf
            | cons e₁ rest' =>
              rw [hrest, List.isChain_cons_cons] at hch
              exact hch.1
          root_free := fun hne_rest => by
            have hne : revEdges ≠ [] := by simp [hrev]
            have hrf := hact.root_free hne
            have hlast : (e₀ :: rest).getLast (by simp) = rest.getLast hne_rest :=
              List.getLast_cons hne_rest
            simpa [hrev, hlast] using hrf }
  refine
    { trees_valid := hinv.trees_valid
      trees_spec := hinv.trees_spec
      tree1_valid := hinv.tree1_valid
      tree1_spec := hinv.tree1_spec
      freeQueue_complete := hinv.freeQueue_complete
      freeQueue_free := hinv.freeQueue_free
      matched_mark_symm := hinv.matched_mark_symm
      marked_free_right := hinv.marked_free_right
      paths_valid := hinv.paths_valid
      paths_nodup_left := hinv.paths_nodup_left
      paths_nodup_right := hinv.paths_nodup_right
      usedL_sub := hinv.usedL_sub
      usedR_sub := hinv.usedR_sub
      active_inv := hact_back
      remIdx_sub := hinv.remIdx_sub
      remIdx_exhausted := hinv.remIdx_exhausted
      e1Failed_exhausted := he1F'
      dead_closed := fun a ha hnotU hnotC b hGb heqb => by
        by_cases hau : a = u
        · subst hau
          exact hu_closed b hGb heqb
        · have hnotC0 : a ∉ curL st := by
            rw [curL, hpath]
            intro hc
            rcases Finset.mem_insert.mp hc with rfl | hrev_mem
            · exact hau rfl
            · apply hnotC
              cases hrev : revEdges with
              | nil => simp [hrev] at hrev_mem
              | cons e₀ rest =>
                simp only [curL, backtrackPath, List.mem_toFinset, Finset.mem_insert]
                simpa [hrev, List.mem_toFinset] using hrev_mem
          exact hinv.dead_closed a ha hnotU hnotC0 b hGb heqb }

end PathAndStateInvariants

end Papers.arxiv_2109_07524
