/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Subramanyam, Taner Cokyasar,
   Jeffrey Larson, Monique Stinson, "Joint Routing of Conventional and Range-Extended Electric
   Vehicles in a Large Metropolitan Network", arXiv:2112.12769v2,
   https://arxiv.org/abs/2112.12769, DOI: https://doi.org/10.1016/j.trc.2022.103830. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12769.TabuMoves

/-!
# REEVRP Construction Heuristic and Perturbation Mechanism

Formalization of Section 5.1 (sequential RCL greedy construction heuristic) and Section 5.3
(average-cost-per-load and route-proximity perturbation mechanism) from Subramanyam, Cokyasar,
Larson, and Stinson, *Joint Routing of Conventional and Range-Extended Electric Vehicles in a Large
Metropolitan Network* (`arXiv:2112.12769v2`, `content.tex`).

## Main declarations

- **Section 5.1 Construction Heuristic (`content.tex:588-600`)**: `defaultRcl`,
  `insertCustomerRoute`, `appendEmptyRoute`, `updateRouteAt`,
  `fleetCount`, `emptySchedule`, `feasibleInsertionScore`,
  `fallbackInsertionScore`, `customerList`, `IsPartialSchedule`,
  `insertUnroutedCustomers`, `constructGreedySched`,
  `constructGreedySched_isSemiFeasible`,
  `constructGreedySched_isReevrpSolution_of_zero_violation`,
  `constructGreedySched_isReevrpSolution_of_singletons`.
- **Section 5.3 Perturbation Mechanism (`content.tex:618-627`)**: `defaultPerturbFactor`,
  `avgCostPerLoad`, `avgCostPerLoad_pos_den`, `avgCostPerLoad_nonneg`,
  `routeMaxDist`, `dist_le_routeMaxDist`, `perturbThreshold`,
  `perturbSched`, `perturbSched_isSemiFeasible`.

## Source correspondence

- `content.tex`:
  - Section 5.1 (`\label{sec:construction_heuristic}`, lines 588–600);
  - Section 5.3 (lines 618–627).
-/

@[expose] public section

namespace Papers.arxiv_2112_12769

/-! ### Section 5.1: Sequential RCL construction heuristic -/

section ConstructionHeuristic

variable {n : ℕ}

/-- Default restricted candidate list cardinality `rcl = 3` (`content.tex:598`). -/
def defaultRcl : ℕ := 3
/-- Definitional unfolding of `defaultRcl`. -/
lemma defaultRcl_def : defaultRcl = 3 := rfl

/-- Inserts customer `c` into the interior of `r` at `min pos (pathInterior r).length`. -/
def insertCustomerRoute (r : List (Fin (n + 2))) (pos : ℕ) (c : Fin (n + 2)) :
    List (Fin (n + 2)) :=
  mkDepotRoute n ((pathInterior r).insertIdx (min pos (pathInterior r).length) c)

/-- Definitional unfolding of `insertCustomerRoute`. -/
lemma insertCustomerRoute_def (r : List (Fin (n + 2))) (pos : ℕ) (c : Fin (n + 2)) :
    insertCustomerRoute r pos c =
      mkDepotRoute n ((pathInterior r).insertIdx (min pos (pathInterior r).length) c) := rfl

/-- Interior of `insertCustomerRoute r pos c` equals inserting `c` into `pathInterior r`. -/
@[simp, grind =] theorem pathInterior_insertCustomerRoute (r : List (Fin (n + 2))) (pos : ℕ)
    (c : Fin (n + 2)) :
    pathInterior (insertCustomerRoute r pos c) =
      (pathInterior r).insertIdx (min pos (pathInterior r).length) c := by
  rw [insertCustomerRoute_def, pathInterior_mkDepotRoute]

/-- Inserting `c` into `r` yields an interior permuting `c :: pathInterior r`. -/
theorem perm_pathInterior_insertCustomerRoute (r : List (Fin (n + 2))) (pos : ℕ)
    (c : Fin (n + 2)) :
    (pathInterior (insertCustomerRoute r pos c)).Perm (c :: pathInterior r) := by
  rw [pathInterior_insertCustomerRoute]
  exact List.perm_insertIdx c (pathInterior r) (Nat.min_le_right _ _)

/-- Appends a single-customer route `[0, c, n + 1]` of vehicle type `k` to schedule `s`. -/
def appendEmptyRoute (s : ReevrpSchedule n) (k : VehicleType) (c : Fin (n + 2)) :
    ReevrpSchedule n where
  fleetSize := s.fleetSize + 1
  routes f := if h : f.1 < s.fleetSize then s.routes ⟨f.1, h⟩ else mkDepotRoute n [c]
  fleetType f := if h : f.1 < s.fleetSize then s.fleetType ⟨f.1, h⟩ else k

/-- Definitional unfolding of `appendEmptyRoute`. -/
lemma appendEmptyRoute_def (s : ReevrpSchedule n) (k : VehicleType) (c : Fin (n + 2)) :
    appendEmptyRoute s k c =
      ⟨s.fleetSize + 1,
        fun f ↦ if h : f.1 < s.fleetSize then s.routes ⟨f.1, h⟩ else mkDepotRoute n [c],
        fun f ↦ if h : f.1 < s.fleetSize then s.fleetType ⟨f.1, h⟩ else k⟩ := rfl

/-- Replaces route `f₀` of `s` with `insertCustomerRoute (s.routes f₀) pos c`. -/
def updateRouteAt (s : ReevrpSchedule n) (f₀ : Fin s.fleetSize) (pos : ℕ) (c : Fin (n + 2)) :
    ReevrpSchedule n where
  fleetSize := s.fleetSize
  routes f := if f = f₀ then insertCustomerRoute (s.routes f₀) pos c else s.routes f
  fleetType := s.fleetType

/-- Definitional unfolding of `updateRouteAt`. -/
lemma updateRouteAt_def (s : ReevrpSchedule n) (f₀ : Fin s.fleetSize) (pos : ℕ)
    (c : Fin (n + 2)) :
    updateRouteAt s f₀ pos c =
      ⟨s.fleetSize,
        fun f ↦ if f = f₀ then insertCustomerRoute (s.routes f₀) pos c else s.routes f,
        s.fleetType⟩ := rfl

/-- Number of routes in `s` assigned to primary vehicle type `k`. -/
def fleetCount (s : ReevrpSchedule n) (k : VehicleType) : ℕ :=
  (Finset.univ.filter fun f : Fin s.fleetSize ↦ s.fleetType f = k).card

/-- Definitional unfolding of `fleetCount`. -/
lemma fleetCount_def (s : ReevrpSchedule n) (k : VehicleType) :
    fleetCount s k = (Finset.univ.filter fun f : Fin s.fleetSize ↦ s.fleetType f = k).card := rfl

private lemma fleetCount_add_fleetCount (s : ReevrpSchedule n) :
    fleetCount s .hybrid + fleetCount s .conventional = s.fleetSize := by
  rw [fleetCount_def, fleetCount_def, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  calc (∑ f : Fin s.fleetSize,
        ((if s.fleetType f = .hybrid then 1 else 0) +
          if s.fleetType f = .conventional then 1 else 0))
      = ∑ _f : Fin s.fleetSize, 1 := Finset.sum_congr rfl fun f _ ↦ by
          cases s.fleetType f <;> decide
    _ = s.fleetSize := by simp

/-- Empty initial schedule with zero routes. -/
def emptySchedule (n : ℕ) : ReevrpSchedule n := ⟨0, Fin.elim0, Fin.elim0⟩
/-- Definitional unfolding of `emptySchedule`. -/
lemma emptySchedule_def (n : ℕ) : emptySchedule n = ⟨0, Fin.elim0, Fin.elim0⟩ := rfl

/-- Greedy feasible insertion score (`content.tex:596`): weighted sum of insertion cost, residual
capacity `Q - η_{r'}`, and residual duration `T - τ_{r'}`. -/
def feasibleInsertionScore (N : ReevrpNetwork n) (wCost wCap wDur : ℝ)
    (r r' : List (Fin (n + 2))) (k : VehicleType) : ℝ :=
  wCost * (pathCost N r' k - pathCost N r k) +
    wCap * (N.capacity - pathDemand N r') + wDur * (N.maxWorkTime - pathDuration N r')

/-- Definitional unfolding of `feasibleInsertionScore`. -/
lemma feasibleInsertionScore_def (N : ReevrpNetwork n) (wCost wCap wDur : ℝ)
    (r r' : List (Fin (n + 2))) (k : VehicleType) :
    feasibleInsertionScore N wCost wCap wDur r r' k =
      wCost * (pathCost N r' k - pathCost N r k) +
        wCap * (N.capacity - pathDemand N r') + wDur * (N.maxWorkTime - pathDuration N r') := rfl

/-- Fallback penalized insertion score (`content.tex:599`): weighted sum of insertion cost,
capacity violation, and duration violation. -/
def fallbackInsertionScore (N : ReevrpNetwork n) (wCost wCap wDur : ℝ)
    (r r' : List (Fin (n + 2))) (k : VehicleType) : ℝ :=
  wCost * (pathCost N r' k - pathCost N r k) +
    wCap * capViolation N r' + wDur * durViolation N r'

/-- Definitional unfolding of `fallbackInsertionScore`. -/
lemma fallbackInsertionScore_def (N : ReevrpNetwork n) (wCost wCap wDur : ℝ)
    (r r' : List (Fin (n + 2))) (k : VehicleType) :
    fallbackInsertionScore N wCost wCap wDur r r' k =
      wCost * (pathCost N r' k - pathCost N r k) +
        wCap * capViolation N r' + wDur * durViolation N r' := rfl

/-- Canonical duplicate-free list of customer nodes `{1, ..., n}` in `Fin (n + 2)`. -/
def customerList (n : ℕ) : List (Fin (n + 2)) :=
  (List.finRange (n + 2)).filter (· ∈ customerNodes n)

/-- Definitional unfolding of `customerList`. -/
lemma customerList_def (n : ℕ) :
    customerList n = (List.finRange (n + 2)).filter (· ∈ customerNodes n) := rfl

private lemma customerList_nodup (n : ℕ) : (customerList n).Nodup :=
  (List.nodup_finRange (n + 2)).filter _

private lemma mem_customerList_iff {n : ℕ} {c : Fin (n + 2)} :
    c ∈ customerList n ↔ c ∈ customerNodes n := by simp [customerList_def]

private lemma customerList_length (n : ℕ) : (customerList n).length = n := by
  rw [← List.toFinset_card_of_nodup (customerList_nodup n)]
  have heq : (customerList n).toFinset = customerNodes n := by
    ext x; simp [mem_customerList_iff]
  rw [heq, card_customerNodes]

/-- Partial-schedule invariant maintained during sequential insertion: every route is a
duplicate-free depot path, `routed ⊆ customerNodes n` is partitioned with visit count `1`, and
vehicle counts obey `N.fleetAvail`. -/
def IsPartialSchedule (N : ReevrpNetwork n) (s : ReevrpSchedule n)
    (routed : Finset (Fin (n + 2))) : Prop :=
  (∀ f : Fin s.fleetSize, N.IsDepotPath (s.routes f) ∧ (s.routes f).Nodup) ∧
    routed ⊆ customerNodes n ∧
    (∀ i ∈ customerNodes n,
      (∑ f : Fin s.fleetSize, nodeVisits i (s.routes f)) = if i ∈ routed then 1 else 0) ∧
    (∀ k : VehicleType, fleetCount s k ≤ N.fleetAvail k)

/-- Definitional unfolding of `IsPartialSchedule`. -/
lemma isPartialSchedule_def (N : ReevrpNetwork n) (s : ReevrpSchedule n)
    (routed : Finset (Fin (n + 2))) :
    IsPartialSchedule N s routed =
      ((∀ f : Fin s.fleetSize, N.IsDepotPath (s.routes f) ∧ (s.routes f).Nodup) ∧
        routed ⊆ customerNodes n ∧
        (∀ i ∈ customerNodes n,
          (∑ f : Fin s.fleetSize, nodeVisits i (s.routes f)) = if i ∈ routed then 1 else 0) ∧
        (∀ k : VehicleType, fleetCount s k ≤ N.fleetAvail k)) := rfl

private lemma isPartialSchedule_customerNodes_iff {N : ReevrpNetwork n} {s : ReevrpSchedule n} :
    IsPartialSchedule N s (customerNodes n) ↔ N.IsSemiFeasible s := by
  simp only [isPartialSchedule_def, ReevrpNetwork.isSemiFeasible_iff, fleetCount_def,
    Finset.Subset.rfl, true_and]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall₂_congr fun i hi ↦ by simp [hi]

private lemma isPartialSchedule_empty (N : ReevrpNetwork n) :
    IsPartialSchedule N (emptySchedule n) ∅ :=
  ⟨fun f ↦ f.elim0, Finset.empty_subset _, fun _ _ ↦ by simp [emptySchedule_def],
    fun _ ↦ by simp [fleetCount_def, emptySchedule_def]⟩

private lemma fleetCount_appendEmptyRoute (s : ReevrpSchedule n) (k k₀ : VehicleType)
    (c : Fin (n + 2)) :
    fleetCount (appendEmptyRoute s k c) k₀ = fleetCount s k₀ + if k = k₀ then 1 else 0 := by
  rw [fleetCount_def, fleetCount_def, Finset.card_filter, Finset.card_filter]
  change (∑ f : Fin (s.fleetSize + 1),
      if (appendEmptyRoute s k c).fleetType f = k₀ then 1 else 0) =
    (∑ f : Fin s.fleetSize, if s.fleetType f = k₀ then 1 else 0) + if k = k₀ then 1 else 0
  rw [Fin.sum_univ_castSucc]
  have hpref : (∑ f : Fin s.fleetSize,
      if (appendEmptyRoute s k c).fleetType f.castSucc = k₀ then 1 else 0) =
      ∑ f : Fin s.fleetSize, if s.fleetType f = k₀ then 1 else 0 :=
    Finset.sum_congr rfl fun f _ ↦ by simp [appendEmptyRoute_def, f.isLt]
  have hlast : (if (appendEmptyRoute s k c).fleetType (Fin.last s.fleetSize) = k₀ then 1 else 0) =
      if k = k₀ then 1 else 0 := by simp [appendEmptyRoute_def]
  rw [hpref, hlast]

private lemma isPartialSchedule_appendEmptyRoute {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n}
    {routed : Finset (Fin (n + 2))} (hs : IsPartialSchedule N s routed)
    {k : VehicleType} (havail : fleetCount s k < N.fleetAvail k)
    {c : Fin (n + 2)} (hc : c ∈ customerNodes n) (hnot : c ∉ routed) :
    IsPartialSchedule N (appendEmptyRoute s k c) (insert c routed) := by
  have hcust : ∀ v ∈ [c], v ∈ customerNodes n := by simpa using hc
  have hchain := isChain_mkDepotRoute_complete hgraph (by simp) (by simp) hcust
  have hdp := (mkDepotRoute_isDepotPath_iff N [c]).mpr ⟨by simp, hcust, hchain⟩
  have hnod := (nodup_mkDepotRoute_iff hcust).mpr (by simp)
  refine ⟨fun f ↦ ?_, Finset.insert_subset_iff.mpr ⟨hc, hs.2.1⟩, fun i hi ↦ ?_, fun k₀ ↦ ?_⟩
  · dsimp only [appendEmptyRoute]; split_ifs; exacts [hs.1 _, ⟨hdp, hnod⟩]
  · change (∑ f : Fin (s.fleetSize + 1), nodeVisits i ((appendEmptyRoute s k c).routes f)) =
      if i ∈ insert c routed then 1 else 0
    rw [Fin.sum_univ_castSucc]
    have hpref : (∑ f : Fin s.fleetSize,
        nodeVisits i ((appendEmptyRoute s k c).routes f.castSucc)) =
        ∑ f : Fin s.fleetSize, nodeVisits i (s.routes f) :=
      Finset.sum_congr rfl fun f _ ↦ by simp [appendEmptyRoute_def, f.isLt]
    have hlast : nodeVisits i ((appendEmptyRoute s k c).routes (Fin.last s.fleetSize)) =
        if i = c then 1 else 0 := by
      have hf : ¬ (Fin.last s.fleetSize).1 < s.fleetSize := by simp
      have hrt : (appendEmptyRoute s k c).routes (Fin.last s.fleetSize) = mkDepotRoute n [c] := by
        dsimp only [appendEmptyRoute]; rw [dite_eq_right_of_eq_false (eq_false hf)]
      rw [hrt, nodeVisits_mkDepotRoute_of_customer hi]
      by_cases hic : i = c
      · subst hic; simp
      · simp [hic, Ne.symm hic]
    rw [hpref, hlast, hs.2.2.1 i hi]
    by_cases hic : i = c
    · subst hic; simp [hnot]
    · simp [hic]
  · rw [fleetCount_appendEmptyRoute]
    by_cases hkk : k = k₀
    · subst hkk; simp only [↓reduceIte]; omega
    · simp only [hkk, ↓reduceIte, add_zero]; exact hs.2.2.2 k₀

private lemma isPartialSchedule_updateRouteAt {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n}
    {routed : Finset (Fin (n + 2))} (hs : IsPartialSchedule N s routed)
    (f₀ : Fin s.fleetSize) (pos : ℕ) {c : Fin (n + 2)}
    (hc : c ∈ customerNodes n) (hnot : c ∉ routed) :
    IsPartialSchedule N (updateRouteAt s f₀ pos c) (insert c routed) := by
  let mid' := (pathInterior (s.routes f₀)).insertIdx (min pos (pathInterior (s.routes f₀)).length) c
  have hperm : mid'.Perm (c :: pathInterior (s.routes f₀)) := by
    simpa [mid', pathInterior_insertCustomerRoute] using
      perm_pathInterior_insertCustomerRoute (s.routes f₀) pos c
  have hc_not_r : c ∉ pathInterior (s.routes f₀) := fun hmem ↦ by
    have hv_pos := nodeVisits_pos_iff.mpr
      (((hs.1 f₀).1.mem_pathInterior_iff_of_customer hc).mp hmem)
    have hv_le := Finset.single_le_sum (fun g _ ↦ Nat.zero_le (nodeVisits c (s.routes g)))
      (Finset.mem_univ f₀)
    have hzero : (∑ f : Fin s.fleetSize, nodeVisits c (s.routes f)) = 0 := by
      simp [hs.2.2.1 c hc, hnot]
    exact absurd (hv_pos.trans_le (hv_le.trans_eq hzero)) (Nat.lt_irrefl 0)
  have hmid_nodup : mid'.Nodup := by
    rw [hperm.nodup_iff, List.nodup_cons]
    exact ⟨hc_not_r, ((hs.1 f₀).1.nodup_iff_interior_nodup).mp (hs.1 f₀).2⟩
  have hmid_cust : ∀ v ∈ mid', v ∈ customerNodes n := fun v hv ↦
    (List.mem_cons.mp (hperm.mem_iff.mp hv)).elim (fun heq ↦ heq ▸ hc)
      ((hs.1 f₀).1.mem_pathInterior)
  have hmid_ne : mid' ≠ [] := fun hnil ↦ by
    have hl := hperm.length_eq; rw [hnil, List.length_nil] at hl; simp at hl
  have hdp : N.IsDepotPath (insertCustomerRoute (s.routes f₀) pos c) := by
    rw [insertCustomerRoute_def]
    exact (mkDepotRoute_isDepotPath_iff N mid').mpr ⟨hmid_ne, hmid_cust,
      isChain_mkDepotRoute_complete hgraph hmid_ne hmid_nodup hmid_cust⟩
  have hnod : (insertCustomerRoute (s.routes f₀) pos c).Nodup := by
    rw [insertCustomerRoute_def]; exact (nodup_mkDepotRoute_iff hmid_cust).mpr hmid_nodup
  refine ⟨fun f ↦ ?_, Finset.insert_subset_iff.mpr ⟨hc, hs.2.1⟩, fun i hi ↦ ?_, hs.2.2.2⟩
  · dsimp only [updateRouteAt]; split_ifs; exacts [⟨hdp, hnod⟩, hs.1 f]
  · have hnv : nodeVisits i (insertCustomerRoute (s.routes f₀) pos c) =
        nodeVisits i (s.routes f₀) + if i = c then 1 else 0 := by
      rw [insertCustomerRoute_def, nodeVisits_mkDepotRoute_of_customer hi,
        ← pathInterior_insertCustomerRoute (s.routes f₀) pos c,
        (perm_pathInterior_insertCustomerRoute (s.routes f₀) pos c).count_eq, List.count_cons]
      conv_rhs => rw [(hs.1 f₀).1.eq_cons_append_singleton, ← mkDepotRoute_def,
        nodeVisits_mkDepotRoute_of_customer hi]
      by_cases hci : c = i
      · subst hci; simp
      · simp [hci, Ne.symm hci]
    let R' : Fin s.fleetSize → List (Fin (n + 2)) :=
      fun f ↦ if f = f₀ then insertCustomerRoute (s.routes f₀) pos c else s.routes f
    have h1 := Finset.add_sum_erase Finset.univ (fun g ↦ nodeVisits i (R' g)) (Finset.mem_univ f₀)
    have h2 := Finset.add_sum_erase Finset.univ
      (fun g ↦ nodeVisits i (s.routes g)) (Finset.mem_univ f₀)
    have hcongr : (∑ g ∈ Finset.univ.erase f₀, nodeVisits i (R' g)) =
        ∑ g ∈ Finset.univ.erase f₀, nodeVisits i (s.routes g) :=
      Finset.sum_congr rfl fun g hg ↦ by simp [R', Finset.ne_of_mem_erase hg]
    have hself : R' f₀ = insertCustomerRoute (s.routes f₀) pos c := by simp [R']
    rw [hself, hnv, hcongr] at h1
    have hsum : (∑ g : Fin s.fleetSize, nodeVisits i (R' g)) =
        (∑ g : Fin s.fleetSize, nodeVisits i (s.routes g)) + if i = c then 1 else 0 := by omega
    rw [show (∑ g : Fin (updateRouteAt s f₀ pos c).fleetSize,
        nodeVisits i ((updateRouteAt s f₀ pos c).routes g)) =
        ∑ g : Fin s.fleetSize, nodeVisits i (R' g) from rfl, hsum, hs.2.2.1 i hi]
    by_cases hic : i = c
    · subst hic; simp [hnot]
    · simp [hic]

/-- Score-ordered insertion into a list of candidate items. -/
noncomputable def insertSortedByScore {α : Type*} (score : α → ℝ) (x : α) :
    List α → List α
  | [] => [x]
  | y :: ys => by
    classical exact if score x ≤ score y then x :: y :: ys else y :: insertSortedByScore score x ys

/-- Insertion sort of candidate items by ascending real score. -/
noncomputable def sortByScore {α : Type*} (score : α → ℝ) : List α → List α :=
  List.foldr (insertSortedByScore score) []

private lemma mem_insertSortedByScore {α : Type*} (score : α → ℝ) (x z : α) (l : List α) :
    z ∈ insertSortedByScore score x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertSortedByScore]
  | cons y ys ih =>
    rw [insertSortedByScore]
    classical split_ifs <;> simp [ih, or_left_comm]

private lemma mem_sortByScore {α : Type*} (score : α → ℝ) (z : α) (l : List α) :
    z ∈ sortByScore score l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortByScore]
  | cons y ys ih =>
    simp only [sortByScore, List.foldr_cons, mem_insertSortedByScore, List.mem_cons]
    rw [← sortByScore, ih]

/-- Picks an element from the top `max 1 rcl` candidates sorted by `score` using `pickVal`. -/
noncomputable def pickFromRcl {α : Type*} (score : α → ℝ) (rcl pickVal : ℕ)
    (cands : List α) : Option α :=
  let sorted := (sortByScore score cands).take (max 1 rcl)
  if h : sorted = [] then none
  else some (sorted[pickVal % sorted.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil h)))

private lemma pickFromRcl_mem {α : Type*} {score : α → ℝ} {rcl pickVal : ℕ}
    {cands : List α} {x : α} (hx : pickFromRcl score rcl pickVal cands = some x) :
    x ∈ cands := by
  rw [pickFromRcl] at hx
  split_ifs at hx with h
  simp only [Option.some.injEq] at hx
  exact (mem_sortByScore score x cands).mp
    (List.take_subset _ _ (hx ▸ List.getElem_mem _))

private lemma pickFromRcl_eq_some_of_ne_nil {α : Type*} (score : α → ℝ) (rcl pickVal : ℕ)
    {cands : List α} (hc : cands ≠ []) :
    ∃ x, pickFromRcl score rcl pickVal cands = some x ∧ x ∈ cands := by
  have htake : ((sortByScore score cands).take (max 1 rcl)) ≠ [] := fun hnil ↦ by
    have hlen := congrArg List.length hnil
    rw [List.length_take, List.length_nil] at hlen
    rcases List.exists_mem_of_ne_nil cands hc with ⟨a, ha⟩
    have hpos := List.length_pos_of_mem ((mem_sortByScore score a cands).mpr ha)
    have hmax : 0 < max 1 rcl := lt_of_lt_of_le Nat.one_pos (le_max_left 1 rcl)
    omega
  let sorted := (sortByScore score cands).take (max 1 rcl)
  have hres : pickFromRcl score rcl pickVal cands =
      some (sorted[pickVal % sorted.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil htake))) := by
    rw [pickFromRcl]; split_ifs with h
    · exact absurd h htake
    · rfl
  exact ⟨_, hres, pickFromRcl_mem hres⟩

/-- Candidate `(pos, score)` pairs for inserting `c` into route `r` of vehicle type `k`. -/
noncomputable def routeInsertCands (N : ReevrpNetwork n) (wCost wCap wDur : ℝ)
    (r : List (Fin (n + 2))) (k : VehicleType) (c : Fin (n + 2)) (feasOnly : Bool) :
    List (ℕ × ℝ) := by
  classical
  exact (List.range ((pathInterior r).length + 1)).filterMap fun pos ↦
    let r' := insertCustomerRoute r pos c
    if feasOnly then
      if pathDemand N r' ≤ N.capacity ∧ pathDuration N r' ≤ N.maxWorkTime then
        some (pos, feasibleInsertionScore N wCost wCap wDur r r' k)
      else none
    else some (pos, fallbackInsertionScore N wCost wCap wDur r r' k)

/-- Best insertion `(pos, score)` for customer `c` into route `r`. -/
noncomputable def bestPosInRoute (N : ReevrpNetwork n) (wCost wCap wDur : ℝ)
    (r : List (Fin (n + 2))) (k : VehicleType) (c : Fin (n + 2)) (feasOnly : Bool) :
    Option (ℕ × ℝ) :=
  (sortByScore Prod.snd (routeInsertCands N wCost wCap wDur r k c feasOnly)).head?

private lemma bestPosInRoute_true_spec {N : ReevrpNetwork n} {wCost wCap wDur : ℝ}
    {r : List (Fin (n + 2))} {k : VehicleType} {c : Fin (n + 2)} {pos : ℕ} {sc : ℝ}
    (h : bestPosInRoute N wCost wCap wDur r k c true = some (pos, sc)) :
    pathDemand N (insertCustomerRoute r pos c) ≤ N.capacity ∧
      pathDuration N (insertCustomerRoute r pos c) ≤ N.maxWorkTime := by
  classical
  have hm := (mem_sortByScore Prod.snd _ _).mp (List.mem_of_mem_head? h)
  rw [routeInsertCands, List.mem_filterMap] at hm
  rcases hm with ⟨p, _, hp⟩; dsimp only at hp
  simp only [ite_true] at hp
  split_ifs at hp with hfeas
  simp only [Option.some.injEq, Prod.mk.injEq] at hp; exact hp.1 ▸ hfeas

private lemma bestPosInRoute_false_ne_none (N : ReevrpNetwork n) (wCost wCap wDur : ℝ)
    (r : List (Fin (n + 2))) (k : VehicleType) (c : Fin (n + 2)) :
    ∃ pos sc, bestPosInRoute N wCost wCap wDur r k c false = some (pos, sc) := by
  classical
  have h0 : (0, fallbackInsertionScore N wCost wCap wDur r (insertCustomerRoute r 0 c) k) ∈
      routeInsertCands N wCost wCap wDur r k c false := by
    rw [routeInsertCands, List.mem_filterMap]
    exact ⟨0, List.mem_range.mpr (Nat.succ_pos _), by simp⟩
  have hne : sortByScore Prod.snd (routeInsertCands N wCost wCap wDur r k c false) ≠ [] :=
    List.ne_nil_of_mem ((mem_sortByScore Prod.snd _ _).mpr h0)
  rw [bestPosInRoute]
  cases hlist : sortByScore Prod.snd (routeInsertCands N wCost wCap wDur r k c false) with
  | nil => exact absurd hlist hne
  | cons hd _ => exact ⟨hd.1, hd.2, rfl⟩

/-- Repeatedly inserts capacity- and duration-feasible unrouted customers into route `f` via RCL. -/
noncomputable def fillCurrentRoute (N : ReevrpNetwork n) (rcl : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) :
    ∀ (s : ReevrpSchedule n), Fin s.fleetSize → List (Fin (n + 2)) → ℕ →
      ReevrpSchedule n × List (Fin (n + 2))
  | s, f, rem, step =>
    let cands : List ({c : Fin (n + 2) // c ∈ rem} × ℕ × ℝ) :=
      rem.attach.filterMap fun c ↦
        (bestPosInRoute N wCost wCap wDur (s.routes f) (s.fleetType f) c.1 true).map
          fun (pos, sc) ↦ (c, pos, sc)
    match _hpick : pickFromRcl (fun x ↦ x.2.2) rcl (pick step) cands with
    | none => (s, rem)
    | some (c, pos, _) =>
      fillCurrentRoute N rcl wCost wCap wDur pick
        (updateRouteAt s f pos c.1) f (rem.erase c.1) (step + 1)
termination_by _ _ rem _ => rem.length
decreasing_by
  have hp := List.length_pos_of_mem c.2
  rw [List.length_erase_of_mem c.2]; omega

/-- Partition invariant relating routed customer finset `routed` and unrouted list `rem`. -/
def UnroutedPartition {n : ℕ} (routed : Finset (Fin (n + 2)))
    (rem : List (Fin (n + 2))) : Prop :=
  rem.Nodup ∧ (∀ c ∈ rem, c ∈ customerNodes n ∧ c ∉ routed) ∧
    (∀ c ∈ customerNodes n, c ∈ routed ∨ c ∈ rem)

/-- Definitional unfolding of `UnroutedPartition`. -/
lemma unroutedPartition_def {n : ℕ} (routed : Finset (Fin (n + 2)))
    (rem : List (Fin (n + 2))) :
    UnroutedPartition routed rem =
      (rem.Nodup ∧ (∀ c ∈ rem, c ∈ customerNodes n ∧ c ∉ routed) ∧
        (∀ c ∈ customerNodes n, c ∈ routed ∨ c ∈ rem)) := rfl

private lemma unroutedPartition_erase {n : ℕ} {routed : Finset (Fin (n + 2))}
    {rem : List (Fin (n + 2))} (hpart : UnroutedPartition routed rem)
    {c : Fin (n + 2)} (hc : c ∈ rem) :
    UnroutedPartition (insert c routed) (rem.erase c) := by
  refine ⟨hpart.1.erase c, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have hne : v ≠ c := fun he ↦ by
      subst he; have hle := List.nodup_iff_count_le_one.mp hpart.1 v
      have h1 := List.count_pos_iff.mpr hv; rw [List.count_erase_self] at h1
      have h2 := List.count_pos_iff.mpr hc; omega
    exact ⟨(hpart.2.1 v (List.mem_of_mem_erase hv)).1,
      fun hm ↦ (Finset.mem_insert.mp hm).elim hne (hpart.2.1 v (List.mem_of_mem_erase hv)).2⟩
  · by_cases hvc : v = c
    · exact Or.inl (hvc ▸ Finset.mem_insert_self v routed)
    · exact (hpart.2.2 v hv).elim (fun hr ↦ Or.inl (Finset.mem_insert_of_mem hr))
        (fun hm ↦ Or.inr ((List.mem_erase_of_ne hvc).mpr hm))

private lemma fillCurrentRoute_spec {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) (rcl : ℕ) (wCost wCap wDur : ℝ)
    (pick : ℕ → ℕ) :
    ∀ (k : ℕ) (s : ReevrpSchedule n) (f : Fin s.fleetSize) (rem : List (Fin (n + 2)))
      (step : ℕ) (routed : Finset (Fin (n + 2))),
      rem.length = k → IsPartialSchedule N s routed → UnroutedPartition routed rem →
      (let res := fillCurrentRoute N rcl wCost wCap wDur pick s f rem step
       res.2.length ≤ rem.length ∧ res.1.fleetSize = s.fleetSize ∧
         (∃ routed', IsPartialSchedule N res.1 routed' ∧ UnroutedPartition routed' res.2) ∧
         ((∀ g : Fin s.fleetSize,
           pathDemand N (s.routes g) ≤ N.capacity ∧ pathDuration N (s.routes g) ≤ N.maxWorkTime) →
           ∀ g : Fin res.1.fleetSize,
             pathDemand N (res.1.routes g) ≤ N.capacity ∧
               pathDuration N (res.1.routes g) ≤ N.maxWorkTime)) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s f rem step routed hlen hs hpart
    rw [fillCurrentRoute]; dsimp only
    let cands : List ({c : Fin (n + 2) // c ∈ rem} × ℕ × ℝ) :=
      rem.attach.filterMap fun c ↦
        (bestPosInRoute N wCost wCap wDur (s.routes f) (s.fleetType f) c.1 true).map
          fun (pos, sc) ↦ (c, pos, sc)
    rcases hpick : pickFromRcl (fun x : {c : Fin (n + 2) // c ∈ rem} × ℕ × ℝ ↦ x.2.2)
        rcl (pick step) cands with _ | ⟨c, pos, sc⟩
    · exact ⟨le_rfl, rfl, ⟨routed, hs, hpart⟩, fun hcap ↦ hcap⟩
    · have hm := pickFromRcl_mem hpick
      rw [List.mem_filterMap] at hm
      rcases hm with ⟨c', _, hc'⟩; dsimp only at hc'
      rcases hbest : bestPosInRoute N wCost wCap wDur (s.routes f) (s.fleetType f) c'.1 true
          with _ | ⟨pos', sc'⟩
      · rw [hbest] at hc'; simp only [Option.map_none, reduceCtorEq] at hc'
      · rw [hbest] at hc'
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc'
        rcases hc' with ⟨rfl, rfl, rfl⟩
        have hfeas := bestPosInRoute_true_spec hbest
        have hp := List.length_pos_of_mem c'.2
        have hdec : (rem.erase c'.1).length < k := by
          rw [List.length_erase_of_mem c'.2, hlen]; omega
        have hsub := ih (rem.erase c'.1).length hdec (updateRouteAt s f pos' c'.1)
          ⟨f.1, f.2⟩ (rem.erase c'.1) (step + 1) (insert c'.1 routed) rfl
          (isPartialSchedule_updateRouteAt hgraph hs f pos'
            (hpart.2.1 c'.1 c'.2).1 (hpart.2.1 c'.1 c'.2).2)
          (unroutedPartition_erase hpart c'.2)
        have hle_rem : (rem.erase c'.1).length ≤ rem.length := by
          rw [List.length_erase_of_mem c'.2]; omega
        refine ⟨hsub.1.trans hle_rem, hsub.2.1, hsub.2.2.1, fun hcap ↦ hsub.2.2.2 fun g ↦ ?_⟩
        dsimp only [updateRouteAt]; split_ifs with hg
        · exact hg ▸ hfeas
        · exact hcap g

private lemma fillCurrentRoute_length_le (N : ReevrpNetwork n) (rcl : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) :
    ∀ (s : ReevrpSchedule n) (f : Fin s.fleetSize) (rem : List (Fin (n + 2))) (step : ℕ),
      (fillCurrentRoute N rcl wCost wCap wDur pick s f rem step).2.length ≤ rem.length := by
  intro s f rem step
  induction hlen : rem.length using Nat.strong_induction_on generalizing s f rem step with
  | ind k ih =>
    rw [fillCurrentRoute]; dsimp only
    let cands : List ({c : Fin (n + 2) // c ∈ rem} × ℕ × ℝ) :=
      rem.attach.filterMap fun c ↦
        (bestPosInRoute N wCost wCap wDur (s.routes f) (s.fleetType f) c.1 true).map
          fun (pos, sc) ↦ (c, pos, sc)
    rcases hpick : pickFromRcl (fun x : {c : Fin (n + 2) // c ∈ rem} × ℕ × ℝ ↦ x.2.2)
        rcl (pick step) cands with _ | ⟨c, pos, sc⟩
    · exact hlen.le
    · have hm := pickFromRcl_mem hpick; rw [List.mem_filterMap] at hm
      rcases hm with ⟨c', _, hc'⟩; dsimp only at hc'
      rcases hbest : bestPosInRoute N wCost wCap wDur (s.routes f) (s.fleetType f) c'.1 true
          with _ | ⟨pos', sc'⟩
      · rw [hbest] at hc'; simp only [Option.map_none, reduceCtorEq] at hc'
      · rw [hbest] at hc'
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc'
        rcases hc' with ⟨rfl, rfl, rfl⟩
        have hp := List.length_pos_of_mem c'.2
        have hlt : (rem.erase c'.1).length < k := by rw [List.length_erase_of_mem c'.2, hlen]; omega
        have hle2 : (rem.erase c'.1).length ≤ rem.length := by
          rw [List.length_erase_of_mem c'.2]; omega
        exact (ih _ hlt (updateRouteAt s f pos' c'.1) ⟨f.1, f.2⟩ (rem.erase c'.1)
          (step + 1) rfl).trans (hle2.trans_eq hlen)

/-- Opens hybrid/conventional routes up to `N.fleetAvail` and greedily fills each route via RCL
with capacity/duration-feasible insertions. -/
noncomputable def openAndFillRoutes (N : ReevrpNetwork n) (rcl : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) :
    ReevrpSchedule n → List (Fin (n + 2)) → ℕ → ReevrpSchedule n × List (Fin (n + 2))
  | s, rem, step =>
    if hrem : rem = [] then (s, rem)
    else if _hslot : fleetCount s .hybrid < N.fleetAvail .hybrid ∨
        fleetCount s .conventional < N.fleetAvail .conventional then
      let k := if fleetCount s .hybrid < N.fleetAvail .hybrid then
        VehicleType.hybrid else VehicleType.conventional
      let cands := rem.attach.map fun c ↦
        (c, feasibleInsertionScore N wCost wCap wDur [] (mkDepotRoute n [c.1]) k)
      let fallback : {c : Fin (n + 2) // c ∈ rem} × ℝ :=
        ⟨⟨rem[0]'(List.length_pos_of_ne_nil hrem), List.getElem_mem _⟩, 0⟩
      let seed := (pickFromRcl Prod.snd rcl (pick step) cands).getD fallback
      let res := fillCurrentRoute N rcl wCost wCap wDur pick (appendEmptyRoute s k seed.1.1)
        ⟨s.fleetSize, Nat.lt_succ_self s.fleetSize⟩ (rem.erase seed.1.1) (step + 1)
      openAndFillRoutes N rcl wCost wCap wDur pick res.1 res.2 (step + 2)
    else (s, rem)
termination_by _ rem _ => rem.length
decreasing_by
  have h1 := fillCurrentRoute_length_le N rcl wCost wCap wDur pick (appendEmptyRoute s k seed.1.1)
    ⟨s.fleetSize, Nat.lt_succ_self s.fleetSize⟩ (rem.erase seed.1.1) (step + 1)
  have hp := List.length_pos_of_mem seed.1.2
  have he := List.length_erase_of_mem seed.1.2
  exact Nat.lt_of_le_of_lt h1 (by omega)

private lemma openAndFillRoutes_spec {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) (rcl : ℕ) (wCost wCap wDur : ℝ)
    (pick : ℕ → ℕ) :
    ∀ (m : ℕ) (s : ReevrpSchedule n) (rem : List (Fin (n + 2))) (step : ℕ)
      (routed : Finset (Fin (n + 2))),
      rem.length = m → IsPartialSchedule N s routed → UnroutedPartition routed rem →
      (let res := openAndFillRoutes N rcl wCost wCap wDur pick s rem step
       (∃ routed', IsPartialSchedule N res.1 routed' ∧ UnroutedPartition routed' res.2) ∧
       (res.2 ≠ [] →
         N.fleetAvail .hybrid ≤ fleetCount res.1 .hybrid ∧
           N.fleetAvail .conventional ≤ fleetCount res.1 .conventional) ∧
       res.1.fleetSize + res.2.length ≤ s.fleetSize + rem.length ∧
       ((∀ c ∈ customerNodes n,
           pathDemand N (mkDepotRoute n [c]) ≤ N.capacity ∧
             pathDuration N (mkDepotRoute n [c]) ≤ N.maxWorkTime) →
        (∀ g : Fin s.fleetSize,
           pathDemand N (s.routes g) ≤ N.capacity ∧
             pathDuration N (s.routes g) ≤ N.maxWorkTime) →
        ∀ g : Fin res.1.fleetSize,
          pathDemand N (res.1.routes g) ≤ N.capacity ∧
            pathDuration N (res.1.routes g) ≤ N.maxWorkTime)) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s rem step routed hlen hs hpart
    by_cases hrem : rem = []
    · have hdef : openAndFillRoutes N rcl wCost wCap wDur pick s rem step = (s, rem) := by
        rw [openAndFillRoutes]; split_ifs; rfl
      rw [hdef]
      exact ⟨⟨routed, hs, hpart⟩, fun hne ↦ absurd hrem hne, le_rfl, fun _ hcap ↦ hcap⟩
    · by_cases hslot : fleetCount s .hybrid < N.fleetAvail .hybrid ∨
          fleetCount s .conventional < N.fleetAvail .conventional
      · let k := if fleetCount s .hybrid < N.fleetAvail .hybrid then
          VehicleType.hybrid else VehicleType.conventional
        have hk_avail : fleetCount s k < N.fleetAvail k := by
          dsimp only [k]; split_ifs with hh; exacts [hh, hslot.resolve_left hh]
        let cands := rem.attach.map fun c ↦
          (c, feasibleInsertionScore N wCost wCap wDur [] (mkDepotRoute n [c.1]) k)
        let fallback : {c : Fin (n + 2) // c ∈ rem} × ℝ :=
          ⟨⟨rem[0]'(List.length_pos_of_ne_nil hrem), List.getElem_mem _⟩, 0⟩
        let seed := (pickFromRcl Prod.snd rcl (pick step) cands).getD fallback
        let res1 := fillCurrentRoute N rcl wCost wCap wDur pick (appendEmptyRoute s k seed.1.1)
          ⟨s.fleetSize, Nat.lt_succ_self s.fleetSize⟩ (rem.erase seed.1.1) (step + 1)
        have hdef : openAndFillRoutes N rcl wCost wCap wDur pick s rem step =
            openAndFillRoutes N rcl wCost wCap wDur pick res1.1 res1.2 (step + 2) := by
          rw [openAndFillRoutes]; simp only [hrem, hslot, ↓reduceDIte]; rfl
        rw [hdef]
        have hfill := fillCurrentRoute_spec hgraph rcl wCost wCap wDur pick
          (rem.erase seed.1.1).length (appendEmptyRoute s k seed.1.1)
          ⟨s.fleetSize, Nat.lt_succ_self s.fleetSize⟩ (rem.erase seed.1.1) (step + 1)
          (insert seed.1.1 routed) rfl
          (isPartialSchedule_appendEmptyRoute hgraph hs hk_avail
            (hpart.2.1 seed.1.1 seed.1.2).1 (hpart.2.1 seed.1.1 seed.1.2).2)
          (unroutedPartition_erase hpart seed.1.2)
        rcases hfill with ⟨hlen_fill, hf_fill, ⟨routed2, hs2, hpart2⟩, hcap_fill⟩
        have hp := List.length_pos_of_mem seed.1.2
        have he := List.length_erase_of_mem seed.1.2
        have hsub := ih res1.2.length (by
          change res1.2.length ≤ (rem.erase seed.1.1).length at hlen_fill; omega)
          res1.1 res1.2 (step + 2) routed2 rfl hs2 hpart2
        have hsum1 : res1.1.fleetSize + res1.2.length ≤ s.fleetSize + rem.length := by
          change res1.2.length ≤ (rem.erase seed.1.1).length at hlen_fill
          change res1.1.fleetSize = s.fleetSize + 1 at hf_fill
          omega
        refine ⟨hsub.1, hsub.2.1, hsub.2.2.1.trans hsum1, fun hsing hcap ↦ hsub.2.2.2 hsing ?_⟩
        refine hcap_fill fun g ↦ ?_
        dsimp only [appendEmptyRoute]; split_ifs
        · exact hcap _
        · exact hsing seed.1.1 (hpart.2.1 seed.1.1 seed.1.2).1
      · have hdef : openAndFillRoutes N rcl wCost wCap wDur pick s rem step = (s, rem) := by
          rw [openAndFillRoutes]; split_ifs; rfl
        rw [hdef]
        exact ⟨⟨routed, hs, hpart⟩, fun _ ↦ ⟨not_lt.mp fun h ↦ hslot (Or.inl h),
          not_lt.mp fun h ↦ hslot (Or.inr h)⟩, le_rfl, fun _ hcap ↦ hcap⟩

/-- Candidate `(customer, route, pos, score)` entries for Section 5.1 fallback insertion. -/
noncomputable def fallbackCands (N : ReevrpNetwork n) (wCost wCap wDur : ℝ)
    (s : ReevrpSchedule n) (rem : List (Fin (n + 2))) :
    List ({c : Fin (n + 2) // c ∈ rem} × Fin s.fleetSize × ℕ × ℝ) :=
  rem.attach.flatMap fun c ↦
    (List.finRange s.fleetSize).filterMap fun f ↦
      (bestPosInRoute N wCost wCap wDur (s.routes f) (s.fleetType f) c.1 false).map
        fun (pos, sc) ↦ (c, f, pos, sc)

/-- Fallback insertion phase (`content.tex:599`): inserts any remaining unrouted customers into
existing routes minimizing `fallbackInsertionScore`. -/
noncomputable def insertRemainingFallback (N : ReevrpNetwork n) (rcl : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) :
    ReevrpSchedule n → List (Fin (n + 2)) → ℕ → ReevrpSchedule n
  | s, rem, step =>
    if _hf : s.fleetSize = 0 then s
    else
      match _hpick : pickFromRcl (fun x ↦ x.2.2.2) rcl (pick step)
          (fallbackCands N wCost wCap wDur s rem) with
      | none => s
      | some (c, f, pos, _) =>
        insertRemainingFallback N rcl wCost wCap wDur pick
          (updateRouteAt s f pos c.1) (rem.erase c.1) (step + 1)
termination_by _ rem _ => rem.length
decreasing_by
  have hp := List.length_pos_of_mem c.2
  rw [List.length_erase_of_mem c.2]; omega

private lemma insertRemainingFallback_isSemiFeasible {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) (rcl : ℕ) (wCost wCap wDur : ℝ)
    (pick : ℕ → ℕ) :
    ∀ (m : ℕ) (s : ReevrpSchedule n) (rem : List (Fin (n + 2))) (step : ℕ)
      (routed : Finset (Fin (n + 2))),
      rem.length = m → (rem ≠ [] → 0 < s.fleetSize) →
      IsPartialSchedule N s routed → UnroutedPartition routed rem →
      N.IsSemiFeasible (insertRemainingFallback N rcl wCost wCap wDur pick s rem step) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s rem step routed hlen hpos hs hpart
    rw [insertRemainingFallback]
    have hdone : ∀ hnil : rem = [], N.IsSemiFeasible s := fun hnil ↦ by
      have heq : routed = customerNodes n := by
        ext v; exact ⟨fun hv ↦ hs.2.1 hv, fun hv ↦ (hpart.2.2 v hv).elim id (by simp [hnil])⟩
      rwa [← isPartialSchedule_customerNodes_iff, ← heq]
    split_ifs with hf0
    · exact hdone (by by_contra hne; exact Nat.lt_irrefl 0 (hf0 ▸ hpos hne))
    · have hfleet_pos : 0 < s.fleetSize := Nat.pos_of_ne_zero hf0
      by_cases hrem : rem = []
      · have hnil : fallbackCands N wCost wCap wDur s rem = [] := by
          simp [fallbackCands, hrem]
        have hnone : pickFromRcl (fun x : {c : Fin (n + 2) // c ∈ rem} × Fin s.fleetSize × ℕ × ℝ ↦
            x.2.2.2) rcl (pick step) (fallbackCands N wCost wCap wDur s rem) = none := by
          rw [hnil]; simp [pickFromRcl, sortByScore]
        rw [hnone]; exact hdone hrem
      · have hcands_ne : fallbackCands N wCost wCap wDur s rem ≠ [] := by
          rcases List.exists_mem_of_ne_nil rem hrem with ⟨c0, hc0⟩
          obtain ⟨pos0, sc0, hbest0⟩ := bestPosInRoute_false_ne_none N wCost wCap wDur
            (s.routes ⟨0, hfleet_pos⟩) (s.fleetType ⟨0, hfleet_pos⟩) c0
          refine List.ne_nil_of_mem (a := (⟨c0, hc0⟩, ⟨0, hfleet_pos⟩, pos0, sc0))
            (List.mem_flatMap.mpr ⟨⟨c0, hc0⟩, List.mem_attach _ _,
              List.mem_filterMap.mpr ⟨⟨0, hfleet_pos⟩, List.mem_finRange _, by simp [hbest0]⟩⟩)
        obtain ⟨⟨c, f, pos, sc⟩, hpick, _⟩ :=
          pickFromRcl_eq_some_of_ne_nil
            (fun x : {c : Fin (n + 2) // c ∈ rem} × Fin s.fleetSize × ℕ × ℝ ↦ x.2.2.2)
            rcl (pick step) hcands_ne
        rw [hpick]; dsimp only
        have hp := List.length_pos_of_mem c.2
        have hdec : (rem.erase c.1).length < m := by rw [List.length_erase_of_mem c.2, hlen]; omega
        exact ih (rem.erase c.1).length hdec (updateRouteAt s f pos c.1) (rem.erase c.1)
          (step + 1) (insert c.1 routed) rfl (fun _ ↦ hfleet_pos)
          (isPartialSchedule_updateRouteAt hgraph hs f pos
            (hpart.2.1 c.1 c.2).1 (hpart.2.1 c.1 c.2).2)
          (unroutedPartition_erase hpart c.2)

private lemma insertRemainingFallback_nil (N : ReevrpNetwork n) (rcl : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) (s : ReevrpSchedule n) (step : ℕ) :
    insertRemainingFallback N rcl wCost wCap wDur pick s [] step = s := by
  rw [insertRemainingFallback]; split_ifs
  · rfl
  · have hc_nil : fallbackCands N wCost wCap wDur s [] = [] := by simp [fallbackCands]
    have hnone : pickFromRcl
        (fun x : {c : Fin (n + 2) // c ∈ ([] : List (Fin (n + 2)))} × Fin s.fleetSize × ℕ × ℝ ↦
          x.2.2.2) rcl (pick step) (fallbackCands N wCost wCap wDur s []) = none := by
      rw [hc_nil]; simp [pickFromRcl, sortByScore]
    rw [hnone]

/-- Shared sequential insertion procedure (`content.tex:592-599`): opens hybrid/conventional routes
up to `N.fleetAvail`, greedily fills each route up to capacity/duration via RCL, and inserts any
remaining customers into existing routes minimizing `fallbackInsertionScore`. -/
noncomputable def insertUnroutedCustomers (N : ReevrpNetwork n) (rcl : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) (s : ReevrpSchedule n)
    (unrouted : List (Fin (n + 2))) : ReevrpSchedule n :=
  let res := openAndFillRoutes N rcl wCost wCap wDur pick s unrouted 0
  insertRemainingFallback N rcl wCost wCap wDur pick res.1 res.2 0

/-- Definitional unfolding of `insertUnroutedCustomers`. -/
lemma insertUnroutedCustomers_def (N : ReevrpNetwork n) (rcl : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) (s : ReevrpSchedule n)
    (unrouted : List (Fin (n + 2))) :
    insertUnroutedCustomers N rcl wCost wCap wDur pick s unrouted =
      let res := openAndFillRoutes N rcl wCost wCap wDur pick s unrouted 0
      insertRemainingFallback N rcl wCost wCap wDur pick res.1 res.2 0 := rfl

/-- Core semi-feasibility preservation theorem for `insertUnroutedCustomers`. -/
theorem insertUnroutedCustomers_isSemiFeasible {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n)
    (hfleet : 0 < n → 0 < N.fleetAvail .hybrid + N.fleetAvail .conventional)
    {s : ReevrpSchedule n} {routed : Finset (Fin (n + 2))}
    (hs : IsPartialSchedule N s routed) {unrouted : List (Fin (n + 2))}
    (hpart : UnroutedPartition routed unrouted)
    (rcl : ℕ) (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) :
    N.IsSemiFeasible (insertUnroutedCustomers N rcl wCost wCap wDur pick s unrouted) := by
  rw [insertUnroutedCustomers_def]; dsimp only
  rcases openAndFillRoutes_spec hgraph rcl wCost wCap wDur pick unrouted.length s unrouted 0
    routed rfl hs hpart with ⟨⟨routed', hs', hpart'⟩, hstop, _hsum, _hcap⟩
  refine insertRemainingFallback_isSemiFeasible hgraph rcl wCost wCap wDur pick _ _ _ _ routed'
    rfl (fun hne ↦ ?_) hs' hpart'
  rcases List.exists_mem_of_ne_nil _ hne with ⟨c, hc⟩
  have hnc : 0 < n := by
    rw [← card_customerNodes n]; exact Finset.card_pos.mpr ⟨c, (hpart'.2.1 c hc).1⟩
  have hfl := hfleet hnc
  obtain ⟨hh, hc⟩ := hstop hne
  have htot := fleetCount_add_fleetCount
    (openAndFillRoutes N rcl wCost wCap wDur pick s unrouted 0).1
  omega

/-- Section 5.1 greedy RCL construction heuristic starting from `emptySchedule n` and
`customerList n`. -/
noncomputable def constructGreedySched (N : ReevrpNetwork n) (rcl : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) : ReevrpSchedule n :=
  insertUnroutedCustomers N rcl wCost wCap wDur pick (emptySchedule n) (customerList n)

/-- Definitional unfolding of `constructGreedySched`. -/
lemma constructGreedySched_def (N : ReevrpNetwork n) (rcl : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) :
    constructGreedySched N rcl wCost wCap wDur pick =
      insertUnroutedCustomers N rcl wCost wCap wDur pick (emptySchedule n) (customerList n) := rfl

/-- Under `completeReevrpGraph n` and nonempty fleet when `0 < n`, `constructGreedySched` always
produces a semi-feasible schedule (`content.tex:589`). -/
theorem constructGreedySched_isSemiFeasible {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n)
    (hfleet : 0 < n → 0 < N.fleetAvail .hybrid + N.fleetAvail .conventional)
    (rcl : ℕ) (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) :
    N.IsSemiFeasible (constructGreedySched N rcl wCost wCap wDur pick) := by
  rw [constructGreedySched_def]
  exact insertUnroutedCustomers_isSemiFeasible hgraph hfleet (isPartialSchedule_empty N)
    ⟨customerList_nodup n, fun c hc ↦ ⟨mem_customerList_iff.mp hc, by simp⟩,
      fun c hc ↦ Or.inr (mem_customerList_iff.mpr hc)⟩ rcl wCost wCap wDur pick

/-- Whenever `constructGreedySched` incurs zero constraint violation, it is a feasible
`N.IsReevrpSolution`. -/
theorem constructGreedySched_isReevrpSolution_of_zero_violation {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n)
    (hfleet : 0 < n → 0 < N.fleetAvail .hybrid + N.fleetAvail .conventional)
    (rcl : ℕ) (wCost wCap wDur : ℝ) (pick : ℕ → ℕ)
    (hv : schedTotalViolation N (constructGreedySched N rcl wCost wCap wDur pick) = 0) :
    let s := constructGreedySched N rcl wCost wCap wDur pick
    N.IsReevrpSolution s.fleetSize s.routes s.fleetType :=
  (constructGreedySched_isSemiFeasible hgraph hfleet rcl wCost wCap wDur pick
    ).isReevrpSolution_of_totalViolation_zero hv

/-- If `n ≤ N.fleetAvail .hybrid + N.fleetAvail .conventional` and every single-customer route
respects `N.capacity` and `N.maxWorkTime`, then `constructGreedySched` outputs a fully feasible
`N.IsReevrpSolution`. -/
theorem constructGreedySched_isReevrpSolution_of_singletons {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n)
    (hfleet : n ≤ N.fleetAvail .hybrid + N.fleetAvail .conventional)
    (hsing : ∀ c ∈ customerNodes n,
      pathDemand N (mkDepotRoute n [c]) ≤ N.capacity ∧
        pathDuration N (mkDepotRoute n [c]) ≤ N.maxWorkTime)
    (rcl : ℕ) (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) :
    let s := constructGreedySched N rcl wCost wCap wDur pick
    N.IsReevrpSolution s.fleetSize s.routes s.fleetType := by
  have hpart : UnroutedPartition (∅ : Finset (Fin (n + 2))) (customerList n) :=
    ⟨customerList_nodup n, fun c hc ↦ ⟨mem_customerList_iff.mp hc, by simp⟩,
      fun c hc ↦ Or.inr (mem_customerList_iff.mpr hc)⟩
  rcases openAndFillRoutes_spec hgraph rcl wCost wCap wDur pick (customerList n).length
    (emptySchedule n) (customerList n) 0 ∅ rfl (isPartialSchedule_empty N) hpart with
    ⟨⟨routed', hs', hpart'⟩, hstop, hsum, hcap⟩
  set res := openAndFillRoutes N rcl wCost wCap wDur pick (emptySchedule n) (customerList n) 0
  have hrem_nil : res.2 = [] := by
    by_contra hne
    obtain ⟨hh, hc⟩ := hstop hne
    have hpos := List.length_pos_of_ne_nil hne
    have hlen_c := customerList_length n
    have hfl_e : (emptySchedule n).fleetSize = 0 := rfl
    have htot := fleetCount_add_fleetCount res.1; omega
  have hrouted : routed' = customerNodes n := by
    ext v; exact ⟨fun hv ↦ hs'.2.1 hv, fun hv ↦ (hpart'.2.2 v hv).elim id (by simp [hrem_nil])⟩
  have hsemi : N.IsSemiFeasible res.1 := isPartialSchedule_customerNodes_iff.mp (hrouted ▸ hs')
  have hcap_res := hcap hsing (fun f ↦ f.elim0)
  have heq : constructGreedySched N rcl wCost wCap wDur pick = res.1 := by
    rw [constructGreedySched_def, insertUnroutedCustomers_def]; dsimp only
    rw [hrem_nil, insertRemainingFallback_nil]
  rw [heq]
  exact ⟨fun f ↦ ⟨hsemi.isDepotPath f, hsemi.nodup f, (hcap_res f).1, (hcap_res f).2⟩,
    hsemi.2.1, hsemi.2.2⟩

end ConstructionHeuristic


/-! ### Section 5.3: Average-cost-per-load and route-proximity perturbation -/

section Perturbation

variable {n : ℕ}

/-- Default perturbation factor `0.6` (`content.tex:626`). -/
def defaultPerturbFactor : ℝ := 0.6
/-- Definitional unfolding of `defaultPerturbFactor`. -/
lemma defaultPerturbFactor_def : defaultPerturbFactor = 0.6 := rfl

/-- Average cost per unit of carried load `c_{rk} / η_r` (`content.tex:621`). -/
noncomputable def avgCostPerLoad (N : ReevrpNetwork n) (r : List (Fin (n + 2)))
    (k : VehicleType) : ℝ := pathCost N r k / pathDemand N r

/-- Definitional unfolding of `avgCostPerLoad`. -/
lemma avgCostPerLoad_def (N : ReevrpNetwork n) (r : List (Fin (n + 2))) (k : VehicleType) :
    avgCostPerLoad N r k = pathCost N r k / pathDemand N r := rfl

/-- Guard theorem: on a well-formed network, `pathDemand N r` is positive on every depot path. -/
theorem avgCostPerLoad_pos_den {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    {r : List (Fin (n + 2))} (hp : N.IsDepotPath r) : 0 < pathDemand N r :=
  hp.pathDemand_pos hN

/-- On any well-formed network with `0 ≤ N.costEV`, `avgCostPerLoad N r k` is nonnegative for every
depot path `r`. -/
theorem avgCostPerLoad_nonneg {N : ReevrpNetwork n} (hN : N.IsWellFormed) (hEV : 0 ≤ N.costEV)
    {r : List (Fin (n + 2))} (hp : N.IsDepotPath r) (k : VehicleType) :
    0 ≤ avgCostPerLoad N r k :=
  div_nonneg (pathCost_nonneg hN hEV (hp.pathDist_pos hN).le k) (hp.pathDemand_pos hN).le

/-- Route proximity `Δ(r₁, r₂) := max_{(i, j) ∈ pathInterior r₁ × pathInterior r₂} d_{ij}`
between customer interiors (restricting Section 5.3's `r₁ × r₂` to interior customer nodes
since `(0, 0)` and `(0, n + 1)` are non-arcs, `content.tex:622`). -/
noncomputable def routeMaxDist (N : ReevrpNetwork n) (r₁ r₂ : List (Fin (n + 2))) : ℝ :=
  let pairs := (pathInterior r₁).toFinset ×ˢ (pathInterior r₂).toFinset
  if h : pairs.Nonempty then (pairs.image fun p ↦ N.dist p.1 p.2).max' (h.image _) else 0

/-- Definitional unfolding of `routeMaxDist`. -/
lemma routeMaxDist_def (N : ReevrpNetwork n) (r₁ r₂ : List (Fin (n + 2))) :
    routeMaxDist N r₁ r₂ =
      let pairs := (pathInterior r₁).toFinset ×ˢ (pathInterior r₂).toFinset
      if h : pairs.Nonempty then (pairs.image fun p ↦ N.dist p.1 p.2).max' (h.image _) else 0 :=
  rfl

/-- Every interior customer pair `(i, j)` has distance at most `routeMaxDist N r₁ r₂`. -/
theorem dist_le_routeMaxDist (N : ReevrpNetwork n) {r₁ r₂ : List (Fin (n + 2))}
    {i j : Fin (n + 2)} (hi : i ∈ pathInterior r₁) (hj : j ∈ pathInterior r₂) :
    N.dist i j ≤ routeMaxDist N r₁ r₂ := by
  have hp : (i, j) ∈ (pathInterior r₁).toFinset ×ˢ (pathInterior r₂).toFinset :=
    Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hi, List.mem_toFinset.mpr hj⟩
  rw [routeMaxDist_def]; dsimp only
  split_ifs with h
  · exact Finset.le_max' _ (N.dist i j)
      (Finset.mem_image_of_mem (fun p : Fin (n + 2) × Fin (n + 2) ↦ N.dist p.1 p.2) hp)
  · exact absurd ⟨(i, j), hp⟩ h

/-- Perturbation distance threshold `factor * max_{(i, j) ∈ V_C × V_C} d_{ij}`
(`content.tex:626`). -/
noncomputable def perturbThreshold (N : ReevrpNetwork n) (factor : ℝ) : ℝ :=
  let pairs := customerNodes n ×ˢ customerNodes n
  if h : pairs.Nonempty then factor * (pairs.image fun p ↦ N.dist p.1 p.2).max' (h.image _) else 0

/-- Definitional unfolding of `perturbThreshold`. -/
lemma perturbThreshold_def (N : ReevrpNetwork n) (factor : ℝ) :
    perturbThreshold N factor =
      let pairs := customerNodes n ×ˢ customerNodes n
      if h : pairs.Nonempty then
        factor * (pairs.image fun p ↦ N.dist p.1 p.2).max' (h.image _)
      else 0 := rfl

/-- Set of route indices removed by Section 5.3 perturbation (`content.tex:621-623`). -/
noncomputable def perturbRemovedRoutes (N : ReevrpNetwork n) (factor : ℝ)
    (s : ReevrpSchedule n) : Finset (Fin s.fleetSize) := by
  classical
  exact if hpos : 0 < s.fleetSize then
    let fMax : Fin s.fleetSize := Classical.choose
      ((Finset.univ : Finset (Fin s.fleetSize)).exists_max_image
        (fun f ↦ avgCostPerLoad N (s.routes f) (s.fleetType f))
        ⟨⟨0, hpos⟩, Finset.mem_univ _⟩)
    let closeSet := Finset.univ.filter fun f : Fin s.fleetSize ↦
      f ≠ fMax ∧ routeMaxDist N (s.routes fMax) (s.routes f) < perturbThreshold N factor
    if closeSet.Nonempty then insert fMax closeSet
    else if hother : (Finset.univ.erase fMax).Nonempty then
      {fMax, Classical.choose ((Finset.univ.erase fMax).exists_min_image
        (fun f ↦ routeMaxDist N (s.routes fMax) (s.routes f)) hother)}
    else {fMax}
  else ∅

/-- Kept routes of `s` after removing indices in `removed`. -/
def perturbKeepSched (s : ReevrpSchedule n) (removed : Finset (Fin s.fleetSize)) :
    ReevrpSchedule n :=
  let keptIdx := (List.finRange s.fleetSize).filter (· ∉ removed)
  { fleetSize := keptIdx.length
    routes := fun g ↦ s.routes (keptIdx[g.1]'g.2)
    fleetType := fun g ↦ s.fleetType (keptIdx[g.1]'g.2) }

/-- Definitional unfolding of `perturbKeepSched`. -/
lemma perturbKeepSched_def (s : ReevrpSchedule n) (removed : Finset (Fin s.fleetSize)) :
    perturbKeepSched s removed =
      let keptIdx := (List.finRange s.fleetSize).filter (· ∉ removed)
      { fleetSize := keptIdx.length
        routes := fun g ↦ s.routes (keptIdx[g.1]'g.2)
        fleetType := fun g ↦ s.fleetType (keptIdx[g.1]'g.2) } := rfl

/-- Customer list gathered from the deleted routes in `removed`. -/
def perturbUnroutedList (s : ReevrpSchedule n) (removed : Finset (Fin s.fleetSize)) :
    List (Fin (n + 2)) :=
  ((List.finRange s.fleetSize).filter (· ∈ removed)).flatMap fun f ↦ pathInterior (s.routes f)

/-- Definitional unfolding of `perturbUnroutedList`. -/
lemma perturbUnroutedList_def (s : ReevrpSchedule n) (removed : Finset (Fin s.fleetSize)) :
    perturbUnroutedList s removed =
      ((List.finRange s.fleetSize).filter (· ∈ removed)).flatMap
        fun f ↦ pathInterior (s.routes f) := rfl

/-- Section 5.3 perturbation operator (`content.tex:620-624`). -/
noncomputable def perturbSched (N : ReevrpNetwork n) (factor : ℝ) (rcl : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) (s : ReevrpSchedule n) : ReevrpSchedule n :=
  let removed := perturbRemovedRoutes N factor s
  insertUnroutedCustomers N rcl wCost wCap wDur pick (perturbKeepSched s removed)
    (perturbUnroutedList s removed)

/-- Definitional unfolding of `perturbSched`. -/
lemma perturbSched_def (N : ReevrpNetwork n) (factor : ℝ) (rcl : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) (s : ReevrpSchedule n) :
    perturbSched N factor rcl wCost wCap wDur pick s =
      let removed := perturbRemovedRoutes N factor s
      insertUnroutedCustomers N rcl wCost wCap wDur pick (perturbKeepSched s removed)
        (perturbUnroutedList s removed) := rfl

private lemma nodup_flatMap_of_disjoint {α β : Type*}
    {l : List α} {f : α → List β} (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ v ∈ f a, v ∉ f b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl; rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a List.mem_cons_self,
      ih hl.2 (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hxy ↦ hdisj x (List.mem_cons_of_mem a hx)
          y (List.mem_cons_of_mem a hy) hxy), fun v hva v' hv' heq ↦ ?_⟩
    subst heq; rcases List.mem_flatMap.mp hv' with ⟨b, hbt, hvb⟩
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hbt)
      (fun he ↦ hl.1 (he ▸ hbt)) v hva hvb

private lemma perturbKeep_isPartialSchedule_and_partition {N : ReevrpNetwork n}
    {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s) (removed : Finset (Fin s.fleetSize)) :
    let keptIdx := (List.finRange s.fleetSize).filter (· ∉ removed)
    let routed : Finset (Fin (n + 2)) :=
      (customerNodes n).filter fun i ↦ ∃ f ∈ keptIdx, i ∈ pathInterior (s.routes f)
    IsPartialSchedule N (perturbKeepSched s removed) routed ∧
      UnroutedPartition routed (perturbUnroutedList s removed) := by
  dsimp only
  set keptIdx := (List.finRange s.fleetSize).filter (· ∉ removed)
  set remIdx := (List.finRange s.fleetSize).filter (· ∈ removed)
  set routed : Finset (Fin (n + 2)) :=
    (customerNodes n).filter fun i ↦ ∃ f ∈ keptIdx, i ∈ pathInterior (s.routes f)
  have hkept_nodup : keptIdx.Nodup := (List.nodup_finRange s.fleetSize).filter _
  have hrem_nodup : remIdx.Nodup := (List.nodup_finRange s.fleetSize).filter _
  have hkept_inj : ∀ g₁ g₂ : Fin keptIdx.length,
      keptIdx[g₁.1]'g₁.2 = keptIdx[g₂.1]'g₂.2 → g₁ = g₂ := fun g₁ g₂ heq ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hkept_nodup).mp heq)
  refine ⟨⟨fun g ↦ ⟨hs.isDepotPath _, hs.nodup _⟩, Finset.filter_subset _ _, fun i hi ↦ ?_,
      fun k ↦ ?_⟩, ⟨?_, fun c hc ↦ ?_, fun c hc ↦ ?_⟩⟩
  · have hsum_nv : (∑ g : Fin keptIdx.length,
        nodeVisits i ((perturbKeepSched s removed).routes g)) =
        ∑ f ∈ keptIdx.toFinset, nodeVisits i (s.routes f) := by
      have hr : ∀ g : Fin keptIdx.length,
          (perturbKeepSched s removed).routes g = s.routes (keptIdx[g.1]'g.2) := fun _ ↦ rfl
      simp_rw [hr]
      refine Finset.sum_bij (fun g _ ↦ keptIdx[g.1]'g.2)
        (fun g _ ↦ List.mem_toFinset.mpr (List.getElem_mem _))
        (fun g₁ _ g₂ _ heq ↦ hkept_inj g₁ g₂ heq) ?_ (fun _ _ ↦ rfl)
      intro f hf; obtain ⟨j, hj, hfj⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hf)
      exact ⟨⟨j, hj⟩, Finset.mem_univ _, hfj⟩
    rw [show (∑ g : Fin (perturbKeepSched s removed).fleetSize,
        nodeVisits i ((perturbKeepSched s removed).routes g)) =
        ∑ g : Fin keptIdx.length, nodeVisits i ((perturbKeepSched s removed).routes g) from rfl,
      hsum_nv]
    split_ifs with hir
    · simp only [routed, Finset.mem_filter] at hir
      rcases hir with ⟨_, f₀, hf₀, hi₀⟩
      have hi₀_r := ((hs.isDepotPath f₀).mem_pathInterior_iff_of_customer hi).mp hi₀
      rw [Finset.sum_eq_single f₀]
      · exact (nodeVisits_eq_one_iff_of_nodup (hs.nodup f₀)).mpr hi₀_r
      · exact fun f _ hne ↦ nodeVisits_eq_zero_iff.mpr (hs.disjoint_customer_mem hne.symm hi hi₀_r)
      · exact fun hnot ↦ absurd (List.mem_toFinset.mpr hf₀) hnot
    · exact Finset.sum_eq_zero fun f hf ↦ nodeVisits_eq_zero_iff.mpr fun hir_f ↦
        hir (Finset.mem_filter.mpr ⟨hi, f, List.mem_toFinset.mp hf,
          ((hs.isDepotPath f).mem_pathInterior_iff_of_customer hi).mpr hir_f⟩)
  · have hle : fleetCount (perturbKeepSched s removed) k ≤
        (Finset.univ.filter fun f : Fin s.fleetSize ↦ s.fleetType f = k).card := by
      rw [fleetCount_def]
      refine Finset.card_le_card_of_injOn (fun g ↦ keptIdx[g.1]'g.2) (fun g hg ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢; exact hg)
        (fun g₁ _ g₂ _ heq ↦ hkept_inj g₁ g₂ heq)
    exact hle.trans (hs.fleet_le k)
  · refine nodup_flatMap_of_disjoint hrem_nodup
      (fun f _ ↦ ((hs.isDepotPath f).nodup_iff_interior_nodup).mp (hs.nodup f))
      fun f₁ _ f₂ _ hne v hv₁ hv₂ ↦ ?_
    have hvc := (hs.isDepotPath f₁).mem_pathInterior hv₁
    exact hs.disjoint_customer_mem hne hvc
      (((hs.isDepotPath f₁).mem_pathInterior_iff_of_customer hvc).mp hv₁)
      (((hs.isDepotPath f₂).mem_pathInterior_iff_of_customer hvc).mp hv₂)
  · rw [perturbUnroutedList, List.mem_flatMap] at hc
    rcases hc with ⟨f₁, hf₁, hcf₁⟩
    have hc_cust := (hs.isDepotPath f₁).mem_pathInterior hcf₁
    refine ⟨hc_cust, fun hrouted ↦ ?_⟩
    simp only [routed, Finset.mem_filter] at hrouted
    rcases hrouted with ⟨_, f₂, hf₂, hcf₂⟩
    have hf₁_rem : f₁ ∈ removed := by simpa [remIdx] using hf₁
    have hf₂_nrem : f₂ ∉ removed := by simpa [keptIdx] using hf₂
    exact hs.disjoint_customer_mem (fun heq ↦ by subst heq; exact hf₂_nrem hf₁_rem) hc_cust
      (((hs.isDepotPath f₁).mem_pathInterior_iff_of_customer hc_cust).mp hcf₁)
      (((hs.isDepotPath f₂).mem_pathInterior_iff_of_customer hc_cust).mp hcf₂)
  · obtain ⟨f₀, hf₀, _⟩ := hs.existsUnique_route_mem hc
    have hf₀_mid := ((hs.isDepotPath f₀).mem_pathInterior_iff_of_customer hc).mpr hf₀
    by_cases hrm : f₀ ∈ removed
    · exact Or.inr (List.mem_flatMap.mpr ⟨f₀, List.mem_filter.mpr
        ⟨List.mem_finRange f₀, by simpa⟩, hf₀_mid⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hc, f₀, List.mem_filter.mpr
        ⟨List.mem_finRange f₀, by simpa⟩, hf₀_mid⟩)

/-- Under `completeReevrpGraph n` and nonempty fleet when `0 < n`, `perturbSched` preserves
semi-feasibility (`content.tex:620-624`). -/
theorem perturbSched_isSemiFeasible {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n)
    (hfleet : 0 < n → 0 < N.fleetAvail .hybrid + N.fleetAvail .conventional)
    {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    (factor : ℝ) (rcl : ℕ) (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) :
    N.IsSemiFeasible (perturbSched N factor rcl wCost wCap wDur pick s) := by
  rw [perturbSched_def]; dsimp only
  obtain ⟨hpart_s, hpart_u⟩ :=
    perturbKeep_isPartialSchedule_and_partition hs (perturbRemovedRoutes N factor s)
  exact insertUnroutedCustomers_isSemiFeasible hgraph hfleet hpart_s hpart_u rcl wCost wCap wDur
    pick

end Perturbation

end Papers.arxiv_2112_12769
