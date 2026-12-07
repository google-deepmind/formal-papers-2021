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

public import Papers.arxiv_2112_12769.PenalizedEval

/-!
# REEVRP Tabu Search Elementary Moves and `O(n²)` Neighborhood

Formalization of the Section 5 elementary VRP move operators (`1-0 relocate`, `1-1 exchange`,
and `2-opt`, intra-route and inter-route), semi-feasibility preservation, quadratic neighborhood
bound, and concrete demo move witnesses from Subramanyam, Cokyasar, Larson, and Stinson,
*Joint Routing of Conventional and Range-Extended Electric Vehicles in a Large Metropolitan
Network* (`arXiv:2112.12769v2`, `content.tex`).

## Main declarations

- **Depot-route builder & index/route surgery**: `mkDepotRoute`, `dropIdx`,
  `dropRoute`, `updateOneRoute`, `updateTwoRoutes`,
  `isChain_mkDepotRoute_complete`.
- **Six elementary VRP moves (`content.tex:533, 611`)**: `relocateIntra`,
  `relocateInter`, `exchangeIntra`, `exchangeInter`,
  `twoOptIntra`, `twoOptInter`, each preserving `ReevrpNetwork.IsSemiFeasible`
  (both under explicit `IsChain` assumptions and unconditionally on `completeReevrpGraph n`).
- **Complete neighborhood `Ω_M(s)` and quadratic bound (`content.tex:534`)**:
  `intraFinset`, `interFinset`, `reevrpNeighborhood`,
  `isSemiFeasible_of_mem_reevrpNeighborhood`, `card_reevrpNeighborhood_le`.
- **Chicago baseline demo witnesses**: `demo_relocateInter_witness`,
  `demo_twoOptIntra_witness`.

## Source correspondence

- `content.tex`:
  - Section 5 (`\label{sec:heuristic}`, lines 528–534): neighborhood $\Omega_M(R, \kappa)$ of
    intra- and inter-route 1-0 relocate, 1-1 exchange, and 2-opt moves with $|\Omega_M| = O(n^2)$.
  - Section 5.2 (lines 611–614): neighborhood selection and move enumeration.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_12769

/-! ### Depot-route construction and route-array surgeries -/

section DepotRouteAndSurgeries

variable {n : ℕ}

/-- Constructs the depot-to-depot route `0 :: mid ++ [n + 1]` from customer interior `mid`. -/
def mkDepotRoute (n : ℕ) (mid : List (Fin (n + 2))) : List (Fin (n + 2)) :=
  originDepot n :: (mid ++ [destDepot n])

/-- Definitional unfolding of `mkDepotRoute`. -/
lemma mkDepotRoute_def (n : ℕ) (mid : List (Fin (n + 2))) :
    mkDepotRoute n mid = originDepot n :: (mid ++ [destDepot n]) := rfl

@[simp, grind =] theorem pathInterior_mkDepotRoute (n : ℕ) (mid : List (Fin (n + 2))) :
    pathInterior (mkDepotRoute n mid) = mid := by
  rw [mkDepotRoute_def, pathInterior_cons_append_singleton]

@[simp, grind =] theorem head?_mkDepotRoute (n : ℕ) (mid : List (Fin (n + 2))) :
    (mkDepotRoute n mid).head? = some (originDepot n) := rfl

@[simp, grind =] theorem getLast?_mkDepotRoute (n : ℕ) (mid : List (Fin (n + 2))) :
    (mkDepotRoute n mid).getLast? = some (destDepot n) := by
  rw [mkDepotRoute_def, ← List.cons_append,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rfl

@[simp, grind =] theorem length_mkDepotRoute (n : ℕ) (mid : List (Fin (n + 2))) :
    (mkDepotRoute n mid).length = mid.length + 2 := by
  rw [mkDepotRoute_def, List.length_cons, List.length_append, List.length_singleton]

/-- Characterization of when `mkDepotRoute n mid` is a depot path in `N`. -/
theorem mkDepotRoute_isDepotPath_iff (N : ReevrpNetwork n) (mid : List (Fin (n + 2))) :
    N.IsDepotPath (mkDepotRoute n mid) ↔
      mid ≠ [] ∧ (∀ v ∈ mid, v ∈ customerNodes n) ∧ (mkDepotRoute n mid).IsChain N.graph.Adj := by
  rw [ReevrpNetwork.isDepotPath_iff, length_mkDepotRoute, head?_mkDepotRoute, getLast?_mkDepotRoute,
    pathInterior_mkDepotRoute]
  refine ⟨fun ⟨hlen, _, _, hcust, hchain⟩ ↦ ⟨?_, hcust, hchain⟩,
    fun ⟨hne, hcust, hchain⟩ ↦ ⟨?_, rfl, rfl, hcust, hchain⟩⟩
  · intro hnil; subst hnil; simp at hlen
  · have hpos : 0 < mid.length := List.length_pos_of_ne_nil hne; omega

/-- When all vertices of `mid` are customers, `mkDepotRoute n mid` is `Nodup` iff `mid` is. -/
theorem nodup_mkDepotRoute_iff {mid : List (Fin (n + 2))}
    (hcust : ∀ v ∈ mid, v ∈ customerNodes n) :
    (mkDepotRoute n mid).Nodup ↔ mid.Nodup := by
  have ho : originDepot n ∉ mid := fun h ↦
    originDepot_not_mem_customerNodes n (hcust (originDepot n) h)
  have hd : destDepot n ∉ mid := fun h ↦
    destDepot_not_mem_customerNodes n (hcust (destDepot n) h)
  rw [mkDepotRoute_def, List.nodup_cons, List.nodup_append]
  simp only [List.mem_append, List.mem_singleton, not_or, List.nodup_singleton, and_true,
    ho, not_false_eq_true, originDepot_ne_destDepot, true_and]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun a ha b hb heq ↦ hd (by simp_all)⟩⟩

/-- For any customer node `i`, `nodeVisits i (mkDepotRoute n mid)` equals `mid.count i`. -/
theorem nodeVisits_mkDepotRoute_of_customer {i : Fin (n + 2)} (hi : i ∈ customerNodes n)
    (mid : List (Fin (n + 2))) :
    nodeVisits i (mkDepotRoute n mid) = mid.count i := by
  have hne := mem_customerNodes_iff.mp hi
  rw [mkDepotRoute_def, nodeVisits_cons, nodeVisits_append, nodeVisits_cons, nodeVisits_nil,
    nodeVisits_def]
  simp [hne.1.symm, hne.2.symm]

private lemma isChain_complete_of_nodup_ne_origin :
    ∀ {l : List (Fin (n + 2))}, l.Nodup → (∀ v ∈ l, v ≠ originDepot n) →
      l.IsChain (completeReevrpGraph n).Adj
  | [], _, _ => .nil
  | [_], _, _ => .singleton _
  | a :: b :: t, hnodup, hne => by
    rw [List.nodup_cons] at hnodup
    have hab : a ≠ b := fun h ↦ hnodup.1 (h ▸ List.mem_cons_self)
    have hao : a ≠ originDepot n := hne a List.mem_cons_self
    have hadj : (completeReevrpGraph n).Adj a b := by
      rw [completeReevrpGraph_adj]; exact ⟨hab, fun h ↦ hao h.1⟩
    exact .cons_cons hadj (isChain_complete_of_nodup_ne_origin hnodup.2
      fun v hv ↦ hne v (List.mem_cons_of_mem a hv))

/-- On `completeReevrpGraph n`, any nonempty duplicate-free customer list forms a valid chain. -/
theorem isChain_mkDepotRoute_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {mid : List (Fin (n + 2))}
    (hne : mid ≠ []) (hnodup : mid.Nodup) (hcust : ∀ v ∈ mid, v ∈ customerNodes n) :
    (mkDepotRoute n mid).IsChain N.graph.Adj := by
  rw [hgraph]
  have hp_nodup : (mkDepotRoute n mid).Nodup := (nodup_mkDepotRoute_iff hcust).mpr hnodup
  rw [mkDepotRoute_def] at hp_nodup ⊢
  rcases mid with _ | ⟨x, t⟩
  · exact (hne rfl).elim
  · have hx : x ∈ customerNodes n := hcust x List.mem_cons_self
    have h0x : (completeReevrpGraph n).Adj (originDepot n) x := by
      rw [completeReevrpGraph_adj]
      exact ⟨(mem_customerNodes_iff.mp hx).1.symm, fun h ↦ (mem_customerNodes_iff.mp hx).2 h.2⟩
    have htail_nodup : ((x :: t) ++ [destDepot n]).Nodup := (List.nodup_cons.mp hp_nodup).2
    have htail_ne : ∀ v ∈ (x :: t) ++ [destDepot n], v ≠ originDepot n := by
      intro v hv
      rcases List.mem_append.mp hv with hv_mid | hv_dest
      · exact (mem_customerNodes_iff.mp (hcust v hv_mid)).1
      · rw [List.mem_singleton] at hv_dest; exact hv_dest ▸ destDepot_ne_originDepot n
    exact .cons_cons h0x (isChain_complete_of_nodup_ne_origin htail_nodup htail_ne)

/-- Order-preserving embedding `Fin (F - 1) → Fin F` skipping index `fDrop`. -/
def dropIdx {F : ℕ} (fDrop : Fin F) (g : Fin (F - 1)) : Fin F :=
  if g.1 < fDrop.1 then ⟨g.1, by omega⟩ else ⟨g.1 + 1, by omega⟩

/-- Definitional unfolding of `dropIdx`. -/
lemma dropIdx_def {F : ℕ} (fDrop : Fin F) (g : Fin (F - 1)) :
    dropIdx fDrop g = if g.1 < fDrop.1 then ⟨g.1, by omega⟩ else ⟨g.1 + 1, by omega⟩ := rfl

private lemma dropIdx_injective {F : ℕ} (fDrop : Fin F) : Function.Injective (dropIdx fDrop) := by
  intro g₁ g₂ heq
  rw [dropIdx_def, dropIdx_def] at heq
  split_ifs at heq with h₁ h₂ h₂
  · exact Fin.ext (by simpa using congrArg Fin.val heq)
  · exfalso; have hv := congrArg Fin.val heq; dsimp at hv; omega
  · exfalso; have hv := congrArg Fin.val heq; dsimp at hv; omega
  · exact Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega)

private lemma dropIdx_ne {F : ℕ} (fDrop : Fin F) (g : Fin (F - 1)) : dropIdx fDrop g ≠ fDrop := by
  rw [dropIdx_def]
  split_ifs <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp at hv <;> omega

private lemma image_dropIdx {F : ℕ} (fDrop : Fin F) :
    Finset.univ.image (dropIdx fDrop) = Finset.univ.erase fDrop := by
  ext f
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨dropIdx_ne fDrop g, trivial⟩
  · rintro ⟨hf, _⟩
    have hne : f.1 ≠ fDrop.1 := fun he ↦ hf (Fin.ext he)
    by_cases hlt : f.1 < fDrop.1
    · refine ⟨⟨f.1, by omega⟩, ?_⟩
      rw [dropIdx_def]; split_ifs with h
      · rfl
      · exfalso; exact h hlt
    · refine ⟨⟨f.1 - 1, by omega⟩, ?_⟩
      rw [dropIdx_def]; split_ifs with h
      · exfalso; dsimp at h; omega
      · ext; dsimp; omega

private lemma sum_dropIdx_add_self {F : ℕ} (fDrop : Fin F) (h : Fin F → ℕ) :
    (∑ g : Fin (F - 1), h (dropIdx fDrop g)) + h fDrop = ∑ f : Fin F, h f := by
  have h1 : (∑ g : Fin (F - 1), h (dropIdx fDrop g)) =
      ∑ f ∈ Finset.univ.erase fDrop, h f := by
    rw [← image_dropIdx fDrop, Finset.sum_image (fun a _ b _ hab ↦ dropIdx_injective fDrop hab)]
  rw [h1, add_comm]
  exact Finset.add_sum_erase Finset.univ h (Finset.mem_univ fDrop)

/-- Drops route `fDrop` from schedule `s` while updating `fKeep` to `rKeep'`. -/
def dropRoute (s : ReevrpSchedule n) (fDrop fKeep : Fin s.fleetSize)
    (rKeep' : List (Fin (n + 2))) : ReevrpSchedule n where
  fleetSize := s.fleetSize - 1
  routes g :=
    let f := dropIdx fDrop g
    if f = fKeep then rKeep' else s.routes f
  fleetType g := s.fleetType (dropIdx fDrop g)

/-- Definitional unfolding of `dropRoute`. -/
lemma dropRoute_def (s : ReevrpSchedule n) (fDrop fKeep : Fin s.fleetSize)
    (rKeep' : List (Fin (n + 2))) :
    dropRoute s fDrop fKeep rKeep' =
      ⟨s.fleetSize - 1,
        fun g ↦ if dropIdx fDrop g = fKeep then rKeep' else s.routes (dropIdx fDrop g),
        fun g ↦ s.fleetType (dropIdx fDrop g)⟩ := rfl

/-- Replaces route `f₀` of `s` with `mkDepotRoute n mid'`. -/
def updateOneRoute (s : ReevrpSchedule n) (f₀ : Fin s.fleetSize)
    (mid' : List (Fin (n + 2))) : ReevrpSchedule n where
  fleetSize := s.fleetSize
  routes f := if f = f₀ then mkDepotRoute n mid' else s.routes f
  fleetType := s.fleetType

/-- Definitional unfolding of `updateOneRoute`. -/
lemma updateOneRoute_def (s : ReevrpSchedule n) (f₀ : Fin s.fleetSize)
    (mid' : List (Fin (n + 2))) :
    updateOneRoute s f₀ mid' =
      ⟨s.fleetSize, fun f ↦ if f = f₀ then mkDepotRoute n mid' else s.routes f, s.fleetType⟩ :=
  rfl

/-- Replaces routes `f₁, f₂` with `mkDepotRoute n mid₁'` and `mkDepotRoute n mid₂'`, dropping
either route when its new customer interior is empty. -/
def updateTwoRoutes (s : ReevrpSchedule n) (f₁ f₂ : Fin s.fleetSize)
    (mid₁' mid₂' : List (Fin (n + 2))) : ReevrpSchedule n :=
  if mid₁'.isEmpty then dropRoute s f₁ f₂ (mkDepotRoute n mid₂')
  else if mid₂'.isEmpty then dropRoute s f₂ f₁ (mkDepotRoute n mid₁')
  else
    { fleetSize := s.fleetSize
      routes := fun f ↦
        if f = f₁ then mkDepotRoute n mid₁'
        else if f = f₂ then mkDepotRoute n mid₂'
        else s.routes f
      fleetType := s.fleetType }

/-- Definitional unfolding of `updateTwoRoutes`. -/
lemma updateTwoRoutes_def (s : ReevrpSchedule n) (f₁ f₂ : Fin s.fleetSize)
    (mid₁' mid₂' : List (Fin (n + 2))) :
    updateTwoRoutes s f₁ f₂ mid₁' mid₂' =
      if mid₁'.isEmpty then dropRoute s f₁ f₂ (mkDepotRoute n mid₂')
      else if mid₂'.isEmpty then dropRoute s f₂ f₁ (mkDepotRoute n mid₁')
      else
        { fleetSize := s.fleetSize
          routes := fun f ↦
            if f = f₁ then mkDepotRoute n mid₁'
            else if f = f₂ then mkDepotRoute n mid₂'
            else s.routes f
          fleetType := s.fleetType } := rfl

private lemma isChain_of_schedule_eq {N : ReevrpNetwork n} {s₁ s₂ : ReevrpSchedule n}
    (heq : s₁ = s₂) (h : ∀ g : Fin s₁.fleetSize, (s₁.routes g).IsChain N.graph.Adj) :
    ∀ g : Fin s₂.fleetSize, (s₂.routes g).IsChain N.graph.Adj := by
  subst heq; exact h

private lemma isSemiFeasible_updateOneRoute {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) (f₀ : Fin s.fleetSize) {mid' : List (Fin (n + 2))}
    (hperm : mid'.Perm (pathInterior (s.routes f₀)))
    (hchain : (mkDepotRoute n mid').IsChain N.graph.Adj) :
    N.IsSemiFeasible (updateOneRoute s f₀ mid') := by
  have hcust' : ∀ v ∈ mid', v ∈ customerNodes n := fun v hv ↦
    (hs.isDepotPath f₀).mem_pathInterior (hperm.mem_iff.mp hv)
  have hne' : mid' ≠ [] := by
    intro hnil; have hlen := hperm.length_eq; rw [hnil, List.length_nil] at hlen
    exact (hs.isDepotPath f₀).pathInterior_ne_nil (List.length_eq_zero_iff.mp hlen.symm)
  have hnodup' :=
    hperm.nodup_iff.mpr (((hs.isDepotPath f₀).nodup_iff_interior_nodup).mp (hs.nodup f₀))
  have hdp' := (mkDepotRoute_isDepotPath_iff N mid').mpr ⟨hne', hcust', hchain⟩
  have hrn' := (nodup_mkDepotRoute_iff hcust').mpr hnodup'
  refine ReevrpNetwork.isSemiFeasible_iff.mpr ⟨fun g ↦ ?_, fun i hi ↦ ?_, hs.fleet_le⟩
  · dsimp only [updateOneRoute]; split_ifs
    · exact ⟨hdp', hrn'⟩
    · exact ⟨hs.isDepotPath g, hs.nodup g⟩
  · have hnv : nodeVisits i (mkDepotRoute n mid') = nodeVisits i (s.routes f₀) := by
      rw [nodeVisits_mkDepotRoute_of_customer hi, hperm.count_eq]
      conv_rhs => rw [(hs.isDepotPath f₀).eq_cons_append_singleton]
      rw [← mkDepotRoute_def, nodeVisits_mkDepotRoute_of_customer hi]
    let R' : Fin s.fleetSize → List (Fin (n + 2)) :=
      fun f ↦ if f = f₀ then mkDepotRoute n mid' else s.routes f
    have h1 := Finset.add_sum_erase Finset.univ (fun g ↦ nodeVisits i (R' g)) (Finset.mem_univ f₀)
    have h2 := Finset.add_sum_erase Finset.univ
      (fun g ↦ nodeVisits i (s.routes g)) (Finset.mem_univ f₀)
    have hcongr : (∑ g ∈ Finset.univ.erase f₀, nodeVisits i (R' g)) =
        ∑ g ∈ Finset.univ.erase f₀, nodeVisits i (s.routes g) :=
      Finset.sum_congr rfl fun g hg ↦ by simp [R', Finset.ne_of_mem_erase hg]
    have hself : R' f₀ = mkDepotRoute n mid' := by simp [R']
    have htot := hs.sum_nodeVisits_eq_one hi
    rw [hself, hnv, hcongr] at h1
    change (∑ g : Fin s.fleetSize, nodeVisits i (R' g)) = 1
    linarith

private lemma isSemiFeasible_of_updateOneRoute_chains {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) (f₀ : Fin s.fleetSize) {mid' : List (Fin (n + 2))}
    (hperm : mid'.Perm (pathInterior (s.routes f₀)))
    (hchain : ∀ g : Fin (updateOneRoute s f₀ mid').fleetSize,
      ((updateOneRoute s f₀ mid').routes g).IsChain N.graph.Adj) :
    N.IsSemiFeasible (updateOneRoute s f₀ mid') :=
  isSemiFeasible_updateOneRoute hs f₀ hperm (by simpa [updateOneRoute] using hchain f₀)

private lemma disjoint_interiors_nodup {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) {f₁ f₂ : Fin s.fleetSize} (hf : f₁ ≠ f₂) :
    (pathInterior (s.routes f₁) ++ pathInterior (s.routes f₂)).Nodup := by
  have hn₁ := ((hs.isDepotPath f₁).nodup_iff_interior_nodup).mp (hs.nodup f₁)
  have hn₂ := ((hs.isDepotPath f₂).nodup_iff_interior_nodup).mp (hs.nodup f₂)
  refine List.nodup_append.mpr ⟨hn₁, hn₂, fun v₁ hv₁ v₂ hv₂ heq ↦ ?_⟩
  subst heq
  have hvc := (hs.isDepotPath f₁).mem_pathInterior hv₁
  exact hs.disjoint_customer_mem hf hvc
    (((hs.isDepotPath f₁).mem_pathInterior_iff_of_customer hvc).mp hv₁)
    (((hs.isDepotPath f₂).mem_pathInterior_iff_of_customer hvc).mp hv₂)

private lemma dropRoute_isSemiFeasible {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) {fDrop fKeep : Fin s.fleetSize} (hf : fDrop ≠ fKeep)
    {midKeep' : List (Fin (n + 2))} (hne : midKeep' ≠ [])
    (hperm : midKeep'.Perm (pathInterior (s.routes fKeep) ++ pathInterior (s.routes fDrop)))
    (hchain : (mkDepotRoute n midKeep').IsChain N.graph.Adj) :
    N.IsSemiFeasible (dropRoute s fDrop fKeep (mkDepotRoute n midKeep')) := by
  have hnodup' := hperm.nodup_iff.mpr (disjoint_interiors_nodup hs hf.symm)
  have hcust' : ∀ v ∈ midKeep', v ∈ customerNodes n := fun v hv ↦ by
    rcases List.mem_append.mp (hperm.mem_iff.mp hv) with h1 | h2
    · exact (hs.isDepotPath fKeep).mem_pathInterior h1
    · exact (hs.isDepotPath fDrop).mem_pathInterior h2
  have hdp' := (mkDepotRoute_isDepotPath_iff N midKeep').mpr ⟨hne, hcust', hchain⟩
  have hrn' := (nodup_mkDepotRoute_iff hcust').mpr hnodup'
  refine ReevrpNetwork.isSemiFeasible_iff.mpr ⟨fun g ↦ ?_, fun i hi ↦ ?_, fun k ↦ ?_⟩
  · dsimp only [dropRoute]; split_ifs
    · exact ⟨hdp', hrn'⟩
    · exact ⟨hs.isDepotPath _, hs.nodup _⟩
  · have hnv : nodeVisits i (mkDepotRoute n midKeep') =
        nodeVisits i (s.routes fKeep) + nodeVisits i (s.routes fDrop) := by
      rw [nodeVisits_mkDepotRoute_of_customer hi, hperm.count_eq, List.count_append]
      conv_rhs =>
        rw [(hs.isDepotPath fKeep).eq_cons_append_singleton,
          (hs.isDepotPath fDrop).eq_cons_append_singleton]
      rw [← mkDepotRoute_def, ← mkDepotRoute_def,
        nodeVisits_mkDepotRoute_of_customer hi, nodeVisits_mkDepotRoute_of_customer hi]
    let hfn : Fin s.fleetSize → ℕ :=
      fun f ↦ nodeVisits i (if f = fKeep then mkDepotRoute n midKeep' else s.routes f)
    have hsplit := sum_dropIdx_add_self fDrop hfn
    have hdrop : hfn fDrop = nodeVisits i (s.routes fDrop) := by simp [hfn, hf]
    have h1 := Finset.add_sum_erase Finset.univ hfn (Finset.mem_univ fKeep)
    have h2 := Finset.add_sum_erase Finset.univ
      (fun f ↦ nodeVisits i (s.routes f)) (Finset.mem_univ fKeep)
    have hcongr : (∑ f ∈ Finset.univ.erase fKeep, hfn f) =
        ∑ f ∈ Finset.univ.erase fKeep, nodeVisits i (s.routes f) :=
      Finset.sum_congr rfl fun f hf' ↦ by simp [hfn, Finset.ne_of_mem_erase hf']
    have hkeep : hfn fKeep = nodeVisits i (mkDepotRoute n midKeep') := by simp [hfn]
    have htot := hs.sum_nodeVisits_eq_one hi
    change (∑ g : Fin (s.fleetSize - 1), hfn (dropIdx fDrop g)) = 1
    omega
  · have hle : (Finset.univ.filter fun g : Fin (s.fleetSize - 1) ↦
        s.fleetType (dropIdx fDrop g) = k).card ≤
        (Finset.univ.filter fun f : Fin s.fleetSize ↦ s.fleetType f = k).card :=
      Finset.card_le_card_of_injOn (dropIdx fDrop)
        (fun g hg ↦ by simpa [dropRoute] using hg)
        (fun g₁ _ g₂ _ heq ↦ dropIdx_injective fDrop heq)
    exact hle.trans (hs.fleet_le k)

private lemma isSemiFeasible_updateTwoRoutes {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) {f₁ f₂ : Fin s.fleetSize} (hf : f₁ ≠ f₂)
    {mid₁' mid₂' : List (Fin (n + 2))}
    (hperm : (mid₁' ++ mid₂').Perm (pathInterior (s.routes f₁) ++ pathInterior (s.routes f₂)))
    (hnonempty : mid₁' ≠ [] ∨ mid₂' ≠ [])
    (hchain₁ : mid₁' ≠ [] → (mkDepotRoute n mid₁').IsChain N.graph.Adj)
    (hchain₂ : mid₂' ≠ [] → (mkDepotRoute n mid₂').IsChain N.graph.Adj) :
    N.IsSemiFeasible (updateTwoRoutes s f₁ f₂ mid₁' mid₂') := by
  rw [updateTwoRoutes_def]; split_ifs with h1 h2
  · have hnil₁ : mid₁' = [] := List.isEmpty_iff.mp h1
    have hne₂ := hnonempty.resolve_left (not_not.mpr hnil₁)
    have hperm₂ : mid₂'.Perm (pathInterior (s.routes f₂) ++ pathInterior (s.routes f₁)) := by
      simpa [hnil₁] using hperm.trans List.perm_append_comm
    exact dropRoute_isSemiFeasible hs hf hne₂ hperm₂ (hchain₂ hne₂)
  · have hne₁ : mid₁' ≠ [] := fun hz ↦ h1 (by simp [hz])
    have hnil₂ : mid₂' = [] := List.isEmpty_iff.mp h2
    have hperm₁ : mid₁'.Perm (pathInterior (s.routes f₁) ++ pathInterior (s.routes f₂)) := by
      simpa [hnil₂] using hperm
    exact dropRoute_isSemiFeasible hs hf.symm hne₁ hperm₁ (hchain₁ hne₁)
  · have hne₁ : mid₁' ≠ [] := fun hz ↦ h1 (by simp [hz])
    have hne₂ : mid₂' ≠ [] := fun hz ↦ h2 (by simp [hz])
    have hcomb_nodup := hperm.nodup_iff.mpr (disjoint_interiors_nodup hs hf)
    have hcust_comb : ∀ v ∈ mid₁' ++ mid₂', v ∈ customerNodes n := fun v hv ↦ by
      rcases List.mem_append.mp (hperm.mem_iff.mp hv) with ha | hb
      · exact (hs.isDepotPath f₁).mem_pathInterior ha
      · exact (hs.isDepotPath f₂).mem_pathInterior hb
    have hcust₁ : ∀ v ∈ mid₁', v ∈ customerNodes n :=
      fun v hv ↦ hcust_comb v (List.mem_append_left _ hv)
    have hcust₂ : ∀ v ∈ mid₂', v ∈ customerNodes n :=
      fun v hv ↦ hcust_comb v (List.mem_append_right _ hv)
    have hdp₁ := (mkDepotRoute_isDepotPath_iff N mid₁').mpr ⟨hne₁, hcust₁, hchain₁ hne₁⟩
    have hdp₂ := (mkDepotRoute_isDepotPath_iff N mid₂').mpr ⟨hne₂, hcust₂, hchain₂ hne₂⟩
    have hrn₁ := (nodup_mkDepotRoute_iff hcust₁).mpr (List.nodup_append.mp hcomb_nodup).1
    have hrn₂ := (nodup_mkDepotRoute_iff hcust₂).mpr (List.nodup_append.mp hcomb_nodup).2.1
    refine ReevrpNetwork.isSemiFeasible_iff.mpr ⟨fun g ↦ ?_, fun i hi ↦ ?_, hs.fleet_le⟩
    · dsimp only; split_ifs
      · exact ⟨hdp₁, hrn₁⟩
      · exact ⟨hdp₂, hrn₂⟩
      · exact ⟨hs.isDepotPath g, hs.nodup g⟩
    · have hnv : nodeVisits i (mkDepotRoute n mid₁') + nodeVisits i (mkDepotRoute n mid₂') =
          nodeVisits i (s.routes f₁) + nodeVisits i (s.routes f₂) := by
        rw [nodeVisits_mkDepotRoute_of_customer hi, nodeVisits_mkDepotRoute_of_customer hi,
          ← List.count_append, hperm.count_eq, List.count_append]
        conv_rhs =>
          rw [(hs.isDepotPath f₁).eq_cons_append_singleton,
            (hs.isDepotPath f₂).eq_cons_append_singleton]
        rw [← mkDepotRoute_def, ← mkDepotRoute_def,
          nodeVisits_mkDepotRoute_of_customer hi, nodeVisits_mkDepotRoute_of_customer hi]
      let R' : Fin s.fleetSize → List (Fin (n + 2)) := fun g ↦
        if g = f₁ then mkDepotRoute n mid₁'
        else if g = f₂ then mkDepotRoute n mid₂' else s.routes g
      have hf₂_mem : f₂ ∈ Finset.univ.erase f₁ :=
        Finset.mem_erase.mpr ⟨hf.symm, Finset.mem_univ f₂⟩
      have h1s := Finset.add_sum_erase Finset.univ
        (fun g ↦ nodeVisits i (R' g)) (Finset.mem_univ f₁)
      have h1b := Finset.add_sum_erase (Finset.univ.erase f₁)
        (fun g ↦ nodeVisits i (R' g)) hf₂_mem
      have h2s := Finset.add_sum_erase Finset.univ
        (fun g ↦ nodeVisits i (s.routes g)) (Finset.mem_univ f₁)
      have h2b := Finset.add_sum_erase (Finset.univ.erase f₁)
        (fun g ↦ nodeVisits i (s.routes g)) hf₂_mem
      have hcongr : (∑ g ∈ (Finset.univ.erase f₁).erase f₂, nodeVisits i (R' g)) =
          ∑ g ∈ (Finset.univ.erase f₁).erase f₂, nodeVisits i (s.routes g) :=
        Finset.sum_congr rfl fun g hg ↦ by
          simp [R', Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg), Finset.ne_of_mem_erase hg]
      have hRf₁ : R' f₁ = mkDepotRoute n mid₁' := by simp [R']
      have hRf₂ : R' f₂ = mkDepotRoute n mid₂' := by simp [R', hf.symm]
      rw [hRf₁] at h1s; rw [hRf₂, hcongr] at h1b
      change (∑ g : Fin s.fleetSize, nodeVisits i (R' g)) = 1
      linarith [hs.sum_nodeVisits_eq_one hi]

private lemma isSemiFeasible_of_updateTwoRoutes_chains {N : ReevrpNetwork n}
    {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s) {f₁ f₂ : Fin s.fleetSize} (hf : f₁ ≠ f₂)
    {mid₁' mid₂' : List (Fin (n + 2))}
    (hperm : (mid₁' ++ mid₂').Perm (pathInterior (s.routes f₁) ++ pathInterior (s.routes f₂)))
    (hnonempty : mid₁' ≠ [] ∨ mid₂' ≠ [])
    (hchain : ∀ g : Fin (updateTwoRoutes s f₁ f₂ mid₁' mid₂').fleetSize,
      ((updateTwoRoutes s f₁ f₂ mid₁' mid₂').routes g).IsChain N.graph.Adj) :
    N.IsSemiFeasible (updateTwoRoutes s f₁ f₂ mid₁' mid₂') := by
  refine isSemiFeasible_updateTwoRoutes hs hf hperm hnonempty ?_ ?_
  · intro hne₁
    have h1 : mid₁'.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne₁
    by_cases h2e : mid₂' = []
    · have h2 : mid₂'.isEmpty = true := List.isEmpty_iff.mpr h2e
      have heq : updateTwoRoutes s f₁ f₂ mid₁' mid₂' =
          dropRoute s f₂ f₁ (mkDepotRoute n mid₁') := by simp [updateTwoRoutes_def, h1, h2]
      have hch := isChain_of_schedule_eq heq hchain
      obtain ⟨g, _, hg⟩ := Finset.mem_image.mp (image_dropIdx f₂ ▸
        Finset.mem_erase.mpr ⟨hf, Finset.mem_univ f₁⟩)
      simpa [dropRoute, hg] using hch g
    · have h2 : mid₂'.isEmpty = false := List.isEmpty_eq_false_iff.mpr h2e
      have heq : updateTwoRoutes s f₁ f₂ mid₁' mid₂' =
          ⟨s.fleetSize, fun f ↦ if f = f₁ then mkDepotRoute n mid₁'
            else if f = f₂ then mkDepotRoute n mid₂' else s.routes f, s.fleetType⟩ := by
        simp [updateTwoRoutes_def, h1, h2]
      simpa using (isChain_of_schedule_eq heq hchain) f₁
  · intro hne₂
    have h2 : mid₂'.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne₂
    by_cases h1e : mid₁' = []
    · have h1 : mid₁'.isEmpty = true := List.isEmpty_iff.mpr h1e
      have heq : updateTwoRoutes s f₁ f₂ mid₁' mid₂' =
          dropRoute s f₁ f₂ (mkDepotRoute n mid₂') := by simp [updateTwoRoutes_def, h1]
      have hch := isChain_of_schedule_eq heq hchain
      obtain ⟨g, _, hg⟩ := Finset.mem_image.mp (image_dropIdx f₁ ▸
        Finset.mem_erase.mpr ⟨hf.symm, Finset.mem_univ f₂⟩)
      simpa [dropRoute, hg] using hch g
    · have h1 : mid₁'.isEmpty = false := List.isEmpty_eq_false_iff.mpr h1e
      have heq : updateTwoRoutes s f₁ f₂ mid₁' mid₂' =
          ⟨s.fleetSize, fun f ↦ if f = f₁ then mkDepotRoute n mid₁'
            else if f = f₂ then mkDepotRoute n mid₂' else s.routes f, s.fleetType⟩ := by
        simp [updateTwoRoutes_def, h1, h2]
      simpa [hf.symm] using (isChain_of_schedule_eq heq hchain) f₂

end DepotRouteAndSurgeries

/-! ### Six elementary VRP moves and semi-feasibility preservation -/

section ElementaryMoves

variable {n : ℕ}

private lemma perm_cons_eraseIdx {α : Type*} :
    ∀ (l : List α) {i : ℕ} (hi : i < l.length), (l[i] :: l.eraseIdx i).Perm l
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp
  | a :: t, i + 1, hi => by
    let hi' := Nat.lt_of_succ_lt_succ hi
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    exact (List.Perm.swap a (t[i]'hi') (t.eraseIdx i)).trans ((perm_cons_eraseIdx t hi').cons a)

private lemma count_list_set {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (k : ℕ) (y a : α) (hk : k < l.length),
      (l.set k y).count a + (if l[k]'hk = a then 1 else 0) =
        l.count a + (if y = a then 1 else 0)
  | [], _, _, _, hk => by simp at hk
  | _ :: _, 0, _, _, _ => by
    simp only [List.set_cons_zero, List.count_cons, List.getElem_cons_zero, beq_iff_eq]
    split_ifs <;> omega
  | _ :: t, k + 1, y, a, hk => by
    have ih := count_list_set t k y a (Nat.succ_lt_succ_iff.mp hk)
    simp only [List.set_cons_succ, List.count_cons, List.getElem_cons_succ, beq_iff_eq] at ih ⊢
    omega

private lemma perm_swapIdx {α : Type*} (l : List α) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) : ((l.set i l[j]).set j l[i]).Perm l := by
  classical
  refine List.perm_iff_count.mpr fun a ↦ ?_
  have hc1 := count_list_set l i l[j] a hi
  have hj1 : j < (l.set i l[j]).length := by simpa using hj
  have hc2 := count_list_set (l.set i l[j]) j l[i] a hj1
  have hget : (l.set i l[j])[j]'hj1 = l[j] := by by_cases hij : i = j <;> simp [hij]
  rw [hget] at hc2
  omega

private lemma perm_set_append {α : Type*} (l₁ l₂ : List α) {i j : ℕ}
    (hi : i < l₁.length) (hj : j < l₂.length) :
    (l₁.set i l₂[j] ++ l₂.set j l₁[i]).Perm (l₁ ++ l₂) := by
  classical
  refine List.perm_iff_count.mpr fun a ↦ ?_
  have hc1 := count_list_set l₁ i l₂[j] a hi
  have hc2 := count_list_set l₂ j l₁[i] a hj
  rw [List.count_append, List.count_append]
  omega

private lemma perm_reverseSlice {α : Type*} (l : List α) {i j : ℕ} (hij : i ≤ j) :
    (l.take i ++ ((l.drop i).take (j + 1 - i)).reverse ++ l.drop (j + 1)).Perm l := by
  have htake : l.take i ++ (l.drop i).take (j + 1 - i) = l.take (j + 1) := by
    rw [← List.take_add (l := l), show i + (j + 1 - i) = j + 1 by omega]
  have hsplit : l.take i ++ (l.drop i).take (j + 1 - i) ++ l.drop (j + 1) = l := by
    rw [htake, List.take_append_drop]
  calc (l.take i ++ ((l.drop i).take (j + 1 - i)).reverse ++ l.drop (j + 1)).Perm
        (l.take i ++ (l.drop i).take (j + 1 - i) ++ l.drop (j + 1)) :=
      ((List.reverse_perm _).append_left _).append_right _
    _ = l := hsplit

private lemma perm_twoOptSplit {α : Type*} (l₁ l₂ : List α) (i j : ℕ) :
    ((l₁.take i ++ l₂.drop j) ++ (l₂.take j ++ l₁.drop i)).Perm (l₁ ++ l₂) := by
  classical
  refine List.perm_iff_count.mpr fun a ↦ ?_
  have h1 : l₁.count a = (l₁.take i).count a + (l₁.drop i).count a := by
    rw [← List.count_append, List.take_append_drop]
  have h2 : l₂.count a = (l₂.take j).count a + (l₂.drop j).count a := by
    rw [← List.count_append, List.take_append_drop]
  simp only [List.count_append]
  omega

private lemma perm_relocateIntra (mid : List (Fin (n + 2))) {i j : ℕ}
    (hi : i < mid.length) (hj : j < mid.length) :
    ((mid.eraseIdx i).insertIdx j mid[i]).Perm mid := by
  have hj_le : j ≤ (mid.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
  exact (List.perm_insertIdx mid[i] (mid.eraseIdx i) hj_le).trans (perm_cons_eraseIdx mid hi)

private lemma perm_relocateInter (mid₁ mid₂ : List (Fin (n + 2))) {i j : ℕ}
    (hi : i < mid₁.length) (hj : j ≤ mid₂.length) :
    (mid₁.eraseIdx i ++ mid₂.insertIdx j mid₁[i]).Perm (mid₁ ++ mid₂) :=
  ((List.perm_insertIdx mid₁[i] mid₂ hj).append_left _).trans
    (List.perm_middle.trans ((perm_cons_eraseIdx mid₁ hi).append_right _))

/-- Intra-route 1-0 relocate move: removes customer `i` from route `f` and reinserts it at
position `j`. -/
def relocateIntra (s : ReevrpSchedule n) (f : Fin s.fleetSize) (i j : ℕ) : ReevrpSchedule n :=
  let mid := pathInterior (s.routes f)
  if hi : i < mid.length then
    if j < mid.length then updateOneRoute s f ((mid.eraseIdx i).insertIdx j mid[i]) else s
  else s

/-- Definitional unfolding of `relocateIntra`. -/
lemma relocateIntra_def (s : ReevrpSchedule n) (f : Fin s.fleetSize) (i j : ℕ) :
    relocateIntra s f i j =
      let mid := pathInterior (s.routes f)
      if hi : i < mid.length then
        if j < mid.length then updateOneRoute s f ((mid.eraseIdx i).insertIdx j mid[i]) else s
      else s := rfl

/-- Inter-route 1-0 relocate move: removes customer `i` from `f₁` and inserts it at position `j`
of `f₂ ≠ f₁`, dropping `f₁` if emptied. -/
def relocateInter (s : ReevrpSchedule n) (f₁ f₂ : Fin s.fleetSize) (i j : ℕ) :
    ReevrpSchedule n :=
  let mid₁ := pathInterior (s.routes f₁)
  let mid₂ := pathInterior (s.routes f₂)
  if h : f₁ ≠ f₂ ∧ i < mid₁.length ∧ j ≤ mid₂.length then
    updateTwoRoutes s f₁ f₂ (mid₁.eraseIdx i) (mid₂.insertIdx j mid₁[i])
  else s

/-- Definitional unfolding of `relocateInter`. -/
lemma relocateInter_def (s : ReevrpSchedule n) (f₁ f₂ : Fin s.fleetSize) (i j : ℕ) :
    relocateInter s f₁ f₂ i j =
      let mid₁ := pathInterior (s.routes f₁)
      let mid₂ := pathInterior (s.routes f₂)
      if h : f₁ ≠ f₂ ∧ i < mid₁.length ∧ j ≤ mid₂.length then
        updateTwoRoutes s f₁ f₂ (mid₁.eraseIdx i) (mid₂.insertIdx j mid₁[i])
      else s := rfl

/-- Intra-route 1-1 exchange move: swaps customers at positions `i` and `j` on route `f`. -/
def exchangeIntra (s : ReevrpSchedule n) (f : Fin s.fleetSize) (i j : ℕ) : ReevrpSchedule n :=
  let mid := pathInterior (s.routes f)
  if h : i < mid.length ∧ j < mid.length then
    updateOneRoute s f ((mid.set i mid[j]).set j mid[i])
  else s

/-- Definitional unfolding of `exchangeIntra`. -/
lemma exchangeIntra_def (s : ReevrpSchedule n) (f : Fin s.fleetSize) (i j : ℕ) :
    exchangeIntra s f i j =
      let mid := pathInterior (s.routes f)
      if h : i < mid.length ∧ j < mid.length then
        updateOneRoute s f ((mid.set i mid[j]).set j mid[i])
      else s := rfl

/-- Inter-route 1-1 exchange move: swaps customer `i` on `f₁` with customer `j` on `f₂ ≠ f₁`. -/
def exchangeInter (s : ReevrpSchedule n) (f₁ f₂ : Fin s.fleetSize) (i j : ℕ) :
    ReevrpSchedule n :=
  let mid₁ := pathInterior (s.routes f₁)
  let mid₂ := pathInterior (s.routes f₂)
  if h : f₁ ≠ f₂ ∧ i < mid₁.length ∧ j < mid₂.length then
    updateTwoRoutes s f₁ f₂ (mid₁.set i mid₂[j]) (mid₂.set j mid₁[i])
  else s

/-- Definitional unfolding of `exchangeInter`. -/
lemma exchangeInter_def (s : ReevrpSchedule n) (f₁ f₂ : Fin s.fleetSize) (i j : ℕ) :
    exchangeInter s f₁ f₂ i j =
      let mid₁ := pathInterior (s.routes f₁)
      let mid₂ := pathInterior (s.routes f₂)
      if h : f₁ ≠ f₂ ∧ i < mid₁.length ∧ j < mid₂.length then
        updateTwoRoutes s f₁ f₂ (mid₁.set i mid₂[j]) (mid₂.set j mid₁[i])
      else s := rfl

/-- Intra-route 2-opt move: reverses the customer slice `i..=j` on route `f`. -/
def twoOptIntra (s : ReevrpSchedule n) (f : Fin s.fleetSize) (i j : ℕ) : ReevrpSchedule n :=
  let mid := pathInterior (s.routes f)
  if i ≤ j ∧ j < mid.length then
    updateOneRoute s f (mid.take i ++ ((mid.drop i).take (j + 1 - i)).reverse ++ mid.drop (j + 1))
  else s

/-- Definitional unfolding of `twoOptIntra`. -/
lemma twoOptIntra_def (s : ReevrpSchedule n) (f : Fin s.fleetSize) (i j : ℕ) :
    twoOptIntra s f i j =
      let mid := pathInterior (s.routes f)
      if i ≤ j ∧ j < mid.length then
        updateOneRoute s f
          (mid.take i ++ ((mid.drop i).take (j + 1 - i)).reverse ++ mid.drop (j + 1))
      else s := rfl

/-- Inter-route 2-opt move: exchanges suffixes of routes `f₁ ≠ f₂` after positions `i` and `j`,
dropping any resulting empty route. -/
def twoOptInter (s : ReevrpSchedule n) (f₁ f₂ : Fin s.fleetSize) (i j : ℕ) :
    ReevrpSchedule n :=
  let mid₁ := pathInterior (s.routes f₁)
  let mid₂ := pathInterior (s.routes f₂)
  if f₁ ≠ f₂ ∧ i ≤ mid₁.length ∧ j ≤ mid₂.length ∧ 0 < mid₁.length + mid₂.length then
    updateTwoRoutes s f₁ f₂ (mid₁.take i ++ mid₂.drop j) (mid₂.take j ++ mid₁.drop i)
  else s

/-- Definitional unfolding of `twoOptInter`. -/
lemma twoOptInter_def (s : ReevrpSchedule n) (f₁ f₂ : Fin s.fleetSize) (i j : ℕ) :
    twoOptInter s f₁ f₂ i j =
      let mid₁ := pathInterior (s.routes f₁)
      let mid₂ := pathInterior (s.routes f₂)
      if f₁ ≠ f₂ ∧ i ≤ mid₁.length ∧ j ≤ mid₂.length ∧ 0 < mid₁.length + mid₂.length then
        updateTwoRoutes s f₁ f₂ (mid₁.take i ++ mid₂.drop j) (mid₂.take j ++ mid₁.drop i)
      else s := rfl

private lemma updateOneRoute_isSemiFeasible_of_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    (f : Fin s.fleetSize) {mid' : List (Fin (n + 2))}
    (hperm : mid'.Perm (pathInterior (s.routes f))) :
    N.IsSemiFeasible (updateOneRoute s f mid') := by
  have hne' : mid' ≠ [] := by
    intro hz; have hlen := hperm.length_eq; rw [hz, List.length_nil] at hlen
    exact (hs.isDepotPath f).pathInterior_ne_nil (List.length_eq_zero_iff.mp hlen.symm)
  have hnodup' :=
    hperm.nodup_iff.mpr (((hs.isDepotPath f).nodup_iff_interior_nodup).mp (hs.nodup f))
  have hcust' : ∀ v ∈ mid', v ∈ customerNodes n :=
    fun v hv ↦ (hs.isDepotPath f).mem_pathInterior (hperm.mem_iff.mp hv)
  exact isSemiFeasible_updateOneRoute hs f hperm
    (isChain_mkDepotRoute_complete hgraph hne' hnodup' hcust')

private lemma updateTwoRoutes_isSemiFeasible_of_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    {f₁ f₂ : Fin s.fleetSize} (hf : f₁ ≠ f₂) {mid₁' mid₂' : List (Fin (n + 2))}
    (hperm : (mid₁' ++ mid₂').Perm (pathInterior (s.routes f₁) ++ pathInterior (s.routes f₂)))
    (hne : mid₁' ≠ [] ∨ mid₂' ≠ []) :
    N.IsSemiFeasible (updateTwoRoutes s f₁ f₂ mid₁' mid₂') := by
  have hnodup_all := hperm.nodup_iff.mpr (disjoint_interiors_nodup hs hf)
  have hcust_all : ∀ v ∈ mid₁' ++ mid₂', v ∈ customerNodes n := fun v hv ↦ by
    rcases List.mem_append.mp (hperm.mem_iff.mp hv) with h1 | h2
    · exact (hs.isDepotPath f₁).mem_pathInterior h1
    · exact (hs.isDepotPath f₂).mem_pathInterior h2
  exact isSemiFeasible_updateTwoRoutes hs hf hperm hne
    (fun h1 ↦ isChain_mkDepotRoute_complete hgraph h1 (List.nodup_append.mp hnodup_all).1
      fun v hv ↦ hcust_all v (List.mem_append_left _ hv))
    (fun h2 ↦ isChain_mkDepotRoute_complete hgraph h2 (List.nodup_append.mp hnodup_all).2.1
      fun v hv ↦ hcust_all v (List.mem_append_right _ hv))

private lemma twoOptInter_nonempty_either {l₁ l₂ : List (Fin (n + 2))}
    (hpos : 0 < l₁.length + l₂.length) (i j : ℕ) :
    (l₁.take i ++ l₂.drop j) ≠ [] ∨ (l₂.take j ++ l₁.drop i) ≠ [] := by
  by_contra hboth
  push Not at hboth
  have hlen := (perm_twoOptSplit l₁ l₂ i j).length_eq
  rw [hboth.1, hboth.2] at hlen
  simp at hlen
  omega

/-- `relocateIntra` preserves semi-feasibility when all resulting routes form `N.graph`-chains. -/
theorem relocateIntra_isSemiFeasible {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) (f : Fin s.fleetSize) (i j : ℕ)
    (hchain : ∀ g : Fin (relocateIntra s f i j).fleetSize,
      ((relocateIntra s f i j).routes g).IsChain N.graph.Adj) :
    N.IsSemiFeasible (relocateIntra s f i j) := by
  by_cases hi : i < (pathInterior (s.routes f)).length
  · by_cases hj : j < (pathInterior (s.routes f)).length
    · have heq : relocateIntra s f i j =
          updateOneRoute s f (((pathInterior (s.routes f)).eraseIdx i).insertIdx j
            (pathInterior (s.routes f))[i]) := by
        rw [relocateIntra_def]; dsimp only; split_ifs; rfl
      rw [heq]
      exact isSemiFeasible_of_updateOneRoute_chains hs f (perm_relocateIntra _ hi hj)
        (isChain_of_schedule_eq heq hchain)
    · rw [relocateIntra_def]; dsimp only; split_ifs; exact hs
  · rw [relocateIntra_def]; dsimp only; split_ifs; exact hs

/-- On `completeReevrpGraph n`, `relocateIntra` unconditionally preserves semi-feasibility. -/
theorem relocateIntra_isSemiFeasible_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    (f : Fin s.fleetSize) (i j : ℕ) :
    N.IsSemiFeasible (relocateIntra s f i j) := by
  rw [relocateIntra_def]; dsimp only; split_ifs with hi hj
  · exact updateOneRoute_isSemiFeasible_of_complete hgraph hs f (perm_relocateIntra _ hi hj)
  · exact hs
  · exact hs

/-- `relocateInter` preserves semi-feasibility when all resulting routes form `N.graph`-chains. -/
theorem relocateInter_isSemiFeasible {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) (f₁ f₂ : Fin s.fleetSize) (i j : ℕ)
    (hchain : ∀ g : Fin (relocateInter s f₁ f₂ i j).fleetSize,
      ((relocateInter s f₁ f₂ i j).routes g).IsChain N.graph.Adj) :
    N.IsSemiFeasible (relocateInter s f₁ f₂ i j) := by
  by_cases h : f₁ ≠ f₂ ∧ i < (pathInterior (s.routes f₁)).length ∧
      j ≤ (pathInterior (s.routes f₂)).length
  · have heq : relocateInter s f₁ f₂ i j =
        updateTwoRoutes s f₁ f₂ ((pathInterior (s.routes f₁)).eraseIdx i)
          ((pathInterior (s.routes f₂)).insertIdx j (pathInterior (s.routes f₁))[i]) := by
      rw [relocateInter_def]; dsimp only; split_ifs; rfl
    have hne₂ : (pathInterior (s.routes f₂)).insertIdx j (pathInterior (s.routes f₁))[i] ≠ [] := by
      intro hz; have hl := congrArg List.length hz
      rw [List.length_insertIdx_of_le_length h.2.2] at hl; simp at hl
    rw [heq]
    exact isSemiFeasible_of_updateTwoRoutes_chains hs h.1 (perm_relocateInter _ _ h.2.1 h.2.2)
      (Or.inr hne₂) (isChain_of_schedule_eq heq hchain)
  · rw [relocateInter_def]; dsimp only; split_ifs; exact hs

/-- On `completeReevrpGraph n`, `relocateInter` unconditionally preserves semi-feasibility. -/
theorem relocateInter_isSemiFeasible_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    (f₁ f₂ : Fin s.fleetSize) (i j : ℕ) :
    N.IsSemiFeasible (relocateInter s f₁ f₂ i j) := by
  rw [relocateInter_def]; dsimp only; split_ifs with h
  · have hne₂ : (pathInterior (s.routes f₂)).insertIdx j (pathInterior (s.routes f₁))[i] ≠ [] := by
      intro hz; have hl := congrArg List.length hz
      rw [List.length_insertIdx_of_le_length h.2.2] at hl; simp at hl
    exact updateTwoRoutes_isSemiFeasible_of_complete hgraph hs h.1
      (perm_relocateInter _ _ h.2.1 h.2.2) (Or.inr hne₂)
  · exact hs

/-- `exchangeIntra` preserves semi-feasibility when all resulting routes form `N.graph`-chains. -/
theorem exchangeIntra_isSemiFeasible {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) (f : Fin s.fleetSize) (i j : ℕ)
    (hchain : ∀ g : Fin (exchangeIntra s f i j).fleetSize,
      ((exchangeIntra s f i j).routes g).IsChain N.graph.Adj) :
    N.IsSemiFeasible (exchangeIntra s f i j) := by
  by_cases h : i < (pathInterior (s.routes f)).length ∧ j < (pathInterior (s.routes f)).length
  · have heq : exchangeIntra s f i j =
        updateOneRoute s f (((pathInterior (s.routes f)).set i (pathInterior (s.routes f))[j]).set
          j (pathInterior (s.routes f))[i]) := by
      rw [exchangeIntra_def]; dsimp only; split_ifs; rfl
    rw [heq]
    exact isSemiFeasible_of_updateOneRoute_chains hs f (perm_swapIdx _ h.1 h.2)
      (isChain_of_schedule_eq heq hchain)
  · rw [exchangeIntra_def]; dsimp only; split_ifs; exact hs

/-- On `completeReevrpGraph n`, `exchangeIntra` unconditionally preserves semi-feasibility. -/
theorem exchangeIntra_isSemiFeasible_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    (f : Fin s.fleetSize) (i j : ℕ) :
    N.IsSemiFeasible (exchangeIntra s f i j) := by
  rw [exchangeIntra_def]; dsimp only; split_ifs with h
  · exact updateOneRoute_isSemiFeasible_of_complete hgraph hs f (perm_swapIdx _ h.1 h.2)
  · exact hs

/-- `exchangeInter` preserves semi-feasibility when all resulting routes form `N.graph`-chains. -/
theorem exchangeInter_isSemiFeasible {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) (f₁ f₂ : Fin s.fleetSize) (i j : ℕ)
    (hchain : ∀ g : Fin (exchangeInter s f₁ f₂ i j).fleetSize,
      ((exchangeInter s f₁ f₂ i j).routes g).IsChain N.graph.Adj) :
    N.IsSemiFeasible (exchangeInter s f₁ f₂ i j) := by
  by_cases h : f₁ ≠ f₂ ∧ i < (pathInterior (s.routes f₁)).length ∧
      j < (pathInterior (s.routes f₂)).length
  · have heq : exchangeInter s f₁ f₂ i j =
        updateTwoRoutes s f₁ f₂ ((pathInterior (s.routes f₁)).set i (pathInterior (s.routes f₂))[j])
          ((pathInterior (s.routes f₂)).set j (pathInterior (s.routes f₁))[i]) := by
      rw [exchangeInter_def]; dsimp only; split_ifs; rfl
    have hne₁ : (pathInterior (s.routes f₁)).set i (pathInterior (s.routes f₂))[j] ≠ [] := by
      intro hz; have hl := congrArg List.length hz
      rw [List.length_set, List.length_nil] at hl; omega
    rw [heq]
    exact isSemiFeasible_of_updateTwoRoutes_chains hs h.1 (perm_set_append _ _ h.2.1 h.2.2)
      (Or.inl hne₁) (isChain_of_schedule_eq heq hchain)
  · rw [exchangeInter_def]; dsimp only; split_ifs; exact hs

/-- On `completeReevrpGraph n`, `exchangeInter` unconditionally preserves semi-feasibility. -/
theorem exchangeInter_isSemiFeasible_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    (f₁ f₂ : Fin s.fleetSize) (i j : ℕ) :
    N.IsSemiFeasible (exchangeInter s f₁ f₂ i j) := by
  rw [exchangeInter_def]; dsimp only; split_ifs with h
  · have hne₁ : (pathInterior (s.routes f₁)).set i (pathInterior (s.routes f₂))[j] ≠ [] := by
      intro hz; have hl := congrArg List.length hz
      rw [List.length_set, List.length_nil] at hl; omega
    exact updateTwoRoutes_isSemiFeasible_of_complete hgraph hs h.1
      (perm_set_append _ _ h.2.1 h.2.2) (Or.inl hne₁)
  · exact hs

/-- `twoOptIntra` preserves semi-feasibility when all resulting routes form `N.graph`-chains. -/
theorem twoOptIntra_isSemiFeasible {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) (f : Fin s.fleetSize) (i j : ℕ)
    (hchain : ∀ g : Fin (twoOptIntra s f i j).fleetSize,
      ((twoOptIntra s f i j).routes g).IsChain N.graph.Adj) :
    N.IsSemiFeasible (twoOptIntra s f i j) := by
  by_cases h : i ≤ j ∧ j < (pathInterior (s.routes f)).length
  · have heq : twoOptIntra s f i j =
        updateOneRoute s f ((pathInterior (s.routes f)).take i ++
          (((pathInterior (s.routes f)).drop i).take (j + 1 - i)).reverse ++
          (pathInterior (s.routes f)).drop (j + 1)) := by
      rw [twoOptIntra_def]; dsimp only; split_ifs; rfl
    rw [heq]
    exact isSemiFeasible_of_updateOneRoute_chains hs f (perm_reverseSlice _ h.1)
      (isChain_of_schedule_eq heq hchain)
  · rw [twoOptIntra_def]; dsimp only; split_ifs; exact hs

/-- On `completeReevrpGraph n`, `twoOptIntra` unconditionally preserves semi-feasibility. -/
theorem twoOptIntra_isSemiFeasible_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    (f : Fin s.fleetSize) (i j : ℕ) :
    N.IsSemiFeasible (twoOptIntra s f i j) := by
  rw [twoOptIntra_def]; dsimp only; split_ifs with h
  · exact updateOneRoute_isSemiFeasible_of_complete hgraph hs f (perm_reverseSlice _ h.1)
  · exact hs

/-- `twoOptInter` preserves semi-feasibility when all resulting routes form `N.graph`-chains. -/
theorem twoOptInter_isSemiFeasible {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) (f₁ f₂ : Fin s.fleetSize) (i j : ℕ)
    (hchain : ∀ g : Fin (twoOptInter s f₁ f₂ i j).fleetSize,
      ((twoOptInter s f₁ f₂ i j).routes g).IsChain N.graph.Adj) :
    N.IsSemiFeasible (twoOptInter s f₁ f₂ i j) := by
  by_cases h : f₁ ≠ f₂ ∧ i ≤ (pathInterior (s.routes f₁)).length ∧
      j ≤ (pathInterior (s.routes f₂)).length ∧
      0 < (pathInterior (s.routes f₁)).length + (pathInterior (s.routes f₂)).length
  · have heq : twoOptInter s f₁ f₂ i j =
        updateTwoRoutes s f₁ f₂
          ((pathInterior (s.routes f₁)).take i ++ (pathInterior (s.routes f₂)).drop j)
          ((pathInterior (s.routes f₂)).take j ++ (pathInterior (s.routes f₁)).drop i) := by
      rw [twoOptInter_def]; dsimp only; split_ifs; rfl
    rw [heq]
    exact isSemiFeasible_of_updateTwoRoutes_chains hs h.1 (perm_twoOptSplit _ _ i j)
      (twoOptInter_nonempty_either h.2.2.2 i j) (isChain_of_schedule_eq heq hchain)
  · rw [twoOptInter_def]; dsimp only; split_ifs; exact hs

/-- On `completeReevrpGraph n`, `twoOptInter` unconditionally preserves semi-feasibility. -/
theorem twoOptInter_isSemiFeasible_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    (f₁ f₂ : Fin s.fleetSize) (i j : ℕ) :
    N.IsSemiFeasible (twoOptInter s f₁ f₂ i j) := by
  rw [twoOptInter_def]; dsimp only; split_ifs with h
  · exact updateTwoRoutes_isSemiFeasible_of_complete hgraph hs h.1 (perm_twoOptSplit _ _ i j)
      (twoOptInter_nonempty_either h.2.2.2 i j)
  · exact hs

end ElementaryMoves

/-! ### REEVRP neighborhood `\Omega_M` and `O(n²)` cardinality bound -/

section NeighborhoodSizeBound

variable {n : ℕ}

/-- Finset of schedules generated by an intra-route move family over valid route and customer
position indices of `s`. -/
def intraFinset (s : ReevrpSchedule n)
    (move : Fin s.fleetSize → ℕ → ℕ → ReevrpSchedule n) : Finset (ReevrpSchedule n) :=
  Finset.univ.biUnion fun f : Fin s.fleetSize ↦
    let L := (pathInterior (s.routes f)).length
    (Finset.range L).biUnion fun i ↦ (Finset.range L).image fun j ↦ move f i j

/-- Definitional unfolding of `intraFinset`. -/
lemma intraFinset_def (s : ReevrpSchedule n)
    (move : Fin s.fleetSize → ℕ → ℕ → ReevrpSchedule n) :
    intraFinset s move =
      Finset.univ.biUnion fun f : Fin s.fleetSize ↦
        let L := (pathInterior (s.routes f)).length
        (Finset.range L).biUnion fun i ↦ (Finset.range L).image fun j ↦ move f i j := rfl

/-- Finset of schedules generated by an inter-route move family over distinct routes `f₁ ≠ f₂`
and padded interior index ranges of `s`. -/
def interFinset (s : ReevrpSchedule n) (pad₁ pad₂ : ℕ)
    (move : Fin s.fleetSize → Fin s.fleetSize → ℕ → ℕ → ReevrpSchedule n) :
    Finset (ReevrpSchedule n) :=
  Finset.univ.biUnion fun f₁ : Fin s.fleetSize ↦
    let L₁ := (pathInterior (s.routes f₁)).length
    (Finset.univ.erase f₁).biUnion fun f₂ ↦
      let L₂ := (pathInterior (s.routes f₂)).length
      (Finset.range (L₁ + pad₁)).biUnion fun i ↦
        (Finset.range (L₂ + pad₂)).image fun j ↦ move f₁ f₂ i j

/-- Definitional unfolding of `interFinset`. -/
lemma interFinset_def (s : ReevrpSchedule n) (pad₁ pad₂ : ℕ)
    (move : Fin s.fleetSize → Fin s.fleetSize → ℕ → ℕ → ReevrpSchedule n) :
    interFinset s pad₁ pad₂ move =
      Finset.univ.biUnion fun f₁ : Fin s.fleetSize ↦
        let L₁ := (pathInterior (s.routes f₁)).length
        (Finset.univ.erase f₁).biUnion fun f₂ ↦
          let L₂ := (pathInterior (s.routes f₂)).length
          (Finset.range (L₁ + pad₁)).biUnion fun i ↦
            (Finset.range (L₂ + pad₂)).image fun j ↦ move f₁ f₂ i j := rfl

/-- Complete neighborhood `Ω_M(s)` of schedules reachable from `s` by a single 1-0 relocate,
1-1 exchange, or 2-opt (intra- or inter-route) move whose resulting routes are valid depot paths in
`N`. -/
noncomputable def reevrpNeighborhood (N : ReevrpNetwork n) (s : ReevrpSchedule n) :
    Finset (ReevrpSchedule n) :=
  @Finset.filter (ReevrpSchedule n)
    (fun s' ↦ ∀ f : Fin s'.fleetSize, (s'.routes f).IsChain N.graph.Adj)
    (Classical.decPred _)
    (intraFinset s (relocateIntra s) ∪
      interFinset s 0 1 (relocateInter s) ∪
      intraFinset s (exchangeIntra s) ∪
      interFinset s 0 0 (exchangeInter s) ∪
      intraFinset s (twoOptIntra s) ∪
      interFinset s 1 1 (twoOptInter s))

/-- Definitional unfolding of `reevrpNeighborhood`. -/
lemma reevrpNeighborhood_def (N : ReevrpNetwork n) (s : ReevrpSchedule n) :
    reevrpNeighborhood N s =
      @Finset.filter (ReevrpSchedule n)
        (fun s' ↦ ∀ f : Fin s'.fleetSize, (s'.routes f).IsChain N.graph.Adj)
        (Classical.decPred _)
        (intraFinset s (relocateIntra s) ∪
          interFinset s 0 1 (relocateInter s) ∪
          intraFinset s (exchangeIntra s) ∪
          interFinset s 0 0 (exchangeInter s) ∪
          intraFinset s (twoOptIntra s) ∪
          interFinset s 1 1 (twoOptInter s)) := rfl

private lemma mem_intraFinset_iff {s s' : ReevrpSchedule n}
    {move : Fin s.fleetSize → ℕ → ℕ → ReevrpSchedule n} :
    s' ∈ intraFinset s move ↔
      ∃ f : Fin s.fleetSize, ∃ i < (pathInterior (s.routes f)).length,
        ∃ j < (pathInterior (s.routes f)).length, move f i j = s' := by
  simp only [intraFinset_def, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
    Finset.mem_image]

private lemma mem_interFinset_iff {s s' : ReevrpSchedule n} {pad₁ pad₂ : ℕ}
    {move : Fin s.fleetSize → Fin s.fleetSize → ℕ → ℕ → ReevrpSchedule n} :
    s' ∈ interFinset s pad₁ pad₂ move ↔
      ∃ f₁ f₂ : Fin s.fleetSize, f₁ ≠ f₂ ∧
        ∃ i < (pathInterior (s.routes f₁)).length + pad₁,
          ∃ j < (pathInterior (s.routes f₂)).length + pad₂, move f₁ f₂ i j = s' := by
  simp only [interFinset_def, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase,
    Finset.mem_range, Finset.mem_image]
  exact ⟨fun ⟨f₁, f₂, ⟨hf, _⟩, i, hi, j, hj, h⟩ ↦ ⟨f₁, f₂, hf.symm, i, hi, j, hj, h⟩,
    fun ⟨f₁, f₂, hf, i, hi, j, hj, h⟩ ↦ ⟨f₁, f₂, ⟨hf.symm, trivial⟩, i, hi, j, hj, h⟩⟩

/-- Every schedule in `reevrpNeighborhood N s` preserves semi-feasibility when `s` is
semi-feasible. -/
theorem isSemiFeasible_of_mem_reevrpNeighborhood {N : ReevrpNetwork n} {s s' : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) (hm : s' ∈ reevrpNeighborhood N s) : N.IsSemiFeasible s' := by
  rw [reevrpNeighborhood_def] at hm
  rcases (@Finset.mem_filter (ReevrpSchedule n)
    (fun x ↦ ∀ f : Fin x.fleetSize, (x.routes f).IsChain N.graph.Adj)
    (Classical.decPred _) _ s').mp hm with ⟨hmem, hchain⟩
  simp only [Finset.mem_union] at hmem
  rcases hmem with (((((h | h) | h) | h) | h) | h)
  · obtain ⟨f, i, _, j, _, rfl⟩ := mem_intraFinset_iff.mp h
    exact relocateIntra_isSemiFeasible hs f i j hchain
  · obtain ⟨f₁, f₂, _, i, _, j, _, rfl⟩ := mem_interFinset_iff.mp h
    exact relocateInter_isSemiFeasible hs f₁ f₂ i j hchain
  · obtain ⟨f, i, _, j, _, rfl⟩ := mem_intraFinset_iff.mp h
    exact exchangeIntra_isSemiFeasible hs f i j hchain
  · obtain ⟨f₁, f₂, _, i, _, j, _, rfl⟩ := mem_interFinset_iff.mp h
    exact exchangeInter_isSemiFeasible hs f₁ f₂ i j hchain
  · obtain ⟨f, i, _, j, _, rfl⟩ := mem_intraFinset_iff.mp h
    exact twoOptIntra_isSemiFeasible hs f i j hchain
  · obtain ⟨f₁, f₂, _, i, _, j, _, rfl⟩ := mem_interFinset_iff.mp h
    exact twoOptInter_isSemiFeasible hs f₁ f₂ i j hchain

private lemma mem_reevrpNeighborhood_of_union_mem {N : ReevrpNetwork n} {s s' : ReevrpSchedule n}
    (hmem : s' ∈ intraFinset s (relocateIntra s) ∪
      interFinset s 0 1 (relocateInter s) ∪
      intraFinset s (exchangeIntra s) ∪
      interFinset s 0 0 (exchangeInter s) ∪
      intraFinset s (twoOptIntra s) ∪
      interFinset s 1 1 (twoOptInter s))
    (hchain : ∀ f : Fin s'.fleetSize, (s'.routes f).IsChain N.graph.Adj) :
    s' ∈ reevrpNeighborhood N s := by
  rw [reevrpNeighborhood_def]
  exact (@Finset.mem_filter (ReevrpSchedule n)
    (fun x ↦ ∀ f : Fin x.fleetSize, (x.routes f).IsChain N.graph.Adj)
    (Classical.decPred _) _ s').mpr ⟨hmem, hchain⟩

/-- On `completeReevrpGraph n`, any valid `relocateIntra` move lies in `reevrpNeighborhood`. -/
theorem relocateIntra_mem_reevrpNeighborhood_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    (f : Fin s.fleetSize) {i j : ℕ} (hi : i < (pathInterior (s.routes f)).length)
    (hj : j < (pathInterior (s.routes f)).length) :
    relocateIntra s f i j ∈ reevrpNeighborhood N s := by
  refine mem_reevrpNeighborhood_of_union_mem ?_
    (fun g ↦ (relocateIntra_isSemiFeasible_complete hgraph hs f i j).isDepotPath g |>.isChain)
  iterate 5 apply Finset.mem_union_left
  exact mem_intraFinset_iff.mpr ⟨f, i, hi, j, hj, rfl⟩

/-- On `completeReevrpGraph n`, any valid `relocateInter` move lies in `reevrpNeighborhood`. -/
theorem relocateInter_mem_reevrpNeighborhood_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    {f₁ f₂ : Fin s.fleetSize} (hf : f₁ ≠ f₂) {i j : ℕ}
    (hi : i < (pathInterior (s.routes f₁)).length)
    (hj : j ≤ (pathInterior (s.routes f₂)).length) :
    relocateInter s f₁ f₂ i j ∈ reevrpNeighborhood N s := by
  refine mem_reevrpNeighborhood_of_union_mem ?_
    (fun g ↦ (relocateInter_isSemiFeasible_complete hgraph hs f₁ f₂ i j).isDepotPath g |>.isChain)
  iterate 4 apply Finset.mem_union_left
  apply Finset.mem_union_right
  exact mem_interFinset_iff.mpr ⟨f₁, f₂, hf, i, by omega, j, Nat.lt_succ_of_le hj, rfl⟩

/-- On `completeReevrpGraph n`, any valid `exchangeIntra` move lies in `reevrpNeighborhood`. -/
theorem exchangeIntra_mem_reevrpNeighborhood_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    (f : Fin s.fleetSize) {i j : ℕ} (hi : i < (pathInterior (s.routes f)).length)
    (hj : j < (pathInterior (s.routes f)).length) :
    exchangeIntra s f i j ∈ reevrpNeighborhood N s := by
  refine mem_reevrpNeighborhood_of_union_mem ?_
    (fun g ↦ (exchangeIntra_isSemiFeasible_complete hgraph hs f i j).isDepotPath g |>.isChain)
  iterate 3 apply Finset.mem_union_left
  apply Finset.mem_union_right
  exact mem_intraFinset_iff.mpr ⟨f, i, hi, j, hj, rfl⟩

/-- On `completeReevrpGraph n`, any valid `exchangeInter` move lies in `reevrpNeighborhood`. -/
theorem exchangeInter_mem_reevrpNeighborhood_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    {f₁ f₂ : Fin s.fleetSize} (hf : f₁ ≠ f₂) {i j : ℕ}
    (hi : i < (pathInterior (s.routes f₁)).length)
    (hj : j < (pathInterior (s.routes f₂)).length) :
    exchangeInter s f₁ f₂ i j ∈ reevrpNeighborhood N s := by
  refine mem_reevrpNeighborhood_of_union_mem ?_
    (fun g ↦ (exchangeInter_isSemiFeasible_complete hgraph hs f₁ f₂ i j).isDepotPath g |>.isChain)
  iterate 2 apply Finset.mem_union_left
  apply Finset.mem_union_right
  exact mem_interFinset_iff.mpr ⟨f₁, f₂, hf, i, by omega, j, by omega, rfl⟩

/-- On `completeReevrpGraph n`, any valid `twoOptIntra` move lies in `reevrpNeighborhood`. -/
theorem twoOptIntra_mem_reevrpNeighborhood_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    (f : Fin s.fleetSize) {i j : ℕ} (hi : i < (pathInterior (s.routes f)).length)
    (hj : j < (pathInterior (s.routes f)).length) :
    twoOptIntra s f i j ∈ reevrpNeighborhood N s := by
  refine mem_reevrpNeighborhood_of_union_mem ?_
    (fun g ↦ (twoOptIntra_isSemiFeasible_complete hgraph hs f i j).isDepotPath g |>.isChain)
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  exact mem_intraFinset_iff.mpr ⟨f, i, hi, j, hj, rfl⟩

/-- On `completeReevrpGraph n`, any valid `twoOptInter` move lies in `reevrpNeighborhood`. -/
theorem twoOptInter_mem_reevrpNeighborhood_complete {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    {f₁ f₂ : Fin s.fleetSize} (hf : f₁ ≠ f₂) {i j : ℕ}
    (hi : i ≤ (pathInterior (s.routes f₁)).length)
    (hj : j ≤ (pathInterior (s.routes f₂)).length) :
    twoOptInter s f₁ f₂ i j ∈ reevrpNeighborhood N s := by
  refine mem_reevrpNeighborhood_of_union_mem ?_
    (fun g ↦ (twoOptInter_isSemiFeasible_complete hgraph hs f₁ f₂ i j).isDepotPath g |>.isChain)
  apply Finset.mem_union_right
  exact mem_interFinset_iff.mpr
    ⟨f₁, f₂, hf, i, Nat.lt_succ_of_le hi, j, Nat.lt_succ_of_le hj, rfl⟩

private lemma card_intraFinset_le (s : ReevrpSchedule n)
    (move : Fin s.fleetSize → ℕ → ℕ → ReevrpSchedule n) :
    (intraFinset s move).card ≤
      ∑ f : Fin s.fleetSize, (pathInterior (s.routes f)).length *
        (pathInterior (s.routes f)).length := by
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun f _ ↦ ?_)
  refine Finset.card_biUnion_le.trans ?_
  calc (∑ _i ∈ Finset.range (pathInterior (s.routes f)).length,
        ((Finset.range (pathInterior (s.routes f)).length).image fun j ↦ move f _i j).card)
      ≤ ∑ _i ∈ Finset.range (pathInterior (s.routes f)).length,
          (Finset.range (pathInterior (s.routes f)).length).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = (pathInterior (s.routes f)).length * (pathInterior (s.routes f)).length := by
        simp [Finset.sum_const, smul_eq_mul]

private lemma card_interFinset_le (s : ReevrpSchedule n) (pad₁ pad₂ : ℕ)
    (move : Fin s.fleetSize → Fin s.fleetSize → ℕ → ℕ → ReevrpSchedule n) :
    (interFinset s pad₁ pad₂ move).card ≤
      ∑ f₁ : Fin s.fleetSize, ∑ f₂ ∈ Finset.univ.erase f₁,
        ((pathInterior (s.routes f₁)).length + pad₁) *
          ((pathInterior (s.routes f₂)).length + pad₂) := by
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun f₁ _ ↦ ?_)
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun f₂ _ ↦ ?_)
  refine Finset.card_biUnion_le.trans ?_
  calc (∑ _i ∈ Finset.range ((pathInterior (s.routes f₁)).length + pad₁),
        ((Finset.range ((pathInterior (s.routes f₂)).length + pad₂)).image
          fun j ↦ move f₁ f₂ _i j).card)
      ≤ ∑ _i ∈ Finset.range ((pathInterior (s.routes f₁)).length + pad₁),
          (Finset.range ((pathInterior (s.routes f₂)).length + pad₂)).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = ((pathInterior (s.routes f₁)).length + pad₁) *
          ((pathInterior (s.routes f₂)).length + pad₂) := by
        simp [Finset.sum_const, smul_eq_mul]

/-- **Quadratic neighborhood bound (`content.tex:534`)**: for any semi-feasible schedule `s`, the
full 6-family neighborhood `reevrpNeighborhood N s` has cardinality at most `8 * n ^ 2`. -/
theorem card_reevrpNeighborhood_le {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) :
    (reevrpNeighborhood N s).card ≤ 8 * n ^ 2 := by
  let L : Fin s.fleetSize → ℕ := fun f ↦ (pathInterior (s.routes f)).length
  let S2 : ℕ := ∑ f : Fin s.fleetSize, L f * L f
  let D : ℕ := ∑ f₁ : Fin s.fleetSize, ∑ f₂ ∈ Finset.univ.erase f₁, L f₁ * L f₂
  have hc_ri : (intraFinset s (relocateIntra s)).card ≤ S2 := card_intraFinset_le s _
  have hc_ei : (intraFinset s (exchangeIntra s)).card ≤ S2 := card_intraFinset_le s _
  have hc_ti : (intraFinset s (twoOptIntra s)).card ≤ S2 := card_intraFinset_le s _
  have hc_re : (interFinset s 0 1 (relocateInter s)).card ≤ 2 * D := by
    refine (card_interFinset_le s 0 1 _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f₂ _ ↦ ?_
    have hL₂ : 1 ≤ L f₂ := hs.interior_length_pos f₂
    calc (L f₁ + 0) * (L f₂ + 1) ≤ L f₁ * (2 * L f₂) := Nat.mul_le_mul_left (L f₁) (by omega)
      _ = 2 * (L f₁ * L f₂) := by ring
  have hc_ee : (interFinset s 0 0 (exchangeInter s)).card ≤ D := by
    simpa [D] using card_interFinset_le s 0 0 (exchangeInter s)
  have hc_te : (interFinset s 1 1 (twoOptInter s)).card ≤ 4 * D := by
    refine (card_interFinset_le s 1 1 _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f₂ _ ↦ ?_
    have hL₁ : 1 ≤ L f₁ := hs.interior_length_pos f₁
    have hL₂ : 1 ≤ L f₂ := hs.interior_length_pos f₂
    calc (L f₁ + 1) * (L f₂ + 1) ≤ (2 * L f₁) * (2 * L f₂) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * (L f₁ * L f₂) := by ring
  have hsum_sq : S2 + D = n ^ 2 := by
    calc S2 + D
        = ∑ f₁ : Fin s.fleetSize, (L f₁ * L f₁ + ∑ f₂ ∈ Finset.univ.erase f₁, L f₁ * L f₂) :=
          Finset.sum_add_distrib.symm
      _ = ∑ f₁ : Fin s.fleetSize, ∑ f₂ : Fin s.fleetSize, L f₁ * L f₂ :=
          Finset.sum_congr rfl fun f₁ _ ↦
            Finset.add_sum_erase Finset.univ (fun f₂ ↦ L f₁ * L f₂) (Finset.mem_univ f₁)
      _ = (∑ f₁ : Fin s.fleetSize, L f₁) * (∑ f₂ : Fin s.fleetSize, L f₂) := by
          simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      _ = n * n := by rw [hs.sum_interior_length_eq]
      _ = n ^ 2 := (sq n).symm
  have hfilt : (reevrpNeighborhood N s).card ≤
      (intraFinset s (relocateIntra s) ∪ interFinset s 0 1 (relocateInter s) ∪
        intraFinset s (exchangeIntra s) ∪ interFinset s 0 0 (exchangeInter s) ∪
        intraFinset s (twoOptIntra s) ∪ interFinset s 1 1 (twoOptInter s)).card := by
    rw [reevrpNeighborhood_def]
    exact @Finset.card_filter_le (ReevrpSchedule n) _
      (fun x ↦ ∀ f : Fin x.fleetSize, (x.routes f).IsChain N.graph.Adj) (Classical.decPred _)
  have hunion :
      (intraFinset s (relocateIntra s) ∪ interFinset s 0 1 (relocateInter s) ∪
        intraFinset s (exchangeIntra s) ∪ interFinset s 0 0 (exchangeInter s) ∪
        intraFinset s (twoOptIntra s) ∪ interFinset s 1 1 (twoOptInter s)).card ≤
      (intraFinset s (relocateIntra s)).card + (interFinset s 0 1 (relocateInter s)).card +
        (intraFinset s (exchangeIntra s)).card + (interFinset s 0 0 (exchangeInter s)).card +
        (intraFinset s (twoOptIntra s)).card + (interFinset s 1 1 (twoOptInter s)).card :=
    le_trans (Finset.card_union_le _ _) <| Nat.add_le_add_right
      (le_trans (Finset.card_union_le _ _) <| Nat.add_le_add_right
        (le_trans (Finset.card_union_le _ _) <| Nat.add_le_add_right
          (le_trans (Finset.card_union_le _ _) <| Nat.add_le_add_right
            (Finset.card_union_le _ _) _) _) _) _
  omega

end NeighborhoodSizeBound

/-! ### Concrete neighborhood move witnesses on `baselineDemoNetwork` -/

section BaselineDemoWitnesses

private lemma baselineDemo_graph_eq_complete :
    baselineDemoNetwork.graph = completeReevrpGraph 4 := rfl

/-- Concrete inter-route 1-0 relocate witness on `baselineDemoNetwork`: moving customer `1` from
route `0` to the start of route `1` drops the emptied route `0`, preserves semi-feasibility, and
belongs to `reevrpNeighborhood`. -/
theorem demo_relocateInter_witness :
    let s' := relocateInter demoSchedule ⟨0, by decide⟩ ⟨1, by decide⟩ 0 0
    s' ∈ reevrpNeighborhood baselineDemoNetwork demoSchedule ∧
      baselineDemoNetwork.IsSemiFeasible s' ∧
      s'.fleetSize = 1 ∧
      s'.routes ⟨0, by decide⟩ = [0, 1, 2, 3, 4, 5] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact relocateInter_mem_reevrpNeighborhood_complete baselineDemo_graph_eq_complete
      demoSchedule_isSemiFeasible (by decide)
      (by rw [demoSchedule_routes_zero]; decide) (by rw [demoSchedule_routes_one]; decide)
  · exact relocateInter_isSemiFeasible_complete baselineDemo_graph_eq_complete
      demoSchedule_isSemiFeasible ⟨0, by decide⟩ ⟨1, by decide⟩ 0 0
  · decide
  · decide

/-- Concrete intra-route 2-opt witness on `baselineDemoNetwork`: reversing `[2, 3]` on route `1`
yields `[0, 3, 2, 4, 5]` in `reevrpNeighborhood` and preserves semi-feasibility. -/
theorem demo_twoOptIntra_witness :
    let s' := twoOptIntra demoSchedule ⟨1, by decide⟩ 0 1
    s' ∈ reevrpNeighborhood baselineDemoNetwork demoSchedule ∧
      baselineDemoNetwork.IsSemiFeasible s' ∧
      s' ≠ demoSchedule ∧
      s'.routes ⟨1, by decide⟩ = [0, 3, 2, 4, 5] := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · exact twoOptIntra_mem_reevrpNeighborhood_complete baselineDemo_graph_eq_complete
      demoSchedule_isSemiFeasible ⟨1, by decide⟩
      (by rw [demoSchedule_routes_one]; decide) (by rw [demoSchedule_routes_one]; decide)
  · exact twoOptIntra_isSemiFeasible_complete baselineDemo_graph_eq_complete
      demoSchedule_isSemiFeasible ⟨1, by decide⟩ 0 1

end BaselineDemoWitnesses

end Papers.arxiv_2112_12769
