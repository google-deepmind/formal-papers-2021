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

public import Papers.arxiv_2112_12769.NgRoutes

/-!
# Equivalence of the REEVRP and Set Partitioning Formulations

Formalization of Propositions 1 and 2 of Section 4.2, the exact optimal value equivalence
between the REEVRP and the set partitioning formulation `(eq:model)`, Section 6.1's pure-BEV
specialization and big-`M` non-EV penalty threshold theorem, and concrete witnesses on
`baselineDemoNetwork` from Subramanyam, Cokyasar, Larson, and Stinson, *Joint Routing of
Conventional and Range-Extended Electric Vehicles in a Large Metropolitan Network*
(`arXiv:2112.12769v2`, `content.tex`).

## Main declarations

- **Proposition 1 (REEVRP to Set Partitioning)**: `setPartLamOfSolution`,
  `setPartLamOfSolution_isSetPartFeasible`,
  `setPartLamOfSolution_isSetPartFeasible_of_eq_complete`,
  `setPartLamOfSolution_isSetPartFeasible_of_le_shortestPathDist`,
  `setPartCost_setPartLamOfSolution_eq`.
- **Proposition 2 and Equivalence**: `activeNgRoutes`, `solutionOfSetPartLam`,
  `solutionOfSetPartLam_isReevrpSolution`, `reevrpCost_solutionOfSetPartLam_eq`,
  `setPartFeasible_iff_reevrpSolution`, `setPartObjImage_eq_reevrpObjImage`,
  `optSetPartCost_eq_optReevrpCost`, `optSetPartCost_congr_ngSets`.
- **Section 6.1 Pure-BEV specialization**: `active_hybrid_dist_le_of_nonEV_eq_zero`,
  `setPartFeasible_pureBEV_iff_reevrpSolution`,
  `pureBEV_of_optimal_of_large_costNonEV`,
  `exists_costNonEV_threshold_pureBEV`,
  `setPart_pureBEV_of_optimal_of_large_costNonEV`.
- **Concrete witnesses**: `baselineDemo_isSetPartFeasible`,
  `baselineDemo_setPartCost_eq`, `baselineDemo_optSetPartCost_eq_optReevrpCost`,
  `baselineDemo_exists_optimal_setPartSol`, `baselineDemoBevNetwork`,
  `baselineDemoBev_isSetPartFeasible_and_nonEV_eq_zero`.

## Source correspondence

- `content.tex`:
  - Section 4.2 (`\label{sec:mip}`, lines 331–401): Proposition 1 forward map and IPEC validity.
  - Section 4.2 (lines 403–424): Proposition 2 backward extraction and equivalence of `(eq:model)`.
  - Section 6.1 (`\label{sec:design}`, lines 676–677, 690): pure-BEV specialization by
    forbidding `k_g` or choosing sufficiently large `c_g`, and `D_E = 150` miles.

## Formalization Notes

- Proposition 1 in `content.tex` (line 373) invokes the path triangle inequality
  `HasPathTriangleIneq`, which is strictly stronger on sparse graphs than the three-arc triangle
  inequality `HasArcTriangleIneq`; see `Papers/arxiv_2112_12769/Prop1Counterexample.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2112_12769

/-! ### Proposition 1: Mapping REEVRP solutions to `(eq:model)` -/

section PropositionOne

variable {n : ℕ}

/-- Variable vector `\lambda` of `(eq:model)` induced by a feasible route-fleet assignment
`(R, \kappa)` (Section 4.2, Proposition 1): assigns `1` to `(R f, .ev)` when `κ f = .hybrid` and
`pathDist N (R f) ≤ N.evRange`, to `(R f, .nonEV)` when `κ f = .hybrid` and
`N.evRange < pathDist N (R f)`, and to `(R f, .conventional)` when `κ f = .conventional`. -/
noncomputable def setPartLamOfSolution (N : ReevrpNetwork n) {F : ℕ}
    (R : Fin F → List (Fin (n + 2))) (κ : Fin F → VehicleType)
    (r : List (Fin (n + 2))) (k : ExtendedVehicleType) : ℝ := by
  classical
  exact ∑ f : Fin F,
    if R f = r ∧
      ((k = .ev ∧ κ f = .hybrid ∧ pathDist N r ≤ N.evRange) ∨
       (k = .nonEV ∧ κ f = .hybrid ∧ N.evRange < pathDist N r) ∨
       (k = .conventional ∧ κ f = .conventional)) then 1 else 0

/-- Definitional unfolding of `setPartLamOfSolution`. -/
lemma setPartLamOfSolution_def (N : ReevrpNetwork n) {F : ℕ}
    (R : Fin F → List (Fin (n + 2))) (κ : Fin F → VehicleType)
    (r : List (Fin (n + 2))) (k : ExtendedVehicleType) :
    setPartLamOfSolution N R κ r k = by
      classical
      exact ∑ f : Fin F,
        if R f = r ∧
          ((k = .ev ∧ κ f = .hybrid ∧ pathDist N r ≤ N.evRange) ∨
           (k = .nonEV ∧ κ f = .hybrid ∧ N.evRange < pathDist N r) ∨
           (k = .conventional ∧ κ f = .conventional)) then 1 else 0 := rfl

/-- Outside the range of `R`, `setPartLamOfSolution N R κ r k` vanishes. -/
theorem setPartLamOfSolution_eq_zero_of_not_mem (N : ReevrpNetwork n) {F : ℕ}
    {R : Fin F → List (Fin (n + 2))} (κ : Fin F → VehicleType)
    {r : List (Fin (n + 2))} (hr : r ∉ Set.range R) (k : ExtendedVehicleType) :
    setPartLamOfSolution N R κ r k = 0 := by
  classical
  rw [setPartLamOfSolution_def]
  exact Finset.sum_eq_zero fun f _ ↦ by
    have hne : R f ≠ r := fun heq ↦ hr ⟨f, heq⟩
    simp [hne]

/-- Evaluating `setPartLamOfSolution` at `R f` when `R` is injective and `k = .ev`. -/
@[simp] theorem setPartLamOfSolution_apply_ev {N : ReevrpNetwork n} {F : ℕ}
    {R : Fin F → List (Fin (n + 2))} (hinj : Function.Injective R)
    (κ : Fin F → VehicleType) (f : Fin F) :
    setPartLamOfSolution N R κ (R f) .ev =
      if κ f = .hybrid ∧ pathDist N (R f) ≤ N.evRange then 1 else 0 := by
  classical
  rw [setPartLamOfSolution_def, Finset.sum_eq_single f]
  · simp
  · intro f' _ hne
    have hrne : R f' ≠ R f := fun h ↦ hne (hinj h)
    simp [hrne]
  · intro hf; exact (hf (Finset.mem_univ f)).elim

/-- Evaluating `setPartLamOfSolution` at `R f` when `R` is injective and `k = .nonEV`. -/
@[simp] theorem setPartLamOfSolution_apply_nonEV {N : ReevrpNetwork n} {F : ℕ}
    {R : Fin F → List (Fin (n + 2))} (hinj : Function.Injective R)
    (κ : Fin F → VehicleType) (f : Fin F) :
    setPartLamOfSolution N R κ (R f) .nonEV =
      if κ f = .hybrid ∧ N.evRange < pathDist N (R f) then 1 else 0 := by
  classical
  rw [setPartLamOfSolution_def, Finset.sum_eq_single f]
  · simp
  · intro f' _ hne
    have hrne : R f' ≠ R f := fun h ↦ hne (hinj h)
    simp [hrne]
  · intro hf; exact (hf (Finset.mem_univ f)).elim

/-- Evaluating `setPartLamOfSolution` at `R f` when `R` is injective and `k = .conventional`. -/
@[simp] theorem setPartLamOfSolution_apply_conventional {N : ReevrpNetwork n} {F : ℕ}
    {R : Fin F → List (Fin (n + 2))} (hinj : Function.Injective R)
    (κ : Fin F → VehicleType) (f : Fin F) :
    setPartLamOfSolution N R κ (R f) .conventional =
      if κ f = .conventional then 1 else 0 := by
  classical
  rw [setPartLamOfSolution_def, Finset.sum_eq_single f]
  · simp
  · intro f' _ hne
    have hrne : R f' ≠ R f := fun h ↦ hne (hinj h)
    simp [hrne]
  · intro hf; exact (hf (Finset.mem_univ f)).elim

/-- Every route `R f` of an injective assignment has total weight `1` across all extended
vehicle types. -/
theorem sum_setPartLamOfSolution_apply {N : ReevrpNetwork n} {F : ℕ}
    {R : Fin F → List (Fin (n + 2))} (hinj : Function.Injective R)
    (κ : Fin F → VehicleType) (f : Fin F) :
    (∑ k : ExtendedVehicleType, setPartLamOfSolution N R κ (R f) k) = 1 := by
  rw [sum_extendedVehicleType, setPartLamOfSolution_apply_ev hinj,
    setPartLamOfSolution_apply_nonEV hinj, setPartLamOfSolution_apply_conventional hinj]
  cases κ f with
  | hybrid =>
    by_cases hd : pathDist N (R f) ≤ N.evRange
    · simp [hd, not_lt.mpr hd]
    · have hgt : N.evRange < pathDist N (R f) := lt_of_not_ge hd
      simp [hd, hgt]
  | conventional => simp

/-- Every route `R f` of an injective assignment has combined hybrid weight `1` if `κ f = .hybrid`
and `0` otherwise. -/
theorem setPartLamOfSolution_hybrid_sum {N : ReevrpNetwork n} {F : ℕ}
    {R : Fin F → List (Fin (n + 2))} (hinj : Function.Injective R)
    (κ : Fin F → VehicleType) (f : Fin F) :
    setPartLamOfSolution N R κ (R f) .ev + setPartLamOfSolution N R κ (R f) .nonEV =
      if κ f = .hybrid then 1 else 0 := by
  rw [setPartLamOfSolution_apply_ev hinj, setPartLamOfSolution_apply_nonEV hinj]
  cases κ f with
  | hybrid =>
    by_cases hd : pathDist N (R f) ≤ N.evRange
    · simp [hd, not_lt.mpr hd]
    · have hgt : N.evRange < pathDist N (R f) := lt_of_not_ge hd
      simp [hd, hgt]
  | conventional => simp

/-- When `R` is injective, every value of `setPartLamOfSolution N R κ r k` is either `0` or `1`. -/
theorem setPartLamOfSolution_binary {N : ReevrpNetwork n} {F : ℕ}
    {R : Fin F → List (Fin (n + 2))} (hinj : Function.Injective R)
    (κ : Fin F → VehicleType) (r : List (Fin (n + 2))) (k : ExtendedVehicleType) :
    setPartLamOfSolution N R κ r k = 0 ∨ setPartLamOfSolution N R κ r k = 1 := by
  by_cases hmem : r ∈ Set.range R
  · obtain ⟨f, rfl⟩ := hmem
    cases k with
    | ev => rw [setPartLamOfSolution_apply_ev hinj]; split_ifs <;> simp
    | nonEV => rw [setPartLamOfSolution_apply_nonEV hinj]; split_ifs <;> simp
    | conventional => rw [setPartLamOfSolution_apply_conventional hinj]; split_ifs <;> simp
  · left; exact setPartLamOfSolution_eq_zero_of_not_mem N κ hmem k

/-- Re-indexing a weighted sum over `ngRouteFinset hN ng` along an injective route family `R`. -/
theorem sum_ngRouteFinset_mul_setPartLamOfSolution {N : ReevrpNetwork n}
    {hN : N.IsWellFormed} {ng : NgSets n} {F : ℕ}
    {R : Fin F → List (Fin (n + 2))} (hinj : Function.Injective R)
    (hmem : ∀ f : Fin F, R f ∈ ngRouteFinset hN ng) (κ : Fin F → VehicleType)
    (g : List (Fin (n + 2)) → ℝ) (k : ExtendedVehicleType) :
    (∑ r ∈ ngRouteFinset hN ng, g r * setPartLamOfSolution N R κ r k) =
      ∑ f : Fin F, g (R f) * setPartLamOfSolution N R κ (R f) k := by
  have hzero : ∀ r ∈ ngRouteFinset hN ng, r ∉ Finset.univ.image R →
      g r * setPartLamOfSolution N R κ r k = 0 := by
    intro r _ hr
    have hnot : r ∉ Set.range R :=
      fun ⟨f, hf⟩ ↦ hr (Finset.mem_image.mpr ⟨f, Finset.mem_univ f, hf⟩)
    rw [setPartLamOfSolution_eq_zero_of_not_mem N κ hnot k, mul_zero]
  have hsub : Finset.univ.image R ⊆ ngRouteFinset hN ng := by
    intro r hr; obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hr; exact hmem f
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image fun a _ b _ hab ↦ hinj hab]

/-- **Proposition 1 (feasibility)**: on a well-formed network satisfying `HasPathTriangleIneq`,
every feasible REEVRP solution `(R, κ)` maps via `setPartLamOfSolution` to a feasible IP solution
of `(eq:model)` for every `ng : NgSets n`. -/
theorem setPartLamOfSolution_isSetPartFeasible {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (htri : N.HasPathTriangleIneq) (ng : NgSets n) {F : ℕ}
    {R : Fin F → List (Fin (n + 2))} {κ : Fin F → VehicleType}
    (hsol : N.IsReevrpSolution F R κ) :
    N.IsSetPartFeasible ng hN (setPartLamOfSolution N R κ) := by
  let lam := setPartLamOfSolution N R κ
  have hinj : Function.Injective R := hsol.routes_injective
  have hmem : ∀ f : Fin F, R f ∈ ngRouteFinset hN ng :=
    fun f ↦ route_mem_ngRouteFinset hN ng (hsol.isRoute f)
  have hnonneg : ∀ r ∈ ngRouteFinset hN ng, ∀ k : ExtendedVehicleType, 0 ≤ lam r k := by
    intro r _ k
    rcases setPartLamOfSolution_binary hinj κ r k with h0 | h1
    · dsimp only [lam]; rw [h0]
    · dsimp only [lam]; rw [h1]; exact zero_le_one
  refine ⟨⟨fun i hi ↦ ?_, ?_, ?_, fun p hp hp_dist ↦ ?_, fun r _ hgt ↦ ?_,
      fun r hr k ↦ ?_, hnonneg⟩, fun r _ k ↦ setPartLamOfSolution_binary hinj κ r k⟩
  · calc (∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng, (nodeVisits i r : ℝ) * lam r k)
        = ∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType, (nodeVisits i r : ℝ) * lam r k :=
          Finset.sum_comm
      _ = ∑ r ∈ ngRouteFinset hN ng, (nodeVisits i r : ℝ) * ∑ k : ExtendedVehicleType, lam r k :=
          Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ f : Fin F, (nodeVisits i (R f) : ℝ) * ∑ k : ExtendedVehicleType, lam (R f) k := by
          have hsub : Finset.univ.image R ⊆ ngRouteFinset hN ng := by
            intro r hr; obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hr; exact hmem f
          have hzero : ∀ r ∈ ngRouteFinset hN ng, r ∉ Finset.univ.image R →
              (nodeVisits i r : ℝ) * ∑ k : ExtendedVehicleType, lam r k = 0 := by
            intro r _ hr
            have hnot : r ∉ Set.range R :=
              fun ⟨f, hf⟩ ↦ hr (Finset.mem_image.mpr ⟨f, Finset.mem_univ f, hf⟩)
            simp [lam, setPartLamOfSolution_eq_zero_of_not_mem N κ hnot]
          rw [← Finset.sum_subset hsub hzero, Finset.sum_image fun a _ b _ hab ↦ hinj hab]
      _ = ∑ f : Fin F, (nodeVisits i (R f) : ℝ) := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [sum_setPartLamOfSolution_apply hinj κ f, mul_one]
      _ = ((∑ f : Fin F, nodeVisits i (R f) : ℕ) : ℝ) := by push_cast; rfl
      _ = 1 := by rw [hsol.sum_nodeVisits_eq_one hi]; norm_num
  · have hev := sum_ngRouteFinset_mul_setPartLamOfSolution hinj hmem κ (fun _ ↦ 1) .ev
    have hnon := sum_ngRouteFinset_mul_setPartLamOfSolution hinj hmem κ (fun _ ↦ 1) .nonEV
    simp only [one_mul] at hev hnon
    rw [Finset.sum_add_distrib, hev, hnon, ← Finset.sum_add_distrib]
    have hsum : (∑ f : Fin F, (lam (R f) .ev + lam (R f) .nonEV)) =
        ((Finset.univ.filter fun f : Fin F ↦ κ f = .hybrid).card : ℝ) := by
      simp_rw [lam, setPartLamOfSolution_hybrid_sum hinj κ]
      rw [Finset.sum_boole]
    rw [hsum]
    exact Nat.cast_le.mpr (hsol.fleet_le .hybrid)
  · have hconv := sum_ngRouteFinset_mul_setPartLamOfSolution hinj hmem κ (fun _ ↦ 1) .conventional
    simp only [one_mul] at hconv
    rw [hconv]
    have hsum : (∑ f : Fin F, lam (R f) .conventional) =
        ((Finset.univ.filter fun f : Fin F ↦ κ f = .conventional).card : ℝ) := by
      simp_rw [lam, setPartLamOfSolution_apply_conventional hinj κ]
      rw [Finset.sum_boole]
    rw [hsum]
    exact Nat.cast_le.mpr (hsol.fleet_le .conventional)
  · classical
    let A : Finset (Fin F) := Finset.univ.filter fun f : Fin F ↦
      κ f = .hybrid ∧ N.evRange < pathDist N (R f)
    have hswap : (∑ e ∈ pathClosureArcs N p,
        ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV) =
        ∑ f ∈ A, ((∑ e ∈ pathClosureArcs N p, arcVisits e.1 e.2 (R f) : ℕ) : ℝ) := by
      calc ∑ e ∈ pathClosureArcs N p,
              ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV
          = ∑ e ∈ pathClosureArcs N p,
              ∑ f : Fin F, (arcVisits e.1 e.2 (R f) : ℝ) * lam (R f) .nonEV :=
            Finset.sum_congr rfl fun e _ ↦
              sum_ngRouteFinset_mul_setPartLamOfSolution hinj hmem κ
                (fun r ↦ (arcVisits e.1 e.2 r : ℝ)) .nonEV
        _ = ∑ f : Fin F, ∑ e ∈ pathClosureArcs N p,
              (arcVisits e.1 e.2 (R f) : ℝ) * lam (R f) .nonEV := Finset.sum_comm
        _ = ∑ f : Fin F, if f ∈ A then
              ((∑ e ∈ pathClosureArcs N p, arcVisits e.1 e.2 (R f) : ℕ) : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [← Finset.sum_mul]
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, lam,
              setPartLamOfSolution_apply_nonEV hinj]
            split_ifs <;> simp
        _ = ∑ f ∈ A, ((∑ e ∈ pathClosureArcs N p, arcVisits e.1 e.2 (R f) : ℕ) : ℝ) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hswap]
    let V : Fin F → Finset (Fin (n + 2)) := fun f ↦
      (pathInterior p).toFinset.filter fun v ↦ v ∈ R f
    have hroute_le : ∀ f ∈ A, (∑ e ∈ pathClosureArcs N p, arcVisits e.1 e.2 (R f)) ≤ (V f).card :=
      fun f hf ↦ sum_arcVisits_closure_le_of_route hN htri (hsol.isRoute f) hp hp_dist
        (Finset.mem_filter.mp hf).2.2
    have hdisj : Set.PairwiseDisjoint (A : Set (Fin F)) V := by
      intro f₁ _ f₂ _ hne
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      have hv_int : v ∈ pathInterior p := List.mem_toFinset.mp (Finset.mem_filter.mp hv₁).1
      have hv_cust : v ∈ customerNodes n := hp.isDepotPath.mem_pathInterior hv_int
      exact hsol.disjoint_customer_mem hne hv_cust
        (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
    have hsub_int : A.biUnion V ⊆ (pathInterior p).toFinset := by
      intro v hv
      obtain ⟨f, _, hvf⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_filter.mp hvf).1
    have hcard_sum : (∑ f ∈ A, (V f).card) ≤ (arcPairs p).length - 1 := by
      calc (∑ f ∈ A, (V f).card)
          = (A.biUnion V).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (pathInterior p).toFinset.card := Finset.card_le_card hsub_int
        _ ≤ (pathInterior p).length := List.toFinset_card_le _
        _ = (arcPairs p).length - 1 := length_pathInterior_eq_length_arcPairs_sub_one hp.isDepotPath
    have hnat_le : (∑ f ∈ A, ∑ e ∈ pathClosureArcs N p, arcVisits e.1 e.2 (R f)) ≤
        (arcPairs p).length - 1 :=
      (Finset.sum_le_sum hroute_le).trans hcard_sum
    have harcs_pos : 1 ≤ (arcPairs p).length := by
      rw [length_arcPairs]; have := hp.isDepotPath.length_ge_three; omega
    calc (∑ f ∈ A, ((∑ e ∈ pathClosureArcs N p, arcVisits e.1 e.2 (R f) : ℕ) : ℝ))
        = ((∑ f ∈ A, ∑ e ∈ pathClosureArcs N p, arcVisits e.1 e.2 (R f) : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ (((arcPairs p).length - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat_le
      _ = ((arcPairs p).length : ℝ) - 1 := by rw [Nat.cast_sub harcs_pos, Nat.cast_one]
  · by_cases hrange : r ∈ Set.range R
    · obtain ⟨f, rfl⟩ := hrange
      rw [setPartLamOfSolution_apply_ev hinj]
      simp [not_le.mpr hgt]
    · exact setPartLamOfSolution_eq_zero_of_not_mem N κ hrange .ev
  · have hnot : r ∉ Set.range R := fun ⟨f, hf⟩ ↦ hr (hf ▸ hmem f)
    exact setPartLamOfSolution_eq_zero_of_not_mem N κ hnot k

/-- Corollary of Proposition 1 when `N.graph = completeReevrpGraph n` and `N` satisfies the
three-arc triangle inequality `HasArcTriangleIneq`. -/
theorem setPartLamOfSolution_isSetPartFeasible_of_eq_complete {N : ReevrpNetwork n}
    (hN : N.IsWellFormed) (harc : N.HasArcTriangleIneq) (hgraph : N.graph = completeReevrpGraph n)
    (ng : NgSets n) {F : ℕ} {R : Fin F → List (Fin (n + 2))} {κ : Fin F → VehicleType}
    (hsol : N.IsReevrpSolution F R κ) :
    N.IsSetPartFeasible ng hN (setPartLamOfSolution N R κ) :=
  setPartLamOfSolution_isSetPartFeasible hN
    (harc.hasPathTriangleIneq_of_eq_complete hgraph fun _ _ h ↦ hN.dist_nonneg h) ng hsol

/-- Corollary of Proposition 1 when `N.dist` dominates the quiver shortest-path distances
`shortestPathDist` on `N.graph.AdjHom`. -/
theorem setPartLamOfSolution_isSetPartFeasible_of_le_shortestPathDist {N : ReevrpNetwork n}
    (hN : N.IsWellFormed)
    (hsp : ∀ u w, N.graph.Adj u w →
      ((N.dist u w : ℝ) : WithTop ℝ) ≤
        @Quiver.shortestPathDist (Fin (n + 2)) ⟨N.graph.AdjHom⟩ ℝ _ _
          (fun {a b} _ ↦ N.dist a b) u w)
    (ng : NgSets n) {F : ℕ} {R : Fin F → List (Fin (n + 2))} {κ : Fin F → VehicleType}
    (hsol : N.IsReevrpSolution F R κ) :
    N.IsSetPartFeasible ng hN (setPartLamOfSolution N R κ) :=
  setPartLamOfSolution_isSetPartFeasible hN
    (hasPathTriangleIneq_of_nonneg_of_le_shortestPathDist N (fun _ _ h ↦ hN.dist_nonneg h) hsp)
    ng hsol

/-- **Proposition 1 (cost preservation)**: `setPartCost` at `setPartLamOfSolution N R κ` equals
`reevrpCost N R κ`. -/
theorem setPartCost_setPartLamOfSolution_eq {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (ng : NgSets n) {F : ℕ} {R : Fin F → List (Fin (n + 2))} {κ : Fin F → VehicleType}
    (hsol : N.IsReevrpSolution F R κ) :
    setPartCost N ng hN (setPartLamOfSolution N R κ) = reevrpCost N R κ := by
  have hinj : Function.Injective R := hsol.routes_injective
  have hmem : ∀ f : Fin F, R f ∈ ngRouteFinset hN ng :=
    fun f ↦ route_mem_ngRouteFinset hN ng (hsol.isRoute f)
  rw [setPartCost_def, Finset.sum_comm]
  have hterm : ∀ k : ExtendedVehicleType,
      (∑ r ∈ ngRouteFinset hN ng, setPartRouteCost N r k * setPartLamOfSolution N R κ r k) =
        ∑ f : Fin F, setPartRouteCost N (R f) k * setPartLamOfSolution N R κ (R f) k :=
    fun k ↦ sum_ngRouteFinset_mul_setPartLamOfSolution hinj hmem κ
      (fun r ↦ setPartRouteCost N r k) k
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_comm, reevrpCost_def]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [sum_extendedVehicleType, setPartLamOfSolution_apply_ev hinj,
    setPartLamOfSolution_apply_nonEV hinj, setPartLamOfSolution_apply_conventional hinj]
  cases κ f with
  | hybrid =>
    by_cases hd : pathDist N (R f) ≤ N.evRange
    · simp [hd, not_lt.mpr hd, setPartRouteCost_ev_eq_pathCost hd]
    · have hgt : N.evRange < pathDist N (R f) := lt_of_not_ge hd
      simp [hd, hgt, setPartRouteCost_nonEV_eq_pathCost hgt.le]
  | conventional => simp

end PropositionOne

/-! ### Proposition 2: Extracting REEVRP solutions from `(eq:model)` and optimality equivalence -/

section PropositionTwo

variable {n : ℕ}

/-- Finite set of active routes (`0 < lam r .ev + lam r .nonEV + lam r .conventional`) in an IP
solution of `(eq:model)`. -/
noncomputable def activeNgRoutes (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) : Finset (List (Fin (n + 2))) := by
  classical
  exact (ngRouteFinset hN ng).filter fun r ↦ 0 < lam r .ev + lam r .nonEV + lam r .conventional

/-- Definitional unfolding of `activeNgRoutes`. -/
lemma activeNgRoutes_def (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) :
    activeNgRoutes N ng hN lam = by
      classical
      exact (ngRouteFinset hN ng).filter fun r ↦
        0 < lam r .ev + lam r .nonEV + lam r .conventional := rfl

@[simp, grind =] theorem mem_activeNgRoutes_iff {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    {r : List (Fin (n + 2))} :
    r ∈ activeNgRoutes N ng hN lam ↔
      r ∈ ngRouteFinset hN ng ∧ 0 < lam r .ev + lam r .nonEV + lam r .conventional := by
  classical rw [activeNgRoutes_def, Finset.mem_filter]

/-- Any active route in an IP-feasible solution of `(eq:model)` selects a unique vehicle mode
`k ∈ {.ev, .nonEV, .conventional}` with weight `1` and `0` on the other two modes. -/
theorem setPartFeasible_active_mode_unique {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam) {r : List (Fin (n + 2))}
    (hr : r ∈ activeNgRoutes N ng hN lam) :
    (lam r .ev = 1 ∧ lam r .nonEV = 0 ∧ lam r .conventional = 0) ∨
    (lam r .ev = 0 ∧ lam r .nonEV = 1 ∧ lam r .conventional = 0) ∨
    (lam r .ev = 0 ∧ lam r .nonEV = 0 ∧ lam r .conventional = 1) := by
  obtain ⟨hr_ng, hr_pos⟩ := mem_activeNgRoutes_iff.mp hr
  have hng := (mem_ngRouteFinset_iff hN ng).mp hr_ng
  obtain ⟨i, hi, hir⟩ := hng.isDepotPath.exists_customer_mem
  have hnv : (1 : ℝ) ≤ (nodeVisits i r : ℝ) := Nat.one_le_cast.mpr (nodeVisits_pos_iff.mpr hir)
  have hdeg : (∑ k : ExtendedVehicleType,
      ∑ r' ∈ ngRouteFinset hN ng, (nodeVisits i r' : ℝ) * lam r' k) = 1 := hlam.degrees hi
  have hsum_r : (∑ k : ExtendedVehicleType, (nodeVisits i r : ℝ) * lam r k) ≤ 1 := by
    rw [← hdeg]
    exact Finset.sum_le_sum fun k _ ↦ Finset.single_le_sum
      (fun r' _ ↦ mul_nonneg (Nat.cast_nonneg _) (hlam.isSetPartLPFeasible.nonneg_all r' k)) hr_ng
  rw [← Finset.mul_sum, sum_extendedVehicleType] at hsum_r
  have hle1 : lam r .ev + lam r .nonEV + lam r .conventional ≤ 1 :=
    (le_mul_of_one_le_left hr_pos.le hnv).trans hsum_r
  rcases hlam.binary hr_ng .ev with he0 | he1 <;>
    rcases hlam.binary hr_ng .nonEV with hn0 | hn1 <;>
    rcases hlam.binary hr_ng .conventional with hc0 | hc1
  · exfalso; linarith
  · right; right; exact ⟨he0, hn0, hc1⟩
  · right; left; exact ⟨he0, hn1, hc0⟩
  · exfalso; linarith
  · left; exact ⟨he1, hn0, hc0⟩
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith

private lemma setPartFeasible_inactive_eq_zero {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam) {r : List (Fin (n + 2))}
    (hr_ng : r ∈ ngRouteFinset hN ng) (hrA : r ∉ activeNgRoutes N ng hN lam) :
    lam r .ev = 0 ∧ lam r .nonEV = 0 ∧ lam r .conventional = 0 := by
  have he := hlam.isSetPartLPFeasible.nonneg hr_ng .ev
  have hn := hlam.isSetPartLPFeasible.nonneg hr_ng .nonEV
  have hc := hlam.isSetPartLPFeasible.nonneg hr_ng .conventional
  have hle0 : lam r .ev + lam r .nonEV + lam r .conventional ≤ 0 :=
    not_lt.mp fun hp ↦ hrA (mem_activeNgRoutes_iff.mpr ⟨hr_ng, hp⟩)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma setPartFeasible_active_nodeVisits_le_one {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam) {r : List (Fin (n + 2))}
    (hr : r ∈ activeNgRoutes N ng hN lam) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    nodeVisits i r ≤ 1 := by
  obtain ⟨hr_ng, _⟩ := mem_activeNgRoutes_iff.mp hr
  have hsum_one : lam r .ev + lam r .nonEV + lam r .conventional = 1 := by
    rcases setPartFeasible_active_mode_unique hlam hr with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
  have hdeg : (∑ k : ExtendedVehicleType,
      ∑ r' ∈ ngRouteFinset hN ng, (nodeVisits i r' : ℝ) * lam r' k) = 1 := hlam.degrees hi
  have hle : (nodeVisits i r : ℝ) * (lam r .ev + lam r .nonEV + lam r .conventional) ≤ 1 := by
    rw [← hdeg, ← sum_extendedVehicleType, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ Finset.single_le_sum
      (fun r' _ ↦ mul_nonneg (Nat.cast_nonneg _) (hlam.isSetPartLPFeasible.nonneg_all r' k)) hr_ng
  rw [hsum_one, mul_one] at hle
  exact_mod_cast hle

private lemma setPartFeasible_active_isRoute {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam) {r : List (Fin (n + 2))}
    (hr : r ∈ activeNgRoutes N ng hN lam) : N.IsRoute r := by
  have hr_ng := (mem_ngRouteFinset_iff hN ng).mp (mem_activeNgRoutes_iff.mp hr).1
  have hdp := hr_ng.isDepotPath
  have hnodup_mid : (pathInterior r).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro v
    by_cases hv : v ∈ pathInterior r
    · have hvc := hdp.mem_pathInterior hv
      have hnv := setPartFeasible_active_nodeVisits_le_one hlam hr hvc
      have hsub : (pathInterior r).count v ≤ r.count v := (pathInterior_sublist r).count_le v
      rw [← nodeVisits_def] at hsub
      exact hsub.trans hnv
    · simp [List.count_eq_zero.mpr hv]
  exact ⟨hdp, hdp.nodup_iff_interior_nodup.mpr hnodup_mid, hr_ng.demand_le, hr_ng.duration_le⟩

private lemma setPartFeasible_active_sum_nodeVisits {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    (∑ r ∈ activeNgRoutes N ng hN lam, nodeVisits i r) = 1 := by
  have hdeg := hlam.degrees hi
  rw [Finset.sum_comm] at hdeg
  have hterm : ∀ r ∈ ngRouteFinset hN ng,
      (∑ k : ExtendedVehicleType, (nodeVisits i r : ℝ) * lam r k) =
        if r ∈ activeNgRoutes N ng hN lam then (nodeVisits i r : ℝ) else 0 := by
    intro r hr_ng
    rw [← Finset.mul_sum, sum_extendedVehicleType]
    by_cases ha : r ∈ activeNgRoutes N ng hN lam
    · simp only [ha, ↓reduceIte]
      rcases setPartFeasible_active_mode_unique hlam ha with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]
    · simp only [ha, ↓reduceIte]
      obtain ⟨he, hn, hc⟩ := setPartFeasible_inactive_eq_zero hlam hr_ng ha
      rw [he, hn, hc]; simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter] at hdeg
  have hfilt : (ngRouteFinset hN ng).filter (fun r ↦ r ∈ activeNgRoutes N ng hN lam) =
      activeNgRoutes N ng hN lam := by
    ext r; simp only [Finset.mem_filter, mem_activeNgRoutes_iff]; tauto
  rw [hfilt] at hdeg
  exact_mod_cast hdeg

/-- Any active route in `.nonEV` mode in an IP-feasible solution of `(eq:model)` must strictly
exceed `N.evRange` (from `(eq:ipec)` applied to `p = r` itself). -/
theorem setPartFeasible_active_nonEV_dist_gt {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam) {r : List (Fin (n + 2))}
    (hr : r ∈ activeNgRoutes N ng hN lam) (hnon : lam r .nonEV = 1) :
    N.evRange < pathDist N r := by
  by_contra hle
  have hdist_le : pathDist N r ≤ N.evRange := not_lt.mp hle
  have hr_route : N.IsRoute r := setPartFeasible_active_isRoute hlam hr
  have hr_ng := (mem_activeNgRoutes_iff.mp hr).1
  have hipec := hlam.ipec hr_route hdist_le
  have hterm_le : ∀ e ∈ pathClosureArcs N r,
      (arcVisits e.1 e.2 r : ℝ) ≤
        ∑ r' ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r' : ℝ) * lam r' .nonEV := by
    intro e _
    have h1 : (arcVisits e.1 e.2 r : ℝ) = (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV := by
      rw [hnon, mul_one]
    rw [h1]
    exact Finset.single_le_sum
      (fun r' _ ↦ mul_nonneg (Nat.cast_nonneg _) (hlam.isSetPartLPFeasible.nonneg_all r' .nonEV))
      hr_ng
  have harcs_sub : (arcPairs r).toFinset ⊆ pathClosureArcs N r := fun e he ↦
    arcPairs_subset_pathClosureArcs hr_route.isDepotPath.isChain (List.mem_toFinset.mp he)
  have hsum_ge : ((arcPairs r).length : ℝ) ≤
      ∑ e ∈ pathClosureArcs N r, (arcVisits e.1 e.2 r : ℝ) := by
    have hsub_sum : (∑ e ∈ (arcPairs r).toFinset, (arcVisits e.1 e.2 r : ℝ)) ≤
        ∑ e ∈ pathClosureArcs N r, (arcVisits e.1 e.2 r : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg harcs_sub fun e _ _ ↦ Nat.cast_nonneg _
    have hcard_eq : (∑ e ∈ (arcPairs r).toFinset, (arcVisits e.1 e.2 r : ℝ)) =
        ((arcPairs r).length : ℝ) := by
      have hones : ∀ e ∈ (arcPairs r).toFinset, (arcVisits e.1 e.2 r : ℝ) = 1 := fun e he ↦ by
        rw [(arcVisits_eq_one_iff_of_nodup hr_route.nodup).mpr (List.mem_toFinset.mp he),
          Nat.cast_one]
      rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_arcPairs_toFinset_of_nodup hr_route.nodup, length_arcPairs]
    exact hcard_eq.symm.trans_le hsub_sum
  have hcontr := hsum_ge.trans ((Finset.sum_le_sum hterm_le).trans hipec)
  linarith

/-- Extraction of a concrete REEVRP route-fleet pair `(F, (R, κ))` from any variable assignment
`lam` supported on `activeNgRoutes N ng hN lam` (Section 4.2, Proposition 2). -/
noncomputable def solutionOfSetPartLam (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) :
    Σ F : ℕ, (Fin F → List (Fin (n + 2))) × (Fin F → VehicleType) := by
  classical
  let A := activeNgRoutes N ng hN lam
  exact ⟨A.card,
    (fun f ↦ (A.equivFin.symm f).1,
     fun f ↦ if lam (A.equivFin.symm f).1 .conventional = 1 then .conventional else .hybrid)⟩

/-- Definitional unfolding of `solutionOfSetPartLam`. -/
lemma solutionOfSetPartLam_def (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) :
    solutionOfSetPartLam N ng hN lam = by
      classical
      let A := activeNgRoutes N ng hN lam
      exact ⟨A.card,
        (fun f ↦ (A.equivFin.symm f).1,
         fun f ↦ if lam (A.equivFin.symm f).1 .conventional = 1 then .conventional else .hybrid)⟩ :=
  rfl

/-- **Proposition 2 (feasibility)**: every IP-feasible solution of `(eq:model)` maps via
`solutionOfSetPartLam` to a feasible REEVRP solution (without needing `HasPathTriangleIneq`). -/
theorem solutionOfSetPartLam_isReevrpSolution {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam) :
    N.IsReevrpSolution (solutionOfSetPartLam N ng hN lam).1
      (solutionOfSetPartLam N ng hN lam).2.1 (solutionOfSetPartLam N ng hN lam).2.2 := by
  classical
  let A := activeNgRoutes N ng hN lam
  have hsol_eq : solutionOfSetPartLam N ng hN lam =
      ⟨A.card,
        (fun f ↦ (A.equivFin.symm f).1,
         fun f ↦ if lam (A.equivFin.symm f).1 .conventional = 1 then .conventional else .hybrid)⟩ :=
    rfl
  rw [hsol_eq]
  refine ⟨fun f ↦ setPartFeasible_active_isRoute hlam (A.equivFin.symm f).2, fun i hi ↦ ?_,
    fun k ↦ ?_⟩
  · have hbij : (∑ f : Fin A.card, nodeVisits i (A.equivFin.symm f).1) =
        ∑ r ∈ A, nodeVisits i r := by
      rw [← Finset.sum_coe_sort A]
      exact Finset.sum_equiv A.equivFin.symm (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    rw [hbij, setPartFeasible_active_sum_nodeVisits hlam hi]
  · cases k with
    | hybrid =>
      have hcard_eq : ((Finset.univ.filter fun f : Fin A.card ↦
          (if lam (A.equivFin.symm f).1 .conventional = 1
            then VehicleType.conventional else .hybrid) = .hybrid).card : ℝ) =
          ∑ r ∈ ngRouteFinset hN ng, (lam r .ev + lam r .nonEV) := by
        have hsum_f : ((Finset.univ.filter fun f : Fin A.card ↦
            (if lam (A.equivFin.symm f).1 .conventional = 1 then VehicleType.conventional
              else .hybrid) = .hybrid).card : ℝ) =
            ∑ f : Fin A.card,
              if lam (A.equivFin.symm f).1 .conventional = 1 then (0 : ℝ) else 1 := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          by_cases hc : lam (A.equivFin.symm f).1 .conventional = 1 <;> simp [hc]
        have hsum_A : (∑ f : Fin A.card,
            if lam (A.equivFin.symm f).1 .conventional = 1 then (0 : ℝ) else 1) =
            ∑ r ∈ A, if lam r .conventional = 1 then (0 : ℝ) else 1 := by
          rw [← Finset.sum_coe_sort A]
          exact Finset.sum_equiv A.equivFin.symm (fun _ ↦ by simp) (fun _ _ ↦ rfl)
        rw [hsum_f, hsum_A]
        have hzero_out : ∀ r ∈ ngRouteFinset hN ng, r ∉ A → lam r .ev + lam r .nonEV = 0 := by
          intro r hr_ng hrA
          obtain ⟨he, hn, _⟩ := setPartFeasible_inactive_eq_zero hlam hr_ng hrA
          rw [he, hn, add_zero]
        have hsub : A ⊆ ngRouteFinset hN ng := fun r hr ↦ (mem_activeNgRoutes_iff.mp hr).1
        rw [← Finset.sum_subset hsub hzero_out]
        refine Finset.sum_congr rfl fun r hrA ↦ ?_
        rcases setPartFeasible_active_mode_unique hlam hrA with
          ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]
      have hfleet : (∑ r ∈ ngRouteFinset hN ng, (lam r .ev + lam r .nonEV)) ≤
          (N.fleetAvail .hybrid : ℝ) := hlam.fleet_hybrid_le
      exact_mod_cast hcard_eq.symm ▸ hfleet
    | conventional =>
      have hcard_eq : ((Finset.univ.filter fun f : Fin A.card ↦
          (if lam (A.equivFin.symm f).1 .conventional = 1
            then VehicleType.conventional else .hybrid) = .conventional).card : ℝ) =
          ∑ r ∈ ngRouteFinset hN ng, lam r .conventional := by
        have hsum_f : ((Finset.univ.filter fun f : Fin A.card ↦
            (if lam (A.equivFin.symm f).1 .conventional = 1 then VehicleType.conventional
              else .hybrid) = .conventional).card : ℝ) =
            ∑ f : Fin A.card,
              if lam (A.equivFin.symm f).1 .conventional = 1 then (1 : ℝ) else 0 := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          by_cases hc : lam (A.equivFin.symm f).1 .conventional = 1 <;> simp [hc]
        have hsum_A : (∑ f : Fin A.card,
            if lam (A.equivFin.symm f).1 .conventional = 1 then (1 : ℝ) else 0) =
            ∑ r ∈ A, if lam r .conventional = 1 then (1 : ℝ) else 0 := by
          rw [← Finset.sum_coe_sort A]
          exact Finset.sum_equiv A.equivFin.symm (fun _ ↦ by simp) (fun _ _ ↦ rfl)
        rw [hsum_f, hsum_A]
        have hzero_out : ∀ r ∈ ngRouteFinset hN ng, r ∉ A → lam r .conventional = 0 := by
          intro r hr_ng hrA
          exact (setPartFeasible_inactive_eq_zero hlam hr_ng hrA).2.2
        have hsub : A ⊆ ngRouteFinset hN ng := fun r hr ↦ (mem_activeNgRoutes_iff.mp hr).1
        rw [← Finset.sum_subset hsub hzero_out]
        refine Finset.sum_congr rfl fun r hrA ↦ ?_
        rcases setPartFeasible_active_mode_unique hlam hrA with
          ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> simp [h3]
      have hfleet : (∑ r ∈ ngRouteFinset hN ng, lam r .conventional) ≤
          (N.fleetAvail .conventional : ℝ) := hlam.fleet_conventional_le
      exact_mod_cast hcard_eq.symm ▸ hfleet

/-- **Proposition 2 (cost preservation)**: `reevrpCost` of the extracted solution
`solutionOfSetPartLam N ng hN lam` equals `setPartCost N ng hN lam`. -/
theorem reevrpCost_solutionOfSetPartLam_eq {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam) :
    reevrpCost N (solutionOfSetPartLam N ng hN lam).2.1
      (solutionOfSetPartLam N ng hN lam).2.2 = setPartCost N ng hN lam := by
  classical
  let A := activeNgRoutes N ng hN lam
  have hsol_eq : solutionOfSetPartLam N ng hN lam =
      ⟨A.card,
        (fun f ↦ (A.equivFin.symm f).1,
         fun f ↦ if lam (A.equivFin.symm f).1 .conventional = 1 then .conventional else .hybrid)⟩ :=
    rfl
  rw [reevrpCost_def, hsol_eq]
  dsimp only
  have hbij : (∑ f : Fin A.card, pathCost N (A.equivFin.symm f).1
        (if lam (A.equivFin.symm f).1 .conventional = 1 then .conventional else .hybrid)) =
      ∑ r ∈ A, pathCost N r (if lam r .conventional = 1 then .conventional else .hybrid) := by
    rw [← Finset.sum_coe_sort A]
    exact Finset.sum_equiv A.equivFin.symm (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  rw [hbij, setPartCost_def]
  have hsub : A ⊆ ngRouteFinset hN ng := fun r hr ↦ (mem_activeNgRoutes_iff.mp hr).1
  have hzero_out : ∀ r ∈ ngRouteFinset hN ng, r ∉ A →
      (∑ k : ExtendedVehicleType, setPartRouteCost N r k * lam r k) = 0 := by
    intro r hr_ng hrA
    obtain ⟨he, hn, hc⟩ := setPartFeasible_inactive_eq_zero hlam hr_ng hrA
    rw [sum_extendedVehicleType, he, hn, hc]; simp
  rw [← Finset.sum_subset hsub hzero_out]
  refine Finset.sum_congr rfl fun r hrA ↦ ?_
  have hr_ng := (mem_activeNgRoutes_iff.mp hrA).1
  rw [sum_extendedVehicleType]
  rcases setPartFeasible_active_mode_unique hlam hrA with
    ⟨he1, hn0, hc0⟩ | ⟨he0, hn1, hc0⟩ | ⟨he0, hn0, hc1⟩
  · have hle : pathDist N r ≤ N.evRange := by
      by_contra hgt
      have := hlam.ev_eq_zero hr_ng (lt_of_not_ge hgt)
      linarith
    simp [hc0, he1, hn0, setPartRouteCost_ev_eq_pathCost hle]
  · have hgt := setPartFeasible_active_nonEV_dist_gt hlam hrA hn1
    simp [hc0, he0, hn1, setPartRouteCost_nonEV_eq_pathCost hgt.le]
  · simp [hc1, he0, hn0]

/-- Equivalence of feasibility between `(eq:model)` and the REEVRP on well-formed networks
satisfying `HasPathTriangleIneq`. -/
theorem setPartFeasible_iff_reevrpSolution {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (htri : N.HasPathTriangleIneq) (ng : NgSets n) :
    (∃ lam, N.IsSetPartFeasible ng hN lam) ↔ ∃ F R κ, N.IsReevrpSolution F R κ := by
  constructor
  · rintro ⟨lam, hlam⟩
    exact ⟨_, _, _, solutionOfSetPartLam_isReevrpSolution hlam⟩
  · rintro ⟨F, R, κ, hsol⟩
    exact ⟨setPartLamOfSolution N R κ, setPartLamOfSolution_isSetPartFeasible hN htri ng hsol⟩

/-- Exact equality between feasible objective value sets `setPartObjImage N ng hN` and
`reevrpObjImage N` on well-formed networks with `HasPathTriangleIneq`. -/
theorem setPartObjImage_eq_reevrpObjImage {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (htri : N.HasPathTriangleIneq) (ng : NgSets n) :
    setPartObjImage N ng hN = reevrpObjImage N := by
  ext c
  rw [mem_setPartObjImage_iff, mem_reevrpObjImage_iff]
  constructor
  · rintro ⟨lam, hlam, rfl⟩
    exact ⟨_, _, _, solutionOfSetPartLam_isReevrpSolution hlam,
      reevrpCost_solutionOfSetPartLam_eq hlam⟩
  · rintro ⟨F, R, κ, hsol, rfl⟩
    exact ⟨setPartLamOfSolution N R κ, setPartLamOfSolution_isSetPartFeasible hN htri ng hsol,
      setPartCost_setPartLamOfSolution_eq hN ng hsol⟩

/-- **Exact optimality equivalence**: `optSetPartCost N ng hN = optReevrpCost N` for any `ng`-sets
on a well-formed network satisfying `HasPathTriangleIneq`. -/
theorem optSetPartCost_eq_optReevrpCost {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (htri : N.HasPathTriangleIneq) (ng : NgSets n) :
    optSetPartCost N ng hN = optReevrpCost N := by
  rw [optSetPartCost_def, optReevrpCost_def, setPartObjImage_eq_reevrpObjImage hN htri ng]

/-- **Independence of `ng`-sets**: for any two `ng`-neighborhood families `ng₁` and `ng₂`,
`(eq:model)` has the same optimal integer value on well-formed networks with
`HasPathTriangleIneq`. -/
theorem optSetPartCost_congr_ngSets {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (htri : N.HasPathTriangleIneq) (ng₁ ng₂ : NgSets n) :
    optSetPartCost N ng₁ hN = optSetPartCost N ng₂ hN :=
  (optSetPartCost_eq_optReevrpCost hN htri ng₁).trans
    (optSetPartCost_eq_optReevrpCost hN htri ng₂).symm

end PropositionTwo

/-! ### Section 6.1 Pure-BEV specialization and big-`M` threshold -/

section PureBevSpecialization

variable {n : ℕ}

/-- Disallowing `.nonEV` variables in `(eq:model)` enforces the pure-BEV distance bound
`pathDist N r ≤ N.evRange` on every active `.ev` route. -/
theorem active_hybrid_dist_le_of_nonEV_eq_zero {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam)
    (hno : ∀ r ∈ ngRouteFinset hN ng, lam r .nonEV = 0)
    {r : List (Fin (n + 2))} (hr : r ∈ activeNgRoutes N ng hN lam)
    (hhyb : lam r .ev = 1 ∨ lam r .nonEV = 1) :
    lam r .ev = 1 ∧ lam r .nonEV = 0 ∧ pathDist N r ≤ N.evRange := by
  have hr_ng := (mem_activeNgRoutes_iff.mp hr).1
  have h0 := hno r hr_ng
  rcases hhyb with he1 | hn1
  · refine ⟨he1, h0, not_lt.mp fun hgt ↦ ?_⟩
    have := hlam.ev_eq_zero hr_ng hgt
    linarith
  · linarith

/-- Equivalence between pure-BEV IP feasibility in `(eq:model)` (all `.nonEV` variables zero) and
pure-BEV REEVRP solutions whose hybrid routes all stay within `N.evRange`. -/
theorem setPartFeasible_pureBEV_iff_reevrpSolution {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (htri : N.HasPathTriangleIneq) (ng : NgSets n) :
    (∃ lam, N.IsSetPartFeasible ng hN lam ∧ ∀ r, lam r .nonEV = 0) ↔
      ∃ F R κ, N.IsReevrpSolution F R κ ∧
        ∀ f : Fin F, κ f = .hybrid → pathDist N (R f) ≤ N.evRange := by
  constructor
  · rintro ⟨lam, hlam, hno⟩
    refine ⟨_, _, _, solutionOfSetPartLam_isReevrpSolution hlam, fun f hf ↦ ?_⟩
    classical
    let A := activeNgRoutes N ng hN lam
    have hfa : (A.equivFin.symm f).1 ∈ A := (A.equivFin.symm f).2
    have hnot_conv : lam (A.equivFin.symm f).1 .conventional ≠ 1 := by
      intro hc
      have hconv : (solutionOfSetPartLam N ng hN lam).2.2 f = .conventional := by
        change (if lam (A.equivFin.symm f).1 .conventional = 1 then VehicleType.conventional
          else .hybrid) = .conventional
        simp [hc]
      rw [hconv] at hf; cases hf
    rcases setPartFeasible_active_mode_unique hlam hfa with ⟨he1, _, _⟩ | ⟨_, hn1, _⟩ | ⟨_, _, hc1⟩
    · exact (active_hybrid_dist_le_of_nonEV_eq_zero hlam (fun r _ ↦ hno r) hfa (Or.inl he1)).2.2
    · exact absurd (hn1.symm.trans (hno _)) one_ne_zero
    · exact absurd hc1 hnot_conv
  · rintro ⟨F, R, κ, hsol, hbev⟩
    refine ⟨setPartLamOfSolution N R κ, setPartLamOfSolution_isSetPartFeasible hN htri ng hsol,
      fun r ↦ ?_⟩
    by_cases hr : r ∈ Set.range R
    · obtain ⟨f, rfl⟩ := hr
      rw [setPartLamOfSolution_apply_nonEV hsol.routes_injective]
      split_ifs with h
      · exact absurd (hbev f h.1) (not_le.mpr h.2)
      · rfl
    · exact setPartLamOfSolution_eq_zero_of_not_mem N κ hr .nonEV

private lemma pathDist_with_costNonEV (N : ReevrpNetwork n) (M : ℝ) :
    ∀ p : List (Fin (n + 2)), pathDist { N with costNonEV := M } p = pathDist N p
  | [] => by simp
  | [_] => by simp
  | _ :: b :: t => by simp [pathDist_cons_cons, pathDist_with_costNonEV N M (b :: t)]

private lemma pathDemand_with_costNonEV (N : ReevrpNetwork n) (M : ℝ) :
    ∀ p : List (Fin (n + 2)), pathDemand { N with costNonEV := M } p = pathDemand N p
  | [] => by simp
  | _ :: t => by simp [pathDemand_cons, pathDemand_with_costNonEV N M t]

private lemma pathDuration_with_costNonEV (N : ReevrpNetwork n) (M : ℝ) :
    ∀ p : List (Fin (n + 2)), pathDuration { N with costNonEV := M } p = pathDuration N p
  | [] => by simp
  | [_] => by simp
  | _ :: b :: t => by simp [pathDuration_cons_cons, pathDuration_with_costNonEV N M (b :: t)]

private lemma isRoute_with_costNonEV {N : ReevrpNetwork n} {M : ℝ} {r : List (Fin (n + 2))}
    (hr : { N with costNonEV := M }.IsRoute r) : N.IsRoute r := by
  rcases ReevrpNetwork.isRoute_iff.mp hr with ⟨hdp, hnd, hdem, hdur⟩
  rcases ReevrpNetwork.isDepotPath_iff.mp hdp with ⟨hlen, hhd, hlast, hmid, hch⟩
  rw [pathDemand_with_costNonEV] at hdem
  rw [pathDuration_with_costNonEV] at hdur
  exact ⟨⟨hlen, hhd, hlast, hmid, hch⟩, hnd, hdem, hdur⟩

/-- **Big-`M` pure-BEV threshold theorem (REEVRP)**: if a pure-BEV solution `(R₀, κ₀)` exists and
`N.costNonEV` strictly exceeds `reevrpCost N R₀ κ₀ / (pathDist N r - N.evRange)` on every route
exceeding `N.evRange`, then any REEVRP solution with cost at most `reevrpCost N R₀ κ₀` (in
particular, every optimal solution) runs all hybrid vehicles strictly within EV range. -/
theorem pureBEV_of_optimal_of_large_costNonEV {N : ReevrpNetwork n}
    (hEV : 0 ≤ N.costEV) (hNonEV : 0 ≤ N.costNonEV) (hCV : 0 ≤ N.costCV)
    (hDE : 0 ≤ N.evRange) (hdist : ∀ i j, N.graph.Adj i j → 0 ≤ N.dist i j)
    {F₀ : ℕ} {R₀ : Fin F₀ → List (Fin (n + 2))} {κ₀ : Fin F₀ → VehicleType}
    (hM : ∀ r : List (Fin (n + 2)), N.IsRoute r → N.evRange < pathDist N r →
      reevrpCost N R₀ κ₀ < N.costNonEV * (pathDist N r - N.evRange))
    {F : ℕ} {R : Fin F → List (Fin (n + 2))} {κ : Fin F → VehicleType}
    (hsol : N.IsReevrpSolution F R κ) (hle : reevrpCost N R κ ≤ reevrpCost N R₀ κ₀) :
    ∀ f : Fin F, κ f = .hybrid → pathDist N (R f) ≤ N.evRange := by
  intro f₀ hf₀
  by_contra hgt
  have hr_gt : N.evRange < pathDist N (R f₀) := lt_of_not_ge hgt
  have hterm_nonneg : ∀ f : Fin F, 0 ≤ pathCost N (R f) (κ f) := fun f ↦ by
    have hd : 0 ≤ pathDist N (R f) := pathDist_nonneg N (hsol.isRoute f).isDepotPath.isChain hdist
    cases κ f with
    | hybrid =>
      rw [pathCost_hybrid]
      exact add_nonneg (mul_nonneg hEV (le_min hd hDE)) (mul_nonneg hNonEV (le_max_right _ _))
    | conventional =>
      rw [pathCost_conventional]; exact mul_nonneg hCV hd
  have hcost_ge : pathCost N (R f₀) .hybrid ≤ reevrpCost N R κ := by
    rw [← hf₀, reevrpCost_def]
    exact Finset.single_le_sum (fun f _ ↦ hterm_nonneg f) (Finset.mem_univ f₀)
  have hhybrid_ge : N.costNonEV * (pathDist N (R f₀) - N.evRange) ≤ pathCost N (R f₀) .hybrid := by
    rw [pathCost_hybrid_of_gt hr_gt.le]
    have hEV_nonneg : 0 ≤ N.costEV * N.evRange := mul_nonneg hEV hDE
    linarith
  have hlt := hM (R f₀) (hsol.isRoute f₀) hr_gt
  linarith

/-- **Uniform big-`M` existence theorem (Section 6.1)**: given any pure-BEV solution `(R₀, κ₀)` on
`N`, there exists `M₀ > 0` such that for all `M ≥ M₀`, replacing `N.costNonEV` by `M` preserves
`(R₀, κ₀)`'s cost and forces every optimal (or `≤ reevrpCost N R₀ κ₀`) REEVRP solution to obey
`pathDist ≤ N.evRange` on all hybrid routes. -/
theorem exists_costNonEV_threshold_pureBEV {N : ReevrpNetwork n}
    (hEV : 0 ≤ N.costEV) (hCV : 0 ≤ N.costCV) (hDE : 0 ≤ N.evRange)
    (hdist : ∀ i j, N.graph.Adj i j → 0 ≤ N.dist i j)
    {F₀ : ℕ} {R₀ : Fin F₀ → List (Fin (n + 2))} {κ₀ : Fin F₀ → VehicleType}
    (hbev₀ : ∀ f : Fin F₀, κ₀ f = .hybrid → pathDist N (R₀ f) ≤ N.evRange) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M ≥ M₀,
      let N_M : ReevrpNetwork n := { N with costNonEV := M }
      (reevrpCost N_M R₀ κ₀ = reevrpCost N R₀ κ₀) ∧
      (∀ (F : ℕ) (R : Fin F → List (Fin (n + 2))) (κ : Fin F → VehicleType),
        N_M.IsReevrpSolution F R κ → reevrpCost N_M R κ ≤ reevrpCost N_M R₀ κ₀ →
          ∀ f : Fin F, κ f = .hybrid → pathDist N_M (R f) ≤ N_M.evRange) := by
  classical
  let Rgt : Finset (List (Fin (n + 2))) :=
    (routeFinset N).filter fun r ↦ N.evRange < pathDist N r
  have hpure_eq : ∀ M : ℝ,
      reevrpCost { N with costNonEV := M } R₀ κ₀ = reevrpCost N R₀ κ₀ := fun M ↦ by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    cases hkf : κ₀ f with
    | hybrid =>
      have hd : pathDist { N with costNonEV := M } (R₀ f) ≤ N.evRange := by
        rw [pathDist_with_costNonEV]; exact hbev₀ f hkf
      rw [pathCost_hybrid_of_le hd, pathCost_hybrid_of_le (hbev₀ f hkf),
        pathDist_with_costNonEV]
    | conventional => simp [pathCost_conventional, pathDist_with_costNonEV]
  by_cases hne : Rgt.Nonempty
  · let minEx : ℝ := Rgt.image (fun r ↦ pathDist N r - N.evRange) |>.min' (hne.image _)
    have hmin_pos : 0 < minEx := by
      have hmem := Finset.min'_mem (Rgt.image fun r ↦ pathDist N r - N.evRange) (hne.image _)
      obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmem
      have hr_gt := (Finset.mem_filter.mp hr).2
      linarith
    let M₀ : ℝ := max 1 ((|reevrpCost N R₀ κ₀| + 1) / minEx)
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨M₀, hM₀_pos, fun M hM ↦ ?_⟩
    dsimp only
    refine ⟨hpure_eq M, fun F R κ hsol hle ↦ ?_⟩
    have hM_pos : 0 < M := hM₀_pos.trans_le hM
    refine pureBEV_of_optimal_of_large_costNonEV (N := { N with costNonEV := M })
      hEV hM_pos.le hCV hDE hdist ?_ hsol hle
    intro r hr hr_gt
    rw [pathDist_with_costNonEV] at hr_gt ⊢
    have hr_Rgt : r ∈ Rgt :=
      Finset.mem_filter.mpr ⟨mem_routeFinset_iff.mpr (isRoute_with_costNonEV hr), hr_gt⟩
    have hex_ge : minEx ≤ pathDist N r - N.evRange :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr_Rgt)
    have hM_div : (|reevrpCost N R₀ κ₀| + 1) / minEx ≤ M := (le_max_right _ _).trans hM
    have hmul : |reevrpCost N R₀ κ₀| + 1 ≤ M * minEx := (div_le_iff₀ hmin_pos).mp hM_div
    have hprod : M * minEx ≤ M * (pathDist N r - N.evRange) :=
      mul_le_mul_of_nonneg_left hex_ge hM_pos.le
    have hpure_le : reevrpCost { N with costNonEV := M } R₀ κ₀ ≤ |reevrpCost N R₀ κ₀| := by
      rw [hpure_eq M]; exact le_abs_self _
    dsimp only; linarith
  · refine ⟨1, zero_lt_one, fun M _ ↦ ?_⟩
    dsimp only
    refine ⟨hpure_eq M, fun F R κ hsol _ f _ ↦ ?_⟩
    by_contra hgt
    have hr_gt : N.evRange < pathDist N (R f) := by
      rw [← pathDist_with_costNonEV N M]; exact lt_of_not_ge hgt
    exact hne ⟨R f, Finset.mem_filter.mpr
      ⟨mem_routeFinset_iff.mpr (isRoute_with_costNonEV (hsol.isRoute f)), hr_gt⟩⟩

/-- Set-partitioning big-`M` pure-BEV theorem: on a well-formed network with
`HasPathTriangleIneq`, if `N.costNonEV` strictly exceeds the penalty threshold over excess
distances relative to a pure-BEV solution, then every optimal solution of `(eq:model)` sets all
`.nonEV` variables to `0` and runs every active `.ev` route within `N.evRange`. -/
theorem setPart_pureBEV_of_optimal_of_large_costNonEV {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (htri : N.HasPathTriangleIneq) (ng : NgSets n) (hEV : 0 ≤ N.costEV)
    {F₀ : ℕ} {R₀ : Fin F₀ → List (Fin (n + 2))} {κ₀ : Fin F₀ → VehicleType}
    (hsol₀ : N.IsReevrpSolution F₀ R₀ κ₀)
    (hM : ∀ r : List (Fin (n + 2)), N.IsRoute r → N.evRange < pathDist N r →
      reevrpCost N R₀ κ₀ < N.costNonEV * (pathDist N r - N.evRange))
    {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam)
    (hopt : setPartCost N ng hN lam = optSetPartCost N ng hN) :
    (∀ r : List (Fin (n + 2)), lam r .nonEV = 0) ∧
      (∀ r ∈ activeNgRoutes N ng hN lam, lam r .ev = 1 → pathDist N r ≤ N.evRange) := by
  let sol := solutionOfSetPartLam N ng hN lam
  have hsol := solutionOfSetPartLam_isReevrpSolution hlam
  have hcost_le : reevrpCost N sol.2.1 sol.2.2 ≤ reevrpCost N R₀ κ₀ := by
    rw [reevrpCost_solutionOfSetPartLam_eq hlam, hopt, optSetPartCost_eq_optReevrpCost hN htri ng]
    exact optReevrpCost_le_of_isReevrpSolution hsol₀
  have hbev := pureBEV_of_optimal_of_large_costNonEV hEV
    (hEV.trans hN.costEV_lt_costNonEV.le) (hEV.trans hN.costEV_lt_costCV.le)
    hN.evRange_nonneg (fun _ _ h ↦ hN.dist_nonneg h) hM hsol hcost_le
  have hnonEV : ∀ r, lam r .nonEV = 0 := by
    intro r
    by_cases hr : r ∈ activeNgRoutes N ng hN lam
    · by_contra hne
      rcases setPartFeasible_active_mode_unique hlam hr with
        ⟨_, hn0, _⟩ | ⟨_, hn1, _⟩ | ⟨_, hn0, _⟩
      · exact hne hn0
      · have hgt := setPartFeasible_active_nonEV_dist_gt hlam hr hn1
        classical
        let A := activeNgRoutes N ng hN lam
        let f : Fin A.card := A.equivFin ⟨r, hr⟩
        have hf_eq : sol.2.1 f = r := by
          change (A.equivFin.symm (A.equivFin ⟨r, hr⟩)).1 = r; simp
        have hnot_conv : lam r .conventional ≠ 1 := by
          intro hc
          rcases setPartFeasible_active_mode_unique hlam hr with
            ⟨_, _, _⟩ | ⟨_, _, hc0⟩ | ⟨_, _, _⟩ <;> linarith
        have hf_hyb : sol.2.2 f = .hybrid := by
          change (if lam (A.equivFin.symm (A.equivFin ⟨r, hr⟩)).1 .conventional = 1
            then VehicleType.conventional else .hybrid) = .hybrid
          simp [hnot_conv]
        have hle := hbev f hf_hyb
        rw [hf_eq] at hle
        exact (not_lt.mpr hle) hgt
      · exact hne hn0
    · by_cases hr_ng : r ∈ ngRouteFinset hN ng
      · exact (setPartFeasible_inactive_eq_zero hlam hr_ng hr).2.1
      · exact hlam.support_subset hr_ng .nonEV
  refine ⟨hnonEV, fun r hr he1 ↦ ?_⟩
  exact (active_hybrid_dist_le_of_nonEV_eq_zero hlam (fun r _ ↦ hnonEV r) hr (Or.inl he1)).2.2

end PureBevSpecialization

/-! ### Concrete set-partitioning & pure-BEV witnesses on `baselineDemoNetwork` -/

section BaselineDemoWitness

/-- Set-partitioning IP feasibility of `setPartLamOfSolution` for `(demoRoutes,
demoFleetAllHybrid)` on `baselineDemoNetwork` under `demoNgSets` (Proposition 1 corollary). -/
theorem baselineDemo_isSetPartFeasible :
    baselineDemoNetwork.IsSetPartFeasible demoNgSets baselineDemoNetwork_isWellFormed
      (setPartLamOfSolution baselineDemoNetwork demoRoutes demoFleetAllHybrid) :=
  setPartLamOfSolution_isSetPartFeasible baselineDemoNetwork_isWellFormed
    baselineDemoNetwork_hasPathTriangleIneq demoNgSets baselineDemo_allHybrid_isReevrpSolution.1

/-- `setPartCost` of the induced set-partitioning assignment equals `reevrpCost` on
`(demoRoutes, demoFleetAllHybrid)`. -/
theorem baselineDemo_setPartCost_eq :
    setPartCost baselineDemoNetwork demoNgSets baselineDemoNetwork_isWellFormed
      (setPartLamOfSolution baselineDemoNetwork demoRoutes demoFleetAllHybrid) =
        reevrpCost baselineDemoNetwork demoRoutes demoFleetAllHybrid :=
  setPartCost_setPartLamOfSolution_eq baselineDemoNetwork_isWellFormed demoNgSets
    baselineDemo_allHybrid_isReevrpSolution.1

/-- Optimal set-partitioning cost on `baselineDemoNetwork` under `demoNgSets` equals
`optReevrpCost baselineDemoNetwork`. -/
theorem baselineDemo_optSetPartCost_eq_optReevrpCost :
    optSetPartCost baselineDemoNetwork demoNgSets baselineDemoNetwork_isWellFormed =
      optReevrpCost baselineDemoNetwork :=
  optSetPartCost_eq_optReevrpCost baselineDemoNetwork_isWellFormed
    baselineDemoNetwork_hasPathTriangleIneq demoNgSets

/-- `baselineDemoNetwork` attains its optimal set-partitioning value under `demoNgSets`, bounded
above by the all-hybrid REEVRP witness cost. -/
theorem baselineDemo_exists_optimal_setPartSol :
    (∃ lam, baselineDemoNetwork.IsSetPartFeasible demoNgSets
        baselineDemoNetwork_isWellFormed lam ∧
      setPartCost baselineDemoNetwork demoNgSets baselineDemoNetwork_isWellFormed lam =
        optSetPartCost baselineDemoNetwork demoNgSets baselineDemoNetwork_isWellFormed) ∧
      optSetPartCost baselineDemoNetwork demoNgSets baselineDemoNetwork_isWellFormed ≤
        reevrpCost baselineDemoNetwork demoRoutes demoFleetAllHybrid :=
  ⟨exists_optimal_setPartSol ⟨_, baselineDemo_isSetPartFeasible⟩,
    (optSetPartCost_le_of_isSetPartFeasible baselineDemo_isSetPartFeasible).trans_eq
      baselineDemo_setPartCost_eq⟩

/-- Pure-BEV variant of `baselineDemoNetwork` with Section 6.1 range `chicagoBevRange = 150`. -/
noncomputable def baselineDemoBevNetwork : ReevrpNetwork 4 :=
  { baselineDemoNetwork with evRange := chicagoBevRange }

/-- Definitional unfolding of `baselineDemoBevNetwork`. -/
lemma baselineDemoBevNetwork_def :
    baselineDemoBevNetwork = { baselineDemoNetwork with evRange := chicagoBevRange } := rfl

private lemma pathDist_baselineDemoBev (p : List (Fin 6)) :
    pathDist baselineDemoBevNetwork p = pathDist baselineDemoNetwork p := by
  induction p with
  | nil => simp
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp
    · simp [pathDist_cons_cons, ih]; rfl

private lemma pathDemand_baselineDemoBev (p : List (Fin 6)) :
    pathDemand baselineDemoBevNetwork p = pathDemand baselineDemoNetwork p := by
  induction p with
  | nil => simp
  | cons a t ih => simp [pathDemand_cons, ih]; rfl

private lemma pathDuration_baselineDemoBev (p : List (Fin 6)) :
    pathDuration baselineDemoBevNetwork p = pathDuration baselineDemoNetwork p := by
  induction p with
  | nil => simp
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp
    · simp [pathDuration_cons_cons, ih]; rfl

/-- `baselineDemoBevNetwork` is well-formed. -/
theorem baselineDemoBevNetwork_isWellFormed : baselineDemoBevNetwork.IsWellFormed := by
  rcases ReevrpNetwork.isWellFormed_iff.mp baselineDemoNetwork_isWellFormed with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, h13, h14⟩
  rw [ReevrpNetwork.isWellFormed_iff]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, h13, h14⟩
  change (0 : ℝ) ≤ 150; norm_num

/-- `baselineDemoBevNetwork` satisfies `HasPathTriangleIneq`. -/
theorem baselineDemoBevNetwork_hasPathTriangleIneq :
    baselineDemoBevNetwork.HasPathTriangleIneq := by
  intro p u w hp hu hw huw
  rw [pathDist_baselineDemoBev]
  exact baselineDemoNetwork_hasPathTriangleIneq hp hu hw huw

/-- Under `chicagoBevRange = 150`, both `demoRoute0` (`15` miles) and `demoRoute1` (`57` miles)
stay well within EV range (`150` miles). -/
theorem baselineDemoBev_routes_le_evRange :
    pathDist baselineDemoBevNetwork demoRoute0 ≤ baselineDemoBevNetwork.evRange ∧
      pathDist baselineDemoBevNetwork demoRoute1 ≤ baselineDemoBevNetwork.evRange := by
  rw [pathDist_baselineDemoBev, pathDist_baselineDemoBev]
  have hd0 : pathDist baselineDemoNetwork demoRoute0 = 15 := by
    change pathDist baselineDemoNetwork [0, 1, 5] = 15
    simp only [pathDist_cons_cons, pathDist_singleton]
    change (|(0 : ℝ) - 6| + |(0 : ℝ) - 2|) + ((|(6 : ℝ) - 1| + |(2 : ℝ) - 0|) + 0) = 15
    norm_num
  have hd1 : pathDist baselineDemoNetwork demoRoute1 = 57 := by
    change pathDist baselineDemoNetwork [0, 2, 3, 4, 5] = 57
    simp only [pathDist_cons_cons, pathDist_singleton]
    change (|(0 : ℝ) - 12| + |(0 : ℝ) - 6|) + ((|(12 : ℝ) - 15| + |(6 : ℝ) - 11|) +
      ((|(15 : ℝ) - 8| + |(11 : ℝ) - 14|) + ((|(8 : ℝ) - 1| + |(14 : ℝ) - 0|) + 0))) = 57
    norm_num
  rw [hd0, hd1]
  change (15 : ℝ) ≤ 150 ∧ (57 : ℝ) ≤ 150
  norm_num

/-- On `baselineDemoBevNetwork`, `(demoRoutes, demoFleetAllHybrid)` induces a feasible pure-BEV
set-partitioning solution whose `.nonEV` variables vanish everywhere. -/
theorem baselineDemoBev_isSetPartFeasible_and_nonEV_eq_zero :
    baselineDemoBevNetwork.IsSetPartFeasible demoNgSets baselineDemoBevNetwork_isWellFormed
        (setPartLamOfSolution baselineDemoBevNetwork demoRoutes demoFleetAllHybrid) ∧
      ∀ r : List (Fin 6),
        setPartLamOfSolution baselineDemoBevNetwork demoRoutes demoFleetAllHybrid r .nonEV = 0 := by
  have hsol : baselineDemoBevNetwork.IsReevrpSolution 2 demoRoutes demoFleetAllHybrid := by
    rcases ReevrpNetwork.isReevrpSolution_iff.mp baselineDemo_allHybrid_isReevrpSolution.1 with
      ⟨hR, hdeg, hfl⟩
    refine ⟨fun f ↦ ?_, hdeg, hfl⟩
    rcases ReevrpNetwork.isRoute_iff.mp (hR f) with ⟨hdp, hnd, hdem, hdur⟩
    rcases ReevrpNetwork.isDepotPath_iff.mp hdp with ⟨hlen, hhd, hlast, hmid, hch⟩
    rw [← pathDemand_baselineDemoBev] at hdem
    rw [← pathDuration_baselineDemoBev] at hdur
    exact ⟨⟨hlen, hhd, hlast, hmid, hch⟩, hnd, hdem, hdur⟩
  refine ⟨setPartLamOfSolution_isSetPartFeasible baselineDemoBevNetwork_isWellFormed
    baselineDemoBevNetwork_hasPathTriangleIneq demoNgSets hsol, fun r ↦ ?_⟩
  by_cases hr : r ∈ Set.range demoRoutes
  · obtain ⟨f, rfl⟩ := hr
    rw [setPartLamOfSolution_apply_nonEV hsol.routes_injective]
    have hle : pathDist baselineDemoBevNetwork (demoRoutes f) ≤ baselineDemoBevNetwork.evRange := by
      fin_cases f
      · exact baselineDemoBev_routes_le_evRange.1
      · exact baselineDemoBev_routes_le_evRange.2
    simp [not_lt.mpr hle]
  · exact setPartLamOfSolution_eq_zero_of_not_mem baselineDemoBevNetwork
      demoFleetAllHybrid hr .nonEV

end BaselineDemoWitness

end Papers.arxiv_2112_12769
