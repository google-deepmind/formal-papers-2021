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

public import Papers.arxiv_2112_12769.Routes

/-!
# REEVRP Semi-Feasible Schedules, Penalized Merit, and `O(1)` Incremental Evaluation

Formalization of the Section 5 penalized merit function, semi-feasible schedule carrier,
penalty-threshold theorems, and constant-time incremental route evaluation from Subramanyam,
Cokyasar, Larson, and Stinson,
*Joint Routing of Conventional and Range-Extended Electric Vehicles in a Large Metropolitan
Network* (`arXiv:2112.12769v2`, `content.tex`).

## Main declarations

- **Violations, schedule carrier, and semi-feasibility**: `capViolation`,
  `durViolation`, `ReevrpSchedule`, `schedCapViolation`,
  `schedDurViolation`, `schedTotalViolation`, `schedPenalizedCost`,
  `ReevrpNetwork.IsSemiFeasible`,
  `isReevrpSolution_iff_isSemiFeasible_and_violation_zero`,
  `finite_isSemiFeasible_set`.
- **Penalty threshold theorems (`eq:penalized_cost`, lines 576–584)**:
  `exists_feas_lt_infeas_penaltyThreshold`, `exists_lex_penaltyThreshold`.
- **Constant-time incremental route summary (`content.tex:615`)**:
  `RouteEval`, `mkRouteEval`, `IsRouteEval`, `routeEvalCost`,
  `routeEvalPenalized`, `routeEvalCost_eq_pathCost_of_isRouteEval`,
  `schedPenalizedCost_eq_sum_routeEvalPenalized`, `schedPenalizedCost_update_one`,
  `schedPenalizedCost_update_two`, and `O(1)` path metric updates under interior splice,
  deletion, insertion, replacement, 2-opt reversal, and 2-opt tail exchange.
- **Chicago baseline demo schedule & route summaries**: `demoSchedule`,
  `demoSchedule_isSemiFeasible`, `demoSchedule_schedTotalViolation`,
  `demoRoute0_mkRouteEval`, `demoRoute1_mkRouteEval`.

## Source correspondence

- `content.tex`:
  - Section 5 (`\label{eq:penalized_cost}`, lines 571–584): penalized merit function
    $\phi(R, \kappa)$ and penalty thresholds separating feasible from infeasible schedules.
  - Section 5.1 (`\label{sec:construction_heuristic}`, line 589): semi-feasible schedule carrier
    satisfying `(D1)` and `(D2)` without `(C2)`/`(C3)`.
  - Section 5.2 (lines 614–615): constant-time incremental evaluation of route costs using stored
    route distance, demand, duration, and excess-EV mileage $\max\{\delta_{r_f} - D_E, 0\}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_12769

/-! ### Semi-feasible schedules, constraint violations, and penalized merit -/

section SemiFeasibleAndPenalizedCost

variable {n : ℕ}

/-- Capacity violation `max (η_r - Q) 0` of a single route `r`. -/
def capViolation (N : ReevrpNetwork n) (r : List (Fin (n + 2))) : ℝ :=
  max (pathDemand N r - N.capacity) 0

/-- Definitional unfolding of `capViolation`. -/
lemma capViolation_def (N : ReevrpNetwork n) (r : List (Fin (n + 2))) :
    capViolation N r = max (pathDemand N r - N.capacity) 0 := rfl

/-- Capacity violation is always nonnegative. -/
theorem capViolation_nonneg (N : ReevrpNetwork n) (r : List (Fin (n + 2))) :
    0 ≤ capViolation N r := le_max_right _ _

@[simp, grind =] theorem capViolation_eq_zero_iff {N : ReevrpNetwork n} {r : List (Fin (n + 2))} :
    capViolation N r = 0 ↔ pathDemand N r ≤ N.capacity := by
  rw [capViolation_def, max_eq_right_iff, sub_nonpos]

/-- Capacity violation is strictly positive iff route demand exceeds `N.capacity`. -/
theorem capViolation_pos_iff {N : ReevrpNetwork n} {r : List (Fin (n + 2))} :
    0 < capViolation N r ↔ N.capacity < pathDemand N r := by
  rw [capViolation_def, lt_max_iff, sub_pos]; simp

/-- Duration violation `max (τ_r - T) 0` of a single route `r`. -/
def durViolation (N : ReevrpNetwork n) (r : List (Fin (n + 2))) : ℝ :=
  max (pathDuration N r - N.maxWorkTime) 0

/-- Definitional unfolding of `durViolation`. -/
lemma durViolation_def (N : ReevrpNetwork n) (r : List (Fin (n + 2))) :
    durViolation N r = max (pathDuration N r - N.maxWorkTime) 0 := rfl

/-- Duration violation is always nonnegative. -/
theorem durViolation_nonneg (N : ReevrpNetwork n) (r : List (Fin (n + 2))) :
    0 ≤ durViolation N r := le_max_right _ _

@[simp, grind =] theorem durViolation_eq_zero_iff {N : ReevrpNetwork n} {r : List (Fin (n + 2))} :
    durViolation N r = 0 ↔ pathDuration N r ≤ N.maxWorkTime := by
  rw [durViolation_def, max_eq_right_iff, sub_nonpos]

/-- Duration violation is strictly positive iff route duration exceeds `N.maxWorkTime`. -/
theorem durViolation_pos_iff {N : ReevrpNetwork n} {r : List (Fin (n + 2))} :
    0 < durViolation N r ↔ N.maxWorkTime < pathDuration N r := by
  rw [durViolation_def, lt_max_iff, sub_pos]; simp

/-- Route-and-fleet schedule `(R, κ)` with `fleetSize` routes. -/
structure ReevrpSchedule (n : ℕ) where
  /-- Number of active routes `F`. -/
  fleetSize : ℕ
  /-- Route list assigned to each vehicle index. -/
  routes : Fin fleetSize → List (Fin (n + 2))
  /-- Primary vehicle type assigned to each route. -/
  fleetType : Fin fleetSize → VehicleType

/-- Extensionality principle for `ReevrpSchedule n` modulo matching fleet sizes. -/
@[ext (iff := false)] theorem ReevrpSchedule.ext {s₁ s₂ : ReevrpSchedule n}
    (hF : s₁.fleetSize = s₂.fleetSize)
    (hR : ∀ f : Fin s₁.fleetSize, s₁.routes f = s₂.routes (f.cast hF))
    (hκ : ∀ f : Fin s₁.fleetSize, s₁.fleetType f = s₂.fleetType (f.cast hF)) : s₁ = s₂ := by
  rcases s₁ with ⟨F₁, R₁, κ₁⟩
  rcases s₂ with ⟨F₂, R₂, κ₂⟩
  dsimp only at hF hR hκ
  subst hF
  congr 1
  · funext f; exact hR f
  · funext f; exact hκ f

instance instDecidableEqReevrpSchedule (n : ℕ) : DecidableEq (ReevrpSchedule n) := fun s₁ s₂ ↦
  if hf : s₁.fleetSize = s₂.fleetSize then
    if hr : ∀ f : Fin s₁.fleetSize,
        s₁.routes f = s₂.routes (f.cast hf) ∧ s₁.fleetType f = s₂.fleetType (f.cast hf) then
      isTrue (ReevrpSchedule.ext hf (fun f ↦ (hr f).1) (fun f ↦ (hr f).2))
    else
      isFalse fun h ↦ by subst h; exact hr fun _ ↦ ⟨rfl, rfl⟩
  else
    isFalse fun h ↦ hf (congrArg ReevrpSchedule.fleetSize h)

/-- Total capacity violation summed across all routes of a schedule `s`. -/
def schedCapViolation (N : ReevrpNetwork n) (s : ReevrpSchedule n) : ℝ :=
  ∑ f : Fin s.fleetSize, capViolation N (s.routes f)

/-- Definitional unfolding of `schedCapViolation`. -/
lemma schedCapViolation_def (N : ReevrpNetwork n) (s : ReevrpSchedule n) :
    schedCapViolation N s = ∑ f : Fin s.fleetSize, capViolation N (s.routes f) := rfl

/-- Schedule capacity violation is always nonnegative. -/
theorem schedCapViolation_nonneg (N : ReevrpNetwork n) (s : ReevrpSchedule n) :
    0 ≤ schedCapViolation N s :=
  Finset.sum_nonneg fun f _ ↦ capViolation_nonneg N (s.routes f)

@[simp, grind =] theorem schedCapViolation_eq_zero_iff {N : ReevrpNetwork n}
    {s : ReevrpSchedule n} :
    schedCapViolation N s = 0 ↔ ∀ f : Fin s.fleetSize, pathDemand N (s.routes f) ≤ N.capacity := by
  rw [schedCapViolation_def,
    Finset.sum_eq_zero_iff_of_nonneg fun f _ ↦ capViolation_nonneg N (s.routes f)]
  simp

/-- Total duration violation summed across all routes of a schedule `s`. -/
def schedDurViolation (N : ReevrpNetwork n) (s : ReevrpSchedule n) : ℝ :=
  ∑ f : Fin s.fleetSize, durViolation N (s.routes f)

/-- Definitional unfolding of `schedDurViolation`. -/
lemma schedDurViolation_def (N : ReevrpNetwork n) (s : ReevrpSchedule n) :
    schedDurViolation N s = ∑ f : Fin s.fleetSize, durViolation N (s.routes f) := rfl

/-- Schedule duration violation is always nonnegative. -/
theorem schedDurViolation_nonneg (N : ReevrpNetwork n) (s : ReevrpSchedule n) :
    0 ≤ schedDurViolation N s :=
  Finset.sum_nonneg fun f _ ↦ durViolation_nonneg N (s.routes f)

@[simp, grind =] theorem schedDurViolation_eq_zero_iff {N : ReevrpNetwork n}
    {s : ReevrpSchedule n} :
    schedDurViolation N s = 0 ↔
      ∀ f : Fin s.fleetSize, pathDuration N (s.routes f) ≤ N.maxWorkTime := by
  rw [schedDurViolation_def,
    Finset.sum_eq_zero_iff_of_nonneg fun f _ ↦ durViolation_nonneg N (s.routes f)]
  simp

/-- Sum of total capacity and total duration violations across a schedule `s`. -/
def schedTotalViolation (N : ReevrpNetwork n) (s : ReevrpSchedule n) : ℝ :=
  schedCapViolation N s + schedDurViolation N s

/-- Definitional unfolding of `schedTotalViolation`. -/
lemma schedTotalViolation_def (N : ReevrpNetwork n) (s : ReevrpSchedule n) :
    schedTotalViolation N s = schedCapViolation N s + schedDurViolation N s := rfl

/-- Total schedule violation is always nonnegative. -/
theorem schedTotalViolation_nonneg (N : ReevrpNetwork n) (s : ReevrpSchedule n) :
    0 ≤ schedTotalViolation N s :=
  add_nonneg (schedCapViolation_nonneg N s) (schedDurViolation_nonneg N s)

/-- Total schedule violation vanishes iff both capacity and duration violations vanish. -/
@[simp, grind =] theorem schedTotalViolation_eq_zero_iff {N : ReevrpNetwork n}
    {s : ReevrpSchedule n} :
    schedTotalViolation N s = 0 ↔ schedCapViolation N s = 0 ∧ schedDurViolation N s = 0 := by
  rw [schedTotalViolation_def,
    add_eq_zero_iff_of_nonneg (schedCapViolation_nonneg N s) (schedDurViolation_nonneg N s)]

/-- Total schedule violation is strictly positive iff it is nonzero. -/
theorem schedTotalViolation_pos_iff {N : ReevrpNetwork n} {s : ReevrpSchedule n} :
    0 < schedTotalViolation N s ↔ schedTotalViolation N s ≠ 0 :=
  ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (schedTotalViolation_nonneg N s) h.symm⟩

/-- Penalized merit function `\phi(R, \kappa)` (`eq:penalized_cost`): routing cost plus weighted
capacity and duration constraint violations. -/
def schedPenalizedCost (N : ReevrpNetwork n) (φQ φT : ℝ) (s : ReevrpSchedule n) : ℝ :=
  reevrpCost N s.routes s.fleetType + φQ * schedCapViolation N s + φT * schedDurViolation N s

/-- Definitional unfolding of `schedPenalizedCost`. -/
lemma schedPenalizedCost_def (N : ReevrpNetwork n) (φQ φT : ℝ) (s : ReevrpSchedule n) :
    schedPenalizedCost N φQ φT s =
      reevrpCost N s.routes s.fleetType + φQ * schedCapViolation N s +
        φT * schedDurViolation N s := rfl

/-- Expansion of `schedPenalizedCost` as routing cost plus a single sum over routes matching
`eq:penalized_cost`. -/
theorem schedPenalizedCost_eq_sum (N : ReevrpNetwork n) (φQ φT : ℝ) (s : ReevrpSchedule n) :
    schedPenalizedCost N φQ φT s =
      reevrpCost N s.routes s.fleetType +
        ∑ f : Fin s.fleetSize,
          (φQ * capViolation N (s.routes f) + φT * durViolation N (s.routes f)) := by
  rw [schedPenalizedCost_def, schedCapViolation_def, schedDurViolation_def,
    Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]

/-- Under equal penalties `φQ = φT = φ`, penalized cost reduces to routing cost plus
`φ * schedTotalViolation N s`. -/
theorem schedPenalizedCost_eq_add_mul_total (N : ReevrpNetwork n) (φ : ℝ) (s : ReevrpSchedule n) :
    schedPenalizedCost N φ φ s =
      reevrpCost N s.routes s.fleetType + φ * schedTotalViolation N s := by
  rw [schedPenalizedCost_def, schedTotalViolation_def]; ring

/-- When a schedule has zero total violation, penalized cost equals routing cost. -/
theorem schedPenalizedCost_eq_reevrpCost_of_zero (N : ReevrpNetwork n) (φQ φT : ℝ)
    {s : ReevrpSchedule n} (hv : schedTotalViolation N s = 0) :
    schedPenalizedCost N φQ φT s = reevrpCost N s.routes s.fleetType := by
  obtain ⟨hc, hd⟩ := schedTotalViolation_eq_zero_iff.mp hv
  rw [schedPenalizedCost_def, hc, hd, mul_zero, mul_zero, add_zero, add_zero]

/-- A schedule `s` is semi-feasible for `N` when each route is a duplicate-free depot path, every
customer is visited exactly once, and vehicle counts obey `N.fleetAvail`. -/
def ReevrpNetwork.IsSemiFeasible (N : ReevrpNetwork n) (s : ReevrpSchedule n) : Prop :=
  (∀ f : Fin s.fleetSize, N.IsDepotPath (s.routes f) ∧ (s.routes f).Nodup) ∧
    (∀ i ∈ customerNodes n, (∑ f : Fin s.fleetSize, nodeVisits i (s.routes f)) = 1) ∧
    (∀ k : VehicleType,
      (Finset.univ.filter fun f : Fin s.fleetSize ↦ s.fleetType f = k).card ≤ N.fleetAvail k)

/-- Definitional unfolding of `ReevrpNetwork.IsSemiFeasible`. -/
lemma ReevrpNetwork.isSemiFeasible_def (N : ReevrpNetwork n) (s : ReevrpSchedule n) :
    N.IsSemiFeasible s =
      ((∀ f : Fin s.fleetSize, N.IsDepotPath (s.routes f) ∧ (s.routes f).Nodup) ∧
        (∀ i ∈ customerNodes n, (∑ f : Fin s.fleetSize, nodeVisits i (s.routes f)) = 1) ∧
        (∀ k : VehicleType,
          (Finset.univ.filter fun f : Fin s.fleetSize ↦ s.fleetType f = k).card ≤
            N.fleetAvail k)) := rfl

@[simp, grind =] theorem ReevrpNetwork.isSemiFeasible_iff {N : ReevrpNetwork n}
    {s : ReevrpSchedule n} :
    N.IsSemiFeasible s ↔
      (∀ f : Fin s.fleetSize, N.IsDepotPath (s.routes f) ∧ (s.routes f).Nodup) ∧
        (∀ i ∈ customerNodes n, (∑ f : Fin s.fleetSize, nodeVisits i (s.routes f)) = 1) ∧
        (∀ k : VehicleType,
          (Finset.univ.filter fun f : Fin s.fleetSize ↦ s.fleetType f = k).card ≤
            N.fleetAvail k) := Iff.rfl

namespace ReevrpNetwork.IsSemiFeasible

/-- Every route of a semi-feasible schedule is a depot path. -/
theorem isDepotPath {N : ReevrpNetwork n} {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    (f : Fin s.fleetSize) : N.IsDepotPath (s.routes f) := (hs.1 f).1

/-- Every route of a semi-feasible schedule is duplicate-free. -/
theorem nodup {N : ReevrpNetwork n} {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    (f : Fin s.fleetSize) : (s.routes f).Nodup := (hs.1 f).2

/-- Every customer node is visited once across a semi-feasible schedule. -/
theorem sum_nodeVisits_eq_one {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    (∑ f : Fin s.fleetSize, nodeVisits i (s.routes f)) = 1 := hs.2.1 i hi

/-- Vehicle counts per type obey `N.fleetAvail` in a semi-feasible schedule. -/
theorem fleet_le {N : ReevrpNetwork n} {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s)
    (k : VehicleType) :
    (Finset.univ.filter fun f : Fin s.fleetSize ↦ s.fleetType f = k).card ≤ N.fleetAvail k :=
  hs.2.2 k

/-- Each customer node is visited on a unique route of a semi-feasible schedule. -/
theorem existsUnique_route_mem {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    ∃! f : Fin s.fleetSize, i ∈ s.routes f := by
  have hsum := hs.sum_nodeVisits_eq_one hi
  have hex : ∃ f : Fin s.fleetSize, i ∈ s.routes f := by
    by_contra hnone
    push Not at hnone
    have hzero : (∑ f : Fin s.fleetSize, nodeVisits i (s.routes f)) = 0 :=
      Finset.sum_eq_zero fun f _ ↦ nodeVisits_eq_zero_iff.mpr (hnone f)
    omega
  obtain ⟨f₀, hf₀⟩ := hex
  refine ⟨f₀, hf₀, fun f₁ hf₁ ↦ ?_⟩
  by_contra hne
  have hv₀ := (nodeVisits_eq_one_iff_of_nodup (hs.nodup f₀)).mpr hf₀
  have hv₁ := (nodeVisits_eq_one_iff_of_nodup (hs.nodup f₁)).mpr hf₁
  have hpair : nodeVisits i (s.routes f₀) + nodeVisits i (s.routes f₁) =
      ∑ f ∈ ({f₀, f₁} : Finset (Fin s.fleetSize)), nodeVisits i (s.routes f) :=
    (Finset.sum_pair (f := fun f ↦ nodeVisits i (s.routes f)) (Ne.symm hne)).symm
  have hle : (∑ f ∈ ({f₀, f₁} : Finset (Fin s.fleetSize)), nodeVisits i (s.routes f)) ≤
      ∑ f : Fin s.fleetSize, nodeVisits i (s.routes f) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- Distinct routes in a semi-feasible schedule visit disjoint customer sets. -/
theorem disjoint_customer_mem {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) {f₁ f₂ : Fin s.fleetSize} (hf : f₁ ≠ f₂)
    {i : Fin (n + 2)} (hi : i ∈ customerNodes n) (h₁ : i ∈ s.routes f₁) :
    i ∉ s.routes f₂ := by
  intro h₂
  obtain ⟨_, _, huniq⟩ := hs.existsUnique_route_mem hi
  exact hf ((huniq f₁ h₁).trans (huniq f₂ h₂).symm)

/-- The route map `s.routes` of a semi-feasible schedule is injective. -/
theorem routes_injective {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) : Function.Injective s.routes := by
  intro f₁ f₂ heq
  obtain ⟨v, hvc, hv₁⟩ := (hs.isDepotPath f₁).exists_customer_mem
  have hv₂ : v ∈ s.routes f₂ := by rwa [← heq]
  obtain ⟨_, _, huniq⟩ := hs.existsUnique_route_mem hvc
  exact (huniq f₁ hv₁).trans (huniq f₂ hv₂).symm

/-- Every semi-feasible schedule uses at most `n` routes. -/
theorem fleetSize_le_card_customers {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) : s.fleetSize ≤ n := by
  classical
  let pick : Fin s.fleetSize → customerNodes n := fun f ↦
    let h := (hs.isDepotPath f).exists_customer_mem
    ⟨h.choose, h.choose_spec.1⟩
  have hinj : Function.Injective pick := by
    intro f₁ f₂ heq
    have h₁ := (hs.isDepotPath f₁).exists_customer_mem.choose_spec
    have h₂ := (hs.isDepotPath f₂).exists_customer_mem.choose_spec
    have hmem₂ : (pick f₁).1 ∈ s.routes f₂ := (congrArg Subtype.val heq) ▸ h₂.2
    obtain ⟨_, _, huniq⟩ := hs.existsUnique_route_mem h₁.1
    exact (huniq f₁ h₁.2).trans (huniq f₂ hmem₂).symm
  calc s.fleetSize = Fintype.card (Fin s.fleetSize) := (Fintype.card_fin s.fleetSize).symm
    _ ≤ Fintype.card (customerNodes n) := Fintype.card_le_of_injective pick hinj
    _ = (customerNodes n).card := Fintype.card_coe (customerNodes n)
    _ = n := card_customerNodes n

/-- Every route in a semi-feasible schedule has length at most `n + 2`. -/
theorem route_length_le_add_two {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) (f : Fin s.fleetSize) : (s.routes f).length ≤ n + 2 := by
  simpa using (hs.nodup f).length_le_card

/-- Every route in a semi-feasible schedule visits at least one customer node. -/
theorem interior_length_pos {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) (f : Fin s.fleetSize) :
    1 ≤ (pathInterior (s.routes f)).length := by
  have hlen := length_pathInterior (s.routes f)
  have h3 := (hs.isDepotPath f).length_ge_three
  omega

/-- The total number of customer positions across all route interiors equals `n`. -/
theorem sum_interior_length_eq {N : ReevrpNetwork n} {s : ReevrpSchedule n}
    (hs : N.IsSemiFeasible s) :
    (∑ f : Fin s.fleetSize, (pathInterior (s.routes f)).length) = n := by
  calc (∑ f : Fin s.fleetSize, (pathInterior (s.routes f)).length)
      = ∑ f : Fin s.fleetSize, ∑ i ∈ customerNodes n, nodeVisits i (s.routes f) :=
          Finset.sum_congr rfl fun f _ ↦
            (hs.isDepotPath f).sum_nodeVisits_customer_eq_length_interior.symm
    _ = ∑ i ∈ customerNodes n, ∑ f : Fin s.fleetSize, nodeVisits i (s.routes f) :=
          Finset.sum_comm
    _ = ∑ _i ∈ customerNodes n, 1 := Finset.sum_congr rfl fun i hi ↦ hs.sum_nodeVisits_eq_one hi
    _ = (customerNodes n).card := by simp
    _ = n := card_customerNodes n

end ReevrpNetwork.IsSemiFeasible

/-- Every feasible REEVRP solution induces a semi-feasible schedule. -/
theorem ReevrpNetwork.IsReevrpSolution.isSemiFeasible {N : ReevrpNetwork n} {F : ℕ}
    {R : Fin F → List (Fin (n + 2))} {κ : Fin F → VehicleType}
    (hsol : N.IsReevrpSolution F R κ) : N.IsSemiFeasible ⟨F, R, κ⟩ :=
  ⟨fun f ↦ ⟨(hsol.isRoute f).isDepotPath, (hsol.isRoute f).nodup⟩, hsol.2.1, hsol.2.2⟩

/-- Every feasible REEVRP solution has zero total constraint violation. -/
theorem ReevrpNetwork.IsReevrpSolution.schedTotalViolation_eq_zero {N : ReevrpNetwork n} {F : ℕ}
    {R : Fin F → List (Fin (n + 2))} {κ : Fin F → VehicleType}
    (hsol : N.IsReevrpSolution F R κ) : schedTotalViolation N ⟨F, R, κ⟩ = 0 :=
  schedTotalViolation_eq_zero_iff.mpr
    ⟨schedCapViolation_eq_zero_iff.mpr fun f ↦ (hsol.isRoute f).demand_le,
     schedDurViolation_eq_zero_iff.mpr fun f ↦ (hsol.isRoute f).duration_le⟩

/-- On any feasible REEVRP solution, penalized merit equals `reevrpCost`. -/
theorem ReevrpNetwork.IsReevrpSolution.schedPenalizedCost_eq {N : ReevrpNetwork n} (φQ φT : ℝ)
    {F : ℕ} {R : Fin F → List (Fin (n + 2))} {κ : Fin F → VehicleType}
    (hsol : N.IsReevrpSolution F R κ) :
    schedPenalizedCost N φQ φT ⟨F, R, κ⟩ = reevrpCost N R κ :=
  schedPenalizedCost_eq_reevrpCost_of_zero N φQ φT hsol.schedTotalViolation_eq_zero

/-- A semi-feasible schedule with zero capacity and duration violations is feasible. -/
theorem ReevrpNetwork.IsSemiFeasible.isReevrpSolution_of_violations_zero {N : ReevrpNetwork n}
    {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s) (hc : schedCapViolation N s = 0)
    (hd : schedDurViolation N s = 0) :
    N.IsReevrpSolution s.fleetSize s.routes s.fleetType :=
  ⟨fun f ↦ ⟨hs.isDepotPath f, hs.nodup f, schedCapViolation_eq_zero_iff.mp hc f,
    schedDurViolation_eq_zero_iff.mp hd f⟩, hs.2.1, hs.2.2⟩

/-- A semi-feasible schedule with zero total violation is a feasible REEVRP solution. -/
theorem ReevrpNetwork.IsSemiFeasible.isReevrpSolution_of_totalViolation_zero {N : ReevrpNetwork n}
    {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s) (hv : schedTotalViolation N s = 0) :
    N.IsReevrpSolution s.fleetSize s.routes s.fleetType :=
  have ⟨hc, hd⟩ := schedTotalViolation_eq_zero_iff.mp hv
  hs.isReevrpSolution_of_violations_zero hc hd

/-- Equivalence between `IsReevrpSolution` and semi-feasibility with zero total violation. -/
theorem isReevrpSolution_iff_isSemiFeasible_and_violation_zero (N : ReevrpNetwork n)
    (s : ReevrpSchedule n) :
    N.IsReevrpSolution s.fleetSize s.routes s.fleetType ↔
      N.IsSemiFeasible s ∧ schedTotalViolation N s = 0 :=
  ⟨fun h ↦ ⟨h.isSemiFeasible, h.schedTotalViolation_eq_zero⟩,
   fun ⟨hs, hv⟩ ↦ hs.isReevrpSolution_of_totalViolation_zero hv⟩

/-- The set of all semi-feasible schedules of `N` is finite. -/
theorem finite_isSemiFeasible_set (N : ReevrpNetwork n) :
    {s : ReevrpSchedule n | N.IsSemiFeasible s}.Finite := by
  have hlen : Finite {p : List (Fin (n + 2)) // p.length ≤ n + 2} :=
    (finite_isDepotPath_of_length_le (n := n) (n + 2)).to_subtype
  let embed : {s : ReevrpSchedule n // N.IsSemiFeasible s} →
      Σ F : Fin (n + 1),
        (Fin F.1 → {p : List (Fin (n + 2)) // p.length ≤ n + 2}) × (Fin F.1 → VehicleType) :=
    fun s ↦ ⟨⟨s.1.fleetSize, Nat.lt_succ_of_le s.2.fleetSize_le_card_customers⟩,
      (fun f ↦ ⟨s.1.routes f, s.2.route_length_le_add_two f⟩, s.1.fleetType)⟩
  have hinj : Function.Injective embed := by
    rintro ⟨⟨F₁, R₁, κ₁⟩, hs₁⟩ ⟨⟨F₂, R₂, κ₂⟩, hs₂⟩ heq
    have hF : F₁ = F₂ := Fin.ext_iff.mp (congrArg Sigma.fst heq)
    dsimp [embed] at heq hF; subst hF
    have hpair := eq_of_heq (Sigma.ext_iff.mp heq).2
    have hR : R₁ = R₂ := funext fun f ↦ congrArg Subtype.val (congrFun (congrArg Prod.fst hpair) f)
    have hκ : κ₁ = κ₂ := congrArg Prod.snd hpair
    subst hR hκ; rfl
  exact @Set.toFinite _ _ (Finite.of_injective embed hinj)

private lemma exists_pos_min_of_forall_pos (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, δ ≤ x := by
  by_cases h : A.Nonempty
  · refine ⟨A.min' h, ?_, fun x hx ↦ Finset.min'_le A x hx⟩
    rw [Finset.lt_min'_iff]; exact hA
  · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ h⟩

private lemma exists_cost_diff_bound (N : ReevrpNetwork n) (S : Finset (ReevrpSchedule n)) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ s₁ ∈ S, ∀ s₂ ∈ S,
        reevrpCost N s₁.routes s₁.fleetType - reevrpCost N s₂.routes s₂.fleetType ≤ B := by
  by_cases h : S.Nonempty
  · let img := S.image fun s ↦ |reevrpCost N s.routes s.fleetType|
    let M := img.max' (h.image _)
    have hM : ∀ s ∈ S, |reevrpCost N s.routes s.fleetType| ≤ M := fun s hs ↦
      Finset.le_max' img _ (Finset.mem_image_of_mem _ hs)
    obtain ⟨s₀, hs₀⟩ := h
    have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM s₀ hs₀)
    refine ⟨2 * M, by linarith, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    linarith [abs_le.mp (hM s₁ hs₁), abs_le.mp (hM s₂ hs₂)]
  · exact ⟨0, le_rfl, fun s₁ hs₁ ↦ absurd ⟨s₁, hs₁⟩ h⟩

/-- **Feasible-vs-infeasible penalty threshold (`content.tex:584`)**: there exists `Φ₀ > 0` such
that for all penalties `φQ, φT ≥ Φ₀`, every feasible schedule has strictly lower penalized merit
than every strictly infeasible semi-feasible schedule. -/
theorem exists_feas_lt_infeas_penaltyThreshold (N : ReevrpNetwork n) :
    ∃ Φ₀ : ℝ, 0 < Φ₀ ∧
      ∀ φQ φT : ℝ, Φ₀ ≤ φQ → Φ₀ ≤ φT →
        ∀ s₁ s₂ : ReevrpSchedule n,
          N.IsReevrpSolution s₁.fleetSize s₁.routes s₁.fleetType →
          N.IsSemiFeasible s₂ → 0 < schedTotalViolation N s₂ →
          schedPenalizedCost N φQ φT s₁ < schedPenalizedCost N φQ φT s₂ := by
  classical
  let S : Finset (ReevrpSchedule n) := (finite_isSemiFeasible_set N).toFinset
  have hmemS : ∀ {s : ReevrpSchedule n}, N.IsSemiFeasible s → s ∈ S :=
    fun hs ↦ (finite_isSemiFeasible_set N).mem_toFinset.mpr hs
  let posViols : Finset ℝ := (S.image (schedTotalViolation N)).filter (0 < ·)
  obtain ⟨vMin, hvMin_pos, hvMin_le⟩ :=
    exists_pos_min_of_forall_pos posViols fun _ hx ↦ (Finset.mem_filter.mp hx).2
  obtain ⟨B, hB_nonneg, hB_le⟩ := exists_cost_diff_bound N S
  let Φ₀ : ℝ := (B + 1) / vMin
  have hΦ₀_pos : 0 < Φ₀ := div_pos (by linarith) hvMin_pos
  have hΦ₀_mul : Φ₀ * vMin = B + 1 := div_mul_cancel₀ _ hvMin_pos.ne'
  refine ⟨Φ₀, hΦ₀_pos, fun φQ φT hQ hT s₁ s₂ hsol₁ hs₂ hv₂ ↦ ?_⟩
  have hmem₁ : s₁ ∈ S := hmemS hsol₁.isSemiFeasible
  have hmem₂ : s₂ ∈ S := hmemS hs₂
  have hv_le : vMin ≤ schedTotalViolation N s₂ :=
    hvMin_le _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hmem₂, hv₂⟩)
  have hcap_nonneg : 0 ≤ schedCapViolation N s₂ := schedCapViolation_nonneg N s₂
  have hdur_nonneg : 0 ≤ schedDurViolation N s₂ := schedDurViolation_nonneg N s₂
  have hpen_lb : Φ₀ * schedTotalViolation N s₂ ≤
      φQ * schedCapViolation N s₂ + φT * schedDurViolation N s₂ := by
    rw [schedTotalViolation_def, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hQ hcap_nonneg)
      (mul_le_mul_of_nonneg_right hT hdur_nonneg)
  have hmul : B + 1 ≤ Φ₀ * schedTotalViolation N s₂ := by
    rw [← hΦ₀_mul]
    exact mul_le_mul_of_nonneg_left hv_le hΦ₀_pos.le
  have hcost_diff := hB_le s₁ hmem₁ s₂ hmem₂
  have hpen₁ : schedPenalizedCost N φQ φT s₁ = reevrpCost N s₁.routes s₁.fleetType :=
    hsol₁.schedPenalizedCost_eq φQ φT
  rw [hpen₁, schedPenalizedCost_def]
  linarith

/-- **Lexicographic penalty threshold (`content.tex:582-584`)**: there exists `Φ₀ > 0` such that
for all `φ ≥ Φ₀` and semi-feasible schedules `s₁, s₂`, `schedPenalizedCost N φ φ s₁ <
schedPenalizedCost N φ φ s₂` implies `schedTotalViolation N s₁ ≤ schedTotalViolation N s₂`, and
on ties `reevrpCost N s₁.routes s₁.fleetType < reevrpCost N s₂.routes s₂.fleetType`. -/
theorem exists_lex_penaltyThreshold (N : ReevrpNetwork n) :
    ∃ Φ₀ : ℝ, 0 < Φ₀ ∧
      ∀ φ : ℝ, Φ₀ ≤ φ →
        ∀ s₁ s₂ : ReevrpSchedule n,
          N.IsSemiFeasible s₁ → N.IsSemiFeasible s₂ →
          schedPenalizedCost N φ φ s₁ < schedPenalizedCost N φ φ s₂ →
          schedTotalViolation N s₁ ≤ schedTotalViolation N s₂ ∧
            (schedTotalViolation N s₁ = schedTotalViolation N s₂ →
              reevrpCost N s₁.routes s₁.fleetType < reevrpCost N s₂.routes s₂.fleetType) := by
  classical
  let S : Finset (ReevrpSchedule n) := (finite_isSemiFeasible_set N).toFinset
  have hmemS : ∀ {s : ReevrpSchedule n}, N.IsSemiFeasible s → s ∈ S :=
    fun hs ↦ (finite_isSemiFeasible_set N).mem_toFinset.mpr hs
  let posDiffs : Finset ℝ :=
    ((S ×ˢ S).image fun p ↦ schedTotalViolation N p.1 - schedTotalViolation N p.2).filter (0 < ·)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ :=
    exists_pos_min_of_forall_pos posDiffs fun _ hx ↦ (Finset.mem_filter.mp hx).2
  obtain ⟨B, hB_nonneg, hB_le⟩ := exists_cost_diff_bound N S
  let Φ₀ : ℝ := (B + 1) / δ₀
  have hΦ₀_pos : 0 < Φ₀ := div_pos (by linarith) hδ₀_pos
  have hΦ₀_mul : Φ₀ * δ₀ = B + 1 := div_mul_cancel₀ _ hδ₀_pos.ne'
  refine ⟨Φ₀, hΦ₀_pos, fun φ hφ s₁ s₂ hs₁ hs₂ hlt ↦ ?_⟩
  rw [schedPenalizedCost_eq_add_mul_total, schedPenalizedCost_eq_add_mul_total] at hlt
  have hv_le : schedTotalViolation N s₁ ≤ schedTotalViolation N s₂ := by
    by_contra hv_gt
    push Not at hv_gt
    have hmem : schedTotalViolation N s₁ - schedTotalViolation N s₂ ∈ posDiffs :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨(s₁, s₂), Finset.mem_product.mpr ⟨hmemS hs₁, hmemS hs₂⟩, rfl⟩, sub_pos.mpr hv_gt⟩
    have hdiff_v := hδ₀_le _ hmem
    have hdiff_c := hB_le s₂ (hmemS hs₂) s₁ (hmemS hs₁)
    have hmul : B + 1 ≤ φ * (schedTotalViolation N s₁ - schedTotalViolation N s₂) := by
      have h1 : Φ₀ * δ₀ ≤ φ * δ₀ := mul_le_mul_of_nonneg_right hφ hδ₀_pos.le
      have h2 : φ * δ₀ ≤ φ * (schedTotalViolation N s₁ - schedTotalViolation N s₂) :=
        mul_le_mul_of_nonneg_left hdiff_v (hΦ₀_pos.le.trans hφ)
      linarith
    linarith
  refine ⟨hv_le, fun heq ↦ ?_⟩
  rw [heq] at hlt
  linarith

end SemiFeasibleAndPenalizedCost

/-! ### Constant-time incremental route summary and `O(1)` updates -/

section RouteEvalAndIncremental

variable {n : ℕ}

/-- Constant-time cached summary of a route's distance, demand, duration, and excess EV distance
(`content.tex:615`). -/
@[ext] structure RouteEval where
  /-- Total travel distance `δ_r`. -/
  distVal : ℝ
  /-- Total customer demand `η_r`. -/
  demandVal : ℝ
  /-- Total processing duration `τ_r`. -/
  durVal : ℝ
  /-- Excess travel distance beyond EV range `max (δ_r - D_E) 0`. -/
  excessEV : ℝ

/-- Constructs the `RouteEval` summary for a vertex list `r`. -/
def mkRouteEval (N : ReevrpNetwork n) (r : List (Fin (n + 2))) : RouteEval where
  distVal := pathDist N r
  demandVal := pathDemand N r
  durVal := pathDuration N r
  excessEV := max (pathDist N r - N.evRange) 0

/-- Definitional unfolding of `mkRouteEval`. -/
lemma mkRouteEval_def (N : ReevrpNetwork n) (r : List (Fin (n + 2))) :
    mkRouteEval N r =
      { distVal := pathDist N r
        demandVal := pathDemand N r
        durVal := pathDuration N r
        excessEV := max (pathDist N r - N.evRange) 0 } := rfl

/-- Predicate expressing that `e : RouteEval` accurately caches the metrics of route `r`. -/
def IsRouteEval (N : ReevrpNetwork n) (r : List (Fin (n + 2))) (e : RouteEval) : Prop :=
  e.distVal = pathDist N r ∧ e.demandVal = pathDemand N r ∧
    e.durVal = pathDuration N r ∧ e.excessEV = max (pathDist N r - N.evRange) 0

/-- Definitional unfolding of `IsRouteEval`. -/
lemma isRouteEval_def (N : ReevrpNetwork n) (r : List (Fin (n + 2))) (e : RouteEval) :
    IsRouteEval N r e =
      (e.distVal = pathDist N r ∧ e.demandVal = pathDemand N r ∧
        e.durVal = pathDuration N r ∧ e.excessEV = max (pathDist N r - N.evRange) 0) := rfl

@[simp, grind =] theorem isRouteEval_iff {N : ReevrpNetwork n} {r : List (Fin (n + 2))}
    {e : RouteEval} :
    IsRouteEval N r e ↔ e = mkRouteEval N r := by
  rw [isRouteEval_def, mkRouteEval_def, RouteEval.ext_iff]

/-- `mkRouteEval N r` satisfies `IsRouteEval N r`. -/
theorem mkRouteEval_isRouteEval (N : ReevrpNetwork n) (r : List (Fin (n + 2))) :
    IsRouteEval N r (mkRouteEval N r) := isRouteEval_iff.mpr rfl

/-- Constant-time travel cost evaluation from a cached `RouteEval` summary and vehicle type `k`. -/
def routeEvalCost (N : ReevrpNetwork n) (e : RouteEval) : VehicleType → ℝ
  | .hybrid => N.costEV * (e.distVal - e.excessEV) + N.costNonEV * e.excessEV
  | .conventional => N.costCV * e.distVal

/-- Definitional unfolding of `routeEvalCost`. -/
lemma routeEvalCost_def (N : ReevrpNetwork n) (e : RouteEval) (k : VehicleType) :
    routeEvalCost N e k = match k with
      | .hybrid => N.costEV * (e.distVal - e.excessEV) + N.costNonEV * e.excessEV
      | .conventional => N.costCV * e.distVal := rfl

@[simp, grind =] theorem routeEvalCost_hybrid (N : ReevrpNetwork n) (e : RouteEval) :
    routeEvalCost N e .hybrid =
      N.costEV * (e.distVal - e.excessEV) + N.costNonEV * e.excessEV := rfl

@[simp, grind =] theorem routeEvalCost_conventional (N : ReevrpNetwork n) (e : RouteEval) :
    routeEvalCost N e .conventional = N.costCV * e.distVal := rfl

/-- Under `IsRouteEval N r e`, `routeEvalCost N e k` equals `pathCost N r k`. -/
theorem routeEvalCost_eq_pathCost_of_isRouteEval {N : ReevrpNetwork n}
    {r : List (Fin (n + 2))} {e : RouteEval} (he : IsRouteEval N r e) (k : VehicleType) :
    routeEvalCost N e k = pathCost N r k := by
  rcases he with ⟨hd, _, _, hx⟩
  cases k with
  | hybrid =>
    have hsplit := min_pathDist_add_max_sub_zero N r
    rw [routeEvalCost_hybrid, pathCost_hybrid, hd, hx]
    have hmin : pathDist N r - max (pathDist N r - N.evRange) 0 = min (pathDist N r) N.evRange := by
      linarith
    rw [hmin]
  | conventional => rw [routeEvalCost_conventional, pathCost_conventional, hd]

/-- Evaluating `routeEvalCost` on `mkRouteEval N r` equals `pathCost N r k`. -/
theorem routeEvalCost_mkRouteEval (N : ReevrpNetwork n) (r : List (Fin (n + 2)))
    (k : VehicleType) :
    routeEvalCost N (mkRouteEval N r) k = pathCost N r k :=
  routeEvalCost_eq_pathCost_of_isRouteEval (mkRouteEval_isRouteEval N r) k

/-- Constant-time single-route penalized cost from a `RouteEval` summary. -/
def routeEvalPenalized (N : ReevrpNetwork n) (φQ φT : ℝ) (e : RouteEval)
    (k : VehicleType) : ℝ :=
  routeEvalCost N e k +
    φQ * max (e.demandVal - N.capacity) 0 + φT * max (e.durVal - N.maxWorkTime) 0

/-- Definitional unfolding of `routeEvalPenalized`. -/
lemma routeEvalPenalized_def (N : ReevrpNetwork n) (φQ φT : ℝ) (e : RouteEval)
    (k : VehicleType) :
    routeEvalPenalized N φQ φT e k =
      routeEvalCost N e k +
        φQ * max (e.demandVal - N.capacity) 0 + φT * max (e.durVal - N.maxWorkTime) 0 := rfl

/-- Under `IsRouteEval N r e`, `routeEvalPenalized` matches the route contribution to
`schedPenalizedCost`. -/
theorem routeEvalPenalized_eq_of_isRouteEval {N : ReevrpNetwork n} (φQ φT : ℝ)
    {r : List (Fin (n + 2))} {e : RouteEval} (he : IsRouteEval N r e) (k : VehicleType) :
    routeEvalPenalized N φQ φT e k =
      pathCost N r k + φQ * capViolation N r + φT * durViolation N r := by
  have hcost := routeEvalCost_eq_pathCost_of_isRouteEval he k
  rcases he with ⟨_, hq, ht, _⟩
  rw [routeEvalPenalized_def, hcost, hq, ht, capViolation_def, durViolation_def]

/-- Evaluating `routeEvalPenalized` on `mkRouteEval N r` matches the route contribution to
`schedPenalizedCost`. -/
theorem routeEvalPenalized_mkRouteEval (N : ReevrpNetwork n) (φQ φT : ℝ)
    (r : List (Fin (n + 2))) (k : VehicleType) :
    routeEvalPenalized N φQ φT (mkRouteEval N r) k =
      pathCost N r k + φQ * capViolation N r + φT * durViolation N r :=
  routeEvalPenalized_eq_of_isRouteEval φQ φT (mkRouteEval_isRouteEval N r) k

/-- `schedPenalizedCost` decomposes as the sum of `routeEvalPenalized` across the fleet. -/
theorem schedPenalizedCost_eq_sum_routeEvalPenalized (N : ReevrpNetwork n) (φQ φT : ℝ)
    (s : ReevrpSchedule n) :
    schedPenalizedCost N φQ φT s =
      ∑ f : Fin s.fleetSize,
        routeEvalPenalized N φQ φT (mkRouteEval N (s.routes f)) (s.fleetType f) := by
  rw [schedPenalizedCost_eq_sum, reevrpCost_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [routeEvalPenalized_mkRouteEval]
  ring

/-- `O(1)` schedule penalized-cost update when replacing one route `f₀` by `r'`. -/
theorem schedPenalizedCost_update_one (N : ReevrpNetwork n) (φQ φT : ℝ)
    (s : ReevrpSchedule n) (f₀ : Fin s.fleetSize) (r' : List (Fin (n + 2))) :
    schedPenalizedCost N φQ φT { s with routes := Function.update s.routes f₀ r' } =
      schedPenalizedCost N φQ φT s +
        (routeEvalPenalized N φQ φT (mkRouteEval N r') (s.fleetType f₀) -
          routeEvalPenalized N φQ φT (mkRouteEval N (s.routes f₀)) (s.fleetType f₀)) := by
  rw [schedPenalizedCost_eq_sum_routeEvalPenalized, schedPenalizedCost_eq_sum_routeEvalPenalized]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun f ↦ routeEvalPenalized N φQ φT (mkRouteEval N (Function.update s.routes f₀ r' f))
      (s.fleetType f)) (Finset.mem_univ f₀)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun f ↦ routeEvalPenalized N φQ φT (mkRouteEval N (s.routes f)) (s.fleetType f))
    (Finset.mem_univ f₀)
  have hcongr : (∑ f ∈ Finset.univ.erase f₀,
      routeEvalPenalized N φQ φT (mkRouteEval N (Function.update s.routes f₀ r' f))
        (s.fleetType f)) =
      ∑ f ∈ Finset.univ.erase f₀,
        routeEvalPenalized N φQ φT (mkRouteEval N (s.routes f)) (s.fleetType f) :=
    Finset.sum_congr rfl fun f hf ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hf)]
  rw [Function.update_self, hcongr] at h1
  linarith

/-- `O(1)` schedule penalized-cost update when replacing two distinct routes `f₁ ≠ f₂`. -/
theorem schedPenalizedCost_update_two (N : ReevrpNetwork n) (φQ φT : ℝ)
    (s : ReevrpSchedule n) {f₁ f₂ : Fin s.fleetSize} (hf : f₁ ≠ f₂)
    (r₁' r₂' : List (Fin (n + 2))) :
    schedPenalizedCost N φQ φT
        { s with routes := Function.update (Function.update s.routes f₁ r₁') f₂ r₂' } =
      schedPenalizedCost N φQ φT s +
        (routeEvalPenalized N φQ φT (mkRouteEval N r₁') (s.fleetType f₁) -
          routeEvalPenalized N φQ φT (mkRouteEval N (s.routes f₁)) (s.fleetType f₁)) +
        (routeEvalPenalized N φQ φT (mkRouteEval N r₂') (s.fleetType f₂) -
          routeEvalPenalized N φQ φT (mkRouteEval N (s.routes f₂)) (s.fleetType f₂)) := by
  have hstep₁ := schedPenalizedCost_update_one N φQ φT s f₁ r₁'
  have hstep₂ := schedPenalizedCost_update_one N φQ φT
    { s with routes := Function.update s.routes f₁ r₁' } f₂ r₂'
  dsimp only at hstep₂
  rw [Function.update_of_ne hf.symm] at hstep₂
  linarith

/-- `O(1)` splice identity for `pathDemand` on `p₁ ++ a :: (mid ++ b :: p₂)`. -/
theorem pathDemand_splice (N : ReevrpNetwork n) (p₁ mid p₂ : List (Fin (n + 2)))
    (a b : Fin (n + 2)) :
    pathDemand N (p₁ ++ a :: (mid ++ b :: p₂)) =
      pathDemand N p₁ + N.demand a + pathDemand N mid + N.demand b + pathDemand N p₂ := by
  simp only [pathDemand_append, pathDemand_cons]; ring

/-- `O(1)` splice identity for `pathDist` on `p₁ ++ a :: (mid ++ b :: p₂)`. -/
theorem pathDist_splice (N : ReevrpNetwork n) (p₁ mid p₂ : List (Fin (n + 2)))
    (a b : Fin (n + 2)) :
    pathDist N (p₁ ++ a :: (mid ++ b :: p₂)) =
      pathDist N (p₁ ++ [a]) + pathDist N (a :: (mid ++ [b])) + pathDist N (b :: p₂) := by
  rw [pathDist_append_cons N p₁ a (mid ++ b :: p₂), ← List.cons_append,
    pathDist_append_cons N (a :: mid) b p₂, List.cons_append]; ring

/-- `O(1)` splice identity for `pathDuration` on `p₁ ++ a :: (mid ++ b :: p₂)`. -/
theorem pathDuration_splice (N : ReevrpNetwork n) (p₁ mid p₂ : List (Fin (n + 2)))
    (a b : Fin (n + 2)) :
    pathDuration N (p₁ ++ a :: (mid ++ b :: p₂)) =
      pathDuration N (p₁ ++ [a]) + pathDuration N (a :: (mid ++ [b])) +
        pathDuration N (b :: p₂) := by
  rw [pathDuration_append_cons N p₁ a (mid ++ b :: p₂), ← List.cons_append,
    pathDuration_append_cons N (a :: mid) b p₂, List.cons_append]; ring

/-- `O(1)` distance update under deleting interior vertex `x` between `a` and `b`. -/
theorem pathDist_erase_between (N : ReevrpNetwork n) (p₁ p₂ : List (Fin (n + 2)))
    (a x b : Fin (n + 2)) :
    pathDist N (p₁ ++ a :: b :: p₂) =
      pathDist N (p₁ ++ a :: x :: b :: p₂) - N.dist a x - N.dist x b + N.dist a b := by
  have h1 := pathDist_splice N p₁ [] p₂ a b
  have h2 := pathDist_splice N p₁ [x] p₂ a b
  simp only [List.nil_append, List.singleton_append, pathDist_cons_cons, pathDist_singleton]
    at h1 h2
  linarith

/-- `O(1)` demand update under deleting interior vertex `x` between `a` and `b`. -/
theorem pathDemand_erase_between (N : ReevrpNetwork n) (p₁ p₂ : List (Fin (n + 2)))
    (a x b : Fin (n + 2)) :
    pathDemand N (p₁ ++ a :: b :: p₂) =
      pathDemand N (p₁ ++ a :: x :: b :: p₂) - N.demand x := by
  simp only [pathDemand_append, pathDemand_cons]; ring

/-- `O(1)` duration update under deleting interior vertex `x` between `a` and `b`. -/
theorem pathDuration_erase_between (N : ReevrpNetwork n) (p₁ p₂ : List (Fin (n + 2)))
    (a x b : Fin (n + 2)) :
    pathDuration N (p₁ ++ a :: b :: p₂) =
      pathDuration N (p₁ ++ a :: x :: b :: p₂) -
        (N.travelTime a x + N.travelTime x b + N.serviceTime x) + N.travelTime a b := by
  have h1 := pathDuration_splice N p₁ [] p₂ a b
  have h2 := pathDuration_splice N p₁ [x] p₂ a b
  simp only [List.nil_append, List.singleton_append, pathDuration_cons_cons,
    pathDuration_singleton] at h1 h2
  linarith

/-- `O(1)` distance update under inserting `x` between `a` and `b`. -/
theorem pathDist_insert_between (N : ReevrpNetwork n) (p₁ p₂ : List (Fin (n + 2)))
    (a x b : Fin (n + 2)) :
    pathDist N (p₁ ++ a :: x :: b :: p₂) =
      pathDist N (p₁ ++ a :: b :: p₂) - N.dist a b + N.dist a x + N.dist x b := by
  linarith [pathDist_erase_between N p₁ p₂ a x b]

/-- `O(1)` demand update under inserting `x` between `a` and `b`. -/
theorem pathDemand_insert_between (N : ReevrpNetwork n) (p₁ p₂ : List (Fin (n + 2)))
    (a x b : Fin (n + 2)) :
    pathDemand N (p₁ ++ a :: x :: b :: p₂) =
      pathDemand N (p₁ ++ a :: b :: p₂) + N.demand x := by
  linarith [pathDemand_erase_between N p₁ p₂ a x b]

/-- `O(1)` duration update under inserting `x` between `a` and `b`. -/
theorem pathDuration_insert_between (N : ReevrpNetwork n) (p₁ p₂ : List (Fin (n + 2)))
    (a x b : Fin (n + 2)) :
    pathDuration N (p₁ ++ a :: x :: b :: p₂) =
      pathDuration N (p₁ ++ a :: b :: p₂) - N.travelTime a b +
        N.travelTime a x + N.travelTime x b + N.serviceTime x := by
  linarith [pathDuration_erase_between N p₁ p₂ a x b]

/-- `O(1)` distance update under replacing interior vertex `x` by `y` between `a` and `b`. -/
theorem pathDist_replace_between (N : ReevrpNetwork n) (p₁ p₂ : List (Fin (n + 2)))
    (a x y b : Fin (n + 2)) :
    pathDist N (p₁ ++ a :: y :: b :: p₂) =
      pathDist N (p₁ ++ a :: x :: b :: p₂) - N.dist a x - N.dist x b +
        N.dist a y + N.dist y b := by
  linarith [pathDist_insert_between N p₁ p₂ a y b, pathDist_erase_between N p₁ p₂ a x b]

/-- `O(1)` demand update under replacing interior vertex `x` by `y` between `a` and `b`. -/
theorem pathDemand_replace_between (N : ReevrpNetwork n) (p₁ p₂ : List (Fin (n + 2)))
    (a x y b : Fin (n + 2)) :
    pathDemand N (p₁ ++ a :: y :: b :: p₂) =
      pathDemand N (p₁ ++ a :: x :: b :: p₂) - N.demand x + N.demand y := by
  linarith [pathDemand_insert_between N p₁ p₂ a y b, pathDemand_erase_between N p₁ p₂ a x b]

/-- `O(1)` duration update under replacing interior vertex `x` by `y` between `a` and `b`. -/
theorem pathDuration_replace_between (N : ReevrpNetwork n) (p₁ p₂ : List (Fin (n + 2)))
    (a x y b : Fin (n + 2)) :
    pathDuration N (p₁ ++ a :: y :: b :: p₂) =
      pathDuration N (p₁ ++ a :: x :: b :: p₂) -
        (N.travelTime a x + N.travelTime x b + N.serviceTime x) +
        (N.travelTime a y + N.travelTime y b + N.serviceTime y) := by
  linarith [pathDuration_insert_between N p₁ p₂ a y b, pathDuration_erase_between N p₁ p₂ a x b]

/-- Under symmetric distances, reversing a vertex list preserves `pathDist`. -/
theorem pathDist_reverse_eq (N : ReevrpNetwork n)
    (hsym : ∀ u v, N.dist u v = N.dist v u) :
    ∀ p : List (Fin (n + 2)), pathDist N p.reverse = pathDist N p
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have ih := pathDist_reverse_eq N hsym (b :: t)
    have hne : (b :: t).reverse ≠ [] := by simp
    have hlast : (b :: t).reverse.getLast hne = b := by simp
    rw [List.reverse_cons, pathDist_append_singleton N hne a, hlast, ih, hsym b a,
      pathDist_cons_cons, add_comm]

/-- `O(1)` distance update for intra-route 2-opt segment reversal under symmetric `N.dist`. -/
theorem pathDist_twoOptIntra (N : ReevrpNetwork n) (hsym : ∀ u v, N.dist u v = N.dist v u)
    (p₁ mid p₂ : List (Fin (n + 2))) (a x y b : Fin (n + 2)) :
    pathDist N (p₁ ++ a :: (y :: mid.reverse ++ x :: b :: p₂)) =
      pathDist N (p₁ ++ a :: (x :: mid ++ y :: b :: p₂)) -
        N.dist a x - N.dist y b + N.dist a y + N.dist x b := by
  have hrev_mid := pathDist_reverse_eq N hsym (x :: mid ++ [y])
  have hrev_eq : (x :: mid ++ [y]).reverse = y :: mid.reverse ++ [x] := by simp
  rw [hrev_eq] at hrev_mid
  have h1 := pathDist_splice N p₁ (x :: mid ++ [y]) p₂ a b
  have h2 := pathDist_splice N p₁ (y :: mid.reverse ++ [x]) p₂ a b
  have hs1 : pathDist N (a :: ((x :: mid ++ [y]) ++ [b])) =
      N.dist a x + pathDist N (x :: mid ++ [y]) + N.dist y b := by
    rw [List.cons_append, List.cons_append, pathDist_cons_cons, ← List.cons_append,
      ← List.cons_append, pathDist_append_singleton N (by simp) b]
    simp; ring
  have hs2 : pathDist N (a :: ((y :: mid.reverse ++ [x]) ++ [b])) =
      N.dist a y + pathDist N (y :: mid.reverse ++ [x]) + N.dist x b := by
    rw [List.cons_append, List.cons_append, pathDist_cons_cons, ← List.cons_append,
      ← List.cons_append, pathDist_append_singleton N (by simp) b]
    simp; ring
  simp only [List.cons_append, List.append_assoc, List.nil_append] at hrev_mid h1 h2 hs1 hs2 ⊢
  linarith

/-- Reversing a vertex list always preserves `pathDemand`. -/
theorem pathDemand_reverse_eq (N : ReevrpNetwork n) (p : List (Fin (n + 2))) :
    pathDemand N p.reverse = pathDemand N p := by
  simp [pathDemand_def, List.map_reverse]

/-- `O(1)` demand invariance under intra-route 2-opt segment reversal. -/
theorem pathDemand_twoOptIntra (N : ReevrpNetwork n) (p₁ mid p₂ : List (Fin (n + 2)))
    (a b : Fin (n + 2)) :
    pathDemand N (p₁ ++ a :: (mid.reverse ++ b :: p₂)) =
      pathDemand N (p₁ ++ a :: (mid ++ b :: p₂)) := by
  rw [pathDemand_splice, pathDemand_splice, pathDemand_reverse_eq]

private lemma pathDuration_add_service_last_reverse (N : ReevrpNetwork n)
    (hsym : ∀ u v, N.travelTime u v = N.travelTime v u) :
    ∀ (p : List (Fin (n + 2))) (hp : p ≠ []),
      pathDuration N p.reverse + N.serviceTime (p.head hp) =
        pathDuration N p + N.serviceTime (p.getLast hp)
  | [], hp => (hp rfl).elim
  | [_], _ => by simp
  | a :: b :: t, _ => by
    have ih := pathDuration_add_service_last_reverse N hsym (b :: t) (List.cons_ne_nil b t)
    have hne : (b :: t).reverse ≠ [] := by simp
    have hlast_rev : (b :: t).reverse.getLast hne = b := by simp
    rw [List.reverse_cons, pathDuration_append_singleton N hne a, hlast_rev, hsym b a]
    simp only [List.head_cons, List.getLast_cons_cons, pathDuration_cons_cons] at ih ⊢
    linarith

/-- `O(1)` duration update for intra-route 2-opt segment reversal under symmetric `N.travelTime`. -/
theorem pathDuration_twoOptIntra (N : ReevrpNetwork n)
    (hsym : ∀ u v, N.travelTime u v = N.travelTime v u)
    (p₁ mid p₂ : List (Fin (n + 2))) (a x y b : Fin (n + 2)) :
    pathDuration N (p₁ ++ a :: (y :: mid.reverse ++ x :: b :: p₂)) =
      pathDuration N (p₁ ++ a :: (x :: mid ++ y :: b :: p₂)) -
        N.travelTime a x - N.travelTime y b + N.travelTime a y + N.travelTime x b := by
  have hrev := pathDuration_add_service_last_reverse N hsym (x :: mid ++ [y]) (by simp)
  have hrev_eq : (x :: mid ++ [y]).reverse = y :: mid.reverse ++ [x] := by simp
  have hhead : (x :: mid ++ [y]).head (by simp) = x := rfl
  have hlast : (x :: mid ++ [y]).getLast (by simp) = y := by simp
  rw [hrev_eq, hhead, hlast] at hrev
  have h1 := pathDuration_splice N p₁ (x :: mid ++ [y]) p₂ a b
  have h2 := pathDuration_splice N p₁ (y :: mid.reverse ++ [x]) p₂ a b
  have hs1 : pathDuration N (a :: ((x :: mid ++ [y]) ++ [b])) =
      N.travelTime a x + N.serviceTime a + pathDuration N (x :: mid ++ [y]) +
        N.travelTime y b + N.serviceTime y := by
    rw [List.cons_append, List.cons_append, pathDuration_cons_cons, ← List.cons_append,
      ← List.cons_append, pathDuration_append_singleton N (by simp) b]
    simp; ring
  have hs2 : pathDuration N (a :: ((y :: mid.reverse ++ [x]) ++ [b])) =
      N.travelTime a y + N.serviceTime a + pathDuration N (y :: mid.reverse ++ [x]) +
        N.travelTime x b + N.serviceTime x := by
    rw [List.cons_append, List.cons_append, pathDuration_cons_cons, ← List.cons_append,
      ← List.cons_append, pathDuration_append_singleton N (by simp) b]
    simp; ring
  simp only [List.cons_append, List.append_assoc, List.nil_append] at hrev h1 h2 hs1 hs2 ⊢
  linarith

/-- `O(1)` split distance identity for inter-route 2-opt tail exchange. -/
theorem pathDist_twoOptInter (N : ReevrpNetwork n) (p₁ p₂ q₁ q₂ : List (Fin (n + 2)))
    (a b : Fin (n + 2)) :
    pathDist N (p₁ ++ a :: q₂) + pathDist N (q₁ ++ b :: p₂) =
      pathDist N (p₁ ++ [a]) + pathDist N (a :: q₂) +
        (pathDist N (q₁ ++ [b]) + pathDist N (b :: p₂)) := by
  rw [pathDist_append_cons N p₁ a q₂, pathDist_append_cons N q₁ b p₂]

/-- `O(1)` demand conservation identity for inter-route 2-opt tail exchange. -/
theorem pathDemand_twoOptInter (N : ReevrpNetwork n) (p₁ p₂ q₁ q₂ : List (Fin (n + 2))) :
    pathDemand N (p₁ ++ q₂) + pathDemand N (q₁ ++ p₂) =
      pathDemand N (p₁ ++ p₂) + pathDemand N (q₁ ++ q₂) := by
  simp only [pathDemand_append]; ring

/-- `O(1)` split duration identity for inter-route 2-opt tail exchange. -/
theorem pathDuration_twoOptInter (N : ReevrpNetwork n) (p₁ p₂ q₁ q₂ : List (Fin (n + 2)))
    (a b : Fin (n + 2)) :
    pathDuration N (p₁ ++ a :: q₂) + pathDuration N (q₁ ++ b :: p₂) =
      pathDuration N (p₁ ++ [a]) + pathDuration N (a :: q₂) +
        (pathDuration N (q₁ ++ [b]) + pathDuration N (b :: p₂)) := by
  rw [pathDuration_append_cons N p₁ a q₂, pathDuration_append_cons N q₁ b p₂]

end RouteEvalAndIncremental

/-! ### Baseline demo schedule and route evaluation witnesses -/

section BaselineDemoWitnesses

/-- Concrete baseline schedule `⟨2, demoRoutes, demoFleet⟩` on `baselineDemoNetwork`. -/
def demoSchedule : ReevrpSchedule 4 := ⟨2, demoRoutes, demoFleet⟩

/-- Definitional unfolding of `demoSchedule`. -/
lemma demoSchedule_def : demoSchedule = ⟨2, demoRoutes, demoFleet⟩ := rfl

/-- Route `0` of `demoSchedule` is `[0, 1, 5]`. -/
theorem demoSchedule_routes_zero : demoSchedule.routes ⟨0, by decide⟩ = [0, 1, 5] := rfl

/-- Route `1` of `demoSchedule` is `[0, 2, 3, 4, 5]`. -/
theorem demoSchedule_routes_one : demoSchedule.routes ⟨1, by decide⟩ = [0, 2, 3, 4, 5] := rfl

/-- `demoSchedule` is semi-feasible for `baselineDemoNetwork`. -/
theorem demoSchedule_isSemiFeasible : baselineDemoNetwork.IsSemiFeasible demoSchedule :=
  baselineDemo_isReevrpSolution.isSemiFeasible

/-- `demoSchedule` has zero total constraint violation on `baselineDemoNetwork`. -/
theorem demoSchedule_schedTotalViolation :
    schedTotalViolation baselineDemoNetwork demoSchedule = 0 :=
  baselineDemo_isReevrpSolution.schedTotalViolation_eq_zero

/-- Concrete `RouteEval` summary for `demoRoute0`: distance `15`, demand `10`, zero excess EV. -/
theorem demoRoute0_mkRouteEval :
    (mkRouteEval baselineDemoNetwork demoRoute0).distVal = 15 ∧
      (mkRouteEval baselineDemoNetwork demoRoute0).demandVal = 10 ∧
      (mkRouteEval baselineDemoNetwork demoRoute0).excessEV = 0 := by
  have hd : pathDist baselineDemoNetwork [0, 1, 5] = 15 := by
    simp only [pathDist_cons_cons, pathDist_singleton]
    change (|(0 : ℝ) - 6| + |(0 : ℝ) - 2|) + ((|(6 : ℝ) - 1| + |(2 : ℝ) - 0|) + 0) = 15
    norm_num
  refine ⟨hd, ?_, ?_⟩
  · change pathDemand baselineDemoNetwork [0, 1, 5] = 10
    simp only [pathDemand_cons, pathDemand_nil]
    change (0 : ℝ) + (10 + (0 + 0)) = 10; norm_num
  · change max (pathDist baselineDemoNetwork [0, 1, 5] - baselineDemoNetwork.evRange) 0 = 0
    rw [hd]; change max ((15 : ℝ) - 33) 0 = 0; norm_num

/-- Concrete `RouteEval` summary for `demoRoute1`: distance `57`, demand `47`, excess EV `24`. -/
theorem demoRoute1_mkRouteEval :
    (mkRouteEval baselineDemoNetwork demoRoute1).distVal = 57 ∧
      (mkRouteEval baselineDemoNetwork demoRoute1).demandVal = 47 ∧
      (mkRouteEval baselineDemoNetwork demoRoute1).excessEV = 24 := by
  have hd : pathDist baselineDemoNetwork [0, 2, 3, 4, 5] = 57 := by
    simp only [pathDist_cons_cons, pathDist_singleton]
    change (|(0 : ℝ) - 12| + |(0 : ℝ) - 6|) +
      ((|(12 : ℝ) - 15| + |(6 : ℝ) - 11|) +
      ((|(15 : ℝ) - 8| + |(11 : ℝ) - 14|) +
      ((|(8 : ℝ) - 1| + |(14 : ℝ) - 0|) + 0))) = 57
    norm_num
  refine ⟨hd, ?_, ?_⟩
  · change pathDemand baselineDemoNetwork [0, 2, 3, 4, 5] = 47
    simp only [pathDemand_cons, pathDemand_nil]
    change (0 : ℝ) + (15 + (20 + (12 + (0 + 0)))) = 47; norm_num
  · change max (pathDist baselineDemoNetwork [0, 2, 3, 4, 5] - baselineDemoNetwork.evRange) 0 = 24
    rw [hd]; change max ((57 : ℝ) - 33) 0 = 24; norm_num

end BaselineDemoWitnesses

end Papers.arxiv_2112_12769
