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
# REEVRP `ng`-Routes, Transitive Closures, and Set Partitioning Model

Formalization of Section 4.2–4.3.1's `ng`-sets, backward-looking forbidden vertex sets `F_p`,
`ng`-elementarity `(C1')`, feasible `ng`-routes `\mathcal{R}^{ng}`, path transitive closure arcs
`\mathcal{C}_p`, the set partitioning integer program `(eq:model)` with infeasible path elimination
constraints (IPEC), its LP relaxation, and concrete witnesses on `baselineDemoNetwork` from
Subramanyam, Cokyasar, Larson, and Stinson, *Joint Routing of Conventional and Range-Extended
Electric Vehicles in a Large Metropolitan Network* (`arXiv:2112.12769v2`,
`content.tex`).

## Main declarations

- **`ng`-sets and forbidden sets**: `NgSets`, `ngSetsUniv`, `ngSetsSingleton`,
  `ngStep`, `ngForbiddenFrom`, `ngForbidden`, `ngForbidden_nil`,
  `ngForbidden_append_singleton`, `mem_ngForbidden_iff`,
  `ngForbidden_mono`.
- **`ng`-elementarity and `ng`-routes**: `IsNgElementary`,
  `isNgElementary_iff_forall_ngForbidden`,
  `isNgElementary_append_of_ngForbidden_subset`, `ReevrpNetwork.IsNgRoute`,
  `NgRoute`, `fintypeNgRoute`, `ReevrpNetwork.IsRoute.isNgRoute`,
  `ReevrpNetwork.isNgRoute_ngSetsUniv_iff`, `finite_isNgRoute_set`,
  `ngRouteFinset`, `routeFinset`.
- **Transitive closure `\mathcal{C}_p`**: `forwardPairs`, `pathClosureArcs`,
  `arcPairs_subset_pathClosureArcs`, `pathClosureArcs_acyclic`,
  `pathDist_le_of_arcPairs_subset_pathClosureArcs`,
  `sum_arcVisits_closure_le_of_route`.
- **Set partitioning model and LP relaxation**: `setPartRouteCost`,
  `ReevrpNetwork.IsSetPartLPFeasible`, `ReevrpNetwork.IsSetPartFeasible`,
  `setPartCost`, `setPartObjImage`, `optSetPartCost`,
  `setPartLPObjImage`, `setPartLPBound`, `setPartLPBound_le_optSetPartCost`,
  `exists_optimal_setPartSol`, `setPartLPBound_le_of_subset`.
- **Concrete witnesses**: `demoNgSets`, `demoRoute0_isNgRoute`,
  `demoRoute1_isNgRoute`, `demoNonElemPath`, `demoNonElemPath_isNgRoute`,
  `demoNonElemPath_not_isRoute`.

## Source correspondence

- `content.tex`:
  - Section 4 (`\label{table:notation}`, lines 173–175, 199) and Section 4.2 (`\label{sec:mip}`,
    lines 285–330): `ng`-sets `NG_i`, condition `\label{condition:ng-elementary}` (`(C1')`),
    `\mathcal{R}^{ng}`, `\mathcal{C}_p`, and formulation `\label{eq:model}`
    (`\label{eq:degrees}`–`\label{eq:binarity}`).
  - Section 4.3.1 (line 453): forbidden vertex sets `F_p` and SPPRC dominance monotonicity.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_12769

/-! ### `ng`-sets and backward-looking forbidden vertex sets `F_p` -/

section NgSetsAndForbidden

variable {n : ℕ}

/-- Family of `ng`-neighborhoods `NG_i \subseteq \mathcal{V}_C` with `i \in NG_i` for every
customer node `i \in \mathcal{V}_C` (Section 4.2). -/
@[ext] structure NgSets (n : ℕ) where
  /-- Neighborhood `NG_i` assigned to each node `i`. -/
  sets : Fin (n + 2) → Finset (Fin (n + 2))
  /-- Every customer node's `ng`-set consists exclusively of customer nodes. -/
  subset_customers : ∀ i ∈ customerNodes n, sets i ⊆ customerNodes n
  /-- Every customer node belongs to its own `ng`-set (`i \in NG_i`). -/
  self_mem : ∀ i ∈ customerNodes n, i ∈ sets i

/-- Maximal `ng`-sets assigning all of `customerNodes n` to each customer node, recovering exact
elementarity. -/
def ngSetsUniv (n : ℕ) : NgSets n where
  sets i := if i ∈ customerNodes n then customerNodes n else ∅
  subset_customers i hi := by simp [hi]
  self_mem i hi := by simp [hi]

/-- Definitional unfolding of `ngSetsUniv`. -/
lemma ngSetsUniv_def (n : ℕ) :
    ngSetsUniv n =
      ⟨fun i ↦ if i ∈ customerNodes n then customerNodes n else ∅,
        fun i hi ↦ by simp [hi], fun i hi ↦ by simp [hi]⟩ := rfl

@[simp, grind =] theorem ngSetsUniv_sets (n : ℕ) (i : Fin (n + 2)) :
    (ngSetsUniv n).sets i = if i ∈ customerNodes n then customerNodes n else ∅ := rfl

/-- On any customer node, `(ngSetsUniv n).sets i` equals `customerNodes n`. -/
theorem ngSetsUniv_sets_of_mem {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    (ngSetsUniv n).sets i = customerNodes n := by simp [hi]

/-- Minimal `ng`-sets assigning `{i}` to each customer node `i`. -/
def ngSetsSingleton (n : ℕ) : NgSets n where
  sets i := if i ∈ customerNodes n then {i} else ∅
  subset_customers i hi := by simp [hi, Finset.singleton_subset_iff]
  self_mem i hi := by simp [hi]

/-- Definitional unfolding of `ngSetsSingleton`. -/
lemma ngSetsSingleton_def (n : ℕ) :
    ngSetsSingleton n =
      ⟨fun i ↦ if i ∈ customerNodes n then {i} else ∅,
        fun i hi ↦ by simp [hi, Finset.singleton_subset_iff], fun i hi ↦ by simp [hi]⟩ := rfl

@[simp, grind =] theorem ngSetsSingleton_sets (n : ℕ) (i : Fin (n + 2)) :
    (ngSetsSingleton n).sets i = if i ∈ customerNodes n then {i} else ∅ := rfl

/-- On any customer node, `(ngSetsSingleton n).sets i` equals `{i}`. -/
theorem ngSetsSingleton_sets_of_mem {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    (ngSetsSingleton n).sets i = {i} := by simp [hi]

/-- Every `ng`-set contains `{i}` on customer nodes. -/
theorem ngSetsSingleton_subset (ng : NgSets n) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    (ngSetsSingleton n).sets i ⊆ ng.sets i := by
  rw [ngSetsSingleton_sets_of_mem hi, Finset.singleton_subset_iff]; exact ng.self_mem i hi

/-- Every `ng`-set on customer nodes is contained in `ngSetsUniv n`. -/
theorem subset_ngSetsUniv (ng : NgSets n) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    ng.sets i ⊆ (ngSetsUniv n).sets i := by
  rw [ngSetsUniv_sets_of_mem hi]; exact ng.subset_customers i hi

/-- Single-step update `insert v (F ∩ ng.sets v)` of forbidden vertex set `F` at `v`. -/
def ngStep (ng : NgSets n) (F : Finset (Fin (n + 2))) (v : Fin (n + 2)) :
    Finset (Fin (n + 2)) :=
  insert v (F ∩ ng.sets v)

/-- Definitional unfolding of `ngStep`. -/
lemma ngStep_def (ng : NgSets n) (F : Finset (Fin (n + 2))) (v : Fin (n + 2)) :
    ngStep ng F v = insert v (F ∩ ng.sets v) := rfl

@[simp, grind =] theorem mem_ngStep_iff {ng : NgSets n} {F : Finset (Fin (n + 2))}
    {v x : Fin (n + 2)} : x ∈ ngStep ng F v ↔ x = v ∨ x ∈ F ∧ x ∈ ng.sets v := by
  simp [ngStep_def]

/-- `ngStep` is monotone in the incoming forbidden set `F`. -/
theorem ngStep_mono_left (ng : NgSets n) {F₁ F₂ : Finset (Fin (n + 2))} (hF : F₁ ⊆ F₂)
    (v : Fin (n + 2)) : ngStep ng F₁ v ⊆ ngStep ng F₂ v := fun _ hx ↦
  (mem_ngStep_iff.mp hx).imp_right (fun ⟨hxF, hxng⟩ ↦ ⟨hF hxF, hxng⟩) |> mem_ngStep_iff.mpr

/-- `ngStep` is monotone in `ng` when `ng₁.sets v ⊆ ng₂.sets v`. -/
theorem ngStep_mono_ng {ng₁ ng₂ : NgSets n} (F : Finset (Fin (n + 2))) {v : Fin (n + 2)}
    (hsub : ng₁.sets v ⊆ ng₂.sets v) : ngStep ng₁ F v ⊆ ngStep ng₂ F v := fun _ hx ↦
  (mem_ngStep_iff.mp hx).imp_right (fun ⟨hxF, hxng⟩ ↦ ⟨hxF, hsub hxng⟩) |> mem_ngStep_iff.mpr

/-- Folded update of an initial forbidden set `F` along a vertex list `mid`. -/
def ngForbiddenFrom (ng : NgSets n) (F : Finset (Fin (n + 2)))
    (mid : List (Fin (n + 2))) : Finset (Fin (n + 2)) :=
  mid.foldl (ngStep ng) F

/-- Definitional unfolding of `ngForbiddenFrom`. -/
lemma ngForbiddenFrom_def (ng : NgSets n) (F : Finset (Fin (n + 2)))
    (mid : List (Fin (n + 2))) : ngForbiddenFrom ng F mid = mid.foldl (ngStep ng) F := rfl

@[simp, grind =] theorem ngForbiddenFrom_nil (ng : NgSets n) (F : Finset (Fin (n + 2))) :
    ngForbiddenFrom ng F [] = F := rfl

@[simp, grind =] theorem ngForbiddenFrom_append_singleton (ng : NgSets n)
    (F : Finset (Fin (n + 2))) (mid : List (Fin (n + 2))) (v : Fin (n + 2)) :
    ngForbiddenFrom ng F (mid ++ [v]) = ngStep ng (ngForbiddenFrom ng F mid) v := by
  simp [ngForbiddenFrom_def]

/-- Concatenation law for `ngForbiddenFrom`. -/
theorem ngForbiddenFrom_append (ng : NgSets n) (F : Finset (Fin (n + 2)))
    (mid₁ mid₂ : List (Fin (n + 2))) :
    ngForbiddenFrom ng F (mid₁ ++ mid₂) = ngForbiddenFrom ng (ngForbiddenFrom ng F mid₁) mid₂ := by
  simp [ngForbiddenFrom_def, List.foldl_append]

/-- `ngForbiddenFrom` is monotone in the starting forbidden set `F`. -/
theorem ngForbiddenFrom_mono_left (ng : NgSets n) :
    ∀ (mid : List (Fin (n + 2))) {F₁ F₂ : Finset (Fin (n + 2))},
      F₁ ⊆ F₂ → ngForbiddenFrom ng F₁ mid ⊆ ngForbiddenFrom ng F₂ mid
  | [], _, _, hF => hF
  | a :: t, _, _, hF => by
    simp only [ngForbiddenFrom_def, List.foldl_cons]
    exact ngForbiddenFrom_mono_left ng t (ngStep_mono_left ng hF a)

/-- `ngForbiddenFrom` is monotone in `ng` when `ng₁.sets v ⊆ ng₂.sets v` along `mid`. -/
theorem ngForbiddenFrom_mono_ng {ng₁ ng₂ : NgSets n} :
    ∀ {mid : List (Fin (n + 2))} (F : Finset (Fin (n + 2))),
      (∀ v ∈ mid, ng₁.sets v ⊆ ng₂.sets v) →
      ngForbiddenFrom ng₁ F mid ⊆ ngForbiddenFrom ng₂ F mid
  | [], _, _ => Finset.Subset.rfl
  | a :: t, F, hsub => by
    simp only [ngForbiddenFrom_def, List.foldl_cons]
    have hstep := ngStep_mono_ng F (hsub a List.mem_cons_self)
    exact (ngForbiddenFrom_mono_left ng₁ t hstep).trans
      (ngForbiddenFrom_mono_ng (ngStep ng₂ F a) fun v hv ↦ hsub v (List.mem_cons_of_mem a hv))

/-- Backward-looking forbidden vertex set `F_p` for an interior vertex sequence `mid`, used in the
SPPRC dominance check of Section 4.3.1. -/
def ngForbidden (ng : NgSets n) (mid : List (Fin (n + 2))) : Finset (Fin (n + 2)) :=
  ngForbiddenFrom ng ∅ mid

/-- Definitional unfolding of `ngForbidden`. -/
lemma ngForbidden_def (ng : NgSets n) (mid : List (Fin (n + 2))) :
    ngForbidden ng mid = ngForbiddenFrom ng ∅ mid := rfl

@[simp, grind =] theorem ngForbidden_nil (ng : NgSets n) : ngForbidden ng [] = ∅ := rfl

@[simp, grind =] theorem ngForbidden_append_singleton (ng : NgSets n)
    (mid : List (Fin (n + 2))) (v : Fin (n + 2)) :
    ngForbidden ng (mid ++ [v]) = ngStep ng (ngForbidden ng mid) v :=
  ngForbiddenFrom_append_singleton ng ∅ mid v

/-- `ngForbidden` on a single vertex equals `{v}`. -/
@[simp, grind =] theorem ngForbidden_singleton (ng : NgSets n) (v : Fin (n + 2)) :
    ngForbidden ng [v] = {v} := by
  rw [← List.nil_append [v], ngForbidden_append_singleton, ngForbidden_nil, ngStep_def]; simp

/-- Splitting `ngForbidden` across `mid₁ ++ mid₂`. -/
theorem ngForbidden_append (ng : NgSets n) (mid₁ mid₂ : List (Fin (n + 2))) :
    ngForbidden ng (mid₁ ++ mid₂) = ngForbiddenFrom ng (ngForbidden ng mid₁) mid₂ :=
  ngForbiddenFrom_append ng ∅ mid₁ mid₂

/-- Exact characterization of `x ∈ ngForbidden ng mid`: `x` was visited at some index `i` and
belongs to `ng.sets mid[k]` for every subsequent index `k > i`. -/
theorem mem_ngForbidden_iff {ng : NgSets n} {mid : List (Fin (n + 2))} {x : Fin (n + 2)} :
    x ∈ ngForbidden ng mid ↔
      ∃ (i : ℕ) (hi : i < mid.length),
        mid[i] = x ∧ ∀ (k : ℕ) (hk : k < mid.length), i < k → x ∈ ng.sets mid[k] := by
  induction mid using List.reverseRecOn with
  | nil => simp
  | append_singleton mid v ih =>
    rw [ngForbidden_append_singleton, mem_ngStep_iff, ih]
    constructor
    · rintro (rfl | ⟨⟨i, hi, hmi, hk⟩, hxv⟩)
      · exact ⟨mid.length, by simp, by simp, fun k hk hik ↦ by simp at hk; omega⟩
      · refine ⟨i, by simp; omega, by simp [List.getElem_append_left hi, hmi], fun k hkl hik ↦ ?_⟩
        simp only [List.length_append, List.length_singleton] at hkl
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkl) with hlt | rfl
        · simp [List.getElem_append_left hlt, hk k hlt hik]
        · simp [hxv]
    · rintro ⟨i, hi, hmi, hk⟩
      simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · right
        refine ⟨⟨i, hilt, by simpa [List.getElem_append_left hilt] using hmi,
          fun k hkl hik ↦ ?_⟩, by simpa using hk mid.length (by simp) hilt⟩
        have hk' := hk k (by simp; omega) hik
        simpa [List.getElem_append_left hkl] using hk'
      · left; simpa using hmi.symm

/-- Every vertex in `ngForbidden ng mid` occurs in `mid`. -/
theorem ngForbidden_subset_toFinset (ng : NgSets n) (mid : List (Fin (n + 2))) :
    ngForbidden ng mid ⊆ mid.toFinset := fun _ hx ↦ by
  obtain ⟨i, hi, rfl, _⟩ := mem_ngForbidden_iff.mp hx
  exact List.mem_toFinset.mpr (List.getElem_mem hi)

/-- On a customer-only list `mid`, `ngForbidden ng mid` lies inside `customerNodes n`. -/
theorem ngForbidden_subset_customerNodes (ng : NgSets n) {mid : List (Fin (n + 2))}
    (hmid : ∀ v ∈ mid, v ∈ customerNodes n) : ngForbidden ng mid ⊆ customerNodes n :=
  fun x hx ↦ hmid x (List.mem_toFinset.mp (ngForbidden_subset_toFinset ng mid hx))

/-- Monotonicity of `ngForbidden` in `ng` on customer-only lists. -/
theorem ngForbidden_mono {ng₁ ng₂ : NgSets n}
    (hsub : ∀ i ∈ customerNodes n, ng₁.sets i ⊆ ng₂.sets i) {mid : List (Fin (n + 2))}
    (hmid : ∀ v ∈ mid, v ∈ customerNodes n) :
    ngForbidden ng₁ mid ⊆ ngForbidden ng₂ mid :=
  ngForbiddenFrom_mono_ng ∅ fun v hv ↦ hsub v (hmid v hv)

/-- Unconditional monotonicity of `ngForbidden` when `ng₁.sets i ⊆ ng₂.sets i` everywhere. -/
theorem ngForbidden_mono_all {ng₁ ng₂ : NgSets n} (hsub : ∀ i, ng₁.sets i ⊆ ng₂.sets i)
    (mid : List (Fin (n + 2))) : ngForbidden ng₁ mid ⊆ ngForbidden ng₂ mid :=
  ngForbiddenFrom_mono_ng ∅ fun v _ ↦ hsub v

/-- For `ngSetsUniv n`, all previously visited customers remain forbidden. -/
theorem ngForbidden_ngSetsUniv_eq {mid : List (Fin (n + 2))}
    (hmid : ∀ v ∈ mid, v ∈ customerNodes n) :
    ngForbidden (ngSetsUniv n) mid = mid.toFinset := by
  refine Finset.Subset.antisymm (ngForbidden_subset_toFinset _ mid) fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
  refine mem_ngForbidden_iff.mpr ⟨i, hi, rfl, fun k hk _ ↦ ?_⟩
  rw [ngSetsUniv_sets_of_mem (hmid _ (List.getElem_mem hk))]
  exact hmid _ (List.getElem_mem hi)

/-- For `ngSetsSingleton n` on a nonempty customer list, only the last vertex remains forbidden. -/
theorem ngForbidden_ngSetsSingleton_eq {mid : List (Fin (n + 2))} (hne : mid ≠ [])
    (hmid : ∀ v ∈ mid, v ∈ customerNodes n) :
    ngForbidden (ngSetsSingleton n) mid = {mid.getLast hne} := by
  induction mid using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton mid v _ =>
    rw [ngForbidden_append_singleton, List.getLast_append_singleton]
    ext x; rw [mem_ngStep_iff, ngSetsSingleton_sets_of_mem (hmid v (by simp)), Finset.mem_singleton]
    simp

end NgSetsAndForbidden

/-! ### Condition `(C1')` `IsNgElementary` and feasible `ng`-routes `IsNgRoute` -/

section NgRoutes

variable {n : ℕ}

/-- Condition `(C1')` (Section 4.2): a path `p` is `ng`-elementary if whenever a customer vertex
repeats at positions `i < j` of `pathInterior p`, there exists an intermediate position `i < k < j`
whose `ng`-set does not contain the repeated vertex. -/
def IsNgElementary (ng : NgSets n) (p : List (Fin (n + 2))) : Prop :=
  ∀ (i j : ℕ) (hij : i < j) (hj : j < (pathInterior p).length),
    (pathInterior p)[i]'(hij.trans hj) = (pathInterior p)[j] →
      ∃ (k : ℕ) (hkj : k < j), i < k ∧
        (pathInterior p)[i]'(hij.trans hj) ∉ ng.sets ((pathInterior p)[k]'(hkj.trans hj))

/-- Definitional unfolding of `IsNgElementary`. -/
lemma isNgElementary_def (ng : NgSets n) (p : List (Fin (n + 2))) : IsNgElementary ng p =
    ∀ (i j : ℕ) (hij : i < j) (hj : j < (pathInterior p).length),
      (pathInterior p)[i]'(hij.trans hj) = (pathInterior p)[j] →
        ∃ (k : ℕ) (hkj : k < j), i < k ∧
          (pathInterior p)[i]'(hij.trans hj) ∉ ng.sets ((pathInterior p)[k]'(hkj.trans hj)) := rfl

@[simp, grind =] theorem isNgElementary_iff {ng : NgSets n} {p : List (Fin (n + 2))} :
    IsNgElementary ng p ↔
      ∀ (i j : ℕ) (hij : i < j) (hj : j < (pathInterior p).length),
        (pathInterior p)[i]'(hij.trans hj) = (pathInterior p)[j] →
          ∃ (k : ℕ) (hkj : k < j), i < k ∧
            (pathInterior p)[i]'(hij.trans hj) ∉ ng.sets ((pathInterior p)[k]'(hkj.trans hj)) :=
  Iff.rfl

/-- Equivalent prefix characterization of `IsNgElementary`: each interior vertex `mid[j]` is
absent from the backward-looking forbidden set `ngForbidden ng (mid.take j)`. -/
theorem isNgElementary_iff_forall_ngForbidden {ng : NgSets n} {p : List (Fin (n + 2))} :
    IsNgElementary ng p ↔
      ∀ (j : ℕ) (hj : j < (pathInterior p).length),
        (pathInterior p)[j] ∉ ngForbidden ng ((pathInterior p).take j) := by
  rw [isNgElementary_iff]; constructor
  · intro h j hj hmem
    obtain ⟨i, hi, hmi, hk⟩ := mem_ngForbidden_iff.mp hmem
    have hlen : ((pathInterior p).take j).length = j := by
      rw [List.length_take, Nat.min_eq_left hj.le]
    have hij : i < j := hlen ▸ hi
    have hmeq : (pathInterior p)[i]'(hij.trans hj) = (pathInterior p)[j] := by
      simpa [List.getElem_take] using hmi
    obtain ⟨k, hkj, hik, hnot⟩ := h i j hij hj hmeq
    have hkj' : k < ((pathInterior p).take j).length := by rw [List.length_take]; omega
    have hkmem := hk k hkj' hik
    simp only [List.getElem_take] at hkmem; rw [hmeq] at hnot; exact hnot hkmem
  · intro h i j hij hj hmeq
    by_contra hnone; push Not at hnone
    refine h j hj (mem_ngForbidden_iff.mpr ?_)
    have hij' : i < ((pathInterior p).take j).length := by rw [List.length_take]; omega
    refine ⟨i, hij', by simp [List.getElem_take, hmeq], fun k hk hik ↦ ?_⟩
    have hkj : k < j := by
      have hlen : ((pathInterior p).take j).length = j := by
        rw [List.length_take, Nat.min_eq_left hj.le]
      omega
    simp only [List.getElem_take, ← hmeq]; exact hnone k hkj hik

/-- Any path with duplicate-free interior is `ng`-elementary for every `ng : NgSets n`. -/
theorem isNgElementary_of_nodup {p : List (Fin (n + 2))} (hp : (pathInterior p).Nodup)
    (ng : NgSets n) : IsNgElementary ng p := fun _ _ hij _ heq ↦
  absurd ((List.Nodup.getElem_inj_iff hp).mp heq) hij.ne

/-- Under `ngSetsUniv n`, `IsNgElementary` on a customer-interior path is equivalent to `Nodup`. -/
theorem isNgElementary_ngSetsUniv_iff_interior_nodup {p : List (Fin (n + 2))}
    (hmid : ∀ v ∈ pathInterior p, v ∈ customerNodes n) :
    IsNgElementary (ngSetsUniv n) p ↔ (pathInterior p).Nodup := by
  refine ⟨fun h ↦ List.nodup_iff_injective_get.mpr fun a b hab ↦ ?_,
    fun h ↦ isNgElementary_of_nodup h (ngSetsUniv n)⟩
  by_contra hne
  rcases Nat.lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · obtain ⟨k, hkb, _, hnot⟩ := h a.1 b.1 hlt b.isLt hab
    rw [ngSetsUniv_sets_of_mem (hmid _ (List.getElem_mem (hkb.trans b.isLt)))] at hnot
    exact hnot (hmid _ (List.getElem_mem (hlt.trans b.isLt)))
  · exact hne (Fin.ext heq)
  · obtain ⟨k, hka, _, hnot⟩ := h b.1 a.1 hgt a.isLt hab.symm
    rw [ngSetsUniv_sets_of_mem (hmid _ (List.getElem_mem (hka.trans a.isLt)))] at hnot
    exact hnot (hmid _ (List.getElem_mem (hgt.trans a.isLt)))

/-- On a depot path, `IsNgElementary (ngSetsUniv n) p` is equivalent to `p.Nodup`. -/
theorem ReevrpNetwork.IsDepotPath.isNgElementary_ngSetsUniv_iff {N : ReevrpNetwork n}
    {p : List (Fin (n + 2))} (hp : N.IsDepotPath p) :
    IsNgElementary (ngSetsUniv n) p ↔ p.Nodup :=
  (isNgElementary_ngSetsUniv_iff_interior_nodup fun _ hv ↦ hp.mem_pathInterior hv).trans
    hp.nodup_iff_interior_nodup.symm

/-- Decreasing `ng`-sets preserves `IsNgElementary` on customer-interior paths. -/
theorem isNgElementary_mono {ng₁ ng₂ : NgSets n}
    (hsub : ∀ i ∈ customerNodes n, ng₁.sets i ⊆ ng₂.sets i) {p : List (Fin (n + 2))}
    (hmid : ∀ v ∈ pathInterior p, v ∈ customerNodes n) (h : IsNgElementary ng₂ p) :
    IsNgElementary ng₁ p := fun i j hij hj heq ↦ by
  obtain ⟨k, hkj, hik, hnot⟩ := h i j hij hj heq
  exact ⟨k, hkj, hik, fun hmem ↦ hnot (hsub _ (hmid _ (List.getElem_mem (hkj.trans hj))) hmem)⟩

/-- **SPPRC dominance extension property (Section 4.3.1)**: if `F_{p₁} ⊆ F_{p₂}`, `p₁` is
`ng`-elementary, and extending `p₂` by `ext` stays `ng`-elementary, then extending `p₁` by `ext`
also stays `ng`-elementary. -/
theorem isNgElementary_append_of_ngForbidden_subset {ng : NgSets n}
    {mid₁ mid₂ ext : List (Fin (n + 2))}
    (h₁ : ∀ (j : ℕ) (hj : j < mid₁.length), mid₁[j] ∉ ngForbidden ng (mid₁.take j))
    (h₂ : ∀ (j : ℕ) (hj : j < (mid₂ ++ ext).length),
      (mid₂ ++ ext)[j] ∉ ngForbidden ng ((mid₂ ++ ext).take j))
    (hF : ngForbidden ng mid₁ ⊆ ngForbidden ng mid₂) :
    ∀ (j : ℕ) (hj : j < (mid₁ ++ ext).length),
      (mid₁ ++ ext)[j] ∉ ngForbidden ng ((mid₁ ++ ext).take j) := by
  intro j hj
  by_cases hlt : j < mid₁.length
  · simpa [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le] using h₁ j hlt
  · have hge : mid₁.length ≤ j := Nat.le_of_not_lt hlt
    let t := j - mid₁.length
    have ht : t < ext.length := by simp only [List.length_append] at hj; omega
    have hj₂ : mid₂.length + t < (mid₂ ++ ext).length := by simp [ht]
    have htake₁ : (mid₁ ++ ext).take j = mid₁ ++ ext.take t := by
      rw [List.take_append, List.take_of_length_le hge]
    have htake₂ : (mid₂ ++ ext).take (mid₂.length + t) = mid₂ ++ ext.take t := by
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    have hsub : ngForbidden ng ((mid₁ ++ ext).take j) ⊆
        ngForbidden ng ((mid₂ ++ ext).take (mid₂.length + t)) := by
      rw [htake₁, htake₂, ngForbidden_append, ngForbidden_append]
      exact ngForbiddenFrom_mono_left ng (ext.take t) hF
    have hget₁ : (mid₁ ++ ext)[j] = ext[t] := List.getElem_append_right hge
    have hget₂ : (mid₂ ++ ext)[mid₂.length + t] = ext[t] := by simp
    exact fun hmem ↦ h₂ (mid₂.length + t) hj₂ (hget₂ ▸ hget₁ ▸ hsub hmem)

/-- A vertex list `r` is a feasible `ng`-route in `\mathcal{R}^{ng}` when it is a depot path
satisfying condition `(C1')`, capacity `N.capacity`, and working-time limit `N.maxWorkTime`. -/
def ReevrpNetwork.IsNgRoute (N : ReevrpNetwork n) (ng : NgSets n)
    (r : List (Fin (n + 2))) : Prop :=
  N.IsDepotPath r ∧ IsNgElementary ng r ∧ pathDemand N r ≤ N.capacity ∧
    pathDuration N r ≤ N.maxWorkTime

/-- Definitional unfolding of `ReevrpNetwork.IsNgRoute`. -/
lemma ReevrpNetwork.isNgRoute_def (N : ReevrpNetwork n) (ng : NgSets n)
    (r : List (Fin (n + 2))) :
    N.IsNgRoute ng r =
      (N.IsDepotPath r ∧ IsNgElementary ng r ∧ pathDemand N r ≤ N.capacity ∧
        pathDuration N r ≤ N.maxWorkTime) := rfl

@[simp, grind =] theorem ReevrpNetwork.isNgRoute_iff {N : ReevrpNetwork n} {ng : NgSets n}
    {r : List (Fin (n + 2))} :
    N.IsNgRoute ng r ↔
      N.IsDepotPath r ∧ IsNgElementary ng r ∧ pathDemand N r ≤ N.capacity ∧
        pathDuration N r ≤ N.maxWorkTime := Iff.rfl

namespace ReevrpNetwork.IsNgRoute
/-- Every feasible `ng`-route is a depot path. -/
theorem isDepotPath {N : ReevrpNetwork n} {ng : NgSets n} {r : List (Fin (n + 2))}
    (hr : N.IsNgRoute ng r) : N.IsDepotPath r := hr.1
/-- Every feasible `ng`-route satisfies `(C1')`. -/
theorem isNgElementary {N : ReevrpNetwork n} {ng : NgSets n} {r : List (Fin (n + 2))}
    (hr : N.IsNgRoute ng r) : IsNgElementary ng r := hr.2.1
/-- Every feasible `ng`-route obeys the vehicle capacity `N.capacity`. -/
theorem demand_le {N : ReevrpNetwork n} {ng : NgSets n} {r : List (Fin (n + 2))}
    (hr : N.IsNgRoute ng r) : pathDemand N r ≤ N.capacity := hr.2.2.1
/-- Every feasible `ng`-route obeys the working-time limit `N.maxWorkTime`. -/
theorem duration_le {N : ReevrpNetwork n} {ng : NgSets n} {r : List (Fin (n + 2))}
    (hr : N.IsNgRoute ng r) : pathDuration N r ≤ N.maxWorkTime := hr.2.2.2
/-- Shrinking `ng`-sets preserves `ng`-route feasibility. -/
theorem isNgRoute_of_subset {N : ReevrpNetwork n} {ng₁ ng₂ : NgSets n} {r : List (Fin (n + 2))}
    (hr : N.IsNgRoute ng₂ r) (hsub : ∀ i ∈ customerNodes n, ng₁.sets i ⊆ ng₂.sets i) :
    N.IsNgRoute ng₁ r :=
  ⟨hr.isDepotPath,
    isNgElementary_mono hsub (fun _ hv ↦ hr.isDepotPath.mem_pathInterior hv) hr.isNgElementary,
    hr.demand_le, hr.duration_le⟩
end ReevrpNetwork.IsNgRoute

/-- Subtype of feasible `ng`-routes of `N` with respect to `ng`. -/
abbrev NgRoute (N : ReevrpNetwork n) (ng : NgSets n) := {r : List (Fin (n + 2)) // N.IsNgRoute ng r}

/-- Every feasible elementary route is a feasible `ng`-route for any `ng : NgSets n`. -/
theorem ReevrpNetwork.IsRoute.isNgRoute {N : ReevrpNetwork n} {r : List (Fin (n + 2))}
    (hr : N.IsRoute r) (ng : NgSets n) : N.IsNgRoute ng r :=
  ⟨hr.isDepotPath,
    isNgElementary_of_nodup (hr.isDepotPath.nodup_iff_interior_nodup.mp hr.nodup) ng,
    hr.demand_le, hr.duration_le⟩

/-- Under `ngSetsUniv n`, feasible `ng`-routes coincide with feasible elementary routes. -/
theorem ReevrpNetwork.isNgRoute_ngSetsUniv_iff {N : ReevrpNetwork n} {r : List (Fin (n + 2))} :
    N.IsNgRoute (ngSetsUniv n) r ↔ N.IsRoute r :=
  ⟨fun hr ↦ ⟨hr.isDepotPath, hr.isDepotPath.isNgElementary_ngSetsUniv_iff.mp hr.isNgElementary,
    hr.demand_le, hr.duration_le⟩, fun hr ↦ hr.isNgRoute (ngSetsUniv n)⟩

/-- On any well-formed REEVRP network, the set of feasible `ng`-routes is finite. -/
theorem finite_isNgRoute_set {N : ReevrpNetwork n} (hN : N.IsWellFormed) (ng : NgSets n) :
    {r : List (Fin (n + 2)) | N.IsNgRoute ng r}.Finite := by
  obtain ⟨L, hL⟩ := exists_length_bound_of_capacity hN
  exact (finite_isDepotPath_of_length_le (n := n) L).subset fun _ hr ↦
    hL _ hr.isDepotPath hr.demand_le

/-- Finite set of all feasible `ng`-routes of a well-formed network `N`. -/
noncomputable def ngRouteFinset {N : ReevrpNetwork n} (hN : N.IsWellFormed) (ng : NgSets n) :
    Finset (List (Fin (n + 2))) :=
  (finite_isNgRoute_set hN ng).toFinset

/-- Definitional unfolding of `ngRouteFinset`. -/
lemma ngRouteFinset_def {N : ReevrpNetwork n} (hN : N.IsWellFormed) (ng : NgSets n) :
    ngRouteFinset hN ng = (finite_isNgRoute_set hN ng).toFinset := rfl

@[simp, grind =] theorem mem_ngRouteFinset_iff {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (ng : NgSets n) {r : List (Fin (n + 2))} : r ∈ ngRouteFinset hN ng ↔ N.IsNgRoute ng r := by
  rw [ngRouteFinset_def, Set.Finite.mem_toFinset]; rfl

/-- Finite enumeration of `NgRoute N ng` backed by `ngRouteFinset hN ng`. -/
@[instance_reducible] noncomputable def fintypeNgRoute {N : ReevrpNetwork n}
    (hN : N.IsWellFormed) (ng : NgSets n) : Fintype (NgRoute N ng) :=
  Fintype.subtype (ngRouteFinset hN ng) fun _ ↦ mem_ngRouteFinset_iff hN ng

/-- Cardinality of the `NgRoute N ng` subtype equals `(ngRouteFinset hN ng).card`. -/
theorem card_ngRoute_eq {N : ReevrpNetwork n} (hN : N.IsWellFormed) (ng : NgSets n) :
    @Fintype.card (NgRoute N ng) (fintypeNgRoute hN ng) = (ngRouteFinset hN ng).card :=
  Fintype.subtype_card (ngRouteFinset hN ng) fun _ ↦ mem_ngRouteFinset_iff hN ng

/-- Any feasible elementary route belongs to `ngRouteFinset hN ng`. -/
theorem route_mem_ngRouteFinset {N : ReevrpNetwork n} (hN : N.IsWellFormed) (ng : NgSets n)
    {r : List (Fin (n + 2))} (hr : N.IsRoute r) : r ∈ ngRouteFinset hN ng :=
  (mem_ngRouteFinset_iff hN ng).mpr (hr.isNgRoute ng)

/-- Shrinking `ng`-sets enlarges `ngRouteFinset`. -/
theorem ngRouteFinset_subset_of_subset {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    {ng₁ ng₂ : NgSets n} (hsub : ∀ i ∈ customerNodes n, ng₁.sets i ⊆ ng₂.sets i) :
    ngRouteFinset hN ng₂ ⊆ ngRouteFinset hN ng₁ := fun _ hr ↦
  (mem_ngRouteFinset_iff hN ng₁).mpr
    (((mem_ngRouteFinset_iff hN ng₂).mp hr).isNgRoute_of_subset hsub)

/-- Finite set of all feasible elementary routes `\mathcal{R}` of `N`. -/
noncomputable def routeFinset (N : ReevrpNetwork n) : Finset (List (Fin (n + 2))) :=
  (finite_isRoute_set N).toFinset

/-- Definitional unfolding of `routeFinset`. -/
lemma routeFinset_def (N : ReevrpNetwork n) : routeFinset N = (finite_isRoute_set N).toFinset := rfl

@[simp, grind =] theorem mem_routeFinset_iff {N : ReevrpNetwork n} {r : List (Fin (n + 2))} :
    r ∈ routeFinset N ↔ N.IsRoute r := by
  rw [routeFinset_def, Set.Finite.mem_toFinset]; rfl

/-- Every feasible elementary route belongs to `ngRouteFinset hN ng`. -/
theorem routeFinset_subset_ngRouteFinset {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (ng : NgSets n) : routeFinset N ⊆ ngRouteFinset hN ng := fun _ hr ↦
  route_mem_ngRouteFinset hN ng (mem_routeFinset_iff.mp hr)

/-- Under `ngSetsUniv n`, `ngRouteFinset` coincides with `routeFinset N`. -/
theorem ngRouteFinset_ngSetsUniv_eq_routeFinset {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    ngRouteFinset hN (ngSetsUniv n) = routeFinset N := by
  ext r; rw [mem_ngRouteFinset_iff, mem_routeFinset_iff, ReevrpNetwork.isNgRoute_ngSetsUniv_iff]

end NgRoutes

/-! ### Transitive closure `\mathcal{C}_p`, acyclicity, and IPEC helpers -/

section TransitiveClosure

variable {n : ℕ}

/-- Ordered forward vertex pairs `(p[i], p[j])` with `i < j` along a list `p`. -/
def forwardPairs : List (Fin (n + 2)) → List (Fin (n + 2) × Fin (n + 2))
  | [] => []
  | a :: t => (t.map fun b ↦ (a, b)) ++ forwardPairs t

@[simp, grind =] theorem forwardPairs_nil : forwardPairs (n := n) [] = [] := rfl
/-- Single-vertex lists contain no forward pairs. -/
theorem forwardPairs_singleton (a : Fin (n + 2)) : forwardPairs [a] = [] := rfl
@[simp, grind =] theorem forwardPairs_cons (a : Fin (n + 2)) (t : List (Fin (n + 2))) :
    forwardPairs (a :: t) = (t.map fun b ↦ (a, b)) ++ forwardPairs t := rfl

/-- Exact index-pair characterization of membership in `forwardPairs p`. -/
theorem mem_forwardPairs_iff {p : List (Fin (n + 2))} {u v : Fin (n + 2)} :
    (u, v) ∈ forwardPairs p ↔
      ∃ (i j : ℕ) (hij : i < j) (hj : j < p.length), p[i]'(hij.trans hj) = u ∧ p[j] = v := by
  induction p with
  | nil => simp
  | cons a t ih =>
    rw [forwardPairs_cons, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨b, hbt, hpair⟩ | ⟨i, j, hij, hj, hpi, hpj⟩)
      · obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hbt
        have hpair' := Prod.mk.inj hpair
        exact ⟨0, j' + 1, Nat.succ_pos j', by simp [hj'], hpair'.1, hpair'.2⟩
      · exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, by simp [hj], hpi, hpj⟩
    · rintro ⟨i, j, hij, hj, hpi, hpj⟩
      rcases i with _ | i'
      · rcases j with _ | j'
        · omega
        · left
          refine ⟨v, List.mem_iff_getElem.mpr
            ⟨j', by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hj,
              by simpa using hpj⟩, ?_⟩
          simp only [List.getElem_cons_zero] at hpi; simp [hpi]
      · rcases j with _ | j'
        · omega
        · right; exact ⟨i', j', Nat.succ_lt_succ_iff.mp hij,
            by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hj, hpi, hpj⟩

/-- Both endpoints of any pair in `forwardPairs p` belong to `p`. -/
theorem mem_of_mem_forwardPairs {p : List (Fin (n + 2))} {u v : Fin (n + 2)}
    (h : (u, v) ∈ forwardPairs p) : u ∈ p ∧ v ∈ p := by
  obtain ⟨i, j, hij, hj, rfl, rfl⟩ := mem_forwardPairs_iff.mp h
  exact ⟨List.getElem_mem (hij.trans hj), List.getElem_mem hj⟩

/-- Every consecutive pair in `arcPairs p` appears in `forwardPairs p`. -/
theorem arcPairs_subset_forwardPairs :
    ∀ {p : List (Fin (n + 2))} {e : Fin (n + 2) × Fin (n + 2)},
      e ∈ arcPairs p → e ∈ forwardPairs p
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: t, e, h => by
    rw [arcPairs_cons_cons, List.mem_cons] at h
    rw [forwardPairs_cons, List.mem_append]
    exact h.elim (fun h1 ↦ Or.inl (h1 ▸ List.mem_map.mpr ⟨b, List.mem_cons_self, rfl⟩))
      (fun h2 ↦ Or.inr (arcPairs_subset_forwardPairs h2))

/-- On a duplicate-free list `p`, `forwardPairs p` is duplicate-free. -/
theorem nodup_forwardPairs_of_nodup :
    ∀ {p : List (Fin (n + 2))}, p.Nodup → (forwardPairs p).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hp => by
    rw [List.nodup_cons] at hp; rw [forwardPairs_cons, List.nodup_append]
    refine ⟨hp.2.map fun _ _ h ↦ (Prod.mk.inj h).2, nodup_forwardPairs_of_nodup hp.2, ?_⟩
    intro e he₁ f hf₂ hef
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp he₁
    exact hp.1 (mem_of_mem_forwardPairs (hef ▸ hf₂)).1

/-- Number of ordered forward pairs along `p` is `p.length * (p.length - 1) / 2`. -/
theorem length_forwardPairs :
    ∀ (p : List (Fin (n + 2))), (forwardPairs p).length = p.length * (p.length - 1) / 2
  | [] => by simp
  | _ :: t => by
    have ih := length_forwardPairs t
    simp only [forwardPairs_cons, List.length_append, List.length_map, List.length_cons, ih]
    rcases t with _ | ⟨b, t'⟩
    · simp
    · simp only [List.length_cons, Nat.add_sub_cancel]
      have hmul : (t'.length + 1) * t'.length + 2 * (t'.length + 1) =
          (t'.length + 1 + 1) * (t'.length + 1) := by ring
      rw [← hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2), add_comm]

/-- Along a duplicate-free list `p`, every pair `(u, v) ∈ forwardPairs p` strictly increases
`List.idxOf`. -/
theorem idxOf_lt_of_mem_forwardPairs {p : List (Fin (n + 2))} (hp : p.Nodup)
    {u v : Fin (n + 2)} (h : (u, v) ∈ forwardPairs p) : List.idxOf u p < List.idxOf v p := by
  obtain ⟨i, j, hij, hj, rfl, rfl⟩ := mem_forwardPairs_iff.mp h
  rw [List.Nodup.idxOf_getElem hp i (hij.trans hj), List.Nodup.idxOf_getElem hp j hj]; exact hij

/-- Transitive closure `\mathcal{C}_p` of the subgraph induced by `p`: ordered forward pairs
`(v_i, v_j)` with `i < j` that form arcs of `N.graph`. -/
noncomputable def pathClosureArcs (N : ReevrpNetwork n) (p : List (Fin (n + 2))) :
    Finset (Fin (n + 2) × Fin (n + 2)) := by
  classical exact (forwardPairs p).toFinset.filter fun e ↦ N.graph.Adj e.1 e.2

/-- Definitional unfolding of `pathClosureArcs`. -/
lemma pathClosureArcs_def (N : ReevrpNetwork n) (p : List (Fin (n + 2))) :
    pathClosureArcs N p = by
      classical exact (forwardPairs p).toFinset.filter fun e ↦ N.graph.Adj e.1 e.2 := rfl

@[simp, grind =] theorem mem_pathClosureArcs_iff {N : ReevrpNetwork n}
    {p : List (Fin (n + 2))} {e : Fin (n + 2) × Fin (n + 2)} :
    e ∈ pathClosureArcs N p ↔ e ∈ forwardPairs p ∧ N.graph.Adj e.1 e.2 := by
  classical rw [pathClosureArcs_def, Finset.mem_filter, List.mem_toFinset]

/-- Every consecutive arc of an adjacency chain `p` belongs to `pathClosureArcs N p`. -/
theorem arcPairs_subset_pathClosureArcs {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : p.IsChain N.graph.Adj) {e : Fin (n + 2) × Fin (n + 2)} (he : e ∈ arcPairs p) :
    e ∈ pathClosureArcs N p :=
  mem_pathClosureArcs_iff.mpr ⟨arcPairs_subset_forwardPairs he, mem_arcPairs_imp_adj hp he⟩

/-- On a duplicate-free list `p`, `pathClosureArcs N p` is irreflexive. -/
theorem not_mem_pathClosureArcs_self (N : ReevrpNetwork n) {p : List (Fin (n + 2))}
    (hp : p.Nodup) (u : Fin (n + 2)) : (u, u) ∉ pathClosureArcs N p := fun h ↦
  (idxOf_lt_of_mem_forwardPairs hp (mem_pathClosureArcs_iff.mp h).1).ne rfl

/-- On a duplicate-free list `p`, `pathClosureArcs N p` is asymmetric. -/
theorem not_mem_pathClosureArcs_symm (N : ReevrpNetwork n) {p : List (Fin (n + 2))}
    (hp : p.Nodup) {u v : Fin (n + 2)} (h : (u, v) ∈ pathClosureArcs N p) :
    (v, u) ∉ pathClosureArcs N p := fun h' ↦
  (idxOf_lt_of_mem_forwardPairs hp (mem_pathClosureArcs_iff.mp h).1).asymm
    (idxOf_lt_of_mem_forwardPairs hp (mem_pathClosureArcs_iff.mp h').1)

private lemma idxOf_head_lt_getLast_of_closure {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : p.Nodup) :
    ∀ {c : List (Fin (n + 2))} (hc : 2 ≤ c.length),
      (∀ e ∈ arcPairs c, e ∈ pathClosureArcs N p) →
        List.idxOf (c.head (by intro h; simp [h] at hc)) p <
          List.idxOf (c.getLast (by intro h; simp [h] at hc)) p
  | [], hc, _ => by simp at hc
  | [_], hc, _ => by simp at hc
  | a :: b :: [], _, h =>
    idxOf_lt_of_mem_forwardPairs hp (mem_pathClosureArcs_iff.mp (h (a, b) (by simp))).1
  | a :: b :: c :: t, _, h =>
    (idxOf_lt_of_mem_forwardPairs hp (mem_pathClosureArcs_iff.mp (h (a, b) (by simp))).1).trans
      (idxOf_head_lt_getLast_of_closure hp (c := b :: c :: t) (by simp)
        fun e he ↦ h e (by rw [arcPairs_cons_cons, List.mem_cons]; right; exact he))

/-- Acyclicity of `pathClosureArcs N p` when `p` is elementary: no closed walk of length `≥ 2`
uses only arcs of `pathClosureArcs N p`. -/
theorem pathClosureArcs_acyclic {N : ReevrpNetwork n} {p : List (Fin (n + 2))} (hp : p.Nodup)
    {c : List (Fin (n + 2))} (hc : 2 ≤ c.length)
    (harcs : ∀ e ∈ arcPairs c, e ∈ pathClosureArcs N p) : c.head? ≠ c.getLast? := by
  have hne : c ≠ [] := fun h ↦ by simp [h] at hc
  intro heq
  have hhd : c.head hne = c.getLast hne := Option.some.inj <|
    (List.head?_eq_some_head hne).symm.trans (heq.trans (List.getLast?_eq_some_getLast hne))
  have hlt := idxOf_head_lt_getLast_of_closure hp hc harcs
  rw [hhd] at hlt; exact hlt.ne rfl

/-- Upper bound on the cardinality of `pathClosureArcs N p`. -/
theorem card_pathClosureArcs_le (N : ReevrpNetwork n) (p : List (Fin (n + 2))) :
    (pathClosureArcs N p).card ≤ p.length * (p.length - 1) / 2 := by
  classical
  calc (pathClosureArcs N p).card
      ≤ (forwardPairs p).toFinset.card := Finset.card_filter_le _ _
    _ ≤ (forwardPairs p).length := List.toFinset_card_le _
    _ = p.length * (p.length - 1) / 2 := length_forwardPairs p

/-- On an elementary list `p`, `(arcPairs p).toFinset.card = p.length - 1`. -/
theorem card_arcPairs_toFinset_of_nodup {p : List (Fin (n + 2))} (hp : p.Nodup) :
    (arcPairs p).toFinset.card = p.length - 1 := by
  have hnodup : (arcPairs p).Nodup := by
    induction p with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      rcases t with _ | ⟨b, t'⟩
      · exact List.nodup_nil
      · rw [List.nodup_cons] at hp; rw [arcPairs_cons_cons, List.nodup_cons]
        exact ⟨fun hm ↦ hp.1 (mem_of_mem_forwardPairs (arcPairs_subset_forwardPairs hm)).1, ih hp.2⟩
  rw [List.toFinset_card_of_nodup hnodup, length_arcPairs]

/-- On a depot path `p`, `(pathInterior p).length = (arcPairs p).length - 1`. -/
theorem length_pathInterior_eq_length_arcPairs_sub_one {N : ReevrpNetwork n}
    {p : List (Fin (n + 2))} (hp : N.IsDepotPath p) :
    (pathInterior p).length = (arcPairs p).length - 1 := by
  rw [length_pathInterior, length_arcPairs]; have := hp.length_ge_three; omega

private lemma pathDist_le_drop_of_arcPairs_subset {N : ReevrpNetwork n}
    (htri : N.HasPathTriangleIneq) (hdist : ∀ i j, N.graph.Adj i j → 0 ≤ N.dist i j)
    {p : List (Fin (n + 2))} (hp_chain : p.IsChain N.graph.Adj) (hp_nodup : p.Nodup) :
    ∀ {q : List (Fin (n + 2))} (hq : q ≠ []),
      q.head hq ∈ p → (∀ e ∈ arcPairs q, e ∈ pathClosureArcs N p) →
        pathDist N q ≤ pathDist N (p.drop (List.idxOf (q.head hq) p))
  | [], hq, _, _ => (hq rfl).elim
  | [_], _, _, _ => by rw [pathDist_singleton]; exact pathDist_nonneg N (hp_chain.drop _) hdist
  | a :: b :: t, _, _, harcs => by
    obtain ⟨hab_fp, hab_adj⟩ := mem_pathClosureArcs_iff.mp (harcs (a, b) (by simp))
    have hb_mem : b ∈ p := (mem_of_mem_forwardPairs hab_fp).2
    have hidx_lt : List.idxOf a p < List.idxOf b p := idxOf_lt_of_mem_forwardPairs hp_nodup hab_fp
    have hidx_b_lt : List.idxOf b p < p.length := List.idxOf_lt_length_of_mem hb_mem
    let i := List.idxOf a p; let j := List.idxOf b p
    have hi_lt : i < p.length := hidx_lt.trans hidx_b_lt
    have hk_lt : j - i < (p.drop i).length := by rw [List.length_drop]; omega
    have hsplit := pathDist_take_add_drop N (p := p.drop i) (i := j - i) hk_lt
    have hdrop_eq : (p.drop i).drop (j - i) = p.drop j := by
      rw [List.drop_drop, Nat.add_sub_cancel' hidx_lt.le]
    let seg := (p.drop i).take (j - i + 1)
    have hseg_head : seg.head? = some a := by
      simp only [seg, List.head?_take, List.head?_drop, List.getElem?_eq_getElem hi_lt,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact congrArg some (List.getElem_idxOf hi_lt)
    have hseg_last : seg.getLast? = some b := by
      dsimp only [seg]
      rw [List.take_succ_eq_append_getElem hk_lt,
        List.getLast?_eq_some_getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.getLast_append_singleton, List.getElem_drop]
      convert congrArg some (List.getElem_idxOf hidx_b_lt)
      omega
    have htri_ab : N.dist a b ≤ pathDist N seg :=
      htri ((hp_chain.drop i).take (j - i + 1)) hseg_head hseg_last hab_adj
    have ih := pathDist_le_drop_of_arcPairs_subset htri hdist hp_chain hp_nodup
      (q := b :: t) (List.cons_ne_nil b t) hb_mem
      fun e he ↦ harcs e (by rw [arcPairs_cons_cons, List.mem_cons]; right; exact he)
    calc pathDist N (a :: b :: t)
        = N.dist a b + pathDist N (b :: t) := pathDist_cons_cons N a b t
      _ ≤ pathDist N seg + pathDist N (p.drop j) := add_le_add htri_ab ih
      _ = pathDist N (p.drop i) := by rw [← hdrop_eq]; exact hsplit

/-- **Triangle-inequality shortcut bound**: if `q` is a depot path whose consecutive arcs all lie
in `pathClosureArcs N p` of an elementary depot path `p`, then `pathDist N q ≤ pathDist N p`. -/
theorem pathDist_le_of_arcPairs_subset_pathClosureArcs {N : ReevrpNetwork n}
    (hN : N.IsWellFormed) (htri : N.HasPathTriangleIneq) {q p : List (Fin (n + 2))}
    (hq : N.IsDepotPath q) (hp : N.IsDepotPath p) (hp_nodup : p.Nodup)
    (harcs : ∀ e ∈ arcPairs q, e ∈ pathClosureArcs N p) : pathDist N q ≤ pathDist N p := by
  have hhd_q : q.head hq.ne_nil = originDepot n :=
    Option.some.inj ((List.head?_eq_some_head hq.ne_nil).symm.trans hq.head_eq)
  have hhd_p : p.head hp.ne_nil = originDepot n :=
    Option.some.inj ((List.head?_eq_some_head hp.ne_nil).symm.trans hp.head_eq)
  have hp0 : p.head hp.ne_nil = p[0]'(List.length_pos_of_ne_nil hp.ne_nil) :=
    List.head_eq_getElem hp.ne_nil
  have hidx_zero : List.idxOf (q.head hq.ne_nil) p = 0 := by
    rw [hhd_q, ← hhd_p, hp0,
      List.Nodup.idxOf_getElem hp_nodup 0 (List.length_pos_of_ne_nil hp.ne_nil)]
  simpa [hidx_zero] using pathDist_le_drop_of_arcPairs_subset htri (fun _ _ h ↦ hN.dist_nonneg h)
    hp.isChain hp_nodup hq.ne_nil (hhd_q ▸ hhd_p ▸ List.head_mem hp.ne_nil) harcs

private lemma mem_of_mem_arcPairs_left {r : List (Fin (n + 2))} {u v : Fin (n + 2)}
    (h : (u, v) ∈ arcPairs r) : u ∈ r ∧ v ∈ r := by
  induction r with
  | nil => simp at h
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp at h
    · rw [arcPairs_cons_cons, List.mem_cons] at h
      rcases h with hpair | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · obtain ⟨hu, hv⟩ := ih hmem
        exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩

private lemma arcPairs_unique_out_of_nodup {r : List (Fin (n + 2))} (hr_nodup : r.Nodup)
    {u v₁ v₂ : Fin (n + 2)} (h₁ : (u, v₁) ∈ arcPairs r) (h₂ : (u, v₂) ∈ arcPairs r) :
    v₁ = v₂ := by
  induction r with
  | nil => simp at h₁
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp at h₁
    · rw [List.nodup_cons] at hr_nodup; rw [arcPairs_cons_cons, List.mem_cons] at h₁ h₂
      rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2
      · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
      · obtain ⟨rfl, _⟩ := Prod.mk.inj h1; exact absurd (mem_of_mem_arcPairs_left h2).1 hr_nodup.1
      · obtain ⟨rfl, _⟩ := Prod.mk.inj h2; exact absurd (mem_of_mem_arcPairs_left h1).1 hr_nodup.1
      · exact ih hr_nodup.2 h1 h2

private lemma suffix_arcPairs_subset_of_image {n : ℕ} {r p : List (Fin (n + 2))}
    (hr_nodup : r.Nodup) (hp_nodup : p.Nodup) (hp_head : p.head? = some (originDepot n))
    (hp_dp : ∀ v ∈ p, v = originDepot n ∨ v = destDepot n ∨ v ∈ pathInterior p)
    (S : Finset (Fin (n + 2) × Fin (n + 2)))
    (hS_sub : ∀ e ∈ S, e ∈ arcPairs r ∧ e ∈ forwardPairs p)
    (V : Finset (Fin (n + 2))) (hV_mem : ∀ v ∈ pathInterior p, v ∈ r → v ∈ V)
    (hsurj : ∀ u ∈ insert (originDepot n) V, ∃ v, (u, v) ∈ S) :
    ∀ {q : List (Fin (n + 2))} (hq_ne : q ≠ []),
      q.Nodup → q.getLast? = some (destDepot n) → (∀ e ∈ arcPairs q, e ∈ arcPairs r) →
      q.head hq_ne ∈ insert (originDepot n) V → ∀ e ∈ arcPairs q, e ∈ S
  | [], hne, _, _, _, _, _, _ => (hne rfl).elim
  | [_], _, _, _, _, _, _, he => by simp at he
  | a :: b :: t, _, hq_nodup, hq_last, hq_sub, hhd, e, he => by
    obtain ⟨v, hvS⟩ := hsurj a hhd
    have hab_arc : (a, b) ∈ arcPairs r := hq_sub (a, b) (by simp)
    have habS : (a, b) ∈ S :=
      (arcPairs_unique_out_of_nodup hr_nodup (hS_sub (a, v) hvS).1 hab_arc) ▸ hvS
    rw [arcPairs_cons_cons, List.mem_cons] at he
    rcases he with rfl | he_tail
    · exact habS
    · have hab_fp : (a, b) ∈ forwardPairs p := (hS_sub (a, b) habS).2
      have hb_p : b ∈ p := (mem_of_mem_forwardPairs hab_fp).2
      have hb_r : b ∈ r := (mem_of_mem_arcPairs_left hab_arc).2
      rcases hp_dp b hb_p with rfl | rfl | hb_int
      · exfalso
        have hp_ne : p ≠ [] := fun h ↦ by simp [h] at hp_head
        have hhd_p : p.head hp_ne = originDepot n :=
          Option.some.inj ((List.head?_eq_some_head hp_ne).symm.trans hp_head)
        have hp0 : p.head hp_ne = p[0]'(List.length_pos_of_ne_nil hp_ne) :=
          List.head_eq_getElem hp_ne
        have hidx_zero : List.idxOf (originDepot n) p = 0 := by
          rw [← hhd_p, hp0, List.Nodup.idxOf_getElem hp_nodup 0 (List.length_pos_of_ne_nil hp_ne)]
        have hlt := idxOf_lt_of_mem_forwardPairs hp_nodup hab_fp; omega
      · exfalso
        rcases t with _ | ⟨c, t'⟩
        · simp at he_tail
        · have hnd_bt : (destDepot n :: c :: t').Nodup := (List.nodup_cons.mp hq_nodup).2
          have hne_ct : c :: t' ≠ [] := List.cons_ne_nil c t'
          have h1 : (a :: destDepot n :: c :: t').getLast (by simp) = (c :: t').getLast hne_ct := by
            simp [List.getLast_cons]
          have hlast_ct : (c :: t').getLast hne_ct = destDepot n :=
            h1.symm.trans (Option.some.inj
              ((List.getLast?_eq_some_getLast (by simp)).symm.trans hq_last))
          exact (List.nodup_cons.mp hnd_bt).1 (hlast_ct ▸ List.getLast_mem hne_ct)
      · exact suffix_arcPairs_subset_of_image hr_nodup hp_nodup hp_head hp_dp S hS_sub V
          hV_mem hsurj (q := b :: t) (List.cons_ne_nil b t) (List.nodup_cons.mp hq_nodup).2
          (by simpa [List.getLast?_cons] using hq_last)
          (fun x hx ↦ hq_sub x (by rw [arcPairs_cons_cons, List.mem_cons]; right; exact hx))
          (Finset.mem_insert_of_mem (hV_mem b hb_int hb_r)) e he_tail

/-- **Single-route IPEC cardinality bound**: on a well-formed network with `HasPathTriangleIneq`,
if `r` and `p` are elementary routes with `pathDist N p ≤ N.evRange < pathDist N r`, then
`∑ e ∈ pathClosureArcs N p, arcVisits e.1 e.2 r` is at most the number of interior customers of `p`
visited by `r`. -/
theorem sum_arcVisits_closure_le_of_route {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (htri : N.HasPathTriangleIneq) {r p : List (Fin (n + 2))} (hr : N.IsRoute r)
    (hp : N.IsRoute p) (hp_dist : pathDist N p ≤ N.evRange) (hr_dist : N.evRange < pathDist N r) :
    (∑ e ∈ pathClosureArcs N p, arcVisits e.1 e.2 r) ≤
      ((pathInterior p).toFinset.filter fun v ↦ v ∈ r).card := by
  classical
  let S : Finset (Fin (n + 2) × Fin (n + 2)) := pathClosureArcs N p ∩ (arcPairs r).toFinset
  let V : Finset (Fin (n + 2)) := (pathInterior p).toFinset.filter fun v ↦ v ∈ r
  have hsum_eq : (∑ e ∈ pathClosureArcs N p, arcVisits e.1 e.2 r) = S.card := by
    calc ∑ e ∈ pathClosureArcs N p, arcVisits e.1 e.2 r
        = ∑ e ∈ pathClosureArcs N p, if e ∈ (arcPairs r).toFinset then 1 else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases he : e ∈ (arcPairs r).toFinset
          · simp [he, (arcVisits_eq_one_iff_of_nodup hr.nodup).mpr (List.mem_toFinset.mp he)]
          · simp [he, arcVisits_eq_zero_iff.mpr fun hmem ↦ he (List.mem_toFinset.mpr hmem)]
      _ = ∑ _ ∈ S, 1 := Finset.sum_ite_mem (pathClosureArcs N p) (arcPairs r).toFinset (fun _ ↦ 1)
      _ = S.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum_eq]
  have hS_sub : ∀ e ∈ S, e ∈ arcPairs r ∧ e ∈ forwardPairs p := fun e he ↦ by
    rcases Finset.mem_inter.mp he with ⟨he_cl, he_r⟩
    exact ⟨List.mem_toFinset.mp he_r, (mem_pathClosureArcs_iff.mp he_cl).1⟩
  have himg_sub : S.image Prod.fst ⊆ insert (originDepot n) V := by
    intro u hu
    obtain ⟨⟨u', v⟩, heS, hu_eq⟩ := Finset.mem_image.mp hu
    dsimp only at hu_eq; subst hu_eq
    obtain ⟨huv_r, huv_fp⟩ := hS_sub (u', v) heS
    have hu_ne_dest : u' ≠ destDepot n := fun hdest ↦ by
      have hpos : 0 < arcVisits (destDepot n) v r := arcVisits_pos_iff.mpr (hdest ▸ huv_r)
      rw [hr.isDepotPath.arcVisits_dest_left_eq_zero] at hpos; exact Nat.lt_irrefl 0 hpos
    rcases hp.isDepotPath.mem_iff_eq_origin_or_dest_or_mem_pathInterior.mp
        (mem_of_mem_forwardPairs huv_fp).1 with rfl | rfl | hu_int
    · exact Finset.mem_insert_self _ _
    · exact (hu_ne_dest rfl).elim
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hu_int, (mem_of_mem_arcPairs_left huv_r).1⟩)
  have hinj : Set.InjOn Prod.fst (S : Set (Fin (n + 2) × Fin (n + 2))) := fun e₁ he₁ e₂ he₂ heq ↦
    Prod.ext heq (arcPairs_unique_out_of_nodup hr.nodup
      (hS_sub e₁ he₁).1 (heq ▸ (hS_sub e₂ he₂).1))
  have hcard_le : S.card ≤ (insert (originDepot n) V).card :=
    (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card himg_sub)
  have horig_not_V : originDepot n ∉ V := fun hmem ↦ originDepot_not_mem_customerNodes n
    (hp.isDepotPath.mem_pathInterior (List.mem_toFinset.mp (Finset.mem_filter.mp hmem).1))
  have hcard_ins : (insert (originDepot n) V).card = V.card + 1 :=
    Finset.card_insert_of_notMem horig_not_V
  by_contra hgt
  have h1 : S.card ≤ V.card + 1 := hcard_le.trans_eq hcard_ins
  have h2 : V.card + 1 ≤ S.card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  have hcard_eq : (S.image Prod.fst).card = (insert (originDepot n) V).card := by
    rw [Finset.card_image_of_injOn hinj, hcard_ins]; exact le_antisymm h1 h2
  have himg_eq : S.image Prod.fst = insert (originDepot n) V :=
    Finset.eq_of_subset_of_card_le himg_sub hcard_eq.symm.le
  have hsurj : ∀ u ∈ insert (originDepot n) V, ∃ v, (u, v) ∈ S := fun u hu ↦ by
    obtain ⟨⟨_, v⟩, heS, rfl⟩ := Finset.mem_image.mp (himg_eq ▸ hu); exact ⟨v, heS⟩
  have hr_hd : r.head hr.isDepotPath.ne_nil ∈ insert (originDepot n) V := by
    have hhd_r : r.head hr.isDepotPath.ne_nil = originDepot n :=
      Option.some.inj ((List.head?_eq_some_head hr.isDepotPath.ne_nil).symm.trans
        hr.isDepotPath.head_eq)
    rw [hhd_r]; exact Finset.mem_insert_self _ _
  have harcs_r : ∀ e ∈ arcPairs r, e ∈ pathClosureArcs N p := fun e he ↦
    (Finset.mem_inter.mp (suffix_arcPairs_subset_of_image hr.nodup hp.nodup
      hp.isDepotPath.head_eq
      (fun v hv ↦ hp.isDepotPath.mem_iff_eq_origin_or_dest_or_mem_pathInterior.mp hv)
      S hS_sub V (fun v hv hvr ↦ Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, hvr⟩)
      hsurj hr.isDepotPath.ne_nil hr.nodup hr.isDepotPath.getLast_eq (fun _ hx ↦ hx) hr_hd e he)).1
  have hdist_le := pathDist_le_of_arcPairs_subset_pathClosureArcs hN htri
    hr.isDepotPath hp.isDepotPath hp.nodup harcs_r
  linarith

end TransitiveClosure

/-! ### Set Partitioning Model `(eq:model)`, LP relaxation, and LP lower bound -/

section SetPartitioningModel

variable {n : ℕ}

/-- Linear route-mode cost coefficient in `(eq:model)`: `c_e \delta_r` (`ev`),
`c_g \delta_r - (c_g - c_e) D_E` (`nonEV`), and `c_0 \delta_r` (`conventional`). -/
def setPartRouteCost (N : ReevrpNetwork n) (r : List (Fin (n + 2))) :
    ExtendedVehicleType → ℝ
  | .ev => N.costEV * pathDist N r
  | .nonEV => N.costNonEV * pathDist N r - (N.costNonEV - N.costEV) * N.evRange
  | .conventional => N.costCV * pathDist N r

/-- Definitional unfolding of `setPartRouteCost`. -/
lemma setPartRouteCost_def (N : ReevrpNetwork n) (r : List (Fin (n + 2)))
    (k : ExtendedVehicleType) :
    setPartRouteCost N r k = match k with
      | .ev => N.costEV * pathDist N r
      | .nonEV => N.costNonEV * pathDist N r - (N.costNonEV - N.costEV) * N.evRange
      | .conventional => N.costCV * pathDist N r := rfl

@[simp, grind =] theorem setPartRouteCost_ev (N : ReevrpNetwork n) (r : List (Fin (n + 2))) :
    setPartRouteCost N r .ev = N.costEV * pathDist N r := rfl

@[simp, grind =] theorem setPartRouteCost_nonEV (N : ReevrpNetwork n) (r : List (Fin (n + 2))) :
    setPartRouteCost N r .nonEV =
      N.costNonEV * pathDist N r - (N.costNonEV - N.costEV) * N.evRange := rfl

@[simp, grind =] theorem setPartRouteCost_conventional (N : ReevrpNetwork n)
    (r : List (Fin (n + 2))) :
    setPartRouteCost N r .conventional = N.costCV * pathDist N r := rfl

/-- Within EV range, `setPartRouteCost N r .ev` equals `pathCost N r .hybrid`. -/
theorem setPartRouteCost_ev_eq_pathCost {N : ReevrpNetwork n} {r : List (Fin (n + 2))}
    (h : pathDist N r ≤ N.evRange) : setPartRouteCost N r .ev = pathCost N r .hybrid :=
  (pathCost_hybrid_of_le h).symm

/-- Beyond EV range, `setPartRouteCost N r .nonEV` equals `pathCost N r .hybrid`. -/
theorem setPartRouteCost_nonEV_eq_pathCost {N : ReevrpNetwork n} {r : List (Fin (n + 2))}
    (h : N.evRange ≤ pathDist N r) : setPartRouteCost N r .nonEV = pathCost N r .hybrid :=
  (pathCost_hybrid_of_gt h).symm

/-- On conventional vehicles, `setPartRouteCost N r .conventional` equals
`pathCost N r .conventional`. -/
theorem setPartRouteCost_conventional_eq_pathCost (N : ReevrpNetwork n)
    (r : List (Fin (n + 2))) :
    setPartRouteCost N r .conventional = pathCost N r .conventional :=
  (pathCost_conventional N r).symm

/-- When `N.costEV ≤ N.costNonEV`, `pathCost N r .hybrid` equals `max` of the `.ev` and `.nonEV`
coefficients. -/
theorem max_setPartRouteCost_hybrid {N : ReevrpNetwork n} (hcost : N.costEV ≤ N.costNonEV)
    (r : List (Fin (n + 2))) :
    max (setPartRouteCost N r .ev) (setPartRouteCost N r .nonEV) = pathCost N r .hybrid :=
  (pathCost_hybrid_eq_max hcost r).symm

/-- LP relaxation feasibility predicate for `(eq:model)`: `(eq:degrees)`, `(eq:fleet-size-hybrid)`,
`(eq:fleet-size-conventional)`, `(eq:ipec)`, `(eq:ev)`, support zero outside `ngRouteFinset`, and
nonnegativity `0 ≤ lam r k`. -/
def ReevrpNetwork.IsSetPartLPFeasible (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) : Prop :=
  (∀ i ∈ customerNodes n,
    (∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng, (nodeVisits i r : ℝ) * lam r k) = 1) ∧
  (∑ r ∈ ngRouteFinset hN ng, (lam r .ev + lam r .nonEV)) ≤ (N.fleetAvail .hybrid : ℝ) ∧
  (∑ r ∈ ngRouteFinset hN ng, lam r .conventional) ≤ (N.fleetAvail .conventional : ℝ) ∧
  (∀ p : List (Fin (n + 2)), N.IsRoute p → pathDist N p ≤ N.evRange →
    (∑ e ∈ pathClosureArcs N p,
      ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV) ≤
      ((arcPairs p).length : ℝ) - 1) ∧
  (∀ r ∈ ngRouteFinset hN ng, N.evRange < pathDist N r → lam r .ev = 0) ∧
  (∀ r ∉ ngRouteFinset hN ng, ∀ k : ExtendedVehicleType, lam r k = 0) ∧
  (∀ r ∈ ngRouteFinset hN ng, ∀ k : ExtendedVehicleType, 0 ≤ lam r k)

/-- Definitional unfolding of `ReevrpNetwork.IsSetPartLPFeasible`. -/
lemma ReevrpNetwork.isSetPartLPFeasible_def (N : ReevrpNetwork n) (ng : NgSets n)
    (hN : N.IsWellFormed) (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) :
    N.IsSetPartLPFeasible ng hN lam =
      ((∀ i ∈ customerNodes n,
        (∑ k : ExtendedVehicleType,
          ∑ r ∈ ngRouteFinset hN ng, (nodeVisits i r : ℝ) * lam r k) = 1) ∧
      (∑ r ∈ ngRouteFinset hN ng, (lam r .ev + lam r .nonEV)) ≤ (N.fleetAvail .hybrid : ℝ) ∧
      (∑ r ∈ ngRouteFinset hN ng, lam r .conventional) ≤ (N.fleetAvail .conventional : ℝ) ∧
      (∀ p : List (Fin (n + 2)), N.IsRoute p → pathDist N p ≤ N.evRange →
        (∑ e ∈ pathClosureArcs N p,
          ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV) ≤
          ((arcPairs p).length : ℝ) - 1) ∧
      (∀ r ∈ ngRouteFinset hN ng, N.evRange < pathDist N r → lam r .ev = 0) ∧
      (∀ r ∉ ngRouteFinset hN ng, ∀ k : ExtendedVehicleType, lam r k = 0) ∧
      (∀ r ∈ ngRouteFinset hN ng, ∀ k : ExtendedVehicleType, 0 ≤ lam r k)) := rfl

@[simp, grind =] theorem ReevrpNetwork.isSetPartLPFeasible_iff {N : ReevrpNetwork n}
    {ng : NgSets n} {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ} :
    N.IsSetPartLPFeasible ng hN lam ↔
      (∀ i ∈ customerNodes n,
        (∑ k : ExtendedVehicleType,
          ∑ r ∈ ngRouteFinset hN ng, (nodeVisits i r : ℝ) * lam r k) = 1) ∧
      (∑ r ∈ ngRouteFinset hN ng, (lam r .ev + lam r .nonEV)) ≤ (N.fleetAvail .hybrid : ℝ) ∧
      (∑ r ∈ ngRouteFinset hN ng, lam r .conventional) ≤ (N.fleetAvail .conventional : ℝ) ∧
      (∀ p : List (Fin (n + 2)), N.IsRoute p → pathDist N p ≤ N.evRange →
        (∑ e ∈ pathClosureArcs N p,
          ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV) ≤
          ((arcPairs p).length : ℝ) - 1) ∧
      (∀ r ∈ ngRouteFinset hN ng, N.evRange < pathDist N r → lam r .ev = 0) ∧
      (∀ r ∉ ngRouteFinset hN ng, ∀ k : ExtendedVehicleType, lam r k = 0) ∧
      (∀ r ∈ ngRouteFinset hN ng, ∀ k : ExtendedVehicleType, 0 ≤ lam r k) := Iff.rfl

namespace ReevrpNetwork.IsSetPartLPFeasible
variable {N : ReevrpNetwork n} {ng : NgSets n} {hN : N.IsWellFormed}
  {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}

/-- Customer set-partitioning degree constraint `(eq:degrees)`. -/
theorem degrees (h : N.IsSetPartLPFeasible ng hN lam) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    (∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng, (nodeVisits i r : ℝ) * lam r k) = 1 :=
  h.1 i hi
/-- Hybrid fleet-size limit `(eq:fleet-size-hybrid)`. -/
theorem fleet_hybrid_le (h : N.IsSetPartLPFeasible ng hN lam) :
    (∑ r ∈ ngRouteFinset hN ng, (lam r .ev + lam r .nonEV)) ≤ (N.fleetAvail .hybrid : ℝ) := h.2.1
/-- Conventional fleet-size limit `(eq:fleet-size-conventional)`. -/
theorem fleet_conventional_le (h : N.IsSetPartLPFeasible ng hN lam) :
    (∑ r ∈ ngRouteFinset hN ng, lam r .conventional) ≤ (N.fleetAvail .conventional : ℝ) := h.2.2.1
/-- Infeasible path elimination constraint `(eq:ipec)`. -/
theorem ipec (h : N.IsSetPartLPFeasible ng hN lam) {p : List (Fin (n + 2))} (hp : N.IsRoute p)
    (hp_dist : pathDist N p ≤ N.evRange) :
    (∑ e ∈ pathClosureArcs N p,
      ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV) ≤
      ((arcPairs p).length : ℝ) - 1 := h.2.2.2.1 p hp hp_dist
/-- EV range cutoff constraint `(eq:ev)`. -/
theorem ev_eq_zero (h : N.IsSetPartLPFeasible ng hN lam) {r : List (Fin (n + 2))}
    (hr : r ∈ ngRouteFinset hN ng) (hgt : N.evRange < pathDist N r) : lam r .ev = 0 :=
  h.2.2.2.2.1 r hr hgt
/-- Support containment outside `ngRouteFinset hN ng`. -/
theorem support_subset (h : N.IsSetPartLPFeasible ng hN lam) {r : List (Fin (n + 2))}
    (hr : r ∉ ngRouteFinset hN ng) (k : ExtendedVehicleType) : lam r k = 0 :=
  h.2.2.2.2.2.1 r hr k
/-- Nonnegativity on `ngRouteFinset hN ng`. -/
theorem nonneg (h : N.IsSetPartLPFeasible ng hN lam) {r : List (Fin (n + 2))}
    (hr : r ∈ ngRouteFinset hN ng) (k : ExtendedVehicleType) : 0 ≤ lam r k :=
  h.2.2.2.2.2.2 r hr k
/-- Global nonnegativity `0 ≤ lam r k` for all `r` and `k`. -/
theorem nonneg_all (h : N.IsSetPartLPFeasible ng hN lam) (r : List (Fin (n + 2)))
    (k : ExtendedVehicleType) : 0 ≤ lam r k := by
  by_cases hr : r ∈ ngRouteFinset hN ng
  · exact h.nonneg hr k
  · rw [h.support_subset hr k]

/-- Every LP-feasible variable satisfies `lam r k ≤ 1` (from `(eq:degrees)`). -/
theorem le_one (h : N.IsSetPartLPFeasible ng hN lam) (r : List (Fin (n + 2)))
    (k : ExtendedVehicleType) : lam r k ≤ 1 := by
  by_cases hr : r ∈ ngRouteFinset hN ng
  · obtain ⟨i, hi, hir⟩ := ((mem_ngRouteFinset_iff hN ng).mp hr).isDepotPath.exists_customer_mem
    have hnv : (1 : ℝ) ≤ (nodeVisits i r : ℝ) := Nat.one_le_cast.mpr (nodeVisits_pos_iff.mpr hir)
    have htn : ∀ (k' : ExtendedVehicleType) (r' : List (Fin (n + 2))),
        0 ≤ (nodeVisits i r' : ℝ) * lam r' k' :=
      fun k' r' ↦ mul_nonneg (Nat.cast_nonneg _) (h.nonneg_all r' k')
    have hinner : (nodeVisits i r : ℝ) * lam r k ≤
        ∑ r' ∈ ngRouteFinset hN ng, (nodeVisits i r' : ℝ) * lam r' k :=
      Finset.single_le_sum (fun r' _ ↦ htn k r') hr
    have houter : (∑ r' ∈ ngRouteFinset hN ng, (nodeVisits i r' : ℝ) * lam r' k) ≤
        ∑ k' : ExtendedVehicleType,
          ∑ r' ∈ ngRouteFinset hN ng, (nodeVisits i r' : ℝ) * lam r' k' :=
      Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun r' _ ↦ htn k' r') (Finset.mem_univ k)
    exact (le_mul_of_one_le_left (h.nonneg hr k) hnv).trans
      (hinner.trans (houter.trans_eq (h.degrees hi)))
  · rw [h.support_subset hr k]; norm_num

end ReevrpNetwork.IsSetPartLPFeasible

/-- Integer-program feasibility predicate for `(eq:model)`: all LP constraints `(eq:degrees)`–
`(eq:ev)` with support zero outside `ngRouteFinset hN ng`, plus binarity `(eq:binarity)`. -/
def ReevrpNetwork.IsSetPartFeasible (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) : Prop :=
  N.IsSetPartLPFeasible ng hN lam ∧
    ∀ r ∈ ngRouteFinset hN ng, ∀ k : ExtendedVehicleType, lam r k = 0 ∨ lam r k = 1

/-- Definitional unfolding of `ReevrpNetwork.IsSetPartFeasible`. -/
lemma ReevrpNetwork.isSetPartFeasible_def (N : ReevrpNetwork n) (ng : NgSets n)
    (hN : N.IsWellFormed) (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) :
    N.IsSetPartFeasible ng hN lam =
      (N.IsSetPartLPFeasible ng hN lam ∧
        ∀ r ∈ ngRouteFinset hN ng, ∀ k : ExtendedVehicleType, lam r k = 0 ∨ lam r k = 1) := rfl

@[simp, grind =] theorem ReevrpNetwork.isSetPartFeasible_iff {N : ReevrpNetwork n}
    {ng : NgSets n} {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ} :
    N.IsSetPartFeasible ng hN lam ↔
      N.IsSetPartLPFeasible ng hN lam ∧
        ∀ r ∈ ngRouteFinset hN ng, ∀ k : ExtendedVehicleType, lam r k = 0 ∨ lam r k = 1 := Iff.rfl

namespace ReevrpNetwork.IsSetPartFeasible
variable {N : ReevrpNetwork n} {ng : NgSets n} {hN : N.IsWellFormed}
  {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}

/-- Every IP-feasible solution of `(eq:model)` is LP-feasible. -/
theorem isSetPartLPFeasible (h : N.IsSetPartFeasible ng hN lam) :
    N.IsSetPartLPFeasible ng hN lam := h.1
/-- Customer set-partitioning degree constraint `(eq:degrees)`. -/
theorem degrees (h : N.IsSetPartFeasible ng hN lam) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    (∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng, (nodeVisits i r : ℝ) * lam r k) = 1 :=
  h.1.degrees hi
/-- Hybrid fleet-size limit `(eq:fleet-size-hybrid)`. -/
theorem fleet_hybrid_le (h : N.IsSetPartFeasible ng hN lam) :
    (∑ r ∈ ngRouteFinset hN ng, (lam r .ev + lam r .nonEV)) ≤ (N.fleetAvail .hybrid : ℝ) :=
  h.1.fleet_hybrid_le
/-- Conventional fleet-size limit `(eq:fleet-size-conventional)`. -/
theorem fleet_conventional_le (h : N.IsSetPartFeasible ng hN lam) :
    (∑ r ∈ ngRouteFinset hN ng, lam r .conventional) ≤ (N.fleetAvail .conventional : ℝ) :=
  h.1.fleet_conventional_le
/-- Infeasible path elimination constraint `(eq:ipec)`. -/
theorem ipec (h : N.IsSetPartFeasible ng hN lam) {p : List (Fin (n + 2))} (hp : N.IsRoute p)
    (hp_dist : pathDist N p ≤ N.evRange) :
    (∑ e ∈ pathClosureArcs N p,
      ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV) ≤
      ((arcPairs p).length : ℝ) - 1 := h.1.ipec hp hp_dist
/-- EV range cutoff constraint `(eq:ev)`. -/
theorem ev_eq_zero (h : N.IsSetPartFeasible ng hN lam) {r : List (Fin (n + 2))}
    (hr : r ∈ ngRouteFinset hN ng) (hgt : N.evRange < pathDist N r) : lam r .ev = 0 :=
  h.1.ev_eq_zero hr hgt
/-- Support containment outside `ngRouteFinset hN ng`. -/
theorem support_subset (h : N.IsSetPartFeasible ng hN lam) {r : List (Fin (n + 2))}
    (hr : r ∉ ngRouteFinset hN ng) (k : ExtendedVehicleType) : lam r k = 0 :=
  h.1.support_subset hr k
/-- Binarity `(eq:binarity)` on `ngRouteFinset hN ng`. -/
theorem binary (h : N.IsSetPartFeasible ng hN lam) {r : List (Fin (n + 2))}
    (hr : r ∈ ngRouteFinset hN ng) (k : ExtendedVehicleType) : lam r k = 0 ∨ lam r k = 1 :=
  h.2 r hr k
/-- Global binarity `lam r k = 0 ∨ lam r k = 1` for all `r` and `k`. -/
theorem binary_all (h : N.IsSetPartFeasible ng hN lam) (r : List (Fin (n + 2)))
    (k : ExtendedVehicleType) : lam r k = 0 ∨ lam r k = 1 := by
  by_cases hr : r ∈ ngRouteFinset hN ng
  · exact h.binary hr k
  · left; exact h.support_subset hr k

end ReevrpNetwork.IsSetPartFeasible

/-- Total objective cost of `(eq:model)` for variable vector `lam`. -/
noncomputable def setPartCost (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) : ℝ :=
  ∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType, setPartRouteCost N r k * lam r k

/-- Definitional unfolding of `setPartCost`. -/
lemma setPartCost_def (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) :
    setPartCost N ng hN lam =
      ∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType, setPartRouteCost N r k * lam r k :=
  rfl

/-- Set of objective values achieved by IP-feasible solutions of `(eq:model)`. -/
def setPartObjImage (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed) : Set ℝ :=
  {c | ∃ lam, N.IsSetPartFeasible ng hN lam ∧ setPartCost N ng hN lam = c}

/-- Definitional unfolding of `setPartObjImage`. -/
lemma setPartObjImage_def (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed) :
    setPartObjImage N ng hN =
      {c | ∃ lam, N.IsSetPartFeasible ng hN lam ∧ setPartCost N ng hN lam = c} := rfl

@[simp, grind =] theorem mem_setPartObjImage_iff {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} {c : ℝ} :
    c ∈ setPartObjImage N ng hN ↔
      ∃ lam, N.IsSetPartFeasible ng hN lam ∧ setPartCost N ng hN lam = c := Iff.rfl

/-- `setPartObjImage N ng hN` is finite because IP-feasible variables take values in `{0, 1}` on
the finite set `ngRouteFinset hN ng`. -/
theorem setPartObjImage_finite (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed) :
    (setPartObjImage N ng hN).Finite := by
  let eval : (ngRouteFinset hN ng → ExtendedVehicleType → Bool) → ℝ := fun b ↦
    ∑ r : ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
      setPartRouteCost N r.1 k * if b r k then 1 else 0
  refine (Set.finite_range eval).subset ?_
  rintro c ⟨lam, hlam, rfl⟩
  refine ⟨fun r k ↦ decide (lam r.1 k = 1), ?_⟩
  dsimp only [eval]
  rw [setPartCost_def, ← Finset.sum_coe_sort (ngRouteFinset hN ng)]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rcases hlam.binary r.2 k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Optimal IP objective value of `(eq:model)`. -/
noncomputable def optSetPartCost (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed) : ℝ :=
  sInf (setPartObjImage N ng hN)

/-- Definitional unfolding of `optSetPartCost`. -/
lemma optSetPartCost_def (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed) :
    optSetPartCost N ng hN = sInf (setPartObjImage N ng hN) := rfl

/-- Any IP-feasible solution gives an upper bound on `optSetPartCost`. -/
theorem optSetPartCost_le_of_isSetPartFeasible {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam) : optSetPartCost N ng hN ≤ setPartCost N ng hN lam :=
  csInf_le (setPartObjImage_finite N ng hN).bddBelow ⟨lam, hlam, rfl⟩

/-- Whenever `(eq:model)` admits an IP-feasible solution, `optSetPartCost N ng hN` is attained. -/
theorem exists_optimal_setPartSol {N : ReevrpNetwork n} {ng : NgSets n} {hN : N.IsWellFormed}
    (hfeas : ∃ lam, N.IsSetPartFeasible ng hN lam) :
    ∃ lam, N.IsSetPartFeasible ng hN lam ∧ setPartCost N ng hN lam = optSetPartCost N ng hN := by
  classical
  have hfin := setPartObjImage_finite N ng hN
  obtain ⟨lam₀, hlam₀⟩ := hfeas
  have hsne := hfin.toFinset_nonempty.mpr ⟨setPartCost N ng hN lam₀, lam₀, hlam₀, rfl⟩
  have hleast : IsLeast (setPartObjImage N ng hN) (hfin.toFinset.min' hsne) :=
    ⟨hfin.mem_toFinset.mp (hfin.toFinset.min'_mem hsne),
      fun y hy ↦ hfin.toFinset.min'_le y (hfin.mem_toFinset.mpr hy)⟩
  have hmin_mem : optSetPartCost N ng hN ∈ setPartObjImage N ng hN := by
    rw [optSetPartCost_def, hleast.csInf_eq]; exact hleast.1
  exact mem_setPartObjImage_iff.mp hmin_mem

/-- Set of objective values achieved by LP-feasible solutions of `(eq:model)`. -/
def setPartLPObjImage (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed) : Set ℝ :=
  {c | ∃ lam, N.IsSetPartLPFeasible ng hN lam ∧ setPartCost N ng hN lam = c}

/-- Definitional unfolding of `setPartLPObjImage`. -/
lemma setPartLPObjImage_def (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed) :
    setPartLPObjImage N ng hN =
      {c | ∃ lam, N.IsSetPartLPFeasible ng hN lam ∧ setPartCost N ng hN lam = c} := rfl

@[simp, grind =] theorem mem_setPartLPObjImage_iff {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} {c : ℝ} :
    c ∈ setPartLPObjImage N ng hN ↔
      ∃ lam, N.IsSetPartLPFeasible ng hN lam ∧ setPartCost N ng hN lam = c := Iff.rfl

/-- Every LP-feasible objective value is uniformly bounded below since `0 ≤ lam r k ≤ 1` on
`ngRouteFinset hN ng`. -/
theorem setPartLPObjImage_bddBelow (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed) :
    BddBelow (setPartLPObjImage N ng hN) := by
  refine ⟨∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType, min (setPartRouteCost N r k) 0, ?_⟩
  rintro c ⟨lam, hlam, rfl⟩
  refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun k _ ↦ ?_
  by_cases ha : 0 ≤ setPartRouteCost N r k
  · rw [min_eq_right ha]; exact mul_nonneg ha (hlam.nonneg hr k)
  · have hale : setPartRouteCost N r k ≤ 0 := le_of_not_ge ha
    calc min (setPartRouteCost N r k) 0 = setPartRouteCost N r k * 1 := by
          rw [min_eq_left hale, mul_one]
      _ ≤ setPartRouteCost N r k * lam r k := mul_le_mul_of_nonpos_left (hlam.le_one r k) hale

/-- LP relaxation lower bound of `(eq:model)`. -/
noncomputable def setPartLPBound (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed) : ℝ :=
  sInf (setPartLPObjImage N ng hN)

/-- Definitional unfolding of `setPartLPBound`. -/
lemma setPartLPBound_def (N : ReevrpNetwork n) (ng : NgSets n) (hN : N.IsWellFormed) :
    setPartLPBound N ng hN = sInf (setPartLPObjImage N ng hN) := rfl

/-- Any LP-feasible solution gives an upper bound on `setPartLPBound`. -/
theorem setPartLPBound_le_of_isSetPartLPFeasible {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartLPFeasible ng hN lam) : setPartLPBound N ng hN ≤ setPartCost N ng hN lam :=
  csInf_le (setPartLPObjImage_bddBelow N ng hN) ⟨lam, hlam, rfl⟩

/-- Whenever `(eq:model)` is IP-feasible, `setPartLPBound N ng hN ≤ optSetPartCost N ng hN`. -/
theorem setPartLPBound_le_optSetPartCost {N : ReevrpNetwork n} {ng : NgSets n}
    {hN : N.IsWellFormed} (hfeas : ∃ lam, N.IsSetPartFeasible ng hN lam) :
    setPartLPBound N ng hN ≤ optSetPartCost N ng hN := by
  obtain ⟨lam, hlam⟩ := hfeas
  exact csInf_le_csInf (setPartLPObjImage_bddBelow N ng hN)
    ⟨setPartCost N ng hN lam, lam, hlam, rfl⟩
    fun _ ⟨l, hl, hc⟩ ↦ ⟨l, hl.isSetPartLPFeasible, hc⟩

/-- Any LP-feasible solution for larger `ng`-sets `ng₂` remains LP-feasible for smaller `ng`-sets
`ng₁` with the same objective cost. -/
theorem isSetPartLPFeasible_mono {N : ReevrpNetwork n} {hN : N.IsWellFormed}
    {ng₁ ng₂ : NgSets n} (hsub : ∀ i ∈ customerNodes n, ng₁.sets i ⊆ ng₂.sets i)
    {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartLPFeasible ng₂ hN lam) :
    N.IsSetPartLPFeasible ng₁ hN lam ∧ setPartCost N ng₁ hN lam = setPartCost N ng₂ hN lam := by
  have hfin_sub := ngRouteFinset_subset_of_subset hN hsub
  have hsum_eq : ∀ g : List (Fin (n + 2)) → ℝ, (∀ r ∉ ngRouteFinset hN ng₂, g r = 0) →
      ∑ r ∈ ngRouteFinset hN ng₁, g r = ∑ r ∈ ngRouteFinset hN ng₂, g r :=
    fun g hg ↦ (Finset.sum_subset hfin_sub fun r _ hr₂ ↦ hg r hr₂).symm
  refine ⟨⟨fun i hi ↦ ?_, ?_, ?_, fun p hp hp_dist ↦ ?_, fun r _ hgt ↦ ?_,
      fun r hr k ↦ hlam.support_subset (fun h ↦ hr (hfin_sub h)) k,
      fun r _ k ↦ hlam.nonneg_all r k⟩, ?_⟩
  · calc ∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng₁, (nodeVisits i r : ℝ) * lam r k
        = ∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng₂, (nodeVisits i r : ℝ) * lam r k :=
          Finset.sum_congr rfl fun k _ ↦ hsum_eq _ fun r hr₂ ↦ by
            rw [hlam.support_subset hr₂ k, mul_zero]
      _ = 1 := hlam.degrees hi
  · rw [hsum_eq _ fun r hr₂ ↦ by rw [hlam.support_subset hr₂ .ev, hlam.support_subset hr₂ .nonEV,
      add_zero]]
    exact hlam.fleet_hybrid_le
  · rw [hsum_eq _ fun r hr₂ ↦ hlam.support_subset hr₂ .conventional]
    exact hlam.fleet_conventional_le
  · calc ∑ e ∈ pathClosureArcs N p,
          ∑ r ∈ ngRouteFinset hN ng₁, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV
        = ∑ e ∈ pathClosureArcs N p,
            ∑ r ∈ ngRouteFinset hN ng₂, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV :=
          Finset.sum_congr rfl fun e _ ↦ hsum_eq _ fun r hr₂ ↦ by
            rw [hlam.support_subset hr₂ .nonEV, mul_zero]
      _ ≤ ((arcPairs p).length : ℝ) - 1 := hlam.ipec hp hp_dist
  · by_cases hr₂ : r ∈ ngRouteFinset hN ng₂
    · exact hlam.ev_eq_zero hr₂ hgt
    · exact hlam.support_subset hr₂ .ev
  · rw [setPartCost_def, setPartCost_def]
    exact hsum_eq _ fun r hr₂ ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [hlam.support_subset hr₂ k, mul_zero]

/-- Enlarging `ng`-sets strengthens the LP relaxation lower bound when `ng₂` is LP-feasible. -/
theorem setPartLPBound_le_of_subset {N : ReevrpNetwork n} {hN : N.IsWellFormed}
    {ng₁ ng₂ : NgSets n} (hsub : ∀ i ∈ customerNodes n, ng₁.sets i ⊆ ng₂.sets i)
    (hfeas₂ : ∃ lam, N.IsSetPartLPFeasible ng₂ hN lam) :
    setPartLPBound N ng₁ hN ≤ setPartLPBound N ng₂ hN := by
  obtain ⟨lam, hlam⟩ := hfeas₂
  refine csInf_le_csInf (setPartLPObjImage_bddBelow N ng₁ hN)
    ⟨setPartCost N ng₂ hN lam, lam, hlam, rfl⟩ ?_
  rintro c ⟨l, hl, rfl⟩; obtain ⟨hl₁, heq⟩ := isSetPartLPFeasible_mono hsub hl; exact ⟨l, hl₁, heq⟩

/-- Every `ng`-set LP lower bound dominates the singleton-`ng` relaxation bound. -/
theorem setPartLPBound_ngSetsSingleton_le {N : ReevrpNetwork n} {hN : N.IsWellFormed}
    (ng : NgSets n) (hfeas : ∃ lam, N.IsSetPartLPFeasible ng hN lam) :
    setPartLPBound N (ngSetsSingleton n) hN ≤ setPartLPBound N ng hN :=
  setPartLPBound_le_of_subset (fun _ hi ↦ ngSetsSingleton_subset ng hi) hfeas

/-- Every `ng`-set LP lower bound is at most the exact elementary LP bound when feasible. -/
theorem setPartLPBound_le_ngSetsUniv {N : ReevrpNetwork n} {hN : N.IsWellFormed}
    (ng : NgSets n) (hfeas : ∃ lam, N.IsSetPartLPFeasible (ngSetsUniv n) hN lam) :
    setPartLPBound N ng hN ≤ setPartLPBound N (ngSetsUniv n) hN :=
  setPartLPBound_le_of_subset (fun _ hi ↦ subset_ngSetsUniv ng hi) hfeas

end SetPartitioningModel

/-! ### Concrete intended-domain witness on `baselineDemoNetwork` -/

section BaselineDemoWitness

/-- Nontrivial `ng`-neighborhood family on `baselineDemoNetwork` (`n = 4`), strictly intermediate
between `ngSetsSingleton 4` and `ngSetsUniv 4`. -/
def demoNgSets : NgSets 4 where
  sets i :=
    if i = 1 then {1, 2} else if i = 2 then {2, 3}
    else if i = 3 then {3, 4} else if i = 4 then {3, 4} else ∅
  subset_customers i hi := by revert i hi; decide
  self_mem i hi := by revert i hi; decide

@[simp] lemma demoNgSets_sets_2 : demoNgSets.sets 2 = {2, 3} := by decide

/-- `demoRoute0` is a feasible `ng`-route for `demoNgSets` on `baselineDemoNetwork`. -/
theorem demoRoute0_isNgRoute : baselineDemoNetwork.IsNgRoute demoNgSets demoRoute0 :=
  demoRoute0_isRoute.isNgRoute demoNgSets

/-- `demoRoute1` is a feasible `ng`-route for `demoNgSets` on `baselineDemoNetwork`. -/
theorem demoRoute1_isNgRoute : baselineDemoNetwork.IsNgRoute demoNgSets demoRoute1 :=
  demoRoute1_isRoute.isNgRoute demoNgSets

/-- Non-elementary walk `[0, 1, 2, 1, 5]` on `baselineDemoNetwork`: admissible as an `ng`-route
under `demoNgSets` because `1 ∉ demoNgSets.sets 2`, yet excluded from elementary routes. -/
def demoNonElemPath : List (Fin 6) := [0, 1, 2, 1, 5]

private lemma demoNonElemPath_isDepotPath : baselineDemoNetwork.IsDepotPath demoNonElemPath := by
  refine ⟨by decide, rfl, rfl, ?_, ?_⟩
  · intro v hv
    have hv' : v ∈ pathInterior (0 :: ([1, 2, 1] ++ [5]) : List (Fin 6)) := hv
    rw [pathInterior_cons_append_singleton] at hv'
    rcases (by simpa using hv' : v = 1 ∨ v = 2 ∨ v = 1) with rfl | rfl | rfl <;>
      simp [originDepot_def, destDepot_def, Fin.last]
  · change (demoNonElemPath).IsChain (completeReevrpGraph 4).Adj
    exact .cons_cons (by decide)
      (.cons_cons (by decide) (.cons_cons (by decide) (.cons_cons (by decide) (.singleton 5))))

/-- `demoNonElemPath` is a feasible `ng`-route under `demoNgSets`. -/
theorem demoNonElemPath_isNgRoute :
    baselineDemoNetwork.IsNgRoute demoNgSets demoNonElemPath := by
  refine ⟨demoNonElemPath_isDepotPath, ?_, ?_, ?_⟩
  · intro i j hij hj heq
    have hmid : pathInterior demoNonElemPath = [1, 2, 1] := rfl
    have hj3 : j < 3 := by simpa [hmid] using hj
    interval_cases j
    · omega
    · interval_cases i
      have h01 : (pathInterior demoNonElemPath)[0]'(by decide) =
          (pathInterior demoNonElemPath)[1]'(by decide) := heq
      exact absurd h01 (by decide)
    · interval_cases i
      · exact ⟨1, by omega, by omega, by change (1 : Fin 6) ∉ demoNgSets.sets 2; decide⟩
      · have h12 : (pathInterior demoNonElemPath)[1]'(by decide) =
            (pathInterior demoNonElemPath)[2]'(by decide) := heq
        exact absurd h12 (by decide)
  · change pathDemand baselineDemoNetwork [0, 1, 2, 1, 5] ≤ baselineDemoNetwork.capacity
    simp only [pathDemand_cons, pathDemand_nil]
    change (0 : ℝ) + (10 + (15 + (10 + (0 + 0)))) ≤ 120; norm_num
  · change pathDuration baselineDemoNetwork [0, 1, 2, 1, 5] ≤ baselineDemoNetwork.maxWorkTime
    simp only [pathDuration_cons_cons, pathDuration_singleton]
    change ((|(0 : ℝ) - 6| + |(0 : ℝ) - 2|) / 30 + 0 * (4 / 60)) +
      (((|(6 : ℝ) - 12| + |(2 : ℝ) - 6|) / 30 + 10 * (4 / 60)) +
      (((|(12 : ℝ) - 6| + |(6 : ℝ) - 2|) / 30 + 15 * (4 / 60)) +
      (((|(6 : ℝ) - 1| + |(2 : ℝ) - 0|) / 30 + 10 * (4 / 60)) + 0))) ≤ 10; norm_num

/-- Separation check: `demoNonElemPath` is not an elementary route and fails `IsNgRoute` under
`ngSetsUniv 4`. -/
theorem demoNonElemPath_not_isRoute :
    ¬ baselineDemoNetwork.IsRoute demoNonElemPath ∧
      ¬ baselineDemoNetwork.IsNgRoute (ngSetsUniv 4) demoNonElemPath := by
  have hnd : ¬ demoNonElemPath.Nodup := by decide
  exact ⟨fun h ↦ hnd h.nodup, fun h ↦ hnd ((ReevrpNetwork.isNgRoute_ngSetsUniv_iff).mp h).nodup⟩

end BaselineDemoWitness

end Papers.arxiv_2112_12769
