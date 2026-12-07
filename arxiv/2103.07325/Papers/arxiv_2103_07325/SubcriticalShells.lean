module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyuben Lichev, "The giant component after
   percolation of product graphs", arXiv:2103.07325v3, https://arxiv.org/abs/2103.07325, DOI:
   https://doi.org/10.1002/jgt.22758. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07325.Defs

import Papers.arxiv_2103_07325.SlicePercolation

/-!
# Open-Cluster Closure, Distance Shells, and Subcritical Shell Decay

Formalization of the open-cluster closure, BFS distance-shell exploration process, and subcritical
distance-shell expectation decay bounds from Section 3 of Lyuben Lichev,
*The giant component after percolation of product graphs* (`arXiv:2103.07325v3`,
`main.tex`, lines 280–294), proved under standard Lean axioms.

## Main declarations

- **Open-cluster closure and BFS distance shells**: `bondClusterClosure`,
  `bondClusterClosure_def`, `mem_bondClusterClosure`, `bondClusterClosure_empty`,
  `subset_bondClusterClosure`, `bondCluster_subset_bondClusterClosure`, `bondDistShell`,
  `bondDistShell_def`, `bondDistShell_zero`, `bondDistShell_succ`, `disjoint_bondDistShell_left`,
  `pairwiseDisjoint_bondDistShell`, `bondClusterClosure_eq_union_iUnion_bondDistShell`,
  `bondClusterClosure_eq_union_biUnion_range_bondDistShell`.
- **Shell expectation decay**: `discreteMeasurableSpace_bool_pi`, `integral_sum_finite`,
  `integral_ncard_bondDistShell_zero_le`, `integral_ncard_bondDistShell_succ_le`,
  `integral_ncard_bondDistShell_le_pow_mul`, `subcritical_prob_mul_averageDegree_le`,
  `integral_ncard_bondDistShell_piBoxProd_subcritical_le`,
  `integral_ncard_bondClusterClosure_piBoxProd_subcritical_le`.

## Source correspondence

- `main.tex` (`arXiv:2103.07325v3`): Section 3 (lines 280–294).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_07325

open SimpleGraph Filter MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal

/-! ### 1. Open-Cluster Closure and Distance-Shell Exploration Process -/

section ShellsAndClosure

variable {W : Type*}

/-- The open-cluster closure $\overline{U}(\omega)$ of a seed vertex set `U : Set W` in
`H.bondOpenGraph ω`, consisting of all vertices reachable in `H.bondOpenGraph ω` from at least one
vertex of `U`. -/
@[nolint defsWithUnderscore]
def bondClusterClosure (H : SimpleGraph W) (U : Set W) (ω : H.edgeSet → Bool) : Set W :=
  {x : W | ∃ u ∈ U, (H.bondOpenGraph ω).Reachable u x}

/-- Definitional expansion of `bondClusterClosure`. -/
theorem bondClusterClosure_def (H : SimpleGraph W) (U : Set W) (ω : H.edgeSet → Bool) :
    bondClusterClosure H U ω = {x : W | ∃ u ∈ U, (H.bondOpenGraph ω).Reachable u x} := by rfl

/-- Membership characterization for `bondClusterClosure`. -/
@[simp, grind =]
theorem mem_bondClusterClosure (H : SimpleGraph W) (U : Set W) (ω : H.edgeSet → Bool) (x : W) :
    x ∈ bondClusterClosure H U ω ↔ ∃ u ∈ U, (H.bondOpenGraph ω).Reachable u x := by rfl

@[simp]
theorem bondClusterClosure_empty (H : SimpleGraph W) (ω : H.edgeSet → Bool) :
    bondClusterClosure H ∅ ω = ∅ := by ext x; simp

/-- Every seed set `U` is contained in its open-cluster closure `bondClusterClosure H U ω`. -/
theorem subset_bondClusterClosure (H : SimpleGraph W) (U : Set W) (ω : H.edgeSet → Bool) :
    U ⊆ bondClusterClosure H U ω :=
  fun u hu ↦ (mem_bondClusterClosure H U ω u).mpr ⟨u, hu, Reachable.refl u⟩

/-- Whenever an open cluster `H.bondCluster ω v` meets `U`, the entire cluster lies inside
`bondClusterClosure H U ω`. -/
theorem bondCluster_subset_bondClusterClosure {H : SimpleGraph W} {U : Set W}
    {ω : H.edgeSet → Bool} {v u : W} (huU : u ∈ U) (huv : u ∈ H.bondCluster ω v) :
    H.bondCluster ω v ⊆ bondClusterClosure H U ω := fun _ hx ↦
  (mem_bondClusterClosure H U ω _).mpr
    ⟨u, huU, ((H.mem_bondCluster ω v u).mp huv).symm.trans ((H.mem_bondCluster ω v _).mp hx)⟩

/-- Iterated open exterior distance-shell process $U_k(\omega)$ around `U : Set W` in
`H.bondOpenGraph ω`, with $U_0(\omega) = N_{H_\omega}(U)$ and
$U_{k+1}(\omega) = N_{H_\omega}(U_k(\omega)) \setminus (U \cup \bigcup_{j < k+1} U_j(\omega))$. -/
@[nolint defsWithUnderscore]
def bondDistShell (H : SimpleGraph W) (U : Set W) (k : ℕ) (ω : H.edgeSet → Bool) : Set W :=
  (Nat.rec (motive := fun _ ↦ Set W × Set W)
    (extNeighborSet (H.bondOpenGraph ω) U, U ∪ extNeighborSet (H.bondOpenGraph ω) U)
    (fun _ prev ↦
      let sh := extNeighborSet (H.bondOpenGraph ω) prev.1 \ prev.2
      (sh, prev.2 ∪ sh)) k).1

private lemma bondDistShell_rec_snd (H : SimpleGraph W) (U : Set W) (k : ℕ)
    (ω : H.edgeSet → Bool) :
    (Nat.rec (motive := fun _ ↦ Set W × Set W)
      (extNeighborSet (H.bondOpenGraph ω) U, U ∪ extNeighborSet (H.bondOpenGraph ω) U)
      (fun _ prev ↦
        let sh := extNeighborSet (H.bondOpenGraph ω) prev.1 \ prev.2
        (sh, prev.2 ∪ sh)) k).2 = U ∪ ⋃ j < k + 1, bondDistShell H U j ω := by
  induction k with
  | zero =>
    ext x; simp only [Set.mem_union, Set.mem_iUnion]
    exact or_congr_right ⟨fun hx ↦ ⟨0, Nat.zero_lt_one, hx⟩,
      fun ⟨j, hj, hxj⟩ ↦ by cases Nat.lt_one_iff.mp hj; exact hxj⟩
  | succ k ih =>
    change _ ∪ bondDistShell H U (k + 1) ω = _
    rw [ih]; ext x; simp only [Set.mem_union, Set.mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim Or.inl fun ⟨j, hj, hxj⟩ ↦
        Or.inr ⟨j, Nat.lt_succ_of_lt hj, hxj⟩) (fun hxk ↦ Or.inr ⟨k + 1, Nat.lt_succ_self _, hxk⟩),
      fun h ↦ h.elim (Or.inl ∘ Or.inl) fun ⟨j, hj, hxj⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
        (fun hlt ↦ Or.inl (Or.inr ⟨j, hlt, hxj⟩)) (fun heq ↦ Or.inr (heq ▸ hxj))⟩

/-- Characterization of `bondDistShell` at base `0` and successor `k + 1`. -/
theorem bondDistShell_def (H : SimpleGraph W) (U : Set W) (ω : H.edgeSet → Bool) :
    bondDistShell H U 0 ω = extNeighborSet (H.bondOpenGraph ω) U ∧
      ∀ k : ℕ, bondDistShell H U (k + 1) ω =
        extNeighborSet (H.bondOpenGraph ω) (bondDistShell H U k ω) \
          (U ∪ ⋃ j < k + 1, bondDistShell H U j ω) :=
  ⟨by rfl, fun _ ↦ by
    change extNeighborSet (H.bondOpenGraph ω) _ \ _ = _; rw [bondDistShell_rec_snd]; rfl⟩

@[simp, grind =]
theorem bondDistShell_zero (H : SimpleGraph W) (U : Set W) (ω : H.edgeSet → Bool) :
    bondDistShell H U 0 ω = extNeighborSet (H.bondOpenGraph ω) U := by rfl

@[simp, grind =]
theorem bondDistShell_succ (H : SimpleGraph W) (U : Set W) (k : ℕ) (ω : H.edgeSet → Bool) :
    bondDistShell H U (k + 1) ω =
      extNeighborSet (H.bondOpenGraph ω) (bondDistShell H U k ω) \
        (U ∪ ⋃ j < k + 1, bondDistShell H U j ω) :=
  (bondDistShell_def H U ω).2 k

/-- Every shell `bondDistShell H U k ω` is disjoint from the seed set `U`. -/
theorem disjoint_bondDistShell_left (H : SimpleGraph W) (U : Set W) (k : ℕ)
    (ω : H.edgeSet → Bool) : Disjoint U (bondDistShell H U k ω) := by
  cases k with
  | zero => rw [bondDistShell_zero]; exact disjoint_extNeighborSet (H.bondOpenGraph ω) U
  | succ k => rw [bondDistShell_succ]; exact Set.disjoint_left.mpr fun _ hu hx ↦ hx.2 (Or.inl hu)

/-- Distinct distance shells `bondDistShell H U j ω` and `bondDistShell H U k ω` are disjoint. -/
theorem pairwiseDisjoint_bondDistShell (H : SimpleGraph W) (U : Set W) (ω : H.edgeSet → Bool) :
    Pairwise fun j k ↦ Disjoint (bondDistShell H U j ω) (bondDistShell H U k ω) := by
  have hlt : ∀ {j k : ℕ}, j < k → Disjoint (bondDistShell H U j ω) (bondDistShell H U k ω) := by
    rintro j (_ | k) hjk
    · omega
    · rw [bondDistShell_succ]
      exact Set.disjoint_left.mpr fun _ hxj hxk ↦
        hxk.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hjk, hxj⟩))
  exact fun _ _ hne ↦ (lt_or_gt_of_ne hne).elim hlt fun h ↦ (hlt h).symm

private lemma exists_walk_length_of_mem_bondDistShell {H : SimpleGraph W} {U : Set W}
    {ω : H.edgeSet → Bool} :
    ∀ {k : ℕ} {x : W}, x ∈ bondDistShell H U k ω →
      ∃ u ∈ U, ∃ p : (H.bondOpenGraph ω).Walk u x, p.length = k + 1
  | 0, x, hx => by
    rw [bondDistShell_zero, mem_extNeighborSet] at hx
    rcases hx with ⟨_, u, hu, hadj⟩
    exact ⟨u, hu, Walk.cons hadj Walk.nil, rfl⟩
  | k + 1, x, hx => by
    rw [bondDistShell_succ, Set.mem_sdiff, mem_extNeighborSet] at hx
    rcases hx with ⟨⟨_, y, hy, hadj⟩, _⟩
    obtain ⟨u, hu, p, hp⟩ := exists_walk_length_of_mem_bondDistShell hy
    exact ⟨u, hu, p.concat hadj, by simp [hp]⟩

private lemma mem_shell_of_min_walk_length {H : SimpleGraph W} {U : Set W}
    {ω : H.edgeSet → Bool} :
    ∀ (L : ℕ) {x : W},
      (∃ u ∈ U, ∃ p : (H.bondOpenGraph ω).Walk u x, p.length = L) →
      (∀ m < L, ¬ ∃ u ∈ U, ∃ p : (H.bondOpenGraph ω).Walk u x, p.length = m) →
      (L = 0 ∧ x ∈ U) ∨ ∃ k : ℕ, L = k + 1 ∧ x ∈ bondDistShell H U k ω
  | 0, x, ⟨u, hu, p, hp⟩, _ => by
    cases p with | nil => exact Or.inl ⟨rfl, hu⟩ | cons => simp at hp
  | L + 1, x, ⟨u, hu, p, hp⟩, hmin => by
    have hrev : p.reverse.length = L + 1 := by simp [hp]
    cases hpr : p.reverse with
    | nil => simp [hpr] at hrev
    | @cons _ y _ hxy q =>
      have hy_ex : ∃ u' ∈ U, ∃ r : (H.bondOpenGraph ω).Walk u' y, r.length = L :=
        ⟨u, hu, by simpa using q.reverse, by simpa [hpr] using hrev⟩
      have hy_min : ∀ m < L, ¬ ∃ u' ∈ U, ∃ r : (H.bondOpenGraph ω).Walk u' y, r.length = m :=
        fun m hm ⟨u', hu', r, hr⟩ ↦
          hmin (m + 1) (by omega) ⟨u', hu', r.concat hxy.symm, by simp [hr]⟩
      have hxU : x ∉ U := fun hxU ↦ hmin 0 (by omega) ⟨x, hxU, Walk.nil, rfl⟩
      rcases mem_shell_of_min_walk_length L hy_ex hy_min with ⟨rfl, hyU⟩ | ⟨j, rfl, hyj⟩
      · exact Or.inr ⟨0, rfl, (bondDistShell_zero H U ω).symm ▸
          (mem_extNeighborSet (H.bondOpenGraph ω) U x).mpr ⟨hxU, y, hyU, hxy.symm⟩⟩
      · have hnot : ∀ i < j + 1, x ∉ bondDistShell H U i ω := fun i hi hxi ↦ by
          obtain ⟨u', hu', r, hr⟩ := exists_walk_length_of_mem_bondDistShell hxi
          exact hmin (i + 1) (by omega) ⟨u', hu', r, hr⟩
        refine Or.inr ⟨j + 1, rfl, ?_⟩
        rw [bondDistShell_succ, Set.mem_sdiff, mem_extNeighborSet]
        exact ⟨⟨hnot j (Nat.lt_succ_self j), y, hyj, hxy.symm⟩, fun h ↦ h.elim hxU fun hprev ↦
          let ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hprev; hnot i hi hxi⟩

/-- Exact countable decomposition of `bondClusterClosure H U ω` into `U` and all distance shells
`bondDistShell H U k ω`. -/
theorem bondClusterClosure_eq_union_iUnion_bondDistShell (H : SimpleGraph W) (U : Set W)
    (ω : H.edgeSet → Bool) :
    bondClusterClosure H U ω = U ∪ ⋃ k : ℕ, bondDistShell H U k ω := by
  classical
  ext x; refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun hx ↦ subset_bondClusterClosure H U ω hx)
    fun hxk ↦ ?_⟩
  · rw [mem_bondClusterClosure] at hx
    have hex : ∃ n : ℕ, ∃ u ∈ U, ∃ p : (H.bondOpenGraph ω).Walk u x, p.length = n := by
      rcases hx with ⟨u, hu, ⟨p⟩⟩; exact ⟨p.length, u, hu, p, rfl⟩
    exact (mem_shell_of_min_walk_length (Nat.find hex) (Nat.find_spec hex)
      (fun m hm ↦ Nat.find_min hex hm)).elim (fun h0 ↦ Or.inl h0.2)
      (fun ⟨k, _, hxk⟩ ↦ Or.inr (Set.mem_iUnion.mpr ⟨k, hxk⟩))
  · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxk
    obtain ⟨u, hu, p, -⟩ := exists_walk_length_of_mem_bondDistShell hxk
    exact (mem_bondClusterClosure H U ω x).mpr ⟨u, hu, ⟨p⟩⟩

/-- On a finite vertex type `W`, `bondClusterClosure H U ω` equals the union of `U` and the first
`Fintype.card W` distance shells `bondDistShell H U k ω` (`k < Fintype.card W`). -/
theorem bondClusterClosure_eq_union_biUnion_range_bondDistShell [Fintype W] (H : SimpleGraph W)
    (U : Set W) (ω : H.edgeSet → Bool) :
    bondClusterClosure H U ω =
      U ∪ ⋃ k ∈ Finset.range (Fintype.card W), bondDistShell H U k ω := by
  classical
  ext x; refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun hx ↦ subset_bondClusterClosure H U ω hx)
    fun hxk ↦ ?_⟩
  · rw [mem_bondClusterClosure] at hx
    have hex : ∃ n : ℕ, ∃ u ∈ U, ∃ p : (H.bondOpenGraph ω).Walk u x, p.length = n := by
      rcases hx with ⟨u, hu, ⟨p⟩⟩; exact ⟨p.length, u, hu, p, rfl⟩
    let L := Nat.find hex
    have hL_lt : L < Fintype.card W := by
      rcases Nat.find_spec hex with ⟨u, hu, p, _⟩
      have hq_le : L ≤ p.bypass.length := by
        by_contra! hlt; exact Nat.find_min hex hlt ⟨u, hu, p.bypass, rfl⟩
      exact hq_le.trans_lt p.bypass_isPath.length_lt
    exact (mem_shell_of_min_walk_length L (Nat.find_spec hex)
      (fun m hm ↦ Nat.find_min hex hm)).elim (fun h0 ↦ Or.inl h0.2)
      (fun ⟨k, hLk, hxk⟩ ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), hxk⟩))
  · obtain ⟨k, _, hxk⟩ := Set.mem_iUnion₂.mp hxk
    obtain ⟨u, hu, p, -⟩ := exists_walk_length_of_mem_bondDistShell hxk
    exact (mem_bondClusterClosure H U ω x).mpr ⟨u, hu, ⟨p⟩⟩

end ShellsAndClosure

/-! ### 2. Distance-Shell Expectation Decay Bounds -/

section ShellExpectationBounds

/-- Over any finite index type `α`, `α → Bool` carries `DiscreteMeasurableSpace`. -/
theorem discreteMeasurableSpace_bool_pi (α : Type*) [Finite α] :
    DiscreteMeasurableSpace (α → Bool) :=
  ⟨fun _ ↦ measurableSpace_pi_bool_eq_top (ι := α) ▸ trivial⟩

/-- Finite-sum expectation linearity on a finite discrete probability space. -/
theorem integral_sum_finite {Ω ι : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (s : Finset ι)
    (f : ι → Ω → ℝ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

private def incidentEdges {W : Type*} (H : SimpleGraph W) (B : Set W) : Set H.edgeSet :=
  {e : H.edgeSet | ∃ u ∈ B, u ∈ (e : Sym2 W)}

private lemma extNeighborSet_bondOpenGraph_eq_of_domRestrict {W : Type*} (H : SimpleGraph W)
    {B S : Set W} (hSB : S ⊆ B) {ω₁ ω₂ : H.edgeSet → Bool}
    (hrest : (incidentEdges H B).domRestrict ω₁ = (incidentEdges H B).domRestrict ω₂) :
    extNeighborSet (H.bondOpenGraph ω₁) S = extNeighborSet (H.bondOpenGraph ω₂) S := by
  ext x; simp only [mem_extNeighborSet, bondOpenGraph_adj]
  refine and_congr_right fun _ ↦ exists_congr fun u ↦ and_congr_right fun huS ↦
    exists_congr fun hadj ↦ ?_
  have heB : (⟨s(u, x), H.mem_edgeSet.mpr hadj⟩ : H.edgeSet) ∈ incidentEdges H B :=
    ⟨u, hSB huS, Sym2.mem_mk_left u x⟩
  exact eq_iff_iff.mp (congrArg (· = true) (congrFun hrest ⟨_, heB⟩))

private lemma bondMeasure_real_inter_eval_true_of_domRestrict {W : Type*} [Finite W]
    (H : SimpleGraph W) (p : unitInterval) {S : Set H.edgeSet} {C : Set (H.edgeSet → Bool)}
    (hC : ∀ ω₁ ω₂ : H.edgeSet → Bool, S.domRestrict ω₁ = S.domRestrict ω₂ → (ω₁ ∈ C ↔ ω₂ ∈ C))
    {e : H.edgeSet} (he : e ∉ S) :
    (H.bondMeasure p).real (C ∩ {ω | ω e = true}) = (H.bondMeasure p).real C * (p : ℝ) := by
  have _ : DiscreteMeasurableSpace (S → Bool) := discreteMeasurableSpace_bool_pi S
  have _ : DiscreteMeasurableSpace (({e} : Set H.edgeSet) → Bool) :=
    discreteMeasurableSpace_bool_pi ({e} : Set H.edgeSet)
  let ext₀ : (S → Bool) → (H.edgeSet → Bool) :=
    fun η ↦ (splitSetMeasurableEquiv S).symm (η, fun _ ↦ false)
  have hC_pre : C = S.domRestrict ⁻¹' (ext₀ ⁻¹' C) := by
    ext ω; refine hC ω (ext₀ (S.domRestrict ω)) (funext fun x ↦ ?_)
    exact (splitSetMeasurableEquiv_symm_apply_of_mem S (S.domRestrict ω, fun _ ↦ false) x.2).symm
  have hind : IndepFun S.domRestrict ({e} : Set H.edgeSet).domRestrict (H.bondMeasure p) := by
    rw [bondMeasure_def, bernoulliHomMeasure_def]
    exact indepFun_domRestrict_bernoulliProdMeasure (fun _ : H.edgeSet ↦ p)
      (Set.disjoint_singleton_right.mpr he)
  have hmul : (H.bondMeasure p) (C ∩ {ω | ω e = true}) =
      (H.bondMeasure p) C * (H.bondMeasure p) {ω | ω e = true} := by
    rw [hC_pre, show {ω : H.edgeSet → Bool | ω e = true} =
      ({e} : Set H.edgeSet).domRestrict ⁻¹' {τ | τ ⟨e, rfl⟩ = true} from rfl]
    exact hind.measure_inter_preimage_eq_mul _ _ .of_discrete .of_discrete
  rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]

/-- Initial-shell expectation bound `𝔼[|U_0|] ≤ p * |∂U|` and `𝔼[|U_0|] ≤ Δ(H) * |U|` on any
finite simple graph `H`. -/
theorem integral_ncard_bondDistShell_zero_le {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (p : unitInterval) (U : Set W) :
    (∫ ω, ((bondDistShell H U 0 ω).ncard : ℝ) ∂H.bondMeasure p) ≤
      (p : ℝ) * ((H.edgeBoundarySet U).ncard : ℝ) ∧
    (p : ℝ) * ((H.edgeBoundarySet U).ncard : ℝ) ≤
      (H.maxDegree : ℝ) * (U.ncard : ℝ) := by
  have _ : DiscreteMeasurableSpace (H.edgeSet → Bool) := discreteMeasurableSpace_bool_pi H.edgeSet
  refine ⟨?_, (mul_le_mul_of_nonneg_right p.2.2 (Nat.cast_nonneg _)).trans
    ((one_mul _).le.trans (by exact_mod_cast ncard_edgeBoundarySet_le_maxDegree_mul_ncard H U))⟩
  classical
  let Bdry : Finset (Sym2 W) := (H.edgeBoundarySet U).toFinset
  have hpt : ∀ ω : H.edgeSet → Bool, ((bondDistShell H U 0 ω).ncard : ℝ) ≤
      ∑ e ∈ Bdry.attach,
        ({ω' : H.edgeSet → Bool |
          ω' ⟨e.1, (H.mem_edgeBoundarySet U e.1).mp (Set.mem_toFinset.mp e.2) |>.1⟩ = true}
            ).indicator (1 : (H.edgeSet → Bool) → ℝ) ω := fun ω ↦ by
    let Bopen : Finset (Sym2 W) := Bdry.filter fun e ↦ ∃ he : e ∈ H.edgeSet, ω ⟨e, he⟩ = true
    have hsub : (bondDistShell H U 0 ω).toFinset ⊆
        Bopen.biUnion fun e ↦ Uᶜ.toFinset.filter (· ∈ e) := fun v hv ↦ by
      have hv' : v ∈ extNeighborSet (H.bondOpenGraph ω) U := by
        simpa only [Set.mem_toFinset, bondDistShell_zero] using hv
      rcases (mem_extNeighborSet (H.bondOpenGraph ω) U v).mp hv' with ⟨hvU, u, huU, hadj_open⟩
      rcases (H.bondOpenGraph_adj ω u v).mp hadj_open with ⟨hadj, hopen⟩
      exact Finset.mem_biUnion.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr
        ((H.mem_edgeBoundarySet_mk U u v).mpr ⟨hadj, Or.inl ⟨huU, hvU⟩⟩),
        H.mem_edgeSet.mpr hadj, hopen⟩,
        Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hvU, Sym2.mem_mk_right u v⟩⟩
    have hle1 : ∀ e ∈ Bopen, (Uᶜ.toFinset.filter (· ∈ e)).card ≤ 1 := fun e he ↦ by
      refine Sym2.ind (fun a b hab ↦ Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_) e
        (Set.mem_toFinset.mp (Finset.mem_filter.mp he).1)
      have h1c : x₁ ∉ U := Set.mem_toFinset.mp (Finset.mem_filter.mp hx₁).1
      have h2c : x₂ ∉ U := Set.mem_toFinset.mp (Finset.mem_filter.mp hx₂).1
      rcases ((H.mem_edgeBoundarySet_mk U a b).mp hab).2 with ⟨haU, _⟩ | ⟨hbU, _⟩ <;>
        rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hx₁).2 with rfl | rfl <;>
        rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hx₂).2 with rfl | rfl <;>
        first | rfl | exact False.elim (h1c ‹_›) | exact False.elim (h2c ‹_›)
    have hcard : (bondDistShell H U 0 ω).ncard ≤ Bopen.card := by
      rw [Set.ncard_eq_toFinset_card']
      exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum hle1).trans_eq (by simp))
    refine (Nat.cast_le.mpr hcard).trans_eq ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, ← Finset.sum_attach Bdry]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have heE : e.1 ∈ H.edgeSet := ((H.mem_edgeBoundarySet U e.1).mp (Set.mem_toFinset.mp e.2)).1
    by_cases hopen : ω ⟨e.1, heE⟩ = true <;> simp [heE, hopen]
  refine (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq ?_
  rw [integral_sum_finite (H.bondMeasure p)]
  have hterm : ∀ e : {x // x ∈ Bdry},
      (∫ ω, ({ω' : H.edgeSet → Bool |
        ω' ⟨e.1, (H.mem_edgeBoundarySet U e.1).mp (Set.mem_toFinset.mp e.2) |>.1⟩ = true}
          ).indicator (1 : (H.edgeSet → Bool) → ℝ) ω ∂H.bondMeasure p) = (p : ℝ) := fun _ ↦ by
    rw [integral_indicator_one .of_discrete, bondMeasure_def, bernoulliHomMeasure_def,
      bernoulliProdMeasure_real_eval_true]
  simp_rw [hterm, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_comm,
    Bdry, ← Set.ncard_eq_toFinset_card']

private lemma shellCyl_eq_of_domRestrict {W : Type*} (H : SimpleGraph W) (U : Set W) {k : ℕ}
    (A : Fin (k + 1) → Set W) :
    let B : Set W := U ∪ ⋃ j : Fin k, A j.castSucc
    ∀ ω₁ ω₂ : H.edgeSet → Bool,
      (incidentEdges H B).domRestrict ω₁ = (incidentEdges H B).domRestrict ω₂ →
      ((∀ j : Fin (k + 1), bondDistShell H U j.1 ω₁ = A j) ↔
        (∀ j : Fin (k + 1), bondDistShell H U j.1 ω₂ = A j)) := by
  intro B
  suffices hdir : ∀ ω₁ ω₂ : H.edgeSet → Bool,
      (incidentEdges H B).domRestrict ω₁ = (incidentEdges H B).domRestrict ω₂ →
      (∀ j : Fin (k + 1), bondDistShell H U j.1 ω₁ = A j) →
      (∀ j : Fin (k + 1), bondDistShell H U j.1 ω₂ = A j) from
    fun ω₁ ω₂ hrest ↦ ⟨hdir ω₁ ω₂ hrest, hdir ω₂ ω₁ hrest.symm⟩
  intro ω₁ ω₂ hrest hω₁ ⟨r, hr⟩
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero =>
      rw [bondDistShell_zero, ← extNeighborSet_bondOpenGraph_eq_of_domRestrict H
        (Set.subset_union_left : U ⊆ B) hrest, ← bondDistShell_zero]
      exact hω₁ ⟨0, hr⟩
    | succ s =>
      have hs_lt : s < k := by omega
      have hs_k1 : s < k + 1 := by omega
      have hAs_eq : bondDistShell H U s ω₂ = A ⟨s, hs_k1⟩ := ih s (Nat.lt_succ_self s) hs_k1
      have hAs_sub : A ⟨s, hs_k1⟩ ⊆ B :=
        (Set.subset_iUnion (fun j : Fin k ↦ A j.castSucc) ⟨s, hs_lt⟩).trans Set.subset_union_right
      have hext := extNeighborSet_bondOpenGraph_eq_of_domRestrict H hAs_sub hrest
      have hprev : (⋃ i < s + 1, bondDistShell H U i ω₂) =
          ⋃ i < s + 1, bondDistShell H U i ω₁ := by
        ext x; simp only [Set.mem_iUnion, exists_prop]
        exact exists_congr fun i ↦ and_congr_right fun hi ↦ by
          rw [ih i hi (by omega), hω₁ ⟨i, by omega⟩]
      rw [bondDistShell_succ, hAs_eq, ← hext, ← hω₁ ⟨s, hs_k1⟩, hprev, ← bondDistShell_succ]
      exact hω₁ ⟨s + 1, hr⟩

private lemma integral_indicator_shellCyl_le {W : Type*} [Finite W] (H : SimpleGraph W)
    [DiscreteMeasurableSpace (H.edgeSet → Bool)] (p : unitInterval) {U : Set W} {d : ℝ}
    (hdeg_ncard : ∀ v ∉ U, ((H.neighborSet v).ncard : ℝ) ≤ d) {k : ℕ} (A : Fin (k + 1) → Set W) :
    let cyl : Set (H.edgeSet → Bool) := {ω | ∀ j : Fin (k + 1), bondDistShell H U j.1 ω = A j}
    (∫ ω, cyl.indicator (fun ω' ↦ ((bondDistShell H U (k + 1) ω').ncard : ℝ)) ω
        ∂H.bondMeasure p) ≤
      ((p : ℝ) * d) * ((H.bondMeasure p).real cyl * ((A (Fin.last k)).ncard : ℝ)) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  intro cyl
  rcases cyl.eq_empty_or_nonempty with hemp | ⟨ω₀, hω₀⟩
  · simp [hemp]
  · let Ak : Set W := A (Fin.last k)
    let B : Set W := U ∪ ⋃ j : Fin k, A j.castSucc
    let R : Set W := (B ∪ Ak)ᶜ
    have hAk_disj_B : Disjoint Ak B := by
      rw [show Ak = bondDistShell H U k ω₀ from (hω₀ (Fin.last k)).symm]
      cases k with
      | zero =>
        rw [show B = U by ext x; simp [B]]; exact (disjoint_bondDistShell_left H U 0 ω₀).symm
      | succ s =>
        rw [bondDistShell_succ]
        refine Set.disjoint_left.mpr fun x hx hxB ↦ hx.2 (hxB.elim Or.inl fun hxJ ↦ ?_)
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxJ
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨j.1, j.2, (hω₀ j.castSucc).symm ▸ hxj⟩)
    let Ny : W → Finset W := fun y ↦ (R ∩ H.neighborSet y).toFinset
    have hpt_A : ∀ ω : H.edgeSet → Bool,
        cyl.indicator (fun ω' ↦ ((bondDistShell H U (k + 1) ω').ncard : ℝ)) ω ≤
          ∑ y ∈ Ak.toFinset, ∑ z ∈ (Ny y).attach,
            (cyl ∩ {ω' | ω' ⟨s(y, z.1), H.mem_edgeSet.mpr
              ((Set.mem_toFinset.mp z.2).2)⟩ = true}).indicator 1 ω := fun ω ↦ by
      by_cases hω : ω ∈ cyl
      · rw [Set.indicator_of_mem hω]
        have hlast_ω : bondDistShell H U k ω = Ak := hω (Fin.last k)
        have hsub : (bondDistShell H U (k + 1) ω).toFinset ⊆
            Ak.toFinset.biUnion fun y ↦ (Ny y).filter fun z ↦ (H.bondOpenGraph ω).Adj y z := by
          intro z hz
          have hz_sh := Set.mem_toFinset.mp hz
          rw [bondDistShell_succ, Set.mem_sdiff, hlast_ω, mem_extNeighborSet] at hz_sh
          rcases hz_sh with ⟨⟨_, y, hyAk, hadj_open⟩, hz_not⟩
          have hzR : z ∈ R := fun hBA ↦ hz_not <| hBA.elim
            (fun hzB ↦ hzB.elim Or.inl fun hzJ ↦
              let ⟨j, hzj⟩ := Set.mem_iUnion.mp hzJ
              Or.inr (Set.mem_iUnion₂.mpr ⟨j.1, Nat.lt_succ_of_lt j.2, (hω j.castSucc).symm ▸ hzj⟩))
            (fun hzAk ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨k, Nat.lt_succ_self k, hlast_ω.symm ▸ hzAk⟩))
          exact Finset.mem_biUnion.mpr ⟨y, Set.mem_toFinset.mpr hyAk, Finset.mem_filter.mpr
            ⟨Set.mem_toFinset.mpr ⟨hzR, (H.bondOpenGraph_le ω) hadj_open⟩, hadj_open⟩⟩
        have hcard : (bondDistShell H U (k + 1) ω).ncard ≤
            ∑ y ∈ Ak.toFinset, ((Ny y).filter fun z ↦ (H.bondOpenGraph ω).Adj y z).card := by
          rw [Set.ncard_eq_toFinset_card']
          exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        refine (Nat.cast_le.mpr hcard).trans_eq ?_
        rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, ← Finset.sum_attach (Ny y)]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hadj : H.Adj y z.1 := (Set.mem_toFinset.mp z.2).2
        by_cases hopen : ω ⟨s(y, z.1), H.mem_edgeSet.mpr hadj⟩ = true <;> simp [hω, hadj, hopen]
      · rw [Set.indicator_of_notMem hω]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    refine (integral_mono Integrable.of_finite Integrable.of_finite hpt_A).trans ?_
    rw [integral_sum_finite (H.bondMeasure p)]
    have hsum_y : ∀ y ∈ Ak.toFinset,
        (∫ ω, ∑ z ∈ (Ny y).attach,
          (cyl ∩ {ω' | ω' ⟨s(y, z.1), H.mem_edgeSet.mpr
            ((Set.mem_toFinset.mp z.2).2)⟩ = true}).indicator (1 : (H.edgeSet → Bool) → ℝ) ω
            ∂H.bondMeasure p) ≤
          ((p : ℝ) * d) * (H.bondMeasure p).real cyl := fun y hy ↦ by
      have hyB : y ∉ B := Set.disjoint_left.mp hAk_disj_B (Set.mem_toFinset.mp hy)
      rw [integral_sum_finite (H.bondMeasure p)]
      have hterm_z : ∀ z : {x // x ∈ Ny y},
          (∫ ω, (cyl ∩ {ω' | ω' ⟨s(y, z.1), H.mem_edgeSet.mpr
            ((Set.mem_toFinset.mp z.2).2)⟩ = true}).indicator (1 : (H.edgeSet → Bool) → ℝ) ω
              ∂H.bondMeasure p) = (H.bondMeasure p).real cyl * (p : ℝ) := fun z ↦ by
        rw [integral_indicator_one .of_discrete]
        have hzB : z.1 ∉ B := fun hb ↦ (Set.mem_toFinset.mp z.2).1 (Or.inl hb)
        have he_not : (⟨s(y, z.1), H.mem_edgeSet.mpr ((Set.mem_toFinset.mp z.2).2)⟩ : H.edgeSet) ∉
            incidentEdges H B := fun ⟨u, huB, huv⟩ ↦
          (Sym2.mem_iff.mp huv).elim (fun h ↦ hyB (h ▸ huB)) (fun h ↦ hzB (h ▸ huB))
        exact bondMeasure_real_inter_eval_true_of_domRestrict H p
          (shellCyl_eq_of_domRestrict H U A) he_not
      simp_rw [hterm_z, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      have hNy_le : ((Ny y).card : ℝ) ≤ d := by
        have hnc : (Ny y).card ≤ (H.neighborSet y).ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard (fun z hz ↦ (Set.mem_toFinset.mp (Finset.mem_coe.mp hz)).2)
            (Set.toFinite _)
        exact (Nat.cast_le.mpr hnc).trans (hdeg_ncard y fun hyU ↦ hyB (Or.inl hyU))
      exact (mul_le_mul_of_nonneg_right hNy_le (mul_nonneg measureReal_nonneg p.2.1)).trans_eq
        (by ring)
    exact (Finset.sum_le_sum hsum_y).trans_eq
      (by simp [Ak, Set.ncard_eq_toFinset_card', mul_assoc, mul_comm, mul_left_comm])

/-- Conditional expectation one-step bound `𝔼[|U_{k+1}|] ≤ (p * d) * 𝔼[|U_k|]` whenever every
vertex outside `U` has degree at most `d`. -/
theorem integral_ncard_bondDistShell_succ_le {W : Type*} [Finite W] (H : SimpleGraph W)
    [H.LocallyFinite] (p : unitInterval) {U : Set W} {d : ℝ}
    (hdeg : ∀ v ∉ U, (H.degree v : ℝ) ≤ d) (k : ℕ) :
    (∫ ω, ((bondDistShell H U (k + 1) ω).ncard : ℝ) ∂H.bondMeasure p) ≤
      ((p : ℝ) * d) * (∫ ω, ((bondDistShell H U k ω).ncard : ℝ) ∂H.bondMeasure p) := by
  have _ : DiscreteMeasurableSpace (H.edgeSet → Bool) := discreteMeasurableSpace_bool_pi H.edgeSet
  have hdeg_ncard : ∀ v ∉ U, ((H.neighborSet v).ncard : ℝ) ≤ d := fun v hv ↦ by
    rw [H.ncard_neighborSet v]; exact hdeg v hv
  classical
  let Traj := Fin (k + 1) → Set W
  let _ : Fintype Traj := Fintype.ofFinite Traj
  let cyl : Traj → Set (H.edgeSet → Bool) :=
    fun A ↦ {ω | ∀ j : Fin (k + 1), bondDistShell H U j.1 ω = A j}
  have hpart : ∀ (f : (H.edgeSet → Bool) → ℝ) (ω : H.edgeSet → Bool),
      (∑ A : Traj, (cyl A).indicator f ω) = f ω := fun f ω ↦ by
    rw [Finset.sum_eq_single (fun j : Fin (k + 1) ↦ bondDistShell H U j.1 ω)]
    · exact Set.indicator_of_mem (fun _ ↦ rfl) f
    · exact fun _ _ hne ↦ Set.indicator_of_notMem (fun hm ↦ hne (funext fun j ↦ (hm j).symm)) f
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hlhs : (∫ ω, ((bondDistShell H U (k + 1) ω).ncard : ℝ) ∂H.bondMeasure p) =
      ∑ A : Traj, ∫ ω, (cyl A).indicator
        (fun ω' ↦ ((bondDistShell H U (k + 1) ω').ncard : ℝ)) ω ∂H.bondMeasure p := by
    rw [← integral_sum_finite (H.bondMeasure p)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      (hpart (fun ω' ↦ ((bondDistShell H U (k + 1) ω').ncard : ℝ)) ω).symm)
  have hrhs : (∫ ω, ((bondDistShell H U k ω).ncard : ℝ) ∂H.bondMeasure p) =
      ∑ A : Traj, (H.bondMeasure p).real (cyl A) * ((A (Fin.last k)).ncard : ℝ) := by
    rw [← integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      hpart (fun ω' ↦ ((bondDistShell H U k ω').ncard : ℝ)) ω),
      integral_sum_finite (H.bondMeasure p)]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have heq : (cyl A).indicator (fun ω' ↦ ((bondDistShell H U k ω').ncard : ℝ)) =
        (cyl A).indicator (fun _ ↦ ((A (Fin.last k)).ncard : ℝ)) := by
      ext ω; by_cases hω : ω ∈ cyl A
      · have hlast : bondDistShell H U k ω = A (Fin.last k) := hω (Fin.last k)
        simp [Set.indicator_of_mem hω, hlast]
      · simp [Set.indicator_of_notMem hω]
    rw [heq, integral_indicator_const _ .of_discrete, smul_eq_mul]
  rw [hlhs, hrhs, Finset.mul_sum]
  exact Finset.sum_le_sum fun A _ ↦ integral_indicator_shellCyl_le H p hdeg_ncard A

/-- Iterated expectation decay `𝔼[|U_k|] ≤ (p * d) ^ k * 𝔼[|U_0|]` across all shells `k : ℕ`
whenever every vertex outside `U` has degree at most `d` (`0 ≤ d`). -/
theorem integral_ncard_bondDistShell_le_pow_mul {W : Type*} [Finite W] (H : SimpleGraph W)
    [H.LocallyFinite] (p : unitInterval) {U : Set W} {d : ℝ} (hd0 : 0 ≤ d)
    (hdeg : ∀ v ∉ U, (H.degree v : ℝ) ≤ d) (k : ℕ) :
    (∫ ω, ((bondDistShell H U k ω).ncard : ℝ) ∂H.bondMeasure p) ≤
      ((p : ℝ) * d) ^ k * (∫ ω, ((bondDistShell H U 0 ω).ncard : ℝ) ∂H.bondMeasure p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (integral_ncard_bondDistShell_succ_le H p hdeg k).trans ?_
    rw [pow_succ', mul_assoc ((p : ℝ) * d)]
    exact mul_le_mul_of_nonneg_left ih (mul_nonneg p.2.1 hd0)

/-- Subcritical clamping product bound: `clampedUnitProb ((1 - ε) / d̄) * d̄ ≤ 1 - ε` when
`0 < ε < 1` and factors are connected with nonempty edge sets. -/
theorem subcritical_prob_mul_averageDegree_le {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    (hedge : ∀ j, (G j).edgeSet.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((clampedUnitProb ((1 - ε) / (piBoxProd G).averageDegree) : unitInterval) : ℝ) *
        (piBoxProd G).averageDegree ≤ 1 - ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hd0 : (piBoxProd G).averageDegree = 0 := by
      rw [averageDegree_piBoxProd_of_connected G hconn]; simp
    rw [hd0, mul_zero]; linarith
  · have hd1 : 1 ≤ (piBoxProd G).averageDegree :=
      (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)).trans
        (natCast_le_averageDegree_piBoxProd G hconn hedge)
    rw [coe_clampedUnitProb_sub_div (piBoxProd G) hε0.le hε1.le hd1,
      div_mul_cancel₀ _ (by linarith : (piBoxProd G).averageDegree ≠ 0)]

/-- Subcritical distance-shell expectation bounds on `piBoxProd G` at
`p = clampedUnitProb ((1 - ε) / d̄)` around the high-degree vertex set
`U = {v | (1 + ε / 2) * d̄ ≤ deg(v)}`: for every `k : ℕ`,
`𝔼[|U_k|] ≤ (1 - ε / 2) ^ k * 𝔼[|U_0|]` and `𝔼[|U_k|] ≤ (1 - ε / 2) ^ k * C * n * |U|`. -/
theorem integral_ncard_bondDistShell_piBoxProd_subcritical_le
    {n C : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty)
    (hmax : ∀ j, (G j).maxDegree ≤ C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    let H := piBoxProd G
    let p := clampedUnitProb ((1 - ε) / H.averageDegree)
    let U : Set (∀ j, V j) := {v | (1 + ε / 2) * H.averageDegree ≤ (H.degree v : ℝ)}
    (∫ ω, ((bondDistShell H U k ω).ncard : ℝ) ∂H.bondMeasure p) ≤
        (1 - ε / 2) ^ k * (∫ ω, ((bondDistShell H U 0 ω).ncard : ℝ) ∂H.bondMeasure p) ∧
      (1 - ε / 2) ^ k * (∫ ω, ((bondDistShell H U 0 ω).ncard : ℝ) ∂H.bondMeasure p) ≤
        (1 - ε / 2) ^ k * (C : ℝ) * (n : ℝ) * (U.ncard : ℝ) := by
  dsimp only
  let p := clampedUnitProb ((1 - ε) / (piBoxProd G).averageDegree)
  let U : Set (∀ j, V j) :=
    {v | (1 + ε / 2) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ)}
  have hd0 : 0 ≤ (1 + ε / 2) * (piBoxProd G).averageDegree :=
    mul_nonneg (by linarith) (piBoxProd G).averageDegree_nonneg
  have hdeg : ∀ v ∉ U, ((piBoxProd G).degree v : ℝ) ≤
      (1 + ε / 2) * (piBoxProd G).averageDegree := fun _ hv ↦ le_of_not_ge hv
  have hpd_le : (p : ℝ) * ((1 + ε / 2) * (piBoxProd G).averageDegree) ≤ 1 - ε / 2 := by
    have hpdbar := subcritical_prob_mul_averageDegree_le G hconn hedge hε0 hε1
    have h1 : (p : ℝ) * ((1 + ε / 2) * (piBoxProd G).averageDegree) ≤ (1 - ε) * (1 + ε / 2) := by
      rw [show (p : ℝ) * ((1 + ε / 2) * (piBoxProd G).averageDegree) =
        ((p : ℝ) * (piBoxProd G).averageDegree) * (1 + ε / 2) by ring]
      exact mul_le_mul_of_nonneg_right hpdbar (by linarith)
    nlinarith [sq_nonneg ε]
  have h0_bound : (∫ ω, ((bondDistShell (piBoxProd G) U 0 ω).ncard : ℝ)
      ∂(piBoxProd G).bondMeasure p) ≤ (C : ℝ) * (n : ℝ) * (U.ncard : ℝ) := by
    have hz := integral_ncard_bondDistShell_zero_le (piBoxProd G) p U
    have hmax_H : ((piBoxProd G).maxDegree : ℝ) ≤ (C : ℝ) * (n : ℝ) := by
      exact_mod_cast maxDegree_piBoxProd_fin_le G hmax
    exact (hz.1.trans hz.2).trans (mul_le_mul_of_nonneg_right hmax_H (Nat.cast_nonneg _))
  refine ⟨(integral_ncard_bondDistShell_le_pow_mul (piBoxProd G) p hd0 hdeg k).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg p.2.1 hd0) hpd_le k)
      (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  · rw [show (1 - ε / 2) ^ k * (C : ℝ) * (n : ℝ) * (U.ncard : ℝ) =
      (1 - ε / 2) ^ k * ((C : ℝ) * (n : ℝ) * (U.ncard : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left h0_bound (pow_nonneg (by linarith) k)

/-- Subcritical expectation upper bound `𝔼[|Ubar|] ≤ (1 + 2 * C * n / ε) * |U|` on the open-cluster
closure of `U = {v | (1 + ε / 2) * d̄ ≤ deg(v)}` in `piBoxProd G`. -/
theorem integral_ncard_bondClusterClosure_piBoxProd_subcritical_le
    {n C : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty)
    (hmax : ∀ j, (G j).maxDegree ≤ C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let H := piBoxProd G
    let p := clampedUnitProb ((1 - ε) / H.averageDegree)
    let U : Set (∀ j, V j) := {v | (1 + ε / 2) * H.averageDegree ≤ (H.degree v : ℝ)}
    (∫ ω, ((bondClusterClosure H U ω).ncard : ℝ) ∂H.bondMeasure p) ≤
      (1 + 2 * (C : ℝ) * (n : ℝ) / ε) * (U.ncard : ℝ) := by
  dsimp only
  let H := piBoxProd G
  let p := clampedUnitProb ((1 - ε) / H.averageDegree)
  let U : Set (∀ j, V j) := {v | (1 + ε / 2) * H.averageDegree ≤ (H.degree v : ℝ)}
  have _ : DiscreteMeasurableSpace (H.edgeSet → Bool) := discreteMeasurableSpace_bool_pi H.edgeSet
  let M : ℕ := Fintype.card (∀ j, V j)
  have hpt : ∀ ω : H.edgeSet → Bool, ((bondClusterClosure H U ω).ncard : ℝ) ≤
      (U.ncard : ℝ) + ∑ k ∈ Finset.range M, ((bondDistShell H U k ω).ncard : ℝ) := fun ω ↦ by
    classical
    rw [bondClusterClosure_eq_union_biUnion_range_bondDistShell H U ω]
    let B : Finset (∀ j, V j) :=
      (Finset.range M).biUnion fun k ↦ (bondDistShell H U k ω).toFinset
    have h2 : (⋃ k ∈ Finset.range M, bondDistShell H U k ω).ncard ≤
        ∑ k ∈ Finset.range M, (bondDistShell H U k ω).ncard := by
      rw [show (⋃ k ∈ Finset.range M, bondDistShell H U k ω) = (B : Set (∀ j, V j)) by
        ext x; simp [B], Set.ncard_coe_finset]
      exact Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ ↦
        (Set.ncard_eq_toFinset_card' _).symm)
    exact_mod_cast (Set.ncard_union_le U _).trans (Nat.add_le_add_left h2 _)
  have hint_le : (∫ ω, ((bondClusterClosure H U ω).ncard : ℝ) ∂H.bondMeasure p) ≤
      (U.ncard : ℝ) + ∑ k ∈ Finset.range M,
        (∫ ω, ((bondDistShell H U k ω).ncard : ℝ) ∂H.bondMeasure p) :=
    (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq <| by
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
        (probReal_univ : (H.bondMeasure p).real Set.univ = 1), one_smul,
        integral_sum_finite (H.bondMeasure p)]
  have hshell : ∀ k ∈ Finset.range M,
      (∫ ω, ((bondDistShell H U k ω).ncard : ℝ) ∂H.bondMeasure p) ≤
        (1 - ε / 2) ^ k * ((C : ℝ) * (n : ℝ) * (U.ncard : ℝ)) := fun k _ ↦ by
    have hb := integral_ncard_bondDistShell_piBoxProd_subcritical_le G hconn hedge hmax hε0 hε1 k
    exact (hb.1.trans hb.2).trans_eq (by ring)
  have hgeom : ∑ k ∈ Finset.range M, (1 - ε / 2) ^ k ≤ 2 / ε := by
    rw [le_div_iff₀ hε0]
    linarith [geom_sum_mul_neg (1 - ε / 2) M, pow_nonneg (by linarith : 0 ≤ 1 - ε / 2) M]
  calc
    (∫ ω, ((bondClusterClosure H U ω).ncard : ℝ) ∂H.bondMeasure p)
      ≤ (U.ncard : ℝ) + (∑ k ∈ Finset.range M, (1 - ε / 2) ^ k) *
          ((C : ℝ) * (n : ℝ) * (U.ncard : ℝ)) := by
          rw [Finset.sum_mul]; exact hint_le.trans (add_le_add_right (Finset.sum_le_sum hshell) _)
    _ ≤ (U.ncard : ℝ) + (2 / ε) * ((C : ℝ) * (n : ℝ) * (U.ncard : ℝ)) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hgeom (by positivity)) _
    _ = (1 + 2 * (C : ℝ) * (n : ℝ) / ε) * (U.ncard : ℝ) := by ring

end ShellExpectationBounds

end Papers.arxiv_2103_07325

end
