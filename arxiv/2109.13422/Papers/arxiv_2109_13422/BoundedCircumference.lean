module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Hat guessing number and
   guaranteed subgraphs", arXiv:2109.13422, https://arxiv.org/abs/2109.13422. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2109.13422/README.md.
-/

public import PaperLib.Combinatorics.CactusGraph.Attach
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2109_13422.TreedepthAndDirac
public import Papers.arxiv_2109_13422.TwoGuessAndBlocks
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import Mathlib.Data.Fintype.Pi
import Papers.arxiv_2109_13422.DegreeAndIndepSet

/-!
# Treedepth Hat Guessing Bounds, Bounded Circumference, and Guaranteed Cycles

This module completes the bounded-circumference hat-guessing theory and guaranteed-cycle
corollaries of Peter Bradshaw, *On the hat guessing number and guaranteed subgraphs*
(`arXiv:2109.13422v2`), proved under standard Lean axioms:

1. **List monotonicity and rooted-tree closure bounds**: list-inclusion monotonicity for
   `AdversaryWinsLists` and `AdversaryWinsTwoLists`, positivity and strict monotonicity of
   `sylvesterSeq`, and inductive adversary list bounds on `treeClosure hT r` with list sizes given
   by `twoGuessSylvesterSeq (T.dist r w + 1)` in the two-guess game and
   `sylvesterSeq (T.dist r w + 1)` in the single-guess game.
2. **Treedepth bounds**: the two-guess treedepth bound
   $\mathrm{HG}_2(G) < a_{\mathrm{treedepth}(G)}$ and the He–Li single-guess treedepth bound
   $\mathrm{HG}(G) < s_{\mathrm{treedepth}(G)}$.
3. **Block circumference reduction and bounded-circumference hat guessing bounds**: equivalence
   between `G.circumference ≤ c` and all cycle lengths being at most `c`, blockwise treedepth bound
   `treedepth (G.induce B) ≤ c ^ 2 / 2`, Golomb-constant strengthening
   $\mathrm{HG}(G) < \theta^{2^{\lfloor c^2 / 2 \rfloor - 1}} + \frac{1}{2}$ (`2 ≤ c`), and the
   universal real-power bound
   $\mathrm{HG}(G) < (64/25)^{2^{\lfloor \frac{1}{2} c^2 \rfloor - 1}} + \frac{1}{2}$ for all
   `c : ℕ` together with its natural-power and existential formulations.
4. **Guaranteed cycle subgraphs and intended-domain witnesses**: existence of arbitrarily long
   cycle subgraphs in any indexed family of finite graphs with unbounded hat guessing number, and
   concrete non-degenerate witnesses on $K_{2,3}$ (`2`-vertex-connected, circumference `4`) and
   `SimpleGraph.twoTriangleCactus` (`2` blocks with a cut-vertex, circumference `3`).

## Main declarations

- **Rooted-tree closure list bounds**: `adversaryWinsLists_mono`, `adversaryWinsTwoLists_mono`,
  `sylvesterSeq_pos`, `strictMono_sylvesterSeq`, `adversaryWinsTwoLists_treeClosure`,
  `adversaryWinsLists_treeClosure`.
- **Treedepth bounds**: `twoHatGuessingNumber_lt_twoGuessSylvesterSeq_of_hasTreedepthLe`,
  `twoHatGuessingNumber_lt_twoGuessSylvesterSeq`,
  `twoHatGuessingNumber_lt_twoGuessSylvesterSeq_of_treedepth_le`,
  `twoHatGuessingNumber_lt_twoGuessSylvesterSeq_of_treedepth_eq`,
  `hatGuessingNumber_lt_sylvesterSeq_of_hasTreedepthLe`,
  `hatGuessingNumber_lt_sylvesterSeq`,
  `hatGuessingNumber_lt_sylvesterSeq_of_treedepth_le`,
  `hatGuessingNumber_lt_sylvesterSeq_of_treedepth_eq`.
- **Bounded circumference bounds**: `circumference_le_iff_forall_isCycle`,
  `circumference_le_of_copy`, `circumference_le_iff_forall_isBlock`,
  `treedepth_induce_le_of_isBlock_of_circumference_le`,
  `hatGuessingNumber_lt_twoGuessSylvesterSeq_of_circumference_le`,
  `hatGuessingNumber_lt_golombTheta_of_circumference_le`,
  `floor_half_sq_eq_div`, `hatGuessingNumber_lt_of_circumference_le`,
  `hatGuessingNumber_lt_golombTheta_of_forall_isCycle_length_le`,
  `hatGuessingNumber_lt_of_forall_isCycle_length_le`,
  `exists_hatGuessingNumber_le_of_forall_isCycle_length_le`.
- **Guaranteed cycles and concrete witnesses**:
  `exists_isCycle_length_ge_of_unbounded_hatGuessingNumber`,
  `exists_cycleGraph_isContained_of_unbounded_hatGuessingNumber`,
  `completeGraph_family_guaranteed_cycle_witness`,
  `completeBipartiteGraph_k23_boundedCircumference_witness`,
  `circumference_twoTriangleCactus`, `twoTriangleCactus_boundedCircumference_witness`.

## Source correspondence

Corresponds to `Hats_forbiddden_tree.tex`:
- Abstract (line 61): `exists_hatGuessingNumber_le_of_forall_isCycle_length_le`.
- Section 1 guaranteed-cycle equivalence (line 86):
  `exists_isCycle_length_ge_of_unbounded_hatGuessingNumber`,
  `exists_cycleGraph_isContained_of_unbounded_hatGuessingNumber`.
- Theorem 1.2 (`\label{thm:circ}`, lines 98–102) and Subsection 3.2 proof (lines 260–262):
  `circumference_le_iff_forall_isCycle`, `treedepth_induce_le_of_isBlock_of_circumference_le`,
  `hatGuessingNumber_lt_twoGuessSylvesterSeq_of_circumference_le`,
  `hatGuessingNumber_lt_golombTheta_of_circumference_le`, `floor_half_sq_eq_div`,
  `hatGuessingNumber_lt_of_circumference_le`,
  `hatGuessingNumber_lt_golombTheta_of_forall_isCycle_length_le`,
  `hatGuessingNumber_lt_of_forall_isCycle_length_le`.
- Subsection 3.2 He–Li single-guess treedepth bound (lines 228–231):
  `adversaryWinsLists_treeClosure`, `hatGuessingNumber_lt_sylvesterSeq`.
- Subsection 3.2, Theorem 3.6 (`\label{thm:td}`, lines 242–255):
  `adversaryWinsTwoLists_treeClosure`, `twoHatGuessingNumber_lt_twoGuessSylvesterSeq`,
  `twoHatGuessingNumber_lt_twoGuessSylvesterSeq_of_treedepth_le`,
  `twoHatGuessingNumber_lt_twoGuessSylvesterSeq_of_treedepth_eq`.

## Formalization notes

None.
-/

public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_2109_13422

/-! ### 1. List Monotonicity, Sylvester Properties, and Rooted-Tree Closure List Bounds -/

/-- Enlarging vertex color lists preserves adversary winning strategies in the single-guess hat
game. -/
theorem adversaryWinsLists_mono {V α : Type*} {G : SimpleGraph V} {L₁ L₂ : V → Finset α}
    (hsub : ∀ u : V, L₁ u ⊆ L₂ u) (h₁ : AdversaryWinsLists G L₁) :
    AdversaryWinsLists G L₂ := by
  rw [adversaryWinsLists_iff] at h₁ ⊢
  intro S
  obtain ⟨c, hc_mem, hc_miss⟩ := h₁ S
  exact ⟨c, fun u ↦ hsub u (hc_mem u), hc_miss⟩

/-- Enlarging vertex color lists preserves adversary winning strategies in the two-guess hat
game. -/
theorem adversaryWinsTwoLists_mono {V α : Type*} {G : SimpleGraph V} {L₁ L₂ : V → Finset α}
    (hsub : ∀ u : V, L₁ u ⊆ L₂ u) (h₁ : AdversaryWinsTwoLists G L₁) :
    AdversaryWinsTwoLists G L₂ := by
  rw [adversaryWinsTwoLists_iff] at h₁ ⊢
  intro S
  obtain ⟨c, hc_mem, hc_miss⟩ := h₁ S
  exact ⟨c, fun u ↦ hsub u (hc_mem u), hc_miss⟩

/-- Exact value `sylvesterSeq 1 = 2`. -/
theorem sylvesterSeq_one : sylvesterSeq 1 = 2 := by
  simp [sylvesterSeq_succ]

/-- Exact value `sylvesterSeq 2 = 3`. -/
theorem sylvesterSeq_two : sylvesterSeq 2 = 3 := by
  simp [Finset.prod_range_succ, sylvesterSeq_succ]

/-- Exact value `sylvesterSeq 3 = 7`. -/
theorem sylvesterSeq_three : sylvesterSeq 3 = 7 := by
  simp [Finset.prod_range_succ, sylvesterSeq_succ]

/-- Every term of Sylvester's sequence `sylvesterSeq` is strictly positive. -/
theorem sylvesterSeq_pos (n : ℕ) : 0 < sylvesterSeq n := by
  cases n with
  | zero => simp
  | succ _ =>
    rw [sylvesterSeq_succ]
    omega

/-- Sylvester's sequence `sylvesterSeq` is strictly increasing. -/
theorem strictMono_sylvesterSeq : StrictMono sylvesterSeq := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [sylvesterSeq_succ, Finset.prod_range_succ]
  have hprod : 1 ≤ ∏ i ∈ Finset.range n, sylvesterSeq i :=
    Finset.one_le_prod fun i _ ↦ sylvesterSeq_pos i
  have hle : sylvesterSeq n ≤ (∏ i ∈ Finset.range n, sylvesterSeq i) * sylvesterSeq n :=
    Nat.le_mul_of_pos_left _ hprod
  omega

private lemma adversaryWinsTwoLists_treeClosure_exact {α : Type*} :
    ∀ (n : ℕ) {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) (r : W)
      (L : W → Finset α),
      Fintype.card W = n →
      (∀ w : W, (L w).card = twoGuessSylvesterSeq (T.dist r w + 1)) →
      AdversaryWinsTwoLists (treeClosure hT r) L := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ T hT r L hcard hL
    rw [adversaryWinsTwoLists_iff]
    intro S
    by_cases hn1 : n ≤ 1
    · have hsubW : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hn1)
      let σ₀ : (treeClosure hT r).neighborSet r → α :=
        fun u ↦ (((treeClosure hT r).ne_of_adj u.2) (hsubW.elim r u.1)).elim
      let B : Finset α := {S.guess r σ₀ 0, S.guess r σ₀ 1}
      have hB_le : B.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      have hLr : (L r).card = 3 := by
        rw [hL r, SimpleGraph.dist_self, zero_add, twoGuessSylvesterSeq_one]
      have hnot_sub : ¬ L r ⊆ B := fun hsub ↦ by
        have := Finset.card_le_card hsub
        omega
      obtain ⟨γ, hγL, hγB⟩ := Finset.not_subset.mp hnot_sub
      refine ⟨fun _ ↦ γ, fun u ↦ hsubW.elim u r ▸ hγL, fun u i ↦ ?_⟩
      rw [hsubW.elim u r, TwoHatStrategy.eval_def]
      have hσ : (fun w : (treeClosure hT r).neighborSet r ↦ γ) = σ₀ :=
        funext fun w ↦ (((treeClosure hT r).ne_of_adj w.2) (hsubW.elim r w.1)).elim
      rw [hσ]
      intro heq
      apply hγB
      fin_cases i
      · exact Finset.mem_insert.mpr (Or.inl heq.symm)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr heq.symm))
    · obtain ⟨v, hvr, _, _, _, _, ⟨e, he_dist⟩, ⟨hT', hdist', hcl'⟩⟩ :=
        exists_max_dist_leaf (by omega : 1 < Fintype.card W) hT r
      let k := T.dist r v
      let Φ : Finset ((treeClosure hT r).neighborSet v → α) :=
        Fintype.piFinset fun u : (treeClosure hT r).neighborSet v ↦ L u.1
      have hΦ_card : Φ.card = ∏ j ∈ Finset.range (k + 1), twoGuessSylvesterSeq j := by
        rw [Fintype.card_piFinset, ← Equiv.prod_comp e]
        have h1 : (∏ i : Fin k, (L (e i).1).card) =
            ∏ i : Fin k, twoGuessSylvesterSeq (i.1 + 1) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [hL (e i).1, he_dist i]
        rw [h1, Fin.prod_univ_eq_prod_range (fun j ↦ twoGuessSylvesterSeq (j + 1)) k,
          Finset.prod_range_succ' twoGuessSylvesterSeq k, twoGuessSylvesterSeq_zero, mul_one]
      let B : Finset α := Φ.biUnion fun σ ↦ {S.guess v σ 0, S.guess v σ 1}
      have hB_le : B.card ≤ 2 * Φ.card := by
        calc B.card
            ≤ ∑ σ ∈ Φ, ({S.guess v σ 0, S.guess v σ 1} : Finset α).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _σ ∈ Φ, 2 :=
              Finset.sum_le_sum fun σ _ ↦ (Finset.card_insert_le _ _).trans (by simp)
          _ = 2 * Φ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hLv : (L v).card = 1 + 2 * Φ.card := by
        rw [hL v, twoGuessSylvesterSeq_succ k, hΦ_card]
      have hnot_sub : ¬ L v ⊆ B := fun hsub ↦ by
        have := Finset.card_le_card hsub
        omega
      obtain ⟨γ, hγL, hγB⟩ := Finset.not_subset.mp hnot_sub
      let W' := {w : W | w ≠ v}
      let r' : W' := ⟨r, hvr.symm⟩
      have hcard_lt : Fintype.card W' < n := by
        rw [← hcard]
        refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          fun hsurj ↦ ?_
        obtain ⟨z, hzv⟩ := hsurj v
        exact z.2 hzv
      let L' : W' → Finset α := fun w ↦ L w.1
      have hL' : ∀ w : W', (L' w).card =
          twoGuessSylvesterSeq ((T.induce W').dist r' w + 1) := by
        intro w
        rw [hdist' w]
        exact hL w.1
      have hadj_cl' (w : W') (x : (treeClosure hT r).neighborSet w.1) (hxv : x.1 ≠ v) :
          (treeClosure hT' r').Adj w ⟨x.1, hxv⟩ := by
        rw [hcl']
        exact SimpleGraph.induce_adj.mpr x.2
      let extNbr (w : W') (τ : (treeClosure hT' r').neighborSet w → α) :
          (treeClosure hT r).neighborSet w.1 → α :=
        fun x ↦ if hxv : x.1 = v then γ else τ ⟨⟨x.1, hxv⟩, hadj_cl' w x hxv⟩
      let S' : TwoHatStrategy (treeClosure hT' r') α :=
        ⟨fun w τ i ↦ S.guess w.1 (extNbr w τ) i⟩
      obtain ⟨c', hc'_mem, hc'_miss⟩ :=
        (adversaryWinsTwoLists_iff.mp (ih (Fintype.card W') hcard_lt hT' r' L' rfl hL')) S'
      let c : W → α := fun u ↦ if huv : u = v then γ else c' ⟨u, huv⟩
      have hc_mem : ∀ u : W, c u ∈ L u := fun u ↦ by
        by_cases huv : u = v
        · subst huv; simp [c, hγL]
        · simpa [c, huv] using hc'_mem ⟨u, huv⟩
      refine ⟨c, hc_mem, fun u i ↦ ?_⟩
      by_cases huv : u = v
      · subst huv
        have hcv : c u = γ := by simp [c]
        rw [hcv, TwoHatStrategy.eval_def]
        have hσ_mem : (fun x : (treeClosure hT r).neighborSet u ↦ c x.1) ∈ Φ :=
          Fintype.mem_piFinset.mpr fun x ↦ hc_mem x.1
        intro heq
        apply hγB
        refine Finset.mem_biUnion.mpr ⟨_, hσ_mem, ?_⟩
        fin_cases i
        · exact Finset.mem_insert.mpr (Or.inl heq.symm)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr heq.symm))
      · let w : W' := ⟨u, huv⟩
        have hcu : c u = c' w := by simp only [c, huv, ↓reduceDIte]; rfl
        have heval : S.eval c u i = S'.eval c' w i := by
          rw [TwoHatStrategy.eval_def, TwoHatStrategy.eval_mk]
        rw [heval, hcu]
        exact hc'_miss w i

/-- On a finite rooted tree `(T, r)`, if each vertex `w` has at least
`twoGuessSylvesterSeq (T.dist r w + 1)` available hat colors, then the adversary wins the
two-guess hat game on `treeClosure hT r`. -/
theorem adversaryWinsTwoLists_treeClosure {W α : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (r : W) (L : W → Finset α)
    (hL : ∀ w : W, twoGuessSylvesterSeq (T.dist r w + 1) ≤ (L w).card) :
    AdversaryWinsTwoLists (treeClosure hT r) L := by
  cases nonempty_fintype W
  have hsub : ∀ w : W,
      ∃ L' : Finset α, L' ⊆ L w ∧ L'.card = twoGuessSylvesterSeq (T.dist r w + 1) :=
    fun w ↦ Finset.exists_subset_card_eq (hL w)
  choose L' hL'_sub hL'_card using hsub
  exact adversaryWinsTwoLists_mono hL'_sub
    (adversaryWinsTwoLists_treeClosure_exact (Fintype.card W) hT r L' rfl hL'_card)

private lemma adversaryWinsLists_treeClosure_exact {α : Type*} :
    ∀ (n : ℕ) {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) (r : W)
      (L : W → Finset α),
      Fintype.card W = n →
      (∀ w : W, (L w).card = sylvesterSeq (T.dist r w + 1)) →
      AdversaryWinsLists (treeClosure hT r) L := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ T hT r L hcard hL
    rw [adversaryWinsLists_iff]
    intro S
    by_cases hn1 : n ≤ 1
    · have hsubW : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hn1)
      let σ₀ : (treeClosure hT r).neighborSet r → α :=
        fun u ↦ (((treeClosure hT r).ne_of_adj u.2) (hsubW.elim r u.1)).elim
      let B : Finset α := {S.guess r σ₀}
      have hB_card : B.card = 1 := Finset.card_singleton _
      have hLr : (L r).card = 2 := by
        rw [hL r, SimpleGraph.dist_self, zero_add, sylvesterSeq_one]
      have hnot_sub : ¬ L r ⊆ B := fun hsub ↦ by
        have := Finset.card_le_card hsub
        omega
      obtain ⟨γ, hγL, hγB⟩ := Finset.not_subset.mp hnot_sub
      refine ⟨fun _ ↦ γ, fun u ↦ hsubW.elim u r ▸ hγL, fun u ↦ ?_⟩
      rw [hsubW.elim u r, SimpleGraph.HatStrategy.eval_def]
      have hσ : (fun w : (treeClosure hT r).neighborSet r ↦ γ) = σ₀ :=
        funext fun w ↦ (((treeClosure hT r).ne_of_adj w.2) (hsubW.elim r w.1)).elim
      rw [hσ]
      exact fun heq ↦ hγB (Finset.mem_singleton.mpr heq.symm)
    · obtain ⟨v, hvr, _, _, _, _, ⟨e, he_dist⟩, ⟨hT', hdist', hcl'⟩⟩ :=
        exists_max_dist_leaf (by omega : 1 < Fintype.card W) hT r
      let k := T.dist r v
      let Φ : Finset ((treeClosure hT r).neighborSet v → α) :=
        Fintype.piFinset fun u : (treeClosure hT r).neighborSet v ↦ L u.1
      have hΦ_card : Φ.card = ∏ j ∈ Finset.range (k + 1), sylvesterSeq j := by
        rw [Fintype.card_piFinset, ← Equiv.prod_comp e]
        have h1 : (∏ i : Fin k, (L (e i).1).card) =
            ∏ i : Fin k, sylvesterSeq (i.1 + 1) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [hL (e i).1, he_dist i]
        rw [h1, Fin.prod_univ_eq_prod_range (fun j ↦ sylvesterSeq (j + 1)) k,
          Finset.prod_range_succ' sylvesterSeq k, sylvesterSeq_zero, mul_one]
      let B : Finset α := Φ.image fun σ ↦ S.guess v σ
      have hB_le : B.card ≤ Φ.card := Finset.card_image_le
      have hLv : (L v).card = 1 + Φ.card := by
        rw [hL v, sylvesterSeq_succ k, hΦ_card]
      have hnot_sub : ¬ L v ⊆ B := fun hsub ↦ by
        have := Finset.card_le_card hsub
        omega
      obtain ⟨γ, hγL, hγB⟩ := Finset.not_subset.mp hnot_sub
      let W' := {w : W | w ≠ v}
      let r' : W' := ⟨r, hvr.symm⟩
      have hcard_lt : Fintype.card W' < n := by
        rw [← hcard]
        refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          fun hsurj ↦ ?_
        obtain ⟨z, hzv⟩ := hsurj v
        exact z.2 hzv
      let L' : W' → Finset α := fun w ↦ L w.1
      have hL' : ∀ w : W', (L' w).card = sylvesterSeq ((T.induce W').dist r' w + 1) := by
        intro w
        rw [hdist' w]
        exact hL w.1
      have hadj_cl' (w : W') (x : (treeClosure hT r).neighborSet w.1) (hxv : x.1 ≠ v) :
          (treeClosure hT' r').Adj w ⟨x.1, hxv⟩ := by
        rw [hcl']
        exact SimpleGraph.induce_adj.mpr x.2
      let extNbr (w : W') (τ : (treeClosure hT' r').neighborSet w → α) :
          (treeClosure hT r).neighborSet w.1 → α :=
        fun x ↦ if hxv : x.1 = v then γ else τ ⟨⟨x.1, hxv⟩, hadj_cl' w x hxv⟩
      let S' : (treeClosure hT' r').HatStrategy α :=
        ⟨fun w τ ↦ S.guess w.1 (extNbr w τ)⟩
      obtain ⟨c', hc'_mem, hc'_miss⟩ :=
        (adversaryWinsLists_iff.mp (ih (Fintype.card W') hcard_lt hT' r' L' rfl hL')) S'
      let c : W → α := fun u ↦ if huv : u = v then γ else c' ⟨u, huv⟩
      have hc_mem : ∀ u : W, c u ∈ L u := fun u ↦ by
        by_cases huv : u = v
        · subst huv; simp [c, hγL]
        · simpa [c, huv] using hc'_mem ⟨u, huv⟩
      refine ⟨c, hc_mem, fun u ↦ ?_⟩
      by_cases huv : u = v
      · subst huv
        have hcv : c u = γ := by simp [c]
        rw [hcv, SimpleGraph.HatStrategy.eval_def]
        have hσ_mem : (fun x : (treeClosure hT r).neighborSet u ↦ c x.1) ∈ Φ :=
          Fintype.mem_piFinset.mpr fun x ↦ hc_mem x.1
        exact fun heq ↦ hγB (Finset.mem_image.mpr ⟨_, hσ_mem, heq⟩)
      · let w : W' := ⟨u, huv⟩
        have hcu : c u = c' w := by simp only [c, huv, ↓reduceDIte]; rfl
        have heval : S.eval c u = S'.eval c' w := by
          rw [SimpleGraph.HatStrategy.eval_def, SimpleGraph.HatStrategy.eval_mk]
        rw [heval, hcu]
        exact hc'_miss w

/-- He–Li rooted-tree closure bound: on a finite rooted tree `(T, r)`, if each vertex `w` has at
least `sylvesterSeq (T.dist r w + 1)` available hat colors, then the adversary wins the
single-guess hat game on `treeClosure hT r`. -/
theorem adversaryWinsLists_treeClosure {W α : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (r : W) (L : W → Finset α)
    (hL : ∀ w : W, sylvesterSeq (T.dist r w + 1) ≤ (L w).card) :
    AdversaryWinsLists (treeClosure hT r) L := by
  cases nonempty_fintype W
  have hsub : ∀ w : W,
      ∃ L' : Finset α, L' ⊆ L w ∧ L'.card = sylvesterSeq (T.dist r w + 1) :=
    fun w ↦ Finset.exists_subset_card_eq (hL w)
  choose L' hL'_sub hL'_card using hsub
  exact adversaryWinsLists_mono hL'_sub
    (adversaryWinsLists_treeClosure_exact (Fintype.card W) hT r L' rfl hL'_card)

/-! ### 2. Treedepth Bounds for Two-Guess and Single-Guess Hat Guessing Numbers -/

/-- Any graph `G` satisfying `HasTreedepthLe G d` has two-guess hat guessing number strictly less
than `twoGuessSylvesterSeq d`. -/
theorem twoHatGuessingNumber_lt_twoGuessSylvesterSeq_of_hasTreedepthLe {V : Type*}
    {G : SimpleGraph V} {d : ℕ} (hd : HasTreedepthLe G d) :
    twoHatGuessingNumber G < twoGuessSylvesterSeq d := by
  rcases d with _ | k
  · rw [hasTreedepthLe_zero_iff] at hd
    rw [@twoHatGuessingNumber_of_isEmpty V G hd, twoGuessSylvesterSeq_zero]
    exact Nat.zero_lt_one
  · rw [hasTreedepthLe_succ_iff] at hd
    obtain ⟨n, T, hT, r, hht, hsub⟩ := hd
    refine (twoHatGuessingNumber_le_of_isContained hsub).trans_lt ?_
    let q := twoGuessSylvesterSeq (k + 1)
    refine (twoHatGuessingNumber_lt_iff_forall_strategy (twoGuessSylvesterSeq_pos (k + 1))).mpr
      fun S ↦ ?_
    have hwin : AdversaryWinsTwoLists (treeClosure hT r)
        (fun _ : Fin n ↦ (Finset.univ : Finset (Fin q))) := by
      refine adversaryWinsTwoLists_treeClosure hT r _ fun w ↦ ?_
      rw [Finset.card_univ, Fintype.card_fin]
      exact strictMono_twoGuessSylvesterSeq.monotone
        (Nat.add_le_add_right (rootedTreeHeight_le_iff.mp hht w) 1)
    obtain ⟨φ, _, hφ⟩ := adversaryWinsTwoLists_iff.mp hwin S
    exact ⟨φ, hφ⟩

/-- Every finite graph `G` satisfies
$\mathrm{HG}_2(G) < a_{\mathrm{treedepth}(G)}$. -/
theorem twoHatGuessingNumber_lt_twoGuessSylvesterSeq {V : Type*} [Finite V] (G : SimpleGraph V) :
    twoHatGuessingNumber G < twoGuessSylvesterSeq (treedepth G) :=
  twoHatGuessingNumber_lt_twoGuessSylvesterSeq_of_hasTreedepthLe (hasTreedepthLe_treedepth G)

/-- If a finite graph `G` has `treedepth G ≤ d`, then
`twoHatGuessingNumber G < twoGuessSylvesterSeq d`. -/
theorem twoHatGuessingNumber_lt_twoGuessSylvesterSeq_of_treedepth_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {d : ℕ} (hd : treedepth G ≤ d) :
    twoHatGuessingNumber G < twoGuessSylvesterSeq d :=
  twoHatGuessingNumber_lt_twoGuessSylvesterSeq_of_hasTreedepthLe (treedepth_le_iff.mp hd)

/-- If a finite graph `G` has `treedepth G = d`, then
`twoHatGuessingNumber G < twoGuessSylvesterSeq d`. -/
theorem twoHatGuessingNumber_lt_twoGuessSylvesterSeq_of_treedepth_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} {d : ℕ} (hd : treedepth G = d) :
    twoHatGuessingNumber G < twoGuessSylvesterSeq d :=
  hd ▸ twoHatGuessingNumber_lt_twoGuessSylvesterSeq G

/-- He–Li bound: any finite graph `G` satisfying `HasTreedepthLe G d` has hat guessing number
strictly less than `sylvesterSeq d`. -/
theorem hatGuessingNumber_lt_sylvesterSeq_of_hasTreedepthLe {V : Type*} [Finite V]
    {G : SimpleGraph V} {d : ℕ} (hd : HasTreedepthLe G d) :
    G.hatGuessingNumber < sylvesterSeq d := by
  rcases d with _ | k
  · rw [hasTreedepthLe_zero_iff] at hd
    rw [@SimpleGraph.hatGuessingNumber_of_isEmpty V G hd, sylvesterSeq_zero]
    exact Nat.zero_lt_one
  · rw [hasTreedepthLe_succ_iff] at hd
    obtain ⟨n, T, hT, r, hht, hsub⟩ := hd
    have _ : Finite (Fin n) := inferInstance
    refine (hatGuessingNumber_le_of_isContained hsub).trans_lt ?_
    let q := sylvesterSeq (k + 1)
    refine (hatGuessingNumber_lt_iff_forall_strategy (sylvesterSeq_pos (k + 1))).mpr fun S ↦ ?_
    have hwin : AdversaryWinsLists (treeClosure hT r)
        (fun _ : Fin n ↦ (Finset.univ : Finset (Fin q))) := by
      refine adversaryWinsLists_treeClosure hT r _ fun w ↦ ?_
      rw [Finset.card_univ, Fintype.card_fin]
      exact strictMono_sylvesterSeq.monotone
        (Nat.add_le_add_right (rootedTreeHeight_le_iff.mp hht w) 1)
    obtain ⟨φ, _, hφ⟩ := adversaryWinsLists_iff.mp hwin S
    exact ⟨φ, hφ⟩

/-- He–Li single-guess treedepth bound: every finite graph `G` satisfies
$\mathrm{HG}(G) < s_{\mathrm{treedepth}(G)}$. -/
theorem hatGuessingNumber_lt_sylvesterSeq {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.hatGuessingNumber < sylvesterSeq (treedepth G) :=
  hatGuessingNumber_lt_sylvesterSeq_of_hasTreedepthLe (hasTreedepthLe_treedepth G)

/-- If a finite graph `G` has `treedepth G ≤ d`, then `G.hatGuessingNumber < sylvesterSeq d`. -/
theorem hatGuessingNumber_lt_sylvesterSeq_of_treedepth_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {d : ℕ} (hd : treedepth G ≤ d) :
    G.hatGuessingNumber < sylvesterSeq d :=
  hatGuessingNumber_lt_sylvesterSeq_of_hasTreedepthLe (treedepth_le_iff.mp hd)

/-- If a finite graph `G` has `treedepth G = d`, then `G.hatGuessingNumber < sylvesterSeq d`. -/
theorem hatGuessingNumber_lt_sylvesterSeq_of_treedepth_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} {d : ℕ} (hd : treedepth G = d) :
    G.hatGuessingNumber < sylvesterSeq d :=
  hd ▸ hatGuessingNumber_lt_sylvesterSeq G

/-! ### 3. Block Circumference Reduction and Bounded-Circumference Hat Guessing Bounds -/

/-- For any finite graph `G` and any natural number `c` (including `c = 0, 1, 2`),
`G.circumference ≤ c` holds if and only if every cycle in `G` has length at most `c`. -/
theorem circumference_le_iff_forall_isCycle {V : Type*} [Finite V] {G : SimpleGraph V} {c : ℕ} :
    G.circumference ≤ c ↔ ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → p.length ≤ c := by
  rw [SimpleGraph.circumference_le_iff]
  refine ⟨fun h _ p hp ↦ h p.length (SimpleGraph.hasCycleOfLength_iff.mpr ⟨_, p, hp, rfl⟩),
    fun h m hm ↦ ?_⟩
  obtain ⟨u, p, hp, rfl⟩ := SimpleGraph.hasCycleOfLength_iff.mp hm
  exact h p hp

/-- Monotonicity of `SimpleGraph.circumference` along subgraph copies between finite graphs. -/
theorem circumference_le_of_copy {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : H.Copy G) : H.circumference ≤ G.circumference := by
  rw [circumference_le_iff_forall_isCycle]
  intro w p hp
  have hlen : (p.map f.toHom).length = p.length := p.length_map f.toHom
  rw [← hlen]
  exact (circumference_le_iff_forall_isCycle.mp le_rfl) (p.map f.toHom) (hp.map f.injective)

private lemma exists_isBlock_superset_isCycle {V : Type*} [Finite V] {G : SimpleGraph V}
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    ∃ B : Set V, G.IsBlock B ∧ ∀ v ∈ p.support, v ∈ B := by
  have h2_sub : p.toSubgraph.coe.IsVertexConnected 2 := hp.isVertexConnected_two_toSubgraph
  have h2_ind : (G.induce p.toSubgraph.verts).IsVertexConnected 2 := by
    rw [SimpleGraph.isVertexConnected_iff] at h2_sub ⊢
    refine ⟨h2_sub.1, fun _ hs ↦ (h2_sub.2 hs).mono ?_⟩
    intro a b hab
    exact SimpleGraph.induce_adj.mpr (p.toSubgraph.adj_sub (SimpleGraph.induce_adj.mp hab))
  have h2_iff := SimpleGraph.isVertexConnected_two_iff.mp h2_ind
  obtain ⟨B, hB, hsub⟩ := SimpleGraph.exists_isBlock_superset h2_iff.2.1 h2_iff.2.2
  exact ⟨B, hB, fun v hv ↦ hsub (p.mem_verts_toSubgraph.mpr hv)⟩

/-- On a finite graph `G`, `G.circumference ≤ c` holds if and only if every block `B` of `G`
satisfies `(G.induce B).circumference ≤ c`. -/
theorem circumference_le_iff_forall_isBlock {V : Type*} [Finite V] {G : SimpleGraph V} {c : ℕ} :
    G.circumference ≤ c ↔ ∀ B : Set V, G.IsBlock B → (G.induce B).circumference ≤ c := by
  refine ⟨fun hc B _ ↦ (circumference_le_of_copy (SimpleGraph.Copy.induce G B)).trans hc,
    fun hB ↦ circumference_le_iff_forall_isCycle.mpr fun u p hp ↦ ?_⟩
  obtain ⟨B, hB_blk, hsupp⟩ := exists_isBlock_superset_isCycle hp
  let pB := p.induce B hsupp
  have hmap : pB.map (SimpleGraph.Embedding.induce B).toHom = p :=
    SimpleGraph.Walk.map_induce p hsupp
  have hpB : pB.IsCycle := SimpleGraph.Walk.IsCycle.of_map (hmap.symm ▸ hp)
  have hlen : pB.length = p.length := by
    have := congrArg SimpleGraph.Walk.length hmap
    rwa [SimpleGraph.Walk.length_map] at this
  rw [← hlen]
  exact (circumference_le_iff_forall_isCycle.mp (hB B hB_blk)) pB hpB

/-- For `2 ≤ c` and `G.circumference ≤ c`, every block `B` of a finite graph `G` has induced
treedepth at most `c ^ 2 / 2`. -/
theorem treedepth_induce_le_of_isBlock_of_circumference_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {c : ℕ} (hc2 : 2 ≤ c) (hc : G.circumference ≤ c) {B : Set V}
    (hB : G.IsBlock B) :
    treedepth (G.induce B) ≤ c ^ 2 / 2 := by
  by_cases hcard2 : Nat.card B ≤ 2
  · have h4 : 4 ≤ c ^ 2 := by nlinarith
    exact (treedepth_le_natCard (G.induce B)).trans (by omega)
  · have h3_nat : 3 ≤ Nat.card B := by omega
    have h3_encard : 3 ≤ B.encard := by
      rw [← ENat.card_coe_set_eq, ENat.card_eq_coe_natCard]
      exact_mod_cast h3_nat
    have h2conn : (G.induce B).IsVertexConnected 2 := hB.isVertexConnected_two h3_encard
    have hcircB : (G.induce B).circumference ≤ c :=
      (circumference_le_of_copy (SimpleGraph.Copy.induce G B)).trans hc
    exact (treedepth_le_circumference_sq_div_two h2conn).trans
      (Nat.div_le_div_right (Nat.pow_le_pow_left hcircB 2))

/-- For `2 ≤ c`, every finite graph `G` with `G.circumference ≤ c` satisfies
`G.hatGuessingNumber < twoGuessSylvesterSeq (c ^ 2 / 2)`. -/
theorem hatGuessingNumber_lt_twoGuessSylvesterSeq_of_circumference_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {c : ℕ} (hc2 : 2 ≤ c) (hc : G.circumference ≤ c) :
    G.hatGuessingNumber < twoGuessSylvesterSeq (c ^ 2 / 2) := by
  let q := twoGuessSylvesterSeq (c ^ 2 / 2)
  have hq_pos : 0 < q := twoGuessSylvesterSeq_pos (c ^ 2 / 2)
  have hle : G.hatGuessingNumber ≤ q - 1 := by
    refine hatGuessingNumber_le_of_forall_isBlock fun B hB ↦ ?_
    have hlt : twoHatGuessingNumber (G.induce B) < q :=
      twoHatGuessingNumber_lt_twoGuessSylvesterSeq_of_treedepth_le
        (treedepth_induce_le_of_isBlock_of_circumference_le hc2 hc hB)
    omega
  omega

/-- Golomb-constant strengthening: for `2 ≤ c`, every finite graph `G` with
`G.circumference ≤ c` satisfies
$\mathrm{HG}(G) < \theta^{2^{\lfloor c^2 / 2 \rfloor - 1}} + \frac{1}{2}$. -/
theorem hatGuessingNumber_lt_golombTheta_of_circumference_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {c : ℕ} (hc2 : 2 ≤ c) (hc : G.circumference ≤ c) :
    (G.hatGuessingNumber : ℝ) < golombTheta ^ (2 ^ (c ^ 2 / 2 - 1)) + 1 / 2 := by
  have hlt_nat := hatGuessingNumber_lt_twoGuessSylvesterSeq_of_circumference_le hc2 hc
  have hlt_real : (G.hatGuessingNumber : ℝ) < (twoGuessSylvesterSeq (c ^ 2 / 2) : ℝ) := by
    exact_mod_cast hlt_nat
  have hd1 : 1 ≤ c ^ 2 / 2 := by
    have : 4 ≤ c ^ 2 := by nlinarith
    omega
  exact hlt_real.trans_le (twoGuessSylvesterSeq_le_golombTheta hd1)

/-- Floor identity $\lfloor \frac{1}{2} c^2 \rfloor = c^2 / 2$ for every natural number `c`. -/
theorem floor_half_sq_eq_div (c : ℕ) :
    ⌊(1 / 2 : ℝ) * (c : ℝ) ^ 2⌋ = (c ^ 2 / 2 : ℕ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have hle : 2 * (c ^ 2 / 2) ≤ c ^ 2 := by omega
  have hlt : c ^ 2 < 2 * (c ^ 2 / 2) + 2 := by omega
  have hle_r : (2 : ℝ) * ((c ^ 2 / 2 : ℕ) : ℝ) ≤ (c : ℝ) ^ 2 := by exact_mod_cast hle
  have hlt_r : (c : ℝ) ^ 2 < (2 : ℝ) * ((c ^ 2 / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hlt
  constructor <;> linarith

/-- Natural-power bounded-circumference hat guessing bound: for `2 ≤ c`, every finite graph `G`
with `G.circumference ≤ c` satisfies
$\mathrm{HG}(G) < (64/25)^{2^{\lfloor c^2 / 2 \rfloor - 1}} + \frac{1}{2}$. -/
theorem hatGuessingNumber_lt_of_circumference_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {c : ℕ} (hc2 : 2 ≤ c) (hc : G.circumference ≤ c) :
    (G.hatGuessingNumber : ℝ) < (64 / 25 : ℝ) ^ (2 ^ (c ^ 2 / 2 - 1)) + 1 / 2 := by
  have hlt_nat := hatGuessingNumber_lt_twoGuessSylvesterSeq_of_circumference_le hc2 hc
  have hlt_real : (G.hatGuessingNumber : ℝ) < (twoGuessSylvesterSeq (c ^ 2 / 2) : ℝ) := by
    exact_mod_cast hlt_nat
  have hd1 : 1 ≤ c ^ 2 / 2 := by
    have : 4 ≤ c ^ 2 := by nlinarith
    omega
  exact hlt_real.trans (twoGuessSylvesterSeq_lt_sixty_four_div_twenty_five hd1)

/-- Universal Golomb-constant bounded-circumference hat guessing bound for all `c : ℕ`: if a
finite graph `G` contains no cycle of length strictly greater than `c`, then
$\mathrm{HG}(G) < \theta^{2^{\lfloor \frac{1}{2} c^2 \rfloor - 1}} + \frac{1}{2}$. -/
theorem hatGuessingNumber_lt_golombTheta_of_forall_isCycle_length_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {c : ℕ}
    (hc : ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → p.length ≤ c) :
    (G.hatGuessingNumber : ℝ) <
      golombTheta ^ ((2 : ℝ) ^ ((⌊(1 / 2 : ℝ) * (c : ℝ) ^ 2⌋ : ℝ) - 1)) + 1 / 2 := by
  by_cases hc2 : 2 ≤ c
  · have hcirc : G.circumference ≤ c := circumference_le_iff_forall_isCycle.mpr hc
    have hlt := hatGuessingNumber_lt_golombTheta_of_circumference_le hc2 hcirc
    have hd1 : 1 ≤ c ^ 2 / 2 := by
      have : 4 ≤ c ^ 2 := by nlinarith
      omega
    rw [floor_half_sq_eq_div c, Int.cast_natCast]
    have hsub : ((c ^ 2 / 2 : ℕ) : ℝ) - 1 = ((c ^ 2 / 2 - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd1, Nat.cast_one]
    have hexp2 : (2 : ℝ) ^ (((c ^ 2 / 2 - 1 : ℕ) : ℝ)) = ((2 ^ (c ^ 2 / 2 - 1) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    rw [hsub, hexp2, Real.rpow_natCast]
    exact hlt
  · have hacyc : G.IsAcyclic := by
      intro u p hp
      have h3 := hp.three_le_length
      have hle := hc p hp
      omega
    have hle2 : (G.hatGuessingNumber : ℝ) ≤ 2 := by
      exact_mod_cast hatGuessingNumber_le_two_of_isAcyclic hacyc
    have hc01 : c ^ 2 / 2 = 0 := by
      rcases c with _ | _ | _ <;> omega
    rw [floor_half_sq_eq_div c, hc01]
    simp only [CharP.cast_eq_zero, Int.cast_zero, zero_sub]
    have h2inv : (2 : ℝ) ^ (-1 : ℝ) = (2 : ℝ)⁻¹ := Real.rpow_neg_one 2
    have hlow : (3 / 2 : ℝ) < golombTheta ^ ((2 : ℝ)⁻¹) := by
      have hsq : (3 / 2 : ℝ) ^ (2 : ℕ) < golombTheta := by
        linarith [golombTheta_bounds.1]
      have h1 := Real.rpow_lt_rpow (by positivity) hsq (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)
      rwa [← Real.rpow_natCast (3 / 2 : ℝ) 2,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 / 2),
        show ((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one] at h1
    rw [h2inv]
    linarith

/-- Bounded-circumference hat guessing bound for all `c : ℕ`: if a finite graph `G` contains no
cycle of length strictly greater than `c`, then
$\mathrm{HG}(G) < (64/25)^{2^{\lfloor \frac{1}{2} c^2 \rfloor - 1}} + \frac{1}{2}$. -/
theorem hatGuessingNumber_lt_of_forall_isCycle_length_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {c : ℕ}
    (hc : ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → p.length ≤ c) :
    (G.hatGuessingNumber : ℝ) <
      (64 / 25 : ℝ) ^ ((2 : ℝ) ^ ((⌊(1 / 2 : ℝ) * (c : ℝ) ^ 2⌋ : ℝ) - 1)) + 1 / 2 := by
  have hlt := hatGuessingNumber_lt_golombTheta_of_forall_isCycle_length_le hc
  have htheta_nn : 0 ≤ golombTheta := by linarith [golombTheta_bounds.1]
  have hexp_pos : 0 < (2 : ℝ) ^ ((⌊(1 / 2 : ℝ) * (c : ℝ) ^ 2⌋ : ℝ) - 1) := by positivity
  have hmono : golombTheta ^ ((2 : ℝ) ^ ((⌊(1 / 2 : ℝ) * (c : ℝ) ^ 2⌋ : ℝ) - 1)) <
      (64 / 25 : ℝ) ^ ((2 : ℝ) ^ ((⌊(1 / 2 : ℝ) * (c : ℝ) ^ 2⌋ : ℝ) - 1)) :=
    Real.rpow_lt_rpow htheta_nn golombTheta_lt_sixty_four_div_twenty_five hexp_pos
  linarith

/-- Existential bounded-circumference hat guessing theorem across a fixed universe `u`: for every
`c : ℕ`, there exists `N' : ℕ` such that every finite graph `G` with no cycle of length greater
than `c` satisfies `G.hatGuessingNumber ≤ N'`. -/
theorem exists_hatGuessingNumber_le_of_forall_isCycle_length_le.{u} (c : ℕ) :
    ∃ N' : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      (∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → p.length ≤ c) →
      G.hatGuessingNumber ≤ N' := by
  refine ⟨max 2 (twoGuessSylvesterSeq (c ^ 2 / 2)), fun {V} _ G hc ↦ ?_⟩
  by_cases hc2 : 2 ≤ c
  · have hlt := hatGuessingNumber_lt_twoGuessSylvesterSeq_of_circumference_le hc2
      (circumference_le_iff_forall_isCycle.mpr hc)
    exact hlt.le.trans (le_max_right _ _)
  · have hacyc : G.IsAcyclic := by
      intro u p hp
      have h3 := hp.three_le_length
      have hle := hc p hp
      omega
    exact (hatGuessingNumber_le_two_of_isAcyclic hacyc).trans (le_max_left _ _)

/-! ### 4. Guaranteed Cycle Subgraphs and Joint Intended-Domain Witnesses -/

/-- In any indexed family of finite graphs with unbounded hat guessing number, for every `c : ℕ`
there exist a member `G i` and a cycle `p` in `G i` of length at least `c`. -/
theorem exists_isCycle_length_ge_of_unbounded_hatGuessingNumber {ι : Type*}
    {V : ι → Type*} [∀ i, Finite (V i)] (G : ∀ i : ι, SimpleGraph (V i))
    (hunb : ∀ M : ℕ, ∃ i : ι, M < (G i).hatGuessingNumber) (c : ℕ) :
    ∃ (i : ι) (u : V i) (p : (G i).Walk u u), p.IsCycle ∧ c ≤ p.length := by
  obtain ⟨N', hN'⟩ := exists_hatGuessingNumber_le_of_forall_isCycle_length_le c
  obtain ⟨i, hi⟩ := hunb N'
  by_contra hno
  push Not at hno
  have hle : (G i).hatGuessingNumber ≤ N' :=
    hN' (G i) fun u p hp ↦ Nat.le_of_lt_succ (by have := hno i u p hp; omega)
  omega

/-- Subgraph-containment formulation of guaranteed long cycles: in any indexed family of finite
graphs with unbounded hat guessing number, for every `c : ℕ` there exist `i : ι` and `m ≥ max 3 c`
such that `SimpleGraph.cycleGraph m ⊑ G i`. -/
theorem exists_cycleGraph_isContained_of_unbounded_hatGuessingNumber {ι : Type*}
    {V : ι → Type*} [∀ i, Finite (V i)] (G : ∀ i : ι, SimpleGraph (V i))
    (hunb : ∀ M : ℕ, ∃ i : ι, M < (G i).hatGuessingNumber) (c : ℕ) :
    ∃ (i : ι) (m : ℕ), 3 ≤ m ∧ c ≤ m ∧ SimpleGraph.cycleGraph m ⊑ G i := by
  obtain ⟨i, u, p, hp, hlen⟩ := exists_isCycle_length_ge_of_unbounded_hatGuessingNumber G hunb c
  exact ⟨i, p.length, hp.three_le_length, hlen,
    (SimpleGraph.cycleGraph_isContained_iff hp.three_le_length).mpr ⟨u, p, hp, rfl⟩⟩

/-- Concrete non-vacuity witness for guaranteed cycle subgraphs: the complete-graph family
`(⊤ : SimpleGraph (Fin n))` has unbounded hat guessing number and contains cycles of length at
least `c` for every `c : ℕ`. -/
theorem completeGraph_family_guaranteed_cycle_witness (c : ℕ) :
    (∀ M : ℕ, ∃ n : ℕ, M < (⊤ : SimpleGraph (Fin n)).hatGuessingNumber) ∧
    ∃ (n m : ℕ), 3 ≤ m ∧ c ≤ m ∧ SimpleGraph.cycleGraph m ⊑ (⊤ : SimpleGraph (Fin n)) := by
  have hunb : ∀ M : ℕ, ∃ n : ℕ, M < (⊤ : SimpleGraph (Fin n)).hatGuessingNumber := fun M ↦
    ⟨M + 1, by rw [hatGuessingNumber_completeGraph]; omega⟩
  exact ⟨hunb, exists_cycleGraph_isContained_of_unbounded_hatGuessingNumber
    (fun n : ℕ ↦ (⊤ : SimpleGraph (Fin n))) hunb c⟩

/-- Concrete non-degenerate `2`-vertex-connected witness on $K_{2,3}$
(`completeBipartiteGraph (Fin 2) (Fin 3)`): it is connected, `2`-vertex-connected, has
circumference `4` and treedepth at most `8`, satisfies
`twoHatGuessingNumber < twoGuessSylvesterSeq 8`, and satisfies
$\mathrm{HG}(K_{2,3}) < (64/25)^{2^7} + \frac{1}{2}$. -/
theorem completeBipartiteGraph_k23_boundedCircumference_witness :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Connected ∧
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsVertexConnected 2 ∧
    (completeBipartiteGraph (Fin 2) (Fin 3)).circumference = 4 ∧
    treedepth (completeBipartiteGraph (Fin 2) (Fin 3)) ≤ 8 ∧
    twoHatGuessingNumber (completeBipartiteGraph (Fin 2) (Fin 3)) < twoGuessSylvesterSeq 8 ∧
    ((completeBipartiteGraph (Fin 2) (Fin 3)).hatGuessingNumber : ℝ) <
      (64 / 25 : ℝ) ^ (2 ^ 7) + 1 / 2 :=
  ⟨isVertexConnected_two_k23.connected (by decide),
   isVertexConnected_two_k23,
   circumference_k23,
   treedepth_k23_le_eight,
   twoHatGuessingNumber_lt_twoGuessSylvesterSeq_of_treedepth_le treedepth_k23_le_eight,
   hatGuessingNumber_lt_of_circumference_le (c := 4) (by decide) circumference_k23.le⟩

/-- The two-triangle cactus `SimpleGraph.twoTriangleCactus` on `Fin 3 ⊕ Fin 2` has circumference
equal to `3`. -/
theorem circumference_twoTriangleCactus :
    SimpleGraph.twoTriangleCactus.circumference = 3 := by
  apply le_antisymm
  · rw [circumference_le_iff_forall_isBlock]
    intro B hB
    obtain ⟨e⟩ := SimpleGraph.isUniformCactus_twoTriangleCactus.2.2 B hB
    rw [e.circumference_eq]
    exact (SimpleGraph.circumference_le_natCard (SimpleGraph.cycleGraph 3)).trans (by simp)
  · have hcont : SimpleGraph.cycleGraph 3 ⊑ SimpleGraph.twoTriangleCactus := by
      rw [SimpleGraph.twoTriangleCactus_def]
      exact ⟨(SimpleGraph.attachGraphInlEmb (SimpleGraph.cycleGraph 3) 0 Set.univ
        (SimpleGraph.pathGraph 2)).toCopy⟩
    obtain ⟨u, p, hp, hlen⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide)).mp hcont
    exact SimpleGraph.HasCycleOfLength.le_circumference ⟨u, p, hp, hlen⟩

/-- Concrete non-degenerate multi-block witness on `SimpleGraph.twoTriangleCactus`: it is
connected, has cut-vertex `Sum.inl 0` (hence is not `2`-vertex-connected), has `2` blocks and odd
circumference `3`, and satisfies
$\mathrm{HG}(\mathrm{twoTriangleCactus}) < (64/25)^{2^3} + \frac{1}{2}$. -/
theorem twoTriangleCactus_boundedCircumference_witness :
    SimpleGraph.twoTriangleCactus.Connected ∧
    SimpleGraph.twoTriangleCactus.IsCutVertex (Sum.inl 0) ∧
    ¬ SimpleGraph.twoTriangleCactus.IsVertexConnected 2 ∧
    SimpleGraph.twoTriangleCactus.blockCount = 2 ∧
    SimpleGraph.twoTriangleCactus.circumference = 3 ∧
    SimpleGraph.twoTriangleCactus.hatGuessingNumber < twoGuessSylvesterSeq 4 ∧
    (SimpleGraph.twoTriangleCactus.hatGuessingNumber : ℝ) <
      (64 / 25 : ℝ) ^ (2 ^ 3) + 1 / 2 :=
  ⟨twoTriangleCactus_witness.1,
   twoTriangleCactus_witness.2.1,
   twoTriangleCactus_witness.2.2.1,
   twoTriangleCactus_witness.2.2.2.1,
   circumference_twoTriangleCactus,
   hatGuessingNumber_lt_twoGuessSylvesterSeq_of_circumference_le (c := 3) (by decide)
     circumference_twoTriangleCactus.le,
   hatGuessingNumber_lt_of_circumference_le (c := 3) (by decide)
     circumference_twoTriangleCactus.le⟩

end Papers.arxiv_2109_13422
