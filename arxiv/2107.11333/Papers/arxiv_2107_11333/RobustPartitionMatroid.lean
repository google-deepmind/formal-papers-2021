module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Robust Adaptive Submodular
   Maximization", arXiv:2107.11333 (v4), https://arxiv.org/abs/2107.11333. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11333.Adversarial
public import PaperLib.Optimization.AdaptiveSubmodular.CardinalityGreedy
public import PaperLib.Optimization.AdaptiveSubmodular.Truncation
public import PaperLib.Optimization.AdaptiveSubmodular.Partition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Robust Adaptive Submodular Maximization under Partition Matroid Constraints

This module formalizes Section 5.2 of Shaojie Tang, "Robust Adaptive Submodular Maximization"
(`arXiv:2107.11333v4`), together with the parameterized blockwise worst-case greedy analysis
reused in Section 5.3.2 and two counterexamples documenting the section's errata:

* **Partition matroid family (`partitionMatroidFamily`)**: finite block-capacity independence
  system `{S | S ⊆ ⋃ z, part z ∧ ∀ z, (S ∩ part z).card ≤ cap z}`, covering specialization
  `partitionMatroidFamily_eq_of_cover`, and `1`-boundedness bridge to `Matroid.partitionMatroid`
  (`isKIndepFamily_partitionMatroidFamily`).
* **Parameterized blockwise worst-case greedy (`wcBlockGreedyDet`)**: sequential meta-round
  worst-case greedy policy on disjoint blocks `part` with per-block round budgets `rounds`,
  together with feasibility bounds and the general blockwise worst-case charging bound
  `worstCaseOpt_le_one_add_inv_mul_wcBlockGreedyDet`.
* **Section 5.2 policies (`avgPartMatroidGreedyDet`, `wcPartMatroidGreedyDet`,
  `hybridPartMatroidDet`, `hybridPartMatroidPolicy`)**: Algorithms 6, 7, and 8 (`π^{ma}`,
  `π^{mw}`, and `π^m = π^{mw} @ π^{ma}`) and unconditional feasibility
  `isFeasiblePolicy_hybridPartMatroidPolicy`.
* **Lemmas 1–2, Theorem 5, and `1/3` asymptotics**: `partitionGamma`, Lemma 1
  (`worstCaseOpt_le_hybridPartMatroidPolicy`), Lemma 2
  (`avgCaseOpt_le_three_mul_hybridPartMatroidPolicy`), division-free and ratio forms of Theorem 5
  (including covering specializations), and the quantitative `1/3` limit as `min_z cap z → ∞`.
* **Errata counterexamples (`counterexample_noncovering_partitionMatroid`,
  `counterexample_lemma_one_unit_capacity`)**: genuine `Fin 2`/`Bool` instances showing that
  (a) omitting `S ⊆ ⋃ z, part z` allows `π^m` to obtain `0` while `Opt = 1`, and (b) Lemma 1
  fails for `cap 0 = 1`.

## Standard axioms

All definitions and theorems in this module rely only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators NNReal ENNReal Function

namespace Papers.arxiv_2107_11333

open AdaptiveSubmodular

section PartitionMatroid

variable {E : Type*} [DecidableEq E]

/-! ### Partition matroid independence family -/

/-- Partition matroid independence family associated with blocks `part : Fin b → Finset E` and
capacities `cap : Fin b → ℕ`: subsets of `Finset.univ.biUnion part` intersecting each block
`part z` in at most `cap z` elements. -/
def partitionMatroidFamily {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) :
    Set (Finset E) :=
  {S : Finset E | S ⊆ Finset.univ.biUnion part ∧ ∀ z : Fin b, (S ∩ part z).card ≤ cap z}

/-- Definitional formula for `partitionMatroidFamily`. -/
theorem partitionMatroidFamily_def {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) :
    partitionMatroidFamily part cap =
      {S : Finset E | S ⊆ Finset.univ.biUnion part ∧ ∀ z : Fin b, (S ∩ part z).card ≤ cap z} := by
  unfold partitionMatroidFamily
  rfl

/-- Membership characterization for `partitionMatroidFamily`. -/
@[simp]
theorem mem_partitionMatroidFamily_iff {b : ℕ} {part : Fin b → Finset E} {cap : Fin b → ℕ}
    {S : Finset E} :
    S ∈ partitionMatroidFamily part cap ↔
      S ⊆ Finset.univ.biUnion part ∧ ∀ z : Fin b, (S ∩ part z).card ≤ cap z := by
  unfold partitionMatroidFamily
  exact Iff.rfl

/-- The empty set belongs to every `partitionMatroidFamily part cap`. -/
theorem empty_mem_partitionMatroidFamily {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) :
    ∅ ∈ partitionMatroidFamily part cap := by
  simp

/-- `partitionMatroidFamily part cap` is a hereditary family. -/
theorem isHereditaryFamily_partitionMatroidFamily {b : ℕ} (part : Fin b → Finset E)
    (cap : Fin b → ℕ) :
    IsHereditaryFamily (partitionMatroidFamily part cap) := by
  refine isHereditaryFamily_iff.mpr
    ⟨empty_mem_partitionMatroidFamily part cap, fun A B hBA hA ↦ ?_⟩
  rw [mem_partitionMatroidFamily_iff] at hA ⊢
  exact ⟨hBA.trans hA.1, fun z ↦
    (Finset.card_le_card (Finset.inter_subset_inter_right hBA)).trans (hA.2 z)⟩

/-- When `part` covers `Finset.univ`, `partitionMatroidFamily part cap` reduces to
`{S : Finset E | ∀ z : Fin b, (S ∩ part z).card ≤ cap z}`. -/
theorem partitionMatroidFamily_eq_of_cover [Fintype E] {b : ℕ} {part : Fin b → Finset E}
    (hcov : Finset.univ.biUnion part = Finset.univ) (cap : Fin b → ℕ) :
    partitionMatroidFamily part cap =
      {S : Finset E | ∀ z : Fin b, (S ∩ part z).card ≤ cap z} := by
  ext S
  simp [hcov]

/-- Every pairwise-disjoint `Finset` partition induces a `1`-bounded independence family via
`Matroid.partitionMatroid`. -/
theorem isKIndepFamily_partitionMatroidFamily {b : ℕ} (part : Fin b → Finset E)
    (cap : Fin b → ℕ) (hdisj : Pairwise (Disjoint on part)) :
    IsKIndepFamily 1 (partitionMatroidFamily part cap) := by
  rw [partitionMatroidFamily_def]
  exact isKIndepFamily_finsetPartition part cap hdisj

/-- Direct equivalence between `partitionMatroidFamily part cap` and finite independent sets of
`Matroid.partitionMatroid`. -/
theorem partitionMatroidFamily_eq_matroid_indep {b : ℕ} (part : Fin b → Finset E)
    (cap : Fin b → ℕ) (hdisj : Pairwise (Disjoint on part)) :
    partitionMatroidFamily part cap =
      {S : Finset E |
        (Matroid.partitionMatroid (Finset.univ.biUnion part : Finset E)
          (fun z ↦ (part z : Set E)) cap
          (fun _ _ hij ↦ Finset.disjoint_coe.mpr (hdisj hij))).Indep (S : Set E)} := by
  have hP : Pairwise (Disjoint on fun z : Fin b ↦ (part z : Set E)) :=
    fun _ _ hij ↦ Finset.disjoint_coe.mpr (hdisj hij)
  have hcov : ((Finset.univ.biUnion part : Finset E) : Set E) ⊆ ⋃ z, (part z : Set E) := by
    intro x hx
    simp only [Finset.coe_biUnion, Finset.mem_univ, Set.mem_iUnion, exists_true_left,
      Finset.mem_coe] at hx
    rcases hx with ⟨z, hxz⟩
    exact Set.mem_iUnion.mpr ⟨z, hxz⟩
  ext S
  rw [mem_partitionMatroidFamily_iff, Set.mem_ofPred_eq,
    @Matroid.partitionMatroid_indep_iff_of_subset (Fin b) E
      ((Finset.univ.biUnion part : Finset E) : Set E) (fun z ↦ (part z : Set E)) cap hP hcov
      (S : Set E)]
  refine and_congr Finset.coe_subset.symm (forall_congr' fun z ↦ ?_)
  have hcard : ((S : Set E) ∩ (part z : Set E)).encard = ((S ∩ part z).card : ℕ∞) := by
    have hset : (S : Set E) ∩ (part z : Set E) = ((S ∩ part z : Finset E) : Set E) := by
      simp [Finset.coe_inter]
    rw [hset]
    exact Set.encard_coe_eq_coe_finsetCard _
  rw [hcard, Nat.cast_le]

private lemma sum_eq_sum_inter_of_subset_biUnion_wc {b : ℕ} {part : Fin b → Finset E}
    (hdisj : Pairwise (Disjoint on part)) {S : Finset E} (hS : S ⊆ Finset.univ.biUnion part)
    (g : E → ℝ) :
    ∑ e ∈ S, g e = ∑ z : Fin b, ∑ e ∈ S ∩ part z, g e := by
  have hU : S = Finset.univ.biUnion (fun z ↦ S ∩ part z) := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
    exact ⟨fun he ↦ let ⟨z, _, hz⟩ := Finset.mem_biUnion.mp (hS he); ⟨z, he, hz⟩,
      fun ⟨_, he, _⟩ ↦ he⟩
  conv_lhs => rw [hU]
  exact Finset.sum_biUnion fun _ _ _ _ hij ↦
    (hdisj hij).mono Finset.inter_subset_right Finset.inter_subset_right

end PartitionMatroid

section WCBlockGreedy

variable {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E]

/-! ### Parameterized blockwise worst-case greedy policy -/

/-- Single-block worst-case adaptive greedy decision tree running up to `r` steps inside block `B`
from partial realization `ψ`, then continuing with `cont ψ_end` at the block's terminal leaf. -/
noncomputable def wcBlockStepTree (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (B : Finset E) (cont : PartialRealization E O → DetTree E O) :
    ℕ → PartialRealization E O → DetTree E O
  | 0, ψ => cont ψ
  | r + 1, ψ =>
      if h : (B \ ψ.dom).Nonempty then
        let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (B \ ψ.dom) h
        .pick e (fun o ↦ wcBlockStepTree f p B cont r (ψ.extend e o))
      else cont ψ

private lemma wcBlockStepTree_zero (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (B : Finset E) (cont : PartialRealization E O → DetTree E O) (ψ : PartialRealization E O) :
    wcBlockStepTree f p B cont 0 ψ = cont ψ := by
  unfold wcBlockStepTree; rfl

private lemma wcBlockStepTree_succ (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (B : Finset E) (cont : PartialRealization E O → DetTree E O) (r : ℕ)
    (ψ : PartialRealization E O) :
    wcBlockStepTree f p B cont (r + 1) ψ =
      if h : (B \ ψ.dom).Nonempty then
        let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (B \ ψ.dom) h
        .pick e (fun o ↦ wcBlockStepTree f p B cont r (ψ.extend e o))
      else cont ψ := by
  rw [wcBlockStepTree.eq_2]

/-- Sequential meta-round worst-case adaptive greedy tree over `b` blocks
`part : Fin b → Finset E` with round budgets `rounds : Fin b → ℕ`, retaining all observed
outcomes across meta-rounds. -/
noncomputable def wcBlockGreedyTree (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    {b : ℕ} → (Fin b → Finset E) → (Fin b → ℕ) → PartialRealization E O → DetTree E O
  | 0, _, _, _ => .done
  | _ + 1, part, rounds, ψ =>
      wcBlockStepTree f p (part 0)
        (wcBlockGreedyTree f p (fun z ↦ part z.succ) (fun z ↦ rounds z.succ))
        (rounds 0) ψ

private lemma isReduced_wcBlockStepTree (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (B : Finset E) (cont : PartialRealization E O → DetTree E O)
    (hcont : ∀ ψ', (cont ψ').IsReduced ψ') (r : ℕ) (ψ : PartialRealization E O) :
    (wcBlockStepTree f p B cont r ψ).IsReduced ψ := by
  induction r generalizing ψ with
  | zero => rw [wcBlockStepTree_zero]; exact hcont ψ
  | succ r ih =>
    rw [wcBlockStepTree_succ]; split_ifs with h
    · exact ⟨(Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).2, fun o ↦ ih _⟩
    · exact hcont ψ

/-- `wcBlockGreedyTree f p part rounds ψ` is reduced relative to `ψ`. -/
theorem isReduced_wcBlockGreedyTree (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ) (ψ : PartialRealization E O) :
    (wcBlockGreedyTree f p part rounds ψ).IsReduced ψ := by
  induction b generalizing ψ with
  | zero => unfold wcBlockGreedyTree; exact trivial
  | succ _ ih =>
    unfold wcBlockGreedyTree
    exact isReduced_wcBlockStepTree f p (part 0) _ (fun ψ' ↦ ih _ _ ψ') (rounds 0) ψ

/-- Deterministic sequential meta-round worst-case greedy policy on `b` blocks `part` with
per-block round budgets `rounds`, retaining all observations across meta-rounds. -/
noncomputable def wcBlockGreedyDet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ) : DetPolicy E O :=
  ⟨wcBlockGreedyTree f p part rounds ⊥, isReduced_wcBlockGreedyTree f p part rounds ⊥⟩

/-- Definitional formula for `wcBlockGreedyDet`. -/
theorem wcBlockGreedyDet_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ) :
    wcBlockGreedyDet f p part rounds =
      ⟨wcBlockGreedyTree f p part rounds ⊥, isReduced_wcBlockGreedyTree f p part rounds ⊥⟩ := by
  unfold wcBlockGreedyDet; rfl

/-- Zero-block `wcBlockGreedyDet` equals `DetPolicy.done`. -/
@[simp]
theorem wcBlockGreedyDet_zero (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (part : Fin 0 → Finset E) (rounds : Fin 0 → ℕ) :
    wcBlockGreedyDet f p part rounds = .done := by
  apply DetPolicy.ext
  change wcBlockGreedyTree f p part rounds ⊥ = DetTree.done
  rw [wcBlockGreedyTree.eq_1]

private noncomputable def wcBlockStepEnd (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (B : Finset E) : ℕ → PartialRealization E O → (E → O) → PartialRealization E O
  | 0, ψ, _ => ψ
  | r + 1, ψ, φ =>
      if h : (B \ ψ.dom).Nonempty then
        let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (B \ ψ.dom) h
        wcBlockStepEnd f p B r (ψ.extend e (φ e)) φ
      else ψ

private lemma wcBlockStepEnd_mono_consistentWith (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (B : Finset E) (r : ℕ) {ψ : PartialRealization E O} {φ : E → O}
    (hψ : ψ.ConsistentWith φ) :
    ψ ≤ wcBlockStepEnd f p B r ψ φ ∧ (wcBlockStepEnd f p B r ψ φ).ConsistentWith φ := by
  induction r generalizing ψ with
  | zero => exact ⟨le_rfl, hψ⟩
  | succ r ih =>
    dsimp only [wcBlockStepEnd]; split_ifs with h
    · have he : argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (B \ ψ.dom) h ∉ ψ.dom :=
        (Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).2
      obtain ⟨hle2, hc2⟩ := ih ((PartialRealization.extend_consistentWith_iff he).mpr ⟨hψ, rfl⟩)
      exact ⟨(PartialRealization.le_extend_of_notMem he (φ _)).trans hle2, hc2⟩
    · exact ⟨le_rfl, hψ⟩

private lemma selectedSet_wcBlockStepTree_subset (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (B : Finset E) (cont : PartialRealization E O → DetTree E O) (r : ℕ)
    (ψ : PartialRealization E O) (φ : E → O) :
    (wcBlockStepTree f p B cont r ψ).selectedSet φ ⊆
      B ∪ (cont (wcBlockStepEnd f p B r ψ φ)).selectedSet φ := by
  induction r generalizing ψ with
  | zero => exact Finset.subset_union_right
  | succ r ih =>
    rw [wcBlockStepTree_succ]; dsimp only [wcBlockStepEnd]; split_ifs with h
    · rw [DetTree.selectedSet_pick]
      exact Finset.insert_subset
        (Finset.mem_union_left _ (Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).1) (ih _)
    · exact Finset.subset_union_right

private lemma selectedSet_wcBlockGreedyTree_subset (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) :
    ∀ {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ) (ψ : PartialRealization E O)
      (φ : E → O),
      (wcBlockGreedyTree f p part rounds ψ).selectedSet φ ⊆ Finset.univ.biUnion part
  | 0, _, _, _, _ => by simp [wcBlockGreedyTree]
  | _ + 1, part, rounds, ψ, φ => by
    refine (selectedSet_wcBlockStepTree_subset f p (part 0)
      (wcBlockGreedyTree f p (fun z ↦ part z.succ) (fun z ↦ rounds z.succ)) (rounds 0) ψ φ).trans
      (Finset.union_subset (fun x hx ↦ Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, hx⟩)
        ((selectedSet_wcBlockGreedyTree_subset f p (fun z ↦ part z.succ)
          (fun z ↦ rounds z.succ) _ φ).trans fun x hx ↦ ?_))
    rcases Finset.mem_biUnion.mp hx with ⟨z, _, hxz⟩
    exact Finset.mem_biUnion.mpr ⟨z.succ, Finset.mem_univ _, hxz⟩

/-- Every realization path of `wcBlockGreedyDet f p part rounds` selects a subset of
`Finset.univ.biUnion part`. -/
theorem selectedSet_wcBlockGreedyDet_subset (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ) (φ : E → O) :
    (wcBlockGreedyDet f p part rounds).selectedSet φ ⊆ Finset.univ.biUnion part := by
  rw [DetPolicy.selectedSet_def, wcBlockGreedyDet_def]
  exact selectedSet_wcBlockGreedyTree_subset f p part rounds ⊥ φ

private lemma card_selectedSet_wcBlockStepTree_inter_le (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (B P : Finset E) (cont : PartialRealization E O → DetTree E O)
    (φ : E → O) (hcont : ∀ ψ', ((cont ψ').selectedSet φ ∩ P).card = 0) :
    ∀ (r : ℕ) (ψ : PartialRealization E O),
      ((wcBlockStepTree f p B cont r ψ).selectedSet φ ∩ P).card ≤ r
  | 0, ψ => by rw [wcBlockStepTree_zero]; exact (hcont ψ).le
  | r + 1, ψ => by
    rw [wcBlockStepTree_succ]; split_ifs with h
    · rw [DetTree.selectedSet_pick]
      by_cases heP : argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (B \ ψ.dom) h ∈ P
      · rw [Finset.insert_inter_of_mem heP]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          (card_selectedSet_wcBlockStepTree_inter_le f p B P cont φ hcont r _) 1)
      · rw [Finset.insert_inter_of_notMem heP]
        exact (card_selectedSet_wcBlockStepTree_inter_le f p B P cont φ hcont r _).trans
          (Nat.le_succ r)
    · exact (hcont ψ).le.trans (Nat.zero_le _)

private lemma card_selectedSet_inter_wcBlockGreedyTree_le (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) :
    ∀ {b : ℕ} (part : Fin b → Finset E), Pairwise (Disjoint on part) →
      ∀ (rounds : Fin b → ℕ) (ψ : PartialRealization E O) (φ : E → O) (z : Fin b),
        ((wcBlockGreedyTree f p part rounds ψ).selectedSet φ ∩ part z).card ≤ rounds z
  | 0, _, _, _, _, _, z => Fin.elim0 z
  | _ + 1, part, hdisj, rounds, ψ, φ, z => by
    refine Fin.cases ?_ (fun j ↦ ?_) z
    · refine card_selectedSet_wcBlockStepTree_inter_le f p (part 0) (part 0) _ φ
        (fun ψ' ↦ Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_))
        (rounds 0) ψ
      rw [Finset.mem_inter] at hx
      rcases Finset.mem_biUnion.mp (selectedSet_wcBlockGreedyTree_subset f p
        (fun j ↦ part j.succ) (fun j ↦ rounds j.succ) ψ' φ hx.1) with ⟨j, _, hxj⟩
      exact Finset.disjoint_left.mp (hdisj (Fin.succ_ne_zero j)) hxj hx.2
    · let tailPart : Fin _ → Finset E := fun i ↦ part i.succ
      let tailRounds : Fin _ → ℕ := fun i ↦ rounds i.succ
      have hsub : (wcBlockGreedyTree f p part rounds ψ).selectedSet φ ∩ part j.succ ⊆
          (wcBlockGreedyTree f p tailPart tailRounds
            (wcBlockStepEnd f p (part 0) (rounds 0) ψ φ)).selectedSet φ ∩ part j.succ := by
        intro x hx; rw [Finset.mem_inter] at hx ⊢
        rcases Finset.mem_union.mp (selectedSet_wcBlockStepTree_subset f p (part 0)
            (wcBlockGreedyTree f p tailPart tailRounds) (rounds 0) ψ φ hx.1) with hx0 | hxt
        · exact False.elim (Finset.disjoint_left.mp (hdisj (Fin.succ_ne_zero j).symm) hx0 hx.2)
        · exact ⟨hxt, hx.2⟩
      exact (Finset.card_le_card hsub).trans (card_selectedSet_inter_wcBlockGreedyTree_le f p
        tailPart (fun a b hab ↦ hdisj (Fin.succ_injective _ |>.ne hab)) tailRounds _ φ j)

/-- Along every realization `φ` and for every pairwise-disjoint block `part z`, `wcBlockGreedyDet`
selects at most `rounds z` items inside `part z`. -/
theorem card_selectedSet_inter_wcBlockGreedyDet_le (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    {b : ℕ} {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part)) (rounds : Fin b → ℕ)
    (φ : E → O) (z : Fin b) :
    ((wcBlockGreedyDet f p part rounds).selectedSet φ ∩ part z).card ≤ rounds z := by
  rw [DetPolicy.selectedSet_def, wcBlockGreedyDet_def]
  exact card_selectedSet_inter_wcBlockGreedyTree_le f p part hdisj rounds ⊥ φ z

private noncomputable def wcBlockGreedyEnd (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    {b : ℕ} → (Fin b → Finset E) → (Fin b → ℕ) →
      PartialRealization E O → (E → O) → PartialRealization E O
  | 0, _, _, ψ, _ => ψ
  | _ + 1, part, rounds, ψ, φ =>
      wcBlockGreedyEnd f p (fun z ↦ part z.succ) (fun z ↦ rounds z.succ)
        (wcBlockStepEnd f p (part 0) (rounds 0) ψ φ) φ

private lemma wcBlockGreedyEnd_mono_consistentWith (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) :
    ∀ {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ)
      {ψ : PartialRealization E O} {φ : E → O}, ψ.ConsistentWith φ →
      ψ ≤ wcBlockGreedyEnd f p part rounds ψ φ ∧
        (wcBlockGreedyEnd f p part rounds ψ φ).ConsistentWith φ
  | 0, _, _, _, _, hψ => ⟨le_rfl, hψ⟩
  | _ + 1, part, rounds, ψ, φ, hψ => by
    obtain ⟨hle1, hc1⟩ := wcBlockStepEnd_mono_consistentWith f p (part 0) (rounds 0) hψ
    obtain ⟨hle2, hc2⟩ := wcBlockGreedyEnd_mono_consistentWith f p (fun z ↦ part z.succ)
      (fun z ↦ rounds z.succ) hc1
    exact ⟨hle1.trans hle2, hc2⟩

private lemma wcBlockStepEnd_dom_eq (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (B : Finset E)
    (cont : PartialRealization E O → DetTree E O) :
    ∀ (r : ℕ) (ψ : PartialRealization E O) (φ : E → O),
      ψ.dom ∪ (wcBlockStepTree f p B cont r ψ).selectedSet φ =
        (wcBlockStepEnd f p B r ψ φ).dom ∪ (cont (wcBlockStepEnd f p B r ψ φ)).selectedSet φ
  | 0, _, _ => rfl
  | r + 1, ψ, φ => by
    rw [wcBlockStepTree_succ]; dsimp only [wcBlockStepEnd]; split_ifs with h
    · rw [DetTree.selectedSet_pick]
      let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (B \ ψ.dom) h
      have ih := wcBlockStepEnd_dom_eq f p B cont r (ψ.extend e (φ e)) φ
      rw [PartialRealization.dom_extend, Finset.insert_union] at ih
      rw [Finset.union_insert]; exact ih
    · rfl

private lemma wcBlockGreedyEnd_dom_eq (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ∀ {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ)
      (ψ : PartialRealization E O) (φ : E → O),
      ψ.dom ∪ (wcBlockGreedyTree f p part rounds ψ).selectedSet φ =
        (wcBlockGreedyEnd f p part rounds ψ φ).dom
  | 0, _, _, _, _ => by simp [wcBlockGreedyTree, wcBlockGreedyEnd]
  | _ + 1, part, rounds, ψ, φ => by
    change ψ.dom ∪ (wcBlockStepTree f p (part 0) _ (rounds 0) ψ).selectedSet φ = _
    rw [wcBlockStepEnd_dom_eq, wcBlockGreedyEnd_dom_eq f p (fun z ↦ part z.succ)
      (fun z ↦ rounds z.succ)]; rfl

private noncomputable def wcBlockStepGain (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (B : Finset E) : ℕ → PartialRealization E O → (E → O) → ℝ
  | 0, _, _ => 0
  | r + 1, ψ, φ =>
      if h : (B \ ψ.dom).Nonempty then
        let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (B \ ψ.dom) h
        worstCaseMarginal f p e ψ + wcBlockStepGain f p B r (ψ.extend e (φ e)) φ
      else 0

private lemma wcBlockStepGain_nonneg {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hwm : IsWorstCaseMonotone f p) (B : Finset E) {φ : E → O} (hφ : φ ∈ p.support) :
    ∀ (r : ℕ) (ψ : PartialRealization E O),
      ψ.ConsistentWith φ → 0 ≤ wcBlockStepGain f p B r ψ φ
  | 0, _, _ => by simp [wcBlockStepGain]
  | r + 1, ψ, hψ => by
    dsimp only [wcBlockStepGain]; split_ifs with h
    · let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (B \ ψ.dom) h
      have he : e ∉ ψ.dom := (Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).2
      exact add_nonneg (hwm.worstCaseMarginal_nonneg (probConsistent_pos_iff.mpr ⟨φ, hφ, hψ⟩) e)
        (wcBlockStepGain_nonneg hwm B hφ r (ψ.extend e (φ e))
          ((PartialRealization.extend_consistentWith_iff he).mpr ⟨hψ, rfl⟩))
    · exact le_rfl

private noncomputable def wcBlockGreedyGain (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    {b : ℕ} → (Fin b → Finset E) → (Fin b → ℕ) → PartialRealization E O → (E → O) → ℝ
  | 0, _, _, _, _ => 0
  | _ + 1, part, rounds, ψ, φ =>
      wcBlockStepGain f p (part 0) (rounds 0) ψ φ +
        wcBlockGreedyGain f p (fun z ↦ part z.succ) (fun z ↦ rounds z.succ)
          (wcBlockStepEnd f p (part 0) (rounds 0) ψ φ) φ

private lemma wcBlockStepGain_le_sub {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hmd : IsMinimalDependent f p) (B : Finset E) {φ : E → O} (hφ : φ ∈ p.support) :
    ∀ (r : ℕ) (ψ : PartialRealization E O), ψ.ConsistentWith φ →
      wcBlockStepGain f p B r ψ φ ≤ f (wcBlockStepEnd f p B r ψ φ).dom φ - f ψ.dom φ
  | 0, _, _ => by simp [wcBlockStepGain, wcBlockStepEnd]
  | r + 1, ψ, hψ => by
    dsimp only [wcBlockStepGain, wcBlockStepEnd]; split_ifs with h
    · let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (B \ ψ.dom) h
      have he : e ∉ ψ.dom := (Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).2
      have hψ' : (ψ.extend e (φ e)).ConsistentWith φ :=
        (PartialRealization.extend_consistentWith_iff he).mpr ⟨hψ, rfl⟩
      have ho : φ e ∈ condOutcomes p e ψ := mem_condOutcomes_iff.mpr ⟨φ, hφ, hψ, rfl⟩
      have hle := worstCaseMarginal_le_of_mem_condOutcomes f ho
      rw [← PartialRealization.dom_extend ψ e (φ e), hmd.condUtility_eq hφ hψ',
        hmd.condUtility_eq hφ hψ] at hle
      linarith [wcBlockStepGain_le_sub hmd B hφ r (ψ.extend e (φ e)) hψ']
    · simp

private lemma wcBlockGreedyGain_le_sub {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hmd : IsMinimalDependent f p) {φ : E → O} (hφ : φ ∈ p.support) :
    ∀ {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ) (ψ : PartialRealization E O),
      ψ.ConsistentWith φ →
      wcBlockGreedyGain f p part rounds ψ φ ≤
        f (wcBlockGreedyEnd f p part rounds ψ φ).dom φ - f ψ.dom φ
  | 0, _, _, _, _ => by simp [wcBlockGreedyGain, wcBlockGreedyEnd]
  | _ + 1, part, rounds, ψ, hψ => by
    dsimp only [wcBlockGreedyGain, wcBlockGreedyEnd]
    have hstep := wcBlockStepGain_le_sub hmd (part 0) hφ (rounds 0) ψ hψ
    have htail := wcBlockGreedyGain_le_sub hmd hφ (fun z ↦ part z.succ) (fun z ↦ rounds z.succ)
      (wcBlockStepEnd f p (part 0) (rounds 0) ψ φ)
      (wcBlockStepEnd_mono_consistentWith f p (part 0) (rounds 0) hψ).2
    linarith

private lemma mul_worstCaseMarginal_le_wcBlockStepGain {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (B : Finset E) {φ : E → O} (hφ : φ ∈ p.support) {ψ_final : PartialRealization E O}
    (hψ_final : 0 < probConsistent p ψ_final) :
    ∀ (r : ℕ) (ψ : PartialRealization E O),
      ψ.ConsistentWith φ → wcBlockStepEnd f p B r ψ φ ≤ ψ_final →
      ∀ e ∈ B, (r : ℝ) * worstCaseMarginal f p e ψ_final ≤ wcBlockStepGain f p B r ψ φ
  | 0, _, _, _, _, _ => by simp [wcBlockStepGain]
  | r + 1, ψ, hψ, hle_end, e, heB => by
    by_cases he_dom : e ∈ ψ_final.dom
    · rw [worstCaseMarginal_of_mem f p he_dom, mul_zero]
      exact wcBlockStepGain_nonneg hwm B hφ (r + 1) ψ hψ
    · have hψ_le : ψ ≤ ψ_final :=
        (wcBlockStepEnd_mono_consistentWith f p B (r + 1) hψ).1.trans hle_end
      have he_cand : e ∈ B \ ψ.dom :=
        Finset.mem_sdiff.mpr ⟨heB, fun hm ↦ he_dom (hψ_le.1 hm)⟩
      have hne : (B \ ψ.dom).Nonempty := ⟨e, he_cand⟩
      dsimp only [wcBlockStepGain]; simp only [hne, ↓reduceDIte]
      let e₀ := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (B \ ψ.dom) hne
      have he₀_not : e₀ ∉ ψ.dom := (Finset.mem_sdiff.mp (argmaxScore_mem _ _ hne)).2
      have hstep_le : worstCaseMarginal f p e ψ_final ≤ worstCaseMarginal f p e₀ ψ :=
        (hws.worstCaseMarginal_le hψ_le hψ_final he_dom).trans
          (score_le_argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (B \ ψ.dom) hne he_cand)
      have hle_next : wcBlockStepEnd f p B r (ψ.extend e₀ (φ e₀)) φ ≤ ψ_final := by
        dsimp only [wcBlockStepEnd] at hle_end; simpa only [hne, ↓reduceDIte] using hle_end
      have hih := mul_worstCaseMarginal_le_wcBlockStepGain hwm hws B hφ hψ_final r
        (ψ.extend e₀ (φ e₀))
        ((PartialRealization.extend_consistentWith_iff he₀_not).mpr ⟨hψ, rfl⟩) hle_next e heB
      push_cast; linarith

private lemma sum_block_le_inv_mul_wcBlockStepGain {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (B : Finset E) {φ : E → O} (hφ : φ ∈ p.support) {ψ_final : PartialRealization E O}
    (hψ_final : 0 < probConsistent p ψ_final) {r cap : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hround : γ * (cap : ℝ) ≤ (r : ℝ)) {ψ : PartialRealization E O} (hψ : ψ.ConsistentWith φ)
    (hle_end : wcBlockStepEnd f p B r ψ φ ≤ ψ_final) {S : Finset E} (hSB : S ⊆ B)
    (hScard : S.card ≤ cap) :
    ∑ e ∈ S, worstCaseMarginal f p e ψ_final ≤ (1 / γ) * wcBlockStepGain f p B r ψ φ := by
  have hgain_nn := wcBlockStepGain_nonneg hwm B hφ r ψ hψ
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hcap0 : cap = 0 := by
      have hmul : γ * (cap : ℝ) ≤ 0 := by simpa using hround
      exact_mod_cast le_antisymm (nonpos_of_mul_nonpos_right hmul hγ) (Nat.cast_nonneg cap)
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcap0 ▸ hScard))
    rw [hS0, Finset.sum_empty]; simp [wcBlockStepGain]
  · have hcap_le : (cap : ℝ) ≤ (r : ℝ) / γ := (le_div_iff₀ hγ).mpr (by linarith)
    have hmul : (r : ℝ) * ∑ e ∈ S, worstCaseMarginal f p e ψ_final ≤
        (r : ℝ) * ((1 / γ) * wcBlockStepGain f p B r ψ φ) := by
      calc (r : ℝ) * ∑ e ∈ S, worstCaseMarginal f p e ψ_final
          = ∑ e ∈ S, (r : ℝ) * worstCaseMarginal f p e ψ_final := Finset.mul_sum _ _ _
        _ ≤ ∑ _e ∈ S, wcBlockStepGain f p B r ψ φ := Finset.sum_le_sum fun e he ↦
            mul_worstCaseMarginal_le_wcBlockStepGain hwm hws B hφ hψ_final r ψ hψ hle_end e
              (hSB he)
        _ = (S.card : ℝ) * wcBlockStepGain f p B r ψ φ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (cap : ℝ) * wcBlockStepGain f p B r ψ φ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hgain_nn
        _ ≤ ((r : ℝ) / γ) * wcBlockStepGain f p B r ψ φ :=
            mul_le_mul_of_nonneg_right hcap_le hgain_nn
        _ = (r : ℝ) * ((1 / γ) * wcBlockStepGain f p B r ψ φ) := by ring
    exact le_of_mul_le_mul_left hmul (by exact_mod_cast hr_pos)

private lemma sum_blocks_le_inv_mul_wcBlockGreedyGain {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    {φ : E → O} (hφ : φ ∈ p.support) {ψ_final : PartialRealization E O}
    (hψ_final : 0 < probConsistent p ψ_final) {γ : ℝ} (hγ : 0 < γ) :
    ∀ {b : ℕ} (part : Fin b → Finset E) (cap rounds : Fin b → ℕ),
      (∀ z : Fin b, γ * (cap z : ℝ) ≤ (rounds z : ℝ)) →
      ∀ (ψ : PartialRealization E O),
      ψ.ConsistentWith φ → wcBlockGreedyEnd f p part rounds ψ φ ≤ ψ_final →
      ∀ (S : Finset E), (∀ z : Fin b, (S ∩ part z).card ≤ cap z) →
        ∑ z : Fin b, ∑ e ∈ S ∩ part z, worstCaseMarginal f p e ψ_final ≤
          (1 / γ) * wcBlockGreedyGain f p part rounds ψ φ
  | 0, _, _, _, _, _, _, _, _, _ => by simp [wcBlockGreedyGain]
  | b + 1, part, cap, rounds, hrounds, ψ, hψ, hle_end, S, hScard => by
    let ψ' := wcBlockStepEnd f p (part 0) (rounds 0) ψ φ
    obtain ⟨_, hc'⟩ := wcBlockStepEnd_mono_consistentWith f p (part 0) (rounds 0) hψ
    obtain ⟨hle_tail, _⟩ := wcBlockGreedyEnd_mono_consistentWith f p (fun z ↦ part z.succ)
      (fun z ↦ rounds z.succ) hc'
    have h0_bound := sum_block_le_inv_mul_wcBlockStepGain hwm hws (part 0) hφ hψ_final hγ
      (hrounds 0) hψ (hle_tail.trans hle_end) Finset.inter_subset_right (hScard 0)
    have h1_bound := sum_blocks_le_inv_mul_wcBlockGreedyGain hwm hws hφ hψ_final hγ
      (fun z ↦ part z.succ) (fun z ↦ cap z.succ) (fun z ↦ rounds z.succ)
      (fun z ↦ hrounds z.succ) ψ' hc' hle_end S (fun j ↦ hScard j.succ)
    calc ∑ z : Fin (b + 1), ∑ e ∈ S ∩ part z, worstCaseMarginal f p e ψ_final
        = ∑ e ∈ S ∩ part 0, worstCaseMarginal f p e ψ_final +
            ∑ j : Fin b, ∑ e ∈ S ∩ part j.succ, worstCaseMarginal f p e ψ_final :=
          Fin.sum_univ_succ _
      _ ≤ (1 / γ) * wcBlockStepGain f p (part 0) (rounds 0) ψ φ +
            (1 / γ) * wcBlockGreedyGain f p (fun z ↦ part z.succ) (fun z ↦ rounds z.succ) ψ' φ :=
          add_le_add h0_bound h1_bound
      _ = (1 / γ) * wcBlockGreedyGain f p part rounds ψ φ := by rw [← mul_add]; rfl

/-- **Parameterized Blockwise Worst-Case Charging Theorem**: for a worst-case monotone,
worst-case submodular, minimally dependent nonnegative objective `(f, p)` over
`partitionMatroidFamily part cap` with pairwise-disjoint blocks `part`, if `rounds` satisfies
`γ * cap z ≤ rounds z` for `γ > 0`, then
`worstCaseOpt ≤ (1 + 1 / γ) * detWorstCaseUtility f p (wcBlockGreedyDet f p part rounds)`. -/
theorem worstCaseOpt_le_one_add_inv_mul_wcBlockGreedyDet
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf0 : ∀ S φ, 0 ≤ f S φ) (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) {b : ℕ} {part : Fin b → Finset E}
    (hdisj : Pairwise (Disjoint on part)) (cap rounds : Fin b → ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hrounds : ∀ z : Fin b, γ * (cap z : ℝ) ≤ (rounds z : ℝ)) :
    worstCaseOpt (partitionMatroidFamily part cap) f p ≤
      (1 + 1 / γ) * detWorstCaseUtility f p (wcBlockGreedyDet f p part rounds) := by
  let dg := wcBlockGreedyDet f p part rounds
  refine worstCaseOpt_le_of_forall (empty_mem_partitionMatroidFamily part cap)
    fun d_star hd_star ↦ ?_
  obtain ⟨φ', hφ', hwc_eq⟩ := exists_mem_support_detWorstCaseUtility_eq f p dg
  let ψ' := dg.finalObs φ'
  have hc' := dg.finalObs_consistentWith_self φ'
  have hψ' := probConsistent_pos_iff.mpr ⟨φ', hφ', hc'⟩
  obtain ⟨φ_star, hφs, _, hsub⟩ :=
    exists_selectedSet_detWorstCaseUtility_sub_le hwm hws hmd hφ' hc' d_star
  have hdom' : ψ'.dom = dg.selectedSet φ' := dg.dom_finalObs φ'
  have hfeas_star := mem_partitionMatroidFamily_iff.mp
    ((isFeasibleDetPolicy_iff.mp hd_star) φ_star hφs)
  have hle_end : wcBlockGreedyEnd f p part rounds ⊥ φ' ≤ ψ' := by
    refine PartialRealization.le_of_dom_subset_of_consistentWith ?_
      (wcBlockGreedyEnd_mono_consistentWith f p part rounds
        (PartialRealization.bot_consistentWith φ')).2 hc'
    rw [hdom']; dsimp only [dg]
    rw [DetPolicy.selectedSet_def, wcBlockGreedyDet_def, ← wcBlockGreedyEnd_dom_eq]; simp
  have hsum_bound :
      ∑ e ∈ d_star.selectedSet φ_star, worstCaseMarginal f p e ψ' ≤
        (1 / γ) * wcBlockGreedyGain f p part rounds ⊥ φ' := by
    rw [sum_eq_sum_inter_of_subset_biUnion_wc hdisj hfeas_star.1]
    exact sum_blocks_le_inv_mul_wcBlockGreedyGain hwm hws hφ' hψ' hγ part cap rounds hrounds ⊥
      (PartialRealization.bot_consistentWith φ') hle_end (d_star.selectedSet φ_star) hfeas_star.2
  have hgain_le : wcBlockGreedyGain f p part rounds ⊥ φ' ≤ detWorstCaseUtility f p dg := by
    have htele := wcBlockGreedyGain_le_sub hmd hφ' part rounds ⊥
      (PartialRealization.bot_consistentWith φ')
    have hdom_end : (wcBlockGreedyEnd f p part rounds ⊥ φ').dom = dg.selectedSet φ' := by
      dsimp only [dg]
      rw [← wcBlockGreedyEnd_dom_eq, PartialRealization.dom_bot, Finset.empty_union,
        DetPolicy.selectedSet_def, wcBlockGreedyDet_def]
    rw [hdom_end, PartialRealization.dom_bot] at htele
    linarith [hf0 ∅ φ']
  rw [hdom', ← hwc_eq] at hsub
  have hsum_le2 :=
    hsum_bound.trans (mul_le_mul_of_nonneg_left hgain_le (div_nonneg zero_le_one hγ.le))
  linarith

/-- Concatenating a second deterministic policy on the right cannot decrease
`detWorstCaseUtility` under worst-case monotonicity and minimal dependency. -/
theorem detWorstCaseUtility_le_concat_left {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hwm : IsWorstCaseMonotone f p) (hmd : IsMinimalDependent f p) (d₁ d₂ : DetPolicy E O) :
    detWorstCaseUtility f p d₁ ≤ detWorstCaseUtility f p (d₁.concat d₂) := by
  refine le_detWorstCaseUtility_iff.mpr fun φ hφ ↦ ?_
  refine (detWorstCaseUtility_le f d₁ hφ).trans ((hwm.isPointwiseMonotone hmd) φ hφ ?_)
  rw [DetPolicy.selectedSet_concat]
  exact Finset.subset_union_left

end WCBlockGreedy

section Section52Policies

variable {E O : Type*} [Fintype E] [Fintype O]

/-! ### Algorithms 6, 7, and 8 for partition matroid constraints -/

/-- Algorithm 6 (`π^{ma}`): blockwise adaptive average-case greedy policy running
`(cap z + 1) / 2` (`= ⌈cap z / 2⌉`) steps per block `part z`. -/
noncomputable def avgPartMatroidGreedyDet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) : DetPolicy E O :=
  blockGreedyDet f p part (fun z ↦ (cap z + 1) / 2)

/-- Definitional formula for `avgPartMatroidGreedyDet`. -/
theorem avgPartMatroidGreedyDet_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) :
    avgPartMatroidGreedyDet f p part cap = blockGreedyDet f p part (fun z ↦ (cap z + 1) / 2) := by
  unfold avgPartMatroidGreedyDet; rfl

/-- Algorithm 7 (`π^{mw}`): blockwise adaptive worst-case greedy policy running
`cap z / 2` (`= ⌊cap z / 2⌋`) steps per block `part z`. -/
noncomputable def wcPartMatroidGreedyDet [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) : DetPolicy E O :=
  wcBlockGreedyDet f p part (fun z ↦ cap z / 2)

/-- Definitional formula for `wcPartMatroidGreedyDet`. -/
theorem wcPartMatroidGreedyDet_def [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) :
    wcPartMatroidGreedyDet f p part cap = wcBlockGreedyDet f p part (fun z ↦ cap z / 2) := by
  unfold wcPartMatroidGreedyDet; rfl

/-- Deterministic hybrid partition matroid policy `π^{mw} @ π^{ma}`. -/
noncomputable def hybridPartMatroidDet [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) : DetPolicy E O :=
  (wcPartMatroidGreedyDet f p part cap).concat (avgPartMatroidGreedyDet f p part cap)

/-- Definitional formula for `hybridPartMatroidDet`. -/
theorem hybridPartMatroidDet_def [DecidableEq E] (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) :
    hybridPartMatroidDet f p part cap =
      (wcPartMatroidGreedyDet f p part cap).concat (avgPartMatroidGreedyDet f p part cap) := by
  unfold hybridPartMatroidDet; rfl

/-- Algorithm 8 (`π^m`): adaptive hybrid policy for partition matroid constraints. -/
noncomputable def hybridPartMatroidPolicy [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) : AdaptivePolicy E O :=
  .ofDet (hybridPartMatroidDet f p part cap)

/-- Definitional formula for `hybridPartMatroidPolicy`. -/
theorem hybridPartMatroidPolicy_def [DecidableEq E] (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) :
    hybridPartMatroidPolicy f p part cap = .ofDet (hybridPartMatroidDet f p part cap) := by
  unfold hybridPartMatroidPolicy; rfl

/-- `hybridPartMatroidDet f p part cap` is always feasible for `partitionMatroidFamily part cap`
whenever `part` is pairwise disjoint. -/
theorem isFeasibleDetPolicy_hybridPartMatroidDet [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part))
    (cap : Fin b → ℕ) :
    IsFeasibleDetPolicy (partitionMatroidFamily part cap) p
      (hybridPartMatroidDet f p part cap) := by
  refine isFeasibleDetPolicy_iff.mpr fun φ _ ↦ ?_
  rw [hybridPartMatroidDet_def, DetPolicy.selectedSet_concat, mem_partitionMatroidFamily_iff]
  refine ⟨Finset.union_subset (selectedSet_wcBlockGreedyDet_subset f p part _ φ)
    (selectedSet_blockGreedyDet_subset f p part _ φ), fun z ↦ ?_⟩
  rw [Finset.union_inter_distrib_right]
  have hwc := card_selectedSet_inter_wcBlockGreedyDet_le f p hdisj (fun w ↦ cap w / 2) φ z
  have havg := card_selectedSet_inter_blockGreedyDet_le f p hdisj (fun w ↦ (cap w + 1) / 2) φ z
  have hle : ((wcPartMatroidGreedyDet f p part cap).selectedSet φ ∩ part z).card +
      ((avgPartMatroidGreedyDet f p part cap).selectedSet φ ∩ part z).card ≤ cap z := by
    rw [wcPartMatroidGreedyDet_def, avgPartMatroidGreedyDet_def]; omega
  exact (Finset.card_union_le _ _).trans hle

/-- Algorithm 8 (`hybridPartMatroidPolicy f p part cap`) is always a feasible adaptive policy for
`partitionMatroidFamily part cap` whenever `part` is pairwise disjoint. -/
theorem isFeasiblePolicy_hybridPartMatroidPolicy [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part))
    (cap : Fin b → ℕ) :
    (hybridPartMatroidPolicy f p part cap).IsFeasiblePolicy
      (partitionMatroidFamily part cap) p := by
  rw [hybridPartMatroidPolicy_def, isFeasiblePolicy_ofDet_iff]
  exact isFeasibleDetPolicy_hybridPartMatroidDet f p hdisj cap

end Section52Policies

section GammaAndMainTheorems

/-! ### Parameter `partitionGamma`, Lemmas 1–2, Theorem 5, and `1/3` asymptotics -/

/-- Parameter `γ = min_{z : Fin b} ⌊cap z / 2⌋ / cap z` (with `1 ≤ b`), governing the worst-case
approximation guarantee in Theorem 5. -/
noncomputable def partitionGamma {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hb⟩⟩)
    (fun z ↦ ((cap z / 2 : ℕ) : ℝ) / (cap z : ℝ))

/-- Definitional formula for `partitionGamma`. -/
theorem partitionGamma_def {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) :
    partitionGamma hb cap =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hb⟩⟩)
        (fun z ↦ ((cap z / 2 : ℕ) : ℝ) / (cap z : ℝ)) := by
  unfold partitionGamma; rfl

/-- `partitionGamma hb cap` is bounded above by every block ratio `⌊cap z / 2⌋ / cap z`. -/
theorem partitionGamma_le {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) (z : Fin b) :
    partitionGamma hb cap ≤ ((cap z / 2 : ℕ) : ℝ) / (cap z : ℝ) := by
  rw [partitionGamma_def]
  exact Finset.inf'_le _ (Finset.mem_univ z)

/-- `partitionGamma hb cap` is attained at some block `z : Fin b`. -/
theorem exists_partitionGamma_eq {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) :
    ∃ z : Fin b, partitionGamma hb cap = ((cap z / 2 : ℕ) : ℝ) / (cap z : ℝ) := by
  rw [partitionGamma_def]
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hb⟩⟩)
    (fun z ↦ ((cap z / 2 : ℕ) : ℝ) / (cap z : ℝ))
  exact ⟨z, hz⟩

/-- `0 ≤ partitionGamma hb cap` for every `cap : Fin b → ℕ`. -/
theorem partitionGamma_nonneg {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) :
    0 ≤ partitionGamma hb cap := by
  rw [partitionGamma_def]
  exact Finset.le_inf' _ _ fun z _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `partitionGamma hb cap ≤ 1 / 2` for every `cap : Fin b → ℕ`. -/
theorem partitionGamma_le_half {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) :
    partitionGamma hb cap ≤ 1 / 2 := by
  let z₀ : Fin b := ⟨0, hb⟩
  refine (partitionGamma_le hb cap z₀).trans ?_
  rcases Nat.eq_zero_or_pos (cap z₀) with h0 | hpos
  · simp [h0]
  · have hmul : (2 : ℝ) * ((cap z₀ / 2 : ℕ) : ℝ) ≤ (cap z₀ : ℝ) := by
      exact_mod_cast (by omega : 2 * (cap z₀ / 2) ≤ cap z₀)
    rw [div_le_div_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < cap z₀) (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- `0 < partitionGamma hb cap` if and only if `2 ≤ cap z` for every block `z : Fin b`. -/
theorem partitionGamma_pos_iff {b : ℕ} (hb : 1 ≤ b) {cap : Fin b → ℕ} :
    0 < partitionGamma hb cap ↔ ∀ z : Fin b, 2 ≤ cap z := by
  constructor
  · intro hpos z
    have hz := hpos.trans_le (partitionGamma_le hb cap z)
    by_contra hlt
    have hdiv0 : cap z / 2 = 0 := by omega
    simp [hdiv0] at hz
  · intro hcap
    obtain ⟨z, hz⟩ := exists_partitionGamma_eq hb cap
    have h2 := hcap z
    rw [hz]
    exact div_pos (by exact_mod_cast (by omega : 0 < cap z / 2))
      (by exact_mod_cast (by omega : 0 < cap z))

/-- `partitionGamma hb cap * cap z ≤ cap z / 2` holds unconditionally for all `z : Fin b`. -/
theorem partitionGamma_mul_cap_le {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) (z : Fin b) :
    partitionGamma hb cap * (cap z : ℝ) ≤ ((cap z / 2 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos (cap z) with h0 | hpos
  · simp [h0]
  · exact (le_div_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < cap z)).mp (partitionGamma_le hb cap z)

private lemma partitionGamma_div_add_one_le_third {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) :
    partitionGamma hb cap / (partitionGamma hb cap + 1) ≤ 1 / 3 := by
  have hnn := partitionGamma_nonneg hb cap
  have hhalf := partitionGamma_le_half hb cap
  rw [div_le_div_iff₀ (by linarith : 0 < partitionGamma hb cap + 1) (by norm_num : (0 : ℝ) < 3)]
  linarith

section MainTheorems

variable {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E]

/-- **Lemma 1 (`lem:vijya1`)**: under worst-case monotonicity, worst-case submodularity, minimal
dependency, and `2 ≤ cap z` for all `z`,
`worstCaseOpt ≤ (1 + 1 / partitionGamma hb cap) * worstCaseUtility`. -/
theorem worstCaseOpt_le_hybridPartMatroidPolicy
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf0 : ∀ S φ, 0 ≤ f S φ) (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) {b : ℕ} (hb : 1 ≤ b) {part : Fin b → Finset E}
    (hdisj : Pairwise (Disjoint on part)) {cap : Fin b → ℕ} (hcap : ∀ z : Fin b, 2 ≤ cap z) :
    worstCaseOpt (partitionMatroidFamily part cap) f p ≤
      (1 + 1 / partitionGamma hb cap) *
        worstCaseUtility f p (hybridPartMatroidPolicy f p part cap) := by
  have hγ := (partitionGamma_pos_iff hb).mpr hcap
  have hwc := worstCaseOpt_le_one_add_inv_mul_wcBlockGreedyDet hf0 hwm hws hmd hdisj cap
    (fun z ↦ cap z / 2) hγ (partitionGamma_mul_cap_le hb cap)
  have hconcat :
      detWorstCaseUtility f p (wcBlockGreedyDet f p part (fun z ↦ cap z / 2)) ≤
        worstCaseUtility f p (hybridPartMatroidPolicy f p part cap) := by
    rw [hybridPartMatroidPolicy_def, worstCaseUtility_ofDet, hybridPartMatroidDet_def,
      wcPartMatroidGreedyDet_def]
    exact detWorstCaseUtility_le_concat_left hwm hmd _ _
  exact hwc.trans (mul_le_mul_of_nonneg_left hconcat (by positivity))

omit [DecidableEq E] in
private lemma expectedUtility_ofDet_concat (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (d₁ d₂ : DetPolicy E O) :
    (AdaptivePolicy.ofDet (d₁.concat d₂)).expectedUtility f p =
      ((AdaptivePolicy.ofDet d₁).concat (AdaptivePolicy.ofDet d₂)).expectedUtility f p := by
  rw [AdaptivePolicy.expectedUtility_concat]; symm
  rw [Finset.sum_eq_single d₁]
  · rw [Finset.sum_eq_single d₂]
    · simp [AdaptivePolicy.law_ofDet]
    · intro y _ hy; simp [AdaptivePolicy.law_ofDet, PMF.pure_apply, hy]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ ↦ by simp [AdaptivePolicy.law_ofDet, PMF.pure_apply, hx]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- **Lemma 2 (`lem:vijya2`)**: under adaptive monotonicity and adaptive submodularity for
nonnegative `(f, p)`,
`avgCaseOpt ≤ 3 * (hybridPartMatroidPolicy f p part cap).expectedUtility f p`. -/
theorem avgCaseOpt_le_three_mul_hybridPartMatroidPolicy
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf0 : ∀ S φ, 0 ≤ f S φ) (ham : IsAdaptiveMonotone f p) (has : IsAdaptiveSubmodular f p)
    {b : ℕ} {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part)) (cap : Fin b → ℕ) :
    avgCaseOpt (partitionMatroidFamily part cap) f p ≤
      3 * (hybridPartMatroidPolicy f p part cap).expectedUtility f p := by
  obtain ⟨d_star, hd_star, havg_eq⟩ :=
    exists_isFeasibleDetPolicy_avgCaseOpt_eq (empty_mem_partitionMatroidFamily part cap) f p
  have hfeas : (AdaptivePolicy.ofDet d_star).IsFeasiblePolicy
      {S : Finset E | S ⊆ Finset.univ.biUnion part ∧ ∀ z : Fin b, (S ∩ part z).card ≤ cap z}
      p :=
    isFeasiblePolicy_ofDet_iff.mpr (isFeasibleDetPolicy_iff.mpr fun φ hφ ↦
      mem_partitionMatroidFamily_iff.mp ((isFeasibleDetPolicy_iff.mp hd_star) φ hφ))
  have hf_empty := emptyExpected_nonneg p fun φ ↦ hf0 ∅ φ
  have hcap2 : ∀ z : Fin b, (cap z : ℝ) ≤ 2 * (((cap z + 1) / 2 : ℕ) : ℝ) := fun z ↦
    by exact_mod_cast (by omega : cap z ≤ 2 * ((cap z + 1) / 2))
  have hblock := expectedUtility_le_one_add_mul_blockGreedyDet has ham hf_empty hdisj cap
    (fun z ↦ (cap z + 1) / 2) (α := 2) (by norm_num) hcap2 hfeas
  have hconcat :
      (AdaptivePolicy.ofDet
        (blockGreedyDet f p part (fun z ↦ (cap z + 1) / 2))).expectedUtility f p ≤
        (hybridPartMatroidPolicy f p part cap).expectedUtility f p := by
    rw [hybridPartMatroidPolicy_def, hybridPartMatroidDet_def, expectedUtility_ofDet_concat,
      avgPartMatroidGreedyDet_def]
    exact ham.expectedUtility_le_concat_right _ _
  rw [havg_eq] at hblock; linarith

/-- **Theorem 5 (`thm:5`, division-free form)**: for all `cap : Fin b → ℕ` (with `1 ≤ b`), under
worst-case monotonicity, worst-case submodularity, adaptive submodularity, minimal dependency, and
nonnegativity of `f`, `hybridPartMatroidPolicy f p part cap` achieves both the worst-case and
average-case bounds with ratio `γ / (γ + 1)` (`γ = partitionGamma hb cap`). -/
theorem hybridPartMatroidPolicy_div_free_bound
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf0 : ∀ S φ, 0 ≤ f S φ) (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (has : IsAdaptiveSubmodular f p) (hmd : IsMinimalDependent f p)
    {b : ℕ} (hb : 1 ≤ b) {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part))
    (cap : Fin b → ℕ) :
    (partitionGamma hb cap / (partitionGamma hb cap + 1)) *
        worstCaseOpt (partitionMatroidFamily part cap) f p ≤
      worstCaseUtility f p (hybridPartMatroidPolicy f p part cap) ∧
    (partitionGamma hb cap / (partitionGamma hb cap + 1)) *
        avgCaseOpt (partitionMatroidFamily part cap) f p ≤
      (hybridPartMatroidPolicy f p part cap).expectedUtility f p := by
  let γ := partitionGamma hb cap
  have hγ_nn := partitionGamma_nonneg hb cap
  have hden : 0 < γ + 1 := by linarith
  constructor
  · by_cases hcap : ∀ z : Fin b, 2 ≤ cap z
    · have hγ_pos : 0 < γ := (partitionGamma_pos_iff hb).mpr hcap
      have hlem1 := worstCaseOpt_le_hybridPartMatroidPolicy hf0 hwm hws hmd hb hdisj hcap
      have hcancel : (γ / (γ + 1)) * (1 + 1 / γ) = 1 := by
        field_simp [hγ_pos.ne', hden.ne']
      calc (γ / (γ + 1)) * worstCaseOpt (partitionMatroidFamily part cap) f p
          ≤ (γ / (γ + 1)) * ((1 + 1 / γ) *
              worstCaseUtility f p (hybridPartMatroidPolicy f p part cap)) :=
            mul_le_mul_of_nonneg_left hlem1 (div_nonneg hγ_nn hden.le)
        _ = ((γ / (γ + 1)) * (1 + 1 / γ)) *
              worstCaseUtility f p (hybridPartMatroidPolicy f p part cap) := by ring
        _ = worstCaseUtility f p (hybridPartMatroidPolicy f p part cap) := by
            rw [hcancel, one_mul]
    · have hγ0 : γ = 0 := by
        by_contra hne
        exact hcap ((partitionGamma_pos_iff hb).mp (lt_of_le_of_ne hγ_nn (Ne.symm hne)))
      simp only [γ] at hγ0; rw [hγ0, zero_div, zero_mul]
      exact worstCaseUtility_nonneg hf0 p _
  · have hlem2 :=
      avgCaseOpt_le_three_mul_hybridPartMatroidPolicy hf0 hwm.isAdaptiveMonotone has hdisj cap
    have havg_nn := avgCaseOpt_nonneg (empty_mem_partitionMatroidFamily part cap) hf0 p
    calc (γ / (γ + 1)) * avgCaseOpt (partitionMatroidFamily part cap) f p
        ≤ (1 / 3 : ℝ) * avgCaseOpt (partitionMatroidFamily part cap) f p :=
          mul_le_mul_of_nonneg_right (partitionGamma_div_add_one_le_third hb cap) havg_nn
      _ ≤ (hybridPartMatroidPolicy f p part cap).expectedUtility f p := by linarith

/-- **Theorem 5 (`thm:5`, robustness-ratio form)**: when both `worstCaseOpt` and `avgCaseOpt` are
strictly positive, `partitionGamma hb cap / (partitionGamma hb cap + 1)` lower-bounds
`robustnessRatio (partitionMatroidFamily part cap) f p (hybridPartMatroidPolicy f p part cap)`. -/
theorem hybridPartMatroidPolicy_robustnessRatio
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf0 : ∀ S φ, 0 ≤ f S φ) (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (has : IsAdaptiveSubmodular f p) (hmd : IsMinimalDependent f p)
    {b : ℕ} (hb : 1 ≤ b) {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part))
    (cap : Fin b → ℕ)
    (hwcOpt : 0 < worstCaseOpt (partitionMatroidFamily part cap) f p)
    (havgOpt : 0 < avgCaseOpt (partitionMatroidFamily part cap) f p) :
    partitionGamma hb cap / (partitionGamma hb cap + 1) ≤
      robustnessRatio (partitionMatroidFamily part cap) f p
        (hybridPartMatroidPolicy f p part cap) := by
  obtain ⟨hwc, havg⟩ := hybridPartMatroidPolicy_div_free_bound hf0 hwm hws has hmd hb hdisj cap
  rw [robustnessRatio_def, le_min_iff]
  exact ⟨(le_div_iff₀ hwcOpt).mpr hwc, (le_div_iff₀ havgOpt).mpr havg⟩

/-- Covering specialization of Theorem 5 (division-free form) on
`{S : Finset E | ∀ z : Fin b, (S ∩ part z).card ≤ cap z}`. -/
theorem hybridPartMatroidPolicy_div_free_bound_of_cover
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf0 : ∀ S φ, 0 ≤ f S φ) (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (has : IsAdaptiveSubmodular f p) (hmd : IsMinimalDependent f p)
    {b : ℕ} (hb : 1 ≤ b) {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part))
    (hcov : Finset.univ.biUnion part = Finset.univ) (cap : Fin b → ℕ) :
    (partitionGamma hb cap / (partitionGamma hb cap + 1)) *
        worstCaseOpt {S : Finset E | ∀ z : Fin b, (S ∩ part z).card ≤ cap z} f p ≤
      worstCaseUtility f p (hybridPartMatroidPolicy f p part cap) ∧
    (partitionGamma hb cap / (partitionGamma hb cap + 1)) *
        avgCaseOpt {S : Finset E | ∀ z : Fin b, (S ∩ part z).card ≤ cap z} f p ≤
      (hybridPartMatroidPolicy f p part cap).expectedUtility f p := by
  rw [← partitionMatroidFamily_eq_of_cover hcov cap]
  exact hybridPartMatroidPolicy_div_free_bound hf0 hwm hws has hmd hb hdisj cap

/-- Covering specialization of Theorem 5 (robustness-ratio form) on
`{S : Finset E | ∀ z : Fin b, (S ∩ part z).card ≤ cap z}`. -/
theorem hybridPartMatroidPolicy_robustnessRatio_of_cover
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf0 : ∀ S φ, 0 ≤ f S φ) (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (has : IsAdaptiveSubmodular f p) (hmd : IsMinimalDependent f p)
    {b : ℕ} (hb : 1 ≤ b) {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part))
    (hcov : Finset.univ.biUnion part = Finset.univ) (cap : Fin b → ℕ)
    (hwcOpt : 0 < worstCaseOpt {S : Finset E | ∀ z : Fin b, (S ∩ part z).card ≤ cap z} f p)
    (havgOpt : 0 < avgCaseOpt {S : Finset E | ∀ z : Fin b, (S ∩ part z).card ≤ cap z} f p) :
    partitionGamma hb cap / (partitionGamma hb cap + 1) ≤
      robustnessRatio {S : Finset E | ∀ z : Fin b, (S ∩ part z).card ≤ cap z} f p
        (hybridPartMatroidPolicy f p part cap) := by
  rw [← partitionMatroidFamily_eq_of_cover hcov cap] at hwcOpt havgOpt ⊢
  exact hybridPartMatroidPolicy_robustnessRatio hf0 hwm hws has hmd hb hdisj cap hwcOpt havgOpt

end MainTheorems

section Asymptotics

/-- Quantitative `1/3` asymptotics for Theorem 5: whenever `2 ≤ m` and `m ≤ cap z` for every block
`z : Fin b`,
`1 / 3 - 1 / (3 * (m : ℝ)) ≤ partitionGamma hb cap / (partitionGamma hb cap + 1) ≤ 1 / 3`. -/
theorem partitionGamma_div_add_one_bounds {b : ℕ} (hb : 1 ≤ b) {cap : Fin b → ℕ}
    {m : ℕ} (hm : 2 ≤ m) (hcap : ∀ z : Fin b, m ≤ cap z) :
    1 / 3 - 1 / (3 * (m : ℝ)) ≤ partitionGamma hb cap / (partitionGamma hb cap + 1) ∧
      partitionGamma hb cap / (partitionGamma hb cap + 1) ≤ 1 / 3 := by
  refine ⟨?_, partitionGamma_div_add_one_le_third hb cap⟩
  obtain ⟨z, hz⟩ := exists_partitionGamma_eq hb cap
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hcz_ge_m : (m : ℝ) ≤ cap z := by exact_mod_cast hcap z
  have hm_pos : (0 : ℝ) < m := by linarith
  have hcz_pos : (0 : ℝ) < cap z := by linarith
  have hreal : (cap z : ℝ) - 1 ≤ 2 * ((cap z / 2 : ℕ) : ℝ) := by
    have h1 : (cap z : ℝ) ≤ 2 * ((cap z / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by have := hcap z; omega : cap z ≤ 2 * (cap z / 2) + 1)
    linarith
  let L : ℝ := ((m : ℝ) - 1) / (2 * m)
  have hγ_lower : L ≤ partitionGamma hb cap := by
    rw [hz]
    have hstep1 : L ≤ ((cap z : ℝ) - 1) / (2 * cap z) := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * m) (by linarith : (0 : ℝ) < 2 * cap z)]
      nlinarith
    have hstep2 : ((cap z : ℝ) - 1) / (2 * cap z) ≤ ((cap z / 2 : ℕ) : ℝ) / cap z := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * cap z) hcz_pos]; nlinarith
    exact hstep1.trans hstep2
  have h3m_pos : 0 < 3 * (m : ℝ) := by linarith
  have h3m1_pos : 0 < 3 * (m : ℝ) - 1 := by linarith
  have h_mono : L / (L + 1) ≤ partitionGamma hb cap / (partitionGamma hb cap + 1) := by
    have hγ_nn := partitionGamma_nonneg hb cap
    have hL_nn : 0 ≤ L := div_nonneg (by linarith) (by linarith)
    rw [div_le_div_iff₀ (by linarith : 0 < L + 1) (by linarith : 0 < partitionGamma hb cap + 1)]
    nlinarith
  have hL_frac : L / (L + 1) = ((m : ℝ) - 1) / (3 * m - 1) := by
    dsimp [L]; field_simp [hm_pos.ne', h3m1_pos.ne']; ring
  have h_step : 1 / 3 - 1 / (3 * (m : ℝ)) ≤ ((m : ℝ) - 1) / (3 * m - 1) := by
    have hrew : 1 / 3 - 1 / (3 * (m : ℝ)) = ((m : ℝ) - 1) / (3 * m) := by
      field_simp [hm_pos.ne']
    rw [hrew, div_le_div_iff₀ h3m_pos h3m1_pos]
    have hm1 : 0 ≤ (m : ℝ) - 1 := by linarith
    nlinarith
  exact h_step.trans (hL_frac ▸ h_mono)

/-- As `min_z cap i z → ∞`,
`partitionGamma hb (cap i) / (partitionGamma hb (cap i) + 1) → 1 / 3`. -/
theorem tendsto_partitionGamma_div_add_one {ι : Type*} {l : Filter ι}
    {b : ℕ} (hb : 1 ≤ b) (cap : ι → Fin b → ℕ)
    (hlim : ∀ z : Fin b, Filter.Tendsto (fun i ↦ cap i z) l Filter.atTop) :
    Filter.Tendsto
      (fun i ↦ partitionGamma hb (cap i) / (partitionGamma hb (cap i) + 1)) l
      (nhds (1 / 3 : ℝ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε
  let m : ℕ := max 2 (m₀ + 1)
  have hm_lt : 1 / (3 * (m : ℝ)) < ε := by
    have hm_ge : (m₀ + 1 : ℝ) ≤ m := by exact_mod_cast le_max_right 2 (m₀ + 1)
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hm₀
  refine (Filter.eventually_all.mpr fun z ↦
    (Filter.tendsto_atTop.mp (hlim z)) m).mono fun i hi ↦ ?_
  obtain ⟨hlo, hhi⟩ := partitionGamma_div_add_one_bounds hb (le_max_left 2 (m₀ + 1)) hi
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end Asymptotics

end GammaAndMainTheorems

section ErrataCounterexamples

/-! ### Two rigorous `README.md#formalization-notes` counterexamples on `Fin 2` and `Bool` -/

private lemma finTwo_eq_zero_or_one (e : Fin 2) : e = 0 ∨ e = 1 := by
  match e with | ⟨0, _⟩ => exact Or.inl rfl | ⟨1, _⟩ => exact Or.inr rfl

private def boolPairToFinTwo (q : Bool × Bool) : Fin 2 → Bool :=
  fun i ↦ if i = 0 then q.1 else q.2

private def boolPairEquivFinTwo : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun := boolPairToFinTwo
  invFun φ := (φ 0, φ 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv φ := by funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private lemma sum_finTwo_bool {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    ∑ φ : Fin 2 → Bool, g φ =
      g (boolPairToFinTwo (false, false)) + g (boolPairToFinTwo (false, true)) +
      g (boolPairToFinTwo (true, false)) + g (boolPairToFinTwo (true, true)) := by
  rw [← boolPairEquivFinTwo.sum_comp]
  simp only [boolPairEquivFinTwo, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  ac_rfl

private noncomputable def uniformFinTwoPMF : PMF (Fin 2 → Bool) :=
  PMF.ofFintype (fun _ ↦ ((4⁻¹ : ℝ≥0) : ℝ≥0∞)) (by rw [sum_finTwo_bool]; norm_cast; norm_num)

private lemma uniformFinTwoPMF_toReal (φ : Fin 2 → Bool) :
    (uniformFinTwoPMF φ).toReal = 1 / 4 := by simp [uniformFinTwoPMF]

private lemma mem_support_uniformFinTwoPMF (φ : Fin 2 → Bool) :
    φ ∈ uniformFinTwoPMF.support := by rw [PMF.mem_support_iff]; simp [uniformFinTwoPMF]

private lemma sub_singleton_finTwo {a : Fin 2} {η : PartialRealization (Fin 2) Bool}
    (ha : η.dom ⊆ {a}) :
    η = ⊥ ∨ ∃ o : Bool, η = PartialRealization.ofRestrict {a} (fun _ ↦ o) := by
  by_cases hm : a ∈ η.dom
  · refine Or.inr ⟨η.val ⟨a, hm⟩, PartialRealization.eq_of_dom_eq
      (Finset.Subset.antisymm ha (Finset.singleton_subset_iff.mpr hm)) fun x ↦ ?_⟩
    rw [show x = ⟨a, hm⟩ from Subtype.ext (Finset.mem_singleton.mp (ha x.2)),
      PartialRealization.val_ofRestrict]
  · exact Or.inl (PartialRealization.eq_of_le_of_dom_subset bot_le fun x hx ↦
      False.elim (hm (Finset.mem_singleton.mp (ha hx) ▸ hx))).symm

/-- **Errata Counterexample (a)**: if the partition-matroid definition omits `I ⊆ ⋃ z, part z`
(or `⋃ z, part z = Finset.univ`) as in `FINAL.tex:628`, then even with `2 ≤ cap z` (`b = 1`,
`part 0 = {0}`, `cap 0 = 2`), a nonnegative, worst-case monotone, worst-case submodular,
adaptive submodular, minimally dependent instance `(f, p)` on `Fin 2`/`Bool` yields
`worstCaseUtility f p π^m = 0` and `(π^m).expectedUtility f p = 0`, whereas
`worstCaseOpt ℐ_naive f p = 1` and `avgCaseOpt ℐ_naive f p = 1`. -/
theorem counterexample_noncovering_partitionMatroid :
    let part : Fin 1 → Finset (Fin 2) := fun _ ↦ {0}
    let cap : Fin 1 → ℕ := fun _ ↦ 2
    let ℐ_naive : Set (Finset (Fin 2)) :=
      {I : Finset (Fin 2) | ∀ z : Fin 1, (I ∩ part z).card ≤ cap z}
    ∃ (f : Finset (Fin 2) → (Fin 2 → Bool) → ℝ) (p : PMF (Fin 2 → Bool)),
      (∀ S φ, 0 ≤ f S φ) ∧ IsWorstCaseMonotone f p ∧ IsWorstCaseSubmodular f p ∧
      IsAdaptiveSubmodular f p ∧ IsMinimalDependent f p ∧ Pairwise (Disjoint on part) ∧
      (∀ z : Fin 1, 2 ≤ cap z) ∧
      worstCaseUtility f p (hybridPartMatroidPolicy f p part cap) = 0 ∧
      (hybridPartMatroidPolicy f p part cap).expectedUtility f p = 0 ∧
      worstCaseOpt ℐ_naive f p = 1 ∧ avgCaseOpt ℐ_naive f p = 1 := by
  intro part cap ℐ_naive
  let φ₀ : Fin 2 → Bool := fun _ ↦ true
  let f : Finset (Fin 2) → (Fin 2 → Bool) → ℝ := fun S _ ↦ if (1 : Fin 2) ∈ S then 1 else 0
  let p : PMF (Fin 2 → Bool) := PMF.pure φ₀
  have hf0 : ∀ S φ, 0 ≤ f S φ := fun S φ ↦ by dsimp [f]; split_ifs <;> norm_num
  have hmd : IsMinimalDependent f p :=
    isMinimalDependent_iff_eq_on_support.mpr fun _ _ _ _ _ _ ↦ rfl
  have hcond_eq : ∀ (S : Finset (Fin 2)) {ψ : PartialRealization (Fin 2) Bool},
      0 < probConsistent p ψ → condUtility f p S ψ = if (1 : Fin 2) ∈ S then 1 else 0 := by
    intro S ψ hψ
    obtain ⟨φ, hφ, hcons⟩ := probConsistent_pos_iff.mp hψ
    rw [PMF.support_pure, Set.mem_singleton_iff] at hφ; subst hφ
    rw [condUtility_def, probConsistent_pure, ite_eq_left_iff.mpr fun h ↦ absurd hcons h, div_one,
      Finset.sum_eq_single φ₀]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcons h]; simp [p, f]
    · intro φ' _ hne; simp [p, PMF.pure_apply, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hwc_val : ∀ {ψ : PartialRealization (Fin 2) Bool} (hψ : 0 < probConsistent p ψ)
      {e : Fin 2}, e ∉ ψ.dom → worstCaseMarginal f p e ψ = if e = 1 then 1 else 0 := by
    intro ψ hψ e he
    obtain ⟨φ, hφ, hcons⟩ := probConsistent_pos_iff.mp hψ
    rw [PMF.support_pure, Set.mem_singleton_iff] at hφ; subst hφ
    have hmem : φ₀ e ∈ condOutcomes p e ψ :=
      mem_condOutcomes_iff.mpr ⟨φ₀, by simp [p], hcons, rfl⟩
    have hval : condUtility f p (insert e ψ.dom) (ψ.extend e (φ₀ e)) - condUtility f p ψ.dom ψ =
        if e = 1 then 1 else 0 := by
      rw [hcond_eq (insert e ψ.dom) ((mem_condOutcomes_iff_probConsistent_extend_pos he).mp hmem),
        hcond_eq ψ.dom hψ]
      rcases finTwo_eq_zero_or_one e with rfl | rfl <;> simp [Finset.mem_insert, he]
    rw [worstCaseMarginal_eq_inf' f e hψ]
    refine le_antisymm ((Finset.inf'_le _ hmem).trans hval.le) (Finset.le_inf' _ _ fun o ho ↦ ?_)
    obtain ⟨φ', hφ', _, rfl⟩ := mem_condOutcomes_iff.mp ho
    rw [PMF.support_pure, Set.mem_singleton_iff] at hφ'; rw [hφ']; exact hval.ge
  have hwm : IsWorstCaseMonotone f p := isWorstCaseMonotone_iff.mpr fun ψ hψ e he ↦ by
    rw [hwc_val hψ he]; split_ifs <;> norm_num
  have hws : IsWorstCaseSubmodular f p :=
    isWorstCaseSubmodular_iff.mpr fun ψ ψ' hle hψ' e he' ↦ by
      rw [hwc_val hψ' he', hwc_val (lt_of_lt_of_le hψ' (probConsistent_anti p hle))
        (fun hm ↦ he' ((PartialRealization.dom_mono hle) hm))]
  have has : IsAdaptiveSubmodular f p := isAdaptiveSubmodular_iff.mpr fun ψ ψ' hle hψ' e he' ↦ by
    obtain ⟨φ, hφ, hcons'⟩ := probConsistent_pos_iff.mp hψ'
    rw [PMF.support_pure, Set.mem_singleton_iff] at hφ; subst hφ
    have he : e ∉ ψ.dom := fun hm ↦ he' ((PartialRealization.dom_mono hle) hm)
    rw [condMarginal_pure f φ₀ e hcons', condMarginal_pure f φ₀ e (hcons'.of_le hle)]
    rcases finTwo_eq_zero_or_one e with rfl | rfl
    · have hm' : ((1 : Fin 2) ∈ insert (0 : Fin 2) ψ'.dom) = ((1 : Fin 2) ∈ ψ'.dom) := by simp
      have hm : ((1 : Fin 2) ∈ insert (0 : Fin 2) ψ.dom) = ((1 : Fin 2) ∈ ψ.dom) := by simp
      simp [f, hm', hm]
    · simp [f, he', he]
  have hdisj : Pairwise (Disjoint on part) := fun i j hij ↦
    False.elim (hij (Subsingleton.elim i j))
  have hf_pi_zero : ∀ φ, f ((hybridPartMatroidDet f p part cap).selectedSet φ) φ = 0 := fun φ ↦ by
    have hsub : (hybridPartMatroidDet f p part cap).selectedSet φ ⊆ {0} := by
      rw [hybridPartMatroidDet_def, DetPolicy.selectedSet_concat, wcPartMatroidGreedyDet_def,
        avgPartMatroidGreedyDet_def]
      have hbiU : Finset.univ.biUnion part = ({0} : Finset (Fin 2)) := by simp [part]
      exact Finset.union_subset ((selectedSet_wcBlockGreedyDet_subset f p part _ φ).trans hbiU.le)
        ((selectedSet_blockGreedyDet_subset f p part _ φ).trans hbiU.le)
    have hnot1 : (1 : Fin 2) ∉ (hybridPartMatroidDet f p part cap).selectedSet φ := fun hm ↦ by
      have h0 := hsub hm; simp at h0
    simp [f, hnot1]
  have hwc_pi : worstCaseUtility f p (hybridPartMatroidPolicy f p part cap) = 0 := by
    rw [hybridPartMatroidPolicy_def, worstCaseUtility_ofDet]
    obtain ⟨φ, _, heq⟩ := exists_mem_support_detWorstCaseUtility_eq f p _
    rw [heq, hf_pi_zero]
  have havg_pi : (hybridPartMatroidPolicy f p part cap).expectedUtility f p = 0 := by
    rw [hybridPartMatroidPolicy_def, AdaptivePolicy.expectedUtility_ofDet]; simp [hf_pi_zero]
  have hfeas1 : IsFeasibleDetPolicy ℐ_naive p (DetPolicy.singleton (1 : Fin 2)) :=
    isFeasibleDetPolicy_iff.mpr fun _ _ z ↦ by
      rw [DetPolicy.selectedSet_singleton]
      have hinter : ({1} ∩ part z : Finset (Fin 2)) = ∅ := by decide
      simp [hinter]
  have h0_naive : ∅ ∈ ℐ_naive := fun _ ↦ by simp
  have hwc_opt : worstCaseOpt ℐ_naive f p = 1 := by
    refine le_antisymm (worstCaseOpt_le_of_forall h0_naive fun d _ ↦ ?_)
      ((le_detWorstCaseUtility_iff.mpr fun _ _ ↦ by simp [f]).trans
        (detWorstCaseUtility_le_worstCaseOpt hfeas1))
    obtain ⟨φ, _, heq⟩ := exists_mem_support_detWorstCaseUtility_eq f p d
    rw [heq]; dsimp [f]; split_ifs <;> norm_num
  have havg_opt : avgCaseOpt ℐ_naive f p = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨d, _, heq⟩ := exists_isFeasibleDetPolicy_avgCaseOpt_eq h0_naive f p
      rw [← heq, AdaptivePolicy.expectedUtility_ofDet]
      refine (Finset.sum_le_sum fun φ _ ↦ mul_le_mul_of_nonneg_left
        (by dsimp [f]; split_ifs <;> norm_num : f (d.selectedSet φ) φ ≤ 1)
        ENNReal.toReal_nonneg).trans_eq (by simp [PMF.sum_toReal_eq_one])
    · have h1 :
          (AdaptivePolicy.ofDet (DetPolicy.singleton (1 : Fin 2))).expectedUtility f p = 1 := by
        rw [AdaptivePolicy.expectedUtility_ofDet]; simp [f, PMF.sum_toReal_eq_one]
      exact h1 ▸ expectedUtility_ofDet_le_avgCaseOpt hfeas1
  exact ⟨f, p, hf0, hwm, hws, has, hmd, hdisj, fun _ ↦ le_rfl, hwc_pi, havg_pi, hwc_opt, havg_opt⟩

private noncomputable def errataUnitFun (S : Finset (Fin 2)) (φ : Fin 2 → Bool) : ℝ :=
  (if (0 : Fin 2) ∈ S ∧ φ 0 = true then 1 else 0) + (if (1 : Fin 2) ∈ S then (1 / 5 : ℝ) else 0)

private lemma errataUnitFun_nonneg (S : Finset (Fin 2)) (φ : Fin 2 → Bool) :
    0 ≤ errataUnitFun S φ := by
  dsimp only [errataUnitFun]; refine add_nonneg ?_ ?_ <;> split_ifs <;> norm_num

private lemma errataUnitFun_isMinimalDependent :
    IsMinimalDependent errataUnitFun uniformFinTwoPMF :=
  isMinimalDependent_iff_eq_on_support.mpr fun S _ _ _ _ hag ↦ by
    dsimp only [errataUnitFun]; by_cases h0 : (0 : Fin 2) ∈ S <;> simp [h0, hag]

private lemma errataUnitFun_condUtility_eq (S : Finset (Fin 2))
    {ψ : PartialRealization (Fin 2) Bool} (h0 : 0 ∉ ψ.dom) :
    condUtility errataUnitFun uniformFinTwoPMF S ψ =
      (if (0 : Fin 2) ∈ S then (1 / 2 : ℝ) else 0) +
        (if (1 : Fin 2) ∈ S then (1 / 5 : ℝ) else 0) := by
  have hsub : ψ.dom ⊆ {1} := fun x hx ↦ by
    rcases finTwo_eq_zero_or_one x with rfl | rfl
    · exact False.elim (h0 hx)
    · exact Finset.mem_singleton.mpr rfl
  rcases sub_singleton_finTwo hsub with rfl | ⟨o, rfl⟩
  · rw [condUtility_def, probConsistent_bot, div_one, sum_finTwo_bool]
    simp only [PartialRealization.bot_consistentWith, ↓reduceIte, uniformFinTwoPMF_toReal,
      errataUnitFun, boolPairToFinTwo]
    by_cases h0S : (0 : Fin 2) ∈ S <;> by_cases h1S : (1 : Fin 2) ∈ S <;>
      simp [h0S, h1S] <;> norm_num
  · rw [condUtility_def, probConsistent_def, sum_finTwo_bool, sum_finTwo_bool]
    simp only [PartialRealization.ofRestrict_consistentWith_iff, Finset.mem_singleton,
      forall_eq, uniformFinTwoPMF_toReal, errataUnitFun, boolPairToFinTwo]
    cases o <;> by_cases h0S : (0 : Fin 2) ∈ S <;> by_cases h1S : (1 : Fin 2) ∈ S <;>
      simp [h0S, h1S] <;> norm_num

private lemma errataUnitFun_condMarginal_eq {ψ : PartialRealization (Fin 2) Bool}
    (hψ : 0 < probConsistent uniformFinTwoPMF ψ) {e : Fin 2} (he : e ∉ ψ.dom) :
    condMarginal errataUnitFun uniformFinTwoPMF e ψ =
      if e = 0 then (1 / 2 : ℝ) else (1 / 5 : ℝ) := by
  rcases finTwo_eq_zero_or_one e with rfl | rfl
  · have hsub : ψ.dom ⊆ {1} := fun x hx ↦ by
      rcases finTwo_eq_zero_or_one x with rfl | rfl
      · exact False.elim (he hx)
      · exact Finset.mem_singleton.mpr rfl
    rcases sub_singleton_finTwo hsub with rfl | ⟨o, rfl⟩
    · rw [condMarginal_bot, singletonExpected_def, emptyExpected_def, sum_finTwo_bool,
        sum_finTwo_bool]
      simp [uniformFinTwoPMF_toReal, errataUnitFun, boolPairToFinTwo]; norm_num
    · rw [condMarginal_def, probConsistent_def, sum_finTwo_bool, sum_finTwo_bool]
      simp only [PartialRealization.ofRestrict_consistentWith_iff, Finset.mem_singleton,
        forall_eq, PartialRealization.dom_ofRestrict, uniformFinTwoPMF_toReal, errataUnitFun,
        boolPairToFinTwo]
      cases o <;> simp <;> norm_num
  · have hdiff : ∀ φ : Fin 2 → Bool,
        errataUnitFun (insert (1 : Fin 2) ψ.dom) φ - errataUnitFun ψ.dom φ = 1 / 5 := fun φ ↦ by
      have h0 : ((0 : Fin 2) ∈ insert (1 : Fin 2) ψ.dom ↔ (0 : Fin 2) ∈ ψ.dom) := by
        simp [Finset.mem_insert]
      dsimp only [errataUnitFun]; simp [h0, he]
    rw [condMarginal_def]; simp_rw [hdiff]
    have hnum : (∑ φ : Fin 2 → Bool,
        if ψ.ConsistentWith φ then (uniformFinTwoPMF φ).toReal * (1 / 5 : ℝ) else 0) =
        probConsistent uniformFinTwoPMF ψ * (1 / 5 : ℝ) := by
      rw [probConsistent_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun φ _ ↦ by split_ifs <;> ring
    rw [hnum, mul_div_cancel_left₀ _ hψ.ne']; simp

private lemma errataUnitFun_worstCaseMarginal_eq {ψ : PartialRealization (Fin 2) Bool}
    (hψ : 0 < probConsistent uniformFinTwoPMF ψ) {e : Fin 2} (he : e ∉ ψ.dom) :
    worstCaseMarginal errataUnitFun uniformFinTwoPMF e ψ = if e = 0 then 0 else (1 / 5 : ℝ) := by
  rcases finTwo_eq_zero_or_one e with rfl | rfl
  · have hsub : ψ.dom ⊆ {1} := fun x hx ↦ by
      rcases finTwo_eq_zero_or_one x with rfl | rfl
      · exact False.elim (he hx)
      · exact Finset.mem_singleton.mpr rfl
    have hmem_o : ∀ b : Bool, b ∈ condOutcomes uniformFinTwoPMF 0 ψ := fun b ↦ by
      rcases sub_singleton_finTwo hsub with rfl | ⟨o, rfl⟩
      · exact mem_condOutcomes_iff.mpr ⟨boolPairToFinTwo (b, false),
          mem_support_uniformFinTwoPMF _, PartialRealization.bot_consistentWith _, rfl⟩
      · refine mem_condOutcomes_iff.mpr ⟨boolPairToFinTwo (b, o),
          mem_support_uniformFinTwoPMF _, ?_, rfl⟩
        rw [PartialRealization.ofRestrict_consistentWith_iff]
        intro x hx; rw [Finset.mem_singleton.mp hx]; rfl
    have hval_o : ∀ b : Bool,
        condUtility errataUnitFun uniformFinTwoPMF (insert 0 ψ.dom) (ψ.extend 0 b) -
          condUtility errataUnitFun uniformFinTwoPMF ψ.dom ψ = if b = true then 1 else 0 := by
      intro b
      obtain ⟨φb, hφb, hconsb⟩ := probConsistent_pos_iff.mp
        ((mem_condOutcomes_iff_probConsistent_extend_pos he).mp (hmem_o b))
      have hφb0 : φb 0 = b := ((PartialRealization.extend_consistentWith_iff he).mp hconsb).2
      have hdomb : (ψ.extend 0 b).dom = insert 0 ψ.dom := PartialRealization.dom_extend ψ 0 b
      rw [← hdomb, errataUnitFun_isMinimalDependent.condUtility_eq hφb hconsb, hdomb,
        errataUnitFun_condUtility_eq ψ.dom he]
      dsimp only [errataUnitFun]
      have h1 : ((1 : Fin 2) ∈ insert (0 : Fin 2) ψ.dom ↔ (1 : Fin 2) ∈ ψ.dom) := by
        simp [Finset.mem_insert]
      by_cases h1ψ : (1 : Fin 2) ∈ ψ.dom
      · cases b <;> simp [hφb0, h1, h1ψ, he]
      · cases b <;> simp [hφb0, h1, h1ψ, he]
    rw [worstCaseMarginal_eq_inf' errataUnitFun 0 hψ]
    refine le_antisymm ((Finset.inf'_le _ (hmem_o false)).trans (by rw [hval_o false]; simp))
      (Finset.le_inf' _ _ fun b _ ↦ ?_)
    rw [hval_o b]; cases b <;> simp
  · have hval : ∀ o ∈ condOutcomes uniformFinTwoPMF 1 ψ,
        condUtility errataUnitFun uniformFinTwoPMF (insert 1 ψ.dom) (ψ.extend 1 o) -
          condUtility errataUnitFun uniformFinTwoPMF ψ.dom ψ = (1 / 5 : ℝ) := fun o ho ↦ by
      obtain ⟨φo, hφo, hconso⟩ := probConsistent_pos_iff.mp
        ((mem_condOutcomes_iff_probConsistent_extend_pos he).mp ho)
      obtain ⟨φ, hφ, hcons⟩ := probConsistent_pos_iff.mp hψ
      have hdomo : (ψ.extend 1 o).dom = insert 1 ψ.dom := PartialRealization.dom_extend ψ 1 o
      rw [← hdomo, errataUnitFun_isMinimalDependent.condUtility_eq hφo hconso,
        errataUnitFun_isMinimalDependent.condUtility_eq hφ hcons, hdomo]
      have h0 : ((0 : Fin 2) ∈ insert (1 : Fin 2) ψ.dom ↔ (0 : Fin 2) ∈ ψ.dom) := by
        simp [Finset.mem_insert]
      have hcons' := (PartialRealization.extend_consistentWith_iff he).mp hconso
      have hag0 : (0 : Fin 2) ∈ ψ.dom → φo 0 = φ 0 := fun h0ψ ↦
        (hcons'.1 ⟨0, h0ψ⟩).symm.trans (hcons ⟨0, h0ψ⟩)
      dsimp only [errataUnitFun]
      by_cases h0ψ : (0 : Fin 2) ∈ ψ.dom <;> simp [h0, h0ψ, hag0, he]
    rw [worstCaseMarginal_eq_inf' errataUnitFun 1 hψ]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun o ho ↦ (hval o ho).ge.trans (by norm_num))
    obtain ⟨o, ho⟩ := condOutcomes_nonempty (p := uniformFinTwoPMF) 1 hψ
    exact (Finset.inf'_le _ ho).trans (by rw [hval o ho]; simp)

/-- **Errata Counterexample (b)**: on the genuine covering partition matroid instance `E = Fin 2`,
`O = Bool`, `b = 1`, `part 0 = Finset.univ`, `cap 0 = 1`, there exist `(f, p)` satisfying
nonnegativity, `IsWorstCaseMonotone`, `IsWorstCaseSubmodular`, `IsAdaptiveSubmodular`, and
`IsMinimalDependent` such that `wcPartMatroidGreedyDet` selects `∅`, `avgPartMatroidGreedyDet`
selects `{0}`, `worstCaseUtility f p (hybridPartMatroidPolicy f p part cap) = 0`, and
`worstCaseOpt (partitionMatroidFamily part cap) f p = 1 / 5 > 0`, so no constant `C : ℝ` can
satisfy `worstCaseOpt ≤ C * worstCaseUtility` when `cap 0 = 1`. -/
theorem counterexample_lemma_one_unit_capacity :
    let part : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ
    let cap : Fin 1 → ℕ := fun _ ↦ 1
    ∃ (f : Finset (Fin 2) → (Fin 2 → Bool) → ℝ) (p : PMF (Fin 2 → Bool)),
      (∀ S φ, 0 ≤ f S φ) ∧ IsWorstCaseMonotone f p ∧ IsWorstCaseSubmodular f p ∧
      IsAdaptiveSubmodular f p ∧ IsMinimalDependent f p ∧ Pairwise (Disjoint on part) ∧
      Finset.univ.biUnion part = Finset.univ ∧
      (∀ φ, (wcPartMatroidGreedyDet f p part cap).selectedSet φ = ∅) ∧
      (∀ φ, (avgPartMatroidGreedyDet f p part cap).selectedSet φ = {0}) ∧
      worstCaseUtility f p (hybridPartMatroidPolicy f p part cap) = 0 ∧
      worstCaseOpt (partitionMatroidFamily part cap) f p = 1 / 5 ∧
      ∀ C : ℝ, ¬ (worstCaseOpt (partitionMatroidFamily part cap) f p ≤
        C * worstCaseUtility f p (hybridPartMatroidPolicy f p part cap)) := by
  intro part cap
  have hwm : IsWorstCaseMonotone errataUnitFun uniformFinTwoPMF :=
    isWorstCaseMonotone_iff.mpr fun ψ hψ e he ↦ by
      rw [errataUnitFun_worstCaseMarginal_eq hψ he]; split_ifs <;> norm_num
  have hws : IsWorstCaseSubmodular errataUnitFun uniformFinTwoPMF :=
    isWorstCaseSubmodular_iff.mpr fun ψ ψ' hle hψ' e he' ↦ by
      rw [errataUnitFun_worstCaseMarginal_eq hψ' he', errataUnitFun_worstCaseMarginal_eq
        (lt_of_lt_of_le hψ' (probConsistent_anti uniformFinTwoPMF hle))
        (fun hm ↦ he' ((PartialRealization.dom_mono hle) hm))]
  have has : IsAdaptiveSubmodular errataUnitFun uniformFinTwoPMF :=
    isAdaptiveSubmodular_iff.mpr fun ψ ψ' hle hψ' e he' ↦ by
      rw [errataUnitFun_condMarginal_eq hψ' he', errataUnitFun_condMarginal_eq
        (lt_of_lt_of_le hψ' (probConsistent_anti uniformFinTwoPMF hle))
        (fun hm ↦ he' ((PartialRealization.dom_mono hle) hm))]
  have hdisj : Pairwise (Disjoint on part) := fun i j hij ↦
    False.elim (hij (Subsingleton.elim i j))
  have hcov : Finset.univ.biUnion part = (Finset.univ : Finset (Fin 2)) := by simp [part]
  have hwc_empty : ∀ φ,
      (wcPartMatroidGreedyDet errataUnitFun uniformFinTwoPMF part cap).selectedSet φ = ∅ :=
    fun φ ↦ by
      have hcard := card_selectedSet_inter_wcBlockGreedyDet_le errataUnitFun uniformFinTwoPMF
        hdisj (fun z ↦ cap z / 2) φ 0
      rw [show part 0 = Finset.univ from rfl, Finset.inter_univ, show cap 0 / 2 = 0 by simp [cap],
        Nat.le_zero] at hcard
      rw [wcPartMatroidGreedyDet_def]; exact Finset.card_eq_zero.mp hcard
  have havg_sing0 : ∀ φ,
      (avgPartMatroidGreedyDet errataUnitFun uniformFinTwoPMF part cap).selectedSet φ = {0} := by
    let d := avgPartMatroidGreedyDet errataUnitFun uniformFinTwoPMF part cap
    have hcard : ∀ φ, (d.selectedSet φ).card ≤ 1 := fun φ ↦ by
      have hc := card_selectedSet_inter_blockGreedyDet_le errataUnitFun uniformFinTwoPMF hdisj
        (fun z ↦ (cap z + 1) / 2) φ 0
      simpa [d, avgPartMatroidGreedyDet_def, part, cap] using hc
    have hbound : (1 / 4 : ℝ) ≤ (AdaptivePolicy.ofDet d).expectedUtility errataUnitFun
        uniformFinTwoPMF := by
      have hfeas0 : (AdaptivePolicy.ofDet (DetPolicy.singleton (0 : Fin 2))).IsFeasiblePolicy
          {S : Finset (Fin 2) | S ⊆ Finset.univ.biUnion part ∧ ∀ z, (S ∩ part z).card ≤ cap z}
          uniformFinTwoPMF :=
        isFeasiblePolicy_ofDet_iff.mpr (isFeasibleDetPolicy_iff.mpr fun _ _ ↦ by
          simp [part, cap, DetPolicy.selectedSet_singleton])
      have hex0 : (AdaptivePolicy.ofDet (DetPolicy.singleton (0 : Fin 2))).expectedUtility
          errataUnitFun uniformFinTwoPMF = 1 / 2 := by
        rw [AdaptivePolicy.expectedUtility_ofDet, sum_finTwo_bool]
        simp [DetPolicy.selectedSet_singleton, uniformFinTwoPMF_toReal, errataUnitFun,
          boolPairToFinTwo]; norm_num
      have hf_empty := emptyExpected_nonneg (f := errataUnitFun) uniformFinTwoPMF
        fun φ ↦ errataUnitFun_nonneg ∅ φ
      have hb := expectedUtility_le_one_add_mul_blockGreedyDet has hwm.isAdaptiveMonotone hf_empty
        hdisj cap (fun z ↦ (cap z + 1) / 2) (α := 1) zero_le_one (fun _ ↦ by simp [cap]) hfeas0
      rw [hex0] at hb
      change 1 / 2 ≤ (1 + 1) * (AdaptivePolicy.ofDet d).expectedUtility _ _ at hb
      linarith
    have hroot0 : ∃ next, d.tree = .pick 0 next := by
      cases htree : d.tree with
      | done =>
        have hzero :
            (AdaptivePolicy.ofDet d).expectedUtility errataUnitFun uniformFinTwoPMF = 0 := by
          rw [AdaptivePolicy.expectedUtility_ofDet]
          simp [DetPolicy.selectedSet_def, htree, errataUnitFun]
        linarith
      | pick e next =>
        rcases finTwo_eq_zero_or_one e with rfl | rfl
        · exact ⟨next, rfl⟩
        · exfalso
          have hsel1 : ∀ φ, d.selectedSet φ = {1} := fun φ ↦ by
            have hmem1 : (1 : Fin 2) ∈ d.selectedSet φ := by
              rw [DetPolicy.selectedSet_def, htree, DetTree.mem_selectedSet_pick_iff]
              exact Or.inl rfl
            exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem1, fun x hx ↦
              Finset.card_le_one.mp (hcard φ) x hx 1 hmem1⟩
          have hval1 : (AdaptivePolicy.ofDet d).expectedUtility errataUnitFun uniformFinTwoPMF =
              1 / 5 := by
            rw [AdaptivePolicy.expectedUtility_ofDet]; simp_rw [hsel1]; rw [sum_finTwo_bool]
            simp [uniformFinTwoPMF_toReal, errataUnitFun, boolPairToFinTwo]; norm_num
          linarith
    obtain ⟨next, htree⟩ := hroot0
    intro φ
    have hmem0 : (0 : Fin 2) ∈ d.selectedSet φ := by
      rw [DetPolicy.selectedSet_def, htree, DetTree.mem_selectedSet_pick_iff]; exact Or.inl rfl
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem0, fun x hx ↦
      Finset.card_le_one.mp (hcard φ) x hx 0 hmem0⟩
  have hwc_pi :
      worstCaseUtility errataUnitFun uniformFinTwoPMF
        (hybridPartMatroidPolicy errataUnitFun uniformFinTwoPMF part cap) = 0 := by
    rw [hybridPartMatroidPolicy_def, worstCaseUtility_ofDet]
    have hsel : ∀ φ,
        (hybridPartMatroidDet errataUnitFun uniformFinTwoPMF part cap).selectedSet φ = {0} :=
      fun φ ↦ by
        rw [hybridPartMatroidDet_def, DetPolicy.selectedSet_concat, hwc_empty φ, havg_sing0 φ,
          Finset.empty_union]
    refine le_antisymm ?_ (detWorstCaseUtility_nonneg errataUnitFun_nonneg _ _)
    have hle := detWorstCaseUtility_le errataUnitFun
      (hybridPartMatroidDet errataUnitFun uniformFinTwoPMF part cap)
      (mem_support_uniformFinTwoPMF (fun _ ↦ false))
    rw [hsel] at hle; simpa [errataUnitFun] using hle
  have hwc_opt :
      worstCaseOpt (partitionMatroidFamily part cap) errataUnitFun uniformFinTwoPMF = 1 / 5 := by
    refine le_antisymm ?_ ?_
    · refine worstCaseOpt_le_of_forall (empty_mem_partitionMatroidFamily part cap) fun d hd ↦ ?_
      have hmem :=
        (isFeasibleDetPolicy_iff.mp hd) (fun _ ↦ false) (mem_support_uniformFinTwoPMF _)
      have hcard : (d.selectedSet (fun _ ↦ false)).card ≤ 1 := by
        simpa [part, cap] using (mem_partitionMatroidFamily_iff.mp hmem).2 0
      refine (detWorstCaseUtility_le errataUnitFun d
        (mem_support_uniformFinTwoPMF (fun _ ↦ false))).trans ?_
      by_cases h1 : (1 : Fin 2) ∈ d.selectedSet (fun _ ↦ false)
      · have h0 : (0 : Fin 2) ∉ d.selectedSet (fun _ ↦ false) := fun h0 ↦
          zero_ne_one (Finset.card_le_one.mp hcard 0 h0 1 h1)
        simp [errataUnitFun, h0, h1]
      · simp [errataUnitFun, h1]
    · have hfeas1 : IsFeasibleDetPolicy (partitionMatroidFamily part cap) uniformFinTwoPMF
          (DetPolicy.singleton (1 : Fin 2)) :=
        isFeasibleDetPolicy_iff.mpr fun _ _ ↦ by
          rw [mem_partitionMatroidFamily_iff, DetPolicy.selectedSet_singleton]; simp [part, cap]
      refine (le_detWorstCaseUtility_iff.mpr fun _ _ ↦ ?_).trans
        (detWorstCaseUtility_le_worstCaseOpt hfeas1)
      simp [DetPolicy.selectedSet_singleton, errataUnitFun]
  refine ⟨errataUnitFun, uniformFinTwoPMF, errataUnitFun_nonneg, hwm, hws, has,
    errataUnitFun_isMinimalDependent, hdisj, hcov, hwc_empty, havg_sing0, hwc_pi, hwc_opt,
    fun C hC ↦ ?_⟩
  rw [hwc_opt, hwc_pi, mul_zero] at hC; norm_num at hC

end ErrataCounterexamples

end Papers.arxiv_2107_11333
