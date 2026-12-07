module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajad Khodadadian, Mohamed Nafea, AmirEmad
   Ghassami, Negar Kiyavash, "Information Theoretic Measures for Fairness-aware Feature
   Selection", arXiv:2106.00772 (v2), https://arxiv.org/abs/2106.00772. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.Faithfulness
public import Papers.arxiv_2106_00772.MutualInfoCalculus

/-!
# Fairness Causal DAG Model, d-Separation Characterizations, and Conditional Independence Bridge

This module formalizes the causal graphical model $A \to X^n \to Y$ of Section 2.2, the Pearl
d-separation characterizations underlying Theorems 1–2 and
Corollaries 2–3,
and the exact equivalence bridge between discrete coordinate conditional independence
(`ProbabilityTheory.configCondIndep`) and vanishing conditional or unconditional mutual
information (`InformationTheory.condMutualInfoRVReal`, `mutualInfoRVReal`), under standard Lean
axioms, for Khodadadian, Nafea, Ghassami, and Kiyavash, *Information Theoretic Measures for
Fairness-aware Feature Selection* (`arXiv:2106.00772v2`).

## Main declarations

- `Papers.arxiv_2106_00772.CausalNode`, `Papers.arxiv_2106_00772.causalNodeEquiv`,
  `Papers.arxiv_2106_00772.instFintypeCausalNode`,
  `Papers.arxiv_2106_00772.featureNodeSet`: vertex type for the protected attribute, feature
  nodes, and label node, together with finite-type structure and feature-subset lifting.
- `Papers.arxiv_2106_00772.IsFairnessCausalGraph`: acyclic causal DAG structure on
  `CausalNode ι` in which `.prot` has no parents, `.prot` has no direct arc to `.label`, and
  `.label` is a sink.
- `Papers.arxiv_2106_00772.IsFairnessCausalGraph.dSeparated_label_prot_given_all`,
  `Papers.arxiv_2106_00772.IsFairnessCausalGraph.dSeparated_label_featureNodeSet_of_no_parent`,
  `Papers.arxiv_2106_00772.not_dSeparated_label_of_parent`,
  `Papers.arxiv_2106_00772.IsFairnessCausalGraph.dSeparated_label_featureNodeSet_prot_compl_iff`,
  `Papers.arxiv_2106_00772.IsFairnessCausalGraph.dSeparated_label_featureNodeSet_compl_iff`,
  `Papers.arxiv_2106_00772.IsFairnessCausalGraph.dSeparated_label_singleParent`,
  `Papers.arxiv_2106_00772.IsFairnessCausalGraph.dSeparated_prot_compl_iff`,
  `Papers.arxiv_2106_00772.IsFairnessCausalGraph.dSeparated_prot_singleChild`,
  `Papers.arxiv_2106_00772.dSeparated_label_prot_of_dSeparated_prot_compl`:
  pure graph-theoretic d-separation characterizations on fairness causal DAGs.
- `Papers.arxiv_2106_00772.blockProj`,
  `Papers.arxiv_2106_00772.measureReal_cylinder_eq_cylinderMarginal`,
  `Papers.arxiv_2106_00772.condMutualInfoRVReal_blockProj_eq_zero_iff_configCondIndep`,
  `Papers.arxiv_2106_00772.mutualInfoRVReal_blockProj_eq_zero_iff_configCondIndep`: exact bridge
  between `ProbabilityTheory.configCondIndep` and vanishing mutual or conditional mutual
  information of block coordinate projections.
- `Papers.arxiv_2106_00772.causalLabel`, `Papers.arxiv_2106_00772.causalProt`,
  `Papers.arxiv_2106_00772.causalFeature`, `Papers.arxiv_2106_00772.causalFeatureSubset`, and
  the eight `configCondIndep` bridge theorems connecting causal-node coordinate projections to
  `condMutualInfoRVReal` and `mutualInfoRVReal`.

## Source correspondence

In `main.tex`:
- Section 2.2 (`\label{eq:GM}`, lines 174–188): `CausalNode`, `IsFairnessCausalGraph`,
  `causalLabel`, `causalProt`, `causalFeature`, `causalFeatureSubset`.
- Theorem 1, Remark 1, and Corollary 2:
  `IsFairnessCausalGraph.dSeparated_label_prot_given_all`,
  `IsFairnessCausalGraph.dSeparated_label_featureNodeSet_prot_compl_iff`,
  `IsFairnessCausalGraph.dSeparated_label_featureNodeSet_compl_iff`,
  `IsFairnessCausalGraph.dSeparated_label_singleParent`.
- Theorem 2 and Corollary 3:
  `IsFairnessCausalGraph.dSeparated_prot_compl_iff`,
  `IsFairnessCausalGraph.dSeparated_prot_singleChild`,
  `dSeparated_label_prot_of_dSeparated_prot_compl`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2106_00772

/-! ### Causal Graph Node Type and Fairness Causal Graph Predicate -/

section CausalNodeDefs

/-- Vertex type for the fairness causal DAG $A \to X^n \to Y$, comprising the protected attribute
node `.prot`, feature nodes `.feature i` for `i : ι`, and the target label node `.label`. -/
inductive CausalNode (ι : Type*)
  /-- The protected attribute node $A$. -/
  | prot
  /-- The feature node $X_i$ indexed by $i \in \iota$. -/
  | feature (i : ι)
  /-- The target label node $Y$. -/
  | label
  deriving DecidableEq

/-- Explicit equivalence between `CausalNode ι` and `Option (Option ι)`. -/
def causalNodeEquiv (ι : Type*) : CausalNode ι ≃ Option (Option ι) where
  toFun
    | .prot => none
    | .label => some none
    | .feature i => some (some i)
  invFun
    | none => .prot
    | some none => .label
    | some (some i) => .feature i
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with _ | _ | i <;> rfl

/-- Finite-type instance on `CausalNode ι` induced by `causalNodeEquiv`. -/
instance instFintypeCausalNode {ι : Type*} [Fintype ι] : Fintype (CausalNode ι) :=
  Fintype.ofEquiv _ (causalNodeEquiv ι).symm

/-- Subset of feature vertices in `CausalNode ι` corresponding to a finite index set `S`. -/
def featureNodeSet {ι : Type*} (S : Finset ι) : Set (CausalNode ι) :=
  {u | ∃ i ∈ S, u = .feature i}

/-- Definitional unfolding of `featureNodeSet`. -/
lemma featureNodeSet_def {ι : Type*} (S : Finset ι) :
    featureNodeSet S = {u | ∃ i ∈ S, u = .feature i} := rfl

/-- Membership characterization for `featureNodeSet`. -/
@[simp low, grind =]
theorem mem_featureNodeSet_iff {ι : Type*} {S : Finset ι} {u : CausalNode ι} :
    u ∈ featureNodeSet S ↔ ∃ i ∈ S, u = .feature i := Iff.rfl

/-- A feature node `.feature i` belongs to `featureNodeSet S` if and only if `i ∈ S`. -/
@[simp]
theorem feature_mem_featureNodeSet_iff {ι : Type*} {S : Finset ι} {i : ι} :
    CausalNode.feature i ∈ featureNodeSet S ↔ i ∈ S := by
  simp [mem_featureNodeSet_iff]

/-- The protected attribute node `.prot` never belongs to `featureNodeSet S`. -/
@[simp]
theorem prot_notMem_featureNodeSet {ι : Type*} (S : Finset ι) :
    CausalNode.prot ∉ featureNodeSet S := by
  rintro ⟨i, _, h⟩; cases h

/-- The label node `.label` never belongs to `featureNodeSet S`. -/
@[simp]
theorem label_notMem_featureNodeSet {ι : Type*} (S : Finset ι) :
    CausalNode.label ∉ featureNodeSet S := by
  rintro ⟨i, _, h⟩; cases h

/-- Two feature node sets are disjoint if and only if their underlying index finsets are
disjoint. -/
theorem disjoint_featureNodeSet_iff {ι : Type*} {S T : Finset ι} :
    Disjoint (featureNodeSet S) (featureNodeSet T) ↔ Disjoint S T := by
  rw [Set.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h i hiS hiT
    exact h ⟨i, hiS, rfl⟩ ⟨i, hiT, rfl⟩
  · rintro h _ ⟨i, hiS, rfl⟩ ⟨j, hjT, hij⟩
    cases hij
    exact h hiS hjT

/-- Complementary feature index finsets have disjoint images under `featureNodeSet`. -/
theorem featureNodeSet_compl_disjoint {ι : Type*} [DecidableEq ι] [Fintype ι] (S : Finset ι) :
    Disjoint (featureNodeSet S) (featureNodeSet Sᶜ) :=
  disjoint_featureNodeSet_iff.mpr disjoint_compl_right

/-- The singleton `{.label}` is disjoint from every `featureNodeSet S`. -/
theorem disjoint_label_featureNodeSet {ι : Type*} (S : Finset ι) :
    Disjoint ({CausalNode.label} : Set (CausalNode ι)) (featureNodeSet S) :=
  Set.disjoint_singleton_left.mpr (label_notMem_featureNodeSet S)

/-- The singleton `{.prot}` is disjoint from every `featureNodeSet S`. -/
theorem disjoint_prot_featureNodeSet {ι : Type*} (S : Finset ι) :
    Disjoint ({CausalNode.prot} : Set (CausalNode ι)) (featureNodeSet S) :=
  Set.disjoint_singleton_left.mpr (prot_notMem_featureNodeSet S)

/-- Fairness causal DAG structure on `CausalNode ι`: the digraph is acyclic, the protected
attribute node `.prot` has no parents, there is no direct edge from `.prot` to `.label`, and the
label node `.label` has no children. -/
structure IsFairnessCausalGraph {ι : Type*} (D : Digraph (CausalNode ι)) : Prop where
  /-- The underlying causal digraph is acyclic. -/
  acyclic : D.IsAcyclic
  /-- The protected attribute node `.prot` has no incoming arcs. -/
  no_parent_prot : ∀ u, ¬ D.Adj u .prot
  /-- There is no direct causal arc from `.prot` to `.label`. -/
  no_direct_prot_label : ¬ D.Adj .prot .label
  /-- The target label node `.label` has no outgoing arcs. -/
  label_sink : ∀ v, ¬ D.Adj .label v

end CausalNodeDefs

/-! ### Pure Graph-Theoretic d-Separation Characterizations -/

section CausalDSeparation

variable {ι : Type*} {D : Digraph (CausalNode ι)}

private lemma exists_parent_feature_notMem_of_isActiveWalk_label (hG : IsFairnessCausalGraph D)
    {C : Set (CausalNode ι)} {b : CausalNode ι} (hb : b ≠ .label)
    {p : D.toSimpleGraphInclusive.Walk .label b} (hp : D.IsActiveWalk C p) :
    ∃ i : ι, D.Adj (.feature i) .label ∧ CausalNode.feature i ∉ C ∧
      p.getVert 1 = .feature i := by
  have hlen : 0 < p.length := by
    by_contra h0
    have hlen0 : p.length = 0 := Nat.eq_zero_of_not_pos h0
    have hbv : p.getVert p.length = b := p.getVert_length
    rw [hlen0, SimpleGraph.Walk.getVert_zero] at hbv
    exact hb hbv.symm
  have hadj01 : D.toSimpleGraphInclusive.Adj .label (p.getVert 1) := by
    simpa using p.adj_getVert_succ hlen
  have hpar : D.Adj (p.getVert 1) .label := by
    rcases hadj01.2 with hdir | hrev
    · exact (hG.label_sink _ hdir).elim
    · exact hrev
  have hnotC : p.getVert 1 ∉ C := by
    by_cases h1 : p.length = 1
    · have hv1 : p.getVert 1 = b := by simpa [h1] using p.getVert_length
      rw [hv1]
      exact hp.end_notMem
    · have hlt : 0 + 1 < p.length := by omega
      have hstep := (Digraph.isActiveWalk_iff.mp hp).2.2 0 hlt
      refine hstep.2 ?_
      intro hcol
      exact hG.label_sink _ (by simpa using hcol.1)
  cases hv1 : p.getVert 1 with
  | prot =>
    rw [hv1] at hpar
    exact (hG.no_direct_prot_label hpar).elim
  | label =>
    rw [hv1] at hpar
    exact (hG.acyclic.isLoopless.not_adj_self .label hpar).elim
  | feature i =>
    rw [hv1] at hpar hnotC
    exact ⟨i, hpar, hnotC, rfl⟩

/-- In a fairness causal DAG, the full feature set d-separates `.label` from `.prot`. -/
theorem IsFairnessCausalGraph.dSeparated_label_prot_given_all [Fintype ι]
    (hG : IsFairnessCausalGraph D) :
    D.DSeparated {.label} {.prot} (featureNodeSet Finset.univ) := by
  rw [Digraph.dSeparated_iff]
  intro a ha b hb p hp
  rcases Set.mem_singleton_iff.mp ha with rfl
  rcases Set.mem_singleton_iff.mp hb with rfl
  obtain ⟨i, _, hiC, _⟩ := exists_parent_feature_notMem_of_isActiveWalk_label hG
    (by simp) hp.isActiveWalk
  exact hiC ⟨i, Finset.mem_univ i, rfl⟩

/-- If `S` contains no parent of `.label` and `C` contains all complementary feature nodes
`featureNodeSet Sᶜ`, then `C` d-separates `.label` from `featureNodeSet S`. -/
theorem IsFairnessCausalGraph.dSeparated_label_featureNodeSet_of_no_parent
    [DecidableEq ι] [Fintype ι] (hG : IsFairnessCausalGraph D) {S : Finset ι}
    {C : Set (CausalNode ι)} (hSc : featureNodeSet Sᶜ ⊆ C)
    (hno : ∀ i ∈ S, ¬ D.Adj (.feature i) .label) :
    D.DSeparated {.label} (featureNodeSet S) C := by
  rw [Digraph.dSeparated_iff]
  intro a ha b hb p hp
  rcases Set.mem_singleton_iff.mp ha with rfl
  rcases hb with ⟨j, _, rfl⟩
  obtain ⟨i, hpar, hiC, _⟩ := exists_parent_feature_notMem_of_isActiveWalk_label hG
    (by simp) hp.isActiveWalk
  by_cases hiS : i ∈ S
  · exact hno i hiS hpar
  · exact hiC (hSc ⟨i, Finset.mem_compl.mpr hiS, rfl⟩)

/-- If some feature `i ∈ S` is a parent of `.label` and neither `.label` nor `.feature i` lies in
`C`, then `C` does not d-separate `.label` from `featureNodeSet S`. -/
theorem not_dSeparated_label_of_parent
    {S : Finset ι} {C : Set (CausalNode ι)} (hlabel : .label ∉ C) {i : ι} (hiS : i ∈ S)
    (hiC : .feature i ∉ C) (hpar : D.Adj (.feature i) .label) :
    ¬ D.DSeparated {.label} (featureNodeSet S) C := by
  intro hsep
  let p : D.toSimpleGraphInclusive.Walk .label (.feature i) :=
    .cons ⟨by simp, Or.inr hpar⟩ .nil
  have hwalk : D.IsActiveWalk C p := by
    rw [Digraph.isActiveWalk_iff]
    refine ⟨hlabel, hiC, fun k hk ↦ ?_⟩
    change k + 1 < 1 at hk
    omega
  have hpath : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    change ([CausalNode.label, CausalNode.feature i] : List (CausalNode ι)).Nodup
    simp
  exact (Digraph.dSeparated_iff.mp hsep) rfl ⟨i, hiS, rfl⟩ p ⟨hwalk, hpath⟩

/-- In a fairness causal DAG, `{.prot} ∪ featureNodeSet Sᶜ` d-separates `.label` from
`featureNodeSet S` if and only if no feature in `S` is a parent of `.label`. -/
theorem IsFairnessCausalGraph.dSeparated_label_featureNodeSet_prot_compl_iff
    [DecidableEq ι] [Fintype ι] (hG : IsFairnessCausalGraph D) (S : Finset ι) :
    D.DSeparated {.label} (featureNodeSet S) ({.prot} ∪ featureNodeSet Sᶜ) ↔
      ∀ i ∈ S, ¬ D.Adj (.feature i) .label := by
  refine ⟨fun hsep i hiS hpar ↦ ?_,
    hG.dSeparated_label_featureNodeSet_of_no_parent Set.subset_union_right⟩
  refine not_dSeparated_label_of_parent ?_ hiS ?_ hpar hsep
  · rintro (h | ⟨j, _, hj⟩)
    · cases h
    · cases hj
  · rintro (h | ⟨j, hjSc, hj⟩)
    · cases h
    · cases hj
      exact Finset.mem_compl.mp hjSc hiS

/-- In a fairness causal DAG, `featureNodeSet Sᶜ` d-separates `.label` from `featureNodeSet S`
if and only if no feature in `S` is a parent of `.label`. -/
theorem IsFairnessCausalGraph.dSeparated_label_featureNodeSet_compl_iff
    [DecidableEq ι] [Fintype ι] (hG : IsFairnessCausalGraph D) (S : Finset ι) :
    D.DSeparated {.label} (featureNodeSet S) (featureNodeSet Sᶜ) ↔
      ∀ i ∈ S, ¬ D.Adj (.feature i) .label := by
  refine ⟨fun hsep i hiS hpar ↦ ?_,
    hG.dSeparated_label_featureNodeSet_of_no_parent Set.Subset.rfl⟩
  refine not_dSeparated_label_of_parent (label_notMem_featureNodeSet Sᶜ) hiS ?_ hpar hsep
  rintro ⟨j, hjSc, hj⟩
  cases hj
  exact Finset.mem_compl.mp hjSc hiS

/-- If `.feature a` is the unique parent of `.label`, then `featureNodeSet {a}` d-separates
`.label` from `{.prot} ∪ featureNodeSet {a}ᶜ`. -/
theorem IsFairnessCausalGraph.dSeparated_label_singleParent [DecidableEq ι] [Fintype ι]
    (hG : IsFairnessCausalGraph D) {a : ι} (huniq : ∀ i, D.Adj (.feature i) .label → i = a) :
    D.DSeparated {.label} ({.prot} ∪ featureNodeSet ({a}ᶜ : Finset ι)) (featureNodeSet {a}) := by
  rw [Digraph.dSeparated_iff]
  intro u hu b hb p hp
  rcases Set.mem_singleton_iff.mp hu with rfl
  have hb_ne : b ≠ .label := by
    rcases hb with hb | ⟨j, _, rfl⟩
    · rw [Set.mem_singleton_iff.mp hb]; simp
    · simp
  obtain ⟨i, hpar, hiC, _⟩ := exists_parent_feature_notMem_of_isActiveWalk_label hG
    hb_ne hp.isActiveWalk
  have hia : i = a := huniq i hpar
  subst hia
  exact hiC ⟨i, Finset.mem_singleton_self i, rfl⟩

/-- Markov-blanket characterization of `.prot` in a fairness causal DAG: `featureNodeSet K`
d-separates `.prot` from `{.label} ∪ featureNodeSet Kᶜ` if and only if `K` contains every child of
`.prot` and every co-parent (spouse) of a child of `.prot`. -/
theorem IsFairnessCausalGraph.dSeparated_prot_compl_iff [DecidableEq ι] [Fintype ι]
    (hG : IsFairnessCausalGraph D) (K : Finset ι) :
    D.DSeparated {.prot} ({.label} ∪ featureNodeSet Kᶜ) (featureNodeSet K) ↔
      (∀ i, D.Adj .prot (.feature i) → i ∈ K) ∧
      (∀ i, D.Adj .prot (.feature i) → ∀ j, D.Adj (.feature j) (.feature i) → j ∈ K) := by
  constructor
  · intro hsep
    have hchild : ∀ i, D.Adj .prot (.feature i) → i ∈ K := by
      intro i hpi
      by_contra hiK
      let p : D.toSimpleGraphInclusive.Walk .prot (.feature i) :=
        .cons ⟨by simp, Or.inl hpi⟩ .nil
      have hwalk : D.IsActiveWalk (featureNodeSet K) p := by
        rw [Digraph.isActiveWalk_iff]
        refine ⟨prot_notMem_featureNodeSet K, by simpa using hiK, fun k hk ↦ ?_⟩
        change k + 1 < 1 at hk
        omega
      have hpath : p.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        change ([CausalNode.prot, CausalNode.feature i] : List (CausalNode ι)).Nodup
        simp
      exact (Digraph.dSeparated_iff.mp hsep) rfl
        (.inr ⟨i, Finset.mem_compl.mpr hiK, rfl⟩) p ⟨hwalk, hpath⟩
    refine ⟨hchild, fun i hpi j hji ↦ ?_⟩
    have hiK : i ∈ K := hchild i hpi
    by_contra hjK
    have hij : i ≠ j := fun h ↦ hjK (h ▸ hiK)
    let p : D.toSimpleGraphInclusive.Walk .prot (.feature j) :=
      .cons ⟨by simp, Or.inl hpi⟩ (.cons ⟨by simp [hij], Or.inr hji⟩ .nil)
    have hwalk : D.IsActiveWalk (featureNodeSet K) p := by
      rw [Digraph.isActiveWalk_iff]
      refine ⟨prot_notMem_featureNodeSet K, by simpa using hjK, fun k hk ↦ ?_⟩
      change k + 1 < 2 at hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hv0 : p.getVert 0 = .prot := rfl
      have hv1 : p.getVert 1 = .feature i := rfl
      have hv2 : p.getVert 2 = .feature j := rfl
      rw [hv0, hv1, hv2]
      refine ⟨fun _ ↦ D.subset_ancestralClosure _ ⟨i, hiK, rfl⟩, fun hnot ↦ ?_⟩
      exact (hnot ⟨hpi, hji⟩).elim
    have hpath : p.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      change ([CausalNode.prot, CausalNode.feature i, CausalNode.feature j] :
        List (CausalNode ι)).Nodup
      simp [hij]
    exact (Digraph.dSeparated_iff.mp hsep) rfl
      (.inr ⟨j, Finset.mem_compl.mpr hjK, rfl⟩) p ⟨hwalk, hpath⟩
  · rintro ⟨hchild, hspouse⟩
    rw [Digraph.dSeparated_iff]
    intro a ha b hb p hp
    rcases Set.mem_singleton_iff.mp ha with rfl
    have hb_ne : b ≠ .prot := by
      rcases hb with hb | ⟨j, _, rfl⟩
      · rw [Set.mem_singleton_iff.mp hb]; simp
      · simp
    have hlen1 : 0 < p.length := by
      by_contra h0
      have hlen0 : p.length = 0 := Nat.eq_zero_of_not_pos h0
      have hbv : p.getVert p.length = b := p.getVert_length
      rw [hlen0, SimpleGraph.Walk.getVert_zero] at hbv
      exact hb_ne hbv.symm
    have hadj01 : D.toSimpleGraphInclusive.Adj .prot (p.getVert 1) := by
      simpa using p.adj_getVert_succ hlen1
    have hdir01 : D.Adj .prot (p.getVert 1) := by
      rcases hadj01.2 with hdir | hrev
      · exact hdir
      · exact (hG.no_parent_prot _ hrev).elim
    cases hv1 : p.getVert 1 with
    | prot =>
      rw [hv1] at hdir01
      exact hG.acyclic.isLoopless.not_adj_self .prot hdir01
    | label =>
      rw [hv1] at hdir01
      exact hG.no_direct_prot_label hdir01
    | feature k1 =>
      rw [hv1] at hdir01
      have hk1 : k1 ∈ K := hchild k1 hdir01
      have hv1K : p.getVert 1 ∈ featureNodeSet K := by
        rw [hv1]; exact ⟨k1, hk1, rfl⟩
      have hlen2 : 1 < p.length := by
        by_contra hle
        have hlen_eq : p.length = 1 := by omega
        have hb1 : p.getVert 1 = b := by simpa [hlen_eq] using p.getVert_length
        exact hp.isActiveWalk.end_notMem (hb1 ▸ hv1K)
      have hstep0 := (Digraph.isActiveWalk_iff.mp hp.isActiveWalk).2.2 0 hlen2
      have hcol1 : D.Adj (p.getVert 0) (p.getVert 1) ∧ D.Adj (p.getVert 2) (p.getVert 1) := by
        by_contra hnot
        exact hstep0.2 hnot hv1K
      have hdir21 : D.Adj (p.getVert 2) (.feature k1) := by
        simpa [hv1] using hcol1.2
      cases hv2 : p.getVert 2 with
      | prot =>
        have h02 : p.getVert 0 = p.getVert 2 := by simp [hv2]
        have h20 : (0 : ℕ) = 2 := by
          have hinj := hp.isPath.getVert_injOn
          exact hinj (Set.mem_ofPred.mpr (Nat.zero_le _)) (Set.mem_ofPred.mpr (by omega)) h02
        omega
      | label =>
        rw [hv2] at hdir21
        exact hG.label_sink _ hdir21
      | feature k2 =>
        rw [hv2] at hdir21
        have hk2 : k2 ∈ K := hspouse k1 hdir01 k2 hdir21
        have hv2K : p.getVert 2 ∈ featureNodeSet K := by
          rw [hv2]; exact ⟨k2, hk2, rfl⟩
        have hlen3 : 2 < p.length := by
          by_contra hle
          have hlen_eq : p.length = 2 := by omega
          have hb2 : p.getVert 2 = b := by simpa [hlen_eq] using p.getVert_length
          exact hp.isActiveWalk.end_notMem (hb2 ▸ hv2K)
        have hstep1 := (Digraph.isActiveWalk_iff.mp hp.isActiveWalk).2.2 1 hlen3
        have hnot12 : ¬ D.Adj (p.getVert 1) (p.getVert 2) := by
          rw [hv1, hv2]
          exact hG.acyclic.isOriented.not_adj_symm hdir21
        exact hstep1.2 (fun h ↦ hnot12 h.1) hv2K

/-- If `.feature d` is the unique child of `.prot` and has no other feature parents, then
`featureNodeSet {d}` d-separates `.prot` from `{.label} ∪ featureNodeSet {d}ᶜ`. -/
theorem IsFairnessCausalGraph.dSeparated_prot_singleChild [DecidableEq ι] [Fintype ι]
    (hG : IsFairnessCausalGraph D) {d : ι} (huniq : ∀ i, D.Adj .prot (.feature i) → i = d)
    (hnospouse : ∀ j, ¬ D.Adj (.feature j) (.feature d)) :
    D.DSeparated {.prot} ({.label} ∪ featureNodeSet ({d}ᶜ : Finset ι)) (featureNodeSet {d}) := by
  rw [hG.dSeparated_prot_compl_iff]
  refine ⟨fun i hi ↦ Finset.mem_singleton.mpr (huniq i hi), fun i hi j hji ↦ ?_⟩
  rcases huniq i hi with rfl
  exact (hnospouse j hji).elim

/-- Any subset `K` d-separating `.prot` from `{.label} ∪ featureNodeSet Kᶜ` also d-separates
`.label` from `.prot`. -/
theorem dSeparated_label_prot_of_dSeparated_prot_compl
    [DecidableEq ι] [Fintype ι] {K : Finset ι}
    (h : D.DSeparated {.prot} ({.label} ∪ featureNodeSet Kᶜ) (featureNodeSet K)) :
    D.DSeparated {.label} {.prot} (featureNodeSet K) :=
  (h.mono_right Set.subset_union_left).symm

end CausalDSeparation

/-! ### Exact Bridge Between `configCondIndep` and Vanishing Conditional Mutual Information -/

section ConfigCondIndepBridge

/-- Restriction of a configuration `x : ∀ v, α v` to the coordinates indexed by a finset `S`. -/
def blockProj {V : Type*} {α : V → Type*} (S : Finset V) (x : ∀ v, α v) (v : S) : α v.1 :=
  x v.1

/-- Definitional unfolding of `blockProj`. -/
lemma blockProj_def {V : Type*} {α : V → Type*} (S : Finset V) (x : ∀ v, α v) :
    blockProj S x = fun v : S ↦ x v.1 := rfl

/-- Evaluation of `blockProj` at a coordinate `v : S`. -/
@[simp, grind =]
theorem blockProj_apply {V : Type*} {α : V → Type*} (S : Finset V) (x : ∀ v, α v) (v : S) :
    blockProj S x v = x v.1 := rfl

/-- Every coordinate-block projection `blockProj S` is measurable. -/
theorem measurable_blockProj {V : Type*} {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    (S : Finset V) : Measurable (blockProj (α := α) S) :=
  Measurable.of_eval fun v ↦ measurable_pi_apply v.1

/-- The real measure of a finite-coordinate cylinder event under `hp.toPMF.toMeasure` equals
`ProbabilityTheory.cylinderMarginal`. -/
theorem measureReal_cylinder_eq_cylinderMarginal {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)]
    [∀ v, MeasurableSingletonClass (α v)] {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (S : Finset V) (x : ∀ v, α v) :
    hp.toPMF.toMeasure.real {y : ∀ v, α v | ∀ v ∈ (S : Set V), y v = x v} =
      cylinderMarginal p (S : Set V) x := by
  classical
  let s : Finset (∀ v, α v) := Finset.univ.filter fun y ↦ ∀ v ∈ S, y v = x v
  have hs : {y : ∀ v, α v | ∀ v ∈ (S : Set V), y v = x v} = (s : Set (∀ v, α v)) := by
    ext y
    simp [s]
  rw [Measure.real, hs, ← sum_measure_singleton]
  have hterm : ∀ y ∈ s, hp.toPMF.toMeasure {y} = ENNReal.ofReal (p y) := fun y _ ↦ by
    rw [PMF.toMeasure_apply_singleton hp.toPMF y (measurableSet_singleton y), hp.toPMF_apply]
  rw [Finset.sum_congr rfl hterm, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
    cylinderMarginal_eq_sum]
  simp only [ENNReal.toReal_ofReal (hp.nonneg _), s, Finset.sum_filter]
  rfl

private lemma preimage_blockProj_eq_cylinder {V : Type*} {α : V → Type*} (S : Finset V)
    (x : ∀ v, α v) :
    blockProj S ⁻¹' {blockProj S x} = {y : ∀ v, α v | ∀ v ∈ (S : Set V), y v = x v} := by
  ext y
  simp [blockProj, funext_iff, Subtype.forall]

private lemma preimage_blockProj_inter {V : Type*} [DecidableEq V] {α : V → Type*}
    (A B : Finset V) (x : ∀ v, α v) :
    blockProj A ⁻¹' {blockProj A x} ∩ blockProj B ⁻¹' {blockProj B x} =
      {y : ∀ v, α v | ∀ v ∈ ((A ∪ B : Finset V) : Set V), y v = x v} := by
  rw [preimage_blockProj_eq_cylinder, preimage_blockProj_eq_cylinder]
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union]
  exact ⟨fun ⟨hA, hB⟩ v hv ↦ hv.elim (hA v) (hB v),
    fun h ↦ ⟨fun v hv ↦ h v (.inl hv), fun v hv ↦ h v (.inr hv)⟩⟩

private lemma preimage_blockProj_inter_three {V : Type*} [DecidableEq V] {α : V → Type*}
    (A B C : Finset V) (x : ∀ v, α v) :
    blockProj A ⁻¹' {blockProj A x} ∩
        (blockProj B ⁻¹' {blockProj B x} ∩ blockProj C ⁻¹' {blockProj C x}) =
      {y : ∀ v, α v | ∀ v ∈ ((A ∪ B ∪ C : Finset V) : Set V), y v = x v} := by
  rw [preimage_blockProj_inter, preimage_blockProj_eq_cylinder]
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union]
  constructor
  · rintro ⟨hA, hBC⟩ v ((hvA | hvB) | hvC)
    · exact hA v hvA
    · exact hBC v (.inl hvB)
    · exact hBC v (.inr hvC)
  · intro h
    refine ⟨fun v hvA ↦ h v (.inl (.inl hvA)), fun v hvBC ↦ ?_⟩
    exact hvBC.elim (fun hvB ↦ h v (.inl (.inr hvB))) (fun hvC ↦ h v (.inr hvC))

/-- **Exact conditional independence bridge**: for pairwise disjoint coordinate finsets `A`, `B`,
`C`, the conditional mutual information $I(X_A; X_B \mid X_C)$ under `hp.toPMF.toMeasure`
vanishes if and only if `configCondIndep hp A B C` holds. -/
theorem condMutualInfoRVReal_blockProj_eq_zero_iff_configCondIndep
    {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)] [∀ v, MeasurableSingletonClass (α v)]
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    condMutualInfoRVReal (blockProj A) (blockProj B) (blockProj C) hp.toPMF.toMeasure = 0 ↔
      configCondIndep hp (A : Set V) (B : Set V) (C : Set V) := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  rw [condMutualInfoRVReal_eq_zero_iff (measurable_blockProj A).aemeasurable
    (measurable_blockProj B).aemeasurable (measurable_blockProj C).aemeasurable,
    configCondIndep_iff_cylinderMarginal_of_disjoint hp (Finset.disjoint_coe.mpr hAB)]
  constructor
  · intro h x
    have hx := h (blockProj A x) (blockProj B x) (blockProj C x)
    rw [preimage_blockProj_inter_three, preimage_blockProj_inter, preimage_blockProj_inter,
      preimage_blockProj_eq_cylinder,
      measureReal_cylinder_eq_cylinderMarginal hp (A ∪ B ∪ C) x,
      measureReal_cylinder_eq_cylinderMarginal hp C x,
      measureReal_cylinder_eq_cylinderMarginal hp (A ∪ C) x,
      measureReal_cylinder_eq_cylinderMarginal hp (B ∪ C) x] at hx
    simpa only [Finset.coe_union] using hx
  · intro h u v w
    obtain ⟨x₀⟩ := hp.nonempty
    let x : ∀ t : V, α t := fun t ↦
      if htA : t ∈ A then u ⟨t, htA⟩
      else if htB : t ∈ B then v ⟨t, htB⟩
      else if htC : t ∈ C then w ⟨t, htC⟩
      else x₀ t
    have hxA : blockProj A x = u := by
      ext ⟨t, htA⟩; simp [blockProj, x, htA]
    have hxB : blockProj B x = v := by
      ext ⟨t, htB⟩
      have htA : t ∉ A := Finset.disjoint_right.mp hAB htB
      simp [blockProj, x, htA, htB]
    have hxC : blockProj C x = w := by
      ext ⟨t, htC⟩
      have htA : t ∉ A := Finset.disjoint_right.mp hAC htC
      have htB : t ∉ B := Finset.disjoint_right.mp hBC htC
      simp [blockProj, x, htA, htB, htC]
    rw [← hxA, ← hxB, ← hxC, preimage_blockProj_inter_three, preimage_blockProj_inter,
      preimage_blockProj_inter, preimage_blockProj_eq_cylinder,
      measureReal_cylinder_eq_cylinderMarginal hp (A ∪ B ∪ C) x,
      measureReal_cylinder_eq_cylinderMarginal hp C x,
      measureReal_cylinder_eq_cylinderMarginal hp (A ∪ C) x,
      measureReal_cylinder_eq_cylinderMarginal hp (B ∪ C) x]
    simpa only [Finset.coe_union] using h x

/-- **Exact unconditional independence bridge**: for disjoint coordinate finsets `A`, `B`, the
mutual information $I(X_A; X_B)$ under `hp.toPMF.toMeasure` vanishes if and only if
`configCondIndep hp A B ∅` holds. -/
theorem mutualInfoRVReal_blockProj_eq_zero_iff_configCondIndep
    {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)] [∀ v, MeasurableSingletonClass (α v)]
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) {A B : Finset V} (hAB : Disjoint A B) :
    mutualInfoRVReal (blockProj A) (blockProj B) hp.toPMF.toMeasure = 0 ↔
      configCondIndep hp (A : Set V) (B : Set V) ∅ := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  have hA := (measurable_blockProj (α := α) A).aemeasurable (μ := hp.toPMF.toMeasure)
  have hB := (measurable_blockProj (α := α) B).aemeasurable (μ := hp.toPMF.toMeasure)
  let c₀ : ∀ v : (∅ : Finset V), α v.1 := fun v ↦ (Finset.notMem_empty v.1 v.2).elim
  have hconst : blockProj (α := α) (∅ : Finset V) = fun _ ↦ c₀ := by
    ext x v; exact (Finset.notMem_empty v.1 v.2).elim
  have heq : condMutualInfoRVReal (blockProj A) (blockProj B) (blockProj (∅ : Finset V))
      hp.toPMF.toMeasure = mutualInfoRVReal (blockProj A) (blockProj B) hp.toPMF.toMeasure := by
    rw [condMutualInfoRVReal_def, hconst,
      condEntropyRVReal_const_right c₀ hA,
      condEntropyRVReal_const_right c₀ hB,
      condEntropyRVReal_const_right c₀ (hA.prodMk hB),
      mutualInfoRVReal_eq_add_sub_joint hA hB]
  rw [← heq, condMutualInfoRVReal_blockProj_eq_zero_iff_configCondIndep hp hAB
    (Finset.disjoint_empty_right A) (Finset.disjoint_empty_right B), Finset.coe_empty]

end ConfigCondIndepBridge

/-! ### Causal-Graph Coordinate Variables and Faithful Bridges -/

section CausalCoordinateBridges

variable {ι : Type*} {α : CausalNode ι → Type*}

/-- Label coordinate random variable $Y(x) = x(\text{label})$ on configurations over
`CausalNode ι`. -/
def causalLabel (x : ∀ u : CausalNode ι, α u) : α .label := x .label

/-- Definitional unfolding of `causalLabel`. -/
lemma causalLabel_def (x : ∀ u : CausalNode ι, α u) : causalLabel x = x .label := rfl

/-- Evaluation of `causalLabel`. -/
@[simp, grind =]
theorem causalLabel_apply (x : ∀ u : CausalNode ι, α u) : causalLabel x = x .label := rfl

/-- Protected-attribute coordinate random variable $A(x) = x(\text{prot})$ on configurations over
`CausalNode ι`. -/
def causalProt (x : ∀ u : CausalNode ι, α u) : α .prot := x .prot

/-- Definitional unfolding of `causalProt`. -/
lemma causalProt_def (x : ∀ u : CausalNode ι, α u) : causalProt x = x .prot := rfl

/-- Evaluation of `causalProt`. -/
@[simp, grind =]
theorem causalProt_apply (x : ∀ u : CausalNode ι, α u) : causalProt x = x .prot := rfl

/-- Single-feature coordinate random variable $X_i(x) = x(\text{feature } i)$ on configurations
over `CausalNode ι`. -/
def causalFeature (i : ι) (x : ∀ u : CausalNode ι, α u) : α (.feature i) := x (.feature i)

/-- Definitional unfolding of `causalFeature`. -/
lemma causalFeature_def (i : ι) (x : ∀ u : CausalNode ι, α u) :
    causalFeature i x = x (.feature i) := rfl

/-- Evaluation of `causalFeature`. -/
@[simp, grind =]
theorem causalFeature_apply (i : ι) (x : ∀ u : CausalNode ι, α u) :
    causalFeature i x = x (.feature i) := rfl

/-- Feature-subset coordinate random variable $X_S(x) = (x(\text{feature } i))_{i \in S}$ on
configurations over `CausalNode ι`. -/
def causalFeatureSubset (S : Finset ι) (x : ∀ u : CausalNode ι, α u) (i : S) :
    α (.feature i.1) := x (.feature i.1)

/-- Definitional unfolding of `causalFeatureSubset`. -/
lemma causalFeatureSubset_def (S : Finset ι) (x : ∀ u : CausalNode ι, α u) :
    causalFeatureSubset S x = fun i : S ↦ x (.feature i.1) := rfl

/-- Evaluation of `causalFeatureSubset`. -/
@[simp, grind =]
theorem causalFeatureSubset_apply (S : Finset ι) (x : ∀ u : CausalNode ι, α u) (i : S) :
    causalFeatureSubset S x i = x (.feature i.1) := rfl

/-- `causalLabel` is measurable. -/
theorem measurable_causalLabel [∀ u, MeasurableSpace (α u)] :
    Measurable (causalLabel (α := α)) :=
  measurable_pi_apply CausalNode.label

/-- `causalProt` is measurable. -/
theorem measurable_causalProt [∀ u, MeasurableSpace (α u)] :
    Measurable (causalProt (α := α)) :=
  measurable_pi_apply CausalNode.prot

/-- `causalFeature i` is measurable. -/
theorem measurable_causalFeature [∀ u, MeasurableSpace (α u)] (i : ι) :
    Measurable (causalFeature (α := α) i) :=
  measurable_pi_apply (CausalNode.feature i)

/-- `causalFeatureSubset S` is measurable. -/
theorem measurable_causalFeatureSubset [∀ u, MeasurableSpace (α u)] (S : Finset ι) :
    Measurable (causalFeatureSubset (α := α) S) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (CausalNode.feature i.1)

private def featureFinset [DecidableEq ι] (S : Finset ι) : Finset (CausalNode ι) :=
  S.image CausalNode.feature

private lemma coe_featureFinset [DecidableEq ι] (S : Finset ι) :
    (featureFinset S : Set (CausalNode ι)) = featureNodeSet S := by
  ext u
  simp [featureFinset, mem_featureNodeSet_iff, eq_comm]

private lemma prot_notMem_featureFinset [DecidableEq ι] (S : Finset ι) :
    CausalNode.prot ∉ featureFinset S := by
  simp [featureFinset]

private lemma label_notMem_featureFinset [DecidableEq ι] (S : Finset ι) :
    CausalNode.label ∉ featureFinset S := by
  simp [featureFinset]

private def singletonBlockEquiv {V : Type*} {β : V → Type*} [∀ v, MeasurableSpace (β v)]
    (v : V) : (∀ u : ({v} : Finset V), β u.1) ≃ᵐ β v where
  toFun f := f ⟨v, Finset.mem_singleton_self v⟩
  invFun y u := (Finset.mem_singleton.mp u.2).symm ▸ y
  left_inv f := by
    ext ⟨u, hu⟩
    rcases Finset.mem_singleton.mp hu with rfl
    rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply (⟨v, Finset.mem_singleton_self v⟩ : ({v} : Finset V))
  measurable_invFun := Measurable.of_eval fun ⟨u, hu⟩ ↦ by
    rcases Finset.mem_singleton.mp hu with rfl
    exact measurable_id

private def featureBlockEquiv [DecidableEq ι] [∀ u, MeasurableSpace (α u)] (S : Finset ι) :
    (∀ u : featureFinset S, α u.1) ≃ᵐ (∀ i : S, α (.feature i.1)) where
  toFun f i := f ⟨.feature i.1, Finset.mem_image_of_mem _ i.2⟩
  invFun g u := by
    cases hu : u.1 with
    | prot => exact (prot_notMem_featureFinset S (hu ▸ u.2)).elim
    | label => exact (label_notMem_featureFinset S (hu ▸ u.2)).elim
    | feature i =>
      have hi : i ∈ S := by
        have hm : CausalNode.feature i ∈ featureFinset S := hu ▸ u.2
        simpa [featureFinset] using hm
      exact g ⟨i, hi⟩
  left_inv f := by
    ext ⟨u, hu⟩
    cases u with
    | prot => exact (prot_notMem_featureFinset S hu).elim
    | label => exact (label_notMem_featureFinset S hu).elim
    | feature i => rfl
  right_inv g := by
    ext ⟨i, hi⟩; rfl
  measurable_toFun := Measurable.of_eval fun i : S ↦
    measurable_pi_apply
      (⟨CausalNode.feature i.1, Finset.mem_image_of_mem _ i.2⟩ : featureFinset S)
  measurable_invFun := Measurable.of_eval fun ⟨u, hu⟩ ↦ by
    cases u with
    | prot => exact (prot_notMem_featureFinset S hu).elim
    | label => exact (label_notMem_featureFinset S hu).elim
    | feature i =>
      have hi : i ∈ S := by simpa [featureFinset] using hu
      exact measurable_pi_apply (⟨i, hi⟩ : S)

private def insertFeatureBlockEquiv [DecidableEq ι] [∀ u, MeasurableSpace (α u)]
    (v : CausalNode ι) (S : Finset ι) (hv : v ∉ featureFinset S) :
    (∀ u : (insert v (featureFinset S) : Finset (CausalNode ι)), α u.1) ≃ᵐ
      (α v × ∀ i : S, α (.feature i.1)) where
  toFun f := (f ⟨v, Finset.mem_insert_self _ _⟩,
    fun i ↦ f ⟨.feature i.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.2)⟩)
  invFun p u :=
    if h : u.1 = v then h.symm ▸ p.1
    else by
      have huS : u.1 ∈ featureFinset S :=
        (Finset.mem_insert.mp u.2).resolve_left h
      exact (featureBlockEquiv S).symm p.2 ⟨u.1, huS⟩
  left_inv f := by
    ext ⟨u, hu⟩
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceDIte]
      have huS : u ∈ featureFinset S := (Finset.mem_insert.mp hu).resolve_left huv
      cases u with
      | prot => exact (prot_notMem_featureFinset S huS).elim
      | label => exact (label_notMem_featureFinset S huS).elim
      | feature i => rfl
  right_inv := fun ⟨y, g⟩ ↦ by
    ext1
    · simp
    · ext ⟨i, hi⟩
      have hne : CausalNode.feature i ≠ v := fun h ↦ hv (h ▸ Finset.mem_image_of_mem _ hi)
      simp [hne, featureBlockEquiv]
  measurable_toFun :=
    (measurable_pi_apply
        (⟨v, Finset.mem_insert_self _ _⟩ :
          (insert v (featureFinset S) : Finset (CausalNode ι)))).prodMk
      (Measurable.of_eval fun i : S ↦
        measurable_pi_apply
          (⟨CausalNode.feature i.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.2)⟩ :
            (insert v (featureFinset S) : Finset (CausalNode ι))))
  measurable_invFun := Measurable.of_eval fun ⟨u, hu⟩ ↦ by
    dsimp only [Equiv.coe_fn_symm_mk]
    by_cases huv : u = v
    · subst huv
      convert measurable_fst using 1
      ext p
      simp
    · have huS : u ∈ featureFinset S := (Finset.mem_insert.mp hu).resolve_left huv
      convert (measurable_pi_apply (⟨u, huS⟩ : featureFinset S)).comp
        ((featureBlockEquiv S).symm.measurable.comp measurable_snd) using 1
      ext p
      simp [dite_eq_right huv]

variable [Fintype ι] [DecidableEq ι] [∀ u, Fintype (α u)]
  [∀ u, MeasurableSpace (α u)] [∀ u, MeasurableSingletonClass (α u)]
  {p : (∀ u : CausalNode ι, α u) → ℝ}

omit [Fintype ι] in
private lemma condMutualInfoRVReal_comp_equiv3_blockProj
    {β₁ β₂ β₃ : Type*}
    [MeasurableSpace β₁] [Fintype β₁] [MeasurableSingletonClass β₁]
    [MeasurableSpace β₂] [Fintype β₂] [MeasurableSingletonClass β₂]
    [MeasurableSpace β₃] [Fintype β₃] [MeasurableSingletonClass β₃]
    (P : Measure (∀ u : CausalNode ι, α u)) [IsFiniteMeasure P]
    (A B C : Finset (CausalNode ι))
    (e₁ : (∀ u : A, α u.1) ≃ᵐ β₁)
    (e₂ : (∀ u : B, α u.1) ≃ᵐ β₂)
    (e₃ : (∀ u : C, α u.1) ≃ᵐ β₃) :
    condMutualInfoRVReal (e₁ ∘ blockProj A) (e₂ ∘ blockProj B) (e₃ ∘ blockProj C) P =
      condMutualInfoRVReal (blockProj (α := α) A) (blockProj B) (blockProj C) P := by
  have hA : AEMeasurable (blockProj (α := α) A) P := (measurable_blockProj A).aemeasurable
  have hB : AEMeasurable (blockProj (α := α) B) P := (measurable_blockProj B).aemeasurable
  have hC : AEMeasurable (blockProj (α := α) C) P := (measurable_blockProj C).aemeasurable
  rw [condMutualInfoRVReal_comp_equiv_left e₁ hA
      (e₂.measurable.comp_aemeasurable hB) (e₃.measurable.comp_aemeasurable hC),
    condMutualInfoRVReal_comp_equiv_mid e₂ hA hB (e₃.measurable.comp_aemeasurable hC),
    condMutualInfoRVReal_comp_equiv_right e₃ hA hB hC]

/-- Bridge for the accuracy coefficient: $I(Y; X_S \mid A, X_{S^c}) = 0$ if and only if
`configCondIndep hp {.label} (featureNodeSet S) ({.prot} ∪ featureNodeSet Sᶜ)`. -/
theorem condMutualInfoRVReal_causalLabel_featureSubset_prot_compl_eq_zero_iff
    (hp : IsProbDist p) (S : Finset ι) :
    condMutualInfoRVReal causalLabel (causalFeatureSubset S)
        (fun x ↦ (causalProt x, causalFeatureSubset Sᶜ x)) hp.toPMF.toMeasure = 0 ↔
      configCondIndep hp {.label} (featureNodeSet S) ({.prot} ∪ featureNodeSet Sᶜ) := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  let A : Finset (CausalNode ι) := {.label}
  let B : Finset (CausalNode ι) := featureFinset S
  let C : Finset (CausalNode ι) := insert .prot (featureFinset Sᶜ)
  have h1 : (causalLabel (α := α)) = singletonBlockEquiv CausalNode.label ∘ blockProj A := rfl
  have h2 : (causalFeatureSubset (α := α) S) = featureBlockEquiv S ∘ blockProj B := rfl
  have h3 : (fun x : ∀ u : CausalNode ι, α u ↦ (causalProt x, causalFeatureSubset Sᶜ x)) =
      insertFeatureBlockEquiv CausalNode.prot Sᶜ (prot_notMem_featureFinset Sᶜ) ∘
        blockProj C := rfl
  rw [h1, h2, h3, condMutualInfoRVReal_comp_equiv3_blockProj]
  have hAB : Disjoint A B := by
    simp [A, B, featureFinset]
  have hAC : Disjoint A C := by
    simp [A, C, featureFinset]
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_insert_right]
    refine ⟨prot_notMem_featureFinset S, ?_⟩
    rw [← Finset.disjoint_coe, coe_featureFinset, coe_featureFinset]
    exact featureNodeSet_compl_disjoint S
  rw [condMutualInfoRVReal_blockProj_eq_zero_iff_configCondIndep hp hAB hAC hBC]
  simp only [A, B, C, Finset.coe_singleton, Finset.coe_insert, coe_featureFinset,
    Set.insert_eq]

/-- Bridge for the unconditioned accuracy variant: $I(Y; X_S \mid X_{S^c}) = 0$ if and only if
`configCondIndep hp {.label} (featureNodeSet S) (featureNodeSet Sᶜ)`. -/
theorem condMutualInfoRVReal_causalLabel_featureSubset_compl_eq_zero_iff
    (hp : IsProbDist p) (S : Finset ι) :
    condMutualInfoRVReal causalLabel (causalFeatureSubset S) (causalFeatureSubset Sᶜ)
        hp.toPMF.toMeasure = 0 ↔
      configCondIndep hp {.label} (featureNodeSet S) (featureNodeSet Sᶜ) := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  let A : Finset (CausalNode ι) := {.label}
  let B : Finset (CausalNode ι) := featureFinset S
  let C : Finset (CausalNode ι) := featureFinset Sᶜ
  have h1 : (causalLabel (α := α)) = singletonBlockEquiv CausalNode.label ∘ blockProj A := rfl
  have h2 : (causalFeatureSubset (α := α) S) = featureBlockEquiv S ∘ blockProj B := rfl
  have h3 : (causalFeatureSubset (α := α) Sᶜ) = featureBlockEquiv Sᶜ ∘ blockProj C := rfl
  rw [h1, h2, h3, condMutualInfoRVReal_comp_equiv3_blockProj]
  have hAB : Disjoint A B := by simp [A, B, featureFinset]
  have hAC : Disjoint A C := by simp [A, C, featureFinset]
  have hBC : Disjoint B C := by
    rw [← Finset.disjoint_coe, coe_featureFinset, coe_featureFinset]
    exact featureNodeSet_compl_disjoint S
  rw [condMutualInfoRVReal_blockProj_eq_zero_iff_configCondIndep hp hAB hAC hBC]
  simp only [A, B, C, Finset.coe_singleton, coe_featureFinset]

/-- Bridge for path-discriminatory subsets: $I(Y; A \mid X_S) = 0$ if and only if
`configCondIndep hp {.label} {.prot} (featureNodeSet S)`. -/
theorem condMutualInfoRVReal_causalLabel_prot_featureSubset_eq_zero_iff
    (hp : IsProbDist p) (S : Finset ι) :
    condMutualInfoRVReal causalLabel causalProt (causalFeatureSubset S) hp.toPMF.toMeasure = 0 ↔
      configCondIndep hp {.label} {.prot} (featureNodeSet S) := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  let A : Finset (CausalNode ι) := {.label}
  let B : Finset (CausalNode ι) := {.prot}
  let C : Finset (CausalNode ι) := featureFinset S
  have h1 : (causalLabel (α := α)) = singletonBlockEquiv CausalNode.label ∘ blockProj A := rfl
  have h2 : (causalProt (α := α)) = singletonBlockEquiv CausalNode.prot ∘ blockProj B := rfl
  have h3 : (causalFeatureSubset (α := α) S) = featureBlockEquiv S ∘ blockProj C := rfl
  rw [h1, h2, h3, condMutualInfoRVReal_comp_equiv3_blockProj]
  have hAB : Disjoint A B := by simp [A, B]
  have hAC : Disjoint A C := by simp [A, C, featureFinset]
  have hBC : Disjoint B C := by simp [B, C, featureFinset]
  rw [condMutualInfoRVReal_blockProj_eq_zero_iff_configCondIndep hp hAB hAC hBC]
  simp only [A, B, C, Finset.coe_singleton, coe_featureFinset]

/-- Bridge for directly connected path-discriminatory subsets: $I(A; Y, X_{K^c} \mid X_K) = 0$ if
and only if `configCondIndep hp {.prot} ({.label} ∪ featureNodeSet Kᶜ) (featureNodeSet K)`. -/
theorem condMutualInfoRVReal_causalProt_label_compl_featureSubset_eq_zero_iff
    (hp : IsProbDist p) (K : Finset ι) :
    condMutualInfoRVReal causalProt (fun x ↦ (causalLabel x, causalFeatureSubset Kᶜ x))
        (causalFeatureSubset K) hp.toPMF.toMeasure = 0 ↔
      configCondIndep hp {.prot} ({.label} ∪ featureNodeSet Kᶜ) (featureNodeSet K) := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  let A : Finset (CausalNode ι) := {.prot}
  let B : Finset (CausalNode ι) := insert .label (featureFinset Kᶜ)
  let C : Finset (CausalNode ι) := featureFinset K
  have h1 : (causalProt (α := α)) = singletonBlockEquiv CausalNode.prot ∘ blockProj A := rfl
  have h2 : (fun x : ∀ u : CausalNode ι, α u ↦ (causalLabel x, causalFeatureSubset Kᶜ x)) =
      insertFeatureBlockEquiv CausalNode.label Kᶜ (label_notMem_featureFinset Kᶜ) ∘
        blockProj B := rfl
  have h3 : (causalFeatureSubset (α := α) K) = featureBlockEquiv K ∘ blockProj C := rfl
  rw [h1, h2, h3, condMutualInfoRVReal_comp_equiv3_blockProj]
  have hAB : Disjoint A B := by simp [A, B, featureFinset]
  have hAC : Disjoint A C := by simp [A, C, featureFinset]
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_insert_left]
    refine ⟨label_notMem_featureFinset K, ?_⟩
    rw [← Finset.disjoint_coe, coe_featureFinset, coe_featureFinset]
    exact (featureNodeSet_compl_disjoint K).symm
  rw [condMutualInfoRVReal_blockProj_eq_zero_iff_configCondIndep hp hAB hAC hBC]
  simp only [A, B, C, Finset.coe_singleton, Finset.coe_insert, coe_featureFinset, Set.insert_eq]

/-- Bridge for causal parent sets of $Y$: $I(Y; A, X_{K^c} \mid X_K) = 0$ if and only if
`configCondIndep hp {.label} ({.prot} ∪ featureNodeSet Kᶜ) (featureNodeSet K)`. -/
theorem condMutualInfoRVReal_causalLabel_prot_compl_featureSubset_eq_zero_iff
    (hp : IsProbDist p) (K : Finset ι) :
    condMutualInfoRVReal causalLabel (fun x ↦ (causalProt x, causalFeatureSubset Kᶜ x))
        (causalFeatureSubset K) hp.toPMF.toMeasure = 0 ↔
      configCondIndep hp {.label} ({.prot} ∪ featureNodeSet Kᶜ) (featureNodeSet K) := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  let A : Finset (CausalNode ι) := {.label}
  let B : Finset (CausalNode ι) := insert .prot (featureFinset Kᶜ)
  let C : Finset (CausalNode ι) := featureFinset K
  have h1 : (causalLabel (α := α)) = singletonBlockEquiv CausalNode.label ∘ blockProj A := rfl
  have h2 : (fun x : ∀ u : CausalNode ι, α u ↦ (causalProt x, causalFeatureSubset Kᶜ x)) =
      insertFeatureBlockEquiv CausalNode.prot Kᶜ (prot_notMem_featureFinset Kᶜ) ∘
        blockProj B := rfl
  have h3 : (causalFeatureSubset (α := α) K) = featureBlockEquiv K ∘ blockProj C := rfl
  rw [h1, h2, h3, condMutualInfoRVReal_comp_equiv3_blockProj]
  have hAB : Disjoint A B := by simp [A, B, featureFinset]
  have hAC : Disjoint A C := by simp [A, C, featureFinset]
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_insert_left]
    refine ⟨prot_notMem_featureFinset K, ?_⟩
    rw [← Finset.disjoint_coe, coe_featureFinset, coe_featureFinset]
    exact (featureNodeSet_compl_disjoint K).symm
  rw [condMutualInfoRVReal_blockProj_eq_zero_iff_configCondIndep hp hAB hAC hBC]
  simp only [A, B, C, Finset.coe_singleton, Finset.coe_insert, coe_featureFinset, Set.insert_eq]

/-- Unconditional bridge for $(Y, A)$: $I(Y; A) = 0$ if and only if
`configCondIndep hp {.label} {.prot} ∅`. -/
theorem mutualInfoRVReal_causalLabel_prot_eq_zero_iff (hp : IsProbDist p) :
    mutualInfoRVReal causalLabel causalProt hp.toPMF.toMeasure = 0 ↔
      configCondIndep hp {.label} {.prot} ∅ := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  let A : Finset (CausalNode ι) := {.label}
  let B : Finset (CausalNode ι) := {.prot}
  have h1 : (causalLabel (α := α)) = singletonBlockEquiv CausalNode.label ∘ blockProj A := rfl
  have h2 : (causalProt (α := α)) = singletonBlockEquiv CausalNode.prot ∘ blockProj B := rfl
  rw [h1, h2,
    mutualInfoRVReal_comp_equiv_left _ (measurable_blockProj A).aemeasurable
      ((singletonBlockEquiv CausalNode.prot).measurable.comp
        (measurable_blockProj B)).aemeasurable,
    mutualInfoRVReal_comp_equiv_right _ (measurable_blockProj A).aemeasurable
      (measurable_blockProj B).aemeasurable,
    mutualInfoRVReal_blockProj_eq_zero_iff_configCondIndep hp (by simp [A, B])]
  simp only [A, B, Finset.coe_singleton]

/-- Unconditional bridge for $(X_S, A)$: $I(X_S; A) = 0$ if and only if
`configCondIndep hp (featureNodeSet S) {.prot} ∅`. -/
theorem mutualInfoRVReal_causalFeatureSubset_prot_eq_zero_iff (hp : IsProbDist p) (S : Finset ι) :
    mutualInfoRVReal (causalFeatureSubset S) causalProt hp.toPMF.toMeasure = 0 ↔
      configCondIndep hp (featureNodeSet S) {.prot} ∅ := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  let A : Finset (CausalNode ι) := featureFinset S
  let B : Finset (CausalNode ι) := {.prot}
  have h1 : (causalFeatureSubset (α := α) S) = featureBlockEquiv S ∘ blockProj A := rfl
  have h2 : (causalProt (α := α)) = singletonBlockEquiv CausalNode.prot ∘ blockProj B := rfl
  rw [h1, h2,
    mutualInfoRVReal_comp_equiv_left _ (measurable_blockProj A).aemeasurable
      ((singletonBlockEquiv CausalNode.prot).measurable.comp
        (measurable_blockProj B)).aemeasurable,
    mutualInfoRVReal_comp_equiv_right _ (measurable_blockProj A).aemeasurable
      (measurable_blockProj B).aemeasurable,
    mutualInfoRVReal_blockProj_eq_zero_iff_configCondIndep hp (by simp [A, B, featureFinset])]
  simp only [A, B, Finset.coe_singleton, coe_featureFinset]

/-- Conditional bridge for $(X_S, A \mid Y)$: $I(X_S; A \mid Y) = 0$ if and only if
`configCondIndep hp (featureNodeSet S) {.prot} {.label}`. -/
theorem condMutualInfoRVReal_causalFeatureSubset_prot_label_eq_zero_iff
    (hp : IsProbDist p) (S : Finset ι) :
    condMutualInfoRVReal (causalFeatureSubset S) causalProt causalLabel hp.toPMF.toMeasure = 0 ↔
      configCondIndep hp (featureNodeSet S) {.prot} {.label} := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  let A : Finset (CausalNode ι) := featureFinset S
  let B : Finset (CausalNode ι) := {.prot}
  let C : Finset (CausalNode ι) := {.label}
  have h1 : (causalFeatureSubset (α := α) S) = featureBlockEquiv S ∘ blockProj A := rfl
  have h2 : (causalProt (α := α)) = singletonBlockEquiv CausalNode.prot ∘ blockProj B := rfl
  have h3 : (causalLabel (α := α)) = singletonBlockEquiv CausalNode.label ∘ blockProj C := rfl
  rw [h1, h2, h3, condMutualInfoRVReal_comp_equiv3_blockProj]
  have hAB : Disjoint A B := by simp [A, B, featureFinset]
  have hAC : Disjoint A C := by simp [A, C, featureFinset]
  have hBC : Disjoint B C := by simp [B, C]
  rw [condMutualInfoRVReal_blockProj_eq_zero_iff_configCondIndep hp hAB hAC hBC]
  simp only [A, B, C, Finset.coe_singleton, coe_featureFinset]

end CausalCoordinateBridges

end Papers.arxiv_2106_00772
