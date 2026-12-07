module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_14537.SternBrocotTree

import Mathlib.Tactic

/-!
# Triangle Ideals ($\lideal$-Sets) and Farey Boundary Paths

Formalization of Section 4 (Definition 4.2, (4.3)--(4.9)) of Shai Haran,
*Meditations on the Farey Fractal* (`arXiv:2105.14537v2`).

## Main declarations

- `Papers.arxiv_2105_14537.IdealSet`: finite $\unlhd$-downward-closed subsets ($\lideal$-sets)
  $\mathcal{C}$ of $\underline{\mathbb{Q}}^+$, equipped with `SetLike`, lattice operations
  $\cap$ and $\cup$, degree $m = 1 + \#c$, and root-path ideals $c_v$.
- `Papers.arxiv_2105_14537.IdealSet.maxSet`,
  `Papers.arxiv_2105_14537.IdealSet.eq_biUnion_maxSet`,
  `Papers.arxiv_2105_14537.IdealSet.eraseMax`,
  `Papers.arxiv_2105_14537.IdealSet.insertMotherClosed`: $\lideal$-maximal leaves $c^{\max}$,
  decomposition $c = \bigcup_{v \in c^{\max}} c_v$, and single-element removal/insertion.
- `Papers.arxiv_2105_14537.IdealSet.vertex`,
  `Papers.arxiv_2105_14537.IdealSet.isFareyEdge_vertex`,
  `Papers.arxiv_2105_14537.FareyPath`, `Papers.arxiv_2105_14537.idealSetEquivFareyPath`:
  ordered boundary vertices $c_0 = \underline{0} < c_1 < \dots < c_m = \underline{\infty}$, Farey
  edge chain $\partial c$, and bijection between $\mathcal{C}$ and Farey paths from $\underline{0}$
  to $\underline{\infty}$.

## Source correspondence

- Definition 4.2: `Papers.arxiv_2105_14537.IdealSet`,
  `Papers.arxiv_2105_14537.IdealSet.closed_mother`.
- Equation (4.3): `Papers.arxiv_2105_14537.IdealSet.instDistribLattice`,
  `Papers.arxiv_2105_14537.IdealSet.instOrderBot`.
- Equation (4.4): `Papers.arxiv_2105_14537.IdealSet.m`.
- Equations (4.5)--(4.6): `Papers.arxiv_2105_14537.IdealSet.rootPathIdeal`,
  `Papers.arxiv_2105_14537.IdealSet.rootPathIdeal_inter`,
  `Papers.arxiv_2105_14537.IdealSet.rootPathIdeal_le_iff`.
- Equation (4.7): `Papers.arxiv_2105_14537.IdealSet.maxSet`,
  `Papers.arxiv_2105_14537.IdealSet.eq_biUnion_maxSet`.
- Equations (4.8)--(4.9): `Papers.arxiv_2105_14537.IdealSet.sortedList`,
  `Papers.arxiv_2105_14537.IdealSet.vertex`,
  `Papers.arxiv_2105_14537.IdealSet.isFareyEdge_vertex`,
  `Papers.arxiv_2105_14537.IdealSet.boundaryEdges`,
  `Papers.arxiv_2105_14537.FareyPath`, `Papers.arxiv_2105_14537.idealSetEquivFareyPath`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14537

/-! ### Part 1: $\lideal$-Sets (`IdealSet`), Lattice Operations, and Maximal Leaves -/

/-- A $\lideal$-set $c \in \mathcal{C}$ (Definition 4.2): a finite subset of
$\underline{\mathbb{Q}}^+$ downward closed under the Stern--Brocot tree partial order
$\unlhd$. -/
@[ext]
structure IdealSet where
  /-- Underlying `Finset PosRatPair` of elements of $c$. -/
  carrier : Finset PosRatPair
  /-- Downward closure under `PosRatPair.TreeLE`. -/
  closed_tree : ∀ {u v : PosRatPair}, v ∈ carrier → u.TreeLE v → u ∈ carrier
  deriving DecidableEq

/-- A polygonal Farey path from $\underline{0}$ to $\underline{\infty}$ ((4.9)):
a nonempty chain $[v_0, v_1, \dots, v_m]$ in $\mathcal{G}_0$ with $v_0 = \underline{0}$,
$v_m = \underline{\infty}$, and every consecutive pair an oriented Farey edge. -/
@[ext]
structure FareyPath where
  /-- Sequence of vertices along the path. -/
  vertices : List FareyVertex
  /-- The path starts at $\underline{0}$. -/
  head_eq_zero : vertices.head? = some FareyVertex.zero
  /-- The path ends at $\underline{\infty}$. -/
  last_eq_infty : vertices.getLast? = some FareyVertex.infty
  /-- Every consecutive pair $(v_{i-1}, v_i)$ lies in $\mathcal{G}_1$. -/
  isChain_edge : vertices.IsChain IsFareyEdge
  deriving DecidableEq

namespace IdealSet

instance instSetLike : SetLike IdealSet PosRatPair where
  coe c := (c.carrier : Set PosRatPair)
  coe_injective c₁ c₂ h := by
    cases c₁; cases c₂; congr 1
    exact Finset.coe_injective h

@[simp, grind =] lemma mem_carrier {c : IdealSet} {v : PosRatPair} :
    v ∈ c.carrier ↔ v ∈ c := Iff.rfl

/-- Downward closure under the mother map (Definition 4.2): $v \in c \implies M(v) \in c$. -/
theorem closed_mother (c : IdealSet) {v : PosRatPair} (hv : v ∈ c) : v.mother ∈ c :=
  c.closed_tree hv v.mother_treeLE

/-- Cardinality $\#c$ of a $\lideal$-set $c$. -/
@[expose] def card (c : IdealSet) : ℕ := c.carrier.card

lemma card_def (c : IdealSet) : c.card = c.carrier.card := rfl

/-- Boundary degree $m = 1 + \#c \ge 1$ ((4.4)), so $c \in \mathcal{C}_m$. -/
@[expose] def m (c : IdealSet) : ℕ := c.carrier.card + 1

lemma m_def (c : IdealSet) : c.m = c.carrier.card + 1 := rfl

lemma one_le_m (c : IdealSet) : 1 ≤ c.m := Nat.succ_pos _

/-- Empty $\lideal$-set $\emptyset \in \mathcal{C}_1$. -/
@[expose] def empty : IdealSet where
  carrier := ∅
  closed_tree h _ := absurd h (Finset.notMem_empty _)

instance instInhabited : Inhabited IdealSet := ⟨empty⟩

@[simp] lemma notMem_empty (v : PosRatPair) : v ∉ empty := Finset.notMem_empty v
@[simp, grind =] lemma carrier_empty : empty.carrier = ∅ := rfl
@[simp, grind =] lemma card_empty : empty.card = 0 := rfl
@[simp, grind =] lemma m_empty : empty.m = 1 := rfl

lemma eq_empty_iff_m_eq_one {c : IdealSet} : c = empty ↔ c.m = 1 := by
  constructor
  · rintro rfl; rfl
  · intro hm
    ext v
    have hcard : c.carrier.card = 0 := by rw [m_def] at hm; omega
    simp [Finset.card_eq_zero.mp hcard]

lemma nonempty_iff_two_le_m {c : IdealSet} : c.carrier.Nonempty ↔ 2 ≤ c.m := by
  rw [m_def, ← Finset.card_pos]
  omega

lemma one_mem_of_nonempty {c : IdealSet} (hc : c.carrier.Nonempty) : PosRatPair.one ∈ c := by
  obtain ⟨v, hv⟩ := hc
  exact c.closed_tree hv (PosRatPair.one_treeLE v)

/-- Root $\lideal$-set $\{\underline{1}\} \in \mathcal{C}_2$. -/
@[expose] def root : IdealSet where
  carrier := {PosRatPair.one}
  closed_tree {u v} hv huv := by
    rw [Finset.mem_singleton] at hv ⊢
    subst hv
    exact PosRatPair.treeLE_antisymm huv (PosRatPair.one_treeLE u)

@[simp, grind =] lemma mem_root {v : PosRatPair} : v ∈ root ↔ v = PosRatPair.one :=
  Finset.mem_singleton

@[simp, grind =] lemma card_root : root.card = 1 := rfl
@[simp, grind =] lemma m_root : root.m = 2 := rfl

/-- Lattice intersection $c \cap c'$ of two $\lideal$-sets ((4.3)). -/
instance instInter : Inter IdealSet where
  inter c₁ c₂ :=
    { carrier := c₁.carrier ∩ c₂.carrier
      closed_tree := fun hv huv ↦
        Finset.mem_inter.mpr ⟨c₁.closed_tree (Finset.mem_inter.mp hv).1 huv,
          c₂.closed_tree (Finset.mem_inter.mp hv).2 huv⟩ }

/-- Lattice union $c \cup c'$ of two $\lideal$-sets ((4.3)). -/
instance instUnion : Union IdealSet where
  union c₁ c₂ :=
    { carrier := c₁.carrier ∪ c₂.carrier
      closed_tree := fun hv huv ↦ by
        rcases Finset.mem_union.mp hv with h | h
        · exact Finset.mem_union.mpr (Or.inl (c₁.closed_tree h huv))
        · exact Finset.mem_union.mpr (Or.inr (c₂.closed_tree h huv)) }

@[simp, grind =] lemma mem_inter {c₁ c₂ : IdealSet} {v : PosRatPair} :
    v ∈ c₁ ∩ c₂ ↔ v ∈ c₁ ∧ v ∈ c₂ := Finset.mem_inter

@[simp, grind =] lemma mem_union {c₁ c₂ : IdealSet} {v : PosRatPair} :
    v ∈ c₁ ∪ c₂ ↔ v ∈ c₁ ∨ v ∈ c₂ := Finset.mem_union

@[simp, grind =] lemma carrier_inter (c₁ c₂ : IdealSet) :
    (c₁ ∩ c₂).carrier = c₁.carrier ∩ c₂.carrier := rfl

@[simp, grind =] lemma carrier_union (c₁ c₂ : IdealSet) :
    (c₁ ∪ c₂).carrier = c₁.carrier ∪ c₂.carrier := rfl

/-- Partial order on $\mathcal{C}$ by subset inclusion. -/
instance instPartialOrder : PartialOrder IdealSet where
  le c₁ c₂ := c₁.carrier ⊆ c₂.carrier
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h₁ h₂ := IdealSet.ext (Finset.Subset.antisymm h₁ h₂)

/-- Distributive lattice structure on $\mathcal{C}$ ((4.3)). -/
instance instDistribLattice : DistribLattice IdealSet where
  inf := (· ∩ ·)
  inf_le_left _ _ := Finset.inter_subset_left
  inf_le_right _ _ := Finset.inter_subset_right
  le_inf _ _ _ := Finset.subset_inter
  sup := (· ∪ ·)
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ := Finset.union_subset
  le_sup_inf c₁ c₂ c₃ := fun v hv ↦ by
    change v ∈ (c₁ ∪ c₂) ∩ (c₁ ∪ c₃) at hv
    change v ∈ c₁ ∪ c₂ ∩ c₃
    simp only [mem_inter, mem_union] at hv ⊢
    tauto

/-- Least element $\bot = \emptyset$ in $\mathcal{C}$. -/
instance instOrderBot : OrderBot IdealSet where
  bot := empty
  bot_le _ := Finset.empty_subset _

@[simp, grind =] lemma bot_eq_empty : (⊥ : IdealSet) = empty := rfl
lemma le_iff_subset {c₁ c₂ : IdealSet} : c₁ ≤ c₂ ↔ c₁.carrier ⊆ c₂.carrier := Iff.rfl

/-- Principal root-path ideal $c_v = \{u \in \underline{\mathbb{Q}}^+ \mid u \unlhd v\} \in
\mathcal{C}$ ((4.5)). -/
@[expose] noncomputable def rootPathIdeal (v : PosRatPair) : IdealSet where
  carrier := v.rootPath
  closed_tree {u w} hw huw := by
    rw [PosRatPair.mem_rootPath_iff] at hw ⊢
    exact PosRatPair.treeLE_trans huw hw

@[simp, grind =] lemma mem_rootPathIdeal {u v : PosRatPair} :
    u ∈ rootPathIdeal v ↔ u.TreeLE v := PosRatPair.mem_rootPath_iff

@[simp, grind =] lemma carrier_rootPathIdeal (v : PosRatPair) :
    (rootPathIdeal v).carrier = v.rootPath := rfl

/-- Intersection of principal root-path ideals ((4.6)):
$c_{v_1} \cap c_{v_2} = c_{v_1 \Lambda v_2}$. -/
theorem rootPathIdeal_inter (v₁ v₂ : PosRatPair) :
    rootPathIdeal v₁ ∩ rootPathIdeal v₂ = rootPathIdeal (v₁.treeInf v₂) := by
  ext u
  change u ∈ rootPathIdeal v₁ ∩ rootPathIdeal v₂ ↔ u ∈ rootPathIdeal (v₁.treeInf v₂)
  rw [mem_inter, mem_rootPathIdeal, mem_rootPathIdeal, mem_rootPathIdeal,
    PosRatPair.treeLE_treeInf_iff]

/-- Inclusion of principal root-path ideals: $c_{v_1} \subseteq c_{v_2} \iff v_1 \unlhd v_2$. -/
theorem rootPathIdeal_le_iff {v₁ v₂ : PosRatPair} :
    rootPathIdeal v₁ ≤ rootPathIdeal v₂ ↔ v₁.TreeLE v₂ :=
  ⟨fun h ↦ mem_rootPathIdeal.mp (h (mem_rootPathIdeal.mpr (PosRatPair.treeLE_refl v₁))),
    fun h _ hu ↦ mem_rootPathIdeal.mpr (PosRatPair.treeLE_trans (mem_rootPathIdeal.mp hu) h)⟩

/-- $\lideal$-maximal elements (leaves) $c^{\max} = \{v \in c \mid v + v_+ \notin c \land
v + v_- \notin c\}$ ((4.7)). -/
@[expose] noncomputable def maxSet (c : IdealSet) : Finset PosRatPair :=
  c.carrier.filter fun v ↦ v.upperChild ∉ c.carrier ∧ v.lowerChild ∉ c.carrier

lemma maxSet_def (c : IdealSet) :
    c.maxSet = c.carrier.filter fun v ↦ v.upperChild ∉ c.carrier ∧ v.lowerChild ∉ c.carrier := rfl

@[simp, grind =] lemma mem_maxSet {c : IdealSet} {v : PosRatPair} :
    v ∈ c.maxSet ↔ v ∈ c ∧ v.upperChild ∉ c ∧ v.lowerChild ∉ c := by
  simp [maxSet_def]

lemma maxSet_subset (c : IdealSet) : c.maxSet ⊆ c.carrier := Finset.filter_subset _ _

lemma maxSet_empty : empty.maxSet = ∅ := by ext; simp

private lemma posRatPair_treeDepth_le_of_treeLE {u w : PosRatPair} (h : u.TreeLE w) :
    u.treeDepth ≤ w.treeDepth := by
  rw [PosRatPair.treeLE_def] at h
  rcases h with ⟨k, rfl⟩
  rw [PosRatPair.treeDepth_iterate_mother]
  omega

private lemma posRatPair_eq_or_upperChild_treeLE_or_lowerChild_treeLE {v w : PosRatPair}
    (h : v.TreeLE w) :
    w = v ∨ v.upperChild.TreeLE w ∨ v.lowerChild.TreeLE w := by
  rcases lt_trichotomy v w with hlt | rfl | hlt
  · have hinf : v.treeInf w = v := PosRatPair.treeLE_iff_treeInf_eq_left.mp h
    have hc := (PosRatPair.lt_iff_treeInf_child_treeLE v w).mp hlt
    rw [hinf] at hc
    rcases hc with hup | hlo
    · exact Or.inr (Or.inl hup)
    · exfalso
      have hd := posRatPair_treeDepth_le_of_treeLE hlo
      rw [PosRatPair.treeDepth_lowerChild] at hd
      omega
  · exact Or.inl rfl
  · have hinf : w.treeInf v = v := by
      rw [PosRatPair.treeInf_comm]; exact PosRatPair.treeLE_iff_treeInf_eq_left.mp h
    have hc := (PosRatPair.lt_iff_treeInf_child_treeLE w v).mp hlt
    rw [hinf] at hc
    rcases hc with hup | hlo
    · exfalso
      have hd := posRatPair_treeDepth_le_of_treeLE hup
      rw [PosRatPair.treeDepth_upperChild] at hd
      omega
    · exact Or.inr (Or.inr hlo)

private lemma upperChild_treeLE_self (v : PosRatPair) : v.TreeLE v.upperChild :=
  (PosRatPair.treeLE_def _ _).mpr ⟨1, PosRatPair.mother_upperChild v⟩

private lemma lowerChild_treeLE_self (v : PosRatPair) : v.TreeLE v.lowerChild :=
  (PosRatPair.treeLE_def _ _).mpr ⟨1, PosRatPair.mother_lowerChild v⟩

/-- Equivalence between `maxSet` and $\unlhd$-maximal elements of $c$ ((4.7)). -/
theorem mem_maxSet_iff_treeLE_maximal {c : IdealSet} {v : PosRatPair} :
    v ∈ c.maxSet ↔ v ∈ c ∧ ∀ w ∈ c, v.TreeLE w → w = v := by
  rw [mem_maxSet]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hu, hl⟩ w hw hvw
    rcases posRatPair_eq_or_upperChild_treeLE_or_lowerChild_treeLE hvw with rfl | hup | hlo
    · rfl
    · exact absurd (c.closed_tree hw hup) hu
    · exact absurd (c.closed_tree hw hlo) hl
  · intro hmax
    exact ⟨fun hu ↦ v.lt_upperChild.ne' (hmax v.upperChild hu (upperChild_treeLE_self v)),
      fun hl ↦ v.lowerChild_lt.ne (hmax v.lowerChild hl (lowerChild_treeLE_self v))⟩

lemma maxSet_nonempty {c : IdealSet} (hc : c.carrier.Nonempty) : c.maxSet.Nonempty := by
  obtain ⟨v, hv, hmax⟩ := c.carrier.exists_max_image PosRatPair.l1Norm hc
  refine ⟨v, mem_maxSet.mpr ⟨hv, ?_, ?_⟩⟩
  · intro hu
    have hlt : v.l1Norm < v.upperChild.l1Norm := by
      have := FareyVertex.one_le_l1Norm v.upperVertex
      simp only [PosRatPair.l1Norm_def, PosRatPair.upperChild_x, PosRatPair.upperChild_y,
        FareyVertex.l1Norm_def] at *
      omega
    exact absurd (hmax v.upperChild hu) hlt.not_ge
  · intro hl
    have hlt : v.l1Norm < v.lowerChild.l1Norm := by
      have := FareyVertex.one_le_l1Norm v.lowerVertex
      simp only [PosRatPair.l1Norm_def, PosRatPair.lowerChild_x, PosRatPair.lowerChild_y,
        FareyVertex.l1Norm_def] at *
      omega
    exact absurd (hmax v.lowerChild hl) hlt.not_ge

/-- Decomposition of a $\lideal$-set by its maximal leaves ((4.7)):
$c = \bigcup_{v \in c^{\max}} c_v$. -/
theorem eq_biUnion_maxSet (c : IdealSet) :
    c.carrier = c.maxSet.biUnion PosRatPair.rootPath := by
  ext u
  rw [Finset.mem_biUnion]
  constructor
  · intro hu
    let S : Finset PosRatPair := c.carrier.filter fun w ↦ u.TreeLE w
    have hS : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, PosRatPair.treeLE_refl u⟩⟩
    obtain ⟨v, hvS, hvmax⟩ := S.exists_max_image PosRatPair.l1Norm hS
    rw [Finset.mem_filter] at hvS
    refine ⟨v, mem_maxSet_iff_treeLE_maximal.mpr ⟨hvS.1, fun w hw hvw ↦ ?_⟩,
      PosRatPair.mem_rootPath_iff.mpr hvS.2⟩
    have hwS : w ∈ S := Finset.mem_filter.mpr ⟨hw, PosRatPair.treeLE_trans hvS.2 hvw⟩
    rcases posRatPair_eq_or_upperChild_treeLE_or_lowerChild_treeLE hvw with rfl | hup | hlo
    · rfl
    · have huc := c.closed_tree hw hup
      have hlt : v.l1Norm < v.upperChild.l1Norm := by
        have := FareyVertex.one_le_l1Norm v.upperVertex
        simp only [PosRatPair.l1Norm_def, PosRatPair.upperChild_x, PosRatPair.upperChild_y,
          FareyVertex.l1Norm_def] at *
        omega
      have huS : v.upperChild ∈ S :=
        Finset.mem_filter.mpr ⟨huc, PosRatPair.treeLE_trans hvS.2 (upperChild_treeLE_self v)⟩
      exact absurd (hvmax v.upperChild huS) hlt.not_ge
    · have hlc := c.closed_tree hw hlo
      have hlt : v.l1Norm < v.lowerChild.l1Norm := by
        have := FareyVertex.one_le_l1Norm v.lowerVertex
        simp only [PosRatPair.l1Norm_def, PosRatPair.lowerChild_x, PosRatPair.lowerChild_y,
          FareyVertex.l1Norm_def] at *
        omega
      have hlS : v.lowerChild ∈ S :=
        Finset.mem_filter.mpr ⟨hlc, PosRatPair.treeLE_trans hvS.2 (lowerChild_treeLE_self v)⟩
      exact absurd (hvmax v.lowerChild hlS) hlt.not_ge
  · rintro ⟨v, hv, hu⟩
    exact c.closed_tree (maxSet_subset c hv) (PosRatPair.mem_rootPath_iff.mp hu)

/-- Removing a maximal element $v \in c^{\max}$ yields a $\lideal$-set $c \setminus \{v\}$. -/
@[expose]
noncomputable def eraseMax (c : IdealSet) {v : PosRatPair} (hv : v ∈ c.maxSet) : IdealSet where
  carrier := c.carrier.erase v
  closed_tree {u w} hw huw := by
    rw [Finset.mem_erase] at hw ⊢
    refine ⟨fun hu ↦ ?_, c.closed_tree hw.2 huw⟩
    subst hu
    exact hw.1 ((mem_maxSet_iff_treeLE_maximal.mp hv).2 w hw.2 huw)

@[simp, grind =] lemma mem_eraseMax {c : IdealSet} {v w : PosRatPair} (hv : v ∈ c.maxSet) :
    w ∈ c.eraseMax hv ↔ w ≠ v ∧ w ∈ c := Finset.mem_erase

@[simp, grind =] lemma card_eraseMax {c : IdealSet} {v : PosRatPair} (hv : v ∈ c.maxSet) :
    (c.eraseMax hv).card = c.card - 1 :=
  Finset.card_erase_of_mem (maxSet_subset c hv)

@[simp, grind =] lemma m_eraseMax {c : IdealSet} {v : PosRatPair} (hv : v ∈ c.maxSet) :
    (c.eraseMax hv).m = c.m - 1 := by
  have hc : 1 ≤ c.card := Finset.card_pos.mpr ⟨v, maxSet_subset c hv⟩
  rw [m_def, ← card_def, card_eraseMax, m_def, ← card_def]
  omega

/-- Adding a new element $w \notin c$ whose mother already belongs to $c$ (or $w = \underline{1}$)
yields a $\lideal$-set $c \cup \{w\}$. -/
@[expose] def insertMotherClosed (c : IdealSet) {w : PosRatPair}
    (hm : w = PosRatPair.one ∨ w.mother ∈ c) : IdealSet where
  carrier := insert w c.carrier
  closed_tree {u v} hv huv := by
    rw [Finset.mem_insert] at hv ⊢
    rcases hv with rfl | hv
    · rw [PosRatPair.treeLE_def] at huv
      rcases huv with ⟨n, rfl⟩
      cases n with
      | zero => exact Or.inl rfl
      | succ k =>
        rw [Function.iterate_succ_apply]
        rcases hm with h1 | hmem
        · rw [h1, PosRatPair.mother_one, Function.iterate_fixed PosRatPair.mother_one]
          exact Or.inl rfl
        · exact Or.inr (c.closed_tree hmem ((PosRatPair.treeLE_def _ _).mpr ⟨k, rfl⟩))
    · exact Or.inr (c.closed_tree hv huv)

@[simp, grind =] lemma mem_insertMotherClosed {c : IdealSet} {w u : PosRatPair}
    (hm : w = PosRatPair.one ∨ w.mother ∈ c) :
    u ∈ c.insertMotherClosed hm ↔ u = w ∨ u ∈ c := Finset.mem_insert

@[simp, grind =] lemma m_insertMotherClosed {c : IdealSet} {w : PosRatPair}
    (hm : w = PosRatPair.one ∨ w.mother ∈ c) (hw : w ∉ c) :
    (c.insertMotherClosed hm).m = c.m + 1 := by
  rw [m_def, insertMotherClosed, Finset.card_insert_of_notMem hw, m_def]

/-! ### Part 2: Boundary Vertices, Farey Paths, and Bijection with $\mathcal{C}$ -/

/-- Strictly increasing sorted list $c_1 < \dots < c_{m-1}$ of elements of $c$ ((4.8)). -/
@[expose] def sortedList (c : IdealSet) : List PosRatPair := c.carrier.sort

lemma sortedList_def (c : IdealSet) : c.sortedList = c.carrier.sort := rfl

@[simp, grind =] lemma length_sortedList (c : IdealSet) : c.sortedList.length = c.card :=
  Finset.length_sort _

@[simp, grind =] lemma mem_sortedList {c : IdealSet} {v : PosRatPair} :
    v ∈ c.sortedList ↔ v ∈ c := Finset.mem_sort _

lemma sortedLT_sortedList (c : IdealSet) : c.sortedList.SortedLT := Finset.sortedLT_sort _

lemma nodup_sortedList (c : IdealSet) : c.sortedList.Nodup := (sortedLT_sortedList c).nodup

/-- Full vertex list $[\underline{0}, c_1, \dots, c_{m-1}, \underline{\infty}]$ in `FareyVertex`
((4.9)). -/
@[expose] def vertexList (c : IdealSet) : List FareyVertex :=
  FareyVertex.zero :: (c.sortedList.map PosRatPair.toVertex ++ [FareyVertex.infty])

lemma vertexList_def (c : IdealSet) :
    c.vertexList =
      FareyVertex.zero :: (c.sortedList.map PosRatPair.toVertex ++ [FareyVertex.infty]) := rfl

@[simp, grind =] lemma length_vertexList (c : IdealSet) : c.vertexList.length = c.m + 1 := by
  rw [vertexList_def, List.length_cons, List.length_append, List.length_map,
    length_sortedList, List.length_singleton, m_def, card_def]

lemma sortedLT_vertexList (c : IdealSet) : c.vertexList.SortedLT := by
  have h1 : (c.sortedList.map PosRatPair.toVertex).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_map]
    exact (sortedLT_sortedList c).pairwise.imp fun h ↦ PosRatPair.strictMono_toVertex h
  have h2 : (c.sortedList.map PosRatPair.toVertex ++ [FareyVertex.infty]).SortedLT := by
    rw [List.sortedLT_iff_pairwise]
    refine List.pairwise_append.mpr ⟨h1.pairwise, List.pairwise_singleton _ _, ?_⟩
    rintro a ha b hb
    rw [List.mem_map] at ha
    rw [List.mem_singleton] at hb
    rcases ha with ⟨v, _, rfl⟩
    subst hb
    exact PosRatPair.toVertex_lt_infty v
  rw [vertexList_def, List.sortedLT_iff_pairwise]
  refine List.pairwise_cons.mpr ⟨fun a ha ↦ ?_, h2.pairwise⟩
  rcases List.mem_append.mp ha with ha1 | ha2
  · rcases List.mem_map.mp ha1 with ⟨v, _, rfl⟩
    exact PosRatPair.zero_lt_toVertex v
  · rw [List.mem_singleton.mp ha2]
    exact FareyVertex.zero_lt_infty

/-- Indexed boundary vertex $c_i \in \mathcal{G}_0$ for $i \in \mathrm{Fin}(m + 1)$
((4.8)--(4.9)). -/
@[expose] def vertex (c : IdealSet) (i : Fin (c.m + 1)) : FareyVertex :=
  c.vertexList[i.1]'(by rw [length_vertexList]; exact i.2)

lemma vertex_def (c : IdealSet) (i : Fin (c.m + 1)) :
    c.vertex i = c.vertexList[i.1]'(by rw [length_vertexList]; exact i.2) := rfl

@[simp, grind =] lemma vertex_zero (c : IdealSet) : c.vertex 0 = FareyVertex.zero := rfl

@[simp, grind =] lemma vertex_last (c : IdealSet) :
    c.vertex (Fin.last c.m) = FareyVertex.infty := by
  have h1 : c.vertexList.length = c.m + 1 := length_vertexList c
  have h2 : c.vertex (Fin.last c.m) = c.vertexList[c.m]'(by rw [h1]; omega) := rfl
  rw [h2]
  have hlast : c.vertexList.getLast? = some FareyVertex.infty := by
    rw [vertexList_def, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
    simp
  rw [List.getLast?_eq_getElem?] at hlast
  have hlt : c.vertexList.length - 1 < c.vertexList.length := by rw [h1]; omega
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hlast
  have hget : c.vertexList[c.m]'(by rw [h1]; omega) =
      c.vertexList[c.vertexList.length - 1]'hlt := by congr 1; omega
  rw [hget, hlast]

lemma strictMono_vertex (c : IdealSet) : StrictMono c.vertex := fun _ _ hij ↦
  (sortedLT_vertexList c).pairwise.rel_get_of_lt hij

lemma vertex_injective (c : IdealSet) : Function.Injective c.vertex :=
  (strictMono_vertex c).injective

lemma mem_range_vertex_iff {c : IdealSet} {u : FareyVertex} :
    u ∈ Set.range c.vertex ↔ u = FareyVertex.zero ∨ u = FareyVertex.infty ∨
      ∃ v ∈ c, (v : FareyVertex) = u := by
  constructor
  · rintro ⟨i, rfl⟩
    have hmem : c.vertex i ∈ c.vertexList := List.getElem_mem _
    simp only [vertexList_def, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_nil_iff, or_false, mem_sortedList] at hmem
    rcases hmem with h0 | ⟨v, hv, hveq⟩ | hinf
    · exact Or.inl h0
    · exact Or.inr (Or.inr ⟨v, hv, hveq⟩)
    · exact Or.inr (Or.inl hinf)
  · rintro (rfl | rfl | ⟨v, hv, rfl⟩)
    · exact ⟨0, vertex_zero c⟩
    · exact ⟨Fin.last c.m, vertex_last c⟩
    · have hmem : (v : FareyVertex) ∈ c.vertexList := by simp [vertexList_def, hv]
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨j, (length_vertexList c) ▸ hj⟩, hget⟩

lemma vertex_posRat_of_ne {c : IdealSet} {i : Fin (c.m + 1)} (hi0 : i ≠ 0)
    (hil : i ≠ Fin.last c.m) : ∃ v ∈ c, (v : FareyVertex) = c.vertex i := by
  rcases mem_range_vertex_iff.mp (Set.mem_range_self i) with h0 | hi | h
  · exact absurd ((vertex_injective c) (h0.trans (vertex_zero c).symm)) hi0
  · exact absurd ((vertex_injective c) (hi.trans (vertex_last c).symm)) hil
  · exact h

/-- Tree comparison `v.TreeLE z` for any `z` strictly between `v.lowerVertex` and
`v.upperVertex`. -/
lemma treeLE_of_between_lower_upper {v z : PosRatPair}
    (hl : v.lowerVertex < (z : FareyVertex)) (hu : (z : FareyVertex) < v.upperVertex) :
    v.TreeLE z := by
  obtain ⟨a, b, ha, hb, hzx, hzy⟩ :=
    v.isFareyEdge_lower_upper.exists_pos_linear_combination_of_between hl hu
  have hzx' : z.x = a * v.lowerVertex.x + b * v.upperVertex.x := hzx
  have hzy' : z.y = a * v.lowerVertex.y + b * v.upperVertex.y := hzy
  have hcop : Nat.Coprime a b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd : Nat.gcd a b ∣ Nat.gcd z.x z.y := by
      refine Nat.dvd_gcd ?_ ?_
      · rw [hzx']
        exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) _)
      · rw [hzy']
        exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) _)
    rw [z.coprime.gcd_eq_one, Nat.dvd_one] at hdvd
    exact hdvd
  let u : PosRatPair := ⟨a, b, ha, hb, hcop⟩
  have huz : u.act v.toSL2Nat = z := by
    have hlowx : (v.lowerVertex.x : ℤ) = v.toSL2Nat.1.1 0 0 := by
      simp [PosRatPair.lowerVertex_def]
    have hlowy : (v.lowerVertex.y : ℤ) = v.toSL2Nat.1.1 0 1 := by
      simp [PosRatPair.lowerVertex_def]
    have hupx : (v.upperVertex.x : ℤ) = v.toSL2Nat.1.1 1 0 := by
      simp [PosRatPair.upperVertex_def]
    have hupy : (v.upperVertex.y : ℤ) = v.toSL2Nat.1.1 1 1 := by
      simp [PosRatPair.upperVertex_def]
    ext <;> apply Int.ofNat_inj.mp
    · rw [PosRatPair.act_x, ← hlowx, ← hupx, hzx']; push_cast; ring
    · rw [PosRatPair.act_y, ← hlowy, ← hupy, hzy']; push_cast; ring
  rw [PosRatPair.treeLE_iff_exists_mul_toSL2Nat]
  refine ⟨u.toSL2Nat, ?_⟩
  rw [← PosRatPair.toSL2Nat_act, huz]

private lemma vertexList_eraseMax (c : IdealSet) {v : PosRatPair} (hv : v ∈ c.maxSet) :
    ∃ l r : List FareyVertex,
      (c.eraseMax hv).vertexList = l ++ [v.lowerVertex, v.upperVertex] ++ r ∧
      c.vertexList = l ++ [v.lowerVertex, (v : FareyVertex), v.upperVertex] ++ r := by
  have hv_mem : v ∈ c := maxSet_subset c hv
  have hn_low : v.lowerVertex ∈ (c.eraseMax hv).vertexList := by
    rcases FareyVertex.eq_zero_or_eq_infty_or_exists_posRatPair v.lowerVertex with h0 | hi | ⟨u, hu⟩
    · simp [vertexList_def, h0]
    · exact absurd hi v.lowerVertex_ne_infty
    · have hu_tree : u.TreeLE v := by
        have := v.lowerVertex_treeLT
        rw [hu, FareyVertex.treeLT_def, FareyVertex.coe_treeLE_coe] at this
        exact this.1
      have hu_ne : u ≠ v := by
        intro heq
        have := v.lowerVertex_treeLT
        rw [hu, heq, FareyVertex.treeLT_def] at this
        exact this.2 rfl
      have hu_mem : u ∈ c.eraseMax hv :=
        (mem_eraseMax hv).mpr ⟨hu_ne, c.closed_tree hv_mem hu_tree⟩
      rw [vertexList_def, hu, List.mem_cons]
      exact Or.inr (List.mem_append_left _ (List.mem_map.mpr
        ⟨u, mem_sortedList.mpr hu_mem, rfl⟩))
  have hn_up : v.upperVertex ∈ (c.eraseMax hv).vertexList := by
    rcases FareyVertex.eq_zero_or_eq_infty_or_exists_posRatPair v.upperVertex with h0 | hi | ⟨w, hw⟩
    · exact absurd h0 v.upperVertex_ne_zero
    · simp [vertexList_def, hi]
    · have hw_tree : w.TreeLE v := by
        have := v.upperVertex_treeLT
        rw [hw, FareyVertex.treeLT_def, FareyVertex.coe_treeLE_coe] at this
        exact this.1
      have hw_ne : w ≠ v := by
        intro heq
        have := v.upperVertex_treeLT
        rw [hw, heq, FareyVertex.treeLT_def] at this
        exact this.2 rfl
      have hw_mem : w ∈ c.eraseMax hv :=
        (mem_eraseMax hv).mpr ⟨hw_ne, c.closed_tree hv_mem hw_tree⟩
      rw [vertexList_def, hw, List.mem_cons]
      exact Or.inr (List.mem_append_left _ (List.mem_map.mpr
        ⟨w, mem_sortedList.mpr hw_mem, rfl⟩))
  have hlt_lu : v.lowerVertex < v.upperVertex := v.isFareyEdge_lower_upper.lt
  have hlt_lv : v.lowerVertex < (v : FareyVertex) := by
    have := v.isFareyEdge_lower_upper.lt_mediant
    rwa [PosRatPair.mediant_isFareyEdge_lower_upper] at this
  have hlt_vu : (v : FareyVertex) < v.upperVertex := by
    have := v.isFareyEdge_lower_upper.mediant_lt
    rwa [PosRatPair.mediant_isFareyEdge_lower_upper] at this
  have hno_between : ∀ z ∈ (c.eraseMax hv).vertexList,
      ¬ (v.lowerVertex < z ∧ z < v.upperVertex) := by
    rintro z hz ⟨hl, hu⟩
    have hmem_c' : z = FareyVertex.zero ∨ z = FareyVertex.infty ∨
        ∃ z' ∈ c.eraseMax hv, (z' : FareyVertex) = z := by
      simp only [vertexList_def, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_nil_iff, or_false, mem_sortedList] at hz
      rcases hz with rfl | ⟨z', hz', rfl⟩ | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨z', hz', rfl⟩)
      · exact Or.inr (Or.inl rfl)
    rcases hmem_c' with rfl | rfl | ⟨z', hz', rfl⟩
    · exact (FareyVertex.zero_le v.lowerVertex).not_gt hl
    · exact (FareyVertex.le_infty v.upperVertex).not_gt hu
    · have htree := treeLE_of_between_lower_upper hl hu
      rw [mem_eraseMax] at hz'
      exact hz'.1 ((mem_maxSet_iff_treeLE_maximal.mp hv).2 z' hz'.2 htree)
  obtain ⟨l, t₁, hl_eq⟩ := List.append_of_mem hn_low
  have hsorted_e := sortedLT_vertexList (c.eraseMax hv)
  have hup_t₁ : v.upperVertex ∈ t₁ := by
    have h := hn_up
    rw [hl_eq, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exfalso
      have hord := List.SortedLT.pairwise hsorted_e
      rw [hl_eq, List.pairwise_append] at hord
      exact (hord.2.2 _ h _ List.mem_cons_self).not_gt hlt_lu
    · exact absurd h hlt_lu.ne'
    · exact h
  obtain ⟨m, r, ht₁_eq⟩ := List.append_of_mem hup_t₁
  have hm_empty : m = [] := by
    cases hm : m with
    | nil => rfl
    | cons z zs =>
      exfalso
      have hord := List.SortedLT.pairwise hsorted_e
      rw [hl_eq, ht₁_eq, hm] at hord
      have hpw := (List.pairwise_append.mp hord).2.1
      have h1 : v.lowerVertex < z := (List.pairwise_cons.mp hpw).1 z (by simp)
      have hpw2 := (List.pairwise_cons.mp hpw).2
      have h2 : z < v.upperVertex :=
        ((List.pairwise_append.mp hpw2).2.2 z (by simp) v.upperVertex (by simp))
      exact hno_between z (by rw [hl_eq, ht₁_eq, hm]; simp) ⟨h1, h2⟩
  subst hm_empty
  have he_eq : (c.eraseMax hv).vertexList = l ++ [v.lowerVertex, v.upperVertex] ++ r := by
    simpa [List.append_assoc] using hl_eq.trans (by rw [ht₁_eq]; simp)
  have hsub : ∀ x : FareyVertex, x ∈ c.vertexList ↔
      x = (v : FareyVertex) ∨ x ∈ (c.eraseMax hv).vertexList := by
    intro x
    simp only [vertexList_def, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_nil_iff, or_false, mem_sortedList, mem_eraseMax]
    constructor
    · rintro (rfl | ⟨w, hw, rfl⟩ | rfl)
      · exact Or.inr (Or.inl rfl)
      · by_cases hwe : w = v
        · subst hwe; exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl ⟨w, ⟨hwe, hw⟩, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | ⟨w, ⟨-, hw⟩, rfl⟩ | rfl)
      · exact Or.inr (Or.inl ⟨v, hv_mem, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
      · exact Or.inr (Or.inr rfl)
  let target := l ++ [v.lowerVertex, (v : FareyVertex), v.upperVertex] ++ r
  have htarget_sorted : target.SortedLT := by
    have hord := (sortedLT_vertexList (c.eraseMax hv)).pairwise
    rw [he_eq] at hord
    rw [List.sortedLT_iff_pairwise]
    simp only [target, List.append_assoc, List.cons_append, List.nil_append] at hord ⊢
    rw [List.pairwise_append] at hord ⊢
    rcases hord with ⟨hl, htail, hcross⟩
    have htail1 := List.pairwise_cons.mp htail
    have htail2 := List.pairwise_cons.mp htail1.2
    refine ⟨hl, ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, htail1.2⟩⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hlt_lv
        · exact hlt_lu.trans_le (le_of_eq_or_lt (by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inl rfl
            · exact Or.inr (htail2.1 x hx)))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hlt_vu
        · exact hlt_vu.trans (htail2.1 x hx)
    · intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hcross x hx v.lowerVertex (by simp)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact (hcross x hx v.lowerVertex (by simp)).trans hlt_lv
        · exact hcross x hx y (by simp [hy])
  have hc_eq : c.vertexList = target := by
    apply List.SortedLT.eq_of_mem_iff (sortedLT_vertexList c) htarget_sorted
    intro x
    rw [hsub x, he_eq]
    simp [target, or_comm, or_left_comm]
  exact ⟨l, r, he_eq, hc_eq⟩

private lemma isChain_insert_mediant {l r : List FareyVertex} {v : PosRatPair}
    (h : (l ++ v.lowerVertex :: v.upperVertex :: r).IsChain IsFareyEdge) :
    (l ++ v.lowerVertex :: (v : FareyVertex) :: v.upperVertex :: r).IsChain IsFareyEdge := by
  induction l with
  | nil =>
    simp only [List.nil_append] at h ⊢
    rcases List.isChain_cons.mp h with ⟨_, htail⟩
    refine List.isChain_cons_cons.mpr ⟨?_, List.isChain_cons_cons.mpr ⟨?_, htail⟩⟩
    · have hm := v.isFareyEdge_lower_upper.left_mediant
      rwa [PosRatPair.mediant_isFareyEdge_lower_upper] at hm
    · have hm := v.isFareyEdge_lower_upper.mediant_right
      rwa [PosRatPair.mediant_isFareyEdge_lower_upper] at hm
  | cons a l ih =>
    simp only [List.cons_append] at h ⊢
    cases l with
    | nil =>
      rcases List.isChain_cons_cons.mp h with ⟨ha, htail⟩
      exact List.isChain_cons_cons.mpr ⟨ha, ih htail⟩
    | cons b l =>
      rcases List.isChain_cons_cons.mp h with ⟨ha, htail⟩
      exact List.isChain_cons_cons.mpr ⟨ha, ih htail⟩

/-- The boundary vertex list of a $\lideal$-set is a chain of oriented Farey edges. -/
lemma isChain_isFareyEdge_vertexList (c : IdealSet) :
    c.vertexList.IsChain IsFareyEdge := by
  have aux : ∀ n : ℕ, ∀ c : IdealSet, c.card ≤ n → c.vertexList.IsChain IsFareyEdge := by
    intro n
    induction n with
    | zero =>
      intro c hn
      have h0 : c = empty := IdealSet.ext (Finset.card_eq_zero.mp (by rw [card_def] at hn; omega))
      subst h0
      have hs0 : empty.sortedList = [] := by simp [sortedList_def]
      simp [vertexList_def, hs0]
    | succ n ih =>
      intro c hn
      rcases Finset.eq_empty_or_nonempty c.carrier with h0 | hc
      · have hce : c = empty := IdealSet.ext h0
        subst hce
        have hs0 : empty.sortedList = [] := by simp [sortedList_def]
        simp [vertexList_def, hs0]
      · obtain ⟨v, hv⟩ := maxSet_nonempty hc
        have hc' : (c.eraseMax hv).card ≤ n := by
          rw [card_eraseMax, card_def]; rw [card_def] at hn; omega
        have hchain' := ih (c.eraseMax hv) hc'
        obtain ⟨l, r, he_eq, hc_eq⟩ := vertexList_eraseMax c hv
        rw [he_eq] at hchain'
        rw [hc_eq]
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hchain' ⊢
        exact isChain_insert_mediant hchain'
  exact aux c.card c le_rfl

/-- Every consecutive boundary pair `(c_i, c_{i+1})` of a $\lideal$-set $c \in \mathcal{C}_m$
forms an oriented Farey edge ((4.9)). -/
theorem isFareyEdge_vertex (c : IdealSet) (i : Fin c.m) :
    IsFareyEdge (c.vertex i.castSucc) (c.vertex i.succ) := by
  have hchain := isChain_isFareyEdge_vertexList c
  rw [List.isChain_iff_getElem] at hchain
  have hi : i.1 + 1 < c.vertexList.length := by rw [length_vertexList]; exact Nat.succ_lt_succ i.2
  exact hchain i.1 hi

/-- Oriented boundary Farey edge `[c_i, c_{i+1}]` for $i \in \mathrm{Fin}(c.m)$
((4.9)). -/
@[expose] def boundaryEdge (c : IdealSet) (i : Fin c.m) : FareyEdge :=
  ⟨(c.vertex i.castSucc, c.vertex i.succ), c.isFareyEdge_vertex i⟩

lemma boundaryEdge_def (c : IdealSet) (i : Fin c.m) :
    c.boundaryEdge i = ⟨(c.vertex i.castSucc, c.vertex i.succ), c.isFareyEdge_vertex i⟩ := rfl

@[simp, grind =] lemma boundaryEdge_fst (c : IdealSet) (i : Fin c.m) :
    (c.boundaryEdge i).1.1 = c.vertex i.castSucc := rfl

@[simp, grind =] lemma boundaryEdge_snd (c : IdealSet) (i : Fin c.m) :
    (c.boundaryEdge i).1.2 = c.vertex i.succ := rfl

/-- Ordered list $\partial c = \{[c_{i-1}, c_i]\}_{i=1}^m$ of boundary Farey edges
((4.9)). -/
@[expose] def boundaryEdges (c : IdealSet) : List FareyEdge :=
  (List.finRange c.m).map c.boundaryEdge

lemma boundaryEdges_def (c : IdealSet) :
    c.boundaryEdges = (List.finRange c.m).map c.boundaryEdge := rfl

@[simp, grind =] lemma length_boundaryEdges (c : IdealSet) : c.boundaryEdges.length = c.m := by
  simp [boundaryEdges_def]

/-- Boundary Farey path `FareyPath` associated to an `IdealSet` ((4.9)). -/
@[expose] def toFareyPath (c : IdealSet) : FareyPath where
  vertices := c.vertexList
  head_eq_zero := rfl
  last_eq_infty := by
    rw [List.getLast?_eq_getElem?, length_vertexList, Nat.add_sub_cancel]
    have h := c.vertex_last
    rw [vertex_def] at h
    simpa [List.getElem?_eq_getElem (by rw [length_vertexList]; omega : c.m < c.vertexList.length)]
      using h
  isChain_edge := isChain_isFareyEdge_vertexList c

end IdealSet

namespace FareyPath

lemma length_ge_two (p : FareyPath) : 2 ≤ p.vertices.length := by
  have hhead := p.head_eq_zero
  have hlast := p.last_eq_infty
  cases h : p.vertices with
  | nil => simp [h] at hhead
  | cons a t =>
    cases t with
    | nil =>
      simp only [h, List.head?_cons, Option.some.injEq] at hhead
      simp only [h, List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd (hhead.symm.trans hlast) FareyVertex.zero_lt_infty.ne
    | cons b t' => simp

private lemma isChain_fareyEdge_sortedLT : ∀ {l : List FareyVertex},
    l.IsChain IsFareyEdge → l.SortedLT
  | [], _ => List.sortedLT_nil
  | [a], _ => List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ a)
  | a :: b :: t, h => by
    rcases List.isChain_cons_cons.mp h with ⟨hab, hbt⟩
    have hsort := isChain_fareyEdge_sortedLT hbt
    rw [List.sortedLT_iff_pairwise] at hsort ⊢
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hsort⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hab.lt
    · exact hab.lt.trans ((List.pairwise_cons.mp hsort).1 x hxt)

lemma strictMono_vertices (p : FareyPath) : p.vertices.SortedLT :=
  isChain_fareyEdge_sortedLT p.isChain_edge

private lemma isChain_eraseIdx {l : List FareyVertex} (hl : l.IsChain IsFareyEdge) {j : ℕ}
    (hj0 : 0 < j) (hj1 : j + 1 < l.length)
    (hbridge : IsFareyEdge (l[j - 1]'(by omega)) (l[j + 1]'hj1)) :
    (l.eraseIdx j).IsChain IsFareyEdge := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi
  have hlen : (l.eraseIdx j).length = l.length - 1 := List.length_eraseIdx_of_lt (by omega)
  rw [hlen] at hi
  by_cases hi1 : i + 1 < j
  · have hi_lt_e : i < (l.eraseIdx j).length := by rw [hlen]; omega
    have hi1_lt_e : i + 1 < (l.eraseIdx j).length := by rw [hlen]; omega
    rw [List.getElem_eraseIdx_of_lt hi_lt_e (by omega),
      List.getElem_eraseIdx_of_lt hi1_lt_e hi1]
    exact hl i (by omega)
  · by_cases hij : i + 1 = j
    · have hij0 : i = j - 1 := by omega
      subst hij0
      have h1 : j - 1 < (l.eraseIdx j).length := by rw [hlen]; omega
      have h2 : j - 1 + 1 < (l.eraseIdx j).length := by rw [hlen]; omega
      rw [List.getElem_eraseIdx_of_lt h1 (by omega), List.getElem_eraseIdx_of_ge h2 (by omega)]
      simpa [show j - 1 + 1 = j by omega] using hbridge
    · have hjle : j ≤ i := by omega
      have h1 : i < (l.eraseIdx j).length := by rw [hlen]; omega
      have h2 : i + 1 < (l.eraseIdx j).length := by rw [hlen]; omega
      rw [List.getElem_eraseIdx_of_ge h1 hjle, List.getElem_eraseIdx_of_ge h2 (by omega)]
      simpa [show i + 1 + 1 = (i + 1) + 1 by rfl] using hl (i + 1) (by omega)

private noncomputable def toIdealSetAux : ∀ n : ℕ, ∀ q : FareyPath, q.vertices.length ≤ n →
    {c : IdealSet // c.vertexList = q.vertices} := by
  classical
  intro n
  induction n with
  | zero =>
    intro q _
    exact absurd q.length_ge_two (by omega)
  | succ n ih =>
    intro q hq
    by_cases hlen2 : q.vertices.length = 2
    · cases hv : q.vertices with
      | nil => simp [hv] at hlen2
      | cons a t =>
        cases t with
        | nil => simp [hv] at hlen2
        | cons b t' =>
          cases t' with
          | cons _ _ => simp [hv] at hlen2
          | nil =>
            have ha := q.head_eq_zero
            have hb := q.last_eq_infty
            simp only [hv, List.head?_cons, Option.some.injEq] at ha
            simp only [hv, List.getLast?_cons_cons, List.getLast?_singleton,
              Option.some.injEq] at hb
            have hs0 : IdealSet.empty.sortedList = [] := by simp [IdealSet.sortedList_def]
            exact ⟨IdealSet.empty, by simp [IdealSet.vertexList_def, hs0, ha, hb]⟩
    · have hlen3 : 3 ≤ q.vertices.length := by have := q.length_ge_two; omega
      let inner : Finset FareyVertex :=
        (q.vertices.toFinset.erase FareyVertex.zero).erase FareyVertex.infty
      have hpw := q.strictMono_vertices.pairwise
      have h0 : q.vertices[0]'(by omega) = FareyVertex.zero := by
        have := q.head_eq_zero
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      have hlast : q.vertices[q.vertices.length - 1]'(by omega) = FareyVertex.infty := by
        have := q.last_eq_infty
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      have hinner : inner.Nonempty := by
        have h01 : FareyVertex.zero < q.vertices[1]'(by omega) := by
          rw [← h0]
          exact List.pairwise_iff_getElem.mp hpw 0 1 (by omega) (by omega) (by omega)
        have h1l : q.vertices[1]'(by omega) < FareyVertex.infty := by
          rw [← hlast]
          exact List.pairwise_iff_getElem.mp hpw 1 (q.vertices.length - 1)
            (by omega) (by omega) (by omega)
        refine ⟨q.vertices[1]'(by omega), Finset.mem_erase.mpr ⟨h1l.ne,
          Finset.mem_erase.mpr ⟨h01.ne', List.mem_toFinset.mpr (List.getElem_mem _)⟩⟩⟩
      let v := (inner.exists_max_image FareyVertex.l1Norm hinner).choose
      have hv_spec := (inner.exists_max_image FareyVertex.l1Norm hinner).choose_spec
      have hv_inner : v ∈ inner := hv_spec.1
      have hv_max : ∀ u ∈ inner, u.l1Norm ≤ v.l1Norm := hv_spec.2
      have hv_mem : v ∈ q.vertices := by
        rw [Finset.mem_erase, Finset.mem_erase, List.mem_toFinset] at hv_inner
        exact hv_inner.2.2
      have hv0 : v ≠ FareyVertex.zero := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_inner).2).1
      have hvi : v ≠ FareyVertex.infty := (Finset.mem_erase.mp hv_inner).1
      let j := (List.mem_iff_getElem.mp hv_mem).choose
      have hj_spec := (List.mem_iff_getElem.mp hv_mem).choose_spec
      have hj : j < q.vertices.length := hj_spec.1
      have hj_eq : q.vertices[j]'hj = v := hj_spec.2
      have hj_pos : 0 < j := by
        by_contra hj0
        have hjz : j = 0 := by omega
        exact hv0 (by simpa [hjz, h0] using hj_eq.symm)
      have hj_lt : j + 1 < q.vertices.length := by
        by_contra hjlast
        have hjl : j = q.vertices.length - 1 := by omega
        exact hvi (hj_eq.symm.trans (by simp [hjl, hlast]))
      let uL := q.vertices[j - 1]'(by omega)
      let vP := q.vertices[j]'hj
      let uR := q.vertices[j + 1]'hj_lt
      have heL : IsFareyEdge uL vP := by
        have h := (List.isChain_iff_getElem.mp q.isChain_edge) (j - 1) (by omega)
        simpa [uL, vP, show j - 1 + 1 = j by omega] using h
      have heR : IsFareyEdge vP uR :=
        (List.isChain_iff_getElem.mp q.isChain_edge) j hj_lt
      have huL_ne_inf : uL ≠ FareyVertex.infty := heL.ne_infty_left
      have huR_ne_zero : uR ≠ FareyVertex.zero := heR.ne_zero_right
      have hvP0 : vP ≠ FareyVertex.zero := fun h ↦ hv0 (hj_eq.symm.trans h)
      have hvPi : vP ≠ FareyVertex.infty := fun h ↦ hvi (hj_eq.symm.trans h)
      have hv_le_vP : ∀ u ∈ inner, u.l1Norm ≤ vP.l1Norm := fun u hu ↦ by
        rw [← hj_eq] at hv_max; exact hv_max u hu
      have hL_lt : uL.TreeLT vP ∧ ∃ w' : PosRatPair, vP = w' ∧ uL = w'.lowerVertex := by
        have hdich := heL.treeLT_dichotomy (fun ⟨_, hi⟩ ↦ hvPi hi)
        rcases hdich.1 with hL | ⟨hvR, u', huL_eq, hvP_eq⟩
        · exact hL
        · exfalso
          have huL_in : uL ∈ inner := Finset.mem_erase.mpr ⟨huL_ne_inf,
            Finset.mem_erase.mpr ⟨fun h0u ↦
              PosRatPair.toVertex_ne_zero u' (huL_eq.symm.trans h0u),
              List.mem_toFinset.mpr (List.getElem_mem _)⟩⟩
          have hle := hv_le_vP uL huL_in
          have hlt_norm : vP.l1Norm < uL.l1Norm := by
            have := FareyVertex.one_le_l1Norm u'.lowerVertex
            rw [hvP_eq, huL_eq, PosRatPair.l1Norm_toVertex, PosRatPair.l1Norm_eq_add_lower_upper]
            omega
          omega
      have hR_lt : uR.TreeLT vP ∧ ∃ u' : PosRatPair, vP = u' ∧ uR = u'.upperVertex := by
        have hdich := heR.treeLT_dichotomy (fun ⟨hz, _⟩ ↦ hvP0 hz)
        rcases hdich.1 with ⟨hvR, w', huR_eq, hvP_eq⟩ | hR
        · exfalso
          have huR_in : uR ∈ inner := Finset.mem_erase.mpr ⟨fun hiu ↦
              PosRatPair.toVertex_ne_infty w' (huR_eq.symm.trans hiu),
            Finset.mem_erase.mpr ⟨huR_ne_zero, List.mem_toFinset.mpr (List.getElem_mem _)⟩⟩
          have hle := hv_le_vP uR huR_in
          have hlt_norm : vP.l1Norm < uR.l1Norm := by
            have := FareyVertex.one_le_l1Norm w'.upperVertex
            rw [hvP_eq, huR_eq, PosRatPair.l1Norm_toVertex, PosRatPair.l1Norm_eq_add_lower_upper]
            omega
          omega
        · exact hR
      let w₁ := hL_lt.2.choose
      have hw₁ : vP = (w₁ : FareyVertex) := hL_lt.2.choose_spec.1
      have huL_low : uL = w₁.lowerVertex := hL_lt.2.choose_spec.2
      let w₂ := hR_lt.2.choose
      have hw₂ : vP = (w₂ : FareyVertex) := hR_lt.2.choose_spec.1
      have huR_up' : uR = w₂.upperVertex := hR_lt.2.choose_spec.2
      have hw₁w₂ : w₁ = w₂ := PosRatPair.toVertex_injective (hw₁.symm.trans hw₂)
      have huR_up : uR = w₁.upperVertex := hw₁w₂ ▸ huR_up'
      have he_bridge : IsFareyEdge uL uR := by
        rw [huL_low, huR_up]; exact w₁.isFareyEdge_lower_upper
      let q' : FareyPath :=
        { vertices := q.vertices.eraseIdx j
          head_eq_zero := by
            have hlt1 : 0 < (q.vertices.eraseIdx j).length := by
              rw [List.length_eraseIdx_of_lt hj]; omega
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlt1,
              List.getElem_eraseIdx_of_lt hlt1 hj_pos, h0]
          last_eq_infty := by
            rw [List.getLast?_eq_getElem?, List.length_eraseIdx_of_lt hj]
            have hlt_e : q.vertices.length - 1 - 1 < (q.vertices.eraseIdx j).length := by
              rw [List.length_eraseIdx_of_lt hj]; omega
            rw [List.getElem?_eq_getElem hlt_e, List.getElem_eraseIdx_of_ge hlt_e (by omega)]
            simpa [show q.vertices.length - 1 - 1 + 1 = q.vertices.length - 1 by omega] using hlast
          isChain_edge := isChain_eraseIdx q.isChain_edge hj_pos hj_lt he_bridge }
      have hq' : q'.vertices.length ≤ n := by
        rw [show q'.vertices = q.vertices.eraseIdx j from rfl, List.length_eraseIdx_of_lt hj]; omega
      let c' := (ih q' hq').1
      have hc' : c'.vertexList = q'.vertices := (ih q' hq').2
      have hm : w₁ = PosRatPair.one ∨ w₁.mother ∈ c' := by
        by_cases hw1 : w₁ = PosRatPair.one
        · exact Or.inl hw1
        · right
          have hm_eq := PosRatPair.toVertex_mother_of_ne_one hw1
          have hmem_v : (w₁.mother : FareyVertex) ∈ q'.vertices := by
            split_ifs at hm_eq
            · rw [hm_eq, ← huL_low]
              have hlt_e : j - 1 < (q.vertices.eraseIdx j).length := by
                rw [List.length_eraseIdx_of_lt hj]; omega
              have h1 := List.getElem_eraseIdx_of_lt hlt_e (by omega : j - 1 < j)
              change q.vertices[j - 1] ∈ q'.vertices
              rw [← h1]; exact List.getElem_mem _
            · rw [hm_eq, ← huR_up]
              have hlt_e : j < (q.vertices.eraseIdx j).length := by
                rw [List.length_eraseIdx_of_lt hj]; omega
              have h1 := List.getElem_eraseIdx_of_ge hlt_e (le_refl j)
              change q.vertices[j + 1] ∈ q'.vertices
              rw [← h1]; exact List.getElem_mem _
          rw [← hc', IdealSet.vertexList_def] at hmem_v
          simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_nil_iff,
            or_false, IdealSet.mem_sortedList] at hmem_v
          rcases hmem_v with h0m | ⟨m', hm', heqm⟩ | him
          · exact absurd h0m (PosRatPair.toVertex_ne_zero _)
          · rwa [PosRatPair.toVertex_inj.mp heqm] at hm'
          · exact absurd him (PosRatPair.toVertex_ne_infty _)
      let c := c'.insertMotherClosed hm
      refine ⟨c, ?_⟩
      apply List.SortedLT.eq_of_mem_iff c.sortedLT_vertexList q.strictMono_vertices
      intro x
      have hmem_x : x ∈ q.vertices ↔ x = vP ∨ x ∈ q'.vertices := by
        constructor
        · intro hx
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
          rcases lt_trichotomy k j with hkj | rfl | hjk
          · right
            have hlt_e : k < (q.vertices.eraseIdx j).length := by
              rw [List.length_eraseIdx_of_lt hj]; omega
            have h1 := List.getElem_eraseIdx_of_lt hlt_e hkj
            rw [← h1]; exact List.getElem_mem _
          · left; rfl
          · right
            have hk1 : k - 1 < (q.vertices.eraseIdx j).length := by
              rw [List.length_eraseIdx_of_lt hj]; omega
            have h1 := List.getElem_eraseIdx_of_ge hk1 (by omega : j ≤ k - 1)
            have hm := List.getElem_mem hk1
            rw [h1] at hm
            simpa [show k - 1 + 1 = k by omega] using hm
        · rintro (rfl | hx)
          · exact List.getElem_mem hj
          · exact List.eraseIdx_subset hx
      rw [hmem_x, hw₁, ← hc', IdealSet.vertexList_def, IdealSet.vertexList_def]
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_nil_iff, or_false,
        IdealSet.mem_sortedList, IdealSet.mem_insertMotherClosed, c]
      constructor
      · rintro (h0x | ⟨u, rfl | hu, rfl⟩ | hix)
        · exact Or.inr (Or.inl h0x)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl ⟨u, hu, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr hix))
      · rintro (rfl | h0x | ⟨u, hu, rfl⟩ | hix)
        · exact Or.inr (Or.inl ⟨w₁, Or.inl rfl, rfl⟩)
        · exact Or.inl h0x
        · exact Or.inr (Or.inl ⟨u, Or.inr hu, rfl⟩)
        · exact Or.inr (Or.inr hix)

end FareyPath

end Papers.arxiv_2105_14537

end

public section

namespace Papers.arxiv_2105_14537

namespace FareyPath

/-- Convert a Farey path to an `IdealSet` ((4.9)). -/
noncomputable def toIdealSet (p : FareyPath) : IdealSet :=
  (toIdealSetAux p.vertices.length p le_rfl).1

lemma vertexList_toIdealSet (p : FareyPath) : p.toIdealSet.vertexList = p.vertices :=
  (toIdealSetAux p.vertices.length p le_rfl).2

end FareyPath

/-- Bijection $\mathcal{C} \simeq \{\text{Farey paths } \underline{0} \to \underline{\infty}\}$
between $\lideal$-sets and polygonal paths in $\mathcal{G}$ from $\underline{0}$ to
$\underline{\infty}$ ((4.9)). -/
@[expose] noncomputable def idealSetEquivFareyPath : IdealSet ≃ FareyPath where
  toFun := IdealSet.toFareyPath
  invFun := FareyPath.toIdealSet
  left_inv c := by
    ext v
    have hv := congrArg (fun l : List FareyVertex ↦ (v : FareyVertex) ∈ l)
      (FareyPath.vertexList_toIdealSet c.toFareyPath)
    have hmem : (v : FareyVertex) ∈ c.toFareyPath.toIdealSet.vertexList ↔
        (v : FareyVertex) ∈ c.vertexList := by
      simpa [IdealSet.toFareyPath] using iff_of_eq hv
    simp only [IdealSet.vertexList_def, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_nil_iff, or_false, IdealSet.mem_sortedList] at hmem
    simpa [PosRatPair.toVertex_ne_zero, PosRatPair.toVertex_ne_infty,
      FareyPath.toIdealSet] using hmem
  right_inv p := FareyPath.ext (FareyPath.vertexList_toIdealSet p)

@[simp, grind =] lemma idealSetEquivFareyPath_apply (c : IdealSet) :
    idealSetEquivFareyPath c = c.toFareyPath := by rfl

@[simp, grind =] lemma idealSetEquivFareyPath_symm_apply (p : FareyPath) :
    idealSetEquivFareyPath.symm p = p.toIdealSet := by rfl

end Papers.arxiv_2105_14537
