module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_14537.FriezePatterns
public import Papers.arxiv_2105_14537.IdealOperators

import Mathlib.Tactic

/-!
# Integer Ideals, Composition Vectors, and $\star$-Sets

Formalization of Section 6 ((6.1)--Definition 6.5, (6.9)) of Shai Haran,
*Meditations on the Farey Fractal* (`arXiv:2105.14537v2`).

## Main declarations

- Equation (6.1): `IdealSet.intIdeal`, `IdealSet.card_intIdeal`, `IdealSet.m_intIdeal`,
  `IdealSet.maxSet_intIdeal_nonneg`, `IdealSet.maxSet_intIdeal_nonpos`, `IdealSet.Phi_intIdeal`,
  `IdealSet.intIdeal_straightLine`, `IdealSet.mem_range_intIdeal_iff`.
- Equations (6.2)--(6.4): `IdealSet.vecL1Norm`, `IdealSet.compVec`,
  `IdealSet.m_compVec`, `IdealSet.mem_compVec_between_edge_iff`, `IdealSet.Phi_compVec`,
  `IdealSet.compVec_injective`.
- Definition 6.5, (6.9): `IdealSet.IsStarSet`, `IdealSet.StarSet`, `IdealSet.StarDeg`,
  `IdealSet.isStarSet_iff_friezePattern`, `IdealSet.isStarSet_compVec`,
  `IdealSet.IsStarSet.closed_Phi`, `IdealSet.phiIdeal`, `IdealSet.instDecidablePredIsStarSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14537

namespace IdealSet

/-! ### Common Helpers -/

private lemma interior_of_vertex_eq {c : IdealSet} {i : Fin (c.m + 1)} {v : PosRatPair}
    (hi : c.vertex i = (v : FareyVertex)) : 0 < i.1 ∧ i.1 < c.m := by
  have := i.2
  exact ⟨Nat.pos_of_ne_zero fun h0 ↦ PosRatPair.toVertex_ne_zero v
      (hi.symm.trans (by rw [show i = 0 from Fin.ext h0, c.vertex_zero])),
    Nat.lt_of_le_of_ne (by omega) fun hm ↦ PosRatPair.toVertex_ne_infty v
      (hi.symm.trans (by rw [show i = Fin.last c.m from Fin.ext hm, c.vertex_last]))⟩

lemma vertex_posRat_of_interior {c : IdealSet} {i : Fin (c.m + 1)} (hi0 : 0 < i.1)
    (him : i.1 < c.m) : ∃ v ∈ c, (v : FareyVertex) = c.vertex i :=
  c.vertex_posRat_of_ne (mt (congrArg Fin.val) hi0.ne')
    (mt (congrArg Fin.val) (by simpa [Fin.val_last] using him.ne))

private lemma add_adjacent_eq_friezePattern_smul (c : IdealSet) {i : Fin (c.m + 1)}
    {v : PosRatPair} (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) (him : i.1 < c.m) :
    (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).x + (c.vertex ⟨i.1 + 1, by omega⟩).x =
        c.friezePattern i * v.x ∧
      (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).y + (c.vertex ⟨i.1 + 1, by omega⟩).y =
        c.friezePattern i * v.y := by
  have hx := congrArg PosRatPair.x v.mediant_isFareyEdge_lower_upper
  have hy := congrArg PosRatPair.y v.mediant_isFareyEdge_lower_upper
  rw [c.vertex_pred_eq_negFinElem hv hi, c.vertex_succ_eq_posFinElem hv hi him,
    c.friezePattern_eq_add_friezeIndices hv hi]
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, PosRatPair.negFinElem_x,
    PosRatPair.negFinElem_y, PosRatPair.posFinElem_x, PosRatPair.posFinElem_y] at hx hy ⊢
  constructor <;> [linear_combination hx; linear_combination hy]

lemma posFinAt_succ (v : PosRatPair) (k : ℕ) :
    v.posFinAt (k + 1) = (v.posFinAt k).lowerChild := by
  apply sl2NatEquivPosRatPair.symm.injective
  change (v.posFinAt (k + 1)).toSL2Nat = (v.posFinAt k).lowerChild.toSL2Nat
  rw [PosRatPair.toSL2Nat_lowerChild, PosRatPair.posFinAt_eq_sl2Nat, PosRatPair.posFinAt_eq_sl2Nat,
    sl2NatEquivPosRatPair_apply, sl2NatEquivPosRatPair_apply, PosRatPair.toSL2Nat_one_act,
    PosRatPair.toSL2Nat_one_act, pow_succ', mul_assoc]

lemma negFinAt_succ (v : PosRatPair) (k : ℕ) :
    v.negFinAt (k + 1) = (v.negFinAt k).upperChild := by
  apply sl2NatEquivPosRatPair.symm.injective
  change (v.negFinAt (k + 1)).toSL2Nat = (v.negFinAt k).upperChild.toSL2Nat
  rw [PosRatPair.toSL2Nat_upperChild, PosRatPair.negFinAt_eq_sl2Nat, PosRatPair.negFinAt_eq_sl2Nat,
    sl2NatEquivPosRatPair_apply, sl2NatEquivPosRatPair_apply, PosRatPair.toSL2Nat_one_act,
    PosRatPair.toSL2Nat_one_act, pow_succ', mul_assoc]

private lemma posFinAt_act (v : PosRatPair) (g : SL2Nat) (k : ℕ) :
    (v.act g).posFinAt k = (v.posFinAt k).act g := by
  induction k with
  | zero => simp [PosRatPair.upperChild_act]
  | succ _ ih => rw [posFinAt_succ, posFinAt_succ, ih, PosRatPair.lowerChild_act]

private lemma negFinAt_act (v : PosRatPair) (g : SL2Nat) (k : ℕ) :
    (v.act g).negFinAt k = (v.negFinAt k).act g := by
  induction k with
  | zero => simp [PosRatPair.lowerChild_act]
  | succ _ ih => rw [negFinAt_succ, negFinAt_succ, ih, PosRatPair.upperChild_act]

private lemma fin_cast_cast_eq {n m : ℕ} (h1 : n = m) (h2 : m = n) (i : Fin n) :
    (i.cast h1).cast h2 = i := Fin.ext rfl

private def vX (c : IdealSet) (k : ℕ) : ℤ := if hk : k < c.m + 1 then (c.vertex ⟨k, hk⟩).x else 0
private def vY (c : IdealSet) (k : ℕ) : ℤ := if hk : k < c.m + 1 then (c.vertex ⟨k, hk⟩).y else 0
private lemma vX_eq {c : IdealSet} {k : ℕ} (hk : k < c.m + 1) :
    vX c k = (c.vertex ⟨k, hk⟩).x := by simp [vX, hk]
private lemma vY_eq {c : IdealSet} {k : ℕ} (hk : k < c.m + 1) :
    vY c k = (c.vertex ⟨k, hk⟩).y := by simp [vY, hk]

/-! ### Part 1: Integer Ideals $\nu_m$ and Straight-Line Characterization -/

private def mkX1 (k : ℕ) : PosRatPair :=
  ⟨1, k + 1, Nat.one_pos, k.succ_pos, Nat.coprime_one_left _⟩
private def mkY1 (k : ℕ) : PosRatPair :=
  ⟨k + 1, 1, k.succ_pos, Nat.one_pos, Nat.coprime_one_right _⟩

/-- The $\lideal$-set $\nu_m \in \mathcal{C}_{|m|+2}$ associated to $m \in \mathbb{Z}$
((6.1)). -/
@[expose] def intIdeal (m : ℤ) : IdealSet where
  carrier := (Finset.range (m.natAbs + 1)).image fun k ↦
    if 0 ≤ m then ⟨1, k + 1, Nat.one_pos, Nat.succ_pos k, Nat.coprime_one_left _⟩
    else ⟨k + 1, 1, Nat.succ_pos k, Nat.one_pos, Nat.coprime_one_right _⟩
  closed_tree {u v} hv huv := by
    rw [Finset.mem_image] at hv ⊢; rcases hv with ⟨k, hk, rfl⟩
    have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hp := huv.fundLE.pointwiseLE; rw [PosRatPair.pointwiseLE_def] at hp
    split_ifs at hp ⊢ with hm
    · exact ⟨u.y - 1, Finset.mem_range.mpr (by have := u.y_pos; dsimp at hp; omega),
        PosRatPair.ext (Nat.le_antisymm hp.1 u.x_pos).symm (Nat.sub_add_cancel u.y_pos)⟩
    · exact ⟨u.x - 1, Finset.mem_range.mpr (by have := u.x_pos; dsimp at hp; omega),
        PosRatPair.ext (Nat.sub_add_cancel u.x_pos) (Nat.le_antisymm hp.2 u.y_pos).symm⟩

@[simp] theorem mem_intIdeal_nonneg {m : ℤ} (hm : 0 ≤ m) {v : PosRatPair} :
    v ∈ intIdeal m ↔ v.x = 1 ∧ v.y ≤ m.natAbs + 1 := by
  change v ∈ (intIdeal m).carrier ↔ _
  simp only [intIdeal, Finset.mem_image, Finset.mem_range, hm, ↓reduceIte]
  exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ ⟨rfl, by simp; omega⟩, fun ⟨hx, hy⟩ ↦
    ⟨v.y - 1, by have := v.y_pos; omega, PosRatPair.ext hx.symm (Nat.sub_add_cancel v.y_pos)⟩⟩

@[simp] theorem mem_intIdeal_nonpos {m : ℤ} (hm : m ≤ 0) {v : PosRatPair} :
    v ∈ intIdeal m ↔ v.y = 1 ∧ v.x ≤ m.natAbs + 1 := by
  by_cases hm0 : m = 0
  · subst hm0; rw [mem_intIdeal_nonneg le_rfl]
    have := v.x_pos; have := v.y_pos; simp only [Int.natAbs_zero, Nat.zero_add]; omega
  · change v ∈ (intIdeal m).carrier ↔ _
    simp only [intIdeal, Finset.mem_image, Finset.mem_range, show ¬ 0 ≤ m by omega, ↓reduceIte]
    exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ ⟨rfl, by simp; omega⟩, fun ⟨hy, hx⟩ ↦
      ⟨v.x - 1, by have := v.x_pos; omega, PosRatPair.ext (Nat.sub_add_cancel v.x_pos) hy.symm⟩⟩

@[simp] theorem intIdeal_zero : intIdeal 0 = root := by
  ext v; change v ∈ intIdeal 0 ↔ v ∈ root; rw [mem_intIdeal_nonneg le_rfl, mem_root]
  have := v.y_pos; exact ⟨fun ⟨hx, hy⟩ ↦ PosRatPair.ext hx (by simp at hy ⊢; omega), (· ▸ by simp)⟩

theorem one_mem_intIdeal (m : ℤ) : PosRatPair.one ∈ intIdeal m := by
  rcases le_total 0 m with hm | hm <;>
    [rw [mem_intIdeal_nonneg hm]; rw [mem_intIdeal_nonpos hm]] <;> simp

@[simp] theorem card_intIdeal (m : ℤ) : (intIdeal m).card = m.natAbs + 1 := by
  rw [card_def]; change ((Finset.range (m.natAbs + 1)).image _).card = m.natAbs + 1
  rw [Finset.card_image_of_injOn, Finset.card_range]; intro a _ b _ hab
  split_ifs at hab <;> [exact Nat.succ.inj (congrArg PosRatPair.y hab);
    exact Nat.succ.inj (congrArg PosRatPair.x hab)]

@[simp] theorem m_intIdeal (m : ℤ) : (intIdeal m).m = m.natAbs + 2 := by
  rw [m_def, ← card_def, card_intIdeal]

private lemma treeLE_of_x_eq_one {u : PosRatPair} (hx : u.x = 1) (d : ℕ) :
    u.TreeLE (mkX1 (u.y + d - 1)) := by
  induction d generalizing u with
  | zero => exact (PosRatPair.ext hx.symm (by dsimp [mkX1]; have := u.y_pos; omega) :
      mkX1 (u.y + 0 - 1) = u) ▸ PosRatPair.treeLE_refl u
  | succ d ih =>
    have hup := (PosRatPair.upperVertex_eq_infty_iff u).mpr hx
    have h := ih (by simp [hup, hx] : u.upperChild.x = 1)
    rw [show mkX1 (u.upperChild.y + d - 1) = mkX1 (u.y + (d + 1) - 1) from
      PosRatPair.ext rfl (by dsimp [mkX1]; simp [hup])] at h
    exact PosRatPair.treeLE_trans ((PosRatPair.treeLE_def _ _).mpr ⟨1, u.mother_upperChild⟩) h

private lemma treeLE_of_y_eq_one {u : PosRatPair} (hy : u.y = 1) (d : ℕ) :
    u.TreeLE (mkY1 (u.x + d - 1)) := by
  induction d generalizing u with
  | zero => exact (PosRatPair.ext (by dsimp [mkY1]; have := u.x_pos; omega) hy.symm :
      mkY1 (u.x + 0 - 1) = u) ▸ PosRatPair.treeLE_refl u
  | succ d ih =>
    have hlo := (PosRatPair.lowerVertex_eq_zero_iff u).mpr hy
    have h := ih (by simp [hlo, hy] : u.lowerChild.y = 1)
    rw [show mkY1 (u.lowerChild.x + d - 1) = mkY1 (u.x + (d + 1) - 1) from
      PosRatPair.ext (by dsimp [mkY1]; simp [hlo]) rfl] at h
    exact PosRatPair.treeLE_trans ((PosRatPair.treeLE_def _ _).mpr ⟨1, u.mother_lowerChild⟩) h

theorem intIdeal_eq_rootPathIdeal (m : ℤ) :
    intIdeal m = rootPathIdeal (if 0 ≤ m then ⟨1, m.natAbs + 1, Nat.one_pos, Nat.succ_pos _,
      Nat.coprime_one_left _⟩ else ⟨m.natAbs + 1, 1, Nat.succ_pos _, Nat.one_pos,
      Nat.coprime_one_right _⟩) := by
  ext v; simp only [mem_carrier, mem_rootPathIdeal]; split_ifs with hm
  · rw [mem_intIdeal_nonneg hm]; refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun h ↦ ?_⟩
    · simpa [mkX1, show v.y + (m.natAbs + 1 - v.y) - 1 + 1 = m.natAbs + 1 by omega] using
        treeLE_of_x_eq_one hx (m.natAbs + 1 - v.y)
    · have hp := h.fundLE.pointwiseLE; rw [PosRatPair.pointwiseLE_def] at hp
      exact ⟨Nat.le_antisymm hp.1 v.x_pos, hp.2⟩
  · rw [mem_intIdeal_nonpos (by omega)]; refine ⟨fun ⟨hy, hx⟩ ↦ ?_, fun h ↦ ?_⟩
    · simpa [mkY1, show v.x + (m.natAbs + 1 - v.x) - 1 + 1 = m.natAbs + 1 by omega] using
        treeLE_of_y_eq_one hy (m.natAbs + 1 - v.x)
    · have hp := h.fundLE.pointwiseLE; rw [PosRatPair.pointwiseLE_def] at hp
      exact ⟨Nat.le_antisymm hp.2 v.y_pos, hp.1⟩

@[simp] theorem Phi_intIdeal (m : ℤ) : (intIdeal m).Phi = ∅ := by
  ext v; simp only [mem_Phi, Finset.notMem_empty, iff_false, not_and]; intro hv hup hlo
  rcases le_total 0 m with hm | hm
  · have := ((mem_intIdeal_nonneg hm).mp hv).1; have h1 := ((mem_intIdeal_nonneg hm).mp hlo).1
    have := v.isFareyEdge_lower_upper.x_pos_left; rw [PosRatPair.lowerChild_x] at h1; omega
  · have := ((mem_intIdeal_nonpos hm).mp hv).1; have h1 := ((mem_intIdeal_nonpos hm).mp hup).1
    have := v.isFareyEdge_lower_upper.y_pos_right; rw [PosRatPair.upperChild_y] at h1; omega

theorem maxSet_intIdeal_nonneg {m : ℤ} (hm : 0 ≤ m) :
    (intIdeal m).maxSet =
      {⟨1, m.natAbs + 1, Nat.one_pos, Nat.succ_pos _, Nat.coprime_one_left _⟩} := by
  ext v; simp only [mem_maxSet, mem_intIdeal_nonneg hm, Finset.mem_singleton]; constructor
  · rintro ⟨⟨hx, _⟩, hup, _⟩; refine PosRatPair.ext hx (by_contra fun hne ↦ ?_)
    have h := (PosRatPair.upperVertex_eq_infty_iff v).mpr hx
    exact hup ⟨by simp [h, hx], by simp [h]; dsimp at hne; omega⟩
  · rintro rfl; refine ⟨⟨rfl, le_rfl⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    · have hup := (PosRatPair.upperVertex_eq_infty_iff
        ⟨1, m.natAbs + 1, Nat.one_pos, Nat.succ_pos _, Nat.coprime_one_left _⟩).mpr rfl
      have h2 := h.2
      rw [PosRatPair.upperChild_y, hup, FareyVertex.infty_y] at h2; dsimp at h2; omega
    · have h1 := h.1; have := (⟨1, m.natAbs + 1, Nat.one_pos, Nat.succ_pos _,
        Nat.coprime_one_left _⟩ : PosRatPair).isFareyEdge_lower_upper.x_pos_left
      rw [PosRatPair.lowerChild_x] at h1; dsimp at h1; omega

theorem maxSet_intIdeal_nonpos {m : ℤ} (hm : m ≤ 0) :
    (intIdeal m).maxSet =
      {⟨m.natAbs + 1, 1, Nat.succ_pos _, Nat.one_pos, Nat.coprime_one_right _⟩} := by
  ext v; simp only [mem_maxSet, mem_intIdeal_nonpos hm, Finset.mem_singleton]; constructor
  · rintro ⟨⟨hy, _⟩, _, hlo⟩; refine PosRatPair.ext (by_contra fun hne ↦ ?_) hy
    have h := (PosRatPair.lowerVertex_eq_zero_iff v).mpr hy
    exact hlo ⟨by simp [h, hy], by simp [h]; dsimp at hne; omega⟩
  · rintro rfl; refine ⟨⟨rfl, le_rfl⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := h.1; have := (⟨m.natAbs + 1, 1, Nat.succ_pos _, Nat.one_pos,
        Nat.coprime_one_right _⟩ : PosRatPair).isFareyEdge_lower_upper.y_pos_right
      rw [PosRatPair.upperChild_y] at h1; dsimp at h1; omega
    · have hlo := (PosRatPair.lowerVertex_eq_zero_iff
        ⟨m.natAbs + 1, 1, Nat.succ_pos _, Nat.one_pos, Nat.coprime_one_right _⟩).mpr rfl
      have h2 := h.2
      rw [PosRatPair.lowerChild_x, hlo, FareyVertex.zero_x] at h2; dsimp at h2; omega

@[simp] theorem card_maxSet_intIdeal (m : ℤ) : (intIdeal m).maxSet.card = 1 := by
  rcases le_total 0 m with hm | hm <;>
    [rw [maxSet_intIdeal_nonneg hm]; rw [maxSet_intIdeal_nonpos hm]] <;>
    exact Finset.card_singleton _

theorem intIdeal_injective : Function.Injective intIdeal := by
  intro m₁ m₂ heq
  have hnat : m₁.natAbs = m₂.natAbs := by
    have h := congrArg IdealSet.card heq; rw [card_intIdeal, card_intIdeal] at h; omega
  by_cases hm₁ : 0 ≤ m₁ <;> by_cases hm₂ : 0 ≤ m₂
  · omega
  · have h : mkX1 1 ∈ intIdeal m₁ := (mem_intIdeal_nonneg hm₁).mpr ⟨rfl, by dsimp [mkX1]; omega⟩
    rw [heq, mem_intIdeal_nonpos (by omega)] at h; simp [mkX1] at h
  · have h : mkX1 1 ∈ intIdeal m₂ := (mem_intIdeal_nonneg hm₂).mpr ⟨rfl, by dsimp [mkX1]; omega⟩
    rw [← heq, mem_intIdeal_nonpos (by omega)] at h; simp [mkX1] at h
  · omega

private lemma vertexList_eq_of_mem_list {c : IdealSet} {l : List PosRatPair}
    (hl : l.Pairwise (· < ·)) (hmem : ∀ v : PosRatPair, v ∈ c ↔ v ∈ l) :
    c.vertexList = FareyVertex.zero :: (l.map (·.toVertex) ++ [FareyVertex.infty]) := by
  refine List.SortedLT.eq_of_mem_iff c.sortedLT_vertexList ?_ fun x ↦ ?_
  · rw [List.sortedLT_iff_pairwise, List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, List.pairwise_append.mpr ⟨List.pairwise_map.mpr
      (hl.imp fun h ↦ PosRatPair.toVertex_lt_toVertex.mpr h), List.pairwise_singleton _ _,
      fun _ hx _ hy ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
                         rw [List.mem_singleton.mp hy]; exact PosRatPair.toVertex_lt_infty _⟩⟩
    rcases List.mem_append.mp hx with hm | hm
    · rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact PosRatPair.zero_lt_toVertex _
    · rw [List.mem_singleton.mp hm]; exact FareyVertex.zero_lt_infty
  · simp only [vertexList_def, List.mem_cons, List.mem_append, List.mem_map, List.mem_nil_iff,
      or_false, mem_sortedList, hmem]

/-- Boundary vertex list of $\nu_m$ for $m \ge 0$ ((6.1)). -/
theorem vertexList_intIdeal_nonneg {m : ℤ} (hm : 0 ≤ m) :
    (intIdeal m).vertexList = FareyVertex.zero :: ((List.range (m.natAbs + 1)).map (fun k ↦
      (⟨1, k + 1, Nat.one_pos, Nat.succ_pos k, Nat.coprime_one_left _⟩ : PosRatPair).toVertex) ++
      [FareyVertex.infty]) := by
  simpa [List.map_map, Function.comp_def] using vertexList_eq_of_mem_list
    (List.pairwise_map.mpr ((List.sortedLT_range _).pairwise.imp fun h ↦ by
      rw [PosRatPair.lt_iff]; dsimp; omega))
    fun v ↦ by
      rw [mem_intIdeal_nonneg hm, List.mem_map]
      exact ⟨fun ⟨hx, hy⟩ ↦ ⟨v.y - 1, List.mem_range.mpr (by have := v.y_pos; omega),
          PosRatPair.ext hx.symm (Nat.sub_add_cancel v.y_pos)⟩,
        fun ⟨k, hk, he⟩ ↦ by have hlt := List.mem_range.mp hk; rw [← he]; exact ⟨rfl, hlt⟩⟩

/-- Boundary vertex list of $\nu_m$ for $m \le 0$ ((6.1)). -/
theorem vertexList_intIdeal_nonpos {m : ℤ} (hm : m ≤ 0) :
    (intIdeal m).vertexList = FareyVertex.zero :: (((List.range (m.natAbs + 1)).reverse).map
      (fun k ↦ (⟨k + 1, 1, Nat.succ_pos k, Nat.one_pos, Nat.coprime_one_right _⟩ :
        PosRatPair).toVertex) ++ [FareyVertex.infty]) := by
  simpa [List.map_map, Function.comp_def] using vertexList_eq_of_mem_list
    (List.pairwise_map.mpr ((List.pairwise_reverse.mpr (List.sortedLT_range _).pairwise).imp
      fun h ↦ by rw [PosRatPair.lt_iff]; dsimp; omega))
    fun v ↦ by
      rw [mem_intIdeal_nonpos hm, List.mem_map]
      exact ⟨fun ⟨hy, hx⟩ ↦ ⟨v.x - 1, List.mem_reverse.mpr
          (List.mem_range.mpr (by have := v.x_pos; omega)),
          PosRatPair.ext (Nat.sub_add_cancel v.x_pos) hy.symm⟩,
        fun ⟨k, hk, he⟩ ↦ by
          have hlt := List.mem_range.mp (List.mem_reverse.mp hk); rw [← he]; exact ⟨rfl, hlt⟩⟩

private lemma intIdeal_interior_children {m : ℤ} {u : PosRatPair} (hu : u ∈ intIdeal m)
    (humax : u ∉ (intIdeal m).maxSet) :
    (0 ≤ m → u.upperChild ∈ intIdeal m ∧ u.posFinAt 1 ∉ intIdeal m ∧
      u.lowerChild ∉ intIdeal m) ∧
    (m ≤ 0 → u.lowerChild ∈ intIdeal m ∧ u.negFinAt 1 ∉ intIdeal m ∧
      u.upperChild ∉ intIdeal m) := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · obtain ⟨hx, _⟩ := (mem_intIdeal_nonneg hm).mp hu
    have hlo : u.lowerChild ∉ intIdeal m := fun h ↦ by
      have h1 := ((mem_intIdeal_nonneg hm).mp h).1
      have := u.isFareyEdge_lower_upper.x_pos_left; rw [PosRatPair.lowerChild_x, hx] at h1; omega
    refine ⟨by_contra fun h ↦ humax (mem_maxSet.mpr ⟨hu, h, hlo⟩), fun h ↦ ?_, hlo⟩
    rw [posFinAt_succ, PosRatPair.posFinAt_zero, mem_intIdeal_nonneg hm] at h
    have h1 := h.1; rw [PosRatPair.lowerChild_x, PosRatPair.lowerVertex_upperChild,
      PosRatPair.toVertex_x, hx] at h1; have := u.upperChild.x_pos; omega
  · obtain ⟨hy, _⟩ := (mem_intIdeal_nonpos hm).mp hu
    have hup : u.upperChild ∉ intIdeal m := fun h ↦ by
      have h1 := ((mem_intIdeal_nonpos hm).mp h).1
      have := u.isFareyEdge_lower_upper.y_pos_right; rw [PosRatPair.upperChild_y, hy] at h1; omega
    refine ⟨by_contra fun h ↦ humax (mem_maxSet.mpr ⟨hu, hup, h⟩), fun h ↦ ?_, hup⟩
    rw [negFinAt_succ, PosRatPair.negFinAt_zero, mem_intIdeal_nonpos hm] at h
    have h1 := h.1; rw [PosRatPair.upperChild_y, PosRatPair.upperVertex_lowerChild,
      PosRatPair.toVertex_y, hy] at h1; have := u.lowerChild.y_pos; omega

private lemma friezePattern_eq_two_of_intIdeal {c : IdealSet} {i : Fin (c.m + 1)}
    {v u : PosRatPair} {m : ℤ} (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex))
    (hu : u ∈ intIdeal m) (humax : u ∉ (intIdeal m).maxSet)
    (hpos : ∀ k, k < c.friezePosIndex i ↔ u.posFinAt k ∈ intIdeal m)
    (hneg : ∀ k, k < c.friezeNegIndex i ↔ u.negFinAt k ∈ intIdeal m) :
    c.friezePattern i = 2 := by
  have hsum := c.friezePattern_eq_add_friezeIndices hv hi
  have hch := intIdeal_interior_children hu humax
  rcases le_total 0 m with hm | hm
  · obtain ⟨hup, hp1, hlo⟩ := hch.1 hm
    have := (hpos 0).mpr (by simpa using hup); have := (hpos 1).not.mpr hp1
    have := (hneg 0).not.mpr (by simpa using hlo); omega
  · obtain ⟨hlo, hn1, hup⟩ := hch.2 hm
    have := (hneg 0).mpr (by simpa using hlo); have := (hneg 1).not.mpr hn1
    have := (hpos 0).not.mpr (by simpa using hup); omega

/-- Straight-line collinearity away from the unique maximum of $\nu_m$ ((6.1)). -/
theorem intIdeal_straightLine (m : ℤ) :
    ∀ i : Fin ((intIdeal m).m + 1), ∀ (_ : 0 < i.1) (_ : i.1 < (intIdeal m).m),
      (∀ v ∈ (intIdeal m).maxSet, (intIdeal m).vertex i ≠ (v : FareyVertex)) →
      2 * ((intIdeal m).vertex i).x =
          ((intIdeal m).vertex ⟨i.1 - 1, by have := i.2; omega⟩).x +
            ((intIdeal m).vertex ⟨i.1 + 1, by omega⟩).x ∧
        2 * ((intIdeal m).vertex i).y =
          ((intIdeal m).vertex ⟨i.1 - 1, by have := i.2; omega⟩).y +
            ((intIdeal m).vertex ⟨i.1 + 1, by omega⟩).y := by
  intro i hi0 him hnot; obtain ⟨v, hv, hvi⟩ := vertex_posRat_of_interior hi0 him
  have hfp := add_adjacent_eq_friezePattern_smul (intIdeal m) hv hvi.symm him
  have h2 := friezePattern_eq_two_of_intIdeal hv hvi.symm hv (fun h ↦ hnot v h hvi.symm)
    (fun k ↦ lt_friezePosIndex_iff _ hvi.symm k) (fun k ↦ lt_friezeNegIndex_iff _ hvi.symm k)
  rw [h2] at hfp; rw [← hvi]; exact ⟨hfp.1.symm, hfp.2.symm⟩

private lemma affine_prog_left (g : ℕ → ℤ) {lo hi : ℕ} (hlo : lo < hi)
    (hstep : ∀ k, lo < k → k < hi → 2 * g k = g (k - 1) + g (k + 1)) :
    ∀ t ≤ hi - lo, g (lo + t) = g lo + (t : ℤ) * (g (lo + 1) - g lo) := by
  intro t ht; induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | t' <;> [simp; simp; skip]
    have h2 := hstep (lo + t' + 1) (by omega) (by omega)
    have ih1 := ih t' (by omega) (by omega); have ih2 := ih (t' + 1) (by omega) (by omega)
    rw [show lo + t' + 1 - 1 = lo + t' by omega, show lo + t' + 1 + 1 = lo + (t' + 1 + 1) by omega]
      at h2
    rw [show lo + (t' + 1) = lo + t' + 1 by omega] at ih2; push_cast at ih1 ih2 ⊢; linarith

private lemma affine_prog_right (g : ℕ → ℤ) {lo hi : ℕ} (hlo : lo < hi)
    (hstep : ∀ k, lo < k → k < hi → 2 * g k = g (k - 1) + g (k + 1)) :
    ∀ s ≤ hi - lo, g (hi - s) = g hi + (s : ℤ) * (g (hi - 1) - g hi) := by
  let g' : ℕ → ℤ := fun t ↦ if t ≤ hi - lo then g (hi - t) else 0
  have hstep' : ∀ k, 0 < k → k < hi - lo → 2 * g' k = g' (k - 1) + g' (k + 1) := fun k _ _ ↦ by
    simp only [g', show k ≤ hi - lo by omega, show k - 1 ≤ hi - lo by omega,
      show k + 1 ≤ hi - lo by omega, ↓reduceIte]
    have h2 := hstep (hi - k) (by omega) (by omega)
    rw [show hi - k - 1 = hi - (k + 1) by omega, show hi - k + 1 = hi - (k - 1) by omega] at h2
    linarith
  intro s hs; simpa [g', hs, show 1 ≤ hi - lo by omega] using
    affine_prog_left g' (Nat.sub_pos_of_lt hlo) hstep' s hs

private lemma vXY_boundary (c : IdealSet) :
    vX c 0 = 1 ∧ vY c 0 = 0 ∧ vX c c.m = 0 ∧ vY c c.m = 1 ∧ vY c 1 = 1 ∧ vX c (c.m - 1) = 1 := by
  have := c.one_le_m
  have hd0 := isFareyEdge_iff.mp (c.isFareyEdge_vertex ⟨0, c.one_le_m⟩)
  have hdL := isFareyEdge_iff.mp (c.isFareyEdge_vertex ⟨c.m - 1, by omega⟩)
  rw [show (⟨0, c.one_le_m⟩ : Fin c.m).castSucc = 0 from rfl,
    show (⟨0, c.one_le_m⟩ : Fin c.m).succ = ⟨1, by omega⟩ from rfl, c.vertex_zero] at hd0
  rw [show (⟨c.m - 1, by omega⟩ : Fin c.m).castSucc = ⟨c.m - 1, by omega⟩ from rfl,
    show (⟨c.m - 1, by omega⟩ : Fin c.m).succ = Fin.last c.m from
      Fin.ext (by simp [Fin.val_last]; omega), c.vertex_last] at hdL
  simp only [FareyVertex.zero_x, FareyVertex.zero_y, FareyVertex.infty_x, FareyVertex.infty_y,
    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, sub_zero] at hd0 hdL
  refine ⟨?_, ?_, ?_, ?_, by rw [vY_eq (by omega)]; linarith, by rw [vX_eq (by omega)]; linarith⟩
  · rw [vX_eq (by omega : 0 < c.m + 1), show (⟨0, by omega⟩ : Fin (c.m + 1)) = 0 from rfl,
      c.vertex_zero]; simp
  · rw [vY_eq (by omega : 0 < c.m + 1), show (⟨0, by omega⟩ : Fin (c.m + 1)) = 0 from rfl,
      c.vertex_zero]; simp
  · rw [vX_eq (by omega : c.m < c.m + 1), show (⟨c.m, by omega⟩ : Fin (c.m + 1)) = Fin.last c.m
      from rfl, c.vertex_last]; simp
  · rw [vY_eq (by omega : c.m < c.m + 1), show (⟨c.m, by omega⟩ : Fin (c.m + 1)) = Fin.last c.m
      from rfl, c.vertex_last]; simp

/-- Characterization of $\{\nu_m\}_{m \in \mathbb{Z}}$ ((6.1)): $c \in \{\nu_m\}$ iff
$c^{\max}$ is a singleton and $\partial c$ is piecewise straight from $\underline{0}$ to the
maximal point and from there to $\underline{\infty}$. -/
theorem mem_range_intIdeal_iff (c : IdealSet) :
    c ∈ Set.range intIdeal ↔
      c.maxSet.card = 1 ∧
        ∀ i : Fin (c.m + 1), ∀ (_ : 0 < i.1) (_ : i.1 < c.m),
          (∀ v ∈ c.maxSet, c.vertex i ≠ (v : FareyVertex)) →
          2 * (c.vertex i).x =
              (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).x +
                (c.vertex ⟨i.1 + 1, by omega⟩).x ∧
            2 * (c.vertex i).y =
              (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).y +
                (c.vertex ⟨i.1 + 1, by omega⟩).y := by
  refine ⟨by rintro ⟨m, rfl⟩; exact ⟨card_maxSet_intIdeal m, intIdeal_straightLine m⟩, ?_⟩
  rintro ⟨hmax, hline⟩; obtain ⟨v₀, hv₀_set⟩ := Finset.card_eq_one.mp hmax
  have hv₀ : v₀ ∈ c.maxSet := by rw [hv₀_set]; simp
  have hvc : v₀ ∈ c := maxSet_subset c hv₀; have hm2 : 2 ≤ c.m := nonempty_iff_two_le_m.mp ⟨v₀, hvc⟩
  obtain ⟨j, hj⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨v₀, hvc, rfl⟩))
  obtain ⟨hj0, hjm⟩ := interior_of_vertex_eq hj
  have hstep : ∀ k, 0 < k → k < c.m → k ≠ j.1 →
      2 * vX c k = vX c (k - 1) + vX c (k + 1) ∧ 2 * vY c k = vY c (k - 1) + vY c (k + 1) :=
    fun k hk0 hkm hkj ↦ by
      have h := hline ⟨k, by omega⟩ hk0 hkm fun v hv heq ↦ by
        rw [hv₀_set, Finset.mem_singleton] at hv; subst hv
        exact hkj (congrArg Fin.val (c.vertex_injective (heq.trans hj.symm)))
      simp only [vX_eq (by omega : k < c.m + 1), vX_eq (by omega : k - 1 < c.m + 1),
        vX_eq (by omega : k + 1 < c.m + 1), vY_eq (by omega : k < c.m + 1),
        vY_eq (by omega : k - 1 < c.m + 1), vY_eq (by omega : k + 1 < c.m + 1)]
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  obtain ⟨hb0x, hb0y, hbMx, hbMy, hy1, hxLast⟩ := vXY_boundary c
  have hLx := affine_prog_left (vX c) hj0 (fun k h1 h2 ↦ (hstep k h1 (by omega) h2.ne).1)
  have hLy := affine_prog_left (vY c) hj0 (fun k h1 h2 ↦ (hstep k h1 (by omega) h2.ne).2)
  have hRx := affine_prog_right (vX c) hjm (fun k h1 h2 ↦ (hstep k (by omega) h2 h1.ne').1)
  have hRy := affine_prog_right (vY c) hjm (fun k h1 h2 ↦ (hstep k (by omega) h2 h1.ne').2)
  have hj_add := (c.mem_maxSet_iff_eq_add_adjacent hvc hj).mp hv₀
  have hxj_eq : vX c j.1 = vX c (j.1 - 1) + vX c (j.1 + 1) := by
    rw [vX_eq j.2, vX_eq (by omega), vX_eq (by omega)]
    have h1 := hj_add.2.2.1; rw [← PosRatPair.toVertex_x, ← hj] at h1; exact_mod_cast h1
  have hyj_eq : vY c j.1 = vY c (j.1 - 1) + vY c (j.1 + 1) := by
    rw [vY_eq j.2, vY_eq (by omega), vY_eq (by omega)]
    have h2 := hj_add.2.2.2; rw [← PosRatPair.toVertex_y, ← hj] at h2; exact_mod_cast h2
  have hfx_j := hLx j.1 (by omega); have hfy_j := hLy j.1 (by omega)
  have hfx_jR := hRx (c.m - j.1) le_rfl; have hfy_jR := hRy (c.m - j.1) le_rfl
  simp only [Nat.zero_add, hb0x, hb0y, sub_zero, hbMx, hbMy, hxLast, hy1,
    Nat.sub_sub_self hjm.le] at hfx_j hfy_j hfx_jR hfy_jR
  have hj_cases : j.1 = 1 ∨ j.1 = c.m - 1 := by
    have h1 := hLx (j.1 - 1) (by omega); have h2 := hRx (c.m - j.1 - 1) (by omega)
    simp only [Nat.zero_add, hb0x, hbMx, hxLast, show c.m - (c.m - j.1 - 1) = j.1 + 1 by omega]
      at h1 h2
    rw [show ((j.1 - 1 : ℕ) : ℤ) = (j.1 : ℤ) - 1 by omega] at h1
    rw [show ((c.m - j.1 - 1 : ℕ) : ℤ) = ((c.m - j.1 : ℕ) : ℤ) - 1 by omega] at h2
    rcases mul_eq_zero.mp (by linarith : ((j.1 : ℤ) - 1) * (vX c 1 - 1) = 0) with h | h
    · left; omega
    · right; have : vX c 1 = 1 := by linarith
      rw [this] at hfx_j; omega
  have hsub : ∀ n : ℤ, n.natAbs + 2 = c.m → (∀ v ∈ c, v ∈ intIdeal n) → intIdeal n = c :=
    fun n hn hs ↦ (IdealSet.ext (Finset.eq_of_subset_of_card_le hs
      (by rw [← card_def, ← card_def, card_intIdeal]; rw [m_def, ← card_def] at hn; omega))).symm
  rcases hj_cases with hj1 | hjm1
  · refine ⟨-((c.m : ℤ) - 2), hsub _ (by omega) fun v hv ↦ ?_⟩
    have hyL : vY c (c.m - 1) = 1 := by
      rw [hj1] at hfy_j hfy_jR
      rcases mul_eq_zero.mp (by linarith : ((c.m - 1 : ℕ) : ℤ) * (vY c (c.m - 1) - 1) = 0)
        with h | h <;> [omega; linarith]
    obtain ⟨k, hk⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, hv, rfl⟩))
    obtain ⟨hk0, hkm⟩ := interior_of_vertex_eq hk
    have hxk := hRx (c.m - k.1) (by omega); have hyk := hRy (c.m - k.1) (by omega)
    simp only [show c.m - (c.m - k.1) = k.1 by omega, hbMx, hbMy, hxLast, hyL, vX_eq k.2,
      vY_eq k.2, show (⟨k.1, k.2⟩ : Fin (c.m + 1)) = k from rfl, hk] at hxk hyk
    exact (mem_intIdeal_nonpos (by omega)).mpr ⟨by simp at hyk; omega, by simp at hxk; omega⟩
  · refine ⟨(c.m : ℤ) - 2, hsub _ (by omega) fun v hv ↦ ?_⟩
    have hx1 : vX c 1 = 1 := by
      rw [hjm1] at hfx_j hfx_jR
      rcases mul_eq_zero.mp (by linarith : ((c.m - 1 : ℕ) : ℤ) * (vX c 1 - 1) = 0)
        with h | h <;> [omega; linarith]
    obtain ⟨k, hk⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, hv, rfl⟩))
    obtain ⟨hk0, hkm⟩ := interior_of_vertex_eq hk
    have hxk := hLx k.1 (by omega); have hyk := hLy k.1 (by omega)
    simp only [Nat.zero_add, hb0x, hb0y, hx1, hy1, vX_eq k.2, vY_eq k.2,
      show (⟨k.1, k.2⟩ : Fin (c.m + 1)) = k from rfl, hk] at hxk hyk
    exact (mem_intIdeal_nonneg (by omega)).mpr ⟨by simp at hxk; omega, by simp at hyk; omega⟩

/-! ### Part 2: Composition $c \circ \nu$ with Integral Boundary Vectors -/

/-- $\ell^1$ norm $|\nu| = \sum_{i=1}^m |n_i|$ of a boundary vector $\nu \in \mathbb{Z}\partial c$
((6.2)). -/
@[expose] def vecL1Norm {m : ℕ} (ν : Fin m → ℤ) : ℕ := ∑ i : Fin m, (ν i).natAbs
lemma vecL1Norm_def {m : ℕ} (ν : Fin m → ℤ) : vecL1Norm ν = ∑ i : Fin m, (ν i).natAbs := rfl

/-- Composition $c \circ \nu = c \circ \{\nu_{n_i}\} \in \mathcal{C}$ of $c \in \mathcal{C}_m$
with $\nu \in \mathbb{Z}\partial c$ ((6.2)). -/
@[expose] noncomputable def compVec (c : IdealSet) (ν : Fin c.m → ℤ) : IdealSet :=
  c.comp fun i ↦ intIdeal (ν i)
lemma compVec_def (c : IdealSet) (ν : Fin c.m → ℤ) :
    c.compVec ν = c.comp fun i ↦ intIdeal (ν i) := rfl

lemma compVec_nonempty (c : IdealSet) (ν : Fin c.m → ℤ) : (c.compVec ν).carrier.Nonempty :=
  ⟨PosRatPair.one.act (c.edgeMat ⟨0, c.one_le_m⟩),
    mem_comp_iff.mpr (.inr ⟨⟨0, c.one_le_m⟩, PosRatPair.one, one_mem_intIdeal _, rfl⟩)⟩

/-- Degree formula for $c \circ \nu$ ((6.2)): $(c \circ \nu).m = 2m + |\nu|$. -/
@[simp] theorem m_compVec (c : IdealSet) (ν : Fin c.m → ℤ) :
    (c.compVec ν).m = 2 * c.m + vecL1Norm ν := by
  rw [compVec_def, m_comp]
  simp only [m_intIdeal, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [vecL1Norm_def]; omega

lemma edgeMat_00 (c : IdealSet) (i : Fin c.m) :
    (c.edgeMat i).1.1 0 0 = (c.vertex i.castSucc).x := by
  rw [← sl2NatEquivFareyEdge_apply_1_x, sl2NatEquivFareyEdge_edgeMat, boundaryEdge_fst]

lemma edgeMat_01 (c : IdealSet) (i : Fin c.m) :
    (c.edgeMat i).1.1 0 1 = (c.vertex i.castSucc).y := by
  rw [← sl2NatEquivFareyEdge_apply_1_y, sl2NatEquivFareyEdge_edgeMat, boundaryEdge_fst]

lemma edgeMat_10 (c : IdealSet) (i : Fin c.m) :
    (c.edgeMat i).1.1 1 0 = (c.vertex i.succ).x := by
  rw [← sl2NatEquivFareyEdge_apply_2_x, sl2NatEquivFareyEdge_edgeMat, boundaryEdge_snd]

lemma edgeMat_11 (c : IdealSet) (i : Fin c.m) :
    (c.edgeMat i).1.1 1 1 = (c.vertex i.succ).y := by
  rw [← sl2NatEquivFareyEdge_apply_2_y, sl2NatEquivFareyEdge_edgeMat, boundaryEdge_snd]

private lemma upperChain_act_edgeMat (c : IdealSet) (i : Fin c.m) {k : ℕ} (hk : 1 ≤ k) :
    ((⟨1, k, Nat.one_pos, hk, Nat.coprime_one_left _⟩ : PosRatPair).act (c.edgeMat i) :
        FareyVertex) = (c.isFareyEdge_vertex i).addMulRight k := by
  ext <;> apply Int.ofNat_inj.mp <;>
    simp only [PosRatPair.toVertex_x, PosRatPair.toVertex_y, PosRatPair.act_x, PosRatPair.act_y,
      edgeMat_00, edgeMat_01, edgeMat_10, edgeMat_11, IsFareyEdge.addMulRight_x,
      IsFareyEdge.addMulRight_y, Nat.cast_add, Nat.cast_mul, Nat.cast_one, one_mul]

private lemma lowerChain_act_edgeMat (c : IdealSet) (i : Fin c.m) {k : ℕ} (hk : 1 ≤ k) :
    ((⟨k, 1, hk, Nat.one_pos, Nat.coprime_one_right _⟩ : PosRatPair).act (c.edgeMat i) :
        FareyVertex) = (c.isFareyEdge_vertex i).addMulLeft k := by
  ext <;> apply Int.ofNat_inj.mp <;>
    simp only [PosRatPair.toVertex_x, PosRatPair.toVertex_y, PosRatPair.act_x, PosRatPair.act_y,
      edgeMat_00, edgeMat_01, edgeMat_10, edgeMat_11, IsFareyEdge.addMulLeft_x,
      IsFareyEdge.addMulLeft_y, Nat.cast_add, Nat.cast_mul, Nat.cast_one, one_mul] <;> ring

lemma mem_comp_between_edge_iff (c : IdealSet) (b : Fin c.m → IdealSet) (i : Fin c.m)
    {u : PosRatPair} (h1 : c.vertex i.castSucc < (u : FareyVertex))
    (h2 : (u : FareyVertex) < c.vertex i.succ) :
    u ∈ c.comp b ↔ ∃ w ∈ b i, w.act (c.edgeMat i) = u := by
  rw [mem_comp_iff]; refine ⟨?_, fun h ↦ .inr ⟨i, h⟩⟩
  rintro (huc | ⟨j, w, hw, rfl⟩)
  · obtain ⟨k, hk⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨u, huc, rfl⟩))
    have : i.1 < k.1 := c.strictMono_vertex.lt_iff_lt.mp (hk ▸ h1)
    have : k.1 < i.1 + 1 := c.strictMono_vertex.lt_iff_lt.mp (hk ▸ h2); omega
  · have hij : j = i := by_contra fun hne ↦ by
      obtain ⟨hL, hR⟩ := between_edge_of_mem_act c j w
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hR.trans_le (c.strictMono_vertex.monotone (Fin.mk_le_mk.mpr hlt))).not_gt h1
      · exact (h2.trans_le (c.strictMono_vertex.monotone (Fin.mk_le_mk.mpr hgt))).not_gt hL
    exact hij ▸ ⟨w, hw, rfl⟩

/-- Explicit edge substitution formula for $c \circ \nu$ ((6.3)). -/
theorem mem_compVec_between_edge_iff (c : IdealSet) (ν : Fin c.m → ℤ) (i : Fin c.m)
    {u : PosRatPair} (h1 : c.vertex i.castSucc < (u : FareyVertex))
    (h2 : (u : FareyVertex) < c.vertex i.succ) :
    (0 ≤ ν i → (u ∈ c.compVec ν ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (ν i).natAbs + 1 ∧
      (u : FareyVertex) = (c.isFareyEdge_vertex i).addMulRight k)) ∧
    (ν i ≤ 0 → (u ∈ c.compVec ν ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (ν i).natAbs + 1 ∧
      (u : FareyVertex) = (c.isFareyEdge_vertex i).addMulLeft k)) ∧
    (ν i = 0 → (u ∈ c.compVec ν ↔ u = (c.isFareyEdge_vertex i).mediant)) := by
  have hslot := mem_comp_between_edge_iff c (fun j ↦ intIdeal (ν j)) i h1 h2
  refine ⟨fun hnn ↦ ?_, fun hnp ↦ ?_, fun hz ↦ ?_⟩
  · rw [compVec_def, hslot]; refine ⟨fun ⟨w, hw, hw_eq⟩ ↦ ?_, fun ⟨k, hk1, hkm, hu⟩ ↦
      ⟨⟨1, k, Nat.one_pos, hk1, Nat.coprime_one_left _⟩, (mem_intIdeal_nonneg hnn).mpr ⟨rfl, hkm⟩,
        PosRatPair.toVertex_injective ((upperChain_act_edgeMat c i hk1).trans hu.symm)⟩⟩
    rw [mem_intIdeal_nonneg hnn] at hw; refine ⟨w.y, w.y_pos, hw.2, hw_eq ▸ ?_⟩
    have hw' : w = ⟨1, w.y, Nat.one_pos, w.y_pos, Nat.coprime_one_left _⟩ :=
      PosRatPair.ext hw.1 rfl
    exact (congrArg (fun z : PosRatPair ↦ (z.act (c.edgeMat i) : FareyVertex)) hw').trans
      (upperChain_act_edgeMat c i w.y_pos)
  · rw [compVec_def, hslot]; refine ⟨fun ⟨w, hw, hw_eq⟩ ↦ ?_, fun ⟨k, hk1, hkm, hu⟩ ↦
      ⟨⟨k, 1, hk1, Nat.one_pos, Nat.coprime_one_right _⟩, (mem_intIdeal_nonpos hnp).mpr ⟨rfl, hkm⟩,
        PosRatPair.toVertex_injective ((lowerChain_act_edgeMat c i hk1).trans hu.symm)⟩⟩
    rw [mem_intIdeal_nonpos hnp] at hw; refine ⟨w.x, w.x_pos, hw.2, hw_eq ▸ ?_⟩
    have hw' : w = ⟨w.x, 1, w.x_pos, Nat.one_pos, Nat.coprime_one_right _⟩ :=
      PosRatPair.ext rfl hw.1
    exact (congrArg (fun z : PosRatPair ↦ (z.act (c.edgeMat i) : FareyVertex)) hw').trans
      (lowerChain_act_edgeMat c i w.x_pos)
  · rw [compVec_def, hslot]; simp [hz, one_act_edgeMat, eq_comm]

/-- Local-minima identity $\Phi(c \circ \nu) = c$ ((6.4)). -/
@[simp] theorem Phi_compVec (c : IdealSet) (ν : Fin c.m → ℤ) :
    (c.compVec ν).Phi = c.carrier := by
  ext v; rw [mem_Phi]; constructor
  · rintro ⟨hv, hup, hlo⟩; by_contra hvc; rw [compVec_def, mem_comp_iff] at hv
    rcases hv with h | ⟨i, u, hu, rfl⟩; · exact hvc h
    have hu_up := between_edge_of_mem_act c i u.upperChild
    have hu_lo := between_edge_of_mem_act c i u.lowerChild
    rw [PosRatPair.upperChild_act] at hu_up; rw [PosRatPair.lowerChild_act] at hu_lo
    obtain ⟨u₁, hu₁, hu₁_eq⟩ :=
      (mem_comp_between_edge_iff c (fun j ↦ intIdeal (ν j)) i hu_up.1 hu_up.2).mp hup
    obtain ⟨u₂, hu₂, hu₂_eq⟩ :=
      (mem_comp_between_edge_iff c (fun j ↦ intIdeal (ν j)) i hu_lo.1 hu_lo.2).mp hlo
    have hinj := (PosRatPair.strictMono_act (c.edgeMat i)).injective
    rw [← PosRatPair.upperChild_act] at hu₁_eq; rw [← PosRatPair.lowerChild_act] at hu₂_eq
    have hu_phi : u ∈ (intIdeal (ν i)).Phi :=
      mem_Phi.mpr ⟨hu, hinj hu₁_eq ▸ hu₁, hinj hu₂_eq ▸ hu₂⟩
    simp at hu_phi
  · intro hv; refine ⟨mem_comp_iff.mpr (.inl hv), ?_, ?_⟩
    · by_cases hup : v.upperChild ∈ c; · exact mem_comp_iff.mpr (.inl hup)
      obtain ⟨i, hi⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, hv, rfl⟩))
      let i₀ : Fin c.m := ⟨i.1, (interior_of_vertex_eq hi).2⟩
      have hup_v : c.vertex i₀.succ = v.upperVertex := by
        rcases ((c.isFareyEdge_vertex i₀).treeLT_dichotomy fun ⟨hz, _⟩ ↦
            PosRatPair.toVertex_ne_zero v (hi ▸ hz)).1 with ⟨hL, _⟩ | ⟨_, u', hu', hup_eq⟩
        · exact absurd ((c.succ_treeLT_iff_upperChild_mem hv hi i₀.2).mp hL) hup
        · exact (PosRatPair.toVertex_injective (hu'.symm.trans hi)) ▸ hup_eq
      exact mem_comp_iff.mpr (.inr ⟨i₀, PosRatPair.one, one_mem_intIdeal _, by
        rw [one_act_edgeMat]; ext <;>
          simp [show c.vertex i₀.castSucc = (v : FareyVertex) from hi, hup_v]⟩)
    · by_cases hlo : v.lowerChild ∈ c; · exact mem_comp_iff.mpr (.inl hlo)
      obtain ⟨i, hi⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, hv, rfl⟩))
      have hi0 := (interior_of_vertex_eq hi).1; let i₀ : Fin c.m := ⟨i.1 - 1, by omega⟩
      have hsucc : c.vertex i₀.succ = c.vertex i :=
        congrArg c.vertex (Fin.ext (by simp [i₀]; omega))
      have hlo_v : c.vertex i₀.castSucc = v.lowerVertex := by
        rcases ((c.isFareyEdge_vertex i₀).treeLT_dichotomy fun ⟨_, hinf⟩ ↦
            PosRatPair.toVertex_ne_infty v (hi ▸ hsucc ▸ hinf)).1 with
            ⟨_, w', hw', hlo_eq⟩ | ⟨hR, _⟩
        · exact (PosRatPair.toVertex_injective (hw'.symm.trans (hsucc ▸ hi))) ▸ hlo_eq
        · exact absurd ((c.pred_treeLT_iff_lowerChild_mem hv hi hi0).mp (hsucc ▸ hR)) hlo
      exact mem_comp_iff.mpr (.inr ⟨i₀, PosRatPair.one, one_mem_intIdeal _, by
        rw [one_act_edgeMat]; ext <;>
          simp [show c.vertex i₀.succ = (v : FareyVertex) from hsucc ▸ hi, hlo_v, add_comm]⟩)

theorem compVec_injective (c : IdealSet) : Function.Injective c.compVec := by
  intro ν₁ ν₂ heq; funext i; apply intIdeal_injective; ext u
  have hb := between_edge_of_mem_act c i u
  have hm : u.act (c.edgeMat i) ∈ c.compVec ν₁ ↔ u.act (c.edgeMat i) ∈ c.compVec ν₂ := by
    rw [heq]
  simp only [compVec_def] at hm
  rw [mem_comp_between_edge_iff c _ i hb.1 hb.2, mem_comp_between_edge_iff c _ i hb.1 hb.2] at hm
  have hinj := (PosRatPair.strictMono_act (c.edgeMat i)).injective
  exact ⟨fun h ↦ by rcases hm.mp ⟨u, h, rfl⟩ with ⟨w, hw, hw'⟩; rwa [hinj hw'] at hw,
    fun h ↦ by rcases hm.mpr ⟨u, h, rfl⟩ with ⟨w, hw, hw'⟩; rwa [hinj hw'] at hw⟩

/-! ### Part 3: $\star$-Sets $\mathcal{C}^\star$ (`IsStarSet`, `StarSet`, `phiIdeal`) -/

/-- A $\lideal$-set $c \in \mathcal{C}_m$ is a $\star$-set ($c \in \mathcal{C}_m^\star$,
Definition 6.5) if every interior vertex $c_i$ ($0 < i < m$) is in $c^{\max}$, $\Phi c$, or
collinear with its neighbors ($2 c_i = c_{i-1} + c_{i+1}$). -/
@[expose] def IsStarSet (c : IdealSet) : Prop :=
  ∀ i : Fin (c.m + 1), ∀ (_ : 0 < i.1) (_ : i.1 < c.m),
    (∃ v ∈ c.maxSet, c.vertex i = (v : FareyVertex)) ∨
    (∃ v ∈ c.Phi, c.vertex i = (v : FareyVertex)) ∨
    (2 * (c.vertex i).x =
        (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).x + (c.vertex ⟨i.1 + 1, by omega⟩).x ∧
      2 * (c.vertex i).y =
        (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).y + (c.vertex ⟨i.1 + 1, by omega⟩).y)

/-- Collection $\mathcal{C}^\star = \coprod_{m \ge 1} \mathcal{C}_m^\star$ (Definition 6.5). -/
abbrev StarSet : Type := {c : IdealSet // c.IsStarSet}

/-- Degree-$m$ $\star$-sets $\mathcal{C}_m^\star$ (Definition 6.5). -/
abbrev StarDeg (m : ℕ) : Type := {c : StarSet // c.1.m = m}

theorem isStarSet_iff_mem (c : IdealSet) :
    c.IsStarSet ↔
      ∀ i : Fin (c.m + 1), ∀ (_ : 0 < i.1) (_ : i.1 < c.m), ∀ v ∈ c,
        c.vertex i = (v : FareyVertex) →
        v ∈ c.maxSet ∨ v ∈ c.Phi ∨
          (2 * v.x = (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).x +
              (c.vertex ⟨i.1 + 1, by omega⟩).x ∧
            2 * v.y = (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).y +
              (c.vertex ⟨i.1 + 1, by omega⟩).y) := by
  refine ⟨fun hc i hi0 him v _ hi ↦ ?_, fun h i hi0 him ↦ ?_⟩
  · rcases hc i hi0 him with ⟨w, hw, hwi⟩ | ⟨w, hw, hwi⟩ | ⟨hx, hy⟩
    · exact .inl ((PosRatPair.toVertex_injective (hwi.symm.trans hi)) ▸ hw)
    · exact .inr (.inl ((PosRatPair.toVertex_injective (hwi.symm.trans hi)) ▸ hw))
    · have hcx : (c.vertex i).x = v.x := by simpa using congrArg FareyVertex.x hi
      have hcy : (c.vertex i).y = v.y := by simpa using congrArg FareyVertex.y hi
      rw [hcx] at hx; rw [hcy] at hy; exact .inr (.inr ⟨hx, hy⟩)
  · obtain ⟨v, hv, hveq⟩ := vertex_posRat_of_interior hi0 him
    rcases h i hi0 him v hv hveq.symm with hm | hp | ⟨hx, hy⟩
    · exact .inl ⟨v, hm, hveq.symm⟩
    · exact .inr (.inl ⟨v, hp, hveq.symm⟩)
    · have hcx : v.x = (c.vertex i).x := by simpa using congrArg FareyVertex.x hveq
      have hcy : v.y = (c.vertex i).y := by simpa using congrArg FareyVertex.y hveq
      rw [hcx] at hx; rw [hcy] at hy; exact .inr (.inr ⟨hx, hy⟩)

/-- Characterization of $\star$-sets via `friezePattern` (Definition 6.5, Remark 5.5). -/
theorem isStarSet_iff_friezePattern (c : IdealSet) :
    c.IsStarSet ↔
      ∀ i : Fin (c.m + 1), ∀ (_ : 0 < i.1) (_ : i.1 < c.m), ∀ v ∈ c,
        c.vertex i = (v : FareyVertex) → v ∈ c.maxSet ∨ v ∈ c.Phi ∨ c.friezePattern i = 2 := by
  rw [isStarSet_iff_mem]; constructor <;> intro h i hi0 him v hv hi
  · rcases h i hi0 him v hv hi with hm | hp | ⟨hx, _⟩
    · exact .inl hm
    · exact .inr (.inl hp)
    · have hfp := (add_adjacent_eq_friezePattern_smul c hv hi him).1
      rw [← hx] at hfp; exact .inr (.inr (Nat.mul_right_cancel v.x_pos hfp.symm))
  · rcases h i hi0 him v hv hi with hm | hp | hfp2
    · exact .inl hm
    · exact .inr (.inl hp)
    · have hfp := add_adjacent_eq_friezePattern_smul c hv hi him
      rw [hfp2] at hfp; exact .inr (.inr ⟨hfp.1.symm, hfp.2.symm⟩)

/-- Tree-order characterization of $\star$-sets directly matching Definition 6.5. -/
theorem isStarSet_iff_treeOrder (c : IdealSet) :
    c.IsStarSet ↔
      ∀ i : Fin (c.m + 1), ∀ (_ : 0 < i.1) (_ : i.1 < c.m),
        ((c.vertex i).x =
            (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).x + (c.vertex ⟨i.1 + 1, by omega⟩).x ∧
          (c.vertex i).y =
            (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).y + (c.vertex ⟨i.1 + 1, by omega⟩).y) ∨
        ((c.vertex i).TreeLT (c.vertex ⟨i.1 + 1, by omega⟩) ∧
          (c.vertex i).TreeLT (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩)) ∨
        (2 * (c.vertex i).x =
            (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).x + (c.vertex ⟨i.1 + 1, by omega⟩).x ∧
          2 * (c.vertex i).y =
            (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).y + (c.vertex ⟨i.1 + 1, by omega⟩).y) := by
  rw [isStarSet_iff_mem]; refine ⟨fun h i hi0 him ↦ ?_, fun h i hi0 him v hv hi ↦ ?_⟩
  · obtain ⟨v, hv, hveq⟩ := vertex_posRat_of_interior hi0 him
    have hcx : v.x = (c.vertex i).x := by simpa using congrArg FareyVertex.x hveq
    have hcy : v.y = (c.vertex i).y := by simpa using congrArg FareyVertex.y hveq
    rcases h i hi0 him v hv hveq.symm with hm | hp | ⟨hx, hy⟩
    · obtain ⟨_, _, hx, hy⟩ := (c.mem_maxSet_iff_eq_add_adjacent hv hveq.symm).mp hm
      rw [hcx] at hx; rw [hcy] at hy; exact .inl ⟨hx, hy⟩
    · obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := (c.mem_Phi_iff_adjacent_treeLT hv hveq.symm).mp hp
      exact .inr (.inl ⟨h1, h2⟩)
    · rw [hcx] at hx; rw [hcy] at hy; exact .inr (.inr ⟨hx, hy⟩)
  · have hcx : (c.vertex i).x = v.x := by simpa using congrArg FareyVertex.x hi
    have hcy : (c.vertex i).y = v.y := by simpa using congrArg FareyVertex.y hi
    rcases h i hi0 him with ⟨hx, hy⟩ | ⟨h1, h2⟩ | ⟨hx, hy⟩
    · rw [hcx] at hx; rw [hcy] at hy
      exact .inl ((c.mem_maxSet_iff_eq_add_adjacent hv hi).mpr ⟨hi0, him, hx, hy⟩)
    · exact .inr (.inl ((c.mem_Phi_iff_adjacent_treeLT hv hi).mpr ⟨⟨him, h1⟩, ⟨hi0, h2⟩⟩))
    · rw [hcx] at hx; rw [hcy] at hy; exact .inr (.inr ⟨hx, hy⟩)

/-- Boolean decision procedure for `IdealSet.IsStarSet`. -/
@[expose] def isStarSetBool (c : IdealSet) : Bool :=
  (List.finRange (c.m + 1)).all fun i ↦
    if hi0 : 0 < i.1 then if him : i.1 < c.m then
      let u := c.vertex ⟨i.1 - 1, by have := i.2; omega⟩
      let v := c.vertex i; let w := c.vertex ⟨i.1 + 1, by omega⟩
      decide ((v.x = u.x + w.x ∧ v.y = u.y + w.y) ∨
        (v.TreeLT w ∧ v.TreeLT u) ∨ (2 * v.x = u.x + w.x ∧ 2 * v.y = u.y + w.y))
    else true else true

lemma isStarSetBool_eq_true_iff (c : IdealSet) : isStarSetBool c = true ↔ c.IsStarSet := by
  rw [isStarSet_iff_treeOrder, isStarSetBool, List.all_eq_true]
  simp only [List.mem_finRange, true_implies]; refine ⟨fun h i hi0 him ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i
    simp only [hi0, ↓reduceDIte, him, Bool.decide_or, Bool.decide_and, decide_eq_true_eq,
      Bool.or_eq_true, Bool.and_eq_true] at hi
    exact hi
  · by_cases hi0 : 0 < i.1 <;> by_cases him : i.1 < c.m <;>
      simp only [Bool.decide_or, Bool.decide_and, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, hi0, him, ↓reduceDIte]
    exact h i hi0 him

/-- Computable decidability of `IdealSet.IsStarSet`. -/
instance instDecidablePredIsStarSet : DecidablePred IdealSet.IsStarSet := fun c ↦
  decidable_of_iff (isStarSetBool c = true) (isStarSetBool_eq_true_iff c)

@[simp] theorem isStarSet_empty : empty.IsStarSet := fun i _ him ↦ by
  exfalso; have := m_empty; omega

@[simp] theorem isStarSet_intIdeal (m : ℤ) : (intIdeal m).IsStarSet := by
  rw [isStarSet_iff_mem]; intro i hi0 him v _ hi
  by_cases hmax : v ∈ (intIdeal m).maxSet
  · exact .inl hmax
  · have hl := intIdeal_straightLine m i hi0 him fun w hw heq ↦
      hmax ((PosRatPair.toVertex_injective (hi.symm.trans heq)) ▸ hw)
    rw [hi] at hl; exact .inr (.inr hl)

@[simp] theorem isStarSet_root : root.IsStarSet := by
  rw [← intIdeal_zero]; exact isStarSet_intIdeal 0

@[simp] theorem isStarSet_compVec (c : IdealSet) (ν : Fin c.m → ℤ) :
    (c.compVec ν).IsStarSet := by
  rw [isStarSet_iff_friezePattern]; intro i _ _ w hw hi
  by_cases hwc : w ∈ c; · exact .inr (.inl (by rw [Phi_compVec]; exact hwc))
  rw [compVec_def, mem_comp_iff] at hw; rcases hw with h | ⟨r, u, hu, rfl⟩; · exact absurd h hwc
  have hact : ∀ z : PosRatPair, z.act (c.edgeMat r) ∈ c.compVec ν ↔ z ∈ intIdeal (ν r) :=
    fun z ↦ by
      have hb := between_edge_of_mem_act c r z
      rw [compVec_def, mem_comp_between_edge_iff c (fun j ↦ intIdeal (ν j)) r hb.1 hb.2]
      exact ⟨fun ⟨z', hz', hz'eq⟩ ↦
        (PosRatPair.strictMono_act (c.edgeMat r)).injective hz'eq ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩
  by_cases humax : u ∈ (intIdeal (ν r)).maxSet
  · rw [mem_maxSet] at humax
    refine .inl (mem_maxSet.mpr ⟨mem_comp_iff.mpr (.inr ⟨r, u, hu, rfl⟩), ?_, ?_⟩)
    · rw [← PosRatPair.upperChild_act, hact]; exact humax.2.1
    · rw [← PosRatPair.lowerChild_act, hact]; exact humax.2.2
  · exact .inr (.inr (friezePattern_eq_two_of_intIdeal (mem_comp_iff.mpr (.inr ⟨r, u, hu, rfl⟩)) hi
      hu humax (fun k ↦ by rw [lt_friezePosIndex_iff _ hi k, posFinAt_act, hact])
      (fun k ↦ by rw [lt_friezeNegIndex_iff _ hi k, negFinAt_act, hact])))

private lemma mother_mem_Phi_of_isStarSet {c : IdealSet} (hc : c.IsStarSet) {w : PosRatPair}
    (hw : w ∈ c.Phi) : w.mother ∈ c.Phi := by
  by_cases hw1 : w = PosRatPair.one; · subst hw1; simpa using hw
  set m := w.mother; have hwc : w ∈ c := Phi_subset c hw; have hm_mem : m ∈ c := c.closed_mother hwc
  obtain ⟨i, hi⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨m, hm_mem, rfl⟩))
  obtain ⟨hi0, him⟩ := interior_of_vertex_eq hi
  have hstar := ((isStarSet_iff_friezePattern c).mp hc) i hi0 him m hm_mem hi
  have hsum := c.friezePattern_eq_add_friezeIndices hm_mem hi
  cases hs : w.cfSignBool
  · have hw_eq := PosRatPair.eq_upperChild_mother_of_ne_one hw1 hs
    rw [mem_Phi] at hw ⊢; refine ⟨hm_mem, hw_eq ▸ hwc, by_contra fun hlo ↦ ?_⟩
    have hfp2 : c.friezePattern i = 2 :=
      (hstar.resolve_left fun hm_max ↦ (mem_maxSet.mp hm_max).2.1 (hw_eq ▸ hwc)).resolve_left
        fun hm_phi ↦ hlo (mem_Phi.mp hm_phi).2.2
    have hneg0 : c.friezeNegIndex i = 0 := by_contra fun hpos ↦
      hlo (by simpa using (lt_friezeNegIndex_iff c hi 0).mp (Nat.pos_of_ne_zero hpos))
    exact (by omega : ¬ 1 < c.friezePosIndex i) ((lt_friezePosIndex_iff c hi 1).mpr
      (by rw [posFinAt_succ, PosRatPair.posFinAt_zero, ← hw_eq]; exact hw.2.2))
  · have hw_eq := PosRatPair.eq_lowerChild_mother_of_ne_one hw1 hs
    rw [mem_Phi] at hw ⊢; refine ⟨hm_mem, by_contra fun hup ↦ ?_, hw_eq ▸ hwc⟩
    have hfp2 : c.friezePattern i = 2 :=
      (hstar.resolve_left fun hm_max ↦ (mem_maxSet.mp hm_max).2.2 (hw_eq ▸ hwc)).resolve_left
        fun hm_phi ↦ hup (mem_Phi.mp hm_phi).2.1
    have hpos0 : c.friezePosIndex i = 0 := by_contra fun hpos ↦
      hup (by simpa using (lt_friezePosIndex_iff c hi 0).mp (Nat.pos_of_ne_zero hpos))
    exact (by omega : ¬ 1 < c.friezeNegIndex i) ((lt_friezeNegIndex_iff c hi 1).mpr
      (by rw [negFinAt_succ, PosRatPair.negFinAt_zero, ← hw_eq]; exact hw.2.1))

/-- For $c \in \mathcal{C}^\star$, $\Phi c$ is $\unlhd$-downward closed ((6.9)). -/
theorem IsStarSet.closed_Phi {c : IdealSet} (hc : c.IsStarSet) {u w : PosRatPair}
    (hw : w ∈ c.Phi) (huw : u.TreeLE w) : u ∈ c.Phi := by
  rw [PosRatPair.treeLE_def] at huw; rcases huw with ⟨n, rfl⟩
  induction n with
  | zero => exact hw
  | succ _ ih => rw [Function.iterate_succ_apply']; exact mother_mem_Phi_of_isStarSet hc ih

/-- The $\lideal$-set $\Phi c \in \mathcal{C}$ of a $\star$-set $c \in \mathcal{C}^\star$
((6.9)). -/
@[expose] noncomputable def phiIdeal {c : IdealSet} (hc : c.IsStarSet) : IdealSet where
  carrier := c.Phi
  closed_tree := fun hw huw ↦ hc.closed_Phi hw huw

@[simp] theorem mem_phiIdeal {c : IdealSet} (hc : c.IsStarSet) {v : PosRatPair} :
    v ∈ phiIdeal hc ↔ v ∈ c.Phi := Iff.rfl
@[simp] theorem m_phiIdeal {c : IdealSet} (hc : c.IsStarSet) :
    (phiIdeal hc).m = c.Phi.card + 1 := rfl
@[simp] theorem phiIdeal_empty : phiIdeal isStarSet_empty = empty := by ext v; simp
@[simp] theorem phiIdeal_compVec (c : IdealSet) (ν : Fin c.m → ℤ) :
    phiIdeal (isStarSet_compVec c ν) = c := by ext v; simp


end IdealSet

end Papers.arxiv_2105_14537

end
