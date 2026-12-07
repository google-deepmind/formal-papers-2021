module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luz Grisales, Antoine Labelle, Rodrigo
   Posada, Stoyan Dimitrov, "Digraphs with exactly one Eulerian tour", arXiv:2104.10734v3,
   https://arxiv.org/abs/2104.10734. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PlaneTree
public import PaperLib.Combinatorics.Digraph.InArborescence

import Mathlib.Data.Fintype.Perm

/-!
# Labeled Plane Trees, Involution `f`, and Tree-to-Digraph Map `g` (`arXiv:2104.10734v3` §2)

This module formalizes the enumerative objects, maps, and local cycle structure of Section 2 of
Grisales, Labelle, Posada, and Dimitrov, *Digraphs with exactly one Eulerian tour*
(`arXiv:2104.10734v3`):

1. **Plane tree classes `U_n`, `L_n`, and `L'_n`**:
   `UnlabeledPlaneTree n`, `IsLabeledPlaneTree n`, `LabeledPlaneTree n`,
   `IsLabeledPlaneTreeWithTwo n`, and `LabeledPlaneTreeWithTwo n`, together with Catalan and
   factorial cardinality formulas `card_unlabeledPlaneTree` and `card_labeledPlaneTree`.
2. **Involution `f : L_n → L_n`**:
   `flipRootSubtrees`, its involutivity, preservation of `IsLabeledPlaneTree`, the three
   child-transfer characterizing identities, the parity-flip
   `isLabeledPlaneTreeWithTwo_flipRootSubtrees_iff` for `2 ≤ n`, and
   `two_mul_card_labeledPlaneTreeWithTwo`.
3. **Map `g : L'_n → Digraph (Fin n)` and Rule-(2) erratum**:
   `nodeCycleArcs`, `treeToDigraph`, `treeToDigraphLiteral`, and the explicit `n = 2`
   counterexample `twoVertexChain` disproving looplessness under the literal Rule (2) wording.
4. **Local cycle decomposition and degrees of `treeToDigraph t`**:
   looplessness (`isLoopless_treeToDigraph`), active subtree cycles `subtreeCycle` with unique
   arc partition (`existsUnique_subtreeCycle_adj`), exact `outNeighborSet`/`inNeighborSet`,
   degree balance (`isBalanced_treeToDigraph`), and exact `outDegree`/`inDegree` in `{1, 2}`.
-/

public section

namespace Papers.arxiv_2104_10734

/-! ### Section 1: Unlabeled and Labeled Rooted Plane Trees (`U_n`, `L_n`, `L'_n`) -/

section PlaneTreeClasses

/-- Unlabeled rooted plane trees on `n + 1` vertices (`U_n`). -/
abbrev UnlabeledPlaneTree (n : ℕ) : Type := { u : Order.RoseTree Unit // u.size = n + 1 }

/-- `|U_n| = C_n`, the `n`-th Catalan number. -/
theorem card_unlabeledPlaneTree (n : ℕ) : Fintype.card (UnlabeledPlaneTree n) = catalan n :=
  PaperLib.Order.RoseTree.card_unit_size_succ n

/-- Membership predicate for `L_n`: labeled rooted plane trees on `n + 1` vertices with distinct
labels in `Fin (n + 1)`, root labeled `0`, and leftmost child of the root labeled `1`. -/
def IsLabeledPlaneTree (n : ℕ) (t : Order.RoseTree (Fin (n + 1))) : Prop :=
  t.size = n + 1 ∧ (PaperLib.Order.RoseTree.preorder t).Nodup ∧ t.label = 0 ∧
    ∃ c cs, t.children = c :: cs ∧ c.label = 1

/-- Definitional unfolding of `IsLabeledPlaneTree`. -/
theorem isLabeledPlaneTree_def (n : ℕ) (t : Order.RoseTree (Fin (n + 1))) :
    IsLabeledPlaneTree n t = (t.size = n + 1 ∧ (PaperLib.Order.RoseTree.preorder t).Nodup ∧
      t.label = 0 ∧ ∃ c cs, t.children = c :: cs ∧ c.label = 1) := by rfl

/-- Characterization of `IsLabeledPlaneTree`. -/
@[simp, grind =]
theorem isLabeledPlaneTree_iff {n : ℕ} {t : Order.RoseTree (Fin (n + 1))} :
    IsLabeledPlaneTree n t ↔ t.size = n + 1 ∧ (PaperLib.Order.RoseTree.preorder t).Nodup ∧
      t.label = 0 ∧ ∃ c cs, t.children = c :: cs ∧ c.label = 1 := by rfl

/-- Extract the size `n + 1` from `IsLabeledPlaneTree n t`. -/
theorem IsLabeledPlaneTree.size_eq {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (ht : IsLabeledPlaneTree n t) : t.size = n + 1 := ht.1

/-- Extract preorder duplicate-freeness from `IsLabeledPlaneTree n t`. -/
theorem IsLabeledPlaneTree.nodup_preorder {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (ht : IsLabeledPlaneTree n t) : (PaperLib.Order.RoseTree.preorder t).Nodup := ht.2.1

/-- Extract root label `0` from `IsLabeledPlaneTree n t`. -/
theorem IsLabeledPlaneTree.label_eq {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (ht : IsLabeledPlaneTree n t) : t.label = 0 := ht.2.2.1

/-- Extract the leftmost child labeled `1` from `IsLabeledPlaneTree n t`. -/
theorem IsLabeledPlaneTree.exists_children_cons {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (ht : IsLabeledPlaneTree n t) : ∃ c cs, t.children = c :: cs ∧ c.label = 1 := ht.2.2.2

/-- Every label in `Fin (n + 1)` appears in `PaperLib.Order.RoseTree.preorder t` when
`t.size = n + 1` and `(PaperLib.Order.RoseTree.preorder t).Nodup`. -/
theorem mem_preorder_of_size_of_nodup {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hsize : t.size = n + 1) (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup)
    (x : Fin (n + 1)) : x ∈ PaperLib.Order.RoseTree.preorder t := by
  have hc : (PaperLib.Order.RoseTree.preorder t).toFinset.card = Fintype.card (Fin (n + 1)) := by
    rw [List.toFinset_card_of_nodup hnd, PaperLib.Order.RoseTree.length_preorder, hsize,
      Fintype.card_fin]
  exact List.mem_toFinset.mp (Finset.eq_univ_of_card _ hc ▸ Finset.mem_univ x)

/-- Labeled rooted plane trees in `L_n`. -/
@[expose] def LabeledPlaneTree (n : ℕ) : Type :=
  { t : Order.RoseTree (Fin (n + 1)) // IsLabeledPlaneTree n t }

instance instDecidableEqLabeledPlaneTree (n : ℕ) : DecidableEq (LabeledPlaneTree n) :=
  inferInstanceAs (DecidableEq { t : Order.RoseTree (Fin (n + 1)) // IsLabeledPlaneTree n t })

noncomputable instance instFintypeLabeledPlaneTree (n : ℕ) : Fintype (LabeledPlaneTree n) := by
  classical
  exact Fintype.ofEquiv
    { t : { t : Order.RoseTree (Fin (n + 1)) // t.size = n + 1 } // IsLabeledPlaneTree n t.1 }
    ⟨fun t ↦ ⟨t.1.1, t.2⟩, fun t ↦ ⟨⟨t.1, t.2.size_eq⟩, t.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem isLabeledPlaneTree_iff_preorder {n : ℕ} (_ : 1 ≤ n)
    {t : Order.RoseTree (Fin (n + 1))} (hsize : t.size = n + 1) :
    IsLabeledPlaneTree n t ↔
      (PaperLib.Order.RoseTree.preorder t).Nodup ∧
        (PaperLib.Order.RoseTree.preorder t)[0]? = some 0 ∧
        (PaperLib.Order.RoseTree.preorder t)[1]? = some 1 := by
  rw [isLabeledPlaneTree_iff, PaperLib.Order.RoseTree.getElem?_zero_preorder, Option.some.injEq]
  refine ⟨fun ⟨_, hnd, hlbl, c, cs, hcs, hclbl⟩ ↦
      ⟨hnd, hlbl, by
        rw [PaperLib.Order.RoseTree.getElem?_one_preorder_of_children_cons hcs, hclbl]⟩,
    fun ⟨hnd, hlbl, h1⟩ ↦ ⟨hsize, hnd, hlbl, ?_⟩⟩
  rcases hcs : t.children with _ | ⟨c, cs⟩
  · have hs := Order.RoseTree.size_def t; rw [hcs, List.map_nil, List.sum_nil] at hs; omega
  · rw [PaperLib.Order.RoseTree.getElem?_one_preorder_of_children_cons hcs, Option.some.injEq] at h1
    exact ⟨c, cs, rfl, h1⟩

private noncomputable def permEquivNodupList (m : ℕ) :
    Equiv.Perm (Fin m) ≃ { l : List (Fin m) // l.length = m ∧ l.Nodup } where
  toFun σ := ⟨(List.finRange m).map σ, by simp, (List.nodup_finRange m).map σ.injective⟩
  invFun l := Equiv.ofBijective (fun i ↦ l.1[i.1]'(l.2.1.symm ▸ i.2))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h ↦ Fin.ext <| Fin.mk.inj <|
      (List.nodup_iff_injective_getElem.mp l.2.2)
        (a₁ := ⟨i.1, l.2.1.symm ▸ i.2⟩) (a₂ := ⟨j.1, l.2.1.symm ▸ j.2⟩) h, rfl⟩)
  left_inv σ := by ext i; simp
  right_inv l := Subtype.ext (List.ext_getElem (by simp [l.2.1]) fun _ _ _ ↦ by simp)

private theorem zero_ne_one_fin {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ 1 := by
  rcases n with _ | _ <;> [omega; exact Fin.ne_of_val_ne (by simp)]

private def finPredTwoEquiv {n : ℕ} (hn : 1 ≤ n) :
    Fin (n - 1) ≃ { x : Fin (n + 1) // x ≠ 0 ∧ x ≠ 1 } :=
  match n, hn with
  | _ + 1, _ =>
    { toFun := fun i ↦ ⟨⟨i.1 + 2, by simp only [Nat.add_sub_cancel] at i; omega⟩,
        Fin.ne_of_val_ne (by simp), Fin.ne_of_val_ne (by simp)⟩
      invFun := fun x ↦ ⟨x.1.1 - 2, by
        have := Fin.val_ne_of_ne x.2.1; have := Fin.val_ne_of_ne x.2.2
        simp only [Nat.add_sub_cancel, Fin.val_zero, Fin.val_one] at *; omega⟩
      left_inv := fun _ ↦ Fin.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (Fin.ext (by
        have := Fin.val_ne_of_ne x.2.1; have := Fin.val_ne_of_ne x.2.2
        simp only [Fin.val_zero, Fin.val_one] at *; dsimp; omega)) }

private noncomputable def preorderEquivPerm {n : ℕ} (hn : 1 ≤ n) :
    { ls : List (Fin (n + 1)) //
        ls.length = n + 1 ∧ ls.Nodup ∧ ls[0]? = some 0 ∧ ls[1]? = some 1 } ≃
      Equiv.Perm (Fin (n - 1)) :=
  let φ := finPredTwoEquiv hn
  let e : { ls : List (Fin (n + 1)) //
        ls.length = n + 1 ∧ ls.Nodup ∧ ls[0]? = some 0 ∧ ls[1]? = some 1 } ≃
      { l : List (Fin (n - 1)) // l.length = n - 1 ∧ l.Nodup } :=
    { toFun := fun ls ↦
        ⟨(ls.1.drop 2).pmap (fun x (hx : x ≠ 0 ∧ x ≠ 1) ↦ φ.symm ⟨x, hx⟩) (by
          rcases ls with ⟨_ | ⟨a, _ | ⟨b, rest⟩⟩, hlen, hnd, h0, h1⟩ <;>
            [simp at hlen; (simp at hlen; omega); skip]
          simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at h0 h1
          subst a b; have h01 := List.nodup_cons.mp hnd; have h11 := List.nodup_cons.mp h01.2
          exact fun _ hx ↦ ⟨fun h ↦ h01.1 (List.mem_cons_of_mem _ (h ▸ hx)),
            fun h ↦ h11.1 (h ▸ hx)⟩),
          by simp [ls.2.1], List.Nodup.pmap (fun _ _ _ _ h ↦ by
            simpa [Equiv.apply_symm_apply] using congrArg (fun z ↦ (φ z).1) h)
            (ls.2.2.1.sublist (List.drop_sublist 2 ls.1))⟩
      invFun := fun l ↦ ⟨0 :: 1 :: l.1.map (fun i ↦ (φ i).1), by simp [l.2.1]; omega,
        List.nodup_cons.mpr ⟨fun h ↦ (List.mem_cons.mp h).elim (zero_ne_one_fin hn)
            (fun hm ↦ let ⟨i, _, hi⟩ := List.mem_map.mp hm; (φ i).2.1 hi),
          List.nodup_cons.mpr ⟨fun hm ↦ let ⟨i, _, hi⟩ := List.mem_map.mp hm; (φ i).2.2 hi,
            l.2.2.map (fun _ _ h ↦ φ.injective (Subtype.ext h))⟩⟩, rfl, rfl⟩
      left_inv := fun ls ↦ by
        rcases ls with ⟨_ | ⟨a, _ | ⟨b, rest⟩⟩, hlen, _, h0, h1⟩ <;>
          [simp at hlen; (simp at hlen; omega); skip]
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at h0 h1
        subst a b; exact Subtype.ext (congrArg (0 :: 1 :: ·)
          (List.ext_getElem (by simp) fun _ _ _ ↦ by simp))
      right_inv := fun _ ↦ Subtype.ext (List.ext_getElem (by simp) fun _ _ _ ↦ by simp) }
  e.trans (permEquivNodupList (n - 1)).symm

/-- `|L_n| = (n - 1)! * C_n` for `1 ≤ n`. -/
theorem card_labeledPlaneTree {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (LabeledPlaneTree n) = (n - 1).factorial * catalan n := by
  let ePre := PaperLib.Order.RoseTree.equivShapeProdPreorder (Fin (n + 1)) (n + 1)
  let e : LabeledPlaneTree n ≃ UnlabeledPlaneTree n ×
      { ls : List (Fin (n + 1)) //
        ls.length = n + 1 ∧ ls.Nodup ∧ ls[0]? = some 0 ∧ ls[1]? = some 1 } :=
    { toFun := fun t ↦ let p := ePre ⟨t.1, t.2.size_eq⟩
        ⟨p.1, ⟨p.2.1, p.2.2, (isLabeledPlaneTree_iff_preorder hn t.2.size_eq).mp t.2⟩⟩
      invFun := fun p ↦ ⟨(ePre.symm ⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩).1,
        (isLabeledPlaneTree_iff_preorder hn (ePre.symm ⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩).2).mpr (by
          rw [PaperLib.Order.RoseTree.preorder_equivShapeProdPreorder_symm]; exact p.2.2.2)⟩
      left_inv := fun t ↦ Subtype.ext (by
        change (ePre.symm (ePre ⟨t.1, t.2.size_eq⟩)).1 = t.1; rw [Equiv.symm_apply_apply])
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext (by dsimp; rw [PaperLib.Order.RoseTree.equivShapeProdPreorder_fst_coe,
          PaperLib.Order.RoseTree.shape_equivShapeProdPreorder_symm]))
        (Subtype.ext (by dsimp; rw [PaperLib.Order.RoseTree.equivShapeProdPreorder_snd_coe,
          PaperLib.Order.RoseTree.preorder_equivShapeProdPreorder_symm])) }
  rw [Fintype.card_congr (e.trans (Equiv.prodCongr (Equiv.refl _) (preorderEquivPerm hn))),
    Fintype.card_prod, card_unlabeledPlaneTree, Fintype.card_perm, Fintype.card_fin, Nat.mul_comm]

/-- Membership predicate for `L'_n`: trees in `L_n` such that vertex `2` lies in the subtree
rooted at vertex `1` (the leftmost child of the root `0`). -/
def IsLabeledPlaneTreeWithTwo (n : ℕ) (t : Order.RoseTree (Fin (n + 1))) : Prop :=
  IsLabeledPlaneTree n t ∧ ∃ c cs, t.children = c :: cs ∧
    (2 : Fin (n + 1)) ∈ PaperLib.Order.RoseTree.preorder c

/-- Definitional unfolding of `IsLabeledPlaneTreeWithTwo`. -/
theorem isLabeledPlaneTreeWithTwo_def (n : ℕ) (t : Order.RoseTree (Fin (n + 1))) :
    IsLabeledPlaneTreeWithTwo n t = (IsLabeledPlaneTree n t ∧
      ∃ c cs, t.children = c :: cs ∧ (2 : Fin (n + 1)) ∈ PaperLib.Order.RoseTree.preorder c) := by
  rfl

/-- Characterization of `IsLabeledPlaneTreeWithTwo`. -/
@[simp, grind =]
theorem isLabeledPlaneTreeWithTwo_iff {n : ℕ} {t : Order.RoseTree (Fin (n + 1))} :
    IsLabeledPlaneTreeWithTwo n t ↔
      IsLabeledPlaneTree n t ∧ ∃ c cs, t.children = c :: cs ∧
        (2 : Fin (n + 1)) ∈ PaperLib.Order.RoseTree.preorder c := by
  rfl

/-- Extract `IsLabeledPlaneTree n t` from `IsLabeledPlaneTreeWithTwo n t`. -/
theorem IsLabeledPlaneTreeWithTwo.isLabeledPlaneTree {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (ht : IsLabeledPlaneTreeWithTwo n t) : IsLabeledPlaneTree n t := ht.1

/-- Labeled rooted plane trees in `L'_n`. -/
@[expose] def LabeledPlaneTreeWithTwo (n : ℕ) : Type :=
  { t : Order.RoseTree (Fin (n + 1)) // IsLabeledPlaneTreeWithTwo n t }

instance instDecidableEqLabeledPlaneTreeWithTwo (n : ℕ) :
    DecidableEq (LabeledPlaneTreeWithTwo n) :=
  inferInstanceAs
    (DecidableEq { t : Order.RoseTree (Fin (n + 1)) // IsLabeledPlaneTreeWithTwo n t })

noncomputable instance instFintypeLabeledPlaneTreeWithTwo (n : ℕ) :
    Fintype (LabeledPlaneTreeWithTwo n) := by
  classical
  exact Fintype.ofEquiv { t : LabeledPlaneTree n // IsLabeledPlaneTreeWithTwo n t.1 }
    ⟨fun t ↦ ⟨t.1.1, t.2⟩, fun t ↦ ⟨⟨t.1, t.2.isLabeledPlaneTree⟩, t.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end PlaneTreeClasses

/-! ### Section 2: Involution `f : L_n → L_n` -/

section InvolutionF

/-- The involution `f : L_n → L_n`, swapping the child list of the leftmost root child `1` with
the remaining children `sibs` of the root `0`. -/
def flipRootSubtrees {n : ℕ} : Order.RoseTree (Fin (n + 1)) → Order.RoseTree (Fin (n + 1))
  | .node a (.node b kids :: sibs) => .node a (.node b sibs :: kids)
  | t => t

/-- Definitional equation for `flipRootSubtrees` on `.node a (.node b kids :: sibs)`. -/
@[simp, grind =]
theorem flipRootSubtrees_node_cons {n : ℕ} (a b : Fin (n + 1))
    (kids sibs : List (Order.RoseTree (Fin (n + 1)))) :
    flipRootSubtrees (.node a (.node b kids :: sibs)) = .node a (.node b sibs :: kids) := by rfl

/-- Applying `flipRootSubtrees` twice returns the original tree. -/
@[simp, grind =]
theorem flipRootSubtrees_flipRootSubtrees {n : ℕ} (t : Order.RoseTree (Fin (n + 1))) :
    flipRootSubtrees (flipRootSubtrees t) = t := by
  rcases t with ⟨a, _ | ⟨⟨b, kids⟩, sibs⟩⟩ <;> simp [flipRootSubtrees]

/-- `flipRootSubtrees` is an involution on `Order.RoseTree (Fin (n + 1))`. -/
theorem flipRootSubtrees_involutive {n : ℕ} :
    Function.Involutive (flipRootSubtrees (n := n)) :=
  flipRootSubtrees_flipRootSubtrees

/-- Preorder list of `flipRootSubtrees t` is a permutation of `PaperLib.Order.RoseTree.preorder
t`. -/
theorem preorder_flipRootSubtrees_perm {n : ℕ} (t : Order.RoseTree (Fin (n + 1))) :
    (PaperLib.Order.RoseTree.preorder (flipRootSubtrees t)).Perm
      (PaperLib.Order.RoseTree.preorder t) := by
  rcases t with ⟨a, _ | ⟨⟨b, kids⟩, sibs⟩⟩
  · exact .refl _
  · simpa [PaperLib.Order.RoseTree.preorder_node] using
      List.Perm.cons a (List.Perm.cons b List.perm_append_comm)

/-- `flipRootSubtrees` preserves vertex count `size`. -/
@[simp, grind =]
theorem size_flipRootSubtrees {n : ℕ} (t : Order.RoseTree (Fin (n + 1))) :
    (flipRootSubtrees t).size = t.size := by
  rw [← PaperLib.Order.RoseTree.length_preorder, ← PaperLib.Order.RoseTree.length_preorder]
  exact (preorder_flipRootSubtrees_perm t).length_eq

private theorem exists_node_zero_one_of_isLabeled {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (ht : IsLabeledPlaneTree n t) : ∃ kids sibs, t = .node 0 (.node 1 kids :: sibs) := by
  rcases t with ⟨a, _ | ⟨⟨b, kids⟩, sibs⟩⟩
  · obtain ⟨_, _, hcs, _⟩ := ht.exists_children_cons; simp at hcs
  · obtain ⟨_, _, hlbl, _, _, hcs, h1⟩ := isLabeledPlaneTree_iff.mp ht
    simp only [Order.RoseTree.children_node, List.cons.injEq] at hcs
    rcases hcs with ⟨rfl, rfl⟩; simp only [Order.RoseTree.label_node] at hlbl h1
    subst a b; exact ⟨kids, sibs, rfl⟩

/-- `flipRootSubtrees` preserves `IsLabeledPlaneTree n`. -/
theorem IsLabeledPlaneTree.flipRootSubtrees {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (ht : IsLabeledPlaneTree n t) : IsLabeledPlaneTree n (flipRootSubtrees t) := by
  obtain ⟨kids, sibs, rfl⟩ := exists_node_zero_one_of_isLabeled ht
  exact ⟨size_flipRootSubtrees _ ▸ ht.size_eq,
    (preorder_flipRootSubtrees_perm _).nodup_iff.mpr ht.nodup_preorder, rfl,
    .node 1 sibs, kids, rfl, rfl⟩

/-- List of all subtrees of a rose tree `t` in preorder. -/
def subtrees {α : Type*} : Order.RoseTree α → List (Order.RoseTree α)
  | .node a cs => .node a cs :: cs.flatMap subtrees
termination_by t => t.size
decreasing_by exact Order.RoseTree.size_lt_node_of_mem a ‹_›

/-- Constructor unfolding of `subtrees`. -/
@[simp, grind =]
theorem subtrees_node {α : Type*} (a : α) (cs : List (Order.RoseTree α)) :
    subtrees (.node a cs) = .node a cs :: cs.flatMap subtrees := by rw [subtrees]

/-- Definitional unfolding of `subtrees`. -/
theorem subtrees_def {α : Type*} (t : Order.RoseTree α) :
    subtrees t = t :: t.children.flatMap subtrees := by cases t; exact subtrees_node _ _

/-- Every tree belongs to its own `subtrees` list. -/
theorem mem_subtrees_self {α : Type*} (t : Order.RoseTree α) : t ∈ subtrees t := by
  rw [subtrees_def]; exact List.mem_cons_self

/-- If `c ∈ cs` and `s ∈ subtrees c`, then `s ∈ subtrees (.node a cs)`. -/
theorem mem_subtrees_node_of_mem {α : Type*} {a : α} {c s : Order.RoseTree α}
    {cs : List (Order.RoseTree α)} (hc : c ∈ cs) (hs : s ∈ subtrees c) :
    s ∈ subtrees (.node a cs) :=
  subtrees_node a cs ▸ List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hs⟩)

/-- Mapping `Order.RoseTree.label` over `subtrees t` gives `PaperLib.Order.RoseTree.preorder t`. -/
@[simp, grind =]
theorem map_label_subtrees {α : Type*} (t : Order.RoseTree α) :
    (subtrees t).map Order.RoseTree.label = PaperLib.Order.RoseTree.preorder t := by
  induction t using Order.RoseTree.induction_on with
  | node a cs ih =>
    simp only [subtrees_node, List.map_cons, Order.RoseTree.label_node,
      PaperLib.Order.RoseTree.preorder_node, List.map_flatMap]
    exact congrArg (a :: ·) (List.flatMap_congr ih)

/-- A subtree `s ∈ subtrees t` has all its preorder labels in
`PaperLib.Order.RoseTree.preorder t`. -/
theorem preorder_subset_of_mem_subtrees {α : Type*} {t s : Order.RoseTree α}
    (hs : s ∈ subtrees t) :
    PaperLib.Order.RoseTree.preorder s ⊆ PaperLib.Order.RoseTree.preorder t := by
  induction t using Order.RoseTree.induction_on with
  | node a cs ih =>
    rcases List.mem_cons.mp (subtrees_node a cs ▸ hs) with rfl | hmem
    · exact List.Subset.refl _
    · obtain ⟨c, hc, hsc⟩ := List.mem_flatMap.mp hmem
      exact fun x hx ↦ PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inr ⟨c, hc, ih c hc hsc hx⟩)

/-- Every child of a subtree `s ∈ subtrees t` is also in `subtrees t`. -/
theorem mem_subtrees_of_mem_children {α : Type*} {t s c : Order.RoseTree α}
    (hs : s ∈ subtrees t) (hc : c ∈ s.children) : c ∈ subtrees t := by
  induction t using Order.RoseTree.induction_on with
  | node a cs ih =>
    rcases List.mem_cons.mp (subtrees_node a cs ▸ hs) with rfl | hmem
    · exact mem_subtrees_node_of_mem hc (mem_subtrees_self c)
    · obtain ⟨d, hd, hsd⟩ := List.mem_flatMap.mp hmem
      exact mem_subtrees_node_of_mem hd (ih d hd hsd)

/-- Uniqueness of subtrees with a given root label when
`(PaperLib.Order.RoseTree.preorder t).Nodup`. -/
theorem eq_of_mem_subtrees_of_label_eq {α : Type*} {t s₁ s₂ : Order.RoseTree α}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (h₁ : s₁ ∈ subtrees t)
    (h₂ : s₂ ∈ subtrees t) (hlbl : s₁.label = s₂.label) : s₁ = s₂ :=
  List.inj_on_of_nodup_map (by rw [map_label_subtrees]; exact hnd) h₁ h₂ hlbl

/-- Ordered list of immediate child subtrees of vertex `x` inside `t` (or `[]` if `x` does not
appear). -/
def childrenOf {α : Type*} [DecidableEq α] (t : Order.RoseTree α) (x : α) :
    List (Order.RoseTree α) :=
  ((subtrees t).find? fun s ↦ s.label == x).elim [] Order.RoseTree.children

/-- Definitional unfolding of `childrenOf`. -/
theorem childrenOf_def {α : Type*} [DecidableEq α] (t : Order.RoseTree α) (x : α) :
    childrenOf t x = ((subtrees t).find? fun s ↦ s.label == x).elim [] Order.RoseTree.children :=
  by rfl

/-- If `s ∈ subtrees t` and `(PaperLib.Order.RoseTree.preorder t).Nodup`, then
`childrenOf t s.label = s.children`. -/
theorem childrenOf_eq_of_mem_subtrees {α : Type*} [DecidableEq α] {t s : Order.RoseTree α}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hs : s ∈ subtrees t) :
    childrenOf t s.label = s.children := by
  rw [childrenOf_def]
  rcases hfind : (subtrees t).find? (fun r ↦ r.label == s.label) with _ | r
  · exact absurd (List.find?_eq_none.mp hfind s hs) (by simp)
  · rw [hfind]
    have hbeq := List.find?_some (p := fun x : Order.RoseTree α ↦ x.label == s.label) hfind
    exact congrArg Order.RoseTree.children (eq_of_mem_subtrees_of_label_eq hnd
      (List.mem_of_find?_eq_some hfind) hs (beq_iff_eq.mp hbeq))

/-- First characterizing property of `f` (`T_{(0, j+1)} = f(T)_{(1, j)}`): the `j`-th child of `1`
in `flipRootSubtrees t` equals the `(j + 1)`-th child of `0` in `t`. -/
theorem childrenOf_flipRootSubtrees_one {n : ℕ}
    {t : Order.RoseTree (Fin (n + 1))} (ht : IsLabeledPlaneTree n t) (j : ℕ) :
    (childrenOf (flipRootSubtrees t) 1)[j]? = (childrenOf t 0)[j + 1]? := by
  obtain ⟨kids, sibs, rfl⟩ := exists_node_zero_one_of_isLabeled ht
  have h0 := childrenOf_eq_of_mem_subtrees ht.nodup_preorder
    (mem_subtrees_self (.node 0 (.node 1 kids :: sibs)))
  have h1 := childrenOf_eq_of_mem_subtrees ht.flipRootSubtrees.nodup_preorder
    (flipRootSubtrees_node_cons 0 1 kids sibs ▸
      mem_subtrees_node_of_mem List.mem_cons_self (mem_subtrees_self _))
  simp only [Order.RoseTree.label_node, Order.RoseTree.children_node] at h0 h1; rw [h1, h0]; rfl

/-- Second characterizing property of `f` (`T_{(1, j)} = f(T)_{(0, j+1)}`): the `(j + 1)`-th child
of `0` in `flipRootSubtrees t` equals the `j`-th child of `1` in `t`. -/
theorem childrenOf_flipRootSubtrees_zero {n : ℕ}
    {t : Order.RoseTree (Fin (n + 1))} (ht : IsLabeledPlaneTree n t) (j : ℕ) :
    (childrenOf (flipRootSubtrees t) 0)[j + 1]? = (childrenOf t 1)[j]? := by
  simpa [flipRootSubtrees_flipRootSubtrees] using
    (childrenOf_flipRootSubtrees_one ht.flipRootSubtrees j).symm

/-- Third characterizing property of `f` (`T_{(u, j)} = f(T)_{(u, j)}` for `u ∉ {0, 1}`): all
other vertices retain identical immediate children in `flipRootSubtrees t`. -/
theorem childrenOf_flipRootSubtrees_of_ne {n : ℕ}
    {t : Order.RoseTree (Fin (n + 1))} (ht : IsLabeledPlaneTree n t)
    {u : Fin (n + 1)} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    childrenOf (flipRootSubtrees t) u = childrenOf t u := by
  obtain ⟨kids, sibs, rfl⟩ := exists_node_zero_one_of_isLabeled ht
  have hfl := ht.flipRootSubtrees; have hnd := ht.nodup_preorder
  have hu_mem := mem_preorder_of_size_of_nodup ht.size_eq hnd u
  simp only [PaperLib.Order.RoseTree.preorder_node, List.flatMap_cons, List.mem_cons,
    List.mem_append, List.mem_flatMap] at hu_mem
  rcases hu_mem with rfl | (rfl | ⟨d, hd, hud⟩) | ⟨d, hd, hud⟩ <;>
    [exact absurd rfl hu0; exact absurd rfl hu1; skip; skip] <;>
    (rw [← map_label_subtrees d] at hud; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hud)
  · rw [childrenOf_eq_of_mem_subtrees hfl.nodup_preorder
        (flipRootSubtrees_node_cons 0 1 kids sibs ▸
          mem_subtrees_node_of_mem (List.mem_cons_of_mem _ hd) hs),
      childrenOf_eq_of_mem_subtrees hnd
        (mem_subtrees_node_of_mem List.mem_cons_self (mem_subtrees_node_of_mem hd hs))]
  · rw [childrenOf_eq_of_mem_subtrees hfl.nodup_preorder
        (flipRootSubtrees_node_cons 0 1 kids sibs ▸
          mem_subtrees_node_of_mem List.mem_cons_self (mem_subtrees_node_of_mem hd hs)),
      childrenOf_eq_of_mem_subtrees hnd (mem_subtrees_node_of_mem (List.mem_cons_of_mem _ hd) hs)]

private theorem isLabeledPlaneTreeWithTwo_node_cons_iff {n : ℕ} (h21 : (2 : Fin (n + 1)) ≠ 1)
    {kids sibs : List (Order.RoseTree (Fin (n + 1)))}
    (ht : IsLabeledPlaneTree n (.node 0 (.node 1 kids :: sibs))) :
    IsLabeledPlaneTreeWithTwo n (.node 0 (.node 1 kids :: sibs)) ↔
      2 ∈ kids.flatMap PaperLib.Order.RoseTree.preorder := by
  rw [isLabeledPlaneTreeWithTwo_iff]
  refine ⟨fun ⟨_, _, _, hcs', h2c'⟩ ↦ ?_, fun h2k ↦ ⟨ht, .node 1 kids, sibs, rfl,
    PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inr (by simpa using h2k))⟩⟩
  simp only [Order.RoseTree.children_node, List.cons.injEq] at hcs'
  rw [← hcs'.1, PaperLib.Order.RoseTree.preorder_node, List.mem_cons] at h2c'
  exact h2c'.resolve_left h21

/-- For `2 ≤ n` and `t ∈ L_n`, `f(t) ∈ L'_n ↔ t ∉ L'_n`. -/
theorem isLabeledPlaneTreeWithTwo_flipRootSubtrees_iff {n : ℕ} (hn : 2 ≤ n)
    {t : Order.RoseTree (Fin (n + 1))} (ht : IsLabeledPlaneTree n t) :
    IsLabeledPlaneTreeWithTwo n (flipRootSubtrees t) ↔ ¬ IsLabeledPlaneTreeWithTwo n t := by
  have h20 : (2 : Fin (n + 1)) ≠ 0 :=
    Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 2 < n + 1)])
  have h21 : (2 : Fin (n + 1)) ≠ 1 := Fin.ne_of_val_ne
    (by simp [Nat.mod_eq_of_lt (by omega : 2 < n + 1), Nat.mod_eq_of_lt (by omega : 1 < n + 1)])
  obtain ⟨kids, sibs, rfl⟩ := exists_node_zero_one_of_isLabeled ht
  have hmem := mem_preorder_of_size_of_nodup ht.size_eq ht.nodup_preorder 2
  have hnd' := ht.nodup_preorder
  rw [PaperLib.Order.RoseTree.preorder_node, List.flatMap_cons,
    PaperLib.Order.RoseTree.preorder_node, List.cons_append] at hmem hnd'
  have hdisj := List.disjoint_iff_ne.mpr
    (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).2).2.2
  rw [List.mem_cons, List.mem_cons, List.mem_append] at hmem
  rw [flipRootSubtrees_node_cons, isLabeledPlaneTreeWithTwo_node_cons_iff h21 (by
      simpa [flipRootSubtrees_node_cons] using ht.flipRootSubtrees),
    isLabeledPlaneTreeWithTwo_node_cons_iff h21 ht]
  exact ⟨fun h2s h2k ↦ hdisj h2k h2s,
    fun hn2k ↦ ((hmem.resolve_left h20).resolve_left h21).resolve_left hn2k⟩

/-- Bijection between `L'_n` and its complement `L_n \ L'_n` induced by `f` for `2 ≤ n`. -/
def equivLabeledPlaneTreeWithTwoCompl {n : ℕ} (hn : 2 ≤ n) :
    LabeledPlaneTreeWithTwo n ≃
      { t : LabeledPlaneTree n // ¬ IsLabeledPlaneTreeWithTwo n t.1 } where
  toFun t := ⟨⟨flipRootSubtrees t.1, t.2.isLabeledPlaneTree.flipRootSubtrees⟩,
    fun h ↦ ((isLabeledPlaneTreeWithTwo_flipRootSubtrees_iff hn t.2.isLabeledPlaneTree).mp h) t.2⟩
  invFun t := ⟨flipRootSubtrees t.1.1,
    (isLabeledPlaneTreeWithTwo_flipRootSubtrees_iff hn t.1.2).mpr t.2⟩
  left_inv t := Subtype.ext (flipRootSubtrees_flipRootSubtrees t.1)
  right_inv t := Subtype.ext (Subtype.ext (flipRootSubtrees_flipRootSubtrees t.1.1))

/-- `2 * |L'_n| = (n - 1)! * C_n` for `2 ≤ n`. -/
theorem two_mul_card_labeledPlaneTreeWithTwo {n : ℕ} (hn : 2 ≤ n) :
    2 * Fintype.card (LabeledPlaneTreeWithTwo n) = (n - 1).factorial * catalan n := by
  classical
  have hsum := Fintype.card_congr (Equiv.sumCompl (fun t : LabeledPlaneTree n ↦
    IsLabeledPlaneTreeWithTwo n t.1))
  rwa [Fintype.card_sum, ← Fintype.card_congr (⟨fun t ↦ ⟨⟨t.1, t.2.isLabeledPlaneTree⟩, t.2⟩,
      fun t ↦ ⟨t.1.1, t.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ : LabeledPlaneTreeWithTwo n ≃ _),
    ← Fintype.card_congr (equivLabeledPlaneTreeWithTwoCompl hn), ← two_mul,
    card_labeledPlaneTree (by omega)] at hsum

end InvolutionF

/-! ### Section 3: Map `g : L'_n → Digraph (Fin n)` and Rule-(2) Erratum -/

section MapG

/-- Cyclic consecutive pairs `[(v₀, v₁), (v₁, v₂), ..., (v_{k-1}, v₀)]` of a list `L`, returning
`[]` when `L = []`. -/
def cycleEdges {α : Type*} : List α → List (α × α)
  | [] => []
  | a :: rest => (a :: rest).zip (rest ++ [a])

/-- Characterization of membership in `cycleEdges L`. -/
theorem mem_cycleEdges_iff {α : Type*} {L : List α} {a b : α} :
    (a, b) ∈ cycleEdges L ↔
      ∃ (i : ℕ) (hi : i < L.length),
        a = L[i] ∧ b = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
  cases L with
  | nil => simp [cycleEdges]
  | cons x xs =>
    have hsnd : ∀ (i : ℕ) (hi : i < xs.length + 1), (xs ++ [x])[i]'(by simp; omega) =
        (x :: xs)[(i + 1) % (xs.length + 1)]'(Nat.mod_lt _ (by omega)) := fun i hi ↦ by
      by_cases hl : i + 1 < xs.length + 1
      · rw [List.getElem_append_left (by omega)]
        simp only [Nat.mod_eq_of_lt hl, List.getElem_cons_succ]
      · simp [show i = xs.length by omega]
    rw [cycleEdges, List.mem_iff_getElem]
    have hlen : ((x :: xs).zip (xs ++ [x])).length = xs.length + 1 := by simp
    refine ⟨fun ⟨i, hi, hEq⟩ ↦ ?_, fun ⟨i, hi, ha, hb⟩ ↦ ⟨i, hlen.symm ▸ hi, ?_⟩⟩
    · rw [hlen] at hi; rw [List.getElem_zip] at hEq
      exact ⟨i, hi, congrArg Prod.fst hEq.symm, (congrArg Prod.snd hEq.symm).trans (hsnd i hi)⟩
    · rw [List.getElem_zip]; exact Prod.ext ha.symm ((hsnd i hi).trans hb.symm)

/-- Cyclic vertex sequence contributed at node `x` with child list `cs`, where `literal = true`
allows a 1-element cycle `[cs[0].label]` when `x = 0` (`cs.length = 1`). -/
def localCycleVertices {n : ℕ} (literal : Bool) (x : Fin (n + 1))
    (cs : List (Order.RoseTree (Fin (n + 1)))) : List (Fin (n + 1)) :=
  if x = 0 then
    if (if literal then 1 else 2) ≤ cs.length then cs.map Order.RoseTree.label else []
  else if 1 ≤ cs.length then x :: cs.map Order.RoseTree.label else []

/-- Definitional unfolding of `localCycleVertices`. -/
theorem localCycleVertices_def {n : ℕ} (literal : Bool) (x : Fin (n + 1))
    (cs : List (Order.RoseTree (Fin (n + 1)))) :
    localCycleVertices literal x cs =
      if x = 0 then
        if (if literal then 1 else 2) ≤ cs.length then cs.map Order.RoseTree.label else []
      else if 1 ≤ cs.length then x :: cs.map Order.RoseTree.label else [] := by rfl

/-- Directed arcs contributed by node `x` with child list `cs`. -/
def localCycleArcs {n : ℕ} (literal : Bool) (x : Fin (n + 1))
    (cs : List (Order.RoseTree (Fin (n + 1)))) : List (Fin (n + 1) × Fin (n + 1)) :=
  cycleEdges (localCycleVertices literal x cs)

/-- Definitional unfolding of `localCycleArcs`. -/
theorem localCycleArcs_def {n : ℕ} (literal : Bool) (x : Fin (n + 1))
    (cs : List (Order.RoseTree (Fin (n + 1)))) :
    localCycleArcs literal x cs = cycleEdges (localCycleVertices literal x cs) := by rfl

private theorem mem_localCycleArcs_zero_iff {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    {cs : List (Order.RoseTree (Fin (n + 1)))} {a b : Fin (n + 1)} :
    (a, b) ∈ cycleEdges (if m ≤ cs.length then cs.map Order.RoseTree.label else []) ↔
      (∃ (i : ℕ) (hi : i + 1 < cs.length), a = cs[i].label ∧ b = cs[i + 1].label) ∨
      (∃ _ : m ≤ cs.length,
        a = (cs[cs.length - 1]'(by omega)).label ∧ b = (cs[0]'(by omega)).label) := by
  by_cases hlen : m ≤ cs.length
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlen h), mem_cycleEdges_iff]
    simp only [List.length_map, List.getElem_map]
    refine ⟨fun ⟨i, hi, ha, hb⟩ ↦ ?_, ?_⟩
    · by_cases hl : i + 1 < cs.length
      · exact .inl ⟨i, hl, ha, by simpa [Nat.mod_eq_of_lt hl] using hb⟩
      · have hm : (i + 1) % cs.length = 0 := by rw [show i + 1 = cs.length by omega, Nat.mod_self]
        exact .inr ⟨hlen, ha.trans (by simp [show i = cs.length - 1 by omega]),
          by simpa [hm] using hb⟩
    · rintro (⟨i, hi, ha, hb⟩ | ⟨_, ha, hb⟩)
      · exact ⟨i, by omega, ha, by simpa [Nat.mod_eq_of_lt hi] using hb⟩
      · exact ⟨cs.length - 1, by omega, ha, by
          simpa [(show (cs.length - 1 + 1) % cs.length = 0 by
            rw [show cs.length - 1 + 1 = cs.length by omega, Nat.mod_self])] using hb⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlen), cycleEdges, List.mem_nil_iff, false_iff,
      not_or]
    exact ⟨fun ⟨i, hi, _⟩ ↦ by omega, fun ⟨h, _⟩ ↦ hlen h⟩

/-- Characterization of membership in `localCycleArcs literal x cs` matching Rules (1)–(3). -/
theorem mem_localCycleArcs_iff {n : ℕ} {literal : Bool} {x : Fin (n + 1)}
    {cs : List (Order.RoseTree (Fin (n + 1)))} {a b : Fin (n + 1)} :
    (a, b) ∈ localCycleArcs literal x cs ↔
      (∃ (i : ℕ) (hi : i + 1 < cs.length), a = cs[i].label ∧ b = cs[i + 1].label) ∨
      (x = 0 ∧ ∃ hlen : (if literal then 1 else 2) ≤ cs.length,
        a = (cs[cs.length - 1]'(by cases literal <;> simp at hlen <;> omega)).label ∧
        b = (cs[0]'(by cases literal <;> simp at hlen <;> omega)).label) ∨
      (x ≠ 0 ∧ ∃ hlen : 1 ≤ cs.length,
        ((a = cs[cs.length - 1].label ∧ b = x) ∨ (a = x ∧ b = cs[0].label))) := by
  rw [localCycleArcs_def, localCycleVertices_def]
  by_cases hx : x = 0
  · subst hx; simp only [ite_true, false_and, ne_eq, not_true_eq_false, or_false]
    cases literal <;> simpa using mem_localCycleArcs_zero_iff (n := n) (by omega) (by omega)
  · simp only [hx, ite_false, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    by_cases hlen : 1 ≤ cs.length
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlen h), mem_cycleEdges_iff]
      simp only [List.length_cons, List.length_map]
      have h0 : (0 + 1) % (cs.length + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      have hl : (cs.length + 1) % (cs.length + 1) = 0 := Nat.mod_self _
      refine ⟨?_, ?_⟩
      · rintro ⟨_ | k, hi, ha, hb⟩
        · exact .inr ⟨hlen, .inr ⟨ha, by simpa [h0] using hb⟩⟩
        · have ha' : a = cs[k].label := by simpa using ha
          by_cases hk : k + 1 < cs.length
          · exact .inl ⟨k, hk, ha',
              by simpa [Nat.mod_eq_of_lt (by omega : k + 1 + 1 < cs.length + 1)] using hb⟩
          · exact .inr ⟨hlen, .inl ⟨ha'.trans (by simp [show k = cs.length - 1 by omega]), by
              simpa [(show (k + 1 + 1) % (cs.length + 1) = 0 by
                rw [show k + 1 + 1 = cs.length + 1 by omega, Nat.mod_self])] using hb⟩⟩
      · rintro (⟨i, hi, ha, hb⟩ | ⟨_, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩)
        · exact ⟨i + 1, by omega, by simpa using ha,
            by simpa [Nat.mod_eq_of_lt (by omega : i + 1 + 1 < cs.length + 1)] using hb⟩
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : cs.length ≠ 0)
          exact ⟨cs.length, by omega, by simpa [hk] using ha, by simpa [hl] using hb⟩
        · exact ⟨0, by omega, by simpa using ha, by simpa [h0] using hb⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlen), cycleEdges, List.mem_nil_iff, false_iff,
        not_or]
      exact ⟨fun ⟨i, hi, _⟩ ↦ hlen (by omega), fun ⟨h, _⟩ ↦ hlen h⟩

/-- Complete list of arcs contributed across all subtrees of `t`. -/
def nodeCycleArcs {n : ℕ} (literal : Bool) :
    Order.RoseTree (Fin (n + 1)) → List (Fin (n + 1) × Fin (n + 1))
  | .node x cs => localCycleArcs literal x cs ++ cs.flatMap (nodeCycleArcs literal)
termination_by t => t.size
decreasing_by exact Order.RoseTree.size_lt_node_of_mem x ‹_›

/-- Constructor unfolding of `nodeCycleArcs`. -/
@[simp, grind =]
theorem nodeCycleArcs_node {n : ℕ} (literal : Bool) (x : Fin (n + 1))
    (cs : List (Order.RoseTree (Fin (n + 1)))) :
    nodeCycleArcs literal (.node x cs) =
      localCycleArcs literal x cs ++ cs.flatMap (nodeCycleArcs literal) := by rw [nodeCycleArcs]

/-- `nodeCycleArcs literal t` is the `flatMap` of `localCycleArcs` over `subtrees t`. -/
theorem nodeCycleArcs_eq_flatMap_subtrees {n : ℕ} (literal : Bool)
    (t : Order.RoseTree (Fin (n + 1))) :
    nodeCycleArcs literal t =
      (subtrees t).flatMap (fun s ↦ localCycleArcs literal s.label s.children) := by
  induction t using Order.RoseTree.induction_on with
  | node x cs ih =>
    simp only [nodeCycleArcs_node, subtrees_node, List.flatMap_cons, Order.RoseTree.label_node,
      Order.RoseTree.children_node, List.flatMap_assoc]
    exact congrArg (_ ++ ·) (List.flatMap_congr fun c hc ↦ ih c hc)

/-- Membership in `nodeCycleArcs literal t` in terms of `subtrees t`. -/
theorem mem_nodeCycleArcs_iff {n : ℕ} {literal : Bool} {t : Order.RoseTree (Fin (n + 1))}
    {a b : Fin (n + 1)} :
    (a, b) ∈ nodeCycleArcs literal t ↔
      ∃ s ∈ subtrees t, (a, b) ∈ localCycleArcs literal s.label s.children := by
  rw [nodeCycleArcs_eq_flatMap_subtrees, List.mem_flatMap]

/-- The map `g : L'_n → Digraph (Fin n)` (with intended Rule-(2) condition `2 ≤ cs.length` at root
`0`), identifying vertex `i : Fin n` with label `i.succ : Fin (n + 1)`. -/
def treeToDigraph {n : ℕ} (t : Order.RoseTree (Fin (n + 1))) : Digraph (Fin n) where
  Adj u w := (u.succ, w.succ) ∈ nodeCycleArcs false t

/-- Definitional unfolding of `treeToDigraph`. -/
theorem treeToDigraph_def {n : ℕ} (t : Order.RoseTree (Fin (n + 1))) :
    treeToDigraph t = ⟨fun u w ↦ (u.succ, w.succ) ∈ nodeCycleArcs false t⟩ := by rfl

/-- Adjacency characterization of `treeToDigraph t`. -/
@[simp, grind =]
theorem treeToDigraph_adj {n : ℕ} (t : Order.RoseTree (Fin (n + 1))) (u w : Fin n) :
    (treeToDigraph t).Adj u w ↔ (u.succ, w.succ) ∈ nodeCycleArcs false t := by rfl

/-- Literal-wording variant of `g` where Rule (2) also triggers when root `0` has `1` child. -/
def treeToDigraphLiteral {n : ℕ} (t : Order.RoseTree (Fin (n + 1))) : Digraph (Fin n) where
  Adj u w := (u.succ, w.succ) ∈ nodeCycleArcs true t

/-- Definitional unfolding of `treeToDigraphLiteral`. -/
theorem treeToDigraphLiteral_def {n : ℕ} (t : Order.RoseTree (Fin (n + 1))) :
    treeToDigraphLiteral t = ⟨fun u w ↦ (u.succ, w.succ) ∈ nodeCycleArcs true t⟩ := by rfl

/-- Adjacency characterization of `treeToDigraphLiteral t`. -/
@[simp, grind =]
theorem treeToDigraphLiteral_adj {n : ℕ} (t : Order.RoseTree (Fin (n + 1))) (u w : Fin n) :
    (treeToDigraphLiteral t).Adj u w ↔ (u.succ, w.succ) ∈ nodeCycleArcs true t := by rfl

/-- Applying `f` (`flipRootSubtrees`) preserves `treeToDigraph` whenever `t ∈ L_n`. -/
theorem treeToDigraph_flipRootSubtrees {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (ht : IsLabeledPlaneTree n t) : treeToDigraph (flipRootSubtrees t) = treeToDigraph t := by
  obtain ⟨kids, sibs, rfl⟩ := exists_node_zero_one_of_isLabeled ht
  have hsz := ht.size_eq
  simp only [Order.RoseTree.size_node, List.map_cons, List.sum_cons] at hsz
  have hne : (1 : Fin (n + 1)) ≠ 0 := (zero_ne_one_fin (by omega)).symm
  ext u w
  simp only [treeToDigraph_adj, flipRootSubtrees_node_cons, nodeCycleArcs_node,
    List.flatMap_cons, List.mem_append, localCycleArcs, localCycleVertices, ite_true, hne,
    ite_false]
  cases kids <;> cases sibs <;> tauto

/-- The unique tree `0 - 1 - 2` in `L'_2`. -/
def twoVertexChain : LabeledPlaneTreeWithTwo 2 :=
  ⟨.node 0 [.node 1 [.node 2 []]], by
    rw [isLabeledPlaneTreeWithTwo_iff]
    refine ⟨⟨by simp [Order.RoseTree.size_node], ?_, rfl, .node 1 [.node 2 []], [], rfl, rfl⟩,
      .node 1 [.node 2 []], [], rfl, ?_⟩ <;>
    · simp only [PaperLib.Order.RoseTree.preorder_node, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      decide⟩

/-- Disproof of the literal Rule-(2) wording (`main.tex:317`): for `twoVertexChain ∈ L'_2`,
`treeToDigraphLiteral` contains the self-loop `(0, 0)` (label `1 → 1`) and is not loopless. -/
theorem not_isLoopless_treeToDigraphLiteral_twoVertexChain :
    ¬ (treeToDigraphLiteral twoVertexChain.1).IsLoopless := fun hloop ↦ hloop 0 <| by
  rw [treeToDigraphLiteral_adj, twoVertexChain, nodeCycleArcs_node]
  exact List.mem_append_left _ (mem_localCycleArcs_iff.mpr (.inr (.inl ⟨rfl, by simp, rfl, rfl⟩)))

end MapG

/-! ### Section 4: Structural Properties of `treeToDigraph t` -/

section TreeDigraphStructure

/-- A subtree `s` of `t` is active if it generates a non-trivial cycle in `treeToDigraph t`:
either `s` is the root (`s.label = 0`) with at least `2` children, or `s.label ≠ 0` with at
least `1` child. -/
def IsActiveSubtree {n : ℕ} (t s : Order.RoseTree (Fin (n + 1))) : Prop :=
  s ∈ subtrees t ∧
    ((s.label = 0 ∧ 2 ≤ s.children.length) ∨ (s.label ≠ 0 ∧ 1 ≤ s.children.length))

/-- Definitional unfolding of `IsActiveSubtree`. -/
theorem isActiveSubtree_def {n : ℕ} (t s : Order.RoseTree (Fin (n + 1))) :
    IsActiveSubtree t s = (s ∈ subtrees t ∧
      ((s.label = 0 ∧ 2 ≤ s.children.length) ∨ (s.label ≠ 0 ∧ 1 ≤ s.children.length))) := by
  rfl

/-- Characterization of `IsActiveSubtree`. -/
@[simp, grind =]
theorem isActiveSubtree_iff {n : ℕ} {t s : Order.RoseTree (Fin (n + 1))} :
    IsActiveSubtree t s ↔ s ∈ subtrees t ∧
      ((s.label = 0 ∧ 2 ≤ s.children.length) ∨ (s.label ≠ 0 ∧ 1 ≤ s.children.length)) := by rfl

/-- Explicit vertex list of the directed cycle in `Fin n` associated to subtree `s`. -/
def subtreeCycle {n : ℕ} (s : Order.RoseTree (Fin (n + 1))) : List (Fin n) :=
  (localCycleVertices false s.label s.children).filterMap fun x ↦
    if hx : x = 0 then none else some (x.pred hx)

/-- Definitional unfolding of `subtreeCycle`. -/
theorem subtreeCycle_def {n : ℕ} (s : Order.RoseTree (Fin (n + 1))) :
    subtreeCycle s = (localCycleVertices false s.label s.children).filterMap fun x ↦
      if hx : x = 0 then none else some (x.pred hx) := by rfl

/-- Simplification of `localCycleVertices false 0 cs`. -/
@[simp]
theorem localCycleVertices_false_zero {n : ℕ} (cs : List (Order.RoseTree (Fin (n + 1)))) :
    localCycleVertices false 0 cs =
      if 2 ≤ cs.length then cs.map Order.RoseTree.label else [] := by
  simp [localCycleVertices]

/-- Simplification of `localCycleVertices false x cs` for `x ≠ 0`. -/
@[simp]
theorem localCycleVertices_false_of_ne {n : ℕ} {x : Fin (n + 1)} (hx : x ≠ 0)
    (cs : List (Order.RoseTree (Fin (n + 1)))) :
    localCycleVertices false x cs =
      if 1 ≤ cs.length then x :: cs.map Order.RoseTree.label else [] := by
  simp [localCycleVertices, hx]

/-- Characterization of membership in `localCycleVertices false x cs`. -/
theorem mem_localCycleVertices_false_iff {n : ℕ} {x : Fin (n + 1)}
    {cs : List (Order.RoseTree (Fin (n + 1)))} {z : Fin (n + 1)} :
    z ∈ localCycleVertices false x cs ↔
      (x = 0 ∧ 2 ≤ cs.length ∧ ∃ c ∈ cs, z = c.label) ∨
      (x ≠ 0 ∧ 1 ≤ cs.length ∧ (z = x ∨ ∃ c ∈ cs, z = c.label)) := by
  by_cases hx : x = 0
  · subst hx; rw [localCycleVertices_false_zero]
    by_cases hlen : 2 ≤ cs.length <;> simp [hlen, eq_comm]
  · rw [localCycleVertices_false_of_ne hx]
    by_cases hlen : 1 ≤ cs.length <;> simp [hx, hlen, eq_comm]

/-- Every subtree `s ∈ subtrees t` has duplicate-free preorder traversal when
`(PaperLib.Order.RoseTree.preorder t).Nodup`. -/
theorem nodup_preorder_of_mem_subtrees {α : Type*} {t s : Order.RoseTree α}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hs : s ∈ subtrees t) :
    (PaperLib.Order.RoseTree.preorder s).Nodup := by
  induction t using Order.RoseTree.induction_on with
  | node _ cs ih =>
    rcases List.mem_cons.mp (subtrees_node _ cs ▸ hs) with rfl | hm
    · exact hnd
    · obtain ⟨c, hc, hsc⟩ := List.mem_flatMap.mp hm
      rw [PaperLib.Order.RoseTree.preorder_node, List.nodup_cons, List.nodup_flatMap] at hnd
      exact ih c hc (hnd.2.1 c hc) hsc

/-- Every vertex in `localCycleVertices false s.label s.children` belongs to
`PaperLib.Order.RoseTree.preorder s`. -/
theorem mem_preorder_of_mem_localCycleVertices {n : ℕ}
    {s : Order.RoseTree (Fin (n + 1))} {x : Fin (n + 1)}
    (hx : x ∈ localCycleVertices false s.label s.children) :
    x ∈ PaperLib.Order.RoseTree.preorder s := by
  rw [mem_localCycleVertices_false_iff] at hx; rw [PaperLib.Order.RoseTree.mem_preorder_iff]
  rcases hx with ⟨_, _, c, hc, rfl⟩ | ⟨_, _, rfl | ⟨c, hc, rfl⟩⟩ <;>
    [exact .inr ⟨c, hc, PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl)⟩; exact .inl rfl;
     exact .inr ⟨c, hc, PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl)⟩]

/-- Under `(PaperLib.Order.RoseTree.preorder s).Nodup`, `s.label` and all immediate children's
labels are pairwise distinct. -/
theorem nodup_children_map_label {α : Type*} {s : Order.RoseTree α}
    (hnd : (PaperLib.Order.RoseTree.preorder s).Nodup) :
    (s.label :: s.children.map Order.RoseTree.label).Nodup := by
  rw [PaperLib.Order.RoseTree.preorder_def, List.nodup_cons] at hnd
  refine List.nodup_cons.mpr ⟨fun hm ↦ let ⟨c, hc, hcl⟩ := List.mem_map.mp hm; hnd.1
    (List.mem_flatMap.mpr
      ⟨c, hc, hcl ▸ PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl)⟩), ?_⟩
  have h : ∀ {cs : List (Order.RoseTree α)},
      (cs.flatMap PaperLib.Order.RoseTree.preorder).Nodup →
      (cs.map Order.RoseTree.label).Nodup := by
    intro cs; induction cs with
    | nil => simp
    | cons c cs ih =>
      rw [List.flatMap_cons, List.nodup_append, List.map_cons, List.nodup_cons]
      exact fun ⟨_, hcs, hdisj⟩ ↦ ⟨fun hm ↦ let ⟨d, hd, hdl⟩ := List.mem_map.mp hm; hdisj c.label
        (PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl)) c.label
        (List.mem_flatMap.mpr
          ⟨d, hd, hdl ▸ PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl)⟩) rfl,
        ih hcs⟩
  exact h hnd.2

private theorem nodup_localCycleVertices {n : ℕ} {s : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder s).Nodup) :
    (localCycleVertices false s.label s.children).Nodup := by
  have hbase := nodup_children_map_label hnd
  by_cases h0 : s.label = 0
  · rw [h0, localCycleVertices_false_zero]
    split_ifs <;> [exact (List.nodup_cons.mp hbase).2; simp]
  · rw [localCycleVertices_false_of_ne h0]; split_ifs <;> [exact hbase; simp]

/-- Any proper subtree `s ∈ subtrees t` (`s ≠ t`) of a tree with root `0` avoids label `0`. -/
theorem zero_notMem_preorder_of_mem_subtrees_ne {n : ℕ}
    {t s : Order.RoseTree (Fin (n + 1))} (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup)
    (hroot : t.label = 0) (hs : s ∈ subtrees t) (hne : s ≠ t) :
    (0 : Fin (n + 1)) ∉ PaperLib.Order.RoseTree.preorder s := by
  obtain ⟨c, hc, hsc⟩ :=
    List.mem_flatMap.mp ((List.mem_cons.mp (subtrees_def t ▸ hs)).resolve_left hne)
  rw [PaperLib.Order.RoseTree.preorder_def, hroot, List.nodup_cons] at hnd
  exact fun h0 ↦ hnd.1 (List.mem_flatMap.mpr ⟨c, hc, preorder_subset_of_mem_subtrees hsc h0⟩)

private theorem zero_notMem_localCycleVertices {n : ℕ} {t s : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0)
    (hs : s ∈ subtrees t) :
    (0 : Fin (n + 1)) ∉ localCycleVertices false s.label s.children := by
  by_cases hne : s = t
  · subst hne; rw [hroot, localCycleVertices_false_zero]; split_ifs
    · exact (List.nodup_cons.mp (hroot ▸ nodup_children_map_label hnd)).1
    · simp
  · exact fun h ↦ zero_notMem_preorder_of_mem_subtrees_ne hnd hroot hs hne
      (mem_preorder_of_mem_localCycleVertices h)

/-- Every active subtree contributes at least `2` vertices to `localCycleVertices false`. -/
theorem two_le_length_localCycleVertices_of_active {n : ℕ}
    {t s : Order.RoseTree (Fin (n + 1))} (hs : IsActiveSubtree t s) :
    2 ≤ (localCycleVertices false s.label s.children).length := by
  rcases hs.2 with ⟨h0, hlen⟩ | ⟨h0, hlen⟩
  · simp [h0, hlen]
  · rw [localCycleVertices_false_of_ne h0, ite_eq_left_iff.mpr (fun h ↦ absurd hlen h)]
    simp; omega

private theorem active_of_mem_localCycleArcs {n : ℕ} {t s : Order.RoseTree (Fin (n + 1))}
    (hs : s ∈ subtrees t) {a b : Fin (n + 1)}
    (hab : (a, b) ∈ localCycleArcs false s.label s.children) : IsActiveSubtree t s := by
  refine ⟨hs, ?_⟩
  by_cases h0 : s.label = 0
  · rw [localCycleArcs, h0, localCycleVertices_false_zero] at hab
    by_cases hlen : 2 ≤ s.children.length
    · exact .inl ⟨h0, hlen⟩
    · simp [hlen, cycleEdges] at hab
  · rw [localCycleArcs, localCycleVertices_false_of_ne h0] at hab
    by_cases hlen : 1 ≤ s.children.length
    · exact .inr ⟨h0, hlen⟩
    · simp [hlen, cycleEdges] at hab

private theorem ne_of_mem_cycleEdges {α : Type*} {L : List α} (hnd : L.Nodup)
    (hlen : 2 ≤ L.length) {a b : α} (hab : (a, b) ∈ cycleEdges L) : a ≠ b := by
  obtain ⟨i, hi, rfl, rfl⟩ := mem_cycleEdges_iff.mp hab; intro hEq
  have hmod := Fin.mk.inj <| (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨i, hi⟩) (a₂ := ⟨(i + 1) % L.length, Nat.mod_lt _ (by omega)⟩) hEq
  by_cases hlast : i + 1 < L.length
  · rw [Nat.mod_eq_of_lt hlast] at hmod; omega
  · rw [show (i + 1) % L.length = 0 by rw [show i + 1 = L.length by omega, Nat.mod_self]] at hmod
    omega

/-- Distinct immediate children of `t` have disjoint preorder label lists when
`(PaperLib.Order.RoseTree.preorder t).Nodup`. -/
theorem disjoint_preorder_of_mem_children {α : Type*} {t : Order.RoseTree α}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) {c₁ c₂ : Order.RoseTree α}
    (hc₁ : c₁ ∈ t.children) (hc₂ : c₂ ∈ t.children) (hcne : c₁ ≠ c₂) :
    List.Disjoint (PaperLib.Order.RoseTree.preorder c₁) (PaperLib.Order.RoseTree.preorder c₂) := by
  rw [PaperLib.Order.RoseTree.preorder_def, List.nodup_cons] at hnd
  have h : ∀ cs : List (Order.RoseTree α),
      (cs.flatMap PaperLib.Order.RoseTree.preorder).Nodup →
      ∀ {c₁ c₂ : Order.RoseTree α}, c₁ ∈ cs → c₂ ∈ cs → c₁ ≠ c₂ →
        List.Disjoint (PaperLib.Order.RoseTree.preorder c₁)
          (PaperLib.Order.RoseTree.preorder c₂) := by
    intro cs; induction cs with
    | nil => intro _ _ _ hc; simp at hc
    | cons d ds ihd =>
      rw [List.flatMap_cons, List.nodup_append]; intro hflat c₁ c₂ hc₁ hc₂ hcne
      rcases List.mem_cons.mp hc₁ with rfl | h1 <;> rcases List.mem_cons.mp hc₂ with rfl | h2
      · exact absurd rfl hcne
      · exact fun z hz₁ hz₂ ↦ hflat.2.2 z hz₁ z (List.mem_flatMap.mpr ⟨c₂, h2, hz₂⟩) rfl
      · exact fun z hz₁ hz₂ ↦ hflat.2.2 z hz₂ z (List.mem_flatMap.mpr ⟨c₁, h1, hz₁⟩) rfl
      · exact ihd hflat.2.1 h1 h2 hcne
  exact h t.children hnd.2 hc₁ hc₂ hcne

/-- Any two subtrees `s₁, s₂ ∈ subtrees t` are either nested or have disjoint preorder labels. -/
theorem subtrees_trichotomy {α : Type*} {t s₁ s₂ : Order.RoseTree α}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hs₁ : s₁ ∈ subtrees t)
    (hs₂ : s₂ ∈ subtrees t) :
    s₁ ∈ subtrees s₂ ∨ s₂ ∈ subtrees s₁ ∨
      List.Disjoint (PaperLib.Order.RoseTree.preorder s₁)
        (PaperLib.Order.RoseTree.preorder s₂) := by
  induction t using Order.RoseTree.induction_on with
  | node x cs ih =>
    rcases List.mem_cons.mp (subtrees_node x cs ▸ hs₁) with rfl | hm₁ <;>
      rcases List.mem_cons.mp (subtrees_node x cs ▸ hs₂) with rfl | hm₂
    · exact .inl (mem_subtrees_self _)
    · exact .inr (.inl (subtrees_node x cs ▸ List.mem_cons_of_mem _ hm₂))
    · exact .inl (subtrees_node x cs ▸ List.mem_cons_of_mem _ hm₁)
    · obtain ⟨c₁, hc₁, hsc₁⟩ := List.mem_flatMap.mp hm₁
      obtain ⟨c₂, hc₂, hsc₂⟩ := List.mem_flatMap.mp hm₂
      by_cases hcc : c₁ = c₂
      · subst hcc; exact ih c₁ hc₁ (nodup_preorder_of_mem_subtrees hnd
          (mem_subtrees_node_of_mem hc₁ (mem_subtrees_self c₁))) hsc₁ hsc₂
      · exact .inr (.inr fun z hz₁ hz₂ ↦ disjoint_preorder_of_mem_children (t := .node x cs) hnd
          hc₁ hc₂ hcc (preorder_subset_of_mem_subtrees hsc₁ hz₁)
          (preorder_subset_of_mem_subtrees hsc₂ hz₂))

/-- Any vertex appearing in both `localCycleVertices false s.label s.children` and a proper
descendant subtree `q` equals the root label of the child of `s` containing `q`. -/
theorem mem_localCycle_of_desc {n : ℕ} {s q : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder s).Nodup) (hq : q ∈ subtrees s) (hqne : q ≠ s)
    {z : Fin (n + 1)} (hzs : z ∈ localCycleVertices false s.label s.children)
    (hzq : z ∈ PaperLib.Order.RoseTree.preorder q) :
    ∃ c ∈ s.children, q ∈ subtrees c ∧ z = c.label := by
  obtain ⟨c, hc, hqc⟩ :=
    List.mem_flatMap.mp ((List.mem_cons.mp (subtrees_def s ▸ hq)).resolve_left hqne)
  have hzc := preorder_subset_of_mem_subtrees hqc hzq
  have hchild : ∀ {d : Order.RoseTree (Fin (n + 1))},
      d ∈ s.children → d.label = z → ∃ c ∈ s.children, q ∈ subtrees c ∧ z = c.label :=
    fun {d} hd hdl ↦ if hdc : d = c then ⟨c, hc, hqc, (hdc ▸ hdl).symm⟩ else absurd
      (disjoint_preorder_of_mem_children hnd hd hc hdc
        (hdl ▸ PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl)) hzc) False.elim
  rcases mem_localCycleVertices_false_iff.mp hzs with
      ⟨_, _, d, hd, rfl⟩ | ⟨_, _, rfl | ⟨d, hd, rfl⟩⟩
  · exact hchild hd rfl
  · rw [PaperLib.Order.RoseTree.preorder_def, List.nodup_cons] at hnd
    exact absurd (List.mem_flatMap.mpr ⟨c, hc, hzc⟩) hnd.1
  · exact hchild hd rfl

/-- Two distinct subtrees `s₁ ≠ s₂` of `t` share at most one vertex in their local cycles. -/
theorem eq_of_mem_localCycleVertices_two {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) {s₁ s₂ : Order.RoseTree (Fin (n + 1))}
    (hs₁ : s₁ ∈ subtrees t) (hs₂ : s₂ ∈ subtrees t) (hne : s₁ ≠ s₂) {a b : Fin (n + 1)}
    (ha₁ : a ∈ localCycleVertices false s₁.label s₁.children)
    (hb₁ : b ∈ localCycleVertices false s₁.label s₁.children)
    (ha₂ : a ∈ localCycleVertices false s₂.label s₂.children)
    (hb₂ : b ∈ localCycleVertices false s₂.label s₂.children) : a = b := by
  have hnest : ∀ {p q : Order.RoseTree (Fin (n + 1))}, p ∈ subtrees t → q ∈ subtrees p → q ≠ p →
      a ∈ localCycleVertices false p.label p.children →
      b ∈ localCycleVertices false p.label p.children →
      a ∈ localCycleVertices false q.label q.children →
      b ∈ localCycleVertices false q.label q.children → a = b := by
    intro p q hp hqp hqpne hap hbp haq hbq; have hnd_p := nodup_preorder_of_mem_subtrees hnd hp
    obtain ⟨c₁, hc₁, hqc₁, rfl⟩ :=
      mem_localCycle_of_desc hnd_p hqp hqpne hap (mem_preorder_of_mem_localCycleVertices haq)
    obtain ⟨c₂, hc₂, hqc₂, rfl⟩ :=
      mem_localCycle_of_desc hnd_p hqp hqpne hbp (mem_preorder_of_mem_localCycleVertices hbq)
    have hqlbl : q.label ∈ PaperLib.Order.RoseTree.preorder q :=
      PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl)
    exact congrArg Order.RoseTree.label (by_contra fun hc₁₂ ↦ disjoint_preorder_of_mem_children
      hnd_p hc₁ hc₂ hc₁₂ (preorder_subset_of_mem_subtrees hqc₁ hqlbl)
      (preorder_subset_of_mem_subtrees hqc₂ hqlbl))
  rcases subtrees_trichotomy hnd hs₁ hs₂ with h12 | h21 | hdisj
  · exact hnest hs₂ h12 hne ha₂ hb₂ ha₁ hb₁
  · exact hnest hs₁ h21 (fun h ↦ hne h.symm) ha₁ hb₁ ha₂ hb₂
  · exact absurd (hdisj (mem_preorder_of_mem_localCycleVertices ha₁)
      (mem_preorder_of_mem_localCycleVertices ha₂)) False.elim

/-- If `(PaperLib.Order.RoseTree.preorder t).Nodup`, then `treeToDigraph t` is loopless. -/
theorem isLoopless_treeToDigraph {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) : (treeToDigraph t).IsLoopless :=
  fun _ huu ↦ by
  obtain ⟨s, hs, hloop⟩ := mem_nodeCycleArcs_iff.mp (treeToDigraph_adj t _ _ |>.mp huu)
  exact ne_of_mem_cycleEdges (nodup_localCycleVertices (nodup_preorder_of_mem_subtrees hnd hs))
    (two_le_length_localCycleVertices_of_active (active_of_mem_localCycleArcs hs hloop)) hloop rfl

private theorem filterMap_pred_map_succ {n : ℕ} {L : List (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∉ L) :
    (L.filterMap fun x ↦ if hx : x = 0 then none else some (x.pred hx)).map Fin.succ = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ List.mem_cons_self)
    simp [hx0, ih (fun h ↦ h0 (List.mem_cons_of_mem _ h))]

/-- Mapping `Fin.succ` over `subtreeCycle s` recovers
`localCycleVertices false s.label s.children`. -/
theorem map_succ_subtreeCycle {n : ℕ} {t s : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0)
    (hs : s ∈ subtrees t) :
    (subtreeCycle s).map Fin.succ = localCycleVertices false s.label s.children :=
  filterMap_pred_map_succ (zero_notMem_localCycleVertices hnd hroot hs)

/-- Membership in `subtreeCycle s` in terms of `localCycleVertices`. -/
theorem mem_subtreeCycle_iff {n : ℕ} {s : Order.RoseTree (Fin (n + 1))} {u : Fin n} :
    u ∈ subtreeCycle s ↔ u.succ ∈ localCycleVertices false s.label s.children := by
  rw [subtreeCycle_def, List.mem_filterMap]
  refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, fun hu ↦ ⟨u.succ, hu, by simp [Fin.succ_ne_zero]⟩⟩
  split_ifs at hEq; simp only [Option.some.injEq] at hEq; rw [← hEq, Fin.succ_pred]; exact hx

private theorem mem_cycleEdges_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {L : List α} {a b : α} : (f a, f b) ∈ cycleEdges (L.map f) ↔ (a, b) ∈ cycleEdges L := by
  simp only [mem_cycleEdges_iff, List.length_map]
  refine ⟨fun ⟨i, hi, ha, hb⟩ ↦ ?_, fun ⟨i, hi, ha, hb⟩ ↦ ⟨i, hi, ?_, ?_⟩⟩ <;>
    [rw [List.getElem_map] at ha hb; rw [List.getElem_map]; rw [List.getElem_map]] <;>
    [exact ⟨i, hi, hf ha, hf hb⟩; exact congrArg f ha; exact congrArg f hb]

/-- Under `(PaperLib.Order.RoseTree.preorder t).Nodup` and `t.label = 0`, edges of
`cycleEdges (subtreeCycle s)` match edges of `localCycleArcs false s.label s.children` under
`Fin.succ`. -/
theorem mem_cycleEdges_subtreeCycle_iff {n : ℕ} {t s : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0)
    (hs : s ∈ subtrees t) {u w : Fin n} :
    (u, w) ∈ cycleEdges (subtreeCycle s) ↔
      (u.succ, w.succ) ∈ localCycleArcs false s.label s.children := by
  rw [localCycleArcs, ← map_succ_subtreeCycle hnd hroot hs]
  exact (mem_cycleEdges_map_iff (Fin.succ_injective n)).symm

/-- `subtreeCycle s` has no duplicate vertices when `s ∈ subtrees t`. -/
theorem nodup_subtreeCycle {n : ℕ} {t s : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0)
    (hs : s ∈ subtrees t) :
    (subtreeCycle s).Nodup := by
  have hndL := nodup_localCycleVertices (nodup_preorder_of_mem_subtrees hnd hs)
  rw [← map_succ_subtreeCycle hnd hroot hs] at hndL; exact hndL.of_map Fin.succ

/-- An active subtree `s` produces a directed cycle `subtreeCycle s` of length at least `2`
in `treeToDigraph t`. -/
theorem isDirectedCycle_subtreeCycle {n : ℕ} {t s : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0)
    (hs : IsActiveSubtree t s) :
    (treeToDigraph t).IsDirectedCycle (subtreeCycle s) := by
  have hlen : 2 ≤ (subtreeCycle s).length := by
    rw [← List.length_map (f := Fin.succ), map_succ_subtreeCycle hnd hroot hs.1]
    exact two_le_length_localCycleVertices_of_active hs
  have hne : subtreeCycle s ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hadj : ∀ {u w : Fin n}, (u, w) ∈ cycleEdges (subtreeCycle s) → (treeToDigraph t).Adj u w :=
    fun huw ↦ (treeToDigraph_adj t _ _).mpr (mem_nodeCycleArcs_iff.mpr
      ⟨s, hs.1, (mem_cycleEdges_subtreeCycle_iff hnd hroot hs.1).mp huw⟩)
  refine ⟨hne, nodup_subtreeCycle hnd hroot hs.1, List.isChain_iff_getElem.mpr fun i hi ↦ hadj
    (mem_cycleEdges_iff.mpr ⟨i, by omega, rfl,
      by simp [Nat.mod_eq_of_lt (show i + 1 < (subtreeCycle s).length by omega)]⟩),
    hadj (mem_cycleEdges_iff.mpr ⟨(subtreeCycle s).length - 1, by omega,
      List.getLast_eq_getElem hne, by
      rw [List.head_eq_getElem_zero]
      simp [show ((subtreeCycle s).length - 1 + 1) % (subtreeCycle s).length = 0 by
        rw [show (subtreeCycle s).length - 1 + 1 = (subtreeCycle s).length by omega]
        exact Nat.mod_self _]⟩)⟩

/-- Both endpoints of an edge in `cycleEdges L` belong to `L`. -/
theorem mem_of_mem_cycleEdges {α : Type*} {L : List α} {a b : α}
    (hab : (a, b) ∈ cycleEdges L) : a ∈ L ∧ b ∈ L :=
  let ⟨_, hi, ha, hb⟩ := mem_cycleEdges_iff.mp hab
  ⟨ha ▸ List.getElem_mem hi, hb ▸ List.getElem_mem _⟩

/-- Every arc `(u, w)` of `treeToDigraph t` belongs to `cycleEdges (subtreeCycle s)` for a
unique active subtree `s` of `t`. -/
theorem existsUnique_subtreeCycle_adj {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) {u w : Fin n}
    (hadj : (treeToDigraph t).Adj u w) :
    ∃! s : Order.RoseTree (Fin (n + 1)),
      IsActiveSubtree t s ∧ (u, w) ∈ cycleEdges (subtreeCycle s) := by
  obtain ⟨s, hs, hlocal⟩ := mem_nodeCycleArcs_iff.mp ((treeToDigraph_adj t u w).mp hadj)
  have hact := active_of_mem_localCycleArcs hs hlocal
  have hcyc := (mem_cycleEdges_subtreeCycle_iff hnd hroot hs).mpr hlocal
  refine ⟨s, ⟨hact, hcyc⟩, fun s' ⟨hs', hcyc'⟩ ↦ by_contra fun hne ↦ ?_⟩
  exact ne_of_mem_cycleEdges (nodup_localCycleVertices (nodup_preorder_of_mem_subtrees hnd hs))
    (two_le_length_localCycleVertices_of_active hact) hlocal
    (eq_of_mem_localCycleVertices_two hnd hs hs'.1 (fun h ↦ hne h.symm)
      (mem_subtreeCycle_iff.mp (mem_of_mem_cycleEdges hcyc).1)
      (mem_subtreeCycle_iff.mp (mem_of_mem_cycleEdges hcyc).2)
      (mem_subtreeCycle_iff.mp (mem_of_mem_cycleEdges hcyc').1)
      (mem_subtreeCycle_iff.mp (mem_of_mem_cycleEdges hcyc').2))

/-- In a duplicate-free cyclic list `L`, each `u ∈ L` has a unique outgoing edge `(u, w)` in
`cycleEdges L`. -/
theorem existsUnique_out_cycleEdges {α : Type*} {L : List α} (hnd : L.Nodup) {u : α}
    (hu : u ∈ L) : ∃! w : α, (u, w) ∈ cycleEdges L := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  refine ⟨L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)),
    mem_cycleEdges_iff.mpr ⟨i, hi, rfl, rfl⟩, fun w hw ↦ ?_⟩
  obtain ⟨j, hj, hEq, hwj⟩ := mem_cycleEdges_iff.mp hw
  have hij : i = j := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hEq)
  subst hij; exact hwj

private theorem existsUnique_in_cycleEdges {α : Type*} {L : List α} (hnd : L.Nodup) {u : α}
    (hu : u ∈ L) : ∃! a : α, (a, u) ∈ cycleEdges L := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  let j := (i + (L.length - 1)) % L.length; have hj : j < L.length := Nat.mod_lt _ (by omega)
  have hjmod : (j + 1) % L.length = i := by
    dsimp [j]; rw [Nat.mod_add_mod, show i + (L.length - 1) + 1 = i + L.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  refine ⟨L[j]'hj, mem_cycleEdges_iff.mpr ⟨j, hj, rfl, by simp [hjmod]⟩, fun a ha ↦ ?_⟩
  obtain ⟨k, hk, rfl, hki⟩ := mem_cycleEdges_iff.mp ha
  have hmod : i = (k + 1) % L.length := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨i, hi⟩) (a₂ := ⟨(k + 1) % L.length, Nat.mod_lt _ (by omega)⟩) hki)
  simp [show k = j by rw [← Nat.mod_eq_of_lt hk, ← Nat.add_mod_right k L.length,
    show k + L.length = (k + 1) + (L.length - 1) by omega, ← Nat.mod_add_mod, ← hmod]]

/-- Every subtree `s ∈ subtrees t` satisfies `s.size ≤ t.size`. -/
theorem size_le_of_mem_subtrees {α : Type*} {t s : Order.RoseTree α}
    (hs : s ∈ subtrees t) : s.size ≤ t.size := by
  induction t using Order.RoseTree.induction_on with
  | node x cs ih =>
    rcases List.mem_cons.mp (subtrees_node x cs ▸ hs) with rfl | hmem
    · exact le_rfl
    · obtain ⟨c, hc, hsc⟩ := List.mem_flatMap.mp hmem
      exact (ih c hc hsc).trans (Order.RoseTree.size_lt_node_of_mem x hc).le

private theorem eq_of_mem_children_of_mem_subtrees {α : Type*} {t p₁ p₂ c : Order.RoseTree α}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hp₁ : p₁ ∈ subtrees t)
    (hp₂ : p₂ ∈ subtrees t) (hc₁ : c ∈ p₁.children) (hc₂ : c ∈ p₂.children) : p₁ = p₂ := by
  by_contra hne
  have hcl : c.label ∈ PaperLib.Order.RoseTree.preorder c :=
    PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl)
  have hnest : ∀ {q₁ q₂ : Order.RoseTree α}, q₁ ∈ subtrees q₂ → q₁ ≠ q₂ → q₂ ∈ subtrees t →
      c ∈ q₁.children → c ∈ q₂.children → False := fun {q₁ q₂} hq₁₂ hqne hq₂ hcq₁ hcq₂ ↦ by
    obtain ⟨d, hd, hq₁d⟩ := List.mem_flatMap.mp
      ((List.mem_cons.mp (subtrees_def _ ▸ hq₁₂)).resolve_left hqne)
    have hdc : d = c := by_contra fun hdne ↦ disjoint_preorder_of_mem_children
      (nodup_preorder_of_mem_subtrees hnd hq₂) hd hcq₂ hdne
      (preorder_subset_of_mem_subtrees (mem_subtrees_of_mem_children hq₁d hcq₁) hcl) hcl
    subst hdc; have := size_le_of_mem_subtrees hq₁d
    have : d.size < q₁.size := by
      rw [Order.RoseTree.size_def q₁]
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := Order.RoseTree.size) hcq₁); omega
    omega
  rcases subtrees_trichotomy hnd hp₁ hp₂ with h12 | h21 | hdisj
  · exact hnest h12 hne hp₂ hc₁ hc₂
  · exact hnest h21 (fun h ↦ hne h.symm) hp₁ hc₂ hc₁
  · exact hdisj (preorder_subset_of_mem_subtrees (mem_subtrees_of_mem_children
      (mem_subtrees_self _) hc₁) hcl) (preorder_subset_of_mem_subtrees
      (mem_subtrees_of_mem_children (mem_subtrees_self _) hc₂) hcl)

/-- Adjacency in `treeToDigraph t` holds iff `(u, w)` lies in `cycleEdges (subtreeCycle s)` for
some active subtree `s` of `t`. -/
theorem treeToDigraph_adj_iff_exists_cycleEdges {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) {u w : Fin n} :
    (treeToDigraph t).Adj u w ↔
      ∃ s : Order.RoseTree (Fin (n + 1)),
        IsActiveSubtree t s ∧ (u, w) ∈ cycleEdges (subtreeCycle s) :=
  ⟨fun h ↦ let ⟨s, hs, _⟩ := existsUnique_subtreeCycle_adj hnd hroot h; ⟨s, hs⟩,
    fun ⟨s, hs, hcyc⟩ ↦ (treeToDigraph_adj t u w).mpr (mem_nodeCycleArcs_iff.mpr
      ⟨s, hs.1, (mem_cycleEdges_subtreeCycle_iff hnd hroot hs.1).mp hcyc⟩)⟩

/-- Exact characterization of `outNeighborSet v` in `treeToDigraph t`. -/
theorem mem_outNeighborSet_treeToDigraph_iff {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) {v w : Fin n} :
    w ∈ (treeToDigraph t).outNeighborSet v ↔
      ∃ s : Order.RoseTree (Fin (n + 1)),
        IsActiveSubtree t s ∧ (v, w) ∈ cycleEdges (subtreeCycle s) :=
  Digraph.mem_outNeighborSet_iff.trans (treeToDigraph_adj_iff_exists_cycleEdges hnd hroot)

/-- Exact characterization of `inNeighborSet v` in `treeToDigraph t`. -/
theorem mem_inNeighborSet_treeToDigraph_iff {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) {u v : Fin n} :
    u ∈ (treeToDigraph t).inNeighborSet v ↔
      ∃ s : Order.RoseTree (Fin (n + 1)),
        IsActiveSubtree t s ∧ (u, v) ∈ cycleEdges (subtreeCycle s) :=
  Digraph.mem_inNeighborSet_iff.trans (treeToDigraph_adj_iff_exists_cycleEdges hnd hroot)

private def arcAt {n : ℕ} (dir : Bool) (C : List (Fin n)) (v x : Fin n) : Prop :=
  if dir then (v, x) ∈ cycleEdges C else (x, v) ∈ cycleEdges C

private theorem existsUnique_arcAt {n : ℕ} (dir : Bool) {L : List (Fin n)} (hnd : L.Nodup)
    {v : Fin n} (hv : v ∈ L) : ∃! x : Fin n, arcAt dir L v x := by
  cases dir <;> [simpa [arcAt] using existsUnique_in_cycleEdges hnd hv;
    simpa [arcAt] using existsUnique_out_cycleEdges hnd hv]

private theorem mem_of_arcAt {n : ℕ} {dir : Bool} {L : List (Fin n)} {v x : Fin n}
    (h : arcAt dir L v x) : v ∈ L := by
  cases dir <;> simp only [arcAt, ite_true, ite_false, Bool.false_eq_true] at h <;>
    [exact (mem_of_mem_cycleEdges h).2; exact (mem_of_mem_cycleEdges h).1]

private theorem adj_of_arcAt {n : ℕ} {t s : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) (dir : Bool)
    {v x : Fin n} (hs : IsActiveSubtree t s) (harc : arcAt dir (subtreeCycle s) v x) :
    (treeToDigraph t).Adj (if dir then v else x) (if dir then x else v) := by
  cases dir <;> simp only [arcAt, ite_true, ite_false, Bool.false_eq_true] at harc ⊢ <;>
    exact (treeToDigraph_adj_iff_exists_cycleEdges hnd hroot).mpr ⟨s, hs, harc⟩

private theorem ncard_set_eq_ite {n : ℕ} (P : Prop) [Decidable P] (S : Set (Fin n))
    (h0 : ¬ P → S = ∅) (h1 : P → ∃ x₀, S = {x₀}) : S.ncard = if P then 1 else 0 := by
  by_cases h : P
  · obtain ⟨x₀, rfl⟩ := h1 h; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), Set.ncard_singleton]
  · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h), h0 h, Set.ncard_empty]

private theorem ncard_arcAt_eq {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) (dir : Bool)
    (v : Fin n) :
    ({ x : Fin n | ∃ s, IsActiveSubtree t s ∧ arcAt dir (subtreeCycle s) v x }).ncard =
      (by classical exact
        (if (∃ s ∈ subtrees t, s.label = v.succ ∧ 1 ≤ s.children.length) then 1 else 0) +
        (if (∃ p ∈ subtrees t, (∃ c ∈ p.children, c.label = v.succ) ∧
          (p.label = 0 → 2 ≤ p.children.length)) then 1 else 0)) := by
  classical
  let A : Set (Fin n) := { x | ∃ s ∈ subtrees t,
    s.label = v.succ ∧ 1 ≤ s.children.length ∧ arcAt dir (subtreeCycle s) v x }
  let B : Set (Fin n) := { x | ∃ p ∈ subtrees t, (∃ c ∈ p.children, c.label = v.succ) ∧
    (p.label = 0 → 2 ≤ p.children.length) ∧ arcAt dir (subtreeCycle p) v x }
  have mkAct : ∀ {p : Order.RoseTree (Fin (n + 1))}, p ∈ subtrees t →
      (∃ c ∈ p.children, c.label = v.succ) → (p.label = 0 → 2 ≤ p.children.length) →
      IsActiveSubtree t p := fun {p} hp ⟨_, hc, _⟩ hp0 ↦ ⟨hp, if h0 : p.label = 0 then
        .inl ⟨h0, hp0 h0⟩ else .inr ⟨h0, List.length_pos_of_mem hc⟩⟩
  have hS :
      { x : Fin n | ∃ s, IsActiveSubtree t s ∧ arcAt dir (subtreeCycle s) v x } = A ∪ B := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, A, B]
    refine ⟨fun ⟨s, hs, harc⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hv := mem_localCycleVertices_false_iff.mp (mem_subtreeCycle_iff.mp (mem_of_arcAt harc))
      have hp0 : s.label = 0 → 2 ≤ s.children.length := fun h0 ↦
        hs.2.elim And.right (fun ⟨hne, _⟩ ↦ absurd h0 hne)
      rcases hv with ⟨_, _, c, hc, hcl⟩ | ⟨_, hlen, hEq | ⟨c, hc, hcl⟩⟩ <;>
        [exact .inr ⟨s, hs.1, ⟨c, hc, hcl.symm⟩, hp0, harc⟩;
         exact .inl ⟨s, hs.1, hEq.symm, hlen, harc⟩;
         exact .inr ⟨s, hs.1, ⟨c, hc, hcl.symm⟩, hp0, harc⟩]
    · rcases h with ⟨s, hs, hsl, hlen, harc⟩ | ⟨p, hp, hch, hp0, harc⟩
      · exact ⟨s, ⟨hs, .inr ⟨hsl ▸ Fin.succ_ne_zero v, hlen⟩⟩, harc⟩
      · exact ⟨p, mkAct hp hch hp0, harc⟩
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x
      ⟨s, hs, hsl, hlen, hsarc⟩ ⟨p, hp, ⟨c, hc, hcl⟩, hp0, hparc⟩ ↦ by
    have hact_s : IsActiveSubtree t s := ⟨hs, .inr ⟨hsl ▸ Fin.succ_ne_zero v, hlen⟩⟩
    have hsp : s ≠ p := fun hEq ↦ by
      subst hEq
      have hb := nodup_children_map_label (nodup_preorder_of_mem_subtrees hnd hs)
      rw [List.nodup_cons, hsl, ← hcl] at hb
      exact hb.1 (List.mem_map_of_mem hc)
    have h := existsUnique_subtreeCycle_adj hnd hroot (adj_of_arcAt hnd hroot dir hact_s hsarc)
    cases dir <;> simp only [arcAt, ite_true, ite_false, Bool.false_eq_true] at hsarc hparc <;>
      exact hsp (h.unique ⟨hact_s, hsarc⟩ ⟨mkAct hp ⟨c, hc, hcl⟩ hp0, hparc⟩)
  have hA := ncard_set_eq_ite (∃ s ∈ subtrees t, s.label = v.succ ∧ 1 ≤ s.children.length) A
    (fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨s, hs, hsl, hl, _⟩ ↦ h ⟨s, hs, hsl, hl⟩)
    (fun ⟨s, hs, hsl, hlen⟩ ↦ by
      obtain ⟨x₀, hx₀, hx₀u⟩ := existsUnique_arcAt dir (nodup_subtreeCycle hnd hroot hs)
        (mem_subtreeCycle_iff.mpr (mem_localCycleVertices_false_iff.mpr
          (.inr ⟨hsl ▸ Fin.succ_ne_zero v, hlen, .inl hsl.symm⟩)))
      exact ⟨x₀, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨s, hs, hsl, hlen, hx₀⟩,
        fun y ⟨s', hs', hsl', _, hy⟩ ↦
          hx₀u y (eq_of_mem_subtrees_of_label_eq hnd hs' hs (hsl'.trans hsl.symm) ▸ hy)⟩⟩)
  have hB := ncard_set_eq_ite (∃ p ∈ subtrees t, (∃ c ∈ p.children, c.label = v.succ) ∧
      (p.label = 0 → 2 ≤ p.children.length)) B
    (fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨p, hp, hc, hp0, _⟩ ↦ h ⟨p, hp, hc, hp0⟩)
    (fun ⟨p, hp, ⟨c, hc, hcl⟩, hp0⟩ ↦ by
      obtain ⟨x₀, hx₀, hx₀u⟩ := existsUnique_arcAt dir (nodup_subtreeCycle hnd hroot hp)
        (mem_subtreeCycle_iff.mpr (mem_localCycleVertices_false_iff.mpr (if h0 : p.label = 0 then
          .inl ⟨h0, hp0 h0, c, hc, hcl.symm⟩ else
          .inr ⟨h0, List.length_pos_of_mem hc, .inr ⟨c, hc, hcl.symm⟩⟩)))
      exact ⟨x₀, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨p, hp, ⟨c, hc, hcl⟩, hp0, hx₀⟩,
        fun y ⟨p', hp', ⟨c', hc', hcl'⟩, _, hy⟩ ↦ by
          have hc_eq := eq_of_mem_subtrees_of_label_eq hnd (mem_subtrees_of_mem_children hp' hc')
            (mem_subtrees_of_mem_children hp hc) (hcl'.trans hcl.symm)
          subst hc_eq; exact hx₀u y (eq_of_mem_children_of_mem_subtrees hnd hp' hp hc' hc ▸ hy)⟩⟩)
  rw [hS, Set.ncard_union_eq hdisj (Set.toFinite A) (Set.toFinite B), hA, hB]

private theorem outDegree_eq_ncard_arcAt {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) (v : Fin n) :
    (treeToDigraph t).outDegree v =
      ({ x : Fin n | ∃ s, IsActiveSubtree t s ∧ arcAt true (subtreeCycle s) v x }).ncard := by
  rw [Digraph.outDegree_eq_ncard]; congr 1; ext w
  simpa [arcAt] using mem_outNeighborSet_treeToDigraph_iff hnd hroot

private theorem inDegree_eq_ncard_arcAt {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) (v : Fin n) :
    (treeToDigraph t).inDegree v =
      ({ x : Fin n | ∃ s, IsActiveSubtree t s ∧ arcAt false (subtreeCycle s) v x }).ncard := by
  rw [Digraph.inDegree_eq_ncard]; congr 1; ext u
  simpa [arcAt] using mem_inNeighborSet_treeToDigraph_iff hnd hroot

/-- Every vertex has equal indegree and outdegree in `treeToDigraph t`. -/
theorem inDegree_treeToDigraph_eq_outDegree {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) (v : Fin n) :
    (treeToDigraph t).inDegree v = (treeToDigraph t).outDegree v := by
  rw [inDegree_eq_ncard_arcAt hnd hroot v, outDegree_eq_ncard_arcAt hnd hroot v,
    ncard_arcAt_eq hnd hroot false v, ncard_arcAt_eq hnd hroot true v]

/-- Whenever `(PaperLib.Order.RoseTree.preorder t).Nodup` and `t.label = 0`, `treeToDigraph t`
is balanced. -/
theorem isBalanced_treeToDigraph {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) :
    (treeToDigraph t).IsBalanced :=
  Digraph.isBalanced_iff.mpr (inDegree_treeToDigraph_eq_outDegree hnd hroot)

/-- Every vertex of `treeToDigraph t` has outdegree at most `2`. -/
theorem outDegree_treeToDigraph_le_two {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) (v : Fin n) :
    (treeToDigraph t).outDegree v ≤ 2 := by
  rw [outDegree_eq_ncard_arcAt hnd hroot v, ncard_arcAt_eq hnd hroot true v]; split_ifs <;> omega

/-- Exact criterion for `outDegree v = 2` in `treeToDigraph t`: `v` has at least one child in `t`
and its parent cycle in `t` is active. -/
theorem outDegree_treeToDigraph_eq_two_iff {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) (v : Fin n) :
    (treeToDigraph t).outDegree v = 2 ↔
      (∃ s ∈ subtrees t, s.label = v.succ ∧ 1 ≤ s.children.length) ∧
      (∃ p ∈ subtrees t, (∃ c ∈ p.children, c.label = v.succ) ∧
        (p.label = 0 → 2 ≤ p.children.length)) := by
  rw [outDegree_eq_ncard_arcAt hnd hroot v, ncard_arcAt_eq hnd hroot true v]
  by_cases h1 : ∃ s ∈ subtrees t, s.label = v.succ ∧ 1 ≤ s.children.length <;>
    by_cases h2 : ∃ p ∈ subtrees t,
      (∃ c ∈ p.children, c.label = v.succ) ∧ (p.label = 0 → 2 ≤ p.children.length) <;>
    simp [h1, h2]

private theorem exists_parent_subtree_of_mem_preorder {α : Type*} {t : Order.RoseTree α}
    {x : α} (hx : x ∈ PaperLib.Order.RoseTree.preorder t) (hne : x ≠ t.label) :
    ∃ p ∈ subtrees t, ∃ c ∈ p.children, c.label = x := by
  induction t using Order.RoseTree.induction_on with
  | node a cs ih =>
    rw [PaperLib.Order.RoseTree.preorder_node, List.mem_cons, List.mem_flatMap] at hx
    obtain ⟨c, hc, hxc⟩ := hx.resolve_left hne
    by_cases hxl : x = c.label
    · exact ⟨.node a cs, mem_subtrees_self _, c, hc, hxl.symm⟩
    · obtain ⟨p, hp, d, hd, hdl⟩ := ih c hc hxc hxl
      exact ⟨p, mem_subtrees_node_of_mem hc hp, d, hd, hdl⟩

/-- For `2 ≤ n` and `t ∈ L_n`, every vertex of `treeToDigraph t` has outdegree at least `1`. -/
theorem one_le_outDegree_treeToDigraph {n : ℕ} (hn : 2 ≤ n)
    {t : Order.RoseTree (Fin (n + 1))} (ht : IsLabeledPlaneTree n t) (v : Fin n) :
    1 ≤ (treeToDigraph t).outDegree v := by
  have hnd := ht.nodup_preorder; have hroot := ht.label_eq
  rw [outDegree_eq_ncard_arcAt hnd hroot v, ncard_arcAt_eq hnd hroot true v]
  obtain ⟨p, hp, c, hc, hcl⟩ := exists_parent_subtree_of_mem_preorder
    (mem_preorder_of_size_of_nodup ht.size_eq hnd v.succ) (hroot ▸ Fin.succ_ne_zero v)
  by_cases hp_act : p.label = 0 → 2 ≤ p.children.length
  · have hpar : ∃ p ∈ subtrees t, (∃ c ∈ p.children, c.label = v.succ) ∧
        (p.label = 0 → 2 ≤ p.children.length) := ⟨p, hp, ⟨c, hc, hcl⟩, hp_act⟩
    rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd hpar hn')]; split_ifs <;> omega
  · push Not at hp_act
    have hpt : p = t := eq_of_mem_subtrees_of_label_eq hnd hp (mem_subtrees_self t)
      (hp_act.1.trans hroot.symm)
    subst p; obtain ⟨c₁, cs, hcs, _⟩ := ht.exists_children_cons
    have hcs_nil : cs = [] :=
      List.length_eq_zero_iff.mp (by rw [hcs, List.length_cons] at hp_act; omega)
    subst hcs_nil; rw [hcs, List.mem_singleton] at hc; subst c₁
    have hsz := ht.size_eq
    rw [Order.RoseTree.size_def, hcs, List.map_singleton, List.sum_singleton] at hsz
    have hc_ch : 1 ≤ c.children.length := by
      rcases hcc : c.children with _ | ⟨_, _⟩ <;> [have := Order.RoseTree.size_def c; simp]
      rw [hcc] at this; simp at this; omega
    have hown : ∃ s ∈ subtrees t, s.label = v.succ ∧ 1 ≤ s.children.length :=
      ⟨c, mem_subtrees_of_mem_children (mem_subtrees_self t)
        (by rw [hcs]; exact List.mem_cons_self), hcl, hc_ch⟩
    rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd hown hn')]; split_ifs <;> omega

/-- For `2 ≤ n` and `t ∈ L_n`, every vertex of `treeToDigraph t` has outdegree `1` or `2`. -/
theorem outDegree_treeToDigraph_eq_one_or_two {n : ℕ} (hn : 2 ≤ n)
    {t : Order.RoseTree (Fin (n + 1))} (ht : IsLabeledPlaneTree n t) (v : Fin n) :
    (treeToDigraph t).outDegree v = 1 ∨ (treeToDigraph t).outDegree v = 2 := by
  have h1 := one_le_outDegree_treeToDigraph hn ht v
  have h2 := outDegree_treeToDigraph_le_two ht.nodup_preorder ht.label_eq v; omega

/-- For `2 ≤ n` and `t ∈ L_n`, every vertex of `treeToDigraph t` has indegree `1` or `2`. -/
theorem inDegree_treeToDigraph_eq_one_or_two {n : ℕ} (hn : 2 ≤ n)
    {t : Order.RoseTree (Fin (n + 1))} (ht : IsLabeledPlaneTree n t) (v : Fin n) :
    (treeToDigraph t).inDegree v = 1 ∨ (treeToDigraph t).inDegree v = 2 := by
  rw [inDegree_treeToDigraph_eq_outDegree ht.nodup_preorder ht.label_eq v]
  exact outDegree_treeToDigraph_eq_one_or_two hn ht v
end TreeDigraphStructure

end Papers.arxiv_2104_10734

end
