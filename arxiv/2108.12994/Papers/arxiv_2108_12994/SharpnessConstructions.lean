module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Arash Beikmohammadi, Sandi
   Klavžar, Nazanin Movarraei, "On the chromatic vertex stability number of graphs",
   arXiv:2108.12994 (arXiv:2108.12994v2), https://arxiv.org/abs/2108.12994, DOI:
   https://doi.org/10.1016/j.ejc.2021.103504. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2108_12994.Defs

import Mathlib.Tactic.Linarith

/-!
# Sharpness and Unbounded-Ratio Constructions for Small Chromatic Number

Formalization of the sharpness construction $G_k$ at $\chi(G_k) = (\Delta(G_k) + 1) / 2$ and the
unbounded-ratio construction $G'_k$ with $\mathrm{ivs}_\chi(G'_k) / \mathrm{vs}_\chi(G'_k) > r$
from Section 3 (`\label{sec:discuss}`, lines 319–326) of Saieed Akbari, Arash Beikmohammadi, Sandi
Klavžar, and Nazanin Movarraei, *On the chromatic vertex stability number of graphs*
(`arXiv:2108.12994v2`).

## Main declarations

- **Sharpness construction $H_k, G_k$ at $\chi = (\Delta + 1) / 2$**:
  `doubleCliqueWedgeGraph`, `instDecidableRelDoubleCliqueWedgeGraph`,
  `doubleCliqueWedgeGraphBladeEmbedding`, `maxDegree_doubleCliqueWedgeGraph_oddHalf`,
  `degree_doubleCliqueWedgeGraph_oddHalf_eq_maxDegree_iff`, `oddHalfDeltaBridgeGraph`,
  `instDecidableRelOddHalfDeltaBridgeGraph`, `oddHalfDeltaBridgeGraphCopyEmbedding`,
  `oddHalfDeltaBridgeGraphBladeEmbedding`, `oddHalfDeltaBridgeGraph_ne_bot`,
  `maxDegree_oddHalfDeltaBridgeGraph`, `chromaticNumber_oddHalfDeltaBridgeGraph`,
  `chromaticNumber_real_oddHalfDeltaBridgeGraph`,
  `chromaticVertexStability_oddHalfDeltaBridgeGraph`,
  `indepChromaticVertexStability_oddHalfDeltaBridgeGraph`, `oddHalfDeltaBridgeGraph_invariants`,
  `exists_chromaticNumber_eq_maxDegree_add_one_div_two_and_lt`.
- **Unbounded-ratio construction $H'_k, G'_k$**: `triangleWindmillGraph`,
  `instDecidableRelTriangleWindmillGraph`, `triangleWindmillGraphBladeEmbedding`,
  `maxDegree_triangleWindmillGraph`, `degree_triangleWindmillGraph_eq_maxDegree_iff`,
  `triangleWindmillBridgeGraph`, `instDecidableRelTriangleWindmillBridgeGraph`,
  `triangleWindmillBridgeGraphCopyEmbedding`, `triangleWindmillBridgeGraphBladeEmbedding`,
  `triangleWindmillBridgeGraph_ne_bot`, `maxDegree_triangleWindmillBridgeGraph`,
  `chromaticNumber_triangleWindmillBridgeGraph`,
  `chromaticVertexStability_triangleWindmillBridgeGraph`,
  `indepChromaticVertexStability_triangleWindmillBridgeGraph`,
  `triangleWindmillBridgeGraph_invariants`, `exists_indepChromaticVertexStability_div_gt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.12994v2`), Section 3:
- Sharpness at $\chi(G_k) = \frac{\Delta(G_k) + 1}{2}$ (`main.tex` lines 319–321):
  `doubleCliqueWedgeGraph`, `oddHalfDeltaBridgeGraph`, `oddHalfDeltaBridgeGraph_invariants`,
  `exists_chromaticNumber_eq_maxDegree_add_one_div_two_and_lt`.
- Unbounded ratio $\mathrm{ivs}_\chi / \mathrm{vs}_\chi > r$ (`main.tex` lines 323–326):
  `triangleWindmillGraph`, `triangleWindmillBridgeGraph`, `triangleWindmillBridgeGraph_invariants`,
  `exists_indepChromaticVertexStability_div_gt` (in $H'_k$, "Let $k$ be a natural number" uses
  the standard positive-integer convention $1 \le k$).
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_12994

open SimpleGraph

section PrivateHelpers

private lemma chromaticNumber_eq_of_embedding_completeGraph_of_colorable {V : Type*}
    {G : SimpleGraph V} {k : ℕ} (emb : completeGraph (Fin k) ↪g G) (hcol : G.Colorable k) :
    G.chromaticNumber = k := by
  refine le_antisymm hcol.chromaticNumber_le ?_
  have htop : (completeGraph (Fin k)).chromaticNumber = k := by simp
  exact htop ▸ chromaticNumber_mono_of_hom emb.toHom

private lemma exists_mem_of_isChromaticVertexStabilizing_of_embedding_completeGraph {V : Type*}
    {G : SimpleGraph V} {k : ℕ} {S : Finset V} (hchi : G.chromaticNumber = k)
    (hS : IsChromaticVertexStabilizing G (S : Set V)) (emb : completeGraph (Fin k) ↪g G) :
    ∃ i : Fin k, emb i ∈ S := by
  by_contra hno; push Not at hno
  let f : completeGraph (Fin k) →g G.induce ((S : Set V)ᶜ) :=
    { toFun := fun i ↦ ⟨emb i, hno i⟩, map_rel' := fun hij ↦ emb.map_rel_iff.mpr hij }
  have hle : (k : ℕ∞) ≤ (G.induce ((S : Set V)ᶜ)).chromaticNumber := by
    have htop : (completeGraph (Fin k)).chromaticNumber = k := by simp
    exact htop ▸ chromaticNumber_mono_of_hom f
  have hEq : (G.induce ((S : Set V)ᶜ)).chromaticNumber + 1 = k :=
    (isChromaticVertexStabilizing_iff.mp hS).trans hchi
  cases hc : (G.induce ((S : Set V)ᶜ)).chromaticNumber with
  | top => rw [hc] at hEq; exact ENat.top_ne_natCast k hEq
  | coe m =>
    rw [hc] at hle hEq
    have : k ≤ m := by exact_mod_cast hle
    have : m + 1 = k := by exact_mod_cast hEq
    omega


private lemma card_eq_card_filter_bool {V : Type*} (S : Finset V) (f : V → Bool) (s : Bool) :
    S.card = (S.filter fun x ↦ f x = !s).card + (S.filter fun x ↦ f x = s).card := by
  classical
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by cases s <;> simp_all)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; cases f x <;> cases s <;> simp

private lemma degree_windmill_inl {I : Type*} [Fintype I] {d : ℕ}
    {H : SimpleGraph (Unit ⊕ (I × Fin d))} [DecidableRel H.Adj]
    (h0 : ¬ H.Adj (.inl ()) (.inl ())) (h1 : ∀ p : I × Fin d, H.Adj (.inl ()) (.inr p)) :
    H.degree (.inl ()) = Fintype.card I * d := by
  classical
  let emb : I × Fin d ↪ Unit ⊕ (I × Fin d) := ⟨Sum.inr, Sum.inr_injective⟩
  have hnbr : H.neighborFinset (.inl ()) = Finset.univ.map emb := by
    ext x; rcases x with ⟨⟩ | p
    · exact iff_of_false (mt (mem_neighborFinset _ _ _).mp h0) (by simp [emb])
    · simp [emb, h1 p]
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_map, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]

private lemma degree_windmill_inr {I : Type*} [Fintype I] {d : ℕ} (hd : 1 ≤ d)
    {H : SimpleGraph (Unit ⊕ (I × Fin d))} [DecidableRel H.Adj]
    (h1 : ∀ p : I × Fin d, H.Adj (.inr p) (.inl ()))
    (h2 : ∀ p q : I × Fin d, H.Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2)
    (i : I) (j : Fin d) : H.degree (.inr (i, j)) = d := by
  classical
  let emb : Fin d ↪ Unit ⊕ (I × Fin d) :=
    ⟨fun j' ↦ .inr (i, j'), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
  have hnbr : H.neighborFinset (.inr (i, j)) =
      insert (.inl ()) (((Finset.univ : Finset (Fin d)).erase j).map emb) := by
    ext x; rcases x with ⟨⟩ | ⟨i', j'⟩
    · simp [emb, h1 (i, j)]
    · simp only [mem_neighborFinset, h2, Finset.mem_insert, reduceCtorEq, Finset.mem_map,
        Finset.mem_erase, Finset.mem_univ, and_true, emb, false_or]
      exact ⟨fun ⟨h, hj⟩ ↦ ⟨j', hj.symm, h ▸ rfl⟩, fun ⟨a, ha, hEq⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hEq); exact ⟨rfl, ha.symm⟩⟩
  have hnotMem : (.inl () : Unit ⊕ (I × Fin d)) ∉
      (((Finset.univ : Finset (Fin d)).erase j).map emb) := by simp [emb]
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem hnotMem,
    Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin]
  omega

private lemma degree_bridgeApex_inl {α : Type*} [Fintype α]
    {H : SimpleGraph (Unit ⊕ α)} [DecidableRel H.Adj]
    {G : SimpleGraph (Bool × (Unit ⊕ α))} [DecidableRel G.Adj]
    (hadj : ∀ u v : Bool × (Unit ⊕ α),
      G.Adj u v ↔ (u.1 = v.1 ∧ H.Adj u.2 v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = .inl () ∧ v.2 = .inl ()))
    (s : Bool) : G.degree (s, .inl ()) = H.degree (.inl ()) + 1 := by
  classical
  let emb : Unit ⊕ α ↪ Bool × (Unit ⊕ α) := ⟨fun x ↦ (s, x), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hnbr : G.neighborFinset (s, .inl ()) =
      insert (!s, .inl ()) ((H.neighborFinset (.inl ())).map emb) := by
    ext ⟨t, y⟩
    rw [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, hy⟩ | ⟨hne, -, rfl⟩)
      · exact Or.inr ⟨y, (mem_neighborFinset _ _ _).mpr hy, rfl⟩
      · refine Or.inl (Prod.ext ?_ rfl); cases s <;> cases t <;> simp_all
    · rintro (hEq | ⟨z, hz, hEq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact Or.inr ⟨by dsimp only; cases s <;> decide, rfl, rfl⟩
      · obtain ⟨hts, rfl⟩ := Prod.mk.inj hEq
        exact Or.inl ⟨hts, (mem_neighborFinset _ _ _).mp hz⟩
  have hnotMem : (!s, .inl ()) ∉ (H.neighborFinset (.inl ())).map emb := fun hm ↦ by
    obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hm
    have hs := (Prod.mk.inj hEq).1; cases s <;> simp at hs
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem hnotMem,
    Finset.card_map, card_neighborFinset_eq_degree, add_comm]

private lemma degree_bridgeApex_inr {α : Type*} [Fintype α]
    {H : SimpleGraph (Unit ⊕ α)} [DecidableRel H.Adj]
    {G : SimpleGraph (Bool × (Unit ⊕ α))} [DecidableRel G.Adj]
    (hadj : ∀ u v : Bool × (Unit ⊕ α),
      G.Adj u v ↔ (u.1 = v.1 ∧ H.Adj u.2 v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = .inl () ∧ v.2 = .inl ()))
    (s : Bool) (x : α) : G.degree (s, .inr x) = H.degree (.inr x) := by
  classical
  let emb : Unit ⊕ α ↪ Bool × (Unit ⊕ α) := ⟨fun y ↦ (s, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hnbr : G.neighborFinset (s, .inr x) = (H.neighborFinset (.inr x)).map emb := by
    ext ⟨t, y⟩
    rw [mem_neighborFinset, hadj, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, hy⟩ | ⟨_, hEq, _⟩)
      · exact ⟨y, (mem_neighborFinset _ _ _).mpr hy, rfl⟩
      · exact nomatch hEq
    · rintro ⟨_, hz, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact Or.inl ⟨rfl, (mem_neighborFinset _ _ _).mp hz⟩
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_map, card_neighborFinset_eq_degree]

private lemma colorable_windmillBridge {I : Type*} {d : ℕ} (hd : 1 ≤ d)
    {H : SimpleGraph (Unit ⊕ (I × Fin d))} {G : SimpleGraph (Bool × (Unit ⊕ (I × Fin d)))}
    (h0 : ¬ H.Adj (.inl ()) (.inl ()))
    (h2 : ∀ p q : I × Fin d, H.Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2)
    (hadj : ∀ u v : Bool × (Unit ⊕ (I × Fin d)),
      G.Adj u v ↔ (u.1 = v.1 ∧ H.Adj u.2 v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = .inl () ∧ v.2 = .inl ())) :
    G.Colorable (d + 1) := by
  refine ⟨Coloring.mk (fun u ↦ match u with
    | (false, .inl ()) => ⟨0, by omega⟩
    | (false, .inr (_, j)) => ⟨j.val + 1, by omega⟩
    | (true, .inl ()) => ⟨1, by omega⟩
    | (true, .inr (_, j)) => if j.val = 0 then ⟨0, by omega⟩ else ⟨j.val + 1, by omega⟩) ?_⟩
  intro ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ h
  rw [hadj] at h
  rcases h with ⟨rfl, hH⟩ | ⟨hne, rfl, rfl⟩
  · cases s₁ <;> rcases x₁ with ⟨⟩ | p <;> rcases x₂ with ⟨⟩ | q
    · exact False.elim (h0 hH)
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · have hj := Fin.val_ne_of_ne ((h2 _ _).mp hH).2; simp [Fin.ext_iff]; omega
    · exact False.elim (h0 hH)
    · dsimp only; split_ifs <;> simp [Fin.ext_iff]; omega
    · dsimp only; split_ifs <;> simp [Fin.ext_iff]; omega
    · have hj := Fin.val_ne_of_ne ((h2 _ _).mp hH).2
      dsimp only; split_ifs <;> simp [Fin.ext_iff] <;> omega
  · cases s₁ <;> cases s₂ <;> simp_all [Fin.ext_iff]

private lemma chromaticVertexStability_windmillBridge {I : Type*} [Finite I] {d : ℕ} (hd : 1 ≤ d)
    (i₀ : I) {H : SimpleGraph (Unit ⊕ (I × Fin d))}
    {G : SimpleGraph (Bool × (Unit ⊕ (I × Fin d)))}
    (h2 : ∀ p q : I × Fin d, H.Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2)
    (hadj : ∀ u v : Bool × (Unit ⊕ (I × Fin d)),
      G.Adj u v ↔ (u.1 = v.1 ∧ H.Adj u.2 v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = .inl () ∧ v.2 = .inl ()))
    (hchi : G.chromaticNumber = (d + 1 : ℕ))
    (blade : Bool → I → completeGraph (Fin (d + 1)) ↪g G)
    (hblade_fst : ∀ (s : Bool) (i : I) (a : Fin (d + 1)), (blade s i a).1 = s) :
    chromaticVertexStability G = 2 := by
  classical
  have := Fintype.ofFinite I
  have : Nonempty (Bool × (Unit ⊕ (I × Fin d))) := ⟨(false, .inl ())⟩
  refine le_antisymm ?_ ?_
  · let S : Finset (Bool × (Unit ⊕ (I × Fin d))) := {(false, .inl ()), (true, .inl ())}
    have hScard : S.card = 2 := Finset.card_pair fun h ↦ Bool.false_ne_true (Prod.mk.inj h).1
    have hcol : (G.induce ((S : Set _)ᶜ)).Colorable (d + 1 - 1) := by
      rw [Nat.add_sub_cancel]
      refine ⟨Coloring.mk (fun u ↦ match u.1.2 with | .inl () => ⟨0, hd⟩ | .inr p => p.2) ?_⟩
      intro ⟨⟨s₁, x₁⟩, hu⟩ ⟨⟨s₂, x₂⟩, hv⟩ h
      have h' : G.Adj (s₁, x₁) (s₂, x₂) := h
      rcases x₁ with ⟨⟩ | p
      · exact False.elim (hu (by cases s₁ <;> simp [S]))
      · rcases x₂ with ⟨⟩ | q
        · exact False.elim (hv (by cases s₂ <;> simp [S]))
        · rw [hadj] at h'; exact h'.elim (fun h1 ↦ ((h2 p q).mp h1.2).2) (fun h2 ↦ nomatch h2.2.1)
    exact (chromaticVertexStability_le_card_of_colorable hchi (by omega) hcol).trans_eq hScard
  · rw [le_chromaticVertexStability_iff]
    intro S hS
    obtain ⟨aF, haF⟩ := exists_mem_of_isChromaticVertexStabilizing_of_embedding_completeGraph
      hchi hS (blade false i₀)
    obtain ⟨aT, haT⟩ := exists_mem_of_isChromaticVertexStabilizing_of_embedding_completeGraph
      hchi hS (blade true i₀)
    refine Finset.one_lt_card.mpr ⟨_, haF, _, haT, fun hEq ↦ ?_⟩
    have hfst := congrArg Prod.fst hEq
    rw [hblade_fst, hblade_fst] at hfst
    exact Bool.false_ne_true hfst

private lemma indepChromaticVertexStability_windmillBridge {I : Type*} [Fintype I] {d : ℕ}
    (hd : 1 ≤ d) (i₀ : I) {H : SimpleGraph (Unit ⊕ (I × Fin d))}
    {G : SimpleGraph (Bool × (Unit ⊕ (I × Fin d)))}
    (h0 : ¬ H.Adj (.inl ()) (.inl ()))
    (h2 : ∀ p q : I × Fin d, H.Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2)
    (hadj : ∀ u v : Bool × (Unit ⊕ (I × Fin d)),
      G.Adj u v ↔ (u.1 = v.1 ∧ H.Adj u.2 v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = .inl () ∧ v.2 = .inl ()))
    (hchi : G.chromaticNumber = (d + 1 : ℕ))
    (blade : Bool → I → completeGraph (Fin (d + 1)) ↪g G)
    (hblade_fst : ∀ (s : Bool) (i : I) (a : Fin (d + 1)), (blade s i a).1 = s)
    (hblade_idx : ∀ (s : Bool) (i : I) (a : Fin (d + 1)),
      blade s i a = (s, .inl ()) ∨ ∃ j : Fin d, blade s i a = (s, .inr (i, j))) :
    indepChromaticVertexStability G = Fintype.card I + 1 := by
  classical
  have : Nonempty (Bool × (Unit ⊕ (I × Fin d))) := ⟨(false, .inl ())⟩
  refine le_antisymm ?_ ?_
  · let j₀ : Fin d := ⟨0, hd⟩
    let embT : I ↪ Bool × (Unit ⊕ (I × Fin d)) :=
      ⟨fun i ↦ (true, .inr (i, j₀)), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)).1⟩
    let S : Finset (Bool × (Unit ⊕ (I × Fin d))) :=
      insert (false, .inl ()) (Finset.univ.map embT)
    have hnotMem : (false, .inl ()) ∉ Finset.univ.map embT := fun hm ↦ by
      obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hm
      exact Bool.false_ne_true (Prod.mk.inj hEq).1.symm
    have hScard : S.card = Fintype.card I + 1 := by
      rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, Finset.card_univ, add_comm]
    have hIndep : G.IsIndepSet (S : Set _) := by
      intro x hx y hy _ hxy
      rw [hadj] at hxy
      simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_map, Finset.mem_univ,
        true_and, embT] at hx hy
      rcases hx with rfl | ⟨i₁, rfl⟩ <;> rcases hy with rfl | ⟨i₂, rfl⟩
      · exact hxy.elim (fun h ↦ h0 h.2) (fun h ↦ h.1 rfl)
      · rcases hxy with ⟨hEq, _⟩ | ⟨_, _, hEq⟩ <;> simp at hEq
      · rcases hxy with ⟨hEq, _⟩ | ⟨_, hEq, _⟩ <;> simp at hEq
      · exact hxy.elim (fun h ↦ ((h2 _ _).mp h.2).2 rfl) (fun h ↦ h.1 rfl)
    have hcol : (G.induce ((S : Set _)ᶜ)).Colorable (d + 1 - 1) := by
      rw [Nat.add_sub_cancel]
      refine ⟨Coloring.mk (fun u ↦ match u.1.2 with | .inl () => j₀ | .inr (_, j) => j) ?_⟩
      intro ⟨⟨s₁, x₁⟩, hu⟩ ⟨⟨s₂, x₂⟩, hv⟩ h
      have h' : G.Adj (s₁, x₁) (s₂, x₂) := h
      rw [hadj] at h'
      rcases h' with ⟨rfl, hH⟩ | ⟨hne, rfl, rfl⟩
      · rcases x₁ with ⟨⟩ | ⟨i, j⟩
        · cases s₁
          · exact False.elim (hu (Finset.mem_insert_self _ _))
          · rcases x₂ with ⟨⟩ | ⟨i, j⟩
            · exact False.elim (h0 hH)
            · exact fun hEq ↦ hv (Finset.mem_insert_of_mem (Finset.mem_map.mpr
                ⟨i, Finset.mem_univ i, congrArg (fun z ↦ (true, Sum.inr (i, z))) (hEq : j₀ = j)⟩))
        · rcases x₂ with ⟨⟩ | q
          · cases s₁
            · exact False.elim (hv (Finset.mem_insert_self _ _))
            · exact fun hEq ↦ hu (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i,
                Finset.mem_univ i, congrArg (fun z ↦ (true, Sum.inr (i, z))) (hEq : j = j₀).symm⟩))
          · exact ((h2 _ _).mp hH).2
      · cases s₁; · exact False.elim (hu (Finset.mem_insert_self _ _))
        cases s₂; · exact False.elim (hv (Finset.mem_insert_self _ _))
        exact False.elim (hne rfl)
    exact (indepChromaticVertexStability_le_card_of_colorable hchi (by omega) hIndep hcol).trans_eq
      hScard
  · rw [le_indepChromaticVertexStability_iff]
    intro S hS
    have hnot_both : ¬ ((false, .inl ()) ∈ S ∧ (true, .inl ()) ∈ S) := fun ⟨hF, hT⟩ ↦
      hS.isIndepSet hF hT (fun h ↦ Bool.false_ne_true (Prod.mk.inj h).1)
        ((hadj _ _).mpr (Or.inr ⟨Bool.false_ne_true, rfl, rfl⟩))
    have hside : ∃ s : Bool, (s, .inl ()) ∉ S := by
      by_cases hF : (false, .inl ()) ∈ S
      · exact ⟨true, fun hT ↦ hnot_both ⟨hF, hT⟩⟩
      · exact ⟨false, hF⟩
    obtain ⟨s, hs⟩ := hside
    rw [card_eq_card_filter_bool S Prod.fst s]
    have hcard_other : 1 ≤ (S.filter fun x ↦ x.1 = !s).card := by
      obtain ⟨a, ha⟩ := exists_mem_of_isChromaticVertexStabilizing_of_embedding_completeGraph
        hchi hS.isChromaticVertexStabilizing (blade (!s) i₀)
      exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨ha, hblade_fst (!s) i₀ a⟩⟩
    let bladeIdx : Bool × (Unit ⊕ (I × Fin d)) → I := fun u ↦
      match u.2 with | .inl () => i₀ | .inr (i, _) => i
    have hsub : (Finset.univ : Finset I) ⊆ (S.filter fun x ↦ x.1 = s).image bladeIdx := by
      intro i _
      obtain ⟨a, ha⟩ := exists_mem_of_isChromaticVertexStabilizing_of_embedding_completeGraph
        hchi hS.isChromaticVertexStabilizing (blade s i)
      refine Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨ha, hblade_fst s i a⟩, ?_⟩
      rcases hblade_idx s i a with hEq | ⟨j, hEq⟩
      · exact False.elim (hs (hEq ▸ ha))
      · simp [bladeIdx, hEq]
    have hcard_s : Fintype.card I ≤ (S.filter fun x ↦ x.1 = s).card :=
      Finset.card_univ.symm.trans_le ((Finset.card_le_card hsub).trans Finset.card_image_le)
    omega


end PrivateHelpers

/-! ### 3. Sharpness Construction $G_k$ at $\chi(G_k) = \frac{\Delta(G_k) + 1}{2}$ -/

section OddHalfDeltaBridge

/-- The wedge graph of two copies of $K_m$ (`false` and `true`) sharing a single identified apex
vertex `Sum.inl ()`, with non-apex blade vertices `Sum.inr (b, j)` (`j : Fin (m - 1)`). -/
def doubleCliqueWedgeGraph (m : ℕ) : SimpleGraph (Unit ⊕ (Bool × Fin (m - 1))) where
  Adj
    | .inl (), .inl () => False | .inl (), .inr _ => True
    | .inr _, .inl () => True | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by cases x <;> first | exact h | exact h.2 rfl⟩

/-- Decidable adjacency on `doubleCliqueWedgeGraph m`. -/
instance instDecidableRelDoubleCliqueWedgeGraph (m : ℕ) :
    DecidableRel (doubleCliqueWedgeGraph m).Adj := fun x y ↦
  match x, y with
  | .inl (), .inl () => inferInstanceAs (Decidable False)
  | .inl (), .inr _ => inferInstanceAs (Decidable True)
  | .inr _, .inl () => inferInstanceAs (Decidable True)
  | .inr p, .inr q => inferInstanceAs (Decidable (p.1 = q.1 ∧ p.2 ≠ q.2))

/-- Definitional expansion of adjacency in `doubleCliqueWedgeGraph m`. -/
lemma doubleCliqueWedgeGraph_def (m : ℕ) (x y : Unit ⊕ (Bool × Fin (m - 1))) :
    (doubleCliqueWedgeGraph m).Adj x y =
      match x, y with
      | .inl (), .inl () => False | .inl (), .inr _ => True
      | .inr _, .inl () => True | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2 := by rfl

/-- The apex vertex is not adjacent to itself in `doubleCliqueWedgeGraph m`. -/
theorem doubleCliqueWedgeGraph_adj_inl_inl (m : ℕ) (u v : Unit) :
    ¬ (doubleCliqueWedgeGraph m).Adj (.inl u) (.inl v) := by cases u; cases v; exact id
@[simp] theorem doubleCliqueWedgeGraph_adj_inl_inr (m : ℕ) (u : Unit) (p : Bool × Fin (m - 1)) :
    (doubleCliqueWedgeGraph m).Adj (.inl u) (.inr p) := by cases u; trivial
@[simp] theorem doubleCliqueWedgeGraph_adj_inr_inl (m : ℕ) (p : Bool × Fin (m - 1)) (u : Unit) :
    (doubleCliqueWedgeGraph m).Adj (.inr p) (.inl u) := by cases u; trivial
@[simp, grind =] theorem doubleCliqueWedgeGraph_adj_inr_inr (m : ℕ) (p q : Bool × Fin (m - 1)) :
    (doubleCliqueWedgeGraph m).Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by rfl

/-- Canonical induced graph embedding of the `b`-blade `completeGraph (Fin m)` into
`doubleCliqueWedgeGraph m`, sending `0` to `Sum.inl ()` and `j + 1` to `Sum.inr (b, j)`. -/
def doubleCliqueWedgeGraphBladeEmbedding {m : ℕ} (b : Bool) :
    completeGraph (Fin m) ↪g doubleCliqueWedgeGraph m :=
  ⟨⟨fun i ↦ if hi : i.val = 0 then .inl () else .inr (b, ⟨i.val - 1, by omega⟩), by
      intro i₁ i₂ h; dsimp only at h
      by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0 <;> simp [h1, h2, Fin.ext_iff] at h
      · exact Fin.ext (h1.trans h2.symm)
      · exact Fin.ext (by omega)⟩,
    fun {i₁ i₂} ↦ by
      change (doubleCliqueWedgeGraph m).Adj (if _ : i₁.val = 0 then _ else _)
        (if _ : i₂.val = 0 then _ else _) ↔ i₁ ≠ i₂
      by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0
      · simp [h1, h2, Fin.ext_iff]
      · simp [h1, h2, Ne.symm h2, Fin.ext_iff]
      · simp [h1, h2, Fin.ext_iff]
      · simp only [h1, h2, ↓reduceDIte, doubleCliqueWedgeGraph_adj_inr_inr, true_and, ne_eq,
          Fin.ext_iff]
        exact not_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩⟩

/-- Definitional expansion of `doubleCliqueWedgeGraphBladeEmbedding`. -/
lemma doubleCliqueWedgeGraphBladeEmbedding_def {m : ℕ} (b : Bool) (i : Fin m) :
    doubleCliqueWedgeGraphBladeEmbedding (m := m) b i =
      if hi : i.val = 0 then .inl () else .inr (b, ⟨i.val - 1, by omega⟩) := by rfl

@[simp, grind =] theorem doubleCliqueWedgeGraphBladeEmbedding_apply_zero {m : ℕ} (hm : 1 ≤ m)
    (b : Bool) : doubleCliqueWedgeGraphBladeEmbedding (m := m) b ⟨0, hm⟩ = .inl () := by
  simp [doubleCliqueWedgeGraphBladeEmbedding_def]

@[simp, grind =] theorem doubleCliqueWedgeGraphBladeEmbedding_apply_succ {m : ℕ} (hm : 1 ≤ m)
    (b : Bool) (j : Fin (m - 1)) :
    doubleCliqueWedgeGraphBladeEmbedding (m := m) b ⟨j.val + 1, by omega⟩ = .inr (b, j) := by
  simp [doubleCliqueWedgeGraphBladeEmbedding_def]

/-- The two $K_m$ blades of `doubleCliqueWedgeGraph m` (`1 ≤ m`) intersect only in `Sum.inl ()`. -/
theorem range_doubleCliqueWedgeGraphBladeEmbedding_inter {m : ℕ} (hm : 1 ≤ m) :
    Set.range (doubleCliqueWedgeGraphBladeEmbedding (m := m) false) ∩
        Set.range (doubleCliqueWedgeGraphBladeEmbedding (m := m) true) = {.inl ()} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨⟨0, hm⟩, by simp⟩, ⟨⟨0, hm⟩, by simp⟩⟩⟩
  rintro ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩
  rw [doubleCliqueWedgeGraphBladeEmbedding_def] at hi₁ hi₂
  split_ifs at hi₁ with h1
  · exact hi₁.symm
  · split_ifs at hi₂ with h2
    · exact hi₂.symm
    · exfalso; have hEq := hi₁.trans hi₂.symm; simp at hEq

/-- The apex `Sum.inl ()` of `doubleCliqueWedgeGraph m` has degree `2 * (m - 1)`. -/
theorem degree_doubleCliqueWedgeGraph_inl (m : ℕ) :
    (doubleCliqueWedgeGraph m).degree (.inl ()) = 2 * (m - 1) := by
  simpa using degree_windmill_inl (H := doubleCliqueWedgeGraph m)
    (doubleCliqueWedgeGraph_adj_inl_inl m () ()) (doubleCliqueWedgeGraph_adj_inl_inr m ())

/-- Every non-apex blade vertex `Sum.inr (b, j)` of `doubleCliqueWedgeGraph m` (`2 ≤ m`) has degree
`m - 1`. -/
theorem degree_doubleCliqueWedgeGraph_inr {m : ℕ} (hm : 2 ≤ m) (b : Bool) (j : Fin (m - 1)) :
    (doubleCliqueWedgeGraph m).degree (.inr (b, j)) = m - 1 :=
  degree_windmill_inr (H := doubleCliqueWedgeGraph m) (by omega)
    (fun p ↦ doubleCliqueWedgeGraph_adj_inr_inl m p ())
    (doubleCliqueWedgeGraph_adj_inr_inr m) b j

/-- For odd `k ≥ 3`, $H_k = \text{doubleCliqueWedgeGraph}((k + 1) / 2)$ has maximum degree
`k - 1`. -/
theorem maxDegree_doubleCliqueWedgeGraph_oddHalf {k : ℕ} (hodd : Odd k) (hk : 3 ≤ k) :
    (doubleCliqueWedgeGraph ((k + 1) / 2)).maxDegree = k - 1 := by
  obtain ⟨r, rfl⟩ := hodd
  have hm : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  rw [hm]
  refine le_antisymm ?_ ?_
  · refine (doubleCliqueWedgeGraph (r + 1)).maxDegree_le_of_forall_degree_le (2 * r + 1 - 1) ?_
    rintro (⟨⟩ | ⟨b, j⟩)
    · rw [degree_doubleCliqueWedgeGraph_inl]; omega
    · rw [degree_doubleCliqueWedgeGraph_inr (by omega) b j]; omega
  · have hdeg := degree_doubleCliqueWedgeGraph_inl (r + 1)
    have hle := (doubleCliqueWedgeGraph (r + 1)).degree_le_maxDegree (.inl ())
    omega

/-- For odd `k ≥ 3`, `Sum.inl ()` is the unique vertex of maximum degree in
$H_k = \text{doubleCliqueWedgeGraph}((k + 1) / 2)$. -/
theorem degree_doubleCliqueWedgeGraph_oddHalf_eq_maxDegree_iff {k : ℕ} (hodd : Odd k) (hk : 3 ≤ k)
    (v : Unit ⊕ (Bool × Fin ((k + 1) / 2 - 1))) :
    (doubleCliqueWedgeGraph ((k + 1) / 2)).degree v =
      (doubleCliqueWedgeGraph ((k + 1) / 2)).maxDegree ↔ v = .inl () := by
  rw [maxDegree_doubleCliqueWedgeGraph_oddHalf hodd hk]
  obtain ⟨r, rfl⟩ := hodd
  rcases v with ⟨⟨⟩⟩ | ⟨b, j⟩
  · rw [degree_doubleCliqueWedgeGraph_inl]; simp; omega
  · rw [degree_doubleCliqueWedgeGraph_inr (m := (2 * r + 1 + 1) / 2) (by omega) b j]
    simp; omega

/-- The sharpness graph $G_k$ (`oddHalfDeltaBridgeGraph k`) for odd `k ≥ 3`: two disjoint copies
(`false` and `true`) of $H_k = \text{doubleCliqueWedgeGraph}((k + 1) / 2)$ joined by a bridge edge
between their unique maximum-degree apex vertices `(false, Sum.inl ())` and
`(true, Sum.inl ())`. -/
def oddHalfDeltaBridgeGraph (k : ℕ) :
    SimpleGraph (Bool × (Unit ⊕ (Bool × Fin ((k + 1) / 2 - 1)))) where
  Adj u v :=
    (u.1 = v.1 ∧ (doubleCliqueWedgeGraph ((k + 1) / 2)).Adj u.2 v.2) ∨
      (u.1 ≠ v.1 ∧ u.2 = .inl () ∧ v.2 = .inl ())
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1.1.symm, h1.2.symm⟩)
    (fun h2 ↦ Or.inr ⟨h2.1.symm, h2.2.2, h2.2.1⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim
    (fun h1 ↦ (doubleCliqueWedgeGraph ((k + 1) / 2)).loopless.irrefl _ h1.2)
    (fun h2 ↦ h2.1 rfl)⟩

/-- Decidable adjacency on `oddHalfDeltaBridgeGraph k`. -/
instance instDecidableRelOddHalfDeltaBridgeGraph (k : ℕ) :
    DecidableRel (oddHalfDeltaBridgeGraph k).Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 = v.1 ∧ (doubleCliqueWedgeGraph ((k + 1) / 2)).Adj u.2 v.2) ∨
    (u.1 ≠ v.1 ∧ u.2 = .inl () ∧ v.2 = .inl ())))

/-- Definitional expansion of adjacency in `oddHalfDeltaBridgeGraph k`. -/
lemma oddHalfDeltaBridgeGraph_def (k : ℕ)
    (u v : Bool × (Unit ⊕ (Bool × Fin ((k + 1) / 2 - 1)))) :
    (oddHalfDeltaBridgeGraph k).Adj u v =
      ((u.1 = v.1 ∧ (doubleCliqueWedgeGraph ((k + 1) / 2)).Adj u.2 v.2) ∨
        (u.1 ≠ v.1 ∧ u.2 = .inl () ∧ v.2 = .inl ())) := by rfl

@[simp, grind =] theorem oddHalfDeltaBridgeGraph_adj {k : ℕ}
    (u v : Bool × (Unit ⊕ (Bool × Fin ((k + 1) / 2 - 1)))) :
    (oddHalfDeltaBridgeGraph k).Adj u v ↔
      (u.1 = v.1 ∧ (doubleCliqueWedgeGraph ((k + 1) / 2)).Adj u.2 v.2) ∨
        (u.1 ≠ v.1 ∧ u.2 = .inl () ∧ v.2 = .inl ()) := by rfl

/-- Canonical induced graph embedding of the `s`-copy of $H_k$ into `oddHalfDeltaBridgeGraph k`. -/
def oddHalfDeltaBridgeGraphCopyEmbedding (k : ℕ) (s : Bool) :
    doubleCliqueWedgeGraph ((k + 1) / 2) ↪g oddHalfDeltaBridgeGraph k :=
  ⟨⟨fun x ↦ (s, x), fun _ _ h ↦ (Prod.mk.inj h).2⟩, fun {x y} ↦ by
    change (oddHalfDeltaBridgeGraph k).Adj (s, x) (s, y) ↔ _; simp⟩

/-- Definitional expansion of `oddHalfDeltaBridgeGraphCopyEmbedding`. -/
lemma oddHalfDeltaBridgeGraphCopyEmbedding_def (k : ℕ) (s : Bool)
    (x : Unit ⊕ (Bool × Fin ((k + 1) / 2 - 1))) :
    oddHalfDeltaBridgeGraphCopyEmbedding k s x = (s, x) := by rfl

@[simp, grind =] theorem oddHalfDeltaBridgeGraphCopyEmbedding_apply (k : ℕ) (s : Bool)
    (x : Unit ⊕ (Bool × Fin ((k + 1) / 2 - 1))) :
    oddHalfDeltaBridgeGraphCopyEmbedding k s x = (s, x) := by rfl

/-- Canonical induced graph embedding of the `(s, b)`-blade `completeGraph (Fin ((k + 1) / 2))`
into `oddHalfDeltaBridgeGraph k`. -/
def oddHalfDeltaBridgeGraphBladeEmbedding {k : ℕ} (s b : Bool) :
    completeGraph (Fin ((k + 1) / 2)) ↪g oddHalfDeltaBridgeGraph k :=
  (doubleCliqueWedgeGraphBladeEmbedding b).trans (oddHalfDeltaBridgeGraphCopyEmbedding k s)

/-- Definitional expansion of `oddHalfDeltaBridgeGraphBladeEmbedding`. -/
lemma oddHalfDeltaBridgeGraphBladeEmbedding_def {k : ℕ} (s b : Bool) (i : Fin ((k + 1) / 2)) :
    oddHalfDeltaBridgeGraphBladeEmbedding (k := k) s b i =
      (s, doubleCliqueWedgeGraphBladeEmbedding b i) := by rfl

@[simp, grind =] theorem oddHalfDeltaBridgeGraphBladeEmbedding_apply {k : ℕ} (s b : Bool)
    (i : Fin ((k + 1) / 2)) : oddHalfDeltaBridgeGraphBladeEmbedding (k := k) s b i =
      (s, doubleCliqueWedgeGraphBladeEmbedding b i) := by rfl

/-- For every `k`, `oddHalfDeltaBridgeGraph k` is non-edgeless (witnessed by the apex bridge). -/
theorem oddHalfDeltaBridgeGraph_ne_bot {k : ℕ} : oddHalfDeltaBridgeGraph k ≠ ⊥ := fun hbot ↦ by
  have hadj : (oddHalfDeltaBridgeGraph k).Adj (false, .inl ()) (true, .inl ()) := by simp
  rw [hbot] at hadj; exact hadj

/-- For odd `k ≥ 3`, `(oddHalfDeltaBridgeGraph k).maxDegree = k`. -/
theorem maxDegree_oddHalfDeltaBridgeGraph {k : ℕ} (hodd : Odd k) (hk : 3 ≤ k) :
    (oddHalfDeltaBridgeGraph k).maxDegree = k := by
  have hdeg_inl : ∀ s : Bool, (oddHalfDeltaBridgeGraph k).degree (s, .inl ()) = k := fun s ↦ by
    rw [degree_bridgeApex_inl (fun _ _ ↦ oddHalfDeltaBridgeGraph_adj _ _) s,
      degree_doubleCliqueWedgeGraph_inl]; obtain ⟨r, rfl⟩ := hodd; omega
  refine le_antisymm ((oddHalfDeltaBridgeGraph k).maxDegree_le_of_forall_degree_le k ?_)
    ((hdeg_inl false).symm.trans_le ((oddHalfDeltaBridgeGraph k).degree_le_maxDegree _))
  rintro ⟨s, ⟨⟩ | ⟨b, j⟩⟩
  · exact (hdeg_inl s).le
  · rw [degree_bridgeApex_inr (fun _ _ ↦ oddHalfDeltaBridgeGraph_adj _ _) s (b, j)]
    obtain ⟨r, rfl⟩ := hodd; rw [degree_doubleCliqueWedgeGraph_inr (by omega) b j]; omega

/-- For odd `k ≥ 3`, `(oddHalfDeltaBridgeGraph k).chromaticNumber = ((k + 1) / 2 : ℕ)`. -/
theorem chromaticNumber_oddHalfDeltaBridgeGraph {k : ℕ} (hodd : Odd k) (hk : 3 ≤ k) :
    (oddHalfDeltaBridgeGraph k).chromaticNumber = ((k + 1) / 2 : ℕ) := by
  obtain ⟨r, rfl⟩ := hodd
  refine chromaticNumber_eq_of_embedding_completeGraph_of_colorable
    (oddHalfDeltaBridgeGraphBladeEmbedding false false) ?_
  exact (colorable_windmillBridge (I := Bool) (d := (2 * r + 1 + 1) / 2 - 1) (by omega)
    (doubleCliqueWedgeGraph_adj_inl_inl _ () ()) (doubleCliqueWedgeGraph_adj_inr_inr _)
    (fun _ _ ↦ oddHalfDeltaBridgeGraph_adj _ _)).mono (by omega)

/-- For odd `k ≥ 3`, $G_k$ attains $\chi(G_k) = \frac{\Delta(G_k) + 1}{2}$ over `ℝ`. -/
theorem chromaticNumber_real_oddHalfDeltaBridgeGraph {k : ℕ} (hodd : Odd k) (hk : 3 ≤ k) :
    ((oddHalfDeltaBridgeGraph k).chromaticNumber.toNat : ℝ) =
      ((oddHalfDeltaBridgeGraph k).maxDegree + 1 : ℝ) / 2 := by
  rw [chromaticNumber_oddHalfDeltaBridgeGraph hodd hk,
    maxDegree_oddHalfDeltaBridgeGraph hodd hk, ENat.toNat_natCast]
  obtain ⟨r, rfl⟩ := hodd; have hdiv : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  rw [hdiv]; push_cast; linarith

/-- For odd `k ≥ 3`, `chromaticVertexStability (oddHalfDeltaBridgeGraph k) = 2`. -/
theorem chromaticVertexStability_oddHalfDeltaBridgeGraph {k : ℕ} (hodd : Odd k) (hk : 3 ≤ k) :
    chromaticVertexStability (oddHalfDeltaBridgeGraph k) = 2 := by
  have hm : (k + 1) / 2 - 1 + 1 = (k + 1) / 2 := by omega
  let e : completeGraph (Fin ((k + 1) / 2 - 1 + 1)) ↪g completeGraph (Fin ((k + 1) / 2)) :=
    ⟨(finCongr hm).toEmbedding, by simp⟩
  exact chromaticVertexStability_windmillBridge (I := Bool) (d := (k + 1) / 2 - 1) (by omega) false
    (doubleCliqueWedgeGraph_adj_inr_inr _) (fun _ _ ↦ oddHalfDeltaBridgeGraph_adj _ _)
    (by rw [hm]; exact chromaticNumber_oddHalfDeltaBridgeGraph hodd hk)
    (fun s b ↦ e.trans (oddHalfDeltaBridgeGraphBladeEmbedding s b)) (fun _ _ _ ↦ rfl)

/-- For odd `k ≥ 3`, `indepChromaticVertexStability (oddHalfDeltaBridgeGraph k) = 3`. -/
theorem indepChromaticVertexStability_oddHalfDeltaBridgeGraph {k : ℕ} (hodd : Odd k)
    (hk : 3 ≤ k) : indepChromaticVertexStability (oddHalfDeltaBridgeGraph k) = 3 := by
  have hm : (k + 1) / 2 - 1 + 1 = (k + 1) / 2 := by omega
  let e : completeGraph (Fin ((k + 1) / 2 - 1 + 1)) ↪g completeGraph (Fin ((k + 1) / 2)) :=
    ⟨(finCongr hm).toEmbedding, by simp⟩
  simpa using indepChromaticVertexStability_windmillBridge (I := Bool) (d := (k + 1) / 2 - 1)
    (by omega) false (doubleCliqueWedgeGraph_adj_inl_inl _ () ())
    (doubleCliqueWedgeGraph_adj_inr_inr _) (fun _ _ ↦ oddHalfDeltaBridgeGraph_adj _ _)
    (by rw [hm]; exact chromaticNumber_oddHalfDeltaBridgeGraph hodd hk)
    (fun s b ↦ e.trans (oddHalfDeltaBridgeGraphBladeEmbedding s b)) (fun _ _ _ ↦ rfl)
    (fun s b a ↦ by
      simp only [RelEmbedding.trans_apply, oddHalfDeltaBridgeGraphBladeEmbedding_apply]
      rw [doubleCliqueWedgeGraphBladeEmbedding_def]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr ⟨_, rfl⟩)

/-- Combined invariant evaluation for $G_k$ (`Odd k`, `3 ≤ k`):
$\Delta(G_k) = k$, $\chi(G_k) = \frac{k + 1}{2} = \frac{\Delta(G_k) + 1}{2}$,
$\mathrm{vs}_\chi(G_k) = 2$, and $\mathrm{ivs}_\chi(G_k) = 3$. -/
theorem oddHalfDeltaBridgeGraph_invariants {k : ℕ} (hodd : Odd k) (hk : 3 ≤ k) :
    oddHalfDeltaBridgeGraph k ≠ ⊥ ∧
      (oddHalfDeltaBridgeGraph k).maxDegree = k ∧
      (oddHalfDeltaBridgeGraph k).chromaticNumber = ((k + 1) / 2 : ℕ) ∧
      ((oddHalfDeltaBridgeGraph k).chromaticNumber.toNat : ℝ) =
        ((oddHalfDeltaBridgeGraph k).maxDegree + 1 : ℝ) / 2 ∧
      chromaticVertexStability (oddHalfDeltaBridgeGraph k) = 2 ∧
      indepChromaticVertexStability (oddHalfDeltaBridgeGraph k) = 3 :=
  ⟨oddHalfDeltaBridgeGraph_ne_bot, maxDegree_oddHalfDeltaBridgeGraph hodd hk,
    chromaticNumber_oddHalfDeltaBridgeGraph hodd hk,
    chromaticNumber_real_oddHalfDeltaBridgeGraph hodd hk,
    chromaticVertexStability_oddHalfDeltaBridgeGraph hodd hk,
    indepChromaticVertexStability_oddHalfDeltaBridgeGraph hodd hk⟩

/-- Existence of finite non-edgeless graphs of arbitrarily large odd maximum degree satisfying
$\chi(G) = \frac{\Delta(G) + 1}{2}$ and $\mathrm{vs}_\chi(G) < \mathrm{ivs}_\chi(G)$. -/
theorem exists_chromaticNumber_eq_maxDegree_add_one_div_two_and_lt {k : ℕ} (hodd : Odd k)
    (hk : 3 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G ≠ ⊥ ∧ G.maxDegree = k ∧
        (G.chromaticNumber.toNat : ℝ) = (G.maxDegree + 1 : ℝ) / 2 ∧
        chromaticVertexStability G < indepChromaticVertexStability G := by
  refine ⟨_, inferInstance, oddHalfDeltaBridgeGraph k, inferInstance,
    oddHalfDeltaBridgeGraph_ne_bot, maxDegree_oddHalfDeltaBridgeGraph hodd hk,
    chromaticNumber_real_oddHalfDeltaBridgeGraph hodd hk, ?_⟩
  rw [chromaticVertexStability_oddHalfDeltaBridgeGraph hodd hk,
    indepChromaticVertexStability_oddHalfDeltaBridgeGraph hodd hk]
  omega

end OddHalfDeltaBridge

/-! ### 4. Unbounded Ratio Construction $G'_k$ -/

section TriangleWindmillBridge

/-- The triangle windmill graph $H'_k$ (`triangleWindmillGraph k`): `k` copies of $K_3$ sharing a
single identified apex vertex `Sum.inl ()`, with base vertices `Sum.inr (i, j)` (`i : Fin k`,
`j : Fin 2`). -/
def triangleWindmillGraph (k : ℕ) : SimpleGraph (Unit ⊕ (Fin k × Fin 2)) where
  Adj
    | .inl (), .inl () => False | .inl (), .inr _ => True
    | .inr _, .inl () => True | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by cases x <;> first | exact h | exact h.2 rfl⟩

/-- Decidable adjacency on `triangleWindmillGraph k`. -/
instance instDecidableRelTriangleWindmillGraph (k : ℕ) :
    DecidableRel (triangleWindmillGraph k).Adj := fun x y ↦
  match x, y with
  | .inl (), .inl () => inferInstanceAs (Decidable False)
  | .inl (), .inr _ => inferInstanceAs (Decidable True)
  | .inr _, .inl () => inferInstanceAs (Decidable True)
  | .inr p, .inr q => inferInstanceAs (Decidable (p.1 = q.1 ∧ p.2 ≠ q.2))

/-- Definitional expansion of adjacency in `triangleWindmillGraph k`. -/
lemma triangleWindmillGraph_def (k : ℕ) (x y : Unit ⊕ (Fin k × Fin 2)) :
    (triangleWindmillGraph k).Adj x y =
      match x, y with
      | .inl (), .inl () => False | .inl (), .inr _ => True
      | .inr _, .inl () => True | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2 := by rfl

/-- The apex vertex is not adjacent to itself in `triangleWindmillGraph k`. -/
theorem triangleWindmillGraph_adj_inl_inl (k : ℕ) (u v : Unit) :
    ¬ (triangleWindmillGraph k).Adj (.inl u) (.inl v) := by cases u; cases v; exact id
@[simp] theorem triangleWindmillGraph_adj_inl_inr (k : ℕ) (u : Unit) (p : Fin k × Fin 2) :
    (triangleWindmillGraph k).Adj (.inl u) (.inr p) := by cases u; trivial
@[simp] theorem triangleWindmillGraph_adj_inr_inl (k : ℕ) (p : Fin k × Fin 2) (u : Unit) :
    (triangleWindmillGraph k).Adj (.inr p) (.inl u) := by cases u; trivial
@[simp, grind =] theorem triangleWindmillGraph_adj_inr_inr (k : ℕ) (p q : Fin k × Fin 2) :
    (triangleWindmillGraph k).Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by rfl

/-- Canonical induced graph embedding of the `i`-th triangle `completeGraph (Fin 3)` into
`triangleWindmillGraph k`, sending `0 ↦ Sum.inl ()`, `1 ↦ Sum.inr (i, 0)`, and
`2 ↦ Sum.inr (i, 1)`. -/
def triangleWindmillGraphBladeEmbedding {k : ℕ} (i : Fin k) :
    completeGraph (Fin 3) ↪g triangleWindmillGraph k :=
  ⟨⟨fun a ↦ match a with | 0 => .inl () | 1 => .inr (i, 0) | 2 => .inr (i, 1), by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩,
    fun {a b} ↦ by
      change (triangleWindmillGraph k).Adj (match a with | 0 => _ | 1 => _ | 2 => _)
        (match b with | 0 => _ | 1 => _ | 2 => _) ↔ a ≠ b
      fin_cases a <;> fin_cases b <;> simp⟩

/-- Definitional expansion of `triangleWindmillGraphBladeEmbedding`. -/
lemma triangleWindmillGraphBladeEmbedding_def {k : ℕ} (i : Fin k) (a : Fin 3) :
    triangleWindmillGraphBladeEmbedding i a =
      match a with | 0 => .inl () | 1 => .inr (i, 0) | 2 => .inr (i, 1) := by rfl

@[simp, grind =] theorem triangleWindmillGraphBladeEmbedding_apply_zero {k : ℕ} (i : Fin k) :
    triangleWindmillGraphBladeEmbedding i 0 = .inl () := by rfl

@[simp, grind =] theorem triangleWindmillGraphBladeEmbedding_apply_one {k : ℕ} (i : Fin k) :
    triangleWindmillGraphBladeEmbedding i 1 = .inr (i, 0) := by rfl

@[simp, grind =] theorem triangleWindmillGraphBladeEmbedding_apply_two {k : ℕ} (i : Fin k) :
    triangleWindmillGraphBladeEmbedding i 2 = .inr (i, 1) := by rfl

/-- Distinct triangle blades `i₁ ≠ i₂` in `triangleWindmillGraph k` intersect solely in
`Sum.inl ()`. -/
theorem range_triangleWindmillGraphBladeEmbedding_inter_of_ne {k : ℕ} {i₁ i₂ : Fin k}
    (hi : i₁ ≠ i₂) :
    Set.range (triangleWindmillGraphBladeEmbedding i₁) ∩
        Set.range (triangleWindmillGraphBladeEmbedding i₂) = {.inl ()} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
  rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
  fin_cases a <;> fin_cases b <;> simp_all [triangleWindmillGraphBladeEmbedding_def]

/-- The apex `Sum.inl ()` in `triangleWindmillGraph k` has degree `2 * k`. -/
theorem degree_triangleWindmillGraph_inl (k : ℕ) :
    (triangleWindmillGraph k).degree (.inl ()) = 2 * k := by
  rw [degree_windmill_inl (H := triangleWindmillGraph k)
    (triangleWindmillGraph_adj_inl_inl k () ()) (triangleWindmillGraph_adj_inl_inr k ()),
    Fintype.card_fin, Nat.mul_comm]

/-- Every non-apex triangle vertex `Sum.inr (i, j)` in `triangleWindmillGraph k` has degree `2`. -/
theorem degree_triangleWindmillGraph_inr {k : ℕ} (i : Fin k) (j : Fin 2) :
    (triangleWindmillGraph k).degree (.inr (i, j)) = 2 :=
  degree_windmill_inr (H := triangleWindmillGraph k) (by omega)
    (fun p ↦ triangleWindmillGraph_adj_inr_inl k p ())
    (triangleWindmillGraph_adj_inr_inr k) i j

/-- For `1 ≤ k`, `(triangleWindmillGraph k).maxDegree = 2 * k`. -/
theorem maxDegree_triangleWindmillGraph {k : ℕ} (hk : 1 ≤ k) :
    (triangleWindmillGraph k).maxDegree = 2 * k := by
  refine le_antisymm ?_ ?_
  · refine (triangleWindmillGraph k).maxDegree_le_of_forall_degree_le (2 * k) fun v ↦ ?_
    rcases v with ⟨⟩ | ⟨i, j⟩
    · exact (degree_triangleWindmillGraph_inl k).le
    · rw [degree_triangleWindmillGraph_inr i j]; omega
  · exact (degree_triangleWindmillGraph_inl k).symm.trans_le
      ((triangleWindmillGraph k).degree_le_maxDegree (.inl ()))

/-- For `2 ≤ k`, `Sum.inl ()` is the unique vertex of maximum degree `2 * k` in
`triangleWindmillGraph k`. -/
theorem degree_triangleWindmillGraph_eq_maxDegree_iff {k : ℕ} (hk : 2 ≤ k)
    (v : Unit ⊕ (Fin k × Fin 2)) :
    (triangleWindmillGraph k).degree v = (triangleWindmillGraph k).maxDegree ↔ v = .inl () := by
  rw [maxDegree_triangleWindmillGraph (by omega)]
  rcases v with ⟨⟨⟩⟩ | ⟨i, j⟩
  · rw [degree_triangleWindmillGraph_inl]; simp
  · rw [degree_triangleWindmillGraph_inr i j]; simp; omega

/-- The unbounded-ratio graph $G'_k$ (`triangleWindmillBridgeGraph k`): two disjoint copies
(`false` and `true`) of $H'_k = \text{triangleWindmillGraph } k$ joined by an edge between their
maximum-degree apex vertices `(false, Sum.inl ())` and `(true, Sum.inl ())`. -/
def triangleWindmillBridgeGraph (k : ℕ) :
    SimpleGraph (Bool × (Unit ⊕ (Fin k × Fin 2))) where
  Adj u v :=
    (u.1 = v.1 ∧ (triangleWindmillGraph k).Adj u.2 v.2) ∨
      (u.1 ≠ v.1 ∧ u.2 = .inl () ∧ v.2 = .inl ())
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1.1.symm, h1.2.symm⟩)
    (fun h2 ↦ Or.inr ⟨h2.1.symm, h2.2.2, h2.2.1⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim
    (fun h1 ↦ (triangleWindmillGraph k).loopless.irrefl _ h1.2)
    (fun h2 ↦ h2.1 rfl)⟩

/-- Decidable adjacency on `triangleWindmillBridgeGraph k`. -/
instance instDecidableRelTriangleWindmillBridgeGraph (k : ℕ) :
    DecidableRel (triangleWindmillBridgeGraph k).Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 = v.1 ∧ (triangleWindmillGraph k).Adj u.2 v.2) ∨
    (u.1 ≠ v.1 ∧ u.2 = .inl () ∧ v.2 = .inl ())))

/-- Definitional expansion of adjacency in `triangleWindmillBridgeGraph k`. -/
lemma triangleWindmillBridgeGraph_def (k : ℕ) (u v : Bool × (Unit ⊕ (Fin k × Fin 2))) :
    (triangleWindmillBridgeGraph k).Adj u v =
      ((u.1 = v.1 ∧ (triangleWindmillGraph k).Adj u.2 v.2) ∨
        (u.1 ≠ v.1 ∧ u.2 = .inl () ∧ v.2 = .inl ())) := by rfl

@[simp, grind =] theorem triangleWindmillBridgeGraph_adj {k : ℕ}
    (u v : Bool × (Unit ⊕ (Fin k × Fin 2))) :
    (triangleWindmillBridgeGraph k).Adj u v ↔
      (u.1 = v.1 ∧ (triangleWindmillGraph k).Adj u.2 v.2) ∨
        (u.1 ≠ v.1 ∧ u.2 = .inl () ∧ v.2 = .inl ()) := by rfl

/-- Canonical induced graph embedding of the `s`-copy of $H'_k$ into
`triangleWindmillBridgeGraph k`. -/
def triangleWindmillBridgeGraphCopyEmbedding (k : ℕ) (s : Bool) :
    triangleWindmillGraph k ↪g triangleWindmillBridgeGraph k :=
  ⟨⟨fun x ↦ (s, x), fun _ _ h ↦ (Prod.mk.inj h).2⟩, fun {x y} ↦ by
    change (triangleWindmillBridgeGraph k).Adj (s, x) (s, y) ↔ _; simp⟩

/-- Definitional expansion of `triangleWindmillBridgeGraphCopyEmbedding`. -/
lemma triangleWindmillBridgeGraphCopyEmbedding_def (k : ℕ) (s : Bool)
    (x : Unit ⊕ (Fin k × Fin 2)) :
    triangleWindmillBridgeGraphCopyEmbedding k s x = (s, x) := by rfl

@[simp, grind =] theorem triangleWindmillBridgeGraphCopyEmbedding_apply (k : ℕ) (s : Bool)
    (x : Unit ⊕ (Fin k × Fin 2)) :
    triangleWindmillBridgeGraphCopyEmbedding k s x = (s, x) := by rfl

/-- Canonical induced graph embedding of the `(s, i)`-triangle `completeGraph (Fin 3)` into
`triangleWindmillBridgeGraph k`. -/
def triangleWindmillBridgeGraphBladeEmbedding {k : ℕ} (s : Bool) (i : Fin k) :
    completeGraph (Fin 3) ↪g triangleWindmillBridgeGraph k :=
  (triangleWindmillGraphBladeEmbedding i).trans (triangleWindmillBridgeGraphCopyEmbedding k s)

/-- Definitional expansion of `triangleWindmillBridgeGraphBladeEmbedding`. -/
lemma triangleWindmillBridgeGraphBladeEmbedding_def {k : ℕ} (s : Bool) (i : Fin k) (a : Fin 3) :
    triangleWindmillBridgeGraphBladeEmbedding s i a =
      (s, triangleWindmillGraphBladeEmbedding i a) := by rfl

@[simp, grind =] theorem triangleWindmillBridgeGraphBladeEmbedding_apply {k : ℕ} (s : Bool)
    (i : Fin k) (a : Fin 3) : triangleWindmillBridgeGraphBladeEmbedding s i a =
      (s, triangleWindmillGraphBladeEmbedding i a) := by rfl

/-- For every `k`, `triangleWindmillBridgeGraph k` is non-edgeless. -/
theorem triangleWindmillBridgeGraph_ne_bot {k : ℕ} : triangleWindmillBridgeGraph k ≠ ⊥ :=
  fun hbot ↦ by
    have hadj : (triangleWindmillBridgeGraph k).Adj (false, .inl ()) (true, .inl ()) := by simp
    rw [hbot] at hadj; exact hadj

/-- For every `k`, `(triangleWindmillBridgeGraph k).maxDegree = 2 * k + 1`. -/
theorem maxDegree_triangleWindmillBridgeGraph {k : ℕ} :
    (triangleWindmillBridgeGraph k).maxDegree = 2 * k + 1 := by
  have hdeg_inl : ∀ s : Bool, (triangleWindmillBridgeGraph k).degree (s, .inl ()) = 2 * k + 1 :=
    fun s ↦ by
      rw [degree_bridgeApex_inl (fun _ _ ↦ triangleWindmillBridgeGraph_adj _ _) s,
        degree_triangleWindmillGraph_inl]
  refine le_antisymm ((triangleWindmillBridgeGraph k).maxDegree_le_of_forall_degree_le _ ?_)
    ((hdeg_inl false).symm.trans_le ((triangleWindmillBridgeGraph k).degree_le_maxDegree _))
  rintro ⟨s, ⟨⟩ | p⟩
  · exact (hdeg_inl s).le
  · rw [degree_bridgeApex_inr (fun _ _ ↦ triangleWindmillBridgeGraph_adj _ _) s p,
      degree_triangleWindmillGraph_inr p.1 p.2]; have := p.1.isLt; omega

/-- For `1 ≤ k`, `(triangleWindmillBridgeGraph k).chromaticNumber = 3`. -/
theorem chromaticNumber_triangleWindmillBridgeGraph {k : ℕ} (hk : 1 ≤ k) :
    (triangleWindmillBridgeGraph k).chromaticNumber = 3 :=
  chromaticNumber_eq_of_embedding_completeGraph_of_colorable
    (triangleWindmillBridgeGraphBladeEmbedding false ⟨0, hk⟩)
    (colorable_windmillBridge (I := Fin k) (d := 2) (by omega)
      (triangleWindmillGraph_adj_inl_inl k () ()) (triangleWindmillGraph_adj_inr_inr k)
      (fun _ _ ↦ triangleWindmillBridgeGraph_adj _ _))

/-- For `1 ≤ k`, `chromaticVertexStability (triangleWindmillBridgeGraph k) = 2`. -/
theorem chromaticVertexStability_triangleWindmillBridgeGraph {k : ℕ} (hk : 1 ≤ k) :
    chromaticVertexStability (triangleWindmillBridgeGraph k) = 2 :=
  chromaticVertexStability_windmillBridge (I := Fin k) (d := 2) (by omega) ⟨0, hk⟩
    (triangleWindmillGraph_adj_inr_inr k) (fun _ _ ↦ triangleWindmillBridgeGraph_adj _ _)
    (chromaticNumber_triangleWindmillBridgeGraph hk)
    triangleWindmillBridgeGraphBladeEmbedding (fun _ _ _ ↦ rfl)

/-- For `1 ≤ k`, `indepChromaticVertexStability (triangleWindmillBridgeGraph k) = k + 1`. -/
theorem indepChromaticVertexStability_triangleWindmillBridgeGraph {k : ℕ} (hk : 1 ≤ k) :
    indepChromaticVertexStability (triangleWindmillBridgeGraph k) = k + 1 := by
  simpa using indepChromaticVertexStability_windmillBridge (I := Fin k) (d := 2) (by omega) ⟨0, hk⟩
    (triangleWindmillGraph_adj_inl_inl k () ()) (triangleWindmillGraph_adj_inr_inr k)
    (fun _ _ ↦ triangleWindmillBridgeGraph_adj _ _)
    (chromaticNumber_triangleWindmillBridgeGraph hk)
    triangleWindmillBridgeGraphBladeEmbedding (fun _ _ _ ↦ rfl)
    (fun _ _ a ↦ by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩)

/-- Combined invariant evaluation for $G'_k$ (`1 ≤ k`):
$\Delta(G'_k) = 2k + 1$, $\chi(G'_k) = 3$, $\mathrm{vs}_\chi(G'_k) = 2$, and
$\mathrm{ivs}_\chi(G'_k) = k + 1$. -/
theorem triangleWindmillBridgeGraph_invariants {k : ℕ} (hk : 1 ≤ k) :
    triangleWindmillBridgeGraph k ≠ ⊥ ∧
      (triangleWindmillBridgeGraph k).maxDegree = 2 * k + 1 ∧
      (triangleWindmillBridgeGraph k).chromaticNumber = 3 ∧
      chromaticVertexStability (triangleWindmillBridgeGraph k) = 2 ∧
      indepChromaticVertexStability (triangleWindmillBridgeGraph k) = k + 1 :=
  ⟨triangleWindmillBridgeGraph_ne_bot, maxDegree_triangleWindmillBridgeGraph,
    chromaticNumber_triangleWindmillBridgeGraph hk,
    chromaticVertexStability_triangleWindmillBridgeGraph hk,
    indepChromaticVertexStability_triangleWindmillBridgeGraph hk⟩

/-- For every natural number `r`, there exists a finite simple graph `G` with at least one edge
such that $\mathrm{vs}_\chi(G) > 0$ and
$\frac{\mathrm{ivs}_\chi(G)}{\mathrm{vs}_\chi(G)} > r$. -/
theorem exists_indepChromaticVertexStability_div_gt (r : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G ≠ ⊥ ∧ 0 < chromaticVertexStability G ∧
        (r : ℝ) < (indepChromaticVertexStability G : ℝ) / (chromaticVertexStability G : ℝ) := by
  let k : ℕ := 2 * r + 2
  have hk : 1 ≤ k := by omega
  refine ⟨_, inferInstance, triangleWindmillBridgeGraph k, triangleWindmillBridgeGraph_ne_bot,
    by rw [chromaticVertexStability_triangleWindmillBridgeGraph hk]; omega, ?_⟩
  rw [chromaticVertexStability_triangleWindmillBridgeGraph hk,
    indepChromaticVertexStability_triangleWindmillBridgeGraph hk]
  dsimp only [k]; push_cast; linarith

end TriangleWindmillBridge

end Papers.arxiv_2108_12994
