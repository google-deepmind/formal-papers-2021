module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Geneson, Eunjeong Yi, "The distance-k
   dimension of graphs", arXiv:2106.08303v2, https://arxiv.org/abs/2106.08303. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceKMetric
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Characterizing Graphs by Their Distance-$k$ Dimension
Formalization of Section 3 of Jesse Geneson and Eunjeong Yi, *"The distance-$k$ dimension of
graphs"* (`arXiv:2106.08303v2`, lines 263--346):
* Adjacency-dimension hierarchy (`bitBipartiteGraph`, `IsInBitFamily`, `IsInAdimClass`, `adimch`).
* Extremal characterizations (`dim_characterization` (a),(c), `adj_characterization`,
  `kdim_characterization`) at $\dim_k(G) = 1$ ($k \ge 1$) and $\dim_k(G) = n - 1$.
* Near-extremal characterizations (`dim_characterization` (b), `n2charj2`, `n2charj1`) at
  $\dim_k(G) = n - 2$ ($n \ge 4$, $k \ge 2$ vs. $k = 1$).
## Formalization Notes
Theorem 3.3 (`\label{adimch}`, `main.tex`, lines 284--288, `arXiv:2106.08303v2`) omits a
nontriviality condition, yet $K_1 \in \mathcal{H}_1 \setminus \mathcal{H}_0$ has $\dim_1(K_1) = 0$.
Accordingly `adimch` takes `[Nontrivial V]`; see `ErrataCounterexamples.lean` and
`README.md#formalization-notes`.
-/
@[expose] public section
namespace Papers.arxiv_2106_08303
open SimpleGraph
/-! ### 1. Adjacency Dimension Structural Hierarchy (`adimch`) -/
section AdimHierarchy

/-- The graph $B(G_1, G_2)$ on `Fin j ⊕ (Fin j → Bool)` obtained from `G₁` on `Fin j` and `G₂` on
`Fin j → Bool` by joining `Sum.inl i` to `Sum.inr b` iff `b i = true`. -/
def bitBipartiteGraph {j : ℕ} (G₁ : SimpleGraph (Fin j))
    (G₂ : SimpleGraph (Fin j → Bool)) : SimpleGraph (Fin j ⊕ (Fin j → Bool)) where
  Adj | .inl i, .inl i' => G₁.Adj i i' | .inr b, .inr b' => G₂.Adj b b'
      | .inl i, .inr b => b i = true   | .inr b, .inl i => b i = true
  symm.symm | Sum.inl _, Sum.inl _ => fun h ↦ G₁.adj_symm h
            | Sum.inr _, Sum.inr _ => fun h ↦ G₂.adj_symm h
            | Sum.inl _, Sum.inr _ => fun h ↦ h | Sum.inr _, Sum.inl _ => fun h ↦ h
  loopless := ⟨fun | .inl i => G₁.loopless.irrefl i | .inr b => G₂.loopless.irrefl b⟩

theorem bitBipartiteGraph_def {j : ℕ} (G₁ : SimpleGraph (Fin j))
    (G₂ : SimpleGraph (Fin j → Bool)) (x y : Fin j ⊕ (Fin j → Bool)) :
    (bitBipartiteGraph G₁ G₂).Adj x y ↔ match x, y with
      | .inl i, .inl i' => G₁.Adj i i' | .inr b, .inr b' => G₂.Adj b b'
      | .inl i, .inr b => b i = true | .inr b, .inl i => b i = true := Iff.rfl

@[simp] theorem bitBipartiteGraph_adj_inl {j : ℕ} (G₁ : SimpleGraph (Fin j))
    (G₂ : SimpleGraph (Fin j → Bool)) (i i' : Fin j) :
    (bitBipartiteGraph G₁ G₂).Adj (.inl i) (.inl i') ↔ G₁.Adj i i' := Iff.rfl
@[simp] theorem bitBipartiteGraph_adj_inr {j : ℕ} (G₁ : SimpleGraph (Fin j))
    (G₂ : SimpleGraph (Fin j → Bool)) (b b' : Fin j → Bool) :
    (bitBipartiteGraph G₁ G₂).Adj (.inr b) (.inr b') ↔ G₂.Adj b b' := Iff.rfl
@[simp] theorem bitBipartiteGraph_adj_inl_inr {j : ℕ} (G₁ : SimpleGraph (Fin j))
    (G₂ : SimpleGraph (Fin j → Bool)) (i : Fin j) (b : Fin j → Bool) :
    (bitBipartiteGraph G₁ G₂).Adj (.inl i) (.inr b) ↔ b i = true := Iff.rfl
@[simp] theorem bitBipartiteGraph_adj_inr_inl {j : ℕ} (G₁ : SimpleGraph (Fin j))
    (G₂ : SimpleGraph (Fin j → Bool)) (b : Fin j → Bool) (i : Fin j) :
    (bitBipartiteGraph G₁ G₂).Adj (.inr b) (.inl i) ↔ b i = true := Iff.rfl

/-- `G` belongs to $\mathcal{B}(G_1, G_2)$ if it is isomorphic to an induced subgraph of
`bitBipartiteGraph G₁ G₂` containing every vertex `Sum.inl i` of `G₁`. -/
def IsInBitFamily {V : Type*} (j : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (G₁ : SimpleGraph (Fin j)) (G₂ : SimpleGraph (Fin j → Bool))
    (U : Set (Fin j ⊕ (Fin j → Bool))),
    (∀ i : Fin j, Sum.inl i ∈ U) ∧ Nonempty (G ≃g (bitBipartiteGraph G₁ G₂).induce U)

theorem isInBitFamily_def {V : Type*} (j : ℕ) (G : SimpleGraph V) :
    IsInBitFamily j G ↔ ∃ (G₁ : SimpleGraph (Fin j)) (G₂ : SimpleGraph (Fin j → Bool))
      (U : Set (Fin j ⊕ (Fin j → Bool))),
      (∀ i : Fin j, Sum.inl i ∈ U) ∧ Nonempty (G ≃g (bitBipartiteGraph G₁ G₂).induce U) := Iff.rfl

theorem Iso.isInBitFamily_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (j : ℕ) : IsInBitFamily j H ↔ IsInBitFamily j G :=
  ⟨fun ⟨G₁, G₂, U, hU, ⟨e⟩⟩ ↦ ⟨G₁, G₂, U, hU, ⟨f.trans e⟩⟩,
   fun ⟨G₁, G₂, U, hU, ⟨e⟩⟩ ↦ ⟨G₁, G₂, U, hU, ⟨f.symm.trans e⟩⟩⟩

/-- The class $\mathcal{H}_\beta$ (empty for `β = 0`, and $\bigcup_{1 \le j \le \beta}
\mathcal{B}(G_1, G_2)$ for `β ≥ 1`). -/
def IsInAdimClass {V : Type*} (β : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ j ∈ Finset.Icc 1 β, IsInBitFamily j G

theorem isInAdimClass_def {V : Type*} (β : ℕ) (G : SimpleGraph V) :
    IsInAdimClass β G ↔ ∃ j ∈ Finset.Icc 1 β, IsInBitFamily j G := Iff.rfl

@[simp] theorem isInAdimClass_zero {V : Type*} (G : SimpleGraph V) : ¬ IsInAdimClass 0 G := by
  rw [isInAdimClass_def]; simp

theorem Iso.isInAdimClass_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (β : ℕ) : IsInAdimClass β H ↔ IsInAdimClass β G := by
  simp only [isInAdimClass_def, Iso.isInBitFamily_iff f]

private lemma edistK_one_eq_one_iff {V : Type*} {G : SimpleGraph V} {v x : V} (hvx : v ≠ x) :
    G.edistK 1 v x = 1 ↔ G.Adj v x := by
  rw [edistK_def]
  refine ⟨fun h ↦ edist_eq_one_iff_adj.mp (le_antisymm ?_
      (Order.one_le_iff_pos.mpr (edist_pos_of_ne hvx))),
    fun hadj ↦ by rw [edist_eq_one_iff_adj.mpr hadj]; norm_num⟩
  rcases le_total (G.edist v x) ((1 + 1 : ℕ) : ℕ∞) with hle | hge
  · rw [min_eq_left hle] at h; exact le_of_eq h
  · rw [min_eq_right hge] at h; norm_num at h

private lemma edistK_one_eq_two_of_ne_of_not_adj {V : Type*} {G : SimpleGraph V} {v x : V}
    (hvx : v ≠ x) (hnadj : ¬ G.Adj v x) : G.edistK 1 v x = 2 := by
  rw [edistK_def]
  exact min_eq_right (le_of_not_gt fun hlt ↦ hnadj (edist_eq_one_iff_adj.mp
    (le_antisymm (Order.le_of_lt_add_one hlt) (Order.one_le_iff_pos.mpr (edist_pos_of_ne hvx)))))

private lemma isInBitFamily_of_isDistKResolvingSet_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsDistKResolvingSet 1 (S : Set V)) :
    IsInBitFamily S.card G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let j := S.card
  let eS : Fin j ≃ S := (finCongr (Fintype.card_coe S).symm).trans (Fintype.equivFin S).symm
  let G₁ : SimpleGraph (Fin j) := G.comap (fun i ↦ (eS i : V))
  let code (x : V) : Fin j → Bool := fun i ↦ decide (G.Adj (eS i : V) x)
  have hcode_inj : Set.InjOn code ((Finset.univ \ S : Finset V) : Set V) := fun x hx y hy hxy ↦ by
    by_contra hne; obtain ⟨v, hvS, hdiff⟩ := hS hne
    obtain ⟨i, hi⟩ := eS.surjective ⟨v, Finset.mem_coe.mp hvS⟩
    have hiv : (eS i : V) = v := congrArg Subtype.val hi
    have hxv : v ≠ x := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2 (h ▸ hvS)
    have hyv : v ≠ y := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_coe.mp hy)).2 (h ▸ hvS)
    have hbi : decide (G.Adj v x) = decide (G.Adj v y) := by
      have := congrFun hxy i; simpa [code, hiv] using this
    by_cases hadjx : G.Adj v x
    · exact hdiff (((edistK_one_eq_one_iff hxv).mpr hadjx).trans
        ((edistK_one_eq_one_iff hyv).mpr (by simpa [hadjx] using hbi)).symm)
    · exact hdiff ((edistK_one_eq_two_of_ne_of_not_adj hxv hadjx).trans
        (edistK_one_eq_two_of_ne_of_not_adj hyv (by simpa [hadjx] using hbi)).symm)
  let B₀ : Finset (Fin j → Bool) := (Finset.univ \ S).image code
  have hex_pre (b : B₀) : ∃ x ∈ Finset.univ \ S, code x = b.1 := Finset.mem_image.mp b.2
  let invB (b : B₀) : V := (hex_pre b).choose
  have hinvB_left {x : V} (hx : x ∈ Finset.univ \ S) :
      invB ⟨code x, Finset.mem_image_of_mem code hx⟩ = x := hcode_inj
    (Finset.mem_coe.mpr (hex_pre _).choose_spec.1) (Finset.mem_coe.mpr hx) (hex_pre _).choose_spec.2
  let G₂ : SimpleGraph (Fin j → Bool) :=
    { Adj := fun b b' ↦ ∃ (hb : b ∈ B₀) (hb' : b' ∈ B₀), G.Adj (invB ⟨b, hb⟩) (invB ⟨b', hb'⟩)
      symm.symm := fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, G.adj_symm h3⟩
      loopless := ⟨fun _ ⟨_, _, h3⟩ ↦ G.loopless.irrefl _ h3⟩ }
  let U : Set (Fin j ⊕ (Fin j → Bool)) := Set.range Sum.inl ∪ (Sum.inr '' (B₀ : Set (Fin j → Bool)))
  have hb_mem {z : Fin j ⊕ (Fin j → Bool)} {b : Fin j → Bool} (hu : z ∈ U) (hz : z = .inr b) :
      b ∈ B₀ := by
    rcases hu with ⟨i, hi⟩ | ⟨b', hb', hb_eq⟩
    · cases hz ▸ hi
    · exact Sum.inr.inj (hz ▸ hb_eq) ▸ hb'
  let fwd (x : V) : U :=
    if hx : x ∈ S then ⟨.inl (eS.symm ⟨x, hx⟩), .inl ⟨_, rfl⟩⟩
    else ⟨.inr (code x), .inr ⟨code x, Finset.mem_image_of_mem code
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩), rfl⟩⟩
  have hfwd_in {x : V} (hx : x ∈ S) : (fwd x).1 = .inl (eS.symm ⟨x, hx⟩) := by simp [fwd, hx]
  have hfwd_out {x : V} (hx : x ∉ S) : (fwd x).1 = .inr (code x) := by simp [fwd, hx]
  let bwd (u : U) : V := match h : u.1 with
    | .inl i => (eS i : V) | .inr b => invB ⟨b, hb_mem u.2 h⟩
  refine ⟨G₁, G₂, U, fun i ↦ .inl ⟨i, rfl⟩, ⟨{
    toEquiv := {
      toFun := fwd, invFun := bwd
      left_inv := fun x ↦ by
        by_cases hx : x ∈ S; · simp [fwd, bwd, hx]
        · simp [fwd, bwd, hx, hinvB_left (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)]
      right_inv := fun ⟨z, hu⟩ ↦ Subtype.ext <| by
        rcases z with i | b; · simpa [bwd] using hfwd_in (eS i).2
        · change (fwd (invB ⟨b, hb_mem hu rfl⟩)).1 = .inr b
          rw [hfwd_out (Finset.mem_sdiff.mp (hex_pre ⟨b, hb_mem hu rfl⟩).choose_spec.1).2,
            (hex_pre ⟨b, hb_mem hu rfl⟩).choose_spec.2] }
    map_rel_iff' := fun {x y} ↦ by
      change (bitBipartiteGraph G₁ G₂).Adj (fwd x).1 (fwd y).1 ↔ G.Adj x y
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · simp [hfwd_in hx, hfwd_in hy, G₁]
      · simp [hfwd_in hx, hfwd_out hy, code]
      · simp [hfwd_out hx, hfwd_in hy, code, adj_comm]
      · have hxs := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        have hys := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
        simp only [hfwd_out hx, hfwd_out hy, bitBipartiteGraph_adj_inr, G₂]
        exact ⟨fun ⟨_, _, h⟩ ↦ by rwa [hinvB_left hxs, hinvB_left hys] at h,
          fun h ↦ ⟨Finset.mem_image_of_mem code hxs, Finset.mem_image_of_mem code hys,
            by rwa [hinvB_left hxs, hinvB_left hys]⟩⟩ }⟩⟩

private lemma distKDim_one_le_of_isInBitFamily {V : Type*} {j : ℕ} {G : SimpleGraph V}
    (h : IsInBitFamily j G) : G.distKDim 1 ≤ j := by
  obtain ⟨G₁, G₂, U, hU, ⟨e⟩⟩ := h; rw [Iso.distKDim_eq e]
  let H := (bitBipartiteGraph G₁ G₂).induce U
  let S : Finset U := Finset.univ.image fun i : Fin j ↦ (⟨.inl i, hU i⟩ : U)
  have hmem (i : Fin j) : (⟨.inl i, hU i⟩ : U) ∈ (S : Set U) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hgen : H.IsDistKResolvingSet 1 (S : Set U) := fun x y hxy ↦ by
    rcases x with ⟨i | bx, hux⟩
    · exact ⟨⟨.inl i, hux⟩, hmem i, fun heq ↦ by
        simp only [edistK_self] at heq; exact hxy ((H.edistK_eq_zero_iff 1).mp heq.symm)⟩
    · rcases y with ⟨j' | by_, huy⟩
      · exact ⟨⟨.inl j', huy⟩, hmem j', fun heq ↦ by
          simp only [edistK_self] at heq
          cases congrArg Subtype.val ((H.edistK_eq_zero_iff 1).mp heq)⟩
      · obtain ⟨i, hi⟩ : ∃ i : Fin j, bx i ≠ by_ i := by
          by_contra hall; push Not at hall; exact hxy (Subtype.ext (congrArg Sum.inr (funext hall)))
        let v : U := ⟨.inl i, hU i⟩
        have hvx : v ≠ ⟨.inr bx, hux⟩ := fun h' ↦ by cases congrArg Subtype.val h'
        have hvy : v ≠ ⟨.inr by_, huy⟩ := fun h' ↦ by cases congrArg Subtype.val h'
        refine ⟨v, hmem i, fun heq ↦ ?_⟩
        cases hbx_i : bx i <;> cases hby_i : by_ i <;> simp_all
        · rw [edistK_one_eq_two_of_ne_of_not_adj hvx (by simp [H, v, hbx_i]),
            (edistK_one_eq_one_iff hvy).mpr (by simp [H, v, hby_i])] at heq; norm_num at heq
        · rw [(edistK_one_eq_one_iff hvx).mpr (by simp [H, v, hbx_i]),
            edistK_one_eq_two_of_ne_of_not_adj hvy (by simp [H, v, hby_i])] at heq; norm_num at heq
  exact (distKDim_le_of_isDistKResolvingSet hgen).trans (Finset.card_image_le.trans (by simp))

/-- Characterization of nontrivial finite graphs (`[Nontrivial V]`, excluding `K_1` where
`distKDim 1 = 0`; see `## Source discrepancies`) with distance-`1` dimension `β ≥ 1` via
$\mathcal{H}_\beta \setminus \mathcal{H}_{\beta-1}$. -/
theorem adimch {V : Type*} [Finite V] [Nontrivial V] (G : SimpleGraph V) {β : ℕ} (hβ : 1 ≤ β) :
    G.distKDim 1 = β ↔ IsInAdimClass β G ∧ ¬ IsInAdimClass (β - 1) G := by
  refine ⟨fun hdim ↦ ?_, fun ⟨⟨j, hj, hbit⟩, hnot⟩ ↦ ?_⟩
  · obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_distKDim 1
    refine ⟨⟨β, Finset.mem_Icc.mpr ⟨hβ, le_rfl⟩,
      hdim ▸ hcard ▸ isInBitFamily_of_isDistKResolvingSet_one hS⟩, fun ⟨j, hj, hbitj⟩ ↦ ?_⟩
    have := Finset.mem_Icc.mp hj; have := distKDim_one_le_of_isInBitFamily hbitj; omega
  · have := Finset.mem_Icc.mp hj
    have := (distKDim_one_le_of_isInBitFamily hbit).trans (Finset.mem_Icc.mp hj).2
    obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_distKDim 1
    have : β - 1 < G.distKDim 1 := by_contra fun hle ↦ hnot
      ⟨G.distKDim 1, Finset.mem_Icc.mpr ⟨G.one_le_distKDim_of_nontrivial 1, by omega⟩,
        hcard ▸ isInBitFamily_of_isDistKResolvingSet_one hS⟩
    omega

end AdimHierarchy

/-! ### 2. Path Graphs, Complete Graphs, `adj_characterization`, and `kdim_characterization` -/

section ExtremalCharacterizations

private lemma pathGraph_walk_abs_le {n : ℕ} {x y : Fin n} (p : (pathGraph n).Walk x y) :
    Int.natAbs ((x : ℤ) - (y : ℤ)) ≤ p.length := by
  induction p with | nil => simp | @cons _ _ _ hab _ ih => rw [pathGraph_adj] at hab; simp; omega

private lemma exists_pathGraph_walk_of_le {n : ℕ} : ∀ (d : ℕ) (x y : Fin n),
    (x : ℕ) ≤ (y : ℕ) → (y : ℕ) - (x : ℕ) = d → ∃ p : (pathGraph n).Walk x y, p.length = d
  | 0, x, y, hxy, hd => by obtain rfl : x = y := Fin.ext (by omega); exact ⟨.nil, rfl⟩
  | d + 1, x, y, hxy, hd =>
    have hx : (x : ℕ) + 1 < n := by have := x.2; omega
    let ⟨q, hq⟩ := exists_pathGraph_walk_of_le d ⟨(x : ℕ) + 1, hx⟩ y
      (by dsimp; omega) (by dsimp; omega)
    ⟨.cons (pathGraph_adj.mpr (.inl rfl)) q, by simp [hq]⟩

private lemma pathGraph_dist_eq {n : ℕ} (x y : Fin n) :
    (pathGraph n).dist x y = Int.natAbs ((x : ℤ) - (y : ℤ)) := by
  refine le_antisymm ?_ ?_
  · rcases le_total (x : ℕ) (y : ℕ) with hxy | hyx
    · obtain ⟨p, hp⟩ := exists_pathGraph_walk_of_le ((y : ℕ) - (x : ℕ)) x y hxy rfl
      exact (dist_le p).trans (by omega)
    · obtain ⟨p, hp⟩ := exists_pathGraph_walk_of_le ((x : ℕ) - (y : ℕ)) y x hyx rfl
      rw [(pathGraph n).dist_comm]; exact (dist_le p).trans (by omega)
  · obtain ⟨p, hp⟩ := (connected_pathGraph.mpr (Fin.pos x).ne').exists_walk_length_eq_dist x y
    rw [← hp]; exact pathGraph_walk_abs_le p

private lemma pathGraph_distKDim_eq_one_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (pathGraph n).distKDim k = 1 ↔ n ≤ k + 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  refine ⟨fun hdim ↦ ?_, fun hle ↦ le_antisymm ?_ ((pathGraph n).one_le_distKDim_of_nontrivial k)⟩
  · obtain ⟨S, hcard, hS⟩ := (pathGraph n).exists_finset_card_eq_distKDim k
    rw [hdim] at hcard; obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [hconn.isDistKResolvingSet_iff_dist] at hS; by_contra hgt; push Not at hgt
    have hcontra (x y : Fin n) (hxy : x ≠ y)
        (heq : min ((pathGraph n).dist v x) (k + 1) = min ((pathGraph n).dist v y) (k + 1)) :
        False := by
      obtain ⟨w, hw, hdiff⟩ := hS hxy
      exact hdiff ((Finset.mem_singleton.mp (Finset.mem_coe.mp hw)) ▸ heq)
    by_cases hv0 : v.val = 0
    · exact hcontra ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
        (by simp [pathGraph_dist_eq, hv0]; omega)
    · by_cases hvn : v.val = n - 1
      · exact hcontra ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
          (by simp [pathGraph_dist_eq, hvn]; omega)
      · exact hcontra ⟨v.val - 1, by omega⟩ ⟨v.val + 1, by omega⟩
          (Fin.ne_of_val_ne (by dsimp; omega)) (by simp [pathGraph_dist_eq]; omega)
  · have hgen : (pathGraph n).IsDistKResolvingSet k
        (({⟨0, by omega⟩} : Finset (Fin n)) : Set (Fin n)) := by
      rw [hconn.isDistKResolvingSet_iff_dist]; intro x y hxy
      refine ⟨⟨0, by omega⟩, by simp, fun heq ↦ hxy (Fin.ext ?_)⟩
      rw [pathGraph_dist_eq, pathGraph_dist_eq] at heq; dsimp at heq; omega
    exact (distKDim_le_of_isDistKResolvingSet hgen).trans (by simp)

private lemma pathGraph_metricDim_eq_one {n : ℕ} (hn : 2 ≤ n) : (pathGraph n).metricDim = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have := (pathGraph n).one_le_metricDim_of_nontrivial
  have := (pathGraph n).metricDim_le_distKDim n
  have := (pathGraph_distKDim_eq_one_iff hn (by omega : 1 ≤ n)).mpr (by omega); omega

private lemma nonempty_iso_pathGraph_of_metricDim_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hdim : G.metricDim = 1) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  rw [hdim] at hcard; obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hcard
  rw [hconn.isMetricGenerator_iff_dist] at hS
  have hinj : Function.Injective (fun x : V ↦ G.dist v₀ x) := fun x y heq ↦ by
    by_contra hne; obtain ⟨w, hw, hdiff⟩ := hS hne
    obtain rfl : w = v₀ := Finset.mem_singleton.mp (Finset.mem_coe.mp hw); exact hdiff heq
  have hadj_dist : ∀ x y : V, G.Adj x y →
      G.dist v₀ y + 1 = G.dist v₀ x ∨ G.dist v₀ x + 1 = G.dist v₀ y := fun x y hadj ↦ by
    have := hconn.dist_triangle (u := v₀) (v := x) (w := y)
    have := hconn.dist_triangle (u := v₀) (v := y) (w := x)
    have h1 := dist_eq_one_iff_adj.mpr hadj; have h2 := dist_eq_one_iff_adj.mpr hadj.symm
    have hne : G.dist v₀ x ≠ G.dist v₀ y := fun h ↦ hadj.ne (hinj h); omega
  have hdeg : ∀ x : V, G.degree x ≤ 2 := fun x ↦ by
    let B (d : ℕ) := Finset.univ.filter fun y : V ↦ G.dist v₀ y = d
    have hsub : G.neighborFinset x ⊆ B (G.dist v₀ x - 1) ∪ B (G.dist v₀ x + 1) := fun y hy ↦ by
      rw [mem_neighborFinset] at hy; rw [Finset.mem_union]
      rcases hadj_dist x y hy with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h.symm⟩)
    have hc (d : ℕ) : (B d).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
      hinj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (hc _) (hc _)))
  have hacyc : G.IsAcyclic := fun x p hp ↦ by
    obtain ⟨w, hw_mem, hmax⟩ := Finset.exists_max_image p.support.toFinset (fun u ↦ G.dist v₀ u)
      ⟨x, List.mem_toFinset.mpr p.start_mem_support⟩
    have hw : w ∈ p.support := List.mem_toFinset.mp hw_mem
    let q : G.Walk w w := p.rotate w hw; have hq : q.IsCycle := hp.rotate hw
    have hq_len : 3 ≤ q.length := hq.three_le_length
    have hdist_nbr {y : V} (hwy : G.Adj w y) (hyp : y ∈ q.support) :
        G.dist v₀ y + 1 = G.dist v₀ w := by
      have h1 := q.mem_verts_toSubgraph.mpr hyp; rw [Walk.toSubgraph_rotate p hw] at h1
      have := hmax y (List.mem_toFinset.mpr (p.mem_verts_toSubgraph.mp h1))
      rcases hadj_dist w y hwy with h | h <;> omega
    cases hq_def : q with
    | nil => simp [hq_def] at hq_len
    | @cons _ y₁ _ hwy₁ q' =>
      have hq'_path : q'.IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).mp (by
        have h := (hq_def ▸ hq).isPath_tail; simp only [Walk.tail_cons] at h; exact h)
      cases hq'rev : q'.reverse with
      | nil =>
        have h0 := congrArg Walk.length hq'rev
        simp only [Walk.length_reverse, Walk.length_nil] at h0
        rw [hq_def, Walk.length_cons] at hq_len; omega
      | @cons _ y₂ _ hwy₂ r =>
        cases hr : r with
        | nil =>
          have h0 := congrArg Walk.length hq'rev
          simp only [Walk.length_reverse, Walk.length_nil, hr, Walk.length_cons] at h0
          rw [hq_def, Walk.length_cons] at hq_len; omega
        | @cons _ z _ hy₂z r' =>
          have hq'rev_path : q'.reverse.IsPath := hq'_path.reverse; rw [hq'rev, hr] at hq'rev_path
          have hy₂_ne_y₁ : y₂ ≠ y₁ := fun heq ↦ by
            subst heq; have hnodup := hq'rev_path.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnodup
            exact hnodup.2.1 r'.end_mem_support
          have hy₂_q'rev : y₂ ∈ q'.reverse.support := by rw [hq'rev]; simp
          rw [Walk.support_reverse, List.mem_reverse] at hy₂_q'rev
          have hd1 := hdist_nbr hwy₁ (by rw [hq_def]; simp)
          have hd2 := hdist_nbr hwy₂ (by rw [hq_def]; exact List.mem_cons_of_mem w hy₂_q'rev)
          exact hy₂_ne_y₁ (hinj (show G.dist v₀ y₂ = G.dist v₀ y₁ by omega))
  exact IsTree.nonempty_iso_pathGraph_of_degree_le_two ⟨hconn, hacyc⟩ hdeg

private lemma top_distKDim_eq_card_sub_one {n k : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).distKDim k = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm (by simpa using
    distKDim_le_card_sub_one_of_connected (connected_top (V := Fin n)) (by simpa using hn) k) ?_
  obtain ⟨S, hcard, hS⟩ := (⊤ : SimpleGraph (Fin n)).exists_finset_card_eq_distKDim k
  rw [← hcard]; by_contra hlt
  have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S); simp at this
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
  have htwin : (⊤ : SimpleGraph (Fin n)).IsTwin u w := (isTwin_iff_forall_adj_of_ne _ _ _).mpr
    ⟨huw, fun z hzu hzw ↦ by simp [hzu.symm, hzw.symm]⟩
  rcases htwin.exists_mem_of_isDistKResolvingSet hS with huS | hwS
  exacts [(Finset.mem_sdiff.mp hu).2 huS, (Finset.mem_sdiff.mp hw).2 hwS]

private lemma top_metricDim_eq_card_sub_one {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).metricDim = n - 1 := by
  have hediam : (⊤ : SimpleGraph (Fin n)).ediam ≤ 1 := iSup_le fun u ↦ iSup_le fun v ↦ by
    by_cases huv : u = v; · subst huv; simp
    · exact (edist_eq_one_iff_adj.mpr (by simpa using huv)).le
  exact ((⊤ : SimpleGraph (Fin n)).distKDim_eq_metricDim_of_ediam_le hediam).symm.trans
    (top_distKDim_eq_card_sub_one hn)

private lemma dist_getVert_le_sub {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (p : G.Walk u v) : ∀ {i j : ℕ}, i ≤ j → j ≤ p.length →
    G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  induction p with
  | nil =>
    intro i j hij hjp; simp only [Walk.length_nil] at hjp
    obtain rfl : i = 0 := (by omega); obtain rfl : j = 0 := (by omega); simp
  | @cons a b c hab q ih =>
    intro i j hij hjp; simp only [Walk.length_cons] at hjp
    cases i with
    | zero => cases j with
      | zero => simp
      | succ j' =>
        have := hconn.dist_triangle (u := a) (v := b) (w := q.getVert j')
        have h1 : G.dist a b = 1 := dist_eq_one_iff_adj.mpr hab
        have h2 : G.dist b (q.getVert j') ≤ j' - 0 := by
          simpa [Walk.getVert_zero] using ih (Nat.zero_le j') (by omega)
        change G.dist a (q.getVert j') ≤ j' + 1 - 0; omega
    | succ i' => cases j with
      | zero => omega
      | succ j' => change G.dist (q.getVert i') (q.getVert j') ≤ j' + 1 - (i' + 1)
                   have := ih (by omega : i' ≤ j') (by omega : j' ≤ q.length); omega

private lemma dist_getVert_eq_sub {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v) {i j : ℕ}
    (hij : i ≤ j) (hjp : j ≤ p.length) : G.dist (p.getVert i) (p.getVert j) = j - i := by
  have h1 := dist_getVert_le_sub hconn p (Nat.zero_le i) (hij.trans hjp)
  have h2 := dist_getVert_le_sub hconn p hij hjp
  have h3 := dist_getVert_le_sub hconn p hjp le_rfl
  rw [Walk.getVert_zero] at h1; rw [Walk.getVert_length] at h3
  have := hconn.dist_triangle (u := u) (v := p.getVert i) (w := v)
  have := hconn.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := v); omega

private lemma distKDim_eq_card_sub_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 1 ≤ k) :
    G.distKDim k = Fintype.card V - 1 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  classical
  refine ⟨fun hdim ↦ ?_, fun ⟨e⟩ ↦ (Iso.distKDim_eq e k).trans (top_distKDim_eq_card_sub_one hn)⟩
  by_contra hnot
  have hntop : G ≠ ⊤ := fun htop ↦
    hnot ⟨htop ▸ Iso.refl.trans (Iso.completeGraph (Fintype.equivFin V))⟩
  obtain ⟨u, v, huv, hnadj⟩ : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hall; push Not at hall
    exact hntop (by ext a b; simp only [top_adj]; exact ⟨Adj.ne, fun hab ↦ hall a b hab⟩)
  have hd2 := hconn.one_lt_dist_of_ne_of_not_adj huv hnadj
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  let x₀ := p.getVert 0; let x₁ := p.getVert 1; let x₂ := p.getVert 2
  have hd01 : G.dist x₀ x₁ = 1 :=
    dist_getVert_eq_sub hconn hp (i := 0) (j := 1) (by omega) (by omega)
  have hd02 : G.dist x₀ x₂ = 2 :=
    dist_getVert_eq_sub hconn hp (i := 0) (j := 2) (by omega) (by omega)
  have hd12 : G.dist x₁ x₂ = 1 :=
    dist_getVert_eq_sub hconn hp (i := 1) (j := 2) (by omega) (by omega)
  have hx₀₁ : x₀ ≠ x₁ := fun h ↦ by simp [h] at hd01
  have hx₀₂ : x₀ ≠ x₂ := fun h ↦ by simp [h] at hd02
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ by simp [h] at hd12
  let S : Finset V := Finset.univ \ {x₁, x₂}
  have hgen : G.IsDistKResolvingSet k (S : Set V) := by
    rw [hconn.isDistKResolvingSet_iff_dist]; intro a b hab
    by_cases ha : a ∈ (S : Set V)
    · exact ⟨a, ha, by rw [G.dist_self]; have := hconn.pos_dist_of_ne hab; omega⟩
    · by_cases hb : b ∈ (S : Set V)
      · exact ⟨b, hb, by rw [G.dist_self]; have := hconn.pos_dist_of_ne hab.symm; omega⟩
      · simp only [S, Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
          Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_not] at ha hb
        refine ⟨x₀, by simp [S, hx₀₁, hx₀₂], ?_⟩
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact (hab rfl).elim | (rw [hd01, hd02]; omega)
  have hle : G.distKDim k ≤ Fintype.card V - 2 := (distKDim_le_of_isDistKResolvingSet hgen).trans_eq
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair hx₁₂])
  omega

private lemma metricDim_eq_card_sub_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    G.metricDim = Fintype.card V - 1 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  refine ⟨fun hdim ↦ ?_, fun ⟨e⟩ ↦ (Iso.metricDim_eq e).trans (top_metricDim_eq_card_sub_one hn)⟩
  have := G.metricDim_le_distKDim 1; have := G.distKDim_le_card_sub_one_of_connected hconn hn 1
  exact (distKDim_eq_card_sub_one_iff hconn hn le_rfl).mp (by omega)

/-- Characterization of connected finite graphs of order `n ≥ 2` with distance-`1` dimension `1`
or `n - 1`. -/
theorem adj_characterization {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (G.distKDim 1 = 1 ↔
      Nonempty (G ≃g SimpleGraph.pathGraph 2) ∨ Nonempty (G ≃g SimpleGraph.pathGraph 3)) ∧
    (G.distKDim 1 = Fintype.card V - 1 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))))) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨⟨fun hdim ↦ ?_, ?_⟩, distKDim_eq_card_sub_one_iff hconn hn le_rfl⟩
  · obtain ⟨j, hj, G₁, G₂, U, hU, ⟨e⟩⟩ := ((adimch G le_rfl).mp hdim).1
    obtain rfl : j = 1 := by have := Finset.mem_Icc.mp hj; omega
    let v₀ : Fin 1 := 0
    let b₀ : Fin 1 → Bool := fun _ ↦ false; let b₁ : Fin 1 → Bool := fun _ ↦ true
    have hb_cases (b : Fin 1 → Bool) : b = b₀ ∨ b = b₁ := by
      cases hb : b 0 <;> [left; right] <;> ext i <;> fin_cases i <;> exact hb
    have hcardU : Fintype.card U = Fintype.card V := (Fintype.card_congr e.toEquiv).symm
    have hnot_adj_b₀ : ¬ (bitBipartiteGraph G₁ G₂).Adj (.inl v₀) (.inr b₀) := by simp [b₀]
    let H := (bitBipartiteGraph G₁ G₂).induce U
    have hb₁_mem : Sum.inr b₁ ∈ U := by
      by_contra hb₁_not
      have hb₀_mem : Sum.inr b₀ ∈ U := by
        by_contra hb₀_not
        let f₁ : U → ({Sum.inl v₀} : Finset (Fin 1 ⊕ (Fin 1 → Bool))) := fun ⟨z, hz⟩ ↦ ⟨z, by
          rcases z with i | b
          · fin_cases i; simp [v₀]
          · rcases hb_cases b with rfl | rfl <;> contradiction⟩
        have hle := (Fintype.card_le_of_injective f₁
          fun a b h ↦ Subtype.ext (Subtype.mk.inj h)).trans
          (by simp : Fintype.card ({Sum.inl v₀} : Finset _) ≤ 1)
        rw [hcardU] at hle; omega
      obtain ⟨p⟩ := e.connected_iff.mp hconn ⟨Sum.inl v₀, hU v₀⟩ ⟨Sum.inr b₀, hb₀_mem⟩
      cases p with
      | @cons _ w _ hadj _ =>
        rcases w with ⟨i | b, hw⟩
        · fin_cases i; exact H.loopless.irrefl _ hadj
        · rcases hb_cases b with rfl | rfl
          · exact hnot_adj_b₀ hadj
          · exact hb₁_not hw
    have hne10 : b₁ ≠ b₀ := fun h ↦ by have := congrFun h 0; simp [b₀, b₁] at this
    have mkPathIso : ∀ {m : ℕ} (idx : Fin m → U), Function.Bijective idx →
        (∀ i j : Fin m, (pathGraph m).Adj i j ↔ H.Adj (idx i) (idx j)) →
        Nonempty (G ≃g pathGraph m) := fun {m} idx hbij hadj ↦ by
      let f := Equiv.ofBijective idx hbij
      refine ⟨e.trans { toEquiv := f.symm, map_rel_iff' := fun {a b} ↦ ?_ }⟩
      obtain ⟨i, rfl⟩ := f.surjective a; obtain ⟨j, rfl⟩ := f.surjective b
      simp only [Equiv.symm_apply_apply]; exact hadj i j
    by_cases hb₀_mem : Sum.inr b₀ ∈ U
    · have hadj_b₀b₁ : G₂.Adj b₀ b₁ := by
        obtain ⟨p⟩ := e.connected_iff.mp hconn ⟨Sum.inr b₀, hb₀_mem⟩ ⟨Sum.inl v₀, hU v₀⟩
        cases p with
        | @cons _ w _ hadj _ =>
          rcases w with ⟨i | b, hw⟩
          · fin_cases i; exact (hnot_adj_b₀ (H.adj_symm hadj)).elim
          · rcases hb_cases b with rfl | rfl
            · exact (H.loopless.irrefl _ hadj).elim
            · exact hadj
      let idx3 : Fin 3 → U
        | 0 => ⟨.inl v₀, hU v₀⟩ | 1 => ⟨.inr b₁, hb₁_mem⟩ | 2 => ⟨.inr b₀, hb₀_mem⟩
      refine Or.inr (mkPathIso idx3 ⟨fun i j h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩ fun i j ↦ ?_)
      · fin_cases i <;> fin_cases j <;>
          simp only [idx3, Subtype.mk.injEq, Sum.inr.injEq, reduceCtorEq] at h <;>
          first | rfl | exact False.elim (hne10 h) | exact False.elim (hne10 h.symm)
      · rcases z with i | b; · fin_cases i; exact ⟨0, rfl⟩
        · rcases hb_cases b with rfl | rfl; exacts [⟨2, rfl⟩, ⟨1, rfl⟩]
      · fin_cases i <;> fin_cases j <;> (simp only [H, idx3, pathGraph_adj, b₀, b₁,
          SimpleGraph.induce_adj, bitBipartiteGraph_adj_inl, bitBipartiteGraph_adj_inr,
          bitBipartiteGraph_adj_inl_inr, bitBipartiteGraph_adj_inr_inl, hadj_b₀b₁, hadj_b₀b₁.symm,
          G₁.loopless.irrefl, G₂.loopless.irrefl]; decide)
    · let idx2 : Fin 2 → U | 0 => ⟨.inl v₀, hU v₀⟩ | 1 => ⟨.inr b₁, hb₁_mem⟩
      refine Or.inl (mkPathIso idx2 ⟨fun i j h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩ fun i j ↦ ?_)
      · fin_cases i <;> fin_cases j <;>
          simp only [idx2, Subtype.mk.injEq, reduceCtorEq] at h <;> rfl
      · rcases z with i | b; · fin_cases i; exact ⟨0, rfl⟩
        · rcases hb_cases b with rfl | rfl; exacts [(hb₀_mem hz).elim, ⟨1, rfl⟩]
      · fin_cases i <;> fin_cases j <;> (simp only [H, idx2, pathGraph_adj, b₁,
          SimpleGraph.induce_adj, bitBipartiteGraph_adj_inl, bitBipartiteGraph_adj_inr,
          bitBipartiteGraph_adj_inl_inr, bitBipartiteGraph_adj_inr_inl,
          G₁.loopless.irrefl, G₂.loopless.irrefl]; decide)
  · rintro (h | h) <;> obtain ⟨e'⟩ := h
    · rw [Iso.distKDim_eq e']; exact (pathGraph_distKDim_eq_one_iff le_rfl le_rfl).mpr (by omega)
    · rw [Iso.distKDim_eq e']
      exact (pathGraph_distKDim_eq_one_iff (by omega) le_rfl).mpr (by omega)

/-- Bounds and extremal characterizations for the distance-`k` dimension (`k ≥ 1`) of a
connected finite graph of order `n ≥ 2`. -/
theorem kdim_characterization {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 1 ≤ k) :
    (1 ≤ G.distKDim k ∧ G.distKDim k ≤ Fintype.card V - 1) ∧
    (G.distKDim k = 1 ↔
      ∃ i ∈ Finset.Icc 2 (k + 2), Nonempty (G ≃g SimpleGraph.pathGraph i)) ∧
    (G.distKDim k = Fintype.card V - 1 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))))) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨⟨G.one_le_distKDim_of_nontrivial k, distKDim_le_card_sub_one_of_connected hconn hn k⟩,
    ⟨fun hdim ↦ ?_, fun ⟨i, hi, ⟨e⟩⟩ ↦ ?_⟩, distKDim_eq_card_sub_one_iff hconn hn hk⟩
  · have hmdim : G.metricDim = 1 := by
      have := G.one_le_metricDim_of_nontrivial; have := G.metricDim_le_distKDim k; omega
    obtain ⟨e⟩ := nonempty_iso_pathGraph_of_metricDim_eq_one hconn hmdim
    exact ⟨Fintype.card V, Finset.mem_Icc.mpr ⟨hn, (pathGraph_distKDim_eq_one_iff hn hk).mp
      ((Iso.distKDim_eq e k).symm.trans hdim)⟩, ⟨e⟩⟩
  · have hib := Finset.mem_Icc.mp hi
    rw [Iso.distKDim_eq e]; exact (pathGraph_distKDim_eq_one_iff hib.1 hk).mpr hib.2

end ExtremalCharacterizations

/-! ### 3. Near-Extremal Characterizations at `n - 2` (`dim_characterization`, `n2charj2`,
`n2charj1`) -/

section NearExtremalCharacterizations

private lemma dist_le_two_of_adj_adj {V : Type*} {G : SimpleGraph V} {u x w : V}
    (hux : G.Adj u x) (hxw : G.Adj x w) : G.dist u w ≤ 2 :=
  dist_le (Walk.cons hux (Walk.cons hxw .nil))
private lemma dist_eq_two_of_ne_of_not_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (hd2 : ∀ a b : V, G.dist a b ≤ 2) {u w : V} (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    G.dist u w = 2 := by
  have h1 := hconn.one_lt_dist_of_ne_of_not_adj huw hnadj; have h2 := hd2 u w; omega
private lemma exists_mid_of_dist_eq_two {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u w : V} (hd : G.dist u w = 2) : ∃ x : V, G.Adj u x ∧ G.Adj x w := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u w; rw [hd] at hp
  cases p with
  | nil => simp at hp
  | @cons _ x _ hux q =>
    cases q with
    | nil => simp at hp
    | @cons _ z _ hxz r => cases r with | nil => exact ⟨x, hux, hxz⟩ | cons _ _ => simp at hp
private lemma exists_finset_card_sub_three_resolving {V : Type*} [Fintype V]
    (a b c x y : V) (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c) :
    ∃ S : Finset V, S.card = Fintype.card V - 3 ∧
      ∀ (f : V → V → ℕ), (∀ u v, u ≠ v → f u u ≠ f u v) →
        (f x a ≠ f x b ∨ f y a ≠ f y b) → (f x a ≠ f x c ∨ f y a ≠ f y c) →
        (f x b ≠ f x c ∨ f y b ≠ f y c) → ∀ u v, u ≠ v → ∃ w ∈ (S : Set V), f w u ≠ f w v := by
  classical
  let T : Finset V := {a, b, c}
  have hc3 : T.card = 3 := Finset.card_eq_three.mpr ⟨a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩
  let S : Finset V := Finset.univ \ T
  have hxS : x ∈ (S : Set V) := by simp [S, T, hxa, hxb, hxc]
  have hyS : y ∈ (S : Set V) := by simp [S, T, hya, hyb, hyc]
  refine ⟨S, by rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hc3],
    fun f hdiag hab hac hbc u v huv ↦ ?_⟩
  by_cases hu : u ∈ (S : Set V)
  · exact ⟨u, hu, hdiag u v huv⟩
  · by_cases hv : v ∈ (S : Set V)
    · exact ⟨v, hv, (hdiag v u huv.symm).symm⟩
    · simp only [S, T, Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_not] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> first
        | exact (huv rfl).elim
        | exact hab.elim (fun h ↦ ⟨x, hxS, h⟩) (fun h ↦ ⟨y, hyS, h⟩)
        | exact hab.elim (fun h ↦ ⟨x, hxS, h.symm⟩) (fun h ↦ ⟨y, hyS, h.symm⟩)
        | exact hac.elim (fun h ↦ ⟨x, hxS, h⟩) (fun h ↦ ⟨y, hyS, h⟩)
        | exact hac.elim (fun h ↦ ⟨x, hxS, h.symm⟩) (fun h ↦ ⟨y, hyS, h.symm⟩)
        | exact hbc.elim (fun h ↦ ⟨x, hxS, h⟩) (fun h ↦ ⟨y, hyS, h⟩)
        | exact hbc.elim (fun h ↦ ⟨x, hxS, h.symm⟩) (fun h ↦ ⟨y, hyS, h.symm⟩)
private lemma distKDim_le_card_sub_three_of_min_dist {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (k : ℕ) {a b c x y : V}
    (hxa : 1 ≤ G.dist x a) (hxb : 1 ≤ G.dist x b) (hxc : 1 ≤ G.dist x c)
    (hya : 1 ≤ G.dist y a) (hyb : 1 ≤ G.dist y b) (hyc : 1 ≤ G.dist y c)
    (hab : min (G.dist x a) (k + 1) ≠ min (G.dist x b) (k + 1) ∨
           min (G.dist y a) (k + 1) ≠ min (G.dist y b) (k + 1))
    (hac : min (G.dist x a) (k + 1) ≠ min (G.dist x c) (k + 1) ∨
           min (G.dist y a) (k + 1) ≠ min (G.dist y c) (k + 1))
    (hbc : min (G.dist x b) (k + 1) ≠ min (G.dist x c) (k + 1) ∨
           min (G.dist y b) (k + 1) ≠ min (G.dist y c) (k + 1)) :
    G.distKDim k ≤ Fintype.card V - 3 := by
  obtain ⟨S, hScard, hres⟩ := exists_finset_card_sub_three_resolving a b c x y
    (by rintro rfl; simp at hab) (by rintro rfl; simp at hac) (by rintro rfl; simp at hbc)
    (by rintro rfl; simp at hxa) (by rintro rfl; simp at hxb) (by rintro rfl; simp at hxc)
    (by rintro rfl; simp at hya) (by rintro rfl; simp at hyb) (by rintro rfl; simp at hyc)
  refine (distKDim_le_of_isDistKResolvingSet ?_).trans_eq hScard
  rw [hconn.isDistKResolvingSet_iff_dist]
  exact hres (fun w u ↦ min (G.dist w u) (k + 1))
    (fun u v huv ↦ by rw [G.dist_self]; have := hconn.pos_dist_of_ne huv; omega) hab hac hbc
private lemma false_of_distKDim_eq_card_sub_two_of_dist_vals {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (k : ℕ) (hdim : G.distKDim k = Fintype.card V - 2)
    {a b c x y : V} {dxa dxb dxc dya dyb dyc : ℕ}
    (hxa : G.dist x a = dxa) (hxb : G.dist x b = dxb) (hxc : G.dist x c = dxc)
    (hya : G.dist y a = dya) (hyb : G.dist y b = dyb) (hyc : G.dist y c = dyc)
    (hpos : 1 ≤ dxa ∧ 1 ≤ dxb ∧ 1 ≤ dxc ∧ 1 ≤ dya ∧ 1 ≤ dyb ∧ 1 ≤ dyc)
    (hres : (min dxa (k + 1) ≠ min dxb (k + 1) ∨ min dya (k + 1) ≠ min dyb (k + 1)) ∧
            (min dxa (k + 1) ≠ min dxc (k + 1) ∨ min dya (k + 1) ≠ min dyc (k + 1)) ∧
            (min dxb (k + 1) ≠ min dxc (k + 1) ∨ min dyb (k + 1) ≠ min dyc (k + 1))) :
    False := by
  subst hxa hxb hxc hya hyb hyc
  have : Nontrivial V := ⟨⟨a, b, by rintro rfl; simp at hres⟩⟩
  have := G.one_le_distKDim_of_nontrivial k
  have := distKDim_le_card_sub_three_of_min_dist hconn k (a := a) (b := b) (c := c)
    (x := x) (y := y) hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2
    hres.1 hres.2.1 hres.2.2; omega
private lemma false_of_metricDim_eq_card_sub_two_of_dist_vals {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hdim : G.metricDim = Fintype.card V - 2)
    (_hV3 : 3 ≤ Fintype.card V) {a b c x y : V} {dxa dxb dxc dya dyb dyc : ℕ}
    (hxa : G.dist x a = dxa) (hxb : G.dist x b = dxb) (hxc : G.dist x c = dxc)
    (hya : G.dist y a = dya) (hyb : G.dist y b = dyb) (hyc : G.dist y c = dyc)
    (hpos : 1 ≤ dxa ∧ 1 ≤ dxb ∧ 1 ≤ dxc ∧ 1 ≤ dya ∧ 1 ≤ dyb ∧ 1 ≤ dyc)
    (hres : (dxa ≠ dxb ∨ dya ≠ dyb) ∧ (dxa ≠ dxc ∨ dya ≠ dyc) ∧ (dxb ≠ dxc ∨ dyb ≠ dyc)) :
    False := by
  subst hxa hxb hxc hya hyb hyc
  let k := max (G.dist x a) (max (G.dist x b) (max (G.dist x c)
    (max (G.dist y a) (max (G.dist y b) (G.dist y c)))))
  have hk_ge : G.dist x a ≤ k ∧ G.dist x b ≤ k ∧ G.dist x c ≤ k ∧
      G.dist y a ≤ k ∧ G.dist y b ≤ k ∧ G.dist y c ≤ k := by dsimp [k]; omega
  have hmin {d : ℕ} (hd : d ≤ k) : min d (k + 1) = d := min_eq_left (hd.trans (by omega))
  have h0 := hmin hk_ge.1; have h1 := hmin hk_ge.2.1; have h2 := hmin hk_ge.2.2.1
  have h3 := hmin hk_ge.2.2.2.1; have h4 := hmin hk_ge.2.2.2.2.1; have h5 := hmin hk_ge.2.2.2.2.2
  have := G.metricDim_le_distKDim k
  have := distKDim_le_card_sub_three_of_min_dist hconn k (a := a) (b := b) (c := c)
    (x := x) (y := y) hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2
    (by rw [h0, h1, h3, h4]; exact hres.1) (by rw [h0, h2, h3, h5]; exact hres.2.1)
    (by rw [h1, h2, h4, h5]; exact hres.2.2)
  omega
private lemma distKDim_le_card_sub_three_of_three_le_dist {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ} (hk : 2 ≤ k) {u v : V} (h3 : 3 ≤ G.dist u v) :
    G.distKDim k ≤ Fintype.card V - 3 := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have h1 := dist_getVert_eq_sub hconn hp (by omega : 0 ≤ 1) (by omega)
  have h2 := dist_getVert_eq_sub hconn hp (by omega : 0 ≤ 2) (by omega)
  have h3' := dist_getVert_eq_sub hconn hp (by omega : 0 ≤ 3) (by omega)
  exact distKDim_le_card_sub_three_of_min_dist hconn k (a := p.getVert 1) (b := p.getVert 2)
    (c := p.getVert 3) (x := p.getVert 0) (y := p.getVert 0) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
private lemma metricDim_le_card_sub_three_of_three_le_dist {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {u v : V} (h3 : 3 ≤ G.dist u v) :
    G.metricDim ≤ Fintype.card V - 3 :=
  (G.metricDim_le_distKDim 2).trans (distKDim_le_card_sub_three_of_three_le_dist hconn le_rfl h3)
private lemma metricDim_le_card_sub_two_of_one_sep {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {a b w : V} (hab : a ≠ b)
    (hwa : w ≠ a) (hwb : w ≠ b) (hdiff : G.dist w a ≠ G.dist w b) :
    G.metricDim ≤ Fintype.card V - 2 := by
  classical
  let S : Finset V := Finset.univ \ {a, b}
  have hgen : G.IsMetricGenerator (S : Set V) := by
    rw [hconn.isMetricGenerator_iff_dist]; intro u v huv
    by_cases hu : u ∈ (S : Set V)
    · exact ⟨u, hu, by rw [G.dist_self]; have := hconn.pos_dist_of_ne huv; omega⟩
    · by_cases hv : v ∈ (S : Set V)
      · exact ⟨v, hv, by rw [G.dist_self]; have := hconn.pos_dist_of_ne huv.symm; omega⟩
      · simp only [S, Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
          Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_not] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first
          | exact (huv rfl).elim | exact ⟨w, by simp [S, hwa, hwb], hdiff⟩
          | exact ⟨w, by simp [S, hwa, hwb], hdiff.symm⟩
  exact (metricDim_le_of_isMetricGenerator hgen).trans_eq (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hab])
private lemma card_sdiff_le_one_of_pairwise_twin {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsMetricGenerator (S : Set V))
    (P : Finset V) (htwin : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → G.IsTwin a b) : (P \ S).card ≤ 1 :=
  Finset.card_le_one.mpr fun a ha b hb ↦ by
    by_contra hab
    rcases hS.inter_pair_nonempty_of_isTwin
      (htwin a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1 hab) with ⟨_, hS', hwa | hwb⟩
    exacts [(Finset.mem_sdiff.mp ha).2 (hwa ▸ hS'), (Finset.mem_sdiff.mp hb).2 (hwb ▸ hS')]
private lemma sum_card_sub_two_le_metricDim {s t : ℕ}
    (H : SimpleGraph (Fin s ⊕ Fin t))
    (hL : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ → H.IsTwin (.inl i₁) (.inl i₂))
    (hR : ∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → H.IsTwin (.inr j₁) (.inr j₂)) : s + t - 2 ≤ H.metricDim := by
  obtain ⟨S, hcard, hS⟩ := H.exists_finset_card_eq_metricDim; rw [← hcard]
  have hc1 : (Finset.univ.image Sum.inl \ S).card ≤ 1 :=
    card_sdiff_le_one_of_pairwise_twin hS _ fun a ha b hb hab ↦ by
      rcases Finset.mem_image.mp ha with ⟨ia, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨ib, _, rfl⟩
      exact hL ia ib (fun h ↦ hab (congrArg Sum.inl h))
  have hc2 : (Finset.univ.image Sum.inr \ S).card ≤ 1 :=
    card_sdiff_le_one_of_pairwise_twin hS _ fun a ha b hb hab ↦ by
      rcases Finset.mem_image.mp ha with ⟨ja, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨jb, _, rfl⟩
      exact hR ja jb (fun h ↦ hab (congrArg Sum.inr h))
  have hD_sub : Finset.univ \ S ⊆
      (Finset.univ.image Sum.inl \ S) ∪ (Finset.univ.image Sum.inr \ S) := fun z hz ↦ by
    rcases z with i | j <;> simp [(Finset.mem_sdiff.mp hz).2]
  have hDcard : (Finset.univ \ S).card ≤ 2 :=
    (Finset.card_le_card hD_sub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hScard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hDcard hScard; omega
private lemma connected_and_dist_le_two_of_walk {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (hw : ∀ x y : V, ∃ p : G.Walk x y, p.length ≤ 2) : G.Connected ∧ ∀ x y : V, G.dist x y ≤ 2 :=
  ⟨⟨fun x y ↦ ⟨(hw x y).choose⟩⟩, fun x y ↦ (dist_le (hw x y).choose).trans (hw x y).choose_spec⟩
private lemma completeJoin_top_connected_dist_le_two {s : ℕ} {W : Type*}
    (hs : 1 ≤ s) (G₂ : SimpleGraph W) :
    (completeJoin (⊤ : SimpleGraph (Fin s)) G₂).Connected ∧
    ∀ x y : Fin s ⊕ W, (completeJoin (⊤ : SimpleGraph (Fin s)) G₂).dist x y ≤ 2 := by
  let H := completeJoin (⊤ : SimpleGraph (Fin s)) G₂
  let i₀ : Fin s := ⟨0, by omega⟩; have : Nonempty (Fin s ⊕ W) := ⟨.inl i₀⟩
  exact connected_and_dist_le_two_of_walk (G := H) fun x y ↦ by
    rcases x with i | a <;> rcases y with j | b
    · by_cases hij : i = j; · subst hij; exact ⟨.nil, by simp⟩
      · exact ⟨.cons (by dsimp [H]; rw [completeJoin_adj_inl, top_adj]; exact hij) .nil, by simp⟩
    · exact ⟨.cons (by dsimp [H]; simp) .nil, by simp⟩
    · exact ⟨.cons (by dsimp [H]; simp) .nil, by simp⟩
    · exact ⟨.cons (v := .inl i₀) (by dsimp [H]; simp) (.cons (by dsimp [H]; simp) .nil), by simp⟩
private lemma metricDim_le_card_sub_two_of_adj_not_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {a b w : V}
    (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) (hadj : G.Adj w a) (hnadj : ¬ G.Adj w b) :
    G.metricDim ≤ Fintype.card V - 2 := by
  have h1 : G.dist w a = 1 := dist_eq_one_iff_adj.mpr hadj
  have h2 : G.dist w b ≠ 1 := by simp [dist_eq_one_iff_adj, hnadj]
  exact metricDim_le_card_sub_two_of_one_sep hconn hab hwa hwb (by omega)
private lemma sum_card_sub_two_le_metricDim_of_const_adj {s t : ℕ}
    (H : SimpleGraph (Fin s ⊕ Fin t))
    (hL : ∀ (i₁ i₂ : Fin s) (z : Fin s ⊕ Fin t),
      z ≠ .inl i₁ → z ≠ .inl i₂ → (H.Adj (.inl i₁) z ↔ H.Adj (.inl i₂) z))
    (hR : ∀ (j₁ j₂ : Fin t) (z : Fin s ⊕ Fin t),
      z ≠ .inr j₁ → z ≠ .inr j₂ → (H.Adj (.inr j₁) z ↔ H.Adj (.inr j₂) z)) :
    s + t - 2 ≤ H.metricDim :=
  sum_card_sub_two_le_metricDim H
    (fun i₁ i₂ h ↦ (isTwin_iff_forall_adj_of_ne H _ _).mpr ⟨by simp [h], hL i₁ i₂⟩)
    (fun j₁ j₂ h ↦ (isTwin_iff_forall_adj_of_ne H _ _).mpr ⟨by simp [h], hR j₁ j₂⟩)

private lemma completeBipartite_props {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : 4 ≤ s + t) :
    (completeBipartiteGraph (Fin s) (Fin t)).Connected ∧
    (∀ x y : Fin s ⊕ Fin t, (completeBipartiteGraph (Fin s) (Fin t)).dist x y ≤ 2) ∧
    (completeBipartiteGraph (Fin s) (Fin t)).metricDim = s + t - 2 := by
  let H := completeBipartiteGraph (Fin s) (Fin t)
  let i₀ : Fin s := ⟨0, by omega⟩; let j₀ : Fin t := ⟨0, by omega⟩
  have : Nonempty (Fin s ⊕ Fin t) := ⟨.inl i₀⟩
  obtain ⟨hconn, hd⟩ := connected_and_dist_le_two_of_walk (G := H) fun x y ↦ by
    rcases x with i | j <;> rcases y with i' | j'
    · exact ⟨.cons (v := .inr j₀) (by dsimp [H]; simp) (.cons (by dsimp [H]; simp) .nil), by simp⟩
    · exact ⟨.cons (by dsimp [H]; simp) .nil, by simp⟩
    · exact ⟨.cons (by dsimp [H]; simp) .nil, by simp⟩
    · exact ⟨.cons (v := .inl i₀) (by dsimp [H]; simp) (.cons (by dsimp [H]; simp) .nil), by simp⟩
  refine ⟨hconn, hd, le_antisymm ?_ (sum_card_sub_two_le_metricDim_of_const_adj H
    (fun _ _ z _ _ ↦ by dsimp [H]; rcases z with _ | _ <;> simp)
    (fun _ _ z _ _ ↦ by dsimp [H]; rcases z with _ | _ <;> simp))⟩
  by_cases hs2 : 2 ≤ s
  · exact (metricDim_le_card_sub_two_of_adj_not_adj hconn (a := .inr j₀) (b := .inl i₀)
      (w := .inl ⟨1, by omega⟩) (by simp) (by simp) (by simp [i₀, Fin.ext_iff])
      (by dsimp [H]; simp) (by dsimp [H]; simp)).trans_eq (by simp)
  · exact (metricDim_le_card_sub_two_of_adj_not_adj hconn (a := .inl i₀) (b := .inr j₀)
      (w := .inr ⟨1, by omega⟩) (by simp) (by simp) (by simp [j₀, Fin.ext_iff])
      (by dsimp [H]; simp) (by dsimp [H]; simp)).trans_eq (by simp)

private lemma completeJoin_top_bot_props {s t : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t) :
    (completeJoin (⊤ : SimpleGraph (Fin s)) (⊥ : SimpleGraph (Fin t))).Connected ∧
    (∀ x y : Fin s ⊕ Fin t,
      (completeJoin (⊤ : SimpleGraph (Fin s)) (⊥ : SimpleGraph (Fin t))).dist x y ≤ 2) ∧
    (completeJoin (⊤ : SimpleGraph (Fin s)) (⊥ : SimpleGraph (Fin t))).metricDim = s + t - 2 := by
  let H := completeJoin (⊤ : SimpleGraph (Fin s)) (⊥ : SimpleGraph (Fin t))
  let i₀ : Fin s := ⟨0, by omega⟩; let j₀ : Fin t := ⟨0, by omega⟩; have : Nonempty (Fin t) := ⟨j₀⟩
  obtain ⟨hconn, hd⟩ := completeJoin_top_connected_dist_le_two hs (⊥ : SimpleGraph (Fin t))
  refine ⟨hconn, hd, le_antisymm ?_ (sum_card_sub_two_le_metricDim_of_const_adj H
    (fun _ _ z _ _ ↦ by dsimp [H]; rcases z with _ | _ <;> simp_all [eq_comm])
    (fun _ _ z _ _ ↦ by dsimp [H]; rcases z with _ | _ <;> simp_all [eq_comm]))⟩
  exact (metricDim_le_card_sub_two_of_adj_not_adj hconn (a := .inl i₀) (b := .inr j₀)
    (w := .inr ⟨1, by omega⟩) (by simp) (by simp) (by simp [j₀, Fin.ext_iff])
    (by simp) (by simp)).trans_eq (by simp)

private abbrev starJoinGraph (s t : ℕ) : SimpleGraph (Fin s ⊕ (Fin 1 ⊕ Fin t)) :=
  completeJoin (⊤ : SimpleGraph (Fin s)) ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin t)))

private lemma completeJoin_top_union_props {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (starJoinGraph s t).Connected ∧
    (∀ x y : Fin s ⊕ (Fin 1 ⊕ Fin t), (starJoinGraph s t).dist x y ≤ 2) ∧
    (starJoinGraph s t).metricDim = s + 1 + t - 2 := by
  let H := starJoinGraph s t
  let i₀ : Fin s := ⟨0, by omega⟩; let j₀ : Fin t := ⟨0, by omega⟩
  obtain ⟨hconn, hd⟩ := completeJoin_top_connected_dist_le_two hs
    ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin t)))
  refine ⟨hconn, hd, le_antisymm ?_ ?_⟩
  · exact (metricDim_le_card_sub_two_of_adj_not_adj hconn (a := .inl i₀) (b := .inr (.inl 0))
      (w := .inr (.inr j₀)) (by simp) (by simp) (by simp) (by simp) (by simp)).trans_eq
      (by simp; omega)
  · obtain ⟨S, hcard, hS⟩ := H.exists_finset_card_eq_metricDim
    rw [← hcard]; by_contra hlt
    let D := Finset.univ \ S
    have hD3 : 3 ≤ D.card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      simp only [D, Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this ⊢; omega
    let P_L : Finset (Fin s ⊕ (Fin 1 ⊕ Fin t)) := Finset.univ.image Sum.inl
    let P_R : Finset (Fin s ⊕ (Fin 1 ⊕ Fin t)) := Finset.univ.image fun j ↦ .inr (.inr j)
    let D_M : Finset (Fin s ⊕ (Fin 1 ⊕ Fin t)) := {.inr (.inl 0)} \ S
    have hcL : (P_L \ S).card ≤ 1 :=
      card_sdiff_le_one_of_pairwise_twin hS P_L fun a ha b hb hab ↦ by
        rcases Finset.mem_image.mp ha with ⟨ia, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨ib, _, rfl⟩
        exact (isTwin_iff_forall_adj_of_ne H _ _).mpr
          ⟨hab, fun z _ _ ↦ by dsimp [H]; rcases z with _ | _ <;> simp_all [eq_comm]⟩
    have hcR : (P_R \ S).card ≤ 1 :=
      card_sdiff_le_one_of_pairwise_twin hS P_R fun a ha b hb hab ↦ by
        rcases Finset.mem_image.mp ha with ⟨ja, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨jb, _, rfl⟩
        exact (isTwin_iff_forall_adj_of_ne H _ _).mpr
          ⟨hab, fun z _ _ ↦ by dsimp [H]; rcases z with _ | (_ | _) <;> simp_all [eq_comm]⟩
    have hcM : D_M.card ≤ 1 := (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
    have hsub : D ⊆ (P_L \ S) ∪ (D_M ∪ (P_R \ S)) := fun z hz ↦ by
      have hzS := (Finset.mem_sdiff.mp hz).2
      rcases z with i | x1 | j
      · exact Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hzS⟩)
      · fin_cases x1; exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self _, hzS⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hzS⟩))
    have hsum : D.card ≤ (P_L \ S).card + D_M.card + (P_R \ S).card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (by have := Finset.card_union_le D_M (P_R \ S); omega))
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (P_L \ S).card)
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by omega : 0 < D_M.card)
    obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp (by omega : 0 < (P_R \ S).card)
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hu₁).1
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hu₃).1
    have hu₂_eq : u₂ = .inr (.inl 0) := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hu₂).1
    rw [hconn.isMetricGenerator_iff_dist] at hS
    obtain ⟨w, hwS, hdiff⟩ := hS (x := .inl i₁) (y := .inr (.inr j₁)) (by simp)
    have hwS' : w ∈ S := Finset.mem_coe.mp hwS
    have hd1 : H.dist w (.inl i₁) = 1 := dist_eq_one_iff_adj.mpr (by
      rcases w with i | _ | _
      · simp only [H, starJoinGraph, completeJoin_adj_inl, top_adj, ne_eq]
        rintro rfl; exact (Finset.mem_sdiff.mp hu₁).2 hwS'
      · simp [H]
      · simp [H])
    have hd2 : H.dist w (.inr (.inr j₁)) = 1 := dist_eq_one_iff_adj.mpr (by
      rcases w with _ | x1 | j
      · simp [H]
      · fin_cases x1; exact False.elim ((Finset.mem_sdiff.mp hu₂).2 (hu₂_eq ▸ hwS'))
      · simp only [H, starJoinGraph, completeJoin_adj_inr, sum_adj, top_adj, ne_eq]
        rintro rfl; exact (Finset.mem_sdiff.mp hu₃).2 hwS')
    dsimp only [H, starJoinGraph] at hd1 hd2; omega

/-- Near-extremal finite graph families of order `n = Fintype.card V`: complete bipartite graphs
$K_{s, t}$ ($s, t \ge 1$), $K_s + \overline{K_t}$ ($s \ge 1, t \ge 2$), or
$K_s + (K_1 \cup K_t)$ ($s, t \ge 1$). -/
abbrev IsNearExtremalGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  (∃ (s t : ℕ), 1 ≤ s ∧ 1 ≤ t ∧ s + t = Fintype.card V ∧
    Nonempty (G ≃g completeBipartiteGraph (Fin s) (Fin t))) ∨
  (∃ (s t : ℕ), 1 ≤ s ∧ 2 ≤ t ∧ s + t = Fintype.card V ∧
    Nonempty (G ≃g completeJoin (⊤ : SimpleGraph (Fin s)) (⊥ : SimpleGraph (Fin t)))) ∨
  (∃ (s t : ℕ), 1 ≤ s ∧ 1 ≤ t ∧ s + 1 + t = Fintype.card V ∧
    Nonempty (G ≃g completeJoin (⊤ : SimpleGraph (Fin s))
      ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin t)))))

private lemma isNearExtremalFamily_metricDim_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 4 ≤ Fintype.card V) (h : IsNearExtremalGraph G) : G.metricDim = Fintype.card V - 2 := by
  rcases h with ⟨s, t, hs, ht, hst, ⟨e⟩⟩ | ⟨s, t, hs, ht, hst, ⟨e⟩⟩ | ⟨s, t, hs, ht, hst, ⟨e⟩⟩
  · rw [Iso.metricDim_eq e, (completeBipartite_props hs ht (by omega)).2.2]; omega
  · rw [Iso.metricDim_eq e, (completeJoin_top_bot_props hs ht).2.2]; omega
  · rw [Iso.metricDim_eq e, (completeJoin_top_union_props hs ht).2.2]; omega

private noncomputable def finsetComplEquiv {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) :
    V ≃ Fin A.card ⊕ Fin (Finset.univ \ A).card where
  toFun v := if hv : v ∈ A then Sum.inl (A.equivFin ⟨v, hv⟩)
    else Sum.inr ((Finset.univ \ A).equivFin ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
  invFun | .inl i => (A.equivFin.symm i).1 | .inr j => ((Finset.univ \ A).equivFin.symm j).1
  left_inv v := by by_cases hv : v ∈ A <;> simp [hv]
  right_inv | .inl i => by simp [(A.equivFin.symm i).2]
            | .inr j => by simp [(Finset.mem_sdiff.mp ((Finset.univ \ A).equivFin.symm j).2).2]
private lemma finsetComplEquiv_of_mem {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V)
    {v : V} (hv : v ∈ A) : finsetComplEquiv A v = Sum.inl (A.equivFin ⟨v, hv⟩) := by
  simp [finsetComplEquiv, hv]
private lemma finsetComplEquiv_of_notMem {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V)
    {v : V} (hv : v ∉ A) : finsetComplEquiv A v =
      Sum.inr ((Finset.univ \ A).equivFin ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩) := by
  simp [finsetComplEquiv, hv]
private lemma dist_le_two_of_metricDim_eq_card_sub_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 4 ≤ Fintype.card V)
    (hdim : G.metricDim = Fintype.card V - 2) : ∀ u v : V, G.dist u v ≤ 2 := fun u v ↦ by
  by_contra hlt; push Not at hlt
  have := metricDim_le_card_sub_three_of_three_le_dist hconn (by omega : 3 ≤ G.dist u v); omega
private lemma nonempty_iso_completeBipartite_of_isBipartite_of_dist_le_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hn : 4 ≤ Fintype.card V) (hbip : G.IsBipartite) (hd2 : ∀ u v : V, G.dist u v ≤ 2) :
    ∃ (s t : ℕ), 1 ≤ s ∧ 1 ≤ t ∧ s + t = Fintype.card V ∧
      Nonempty (G ≃g completeBipartiteGraph (Fin s) (Fin t)) := by
  classical
  obtain ⟨c⟩ := hbip
  let A : Finset V := Finset.univ.filter fun v ↦ c v = 0
  have hnotA {v : V} : v ∉ A ↔ c v = 1 := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Fin.exists_fin_two.mp ⟨c v, rfl⟩ with h | h <;> simp [h]
  have hadj_AB : ∀ a ∈ A, ∀ b ∉ A, G.Adj a b := fun a ha b hb ↦ by
    by_contra hnadj
    obtain ⟨w, haw, hwb⟩ := exists_mid_of_dist_eq_two hconn
      (dist_eq_two_of_ne_of_not_adj hconn hd2 (fun h ↦ by subst h; exact hb ha) hnadj)
    have h1 := c.valid haw; have h2 := c.valid hwb
    have ha0 := (Finset.mem_filter.mp ha).2; have hb1 := hnotA.mp hb
    rcases Fin.exists_fin_two.mp ⟨c w, rfl⟩ with hcw | hcw <;> simp_all [eq_comm]
  have hcol_ne : ∀ k : Fin 2, (Finset.univ.filter fun v ↦ c v = k).Nonempty := fun k ↦ by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hall (v : V) : c v ≠ k := fun hv ↦ by
      have : v ∈ Finset.univ.filter fun u ↦ c u = k := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      simp [h0] at this
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    cases hq : (hconn x y).some with
    | nil => exact hxy rfl
    | @cons _ w _ hxw _ =>
      have := c.valid hxw; have := hall x; have := hall w
      rcases Fin.exists_fin_two.mp ⟨c x, rfl⟩ with hcx | hcx <;>
        rcases Fin.exists_fin_two.mp ⟨c w, rfl⟩ with hcw | hcw <;>
        fin_cases k <;> simp_all
  let e := finsetComplEquiv A
  have hcard_sum : A.card + (Finset.univ \ A).card = Fintype.card V := by
    rw [add_comm]; simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  have hBpos : 0 < (Finset.univ \ A).card := by
    obtain ⟨b, hb⟩ := hcol_ne 1
    exact Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ b, hnotA.mpr (Finset.mem_filter.mp hb).2⟩⟩
  refine ⟨A.card, (Finset.univ \ A).card, Finset.card_pos.mpr (hcol_ne 0), hBpos,
    hcard_sum, ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }⟩⟩
  change (completeBipartiteGraph (Fin A.card) (Fin (Finset.univ \ A).card)).Adj (e u) (e v) ↔
    G.Adj u v
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
  · simp only [e, finsetComplEquiv_of_mem A huA, finsetComplEquiv_of_mem A hvA,
      completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl]
    exact ⟨fun h ↦ by simp at h, fun h ↦ False.elim
      (c.valid h ((Finset.mem_filter.mp huA).2.trans (Finset.mem_filter.mp hvA).2.symm))⟩
  · simp [e, finsetComplEquiv_of_mem A huA, finsetComplEquiv_of_notMem A hvA, hadj_AB u huA v hvA]
  · simp [e, finsetComplEquiv_of_notMem A huA, finsetComplEquiv_of_mem A hvA,
      (hadj_AB v hvA u huA).symm]
  · simp only [e, finsetComplEquiv_of_notMem A huA, finsetComplEquiv_of_notMem A hvA,
      completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr]
    exact ⟨fun h ↦ by simp at h,
      fun h ↦ False.elim (c.valid h ((hnotA.mp huA).trans (hnotA.mp hvA).symm))⟩
private lemma not_cliqueFree_three_of_not_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 4 ≤ Fintype.card V)
    (hnbip : ¬ G.IsBipartite) (hd2 : ∀ u v : V, G.dist u v ≤ 2)
    (hdim : G.metricDim = Fintype.card V - 2) : ¬ G.CliqueFree 3 := by
  classical
  intro hcf
  have htri {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c := fun hbc ↦
    hcf {a, b, c} ⟨fun x hx y hy hxy ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp_all [hab.symm, hac.symm, hbc.symm],
      by rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]; simp [hab.ne, hac.ne]⟩
  obtain ⟨u, v, huv⟩ : ∃ u v : V, G.Adj u v := by
    by_contra hno; push Not at hno
    exact hnbip ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) fun {a b} hadj ↦ (hno a b hadj).elim⟩
  let c : V → Fin 2 := fun z ↦ if G.Adj u z then 1 else 0
  obtain ⟨w, hnuw, hnvw⟩ : ∃ w : V, ¬ G.Adj u w ∧ ¬ G.Adj v w := by
    by_contra hall; push Not at hall; refine hnbip ⟨Coloring.mk c fun {a b} hadj heq ↦ ?_⟩
    by_cases hua : G.Adj u a <;> by_cases hub : G.Adj u b <;> simp [c, hua, hub] at heq
    · exact htri hua hub hadj
    · exact htri (hall a hua) (hall b hub) hadj
  have hwu : w ≠ u := fun h ↦ hnvw (h ▸ huv.symm); have hwv : w ≠ v := fun h ↦ hnuw (h ▸ huv)
  have hduw := dist_eq_two_of_ne_of_not_adj hconn hd2 hwu.symm hnuw
  have hdvw := dist_eq_two_of_ne_of_not_adj hconn hd2 hwv.symm hnvw
  obtain ⟨x, hux, hxw⟩ := exists_mid_of_dist_eq_two hconn hduw
  obtain ⟨y, hvy, hyw⟩ := exists_mid_of_dist_eq_two hconn hdvw
  exact false_of_metricDim_eq_card_sub_two_of_dist_vals hconn hdim (by omega)
    (dist_eq_one_iff_adj.mpr hux)
    (dist_eq_two_of_ne_of_not_adj hconn hd2 (fun h ↦ by subst h; exact hnuw hyw)
      (fun h ↦ htri huv.symm hvy h)) hduw
    (dist_eq_two_of_ne_of_not_adj hconn hd2 (fun h ↦ by subst h; exact hnvw hxw)
      (fun h ↦ htri huv hux h)) (dist_eq_one_iff_adj.mpr hvy) hdvw (by omega) (by omega)
private lemma exists_edge_out_of_finset {V : Type*} {G : SimpleGraph V} (P : Finset V) :
    ∀ {a b : V}, G.Walk a b → a ∈ P → b ∉ P → ∃ p ∈ P, ∃ t ∉ P, G.Adj p t
  | _, _, .nil, ha, hb => (hb ha).elim
  | a, _, .cons (v := y) hadj q, ha, hb => by
    classical
    exact if hy : y ∈ P then exists_edge_out_of_finset P q hy hb else ⟨a, ha, y, hy, hadj⟩
private lemma exists_third_in_finset {V : Type*} {Y : Finset V} (hY3 : 3 ≤ Y.card)
    {a b : V} (haY : a ∈ Y) (hbY : b ∈ Y) (hab : a ≠ b) : ∃ c ∈ Y, c ≠ a ∧ c ≠ b := by
  classical
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.insert_subset haY
      (Finset.singleton_subset_iff.mpr hbY)), Finset.card_pair hab]; omega)
  exact ⟨c, (Finset.mem_sdiff.mp hc).1, by simpa [not_or] using (Finset.mem_sdiff.mp hc).2⟩
private lemma exists_not_adj_of_max_clique {V : Type*} {G : SimpleGraph V}
    {Y : Finset V} (hYcliq : G.IsClique (Y : Set V))
    (hYmax : ∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ Y.card)
    {u : V} (huY : u ∉ Y) : ∃ y ∈ Y, ¬ G.Adj u y := by
  classical
  by_contra hall; push Not at hall
  have := hYmax (insert u Y) fun a ha b hb hab ↦ by
    simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    exacts [(hab (ha.trans hb.symm)).elim, ha ▸ hall b hb, hb ▸ (hall a ha).symm,
      hYcliq ha hb hab]
  rw [Finset.card_insert_of_notMem huY] at this; omega
private lemma not_adj_of_max_clique_complement_of_has_neighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hd2 : ∀ u v : V, G.dist u v ≤ 2)
    (hdim : G.metricDim = Fintype.card V - 2) {Y : Finset V} (hYcliq : G.IsClique (Y : Set V))
    (hY3 : 3 ≤ Y.card) (hYmax : ∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ Y.card)
    {u₁ u₂ : V} (hu₁Y : u₁ ∉ Y) (hu₂Y : u₂ ∉ Y) (hadj12 : G.Adj u₁ u₂)
    (h1_has : ∃ a ∈ Y, G.Adj u₁ a) : False := by
  classical
  have hV3 : 3 ≤ Fintype.card V := hY3.trans Y.card_le_univ
  let f := @false_of_metricDim_eq_card_sub_two_of_dist_vals V _ G hconn hdim hV3
  have hd1 {a b : V} (h : G.Adj a b) : G.dist a b = 1 := dist_eq_one_iff_adj.mpr h
  have hdy {a b : V} (ha : a ∈ Y) (hb : b ∈ Y) (hab : a ≠ b) : G.dist a b = 1 :=
    hd1 (hYcliq ha hb hab)
  have hd_out {a b : V} (ha : a ∈ Y) (hb : b ∉ Y) (hn : ¬ G.Adj a b) : G.dist a b = 2 :=
    dist_eq_two_of_ne_of_not_adj hconn hd2 (fun h ↦ hb (h ▸ ha)) hn
  have hd_in {a b : V} (ha : a ∈ Y) (hb : b ∉ Y) (hn : ¬ G.Adj a b) : G.dist b a = 2 :=
    G.dist_comm.trans (hd_out ha hb hn)
  by_cases hex_common : ∃ y ∈ Y, ¬ G.Adj u₁ y ∧ ¬ G.Adj u₂ y
  · obtain ⟨y, hyY, hn1y, hn2y⟩ := hex_common
    by_cases hex_diff : ∃ z ∈ Y, (G.Adj u₁ z ∧ ¬ G.Adj u₂ z) ∨ (G.Adj u₂ z ∧ ¬ G.Adj u₁ z)
    · obtain ⟨z, hzY, hcase⟩ := hex_diff
      have hzy : z ≠ y := fun h ↦ by subst h; rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
      obtain ⟨y', hy'Y, hy'y, hy'z⟩ := exists_third_in_finset hY3 hyY hzY hzy.symm
      have hdz12 : (G.dist z u₁ = 1 ∧ G.dist z u₂ = 2) ∨ (G.dist z u₁ = 2 ∧ G.dist z u₂ = 1) :=
        hcase.elim (fun h ↦ .inl ⟨hd1 h.1.symm, hd_out hzY hu₂Y fun h' ↦ h.2 h'.symm⟩)
          (fun h ↦ .inr ⟨hd_out hzY hu₁Y fun h' ↦ h.2 h'.symm, hd1 h.1.symm⟩)
      exact f rfl rfl (hdy hzY hy'Y hy'z.symm) (hd_out hyY hu₁Y fun h ↦ hn1y h.symm)
        (hd_out hyY hu₂Y fun h ↦ hn2y h.symm) (hdy hyY hy'Y hy'y.symm) (by omega) (by omega)
    · push Not at hex_diff; obtain ⟨a, haY, h1a⟩ := h1_has
      have h2a : G.Adj u₂ a := (hex_diff a haY).1 h1a
      let A : Finset V := Y.filter fun z ↦ G.Adj u₁ z
      have hA_card : A.card + 2 ≤ Y.card := by
        have h2A : ∀ x ∈ insert u₂ A, ∀ y ∈ insert u₂ A, x ≠ y → G.Adj x y := fun x hx y hy hxy ↦ by
          simp only [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact (hxy rfl).elim
          · exact (hex_diff y (Finset.mem_filter.mp hy).1).1 (Finset.mem_filter.mp hy).2
          · exact ((hex_diff x (Finset.mem_filter.mp hx).1).1 (Finset.mem_filter.mp hx).2).symm
          · exact hYcliq (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
        have h12A : G.IsClique ((insert u₁ (insert u₂ A) : Finset V) : Set V) :=
          fun x hx y hy hxy ↦ by
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact (hxy rfl).elim
            · exact hy.elim (fun h ↦ h ▸ hadj12) fun h ↦ (Finset.mem_filter.mp h).2
            · exact (hx.elim (fun h ↦ h ▸ hadj12) fun h ↦ (Finset.mem_filter.mp h).2).symm
            · exact h2A x (Finset.mem_insert.mpr hx) y (Finset.mem_insert.mpr hy) hxy
        have := hYmax _ h12A
        have hu₁_not : u₁ ∉ insert u₂ A := by simp [hadj12.ne, A, hu₁Y]
        have hu₂_not : u₂ ∉ A := by simp [A, hu₂Y]
        rw [Finset.card_insert_of_notMem hu₁_not, Finset.card_insert_of_notMem hu₂_not] at this
        omega
      have hAY : (Y \ A).card + A.card = Y.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun z ↦ G.Adj u₁ z) Y)
      obtain ⟨y₁, hy₁B, y₂, hy₂B, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Y \ A).card)
      obtain ⟨hy₁Y, hn1y1'⟩ := Finset.mem_sdiff.mp hy₁B
      obtain ⟨hy₂Y, hn1y2'⟩ := Finset.mem_sdiff.mp hy₂B
      have hn1y1 : ¬ G.Adj u₁ y₁ := fun h ↦ hn1y1' (Finset.mem_filter.mpr ⟨hy₁Y, h⟩)
      have hn1y2 : ¬ G.Adj u₁ y₂ := fun h ↦ hn1y2' (Finset.mem_filter.mpr ⟨hy₂Y, h⟩)
      exact f (hd1 h2a) (hd1 hadj12.symm)
        (hd_in hy₁Y hu₂Y fun h ↦ hn1y1 ((hex_diff y₁ hy₁Y).2 h.symm))
        (hdy hy₂Y haY fun h ↦ hn1y2 (h ▸ h1a)) (hd_out hy₂Y hu₁Y fun h ↦ hn1y2 h.symm)
        (hdy hy₂Y hy₁Y hy12.symm) (by omega) (by omega)
  · push Not at hex_common
    obtain ⟨y₁, hy₁Y, hn1y1⟩ := exists_not_adj_of_max_clique hYcliq hYmax hu₁Y
    obtain ⟨y₂, hy₂Y, hn2y2⟩ := exists_not_adj_of_max_clique hYcliq hYmax hu₂Y
    have h2y1 : G.Adj u₂ y₁ := hex_common y₁ hy₁Y hn1y1
    have h1y2 : G.Adj u₁ y₂ := by by_contra hn; exact hn2y2 (hex_common y₂ hy₂Y hn)
    have hy12 : y₁ ≠ y₂ := fun h ↦ hn1y1 (h ▸ h1y2)
    obtain ⟨y₃, hy₃Y, hy31, hy32⟩ := exists_third_in_finset hY3 hy₁Y hy₂Y hy12
    have hcontra_asym : ∀ (v₁ v₂ w₁ w₂ : V), v₁ ∉ Y → v₂ ∉ Y → G.Adj v₁ v₂ →
        w₁ ∈ Y → w₂ ∈ Y → w₁ ≠ y₃ → w₂ ≠ y₃ →
        ¬ G.Adj v₁ w₁ → G.Adj v₂ w₁ → G.Adj v₁ w₂ → ¬ G.Adj v₂ y₃ → False :=
      fun v₁ v₂ w₁ w₂ hv₁Y hv₂Y hv12 hw₁Y hw₂Y hw13 hw23 hnv1w1 hv2w1 hv1w2 hnv2y3 ↦
        f (hd1 hv12) (hd_in hw₁Y hv₁Y fun h ↦ hnv1w1 h.symm) (hd1 hv1w2)
          (hd_out hy₃Y hv₂Y fun h ↦ hnv2y3 h.symm) (hdy hy₃Y hw₁Y hw13.symm)
          (hdy hy₃Y hw₂Y hw23.symm) (by omega) (by omega)
    by_cases h1y3 : G.Adj u₁ y₃
    · by_cases h2y3 : G.Adj u₂ y₃
      · exact f (hd_out hy₁Y hu₁Y fun h ↦ hn1y1 h.symm) (hd1 h2y1.symm)
          (hdy hy₁Y hy₃Y hy31.symm) (hd1 h1y2.symm)
          (hd_out hy₂Y hu₂Y fun h ↦ hn2y2 h.symm) (hdy hy₂Y hy₃Y hy32.symm) (by omega) (by omega)
      · exact hcontra_asym u₁ u₂ y₁ y₂ hu₁Y hu₂Y hadj12 hy₁Y hy₂Y hy31.symm hy32.symm
          hn1y1 h2y1 h1y2 h2y3
    · exact hcontra_asym u₂ u₁ y₂ y₁ hu₂Y hu₁Y hadj12.symm hy₂Y hy₁Y hy32.symm hy31.symm
        hn2y2 h1y2 h2y1 h1y3

private def completeJoinCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    completeJoin G₁ H₁ ≃g completeJoin G₂ H₂ where
  toEquiv := e₁.toEquiv.sumCongr e₂.toEquiv
  map_rel_iff' {a b} := by
    rcases a with a | a <;> rcases b with b | b <;> simp [e₁.map_rel_iff, e₂.map_rel_iff]

private noncomputable def completeJoinTopIso {V W : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} (A : Finset V)
    (hAcliq : G.IsClique (A : Set V)) (hAT : ∀ a ∈ A, ∀ t ∉ A, G.Adj a t)
    (eT : (Finset.univ \ A : Finset V) ≃ W)
    (hTadj : ∀ t₁ t₂ : (Finset.univ \ A : Finset V), H.Adj (eT t₁) (eT t₂) ↔ G.Adj t₁.1 t₂.1) :
    G ≃g completeJoin (⊤ : SimpleGraph (Fin A.card)) H where
  toEquiv := (finsetComplEquiv A).trans
    (Equiv.sumCongr (Equiv.refl _) ((Finset.univ \ A).equivFin.symm.trans eT))
  map_rel_iff' {x y} := by
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · simp only [Equiv.trans_apply, finsetComplEquiv_of_mem A hxA, finsetComplEquiv_of_mem A hyA,
        Equiv.sumCongr_apply, Sum.map_inl, completeJoin_adj_inl, top_adj, Equiv.coe_refl, id_eq,
        ne_eq, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
      exact ⟨fun hxy ↦ hAcliq hxA hyA hxy, Adj.ne⟩
    · simp [finsetComplEquiv_of_mem A hxA, finsetComplEquiv_of_notMem A hyA, hAT x hxA y hyA]
    · simp [finsetComplEquiv_of_notMem A hxA, finsetComplEquiv_of_mem A hyA, (hAT y hyA x hxA).symm]
    · simp [finsetComplEquiv_of_notMem A hxA, finsetComplEquiv_of_notMem A hyA,
        hTadj ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩⟩
          ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyA⟩⟩]

private lemma nonbipartite_metricDim_eq_card_sub_two_structure {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 4 ≤ Fintype.card V)
    (hnbip : ¬ G.IsBipartite) (hd2 : ∀ u v : V, G.dist u v ≤ 2)
    (hdim : G.metricDim = Fintype.card V - 2) :
    (∃ (s t : ℕ), 1 ≤ s ∧ 2 ≤ t ∧ s + t = Fintype.card V ∧
      Nonempty (G ≃g completeJoin (⊤ : SimpleGraph (Fin s)) (⊥ : SimpleGraph (Fin t)))) ∨
    (∃ (s t : ℕ), 1 ≤ s ∧ 1 ≤ t ∧ s + 1 + t = Fintype.card V ∧
      Nonempty (G ≃g completeJoin (⊤ : SimpleGraph (Fin s))
        ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin t))))) := by
  classical
  obtain ⟨t₀, ht₀⟩ : ∃ t : Finset V, G.IsNClique 3 t := by_contra fun h ↦
    not_cliqueFree_three_of_not_isBipartite hconn hn hnbip hd2 hdim fun t ht ↦ h ⟨t, ht⟩
  let cliques := Finset.univ.powerset.filter fun S : Finset V ↦ G.IsClique (S : Set V)
  have ht₀_mem : t₀ ∈ cliques := by simp [cliques, ht₀.1]
  obtain ⟨Y, hYmem, hYmax_all⟩ := Finset.exists_max_image cliques Finset.card ⟨t₀, ht₀_mem⟩
  have hYcliq : G.IsClique (Y : Set V) := (Finset.mem_filter.mp hYmem).2
  have hY3 : 3 ≤ Y.card := ht₀.2 ▸ hYmax_all t₀ ht₀_mem
  have hV3 : 3 ≤ Fintype.card V := hY3.trans Y.card_le_univ
  let f := @false_of_metricDim_eq_card_sub_two_of_dist_vals V _ G hconn hdim hV3
  have hd1 {a b : V} (h : G.Adj a b) : G.dist a b = 1 := dist_eq_one_iff_adj.mpr h
  have hdy {a b : V} (ha : a ∈ Y) (hb : b ∈ Y) (hab : a ≠ b) : G.dist a b = 1 :=
    hd1 (hYcliq ha hb hab)
  have hd_out {a b : V} (ha : a ∈ Y) (hb : b ∉ Y) (hn' : ¬ G.Adj a b) : G.dist a b = 2 :=
    dist_eq_two_of_ne_of_not_adj hconn hd2 (fun h ↦ hb (h ▸ ha)) hn'
  have hYmax (S : Finset V) (hS : G.IsClique (S : Set V)) : S.card ≤ Y.card :=
    hYmax_all S (by simp [cliques, hS])
  let U : Finset V := Finset.univ \ Y
  have hU_card_sum : Y.card + U.card = Fintype.card V := by
    rw [add_comm]; simpa [U] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y)
  obtain ⟨u₁, hu₁⟩ : U.Nonempty := by
    by_contra hU0; rw [Finset.not_nonempty_iff_eq_empty] at hU0
    have hY_univ : Y = Finset.univ := by simpa [U] using hU0
    have htop : G = ⊤ := by
      ext a b; simp only [top_adj]; refine ⟨Adj.ne, fun hab ↦ hYcliq ?_ ?_ hab⟩ <;> simp [hY_univ]
    rw [htop, Iso.metricDim_eq (Iso.completeGraph (Fintype.equivFin V)),
      top_metricDim_eq_card_sub_one (by omega)] at hdim; omega
  have hu₁Y : u₁ ∉ Y := (Finset.mem_sdiff.mp hu₁).2
  let A : Finset V := Y.filter fun y ↦ G.Adj u₁ y; let B : Finset V := Y.filter fun y ↦ ¬ G.Adj u₁ y
  have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hAB_union : A ∪ B = Y := by ext y; by_cases hy : G.Adj u₁ y <;> simp [A, B, hy]
  have hAB_sum : A.card + B.card = Y.card :=
    (Finset.card_union_of_disjoint hAB_disj).symm.trans (congrArg Finset.card hAB_union)
  obtain ⟨y_b, hy_bY, hnuy_b⟩ := exists_not_adj_of_max_clique hYcliq hYmax hu₁Y
  have hB_ne : B.Nonempty := ⟨y_b, Finset.mem_filter.mpr ⟨hy_bY, hnuy_b⟩⟩
  have hA_compl_sum : A.card + (Finset.univ \ A).card = Fintype.card V := by
    rw [add_comm]; simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  have hAcliq : G.IsClique (A : Set V) := fun a ha b hb hab ↦
    hYcliq (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have hex_nbr {w : V} (hwY : w ∉ Y) : ∃ z : V, G.Adj w z := by
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < Y.card); obtain ⟨q⟩ := hconn w y₀
    cases q with | nil => exact (hwY hy₀).elim | @cons _ z _ hwz _ => exact ⟨z, hwz⟩
  by_cases hU1 : U.card = 1
  · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hU1
    obtain rfl : u₁ = u := Finset.mem_singleton.mp (hu_eq ▸ hu₁)
    have hwU (z : V) (hzY : z ∉ Y) : z ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzY⟩
    have hA_ne : A.Nonempty := by
      obtain ⟨w, huw⟩ := hex_nbr hu₁Y
      refine ⟨w, Finset.mem_filter.mpr ⟨by_contra fun hwY ↦ ?_, huw⟩⟩
      exact G.loopless.irrefl u₁ ((Finset.mem_singleton.mp (hu_eq ▸ hwU w hwY)) ▸ huw)
    have hnotA {v : V} : v ∉ A ↔ v = u₁ ∨ v ∈ B := by
      by_cases hvu : v = u₁; · simp [hvu, A, hu₁Y]
      · have hvY : v ∈ Y := by_contra fun hvY ↦ hvu (Finset.mem_singleton.mp (hu_eq ▸ hwU v hvY))
        have hvAB : v ∈ A ∨ v ∈ B := by simpa [← hAB_union] using hvY
        simp only [hvu, false_or]
        exact ⟨fun hvA ↦ hvAB.resolve_left hvA,
          fun hvB hvA ↦ Finset.disjoint_left.mp hAB_disj hvA hvB⟩
    have hBt_ne {t : V} (htB : t ∈ B) : t ≠ u₁ := fun h ↦ hu₁Y (h ▸ (Finset.mem_filter.mp htB).1)
    let e2 : (Finset.univ \ A : Finset V) ≃ Fin 1 ⊕ Fin B.card :=
      { toFun := fun ⟨v, hv⟩ ↦ if hvu : v = u₁ then .inl 0
          else .inr (B.equivFin ⟨v, (hnotA.mp (Finset.mem_sdiff.mp hv).2).resolve_left hvu⟩)
        invFun | .inl _ => ⟨u₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₁, hnotA.mpr (.inl rfl)⟩⟩
               | .inr j => ⟨(B.equivFin.symm j).1,
                   Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotA.mpr (.inr (B.equivFin.symm j).2)⟩⟩
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (by by_cases hvu : v = u₁ <;> simp [hvu])
        right_inv | .inl 0 => by simp | .inr j => by simp [hBt_ne (B.equivFin.symm j).2] }
    refine Or.inr ⟨A.card, B.card, Finset.card_pos.mpr hA_ne, Finset.card_pos.mpr hB_ne, by omega,
      ⟨(completeJoinTopIso A hAcliq
        (fun a ha t ht ↦ (hnotA.mp ht).elim (fun h ↦ h ▸ ((Finset.mem_filter.mp ha).2).symm)
          fun htB ↦ hYcliq (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp htB).1
            (fun h ↦ Finset.disjoint_left.mp hAB_disj ha (h ▸ htB)))
        e2 (fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ by
          dsimp [e2]
          rcases hnotA.mp (Finset.mem_sdiff.mp ht₁).2 with rfl | ht₁B <;>
            rcases hnotA.mp (Finset.mem_sdiff.mp ht₂).2 with rfl | ht₂B
          · simp
          · simp [hBt_ne ht₂B, (Finset.mem_filter.mp ht₂B).2]
          · simp only [hBt_ne ht₁B, ↓reduceDIte, sum_adj, false_iff]
            exact fun (h : G.Adj t₁ t₂) ↦ (Finset.mem_filter.mp ht₁B).2 h.symm
          · simp only [hBt_ne ht₁B, hBt_ne ht₂B, ↓reduceDIte, sum_adj, top_adj, ne_eq,
              EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
            exact ⟨fun h ↦ hYcliq (Finset.mem_filter.mp ht₁B).1 (Finset.mem_filter.mp ht₂B).1 h,
              Adj.ne⟩)).trans (completeJoinCongr Iso.refl
                ((SimpleGraph.Iso.completeGraph (finCongr (by omega))).sumCongr Iso.refl))⟩⟩
  · have hU2 : 2 ≤ U.card := by have := Finset.card_pos.mpr ⟨u₁, hu₁⟩; omega
    have hU_indep : ∀ w₁ ∈ U, ∀ w₂ ∈ U, ¬ G.Adj w₁ w₂ := fun w₁ hw₁ w₂ hw₂ hadj12 ↦ by
      have hw₁Y := (Finset.mem_sdiff.mp hw₁).2; have hw₂Y := (Finset.mem_sdiff.mp hw₂).2
      by_cases h1_has : ∃ a ∈ Y, G.Adj w₁ a
      · exact not_adj_of_max_clique_complement_of_has_neighbor hconn hd2 hdim
          hYcliq hY3 hYmax hw₁Y hw₂Y hadj12 h1_has
      · push Not at h1_has; obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
        obtain ⟨a, haY, _, _, _⟩ := exists_edge_out_of_finset Y (hconn y₀ w₁).some hy₀ hw₁Y
        obtain ⟨w', hw1w', hw'a⟩ := exists_mid_of_dist_eq_two hconn (dist_eq_two_of_ne_of_not_adj
          hconn hd2 (fun (h : w₁ = a) ↦ hw₁Y (h ▸ haY)) (h1_has a haY))
        exact not_adj_of_max_clique_complement_of_has_neighbor hconn hd2 hdim
          hYcliq hY3 hYmax (fun h ↦ h1_has w' h hw1w') hw₁Y hw1w'.symm ⟨a, haY, hw'a⟩
    have hU_has_nbr : ∀ w ∈ U, ∃ a ∈ Y, G.Adj w a := fun w hw ↦ by
      obtain ⟨z, hwz⟩ := hex_nbr (Finset.mem_sdiff.mp hw).2
      exact ⟨z, by_contra fun hzY ↦ hU_indep w hw z (by simp [U, hzY]) hwz, hwz⟩
    have hU_same_nbr : ∀ w₁ ∈ U, ∀ w₂ ∈ U, ∀ z ∈ Y, G.Adj w₁ z ↔ G.Adj w₂ z := by
      suffices hdir : ∀ w₁ ∈ U, ∀ w₂ ∈ U, ∀ z ∈ Y, G.Adj w₁ z → G.Adj w₂ z from
        fun w₁ hw₁ w₂ hw₂ z hz ↦ ⟨hdir w₁ hw₁ w₂ hw₂ z hz, hdir w₂ hw₂ w₁ hw₁ z hz⟩
      intro w₁ hw₁ w₂ hw₂ z hzY h1z; by_contra hn2z
      have hw₁Y := (Finset.mem_sdiff.mp hw₁).2; have hw₂Y := (Finset.mem_sdiff.mp hw₂).2
      obtain ⟨y, hyY, hn1y⟩ := exists_not_adj_of_max_clique hYcliq hYmax hw₁Y
      have hzy : z ≠ y := fun h ↦ hn1y (h ▸ h1z)
      have hdz1 := hd1 h1z.symm; have hdz2 := hd_out hzY hw₂Y fun h ↦ hn2z h.symm
      have hdy1 := hd_out hyY hw₁Y fun h ↦ hn1y h.symm
      by_cases h2y : G.Adj w₂ y
      · obtain ⟨y₃, hy₃Y, hy3z, hy3y⟩ := exists_third_in_finset hY3 hzY hyY hzy
        exact f hdz1 hdz2 (hdy hzY hy₃Y hy3z.symm) hdy1 (hd1 h2y.symm)
          (hdy hyY hy₃Y hy3y.symm) (by omega) (by omega)
      · obtain ⟨a, haY, h2a⟩ := hU_has_nbr w₂ hw₂
        exact f hdz1 hdz2 (hdy hzY haY fun h ↦ hn2z (h ▸ h2a)) hdy1
          (hd_out hyY hw₂Y fun h ↦ h2y h.symm) (hdy hyY haY fun h ↦ h2y (h ▸ h2a))
          (by omega) (by omega)
    obtain ⟨u₂, hu₂, hu12⟩ := Finset.exists_mem_ne (by omega : 1 < U.card) u₁
    have hu₂Y : u₂ ∉ Y := (Finset.mem_sdiff.mp hu₂).2
    obtain ⟨a₀, ha₀Y, h1a₀⟩ := hU_has_nbr u₁ hu₁
    have hA_ne : A.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀Y, h1a₀⟩⟩
    have hB_eq1 : B.card = 1 := by
      by_contra hB1
      obtain ⟨y₁, hy₁B, y₂, hy₂B, hy12⟩ :=
        Finset.one_lt_card.mp (by have := Finset.card_pos.mpr hB_ne; omega : 1 < B.card)
      have h2a₀ : G.Adj u₂ a₀ := (hU_same_nbr u₁ hu₁ u₂ hu₂ a₀ ha₀Y).mp h1a₀
      have hy₁Y := (Finset.mem_filter.mp hy₁B).1; have hy₂Y := (Finset.mem_filter.mp hy₂B).1
      have hn1y1 := (Finset.mem_filter.mp hy₁B).2; have hn1y2 := (Finset.mem_filter.mp hy₂B).2
      exact f (hd1 h2a₀) (dist_eq_two_of_ne_of_not_adj hconn hd2 hu12 (hU_indep u₂ hu₂ u₁ hu₁))
        (dist_eq_two_of_ne_of_not_adj hconn hd2 (fun h ↦ hu₂Y (h ▸ hy₁Y))
          fun h ↦ hn1y1 ((hU_same_nbr u₁ hu₁ u₂ hu₂ y₁ hy₁Y).mpr h))
        (hdy hy₂Y ha₀Y fun h ↦ hn1y2 (h ▸ h1a₀)) (hd_out hy₂Y hu₁Y fun h ↦ hn1y2 h.symm)
        (hdy hy₂Y hy₁Y hy12.symm) (by omega) (by omega)
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hB_eq1
    have hbB : b ∈ B := hb_eq ▸ Finset.mem_singleton_self b
    have hbY := (Finset.mem_filter.mp hbB).1; have hn1b := (Finset.mem_filter.mp hbB).2
    have hnotA {v : V} : v ∉ A ↔ v = b ∨ v ∈ U := by
      by_cases hvY : v ∈ Y
      · have hvAB : v ∈ A ∨ v = b := (by simpa [← hAB_union, hb_eq] using hvY : v = b ∨ v ∈ A).symm
        simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, hvY, not_true_eq_false, or_false]
        exact ⟨fun hvA ↦ hvAB.resolve_left hvA,
          fun hvb hvA ↦ Finset.disjoint_left.mp hAB_disj hvA (hb_eq ▸ Finset.mem_singleton.mpr hvb)⟩
      · simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, hvY, not_false_eq_true,
          or_true, iff_true]
        exact fun hvA ↦ hvY (Finset.mem_filter.mp hvA).1
    refine Or.inl ⟨A.card, (Finset.univ \ A).card, Finset.card_pos.mpr hA_ne, by omega,
      hA_compl_sum, ⟨completeJoinTopIso A hAcliq
        (fun a ha t ht ↦ (hnotA.mp ht).elim
          (fun h ↦ h ▸ hYcliq (Finset.mem_filter.mp ha).1 hbY
            (fun h' ↦ Finset.disjoint_left.mp hAB_disj ha (h' ▸ hbB)))
          fun htU ↦ ((hU_same_nbr u₁ hu₁ t htU a (Finset.mem_filter.mp ha).1).mp
            (Finset.mem_filter.mp ha).2).symm)
        (Finset.univ \ A).equivFin (fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ by
          simp only [bot_adj, false_iff]
          rcases hnotA.mp (Finset.mem_sdiff.mp ht₁).2 with ht₁b | ht₁U <;>
            rcases hnotA.mp (Finset.mem_sdiff.mp ht₂).2 with ht₂b | ht₂U
          · rw [ht₁b, ht₂b]; exact G.loopless.irrefl _
          · rw [ht₁b]; exact fun h ↦ hn1b ((hU_same_nbr u₁ hu₁ t₂ ht₂U b hbY).mpr h.symm)
          · rw [ht₂b]; exact fun h ↦ hn1b ((hU_same_nbr u₁ hu₁ t₁ ht₁U b hbY).mpr h)
          · exact hU_indep t₁ ht₁U t₂ ht₂U)⟩⟩

private lemma distKDim_eq_metricDim_of_dist_le_two {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hd2 : ∀ u v : V, G.dist u v ≤ 2) {k : ℕ} (hk : 1 ≤ k) :
    G.distKDim k = G.metricDim := by
  refine G.distKDim_eq_metricDim_of_ediam_le (iSup_le fun u ↦ iSup_le fun v ↦ ?_)
  rw [← (hconn u v).coe_dist_eq_edist]; exact Nat.cast_le.mpr ((hd2 u v).trans (by omega))

private lemma dim_card_sub_two_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) :
    G.metricDim = Fintype.card V - 2 ↔ IsNearExtremalGraph G := by
  refine ⟨fun hdim ↦ ?_, isNearExtremalFamily_metricDim_eq hn⟩
  have hd2 := dist_le_two_of_metricDim_eq_card_sub_two hconn hn hdim
  by_cases hbip : G.IsBipartite
  · exact Or.inl (nonempty_iso_completeBipartite_of_isBipartite_of_dist_le_two hconn hn hbip hd2)
  · exact Or.inr (nonbipartite_metricDim_eq_card_sub_two_structure hconn hn hbip hd2 hdim)

/-- Characterization of connected finite graphs of order `n ≥ 2` with metric dimension `1`,
`n - 2` (for `n ≥ 4`), or `n - 1`. -/
theorem dim_characterization {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (G.metricDim = 1 ↔ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))) ∧
    (4 ≤ Fintype.card V → (G.metricDim = Fintype.card V - 2 ↔ IsNearExtremalGraph G)) ∧
    (G.metricDim = Fintype.card V - 1 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))))) :=
  ⟨⟨nonempty_iso_pathGraph_of_metricDim_eq_one hconn,
    fun ⟨e⟩ ↦ (Iso.metricDim_eq e).trans (pathGraph_metricDim_eq_one hn)⟩,
   dim_card_sub_two_iff hconn, metricDim_eq_card_sub_one_iff hconn hn⟩

/-- Characterization of connected finite graphs of order `n ≥ 4` with distance-`k` dimension
`n - 2` for `k ≥ 2`. -/
theorem n2charj2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    G.distKDim k = Fintype.card V - 2 ↔ IsNearExtremalGraph G := by
  refine ⟨fun hdim ↦ (dim_card_sub_two_iff hconn hn).mp
      ((distKDim_eq_metricDim_of_dist_le_two hconn (fun u v ↦ by
        by_contra hlt; push Not at hlt
        have := distKDim_le_card_sub_three_of_three_le_dist hconn hk (by omega : 3 ≤ G.dist u v)
        omega) (by omega)).symm.trans hdim), ?_⟩
  rintro (⟨s, t, hs, ht, hst, ⟨e⟩⟩ | ⟨s, t, hs, ht, hst, ⟨e⟩⟩ | ⟨s, t, hs, ht, hst, ⟨e⟩⟩)
  · obtain ⟨_, hd, hm⟩ := completeBipartite_props hs ht (by omega)
    rw [Iso.distKDim_eq e, distKDim_eq_metricDim_of_dist_le_two ‹_› hd (by omega), hm]; omega
  · obtain ⟨_, hd, hm⟩ := completeJoin_top_bot_props hs ht
    rw [Iso.distKDim_eq e, distKDim_eq_metricDim_of_dist_le_two ‹_› hd (by omega), hm]; omega
  · obtain ⟨_, hd, hm⟩ := completeJoin_top_union_props hs ht
    rw [Iso.distKDim_eq e, distKDim_eq_metricDim_of_dist_le_two ‹_› hd (by omega), hm]; omega

private lemma distKDim_one_eq_card_sub_two_of_metricDim_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 4 ≤ Fintype.card V)
    (hmdim : G.metricDim = Fintype.card V - 2) : G.distKDim 1 = Fintype.card V - 2 := by
  have := hmdim ▸ G.metricDim_le_distKDim 1
  have := G.distKDim_le_card_sub_one_of_connected hconn (by omega) 1
  have hne : G.distKDim 1 ≠ Fintype.card V - 1 := fun h ↦ by
    obtain ⟨e⟩ := ((adj_characterization hconn (by omega)).2).mp h
    have := (Iso.metricDim_eq e).symm.trans hmdim
    rw [top_metricDim_eq_card_sub_one (by omega)] at this; omega
  omega

/-- Characterization of connected finite graphs of order `n ≥ 4` with distance-`1` dimension
`n - 2`. -/
theorem n2charj1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) :
    G.distKDim 1 = Fintype.card V - 2 ↔
      IsNearExtremalGraph G ∨
      (Fintype.card V = 4 ∧ Nonempty (G ≃g SimpleGraph.pathGraph 4)) := by
  classical
  have hd1 {a b : V} (h : G.Adj a b) : G.dist a b = 1 := dist_eq_one_iff_adj.mpr h
  have hpos {a b : V} (h : a ≠ b) : 1 ≤ G.dist a b := hconn.pos_dist_of_ne h
  refine ⟨fun hdim ↦ ?_, ?_⟩
  · let g := @false_of_distKDim_eq_card_sub_two_of_dist_vals V _ G hconn 1 hdim
    have hd3 : ∀ a b : V, G.dist a b ≤ 3 := fun a b ↦ by
      by_contra hlt; push Not at hlt; obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a b
      have hdg {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 4) :=
        dist_getVert_eq_sub hconn hp hij (hj.trans (by omega))
      exact g (a := p.getVert 0) (b := p.getVert 2) (c := p.getVert 4) (x := p.getVert 1)
        (y := p.getVert 3) (G.dist_comm.trans (hdg (i := 0) (j := 1) (by omega) (by omega)))
        (hdg (i := 1) (j := 2) (by omega) (by omega)) (hdg (i := 1) (j := 4) (by omega) (by omega))
        (G.dist_comm.trans (hdg (i := 0) (j := 3) (by omega) (by omega)))
        (G.dist_comm.trans (hdg (i := 2) (j := 3) (by omega) (by omega)))
        (hdg (i := 3) (j := 4) (by omega) (by omega)) (by omega) (by have := hp; omega)
    by_cases hd2 : ∀ a b : V, G.dist a b ≤ 2
    · exact Or.inl ((dim_card_sub_two_iff hconn hn).mp
        ((distKDim_eq_metricDim_of_dist_le_two hconn hd2 le_rfl).symm.trans hdim))
    · push Not at hd2; obtain ⟨u, v, huv3⟩ := hd2
      have hduv : G.dist u v = 3 := by have := hd3 u v; omega
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
      let x := p.getVert 1; let y := p.getVert 2
      have hp0 : p.getVert 0 = u := p.getVert_zero
      have hp3 : p.getVert 3 = v := by simpa [hp, hduv] using p.getVert_length
      have hdg {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 3) :=
        dist_getVert_eq_sub hconn hp hij (hj.trans (by omega))
      have hux : G.Adj u x := dist_eq_one_iff_adj.mp (hp0 ▸ hdg (by omega) (by omega))
      have hxy : G.Adj x y := dist_eq_one_iff_adj.mp (hdg (by omega) (by omega))
      have hyv : G.Adj y v := dist_eq_one_iff_adj.mp (hp3 ▸ hdg (by omega) (by omega))
      have hduy : G.dist u y = 2 := hp0 ▸ hdg (by omega) (by omega)
      have hdxv : G.dist x v = 2 := hp3 ▸ hdg (by omega) (by omega)
      have hne4 : u ≠ x ∧ u ≠ y ∧ u ≠ v ∧ x ≠ y ∧ x ≠ v ∧ y ≠ v :=
        ⟨hux.ne, fun h ↦ by simp [h] at hduy, fun h ↦ by simp [h] at hduv,
         hxy.ne, fun h ↦ by simp [h] at hdxv, hyv.ne⟩
      let P : Finset V := {u, x, y, v}
      have hP4 : P.card = 4 := Finset.card_eq_four.mpr ⟨u, x, y, v,
        hne4.1, hne4.2.1, hne4.2.2.1, hne4.2.2.2.1, hne4.2.2.2.2.1, hne4.2.2.2.2.2, rfl⟩
      have hcard4 : Fintype.card V = 4 := by
        by_contra hne_card
        obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, hP4]; omega)
        obtain ⟨p₀, hp₀P, t, htP, hadj_pt⟩ :=
          exists_edge_out_of_finset P (hconn u w₀).some (by simp [P]) (Finset.mem_sdiff.mp hw₀).2
        simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at htP
        obtain ⟨htu, htx, hty, htv⟩ := htP
        have hdvu : G.dist v u = 3 := G.dist_comm.trans hduv
        have hdvx : G.dist v x = 2 := G.dist_comm.trans hdxv
        by_cases htv_adj : G.Adj t v
        · by_cases htx_adj : G.Adj t x
          · have := hconn.one_lt_dist_of_ne_of_not_adj htu fun h ↦
              absurd (dist_le_two_of_adj_adj h.symm htv_adj) (by omega)
            exact g (a := u) (b := y) (c := x) (x := t) (y := v) rfl rfl (hd1 htx_adj)
              hdvu (hd1 hyv.symm) hdvx ⟨hpos htu, hpos hty, by omega⟩ (by omega)
          · have := G.dist_comm ▸ hconn.one_lt_dist_of_ne_of_not_adj htx htx_adj
            exact g (a := y) (b := t) (c := u) (x := v) (y := x) (hd1 hyv.symm) (hd1 htv_adj.symm)
              hdvu (hd1 hxy) rfl (hd1 hux.symm) ⟨by omega, by omega⟩ (by omega)
        · by_cases hty_adj : G.Adj t y
          · have := hconn.one_lt_dist_of_ne_of_not_adj htv htv_adj
            exact g (a := v) (b := x) (c := y) (x := t) (y := u) rfl rfl (hd1 hty_adj)
              hduv (hd1 hux) hduy ⟨hpos htv, hpos htx, by omega⟩ (by omega)
          · have hdyt2 := G.dist_comm ▸ hconn.one_lt_dist_of_ne_of_not_adj hty hty_adj
            have hdu_t : G.dist u t = 1 ∨ 2 ≤ G.dist y t := by
              simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp₀P
              rcases hp₀P with rfl | rfl | rfl | rfl
              exacts [.inl (hd1 hadj_pt), .inr hdyt2,
                (hty_adj hadj_pt.symm).elim, (htv_adj hadj_pt.symm).elim]
            exact g (a := x) (b := t) (c := v) (x := u) (y := y) (hd1 hux) rfl hduv
              (hd1 hxy.symm) rfl (hd1 hyv) ⟨by omega, hpos (Ne.symm htu), by omega⟩ (by omega)
      let idx : Fin 4 → V | 0 => u | 1 => x | 2 => y | 3 => v
      let inv : V → Fin 4 :=
        fun z ↦ if z = u then 0 else if z = x then 1 else if z = y then 2 else 3
      have hne_sym : x ≠ u ∧ y ≠ u ∧ v ≠ u ∧ y ≠ x ∧ v ≠ x ∧ v ≠ y :=
        ⟨hne4.1.symm, hne4.2.1.symm, hne4.2.2.1.symm,
         hne4.2.2.2.1.symm, hne4.2.2.2.2.1.symm, hne4.2.2.2.2.2.symm⟩
      let e : Fin 4 ≃ V :=
        { toFun := idx, invFun := inv
          left_inv := fun i ↦ by fin_cases i <;> simp [idx, inv, hne_sym]
          right_inv := fun z ↦ by
            have hz : z ∈ P := (Finset.eq_univ_of_card P (by rw [hP4, hcard4])) ▸ Finset.mem_univ z
            simp only [P, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> simp [idx, inv, hne_sym] }
      refine Or.inr ⟨hcard4, ⟨{ toEquiv := e.symm, map_rel_iff' := fun {a b} ↦ ?_ }⟩⟩
      obtain ⟨i, rfl⟩ := e.surjective a; obtain ⟨j, rfl⟩ := e.surjective b
      simp only [Equiv.symm_apply_apply]; change (pathGraph 4).Adj i j ↔ G.Adj (idx i) (idx j)
      have hno {a b : V} (h : 2 ≤ G.dist a b) : ¬ G.Adj a b := fun ha ↦ by have := hd1 ha; omega
      have hno' {a b : V} (h : 2 ≤ G.dist a b) : ¬ G.Adj b a := fun ha ↦ hno h ha.symm
      fin_cases i <;> fin_cases j <;>
        (simp only [idx, pathGraph_adj, hux, hux.symm, hxy, hxy.symm, hyv, hyv.symm,
          hno (by omega : 2 ≤ G.dist u y), hno' (by omega : 2 ≤ G.dist u y),
          hno (by omega : 2 ≤ G.dist u v), hno' (by omega : 2 ≤ G.dist u v),
          hno (by omega : 2 ≤ G.dist x v), hno' (by omega : 2 ≤ G.dist x v),
          G.loopless.irrefl]; decide)
  · rintro (h | ⟨hn4, ⟨e⟩⟩)
    · exact distKDim_one_eq_card_sub_two_of_metricDim_eq hconn hn
        (isNearExtremalFamily_metricDim_eq hn h)
    · rw [Iso.distKDim_eq e, hn4]; exact SimpleGraph.distKDim_pathGraph_four_one
end NearExtremalCharacterizations
end Papers.arxiv_2106_08303
