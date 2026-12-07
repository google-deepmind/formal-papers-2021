module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samvel Kh. Darbinyan, Gregory Z. Gutin, "On
   d-panconnected tournaments with large semidegrees", arXiv:2112.08807 (v1),
   https://arxiv.org/abs/2112.08807, DOI: https://doi.org/10.1016/j.disc.2022.112931. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08807.Defs

/-!
# The Exceptional Tournament Family `G` and `G - S`

This module defines the regular tournament family $\mathcal{G}$ of order $6k + 3 \ge 9$ ($k \ge 1$)
and the associated $k$-irregular deleted family $\mathcal{G} - S$ of order $5k + 3$ from Section 3
and Remark 3 of Darbinyan and Gutin (`arXiv:2112.08807v1`,
`main.tex`) under standard Lean axioms:

1. **Definitions** (`IsFamilyGPartition`, `IsFamilyGTournament`, `IsFamilyGMinusS`): full
   structural partition and orientation axioms for `{x, y, z} ∪ A ∪ B ∪ C ∪ S`, along with `_def`
   lemmas and named partition accessors.
2. **Invariance and structural properties**: isomorphism transport (`IsFamilyGPartition.map_iso`,
   `iso_isFamilyGTournament_iff`, `iso_isFamilyGMinusS_iff`), vertex-partition exhaustion,
   order and exact irregularity `k` of every `H` in `IsFamilyGMinusS`, and the missing length-3
   `(x, y)`-path obstruction proving that no `H` in `IsFamilyGMinusS` is strongly panconnected.

## Main declarations

- `Papers.arxiv_2112_08807.IsFamilyGPartition`,
  `Papers.arxiv_2112_08807.IsFamilyGTournament`,
  `Papers.arxiv_2112_08807.IsFamilyGMinusS`
- `Papers.arxiv_2112_08807.iso_isFamilyGTournament_iff`,
  `Papers.arxiv_2112_08807.iso_isFamilyGMinusS_iff`
- `Papers.arxiv_2112_08807.IsFamilyGPartition.induce_compl_isFamilyGMinusS`
- `Papers.arxiv_2112_08807.IsFamilyGMinusS.exists_card_and_irregularity`
- `Papers.arxiv_2112_08807.IsFamilyGPartition.not_hasDirectedPathOfLength_three`
- `Papers.arxiv_2112_08807.IsFamilyGMinusS.not_isStronglyPanconnected`

## Source correspondence

- `main.tex` (Section 3 Definition of `\cal G`, observation L240,
  Remark 3 L242–243).

## Formalization Notes

- See `README.md#formalization-notes` regarding  writing `\cal G` instead of
  `{G - S | G ∈ \cal G}`.
-/

public section

namespace Papers.arxiv_2112_08807

open Digraph Finset Function

section FamilyG
variable {V : Type*}

/-- Structural decomposition witnessing that `T` belongs to the regular tournament family
$\mathcal{G}$ of order `6k + 3 ≥ 9` (`k ≥ 1`) with designated vertex partition
`{x, y, z} ∪ A ∪ B ∪ C ∪ S` satisfying all induced-regularity and arc-orientation conditions. -/
def IsFamilyGPartition [Fintype V] (T : Digraph V) (k : ℕ) (x y z : V)
    (A B C S : Finset V) : Prop :=
  1 ≤ k ∧
  T.IsRegularTournament ∧
  Fintype.card V = 6 * k + 3 ∧
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
  (x ∉ A ∧ x ∉ B ∧ x ∉ C ∧ x ∉ S) ∧
  (y ∉ A ∧ y ∉ B ∧ y ∉ C ∧ y ∉ S) ∧
  (z ∉ A ∧ z ∉ B ∧ z ∉ C ∧ z ∉ S) ∧
  Disjoint A B ∧ Disjoint A C ∧ Disjoint A S ∧
  Disjoint B C ∧ Disjoint B S ∧ Disjoint C S ∧
  A.card = 2 * k - 1 ∧ C.card = 2 * k - 1 ∧ B.card = k + 2 ∧ S.card = k ∧
  IsRegularOn T (A : Set V) ∧
  IsRegularOn T (C : Set V) ∧
  IsRegularOn T {w : V | w = z ∨ w ∈ B ∨ w ∈ S} ∧
  DominatesSet T A B ∧ DominatesSet T A S ∧
  DominatesSet T B C ∧ DominatesSet T S C ∧
  DominatesSet T C A ∧
  (∀ c ∈ C, T.Adj c z) ∧ (∀ a ∈ A, T.Adj z a) ∧
  (T.Adj x y ∧ T.Adj x z ∧ (∀ a ∈ A, T.Adj x a) ∧ (∀ s ∈ S, T.Adj x s)) ∧
  (T.Adj z y ∧ (∀ c ∈ C, T.Adj c y) ∧ (∀ s ∈ S, T.Adj s y)) ∧
  ((∀ a ∈ A, T.Adj y a) ∧ (∀ b ∈ B, T.Adj y b)) ∧
  ((∀ b ∈ B, T.Adj b x) ∧ (∀ c ∈ C, T.Adj c x))

/-- Definitional unfolding of `IsFamilyGPartition`. -/
lemma isFamilyGPartition_def [Fintype V] (T : Digraph V) (k : ℕ) (x y z : V)
    (A B C S : Finset V) :
    IsFamilyGPartition T k x y z A B C S =
      (1 ≤ k ∧ T.IsRegularTournament ∧ Fintype.card V = 6 * k + 3 ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        (x ∉ A ∧ x ∉ B ∧ x ∉ C ∧ x ∉ S) ∧
        (y ∉ A ∧ y ∉ B ∧ y ∉ C ∧ y ∉ S) ∧
        (z ∉ A ∧ z ∉ B ∧ z ∉ C ∧ z ∉ S) ∧
        Disjoint A B ∧ Disjoint A C ∧ Disjoint A S ∧
        Disjoint B C ∧ Disjoint B S ∧ Disjoint C S ∧
        A.card = 2 * k - 1 ∧ C.card = 2 * k - 1 ∧ B.card = k + 2 ∧ S.card = k ∧
        IsRegularOn T (A : Set V) ∧
        IsRegularOn T (C : Set V) ∧
        IsRegularOn T {w : V | w = z ∨ w ∈ B ∨ w ∈ S} ∧
        DominatesSet T A B ∧ DominatesSet T A S ∧
        DominatesSet T B C ∧ DominatesSet T S C ∧
        DominatesSet T C A ∧
        (∀ c ∈ C, T.Adj c z) ∧ (∀ a ∈ A, T.Adj z a) ∧
        (T.Adj x y ∧ T.Adj x z ∧ (∀ a ∈ A, T.Adj x a) ∧ (∀ s ∈ S, T.Adj x s)) ∧
        (T.Adj z y ∧ (∀ c ∈ C, T.Adj c y) ∧ (∀ s ∈ S, T.Adj s y)) ∧
        ((∀ a ∈ A, T.Adj y a) ∧ (∀ b ∈ B, T.Adj y b)) ∧
        ((∀ b ∈ B, T.Adj b x) ∧ (∀ c ∈ C, T.Adj c x))) := by rfl

/-- Characterization of `IsFamilyGPartition`. -/
@[grind =] theorem isFamilyGPartition_iff [Fintype V] {T : Digraph V} {k : ℕ} {x y z : V}
    {A B C S : Finset V} :
    IsFamilyGPartition T k x y z A B C S ↔
      (1 ≤ k ∧ T.IsRegularTournament ∧ Fintype.card V = 6 * k + 3 ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        (x ∉ A ∧ x ∉ B ∧ x ∉ C ∧ x ∉ S) ∧
        (y ∉ A ∧ y ∉ B ∧ y ∉ C ∧ y ∉ S) ∧
        (z ∉ A ∧ z ∉ B ∧ z ∉ C ∧ z ∉ S) ∧
        Disjoint A B ∧ Disjoint A C ∧ Disjoint A S ∧
        Disjoint B C ∧ Disjoint B S ∧ Disjoint C S ∧
        A.card = 2 * k - 1 ∧ C.card = 2 * k - 1 ∧ B.card = k + 2 ∧ S.card = k ∧
        IsRegularOn T (A : Set V) ∧
        IsRegularOn T (C : Set V) ∧
        IsRegularOn T {w : V | w = z ∨ w ∈ B ∨ w ∈ S} ∧
        DominatesSet T A B ∧ DominatesSet T A S ∧
        DominatesSet T B C ∧ DominatesSet T S C ∧
        DominatesSet T C A ∧
        (∀ c ∈ C, T.Adj c z) ∧ (∀ a ∈ A, T.Adj z a) ∧
        (T.Adj x y ∧ T.Adj x z ∧ (∀ a ∈ A, T.Adj x a) ∧ (∀ s ∈ S, T.Adj x s)) ∧
        (T.Adj z y ∧ (∀ c ∈ C, T.Adj c y) ∧ (∀ s ∈ S, T.Adj s y)) ∧
        ((∀ a ∈ A, T.Adj y a) ∧ (∀ b ∈ B, T.Adj y b)) ∧
        ((∀ b ∈ B, T.Adj b x) ∧ (∀ c ∈ C, T.Adj c x))) := by rfl

/-- Membership in the exceptional regular tournament family $\mathcal{G}$ of order `6k + 3 ≥ 9`. -/
def IsFamilyGTournament [Fintype V] (T : Digraph V) : Prop :=
  ∃ k x y z A B C S, IsFamilyGPartition T k x y z A B C S

/-- Definitional unfolding of `IsFamilyGTournament`. -/
lemma isFamilyGTournament_def [Fintype V] (T : Digraph V) :
    IsFamilyGTournament T = ∃ k x y z A B C S, IsFamilyGPartition T k x y z A B C S := by rfl

/-- Characterization of `IsFamilyGTournament`. -/
@[grind =] theorem isFamilyGTournament_iff [Fintype V] {T : Digraph V} :
    IsFamilyGTournament T ↔ ∃ k x y z A B C S, IsFamilyGPartition T k x y z A B C S := by rfl

/-- Membership in the `k`-irregular exceptional family `{G - S | G ∈ 𝒢}` of order `5k + 3`.
Expressed canonically on `V ⊕ Fin k` so `S` is `Fin k` and `H` is isomorphic to `G - S`. -/
def IsFamilyGMinusS [Fintype V] (H : Digraph V) : Prop :=
  ∃ (k : ℕ) (G : Digraph (V ⊕ Fin k)) (x y z : V ⊕ Fin k) (A B C : Finset (V ⊕ Fin k)),
    IsFamilyGPartition G k x y z A B C (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) ∧
      ∀ u v : V, G.Adj (.inl u) (.inl v) ↔ H.Adj u v

/-- Definitional unfolding of `IsFamilyGMinusS`. -/
lemma isFamilyGMinusS_def [Fintype V] (H : Digraph V) :
    IsFamilyGMinusS H =
      ∃ (k : ℕ) (G : Digraph (V ⊕ Fin k)) (x y z : V ⊕ Fin k) (A B C : Finset (V ⊕ Fin k)),
        IsFamilyGPartition G k x y z A B C (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) ∧
          ∀ u v : V, G.Adj (.inl u) (.inl v) ↔ H.Adj u v := by rfl

/-- Characterization of `IsFamilyGMinusS`. -/
@[grind =] theorem isFamilyGMinusS_iff [Fintype V] {H : Digraph V} :
    IsFamilyGMinusS H ↔
      ∃ (k : ℕ) (G : Digraph (V ⊕ Fin k)) (x y z : V ⊕ Fin k) (A B C : Finset (V ⊕ Fin k)),
        IsFamilyGPartition G k x y z A B C (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) ∧
          ∀ u v : V, G.Adj (.inl u) (.inl v) ↔ H.Adj u v := by rfl

/-- Every tournament in `IsFamilyGTournament` is regular. -/
theorem IsFamilyGTournament.isRegularTournament [Fintype V] {T : Digraph V}
    (hG : IsFamilyGTournament T) : T.IsRegularTournament := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hG
  exact h.2.1

section Accessors
variable [Fintype V] {T : Digraph V} {k : ℕ} {x y z : V} {A B C S : Finset V}

/-- `1 ≤ k` in any `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.one_le_k (h : IsFamilyGPartition T k x y z A B C S) : 1 ≤ k := by
  exact h.1

/-- Ambient tournament regularity in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.isRegularTournament (h : IsFamilyGPartition T k x y z A B C S) :
    T.IsRegularTournament := by
  exact h.2.1

/-- Vertex count `6k + 3` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.card_eq (h : IsFamilyGPartition T k x y z A B C S) :
    Fintype.card V = 6 * k + 3 := by
  exact h.2.2.1

/-- `x ≠ y` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.x_ne_y (h : IsFamilyGPartition T k x y z A B C S) : x ≠ y := by
  exact h.2.2.2.1

/-- `x ≠ z` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.x_ne_z (h : IsFamilyGPartition T k x y z A B C S) : x ≠ z := by
  exact h.2.2.2.2.1

/-- `y ≠ z` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.y_ne_z (h : IsFamilyGPartition T k x y z A B C S) : y ≠ z := by
  exact h.2.2.2.2.2.1

/-- `x ∉ S` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.x_notMem_S (h : IsFamilyGPartition T k x y z A B C S) : x ∉ S := by
  exact h.2.2.2.2.2.2.1.2.2.2

/-- `y ∉ S` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.y_notMem_S (h : IsFamilyGPartition T k x y z A B C S) : y ∉ S := by
  exact h.2.2.2.2.2.2.2.1.2.2.2

/-- `#S = k` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.card_S (h : IsFamilyGPartition T k x y z A B C S) : S.card = k := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSc, _⟩
  exact hSc

/-- `C → A` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.dom_CA (h : IsFamilyGPartition T k x y z A B C S) :
    DominatesSet T C A := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hCA, _⟩
  exact hCA

/-- `C → z` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.adj_z_of_mem_C (h : IsFamilyGPartition T k x y z A B C S)
    {c : V} (hc : c ∈ C) : T.Adj c z := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hCz, _⟩
  exact hCz c hc

/-- `z → A` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.z_adj_of_mem_A (h : IsFamilyGPartition T k x y z A B C S)
    {a : V} (ha : a ∈ A) : T.Adj z a := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hzA, _⟩
  exact hzA a ha

/-- `x → y` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.x_adj_y (h : IsFamilyGPartition T k x y z A B C S) : T.Adj x y := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hxOut, _⟩
  exact hxOut.1

/-- `x → S` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.x_adj_of_mem_S (h : IsFamilyGPartition T k x y z A B C S)
    {s : V} (hs : s ∈ S) : T.Adj x s := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hxOut, _⟩
  exact hxOut.2.2.2 s hs

/-- `y → A` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.y_adj_of_mem_A (h : IsFamilyGPartition T k x y z A B C S)
    {a : V} (ha : a ∈ A) : T.Adj y a := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hyOut, _⟩
  exact hyOut.1 a ha

/-- `y → B` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.y_adj_of_mem_B (h : IsFamilyGPartition T k x y z A B C S)
    {b : V} (hb : b ∈ B) : T.Adj y b := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hyOut, _⟩
  exact hyOut.2 b hb

/-- `B → x` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.adj_x_of_mem_B (h : IsFamilyGPartition T k x y z A B C S)
    {b : V} (hb : b ∈ B) : T.Adj b x := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hxIn⟩
  exact hxIn.1 b hb

/-- `C → x` in `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.adj_x_of_mem_C (h : IsFamilyGPartition T k x y z A B C S)
    {c : V} (hc : c ∈ C) : T.Adj c x := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hxIn⟩
  exact hxIn.2 c hc

end Accessors

private lemma disjoint_map_of_inj {W : Type*} (f : V ↪ W) {U₁ U₂ : Finset V}
    (h : Disjoint U₁ U₂) : Disjoint (U₁.map f) (U₂.map f) := by
  rw [Finset.disjoint_left] at h ⊢
  intro w hw₁ hw₂
  rcases Finset.mem_map.mp hw₁ with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hw₂ with ⟨b, hb, hab⟩
  exact h ha ((f.injective hab) ▸ hb)

private lemma notMem_map_of_notMem {W : Type*} (f : V ↪ W) {u : V} {U : Finset V} (hu : u ∉ U) :
    f u ∉ U.map f := by
  intro h
  rcases Finset.mem_map.mp h with ⟨a, ha, hae⟩
  exact hu ((f.injective hae) ▸ ha)

/-- Digraph isomorphisms transport `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.map_iso {W : Type*} [Fintype V] [Fintype W] {T : Digraph V}
    {E : Digraph W} (φ : T.Iso E) {k : ℕ} {x y z : V} {A B C S : Finset V}
    (h : IsFamilyGPartition T k x y z A B C S) :
    IsFamilyGPartition E k (φ x) (φ y) (φ z)
      (A.map φ.toEmbedding) (B.map φ.toEmbedding) (C.map φ.toEmbedding) (S.map φ.toEmbedding) := by
  classical
  rcases h with ⟨hk, hreg, hcard, hxy, hxz, hyz, hxU, hyU, hzU,
    hAB, hAC, hAS, hBC, hBS, hCS, hAc, hCc, hBc, hSc,
    hAreg, hCreg, hzBSreg, hABdom, hASdom, hBCdom, hSCdom, hCA, hCz, hzA,
    hxOut, hyIn, hyOut, hxIn⟩
  have hinj := φ.injective
  have hemb_dom : ∀ {X Y : Finset V}, DominatesSet T X Y →
      DominatesSet E (X.map φ.toEmbedding) (Y.map φ.toEmbedding) := by
    intro X Y hdom
    rw [dominatesSet_iff] at hdom ⊢
    intro _ hu _ hv
    rcases Finset.mem_map.mp hu with ⟨u, huX, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨v, hvY, rfl⟩
    exact φ.map_rel_iff.mpr (hdom u huX v hvY)
  have hzBS_im :
      {w : W | w = φ z ∨ w ∈ B.map φ.toEmbedding ∨ w ∈ S.map φ.toEmbedding} =
        φ '' {w : V | w = z ∨ w ∈ B ∨ w ∈ S} := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
      Set.mem_image]
    constructor
    · rintro (rfl | ⟨b, hb, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨z, .inl rfl, rfl⟩
      · exact ⟨b, .inr (.inl hb), rfl⟩
      · exact ⟨s, .inr (.inr hs), rfl⟩
    · rintro ⟨v, (rfl | hv | hv), rfl⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨v, hv, rfl⟩)
      · exact .inr (.inr ⟨v, hv, rfl⟩)
  have hreg_im : ∀ {U : Finset V}, IsRegularOn T (U : Set V) →
      IsRegularOn E ((U.map φ.toEmbedding : Finset W) : Set W) := by
    intro U hU
    have him : ((U.map φ.toEmbedding : Finset W) : Set W) = φ '' (U : Set V) := by
      ext w; simp
    rw [him]
    exact (iso_isRegularOn_iff φ (U : Set V)).mpr hU
  refine ⟨hk, φ.isRegularTournament_iff.mpr hreg, (Fintype.card_congr φ.toEquiv).symm.trans hcard,
    hinj.ne hxy, hinj.ne hxz, hinj.ne hyz,
    ⟨notMem_map_of_notMem _ hxU.1, notMem_map_of_notMem _ hxU.2.1,
      notMem_map_of_notMem _ hxU.2.2.1, notMem_map_of_notMem _ hxU.2.2.2⟩,
    ⟨notMem_map_of_notMem _ hyU.1, notMem_map_of_notMem _ hyU.2.1,
      notMem_map_of_notMem _ hyU.2.2.1, notMem_map_of_notMem _ hyU.2.2.2⟩,
    ⟨notMem_map_of_notMem _ hzU.1, notMem_map_of_notMem _ hzU.2.1,
      notMem_map_of_notMem _ hzU.2.2.1, notMem_map_of_notMem _ hzU.2.2.2⟩,
    disjoint_map_of_inj _ hAB, disjoint_map_of_inj _ hAC, disjoint_map_of_inj _ hAS,
    disjoint_map_of_inj _ hBC, disjoint_map_of_inj _ hBS, disjoint_map_of_inj _ hCS,
    by simpa, by simpa, by simpa, by simpa, hreg_im hAreg, hreg_im hCreg,
    by rw [hzBS_im]; exact (iso_isRegularOn_iff φ _).mpr hzBSreg,
    hemb_dom hABdom, hemb_dom hASdom, hemb_dom hBCdom, hemb_dom hSCdom, hemb_dom hCA,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc; rcases Finset.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
    exact φ.map_rel_iff.mpr (hCz c₀ hc₀)
  · intro a ha; rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
    exact φ.map_rel_iff.mpr (hzA a₀ ha₀)
  · refine ⟨φ.map_rel_iff.mpr hxOut.1, φ.map_rel_iff.mpr hxOut.2.1, ?_, ?_⟩
    · intro a ha; rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      exact φ.map_rel_iff.mpr (hxOut.2.2.1 a₀ ha₀)
    · intro s hs; rcases Finset.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
      exact φ.map_rel_iff.mpr (hxOut.2.2.2 s₀ hs₀)
  · refine ⟨φ.map_rel_iff.mpr hyIn.1, ?_, ?_⟩
    · intro c hc; rcases Finset.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
      exact φ.map_rel_iff.mpr (hyIn.2.1 c₀ hc₀)
    · intro s hs; rcases Finset.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
      exact φ.map_rel_iff.mpr (hyIn.2.2 s₀ hs₀)
  · refine ⟨?_, ?_⟩
    · intro a ha; rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      exact φ.map_rel_iff.mpr (hyOut.1 a₀ ha₀)
    · intro b hb; rcases Finset.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
      exact φ.map_rel_iff.mpr (hyOut.2 b₀ hb₀)
  · refine ⟨?_, ?_⟩
    · intro b hb; rcases Finset.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
      exact φ.map_rel_iff.mpr (hxIn.1 b₀ hb₀)
    · intro c hc; rcases Finset.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
      exact φ.map_rel_iff.mpr (hxIn.2 c₀ hc₀)

/-- Digraph isomorphisms preserve and reflect `IsFamilyGTournament`. -/
theorem iso_isFamilyGTournament_iff {W : Type*} [Fintype V] [Fintype W] {T : Digraph V}
    {E : Digraph W} (φ : T.Iso E) : IsFamilyGTournament E ↔ IsFamilyGTournament T := by
  exact ⟨fun ⟨k, _, _, _, _, _, _, _, h⟩ ↦ ⟨k, _, _, _, _, _, _, _, h.map_iso φ.symm⟩,
    fun ⟨k, _, _, _, _, _, _, _, h⟩ ↦ ⟨k, _, _, _, _, _, _, _, h.map_iso φ⟩⟩

/-- Every vertex in `V` belongs to `{x, y, z} ∪ A ∪ B ∪ C ∪ S` in any `IsFamilyGPartition`. -/
theorem IsFamilyGPartition.mem_univ_partition [Fintype V] {T : Digraph V} {k : ℕ} {x y z : V}
    {A B C S : Finset V} (h : IsFamilyGPartition T k x y z A B C S) (v : V) :
    v = x ∨ v = y ∨ v = z ∨ v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ S := by
  classical
  rcases h with ⟨hk, _, hcard, hxy, hxz, hyz, hxU, hyU, hzU,
    hAB, hAC, hAS, hBC, hBS, hCS, hAc, hCc, hBc, hSc, _⟩
  let U : Finset V := insert x (insert y (insert z (A ∪ B ∪ C ∪ S)))
  have hUcard : #U = Fintype.card V := by
    have hdisj : Disjoint (A ∪ B ∪ C) S := by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨hAS, hBS⟩, hCS⟩
    have hdisj2 : Disjoint (A ∪ B) C := by
      simp only [Finset.disjoint_union_left]
      exact ⟨hAC, hBC⟩
    have hcard_union : #(A ∪ B ∪ C ∪ S) = 6 * k := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj2,
        Finset.card_union_of_disjoint hAB, hAc, hBc, hCc, hSc]
      omega
    have hz_n : z ∉ A ∪ B ∪ C ∪ S := by simp [hzU]
    have hy_n : y ∉ insert z (A ∪ B ∪ C ∪ S) := by simp [hyz, hyU]
    have hx_n : x ∉ insert y (insert z (A ∪ B ∪ C ∪ S)) := by simp [hxy, hxz, hxU]
    dsimp [U]
    rw [Finset.card_insert_of_notMem hx_n, Finset.card_insert_of_notMem hy_n,
      Finset.card_insert_of_notMem hz_n, hcard_union, hcard]
  have hU_eq : U = Finset.univ := Finset.eq_univ_of_card U hUcard
  have hvU : v ∈ U := hU_eq ▸ Finset.mem_univ v
  simpa [U, or_assoc] using hvU

/-- In any tournament `G` satisfying `IsFamilyGPartition`, the deleted subtournament `G - S`
contains no directed `(x, y)`-path of length `3`. -/
theorem IsFamilyGPartition.not_hasDirectedPathOfLength_three [Fintype V] {G : Digraph V}
    {k : ℕ} {x y z : V} {A B C S : Finset V} (hG : IsFamilyGPartition G k x y z A B C S)
    (hxS : x ∉ S) (hyS : y ∉ S) :
    ¬ (G.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ 3 := by
  intro hpath
  obtain ⟨f, hf0, hf3, hfS, hfinj, hfadj⟩ :=
    (hasDirectedPathOfLength_induce_compl_iff hxS hyS).mp hpath
  have h1S : f 1 ∉ S := hfS 1 (by omega)
  have h2S : f 2 ∉ S := hfS 2 (by omega)
  have hne01 : f 0 ≠ f 1 := fun h ↦ by
    have := hfinj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h; omega
  have hne02 : f 0 ≠ f 2 := fun h ↦ by
    have := hfinj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h; omega
  have hne13 : f 1 ≠ f 3 := fun h ↦ by
    have := hfinj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h; omega
  have hne23 : f 2 ≠ f 3 := fun h ↦ by
    have := hfinj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h; omega
  have hx1 : G.Adj x (f 1) := hf0 ▸ hfadj 0 (by omega)
  have h12 : G.Adj (f 1) (f 2) := hfadj 1 (by omega)
  have h2y : G.Adj (f 2) y := hf3 ▸ hfadj 2 (by omega)
  have hT := hG.isRegularTournament.isTournament
  have hf1_part : f 1 = z ∨ f 1 ∈ A := by
    rcases hG.mem_univ_partition (f 1) with h | h | h | h | h | h | h
    · exact absurd h (hf0 ▸ hne01.symm)
    · exact absurd h (hf3 ▸ hne13)
    · exact .inl h
    · exact .inr h
    · exact absurd hx1 (hT.isOriented.not_adj_symm (hG.adj_x_of_mem_B h))
    · exact absurd hx1 (hT.isOriented.not_adj_symm (hG.adj_x_of_mem_C h))
    · exact absurd h h1S
  have hf2_part : f 2 = z ∨ f 2 ∈ C := by
    rcases hG.mem_univ_partition (f 2) with h | h | h | h | h | h | h
    · exact absurd h (hf0 ▸ hne02.symm)
    · exact absurd h (hf3 ▸ hne23)
    · exact .inl h
    · exact absurd h2y (hT.isOriented.not_adj_symm (hG.y_adj_of_mem_A h))
    · exact absurd h2y (hT.isOriented.not_adj_symm (hG.y_adj_of_mem_B h))
    · exact .inr h
    · exact absurd h h2S
  rcases hf1_part with hf1z | hf1A
  · rcases hf2_part with hf2z | hf2C
    · exact hT.isLoopless.not_adj_self z (by rw [hf1z, hf2z] at h12; exact h12)
    · exact hT.isOriented.not_adj_symm (by rw [hf1z] at h12; exact h12) (hG.adj_z_of_mem_C hf2C)
  · rcases hf2_part with hf2z | hf2C
    · exact hT.isOriented.not_adj_symm (by rw [hf2z] at h12; exact h12) (hG.z_adj_of_mem_A hf1A)
    · exact hT.isOriented.not_adj_symm h12 (dominatesSet_iff.mp hG.dom_CA (f 2) hf2C (f 1) hf1A)

private lemma isFamilyGMinusS_map_iso {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {D₁ : Digraph U₁} {D₂ : Digraph U₂} (ψ : D₁.Iso D₂) :
    IsFamilyGMinusS D₁ → IsFamilyGMinusS D₂ := by
  classical
  rintro ⟨k, G, x, y, z, A, B, C, hpart, hadj⟩
  let e : (U₁ ⊕ Fin k) ≃ (U₂ ⊕ Fin k) := ψ.toEquiv.sumCongr (Equiv.refl (Fin k))
  let G' : Digraph (U₂ ⊕ Fin k) :=
    { Adj := fun a b ↦ G.Adj (e.symm a) (e.symm b) }
  let hIso : G.Iso G' :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [G'] }
  have he_coe : ∀ w : U₁ ⊕ Fin k, hIso w = e w := fun _ ↦ rfl
  have himg : ((Finset.univ : Finset (Fin k)).map ⟨Sum.inr, Sum.inr_injective⟩).map
      hIso.toEmbedding = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext w
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and, exists_exists_eq_and, he_coe]
    cases w with
    | inl u => simp [e]
    | inr j => simp [e]
  have hpart' := himg ▸ hpart.map_iso hIso
  refine ⟨k, G', hIso x, hIso y, hIso z, A.map hIso.toEmbedding, B.map hIso.toEmbedding,
    C.map hIso.toEmbedding, hpart', fun u v ↦ ?_⟩
  change G.Adj (e.symm (.inl u)) (e.symm (.inl v)) ↔ D₂.Adj u v
  have he₁ : e.symm (.inl u) = .inl (ψ.symm u) := rfl
  have he₂ : e.symm (.inl v) = .inl (ψ.symm v) := rfl
  rw [he₁, he₂, hadj]
  exact ψ.symm.map_rel_iff

/-- Digraph isomorphisms preserve and reflect `IsFamilyGMinusS`. -/
theorem iso_isFamilyGMinusS_iff {W : Type*} [Fintype V] [Fintype W] {H₁ : Digraph V}
    {H₂ : Digraph W} (φ : H₁.Iso H₂) : IsFamilyGMinusS H₂ ↔ IsFamilyGMinusS H₁ := by
  exact ⟨isFamilyGMinusS_map_iso φ.symm, isFamilyGMinusS_map_iso φ⟩

/-- Deleting `S` from any `G` satisfying `IsFamilyGPartition` yields `IsFamilyGMinusS`. -/
theorem IsFamilyGPartition.induce_compl_isFamilyGMinusS [Fintype V] {G : Digraph V}
    {k : ℕ} {x y z : V} {A B C S : Finset V} (hG : IsFamilyGPartition G k x y z A B C S)
    [DecidablePred (· ∈ (S : Set V)ᶜ)] :
    IsFamilyGMinusS (G.induce (S : Set V)ᶜ) := by
  classical
  let eS : S ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hG.card_S)
  let e : {w : V // w ∈ (S : Set V)ᶜ} ⊕ Fin k ≃ V :=
    { toFun := Sum.elim Subtype.val (fun j ↦ (eS.symm j).1)
      invFun := fun v ↦
        if hv : v ∈ (S : Set V) then .inr (eS ⟨v, Finset.mem_coe.mp hv⟩)
        else .inl ⟨v, hv⟩
      left_inv := by
        rintro (⟨v, hv⟩ | j)
        · have hnv : v ∉ (S : Set V) := hv
          simp [hnv]
        · have hj : (eS.symm j).1 ∈ (S : Set V) := Finset.mem_coe.mpr (eS.symm j).2
          simp only [Sum.elim_inr, hj, ↓reduceDIte, Subtype.coe_eta, eS.apply_symm_apply]
      right_inv := fun v ↦ by
        by_cases hv : v ∈ (S : Set V)
        · simp [hv]
        · simp [hv] }
  let G' : Digraph ({w : V // w ∈ (S : Set V)ᶜ} ⊕ Fin k) :=
    { Adj := fun a b ↦ G.Adj (e a) (e b) }
  let hIso : G.Iso G' :=
    { toEquiv := e.symm
      map_rel_iff' := by intro a b; simp [G', e.apply_symm_apply] }
  have he_symm : ∀ v : V, hIso v = e.symm v := fun _ ↦ rfl
  have himg : S.map hIso.toEmbedding = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext w
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, he_symm]
    cases w with
    | inl u =>
      constructor
      · rintro ⟨v, hv, heq⟩
        have hvu : v = u.1 := e.symm_apply_eq.mp heq
        exact absurd (hvu ▸ Finset.mem_coe.mpr hv) u.2
      · rintro ⟨_, _, hc⟩
        cases hc
    | inr j =>
      constructor
      · intro
        exact ⟨j, Finset.mem_univ _, rfl⟩
      · intro
        exact ⟨(eS.symm j).1, (eS.symm j).2, e.symm_apply_eq.mpr rfl⟩
  refine ⟨k, G', hIso x, hIso y, hIso z, A.map hIso.toEmbedding, B.map hIso.toEmbedding,
    C.map hIso.toEmbedding, himg ▸ hG.map_iso hIso, fun u v ↦ ?_⟩
  simp [G', e]

/-- Every tournament `H` in `IsFamilyGMinusS` has order `5k + 3` (`k ≥ 1`) and irregularity `k`. -/
theorem IsFamilyGMinusS.exists_card_and_irregularity [Fintype V] {H : Digraph V}
    (hG : IsFamilyGMinusS H) :
    ∃ k : ℕ, 1 ≤ k ∧ Fintype.card V = 5 * k + 3 ∧ H.irregularity = k := by
  classical
  obtain ⟨k, G, x, y, z, A, B, C, hpart, hadj⟩ := hG
  have hk := hpart.one_le_k
  have hcardG := hpart.card_eq
  rw [Fintype.card_sum, Fintype.card_fin] at hcardG
  have hcardV : Fintype.card V = 5 * k + 3 := by omega
  let S : Finset (V ⊕ Fin k) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hS_card : #S = k := by simp [S]
  have hxS := hpart.x_notMem_S
  cases hx : x with
  | inr j =>
    have hmem : Sum.inr j ∈ S := by simp [S]
    exact absurd (hx ▸ hmem) hxS
  | inl xv =>
    have hdegG : ∀ w : V ⊕ Fin k, G.outDegree w = 3 * k + 1 ∧ G.inDegree w = 3 * k + 1 := by
      intro w
      have : Nonempty (V ⊕ Fin k) := ⟨w⟩
      obtain ⟨n', hc', hd'⟩ := hpart.isRegularTournament.exists_card_eq_two_mul_add_one
      rw [hpart.card_eq] at hc'
      have hn' : n' = 3 * k + 1 := by omega
      have hw := hd' w
      omega
    have hsplit : ∀ v : V,
        G.outDegree (.inl v) = H.outDegree v + #(outNeighborFinset G (.inl v) S) ∧
        G.inDegree (.inl v) = H.inDegree v + #(inNeighborFinset G (.inl v) S) := by
      intro v
      have hU : (Finset.univ : Finset (V ⊕ Fin k)) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S := by
        ext w; cases w <;> simp [S]
      have hdisj : Disjoint (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) S := by
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        rcases Finset.mem_map.mp hw₁ with ⟨_, _, rfl⟩
        simp [S] at hw₂
      have hout_inl : #(outNeighborFinset G (.inl v)
          (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)) = H.outDegree v := by
        rw [← card_outNeighborFinset_univ H v]
        refine Finset.card_bij (fun w _ ↦ match w with | .inl u => u | .inr _ => v)
          (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun u hu ↦ ?_)
        · obtain ⟨hwm, had⟩ := mem_outNeighborFinset.mp hw
          rcases Finset.mem_map.mp hwm with ⟨u, _, rfl⟩
          exact mem_outNeighborFinset.mpr ⟨Finset.mem_univ _, (hadj v u).mp had⟩
        · obtain ⟨hw₁, _⟩ := mem_outNeighborFinset.mp hw₁
          obtain ⟨hw₂, _⟩ := mem_outNeighborFinset.mp hw₂
          rcases Finset.mem_map.mp hw₁ with ⟨u₁, _, rfl⟩
          rcases Finset.mem_map.mp hw₂ with ⟨u₂, _, rfl⟩
          exact congrArg Sum.inl heq
        · obtain ⟨_, had⟩ := mem_outNeighborFinset.mp hu
          exact ⟨.inl u, mem_outNeighborFinset.mpr ⟨Finset.mem_map.mpr
            ⟨u, Finset.mem_univ _, rfl⟩, (hadj v u).mpr had⟩, rfl⟩
      have hin_inl : #(inNeighborFinset G (.inl v)
          (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)) = H.inDegree v := by
        rw [← card_inNeighborFinset_univ H v]
        refine Finset.card_bij (fun w _ ↦ match w with | .inl u => u | .inr _ => v)
          (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun u hu ↦ ?_)
        · obtain ⟨hwm, had⟩ := mem_inNeighborFinset.mp hw
          rcases Finset.mem_map.mp hwm with ⟨u, _, rfl⟩
          exact mem_inNeighborFinset.mpr ⟨Finset.mem_univ _, (hadj u v).mp had⟩
        · obtain ⟨hw₁, _⟩ := mem_inNeighborFinset.mp hw₁
          obtain ⟨hw₂, _⟩ := mem_inNeighborFinset.mp hw₂
          rcases Finset.mem_map.mp hw₁ with ⟨u₁, _, rfl⟩
          rcases Finset.mem_map.mp hw₂ with ⟨u₂, _, rfl⟩
          exact congrArg Sum.inl heq
        · obtain ⟨_, had⟩ := mem_inNeighborFinset.mp hu
          exact ⟨.inl u, mem_inNeighborFinset.mpr ⟨Finset.mem_map.mpr
            ⟨u, Finset.mem_univ _, rfl⟩, (hadj u v).mpr had⟩, rfl⟩
      have ho := card_outNeighborFinset_union (D := G) (x := .inl v) hdisj
      have hi := card_inNeighborFinset_union (D := G) (x := .inl v) hdisj
      rw [← hU, card_outNeighborFinset_univ, hout_inl] at ho
      rw [← hU, card_inNeighborFinset_univ, hin_inl] at hi
      exact ⟨ho, hi⟩
    have hdiff_le : ∀ v : V, Int.natAbs ((H.outDegree v : ℤ) - H.inDegree v) ≤ k := by
      intro v
      have hGT := hpart.isRegularTournament.isTournament
      have hsumS := card_outNeighborFinset_add_card_inNeighborFinset hGT (.inl v) S
      have hvS : (.inl v : V ⊕ Fin k) ∉ S := by simp [S]
      rw [Finset.erase_eq_of_notMem hvS, hS_card] at hsumS
      obtain ⟨ho, hi⟩ := hsplit v
      obtain ⟨hGo, hGi⟩ := hdegG (.inl v)
      omega
    have hx_att : Int.natAbs ((H.outDegree xv : ℤ) - H.inDegree xv) = k := by
      have hxs : outNeighborFinset G (.inl xv) S = S := by
        ext s
        simp only [mem_outNeighborFinset, and_iff_left_iff_imp]
        intro hs
        simpa [hx] using hpart.x_adj_of_mem_S hs
      have hxs_in : inNeighborFinset G (.inl xv) S = ∅ := by
        ext s
        simp only [mem_inNeighborFinset, Finset.notMem_empty, iff_false, not_and]
        intro hs had
        exact hpart.isRegularTournament.isTournament.isOriented.not_adj_symm had
          (by simpa [hx] using hpart.x_adj_of_mem_S hs)
      obtain ⟨ho, hi⟩ := hsplit xv
      obtain ⟨hGo, hGi⟩ := hdegG (.inl xv)
      rw [hxs, hS_card] at ho
      rw [hxs_in, Finset.card_empty] at hi
      omega
    have hirr : H.irregularity = k := by
      apply le_antisymm
      · exact irregularity_le_iff.mpr hdiff_le
      · rw [← hx_att]
        exact H.natAbs_outDegree_sub_inDegree_le_irregularity xv
    exact ⟨k, hk, hcardV, hirr⟩

/-- Every digraph `H` in `IsFamilyGMinusS` fails strong panconnectivity. -/
theorem IsFamilyGMinusS.not_isStronglyPanconnected [Fintype V] {H : Digraph V}
    (hG : IsFamilyGMinusS H) : ¬ H.IsStronglyPanconnected := by
  intro hpan
  obtain ⟨k, G, x, y, z, A, B, C, hpart, hadj⟩ := hG
  let S : Finset (V ⊕ Fin k) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hS_inr : ∀ w : V ⊕ Fin k, w ∈ S ↔ ∃ j, w = .inr j := fun w ↦ by
    cases w <;> simp [S]
  have hx_not_S : x ∉ S := hpart.x_notMem_S
  have hy_not_S : y ∉ S := hpart.y_notMem_S
  cases x with
  | inr j => exact hx_not_S ((hS_inr (.inr j)).mpr ⟨j, rfl⟩)
  | inl xv =>
    cases y with
    | inr j => exact hy_not_S ((hS_inr (.inr j)).mpr ⟨j, rfl⟩)
    | inl yv =>
      have hne : xv ≠ yv := fun h ↦ hpart.x_ne_y (congrArg Sum.inl h)
      have hcard_p : 3 + 1 ≤ Fintype.card V := by
        have hGcard := hpart.card_eq
        have hk := hpart.one_le_k
        simp only [Fintype.card_sum, Fintype.card_fin] at hGcard
        omega
      obtain ⟨P, hP, hlen⟩ := hpan hne 3 le_rfl hcard_p
      have hex_path : (G.induce ((S : Set (V ⊕ Fin k))ᶜ)).HasDirectedPathOfLength
          ⟨.inl xv, hx_not_S⟩ ⟨.inl yv, hy_not_S⟩ 3 := by
        let Q : List {w : V ⊕ Fin k // w ∈ ((S : Set (V ⊕ Fin k))ᶜ)} :=
          P.map fun v ↦ ⟨.inl v, fun hs ↦ by rcases (hS_inr (.inl v)).mp hs with ⟨_, hc⟩; cases hc⟩
        refine ⟨Q, ⟨⟨fun h ↦ hP.isDirectedPath.ne_nil (List.map_eq_nil_iff.mp h),
          hP.isDirectedPath.nodup.map (fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)), ?_⟩,
          ?_, ?_⟩, (List.length_map _).trans hlen⟩
        · rw [List.isChain_map]
          exact hP.isDirectedPath.isChain.imp fun _ _ h ↦ by simp [induce_adj, hadj, h]
        · rw [List.head?_map, hP.head?_eq]; rfl
        · rw [List.getLast?_map, hP.getLast?_eq]; rfl
      exact hpart.not_hasDirectedPathOfLength_three hx_not_S hy_not_S hex_path

end FamilyG

end Papers.arxiv_2112_08807
