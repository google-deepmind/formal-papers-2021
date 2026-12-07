module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benyamin Khanzadeh Holasou, "Collatz
   mapping on $\mathbb{Z}/10\mathbb{Z}$", arXiv:2102.02650 (v2),
   https://arxiv.org/abs/2102.02650. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2102_02650.ResidueClasses

import Mathlib.Tactic.FinCases

/-!
# The Collatz Transition Digraph on $\mathbb{Z}/10\mathbb{Z}$

This module formalizes Section 4 (``) of Benyamin Khanzadeh Holasou, *Collatz mapping
on $\mathbb{Z}/10\mathbb{Z}$* (`arXiv:2102.02650v2`), constructing the directed transition graph
`collatzModTenDigraph : Digraph (ZMod 10)`, characterizing all $15$ directed arcs shown in the
TikZ diagram of Section 4, establishing the canonical digraph homomorphism from the Collatz
functional digraph on $\mathbb{N}^+$, and proving Lemma `` on vertex out-degrees.

## Main declarations

* `Papers.arxiv_2102_02650.collatzModTenDigraph`: the directed graph on `ZMod 10` with an arc
  $a \to b$ whenever some $x \in [a]^+$ satisfies $\mathrm{Col}(x) \in [b]^+$.
* `Papers.arxiv_2102_02650.collatzModTenDigraph_adj_iff`: explicit classification of all $15$
  directed arcs of `collatzModTenDigraph`.
* `Papers.arxiv_2102_02650.collatzPNatDigraph`,
  `Papers.arxiv_2102_02650.modTenDigraphHom`,
  `Papers.arxiv_2102_02650.collatzStep_iterate_modTen_adj`: the functional Collatz digraph on
  $\mathbb{N}^+$ and its canonical homomorphism onto `collatzModTenDigraph`.
* `Papers.arxiv_2102_02650.outDegree_collatzModTenDigraph_eq_one_iff`,
  `Papers.arxiv_2102_02650.outDegree_collatzModTenDigraph_eq_two_iff`: Lemma ``,
  proving $\deg^+(x) = 1 \iff x \text{ odd}$ and $\deg^+(x) = 2 \iff x \text{ even}$ for
  $x \in \mathbb{Z}/10\mathbb{Z}$.
* `Papers.arxiv_2102_02650.arcCount_collatzModTenDigraph`: total arc count
  `collatzModTenDigraph.arcCount = 15`.

## Source correspondence

* `main.tex` (`arXiv:2102.02650v2`):
  * Section `` (`main.tex:132`): `collatzModTenDigraph`,
    `collatzModTenDigraph_adj_iff`, `collatzPNatDigraph`, `modTenDigraphHom`.
  * Lemma `` (`main.tex:135–141`): `outDegree_collatzModTenDigraph_eq_one_iff`,
    `outDegree_collatzModTenDigraph_eq_two_iff`.
  * TikZ digraph figure (`main.tex:148–184`): `collatzModTenDigraph_adj_iff`,
    `arcCount_collatzModTenDigraph`.

## Formalization Notes

* Consistent with Remark `` ($[k]^+ = k$), the edge relation
  $E = \{(a, b) \mid \mathrm{Col}(a) \equiv b \pmod{10}\}$ in `main.tex:132` represents
  residue-class transitions $\exists x \in [a]^+,\; \mathrm{Col}(x) \in [b]^+$, which
  yields all $15$ arcs drawn in the TikZ diagram (`main.tex:148–184`) and makes Lemma ``
  hold for every $x \in [0, 9]$.
-/

@[expose] public section

namespace Papers.arxiv_2102_02650

/-! ### 1. The Directed Graph on $\mathbb{Z}/10\mathbb{Z}$ -/

/-- The Collatz transition digraph `G = (V, E)` on `V = ZMod 10`, having a directed arc `a → b`
whenever some positive integer `x ∈ [a]⁺` maps under `PNat.collatzStep` into `[b]⁺`. -/
def collatzModTenDigraph : Digraph (ZMod 10) where
  Adj a b := ∃ x : ℕ+, x ∈ posResidueClass a ∧ PNat.collatzStep x ∈ posResidueClass b

/-- Definitional unfolding of adjacency in `collatzModTenDigraph`. -/
lemma collatzModTenDigraph_adj_def (a b : ZMod 10) :
    collatzModTenDigraph.Adj a b =
      ∃ x : ℕ+, x ∈ posResidueClass a ∧ PNat.collatzStep x ∈ posResidueClass b :=
  rfl

private lemma adj_of_nat_step (x y : ℕ) (hx : 0 < x)
    (hstep : (if Even x then x / 2 else 3 * x + 1) = y)
    {a b : ZMod 10} (ha : (x : ZMod 10) = a) (hb : (y : ZMod 10) = b) :
    collatzModTenDigraph.Adj a b := by
  let px : ℕ+ := ⟨x, hx⟩
  refine ⟨px, ha, ?_⟩
  rw [mem_posResidueClass]
  by_cases he : Even x
  · have hval : ((PNat.collatzStep px : ℕ+) : ℕ) = x / 2 := PNat.collatzStep_of_even he
    simp only [he, ↓reduceIte] at hstep
    rw [hval, hstep]
    exact hb
  · have hval : ((PNat.collatzStep px : ℕ+) : ℕ) = 3 * x + 1 := PNat.collatzStep_of_odd he
    simp only [he, ↓reduceIte] at hstep
    rw [hval, hstep]
    exact hb

/-- Exact classification of all `15` directed arcs of `collatzModTenDigraph`, matching the
TikZ diagram of Section 4. -/
theorem collatzModTenDigraph_adj_iff (a b : ZMod 10) :
    collatzModTenDigraph.Adj a b ↔
      (a = 0 ∧ (b = 0 ∨ b = 5)) ∨
      (a = 1 ∧ b = 4) ∨
      (a = 2 ∧ (b = 1 ∨ b = 6)) ∨
      (a = 3 ∧ b = 0) ∨
      (a = 4 ∧ (b = 2 ∨ b = 7)) ∨
      (a = 5 ∧ b = 6) ∨
      (a = 6 ∧ (b = 3 ∨ b = 8)) ∨
      (a = 7 ∧ b = 2) ∨
      (a = 8 ∧ (b = 4 ∨ b = 9)) ∨
      (a = 9 ∧ b = 8) := by
  constructor
  · rintro ⟨x, hxa, hxb⟩
    fin_cases a
    · have himg : PNat.collatzStep x ∈ posResidueClass 5 ∪ posResidueClass 0 := by
        rw [← collatzStep_image_zero]; exact ⟨x, hxa, rfl⟩
      rcases himg with h5 | h0
      · left; exact ⟨rfl, Or.inr (hxb.symm.trans h5)⟩
      · left; exact ⟨rfl, Or.inl (hxb.symm.trans h0)⟩
    · have hb : ((PNat.collatzStep x : ℕ) : ZMod 10) = 4 :=
        collatzStep_image_one_subset ⟨x, hxa, rfl⟩
      right; left; exact ⟨rfl, hxb.symm.trans hb⟩
    · have himg : PNat.collatzStep x ∈ posResidueClass 1 ∪ posResidueClass 6 := by
        rw [← collatzStep_image_two]; exact ⟨x, hxa, rfl⟩
      rcases himg with h1 | h6
      · right; right; left; exact ⟨rfl, Or.inl (hxb.symm.trans h1)⟩
      · right; right; left; exact ⟨rfl, Or.inr (hxb.symm.trans h6)⟩
    · have hb : ((PNat.collatzStep x : ℕ) : ZMod 10) = 0 :=
        collatzStep_image_three_subset ⟨x, hxa, rfl⟩
      right; right; right; left; exact ⟨rfl, hxb.symm.trans hb⟩
    · have himg : PNat.collatzStep x ∈ posResidueClass 2 ∪ posResidueClass 7 := by
        rw [← collatzStep_image_four]; exact ⟨x, hxa, rfl⟩
      rcases himg with h2 | h7
      · right; right; right; right; left; exact ⟨rfl, Or.inl (hxb.symm.trans h2)⟩
      · right; right; right; right; left; exact ⟨rfl, Or.inr (hxb.symm.trans h7)⟩
    · have hb : ((PNat.collatzStep x : ℕ) : ZMod 10) = 6 :=
        collatzStep_image_five_subset ⟨x, hxa, rfl⟩
      right; right; right; right; right; left; exact ⟨rfl, hxb.symm.trans hb⟩
    · have himg : PNat.collatzStep x ∈ posResidueClass 8 ∪ posResidueClass 3 := by
        rw [← collatzStep_image_six]; exact ⟨x, hxa, rfl⟩
      rcases himg with h8 | h3
      · right; right; right; right; right; right; left; exact ⟨rfl, Or.inr (hxb.symm.trans h8)⟩
      · right; right; right; right; right; right; left; exact ⟨rfl, Or.inl (hxb.symm.trans h3)⟩
    · have hb : ((PNat.collatzStep x : ℕ) : ZMod 10) = 2 :=
        collatzStep_image_seven_subset ⟨x, hxa, rfl⟩
      right; right; right; right; right; right; right; left; exact ⟨rfl, hxb.symm.trans hb⟩
    · have himg : PNat.collatzStep x ∈ posResidueClass 4 ∪ posResidueClass 9 := by
        rw [← collatzStep_image_eight]; exact ⟨x, hxa, rfl⟩
      rcases himg with h4 | h9
      · right; right; right; right; right; right; right; right; left
        exact ⟨rfl, Or.inl (hxb.symm.trans h4)⟩
      · right; right; right; right; right; right; right; right; left
        exact ⟨rfl, Or.inr (hxb.symm.trans h9)⟩
    · have hb : ((PNat.collatzStep x : ℕ) : ZMod 10) = 8 :=
        collatzStep_image_nine_subset ⟨x, hxa, rfl⟩
      right; right; right; right; right; right; right; right; right; exact ⟨rfl, hxb.symm.trans hb⟩
  · intro h
    rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact adj_of_nat_step 20 10 (by decide) (by decide) (by decide) (by decide)
    · exact adj_of_nat_step 10 5 (by decide) (by decide) (by decide) (by decide)
    · exact adj_of_nat_step 1 4 (by decide) (by decide) (by decide) (by decide)
    · exact adj_of_nat_step 2 1 (by decide) (by decide) (by decide) (by decide)
    · exact adj_of_nat_step 12 6 (by decide) (by decide) (by decide) (by decide)
    · exact adj_of_nat_step 3 10 (by decide) (by decide) (by decide) (by decide)
    · exact adj_of_nat_step 4 2 (by decide) (by decide) (by decide) (by decide)
    · exact adj_of_nat_step 14 7 (by decide) (by decide) (by decide) (by decide)
    · exact adj_of_nat_step 5 16 (by decide) (by decide) (by decide) (by decide)
    · exact adj_of_nat_step 6 3 (by decide) (by decide) (by decide) (by decide)
    · exact adj_of_nat_step 16 8 (by decide) (by decide) (by decide) (by decide)
    · exact adj_of_nat_step 7 22 (by decide) (by decide) (by decide) (by decide)
    · exact adj_of_nat_step 8 4 (by decide) (by decide) (by decide) (by decide)
    · exact adj_of_nat_step 18 9 (by decide) (by decide) (by decide) (by decide)
    · exact adj_of_nat_step 9 28 (by decide) (by decide) (by decide) (by decide)

/-- Decidability of adjacency in `collatzModTenDigraph`. -/
instance instDecidableRelCollatzModTenDigraphAdj : DecidableRel collatzModTenDigraph.Adj :=
  fun a b ↦ decidable_of_iff' _ (collatzModTenDigraph_adj_iff a b)

/-! ### 2. Digraph Homomorphism from the Collatz Functional Digraph on $\mathbb{N}^+$ -/

/-- The functional directed graph on `ℕ+` induced by `PNat.collatzStep`, with an arc `x → y`
if and only if `PNat.collatzStep x = y`. -/
def collatzPNatDigraph : Digraph ℕ+ where
  Adj x y := PNat.collatzStep x = y

/-- Reduction modulo `10` defines a digraph homomorphism
`collatzPNatDigraph → collatzModTenDigraph`. -/
def modTenDigraphHom : collatzPNatDigraph.Hom collatzModTenDigraph where
  toFun x := ((x : ℕ) : ZMod 10)
  map_rel' {x y} hxy := ⟨x, rfl, by rw [hxy]; rfl⟩

/-- Every consecutive step `(PNat.collatzStep^[n]) x ↦ (PNat.collatzStep^[n + 1]) x` projects to
an arc of `collatzModTenDigraph`. -/
theorem collatzStep_iterate_modTen_adj (x : ℕ+) (n : ℕ) :
    collatzModTenDigraph.Adj
      (((PNat.collatzStep^[n]) x : ℕ) : ZMod 10)
      (((PNat.collatzStep^[n + 1]) x : ℕ) : ZMod 10) := by
  refine ⟨(PNat.collatzStep^[n]) x, rfl, ?_⟩
  rw [Function.iterate_succ_apply']
  rfl

/-! ### 3. Vertex Out-Degrees and Arc Count (Lemma ``) -/

private lemma card_adj_filter_eq_one (v w₀ : ZMod 10)
    (hp : ∀ w : ZMod 10, collatzModTenDigraph.Adj v w ↔ w = w₀) :
    (Finset.univ.filter fun w : ZMod 10 ↦ collatzModTenDigraph.Adj v w).card = 1 := by
  have hset :
      (Finset.univ.filter fun w : ZMod 10 ↦ collatzModTenDigraph.Adj v w) =
        ({w₀} : Finset (ZMod 10)) := by
    ext w
    simp [hp]
  rw [hset, Finset.card_singleton]

private lemma card_adj_filter_eq_two (v w₁ w₂ : ZMod 10)
    (hne : w₁ ≠ w₂)
    (hp : ∀ w : ZMod 10, collatzModTenDigraph.Adj v w ↔ w = w₁ ∨ w = w₂) :
    (Finset.univ.filter fun w : ZMod 10 ↦ collatzModTenDigraph.Adj v w).card = 2 := by
  have hset :
      (Finset.univ.filter fun w : ZMod 10 ↦ collatzModTenDigraph.Adj v w) =
        ({w₁, w₂} : Finset (ZMod 10)) := by
    ext w
    simp [hp]
  rw [hset, Finset.card_pair hne]

private lemma outDegree_collatzModTenDigraph_cases (x : ZMod 10) :
    (Odd x.val ∧ collatzModTenDigraph.outDegree x = 1) ∨
      (Even x.val ∧ collatzModTenDigraph.outDegree x = 2) := by
  have hx :
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨
        x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by
    revert x; decide
  rw [Digraph.outDegree_eq_card_filter]
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right
    refine ⟨by decide, card_adj_filter_eq_two _ 0 5 (by decide) fun w ↦ ?_⟩
    rw [collatzModTenDigraph_adj_iff]; revert w; decide
  · left
    refine ⟨by decide, card_adj_filter_eq_one _ 4 fun w ↦ ?_⟩
    rw [collatzModTenDigraph_adj_iff]; revert w; decide
  · right
    refine ⟨by decide, card_adj_filter_eq_two _ 1 6 (by decide) fun w ↦ ?_⟩
    rw [collatzModTenDigraph_adj_iff]; revert w; decide
  · left
    refine ⟨by decide, card_adj_filter_eq_one _ 0 fun w ↦ ?_⟩
    rw [collatzModTenDigraph_adj_iff]; revert w; decide
  · right
    refine ⟨by decide, card_adj_filter_eq_two _ 2 7 (by decide) fun w ↦ ?_⟩
    rw [collatzModTenDigraph_adj_iff]; revert w; decide
  · left
    refine ⟨by decide, card_adj_filter_eq_one _ 6 fun w ↦ ?_⟩
    rw [collatzModTenDigraph_adj_iff]; revert w; decide
  · right
    refine ⟨by decide, card_adj_filter_eq_two _ 3 8 (by decide) fun w ↦ ?_⟩
    rw [collatzModTenDigraph_adj_iff]; revert w; decide
  · left
    refine ⟨by decide, card_adj_filter_eq_one _ 2 fun w ↦ ?_⟩
    rw [collatzModTenDigraph_adj_iff]; revert w; decide
  · right
    refine ⟨by decide, card_adj_filter_eq_two _ 4 9 (by decide) fun w ↦ ?_⟩
    rw [collatzModTenDigraph_adj_iff]; revert w; decide
  · left
    refine ⟨by decide, card_adj_filter_eq_one _ 8 fun w ↦ ?_⟩
    rw [collatzModTenDigraph_adj_iff]; revert w; decide

/-- **Lemma `` (1)**: For `x : ZMod 10`, the out-degree
`collatzModTenDigraph.outDegree x` equals `1` if and only if `x.val` is odd. -/
theorem outDegree_collatzModTenDigraph_eq_one_iff (x : ZMod 10) :
    collatzModTenDigraph.outDegree x = 1 ↔ Odd x.val := by
  rcases outDegree_collatzModTenDigraph_cases x with ⟨hodd, hdeg⟩ | ⟨heven, hdeg⟩
  · exact ⟨fun _ ↦ hodd, fun _ ↦ hdeg⟩
  · have hnot : ¬ Odd x.val := Nat.not_odd_iff_even.mpr heven
    exact ⟨fun h ↦ by omega, fun h ↦ absurd h hnot⟩

/-- **Lemma `` (2)**: For `x : ZMod 10`, the out-degree
`collatzModTenDigraph.outDegree x` equals `2` if and only if `x.val` is even. -/
theorem outDegree_collatzModTenDigraph_eq_two_iff (x : ZMod 10) :
    collatzModTenDigraph.outDegree x = 2 ↔ Even x.val := by
  rcases outDegree_collatzModTenDigraph_cases x with ⟨hodd, hdeg⟩ | ⟨heven, hdeg⟩
  · have hnot : ¬ Even x.val := Nat.not_even_iff_odd.mpr hodd
    exact ⟨fun h ↦ by omega, fun h ↦ absurd h hnot⟩
  · exact ⟨fun _ ↦ heven, fun _ ↦ hdeg⟩

/-- The directed graph `collatzModTenDigraph` has exactly `15` directed arcs. -/
theorem arcCount_collatzModTenDigraph :
    collatzModTenDigraph.arcCount = 15 := by
  rw [Digraph.arcCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type]
  have hout :
      ∀ x : ZMod 10,
        (∑ y : ZMod 10, if collatzModTenDigraph.Adj x y then 1 else 0) =
          collatzModTenDigraph.outDegree x := by
    intro x
    rw [Digraph.outDegree_eq_card_filter, Finset.card_filter]
  simp_rw [hout]
  have hsum :
      (∑ x : ZMod 10, collatzModTenDigraph.outDegree x) =
        ∑ i ∈ Finset.range 10, collatzModTenDigraph.outDegree (i : ZMod 10) := by
    refine Finset.sum_bij (fun (x : ZMod 10) _ ↦ x.val) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.mpr x.val_lt
    · intro x _ y _ hxy; exact ZMod.val_injective 10 hxy
    · intro i hi
      refine ⟨(i : ZMod 10), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
    · intro x _
      simp
  rw [hsum]
  repeat rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero]
  have h0 : collatzModTenDigraph.outDegree 0 = 2 :=
    (outDegree_collatzModTenDigraph_eq_two_iff 0).mpr (by decide)
  have h1 : collatzModTenDigraph.outDegree 1 = 1 :=
    (outDegree_collatzModTenDigraph_eq_one_iff 1).mpr (by decide)
  have h2 : collatzModTenDigraph.outDegree 2 = 2 :=
    (outDegree_collatzModTenDigraph_eq_two_iff 2).mpr (by decide)
  have h3 : collatzModTenDigraph.outDegree 3 = 1 :=
    (outDegree_collatzModTenDigraph_eq_one_iff 3).mpr (by decide)
  have h4 : collatzModTenDigraph.outDegree 4 = 2 :=
    (outDegree_collatzModTenDigraph_eq_two_iff 4).mpr (by decide)
  have h5 : collatzModTenDigraph.outDegree 5 = 1 :=
    (outDegree_collatzModTenDigraph_eq_one_iff 5).mpr (by decide)
  have h6 : collatzModTenDigraph.outDegree 6 = 2 :=
    (outDegree_collatzModTenDigraph_eq_two_iff 6).mpr (by decide)
  have h7 : collatzModTenDigraph.outDegree 7 = 1 :=
    (outDegree_collatzModTenDigraph_eq_one_iff 7).mpr (by decide)
  have h8 : collatzModTenDigraph.outDegree 8 = 2 :=
    (outDegree_collatzModTenDigraph_eq_two_iff 8).mpr (by decide)
  have h9 : collatzModTenDigraph.outDegree 9 = 1 :=
    (outDegree_collatzModTenDigraph_eq_one_iff 9).mpr (by decide)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at *
  omega

end Papers.arxiv_2102_02650
