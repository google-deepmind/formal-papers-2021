module

public import Papers.arxiv_2101_07155.CompleteAndGeneralBounds
public import PaperLib.Combinatorics.RandomBipartite.Expansion

import Mathlib.Algebra.Order.Field.GeomSum

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megha Khosla, Avishek Anand, "Revisiting
   the Auction Algorithm for Weighted Bipartite Perfect Matchings", arXiv:2101.07155 (v1),
   https://arxiv.org/abs/2101.07155. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Expander Alternating-Layer Bounds and Arbitrary-Weight Sparse Theorem 1(1)

Formalizes the deterministic alternating-layer label decay on bipartite `(1 + η)`-expanders,
the resulting linear-in-`n` move and comparison bounds for the sequential Auction algorithm with
arbitrary edge weights (`arXiv:2101.07155v1`, Section 1.2 `Theorem 1(1)`), a concrete weighted
`5 / 4`-expander non-vacuity witness, and the arbitrary-weight sparse random `k`-left-regular
`Theorem 1(1)` asymptotic almost-sure result.

All deterministic expander bounds, the concrete weighted witness, and the sparse random
$k$-left-regular bounds (`theorem_one_sparse_arbitrary_weights` and its `paperThreshold`
specialization, via `SimpleGraph.KLeftRegularConfig.exists_expansion_prob_tendsto`) hold strictly
under standard Lean axioms.

## Source correspondence (`approach.tex`)

- Alternating-layer label sets and decay: `expanderBadSet`, `expanderBadSet_def`,
  `mem_expanderBadSet`, `expander_badSet_card_mul_le`, `expander_badSet_pow_mul_card_le`,
  `expander_label_le_of_pow_gt`, `expander_sum_label_le`.
- Deterministic expander Auction bounds: `expander_discarded_eq_zero`, `expander_auction_bounds`,
  `expander_auction_bounds_paperThreshold`.
- Concrete weighted expander witness: `expander_weighted_witness`.
- Sparse random `k`-left-regular arbitrary-weight `Theorem 1(1)`:
  `theorem_one_sparse_arbitrary_weights`, `theorem_one_sparse_arbitrary_weights_paperThreshold`.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Topology

namespace Papers.arxiv_2101_07155

section ExpanderLayerBounds

/-- Right vertices whose label strictly exceeds `t * Δ` in state `s`. -/
noncomputable def expanderBadSet {U V : Type*} [Fintype V] (s : AuctionState U V) (Δ : ℝ)
    (t : ℕ) : Finset V :=
  @Finset.filter _ (fun v : V ↦ (t : ℝ) * Δ < s.label v) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `expanderBadSet`. -/
theorem expanderBadSet_def {U V : Type*} [Fintype V] (s : AuctionState U V) (Δ : ℝ) (t : ℕ) :
    expanderBadSet s Δ t =
      @Finset.filter _ (fun v : V ↦ (t : ℝ) * Δ < s.label v) (Classical.decPred _)
        Finset.univ := by
  unfold expanderBadSet
  rfl

/-- Membership characterization for `expanderBadSet`. -/
@[simp]
theorem mem_expanderBadSet {U V : Type*} [Fintype V] (s : AuctionState U V) (Δ : ℝ) (t : ℕ)
    (v : V) :
    v ∈ expanderBadSet s Δ t ↔ (t : ℝ) * Δ < s.label v := by
  simp [expanderBadSet_def]

/-- Alternating-layer decay on `(1 + η)`-expanders: for `Δ = wMax G w - wMin G w + ε` and any
`t : ℕ`, the set of right vertices with label `> (t + 1) * Δ` shrinks by at least a factor of
`1 + η` relative to those with label `> t * Δ`. -/
theorem expander_badSet_card_mul_le {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {G : SimpleGraph (U ⊕ V)} [DecidableRel G.Adj] {w : Sym2 (U ⊕ V) → ℝ}
    {ε B η : ℝ} {s : AuctionState U V}
    (hexp : G.HasBipartiteExpansion (1 + η)) (hε : 0 < ε) (hinv : AuctionInv G w ε B s)
    (t : ℕ) :
    (1 + η) * ((expanderBadSet s (wMax G w - wMin G w + ε) (t + 1)).card : ℝ) ≤
      ((expanderBadSet s (wMax G w - wMin G w + ε) t).card : ℝ) := by
  classical
  set Δ : ℝ := wMax G w - wMin G w + ε
  have hΔ_pos : 0 < Δ := by linarith [wMin_le_wMax G w]
  set badNext := expanderBadSet s Δ (t + 1)
  set badCurr := expanderBadSet s Δ t
  have hpart_ne : ∀ v ∈ badNext, s.partner v ≠ none := fun v hv hnone ↦ by
    have hlab : ((t + 1 : ℕ) : ℝ) * Δ < s.label v := (mem_expanderBadSet s Δ (t + 1) v).mp hv
    have h0 : s.label v = 0 := hinv.label_eq_zero_of_partner_none v hnone
    have hpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) * Δ := mul_pos (Nat.cast_pos.mpr (by omega)) hΔ_pos
    linarith
  let U_next : Finset U :=
    Finset.univ.filter fun u : U ↦ ∃ v ∈ badNext, s.partner v = some u
  have hcard_eq : badNext.card = U_next.card := by
    refine Finset.card_bij
      (fun v hv ↦ (s.partner v).get (Option.isSome_iff_ne_none.mpr (hpart_ne v hv)))
      (fun v hv ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, v, hv, (Option.some_get _).symm⟩)
      (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun u hu ↦ ?_)
    · have h₁ : s.partner v₁ =
          some ((s.partner v₁).get (Option.isSome_iff_ne_none.mpr (hpart_ne v₁ hv₁))) :=
        (Option.some_get _).symm
      have h₂ : s.partner v₂ =
          some ((s.partner v₂).get (Option.isSome_iff_ne_none.mpr (hpart_ne v₂ hv₂))) :=
        (Option.some_get _).symm
      exact hinv.partner_inj v₁ v₂ _ h₁ (heq ▸ h₂)
    · obtain ⟨v, hv, hpart⟩ := (Finset.mem_filter.mp hu).2
      refine ⟨v, hv, Option.some.inj ((Option.some_get _).trans hpart)⟩
  have hsub : U_next.biUnion (fun u ↦ leftNeighbors G u) ⊆ badCurr := by
    intro v' hv'
    obtain ⟨u, hu, hv'N⟩ := Finset.mem_biUnion.mp hv'
    obtain ⟨v, hv, hpart⟩ := (Finset.mem_filter.mp hu).2
    have hv_gt : ((t + 1 : ℕ) : ℝ) * Δ < s.label v := (mem_expanderBadSet s Δ (t + 1) v).mp hv
    rw [mem_expanderBadSet]
    by_cases hvv' : v' = v
    · rw [hvv']
      have hsucc : ((t + 1 : ℕ) : ℝ) * Δ = (t : ℝ) * Δ + Δ := by push_cast; ring
      linarith
    · have hv'_erase : v' ∈ (leftNeighbors G u).erase v := Finset.mem_erase.mpr ⟨hvv', hv'N⟩
      have hle := hinv.matched_label_le v u hpart v' hv'_erase
      have hw1 : w s(Sum.inl u, Sum.inr v') ≤ wMax G w :=
        weight_le_wMax G w ((mem_leftNeighbors G u v').mp hv'N)
      have hw2 : wMin G w ≤ w s(Sum.inl u, Sum.inr v) :=
        wMin_le_weight G w (hinv.partner_adj v u hpart)
      have hsucc : ((t + 1 : ℕ) : ℝ) * Δ = (t : ℝ) * Δ + Δ := by push_cast; ring
      linarith
  have hexp_U : (1 + η) * (U_next.card : ℝ) ≤
      ((U_next.biUnion fun u ↦ leftNeighbors G u).card : ℝ) :=
    (hasBipartiteExpansion_iff_finset G (1 + η)).mp hexp U_next
  have hcard_le : ((U_next.biUnion fun u ↦ leftNeighbors G u).card : ℝ) ≤ (badCurr.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  rw [hcard_eq]
  exact hexp_U.trans hcard_le

/-- Iterated layer decay: `(1 + η) ^ t * |(expanderBadSet s Δ t)| ≤ |V|`. -/
theorem expander_badSet_pow_mul_card_le {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {G : SimpleGraph (U ⊕ V)} [DecidableRel G.Adj] {w : Sym2 (U ⊕ V) → ℝ}
    {ε B η : ℝ} {s : AuctionState U V} (hη : 0 < η)
    (hexp : G.HasBipartiteExpansion (1 + η)) (hε : 0 < ε) (hinv : AuctionInv G w ε B s)
    (t : ℕ) :
    (1 + η) ^ t * ((expanderBadSet s (wMax G w - wMin G w + ε) t).card : ℝ) ≤
      (Fintype.card V : ℝ) := by
  induction t with
  | zero =>
    rw [pow_zero, one_mul]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  | succ t ih =>
    have hstep := expander_badSet_card_mul_le hexp hε hinv t
    have hpow_nonneg : 0 ≤ (1 + η) ^ t := pow_nonneg (by linarith) t
    calc
      (1 + η) ^ (t + 1) *
          ((expanderBadSet s (wMax G w - wMin G w + ε) (t + 1)).card : ℝ)
          = (1 + η) ^ t *
              ((1 + η) *
                ((expanderBadSet s (wMax G w - wMin G w + ε) (t + 1)).card : ℝ)) := by
            rw [pow_succ]; ring
      _ ≤ (1 + η) ^ t * ((expanderBadSet s (wMax G w - wMin G w + ε) t).card : ℝ) :=
            mul_le_mul_of_nonneg_left hstep hpow_nonneg
      _ ≤ (Fintype.card V : ℝ) := ih

/-- Once `(Fintype.card V : ℝ) < (1 + η) ^ T`, no right vertex label exceeds `T * Δ`. -/
theorem expander_label_le_of_pow_gt {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {G : SimpleGraph (U ⊕ V)} [DecidableRel G.Adj] {w : Sym2 (U ⊕ V) → ℝ}
    {ε B η : ℝ} {s : AuctionState U V} (hη : 0 < η)
    (hexp : G.HasBipartiteExpansion (1 + η)) (hε : 0 < ε) (hinv : AuctionInv G w ε B s)
    {T : ℕ} (hT : (Fintype.card V : ℝ) < (1 + η) ^ T) :
    ∀ v : V, s.label v ≤ (T : ℝ) * (wMax G w - wMin G w + ε) := by
  set Δ : ℝ := wMax G w - wMin G w + ε
  have hemp : expanderBadSet s Δ T = ∅ := by
    by_contra hne
    have hcard_pos : 1 ≤ (expanderBadSet s Δ T).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hpow_nonneg : 0 ≤ (1 + η) ^ T := pow_nonneg (by linarith) T
    have h1 : (1 + η) ^ T ≤ (1 + η) ^ T * ((expanderBadSet s Δ T).card : ℝ) := by
      simpa using
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_pos : (1 : ℝ) ≤ _) hpow_nonneg
    linarith [expander_badSet_pow_mul_card_le hη hexp hε hinv T]
  intro v
  have hv : v ∉ expanderBadSet s Δ T := hemp ▸ Finset.notMem_empty v
  rw [mem_expanderBadSet] at hv
  exact le_of_not_gt hv

/-- Total label-sum bound on `(1 + η)`-expanders:
`∑ v : V, s.label v ≤ ((1 + η) / η) * |V| * (wMax G w - wMin G w + ε)`. -/
theorem expander_sum_label_le {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {G : SimpleGraph (U ⊕ V)} [DecidableRel G.Adj] {w : Sym2 (U ⊕ V) → ℝ}
    {ε B η : ℝ} {s : AuctionState U V} (hη : 0 < η)
    (hexp : G.HasBipartiteExpansion (1 + η)) (hε : 0 < ε) (hinv : AuctionInv G w ε B s) :
    ∑ v : V, s.label v ≤
      ((1 + η) / η) * (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) := by
  classical
  set Δ : ℝ := wMax G w - wMin G w + ε
  have hΔ_pos : 0 < Δ := by linarith [wMin_le_wMax G w]
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (Fintype.card V : ℝ) (by linarith : (1 : ℝ) < 1 + η)
  have hlab_bound : ∀ v : V, s.label v ≤ (T : ℝ) * Δ :=
    expander_label_le_of_pow_gt hη hexp hε hinv hT
  have hlayer : ∀ v : V,
      s.label v ≤ Δ * ∑ t ∈ Finset.range T, if (t : ℝ) * Δ < s.label v then (1 : ℝ) else 0 := by
    intro v
    let S : Finset ℕ := (Finset.range T).filter fun t : ℕ ↦ (t : ℝ) * Δ < s.label v
    have hsum_eq : (∑ t ∈ Finset.range T, if (t : ℝ) * Δ < s.label v then (1 : ℝ) else 0) =
        (S.card : ℝ) := by
      simp [S, Finset.sum_boole]
    rw [hsum_eq]
    have hc_le : S.card ≤ T := (Finset.card_filter_le _ _).trans_eq (Finset.card_range T)
    rcases eq_or_lt_of_le hc_le with hEq | hLt
    · rw [hEq]; exact (hlab_bound v).trans_eq (mul_comm _ _)
    · have hnot : ¬ ((S.card : ℝ) * Δ < s.label v) := by
        intro hgt
        have hsub : Finset.range (S.card + 1) ⊆ S := fun t ht ↦ by
          rw [Finset.mem_range] at ht
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          have ht_le : (t : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : t ≤ S.card)
          exact (mul_le_mul_of_nonneg_right ht_le hΔ_pos.le).trans_lt hgt
        have hcard := (Finset.card_le_card hsub).trans_eq' (Finset.card_range (S.card + 1))
        omega
      exact (le_of_not_gt hnot).trans_eq (mul_comm _ _)
  have hsum_layer : ∑ v : V, s.label v ≤
      Δ * ∑ t ∈ Finset.range T, ((expanderBadSet s Δ t).card : ℝ) := by
    calc
      ∑ v : V, s.label v
          ≤ ∑ v : V, Δ * ∑ t ∈ Finset.range T,
              if (t : ℝ) * Δ < s.label v then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun v _ ↦ hlayer v
      _ = Δ * ∑ v : V, ∑ t ∈ Finset.range T,
              if (t : ℝ) * Δ < s.label v then (1 : ℝ) else 0 := (Finset.mul_sum _ _ _).symm
      _ = Δ * ∑ t ∈ Finset.range T, ∑ v : V,
              if (t : ℝ) * Δ < s.label v then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
      _ = Δ * ∑ t ∈ Finset.range T, ((expanderBadSet s Δ t).card : ℝ) := by
            refine congrArg (Δ * ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
            have hfilter : Finset.univ.filter (fun v : V ↦ (t : ℝ) * Δ < s.label v) =
                expanderBadSet s Δ t := by
              ext v; simp [mem_expanderBadSet]
            rw [Finset.sum_boole, hfilter]
  have hcard_bound : ∀ t : ℕ,
      ((expanderBadSet s Δ t).card : ℝ) ≤ (Fintype.card V : ℝ) * ((1 + η)⁻¹) ^ t := fun t ↦ by
    have hpow_pos : 0 < (1 + η) ^ t := pow_pos (by linarith) t
    have hpow := expander_badSet_pow_mul_card_le hη hexp hε hinv t
    calc
      ((expanderBadSet s Δ t).card : ℝ)
          ≤ (Fintype.card V : ℝ) / (1 + η) ^ t := (le_div_iff₀' hpow_pos).mpr hpow
      _ = (Fintype.card V : ℝ) * ((1 + η)⁻¹) ^ t := by rw [div_eq_mul_inv, inv_pow]
  set r : ℝ := (1 + η)⁻¹
  have hr_nonneg : 0 ≤ r := inv_nonneg.mpr (by linarith)
  have hr_lt_one : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom : ∑ t ∈ Finset.range T, r ^ t ≤ (1 + η) / η := by
    have h1 : ∑ t ∈ Finset.range T, r ^ t = (r ^ T - 1) / (r - 1) := geom_sum_eq hr_lt_one.ne T
    have h2 : (r ^ T - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have hneg : r ^ T - 1 = -(1 - r ^ T) := by ring
      have hden : r - 1 = -(1 - r) := by ring
      rw [hneg, hden, neg_div_neg_eq]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_nonneg T)) (by linarith)
    have h3 : 1 / (1 - r) = (1 + η) / η := by
      dsimp only [r]
      field_simp [hη.ne', (by linarith : 1 + η ≠ 0)]
      ring
    exact h1.le.trans (h2.trans_eq h3)
  calc
    ∑ v : V, s.label v
        ≤ Δ * ∑ t ∈ Finset.range T, ((expanderBadSet s Δ t).card : ℝ) := hsum_layer
    _ ≤ Δ * ∑ t ∈ Finset.range T, (Fintype.card V : ℝ) * r ^ t :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hcard_bound t) hΔ_pos.le
    _ = Δ * ((Fintype.card V : ℝ) * ∑ t ∈ Finset.range T, r ^ t) := by
          rw [← Finset.mul_sum]
    _ ≤ Δ * ((Fintype.card V : ℝ) * ((1 + η) / η)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg _)) hΔ_pos.le
    _ = ((1 + η) / η) * (Fintype.card V : ℝ) * Δ := by ring

/-- Zero-discard completeness on `(1 + η)`-expanders: whenever `|V| < (1 + η) ^ T` and
`T * (wMax G w - wMin G w + ε) ≤ B`, the Auction algorithm discards zero vertices and covers every
left vertex `u : U`. -/
theorem expander_discarded_eq_zero {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) {η : ℝ} (hη : 0 < η)
    (hexp : G.HasBipartiteExpansion (1 + η)) {T : ℕ}
    (hT : (Fintype.card V : ℝ) < (1 + η) ^ T)
    (hB : (T : ℝ) * (wMax G w - wMin G w + ε) ≤ B) :
    auctionDiscarded G w ε B = 0 ∧ ∀ u : U, Sum.inl u ∈ (auctionMatching G w ε B).verts := by
  classical
  have hN_all : ∀ u : U, (leftNeighbors G u).Nonempty := fun u ↦ by
    have h1 := (hasBipartiteExpansion_iff_finset G (1 + η)).mp hexp {u}
    simp only [Finset.card_singleton, Nat.cast_one, mul_one, Finset.singleton_biUnion] at h1
    rw [← Finset.card_pos]
    by_contra h0
    have hc : (leftNeighbors G u).card = 0 := by omega
    rw [hc, Nat.cast_zero] at h1
    linarith
  have hP : ∀ k : ℕ,
      AuctionInv G w ε B ((auctionStep G w ε B)^[k] (AuctionState.init U V)) ∧
      ((auctionStep G w ε B)^[k] (AuctionState.init U V)).discarded = 0 := fun k ↦ by
    induction k with
    | zero => exact ⟨auctionInv_init G w hε B, AuctionState.init_discarded U V⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set sk := (auctionStep G w ε B)^[k] (AuctionState.init U V)
      obtain ⟨hinv, hdisc⟩ := ih
      cases hp : sk.pending with
      | nil => rw [auctionStep_of_pending_eq_nil G w ε B hp]; exact ⟨hinv, hdisc⟩
      | cons u rest =>
        have hN := hN_all u
        have hv_le :=
          (expander_label_le_of_pow_gt hη hexp hε hinv hT (chooseBest G w sk.label u hN)).trans hB
        refine ⟨auctionInv_step G w hε sk hinv, ?_⟩
        rw [auctionStep_cons_of_le G w ε B hp hN hv_le]; exact hdisc
  have hdisc : auctionDiscarded G w ε B = 0 := by
    rw [auctionDiscarded_def, auctionRun_def]; exact (hP _).2
  exact ⟨hdisc, auctionMatching_isLeftPerfect_of_discarded_eq_zero G w hε B hdisc⟩

/-- Complete deterministic expander runtime, completeness, and `ε`-optimality bounds:
on any bipartite `(1 + η)`-expander `G` (`η > 0`) with maximum left degree `≤ d`, if
`|V| < (1 + η) ^ T` and `T * (wMax G w - wMin G w + ε) ≤ B`, then `G` admits a left-perfect
matching, zero vertices are discarded, the output matching is left-perfect and `ε`-optimal, and
both moves and neighbor comparisons are linear in `|V|`. -/
theorem expander_auction_bounds {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ)
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {η : ℝ} (hη : 0 < η) (hexp : G.HasBipartiteExpansion (1 + η)) (d : ℕ)
    (hd : ∀ u : U, (leftNeighbors G u).card ≤ d) {T : ℕ}
    (hT : (Fintype.card V : ℝ) < (1 + η) ^ T)
    (hB : (T : ℝ) * (wMax G w - wMin G w + ε) ≤ B) :
    G.HasLeftPerfectMatching ∧
    auctionDiscarded G w ε B = 0 ∧
    ((auctionMatching G w ε B).IsMatching ∧
      ∀ u : U, Sum.inl u ∈ (auctionMatching G w ε B).verts) ∧
    (∀ M_opt : G.Subgraph, (M_opt.IsMatching ∧ ∀ u : U, Sum.inl u ∈ M_opt.verts) →
      bipartiteSubgraphWeight w (auctionMatching G w ε B) ≤
        bipartiteSubgraphWeight w M_opt + (Fintype.card V : ℝ) * ε) ∧
    (auctionMoves G w ε B : ℝ) ≤
      ((1 + η) / η) * (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) / ε ∧
    (auctionComparisons G w ε B : ℝ) ≤
      ((1 + η) / η) * (Fintype.card V : ℝ) * (d : ℝ) * (wMax G w - wMin G w + ε) / ε := by
  classical
  have hlpm : G.HasLeftPerfectMatching := hexp.hasLeftPerfectMatching hbip (by linarith)
  obtain ⟨hdisc, hcov⟩ := expander_discarded_eq_zero G w hε B hη hexp hT hB
  have hinv_run := auctionInv_run G w hε (B := B)
  have hsum_le := expander_sum_label_le hη hexp hε hinv_run
  have hmov_le : (auctionMoves G w ε B : ℝ) ≤
      ((1 + η) / η) * (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) / ε := by
    rw [auctionMoves_def]
    exact (le_div_iff₀ hε).mpr ((mul_comm _ ε).symm ▸
      hinv_run.eps_mul_moves_le_sum_label.trans hsum_le)
  have hcmp_nat := auctionComparisons_le_of_degree_le G w ε B d hd
  rw [hdisc, add_zero] at hcmp_nat
  have hcmp_cast : (auctionComparisons G w ε B : ℝ) ≤ (auctionMoves G w ε B : ℝ) * (d : ℝ) := by
    exact_mod_cast hcmp_nat
  have hcmp_le : (auctionComparisons G w ε B : ℝ) ≤
      ((1 + η) / η) * (Fintype.card V : ℝ) * (d : ℝ) * (wMax G w - wMin G w + ε) / ε :=
    hcmp_cast.trans ((mul_le_mul_of_nonneg_right hmov_le (Nat.cast_nonneg d)).trans_eq (by ring))
  exact ⟨hlpm, hdisc, ⟨auctionMatching_isMatching G w hε B, hcov⟩,
    fun M_opt hM ↦ (lemma_two_of_discarded_eq_zero G w hε B hbip hdisc M_opt hM).2,
    hmov_le, hcmp_le⟩

/-- Deterministic expander bounds under `paperThreshold G w ε ≤ B` whenever
`(Fintype.card V : ℝ) < (1 + η) ^ (Fintype.card V / 2)`. -/
theorem expander_auction_bounds_paperThreshold {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ)
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {η : ℝ} (hη : 0 < η) (hexp : G.HasBipartiteExpansion (1 + η)) (d : ℕ)
    (hd : ∀ u : U, (leftNeighbors G u).card ≤ d)
    (hV : (Fintype.card V : ℝ) < (1 + η) ^ (Fintype.card V / 2))
    (hB : paperThreshold G w ε ≤ B) :
    G.HasLeftPerfectMatching ∧
    auctionDiscarded G w ε B = 0 ∧
    ((auctionMatching G w ε B).IsMatching ∧
      ∀ u : U, Sum.inl u ∈ (auctionMatching G w ε B).verts) ∧
    (∀ M_opt : G.Subgraph, (M_opt.IsMatching ∧ ∀ u : U, Sum.inl u ∈ M_opt.verts) →
      bipartiteSubgraphWeight w (auctionMatching G w ε B) ≤
        bipartiteSubgraphWeight w M_opt + (Fintype.card V : ℝ) * ε) ∧
    (auctionMoves G w ε B : ℝ) ≤
      ((1 + η) / η) * (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) / ε ∧
    (auctionComparisons G w ε B : ℝ) ≤
      ((1 + η) / η) * (Fintype.card V : ℝ) * (d : ℝ) * (wMax G w - wMin G w + ε) / ε := by
  have hΔ : 0 ≤ wMax G w - wMin G w + ε := by linarith [wMin_le_wMax G w]
  have hhalf : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
    have hnat : 2 * (Fintype.card V / 2) ≤ Fintype.card V := Nat.mul_div_le _ 2
    have hreal : (2 : ℝ) * ((Fintype.card V / 2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hBT : ((Fintype.card V / 2 : ℕ) : ℝ) * (wMax G w - wMin G w + ε) ≤ B := by
    rw [paperThreshold_def] at hB
    exact (mul_le_mul_of_nonneg_right hhalf hΔ).trans hB
  exact expander_auction_bounds G w hε B hbip hη hexp d hd hV hBT

end ExpanderLayerBounds

section WeightedExpanderWitness

private def mkBipSym2Weight {m n : ℕ} (f : Fin m → Fin n → ℝ) : Sym2 (Fin m ⊕ Fin n) → ℝ :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inl u, Sum.inr v | Sum.inr v, Sum.inl u => f u v | _, _ => 0,
    fun x y ↦ by cases x <;> cases y <;> rfl⟩

/-- Concrete weighted `(5 / 4)`-expander witness on `Fin 3 ⊕ Fin 6`
(`witnessThreeExpandingConfig`) with non-constant edge weights (`wMin < wMax`), `ε = 1 / 2`,
`T = 9`, and `B = 9 * (wMax - wMin + 1 / 2)`, instantiating `expander_auction_bounds` strictly
under standard Lean axioms. -/
theorem expander_weighted_witness :
    let G := witnessThreeExpandingConfig.toGraph
    ∃ w : Sym2 (Fin 3 ⊕ Fin 6) → ℝ,
      wMin G w < wMax G w ∧
      let B := (9 : ℝ) * (wMax G w - wMin G w + 1 / 2)
      G.HasLeftPerfectMatching ∧
      auctionDiscarded G w (1 / 2) B = 0 ∧
      ((auctionMatching G w (1 / 2) B).IsMatching ∧
        ∀ u : Fin 3, Sum.inl u ∈ (auctionMatching G w (1 / 2) B).verts) ∧
      (∀ M_opt : G.Subgraph, (M_opt.IsMatching ∧ ∀ u : Fin 3, Sum.inl u ∈ M_opt.verts) →
        bipartiteSubgraphWeight w (auctionMatching G w (1 / 2) B) ≤
          bipartiteSubgraphWeight w M_opt + 6 * (1 / 2)) ∧
      (auctionMoves G w (1 / 2) B : ℝ) ≤ 5 * 6 * (wMax G w - wMin G w + 1 / 2) / (1 / 2) ∧
      (auctionComparisons G w (1 / 2) B : ℝ) ≤
        5 * 6 * 3 * (wMax G w - wMin G w + 1 / 2) / (1 / 2) := by
  let G := witnessThreeExpandingConfig.toGraph
  let f : Fin 3 → Fin 6 → ℝ := fun _ v ↦ if v = 0 then 0 else 1
  let w := mkBipSym2Weight f
  have hadj00 : G.Adj (Sum.inl 0) (Sum.inr 0) := by
    rw [KLeftRegularConfig.toGraph_adj_inl_inr, witnessThreeExpandingConfig_apply]; decide
  have hadj01 : G.Adj (Sum.inl 0) (Sum.inr 1) := by
    rw [KLeftRegularConfig.toGraph_adj_inl_inr, witnessThreeExpandingConfig_apply]; decide
  have hwMin : wMin G w ≤ 0 :=
    (wMin_le_weight G w hadj00).trans_eq (by change f 0 0 = 0; simp [f])
  have hwMax : 1 ≤ wMax G w :=
    (le_of_eq (by change (1 : ℝ) = f 0 1; simp [f])).trans (weight_le_wMax G w hadj01)
  have hexp : G.HasBipartiteExpansion (1 + (1 / 4 : ℝ)) := by
    rw [show (1 + (1 / 4 : ℝ)) = 5 / 4 by norm_num]
    exact hasBipartiteExpansion_witnessThreeExpandingConfig
  have hd : ∀ u : Fin 3, (leftNeighbors G u).card ≤ 3 := fun u ↦ by
    rw [KLeftRegularConfig.leftNeighbors_toGraph, (witnessThreeExpandingConfig u).card_eq]
  have hT : (Fintype.card (Fin 6) : ℝ) < (1 + (1 / 4 : ℝ)) ^ 9 := by
    rw [Fintype.card_fin]; norm_num
  have hB : ((9 : ℕ) : ℝ) * (wMax G w - wMin G w + 1 / 2) ≤
      (9 : ℝ) * (wMax G w - wMin G w + 1 / 2) := by norm_num
  rcases expander_auction_bounds G w (by norm_num : (0 : ℝ) < 1 / 2)
      ((9 : ℝ) * (wMax G w - wMin G w + 1 / 2))
      witnessThreeExpandingConfig.toGraph_isBipartiteWith
      (by norm_num : (0 : ℝ) < 1 / 4) hexp 3 hd hT hB with
    ⟨hlpm, hdisc, hmatch, hopt, hmov, hcmp⟩
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hopt hmov hcmp
  have hconst : (1 + (1 / 4 : ℝ)) / (1 / 4 : ℝ) = 5 := by norm_num
  rw [hconst] at hmov hcmp
  exact ⟨w, by linarith, hlpm, hdisc, hmatch, hopt, hmov, hcmp⟩

end WeightedExpanderWitness

section SparseRandomArbitraryWeights

private lemma eventually_pow_gt_half {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) < (1 + η) ^ (n / 2) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (36 / η ^ 2)
  filter_upwards [Filter.eventually_ge_atTop (max 8 (N + 1))] with n hn
  have hn8 : 8 ≤ n := (le_max_left _ _).trans hn
  have hnN : N + 1 ≤ n := (le_max_right _ _).trans hn
  have hm2 : 2 ≤ n / 2 := by omega
  have hadd : (1 + η) ^ (n / 2) =
      ∑ i ∈ Finset.range (n / 2 + 1), (1 : ℝ) ^ (n / 2 - i) * η ^ i * ↑((n / 2).choose i) := by
    simpa [add_comm] using add_pow η 1 (n / 2)
  have hbinom : ((n / 2).choose 2 : ℝ) * η ^ 2 ≤ (1 + η) ^ (n / 2) := by
    rw [hadd]
    have hmem : 2 ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum
      (f := fun i ↦ (1 : ℝ) ^ (n / 2 - i) * η ^ i * ↑((n / 2).choose i))
      (fun i _ ↦ by positivity) hmem
    simpa [one_pow, mul_comm] using hle
  have hdesc : 2 * (n / 2).choose 2 = (n / 2) * (n / 2 - 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (n / 2) 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] at h
    linarith
  have hquad_nat : n ^ 2 ≤ 36 * (n / 2).choose 2 := by
    have h1 : n ≤ 3 * (n / 2) := by omega
    have h2 : n / 2 ≤ 2 * (n / 2 - 1) := by omega
    nlinarith
  have hquad : (n : ℝ) ^ 2 ≤ 36 * ((n / 2).choose 2 : ℝ) := by exact_mod_cast hquad_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h36 : 36 < (n : ℝ) * η ^ 2 := by
    have hN_lt : 36 / η ^ 2 < (n : ℝ) := hN.trans (by exact_mod_cast (by omega : N < n))
    exact (div_lt_iff₀ (pow_pos hη 2)).mp hN_lt
  have hn_lt_choose : (n : ℝ) < ((n / 2).choose 2 : ℝ) * η ^ 2 := by
    have h1 : 36 * (n : ℝ) < (n : ℝ) ^ 2 * η ^ 2 := by nlinarith
    nlinarith
  exact hn_lt_choose.trans_le hbinom

/-- **`Theorem 1(1)` (sparse random `k`-left-regular graphs with arbitrary edge weights)**:
for `k ≥ 3`, `0 ≤ α < cuckooThreshold k`, and `∀ᶠ n, (m n : ℝ) ≤ α * n`, there exists `C > 0`
such that asymptotically almost surely a random `k`-left-regular bipartite graph `ω.toGraph` on
`Fin (m n) ⊕ Fin n` admits a left-perfect matching and, simultaneously for every edge-weight
function `w`, precision `ε > 0`, and threshold `B ≥ paperThreshold ω.toGraph w ε`, the Auction
algorithm discards zero vertices, outputs a left-perfect `ε`-optimal matching, executes at most
`C * n * (wMax - wMin + ε) / ε` moves, and performs at most
`C * k * n * (wMax - wMin + ε) / ε` neighbor comparisons. -/
theorem theorem_one_sparse_arbitrary_weights
    {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_lt : α < cuckooThreshold k)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      Filter.Tendsto
        (fun n : ℕ ↦ if hkn : k ≤ n then
          (kLeftRegularMeasure (m n) n k hkn).real
            {ω | ω.toGraph.HasLeftPerfectMatching ∧
              ∀ (w : Sym2 (Fin (m n) ⊕ Fin n) → ℝ) {ε : ℝ}, 0 < ε → ∀ (B : ℝ),
                paperThreshold ω.toGraph w ε ≤ B →
                  auctionDiscarded ω.toGraph w ε B = 0 ∧
                  (auctionMatching ω.toGraph w ε B).IsMatching ∧
                  (∀ u : Fin (m n), Sum.inl u ∈ (auctionMatching ω.toGraph w ε B).verts) ∧
                  (∀ M_opt : ω.toGraph.Subgraph,
                    (M_opt.IsMatching ∧ ∀ u : Fin (m n), Sum.inl u ∈ M_opt.verts) →
                      bipartiteSubgraphWeight w (auctionMatching ω.toGraph w ε B) ≤
                        bipartiteSubgraphWeight w M_opt + (n : ℝ) * ε) ∧
                  (auctionMoves ω.toGraph w ε B : ℝ) ≤
                    C * (n : ℝ) * (wMax ω.toGraph w - wMin ω.toGraph w + ε) / ε ∧
                  (auctionComparisons ω.toGraph w ε B : ℝ) ≤
                    C * (k : ℝ) * (n : ℝ) * (wMax ω.toGraph w - wMin ω.toGraph w + ε) / ε}
          else 0)
        Filter.atTop (nhds 1) := by
  classical
  obtain ⟨η, hη, hexp_tendsto⟩ :=
    KLeftRegularConfig.exists_expansion_prob_tendsto hk hα_nonneg hα_lt hm
  refine ⟨(1 + η) / η, by positivity, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop k, eventually_pow_gt_half hη] with n hkn hpow
    split_ifs with h_if
    · refine measureReal_mono fun ω hexp ↦ ?_
      refine ⟨hexp.hasLeftPerfectMatching ω.toGraph_isBipartiteWith (by linarith), ?_⟩
      intro w ε hε B hB
      have hd : ∀ u : Fin (m n), (leftNeighbors ω.toGraph u).card ≤ k := fun u ↦ by
        rw [ω.leftNeighbors_toGraph, (ω u).card_eq]
      have hV : (Fintype.card (Fin n) : ℝ) < (1 + η) ^ (Fintype.card (Fin n) / 2) := by
        simpa only [Fintype.card_fin] using hpow
      rcases expander_auction_bounds_paperThreshold ω.toGraph w hε B
          ω.toGraph_isBipartiteWith hη hexp k hd hV hB with
        ⟨_, hdisc, ⟨hmatch, hcov⟩, hopt, hmov, hcmp⟩
      simp only [Fintype.card_fin] at hopt hmov hcmp
      exact ⟨hdisc, hmatch, hcov, hopt, hmov, hcmp.trans_eq (by ring)⟩
    · exact absurd hkn h_if
  · filter_upwards [Filter.eventually_ge_atTop k] with n hkn
    split_ifs with h_if
    · rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    · exact absurd hkn h_if

/-- **`Theorem 1(1)` under `paperThreshold`**: specialization of
`theorem_one_sparse_arbitrary_weights` directly to `B = paperThreshold ω.toGraph w ε`. -/
theorem theorem_one_sparse_arbitrary_weights_paperThreshold
    {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_lt : α < cuckooThreshold k)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      Filter.Tendsto
        (fun n : ℕ ↦ if hkn : k ≤ n then
          (kLeftRegularMeasure (m n) n k hkn).real
            {ω | ω.toGraph.HasLeftPerfectMatching ∧
              ∀ (w : Sym2 (Fin (m n) ⊕ Fin n) → ℝ) {ε : ℝ}, 0 < ε →
                let B := paperThreshold ω.toGraph w ε
                auctionDiscarded ω.toGraph w ε B = 0 ∧
                (auctionMatching ω.toGraph w ε B).IsMatching ∧
                (∀ u : Fin (m n), Sum.inl u ∈ (auctionMatching ω.toGraph w ε B).verts) ∧
                (∀ M_opt : ω.toGraph.Subgraph,
                  (M_opt.IsMatching ∧ ∀ u : Fin (m n), Sum.inl u ∈ M_opt.verts) →
                    bipartiteSubgraphWeight w (auctionMatching ω.toGraph w ε B) ≤
                      bipartiteSubgraphWeight w M_opt + (n : ℝ) * ε) ∧
                (auctionMoves ω.toGraph w ε B : ℝ) ≤
                  C * (n : ℝ) * (wMax ω.toGraph w - wMin ω.toGraph w + ε) / ε ∧
                (auctionComparisons ω.toGraph w ε B : ℝ) ≤
                  C * (k : ℝ) * (n : ℝ) * (wMax ω.toGraph w - wMin ω.toGraph w + ε) / ε}
          else 0)
        Filter.atTop (nhds 1) := by
  classical
  obtain ⟨C, hC, htend⟩ := theorem_one_sparse_arbitrary_weights hk hα_nonneg hα_lt hm
  refine ⟨C, hC, tendsto_of_tendsto_of_tendsto_of_le_of_le' htend tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop k] with n hkn
    split_ifs with h_if
    · refine measureReal_mono fun ω ⟨hlpm, hfor⟩ ↦ ⟨hlpm, fun w ε hε ↦ hfor w hε _ le_rfl⟩
    · exact absurd hkn h_if
  · filter_upwards [Filter.eventually_ge_atTop k] with n hkn
    split_ifs with h_if
    · rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    · exact absurd hkn h_if

end SparseRandomArbitraryWeights

end Papers.arxiv_2101_07155
