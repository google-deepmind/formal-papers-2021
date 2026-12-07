module

public import Papers.arxiv_2101_07155.LabelsAndOptimality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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
# Complete, Arbitrary, and Constant-Weight Runtime Bounds for the Auction Algorithm

Formalizes the neighbor-comparison trace cost and the deterministic and randomized runtime bounds
of Khosla and Anand (`arXiv:2101.07155v1`, Section 1.2 `Theorem 1` and Section 2.3.1 `Remark`),
together with a counterexample showing necessity of the `+ ε` additive term on constant-weight
instances and a weighted complete bipartite non-vacuity witness.

All deterministic bounds, counterexamples, non-vacuity witnesses, and sparse random
$k$-left-regular constant-weight bounds (via
`SimpleGraph.KLeftRegularConfig.exists_lsa_linear_bound`) hold strictly under standard Lean axioms.

## Source correspondence (`approach.tex`)

- Neighbor-comparison cost: `auctionStepComparisons`, `auctionComparisons`,
  `auctionComparisons_le_of_degree_le`, `auctionComparisons_eq_of_degree_eq`,
  `auctionDiscarded_le_card`.
- `Theorem 1(2)` (complete bipartite graphs): `completeBipartite_label_le`,
  `completeBipartite_discarded_eq_zero`, `theorem_one_complete`,
  `theorem_one_complete_paperThreshold`.
- `Remark` (arbitrary bipartite graphs): `remark_arbitrary_graph_runtime`,
  `remark_arbitrary_graph_runtime_real`.
- `Theorem 1(1)` (sparse random $k$-left-regular constant-weight graphs):
  `theorem_one_sparse_const_weight`, `theorem_one_sparse_const_weight_tendsto`.
- Omitted `+ ε` counterexample and weighted non-vacuity:
  `runtime_omitted_eps_counterexample`, `weighted_bipartite_nonvacuity`.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Topology

namespace Papers.arxiv_2101_07155

section NeighborComparisons

/-- Number of right-neighbor comparisons `(leftNeighbors G u).card` performed at a single
`auctionStep` from state `s` (`0` once `s.pending = []`). -/
noncomputable def auctionStepComparisons {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableRel G.Adj] (s : AuctionState U V) : ℕ :=
  match s.pending with | [] => 0 | u :: _ => (leftNeighbors G u).card

/-- Definitional unfolding of `auctionStepComparisons`. -/
theorem auctionStepComparisons_def {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableRel G.Adj] (s : AuctionState U V) :
    auctionStepComparisons G s =
      match s.pending with | [] => 0 | u :: _ => (leftNeighbors G u).card := by rfl

/-- Zero comparisons are performed once the pending queue is empty. -/
@[simp]
theorem auctionStepComparisons_nil {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableRel G.Adj] {s : AuctionState U V} (h : s.pending = []) :
    auctionStepComparisons G s = 0 := by rw [auctionStepComparisons_def, h]

/-- When `u :: rest` is pending, `auctionStepComparisons` equals `(leftNeighbors G u).card`. -/
theorem auctionStepComparisons_cons {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableRel G.Adj] {s : AuctionState U V} {u : U} {rest : List U}
    (h : s.pending = u :: rest) :
    auctionStepComparisons G s = (leftNeighbors G u).card := by rw [auctionStepComparisons_def, h]

/-- Total neighbor comparisons executed along the `auctionDefaultFuel U V B ε` trajectory of
`auctionStep G w ε B` starting from `AuctionState.init U V`. -/
noncomputable def auctionComparisons {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U]
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) : ℕ :=
  ∑ i ∈ Finset.range (auctionDefaultFuel U V B ε),
    auctionStepComparisons G ((auctionStep G w ε B)^[i] (AuctionState.init U V))

/-- Definitional unfolding of `auctionComparisons`. -/
theorem auctionComparisons_def {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) :
    auctionComparisons G w ε B =
      ∑ i ∈ Finset.range (auctionDefaultFuel U V B ε),
        auctionStepComparisons G ((auctionStep G w ε B)^[i] (AuctionState.init U V)) := by rfl

private lemma step_moves_add_discarded_eq_cons {U V : Type*} (G : SimpleGraph (U ⊕ V))
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    {s : AuctionState U V} {u : U} {rest : List U} (h : s.pending = u :: rest) :
    (auctionStep G w ε B s).moves + (auctionStep G w ε B s).discarded =
      s.moves + s.discarded + 1 := by
  by_cases hN : (leftNeighbors G u).Nonempty
  · by_cases hv : s.label (chooseBest G w s.label u hN) ≤ B
    · rw [auctionStep_cons_of_le G w ε B h hN hv]; dsimp only; omega
    · rw [auctionStep_cons_of_gt G w ε B h hN (lt_of_not_ge hv)]; dsimp only; omega
  · rw [auctionStep_cons_of_not_nonempty G w ε B h hN]; dsimp only; omega

private lemma sum_auctionStepComparisons_le {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U]
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) (d : ℕ)
    (hd : ∀ u : U, (leftNeighbors G u).card ≤ d) (m : ℕ) :
    ∑ i ∈ Finset.range m,
        auctionStepComparisons G ((auctionStep G w ε B)^[i] (AuctionState.init U V)) ≤
      (((auctionStep G w ε B)^[m] (AuctionState.init U V)).moves +
        ((auctionStep G w ε B)^[m] (AuctionState.init U V)).discarded) * d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply']
    set sm := (auctionStep G w ε B)^[m] (AuctionState.init U V)
    cases hp : sm.pending with
    | nil =>
      rw [auctionStepComparisons_nil G hp, auctionStep_of_pending_eq_nil G w ε B hp]; omega
    | cons u rest =>
      rw [auctionStepComparisons_cons G hp, step_moves_add_discarded_eq_cons G w ε B hp]
      rw [Nat.add_mul, one_mul]; exact Nat.add_le_add ih (hd u)

private lemma sum_auctionStepComparisons_eq {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U]
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) (k : ℕ)
    (hk : ∀ u : U, (leftNeighbors G u).card = k) (m : ℕ) :
    ∑ i ∈ Finset.range m,
        auctionStepComparisons G ((auctionStep G w ε B)^[i] (AuctionState.init U V)) =
      (((auctionStep G w ε B)^[m] (AuctionState.init U V)).moves +
        ((auctionStep G w ε B)^[m] (AuctionState.init U V)).discarded) * k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply']
    set sm := (auctionStep G w ε B)^[m] (AuctionState.init U V)
    cases hp : sm.pending with
    | nil =>
      rw [auctionStepComparisons_nil G hp, auctionStep_of_pending_eq_nil G w ε B hp]; omega
    | cons u rest =>
      rw [auctionStepComparisons_cons G hp, step_moves_add_discarded_eq_cons G w ε B hp, hk u,
        Nat.add_mul, one_mul, ih]

/-- If every left vertex has at most `d` right neighbors, then `auctionComparisons G w ε B` is at
most `(auctionMoves G w ε B + auctionDiscarded G w ε B) * d`. -/
theorem auctionComparisons_le_of_degree_le {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U]
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) (d : ℕ)
    (hd : ∀ u : U, (leftNeighbors G u).card ≤ d) :
    auctionComparisons G w ε B ≤ (auctionMoves G w ε B + auctionDiscarded G w ε B) * d := by
  rw [auctionComparisons_def, auctionMoves_def, auctionDiscarded_def, auctionRun_def]
  exact sum_auctionStepComparisons_le G w ε B d hd _

/-- If every left vertex has exact right degree `k`, then `auctionComparisons G w ε B` equals
`(auctionMoves G w ε B + auctionDiscarded G w ε B) * k`. -/
theorem auctionComparisons_eq_of_degree_eq {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U]
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) (k : ℕ)
    (hk : ∀ u : U, (leftNeighbors G u).card = k) :
    auctionComparisons G w ε B = (auctionMoves G w ε B + auctionDiscarded G w ε B) * k := by
  rw [auctionComparisons_def, auctionMoves_def, auctionDiscarded_def, auctionRun_def]
  exact sum_auctionStepComparisons_eq G w ε B k hk _

/-- The number of discarded left vertices never exceeds `Fintype.card U`. -/
theorem auctionDiscarded_le_card {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (B : ℝ) : auctionDiscarded G w ε B ≤ Fintype.card U := by
  classical
  have hcs := (auctionInv_run G w hε (B := B)).card_sum
  rw [auctionDiscarded_def]; omega

end NeighborComparisons

section CompleteBipartite

/-- On a complete bipartite graph (`∀ u v, G.Adj (Sum.inl u) (Sum.inr v)`) with
`Fintype.card U ≤ Fintype.card V`, whenever `s.pending ≠ []` and `AuctionInv G w ε B s` holds,
every right vertex has label at most `wMax G w - wMin G w + ε`. -/
theorem completeBipartite_label_le {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {G : SimpleGraph (U ⊕ V)} [DecidableRel G.Adj] {w : Sym2 (U ⊕ V) → ℝ}
    {ε B : ℝ} (hε : 0 < ε) (hcomp : ∀ u : U, ∀ v : V, G.Adj (Sum.inl u) (Sum.inr v))
    (hcard : Fintype.card U ≤ Fintype.card V) {s : AuctionState U V}
    (hinv : AuctionInv G w ε B s) (hp : s.pending ≠ []) :
    ∀ v : V, s.label v ≤ wMax G w - wMin G w + ε := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, s.partner v₀ = none := by
    by_contra! hall
    let f : V → U := fun v ↦ (Option.ne_none_iff_exists'.mp (hall v)).choose
    have hf : ∀ v : V, s.partner v = some (f v) :=
      fun v ↦ (Option.ne_none_iff_exists'.mp (hall v)).choose_spec
    have hf_inj : Function.Injective f := fun v₁ v₂ heq ↦
      hinv.partner_inj v₁ v₂ (f v₂) (heq ▸ hf v₁) (hf v₂)
    have hV_le : Fintype.card V ≤ (matchedLeftSet s).card :=
      (Finset.card_univ.symm.trans (Finset.card_image_of_injective _ hf_inj).symm).trans_le
        (Finset.card_le_card fun u hu ↦ by
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
          exact (mem_matchedLeftSet s _).mpr ⟨v, hf v⟩)
    have hpend := List.length_pos_iff.mpr hp; have hcs := hinv.card_sum; omega
  have hv₀_lab := hinv.label_eq_zero_of_partner_none v₀ hv₀
  have hΔ : 0 ≤ wMax G w - wMin G w + ε := by linarith [wMin_le_wMax G w]
  intro v; cases hpart : s.partner v with
  | none => rw [hinv.label_eq_zero_of_partner_none v hpart]; exact hΔ
  | some u =>
    have hvne : v₀ ≠ v := fun heq ↦ by rw [heq, hpart] at hv₀; cases hv₀
    linarith [hinv.matched_label_le v u hpart v₀
        (Finset.mem_erase.mpr ⟨hvne, (mem_leftNeighbors G u v₀).mpr (hcomp u v₀)⟩),
      weight_le_wMax G w (hcomp u v₀), wMin_le_weight G w (hinv.partner_adj v u hpart)]

private lemma iterate_auctionStep_add_of_pending_nil {U V : Type*} (G : SimpleGraph (U ⊕ V))
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    (s : AuctionState U V) (k : ℕ) (hk : ((auctionStep G w ε B)^[k] s).pending = []) (d : ℕ) :
    (auctionStep G w ε B)^[k + d] s = (auctionStep G w ε B)^[k] s := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih,
      auctionStep_of_pending_eq_nil G w ε B hk]

private lemma auctionRun_eq_of_pending_nil {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) {ε : ℝ}
    (hε : 0 < ε) (B : ℝ) (k : ℕ)
    (hk : ((auctionStep G w ε B)^[k] (AuctionState.init U V)).pending = []) :
    auctionRun G w ε B = (auctionStep G w ε B)^[k] (AuctionState.init U V) := by
  rw [auctionRun_def]
  rcases le_or_gt k (auctionDefaultFuel U V B ε) with hle | hgt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd]; exact iterate_auctionStep_add_of_pending_nil G w ε B _ k hk d
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
    have hnil := auctionRun_pending_eq_nil G w hε B; rw [auctionRun_def] at hnil
    exact (hd ▸ iterate_auctionStep_add_of_pending_nil G w ε B _ _ hnil d).symm

/-- On a complete bipartite graph (`∀ u v, G.Adj (Sum.inl u) (Sum.inr v)`) with
`Fintype.card U ≤ Fintype.card V` and `0 < ε`, both any threshold `B ≥ wMax G w - wMin G w + ε`
and `B = paperThreshold G w ε` guarantee zero discarded vertices and a left-perfect matching. -/
theorem completeBipartite_discarded_eq_zero {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ)
    (hcomp : ∀ u : U, ∀ v : V, G.Adj (Sum.inl u) (Sum.inr v))
    (hcard : Fintype.card U ≤ Fintype.card V)
    (hB : wMax G w - wMin G w + ε ≤ B ∨ B = paperThreshold G w ε) :
    auctionDiscarded G w ε B = 0 ∧ ∀ u : U, Sum.inl u ∈ (auctionMatching G w ε B).verts := by
  classical
  have h_of_le : wMax G w - wMin G w + ε ≤ B → auctionDiscarded G w ε B = 0 := fun hBle ↦ by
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
          obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp
            (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨u⟩) hcard)
          have hN : (leftNeighbors G u).Nonempty :=
            ⟨v₀, (mem_leftNeighbors G u v₀).mpr (hcomp u v₀)⟩
          have hv_le := (completeBipartite_label_le hε hcomp hcard hinv (by simp [hp])
            (chooseBest G w sk.label u hN)).trans hBle
          refine ⟨auctionInv_step G w hε sk hinv, ?_⟩
          rw [auctionStep_cons_of_le G w ε B hp hN hv_le]; exact hdisc
    rw [auctionDiscarded_def, auctionRun_def]; exact (hP _).2
  have hdisc : auctionDiscarded G w ε B = 0 := by
    rcases hB with hBle | rfl
    · exact h_of_le hBle
    · by_cases hV2 : 2 ≤ Fintype.card V
      · apply h_of_le; rw [paperThreshold_def]
        have hV_ge : (1 : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
          linarith [show (2 : ℝ) ≤ (Fintype.card V : ℝ) by exact_mod_cast hV2]
        nlinarith [wMin_le_wMax G w]
      · rcases Nat.eq_zero_or_pos (Fintype.card U) with hU0 | hU_pos
        · have hnil : (AuctionState.init U V).pending = [] := by
            rw [← List.length_eq_zero_iff, AuctionState.init_pending, Finset.length_toList,
              Finset.card_univ, hU0]
          rw [auctionDiscarded_def, auctionRun_eq_of_pending_nil G w hε _ 0 hnil]
          simp [AuctionState.init_discarded]
        · obtain ⟨u, hp0⟩ := List.length_eq_one_iff.mp (by
            rw [AuctionState.init_pending, Finset.length_toList, Finset.card_univ]; omega :
            (AuctionState.init U V).pending.length = 1)
          obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
          have hN : (leftNeighbors G u).Nonempty :=
            ⟨v₀, (mem_leftNeighbors G u v₀).mpr (hcomp u v₀)⟩
          have hthresh : 0 ≤ paperThreshold G w ε := by
            rw [paperThreshold_def]; have hΔ : 0 ≤ wMax G w - wMin G w + ε := by
              linarith [wMin_le_wMax G w]
            positivity
          have hstep1 := auctionStep_cons_of_le G w ε (paperThreshold G w ε) hp0 hN
            (by simpa using hthresh)
          have hnil1 : ((auctionStep G w ε (paperThreshold G w ε))^[1]
              (AuctionState.init U V)).pending = [] := by
            change (auctionStep G w ε (paperThreshold G w ε) _).pending = []
            rw [hstep1]; simp [AuctionState.init_partner]
          rw [auctionDiscarded_def,
            auctionRun_eq_of_pending_nil G w hε (paperThreshold G w ε) 1 hnil1]
          change (auctionStep G w ε (paperThreshold G w ε) _).discarded = 0
          rw [hstep1]; simp
  exact ⟨hdisc, auctionMatching_isLeftPerfect_of_discarded_eq_zero G w hε B hdisc⟩

private lemma completeBipartite_moves_le {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) {ε : ℝ}
    (hε : 0 < ε) (B : ℝ) (hcomp : ∀ u : U, ∀ v : V, G.Adj (Sum.inl u) (Sum.inr v))
    (hcard : Fintype.card U ≤ Fintype.card V) :
    (auctionMoves G w ε B : ℝ) ≤
      2 * (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) / ε := by
  classical
  have hΔ0 : 0 ≤ wMax G w - wMin G w + ε := by linarith [wMin_le_wMax G w]
  rcases Nat.eq_zero_or_pos (auctionMoves G w ε B) with h0 | hpos
  · rw [h0, Nat.cast_zero]; positivity
  · obtain ⟨m, _, _, hm_pend, _, hm_bound⟩ := exists_prev_move_state G w hε B hpos
    have hinv_m := auctionInv_iterate G w hε m (B := B)
    have hsum_le : ∑ v : V, ((auctionStep G w ε B)^[m] (AuctionState.init U V)).label v ≤
        (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) :=
      (Finset.sum_le_sum fun v _ ↦
        completeBipartite_label_le hε hcomp hcard hinv_m hm_pend v).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    have hm_pend_len := List.length_pos_iff.mpr hm_pend
    have hcs := hinv_m.card_sum
    have hone_le_term : 1 ≤ (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) / ε := by
      simpa [mul_div_assoc] using mul_le_mul (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
        ((one_le_div hε).mpr (by linarith [wMin_le_wMax G w])) zero_le_one (by positivity)
    have hdiv_le :
        (1 / ε) * ∑ v : V, ((auctionStep G w ε B)^[m] (AuctionState.init U V)).label v ≤
          (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) / ε := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hsum_le hε.le
    linarith [show (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) / ε +
      (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) / ε =
      2 * (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) / ε by ring]

private lemma completeBipartite_summary_of_discarded_eq_zero {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj]
    (w : Sym2 (U ⊕ V) → ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℝ)
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hcomp : ∀ u : U, ∀ v : V, G.Adj (Sum.inl u) (Sum.inr v))
    (hcard : Fintype.card U ≤ Fintype.card V) (hdisc : auctionDiscarded G w ε B = 0)
    (hcov : ∀ u : U, Sum.inl u ∈ (auctionMatching G w ε B).verts) :
    auctionDiscarded G w ε B = 0 ∧
    ((auctionMatching G w ε B).IsMatching ∧
      ∀ u : U, Sum.inl u ∈ (auctionMatching G w ε B).verts) ∧
    (∀ M_opt : G.Subgraph, (M_opt.IsMatching ∧ ∀ u : U, Sum.inl u ∈ M_opt.verts) →
      bipartiteSubgraphWeight w (auctionMatching G w ε B) ≤
        bipartiteSubgraphWeight w M_opt + (Fintype.card V : ℝ) * ε) ∧
    (auctionMoves G w ε B : ℝ) ≤ 2 * (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) / ε ∧
    (auctionComparisons G w ε B : ℝ) ≤
      2 * (Fintype.card V : ℝ) ^ 2 * (wMax G w - wMin G w + ε) / ε := by
  have hmov := completeBipartite_moves_le G w hε B hcomp hcard
  have hcomp_nat := auctionComparisons_le_of_degree_le G w ε B (Fintype.card V) fun u ↦
    (Finset.card_le_univ _).trans_eq Finset.card_univ
  rw [hdisc, add_zero] at hcomp_nat
  have h1 : (auctionComparisons G w ε B : ℝ) ≤
      (auctionMoves G w ε B : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hcomp_nat
  exact ⟨hdisc, ⟨auctionMatching_isMatching G w hε B, hcov⟩,
    fun M_opt hM ↦ (lemma_two_of_discarded_eq_zero G w hε B hbip hdisc M_opt hM).2,
    hmov, h1.trans ((mul_le_mul_of_nonneg_right hmov (Nat.cast_nonneg _)).trans_eq (by ring))⟩

/-- **`Theorem 1(2)` (complete bipartite graphs, `B ≥ wMax - wMin + ε`)**: on a complete
bipartite graph `G` on `U ⊕ V` with `Fintype.card U ≤ Fintype.card V`, `0 < ε`, and
`wMax G w - wMin G w + ε ≤ B`, the Auction algorithm discards zero vertices, outputs a
left-perfect matching of weight at most `OPT + |V| * ε`, executes at most
`2 * |V| * (wMax - wMin + ε) / ε` moves, and performs at most
`2 * |V|^2 * (wMax - wMin + ε) / ε` neighbor comparisons. -/
theorem theorem_one_complete {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ)
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hcomp : ∀ u : U, ∀ v : V, G.Adj (Sum.inl u) (Sum.inr v))
    (hcard : Fintype.card U ≤ Fintype.card V) (hB : wMax G w - wMin G w + ε ≤ B) :
    auctionDiscarded G w ε B = 0 ∧
    ((auctionMatching G w ε B).IsMatching ∧
      ∀ u : U, Sum.inl u ∈ (auctionMatching G w ε B).verts) ∧
    (∀ M_opt : G.Subgraph, (M_opt.IsMatching ∧ ∀ u : U, Sum.inl u ∈ M_opt.verts) →
      bipartiteSubgraphWeight w (auctionMatching G w ε B) ≤
        bipartiteSubgraphWeight w M_opt + (Fintype.card V : ℝ) * ε) ∧
    (auctionMoves G w ε B : ℝ) ≤ 2 * (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) / ε ∧
    (auctionComparisons G w ε B : ℝ) ≤
      2 * (Fintype.card V : ℝ) ^ 2 * (wMax G w - wMin G w + ε) / ε := by
  obtain ⟨hdisc, hcov⟩ := completeBipartite_discarded_eq_zero G w hε B hcomp hcard (Or.inl hB)
  exact completeBipartite_summary_of_discarded_eq_zero G w hε B hbip hcomp hcard hdisc hcov

/-- **`Theorem 1(2)` under `paperThreshold`**: on a complete bipartite graph `G` on `U ⊕ V` with
`Fintype.card U ≤ Fintype.card V` and `0 < ε`, running the Auction algorithm with
`paperThreshold G w ε` achieves all completeness, `ε`-optimality, move, and comparison bounds of
`theorem_one_complete`. -/
theorem theorem_one_complete_paperThreshold {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj]
    (w : Sym2 (U ⊕ V) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hcomp : ∀ u : U, ∀ v : V, G.Adj (Sum.inl u) (Sum.inr v))
    (hcard : Fintype.card U ≤ Fintype.card V) :
    let B := paperThreshold G w ε
    auctionDiscarded G w ε B = 0 ∧
    ((auctionMatching G w ε B).IsMatching ∧
      ∀ u : U, Sum.inl u ∈ (auctionMatching G w ε B).verts) ∧
    (∀ M_opt : G.Subgraph, (M_opt.IsMatching ∧ ∀ u : U, Sum.inl u ∈ M_opt.verts) →
      bipartiteSubgraphWeight w (auctionMatching G w ε B) ≤
        bipartiteSubgraphWeight w M_opt + (Fintype.card V : ℝ) * ε) ∧
    (auctionMoves G w ε B : ℝ) ≤ 2 * (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) / ε ∧
    (auctionComparisons G w ε B : ℝ) ≤
      2 * (Fintype.card V : ℝ) ^ 2 * (wMax G w - wMin G w + ε) / ε := by
  dsimp only
  obtain ⟨hdisc, hcov⟩ :=
    completeBipartite_discarded_eq_zero G w hε (paperThreshold G w ε) hcomp hcard (Or.inr rfl)
  exact completeBipartite_summary_of_discarded_eq_zero
    G w hε (paperThreshold G w ε) hbip hcomp hcard hdisc hcov

end CompleteBipartite

section ArbitraryBipartite

/-- **`Remark` (`approach.tex:188`, exact natural-number form)**: on an arbitrary graph
`G : SimpleGraph (U ⊕ V)` with maximum left degree `d` and `0 < ε`, the Auction algorithm
executes at most `|V| * (⌈max B 0 / ε⌉₊ + 1)` moves and at most
`(|V| * (⌈max B 0 / ε⌉₊ + 1) + |U|) * d` neighbor comparisons. -/
theorem remark_arbitrary_graph_runtime {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) (d : ℕ) (hd : ∀ u : U, (leftNeighbors G u).card ≤ d) :
    auctionMoves G w ε B ≤ Fintype.card V * (Nat.ceil (max B 0 / ε) + 1) ∧
    auctionComparisons G w ε B ≤
      (Fintype.card V * (Nat.ceil (max B 0 / ε) + 1) + Fintype.card U) * d := by
  classical
  have hmov := (auctionInv_run G w hε (B := B)).moves_le_cap hε
  exact ⟨hmov, (auctionComparisons_le_of_degree_le G w ε B d hd).trans
    (Nat.mul_le_mul_right d (Nat.add_le_add hmov (auctionDiscarded_le_card G w hε B)))⟩

/-- **`Remark` (`approach.tex:188`, `O(n^2 d (wMax - wMin + ε) / ε)` real bound)**: when
`Fintype.card U ≤ Fintype.card V`, `1 ≤ Fintype.card V`, `0 < ε`,
`0 ≤ B ≤ |V| * (wMax G w - wMin G w + ε)`, and every left vertex has at most `d` neighbors,
the Auction algorithm performs at most `3 * |V|^2 * (wMax - wMin + ε) / ε` moves and at most
`4 * |V|^2 * d * (wMax - wMin + ε) / ε` neighbor comparisons. -/
theorem remark_arbitrary_graph_runtime_real {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) (d : ℕ) (hd : ∀ u : U, (leftNeighbors G u).card ≤ d)
    (hcard : Fintype.card U ≤ Fintype.card V) (hV : 1 ≤ Fintype.card V)
    (hB_nonneg : 0 ≤ B)
    (hB_le : B ≤ (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε)) :
    (auctionMoves G w ε B : ℝ) ≤
      3 * (Fintype.card V : ℝ) ^ 2 * (wMax G w - wMin G w + ε) / ε ∧
    (auctionComparisons G w ε B : ℝ) ≤
      4 * (Fintype.card V : ℝ) ^ 2 * (d : ℝ) * (wMax G w - wMin G w + ε) / ε := by
  obtain ⟨hmov_nat, hcmp_nat⟩ := remark_arbitrary_graph_runtime G w hε B d hd
  have hΔ_ge : ε ≤ wMax G w - wMin G w + ε := by linarith [wMin_le_wMax G w]
  have hV0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hV_le_quad : (Fintype.card V : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 * (wMax G w - wMin G w + ε) / ε := by
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hV : (1 : ℝ) ≤ (Fintype.card V : ℝ)) hV0)
      ((one_le_div hε).mpr hΔ_ge) zero_le_one (by positivity)
    linarith [show (Fintype.card V : ℝ) * (Fintype.card V : ℝ) *
      ((wMax G w - wMin G w + ε) / ε) =
      (Fintype.card V : ℝ) ^ 2 * (wMax G w - wMin G w + ε) / ε by ring]
  have hceil_le : ((Nat.ceil (max B 0 / ε) + 1 : ℕ) : ℝ) ≤
      (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) / ε + 2 := by
    rw [max_eq_left hB_nonneg]
    have h1 := Nat.ceil_lt_add_one (div_nonneg hB_nonneg hε.le)
    have h2 := div_le_div_of_nonneg_right hB_le hε.le; push_cast; linarith
  have hcap_real : ((Fintype.card V * (Nat.ceil (max B 0 / ε) + 1) : ℕ) : ℝ) ≤
      3 * (Fintype.card V : ℝ) ^ 2 * (wMax G w - wMin G w + ε) / ε := by
    have hmul := mul_le_mul_of_nonneg_left hceil_le hV0; push_cast at hmul ⊢
    linarith [show (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) *
        (wMax G w - wMin G w + ε) / ε + 2) + 2 * ((Fintype.card V : ℝ) ^ 2 *
        (wMax G w - wMin G w + ε) / ε - (Fintype.card V : ℝ)) =
      3 * (Fintype.card V : ℝ) ^ 2 * (wMax G w - wMin G w + ε) / ε by ring]
  have hU_le := (Nat.cast_le (α := ℝ).mpr hcard).trans hV_le_quad
  refine ⟨(Nat.cast_le.mpr hmov_nat).trans hcap_real, ?_⟩
  have hcast : (auctionComparisons G w ε B : ℝ) ≤
      (((Fintype.card V * (Nat.ceil (max B 0 / ε) + 1) : ℕ) : ℝ) +
        (Fintype.card U : ℝ)) * (d : ℝ) := by exact_mod_cast hcmp_nat
  have hsum : ((Fintype.card V * (Nat.ceil (max B 0 / ε) + 1) : ℕ) : ℝ) +
      (Fintype.card U : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ 2 * (wMax G w - wMin G w + ε) / ε := by
    linarith [show 3 * (Fintype.card V : ℝ) ^ 2 * (wMax G w - wMin G w + ε) / ε +
      (Fintype.card V : ℝ) ^ 2 * (wMax G w - wMin G w + ε) / ε =
      4 * (Fintype.card V : ℝ) ^ 2 * (wMax G w - wMin G w + ε) / ε by ring]
  exact hcast.trans ((mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg d)).trans_eq (by ring))

end ArbitraryBipartite

section SparseRandomConstWeight

/-- **`Theorem 1(1)` (sparse random $k$-left-regular constant-weight graphs)**: for `k ≥ 3`,
`0 ≤ α < cuckooThreshold k`, `∀ᶠ n, (m n : ℝ) ≤ α * n`, constant edge weight `w ≡ c₀`,
`0 < ε`, and label threshold `B = ε * n`, there exist `C > 0` and `δ > 0` such that eventually
the Auction algorithm finds a left-perfect matching with `0` discarded vertices, at most `C * n`
moves, and at most `C * k * n` comparisons with probability at least `1 - n ^ (-δ)`, while both
the expected moves and expected comparisons are bounded by `C * n` and `C * k * n`
respectively. -/
theorem theorem_one_sparse_const_weight
    {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_lt : α < cuckooThreshold k)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ))
    (c₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in Filter.atTop, ∀ (hkn : k ≤ n),
        (kLeftRegularMeasure (m n) n k hkn).real
          {ω | ω.toGraph.HasLeftPerfectMatching ∧
            auctionDiscarded ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ)) = 0 ∧
            (∀ u : Fin (m n), Sum.inl u ∈
              (auctionMatching ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ))).verts) ∧
            (auctionMoves ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ)) : ℝ) ≤ C * (n : ℝ) ∧
            (auctionComparisons ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ)) : ℝ) ≤
              C * (k : ℝ) * (n : ℝ)} ≥
          1 - (n : ℝ) ^ (-δ) ∧
        (∫ ω, (auctionMoves ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ)) : ℝ)
          ∂kLeftRegularMeasure (m n) n k hkn) ≤ C * (n : ℝ) ∧
        (∫ ω, (auctionComparisons ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ)) : ℝ)
          ∂kLeftRegularMeasure (m n) n k hkn) ≤ C * (k : ℝ) * (n : ℝ) := by
  classical
  obtain ⟨C₀, hC₀_pos, δ, hδ_pos, hbound⟩ :=
    KLeftRegularConfig.exists_lsa_linear_bound hk hα_nonneg hα_lt hm
      (B := fun n ↦ n) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      ⟨1, Filter.Eventually.of_forall fun n ↦ by omega⟩
  have hα_lt_one : α < 1 := hα_lt.trans (cuckooThreshold_lt_one hk)
  refine ⟨C₀ + 1, by linarith, δ, hδ_pos, ?_⟩
  filter_upwards [hbound, hm] with n hbn hmn hkn
  obtain ⟨hprob_lsa, hexp_lsa⟩ := hbn hkn
  let μ := kLeftRegularMeasure (m n) n k hkn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcmp_eq : ∀ ω : KLeftRegularConfig (m n) n k,
      auctionComparisons ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ)) =
        (lsaMoves ω.toGraph n + lsaDiscarded ω.toGraph n) * k := fun ω ↦ by
    rw [auctionComparisons_eq_of_degree_eq ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ)) k
        (fun u ↦ by rw [ω.leftNeighbors_toGraph, (ω u).card_eq]),
      auctionMoves_const_weight_eq_lsaMoves ω.toGraph c₀ hε n,
      auctionDiscarded_const_weight_eq_lsaDiscarded ω.toGraph c₀ hε n]
  have hm_le_n : (m n : ℝ) ≤ (n : ℝ) := by nlinarith
  refine ⟨hprob_lsa.trans (measureReal_mono ?_), ?_, ?_⟩
  · rintro ω ⟨hlpm, _, hmov⟩
    have hdisc_lsa := (lsaDiscarded_eq_zero_of_hasLeftPerfectMatching ω.toGraph n
      ω.toGraph_isBipartiteWith hlpm (by simp)).1
    refine ⟨hlpm, ?_, ?_, ?_, ?_⟩
    · rw [auctionDiscarded_const_weight_eq_lsaDiscarded ω.toGraph c₀ hε n, hdisc_lsa]
    · rw [auctionMatching_const_weight_eq_lsaMatching ω.toGraph c₀ hε n]
      exact lsaMatching_isLeftPerfect_of_discarded_eq_zero ω.toGraph n hdisc_lsa
    · rw [auctionMoves_const_weight_eq_lsaMoves ω.toGraph c₀ hε n]; nlinarith
    · rw [hcmp_eq ω, hdisc_lsa, add_zero]; push_cast
      exact (mul_le_mul_of_nonneg_right (by nlinarith : (lsaMoves ω.toGraph n : ℝ) ≤
        (C₀ + 1) * (n : ℝ)) (Nat.cast_nonneg k)).trans_eq (by ring)
  · simp_rw [auctionMoves_const_weight_eq_lsaMoves _ c₀ hε n]; linarith
  · have hpt : ∀ ω : KLeftRegularConfig (m n) n k,
        (auctionComparisons ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ)) : ℝ) ≤
          ((lsaMoves ω.toGraph n : ℝ) + (n : ℝ)) * (k : ℝ) := fun ω ↦ by
      have h1 := auctionDiscarded_le_card ω.toGraph (fun _ ↦ c₀) hε (ε * (n : ℝ))
      rw [auctionDiscarded_const_weight_eq_lsaDiscarded ω.toGraph c₀ hε n, Fintype.card_fin] at h1
      rw [hcmp_eq ω]; push_cast
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl ((Nat.cast_le.mpr h1).trans hm_le_n))
        (Nat.cast_nonneg k)
    have hmono :=
      integral_mono (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ)) hpt
    rw [integral_mul_const, integral_add (Integrable.of_finite (μ := μ))
      (integrable_const (μ := μ) _), integral_const] at hmono
    simp [μ] at hmono
    exact (hmono.trans (mul_le_mul_of_nonneg_right
      (add_le_add hexp_lsa le_rfl) (Nat.cast_nonneg k))).trans_eq (by ring)

/-- **`Theorem 1(1)` (`Filter.Tendsto` form)**: under the hypotheses of
`theorem_one_sparse_const_weight`, the success probability under `kLeftRegularMeasure` converges
to `1` as `n → ∞`, alongside linear expected moves and comparisons. -/
theorem theorem_one_sparse_const_weight_tendsto
    {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_lt : α < cuckooThreshold k)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ))
    (c₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      Filter.Tendsto
        (fun n : ℕ ↦ if hkn : k ≤ n then
          (kLeftRegularMeasure (m n) n k hkn).real
            {ω | ω.toGraph.HasLeftPerfectMatching ∧
              auctionDiscarded ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ)) = 0 ∧
              (∀ u : Fin (m n), Sum.inl u ∈
                (auctionMatching ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ))).verts) ∧
              (auctionMoves ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ)) : ℝ) ≤ C * (n : ℝ) ∧
              (auctionComparisons ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ)) : ℝ) ≤
                C * (k : ℝ) * (n : ℝ)}
          else 0)
        Filter.atTop (nhds 1) ∧
      (∀ᶠ n in Filter.atTop, ∀ (hkn : k ≤ n),
        (∫ ω, (auctionMoves ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ)) : ℝ)
          ∂kLeftRegularMeasure (m n) n k hkn) ≤ C * (n : ℝ) ∧
        (∫ ω, (auctionComparisons ω.toGraph (fun _ ↦ c₀) ε (ε * (n : ℝ)) : ℝ)
          ∂kLeftRegularMeasure (m n) n k hkn) ≤ C * (k : ℝ) * (n : ℝ)) := by
  obtain ⟨C, hC, δ, hδ, hbound⟩ :=
    theorem_one_sparse_const_weight hk hα_nonneg hα_lt hm c₀ hε
  have hlow : Filter.Tendsto (fun n : ℕ ↦ 1 - (n : ℝ) ^ (-δ)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop)
  refine ⟨C, hC, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_,
    hbound.mono fun n hn hkn ↦ (hn hkn).2⟩
  · filter_upwards [Filter.eventually_ge_atTop k, hbound] with n hkn hn
    split_ifs with h_if; exacts [(hn hkn).1, absurd hkn h_if]
  · filter_upwards [Filter.eventually_ge_atTop k] with n hkn
    split_ifs with h_if
    · rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    · exact absurd hkn h_if

end SparseRandomConstWeight

section CounterexampleAndNonVacuity

private def completeBipGraph (m n : ℕ) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ => True | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

private instance instDecidableRelCompleteBipGraph (m n : ℕ) :
    DecidableRel (completeBipGraph m n).Adj
  | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ => isTrue trivial
  | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => isFalse not_false

private lemma completeBipGraph_isBipartiteWith (m n : ℕ) :
    (completeBipGraph m n).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨v, h⟩; cases h
  mem_of_adj := by
    rintro (u | v) (u' | v') hadj
    exacts [False.elim hadj, Or.inl ⟨⟨u, rfl⟩, ⟨v', rfl⟩⟩,
      Or.inr ⟨⟨v, rfl⟩, ⟨u', rfl⟩⟩, False.elim hadj]

private lemma completeBipGraph_connected {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (completeBipGraph m n).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl ⟨0, hm⟩, fun x ↦ ?_⟩
  rcases x with u | v
  · exact (Adj.reachable (show (completeBipGraph m n).Adj (Sum.inl ⟨0, hm⟩) (Sum.inr ⟨0, hn⟩)
      from trivial)).trans (Adj.reachable (show (completeBipGraph m n).Adj (Sum.inl u)
      (Sum.inr ⟨0, hn⟩) from trivial).symm)
  · exact Adj.reachable trivial

private lemma completeBipGraph_leftNeighbors (m n : ℕ) (u : Fin m) :
    leftNeighbors (completeBipGraph m n) u = Finset.univ := by
  ext v; rw [mem_leftNeighbors]; exact ⟨fun _ ↦ Finset.mem_univ v, fun _ ↦ trivial⟩

private def mkBipSym2Weight {m n : ℕ} (f : Fin m → Fin n → ℝ) : Sym2 (Fin m ⊕ Fin n) → ℝ :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inl u, Sum.inr v | Sum.inr v, Sum.inl u => f u v | _, _ => 0,
    fun x y ↦ by cases x <;> cases y <;> rfl⟩

private lemma chooseBest_eq_of_lt_others {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (label : V → ℝ) (u : U)
    (hN : (leftNeighbors G u).Nonempty) (v₀ : V) (hv₀ : v₀ ∈ leftNeighbors G u)
    (hlt : ∀ v ∈ leftNeighbors G u, v ≠ v₀ →
      label v₀ + w s(Sum.inl u, Sum.inr v₀) < label v + w s(Sum.inl u, Sum.inr v)) :
    chooseBest G w label u hN = v₀ := by
  by_contra hne
  linarith [hlt _ (chooseBest_mem G w label u hN) hne, chooseBest_le G w label u hN hv₀]

/-- **Omitted `+ ε` counterexample (`approach.tex`, Section 1.2 `Theorem 1` and Eq. `p. 6`)**:
On `K_{2, 2}` (`Fin 2 ⊕ Fin 2`) with constant weight `w ≡ 0` and `ε = 1`, `wMax - wMin = 0` so
any bound omitting `+ ε` evaluates to `0`, whereas for both `B = paperThreshold G w 1` and
`B = 2`, the Auction algorithm performs `2` moves and `4` neighbor comparisons. -/
theorem runtime_omitted_eps_counterexample :
    ∃ (G : SimpleGraph (Fin 2 ⊕ Fin 2)) (_ : DecidableRel G.Adj)
      (w : Sym2 (Fin 2 ⊕ Fin 2) → ℝ),
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      G.Connected ∧ G.HasLeftPerfectMatching ∧ wMax G w - wMin G w = 0 ∧
      (let B_paper := paperThreshold G w 1
      2 ≤ auctionMoves G w 1 B_paper ∧ 4 ≤ auctionComparisons G w 1 B_paper ∧
      (∀ C : ℝ,
        C * (Fintype.card (Fin 2) : ℝ) ^ 2 * (wMax G w - wMin G w) / 1 <
          (auctionMoves G w 1 B_paper : ℝ) ∧
        C * (Fintype.card (Fin 2) : ℝ) ^ 2 * (wMax G w - wMin G w) / 1 <
          (auctionComparisons G w 1 B_paper : ℝ))) ∧
      (2 ≤ auctionMoves G w 1 2 ∧ 4 ≤ auctionComparisons G w 1 2 ∧
      (∀ C : ℝ,
        C * (Fintype.card (Fin 2) : ℝ) ^ 2 * (wMax G w - wMin G w) / 1 <
          (auctionMoves G w 1 2 : ℝ) ∧
        C * (Fintype.card (Fin 2) : ℝ) ^ 2 * (wMax G w - wMin G w) / 1 <
          (auctionComparisons G w 1 2 : ℝ))) := by
  classical
  let G := completeBipGraph 2 2
  let w : Sym2 (Fin 2 ⊕ Fin 2) → ℝ := fun _ ↦ 0
  have hbip := completeBipGraph_isBipartiteWith 2 2
  have hconn := completeBipGraph_connected (m := 2) (n := 2) (by decide) (by decide)
  have hlpm : G.HasLeftPerfectMatching := (hasLeftPerfectMatching_iff_exists_injective G hbip).mpr
    ⟨id, Function.injective_id, fun _ ↦ trivial⟩
  have hw0 : wMax G w - wMin G w = 0 := by rw [wMax_eq_wMin_of_const G 0, sub_self]
  have hbounds : ∀ B : ℝ, 0 ≤ B →
      2 ≤ auctionMoves G w 1 B ∧ 4 ≤ auctionComparisons G w 1 B ∧
      (∀ C : ℝ,
        C * (Fintype.card (Fin 2) : ℝ) ^ 2 * (wMax G w - wMin G w) / 1 <
          (auctionMoves G w 1 B : ℝ) ∧
        C * (Fintype.card (Fin 2) : ℝ) ^ 2 * (wMax G w - wMin G w) / 1 <
          (auctionComparisons G w 1 B : ℝ)) := fun B hB ↦ by
    set s₀ := AuctionState.init (Fin 2) (Fin 2)
    obtain ⟨u₀, u₁, hp₀⟩ : ∃ u₀ u₁ : Fin 2, s₀.pending = [u₀, u₁] := by
      have hlen : s₀.pending.length = 2 := by simp [s₀, Finset.length_toList]
      rcases h : s₀.pending with _ | ⟨u₀, _ | ⟨u₁, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [h, List.length_cons, List.length_nil] at hlen <;> try omega
      exact ⟨u₀, u₁, rfl⟩
    have hN : ∀ u : Fin 2, (leftNeighbors G u).Nonempty := fun u ↦
      ⟨0, by rw [completeBipGraph_leftNeighbors]; exact Finset.mem_univ 0⟩
    let v₀ := chooseBest G w s₀.label u₀ (hN u₀); let v₁ : Fin 2 := v₀ + 1
    have hv₁_ne : v₁ ≠ v₀ := fun h ↦ by
      have hv := congrArg Fin.val h; simp [v₁, Fin.val_add] at hv; omega
    set s₁ := auctionStep G w 1 B s₀
    have hstep1 := auctionStep_cons_of_le G w 1 B hp₀ (hN u₀) (by simp [s₀, hB])
    have hs₁ : s₁.pending = [u₁] ∧ s₁.partner v₁ = none ∧ s₁.moves = 1 ∧
        s₁.discarded = 0 ∧ s₁.label v₁ = 0 := by
      dsimp only [s₁]; rw [hstep1]
      simp [v₀, Function.update_of_ne hv₁_ne, s₀, AuctionState.init_partner]
    have hs₁_lab0 : 1 ≤ s₁.label v₀ := by
      dsimp only [s₁]; rw [hstep1]; dsimp only; rw [Function.update_self]
      simpa [s₀, v₀] using label_add_eps_le_updateLabel G w 1 s₀.label u₀ (hN u₀)
    have hv_pick1 : chooseBest G w s₁.label u₁ (hN u₁) = v₁ := by
      refine chooseBest_eq_of_lt_others G w s₁.label u₁ (hN u₁) v₁
        (by rw [completeBipGraph_leftNeighbors]; exact Finset.mem_univ v₁) fun v _ hne ↦ ?_
      have hv_eq : v = v₀ := Fin.ext (by
        have := v.isLt; have := v₀.isLt; have h1 : v.val ≠ v₁.val := fun he ↦ hne (Fin.ext he)
        simp [v₁, Fin.val_add] at h1; omega)
      rw [hv_eq, hs₁.2.2.2.2]; simp [w]; linarith
    set s₂ := auctionStep G w 1 B s₁
    have hs₂_eq : s₂.pending = [] ∧ s₂.moves = 2 ∧ s₂.discarded = 0 := by
      dsimp only [s₂]
      rw [auctionStep_cons_of_le G w 1 B hs₁.1 (hN u₁) (by rw [hv_pick1, hs₁.2.2.2.2]; exact hB),
        hv_pick1, hs₁.2.1, hs₁.2.2.1, hs₁.2.2.2.1]
      exact ⟨rfl, rfl, rfl⟩
    have hrun : auctionRun G w 1 B = s₂ := auctionRun_eq_of_pending_nil G w one_pos B 2 hs₂_eq.1
    have hmov : auctionMoves G w 1 B = 2 := by rw [auctionMoves_def, hrun, hs₂_eq.2.1]
    have hdisc : auctionDiscarded G w 1 B = 0 := by rw [auctionDiscarded_def, hrun, hs₂_eq.2.2]
    have hcmp : auctionComparisons G w 1 B = 4 := by
      rw [auctionComparisons_eq_of_degree_eq G w 1 B 2 (fun u ↦ by
        rw [completeBipGraph_leftNeighbors, Finset.card_univ, Fintype.card_fin]), hmov, hdisc]
    refine ⟨by omega, by omega, fun C ↦ ?_⟩; rw [hw0, hmov, hcmp]; norm_num
  exact ⟨G, instDecidableRelCompleteBipGraph 2 2, w, hbip, hconn, hlpm, hw0,
    hbounds (paperThreshold G w 1) (by rw [paperThreshold_def, hw0]; norm_num),
    hbounds 2 (by norm_num)⟩

/-- **Weighted complete bipartite non-vacuity (`K_{3, 3}`, `ε = 1 / 2`)**: an explicit connected
bipartite graph on `Fin 3 ⊕ Fin 3` with non-constant edge weights (`wMin < wMax`) where the
Auction algorithm under `paperThreshold` discards zero vertices, outputs a
minimum-weight-within-`3 * (1/2)` perfect matching, and executes at most
`2 * 9 * (wMax - wMin + 1/2) / (1/2)` comparisons. -/
theorem weighted_bipartite_nonvacuity :
    ∃ (G : SimpleGraph (Fin 3 ⊕ Fin 3)) (_ : DecidableRel G.Adj)
      (w : Sym2 (Fin 3 ⊕ Fin 3) → ℝ),
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ G.Connected ∧
      wMin G w < wMax G w ∧
      let B := paperThreshold G w (1 / 2)
      auctionDiscarded G w (1 / 2) B = 0 ∧
      (auctionMatching G w (1 / 2) B).IsPerfectMatching ∧
      (∃ M_opt : G.Subgraph, M_opt.IsPerfectMatching ∧
        (∀ M' : G.Subgraph, M'.IsPerfectMatching →
          bipartiteSubgraphWeight w M_opt ≤ bipartiteSubgraphWeight w M') ∧
        bipartiteSubgraphWeight w (auctionMatching G w (1 / 2) B) ≤
          bipartiteSubgraphWeight w M_opt + 3 * (1 / 2)) ∧
      (auctionComparisons G w (1 / 2) B : ℝ) ≤
        2 * 9 * (wMax G w - wMin G w + 1 / 2) / (1 / 2) := by
  classical
  let G := completeBipGraph 3 3; let f : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = v then 0 else 1
  let w := mkBipSym2Weight f; have hbip := completeBipGraph_isBipartiteWith 3 3
  have hconn := completeBipGraph_connected (m := 3) (n := 3) (by decide) (by decide)
  have hcomp : ∀ u v : Fin 3, G.Adj (Sum.inl u) (Sum.inr v) := fun _ _ ↦ trivial
  have hw_nonneg : ∀ u v : Fin 3, 0 ≤ w s(Sum.inl u, Sum.inr v) := fun u v ↦ by
    change 0 ≤ f u v; dsimp only [f]; split_ifs <;> norm_num
  have hwMin_le : wMin G w ≤ 0 :=
    (wMin_le_weight G w (hcomp 0 0)).trans_eq (by change f 0 0 = 0; simp [f])
  have hwMax_ge : 1 ≤ wMax G w :=
    (le_of_eq (by change (1 : ℝ) = f 0 1; simp [f])).trans (weight_le_wMax G w (hcomp 0 1))
  rcases theorem_one_complete_paperThreshold G w (by norm_num : (0 : ℝ) < 1 / 2)
      hbip hcomp le_rfl with ⟨hdisc, ⟨hmatch, hcov⟩, hopt, _, hcmp⟩
  have hpm : (auctionMatching G w (1 / 2) (paperThreshold G w (1 / 2))).IsPerfectMatching := by
    refine ⟨hmatch, ?_⟩
    let φ : Fin 3 → Fin 3 := fun u ↦
      ((mem_auctionMatching_verts_inl G w (1 / 2) _ u).mp (hcov u)).choose
    have hφ : ∀ u : Fin 3,
        (auctionRun G w (1 / 2) (paperThreshold G w (1 / 2))).partner (φ u) = some u :=
      fun u ↦ ((mem_auctionMatching_verts_inl G w (1 / 2) _ u).mp (hcov u)).choose_spec
    have hbij := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨fun u₁ u₂ heq ↦ by
      have h1 := hφ u₁; rw [heq, hφ u₂, Option.some.injEq] at h1; exact h1.symm, rfl⟩
    rintro (u | v)
    · exact hcov u
    · obtain ⟨u, rfl⟩ := hbij.2 v; rw [mem_auctionMatching_verts_inr, hφ u]; simp
  let M_opt : G.Subgraph :=
    { verts := Set.univ
      Adj := fun x y ↦ (∃ u : Fin 3, x = Sum.inl u ∧ y = Sum.inr u) ∨
        (∃ u : Fin 3, y = Sum.inl u ∧ x = Sum.inr u)
      adj_sub := by
        rintro x y (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩); exacts [hcomp u u, (hcomp u u).symm]
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ h ↦ h.symm⟩ }
  have hMopt_pm : M_opt.IsPerfectMatching := by
    refine ⟨?_, fun _ ↦ Set.mem_univ _⟩
    rintro (u | v) _
    · refine ⟨Sum.inr u, Or.inl ⟨u, rfl, rfl⟩, ?_⟩
      rintro y (⟨u', hu', rfl⟩ | ⟨_, _, hy⟩)
      exacts [congrArg Sum.inr (Sum.inl.inj hu').symm, (by cases hy)]
    · refine ⟨Sum.inl v, Or.inr ⟨v, rfl, rfl⟩, ?_⟩
      rintro y (⟨_, hy, _⟩ | ⟨u', rfl, hv⟩)
      exacts [(by cases hy), congrArg Sum.inl (Sum.inr.inj hv).symm]
  have hMopt_wt : bipartiteSubgraphWeight w M_opt = 0 := by
    rw [bipartiteSubgraphWeight_eq_sum_selector w hMopt_pm.1 id (fun u ↦ Or.inl ⟨u, rfl, rfl⟩)]
    change ∑ u : Fin 3, f u u = 0; simp [f]
  have hM_nonneg (M' : G.Subgraph) : 0 ≤ bipartiteSubgraphWeight w M' := by
    rw [bipartiteSubgraphWeight_def]
    exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
      split_ifs <;> [exact hw_nonneg u v; exact le_rfl]
  have hopt_bound := hopt M_opt ⟨hMopt_pm.1, fun u ↦ hMopt_pm.2 (Sum.inl u)⟩
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hopt_bound hcmp
  exact ⟨G, instDecidableRelCompleteBipGraph 3 3, w, hbip, hconn, by linarith, hdisc, hpm,
    ⟨M_opt, hMopt_pm, fun M' _ ↦ hMopt_wt ▸ hM_nonneg M', hopt_bound⟩,
    by simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using hcmp⟩

end CounterexampleAndNonVacuity

end Papers.arxiv_2101_07155
