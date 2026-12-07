module

public import Papers.arxiv_2101_07155.Algorithm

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
# Alternating-Path Label Bounds, Zero-Discard Completeness, and $\varepsilon$-Optimality

Formalizes the alternating-path label analysis, global label upper bounds, zero-discard
completeness under left-perfect matchings, and $\varepsilon$-optimality of the sequential
(Gauss-Seidel) Auction algorithm of Khosla and Anand (`arXiv:2101.07155v1`, Sections 2.3.1
and 2.4), developed under standard Lean axioms.

## Main declarations

- **Alternating paths and repaired `Lemma 1`**:
  `IsAlternatingRightPath`, `IsAlternatingRightPath.ne_step`, `lemma_one`, `lemma_one_iterate`.
- **Repaired `Corollary 1`, global label bounds, and zero-discard completeness**:
  `corollary_one_alternating`, `label_le_of_leftPerfect`, `chooseBest_label_le_of_leftPerfect`,
  `auctionDiscarded_eq_zero_of_exists_injective`,
  `auctionDiscarded_eq_zero_of_hasLeftPerfectMatching`.
- **Bipartite matching weight and `Lemma 2` ($\varepsilon$-optimality)**:
  `bipartiteSubgraphWeight`, `bipartiteSubgraphWeight_def`,
  `bipartiteSubgraphWeight_eq_sum_selector`, `lemma_two_of_discarded_eq_zero`, `lemma_two`,
  `lemma_two_perfect`.

## Source correspondence

Corresponds to `approach.tex`, Sections 2.3.1 and 2.4:
- `Lemma 1` (repaired for all even lengths $t = 2k \ge 2$ and terminal vertex
  $v_{t/2 + 1}$): `IsAlternatingRightPath`, `lemma_one`, `lemma_one_iterate`.
- `Corollary 1` (repaired alternating-path bound) and label-threshold completeness:
  `corollary_one_alternating`, `label_le_of_leftPerfect`, `chooseBest_label_le_of_leftPerfect`,
  `auctionDiscarded_eq_zero_of_exists_injective`,
  `auctionDiscarded_eq_zero_of_hasLeftPerfectMatching`.
- `Lemma 2` ($\varepsilon$-optimality for left-perfect and perfect matchings):
  `bipartiteSubgraphWeight`, `bipartiteSubgraphWeight_eq_sum_selector`,
  `lemma_two_of_discarded_eq_zero`, `lemma_two`, `lemma_two_perfect`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and
`Papers/arxiv_2101_07155/ErrataCounterexamples.lean` for the printed terminal-vertex index and
path-length range in `Lemma 1` and the label-threshold factor in `Procedure 2`
(`MatchVertex`).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2101_07155

section AlternatingPaths

/-- An alternating right-to-right path
`v_0, u_0, v_1, u_1, ..., u_{k-1}, v_k` of even length `2k` with respect to `partner`:
each `(u_i, v_i)` is an edge of `G` not currently assigned to `v_i`, and each `(u_i, v_{i+1})`
is currently assigned in `partner`. -/
@[ext]
structure IsAlternatingRightPath {U V : Type*} (G : SimpleGraph (U ⊕ V))
    (partner : V → Option U) (k : ℕ) (vs : Fin (k + 1) → V) (us : Fin k → U) : Prop where
  /-- Each forward step `(u_i, v_i)` is an edge of `G`. -/
  unmatched_adj : ∀ i : Fin k, G.Adj (Sum.inl (us i)) (Sum.inr (vs i.castSucc))
  /-- Each forward edge `(u_i, v_i)` is not currently assigned to `v_i`. -/
  unmatched_ne : ∀ i : Fin k, partner (vs i.castSucc) ≠ some (us i)
  /-- Each backward step `(u_i, v_{i+1})` is currently assigned in `partner`. -/
  matched_partner : ∀ i : Fin k, partner (vs i.succ) = some (us i)

/-- Consecutive right vertices along an alternating right-to-right path are distinct. -/
theorem IsAlternatingRightPath.ne_step {U V : Type*} {G : SimpleGraph (U ⊕ V)}
    {partner : V → Option U} {k : ℕ} {vs : Fin (k + 1) → V} {us : Fin k → U}
    (hpath : IsAlternatingRightPath G partner k vs us) (i : Fin k) :
    vs i.castSucc ≠ vs i.succ := by
  intro heq
  apply hpath.unmatched_ne i
  rw [heq, hpath.matched_partner i]

private lemma alternating_step_label_le {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {G : SimpleGraph (U ⊕ V)} [DecidableRel G.Adj]
    {w : Sym2 (U ⊕ V) → ℝ} {ε B : ℝ} {s : AuctionState U V}
    (hinv : AuctionInv G w ε B s) {k : ℕ} {vs : Fin (k + 1) → V} {us : Fin k → U}
    (hpath : IsAlternatingRightPath G s.partner k vs us) (i : Fin k) :
    s.label (vs i.succ) ≤ s.label (vs i.castSucc) +
      w s(Sum.inl (us i), Sum.inr (vs i.castSucc)) -
      w s(Sum.inl (us i), Sum.inr (vs i.succ)) + ε := by
  have hmem : vs i.castSucc ∈ (leftNeighbors G (us i)).erase (vs i.succ) :=
    Finset.mem_erase.mpr ⟨hpath.ne_step i,
      (mem_leftNeighbors G (us i) (vs i.castSucc)).mpr (hpath.unmatched_adj i)⟩
  exact hinv.matched_label_le (vs i.succ) (us i) (hpath.matched_partner i) (vs i.castSucc) hmem

/-- Repaired `Lemma 1`: along any alternating right-to-right path
`(v_0, u_0, v_1, ..., u_{k-1}, v_k)` of even length `2k ≥ 2` (`k ≥ 1`) in a state `s` satisfying
`AuctionInv G w ε B s`, the terminal label `s.label (vs (Fin.last k))` is bounded by
`s.label (vs 0) + ∑_i w(u_i, v_i) - ∑_i w(u_i, v_{i+1}) + k * ε`. -/
theorem lemma_one {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {G : SimpleGraph (U ⊕ V)} [DecidableRel G.Adj] {w : Sym2 (U ⊕ V) → ℝ} {ε B : ℝ}
    {s : AuctionState U V} (hinv : AuctionInv G w ε B s) {k : ℕ} (hk : 1 ≤ k)
    {vs : Fin (k + 1) → V} {us : Fin k → U}
    (hpath : IsAlternatingRightPath G s.partner k vs us) :
    s.label (vs (Fin.last k)) ≤ s.label (vs 0) +
      (∑ i : Fin k, w s(Sum.inl (us i), Sum.inr (vs i.castSucc))) -
      (∑ i : Fin k, w s(Sum.inl (us i), Sum.inr (vs i.succ))) +
      (k : ℝ) * ε := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hstep := alternating_step_label_le hinv hpath 0
    have hlast : Fin.last 1 = (0 : Fin 1).succ := rfl
    have hzero : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    rw [hlast, hzero, Fin.sum_univ_one, Fin.sum_univ_one, Nat.cast_one, one_mul]
    exact hstep
  | succ m hm ih =>
    let vs' : Fin (m + 1) → V := fun j ↦ vs j.castSucc
    let us' : Fin m → U := fun i ↦ us i.castSucc
    have hpath' : IsAlternatingRightPath G s.partner m vs' us' :=
      { unmatched_adj := fun i ↦ hpath.unmatched_adj i.castSucc
        unmatched_ne := fun i ↦ hpath.unmatched_ne i.castSucc
        matched_partner := fun i ↦ hpath.matched_partner i.castSucc }
    have hih := ih hpath'
    have hstep := alternating_step_label_le hinv hpath (Fin.last m)
    have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    change s.label (vs (Fin.last m).castSucc) ≤ s.label (vs 0) +
      (∑ i : Fin m, w s(Sum.inl (us i.castSucc), Sum.inr (vs i.castSucc.castSucc))) -
      (∑ i : Fin m, w s(Sum.inl (us i.castSucc), Sum.inr (vs i.succ.castSucc))) +
      (m : ℝ) * ε at hih
    have hsucc_eq : ∀ i : Fin m, vs i.succ.castSucc = vs i.castSucc.succ := fun _ ↦ rfl
    simp_rw [hsucc_eq] at hih
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ← hlast_eq]
    push_cast
    linarith

/-- Specialization of `lemma_one` to the state reached after `p` iterations of `auctionStep`
from `AuctionState.init U V` when `0 < ε`. -/
theorem lemma_one_iterate {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (B : ℝ) (p : ℕ) {k : ℕ} (hk : 1 ≤ k) {vs : Fin (k + 1) → V} {us : Fin k → U}
    (hpath : IsAlternatingRightPath G
      ((auctionStep G w ε B)^[p] (AuctionState.init U V)).partner k vs us) :
    let sp := (auctionStep G w ε B)^[p] (AuctionState.init U V)
    sp.label (vs (Fin.last k)) ≤ sp.label (vs 0) +
      (∑ i : Fin k, w s(Sum.inl (us i), Sum.inr (vs i.castSucc))) -
      (∑ i : Fin k, w s(Sum.inl (us i), Sum.inr (vs i.succ))) +
      (k : ℝ) * ε := by
  classical
  exact lemma_one (auctionInv_iterate G w hε p (B := B)) hk hpath

end AlternatingPaths

section GlobalLabelBounds

/-- Repaired `Corollary 1` along an alternating right-to-right path: if an alternating path of
even length `2k ≥ 2` (`k ≥ 1`) starts at a free right vertex `s.partner (vs 0) = none`, then
`s.label (vs (Fin.last k)) ≤ k * (wMax G w - wMin G w + ε)`. -/
theorem corollary_one_alternating {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {G : SimpleGraph (U ⊕ V)} [DecidableRel G.Adj] {w : Sym2 (U ⊕ V) → ℝ}
    {ε B : ℝ} {s : AuctionState U V} (hinv : AuctionInv G w ε B s) {k : ℕ} (hk : 1 ≤ k)
    {vs : Fin (k + 1) → V} {us : Fin k → U}
    (hpath : IsAlternatingRightPath G s.partner k vs us)
    (hfree : s.partner (vs 0) = none) :
    s.label (vs (Fin.last k)) ≤ (k : ℝ) * (wMax G w - wMin G w + ε) := by
  have h1 := lemma_one hinv hk hpath
  have h0 : s.label (vs 0) = 0 := hinv.label_eq_zero_of_partner_none (vs 0) hfree
  have hmax : ∑ i : Fin k, w s(Sum.inl (us i), Sum.inr (vs i.castSucc)) ≤
      (k : ℝ) * wMax G w := by
    calc
      ∑ i : Fin k, w s(Sum.inl (us i), Sum.inr (vs i.castSucc)) ≤
          ∑ _i : Fin k, wMax G w :=
        Finset.sum_le_sum fun i _ ↦ weight_le_wMax G w (hpath.unmatched_adj i)
      _ = (k : ℝ) * wMax G w := by simp
  have hmin : (k : ℝ) * wMin G w ≤
      ∑ i : Fin k, w s(Sum.inl (us i), Sum.inr (vs i.succ)) := by
    calc
      (k : ℝ) * wMin G w = ∑ _i : Fin k, wMin G w := by simp
      _ ≤ ∑ i : Fin k, w s(Sum.inl (us i), Sum.inr (vs i.succ)) :=
        Finset.sum_le_sum fun i _ ↦
          wMin_le_weight G w (hinv.partner_adj (vs i.succ) (us i) (hpath.matched_partner i))
  linarith

private def altRightStep {U V : Type*} (s : AuctionState U V) (π : U → V) (v : V) : V :=
  match s.partner v with
  | none => v
  | some u => π u

private def altRightSeq {U V : Type*} (s : AuctionState U V) (π : U → V) (u : U) : ℕ → V
  | 0 => π u
  | j + 1 => altRightStep s π (altRightSeq s π u j)

private lemma altRightSeq_inj {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {G : SimpleGraph (U ⊕ V)} [DecidableRel G.Adj] {w : Sym2 (U ⊕ V) → ℝ}
    {ε B : ℝ} {s : AuctionState U V} (hinv : AuctionInv G w ε B s) (π : U → V)
    (hπ_inj : Function.Injective π) (u : U) (hu : u ∈ s.pending) :
    ∀ i d : ℕ, (∀ m ≤ i + d, s.partner (altRightSeq s π u m) ≠ none) →
      altRightSeq s π u i = altRightSeq s π u (i + d) → d = 0 := by
  intro i
  induction i with
  | zero =>
    intro d hmatched heq
    cases d with
    | zero => rfl
    | succ d' =>
      obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.mp (hmatched d' (by omega))
      have hstep : altRightSeq s π u (d' + 1) = π u' := by rw [altRightSeq, altRightStep, hu']
      rw [zero_add, hstep] at heq
      have hu_eq : u = u' := hπ_inj heq
      rw [← hu_eq] at hu'
      exact absurd hu (hinv.disjoint_pending _ u hu')
  | succ i ih =>
    intro d hmatched heq
    cases d with
    | zero => rfl
    | succ d' =>
      obtain ⟨u₁, hu₁⟩ := Option.ne_none_iff_exists'.mp (hmatched i (by omega))
      obtain ⟨u₂, hu₂⟩ := Option.ne_none_iff_exists'.mp (hmatched (i + d' + 1) (by omega))
      have hs₁ : altRightSeq s π u (i + 1) = π u₁ := by rw [altRightSeq, altRightStep, hu₁]
      have hidx : i + 1 + (d' + 1) = (i + d' + 1) + 1 := by omega
      have hs₂ : altRightSeq s π u (i + 1 + (d' + 1)) = π u₂ := by
        rw [hidx, altRightSeq, altRightStep, hu₂]
      rw [hs₁, hs₂] at heq
      have hu_eq : u₁ = u₂ := hπ_inj heq
      rw [← hu_eq] at hu₂
      have hv_eq : altRightSeq s π u i = altRightSeq s π u (i + (d' + 1)) :=
        hinv.partner_inj _ _ u₁ hu₁ hu₂
      have hd_zero := ih (d' + 1) (fun m hm ↦ hmatched m (by omega)) hv_eq
      omega

/-- Global label bound on `π u` for any pending vertex `u ∈ s.pending` in the presence of an
injective left-to-right matching `π : U → V` when `0 < ε`. -/
theorem label_le_of_leftPerfect {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {G : SimpleGraph (U ⊕ V)} [DecidableRel G.Adj] {w : Sym2 (U ⊕ V) → ℝ}
    {ε B : ℝ} (hε : 0 < ε) {s : AuctionState U V} (hinv : AuctionInv G w ε B s)
    (π : U → V) (hπ_inj : Function.Injective π)
    (hπ_adj : ∀ u : U, G.Adj (Sum.inl u) (Sum.inr (π u)))
    {u : U} (hu : u ∈ s.pending) :
    s.label (π u) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (wMax G w - wMin G w + ε) := by
  classical
  let M_V := matchedRightSet s
  have hMV_card : M_V.card ≤ Fintype.card V - 1 := by
    let f : V → U := fun v ↦ match s.partner v with | some u' => u' | none => u
    have hle : M_V.card ≤ (Finset.univ.erase u).card := by
      refine Finset.card_le_card_of_injOn f (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
      · have hv' : s.partner v ≠ none := (mem_matchedRightSet s v).mp (Finset.mem_coe.mp hv)
        obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.mp hv'
        refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
        have hfu : f v = u := h
        dsimp only [f] at hfu; rw [hu'] at hfu; dsimp only at hfu
        rw [hfu] at hu'
        exact hinv.disjoint_pending v u hu' hu
      · have hv₁' : s.partner v₁ ≠ none := (mem_matchedRightSet s v₁).mp (Finset.mem_coe.mp hv₁)
        have hv₂' : s.partner v₂ ≠ none := (mem_matchedRightSet s v₂).mp (Finset.mem_coe.mp hv₂)
        obtain ⟨u₁, hu₁⟩ := Option.ne_none_iff_exists'.mp hv₁'
        obtain ⟨u₂, hu₂⟩ := Option.ne_none_iff_exists'.mp hv₂'
        dsimp only [f] at heq; rw [hu₁, hu₂] at heq; dsimp only at heq
        rw [← heq] at hu₂
        exact hinv.partner_inj v₁ v₂ u₁ hu₁ hu₂
    have hcard_UV : Fintype.card U ≤ Fintype.card V := Fintype.card_le_of_injective π hπ_inj
    have hcard_U : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr ⟨u⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hle
    omega
  have hex_free : ∃ r ≤ M_V.card, s.partner (altRightSeq s π u r) = none := by
    by_contra! hall
    have hinj : Set.InjOn (altRightSeq s π u) (Finset.range (M_V.card + 1) : Set ℕ) := by
      intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      rcases le_or_gt a b with hab | hba
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        have hd := altRightSeq_inj hinv π hπ_inj u hu a d (fun m hm ↦ hall m (by omega)) heq
        omega
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba.le
        have hd := altRightSeq_inj hinv π hπ_inj u hu b d
          (fun m hm ↦ hall m (by omega)) heq.symm
        omega
    have hsub : (Finset.range (M_V.card + 1)).image (altRightSeq s π u) ⊆ M_V := by
      intro v hv
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_range] at hm
      exact (mem_matchedRightSet s _).mpr (hall m (by omega))
    have hcard_img := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard_img
    omega
  let r := Nat.find hex_free
  have hr_spec : r ≤ M_V.card ∧ s.partner (altRightSeq s π u r) = none := Nat.find_spec hex_free
  have hr_min : ∀ j < r, s.partner (altRightSeq s π u j) ≠ none := by
    intro j hj
    have hnot := Nat.find_min hex_free hj
    push Not at hnot
    exact hnot (hj.le.trans hr_spec.1)
  have hw_nonneg : 0 ≤ wMax G w - wMin G w + ε := by linarith [wMin_le_wMax G w]
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hnone : s.partner (π u) = none := by
      have h0 := hr_spec.2
      rw [hr0, altRightSeq] at h0
      exact h0
    rw [hinv.label_eq_zero_of_partner_none (π u) hnone]
    exact mul_nonneg (Nat.cast_nonneg _) hw_nonneg
  · have hex_u : ∀ i : Fin r, ∃ u_i : U, s.partner (altRightSeq s π u (r - 1 - i.1)) = some u_i :=
      fun i ↦ Option.ne_none_iff_exists'.mp (hr_min (r - 1 - i.1) (by omega))
    let us : Fin r → U := fun i ↦ (hex_u i).choose
    have hus_spec : ∀ i : Fin r, s.partner (altRightSeq s π u (r - 1 - i.1)) = some (us i) :=
      fun i ↦ (hex_u i).choose_spec
    let vs : Fin (r + 1) → V := fun j ↦ altRightSeq s π u (r - j.1)
    have hvs_cast : ∀ i : Fin r, vs i.castSucc = π (us i) := by
      intro i
      have hidx : r - i.1 = (r - 1 - i.1) + 1 := by omega
      change altRightSeq s π u (r - i.1) = π (us i)
      rw [hidx, altRightSeq, altRightStep, hus_spec i]
    have hvs_succ : ∀ i : Fin r, vs i.succ = altRightSeq s π u (r - 1 - i.1) := by
      intro i
      have hidx : r - (i.1 + 1) = r - 1 - i.1 := by omega
      change altRightSeq s π u (r - (i.1 + 1)) = altRightSeq s π u (r - 1 - i.1)
      rw [hidx]
    have hpath : IsAlternatingRightPath G s.partner r vs us :=
      { unmatched_adj := fun i ↦ by rw [hvs_cast i]; exact hπ_adj (us i)
        unmatched_ne := fun i heq ↦ by
          have hv_eq : vs i.castSucc = vs i.succ :=
            hinv.partner_inj _ _ (us i) heq (by rw [hvs_succ i]; exact hus_spec i)
          rw [hvs_cast i, hvs_succ i] at hv_eq
          have hidx : r - i.1 = (r - 1 - i.1) + 1 := by omega
          have hstep : altRightSeq s π u (r - i.1) = altRightSeq s π u (r - 1 - i.1) := by
            rw [hidx, altRightSeq, altRightStep, hus_spec i]
            exact hv_eq
          by_cases hir : i.1 = 0
          · have hr_eq : r - i.1 = r := by omega
            rw [hr_eq] at hstep
            have hnone := hr_spec.2
            rw [hstep, hus_spec i] at hnone
            cases hnone
          · have hd := altRightSeq_inj hinv π hπ_inj u hu (r - 1 - i.1) 1
              (fun m hm ↦ hr_min m (by omega)) (by
                have hadd : (r - 1 - i.1) + 1 = r - i.1 := by omega
                rw [hadd]
                exact hstep.symm)
            omega
        matched_partner := fun i ↦ by rw [hvs_succ i]; exact hus_spec i }
    have hfree : s.partner (vs 0) = none := by
      change s.partner (altRightSeq s π u (r - 0)) = none
      rw [Nat.sub_zero]
      exact hr_spec.2
    have hcor := corollary_one_alternating hinv hr_pos hpath hfree
    have hlast : vs (Fin.last r) = π u := by
      change altRightSeq s π u (r - r) = π u
      rw [Nat.sub_self, altRightSeq]
    rw [hlast] at hcor
    have hr_le : (r : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hr_spec.1.trans hMV_card)
    exact hcor.trans (mul_le_mul_of_nonneg_right hr_le hw_nonneg)

/-- Upper bound on the label of the chosen neighbor `chooseBest G w s.label u hN` for a pending
vertex `u ∈ s.pending` in the presence of an injective left-to-right matching `π : U → V` when
`0 < ε`. -/
theorem chooseBest_label_le_of_leftPerfect {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {G : SimpleGraph (U ⊕ V)} [DecidableRel G.Adj] {w : Sym2 (U ⊕ V) → ℝ}
    {ε B : ℝ} (hε : 0 < ε) {s : AuctionState U V} (hinv : AuctionInv G w ε B s)
    (π : U → V) (hπ_inj : Function.Injective π)
    (hπ_adj : ∀ u : U, G.Adj (Sum.inl u) (Sum.inr (π u)))
    {u : U} (hu : u ∈ s.pending) (hN : (leftNeighbors G u).Nonempty) :
    s.label (chooseBest G w s.label u hN) ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) * (wMax G w - wMin G w + ε) + (wMax G w - wMin G w) ∧
    s.label (chooseBest G w s.label u hN) ≤
      (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) := by
  set v := chooseBest G w s.label u hN
  have hv_adj : G.Adj (Sum.inl u) (Sum.inr v) :=
    (mem_leftNeighbors G u v).mp (chooseBest_mem G w s.label u hN)
  have hchoice := chooseBest_le G w s.label u hN ((mem_leftNeighbors G u (π u)).mpr (hπ_adj u))
  have hw_min : wMin G w ≤ w s(Sum.inl u, Sum.inr v) := wMin_le_weight G w hv_adj
  have hw_max : w s(Sum.inl u, Sum.inr (π u)) ≤ wMax G w := weight_le_wMax G w (hπ_adj u)
  have hpi_le := label_le_of_leftPerfect hε hinv π hπ_inj hπ_adj hu
  have h1 : s.label v ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) * (wMax G w - wMin G w + ε) + (wMax G w - wMin G w) := by
    linarith
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨π u⟩
  have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) + 1 = (Fintype.card V : ℝ) := by
    rw [Nat.cast_sub hV_pos, Nat.cast_one]
    ring
  have h2 : s.label v ≤ (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) := by
    calc
      s.label v ≤
          ((Fintype.card V - 1 : ℕ) : ℝ) * (wMax G w - wMin G w + ε) + (wMax G w - wMin G w) := h1
      _ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (wMax G w - wMin G w + ε) +
          (wMax G w - wMin G w + ε) := by linarith
      _ = (((Fintype.card V - 1 : ℕ) : ℝ) + 1) * (wMax G w - wMin G w + ε) := by ring
      _ = (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) := by rw [hcast]
  exact ⟨h1, h2⟩

/-- Zero-discard completeness under an explicit injective left-to-right matching `π : U → V`:
whenever `0 < ε` and `(Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) ≤ B`, the Auction
algorithm discards zero vertices and covers every left vertex `u : U`. -/
theorem auctionDiscarded_eq_zero_of_exists_injective {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ)
    (hmatch : ∃ π : U → V, Function.Injective π ∧ ∀ u : U, G.Adj (Sum.inl u) (Sum.inr (π u)))
    (hB : (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) ≤ B) :
    auctionDiscarded G w ε B = 0 ∧ ∀ u : U, Sum.inl u ∈ (auctionMatching G w ε B).verts := by
  classical
  obtain ⟨π, hπ_inj, hπ_adj⟩ := hmatch
  have hP : ∀ k : ℕ,
      AuctionInv G w ε B ((auctionStep G w ε B)^[k] (AuctionState.init U V)) ∧
      ((auctionStep G w ε B)^[k] (AuctionState.init U V)).discarded = 0 := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      exact ⟨auctionInv_init G w hε B, AuctionState.init_discarded U V⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set s := (auctionStep G w ε B)^[k] (AuctionState.init U V)
      obtain ⟨hinv, hdisc⟩ := ih
      cases hpend : s.pending with
      | nil =>
        rw [auctionStep_of_pending_eq_nil G w ε B hpend]
        exact ⟨hinv, hdisc⟩
      | cons u rest =>
        by_cases hN : (leftNeighbors G u).Nonempty
        · by_cases hv_le : s.label (chooseBest G w s.label u hN) ≤ B
          · refine ⟨auctionInv_step G w hε s hinv, ?_⟩
            rw [auctionStep_cons_of_le G w ε B hpend hN hv_le]
            exact hdisc
          · have hle :=
              (chooseBest_label_le_of_leftPerfect hε hinv π hπ_inj hπ_adj (by simp [hpend]) hN).2
            exact absurd (hle.trans hB) hv_le
        · exact absurd ⟨π u, (mem_leftNeighbors G u (π u)).mpr (hπ_adj u)⟩ hN
  have hdisc : auctionDiscarded G w ε B = 0 := by
    rw [auctionDiscarded_def, auctionRun_def]
    exact (hP _).2
  exact ⟨hdisc, auctionMatching_isLeftPerfect_of_discarded_eq_zero G w hε B hdisc⟩

/-- Zero-discard completeness on bipartite graphs: whenever `G` is bipartite with respect to
`Sum.inl` and `Sum.inr`, admits a left-perfect matching, `0 < ε`, and
`(Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) ≤ B`, the Auction algorithm discards zero
vertices and covers every left vertex `u : U`. -/
theorem auctionDiscarded_eq_zero_of_hasLeftPerfectMatching {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ)
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hmatch : G.HasLeftPerfectMatching)
    (hB : (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) ≤ B) :
    auctionDiscarded G w ε B = 0 ∧ ∀ u : U, Sum.inl u ∈ (auctionMatching G w ε B).verts :=
  auctionDiscarded_eq_zero_of_exists_injective G w hε B
    ((hasLeftPerfectMatching_iff_exists_injective G hbip).mp hmatch) hB

end GlobalLabelBounds

section MatchingOptimality

/-- Total weight of all bipartite edges `(Sum.inl u, Sum.inr v)` in a subgraph `M : G.Subgraph`. -/
@[expose]
noncomputable def bipartiteSubgraphWeight {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (w : Sym2 (U ⊕ V) → ℝ) (M : G.Subgraph) : ℝ :=
  ∑ u : U, ∑ v : V,
    @ite _ (M.Adj (Sum.inl u) (Sum.inr v)) (Classical.propDecidable _)
      (w s(Sum.inl u, Sum.inr v)) 0

/-- Definitional unfolding of `bipartiteSubgraphWeight`. -/
theorem bipartiteSubgraphWeight_def {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (w : Sym2 (U ⊕ V) → ℝ) (M : G.Subgraph) :
    bipartiteSubgraphWeight w M =
      ∑ u : U, ∑ v : V,
        @ite _ (M.Adj (Sum.inl u) (Sum.inr v)) (Classical.propDecidable _)
          (w s(Sum.inl u, Sum.inr v)) 0 :=
  rfl

/-- When `M : G.Subgraph` is a matching whose left-vertex edges are given by `π : U → V`,
`bipartiteSubgraphWeight w M` simplifies to `∑ u : U, w s(Sum.inl u, Sum.inr (π u))`. -/
theorem bipartiteSubgraphWeight_eq_sum_selector {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (w : Sym2 (U ⊕ V) → ℝ) {M : G.Subgraph}
    (hM : M.IsMatching) (π : U → V) (hπ : ∀ u : U, M.Adj (Sum.inl u) (Sum.inr (π u))) :
    bipartiteSubgraphWeight w M = ∑ u : U, w s(Sum.inl u, Sum.inr (π u)) := by
  rw [bipartiteSubgraphWeight_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single (π u)]
  · split_ifs with h
    · rfl
    · exact absurd (hπ u) h
  · intro v _ hv
    have hnot : ¬ M.Adj (Sum.inl u) (Sum.inr v) :=
      fun hadj ↦ hv (Sum.inr.inj (hM.eq_of_adj_left hadj (hπ u)))
    split_ifs
    rfl
  · intro hmem
    exact absurd (Finset.mem_univ (π u)) hmem

private lemma step_partner_label_cases {U V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj]
    (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) (s : AuctionState U V) :
    ((auctionStep G w ε B s).partner = s.partner ∧ (auctionStep G w ε B s).label = s.label) ∨
    (∃ (u : U) (rest : List U) (hN : (leftNeighbors G u).Nonempty),
      s.pending = u :: rest ∧
      let v := chooseBest G w s.label u hN
      (auctionStep G w ε B s).partner = Function.update s.partner v (some u) ∧
      (auctionStep G w ε B s).label =
        Function.update s.label v (updateLabel G w ε s.label u v) ∧
      (∀ v' : V, v' ≠ v →
        (auctionStep G w ε B s).partner v' = s.partner v' ∧
        (auctionStep G w ε B s).label v' = s.label v')) := by
  cases hpend : s.pending with
  | nil =>
    left
    rw [auctionStep_of_pending_eq_nil G w ε B hpend]
    exact ⟨rfl, rfl⟩
  | cons u rest =>
    by_cases hN : (leftNeighbors G u).Nonempty
    · by_cases hv_le : s.label (chooseBest G w s.label u hN) ≤ B
      · right
        refine ⟨u, rest, hN, rfl, ?_⟩
        dsimp only
        refine ⟨?_, ?_, fun v' hv' ↦ ?_⟩
        · rw [auctionStep_cons_of_le G w ε B hpend hN hv_le]
        · rw [auctionStep_cons_of_le G w ε B hpend hN hv_le]
        · rw [auctionStep_cons_of_le G w ε B hpend hN hv_le]
          dsimp only
          exact ⟨Function.update_of_ne hv' (some u) s.partner,
            Function.update_of_ne hv' _ s.label⟩
      · left
        rw [auctionStep_cons_of_gt G w ε B hpend hN (lt_of_not_ge hv_le)]
        exact ⟨rfl, rfl⟩
    · left
      rw [auctionStep_cons_of_not_nonempty G w ε B hpend hN]
      exact ⟨rfl, rfl⟩

private lemma matched_weight_diff_le {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {G : SimpleGraph (U ⊕ V)} [DecidableRel G.Adj]
    {w : Sym2 (U ⊕ V) → ℝ} {ε B : ℝ} (hε : 0 < ε) {s : AuctionState U V}
    (hinv : AuctionInv G w ε B s) (φ ψ : U → V)
    (hφ : ∀ u : U, s.partner (φ u) = some u)
    (hψ : ∀ u : U, G.Adj (Sum.inl u) (Sum.inr (ψ u))) (u : U) :
    w s(Sum.inl u, Sum.inr (φ u)) - w s(Sum.inl u, Sum.inr (ψ u)) ≤
      s.label (ψ u) - s.label (φ u) + ε := by
  by_cases heq : ψ u = φ u
  · rw [heq]
    linarith
  · have hmem : ψ u ∈ (leftNeighbors G u).erase (φ u) :=
      Finset.mem_erase.mpr ⟨heq, (mem_leftNeighbors G u (ψ u)).mpr (hψ u)⟩
    have hle := hinv.matched_label_le (φ u) u (hφ u) (ψ u) hmem
    linarith

private def pathSeq {U : Type*} (f : U → Option U) (u₀ : U) : ℕ → Option U
  | 0 => some u₀
  | j + 1 =>
    match pathSeq f u₀ j with
    | none => none
    | some u => f u

private lemma open_path_component_bound {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {G : SimpleGraph (U ⊕ V)} [DecidableRel G.Adj]
    {w : Sym2 (U ⊕ V) → ℝ} {ε B : ℝ} (hε : 0 < ε) {s : AuctionState U V}
    (hinv : AuctionInv G w ε B s) (φ ψ : U → V)
    (hφ : ∀ u : U, s.partner (φ u) = some u)
    (hψ : ∀ u : U, G.Adj (Sum.inl u) (Sum.inr (ψ u)))
    (hf_inj : ∀ u₁ u₂ u' : U, s.partner (ψ u₁) = some u' →
      s.partner (ψ u₂) = some u' → u₁ = u₂)
    (S : Finset U)
    (hS_closed : ∀ u ∈ S, ∀ u', s.partner (ψ u) = some u' → u' ∈ S)
    {u₀ : U} (hu₀ : u₀ ∈ S)
    (hno_pred : ∀ u ∈ S, s.partner (ψ u) ≠ some u₀) :
    ∃ P : Finset U, P ⊆ S ∧ P.Nonempty ∧
      (∀ u ∈ S \ P, ∀ u', s.partner (ψ u) = some u' → u' ∈ S \ P) ∧
      ∑ u ∈ P, w s(Sum.inl u, Sum.inr (φ u)) ≤
        ∑ u ∈ P, w s(Sum.inl u, Sum.inr (ψ u)) + (P.card : ℝ) * ε := by
  classical
  let f : U → Option U := fun u ↦ s.partner (ψ u)
  let seq := pathSeq f u₀
  have hseq_mem : ∀ j u, seq j = some u → u ∈ S := by
    intro j
    induction j with
    | zero =>
      intro u h
      change pathSeq f u₀ 0 = some u at h
      rw [pathSeq, Option.some.injEq] at h
      exact h ▸ hu₀
    | succ j ih =>
      intro u h
      change pathSeq f u₀ (j + 1) = some u at h
      rw [pathSeq] at h
      cases hprev : pathSeq f u₀ j with
      | none => rw [hprev] at h; cases h
      | some u_prev =>
        rw [hprev] at h
        exact hS_closed u_prev (ih u_prev hprev) u h
  have hseq_inj : ∀ i d : ℕ, (∀ m ≤ i + d, seq m ≠ none) → seq i = seq (i + d) → d = 0 := by
    intro i
    induction i with
    | zero =>
      intro d hne heq
      cases d with
      | zero => rfl
      | succ d' =>
        obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.mp (hne d' (by omega))
        have hstep : seq (d' + 1) = f u' := by
          change pathSeq f u₀ (d' + 1) = f u'
          rw [pathSeq]
          have hu'' : pathSeq f u₀ d' = some u' := hu'
          rw [hu'']
        rw [zero_add, hstep] at heq
        have heq' : f u' = some u₀ := heq.symm
        exact absurd heq' (hno_pred u' (hseq_mem d' u' hu'))
    | succ i ih =>
      intro d hne heq
      cases d with
      | zero => rfl
      | succ d' =>
        obtain ⟨u₁, hu₁⟩ := Option.ne_none_iff_exists'.mp (hne i (by omega))
        obtain ⟨u₂, hu₂⟩ := Option.ne_none_iff_exists'.mp (hne (i + d' + 1) (by omega))
        obtain ⟨u_val, hu_val⟩ := Option.ne_none_iff_exists'.mp (hne (i + 1) (by omega))
        have hs₁ : seq (i + 1) = f u₁ := by
          change pathSeq f u₀ (i + 1) = f u₁
          rw [pathSeq]
          have hu₁' : pathSeq f u₀ i = some u₁ := hu₁
          rw [hu₁']
        have hidx : i + 1 + (d' + 1) = (i + d' + 1) + 1 := by omega
        have hs₂ : seq (i + 1 + (d' + 1)) = f u₂ := by
          rw [hidx]
          change pathSeq f u₀ ((i + d' + 1) + 1) = f u₂
          rw [pathSeq]
          have hu₂' : pathSeq f u₀ (i + d' + 1) = some u₂ := hu₂
          rw [hu₂']
        have hf₁ : f u₁ = some u_val := hs₁.symm.trans hu_val
        have hf₂ : f u₂ = some u_val := hs₂.symm.trans (heq.symm.trans hu_val)
        have hu_eq : u₁ = u₂ := hf_inj u₁ u₂ u_val hf₁ hf₂
        have hprev_eq : seq i = seq (i + (d' + 1)) := by
          calc
            seq i = some u₁ := hu₁
            _ = some u₂ := congrArg some hu_eq
            _ = seq (i + (d' + 1)) := hu₂.symm
        have hd_zero := ih (d' + 1) (fun m hm ↦ hne m (by omega)) hprev_eq
        omega
  have hex_none : ∃ r ≤ S.card, seq r = none := by
    by_contra! hall
    let g : ℕ → U := fun m ↦
      if h : seq m ≠ none then (Option.ne_none_iff_exists'.mp h).choose else u₀
    have hg_spec : ∀ m ≤ S.card, seq m = some (g m) := by
      intro m hm
      have hne := hall m hm
      dsimp only [g]
      split_ifs
      exact (Option.ne_none_iff_exists'.mp hne).choose_spec
    have hinj : Set.InjOn g (Finset.range (S.card + 1) : Set ℕ) := by
      intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      have hseq_eq : seq a = seq b := by rw [hg_spec a (by omega), hg_spec b (by omega), heq]
      rcases le_or_gt a b with hab | hba
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        have hd := hseq_inj a d (fun m hm ↦ hall m (by omega)) hseq_eq
        omega
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba.le
        have hd := hseq_inj b d (fun m hm ↦ hall m (by omega)) hseq_eq.symm
        omega
    have hsub : (Finset.range (S.card + 1)).image g ⊆ S := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hm
      exact hseq_mem m (g m) (hg_spec m (by omega))
    have hcard_img := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard_img
    omega
  let r := Nat.find hex_none
  have hr_spec : r ≤ S.card ∧ seq r = none := Nat.find_spec hex_none
  have hr_min : ∀ j < r, seq j ≠ none := by
    intro j hj
    have hnot := Nat.find_min hex_none hj
    push Not at hnot
    exact hnot (hj.le.trans hr_spec.1)
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have h0' := hr_spec.2
    rw [hr0] at h0'
    cases h0'
  let u_seq : ℕ → U := fun j ↦
    if h : seq j ≠ none then (Option.ne_none_iff_exists'.mp h).choose else u₀
  have hu_seq_spec : ∀ j < r, seq j = some (u_seq j) := by
    intro j hj
    have hne := hr_min j hj
    dsimp only [u_seq]
    split_ifs
    exact (Option.ne_none_iff_exists'.mp hne).choose_spec
  have hu_seq_zero : u_seq 0 = u₀ := by
    have h0 := hu_seq_spec 0 hr_pos
    change some u₀ = some (u_seq 0) at h0
    exact (Option.some.inj h0).symm
  have hu_seq_inj : Set.InjOn u_seq (Finset.range r : Set ℕ) := by
    intro a ha b hb heq
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have hseq_eq : seq a = seq b := by rw [hu_seq_spec a ha, hu_seq_spec b hb, heq]
    rcases le_or_gt a b with hab | hba
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have hd := hseq_inj a d (fun m hm ↦ hr_min m (by omega)) hseq_eq
      omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba.le
      have hd := hseq_inj b d (fun m hm ↦ hr_min m (by omega)) hseq_eq.symm
      omega
  let P := (Finset.range r).image u_seq
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hj
    exact hseq_mem j (u_seq j) (hu_seq_spec j hj)
  · exact ⟨u_seq 0, Finset.mem_image_of_mem u_seq (Finset.mem_range.mpr hr_pos)⟩
  · intro x hx y hy_eq
    rw [Finset.mem_sdiff] at hx ⊢
    refine ⟨hS_closed x hx.1 y hy_eq, fun hyP ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyP
    rw [Finset.mem_range] at hj
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [hu_seq_zero] at hy_eq
      exact hno_pred x hx.1 hy_eq
    · have hprev := hu_seq_spec (j - 1) (by omega)
      have hsucc : seq j = f (u_seq (j - 1)) := by
        have hj_eq : j = (j - 1) + 1 := by omega
        rw [hj_eq]
        change pathSeq f u₀ ((j - 1) + 1) = f (u_seq (j - 1))
        rw [pathSeq]
        have hprev' : pathSeq f u₀ (j - 1) = some (u_seq (j - 1)) := hprev
        rw [hprev']
      rw [hu_seq_spec j hj] at hsucc
      have hx_eq : x = u_seq (j - 1) := hf_inj x (u_seq (j - 1)) (u_seq j) hy_eq hsucc.symm
      exact hx.2 (hx_eq ▸ Finset.mem_image_of_mem u_seq (Finset.mem_range.mpr (by omega)))
  · have hP_card : P.card = r := by
      rw [Finset.card_image_of_injOn hu_seq_inj, Finset.card_range]
    rw [Finset.sum_image hu_seq_inj, Finset.sum_image hu_seq_inj, hP_card]
    have htele : ∀ m : ℕ, 1 ≤ m → m ≤ r →
        ∑ j ∈ Finset.range m,
          (w s(Sum.inl (u_seq j), Sum.inr (φ (u_seq j))) -
            w s(Sum.inl (u_seq j), Sum.inr (ψ (u_seq j)))) ≤
        (m : ℝ) * ε - s.label (φ (u_seq 0)) +
          (if m = r then 0 else s.label (φ (u_seq m))) := by
      intro m hm1
      induction m, hm1 using Nat.le_induction with
      | base =>
        intro h1r
        rw [Finset.sum_range_one, Nat.cast_one, one_mul]
        have hstep := matched_weight_diff_le hε hinv φ ψ hφ hψ (u_seq 0)
        by_cases h1 : 1 = r
        · simp only [h1, ↓reduceIte, add_zero]
          have hnone : seq 1 = none := h1 ▸ hr_spec.2
          have h0 := hu_seq_spec 0 hr_pos
          have hf0 : s.partner (ψ (u_seq 0)) = none := by
            change pathSeq f u₀ 1 = none at hnone
            rw [pathSeq] at hnone
            have h0' : pathSeq f u₀ 0 = some (u_seq 0) := h0
            rw [h0'] at hnone
            exact hnone
          rw [hinv.label_eq_zero_of_partner_none _ hf0] at hstep
          linarith
        · simp only [h1, ↓reduceIte]
          have h0 := hu_seq_spec 0 hr_pos
          have h1_seq := hu_seq_spec 1 (by omega)
          have hf0 : s.partner (ψ (u_seq 0)) = some (u_seq 1) := by
            change pathSeq f u₀ 1 = some (u_seq 1) at h1_seq
            rw [pathSeq] at h1_seq
            have h0' : pathSeq f u₀ 0 = some (u_seq 0) := h0
            rw [h0'] at h1_seq
            exact h1_seq
          have hpsi_eq : ψ (u_seq 0) = φ (u_seq 1) :=
            hinv.partner_inj _ _ (u_seq 1) hf0 (hφ (u_seq 1))
          have hlab_eq : s.label (ψ (u_seq 0)) = s.label (φ (u_seq 1)) :=
            congrArg s.label hpsi_eq
          rw [hlab_eq] at hstep
          linarith
      | succ k hk1 ih =>
        intro hkr
        have hih := ih (by omega)
        have hkne : k ≠ r := by omega
        simp only [hkne, ↓reduceIte] at hih
        rw [Finset.sum_range_succ]
        have hstep := matched_weight_diff_le hε hinv φ ψ hφ hψ (u_seq k)
        by_cases hk1_eq : k + 1 = r
        · simp only [hk1_eq, ↓reduceIte, add_zero]
          have hnone : seq (k + 1) = none := hk1_eq ▸ hr_spec.2
          have hk_seq := hu_seq_spec k (by omega)
          have hfk : s.partner (ψ (u_seq k)) = none := by
            change pathSeq f u₀ (k + 1) = none at hnone
            rw [pathSeq] at hnone
            have hk' : pathSeq f u₀ k = some (u_seq k) := hk_seq
            rw [hk'] at hnone
            exact hnone
          rw [hinv.label_eq_zero_of_partner_none _ hfk] at hstep
          have hcast_r : ((k + 1 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hk1_eq
          rw [← hcast_r]
          push_cast
          linarith
        · simp only [hk1_eq, ↓reduceIte]
          have hk_seq := hu_seq_spec k (by omega)
          have hk1_seq := hu_seq_spec (k + 1) (by omega)
          have hfk : s.partner (ψ (u_seq k)) = some (u_seq (k + 1)) := by
            change pathSeq f u₀ (k + 1) = some (u_seq (k + 1)) at hk1_seq
            rw [pathSeq] at hk1_seq
            have hk' : pathSeq f u₀ k = some (u_seq k) := hk_seq
            rw [hk'] at hk1_seq
            exact hk1_seq
          have hpsi_eq : ψ (u_seq k) = φ (u_seq (k + 1)) :=
            hinv.partner_inj _ _ (u_seq (k + 1)) hfk (hφ (u_seq (k + 1)))
          have hlab_eq : s.label (ψ (u_seq k)) = s.label (φ (u_seq (k + 1))) :=
            congrArg s.label hpsi_eq
          rw [hlab_eq] at hstep
          push_cast
          linarith
    have hfin := htele r hr_pos le_rfl
    simp only [↓reduceIte, add_zero] at hfin
    rw [Finset.sum_sub_distrib] at hfin
    have hnonneg := hinv.label_nonneg (φ (u_seq 0))
    linarith

private lemma cycle_component_bound {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj]
    (w : Sym2 (U ⊕ V) → ℝ) {ε B : ℝ} (hε : 0 < ε) (φ ψ : U → V)
    (hφ : ∀ u : U, (auctionRun G w ε B).partner (φ u) = some u)
    (hφ_inj : Function.Injective φ)
    (hψ : ∀ u : U, G.Adj (Sum.inl u) (Sum.inr (ψ u)))
    (hψ_inj : Function.Injective ψ)
    (S : Finset U) (hS_ne : S.Nonempty)
    (hS_closed : ∀ u ∈ S, ∀ u', (auctionRun G w ε B).partner (ψ u) = some u' → u' ∈ S)
    (hS_pred : ∀ u ∈ S, ∃ u' ∈ S, (auctionRun G w ε B).partner (ψ u') = some u) :
    ∃ C : Finset U, C ⊆ S ∧ C.Nonempty ∧
      (∀ u ∈ S \ C, ∀ u', (auctionRun G w ε B).partner (ψ u) = some u' → u' ∈ S \ C) ∧
      ∑ u ∈ C, w s(Sum.inl u, Sum.inr (φ u)) ≤
        ∑ u ∈ C, w s(Sum.inl u, Sum.inr (ψ u)) + (C.card : ℝ) * ε := by
  classical
  set s_fin := auctionRun G w ε B
  have hinv_fin := auctionInv_run G w hε (B := B)
  have hf_inj : ∀ u₁ u₂ u' : U, s_fin.partner (ψ u₁) = some u' →
      s_fin.partner (ψ u₂) = some u' → u₁ = u₂ :=
    fun u₁ u₂ u' h₁ h₂ ↦ hψ_inj (hinv_fin.partner_inj (ψ u₁) (ψ u₂) u' h₁ h₂)
  have hS_next : ∀ u ∈ S, ∃ u' ∈ S, s_fin.partner (ψ u) = some u' := by
    by_contra! hnot
    obtain ⟨u_bad, hu_bad_mem, hu_bad_none⟩ := hnot
    let S' := S.erase u_bad
    have hcard_le : S.card ≤ S'.card := by
      let pred : U → U := fun u ↦
        if h : ∃ u' ∈ S, s_fin.partner (ψ u') = some u then h.choose else u
      refine Finset.card_le_card_of_injOn pred (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
      · have hex : ∃ u' ∈ S, s_fin.partner (ψ u') = some u := hS_pred u (Finset.mem_coe.mp hu)
        have hspec := hex.choose_spec
        have hne : hex.choose ≠ u_bad := fun h ↦
          hu_bad_none u (Finset.mem_coe.mp hu) (by rw [← h]; exact hspec.2)
        simp only [pred, hex, ↓reduceDIte]
        exact Finset.mem_erase.mpr ⟨hne, hspec.1⟩
      · have hex₁ : ∃ u' ∈ S, s_fin.partner (ψ u') = some u₁ :=
          hS_pred u₁ (Finset.mem_coe.mp hu₁)
        have hex₂ : ∃ u' ∈ S, s_fin.partner (ψ u') = some u₂ :=
          hS_pred u₂ (Finset.mem_coe.mp hu₂)
        simp only [pred, hex₁, hex₂, ↓reduceDIte] at heq
        have hs₁ := hex₁.choose_spec.2
        have hs₂ := hex₂.choose_spec.2
        rw [heq, hs₂, Option.some.injEq] at hs₁
        exact hs₁.symm
    have hcard_lt : S'.card < S.card := Finset.card_erase_lt_of_mem hu_bad_mem
    omega
  let g : U → U := fun u ↦
    if h : ∃ u' ∈ S, s_fin.partner (ψ u) = some u' then h.choose else u
  have hg_mem : ∀ u ∈ S, g u ∈ S := by
    intro u hu
    have hex := hS_next u hu
    simp only [g, hex, ↓reduceDIte]
    exact hex.choose_spec.1
  have hg_partner : ∀ u ∈ S, s_fin.partner (ψ u) = some (g u) := by
    intro u hu
    have hex := hS_next u hu
    simp only [g, hex, ↓reduceDIte]
    exact hex.choose_spec.2
  have hψ_eq_φg : ∀ u ∈ S, ψ u = φ (g u) :=
    fun u hu ↦ hinv_fin.partner_inj (ψ u) (φ (g u)) (g u) (hg_partner u hu) (hφ (g u))
  have hg_inj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, g u₁ = g u₂ → u₁ = u₂ :=
    fun u₁ hu₁ u₂ hu₂ heq ↦ hf_inj u₁ u₂ (g u₁) (hg_partner u₁ hu₁) (heq ▸ hg_partner u₂ hu₂)
  obtain ⟨u₀, hu₀⟩ := hS_ne
  have hiter_mem : ∀ n : ℕ, g^[n] u₀ ∈ S := by
    intro n
    induction n with
    | zero => simpa using hu₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact hg_mem _ ih
  have hiter_cancel : ∀ a b : ℕ, a < b → g^[a] u₀ = g^[b] u₀ → u₀ = g^[b - a] u₀ := by
    intro a
    induction a with
    | zero => intro b _ heq; simpa using heq
    | succ a ih =>
      intro b hab heq
      have hb1 : b = (b - 1) + 1 := by omega
      rw [Function.iterate_succ_apply', hb1, Function.iterate_succ_apply'] at heq
      have hga : g^[a] u₀ = g^[b - 1] u₀ :=
        hg_inj _ (hiter_mem a) _ (hiter_mem (b - 1)) heq
      have hsub : b - (a + 1) = (b - 1) - a := by omega
      rw [hsub]
      exact ih (b - 1) (by omega) hga
  have hex_per : ∃ k : ℕ, 1 ≤ k ∧ g^[k] u₀ = u₀ := by
    by_contra! hall
    have hinj : Set.InjOn (fun n ↦ g^[n] u₀) (Finset.range (S.card + 1) : Set ℕ) := by
      intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact absurd (hiter_cancel a b hab heq).symm (hall (b - a) (by omega))
      · rfl
      · exact absurd (hiter_cancel b a hba heq.symm).symm (hall (a - b) (by omega))
    have hsub : (Finset.range (S.card + 1)).image (fun n ↦ g^[n] u₀) ⊆ S := by
      intro x hx
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
      exact hiter_mem n
    have hcard_img := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard_img
    omega
  let t := Nat.find hex_per
  have ht_spec : 1 ≤ t ∧ g^[t] u₀ = u₀ := Nat.find_spec hex_per
  have ht_min : ∀ k : ℕ, 1 ≤ k → k < t → g^[k] u₀ ≠ u₀ := by
    intro k hk1 hkt heq
    have hnot := Nat.find_min hex_per hkt
    exact hnot ⟨hk1, heq⟩
  have hcyc_inj : Set.InjOn (fun j ↦ g^[j] u₀) (Finset.range t : Set ℕ) := by
    intro a ha b hb heq
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact absurd (hiter_cancel a b hab heq).symm (ht_min (b - a) (by omega) (by omega))
    · rfl
    · exact absurd (hiter_cancel b a hba heq.symm).symm (ht_min (a - b) (by omega) (by omega))
  let C := (Finset.range t).image (fun j ↦ g^[j] u₀)
  have hC_sub : C ⊆ S := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact hiter_mem j
  have hC_ne : C.Nonempty := ⟨u₀, Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht_spec.1)⟩
  have hC_card : C.card = t := by
    rw [Finset.card_image_of_injOn hcyc_inj, Finset.card_range]
  have hSC_closed : ∀ u ∈ S \ C, ∀ u', s_fin.partner (ψ u) = some u' → u' ∈ S \ C := by
    intro x hx y hy_eq
    rw [Finset.mem_sdiff] at hx ⊢
    refine ⟨hS_closed x hx.1 y hy_eq, fun hyC ↦ ?_⟩
    have hg_eq : g x = y := by
      have hp := hg_partner x hx.1
      rw [hy_eq] at hp
      exact (Option.some.inj hp).symm
    obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hyC
    rw [Finset.mem_range] at hj
    rw [← hg_eq] at hj_eq
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have hpred_eq : g x = g (g^[t - 1] u₀) := by
        have ht_step : g^[t] u₀ = g (g^[t - 1] u₀) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega]
          exact Function.iterate_succ_apply' g (t - 1) u₀
        calc
          g x = g^[0] u₀ := hj_eq.symm
          _ = u₀ := Function.iterate_zero_apply g u₀
          _ = g^[t] u₀ := ht_spec.2.symm
          _ = g (g^[t - 1] u₀) := ht_step
      have hx_eq : x = g^[t - 1] u₀ := hg_inj x hx.1 _ (hiter_mem (t - 1)) hpred_eq
      exact hx.2 (hx_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    · have hpred_eq : g x = g (g^[j - 1] u₀) := by
        have hj_step : g^[j] u₀ = g (g^[j - 1] u₀) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega]
          exact Function.iterate_succ_apply' g (j - 1) u₀
        calc
          g x = g^[j] u₀ := hj_eq.symm
          _ = g (g^[j - 1] u₀) := hj_step
      have hx_eq : x = g^[j - 1] u₀ := hg_inj x hx.1 _ (hiter_mem (j - 1)) hpred_eq
      exact hx.2 (hx_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  refine ⟨C, hC_sub, hC_ne, hSC_closed, ?_⟩
  by_cases ht2 : 2 ≤ t
  · let fuel := auctionDefaultFuel U V B ε
    let s_iter : ℕ → AuctionState U V := fun n ↦ (auctionStep G w ε B)^[n] (AuctionState.init U V)
    have hs_fuel : s_iter fuel = s_fin := (auctionRun_def G w ε B).symm
    let V_C := C.image φ
    let S_steps := (Finset.range fuel).filter
      (fun n ↦ ∃ v ∈ V_C, (s_iter (n + 1)).partner v ≠ (s_iter n).partner v)
    have hS_steps_ne : S_steps.Nonempty := by
      by_contra! hemp
      have hconst : ∀ n ≤ fuel, ∀ v ∈ V_C, (s_iter n).partner v = none := by
        intro n
        induction n with
        | zero => intro _ v _; exact AuctionState.init_partner U V v
        | succ n ih =>
          intro hn v hv
          have hnot_mem : n ∉ S_steps := by rw [hemp]; exact Finset.notMem_empty n
          simp only [S_steps, Finset.mem_filter, Finset.mem_range, not_and, not_exists] at hnot_mem
          have heq := not_not.mp (hnot_mem (by omega) v hv)
          exact heq.trans (ih (by omega) v hv)
      have hu₀_C : u₀ ∈ C := Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht_spec.1)
      have hφu₀_VC : φ u₀ ∈ V_C := Finset.mem_image_of_mem φ hu₀_C
      have hnone := hconst fuel le_rfl (φ u₀) hφu₀_VC
      rw [hs_fuel] at hnone
      have hsome := hφ u₀
      rw [hnone] at hsome
      cases hsome
    let m := S_steps.max' hS_steps_ne
    have hm_mem : m ∈ S_steps := Finset.max'_mem S_steps hS_steps_ne
    have hm_lt : m < fuel := (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    obtain ⟨v₀, hv₀_VC, hv₀_ne⟩ := (Finset.mem_filter.mp hm_mem).2
    have hstep_m := step_partner_label_cases G w ε B (s_iter m)
    have hstep_succ : auctionStep G w ε B (s_iter m) = s_iter (m + 1) :=
      (Function.iterate_succ_apply' (auctionStep G w ε B) m (AuctionState.init U V)).symm
    rcases hstep_m with ⟨hpart_eq, _⟩ | ⟨u_act, rest, hN, hpend, hpart_upd, _, hother_upd⟩
    · rw [hstep_succ] at hpart_eq
      exact absurd (congrFun hpart_eq v₀) hv₀_ne
    · rw [hstep_succ] at hpart_upd hother_upd
      set v_act := chooseBest G w (s_iter m).label u_act hN
      have hv₀_eq : v₀ = v_act := by
        by_contra hne
        exact hv₀_ne (hother_upd v₀ hne).1
      have hv_act_VC : v_act ∈ V_C := hv₀_eq ▸ hv₀_VC
      obtain ⟨u_star, hu_star_C, hu_star_φ⟩ := Finset.mem_image.mp hv_act_VC
      have hafter_const : ∀ d : ℕ, m + 1 + d ≤ fuel →
          ∀ v ∈ V_C, (s_iter (m + 1 + d)).partner v = (s_iter (m + 1)).partner v := by
        intro d
        induction d with
        | zero => intro _ _ _; rfl
        | succ d ih =>
          intro hd v hv
          have hk_gt : m < m + 1 + d := by omega
          have hk_not : m + 1 + d ∉ S_steps :=
            fun hmem ↦ not_lt_of_ge (Finset.le_max' S_steps _ hmem) hk_gt
          simp only [S_steps, Finset.mem_filter, Finset.mem_range, not_and, not_exists] at hk_not
          have hstep_eq : (s_iter (m + 1 + d + 1)).partner v = (s_iter (m + 1 + d)).partner v :=
            not_not.mp (hk_not (by omega) v hv)
          have hadd : m + 1 + (d + 1) = m + 1 + d + 1 := by omega
          rw [hadd, hstep_eq, ih (by omega) v hv]
      have hfin_eq : ∀ v ∈ V_C, (s_iter (m + 1)).partner v = s_fin.partner v := by
        intro v hv
        have hd_eq : m + 1 + (fuel - (m + 1)) = fuel := by omega
        have h := hafter_const (fuel - (m + 1)) (by omega) v hv
        rw [hd_eq, hs_fuel] at h
        exact h.symm
      have hu_act_eq : u_act = u_star := by
        have h1 : (s_iter (m + 1)).partner v_act = some u_act := by
          rw [hpart_upd, Function.update_self]
        have h2 : (s_iter (m + 1)).partner v_act = some u_star := by
          rw [hfin_eq v_act hv_act_VC, ← hu_star_φ]
          exact hφ u_star
        exact Option.some.inj (h1.symm.trans h2)
      have hsm_other : ∀ u ∈ C, u ≠ u_star → (s_iter m).partner (φ u) = some u := by
        intro u huC hne
        have hφ_ne : φ u ≠ v_act := fun h ↦ hne (hφ_inj (h.trans hu_star_φ.symm))
        have h1 := (hother_upd (φ u) hφ_ne).1
        rw [← h1, hfin_eq (φ u) (Finset.mem_image_of_mem φ huC)]
        exact hφ u
      obtain ⟨j_star, hj_star_lt, hj_star_eq⟩ := Finset.mem_image.mp hu_star_C
      rw [Finset.mem_range] at hj_star_lt
      let w_u : ℕ → U := fun i ↦ g^[j_star + i] u₀
      have hw_u_zero : w_u 0 = u_star := by
        dsimp only [w_u]; rw [add_zero]; exact hj_star_eq
      have hw_u_t : w_u t = w_u 0 := by
        dsimp only [w_u]
        rw [add_zero, Function.iterate_add_apply, ht_spec.2]
      have hw_u_mem : ∀ i : ℕ, w_u i ∈ C := by
        intro i
        have hmod : i % t < t := Nat.mod_lt i ht_spec.1
        have hiter_mod : ∀ q : ℕ, g^[j_star + (t * q + i % t)] u₀ = g^[j_star + i % t] u₀ := by
          intro q
          induction q with
          | zero => simp
          | succ q ih =>
            have hadd : j_star + (t * (q + 1) + i % t) = (j_star + (t * q + i % t)) + t := by ring
            rw [hadd, Function.iterate_add_apply, ht_spec.2, ih]
        have heq_mod : w_u i = g^[j_star + i % t] u₀ := by
          dsimp only [w_u]
          conv_lhs => rw [← Nat.div_add_mod i t]
          exact hiter_mod (i / t)
        rw [heq_mod]
        by_cases hlt : j_star + i % t < t
        · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)
        · have hsub_lt : j_star + i % t - t < t := by omega
          have heq_sub : g^[j_star + i % t] u₀ = g^[j_star + i % t - t] u₀ := by
            have hadd : j_star + i % t = (j_star + i % t - t) + t := by omega
            calc
              g^[j_star + i % t] u₀ = g^[(j_star + i % t - t) + t] u₀ := by rw [← hadd]
              _ = g^[j_star + i % t - t] (g^[t] u₀) := Function.iterate_add_apply g _ t u₀
              _ = g^[j_star + i % t - t] u₀ := by rw [ht_spec.2]
          rw [heq_sub]
          exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hsub_lt)
      have hw_u_inj : Set.InjOn w_u (Finset.range t : Set ℕ) := by
        intro a ha b hb heq
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        rcases lt_trichotomy a b with hab | rfl | hba
        · have hcancel := hiter_cancel (j_star + a) (j_star + b) (by omega) heq
          have hsub : (j_star + b) - (j_star + a) = b - a := by omega
          rw [hsub] at hcancel
          exact absurd hcancel.symm (ht_min (b - a) (by omega) (by omega))
        · rfl
        · have hcancel := hiter_cancel (j_star + b) (j_star + a) (by omega) heq.symm
          have hsub : (j_star + a) - (j_star + b) = a - b := by omega
          rw [hsub] at hcancel
          exact absurd hcancel.symm (ht_min (a - b) (by omega) (by omega))
      have hC_eq_wu : (Finset.range t).image w_u = C := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact hw_u_mem i
        · rw [Finset.card_image_of_injOn hw_u_inj, Finset.card_range, hC_card]
      have hψ_wu : ∀ i : ℕ, ψ (w_u i) = φ (w_u (i + 1)) := by
        intro i
        have hmem_S : w_u i ∈ S := hC_sub (hw_u_mem i)
        rw [hψ_eq_φg (w_u i) hmem_S]
        congr 1
        dsimp only [w_u]
        rw [← Function.iterate_succ_apply' g (j_star + i) u₀]
        congr 1
      let k := t - 1
      have hk1 : 1 ≤ k := by omega
      have hkt : k + 1 = t := by omega
      let us : Fin k → U := fun r ↦ w_u (k - r.1)
      let vs : Fin (k + 1) → V := fun j ↦
        if j.1 = 0 then φ (w_u 0) else φ (w_u (k + 1 - j.1))
      have hvs_cast : ∀ r : Fin k, vs r.castSucc = ψ (us r) := by
        intro r
        dsimp only [vs, us]
        rw [Fin.val_castSucc]
        by_cases hr0 : r.1 = 0
        · simp only [hr0, ↓reduceIte, Nat.sub_zero]
          rw [hψ_wu k, hkt, hw_u_t]
        · simp only [hr0, ↓reduceIte]
          rw [hψ_wu (k - r.1)]
          have hidx : k + 1 - r.1 = k - r.1 + 1 := by omega
          rw [hidx]
      have hvs_succ : ∀ r : Fin k, vs r.succ = φ (us r) := by
        intro r
        dsimp only [vs, us]
        split_ifs with h0
        · exfalso
          rw [Fin.val_succ] at h0
          omega
        · rw [Fin.val_succ]
          have hidx : k + 1 - (r.1 + 1) = k - r.1 := by omega
          rw [hidx]
      have hinv_m := auctionInv_iterate G w hε m (B := B)
      have hus_partner : ∀ r : Fin k, (s_iter m).partner (φ (us r)) = some (us r) := by
        intro r
        have hne_star : us r ≠ u_star := by
          rw [← hw_u_zero]
          intro heq
          have hinj_eq := hw_u_inj
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) heq
          omega
        exact hsm_other (us r) (hw_u_mem (k - r.1)) hne_star
      have hpath : IsAlternatingRightPath G (s_iter m).partner k vs us :=
        { unmatched_adj := fun r ↦ by rw [hvs_cast r]; exact hψ (us r)
          unmatched_ne := fun r heq ↦ by
            have hv_eq : vs r.castSucc = vs r.succ :=
              hinv_m.partner_inj _ _ (us r) heq (by rw [hvs_succ r]; exact hus_partner r)
            rw [hvs_cast r, hvs_succ r, hψ_wu (k - r.1)] at hv_eq
            have hwu_eq : w_u (k - r.1 + 1) = w_u (k - r.1) := hφ_inj hv_eq
            by_cases hr0 : r.1 = 0
            · rw [hr0, Nat.sub_zero, hkt, hw_u_t] at hwu_eq
              have hinj_eq := hw_u_inj
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hwu_eq
              omega
            · have hinj_eq := hw_u_inj
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hwu_eq
              omega
          matched_partner := fun r ↦ by rw [hvs_succ r]; exact hus_partner r }
      have hlem1 := lemma_one hinv_m hk1 hpath
      have hvs0 : vs 0 = φ (w_u 0) := by simp [vs]
      have hvslast : vs (Fin.last k) = φ (w_u 1) := by
        dsimp only [vs]
        split_ifs with h0
        · exfalso
          rw [Fin.val_last] at h0
          omega
        · rw [Fin.val_last]
          have hidx : k + 1 - k = 1 := by omega
          rw [hidx]
      rw [hvs0, hvslast] at hlem1
      have hchoice_m : (s_iter m).label (φ (w_u 0)) + w s(Sum.inl (w_u 0), Sum.inr (φ (w_u 0))) ≤
          (s_iter m).label (φ (w_u 1)) + w s(Sum.inl (w_u 0), Sum.inr (ψ (w_u 0))) := by
        have hv_act_eq : v_act = φ (w_u 0) := hu_star_φ.symm.trans (congrArg φ hw_u_zero.symm)
        have hN' : (leftNeighbors G (w_u 0)).Nonempty := by
          rw [hw_u_zero, ← hu_act_eq]; exact hN
        have hcb_eq : chooseBest G w (s_iter m).label (w_u 0) hN' = φ (w_u 0) := by
          have hu_eq' : u_act = w_u 0 := hu_act_eq.trans hw_u_zero.symm
          subst hu_eq'
          exact hv_act_eq
        have hmem_nb : φ (w_u 1) ∈ leftNeighbors G (w_u 0) := by
          rw [← hψ_wu 0, mem_leftNeighbors]
          exact hψ (w_u 0)
        have hle := chooseBest_le G w (s_iter m).label (w_u 0) hN' hmem_nb
        rw [hcb_eq] at hle
        rw [hψ_wu 0]
        exact hle
      have hsum_rev : ∀ F : U → ℝ,
          ∑ r : Fin k, F (us r) = ∑ i ∈ Finset.range k, F (w_u (i + 1)) := by
        intro F
        refine Finset.sum_bij (fun (r : Fin k) _ ↦ k - 1 - r.1) (fun r _ ↦ ?_)
          (fun r₁ _ r₂ _ heq ↦ ?_) (fun i hi ↦ ?_) (fun r _ ↦ ?_)
        · exact Finset.mem_range.mpr (by omega)
        · exact Fin.ext (by omega)
        · rw [Finset.mem_range] at hi
          refine ⟨⟨k - 1 - i, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only
          omega
        · have hr_lt : r.1 < t - 1 := r.2
          dsimp only [us, k]
          congr 2
          omega
      have hsum_cast : ∑ r : Fin k, w s(Sum.inl (us r), Sum.inr (vs r.castSucc)) =
          ∑ i ∈ Finset.range k, w s(Sum.inl (w_u (i + 1)), Sum.inr (ψ (w_u (i + 1)))) := by
        simp_rw [hvs_cast]
        exact hsum_rev (fun u ↦ w s(Sum.inl u, Sum.inr (ψ u)))
      have hsum_succ : ∑ r : Fin k, w s(Sum.inl (us r), Sum.inr (vs r.succ)) =
          ∑ i ∈ Finset.range k, w s(Sum.inl (w_u (i + 1)), Sum.inr (φ (w_u (i + 1)))) := by
        simp_rw [hvs_succ]
        exact hsum_rev (fun u ↦ w s(Sum.inl u, Sum.inr (φ u)))
      rw [hsum_cast, hsum_succ] at hlem1
      have hC_φ : ∑ u ∈ C, w s(Sum.inl u, Sum.inr (φ u)) =
          (∑ i ∈ Finset.range k, w s(Sum.inl (w_u (i + 1)), Sum.inr (φ (w_u (i + 1))))) +
            w s(Sum.inl (w_u 0), Sum.inr (φ (w_u 0))) := by
        rw [← hC_eq_wu, Finset.sum_image hw_u_inj, ← hkt, Finset.sum_range_succ']
      have hC_ψ : ∑ u ∈ C, w s(Sum.inl u, Sum.inr (ψ u)) =
          (∑ i ∈ Finset.range k, w s(Sum.inl (w_u (i + 1)), Sum.inr (ψ (w_u (i + 1))))) +
            w s(Sum.inl (w_u 0), Sum.inr (ψ (w_u 0))) := by
        rw [← hC_eq_wu, Finset.sum_image hw_u_inj, ← hkt, Finset.sum_range_succ']
      rw [hC_φ, hC_ψ, hC_card]
      have hk_le : ((k : ℝ) * ε) ≤ (t : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le t 1)) hε.le
      linarith
  · have ht1 : t = 1 := by omega
    have hgu₀ : g u₀ = u₀ := by simpa [ht1] using ht_spec.2
    have hC_eq : C = {u₀} := by simp [C, ht1]
    rw [hC_eq, Finset.sum_singleton, Finset.sum_singleton, Finset.card_singleton,
      Nat.cast_one, one_mul, hψ_eq_φg u₀ hu₀, hgu₀]
    linarith

/-- `Lemma 2` (zero-discard form): whenever `0 < ε`, `G` is bipartite with respect to `Sum.inl`
and `Sum.inr`, and `auctionDiscarded G w ε B = 0`, for every left-perfect matching
`M_opt : G.Subgraph`, the weight of `auctionMatching G w ε B` exceeds that of `M_opt` by at most
`Fintype.card U * ε` (and hence at most `Fintype.card V * ε`). -/
theorem lemma_two_of_discarded_eq_zero {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ)
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hdisc : auctionDiscarded G w ε B = 0)
    (M_opt : G.Subgraph) (hM_opt : M_opt.IsMatching ∧ ∀ u : U, Sum.inl u ∈ M_opt.verts) :
    bipartiteSubgraphWeight w (auctionMatching G w ε B) ≤
      bipartiteSubgraphWeight w M_opt + (Fintype.card U : ℝ) * ε ∧
    bipartiteSubgraphWeight w (auctionMatching G w ε B) ≤
      bipartiteSubgraphWeight w M_opt + (Fintype.card V : ℝ) * ε := by
  classical
  have hinv := auctionInv_run G w hε (B := B)
  have hφ_cov := auctionMatching_isLeftPerfect_of_discarded_eq_zero G w hε B hdisc
  have hφ_ex : ∀ u : U, ∃ v : V, (auctionRun G w ε B).partner v = some u :=
    fun u ↦ (mem_auctionMatching_verts_inl G w ε B u).mp (hφ_cov u)
  let φ : U → V := fun u ↦ (hφ_ex u).choose
  have hφ_partner : ∀ u : U, (auctionRun G w ε B).partner (φ u) = some u :=
    fun u ↦ (hφ_ex u).choose_spec
  have hφ_adj_M : ∀ u : U, (auctionMatching G w ε B).Adj (Sum.inl u) (Sum.inr (φ u)) :=
    fun u ↦ (auctionMatching_adj_inl_inr G w ε B u (φ u)).mpr (hφ_partner u)
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ heq
    have h1 := hφ_partner u₁
    have h2 := hφ_partner u₂
    rw [heq, h2, Option.some.injEq] at h1
    exact h1.symm
  have hψ_ex : ∀ u : U, ∃ v : V, M_opt.Adj (Sum.inl u) (Sum.inr v) := by
    intro u
    obtain ⟨y, hy, _⟩ := hM_opt.1 (hM_opt.2 u)
    obtain ⟨v, rfl⟩ := hbip.mem_of_mem_adj ⟨u, rfl⟩ (M_opt.adj_sub hy)
    exact ⟨v, hy⟩
  let ψ : U → V := fun u ↦ (hψ_ex u).choose
  have hψ_adj_M : ∀ u : U, M_opt.Adj (Sum.inl u) (Sum.inr (ψ u)) :=
    fun u ↦ (hψ_ex u).choose_spec
  have hψ_adj_G : ∀ u : U, G.Adj (Sum.inl u) (Sum.inr (ψ u)) :=
    fun u ↦ M_opt.adj_sub (hψ_adj_M u)
  have hψ_inj : Function.Injective ψ := by
    intro u₁ u₂ heq
    have h2 : M_opt.Adj (Sum.inl u₂) (Sum.inr (ψ u₁)) := by rw [heq]; exact hψ_adj_M u₂
    exact Sum.inl.inj (hM_opt.1.eq_of_adj_right (hψ_adj_M u₁) h2)
  have hf_inj : ∀ u₁ u₂ u' : U, (auctionRun G w ε B).partner (ψ u₁) = some u' →
      (auctionRun G w ε B).partner (ψ u₂) = some u' → u₁ = u₂ :=
    fun u₁ u₂ u' h₁ h₂ ↦ hψ_inj (hinv.partner_inj (ψ u₁) (ψ u₂) u' h₁ h₂)
  have hstrong : ∀ n : ℕ, ∀ S : Finset U, S.card = n →
      (∀ u ∈ S, ∀ u', (auctionRun G w ε B).partner (ψ u) = some u' → u' ∈ S) →
      ∑ u ∈ S, w s(Sum.inl u, Sum.inr (φ u)) ≤
        ∑ u ∈ S, w s(Sum.inl u, Sum.inr (ψ u)) + (S.card : ℝ) * ε := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard hclosed
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp
      · by_cases hex_root : ∃ u₀ ∈ S, ∀ u ∈ S, (auctionRun G w ε B).partner (ψ u) ≠ some u₀
        · obtain ⟨u₀, hu₀, hno_pred⟩ := hex_root
          obtain ⟨P, hP_sub, hP_ne, hSP_closed, hP_bound⟩ :=
            open_path_component_bound hε hinv φ ψ hφ_partner hψ_adj_G hf_inj S hclosed hu₀ hno_pred
          have hcard_nat := Finset.card_sdiff_add_card_eq_card hP_sub
          have hP_pos : 0 < P.card := Finset.card_pos.mpr hP_ne
          have hlt : (S \ P).card < n := by omega
          have hrest := ih (S \ P).card hlt (S \ P) rfl hSP_closed
          have hsum_φ : ∑ u ∈ S, w s(Sum.inl u, Sum.inr (φ u)) =
              ∑ u ∈ S \ P, w s(Sum.inl u, Sum.inr (φ u)) +
                ∑ u ∈ P, w s(Sum.inl u, Sum.inr (φ u)) :=
            (Finset.sum_sdiff hP_sub).symm
          have hsum_ψ : ∑ u ∈ S, w s(Sum.inl u, Sum.inr (ψ u)) =
              ∑ u ∈ S \ P, w s(Sum.inl u, Sum.inr (ψ u)) +
                ∑ u ∈ P, w s(Sum.inl u, Sum.inr (ψ u)) :=
            (Finset.sum_sdiff hP_sub).symm
          have hcard_split : ((S \ P).card : ℝ) + (P.card : ℝ) = (S.card : ℝ) := by
            exact_mod_cast hcard_nat
          have heps_split : ((S \ P).card : ℝ) * ε + (P.card : ℝ) * ε = (S.card : ℝ) * ε := by
            rw [← add_mul, hcard_split]
          rw [hsum_φ, hsum_ψ]
          linarith
        · push Not at hex_root
          obtain ⟨C, hC_sub, hC_ne, hSC_closed, hC_bound⟩ :=
            cycle_component_bound G w hε φ ψ hφ_partner hφ_inj hψ_adj_G hψ_inj
              S hne hclosed hex_root
          have hcard_nat := Finset.card_sdiff_add_card_eq_card hC_sub
          have hC_pos : 0 < C.card := Finset.card_pos.mpr hC_ne
          have hlt : (S \ C).card < n := by omega
          have hrest := ih (S \ C).card hlt (S \ C) rfl hSC_closed
          have hsum_φ : ∑ u ∈ S, w s(Sum.inl u, Sum.inr (φ u)) =
              ∑ u ∈ S \ C, w s(Sum.inl u, Sum.inr (φ u)) +
                ∑ u ∈ C, w s(Sum.inl u, Sum.inr (φ u)) :=
            (Finset.sum_sdiff hC_sub).symm
          have hsum_ψ : ∑ u ∈ S, w s(Sum.inl u, Sum.inr (ψ u)) =
              ∑ u ∈ S \ C, w s(Sum.inl u, Sum.inr (ψ u)) +
                ∑ u ∈ C, w s(Sum.inl u, Sum.inr (ψ u)) :=
            (Finset.sum_sdiff hC_sub).symm
          have hcard_split : ((S \ C).card : ℝ) + (C.card : ℝ) = (S.card : ℝ) := by
            exact_mod_cast hcard_nat
          have heps_split : ((S \ C).card : ℝ) * ε + (C.card : ℝ) * ε = (S.card : ℝ) * ε := by
            rw [← add_mul, hcard_split]
          rw [hsum_φ, hsum_ψ]
          linarith
  have hmain := hstrong (Finset.univ : Finset U).card Finset.univ rfl
    (fun _ _ u' _ ↦ Finset.mem_univ u')
  rw [Finset.card_univ] at hmain
  rw [bipartiteSubgraphWeight_eq_sum_selector w (auctionMatching_isMatching G w hε B) φ hφ_adj_M,
    bipartiteSubgraphWeight_eq_sum_selector w hM_opt.1 ψ hψ_adj_M]
  have hcard_UV : Fintype.card U ≤ Fintype.card V :=
    HasLeftPerfectMatching.card_le ⟨M_opt, hM_opt⟩ hbip
  have hUV_eps : (Fintype.card U : ℝ) * ε ≤ (Fintype.card V : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_UV) hε.le
  exact ⟨hmain, by linarith⟩

/-- `Lemma 2` ($\varepsilon$-optimality for left-perfect matchings): whenever
`Fintype.card U ≤ Fintype.card V`, `0 < ε`, `G` is bipartite with respect to `Sum.inl` and
`Sum.inr`, and `(Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) ≤ B`, for every left-perfect
matching `M_opt : G.Subgraph`, the weight of `auctionMatching G w ε B` exceeds that of `M_opt` by
at most `Fintype.card U * ε` (and at most `Fintype.card V * ε`). -/
theorem lemma_two {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ)
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hcard : Fintype.card U ≤ Fintype.card V)
    (hB : (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) ≤ B)
    (M_opt : G.Subgraph) (hM_opt : M_opt.IsMatching ∧ ∀ u : U, Sum.inl u ∈ M_opt.verts) :
    bipartiteSubgraphWeight w (auctionMatching G w ε B) ≤
      bipartiteSubgraphWeight w M_opt + (Fintype.card U : ℝ) * ε ∧
    bipartiteSubgraphWeight w (auctionMatching G w ε B) ≤
      bipartiteSubgraphWeight w M_opt + (Fintype.card V : ℝ) * ε := by
  have hdisc : auctionDiscarded G w ε B = 0 :=
    (auctionDiscarded_eq_zero_of_hasLeftPerfectMatching G w hε B hbip ⟨M_opt, hM_opt⟩ hB).1
  obtain ⟨hU, _⟩ := lemma_two_of_discarded_eq_zero G w hε B hbip hdisc M_opt hM_opt
  have hUV_eps : (Fintype.card U : ℝ) * ε ≤ (Fintype.card V : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hε.le
  exact ⟨hU, by linarith⟩

/-- `Lemma 2` ($\varepsilon$-optimality for perfect matchings): when
`Fintype.card U = Fintype.card V`, `0 < ε`, `G` is bipartite with respect to `Sum.inl` and
`Sum.inr`, `(Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) ≤ B`, and `M_opt : G.Subgraph` is a
perfect matching, `auctionMatching G w ε B` is a perfect matching with weight at most
`bipartiteSubgraphWeight w M_opt + Fintype.card V * ε`. -/
theorem lemma_two_perfect {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ)
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hcard : Fintype.card U = Fintype.card V)
    (hB : (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε) ≤ B)
    (M_opt : G.Subgraph) (hM_opt : M_opt.IsPerfectMatching) :
    (auctionMatching G w ε B).IsPerfectMatching ∧
      bipartiteSubgraphWeight w (auctionMatching G w ε B) ≤
        bipartiteSubgraphWeight w M_opt + (Fintype.card V : ℝ) * ε := by
  classical
  have hleft : M_opt.IsMatching ∧ ∀ u : U, Sum.inl u ∈ M_opt.verts :=
    ⟨hM_opt.1, fun u ↦ hM_opt.2 (Sum.inl u)⟩
  obtain ⟨hdisc, hcov_inl⟩ :=
    auctionDiscarded_eq_zero_of_hasLeftPerfectMatching G w hε B hbip ⟨M_opt, hleft⟩ hB
  have hφ_ex : ∀ u : U, ∃ v : V, (auctionRun G w ε B).partner v = some u :=
    fun u ↦ (mem_auctionMatching_verts_inl G w ε B u).mp (hcov_inl u)
  let φ : U → V := fun u ↦ (hφ_ex u).choose
  have hφ_partner : ∀ u : U, (auctionRun G w ε B).partner (φ u) = some u :=
    fun u ↦ (hφ_ex u).choose_spec
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ heq
    have h1 := hφ_partner u₁
    have h2 := hφ_partner u₂
    rw [heq, h2, Option.some.injEq] at h1
    exact h1.symm
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩
  have hspan : (auctionMatching G w ε B).IsSpanning := by
    rintro (u | v)
    · exact hcov_inl u
    · obtain ⟨u, rfl⟩ := hbij.2 v
      rw [mem_auctionMatching_verts_inr, hφ_partner u]
      simp
  have hweight := (lemma_two G w hε B hbip hcard.le hB M_opt hleft).2
  exact ⟨⟨auctionMatching_isMatching G w hε B, hspan⟩, hweight⟩

end MatchingOptimality

end Papers.arxiv_2101_07155
