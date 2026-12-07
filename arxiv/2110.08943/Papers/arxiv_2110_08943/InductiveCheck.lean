module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Slobodin, Gary MacGillivray, Wendy
   Myrvold, "Proving exact values for the $2$-limited broadcast domination number on grid
   graphs", arXiv:2110.08943, https://arxiv.org/abs/2110.08943, DOI:
   https://doi.org/10.46298/dmtcs.11478. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08943.ColumnContraction

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Inductive Column-Deletion Check for Strip Sub-Broadcasts

Inductive column-deletion predicate (`GridInductiveArgument`), its soundness theorem for lower
bounds on $2$-limited broadcast domination numbers of cylindrical/toroidal products
$G \mathbin{\square} C_{n_0}$, and its worked verification on $P_5 \mathbin{\square} P_{16}$,
proved under standard Lean axioms:
1. **Inductive check (`GridInductiveArgument`)**: tests whether deleting the `i` densest active
   columns of a target set $R \subseteq V \times \mathrm{Fin}\,k$ leaves a compressed strip target
   set on $G \mathbin{\square} P_{k - i}$ dominatable by a $2$-limited broadcast `h` with
   $\mathrm{cost}(h) + m_i \le x$ in $\mathbb{N}_\infty$.
2. **Inductive soundness (`le_limitedBroadcastDomNum_of_gridInductiveArgument`)**: combines cycle
   column contraction outside the window broadcast range with monotonic pushforward of `h` onto the
   undeleted cycle columns to deduce $B(n_0) \le \gamma_{b,2}(G \mathbin{\square} C_{n_0})$ from
   the inductive hypothesis on $n_0 - i$.
3. **Worked $5 \times 16$ strip instance (`pathGraph_five_window_inductiveArgument`)**: verifies a
   cost-$7$ sub-broadcast on $P_5 \mathbin{\square} P_{16}$ whose four densest range columns
   `[6, 7, 8, 9]` compress to a residual set on $P_5 \mathbin{\square} P_{12}$ dominated at cost
   `3` under `boundStepMax id 17`.

## Main declarations

- **Inductive check predicate**: `Papers.arxiv_2110_08943.GridInductiveArgument`,
  `Papers.arxiv_2110_08943.gridInductiveArgument_def`,
  `Papers.arxiv_2110_08943.gridInductiveArgument_iff`,
  `Papers.arxiv_2110_08943.GridInductiveArgument.mono_step`.
- **Soundness theorem**:
  `Papers.arxiv_2110_08943.le_limitedBroadcastDomNum_of_gridInductiveArgument`.
- **Worked strip verification**:
  `Papers.arxiv_2110_08943.pathGraph_five_window_inductiveArgument`.

## Source correspondence

Corresponds to `computational_paper.tex` (`arXiv:2110.08943v4`):
- ``, ``: `GridInductiveArgument`.
- ``: `le_limitedBroadcastDomNum_of_gridInductiveArgument`.
- ``, ``,
  ``: `pathGraph_five_window_inductiveArgument`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08943

open SimpleGraph

section InductiveColumnDeletion

/-- Inductive column-deletion predicate: deleting the first `i` columns of `sortedRangeCols R` from
`G □ pathGraph k` leaves a compressed target set
`deleteStripColsSet ((sortedRangeCols R).take i).toFinset R` on `G □ pathGraph (k - i)` dominatable
by a `2`-limited broadcast `h` satisfying `(broadcastCost h : ℕ∞) + mStep i ≤ (x : ℕ∞)`. -/
noncomputable def GridInductiveArgument {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (R : Set (V × Fin k)) (x : ℕ) (mStep : ℕ → ℕ∞) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ (sortedRangeCols R).length ∧
    ∃ h : V × Fin (k - i) → ℕ, IsLimitedBroadcast 2 h ∧
      (G □ pathGraph (k - i)).BroadcastDominates h
        (deleteStripColsSet ((sortedRangeCols R).take i).toFinset R) ∧
      (broadcastCost h : ℕ∞) + mStep i ≤ (x : ℕ∞)

lemma gridInductiveArgument_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (R : Set (V × Fin k)) (x : ℕ) (mStep : ℕ → ℕ∞) :
    GridInductiveArgument G k R x mStep =
      (∃ i, 1 ≤ i ∧ i ≤ (sortedRangeCols R).length ∧
        ∃ h : V × Fin (k - i) → ℕ, IsLimitedBroadcast 2 h ∧
          (G □ pathGraph (k - i)).BroadcastDominates h
            (deleteStripColsSet ((sortedRangeCols R).take i).toFinset R) ∧
          (broadcastCost h : ℕ∞) + mStep i ≤ (x : ℕ∞)) := Eq.symm rfl

@[simp, grind =] lemma gridInductiveArgument_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {R : Set (V × Fin k)} {x : ℕ} {mStep : ℕ → ℕ∞} :
    GridInductiveArgument G k R x mStep ↔
      ∃ i, 1 ≤ i ∧ i ≤ (sortedRangeCols R).length ∧
        ∃ h : V × Fin (k - i) → ℕ, IsLimitedBroadcast 2 h ∧
          (G □ pathGraph (k - i)).BroadcastDominates h
            (deleteStripColsSet ((sortedRangeCols R).take i).toFinset R) ∧
          (broadcastCost h : ℕ∞) + mStep i ≤ (x : ℕ∞) := Iff.rfl

lemma GridInductiveArgument.mono_step {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {R : Set (V × Fin k)} {x : ℕ} {mStep₁ mStep₂ : ℕ → ℕ∞}
    (h : GridInductiveArgument G k R x mStep₁) (hle : ∀ i, mStep₂ i ≤ mStep₁ i) :
    GridInductiveArgument G k R x mStep₂ := by
  rcases gridInductiveArgument_iff.mp h with ⟨i, hi1, hilen, hb, hlim, hdom, hcost⟩
  exact gridInductiveArgument_iff.mpr
    ⟨i, hi1, hilen, hb, hlim, hdom, (add_le_add le_rfl (hle i)).trans hcost⟩

private lemma stripEmbed_col_injOn {k n₀ : ℕ} (hk : k ≤ n₀) (j₀ : Fin n₀) :
    Set.InjOn (fun j : Fin k ↦ (have := j₀.neZero; j₀ + Fin.ofNat n₀ j.val)) Set.univ := by
  have := j₀.neZero
  intro a _ b _ hab
  have hval := congrArg Fin.val (add_left_cancel hab)
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hval
  exact Fin.ext hval

/-- Soundness of inductive column deletion: if `k + 3 ≤ n₀`,
`B n ≤ (G □ cycleGraph n).limitedBroadcastDomNum 2` for all `3 ≤ n < n₀`, `f` is an optimal
`2`-limited dominating broadcast on `G □ cycleGraph n₀`, `g` is a sub-broadcast of a `k`-column
window of `f` whose `G □ cycleGraph n₀` range equals
`stripEmbed V j₀ '' ((G □ pathGraph k).broadcastRange g)`, and
`GridInductiveArgument G k ((G □ pathGraph k).broadcastRange g) (broadcastCost g)
  (boundStepMax B n₀)` holds, then `B n₀ ≤ (G □ cycleGraph n₀).limitedBroadcastDomNum 2`. -/
theorem le_limitedBroadcastDomNum_of_gridInductiveArgument {V : Type*} [Fintype V]
    {G : SimpleGraph V} {B : ℕ → ℕ} {k n₀ : ℕ} (hn₀ : k + 3 ≤ n₀)
    (hbase : ∀ n, 3 ≤ n → n < n₀ → B n ≤ (G □ cycleGraph n).limitedBroadcastDomNum 2)
    (j₀ : Fin n₀) {f : V × Fin n₀ → ℕ}
    (hf : (G □ cycleGraph n₀).IsLimitedDominatingBroadcast 2 f)
    (hopt : broadcastCost f = (G □ cycleGraph n₀).limitedBroadcastDomNum 2)
    {g : V × Fin k → ℕ} (hg_sub : ∀ x, g x = 0 ∨ g x = f (stripEmbed V j₀ x))
    (hrange : (G □ cycleGraph n₀).broadcastRange (stripPush V j₀ g) =
      stripEmbed V j₀ '' ((G □ pathGraph k).broadcastRange g))
    (hind : GridInductiveArgument G k ((G □ pathGraph k).broadcastRange g)
      (broadcastCost g) (boundStepMax B n₀)) :
    B n₀ ≤ (G □ cycleGraph n₀).limitedBroadcastDomNum 2 := by
  classical
  have hk_le_n₀ : k ≤ n₀ := by omega
  have : NeZero n₀ := j₀.neZero
  obtain ⟨hf_lim, hf_dom⟩ := isLimitedDominatingBroadcast_iff.mp hf
  obtain ⟨i, hi1, hilen, h, hh_lim, hh_dom, hh_cost⟩ := gridInductiveArgument_iff.mp hind
  let Sstrip : Finset (Fin k) :=
    ((sortedRangeCols ((G □ pathGraph k).broadcastRange g)).take i).toFinset
  have hSstrip_card : Sstrip.card = i := card_toFinset_take_sortedRangeCols _ hilen
  have hi_le_k : i ≤ k := hilen.trans (length_sortedRangeCols_le _)
  let embCol : Fin k → Fin n₀ := fun j ↦ j₀ + Fin.ofNat n₀ j.val
  have hembCol_inj : Function.Injective embCol := fun a b hab ↦
    stripEmbed_col_injOn hk_le_n₀ j₀ trivial trivial hab
  let Scyc : Finset (Fin n₀) := Sstrip.image embCol
  have hScyc_card : Scyc.card = i :=
    (Finset.card_image_of_injective Sstrip hembCol_inj).trans hSstrip_card
  have h3_le : 3 ≤ n₀ - Scyc.card := by
    rw [hScyc_card]; exact three_le_sub_card_of_le hn₀ hi_le_k
  have h1_le : 1 ≤ n₀ - Scyc.card := by omega
  have : NeZero (n₀ - Scyc.card) := ⟨by omega⟩
  let gCyc := stripPush V j₀ g
  let f' := broadcastMaskSub f gCyc
  have hf'_lim : IsLimitedBroadcast 2 f' := hf_lim.broadcastMaskSub gCyc
  have hf'_dom : (G □ cycleGraph n₀).BroadcastDominates f'
      (Set.univ \ (G □ cycleGraph n₀).broadcastRange gCyc) :=
    (isDominatingBroadcast_def _ _ ▸ hf_dom).of_broadcastMaskSub_sdiff
      (stripPush_eq_zero_or_eq hk_le_n₀ j₀ hg_sub)
  let f'' := contractCycleBroadcast Scyc h1_le f'
  have hf''_lim : IsLimitedBroadcast 2 f'' :=
    isLimitedBroadcast_contractCycleBroadcast h1_le hf'_lim
  have hf''_cost : broadcastCost f'' ≤ broadcastCost f' :=
    broadcastCost_contractCycleBroadcast_le Scyc h1_le f'
  have hf''_dom := contractCycleBroadcast_dominates_sdiff G Scyc h1_le hf'_dom
  have hki : k - Sstrip.card = k - i := congrArg (k - ·) hSstrip_card
  let eStrip := undeletedColOrderIso Sstrip
  let eCyc := undeletedColOrderIso Scyc
  let liftCol : {j : Fin k // j ∉ Sstrip} → {c : Fin n₀ // c ∉ Scyc} := fun ⟨j, hj⟩ ↦
    ⟨embCol j, fun hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨j', hj', heq⟩
      exact hj (hembCol_inj heq ▸ hj')⟩
  let colMap : Fin (k - i) → Fin (n₀ - Scyc.card) := fun q ↦
    eCyc (liftCol (eStrip.symm (Fin.cast hki.symm q)))
  have hcolMap_inj : Function.Injective colMap := by
    intro a b hab
    have h1 := eCyc.injective hab
    have h2 : (eStrip.symm (Fin.cast hki.symm a)).val =
        (eStrip.symm (Fin.cast hki.symm b)).val :=
      hembCol_inj (congrArg Subtype.val h1)
    exact Fin.cast_injective hki.symm (eStrip.symm.injective (Subtype.ext h2))
  have hcolMap_edist : ∀ a b : Fin (k - i),
      (cycleGraph (n₀ - Scyc.card)).edist (colMap a) (colMap b) ≤
        (pathGraph (k - i)).edist a b := by
    intro a b
    rw [edist_cycleGraph, edist_pathGraph, Nat.cast_le]
    let ja := eStrip.symm (Fin.cast hki.symm a)
    let jb := eStrip.symm (Fin.cast hki.symm b)
    let ca := liftCol ja
    let cb := liftCol jb
    have hca_eq : eCyc ca = colMap a := rfl
    have hcb_eq : eCyc cb = colMap b := rfl
    rw [← hca_eq, ← hcb_eq]
    rcases le_total a.val b.val with hab | hba
    · have hle_q : Fin.cast hki.symm a ≤ Fin.cast hki.symm b := hab
      have hja_jb : ja ≤ jb := eStrip.symm.monotone hle_q
      have ha_idx : a.val = stripRetainedIndex Sstrip ja.val := by
        have h1 := val_undeletedColOrderIso Sstrip ja
        have h2 : undeletedColOrderIso Sstrip ja = Fin.cast hki.symm a :=
          eStrip.apply_symm_apply _
        rw [h2] at h1
        simp only [Fin.val_cast] at h1
        exact h1
      have hb_idx : b.val = stripRetainedIndex Sstrip jb.val := by
        have h1 := val_undeletedColOrderIso Sstrip jb
        have h2 : undeletedColOrderIso Sstrip jb = Fin.cast hki.symm b :=
          eStrip.apply_symm_apply _
        rw [h2] at h1
        simp only [Fin.val_cast] at h1
        exact h1
      let arcCols : Finset (Fin k) := Finset.Ico ja.val jb.val
      have harc_card : arcCols.card = jb.val.val - ja.val.val := by
        simp [arcCols]
      let delArc : Finset (Fin k) := Sstrip ∩ arcCols
      have hdel_eq : (Sstrip.filter (· < jb.val)).card - (Sstrip.filter (· < ja.val)).card =
          delArc.card := by
        have hsub : Sstrip.filter (· < ja.val) ⊆ Sstrip.filter (· < jb.val) := by
          intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans_le hja_jb⟩
        have hsdiff : Sstrip.filter (· < jb.val) \ Sstrip.filter (· < ja.val) = delArc := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_filter, delArc, Finset.mem_inter, arcCols,
            Finset.mem_Ico]
          exact ⟨fun ⟨⟨hxS, hxb⟩, hnot⟩ ↦ ⟨hxS, le_of_not_gt fun hxa ↦ hnot ⟨hxS, hxa⟩, hxb⟩,
            fun ⟨hxS, hax, hxb⟩ ↦ ⟨⟨hxS, hxb⟩, fun ⟨_, hxa⟩ ↦ not_le_of_gt hxa hax⟩⟩
        rw [← hsdiff, Finset.card_sdiff_of_subset hsub]
      have hb_sub_a : b.val - a.val = (arcCols \ Sstrip).card := by
        have h1 : (Sstrip.filter (· < ja.val)).card ≤ ja.val.val := by
          calc (Sstrip.filter (· < ja.val)).card
              ≤ (Finset.Iio ja.val).card := Finset.card_le_card fun x hx ↦
                Finset.mem_Iio.mpr (Finset.mem_filter.mp hx).2
            _ = ja.val.val := Fin.card_Iio ja.val
        have h2 : (Sstrip.filter (· < jb.val)).card ≤ jb.val.val := by
          calc (Sstrip.filter (· < jb.val)).card
              ≤ (Finset.Iio jb.val).card := Finset.card_le_card fun x hx ↦
                Finset.mem_Iio.mpr (Finset.mem_filter.mp hx).2
            _ = jb.val.val := Fin.card_Iio jb.val
        have h3 : (Sstrip.filter (· < ja.val)).card ≤ (Sstrip.filter (· < jb.val)).card :=
          Finset.card_le_card fun x hx ↦ by
            rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans_le hja_jb⟩
        have h4 : delArc.card ≤ arcCols.card := Finset.card_le_card Finset.inter_subset_right
        rw [ha_idx, hb_idx, stripRetainedIndex_def, stripRetainedIndex_def,
          Finset.card_sdiff, harc_card]
        change jb.val.val - (Sstrip.filter (· < jb.val)).card -
            (ja.val.val - (Sstrip.filter (· < ja.val)).card) =
          jb.val.val - ja.val.val - delArc.card
        rw [← hdel_eq]; omega
      have harc_cyc : ((Finset.univ \ Scyc) ∩ cyclicArc ca.val cb.val).card ≤
          (arcCols \ Sstrip).card := by
        let fMap : Fin k → Fin n₀ := embCol
        have hsub : (Finset.univ \ Scyc) ∩ cyclicArc ca.val cb.val ⊆
            (arcCols \ Sstrip).image fMap := by
          intro z hz
          rw [Finset.mem_inter, Finset.mem_sdiff] at hz
          rw [Finset.mem_image]
          rcases hz with ⟨⟨_, hzScyc⟩, hzArc⟩
          rw [mem_cyclicArc] at hzArc
          have hcv_diff : (cb.val - ca.val).val = jb.val.val - ja.val.val := by
            have hja_le_jb : ja.val.val ≤ jb.val.val := hja_jb
            have hadd : Fin.ofNat n₀ ja.val.val + Fin.ofNat n₀ (jb.val.val - ja.val.val) =
                Fin.ofNat n₀ jb.val.val := by
              ext; simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
              rw [Nat.add_sub_of_le hja_le_jb]
            have hdiff : cb.val - ca.val = Fin.ofNat n₀ (jb.val.val - ja.val.val) := by
              dsimp only [cb, ca, liftCol, embCol]
              rw [← hadd, add_sub_add_left_eq_sub, add_sub_cancel_left]
            rw [hdiff, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
          let δ := (z - ca.val).val
          have hδ : δ < jb.val.val - ja.val.val := hcv_diff ▸ hzArc
          let jz : Fin k := ⟨ja.val.val + δ, by omega⟩
          have hjz_arc : jz ∈ arcCols := by
            rw [Finset.mem_Ico]
            exact ⟨by simp [Fin.le_def, jz], by simp [Fin.lt_def, jz]; omega⟩
          have hjz_emb : fMap jz = z := by
            dsimp only [fMap, embCol, jz]
            have hadd : Fin.ofNat n₀ ja.val.val + Fin.ofNat n₀ δ =
                Fin.ofNat n₀ (ja.val.val + δ) := by
              ext; simp [Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod]
            have hfin : Fin.ofNat n₀ δ = z - ca.val := by
              ext; simp [δ]
            rw [← hadd, hfin, ← add_assoc, show j₀ + Fin.ofNat n₀ ja.val.val = ca.val by rfl,
              add_sub_cancel]
          have hjz_notS : jz ∉ Sstrip := fun hmem ↦
            hzScyc (Finset.mem_image.mpr ⟨jz, hmem, hjz_emb⟩)
          exact ⟨jz, Finset.mem_sdiff.mpr ⟨hjz_arc, hjz_notS⟩, hjz_emb⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hc_le : cycleDist (n₀ - Scyc.card) (eCyc ca) (eCyc cb) ≤ (eCyc cb - eCyc ca).val :=
        min_le_left _ _
      rw [val_sub_undeletedColOrderIso Scyc ca cb] at hc_le
      exact (hc_le.trans harc_cyc).trans (by omega)
    · have hle_q : Fin.cast hki.symm b ≤ Fin.cast hki.symm a := hba
      have hjb_ja : jb ≤ ja := eStrip.symm.monotone hle_q
      have ha_idx : a.val = stripRetainedIndex Sstrip ja.val := by
        have h1 := val_undeletedColOrderIso Sstrip ja
        have h2 : undeletedColOrderIso Sstrip ja = Fin.cast hki.symm a :=
          eStrip.apply_symm_apply _
        rw [h2] at h1
        simp only [Fin.val_cast] at h1
        exact h1
      have hb_idx : b.val = stripRetainedIndex Sstrip jb.val := by
        have h1 := val_undeletedColOrderIso Sstrip jb
        have h2 : undeletedColOrderIso Sstrip jb = Fin.cast hki.symm b :=
          eStrip.apply_symm_apply _
        rw [h2] at h1
        simp only [Fin.val_cast] at h1
        exact h1
      let arcCols : Finset (Fin k) := Finset.Ico jb.val ja.val
      have harc_card : arcCols.card = ja.val.val - jb.val.val := by
        simp [arcCols]
      let delArc : Finset (Fin k) := Sstrip ∩ arcCols
      have hdel_eq : (Sstrip.filter (· < ja.val)).card - (Sstrip.filter (· < jb.val)).card =
          delArc.card := by
        have hsub : Sstrip.filter (· < jb.val) ⊆ Sstrip.filter (· < ja.val) := by
          intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans_le hjb_ja⟩
        have hsdiff : Sstrip.filter (· < ja.val) \ Sstrip.filter (· < jb.val) = delArc := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_filter, delArc, Finset.mem_inter, arcCols,
            Finset.mem_Ico]
          exact ⟨fun ⟨⟨hxS, hxa⟩, hnot⟩ ↦ ⟨hxS, le_of_not_gt fun hxb ↦ hnot ⟨hxS, hxb⟩, hxa⟩,
            fun ⟨hxS, hbx, hxa⟩ ↦ ⟨⟨hxS, hxa⟩, fun ⟨_, hxb⟩ ↦ not_le_of_gt hxb hbx⟩⟩
        rw [← hsdiff, Finset.card_sdiff_of_subset hsub]
      have ha_sub_b : a.val - b.val = (arcCols \ Sstrip).card := by
        have h1 : (Sstrip.filter (· < jb.val)).card ≤ jb.val.val := by
          calc (Sstrip.filter (· < jb.val)).card
              ≤ (Finset.Iio jb.val).card := Finset.card_le_card fun x hx ↦
                Finset.mem_Iio.mpr (Finset.mem_filter.mp hx).2
            _ = jb.val.val := Fin.card_Iio jb.val
        have h2 : (Sstrip.filter (· < ja.val)).card ≤ ja.val.val := by
          calc (Sstrip.filter (· < ja.val)).card
              ≤ (Finset.Iio ja.val).card := Finset.card_le_card fun x hx ↦
                Finset.mem_Iio.mpr (Finset.mem_filter.mp hx).2
            _ = ja.val.val := Fin.card_Iio ja.val
        have h3 : (Sstrip.filter (· < jb.val)).card ≤ (Sstrip.filter (· < ja.val)).card :=
          Finset.card_le_card fun x hx ↦ by
            rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans_le hjb_ja⟩
        have h4 : delArc.card ≤ arcCols.card := Finset.card_le_card Finset.inter_subset_right
        rw [ha_idx, hb_idx, stripRetainedIndex_def, stripRetainedIndex_def,
          Finset.card_sdiff, harc_card]
        change ja.val.val - (Sstrip.filter (· < ja.val)).card -
            (jb.val.val - (Sstrip.filter (· < jb.val)).card) =
          ja.val.val - jb.val.val - delArc.card
        rw [← hdel_eq]; omega
      have harc_cyc : ((Finset.univ \ Scyc) ∩ cyclicArc cb.val ca.val).card ≤
          (arcCols \ Sstrip).card := by
        let fMap : Fin k → Fin n₀ := embCol
        have hsub : (Finset.univ \ Scyc) ∩ cyclicArc cb.val ca.val ⊆
            (arcCols \ Sstrip).image fMap := by
          intro z hz
          rw [Finset.mem_inter, Finset.mem_sdiff] at hz
          rw [Finset.mem_image]
          rcases hz with ⟨⟨_, hzScyc⟩, hzArc⟩
          rw [mem_cyclicArc] at hzArc
          have hcv_diff : (ca.val - cb.val).val = ja.val.val - jb.val.val := by
            have hjb_le_ja : jb.val.val ≤ ja.val.val := hjb_ja
            have hadd : Fin.ofNat n₀ jb.val.val + Fin.ofNat n₀ (ja.val.val - jb.val.val) =
                Fin.ofNat n₀ ja.val.val := by
              ext; simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
              rw [Nat.add_sub_of_le hjb_le_ja]
            have hdiff : ca.val - cb.val = Fin.ofNat n₀ (ja.val.val - jb.val.val) := by
              dsimp only [ca, cb, liftCol, embCol]
              rw [← hadd, add_sub_add_left_eq_sub, add_sub_cancel_left]
            rw [hdiff, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
          let δ := (z - cb.val).val
          have hδ : δ < ja.val.val - jb.val.val := hcv_diff ▸ hzArc
          let jz : Fin k := ⟨jb.val.val + δ, by omega⟩
          have hjz_arc : jz ∈ arcCols := by
            rw [Finset.mem_Ico]
            exact ⟨by simp [Fin.le_def, jz], by simp [Fin.lt_def, jz]; omega⟩
          have hjz_emb : fMap jz = z := by
            dsimp only [fMap, embCol, jz]
            have hadd : Fin.ofNat n₀ jb.val.val + Fin.ofNat n₀ δ =
                Fin.ofNat n₀ (jb.val.val + δ) := by
              ext; simp [Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod]
            have hfin : Fin.ofNat n₀ δ = z - cb.val := by
              ext; simp [δ]
            rw [← hadd, hfin, ← add_assoc, show j₀ + Fin.ofNat n₀ jb.val.val = cb.val by rfl,
              add_sub_cancel]
          have hjz_notS : jz ∉ Sstrip := fun hmem ↦
            hzScyc (Finset.mem_image.mpr ⟨jz, hmem, hjz_emb⟩)
          exact ⟨jz, Finset.mem_sdiff.mpr ⟨hjz_arc, hjz_notS⟩, hjz_emb⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hc_le : cycleDist (n₀ - Scyc.card) (eCyc ca) (eCyc cb) ≤ (eCyc ca - eCyc cb).val :=
        (cycleDist_comm (eCyc ca) (eCyc cb)).trans_le (min_le_left _ _)
      rw [val_sub_undeletedColOrderIso Scyc cb ca] at hc_le
      exact (hc_le.trans harc_cyc).trans (by omega)
  let hPush : V × Fin (n₀ - Scyc.card) → ℕ := fun y ↦
    if hex : ∃ a : Fin (k - i), colMap a = y.2 then h (y.1, hex.choose) else 0
  have hhPush_lim : IsLimitedBroadcast 2 hPush := by
    rw [isLimitedBroadcast_iff]; intro y; dsimp [hPush]
    split_ifs with hex
    · exact isLimitedBroadcast_iff.mp hh_lim _
    · exact Nat.zero_le 2
  have hhPush_cost : broadcastCost hPush ≤ broadcastCost h := by
    rw [broadcastCost_def, broadcastCost_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    let img : Finset (Fin (n₀ - Scyc.card)) := Finset.univ.image colMap
    have hzero : ∀ q ∈ Finset.univ \ img, hPush (v, q) = 0 := by
      intro q hq
      simp only [img, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
        not_exists] at hq
      dsimp [hPush]
      split_ifs with hex
      · exact (hq hex.choose hex.choose_spec).elim
      · rfl
    rw [← Finset.sum_sdiff (Finset.subset_univ img), Finset.sum_eq_zero hzero, zero_add,
      Finset.sum_image (fun a _ b _ hab ↦ hcolMap_inj hab)]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    dsimp [hPush]
    split_ifs with hex
    · rw [hcolMap_inj hex.choose_spec]
    · exact (hex ⟨a, rfl⟩).elim
  have hhPush_dom : (G □ cycleGraph (n₀ - Scyc.card)).BroadcastDominates hPush
      {y : V × Fin (n₀ - Scyc.card) | (y.1, (eCyc.symm y.2).val) ∈
        (G □ cycleGraph n₀).broadcastRange gCyc} := by
    rw [broadcastDominates_iff]
    intro y hy
    change (y.1, (eCyc.symm y.2).val) ∈ (G □ cycleGraph n₀).broadcastRange gCyc at hy
    rw [hrange] at hy
    rcases hy with ⟨⟨v, j⟩, hjR, hjEq⟩
    have hj_eq1 : v = y.1 := congrArg Prod.fst hjEq
    have hj_eq2 : embCol j = (eCyc.symm y.2).val := congrArg Prod.snd hjEq
    have hj_notS : j ∉ Sstrip := fun hjS ↦
      (eCyc.symm y.2).2 (hj_eq2 ▸ Finset.mem_image.mpr ⟨j, hjS, rfl⟩)
    let qStrip : Fin (k - i) := Fin.cast hki (eStrip ⟨j, hj_notS⟩)
    have hqStrip_val : qStrip.val = stripRetainedIndex Sstrip j := by
      rw [Fin.val_cast]
      exact val_undeletedColOrderIso Sstrip ⟨j, hj_notS⟩
    have hcol_qStrip : colMap qStrip = y.2 := by
      have hcast : Fin.cast hki.symm qStrip = eStrip ⟨j, hj_notS⟩ := by ext; rfl
      dsimp [colMap]
      rw [hcast, eStrip.symm_apply_apply]
      have hlift : liftCol ⟨j, hj_notS⟩ = eCyc.symm y.2 := Subtype.ext hj_eq2
      rw [hlift, eCyc.apply_symm_apply]
    have hy_mem_del :
        (y.1, qStrip) ∈ deleteStripColsSet Sstrip ((G □ pathGraph k).broadcastRange g) := by
      rw [mem_deleteStripColsSet]
      exact ⟨j, hj_notS, hqStrip_val.symm, hj_eq1 ▸ hjR⟩
    obtain ⟨⟨u, a⟩, ha⟩ := broadcastDominates_iff.mp hh_dom (y.1, qStrip) hy_mem_del
    rw [broadcastHears_iff] at ha
    refine ⟨(u, colMap a), ?_⟩
    rw [broadcastHears_iff]
    have hhPush_val : hPush (u, colMap a) = h (u, a) := by
      dsimp [hPush]
      split_ifs with hex
      · rw [hcolMap_inj hex.choose_spec]
      · exact (hex ⟨a, rfl⟩).elim
    have hdist : (G □ cycleGraph (n₀ - Scyc.card)).edist (u, colMap a) y ≤
        (G □ pathGraph (k - i)).edist (u, a) (y.1, qStrip) := by
      have hy_pair : y = (y.1, colMap qStrip) := Prod.ext rfl hcol_qStrip.symm
      rw [hy_pair, edist_boxProd, edist_boxProd]
      exact add_le_add le_rfl (hcolMap_edist a qStrip)
    exact ⟨hhPush_val ▸ ha.1, hdist.trans (ha.2.trans (by rw [hhPush_val]))⟩
  let f''' := broadcastSup f'' hPush
  have hf'''_lim : IsLimitedBroadcast 2 f''' :=
    isLimitedBroadcast_broadcastSup_iff.mpr ⟨hf''_lim, hhPush_lim⟩
  have hf'''_dom : (G □ cycleGraph (n₀ - Scyc.card)).IsDominatingBroadcast f''' := by
    rw [isDominatingBroadcast_def]
    let T : Set (V × Fin (n₀ - Scyc.card)) :=
      {y | (y.1, (eCyc.symm y.2).val) ∈ (G □ cycleGraph n₀).broadcastRange gCyc}
    have huniv : (Set.univ \ T) ∪ T = Set.univ := Set.sdiff_union_self.trans (by simp)
    rw [← huniv]
    exact hf''_dom.broadcastSup_union hhPush_dom
  have hih_le : B (n₀ - i) ≤ (G □ cycleGraph (n₀ - Scyc.card)).limitedBroadcastDomNum 2 := by
    rw [hScyc_card]
    exact hbase (n₀ - i) (by rw [← hScyc_card]; exact h3_le) (by omega)
  have hle_dom :=
    (G □ cycleGraph (n₀ - Scyc.card)).limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast
      (isLimitedDominatingBroadcast_iff.mpr ⟨hf'''_lim, hf'''_dom⟩)
  have hle_sup := broadcastCost_broadcastSup_le f'' hPush
  have hpart :=
    broadcastCost_add_broadcastMaskSub_of_eq_zero_or_eq (stripPush_eq_zero_or_eq hk_le_n₀ j₀ hg_sub)
  have hcost_g : broadcastCost gCyc = broadcastCost g := broadcastCost_stripPush hk_le_n₀ j₀ g
  have hm_ne_top : boundStepMax B n₀ i ≠ ⊤ := by
    intro htop; rw [htop] at hh_cost; simp at hh_cost
  have hh_cost_nat : broadcastCost h + (boundStepMax B n₀ i).toNat ≤ broadcastCost g := by
    rw [← ENat.natCast_toNat hm_ne_top] at hh_cost
    exact_mod_cast hh_cost
  have hstep_enat : (B n₀ : ℕ∞) ≤ (B (n₀ - i) : ℕ∞) + boundStepMax B n₀ i :=
    le_add_boundStepMax B n₀ i
  have hstep_nat : B n₀ ≤ B (n₀ - i) + (boundStepMax B n₀ i).toNat := by
    rw [← ENat.natCast_toNat hm_ne_top] at hstep_enat
    exact_mod_cast hstep_enat
  dsimp only [f''', f'', f', gCyc] at hf''_cost hle_dom hle_sup hcost_g
  omega

/-- Certificate characterization of `sortedRangeCols R`: if `colRangeCount R` agrees with `cnt`
and `L` is a permutation of the positive-count columns ordered by descending `cnt` (ties broken
by `≤`), then `sortedRangeCols R = L`. -/
lemma sortedRangeCols_eq_of_perm_of_pairwise {V : Type*} [Fintype V] {k : ℕ}
    {R : Set (V × Fin k)} {cnt : Fin k → ℕ} (hcnt : ∀ j, colRangeCount R j = cnt j)
    {L : List (Fin k)}
    (hperm : ((List.finRange k).filter (fun j ↦ decide (0 < cnt j))).Perm L)
    (hpair : L.Pairwise (fun j₁ j₂ ↦ cnt j₂ < cnt j₁ ∨ (cnt j₁ = cnt j₂ ∧ j₁ ≤ j₂))) :
    sortedRangeCols R = L := by
  rw [sortedRangeCols_def]
  simp_rw [hcnt]
  let le : Fin k → Fin k → Bool := fun j₁ j₂ ↦
    decide (cnt j₂ < cnt j₁ ∨ (cnt j₁ = cnt j₂ ∧ j₁ ≤ j₂))
  have htot : ∀ a b : Fin k, (le a b || le b a) = true := fun a b ↦ by
    simp only [Bool.or_eq_true, le, decide_eq_true_eq, Fin.le_def]; omega
  have htrans : IsTrans (Fin k) (fun a b ↦ le a b = true) :=
    ⟨fun a b c hab hbc ↦ by simp only [le, decide_eq_true_eq, Fin.le_def] at hab hbc ⊢; omega⟩
  have hp1 : (((List.finRange k).filter (fun j ↦ decide (0 < cnt j))).mergeSort le).Pairwise
      (fun a b ↦ le a b = true) :=
    List.pairwise_mergeSort htrans.trans htot _
  have hp2 : L.Pairwise (fun a b ↦ le a b = true) :=
    hpair.imp fun h ↦ decide_eq_true h
  have hp : (((List.finRange k).filter (fun j ↦ decide (0 < cnt j))).mergeSort le).Perm L :=
    (List.mergeSort_perm _ le).trans hperm
  exact hp.eq_of_pairwise (fun a b _ _ hab hba ↦ by
    simp only [le, decide_eq_true_eq, Fin.le_def] at hab hba
    exact Fin.ext (by omega)) hp1 hp2

private def pathFiveWindowG (x : Fin 5 × Fin 16) : ℕ :=
  if x = (0, 7) then 2
  else if x = (2, 9) ∨ x = (3, 6) ∨ x = (4, 8) ∨ x = (1, 11) ∨ x = (1, 4) then 1
  else 0

private def pathFiveCompressedH (x : Fin 5 × Fin 12) : ℕ :=
  if x = (1, 5) then 2 else if x = (1, 7) then 1 else 0

private def pathFiveWindowRangeDec (x : Fin 5 × Fin 16) : Bool :=
  (List.finRange 5).any fun r ↦
    (List.finRange 16).any fun c ↦
      let v := pathFiveWindowG (r, c)
      0 < v && Int.natAbs ((r.val : ℤ) - (x.1.val : ℤ)) +
        Int.natAbs ((c.val : ℤ) - (x.2.val : ℤ)) ≤ v

private def pathFiveWindowColCnt (j : Fin 16) : ℕ :=
  ((List.finRange 5).filter fun v ↦ pathFiveWindowRangeDec (v, j)).length

private lemma mem_broadcastRange_pathFiveWindowG (x : Fin 5 × Fin 16) :
    x ∈ (pathGraph 5 □ pathGraph 16).broadcastRange pathFiveWindowG ↔
      pathFiveWindowRangeDec x = true := by
  rw [mem_broadcastRange]
  simp only [broadcastHears_iff, edist_boxProd, edist_pathGraph, pathFiveWindowRangeDec,
    List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hpos, hdist⟩
    refine ⟨u.1, u.2, hpos, ?_⟩
    exact_mod_cast hdist
  · rintro ⟨r, c, hpos, hdist⟩
    refine ⟨(r, c), hpos, ?_⟩
    exact_mod_cast hdist

/-- On `pathGraph 5 □ pathGraph 16`, the `2`-limited broadcast assigning `2` to `(0, 7)` and `1`
to `(2, 9)`, `(3, 6)`, `(4, 8)`, `(1, 11)`, and `(1, 4)` has broadcast cost `7`, puts its four
densest range columns at `[6, 7, 8, 9]`, and satisfies `GridInductiveArgument` at `i = 4` via the
cost-`3` broadcast assigning `2` to `(1, 5)` and `1` to `(1, 7)` under `boundStepMax id 17`. -/
theorem pathGraph_five_window_inductiveArgument :
    let g : Fin 5 × Fin 16 → ℕ := fun x ↦
      if x = (0, 7) then 2
      else if x = (2, 9) ∨ x = (3, 6) ∨ x = (4, 8) ∨ x = (1, 11) ∨ x = (1, 4) then 1
      else 0
    broadcastCost g = 7 ∧
      (sortedRangeCols ((pathGraph 5 □ pathGraph 16).broadcastRange g)).take 4 = [6, 7, 8, 9] ∧
      GridInductiveArgument (pathGraph 5) 16 ((pathGraph 5 □ pathGraph 16).broadcastRange g) 7
        (boundStepMax id 17) := by
  change broadcastCost pathFiveWindowG = 7 ∧
      (sortedRangeCols ((pathGraph 5 □ pathGraph 16).broadcastRange pathFiveWindowG)).take 4 =
        [6, 7, 8, 9] ∧
      GridInductiveArgument (pathGraph 5) 16
        ((pathGraph 5 □ pathGraph 16).broadcastRange pathFiveWindowG) 7 (boundStepMax id 17)
  have hcost_g : broadcastCost pathFiveWindowG = 7 := by
    rw [broadcastCost_def]; decide
  have hcolCount : ∀ j : Fin 16,
      colRangeCount ((pathGraph 5 □ pathGraph 16).broadcastRange pathFiveWindowG) j =
        pathFiveWindowColCnt j := by
    intro j
    let instDec :
        DecidablePred (· ∈ (pathGraph 5 □ pathGraph 16).broadcastRange pathFiveWindowG) :=
      fun x ↦ decidable_of_iff (pathFiveWindowRangeDec x = true)
        (mem_broadcastRange_pathFiveWindowG x).symm
    rw [@colRangeCount_eq_card_filter _ _ _ _ instDec]
    have hfilt :
        @Finset.filter (Fin 5)
          (fun v ↦ (v, j) ∈ (pathGraph 5 □ pathGraph 16).broadcastRange pathFiveWindowG)
          (fun v ↦ instDec (v, j)) Finset.univ =
        Finset.univ.filter (fun v : Fin 5 ↦ pathFiveWindowRangeDec (v, j) = true) :=
      Finset.filter_congr fun v _ ↦ mem_broadcastRange_pathFiveWindowG (v, j)
    rw [hfilt]
    revert j
    decide
  have hsorted_full :
      sortedRangeCols ((pathGraph 5 □ pathGraph 16).broadcastRange pathFiveWindowG) =
        [6, 7, 8, 9, 4, 5, 11, 10, 3, 12] :=
    sortedRangeCols_eq_of_perm_of_pairwise hcolCount (by decide) (by decide)
  have hsort :
      (sortedRangeCols ((pathGraph 5 □ pathGraph 16).broadcastRange pathFiveWindowG)).take 4 =
        [6, 7, 8, 9] := by
    rw [hsorted_full]; rfl
  have hlen :
      4 ≤ (sortedRangeCols
        ((pathGraph 5 □ pathGraph 16).broadcastRange pathFiveWindowG)).length := by
    rw [hsorted_full]; decide
  have hS_eq :
      ((sortedRangeCols
        ((pathGraph 5 □ pathGraph 16).broadcastRange pathFiveWindowG)).take 4).toFinset =
        ({6, 7, 8, 9} : Finset (Fin 16)) := by
    rw [hsort]; decide
  have hlim_h : IsLimitedBroadcast 2 pathFiveCompressedH := by
    rw [isLimitedBroadcast_iff]; decide
  have hcost_h : broadcastCost pathFiveCompressedH = 3 := by
    rw [broadcastCost_def]; decide
  have hdom_h : (pathGraph 5 □ pathGraph 12).BroadcastDominates pathFiveCompressedH
      (deleteStripColsSet ({6, 7, 8, 9} : Finset (Fin 16))
        ((pathGraph 5 □ pathGraph 16).broadcastRange pathFiveWindowG)) := by
    rw [broadcastDominates_iff]
    rintro y hy
    rw [mem_deleteStripColsSet] at hy
    rcases hy with ⟨j, hjS, hjIdx, hjR⟩
    rw [mem_broadcastRange_pathFiveWindowG] at hjR
    have hcov : ∀ (y : Fin 5 × Fin 12) (j : Fin 16),
        j ∉ ({6, 7, 8, 9} : Finset (Fin 16)) →
        stripRetainedIndex ({6, 7, 8, 9} : Finset (Fin 16)) j = y.2.val →
        pathFiveWindowRangeDec (y.1, j) = true →
        ∃ u : Fin 5 × Fin 12, 0 < pathFiveCompressedH u ∧
          Int.natAbs ((u.1.val : ℤ) - (y.1.val : ℤ)) +
            Int.natAbs ((u.2.val : ℤ) - (y.2.val : ℤ)) ≤ pathFiveCompressedH u := by
      simp_rw [stripRetainedIndex_def]
      decide
    obtain ⟨u, hu_pos, hu_dist⟩ := hcov y j hjS hjIdx hjR
    refine ⟨u, broadcastHears_iff.mpr ⟨hu_pos, ?_⟩⟩
    rw [edist_boxProd, edist_pathGraph, edist_pathGraph]
    exact_mod_cast hu_dist
  have hstep : boundStepMax id 17 4 = 4 := by
    rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, coe_nat_eq_boundStepMax_iff_int]
    exact ⟨fun n hn ↦ by dsimp [id]; omega, 17, le_rfl, by decide⟩
  refine ⟨hcost_g, hsort, gridInductiveArgument_iff.mpr ⟨4, by decide, hlen,
    pathFiveCompressedH, hlim_h, ?_, ?_⟩⟩
  · simpa [hS_eq] using hdom_h
  · rw [hcost_h, hstep]; norm_num

end InductiveColumnDeletion

end Papers.arxiv_2110_08943
