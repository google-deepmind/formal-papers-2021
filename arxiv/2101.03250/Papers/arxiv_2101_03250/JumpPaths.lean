module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Process.Stopping

import Mathlib.Tactic.Positivity

/-!
# Càdlàg Jump Paths, Dyadic Jump Counting, and Stopping-Time Filtrations

Pathwise finite-activity càdlàg jump paths on `ℝ≥0`, ordered jump epochs, the uniform supremum
seminorm `supNormOn` on `[0, T]`, `TauCeti.nnvolume`-nullness of jump sets, eventual recovery of
`jumpCount` along dyadic grids, raw-filtration measurability and stopping times for
horizon-capped jump epochs `jumpEpochTrunc`, and epoch-telescoping identities.

## Main declarations

* `IsCadlagJumpPath`, `isCadlagJumpPath_iff`, `isCadlagJumpPath_iff_isCadlag`, `jumpLeftLimit`,
  `jumpTimesSet`, `jumpTimesFinset`, `jumpCount`, `jumpEpoch`, and piecewise-constancy /
  horizon-consistency APIs.
* `supNormOn`, `supNormOn_*`, `abs_le_supNormOn*`, `isCadlagJumpPath_const`,
  `isCadlagJumpPath_singleJump`, `jumpCount_singleJump`.
* `IsCadlagJumpPath.nnvolume_jumpTimesSet_eq_zero`, `IsCadlagJumpPath.ae_jumpLeftLimit_eq`,
  `IsCadlagJumpPath.ae_comp_jumpLeftLimit_eq`, `dyadicJumpCount`,
  `IsCadlagJumpPath.exists_dyadic_jumpCount_eq`, `IsCadlagJumpPath.tendsto_dyadicJumpCount`.
* `measurable_dyadicJumpCount`, `measurable_jumpCount`, `stronglyMeasurable_jumpCount`,
  `jumpEpochTrunc`, `isStoppingTime_jumpEpochTrunc`, `sum_jumpEpochs_eq`,
  `IsCadlagJumpPath.sub_eq_sum_jumpEpochs`.

## Source correspondence

* `On_Wong_Zakai_approximations_for_MMSDE.tex`
  (`arXiv:2101.03250v2`): Sections 1, 2 (Theorem 2.3, Eq. (2.2)),
  3.1, 3.2, 4.1, and 4.2 (Eq. (4.7)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_03250

open Filter Set Topology MeasureTheory
open scoped NNReal

/-! ### 1. Càdlàg Jump Paths, Left Limits, and Ordered Jump Epochs on `ℝ≥0` -/

section JumpPaths

/-- A path `J : ℝ≥0 → E` is a piecewise-constant càdlàg jump path if it is locally constant from
the right at every `t ≥ 0` and locally constant from the left at every `t > 0`. -/
@[expose] def IsCadlagJumpPath {E : Type*} (J : ℝ≥0 → E) : Prop :=
  (∀ t : ℝ≥0, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s : ℝ≥0, t ≤ s → s < t + δ → J s = J t) ∧
    (∀ t : ℝ≥0, 0 < t → ∃ δ : ℝ≥0, 0 < δ ∧ ∃ e : E, ∀ s : ℝ≥0, s < t → t < s + δ → J s = e)

@[grind =]
theorem isCadlagJumpPath_iff {E : Type*} (J : ℝ≥0 → E) :
    IsCadlagJumpPath J ↔
      (∀ t : ℝ≥0, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s : ℝ≥0, t ≤ s → s < t + δ → J s = J t) ∧
        (∀ t : ℝ≥0, 0 < t →
          ∃ δ : ℝ≥0, 0 < δ ∧ ∃ e : E, ∀ s : ℝ≥0, s < t → t < s + δ → J s = e) := Iff.rfl

/-- Under the discrete topology on `E`, `IsCadlagJumpPath J` is equivalent to `IsCadlag J`. -/
theorem isCadlagJumpPath_iff_isCadlag {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {J : ℝ≥0 → E} : IsCadlagJumpPath J ↔ IsCadlag J := by
  constructor
  · rintro ⟨hR, hL⟩
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · obtain ⟨δ, hδ, hconst⟩ := hR t
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      exact (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_of_pos_right t hδ)).mpr
        ⟨t + δ, lt_add_of_pos_right t hδ, fun s hs ↦ hconst s hs.1.le hs.2⟩
    · by_cases ht : t = 0
      · subst ht; exact ⟨J 0, (by simp [nhdsWithin] : (𝓝[<] (0 : ℝ≥0)) = ⊥) ▸ tendsto_bot⟩
      · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht
        obtain ⟨δ, hδ, e, hconst⟩ := hL t ht_pos
        refine ⟨e, ?_⟩; rw [nhds_discrete, tendsto_pure]
        refine (mem_nhdsLT_iff_exists_Ioo_subset' ht_pos).mpr
          ⟨t - δ, tsub_lt_self ht_pos hδ, fun s hs ↦ hconst s hs.2 ?_⟩
        by_cases hle : δ ≤ t
        · exact (tsub_add_cancel_of_le hle).symm.trans_lt (by gcongr; exact hs.1)
        · exact (not_le.mp hle).trans (lt_add_of_pos_left δ (lt_of_le_of_lt zero_le hs.1))
  · intro hC
    refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
    · have hrc := hC.isRightContinuous t
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure] at hrc
      obtain ⟨u, (htu : t < u), hu⟩ :=
        (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_of_pos_right t zero_lt_one)).mp hrc
      exact ⟨u - t, tsub_pos_of_lt htu, fun s hts hsu ↦
        hts.eq_or_lt.elim (fun h ↦ h ▸ rfl)
          (fun hlt ↦ hu ⟨hlt, by rwa [add_tsub_cancel_of_le htu.le] at hsu⟩)⟩
    · obtain ⟨e, he⟩ := hC.tendsto_nhdsLT t; rw [nhds_discrete, tendsto_pure] at he
      obtain ⟨l, (hlt : l < t), hl⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).mp he
      exact ⟨t - l, tsub_pos_of_lt hlt, e, fun s hst hts ↦
        hl ⟨lt_of_add_lt_add_right (a := t - l) (by rwa [add_tsub_cancel_of_le hlt.le]), hst⟩⟩

/-- Left limit `J_{t-}` of a path `J : ℝ≥0 → E` at `t : ℝ≥0`. -/
noncomputable def jumpLeftLimit {E : Type*} (J : ℝ≥0 → E) (t : ℝ≥0) : E :=
  @ite E (t = 0) (Classical.propDecidable _) (J 0)
    (@dite E (∃ e : E, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s : ℝ≥0, s < t → t < s + δ → J s = e)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ J t))

theorem jumpLeftLimit_def {E : Type*} (J : ℝ≥0 → E) (t : ℝ≥0) :
    jumpLeftLimit J t =
      @ite E (t = 0) (Classical.propDecidable _) (J 0)
        (@dite E (∃ e : E, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s : ℝ≥0, s < t → t < s + δ → J s = e)
          (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ J t)) := by rfl

@[simp, grind =]
theorem jumpLeftLimit_zero {E : Type*} (J : ℝ≥0 → E) : jumpLeftLimit J 0 = J 0 := by
  simp [jumpLeftLimit]

private lemma eq_of_left_const {E : Type*} {J : ℝ≥0 → E} {t δ₁ δ₂ : ℝ≥0} {e₁ e₂ : E}
    (ht : 0 < t) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (h₁ : ∀ s : ℝ≥0, s < t → t < s + δ₁ → J s = e₁)
    (h₂ : ∀ s : ℝ≥0, s < t → t < s + δ₂ → J s = e₂) : e₁ = e₂ := by
  let η : ℝ≥0 := min (min δ₁ δ₂ / 2) (t / 2)
  have hη : 0 < η := lt_min (half_pos (lt_min hδ₁ hδ₂)) (half_pos ht)
  have hs : t < (t - η) + min δ₁ δ₂ :=
    (tsub_add_cancel_of_le ((min_le_right _ _).trans (NNReal.half_le_self t))).symm.trans_lt
      (by gcongr; exact (min_le_left _ _).trans_lt (NNReal.half_lt_self (lt_min hδ₁ hδ₂).ne'))
  exact (h₁ _ (tsub_lt_self ht hη) (hs.trans_le (by gcongr; exact min_le_left _ _))).symm.trans
    (h₂ _ (tsub_lt_self ht hη) (hs.trans_le (by gcongr; exact min_le_right _ _)))

theorem jumpLeftLimit_eq_of_eventually {E : Type*} {J : ℝ≥0 → E} {t δ : ℝ≥0} {e : E}
    (ht : 0 < t) (hδ : 0 < δ) (h : ∀ s : ℝ≥0, s < t → t < s + δ → J s = e) :
    jumpLeftLimit J t = e := by
  classical
  have hex : ∃ e' : E, ∃ δ' : ℝ≥0, 0 < δ' ∧ ∀ s : ℝ≥0, s < t → t < s + δ' → J s = e' :=
    ⟨e, δ, hδ, h⟩
  obtain ⟨δ', hδ', h'⟩ := hex.choose_spec
  exact (by simp [jumpLeftLimit, ht.ne', hex] : jumpLeftLimit J t = hex.choose).trans
    (eq_of_left_const ht hδ' hδ h' h)

theorem jumpLeftLimit_spec {E : Type*} {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {t : ℝ≥0}
    (ht : 0 < t) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s : ℝ≥0, s < t → t < s + δ → J s = jumpLeftLimit J t := by
  obtain ⟨δ, hδ, e, he⟩ := hJ.2 t ht
  exact ⟨δ, hδ, fun s hst hts ↦ (jumpLeftLimit_eq_of_eventually ht hδ he).symm ▸ he s hst hts⟩

theorem jumpLeftLimit_eq_of_const_on_Ioo {E : Type*} {J : ℝ≥0 → E} {a t : ℝ≥0} {e : E}
    (hat : a < t) (h : ∀ s ∈ Ioo a t, J s = e) : jumpLeftLimit J t = e :=
  jumpLeftLimit_eq_of_eventually (lt_of_le_of_lt zero_le hat) (tsub_pos_of_lt hat)
    fun s hst hts ↦ h s ⟨lt_of_add_lt_add_right (a := t - a)
      (by rwa [add_tsub_cancel_of_le hat.le]), hst⟩

theorem jumpLeftLimit_eq_self_of_const_on_Ioo {E : Type*} {J : ℝ≥0 → E} {a t : ℝ≥0}
    (hat : a < t) (h : ∀ s ∈ Ioo a t, J s = J t) : jumpLeftLimit J t = J t :=
  jumpLeftLimit_eq_of_const_on_Ioo hat h

/-- Set `{s ∈ (0, T] | J_{s-} ≠ J_s}` of jump times of `J` on `(0, T]`. -/
@[expose] def jumpTimesSet {E : Type*} (J : ℝ≥0 → E) (T : ℝ≥0) : Set ℝ≥0 :=
  {s | 0 < s ∧ s ≤ T ∧ jumpLeftLimit J s ≠ J s}

theorem jumpTimesSet_def {E : Type*} (J : ℝ≥0 → E) (T : ℝ≥0) :
    jumpTimesSet J T = {s | 0 < s ∧ s ≤ T ∧ jumpLeftLimit J s ≠ J s} := by rfl

@[grind =]
theorem mem_jumpTimesSet_iff {E : Type*} {J : ℝ≥0 → E} {T s : ℝ≥0} :
    s ∈ jumpTimesSet J T ↔ 0 < s ∧ s ≤ T ∧ jumpLeftLimit J s ≠ J s := Iff.rfl

/-- Every càdlàg jump path `J` has only finitely many jump times in `(0, T]`. -/
theorem IsCadlagJumpPath.finite_jumpTimesSet {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) (T : ℝ≥0) : (jumpTimesSet J T).Finite := by
  have hisol : ∀ t : ℝ≥0, ∃ U : Set ℝ≥0, IsOpen U ∧ t ∈ U ∧
      ∀ s ∈ U, s ∈ jumpTimesSet J T → s = t := by
    intro t; obtain ⟨δR, hδR, hR⟩ := hJ.1 t
    have hnoR : ∀ s ∈ Ioo t (t + δR), s ∉ jumpTimesSet J T := fun s hs hmem ↦
      hmem.2.2 (jumpLeftLimit_eq_self_of_const_on_Ioo hs.1 fun u hu ↦
        (hR u hu.1.le (hu.2.trans hs.2)).trans (hR s hs.1.le hs.2).symm)
    by_cases ht : t = 0
    · subst ht; exact ⟨Iio δR, isOpen_Iio, hδR, fun s hs hmem ↦
        (hnoR s ⟨hmem.1, by simpa only [zero_add] using mem_Iio.mp hs⟩ hmem).elim⟩
    · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht
      obtain ⟨δL, hδL, e, hL⟩ := hJ.2 t ht_pos
      have hL_Ioo : ∀ u ∈ Ioo (t - δL) t, J u = e := fun u hu ↦ hL u hu.2 <| by
        by_cases hle : δL ≤ t
        · exact (tsub_add_cancel_of_le hle).symm.trans_lt (by gcongr; exact hu.1)
        · exact (not_le.mp hle).trans (lt_add_of_pos_left δL (lt_of_le_of_lt zero_le hu.1))
      refine ⟨Ioo (t - δL) (t + δR), isOpen_Ioo,
        ⟨tsub_lt_self ht_pos hδL, lt_add_of_pos_right t hδR⟩, fun s hs hmem ↦ ?_⟩
      rcases lt_trichotomy s t with hst | rfl | hts
      · exact (hmem.2.2 (jumpLeftLimit_eq_self_of_const_on_Ioo hs.1 fun u hu ↦
          (hL_Ioo u ⟨hu.1, hu.2.trans hst⟩).trans (hL_Ioo s ⟨hs.1, hst⟩).symm)).elim
      · rfl
      · exact (hnoR s ⟨hts, hs.2⟩ hmem).elim
  choose U hU_open htU hU_isol using hisol
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U hU_open fun t _ ↦ mem_iUnion.mpr ⟨t, htU t⟩
  refine F.finite_toSet.subset fun s hs ↦ ?_
  obtain ⟨t, htF, hsU⟩ := mem_iUnion₂.mp (hF ⟨zero_le, hs.2.1⟩)
  exact hU_isol t s hsU hs ▸ htF

/-- Finite set of jump times of `J` on `(0, T]`. -/
noncomputable def jumpTimesFinset {E : Type*} (J : ℝ≥0 → E) (T : ℝ≥0) : Finset ℝ≥0 :=
  @dite (Finset ℝ≥0) (jumpTimesSet J T).Finite (Classical.propDecidable _)
    (fun h ↦ h.toFinset) (fun _ ↦ ∅)

theorem jumpTimesFinset_def {E : Type*} (J : ℝ≥0 → E) (T : ℝ≥0) :
    jumpTimesFinset J T =
      @dite (Finset ℝ≥0) (jumpTimesSet J T).Finite (Classical.propDecidable _)
        (fun h ↦ h.toFinset) (fun _ ↦ ∅) := by rfl

theorem mem_jumpTimesFinset_iff {E : Type*} {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    {T s : ℝ≥0} : s ∈ jumpTimesFinset J T ↔ s ∈ jumpTimesSet J T := by
  classical
  simp [jumpTimesFinset, hJ.finite_jumpTimesSet T]

/-- Number `N_T = #{s ∈ (0, T] : J_{s-} ≠ J_s}` of jumps of `J` on `(0, T]`. -/
noncomputable def jumpCount {E : Type*} (J : ℝ≥0 → E) (T : ℝ≥0) : ℕ :=
  (jumpTimesFinset J T).card

theorem jumpCount_def {E : Type*} (J : ℝ≥0 → E) (T : ℝ≥0) :
    jumpCount J T = (jumpTimesFinset J T).card := by rfl

@[simp, grind =]
theorem card_jumpTimesFinset {E : Type*} (J : ℝ≥0 → E) (T : ℝ≥0) :
    (jumpTimesFinset J T).card = jumpCount J T := by rfl

/-- Ordered jump epochs `0 = t_0 < t_1 < ⋯ < t_{N_T} ≤ T` of `J` on `(0, T]`. -/
noncomputable def jumpEpoch {E : Type*} (J : ℝ≥0 → E) (T : ℝ≥0) :
    Fin (jumpCount J T + 1) → ℝ≥0 :=
  Fin.cases 0 (fun k ↦ (jumpTimesFinset J T).orderEmbOfFin (card_jumpTimesFinset J T) k)

theorem jumpEpoch_def {E : Type*} (J : ℝ≥0 → E) (T : ℝ≥0) :
    jumpEpoch J T =
      Fin.cases 0 (fun k ↦ (jumpTimesFinset J T).orderEmbOfFin (card_jumpTimesFinset J T) k) := by
  rfl

@[simp, grind =]
theorem jumpEpoch_zero {E : Type*} (J : ℝ≥0 → E) (T : ℝ≥0) : jumpEpoch J T 0 = 0 := by rfl

theorem jumpEpoch_succ {E : Type*} (J : ℝ≥0 → E) (T : ℝ≥0) (k : Fin (jumpCount J T)) :
    jumpEpoch J T k.succ =
      (jumpTimesFinset J T).orderEmbOfFin (card_jumpTimesFinset J T) k := by rfl

theorem jumpEpoch_succ_mem {E : Type*} {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {T : ℝ≥0}
    (k : Fin (jumpCount J T)) : jumpEpoch J T k.succ ∈ jumpTimesSet J T :=
  (mem_jumpTimesFinset_iff hJ).mp ((jumpTimesFinset J T).orderEmbOfFin_mem rfl k)

theorem jumpEpoch_pos {E : Type*} {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {T : ℝ≥0}
    {k : Fin (jumpCount J T)} : 0 < jumpEpoch J T k.succ := (jumpEpoch_succ_mem hJ k).1

theorem jumpEpoch_le {E : Type*} {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {T : ℝ≥0}
    (k : Fin (jumpCount J T + 1)) : jumpEpoch J T k ≤ T :=
  Fin.cases zero_le (fun j ↦ (jumpEpoch_succ_mem hJ j).2.1) k

theorem strictMono_jumpEpoch {E : Type*} {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {T : ℝ≥0} :
    StrictMono (jumpEpoch J T) := by
  intro i j hij
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · exact (lt_irrefl _ hij).elim
  · simpa only [jumpEpoch_zero] using jumpEpoch_pos hJ (k := j')
  · exact (Fin.not_lt_zero _ hij).elim
  · exact ((jumpTimesFinset J T).orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.mp hij)

theorem mem_jumpTimesSet_iff_exists_jumpEpoch {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) {T s : ℝ≥0} :
    s ∈ jumpTimesSet J T ↔ ∃ k : Fin (jumpCount J T), jumpEpoch J T k.succ = s := by
  refine ⟨fun hs ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ jumpEpoch_succ_mem hJ k⟩
  have hsF : s ∈ (jumpTimesFinset J T : Set ℝ≥0) :=
    Finset.mem_coe.mpr ((mem_jumpTimesFinset_iff hJ).mpr hs)
  rwa [← (jumpTimesFinset J T).range_orderEmbOfFin rfl] at hsF

/-- If `J` has no jumps in `(a, b]`, then `J` is constant on `[a, b]`. -/
theorem IsCadlagJumpPath.eq_of_no_jump_Ioc {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) {a b : ℝ≥0}
    (hno : ∀ u ∈ Ioc a b, jumpLeftLimit J u = J u) {s : ℝ≥0} (hs : s ∈ Icc a b) :
    J s = J a := by
  by_contra hne
  let B : Set ℝ≥0 := {u ∈ Icc a b | J u ≠ J a}
  have hsB : s ∈ B := ⟨hs, hne⟩
  let c : ℝ≥0 := sInf B
  have hac : a ≤ c := le_csInf ⟨s, hsB⟩ fun u hu ↦ hu.1.1
  have hcb : c ≤ b := (csInf_le (OrderBot.bddBelow B) hsB).trans hs.2
  obtain ⟨δR, hδR, hR⟩ := hJ.1 c
  obtain ⟨u, huB, huc⟩ := exists_lt_of_csInf_lt ⟨s, hsB⟩ (lt_add_of_pos_right c hδR)
  have hJc_ne : J c ≠ J a := hR u (csInf_le (OrderBot.bddBelow B) huB) huc ▸ huB.2
  have hac_lt : a < c := lt_of_le_of_ne hac fun h ↦ hJc_ne (h ▸ rfl)
  have hconst : ∀ v ∈ Ioo a c, J v = J a := fun v hv ↦ by
    by_contra hv_ne
    exact not_le_of_gt hv.2 (csInf_le (OrderBot.bddBelow B) ⟨⟨hv.1.le, hv.2.le.trans hcb⟩, hv_ne⟩)
  exact hJc_ne ((hno c ⟨hac_lt, hcb⟩).symm.trans (jumpLeftLimit_eq_of_const_on_Ioo hac_lt hconst))

/-- On `[t_k, t_{k+1})`, `J` is constant and equal to `J t_k`. -/
theorem IsCadlagJumpPath.eq_on_Ico_jumpEpoch {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) {T : ℝ≥0} (k : Fin (jumpCount J T)) {s : ℝ≥0}
    (hs : s ∈ Ico (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ)) :
    J s = J (jumpEpoch J T k.castSucc) := by
  refine hJ.eq_of_no_jump_Ioc (b := s) (fun u hu ↦ ?_) ⟨hs.1, le_rfl⟩
  by_contra hne
  obtain ⟨j, rfl⟩ := (mem_jumpTimesSet_iff_exists_jumpEpoch hJ).mp
    ⟨lt_of_le_of_lt zero_le hu.1, (hu.2.trans hs.2.le).trans (jumpEpoch_le hJ k.succ), hne⟩
  have hlt1 := (strictMono_jumpEpoch hJ).lt_iff_lt.mp hu.1
  have hlt2 := (strictMono_jumpEpoch hJ).lt_iff_lt.mp (lt_of_le_of_lt hu.2 hs.2)
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt1 hlt2; omega

/-- On `[t_{N_T}, T]`, `J` is constant and equal to `J t_{N_T}`. -/
theorem IsCadlagJumpPath.eq_on_Icc_last_jumpEpoch {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) {T : ℝ≥0} {s : ℝ≥0}
    (hs : s ∈ Icc (jumpEpoch J T (Fin.last (jumpCount J T))) T) :
    J s = J (jumpEpoch J T (Fin.last (jumpCount J T))) := by
  refine hJ.eq_of_no_jump_Ioc (b := T) (fun u hu ↦ ?_) hs
  by_contra hne
  obtain ⟨j, rfl⟩ := (mem_jumpTimesSet_iff_exists_jumpEpoch hJ).mp
    ⟨lt_of_le_of_lt zero_le hu.1, hu.2, hne⟩
  exact not_le_of_gt ((strictMono_jumpEpoch hJ).lt_iff_lt.mp hu.1) (Fin.le_last j.succ)

/-- At `t_{k+1}`, the left limit `J_{t_{k+1}-}` equals `J t_k`. -/
theorem IsCadlagJumpPath.jumpLeftLimit_jumpEpoch_succ {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) {T : ℝ≥0} (k : Fin (jumpCount J T)) :
    jumpLeftLimit J (jumpEpoch J T k.succ) = J (jumpEpoch J T k.castSucc) :=
  jumpLeftLimit_eq_of_const_on_Ioo (strictMono_jumpEpoch hJ Fin.castSucc_lt_succ)
    fun _ hs ↦ hJ.eq_on_Ico_jumpEpoch k ⟨hs.1.le, hs.2⟩

/-- Every `s ∈ [0, T]` lies in `[t_k, t_{k+1})` for some `k` or in `[t_{N_T}, T]`. -/
theorem mem_Ico_or_Icc_jumpEpoch {E : Type*} (J : ℝ≥0 → E) {T s : ℝ≥0} (hs : s ≤ T) :
    (∃ k : Fin (jumpCount J T),
        s ∈ Ico (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ)) ∨
      s ∈ Icc (jumpEpoch J T (Fin.last (jumpCount J T))) T := by
  by_cases hlast : jumpEpoch J T (Fin.last (jumpCount J T)) ≤ s
  · exact Or.inr ⟨hlast, hs⟩
  · push Not at hlast
    have hn_pos : 0 < jumpCount J T := by
      by_contra h0
      have h0_eq : jumpEpoch J T (Fin.last (jumpCount J T)) = 0 :=
        (congrArg (jumpEpoch J T) (Fin.ext (Nat.eq_zero_of_not_pos h0))).trans (jumpEpoch_zero J T)
      exact not_le_of_gt hlast (h0_eq ▸ zero_le)
    let S := Finset.univ.filter fun k : Fin (jumpCount J T) ↦ s < jumpEpoch J T k.succ
    have hS_ne : S.Nonempty := ⟨⟨jumpCount J T - 1, Nat.sub_lt hn_pos Nat.one_pos⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        convert hlast using 2; ext; simp [Fin.val_last, Nat.sub_add_cancel hn_pos]⟩⟩
    let k := S.min' hS_ne
    refine Or.inl ⟨k, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2⟩
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
    · have hk0' : k.castSucc = 0 := Fin.ext hk0; rw [hk0', jumpEpoch_zero]; exact zero_le
    · let kp : Fin (jumpCount J T) := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
      have hkp : kp ∉ S := fun h ↦
        not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.sub_lt hk_pos Nat.one_pos)) (Finset.min'_le S kp h)
      have hcast : k.castSucc = kp.succ := Fin.ext (by simp [kp, Nat.sub_add_cancel hk_pos])
      simpa [S, kp, hcast] using hkp

theorem IsCadlagJumpPath.jumpCount_mono {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂) : jumpCount J T₁ ≤ jumpCount J T₂ :=
  Finset.card_le_card fun _ hs ↦ (mem_jumpTimesFinset_iff hJ).mpr <|
    let h := (mem_jumpTimesFinset_iff hJ).mp hs; ⟨h.1, h.2.1.trans hT, h.2.2⟩

/-- Horizon consistency of `jumpEpoch` for `T₁ ≤ T₂`. -/
theorem IsCadlagJumpPath.jumpEpoch_eq_of_le {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂) (k : Fin (jumpCount J T₁ + 1)) :
    jumpEpoch J T₂ ⟨k.1, Nat.lt_of_lt_of_le k.2
      (Nat.add_le_add_right (hJ.jumpCount_mono hT) 1)⟩ = jumpEpoch J T₁ k := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · rfl
  have hcard := hJ.jumpCount_mono hT
  let S₁ := jumpTimesFinset J T₁; let S₂ := jumpTimesFinset J T₂
  let f : Fin (jumpCount J T₁) → ℝ≥0 := fun i ↦
    S₂.orderEmbOfFin rfl ⟨i.1, Nat.lt_of_lt_of_le i.2 hcard⟩
  have hf_mem : ∀ i : Fin (jumpCount J T₁), f i ∈ S₁ := fun i ↦ by
    have hi_S₂ : f i ∈ jumpTimesSet J T₂ :=
      (mem_jumpTimesFinset_iff hJ).mp (S₂.orderEmbOfFin_mem rfl _)
    rw [mem_jumpTimesFinset_iff hJ]; refine ⟨hi_S₂.1, ?_, hi_S₂.2.2⟩
    by_contra hgt; push Not at hgt
    have hsub : S₁ ⊆ Finset.image (S₂.orderEmbOfFin rfl)
        (Finset.univ.filter fun m : Fin (jumpCount J T₂) ↦ m.1 < i.1) := fun x hx ↦ by
      have hx₁ := (mem_jumpTimesFinset_iff hJ).mp hx
      have hx₂ : x ∈ (S₂ : Set ℝ≥0) := Finset.mem_coe.mpr
        ((mem_jumpTimesFinset_iff hJ).mpr ⟨hx₁.1, hx₁.2.1.trans hT, hx₁.2.2⟩)
      rw [← S₂.range_orderEmbOfFin rfl] at hx₂; obtain ⟨m, rfl⟩ := hx₂
      refine Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩, rfl⟩
      by_contra hm; push Not at hm
      exact not_lt_of_ge hx₁.2.1 (lt_of_lt_of_le hgt
        ((S₂.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr hm)))
    have hcard_lt : (Finset.univ.filter fun m : Fin (jumpCount J T₂) ↦ m.1 < i.1).card ≤ i.1 := by
      simpa only [Finset.card_range] using Finset.card_le_card_of_injOn Fin.val
        (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2) (fun _ _ _ _ h ↦ Fin.ext h)
    exact Nat.lt_irrefl _ (lt_of_lt_of_le i.2
      ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard_lt)))
  have hfeq := S₁.orderEmbOfFin_unique rfl hf_mem fun _ _ hi ↦
    (S₂.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hi)
  have hj_succ : (⟨j.succ.1, Nat.lt_of_lt_of_le j.succ.2
      (Nat.add_le_add_right hcard 1)⟩ : Fin (jumpCount J T₂ + 1)) =
      (⟨j.1, Nat.lt_of_lt_of_le j.2 hcard⟩ : Fin (jumpCount J T₂)).succ := Fin.ext rfl
  rw [hj_succ, jumpEpoch_succ, jumpEpoch_succ]; exact congrFun hfeq j

end JumpPaths

/-! ### 2. Uniform Supremum Seminorm on `[0, T]` and Jump-Path Witnesses -/

section SupNormAndWitnesses

/-- Uniform supremum norm `sup_{t ∈ [0, T]} |U t|` of a path `U : ℝ≥0 → ℝ` on `[0, T]`. -/
noncomputable def supNormOn (T : ℝ≥0) (U : ℝ≥0 → ℝ) : ℝ :=
  sSup ((fun t : ℝ≥0 ↦ |U t|) '' Icc 0 T)

theorem supNormOn_def (T : ℝ≥0) (U : ℝ≥0 → ℝ) :
    supNormOn T U = sSup ((fun t : ℝ≥0 ↦ |U t|) '' Icc 0 T) := by rfl

theorem supNormOn_nonneg (T : ℝ≥0) (U : ℝ≥0 → ℝ) : 0 ≤ supNormOn T U :=
  Real.sSup_nonneg fun _ ⟨t, _, ht⟩ ↦ ht ▸ abs_nonneg (U t)

theorem abs_le_supNormOn {T : ℝ≥0} {U : ℝ≥0 → ℝ}
    (hU : BddAbove ((fun s : ℝ≥0 ↦ |U s|) '' Icc 0 T)) {t : ℝ≥0} (ht : t ≤ T) :
    |U t| ≤ supNormOn T U := le_csSup hU ⟨t, ⟨zero_le, ht⟩, rfl⟩

theorem bddAbove_abs_image_Icc_of_isCadlag {U : ℝ≥0 → ℝ} (hU : IsCadlag U) (T : ℝ≥0) :
    BddAbove ((fun s : ℝ≥0 ↦ |U s|) '' Icc 0 T) :=
  (isBounded_image_of_isCadlag_of_isCompact (hU.continuous_comp continuous_abs)
    isCompact_Icc).bddAbove

theorem abs_le_supNormOn_of_isCadlag {U : ℝ≥0 → ℝ} (hU : IsCadlag U) {T t : ℝ≥0} (ht : t ≤ T) :
    |U t| ≤ supNormOn T U := abs_le_supNormOn (bddAbove_abs_image_Icc_of_isCadlag hU T) ht

theorem abs_le_supNormOn_of_continuousOn {T : ℝ≥0} {U : ℝ≥0 → ℝ}
    (hU : ContinuousOn U (Icc 0 T)) {t : ℝ≥0} (ht : t ≤ T) : |U t| ≤ supNormOn T U :=
  abs_le_supNormOn (isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn hU)) ht

theorem supNormOn_le {T : ℝ≥0} {U : ℝ≥0 → ℝ} {C : ℝ}
    (h : ∀ t : ℝ≥0, t ≤ T → |U t| ≤ C) : supNormOn T U ≤ C :=
  csSup_le ⟨|U 0|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h t ht.2

theorem supNormOn_const_mul (T : ℝ≥0) (c : ℝ) (U : ℝ≥0 → ℝ)
    (hU : BddAbove ((fun t : ℝ≥0 ↦ |U t|) '' Icc 0 T)) :
    supNormOn T (fun t ↦ c * U t) = |c| * supNormOn T U := by
  by_cases hc : c = 0
  · subst hc; simpa using le_antisymm (supNormOn_le fun _ _ ↦ by simp) (supNormOn_nonneg T _)
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hcbdd : BddAbove ((fun t : ℝ≥0 ↦ |c * U t|) '' Icc 0 T) :=
      ⟨|c| * hU.some, by rintro _ ⟨t, ht, rfl⟩; simpa only [abs_mul] using
        mul_le_mul_of_nonneg_left (hU.some_mem ⟨t, ht, rfl⟩) hc_pos.le⟩
    refine le_antisymm (supNormOn_le fun t ht ↦ ?_) ((le_div_iff₀' hc_pos).mp (supNormOn_le
      fun t ht ↦ (le_div_iff₀' hc_pos).mpr ?_))
    · simpa only [abs_mul] using mul_le_mul_of_nonneg_left (abs_le_supNormOn hU ht) hc_pos.le
    · have h1 : |c * U t| ≤ supNormOn T fun s ↦ c * U s :=
        le_csSup hcbdd ⟨t, ⟨zero_le, ht⟩, rfl⟩
      simpa only [abs_mul] using h1

@[simp]
theorem supNormOn_neg (T : ℝ≥0) (U : ℝ≥0 → ℝ) :
    supNormOn T (fun t ↦ -U t) = supNormOn T U := by simp only [supNormOn_def, abs_neg]

theorem supNormOn_add_le {T : ℝ≥0} {U V : ℝ≥0 → ℝ}
    (hU : BddAbove ((fun s : ℝ≥0 ↦ |U s|) '' Icc 0 T))
    (hV : BddAbove ((fun s : ℝ≥0 ↦ |V s|) '' Icc 0 T)) :
    supNormOn T (fun t ↦ U t + V t) ≤ supNormOn T U + supNormOn T V :=
  supNormOn_le fun t ht ↦
    (abs_add_le (U t) (V t)).trans (add_le_add (abs_le_supNormOn hU ht) (abs_le_supNormOn hV ht))

theorem supNormOn_sub_le {T : ℝ≥0} {U V : ℝ≥0 → ℝ}
    (hU : BddAbove ((fun s : ℝ≥0 ↦ |U s|) '' Icc 0 T))
    (hV : BddAbove ((fun s : ℝ≥0 ↦ |V s|) '' Icc 0 T)) :
    supNormOn T (fun t ↦ U t - V t) ≤ supNormOn T U + supNormOn T V := by
  simpa only [sub_eq_add_neg, ← supNormOn_neg T V] using
    supNormOn_add_le hU (by simpa only [abs_neg] using hV)

theorem supNormOn_mono {T₁ T₂ : ℝ≥0} {U : ℝ≥0 → ℝ} (hT : T₁ ≤ T₂)
    (hU : BddAbove ((fun s : ℝ≥0 ↦ |U s|) '' Icc 0 T₂)) :
    supNormOn T₁ U ≤ supNormOn T₂ U := supNormOn_le fun _ ht ↦ abs_le_supNormOn hU (ht.trans hT)

@[simp, grind =]
theorem supNormOn_zero (T : ℝ≥0) : supNormOn T 0 = 0 :=
  le_antisymm (supNormOn_le fun _ _ ↦ by simp) (supNormOn_nonneg T 0)

@[simp, grind =]
theorem supNormOn_zero_horizon (U : ℝ≥0 → ℝ) : supNormOn 0 U = |U 0| := by simp [supNormOn_def]

theorem isCadlagJumpPath_const {E : Type*} (e : E) : IsCadlagJumpPath (fun _ : ℝ≥0 ↦ e) :=
  ⟨fun _ ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ rfl⟩, fun _ _ ↦ ⟨1, zero_lt_one, e, fun _ _ _ ↦ rfl⟩⟩

theorem isCadlagJumpPath_singleJump {E : Type*} (τ : ℝ≥0) (e₀ e₁ : E) :
    IsCadlagJumpPath (fun t : ℝ≥0 ↦ if t < τ then e₀ else e₁) := by
  refine ⟨fun t ↦ ?_, fun t _ ↦ ?_⟩
  · by_cases htτ : t < τ
    · exact ⟨τ - t, tsub_pos_of_lt htτ, fun s _ hsτ ↦ by
        simp [htτ, (by rwa [add_tsub_cancel_of_le htτ.le] at hsτ : s < τ)]⟩
    · exact ⟨1, zero_lt_one, fun s hts _ ↦ by simp [htτ, not_lt.mpr ((not_lt.mp htτ).trans hts)]⟩
  · by_cases htτ : t ≤ τ
    · exact ⟨1, zero_lt_one, e₀, fun s hst _ ↦ by simp [lt_of_lt_of_le hst htτ]⟩
    · push Not at htτ
      exact ⟨t - τ, tsub_pos_of_lt htτ, e₁, fun s _ hts ↦ by
        have hτs : τ < s :=
          (add_lt_add_iff_right (t - τ)).mp (by rwa [add_tsub_cancel_of_le htτ.le])
        simp [not_lt.mpr hτs.le]⟩

theorem jumpCount_singleJump {E : Type*} {τ T : ℝ≥0} {e₀ e₁ : E}
    (hτ_pos : 0 < τ) (hτT : τ ≤ T) (hne : e₀ ≠ e₁) :
    jumpCount (fun t : ℝ≥0 ↦ if t < τ then e₀ else e₁) T = 1 := by
  let J : ℝ≥0 → E := fun t ↦ if t < τ then e₀ else e₁
  have hJ := isCadlagJumpPath_singleJump τ e₀ e₁
  have hset : jumpTimesFinset J T = {τ} := by
    ext s; rw [mem_jumpTimesFinset_iff hJ, Finset.mem_singleton, mem_jumpTimesSet_iff]
    refine ⟨fun ⟨hs_pos, _, hs_ne⟩ ↦ ?_, fun hst ↦ ?_⟩
    · rcases lt_trichotomy s τ with hsτ | rfl | hτs
      · exact (hs_ne (jumpLeftLimit_eq_self_of_const_on_Ioo hs_pos fun u hu ↦ by
          simp [hsτ, hu.2.trans hsτ])).elim
      · rfl
      · exact (hs_ne (jumpLeftLimit_eq_self_of_const_on_Ioo hτs fun u hu ↦ by
          simp [not_lt.mpr hτs.le, not_lt.mpr hu.1.le])).elim
    · subst s; have hlim : jumpLeftLimit J τ = e₀ :=
        jumpLeftLimit_eq_of_const_on_Ioo hτ_pos fun u hu ↦ by simp [J, hu.2]
      exact ⟨hτ_pos, hτT, by simpa [J, hlim] using hne⟩
  rw [jumpCount_def, hset, Finset.card_singleton]

end SupNormAndWitnesses

/-! ### 3. Null Jump Sets, Dyadic Jump Counting, and Stopping-Time Filtration Bridge -/

section FiltrationAndSplitting

theorem IsCadlagJumpPath.nnvolume_jumpTimesSet_eq_zero {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) (T : ℝ≥0) : TauCeti.nnvolume (jumpTimesSet J T) = 0 :=
  (hJ.finite_jumpTimesSet T).measure_zero TauCeti.nnvolume

theorem IsCadlagJumpPath.ae_jumpLeftLimit_eq {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) (t : ℝ≥0) :
    ∀ᵐ s ∂(TauCeti.nnvolume.restrict (Ioc 0 t)), jumpLeftLimit J s = J s := by
  rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
  simpa [jumpTimesSet, and_assoc] using hJ.nnvolume_jumpTimesSet_eq_zero t

theorem IsCadlagJumpPath.ae_comp_jumpLeftLimit_eq {E α : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) (t : ℝ≥0) (g : ℝ≥0 → E → α) :
    (fun s ↦ g s (jumpLeftLimit J s)) =ᵐ[TauCeti.nnvolume.restrict (Ioc 0 t)]
      fun s ↦ g s (J s) :=
  (hJ.ae_jumpLeftLimit_eq t).mono fun s hs ↦ congrArg (g s) hs

/-- Number of dyadic subintervals `[i t / 2^n, (i + 1) t / 2^n]` across which `J` jumps. -/
noncomputable def dyadicJumpCount {E : Type*} (J : ℝ≥0 → E) (t : ℝ≥0) (n : ℕ) : ℕ :=
  (@Finset.filter (Fin (2 ^ n))
    (fun i : Fin (2 ^ n) ↦
      J ((i : ℝ≥0) * t / 2 ^ n) ≠ J (((i : ℕ) + 1 : ℝ≥0) * t / 2 ^ n))
    (fun _ ↦ Classical.propDecidable _) Finset.univ).card

theorem dyadicJumpCount_def {E : Type*} (J : ℝ≥0 → E) (t : ℝ≥0) (n : ℕ) :
    dyadicJumpCount J t n =
      (@Finset.filter (Fin (2 ^ n))
        (fun i : Fin (2 ^ n) ↦
          J ((i : ℝ≥0) * t / 2 ^ n) ≠ J (((i : ℕ) + 1 : ℝ≥0) * t / 2 ^ n))
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card := by rfl

private noncomputable def dyadicLeft (t : ℝ≥0) (n : ℕ) (i : Fin (2 ^ n)) : ℝ≥0 :=
  (i : ℝ≥0) * t / 2 ^ n

private noncomputable def dyadicRight (t : ℝ≥0) (n : ℕ) (i : Fin (2 ^ n)) : ℝ≥0 :=
  ((i : ℕ) + 1 : ℝ≥0) * t / 2 ^ n

private lemma dyadicRight_le (t : ℝ≥0) (n : ℕ) (i : Fin (2 ^ n)) : dyadicRight t n i ≤ t :=
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast i.2 : ((i : ℕ) + 1 : ℝ≥0) ≤ 2 ^ n) zero_le) zero_le).trans_eq
    (mul_div_cancel_left₀ t (pow_ne_zero n two_ne_zero))

private lemma dyadicLeft_le_dyadicRight (t : ℝ≥0) (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicLeft t n i ≤ dyadicRight t n i := by
  have hle : (i : ℝ≥0) ≤ ((i : ℕ) + 1 : ℝ≥0) := by exact_mod_cast Nat.le_succ i.1
  unfold dyadicLeft dyadicRight; gcongr

private lemma dyadicRight_eq_add (t : ℝ≥0) (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicRight t n i = dyadicLeft t n i + t / 2 ^ n := by
  unfold dyadicLeft dyadicRight
  rw [(by simp : ((i : ℕ) + 1 : ℝ≥0) = (i : ℝ≥0) + 1), add_mul, one_mul, add_div]

private lemma dyadicRight_le_dyadicLeft_of_lt (t : ℝ≥0) (n : ℕ) {i₁ i₂ : Fin (2 ^ n)}
    (hi : i₁ < i₂) : dyadicRight t n i₁ ≤ dyadicLeft t n i₂ := by
  have hle : ((i₁ : ℕ) + 1 : ℝ≥0) ≤ (i₂ : ℝ≥0) := by exact_mod_cast hi
  unfold dyadicRight dyadicLeft; gcongr

private lemma exists_unique_dyadic_Ioc {t s : ℝ≥0} (n : ℕ) (hs : s ∈ Ioc 0 t) :
    ∃! i : Fin (2 ^ n), s ∈ Ioc (dyadicLeft t n i) (dyadicRight t n i) := by
  let S := Finset.univ.filter fun i : Fin (2 ^ n) ↦ s ≤ dyadicRight t n i
  have hpow_pos : 0 < 2 ^ n := pow_pos Nat.zero_lt_two n
  let ilast : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt hpow_pos Nat.one_pos⟩
  have hlast : dyadicRight t n ilast = t := by
    have hcast : ((2 ^ n - 1 : ℕ) + 1 : ℝ≥0) = (2 ^ n : ℝ≥0) := by
      exact_mod_cast Nat.sub_add_cancel hpow_pos
    unfold dyadicRight ilast; rw [hcast, mul_div_cancel_left₀ t (pow_ne_zero n two_ne_zero)]
  have hS_ne : S.Nonempty :=
    ⟨ilast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.trans_eq hlast.symm⟩⟩
  let i := S.min' hS_ne
  have hi_le : s ≤ dyadicRight t n i := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hi_gt : dyadicLeft t n i < s := by
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
    · exact (by simp [dyadicLeft, hi0] : dyadicLeft t n i = 0) ▸ hs.1
    · let ip : Fin (2 ^ n) := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
      have hip : ip ∉ S := fun h ↦
        not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.sub_lt hi_pos Nat.one_pos)) (Finset.min'_le S ip h)
      have hcast : ((i.1 - 1 : ℕ) + 1 : ℝ≥0) = (i : ℝ≥0) := by
        exact_mod_cast Nat.sub_add_cancel hi_pos
      have heq : dyadicRight t n ip = dyadicLeft t n i := by
        unfold dyadicRight dyadicLeft ip; rw [hcast]
      exact heq ▸ (by simpa [S] using hip : dyadicRight t n ip < s)
  refine ⟨i, ⟨hi_gt, hi_le⟩, fun j hj ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hji | hij
  · exact not_lt_of_ge (hj.2.trans (dyadicRight_le_dyadicLeft_of_lt t n hji)) hi_gt
  · exact not_lt_of_ge (hi_le.trans (dyadicRight_le_dyadicLeft_of_lt t n hij)) hj.1

/-- For `hJ : IsCadlagJumpPath J`, `dyadicJumpCount J t n = jumpCount J t` for large `n`. -/
theorem IsCadlagJumpPath.exists_dyadic_jumpCount_eq {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) (t : ℝ≥0) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, dyadicJumpCount J t n = jumpCount J t := by
  classical
  by_cases hK0 : jumpCount J t = 0
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hno : ∀ u ∈ Ioc 0 t, jumpLeftLimit J u = J u := fun u hu ↦ by
      by_contra hne
      exact Finset.notMem_empty u ((Finset.card_eq_zero.mp hK0) ▸
        (mem_jumpTimesFinset_iff hJ).mpr ⟨hu.1, hu.2, hne⟩)
    have hconst : ∀ u ∈ Icc 0 t, J u = J 0 := fun u hu ↦ hJ.eq_of_no_jump_Ioc hno hu
    rw [hK0, dyadicJumpCount_def, Finset.card_eq_zero, Finset.filter_congr_decidable,
      Finset.filter_eq_empty_iff]
    exact fun i _ hne ↦ hne ((hconst _ ⟨zero_le, (dyadicLeft_le_dyadicRight t n i).trans
      (dyadicRight_le t n i)⟩).trans (hconst _ ⟨zero_le, dyadicRight_le t n i⟩).symm)
  have hK_pos : 0 < jumpCount J t := Nat.pos_of_ne_zero hK0
  let gaps := Finset.univ.image fun k : Fin (jumpCount J t) ↦
    jumpEpoch J t k.succ - jumpEpoch J t k.castSucc
  have hgaps_ne : gaps.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hK_pos⟩)⟩
  let δ := gaps.min' hgaps_ne
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; rw [Finset.lt_min'_iff]; simp only [gaps, Finset.mem_image, Finset.mem_univ,
      true_and]; rintro _ ⟨k, rfl⟩
    exact tsub_pos_of_lt (strictMono_jumpEpoch hJ (Fin.castSucc_lt_succ (i := k)))
  have hδ_le : ∀ k : Fin (jumpCount J t), jumpEpoch J t k.castSucc + δ ≤ jumpEpoch J t k.succ :=
    fun k ↦ (add_le_add_right (Finset.min'_le gaps _
      (Finset.mem_image_of_mem _ (Finset.mem_univ k))) _).trans_eq
      (add_tsub_cancel_of_le (strictMono_jumpEpoch hJ (Fin.castSucc_lt_succ (i := k))).le)
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt ((t : ℝ) / (δ : ℝ)) one_lt_two
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hmesh : t / 2 ^ n < δ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
      div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ (NNReal.coe_pos.mpr hδ_pos)).mp
      (hN₀.trans_le (pow_le_pow_right₀ (by norm_num) hn))
  choose idx hidx hidx_uniq using fun s (hs : s ∈ Ioc 0 t) ↦ exists_unique_dyadic_Ioc n hs
  rw [dyadicJumpCount_def, jumpCount_def, Finset.filter_congr_decidable]
  symm
  refine Finset.card_bij (fun s hs ↦ idx s (by
    have hs' := (mem_jumpTimesFinset_iff hJ).mp hs; exact ⟨hs'.1, hs'.2.1⟩)) ?_ ?_ ?_
  · intro s hs
    have hs_mem := (mem_jumpTimesFinset_iff hJ).mp hs
    let i := idx s ⟨hs_mem.1, hs_mem.2.1⟩
    have hi_spec : s ∈ Ioc (dyadicLeft t n i) (dyadicRight t n i) := hidx s ⟨hs_mem.1, hs_mem.2.1⟩
    obtain ⟨k, hk_eq⟩ := (mem_jumpTimesSet_iff_exists_jumpEpoch hJ).mp hs_mem
    have ha_gt : jumpEpoch J t k.castSucc < dyadicLeft t n i := lt_of_add_lt_add_right <|
      ((hδ_le k).trans (hk_eq.symm ▸ (dyadicRight_eq_add t n i ▸ hi_spec.2))).trans_lt
        (add_lt_add_right hmesh _)
    have ha_eq := hJ.eq_on_Ico_jumpEpoch k ⟨ha_gt.le, hk_eq.symm ▸ hi_spec.1⟩
    have hb_eq : J (dyadicRight t n i) = J (jumpEpoch J t k.succ) := by
      by_cases hk1 : k.1 + 1 < jumpCount J t
      · let k' : Fin (jumpCount J t) := ⟨k.1 + 1, hk1⟩
        have hk'_cast : k'.castSucc = k.succ := Fin.ext rfl
        have hlt1 : dyadicLeft t n i < jumpEpoch J t k'.castSucc := by
          simpa [hk'_cast, hk_eq] using hi_spec.1
        have hle1 : jumpEpoch J t k'.castSucc ≤ dyadicRight t n i := by
          simpa [hk'_cast, hk_eq] using hi_spec.2
        have hb_lt : dyadicRight t n i < jumpEpoch J t k'.succ :=
          (dyadicRight_eq_add t n i ▸ add_lt_add hlt1 hmesh).trans_le (hδ_le k')
        exact hk'_cast ▸ hJ.eq_on_Ico_jumpEpoch k' ⟨hle1, hb_lt⟩
      · have hlast : k.succ = Fin.last (jumpCount J t) :=
          Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
        exact hlast ▸ hJ.eq_on_Icc_last_jumpEpoch
          ⟨hlast ▸ hk_eq ▸ hi_spec.2, dyadicRight_le t n i⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hEq ↦ ?_⟩
    have hJne := (jumpEpoch_succ_mem hJ k).2.2
    rw [hJ.jumpLeftLimit_jumpEpoch_succ k] at hJne
    exact hJne (ha_eq.symm.trans (hEq.trans hb_eq))
  · intro s₁ hs₁ s₂ hs₂ hEq
    have hs₁_mem := (mem_jumpTimesFinset_iff hJ).mp hs₁
    have hs₂_mem := (mem_jumpTimesFinset_iff hJ).mp hs₂
    let i₁ := idx s₁ ⟨hs₁_mem.1, hs₁_mem.2.1⟩
    have hi₁ : s₁ ∈ Ioc (dyadicLeft t n i₁) (dyadicRight t n i₁) := hidx s₁ ⟨hs₁_mem.1, hs₁_mem.2.1⟩
    have hi₂ : s₂ ∈ Ioc (dyadicLeft t n i₁) (dyadicRight t n i₁) := by
      have h := hidx s₂ ⟨hs₂_mem.1, hs₂_mem.2.1⟩; rwa [← hEq] at h
    obtain ⟨k₁, hk₁⟩ := (mem_jumpTimesSet_iff_exists_jumpEpoch hJ).mp hs₁_mem
    obtain ⟨k₂, hk₂⟩ := (mem_jumpTimesSet_iff_exists_jumpEpoch hJ).mp hs₂_mem
    have hno : ∀ {a b : Fin (jumpCount J t)}, a < b →
        jumpEpoch J t a.succ ∈ Ioc (dyadicLeft t n i₁) (dyadicRight t n i₁) →
        jumpEpoch J t b.succ ∈ Ioc (dyadicLeft t n i₁) (dyadicRight t n i₁) → False :=
      fun hab ha hb ↦ lt_irrefl _ (((add_le_add_left ((strictMono_jumpEpoch hJ).monotone
        (Fin.mk_le_mk.mpr hab)) δ).trans (hδ_le _)).trans_lt
        (hb.2.trans_lt ((dyadicRight_eq_add t n i₁).symm ▸ add_lt_add ha.1 hmesh)))
    rcases lt_trichotomy k₁ k₂ with h | h | h
    · exact (hno h (hk₁.symm ▸ hi₁) (hk₂.symm ▸ hi₂)).elim
    · rw [← hk₁, ← hk₂, h]
    · exact (hno h (hk₂.symm ▸ hi₂) (hk₁.symm ▸ hi₁)).elim
  · intro i hiF
    have hex : ∃ s ∈ Ioc (dyadicLeft t n i) (dyadicRight t n i), jumpLeftLimit J s ≠ J s := by
      by_contra hno; push Not at hno
      exact (Finset.mem_filter.mp hiF).2
        (hJ.eq_of_no_jump_Ioc hno ⟨dyadicLeft_le_dyadicRight t n i, le_rfl⟩).symm
    obtain ⟨s, hs_Ioc, hs_ne⟩ := hex
    have hs_set : s ∈ jumpTimesSet J t :=
      ⟨lt_of_le_of_lt zero_le hs_Ioc.1, hs_Ioc.2.trans (dyadicRight_le t n i), hs_ne⟩
    exact ⟨s, (mem_jumpTimesFinset_iff hJ).mpr hs_set,
      (hidx_uniq s ⟨hs_set.1, hs_set.2.1⟩ i hs_Ioc).symm⟩

theorem IsCadlagJumpPath.tendsto_dyadicJumpCount {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) (t : ℝ≥0) :
    Tendsto (dyadicJumpCount J t) atTop (𝓝 (jumpCount J t)) :=
  tendsto_const_nhds.congr' (eventually_atTop.mpr
    (let ⟨N₀, hN₀⟩ := hJ.exists_dyadic_jumpCount_eq t; ⟨N₀, fun n hn ↦ (hN₀ n hn).symm⟩))

theorem measurable_dyadicJumpCount {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [MeasurableEq E] {ℱ : Filtration ℝ≥0 mΩ} {J : ℝ≥0 → Ω → E}
    (hJ_adapt : Adapted ℱ J) (t : ℝ≥0) (n : ℕ) :
    Measurable[ℱ t] (fun ω ↦ dyadicJumpCount (fun s ↦ J s ω) t n) := by
  classical
  have heq : (fun ω ↦ dyadicJumpCount (fun s ↦ J s ω) t n) =
      fun ω ↦ ∑ i : Fin (2 ^ n),
        if J (dyadicLeft t n i) ω ≠ J (dyadicRight t n i) ω then (1 : ℕ) else 0 := by
    ext ω; simp only [dyadicJumpCount_def, dyadicLeft, dyadicRight, Finset.card_filter]
    congr 1; ext i; split_ifs <;> simp_all
  rw [heq]; refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have h1 := hJ_adapt.measurable_le ((dyadicLeft_le_dyadicRight t n i).trans (dyadicRight_le t n i))
  have h2 := hJ_adapt.measurable_le (dyadicRight_le t n i)
  exact Measurable.ite (@measurableSet_eq_fun Ω E (ℱ t) _ _ _ _ h1 h2).compl
    measurable_const measurable_const

theorem measurable_jumpCount {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [MeasurableEq E] {ℱ : Filtration ℝ≥0 mΩ} {J : ℝ≥0 → Ω → E}
    (hJ_adapt : Adapted ℱ J) (hJ_path : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω)) (t : ℝ≥0) :
    Measurable[ℱ t] (fun ω ↦ jumpCount (fun s ↦ J s ω) t) := by
  intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  have hpre : (fun ω ↦ jumpCount (fun s ↦ J s ω) t) ⁻¹' {k} =
      ⋃ N₀ : ℕ, ⋂ n ≥ N₀, {ω | dyadicJumpCount (fun s ↦ J s ω) t n = k} := by
    ext ω; simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h ↦ h ▸ (hJ_path ω).exists_dyadic_jumpCount_eq t, fun ⟨N₀, hN₀⟩ ↦ ?_⟩
    exact tendsto_nhds_unique ((hJ_path ω).tendsto_dyadicJumpCount t)
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun n hn ↦ (hN₀ n hn).symm⟩))
  rw [hpre]
  exact MeasurableSet.iUnion fun N₀ ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦
      (measurable_dyadicJumpCount hJ_adapt t n) (measurableSet_singleton k)

theorem stronglyMeasurable_jumpCount {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [MeasurableEq E] {ℱ : Filtration ℝ≥0 mΩ} {J : ℝ≥0 → Ω → E}
    (hJ_adapt : Adapted ℱ J) (hJ_path : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω)) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (fun ω ↦ jumpCount (fun s ↦ J s ω) t) :=
  (measurable_jumpCount hJ_adapt hJ_path t).stronglyMeasurable

/-- Horizon-capped `k`-th jump epoch `min(t_k, T)` in `WithTop ℝ≥0`. -/
noncomputable def jumpEpochTrunc {Ω E : Type*} (J : ℝ≥0 → Ω → E) (T : ℝ≥0) (k : ℕ)
    (ω : Ω) : WithTop ℝ≥0 :=
  if h : k ≤ jumpCount (fun s ↦ J s ω) T then
    (jumpEpoch (fun s ↦ J s ω) T ⟨k, Nat.lt_succ_of_le h⟩ : WithTop ℝ≥0)
  else (T : WithTop ℝ≥0)

theorem jumpEpochTrunc_def {Ω E : Type*} (J : ℝ≥0 → Ω → E) (T : ℝ≥0) (k : ℕ) (ω : Ω) :
    jumpEpochTrunc J T k ω =
      if h : k ≤ jumpCount (fun s ↦ J s ω) T then
        (jumpEpoch (fun s ↦ J s ω) T ⟨k, Nat.lt_succ_of_le h⟩ : WithTop ℝ≥0)
      else (T : WithTop ℝ≥0) := by rfl

@[simp, grind =]
theorem jumpEpochTrunc_zero {Ω E : Type*} (J : ℝ≥0 → Ω → E) (T : ℝ≥0) (ω : Ω) :
    jumpEpochTrunc J T 0 ω = 0 := by simp [jumpEpochTrunc_def]

theorem jumpEpochTrunc_le {Ω E : Type*} {J : ℝ≥0 → Ω → E}
    (hJ : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω)) (T : ℝ≥0) (k : ℕ) (ω : Ω) :
    jumpEpochTrunc J T k ω ≤ (T : WithTop ℝ≥0) := by
  rw [jumpEpochTrunc_def]; split_ifs with h
  · exact WithTop.coe_le_coe.mpr (jumpEpoch_le (hJ ω) ⟨k, Nat.lt_succ_of_le h⟩)
  · exact le_rfl

theorem jumpEpochTrunc_ne_top {Ω E : Type*} {J : ℝ≥0 → Ω → E}
    (hJ : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω)) (T : ℝ≥0) (k : ℕ) (ω : Ω) :
    jumpEpochTrunc J T k ω ≠ ⊤ :=
  ne_top_of_le_ne_top WithTop.coe_ne_top (jumpEpochTrunc_le hJ T k ω)

theorem monotone_jumpEpochTrunc {Ω E : Type*} {J : ℝ≥0 → Ω → E}
    (hJ : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω)) (T : ℝ≥0) (ω : Ω) :
    Monotone (fun k ↦ jumpEpochTrunc J T k ω) := by
  intro k₁ k₂ hk; dsimp only
  by_cases h₁ : k₁ ≤ jumpCount (fun s ↦ J s ω) T <;>
    by_cases h₂ : k₂ ≤ jumpCount (fun s ↦ J s ω) T
  · simp only [jumpEpochTrunc_def, h₁, h₂, ↓reduceDIte, WithTop.coe_le_coe]
    exact (strictMono_jumpEpoch (hJ ω)).monotone (Fin.mk_le_mk.mpr hk)
  · simp only [jumpEpochTrunc_def, h₁, h₂, ↓reduceDIte, WithTop.coe_le_coe]
    exact jumpEpoch_le (hJ ω) _
  · exact (h₁ (hk.trans h₂)).elim
  · simp only [jumpEpochTrunc_def, h₁, h₂, ↓reduceDIte, le_rfl]

theorem jumpEpochTrunc_le_iff_le_jumpCount {Ω E : Type*} {J : ℝ≥0 → Ω → E}
    (hJ : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω)) {T t : ℝ≥0} (ht : t < T) (k : ℕ) (ω : Ω) :
    jumpEpochTrunc J T k ω ≤ (t : WithTop ℝ≥0) ↔ k ≤ jumpCount (fun s ↦ J s ω) t := by
  rcases k with _ | m
  · exact iff_of_true
      (by rw [jumpEpochTrunc_zero, ← WithTop.coe_zero]; exact WithTop.coe_le_coe.mpr zero_le)
      (Nat.zero_le _)
  let Jω : ℝ≥0 → E := fun s ↦ J s ω
  constructor
  · intro hle
    rw [jumpEpochTrunc_def] at hle; split_ifs at hle with hN
    · rw [WithTop.coe_le_coe] at hle
      let S := Finset.univ.image fun j : Fin (m + 1) ↦
        jumpEpoch Jω T ⟨j.1 + 1, Nat.lt_succ_of_le (Nat.le_trans j.2 hN)⟩
      have hsub : S ⊆ jumpTimesFinset Jω t := by
        simp only [S, Finset.subset_iff, Finset.mem_image, Finset.mem_univ, true_and]
        rintro _ ⟨j, rfl⟩
        have hj_mem := jumpEpoch_succ_mem (hJ ω) ⟨j.1, Nat.lt_of_lt_of_le j.2 hN⟩
        have hj_le : jumpEpoch Jω T ⟨j.1 + 1, Nat.lt_succ_of_le (Nat.le_trans j.2 hN)⟩ ≤ t :=
          ((strictMono_jumpEpoch (hJ ω)).monotone (Fin.mk_le_mk.mpr j.2)).trans hle
        exact (mem_jumpTimesFinset_iff (hJ ω)).mpr ⟨hj_mem.1, hj_le, hj_mem.2.2⟩
      have hinj : Function.Injective fun j : Fin (m + 1) ↦
          jumpEpoch Jω T ⟨j.1 + 1, Nat.lt_succ_of_le (Nat.le_trans j.2 hN)⟩ := fun j₁ j₂ hEq ↦
        Fin.ext (by have := (strictMono_jumpEpoch (hJ ω)).injective hEq; simpa using this)
      exact (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] : S.card = m + 1) ▸
        Finset.card_le_card hsub
    · rw [WithTop.coe_le_coe] at hle; exact (not_lt_of_ge hle ht).elim
  · intro hm
    rw [jumpEpochTrunc_def]; split_ifs with hN
    · rw [WithTop.coe_le_coe]
      exact ((hJ ω).jumpEpoch_eq_of_le ht.le ⟨m + 1, Nat.lt_succ_of_le hm⟩).trans_le
        (jumpEpoch_le (hJ ω) ⟨m + 1, Nat.lt_succ_of_le hm⟩)
    · exact (hN (hm.trans ((hJ ω).jumpCount_mono ht.le))).elim

/-- Every horizon-capped jump epoch `jumpEpochTrunc J T k` is a stopping time for any raw
filtration `ℱ`. -/
theorem isStoppingTime_jumpEpochTrunc {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [MeasurableEq E] {ℱ : Filtration ℝ≥0 mΩ} {J : ℝ≥0 → Ω → E}
    (hJ_adapt : Adapted ℱ J) (hJ_path : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω))
    (T : ℝ≥0) (k : ℕ) : IsStoppingTime ℱ (jumpEpochTrunc J T k) := by
  intro t
  by_cases ht : T ≤ t
  · have heq : {ω | jumpEpochTrunc J T k ω ≤ (t : WithTop ℝ≥0)} = univ :=
      eq_univ_iff_forall.mpr fun ω ↦
        (jumpEpochTrunc_le hJ_path T k ω).trans (WithTop.coe_le_coe.mpr ht)
    exact heq ▸ @MeasurableSet.univ Ω (ℱ t)
  · push Not at ht
    have heq : {ω | jumpEpochTrunc J T k ω ≤ (t : WithTop ℝ≥0)} =
        (fun ω ↦ jumpCount (fun s ↦ J s ω) t) ⁻¹' Ici k := by
      ext ω; exact jumpEpochTrunc_le_iff_le_jumpCount hJ_path ht k ω
    rw [heq]; exact (measurable_jumpCount hJ_adapt hJ_path t) measurableSet_Ici

theorem sum_jumpEpochs_eq {E M : Type*} [AddCommMonoid M] {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) (t : ℝ≥0) (g : ℝ≥0 → E → E → M) :
    ∑ s ∈ jumpTimesFinset J t, g s (J s) (jumpLeftLimit J s) =
      ∑ k : Fin (jumpCount J t),
        g (jumpEpoch J t k.succ) (J (jumpEpoch J t k.succ)) (J (jumpEpoch J t k.castSucc)) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ jumpEpoch J t k.succ)
    (fun k _ ↦ (mem_jumpTimesFinset_iff hJ).mpr (jumpEpoch_succ_mem hJ k))
    (fun k₁ _ k₂ _ hEq ↦ Fin.succ_inj.mp ((strictMono_jumpEpoch hJ).injective hEq))
    (fun s hs ↦ ?_) (fun k _ ↦ by rw [hJ.jumpLeftLimit_jumpEpoch_succ k])
  obtain ⟨k, rfl⟩ := (mem_jumpTimesSet_iff_exists_jumpEpoch hJ).mp
    ((mem_jumpTimesFinset_iff hJ).mp hs)
  exact ⟨k, Finset.mem_univ k, rfl⟩

private lemma fin_sum_sub {M : Type*} [AddCommGroup M] :
    ∀ (n : ℕ) (f : Fin (n + 1) → M),
      ∑ k : Fin n, (f k.succ - f k.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [show ∀ k : Fin n, f k.castSucc.succ = f k.succ.castSucc from fun _ ↦ rfl]
    rw [fin_sum_sub n (fun j ↦ f j.castSucc), Fin.succ_last, Fin.castSucc_zero]; abel

theorem IsCadlagJumpPath.sub_eq_sum_jumpEpochs {E M : Type*} [AddCommGroup M] {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) (t : ℝ≥0) (F : ℝ≥0 → E → M) :
    F t (J t) - F 0 (J 0) =
      (F t (J (jumpEpoch J t (Fin.last (jumpCount J t)))) -
        F (jumpEpoch J t (Fin.last (jumpCount J t)))
          (J (jumpEpoch J t (Fin.last (jumpCount J t))))) +
      ∑ k : Fin (jumpCount J t),
        (F (jumpEpoch J t k.succ) (J (jumpEpoch J t k.castSucc)) -
          F (jumpEpoch J t k.castSucc) (J (jumpEpoch J t k.castSucc))) +
      ∑ s ∈ jumpTimesFinset J t, (F s (J s) - F s (jumpLeftLimit J s)) := by
  rw [sum_jumpEpochs_eq hJ t (fun s e₁ e₀ ↦ F s e₁ - F s e₀), add_assoc, ← Finset.sum_add_distrib]
  have hterm : (fun k : Fin (jumpCount J t) ↦
      (F (jumpEpoch J t k.succ) (J (jumpEpoch J t k.castSucc)) -
        F (jumpEpoch J t k.castSucc) (J (jumpEpoch J t k.castSucc))) +
      (F (jumpEpoch J t k.succ) (J (jumpEpoch J t k.succ)) -
        F (jumpEpoch J t k.succ) (J (jumpEpoch J t k.castSucc)))) =
      fun k : Fin (jumpCount J t) ↦
        F (jumpEpoch J t k.succ) (J (jumpEpoch J t k.succ)) -
          F (jumpEpoch J t k.castSucc) (J (jumpEpoch J t k.castSucc)) := by ext k; abel
  rw [hterm, fin_sum_sub (jumpCount J t) (fun k ↦ F (jumpEpoch J t k) (J (jumpEpoch J t k)))]
  rw [hJ.eq_on_Icc_last_jumpEpoch (T := t) ⟨jumpEpoch_le hJ _, le_rfl⟩, jumpEpoch_zero]; abel

end FiltrationAndSplitting

end Papers.arxiv_2101_03250
