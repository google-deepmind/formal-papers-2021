/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Weitz, "Hausdorff's forgotten proof
   that almost all numbers are normal", arXiv:2102.00493v5, https://arxiv.org/abs/2102.00493v5,
   DOI: https://doi.org/10.1007/s00591-021-00303-w. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lebesgue Measure, Interval-Cover Null Sets, and Almost-Everywhere Properties

Formalization of Section 2 ("Almost all") of Edmund Weitz, *Hausdorff's forgotten proof that
almost all numbers are normal* (`main.tex`, `arXiv:2102.00493v5`),
developing the interval-cover definition of Lebesgue null sets, its equivalence with
`MeasureTheory.volume s = 0`, countable-set and countable-union nullness lemmas, subset monotonicity
and finite additivity, concrete interval/finite/rational witnesses, and the relative "almost all on
`A`" predicate.

## Main declarations

* `Papers.«arxiv-2102.00493».IsBoundedInterval`,
  `Papers.«arxiv-2102.00493».IsBoundedInterval.measurableSet`,
  `Papers.«arxiv-2102.00493».IsBoundedInterval.volume_ne_top`: bounded real intervals
  (`[a, b]`, `[a, b)`, `(a, b]`, `(a, b)`) with finite Lebesgue measure.
* `Papers.«arxiv-2102.00493».IsIntervalCoverNull`,
  `Papers.«arxiv-2102.00493».isIntervalCoverNull_iff`,
  `Papers.«arxiv-2102.00493».isIntervalCoverNull_empty`,
  `Papers.«arxiv-2102.00493».IsIntervalCoverNull.mono`,
  `Papers.«arxiv-2102.00493».isIntervalCoverNull_iff_volume_eq_zero`: interval-cover null sets and
  exact equivalence with `MeasureTheory.volume s = 0`.
* `Papers.«arxiv-2102.00493».countable_isIntervalCoverNull`,
  `Papers.«arxiv-2102.00493».isIntervalCoverNull_iUnion_nat`,
  `Papers.«arxiv-2102.00493».isIntervalCoverNull_iUnion`,
  `Papers.«arxiv-2102.00493».isIntervalCoverNull_biUnion`: geometric-series proof that every
  countable set is null, together with countable unions of null sets.
* `Papers.«arxiv-2102.00493».volume_subset_add_sdiff`,
  `Papers.«arxiv-2102.00493».AlmostAllOn`,
  `Papers.«arxiv-2102.00493».almostAllOn_iff_volume_eq_zero`,
  `Papers.«arxiv-2102.00493».almostAllOn_iff_ae_restrict`,
  `Papers.«arxiv-2102.00493».almostAllOn_Ico_iff_ae`,
  `Papers.«arxiv-2102.00493».almostAllOn_univ_iff_ae`: additivity on subsets and equivalence of
  `AlmostAllOn` with `∀ᵐ x ∂volume.restrict A`.
* `Papers.«arxiv-2102.00493».volume_Icc_one_five`,
  `Papers.«arxiv-2102.00493».volume_Ioo_one_five`,
  `Papers.«arxiv-2102.00493».isIntervalCoverNull_pair_one_five`,
  `Papers.«arxiv-2102.00493».volume_pair_one_five`,
  `Papers.«arxiv-2102.00493».isIntervalCoverNull_rat`,
  `Papers.«arxiv-2102.00493».volume_Ico_zero_one_pos`: concrete interval, finite, rational, and
  positive-measure witnesses.

## Source correspondence

* `main.tex`, Section 2 ("Almost all", lines 73–129):
  - lines 86–90: `Papers.«arxiv-2102.00493».volume_Icc_one_five`,
    `Papers.«arxiv-2102.00493».volume_Ioo_one_five`,
    `Papers.«arxiv-2102.00493».isIntervalCoverNull_pair_one_five`,
    `Papers.«arxiv-2102.00493».volume_pair_one_five`.
  - lines 90–94: `Papers.«arxiv-2102.00493».IsBoundedInterval`,
    `Papers.«arxiv-2102.00493».IsIntervalCoverNull`,
    `Papers.«arxiv-2102.00493».isIntervalCoverNull_iff_volume_eq_zero`,
    `Papers.«arxiv-2102.00493».isIntervalCoverNull_rat`.
  - lines 96–108: `Papers.«arxiv-2102.00493».countable_isIntervalCoverNull`.
  - lines 110–119 (`\label{lem-count}`):
    `Papers.«arxiv-2102.00493».isIntervalCoverNull_iUnion_nat`,
    `Papers.«arxiv-2102.00493».isIntervalCoverNull_iUnion`,
    `Papers.«arxiv-2102.00493».isIntervalCoverNull_biUnion`.
  - lines 121–125: `Papers.«arxiv-2102.00493».IsIntervalCoverNull.mono`,
    `Papers.«arxiv-2102.00493».volume_subset_add_sdiff`.
  - lines 126–129: `Papers.«arxiv-2102.00493».AlmostAllOn`,
    `Papers.«arxiv-2102.00493».almostAllOn_iff_volume_eq_zero`,
    `Papers.«arxiv-2102.00493».almostAllOn_iff_ae_restrict`,
    `Papers.«arxiv-2102.00493».volume_Ico_zero_one_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2102_00493

section IntervalCovers

/-- A subset of `ℝ` is a bounded interval if it has the form `[a, b]`, `[a, b)`, `(a, b]`, or
`(a, b)` for some `a ≤ b` (including the empty set `(0, 0)` and singletons `[a, a]`). -/
def IsBoundedInterval (I : Set ℝ) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧
    (I = Set.Icc a b ∨ I = Set.Ico a b ∨ I = Set.Ioc a b ∨ I = Set.Ioo a b)

/-- Definitional expansion of `Papers.«arxiv-2102.00493».IsBoundedInterval`. -/
theorem isBoundedInterval_def (I : Set ℝ) :
    IsBoundedInterval I =
      (∃ a b : ℝ, a ≤ b ∧
        (I = Set.Icc a b ∨ I = Set.Ico a b ∨ I = Set.Ioc a b ∨ I = Set.Ioo a b)) :=
  rfl

/-- Every bounded interval is Borel measurable. -/
theorem IsBoundedInterval.measurableSet {I : Set ℝ} (hI : IsBoundedInterval I) :
    MeasurableSet I := by
  rcases hI with ⟨a, b, _, rfl | rfl | rfl | rfl⟩
  · exact measurableSet_Icc
  · exact measurableSet_Ico
  · exact measurableSet_Ioc
  · exact measurableSet_Ioo

/-- Every bounded interval has finite Lebesgue measure. -/
theorem IsBoundedInterval.volume_ne_top {I : Set ℝ} (hI : IsBoundedInterval I) :
    MeasureTheory.volume I ≠ ⊤ := by
  rcases hI with ⟨a, b, _, rfl | rfl | rfl | rfl⟩
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  · rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  · rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top

/-- The Lebesgue measure of a bounded interval recovers `ENNReal.ofReal (volume I).toReal`. -/
theorem IsBoundedInterval.ofReal_toReal_volume {I : Set ℝ} (hI : IsBoundedInterval I) :
    ENNReal.ofReal (MeasureTheory.volume I).toReal = MeasureTheory.volume I :=
  ENNReal.ofReal_toReal hI.volume_ne_top

/-- A set `s : Set ℝ` is an *interval-cover null set* if for every `ε > 0`, `s` can be covered by a
countable family of bounded intervals `(I n)_{n : ℕ}` whose Lebesgue lengths sum to at most `ε`. -/
def IsIntervalCoverNull (s : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ I : ℕ → Set ℝ,
    (∀ n : ℕ, IsBoundedInterval (I n)) ∧ s ⊆ ⋃ n : ℕ, I n ∧
      Summable (fun n ↦ (MeasureTheory.volume (I n)).toReal) ∧
      ∑' n : ℕ, (MeasureTheory.volume (I n)).toReal ≤ ε

/-- Definitional expansion of `Papers.«arxiv-2102.00493».IsIntervalCoverNull`. -/
theorem isIntervalCoverNull_def (s : Set ℝ) :
    IsIntervalCoverNull s =
      (∀ ε : ℝ, 0 < ε → ∃ I : ℕ → Set ℝ,
        (∀ n : ℕ, IsBoundedInterval (I n)) ∧ s ⊆ ⋃ n : ℕ, I n ∧
          Summable (fun n ↦ (MeasureTheory.volume (I n)).toReal) ∧
          ∑' n : ℕ, (MeasureTheory.volume (I n)).toReal ≤ ε) :=
  rfl

/-- Characterization of `Papers.«arxiv-2102.00493».IsIntervalCoverNull`. -/
theorem isIntervalCoverNull_iff {s : Set ℝ} :
    IsIntervalCoverNull s ↔
      ∀ ε : ℝ, 0 < ε → ∃ I : ℕ → Set ℝ,
        (∀ n : ℕ, IsBoundedInterval (I n)) ∧ s ⊆ ⋃ n : ℕ, I n ∧
          Summable (fun n ↦ (MeasureTheory.volume (I n)).toReal) ∧
          ∑' n : ℕ, (MeasureTheory.volume (I n)).toReal ≤ ε :=
  Iff.rfl

/-- The empty set is an interval-cover null set. -/
@[simp]
theorem isIntervalCoverNull_empty : IsIntervalCoverNull (∅ : Set ℝ) := by
  intro ε hε
  refine ⟨fun _ ↦ Set.Ioo 0 0, fun _ ↦ ⟨0, 0, le_rfl, Or.inr (Or.inr (Or.inr rfl))⟩,
    Set.empty_subset _, ?_, ?_⟩
  · simp [summable_zero]
  · simpa using hε.le

/-- Any subset of an interval-cover null set is an interval-cover null set. -/
theorem IsIntervalCoverNull.mono {s t : Set ℝ} (hst : s ⊆ t) (ht : IsIntervalCoverNull t) :
    IsIntervalCoverNull s := by
  intro ε hε
  obtain ⟨I, hI, hcov, hsum, hle⟩ := ht ε hε
  exact ⟨I, hI, hst.trans hcov, hsum, hle⟩

/-- Interval-cover nullness implies Lebesgue measure zero. -/
theorem IsIntervalCoverNull.volume_eq_zero {s : Set ℝ} (hs : IsIntervalCoverNull s) :
    MeasureTheory.volume s = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  obtain ⟨I, hI, hcov, hsum, hle⟩ := hs (ε : ℝ) hε
  calc
    MeasureTheory.volume s ≤ MeasureTheory.volume (⋃ n : ℕ, I n) := MeasureTheory.measure_mono hcov
    _ ≤ ∑' n : ℕ, MeasureTheory.volume (I n) := MeasureTheory.measure_iUnion_le I
    _ = ∑' n : ℕ, ENNReal.ofReal (MeasureTheory.volume (I n)).toReal :=
        tsum_congr fun n ↦ (hI n).ofReal_toReal_volume.symm
    _ = ENNReal.ofReal (∑' n : ℕ, (MeasureTheory.volume (I n)).toReal) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum).symm
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hle
    _ = (ε : ENNReal) := ENNReal.ofReal_coe_nnreal

private lemma eq_top_of_natCast_le {v : ENNReal} (hv : ∀ n : ℕ, (n : ENNReal) ≤ v) :
    v = ⊤ := by
  by_contra hne
  let n : ℕ := ⌊v.toReal⌋₊ + 1
  have hlt : v.toReal < (n : ℝ) := Nat.lt_succ_floor v.toReal
  have hle : (n : ENNReal) ≤ v := hv n
  have hle_real : (n : ℝ) ≤ v.toReal := by
    have h1 := ENNReal.toReal_mono hne hle
    simpa using h1
  linarith

private lemma ici_volume_eq_top (x₀ : ℝ) : MeasureTheory.volume (Set.Ici x₀) = ⊤ := by
  refine eq_top_of_natCast_le fun n ↦ ?_
  calc
    (n : ENNReal) = ENNReal.ofReal ((x₀ + (n : ℝ)) - x₀) := by
        rw [add_sub_cancel_left, ENNReal.ofReal_natCast]
    _ = MeasureTheory.volume (Set.Ico x₀ (x₀ + (n : ℝ))) := (Real.volume_Ico).symm
    _ ≤ MeasureTheory.volume (Set.Ici x₀) :=
        MeasureTheory.measure_mono fun y hy ↦ hy.1

private lemma iic_volume_eq_top (x₀ : ℝ) : MeasureTheory.volume (Set.Iic x₀) = ⊤ := by
  refine eq_top_of_natCast_le fun n ↦ ?_
  calc
    (n : ENNReal) = ENNReal.ofReal (x₀ - (x₀ - (n : ℝ))) := by
        rw [sub_sub_cancel, ENNReal.ofReal_natCast]
    _ = MeasureTheory.volume (Set.Ico (x₀ - (n : ℝ)) x₀) := (Real.volume_Ico).symm
    _ ≤ MeasureTheory.volume (Set.Iic x₀) :=
        MeasureTheory.measure_mono fun y hy ↦ hy.2.le

private lemma eq_Ioo_of_isOpen_isPreconnected_volume_ne_top {C : Set ℝ}
    (hopen : IsOpen C) (hpre : IsPreconnected C) (hne : C.Nonempty)
    (hfin : MeasureTheory.volume C ≠ ⊤) :
    sInf C ≤ sSup C ∧ C = Set.Ioo (sInf C) (sSup C) := by
  have hord : C.OrdConnected := isPreconnected_iff_ordConnected.mp hpre
  obtain ⟨x₀, hx₀⟩ := hne
  have hbddA : BddAbove C := by
    by_contra hnb
    rw [not_bddAbove_iff] at hnb
    have hsub : Set.Ici x₀ ⊆ C := fun y hy ↦ by
      obtain ⟨z, hz, hyz⟩ := hnb y
      exact hord.out hx₀ hz ⟨hy, hyz.le⟩
    exact hfin
      (top_unique <| (ici_volume_eq_top x₀).symm.trans_le (MeasureTheory.measure_mono hsub))
  have hbddB : BddBelow C := by
    by_contra hnb
    rw [not_bddBelow_iff] at hnb
    have hsub : Set.Iic x₀ ⊆ C := fun y hy ↦ by
      obtain ⟨z, hz, hzy⟩ := hnb y
      exact hord.out hz hx₀ ⟨hzy.le, hy⟩
    exact hfin
      (top_unique <| (iic_volume_eq_top x₀).symm.trans_le (MeasureTheory.measure_mono hsub))
  have hEq : C = Set.Ioo (sInf C) (sSup C) := by
    ext x
    constructor
    · intro hx
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hx
      have hm1 : x - δ / 2 ∈ C := by
        refine hball (Metric.mem_ball.mpr ?_)
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hm2 : x + δ / 2 ∈ C := by
        refine hball (Metric.mem_ball.mpr ?_)
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hlo : sInf C < x := lt_of_le_of_lt (csInf_le hbddB hm1) (by linarith)
      have hhi : x < sSup C := lt_of_lt_of_le (by linarith) (le_csSup hbddA hm2)
      exact ⟨hlo, hhi⟩
    · rintro ⟨hlo, hhi⟩
      obtain ⟨a, ha, hax⟩ := (csInf_lt_iff hbddB ⟨x₀, hx₀⟩).mp hlo
      obtain ⟨b, hb, hxb⟩ := (lt_csSup_iff hbddA ⟨x₀, hx₀⟩).mp hhi
      exact hord.out ha hb ⟨hax.le, hxb.le⟩
  have hlt : sInf C < sSup C := by
    have hx₀_Ioo : x₀ ∈ Set.Ioo (sInf C) (sSup C) := hEq ▸ hx₀
    exact hx₀_Ioo.1.trans hx₀_Ioo.2
  exact ⟨hlt.le, hEq⟩

/-- Every Lebesgue measure-zero subset of `ℝ` is an interval-cover null set. -/
theorem isIntervalCoverNull_of_volume_eq_zero {s : Set ℝ} (hs : MeasureTheory.volume s = 0) :
    IsIntervalCoverNull s := by
  classical
  intro ε hε
  have hlt_top : MeasureTheory.volume s < ENNReal.ofReal ε := by
    rw [hs]
    exact ENNReal.ofReal_pos.mpr hε
  obtain ⟨U, hsU, hUopen, hUvol⟩ := s.exists_isOpen_lt_of_lt (ENNReal.ofReal ε) hlt_top
  have hU_ne_top : MeasureTheory.volume U ≠ ⊤ := ne_top_of_lt hUvol
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let P : ℕ → Prop := fun n ↦
    ((e n : ℚ) : ℝ) ∈ U ∧ ∀ m < n, ((e m : ℚ) : ℝ) ∉ connectedComponentIn U ((e n : ℚ) : ℝ)
  let I : ℕ → Set ℝ := fun n ↦
    if P n then connectedComponentIn U ((e n : ℚ) : ℝ) else Set.Ioo 0 0
  have hI_int : ∀ n : ℕ, IsBoundedInterval (I n) := fun n ↦ by
    by_cases hPn : P n
    · have hEq : I n = connectedComponentIn U ((e n : ℚ) : ℝ) := by simp [I, hPn]
      have hcomp_open : IsOpen (connectedComponentIn U ((e n : ℚ) : ℝ)) :=
        hUopen.connectedComponentIn
      have hcomp_pre : IsPreconnected (connectedComponentIn U ((e n : ℚ) : ℝ)) :=
        isPreconnected_connectedComponentIn
      have hcomp_ne : (connectedComponentIn U ((e n : ℚ) : ℝ)).Nonempty :=
        ⟨((e n : ℚ) : ℝ), mem_connectedComponentIn hPn.1⟩
      have hcomp_fin : MeasureTheory.volume (connectedComponentIn U ((e n : ℚ) : ℝ)) ≠ ⊤ :=
        ne_top_of_le_ne_top hU_ne_top
          (MeasureTheory.measure_mono (connectedComponentIn_subset U _))
      obtain ⟨hle, hIoo⟩ :=
        eq_Ioo_of_isOpen_isPreconnected_volume_ne_top hcomp_open hcomp_pre hcomp_ne hcomp_fin
      exact ⟨_, _, hle, Or.inr (Or.inr (Or.inr (hEq.trans hIoo)))⟩
    · exact ⟨0, 0, le_rfl, Or.inr (Or.inr (Or.inr (by simp [I, hPn])))⟩
  have hU_cov : U ⊆ ⋃ n : ℕ, I n := by
    intro x hxU
    have hx_open : IsOpen (connectedComponentIn U x) := hUopen.connectedComponentIn
    have hx_mem : x ∈ connectedComponentIn U x := mem_connectedComponentIn hxU
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hx_open x hx_mem
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show x - δ < x + δ by linarith)
    have hq_comp : (q : ℝ) ∈ connectedComponentIn U x := by
      refine hball (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    let S : Set ℕ := {m : ℕ | ((e m : ℚ) : ℝ) ∈ connectedComponentIn U x}
    have hS_ne : S.Nonempty := ⟨e.symm q, by simpa [S] using hq_comp⟩
    let m₀ : ℕ := Nat.find hS_ne
    have hm₀_mem : ((e m₀ : ℚ) : ℝ) ∈ connectedComponentIn U x := Nat.find_spec hS_ne
    have hm₀_min : ∀ m < m₀, ((e m : ℚ) : ℝ) ∉ connectedComponentIn U x :=
      fun m hm ↦ Nat.find_min hS_ne hm
    have hcomp_m₀ : connectedComponentIn U ((e m₀ : ℚ) : ℝ) = connectedComponentIn U x :=
      (connectedComponentIn_eq hm₀_mem).symm
    have hPm₀ : P m₀ := by
      refine ⟨connectedComponentIn_subset U x hm₀_mem, fun m hm ↦ ?_⟩
      rw [hcomp_m₀]
      exact hm₀_min m hm
    refine Set.mem_iUnion.mpr ⟨m₀, ?_⟩
    rw [show I m₀ = connectedComponentIn U ((e m₀ : ℚ) : ℝ) by simp [I, hPm₀], hcomp_m₀]
    exact hx_mem
  have hI_disj : Pairwise fun i j ↦ Disjoint (I i) (I j) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
    by_cases hPi : P i
    · by_cases hPj : P j
      · rw [Set.disjoint_left]
        intro y hyi hyj
        simp only [I, hPi, ↓reduceIte] at hyi
        simp only [I, hPj, ↓reduceIte] at hyj
        have hEq_ij : connectedComponentIn U ((e j : ℚ) : ℝ) =
            connectedComponentIn U ((e i : ℚ) : ℝ) :=
          (connectedComponentIn_eq hyj).trans (connectedComponentIn_eq hyi).symm
        have hi_in_j : ((e i : ℚ) : ℝ) ∈ connectedComponentIn U ((e j : ℚ) : ℝ) := by
          rw [hEq_ij]
          exact mem_connectedComponentIn hPi.1
        exact hPj.2 i hlt hi_in_j
      · simp [I, hPj]
    · simp [I, hPi]
  have hI_meas : ∀ n : ℕ, MeasurableSet (I n) := fun n ↦ (hI_int n).measurableSet
  have hsum_vol : ∑' n : ℕ, MeasureTheory.volume (I n) < ENNReal.ofReal ε := by
    have hEq_iUnion : MeasureTheory.volume (⋃ n : ℕ, I n) = ∑' n : ℕ, MeasureTheory.volume (I n) :=
      MeasureTheory.measure_iUnion hI_disj hI_meas
    have hiUnion_sub : (⋃ n : ℕ, I n) ⊆ U := Set.iUnion_subset fun n ↦ by
      by_cases hPn : P n
      · rw [show I n = connectedComponentIn U ((e n : ℚ) : ℝ) by simp [I, hPn]]
        exact connectedComponentIn_subset U _
      · rw [show I n = Set.Ioo 0 0 by simp [I, hPn], Set.Ioo_self]
        exact Set.empty_subset U
    exact (hEq_iUnion ▸ MeasureTheory.measure_mono hiUnion_sub).trans_lt hUvol
  have hsum_ne_top : (∑' n : ℕ, MeasureTheory.volume (I n)) ≠ ⊤ := hsum_vol.ne_top
  have hsumm : Summable fun n ↦ (MeasureTheory.volume (I n)).toReal :=
    ENNReal.summable_toReal hsum_ne_top
  have hle_eps : ∑' n : ℕ, (MeasureTheory.volume (I n)).toReal ≤ ε := by
    have hofReal :
        ENNReal.ofReal (∑' n : ℕ, (MeasureTheory.volume (I n)).toReal) ≤ ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsumm]
      calc
        ∑' n : ℕ, ENNReal.ofReal (MeasureTheory.volume (I n)).toReal
          = ∑' n : ℕ, MeasureTheory.volume (I n) :=
            tsum_congr fun n ↦ (hI_int n).ofReal_toReal_volume
        _ ≤ ENNReal.ofReal ε := hsum_vol.le
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hofReal
  exact ⟨I, hI_int, hsU.trans hU_cov, hsumm, hle_eps⟩

/-- Equivalence between interval-cover nullness and Lebesgue measure zero on `ℝ`. -/
theorem isIntervalCoverNull_iff_volume_eq_zero {s : Set ℝ} :
    IsIntervalCoverNull s ↔ MeasureTheory.volume s = 0 :=
  ⟨IsIntervalCoverNull.volume_eq_zero, isIntervalCoverNull_of_volume_eq_zero⟩

/-- Variant of `Papers.«arxiv-2102.00493».isIntervalCoverNull_iff` restricting the covering
intervals to closed bounded intervals `[a n, b n]`. -/
theorem isIntervalCoverNull_iff_exists_Icc {s : Set ℝ} :
    IsIntervalCoverNull s ↔
      ∀ ε : ℝ, 0 < ε → ∃ a b : ℕ → ℝ,
        (∀ n : ℕ, a n ≤ b n) ∧ s ⊆ ⋃ n : ℕ, Set.Icc (a n) (b n) ∧
          Summable (fun n ↦ b n - a n) ∧ ∑' n : ℕ, (b n - a n) ≤ ε := by
  constructor
  · intro hs ε hε
    obtain ⟨I, hI, hcov, hsumm, hle⟩ := hs ε hε
    choose a b hab hkind using hI
    refine ⟨a, b, hab, hcov.trans (Set.iUnion_mono fun n ↦ ?_), ?_, ?_⟩
    · rcases hkind n with h | h | h | h
      · rw [h]
      · exact h.symm ▸ Set.Ico_subset_Icc_self
      · exact h.symm ▸ Set.Ioc_subset_Icc_self
      · exact h.symm ▸ Set.Ioo_subset_Icc_self
    · have hlen : ∀ n : ℕ, (MeasureTheory.volume (I n)).toReal = b n - a n := fun n ↦ by
        have hvol : MeasureTheory.volume (I n) = ENNReal.ofReal (b n - a n) := by
          rcases hkind n with h | h | h | h <;> simp [h]
        rw [hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr (hab n))]
      simpa only [← hlen] using hsumm
    · have hlen : ∀ n : ℕ, (MeasureTheory.volume (I n)).toReal = b n - a n := fun n ↦ by
        have hvol : MeasureTheory.volume (I n) = ENNReal.ofReal (b n - a n) := by
          rcases hkind n with h | h | h | h <;> simp [h]
        rw [hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr (hab n))]
      simpa only [← hlen] using hle
  · intro h ε hε
    obtain ⟨a, b, hab, hcov, hsumm, hle⟩ := h ε hε
    refine ⟨fun n ↦ Set.Icc (a n) (b n),
      fun n ↦ ⟨a n, b n, hab n, Or.inl rfl⟩, hcov, ?_, ?_⟩ <;>
      simpa [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hab _))]

end IntervalCovers

section CountableLemmas

private lemma summable_const_div_two_pow_add_one (c : ℝ) :
    Summable fun n : ℕ ↦ c / (2 : ℝ) ^ (n + 1) := by
  have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmul : Summable fun n : ℕ ↦ (c / 2) * (1 / 2 : ℝ) ^ n := hgeom.mul_left (c / 2)
  refine hmul.congr fun n ↦ ?_
  rw [pow_succ', one_div, inv_pow, ← div_eq_mul_inv]
  ring

private lemma tsum_const_div_two_pow_add_one (c : ℝ) :
    ∑' n : ℕ, c / (2 : ℝ) ^ (n + 1) = c := by
  have hgeom : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have heq : (fun n : ℕ ↦ c / (2 : ℝ) ^ (n + 1)) = fun n : ℕ ↦ (c / 2) * (1 / 2 : ℝ) ^ n := by
    ext n
    rw [pow_succ', one_div, inv_pow]
    ring
  rw [heq, tsum_mul_left, hgeom]
  ring

/-- Every countable subset of `ℝ` is an interval-cover null set. -/
theorem countable_isIntervalCoverNull {s : Set ℝ} (hs : s.Countable) :
    IsIntervalCoverNull s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact isIntervalCoverNull_empty
  · obtain ⟨f, rfl⟩ := hs.exists_eq_range hne
    intro ε hε
    let I : ℕ → Set ℝ := fun n ↦
      Set.Icc (f n - ε / (2 : ℝ) ^ (n + 2)) (f n + ε / (2 : ℝ) ^ (n + 2))
    have hI_int : ∀ n : ℕ, IsBoundedInterval (I n) := fun n ↦ by
      have hpos : 0 ≤ ε / (2 : ℝ) ^ (n + 2) := by positivity
      exact ⟨f n - ε / (2 : ℝ) ^ (n + 2), f n + ε / (2 : ℝ) ^ (n + 2), by linarith, Or.inl rfl⟩
    have hcov : Set.range f ⊆ ⋃ n : ℕ, I n := by
      rintro _ ⟨n, rfl⟩
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      have hpos : 0 ≤ ε / (2 : ℝ) ^ (n + 2) := by positivity
      exact ⟨by linarith, by linarith⟩
    have hlen : ∀ n : ℕ, (MeasureTheory.volume (I n)).toReal = ε / (2 : ℝ) ^ (n + 1) := fun n ↦ by
      have hnonneg : 0 ≤ (f n + ε / (2 : ℝ) ^ (n + 2)) - (f n - ε / (2 : ℝ) ^ (n + 2)) := by
        have hpos : 0 ≤ ε / (2 : ℝ) ^ (n + 2) := by positivity
        linarith
      rw [show MeasureTheory.volume (I n) =
          ENNReal.ofReal ((f n + ε / (2 : ℝ) ^ (n + 2)) - (f n - ε / (2 : ℝ) ^ (n + 2))) from
          Real.volume_Icc, ENNReal.toReal_ofReal hnonneg, pow_succ]
      ring
    refine ⟨I, hI_int, hcov, ?_, ?_⟩
    · simpa only [hlen] using summable_const_div_two_pow_add_one ε
    · simpa only [hlen] using (tsum_const_div_two_pow_add_one ε).le

/-- Every countable union of interval-cover null sets indexed by `ℕ` is an interval-cover null
set. -/
theorem isIntervalCoverNull_iUnion_nat {f : ℕ → Set ℝ}
    (hf : ∀ k : ℕ, IsIntervalCoverNull (f k)) :
    IsIntervalCoverNull (⋃ k : ℕ, f k) := by
  intro ε hε
  have hcov_k : ∀ k : ℕ, ∃ I : ℕ → Set ℝ,
      (∀ j : ℕ, IsBoundedInterval (I j)) ∧ f k ⊆ ⋃ j : ℕ, I j ∧
        Summable (fun j ↦ (MeasureTheory.volume (I j)).toReal) ∧
        ∑' j : ℕ, (MeasureTheory.volume (I j)).toReal ≤ ε / (2 : ℝ) ^ (k + 1) :=
    fun k ↦ hf k (ε / (2 : ℝ) ^ (k + 1)) (by positivity)
  choose I hI_int hI_cov hI_summ hI_le using hcov_k
  let J : ℕ → Set ℝ := fun m ↦ I (Nat.unpair m).1 (Nat.unpair m).2
  have hJ_int : ∀ m : ℕ, IsBoundedInterval (J m) := fun m ↦
    hI_int (Nat.unpair m).1 (Nat.unpair m).2
  have hJ_cov : (⋃ k : ℕ, f k) ⊆ ⋃ m : ℕ, J m := by
    intro x hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hI_cov k hxk)
    refine Set.mem_iUnion.mpr ⟨Nat.pair k j, ?_⟩
    simpa [J, Nat.unpair_pair] using hxj
  have hENN_le : ∀ k : ℕ,
      ∑' j : ℕ, MeasureTheory.volume (I k j) ≤ ENNReal.ofReal (ε / (2 : ℝ) ^ (k + 1)) := fun k ↦ by
    calc
      ∑' j : ℕ, MeasureTheory.volume (I k j)
        = ∑' j : ℕ, ENNReal.ofReal (MeasureTheory.volume (I k j)).toReal :=
          tsum_congr fun j ↦ (hI_int k j).ofReal_toReal_volume.symm
      _ = ENNReal.ofReal (∑' j : ℕ, (MeasureTheory.volume (I k j)).toReal) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (hI_summ k)).symm
      _ ≤ ENNReal.ofReal (ε / (2 : ℝ) ^ (k + 1)) := ENNReal.ofReal_le_ofReal (hI_le k)
  have hENN_tot : ∑' m : ℕ, MeasureTheory.volume (J m) ≤ ENNReal.ofReal ε := by
    calc
      ∑' m : ℕ, MeasureTheory.volume (J m)
        = ∑' p : ℕ × ℕ, MeasureTheory.volume (I p.1 p.2) :=
          Nat.pairEquiv.symm.tsum_eq (fun p : ℕ × ℕ ↦ MeasureTheory.volume (I p.1 p.2))
      _ = ∑' k : ℕ, ∑' j : ℕ, MeasureTheory.volume (I k j) := tsum_prod'
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (ε / (2 : ℝ) ^ (k + 1)) := tsum_le_tsum hENN_le
      _ = ENNReal.ofReal (∑' k : ℕ, ε / (2 : ℝ) ^ (k + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
            (summable_const_div_two_pow_add_one ε)).symm
      _ = ENNReal.ofReal ε := by rw [tsum_const_div_two_pow_add_one]
  have hne_top : (∑' m : ℕ, MeasureTheory.volume (J m)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hENN_tot
  have hJ_summ : Summable fun m : ℕ ↦ (MeasureTheory.volume (J m)).toReal :=
    ENNReal.summable_toReal hne_top
  have hJ_le : ∑' m : ℕ, (MeasureTheory.volume (J m)).toReal ≤ ε := by
    refine (ENNReal.ofReal_le_ofReal_iff hε.le).mp ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hJ_summ]
    calc
      ∑' m : ℕ, ENNReal.ofReal (MeasureTheory.volume (J m)).toReal
        = ∑' m : ℕ, MeasureTheory.volume (J m) := tsum_congr fun m ↦ (hJ_int m).ofReal_toReal_volume
      _ ≤ ENNReal.ofReal ε := hENN_tot
  exact ⟨J, hJ_int, hJ_cov, hJ_summ, hJ_le⟩

/-- Every countable union of interval-cover null sets is an interval-cover null set. -/
theorem isIntervalCoverNull_iUnion {ι : Type*} [Countable ι] {f : ι → Set ℝ}
    (hf : ∀ i : ι, IsIntervalCoverNull (f i)) :
    IsIntervalCoverNull (⋃ i : ι, f i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Set.iUnion_of_empty]
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    have hEq : (⋃ i : ι, f i) = ⋃ k : ℕ, f (g k) := by
      ext x
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ ↦ let ⟨k, hk⟩ := hg i; ⟨k, hk ▸ hi⟩, fun ⟨k, hk⟩ ↦ ⟨g k, hk⟩⟩
    rw [hEq]
    exact isIntervalCoverNull_iUnion_nat fun k ↦ hf (g k)

/-- Countable biUnion of interval-cover null sets over a countable index domain is an interval-cover
null set. -/
theorem isIntervalCoverNull_biUnion {ι : Type*} {s : Set ι} (hs : s.Countable)
    {f : ι → Set ℝ} (hf : ∀ i ∈ s, IsIntervalCoverNull (f i)) :
    IsIntervalCoverNull (⋃ i ∈ s, f i) := by
  have : Countable s := hs.to_subtype
  rw [Set.biUnion_eq_iUnion]
  exact isIntervalCoverNull_iUnion fun i ↦ hf i.1 i.2

end CountableLemmas

section AdditivityAndAlmostAll

/-- Subset additivity and monotonicity of Lebesgue measure: for `A ⊆ B` with `MeasurableSet A`,
`volume B = volume A + volume (B \ A)` and hence `volume A ≤ volume B`. -/
theorem volume_subset_add_sdiff {A B : Set ℝ} (hAB : A ⊆ B) (hA : MeasurableSet A) :
    MeasureTheory.volume B = MeasureTheory.volume A + MeasureTheory.volume (B \ A) ∧
      MeasureTheory.volume A ≤ MeasureTheory.volume B := by
  have hadd : MeasureTheory.volume B = MeasureTheory.volume A + MeasureTheory.volume (B \ A) := by
    have h := (MeasureTheory.measure_inter_add_sdiff B hA (μ := MeasureTheory.volume)).symm
    rwa [Set.inter_eq_self_of_subset_right hAB] at h
  exact ⟨hadd, MeasureTheory.measure_mono hAB⟩

/-- For `A : Set ℝ` and predicate `P : ℝ → Prop`, *almost all* elements of `A` satisfy `P`
(`Papers.«arxiv-2102.00493».AlmostAllOn A P`) when `{x ∈ A | ¬ P x}` is an interval-cover null
set. -/
def AlmostAllOn (A : Set ℝ) (P : ℝ → Prop) : Prop :=
  IsIntervalCoverNull {x ∈ A | ¬ P x}

/-- Definitional expansion of `Papers.«arxiv-2102.00493».AlmostAllOn`. -/
theorem almostAllOn_def (A : Set ℝ) (P : ℝ → Prop) :
    AlmostAllOn A P = IsIntervalCoverNull {x ∈ A | ¬ P x} :=
  rfl

/-- Characterization of `Papers.«arxiv-2102.00493».AlmostAllOn`. -/
theorem almostAllOn_iff {A : Set ℝ} {P : ℝ → Prop} :
    AlmostAllOn A P ↔ IsIntervalCoverNull {x ∈ A | ¬ P x} :=
  Iff.rfl

/-- Equivalence between `Papers.«arxiv-2102.00493».AlmostAllOn A P` and
`MeasureTheory.volume {x ∈ A | ¬ P x} = 0`. -/
theorem almostAllOn_iff_volume_eq_zero {A : Set ℝ} {P : ℝ → Prop} :
    AlmostAllOn A P ↔ MeasureTheory.volume {x ∈ A | ¬ P x} = 0 :=
  isIntervalCoverNull_iff_volume_eq_zero

/-- Equivalence between `Papers.«arxiv-2102.00493».AlmostAllOn A P` and
`∀ᵐ x ∂MeasureTheory.volume.restrict A, P x` for every Borel measurable set `A : Set ℝ`. -/
theorem almostAllOn_iff_ae_restrict {A : Set ℝ} (hA : MeasurableSet A) {P : ℝ → Prop} :
    AlmostAllOn A P ↔ ∀ᵐ x ∂(MeasureTheory.volume.restrict A), P x := by
  rw [almostAllOn_iff_volume_eq_zero, MeasureTheory.ae_restrict_iff' hA, MeasureTheory.ae_iff]
  have hset : {x | x ∈ A ∧ ¬ P x} = {a | ¬ (a ∈ A → P a)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    tauto
  rw [hset]

/-- On `[0, 1)`, `Papers.«arxiv-2102.00493».AlmostAllOn (Set.Ico 0 1) P` is equivalent to
`∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ico 0 1), P x`. -/
theorem almostAllOn_Ico_iff_ae {P : ℝ → Prop} :
    AlmostAllOn (Set.Ico (0 : ℝ) 1) P ↔
      ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)), P x :=
  almostAllOn_iff_ae_restrict measurableSet_Ico

/-- On all of `ℝ`, `Papers.«arxiv-2102.00493».AlmostAllOn Set.univ P` is equivalent to
`∀ᵐ x ∂MeasureTheory.volume, P x`. -/
theorem almostAllOn_univ_iff_ae {P : ℝ → Prop} :
    AlmostAllOn Set.univ P ↔ ∀ᵐ x ∂MeasureTheory.volume, P x := by
  rw [almostAllOn_iff_ae_restrict MeasurableSet.univ, MeasureTheory.Measure.restrict_univ]

/-- Translation of an interval-cover null set by `z : ℝ` remains an interval-cover null set. -/
theorem isIntervalCoverNull_preimage_add {s : Set ℝ} (hs : IsIntervalCoverNull s) (z : ℝ) :
    IsIntervalCoverNull ((fun x ↦ z + x) ⁻¹' s) := by
  rw [isIntervalCoverNull_iff_volume_eq_zero, MeasureTheory.measure_preimage_add]
  exact hs.volume_eq_zero

/-- Rescaling of an interval-cover null set by a nonzero factor `c : ℝ` remains an interval-cover
null set. -/
theorem isIntervalCoverNull_preimage_mul {s : Set ℝ} (hs : IsIntervalCoverNull s) {c : ℝ}
    (hc : c ≠ 0) :
    IsIntervalCoverNull ((fun x ↦ c * x) ⁻¹' s) := by
  rw [isIntervalCoverNull_iff_volume_eq_zero, Real.volume_preimage_mul_left hc, hs.volume_eq_zero,
    mul_zero]

end AdditivityAndAlmostAll

section Witnesses

/-- Section 2 interval witness: `volume [1, 5] = 4`. -/
theorem volume_Icc_one_five : MeasureTheory.volume (Set.Icc (1 : ℝ) 5) = 4 := by
  rw [Real.volume_Icc]
  norm_num

/-- Section 2 interval witness: `volume (1, 5) = 4`. -/
theorem volume_Ioo_one_five : MeasureTheory.volume (Set.Ioo (1 : ℝ) 5) = 4 := by
  rw [Real.volume_Ioo]
  norm_num

/-- Section 2 finite null-set witness: `{1, 5}` is an interval-cover null set. -/
theorem isIntervalCoverNull_pair_one_five : IsIntervalCoverNull ({1, 5} : Set ℝ) :=
  countable_isIntervalCoverNull (Set.toFinite ({1, 5} : Set ℝ)).countable

/-- Section 2 finite null-set witness: `volume {1, 5} = 0`. -/
theorem volume_pair_one_five : MeasureTheory.volume ({1, 5} : Set ℝ) = 0 :=
  isIntervalCoverNull_pair_one_five.volume_eq_zero

/-- Section 2 rational null-set witness: `ℚ` embedded in `ℝ` is an interval-cover null set (and has
Lebesgue measure `0`). -/
theorem isIntervalCoverNull_rat : IsIntervalCoverNull (Set.range ((↑) : ℚ → ℝ)) :=
  countable_isIntervalCoverNull (Set.countable_range _)

/-- The unit interval `[0, 1)` has strictly positive Lebesgue measure `1`. -/
theorem volume_Ico_zero_one_pos : 0 < MeasureTheory.volume (Set.Ico (0 : ℝ) 1) := by
  rw [Real.volume_Ico]
  norm_num

end Witnesses

end Papers.arxiv_2102_00493
