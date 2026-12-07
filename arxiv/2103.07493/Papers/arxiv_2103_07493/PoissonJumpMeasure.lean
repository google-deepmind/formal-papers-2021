module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Control theory approach to
continuous-time finite state mean field games", arXiv:2103.07493 (v2),
https://arxiv.org/abs/2103.07493. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.PointProcess.OccurrenceTime.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Poisson-Uniformized Jump Measures and Path Reconstruction

Measurable jump-measure truncation (`finitePart`), dyadic joint measurability on
`ℝ × Measure (ℝ × ℝ)`, mark extraction (`markAt`), stochastic-matrix inverse-CDF sampling
(`matrixSample`), and deterministic CTMC path reconstruction (`evalPoissonChain`) with splitting
and telescoping identities for finite simple marked point configurations.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_07493

/-! ### 1. Finite-mass projection on measures -/

section FinitePart
variable {X : Type*} [MeasurableSpace X]

/-- Truncation of a measure to finite measures: `ξ` if `ξ Set.univ < ⊤`, and `0` otherwise. -/
def finitePart (ξ : Measure X) : Measure X := if ξ Set.univ < ⊤ then ξ else 0

/-- Definitional expansion of `finitePart`. -/
theorem finitePart_def (ξ : Measure X) : finitePart ξ = if ξ Set.univ < ⊤ then ξ else 0 := (rfl)

@[simp] theorem finitePart_apply (ξ : Measure X) (s : Set X) :
    finitePart ξ s = if ξ Set.univ < ⊤ then ξ s else 0 := by
  by_cases h : ξ Set.univ < ⊤ <;> simp [finitePart_def, h]

@[simp] theorem finitePart_eq_self (ξ : Measure X) [IsFiniteMeasure ξ] : finitePart ξ = ξ := by
  simp [finitePart_def, measure_lt_top ξ Set.univ]

theorem finitePart_of_not_lt_top {ξ : Measure X} (h : ¬ ξ Set.univ < ⊤) : finitePart ξ = 0 := by
  simp [finitePart_def, h]

instance instIsFiniteMeasure_finitePart (ξ : Measure X) : IsFiniteMeasure (finitePart ξ) := by
  by_cases h : ξ Set.univ < ⊤
  · rw [finitePart_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]; exact ⟨h⟩
  · rw [finitePart_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]; infer_instance

@[fun_prop] theorem measurable_finitePart : Measurable (finitePart (X := X)) :=
  Measurable.ite (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const)
    measurable_id measurable_const

theorem finitePart_add_dirac (ξ : Measure X) [IsFiniteMeasure ξ] (x : X) :
    finitePart (ξ + Measure.dirac x) = ξ + Measure.dirac x := finitePart_eq_self _

theorem finitePart_add_dirac_of_not_lt_top {ξ : Measure X} (h : ¬ ξ Set.univ < ⊤) (x : X) :
    finitePart (ξ + Measure.dirac x) = 0 :=
  finitePart_of_not_lt_top (by simp [eq_top_iff.mpr (not_lt.mp h)])

end FinitePart

/-! ### 2. Dyadic joint measurability on `ℝ × Measure (ℝ × ℝ)` -/

section DyadicMeasurability

private def dyadicCeil (k : ℕ) (t : ℝ) : ℝ := ((⌈t * (2 : ℝ) ^ k⌉ : ℤ) : ℝ) / (2 : ℝ) ^ k

private def dyadicFloorPred (k : ℕ) (t : ℝ) : ℝ :=
  (((⌈t * (2 : ℝ) ^ k⌉ - 1 : ℤ) : ℝ)) / (2 : ℝ) ^ k

private lemma dyadicCeil_bounds (k : ℕ) (t : ℝ) :
    t ≤ dyadicCeil k t ∧ dyadicCeil k t < t + (1 / 2 : ℝ) ^ k := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlt := Int.ceil_lt_add_one (t * (2 : ℝ) ^ k)
  have hmul : (t + (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k = t * (2 : ℝ) ^ k + 1 := by
    rw [add_mul, one_div, inv_pow, inv_mul_cancel₀ h2.ne']
  exact ⟨(le_div_iff₀ h2).mpr (Int.le_ceil _), (div_lt_iff₀ h2).mpr (by linarith)⟩

private lemma dyadicFloorPred_eq (k : ℕ) (t : ℝ) :
    dyadicFloorPred k t = dyadicCeil k t - (1 / 2 : ℝ) ^ k := by
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  simp only [dyadicFloorPred, dyadicCeil, Int.cast_sub, Int.cast_one, one_div, inv_pow]; field_simp

private lemma dyadicCeil_antitone (t : ℝ) : Antitone (fun k ↦ dyadicCeil k t) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hR : ((⌈t * (2 * (2 : ℝ) ^ k)⌉ : ℤ) : ℝ) ≤ 2 * ((⌈t * (2 : ℝ) ^ k⌉ : ℤ) : ℝ) :=
    mod_cast Int.ceil_le.mpr (by have := Int.le_ceil (t * (2 : ℝ) ^ k); push_cast; linarith)
  dsimp only [dyadicCeil]; rw [pow_succ' 2 k, div_le_div_iff₀ (by positivity) h2]; nlinarith

private lemma dyadicFloorPred_monotone (t : ℝ) : Monotone (fun k ↦ dyadicFloorPred k t) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlt : ((2 * ⌈t * (2 : ℝ) ^ k⌉ - 2 : ℤ) : ℝ) < t * (2 * (2 : ℝ) ^ k) := by
    have := Int.ceil_lt_add_one (t * (2 : ℝ) ^ k); push_cast; linarith
  have hR : 2 * (((⌈t * (2 : ℝ) ^ k⌉ - 1 : ℤ) : ℝ)) ≤
      ((⌈t * (2 * (2 : ℝ) ^ k)⌉ - 1 : ℤ) : ℝ) :=
    mod_cast (by have := Int.lt_ceil.mpr hlt; omega :
      2 * (⌈t * (2 : ℝ) ^ k⌉ - 1) ≤ ⌈t * (2 * (2 : ℝ) ^ k)⌉ - 1)
  dsimp only [dyadicFloorPred]; rw [pow_succ' 2 k, div_le_div_iff₀ h2 (by positivity)]; nlinarith

private lemma measurable_finitePart_dyadic (k : ℕ) (shift : ℤ)
    (g : ℝ → Set (ℝ × ℝ)) (hg : ∀ r : ℝ, MeasurableSet (g r)) :
    Measurable fun p : ℝ × Measure (ℝ × ℝ) ↦
      finitePart p.2 (g ((((⌈p.1 * (2 : ℝ) ^ k⌉ + shift : ℤ) : ℝ)) / (2 : ℝ) ^ k)) := by
  let h : ℤ × Measure (ℝ × ℝ) → ℝ≥0∞ :=
    fun q ↦ finitePart q.2 (g ((((q.1 + shift : ℤ) : ℝ)) / (2 : ℝ) ^ k))
  have hh : Measurable h := measurable_from_prod_countable_right fun n ↦
    (Measure.measurable_coe (hg ((((n + shift : ℤ) : ℝ)) / (2 : ℝ) ^ k))).comp measurable_finitePart
  exact hh.comp (((Int.measurable_ceil.comp (measurable_id.mul_const _)).comp
    measurable_fst).prodMk measurable_snd)

private lemma measurable_finitePart_inter_Iic {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    Measurable fun p : ℝ × Measure (ℝ × ℝ) ↦ finitePart p.2 (S ∩ (Iic p.1 ×ˢ Set.univ)) := by
  have heq : (fun p : ℝ × Measure (ℝ × ℝ) ↦ finitePart p.2 (S ∩ (Iic p.1 ×ˢ Set.univ))) =
      fun p ↦ ⨅ k : ℕ, finitePart p.2 (S ∩ (Iic (dyadicCeil k p.1) ×ˢ Set.univ)) := by
    ext ⟨t, μ⟩
    have hiic : Iic t = ⋂ k : ℕ, Iic (dyadicCeil k t) := by
      ext x; simp only [mem_iInter, mem_Iic]
      refine ⟨fun hxt k ↦ hxt.trans (dyadicCeil_bounds k t).1, fun h ↦ le_of_not_gt fun htx ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr htx) (by norm_num : (1 / 2 : ℝ) < 1)
      linarith [(h k).trans_lt (dyadicCeil_bounds k t).2]
    have hset : S ∩ (Iic t ×ˢ Set.univ) = ⋂ k : ℕ, S ∩ (Iic (dyadicCeil k t) ×ˢ Set.univ) := by
      ext ⟨x, y⟩; simp [hiic, forall_and]
    have hanti : Antitone fun k ↦ S ∩ (Iic (dyadicCeil k t) ×ˢ Set.univ) := fun _ _ hk ↦
      inter_subset_inter_right S
        (prod_mono (Iic_subset_Iic.mpr (dyadicCeil_antitone t hk)) Subset.rfl)
    rw [hset]; exact tendsto_nhds_unique (MeasureTheory.tendsto_measure_iInter_atTop
      (fun _ ↦ (hS.inter (measurableSet_Iic.prod MeasurableSet.univ)).nullMeasurableSet)
      hanti ⟨0, (measure_lt_top (finitePart μ) _).ne⟩)
      (tendsto_atTop_iInf fun _ _ hk ↦ measure_mono (hanti hk))
  rw [heq]; refine Measurable.iInf fun k ↦ ?_
  simpa only [dyadicCeil, add_zero] using measurable_finitePart_dyadic k 0
    (fun r ↦ S ∩ (Iic r ×ˢ Set.univ)) fun _ ↦ hS.inter (measurableSet_Iic.prod MeasurableSet.univ)

private lemma measurable_finitePart_inter_Iio {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    Measurable fun p : ℝ × Measure (ℝ × ℝ) ↦ finitePart p.2 (S ∩ (Iio p.1 ×ˢ Set.univ)) := by
  have heq : (fun p : ℝ × Measure (ℝ × ℝ) ↦ finitePart p.2 (S ∩ (Iio p.1 ×ˢ Set.univ))) =
      fun p ↦ ⨆ k : ℕ, finitePart p.2 (S ∩ (Iic (dyadicFloorPred k p.1) ×ˢ Set.univ)) := by
    ext ⟨t, μ⟩
    have hiio : Iio t = ⋃ k : ℕ, Iic (dyadicFloorPred k t) := by
      ext x; simp only [mem_iUnion, mem_Iio, mem_Iic, dyadicFloorPred_eq]
      refine ⟨fun hxt ↦ ?_, fun ⟨k, hxk⟩ ↦ by linarith [(dyadicCeil_bounds k t).2]⟩
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hxt) (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨k, by linarith [(dyadicCeil_bounds k t).1]⟩
    have hset : S ∩ (Iio t ×ˢ Set.univ) =
        ⋃ k : ℕ, S ∩ (Iic (dyadicFloorPred k t) ×ˢ Set.univ) := by
      ext ⟨x, y⟩; simp [hiio]
    have hmono : Monotone fun k ↦ S ∩ (Iic (dyadicFloorPred k t) ×ˢ Set.univ) := fun _ _ hk ↦
      inter_subset_inter_right S
        (prod_mono (Iic_subset_Iic.mpr (dyadicFloorPred_monotone t hk)) Subset.rfl)
    rw [hset]; exact tendsto_nhds_unique (MeasureTheory.tendsto_measure_iUnion_atTop hmono)
      (tendsto_atTop_iSup fun _ _ hk ↦ measure_mono (hmono hk))
  rw [heq]; refine Measurable.iSup fun k ↦ ?_
  simpa only [dyadicFloorPred, sub_eq_add_neg] using measurable_finitePart_dyadic k (-1)
    (fun r ↦ S ∩ (Iic r ×ˢ Set.univ)) fun _ ↦ hS.inter (measurableSet_Iic.prod MeasurableSet.univ)

/-- Joint measurability of `(t, μ) ↦ (finitePart μ).restrict (Ioc s t ×ˢ Set.univ)`. -/
theorem measurable_finitePart_restrict_Ioc (s : ℝ) :
    Measurable fun p : ℝ × Measure (ℝ × ℝ) ↦
      (finitePart p.2).restrict (Ioc s p.1 ×ˢ Set.univ) :=
  Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    have heq : (fun p : ℝ × Measure (ℝ × ℝ) ↦
        ((finitePart p.2).restrict (Ioc s p.1 ×ˢ Set.univ)) A) =
        fun p ↦ finitePart p.2 ((A ∩ (Ioi s ×ˢ Set.univ)) ∩ (Iic p.1 ×ˢ Set.univ)) := by
      ext ⟨t, μ⟩; rw [Measure.restrict_apply hA]; congr 1; ext ⟨x, y⟩
      simp only [mem_inter_iff, mem_prod, mem_Ioc, mem_Ioi, mem_Iic, mem_univ, and_true]; tauto
    rw [heq]; exact measurable_finitePart_inter_Iic (hA.inter (measurableSet_Ioi.prod .univ))

/-- Joint measurability of `(t, μ) ↦ (finitePart μ).restrict (Iio t ×ˢ Set.univ)`. -/
theorem measurable_finitePart_restrict_Iio :
    Measurable fun p : ℝ × Measure (ℝ × ℝ) ↦
      (finitePart p.2).restrict (Iio p.1 ×ˢ Set.univ) :=
  Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    simpa only [Measure.restrict_apply hA] using measurable_finitePart_inter_Iio hA

/-- Joint measurability of `(t, μ) ↦ finitePart μ (Iic t ×ˢ Iic q)`. -/
theorem measurable_finitePart_Iic_prod_Iic (q : ℝ) :
    Measurable fun p : ℝ × Measure (ℝ × ℝ) ↦ finitePart p.2 (Iic p.1 ×ˢ Iic q) := by
  simpa only [show ∀ t : ℝ, Iic t ×ˢ Iic q = (Set.univ ×ˢ Iic q) ∩ (Iic t ×ˢ Set.univ) from
    fun t ↦ by ext ⟨_, _⟩; simp [and_comm]] using
    measurable_finitePart_inter_Iic (MeasurableSet.univ.prod measurableSet_Iic)

/-- Joint measurability of `(t, μ) ↦ finitePart μ (Iio t ×ˢ Iic q)`. -/
theorem measurable_finitePart_Iio_prod_Iic (q : ℝ) :
    Measurable fun p : ℝ × Measure (ℝ × ℝ) ↦ finitePart p.2 (Iio p.1 ×ˢ Iic q) := by
  simpa only [show ∀ t : ℝ, Iio t ×ˢ Iic q = (Set.univ ×ˢ Iic q) ∩ (Iio t ×ˢ Set.univ) from
    fun t ↦ by ext ⟨_, _⟩; simp [and_comm]] using
    measurable_finitePart_inter_Iio (MeasurableSet.univ.prod measurableSet_Iic)

end DyadicMeasurability

/-! ### 3. Mark extraction and inverse-CDF matrix sampling -/

section MarkAndSample

/-- Extract the mark coordinate in `[0, 1]` at time `t₀` from a marked point measure `μ` via
rational quantile inversion of the slice `μ ({t₀} ×ˢ Iic q)`. -/
def markAt (μ : Measure (ℝ × ℝ)) (t₀ : ℝ) : ℝ :=
  ENNReal.toReal (⨅ q : {q : ℚ // q ∈ Icc (0 : ℚ) 1},
    if (1 : ℝ≥0∞) ≤
        finitePart μ (Iic t₀ ×ˢ Iic (q : ℝ)) - finitePart μ (Iio t₀ ×ˢ Iic (q : ℝ)) then
      ENNReal.ofReal (q : ℝ) else 1)

/-- Definitional expansion of `markAt`. -/
theorem markAt_def (μ : Measure (ℝ × ℝ)) (t₀ : ℝ) :
    markAt μ t₀ = ENNReal.toReal (⨅ q : {q : ℚ // q ∈ Icc (0 : ℚ) 1},
      if (1 : ℝ≥0∞) ≤
          finitePart μ (Iic t₀ ×ˢ Iic (q : ℝ)) - finitePart μ (Iio t₀ ×ˢ Iic (q : ℝ)) then
        ENNReal.ofReal (q : ℝ) else 1) := (rfl)

/-- Joint measurability of `(t₀, μ) ↦ markAt μ t₀`. -/
@[fun_prop] theorem measurable_markAt :
    Measurable fun p : ℝ × Measure (ℝ × ℝ) ↦ markAt p.2 p.1 :=
  ENNReal.measurable_toReal.comp <| Measurable.iInf fun q ↦
    Measurable.ite (measurableSet_le measurable_const
      ((measurable_finitePart_Iic_prod_Iic (q : ℝ)).sub
        (measurable_finitePart_Iio_prod_Iic (q : ℝ)))) measurable_const measurable_const

/-- `markAt` recovers `v ∈ [0, 1]` for an atom `(t₀, v)` added to a finite measure `μ` with
`μ ({t₀} ×ˢ Set.univ) = 0`. -/
theorem markAt_add_dirac (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] {t₀ v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (hzero : μ ({t₀} ×ˢ Set.univ) = 0) :
    markAt (μ + Measure.dirac (t₀, v)) t₀ = v := by
  let ν := μ + Measure.dirac (t₀, v)
  have hslice (q : ℝ) :
      finitePart ν (Iic t₀ ×ˢ Iic q) - finitePart ν (Iio t₀ ×ˢ Iic q) =
        if v ≤ q then 1 else 0 := by
    have hsplit : Iic t₀ ×ˢ Iic q = (Iio t₀ ×ˢ Iic q) ∪ ({t₀} ×ˢ Iic q) := by
      ext ⟨t, y⟩; simp only [mem_prod, mem_Iic, mem_union, mem_Iio, mem_singleton_iff]
      rw [le_iff_lt_or_eq]; tauto
    have hμ0 : μ ({t₀} ×ˢ Iic q) = 0 :=
      le_antisymm ((measure_mono (prod_mono Subset.rfl (subset_univ _))).trans_eq hzero) bot_le
    have hμeq : μ (Iic t₀ ×ˢ Iic q) = μ (Iio t₀ ×ˢ Iic q) := by
      rw [hsplit, measure_union (Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨h1, _⟩ ⟨h2, _⟩ ↦
        h1.ne (mem_singleton_iff.mp h2)) ((measurableSet_singleton t₀).prod measurableSet_Iic),
        hμ0, add_zero]
    have hd1 : Measure.dirac (t₀, v) (Iic t₀ ×ˢ Iic q) = if v ≤ q then 1 else 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_Iic.prod measurableSet_Iic)]; simp [indicator_apply]
    have hd2 : Measure.dirac (t₀, v) (Iio t₀ ×ˢ Iic q) = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_Iio.prod measurableSet_Iic)]; simp
    simp only [ν, finitePart_eq_self, add_apply, hμeq, hd1, hd2, add_zero]
    exact ENNReal.add_sub_cancel_left (measure_lt_top μ _).ne
  have hrew (q : {q : ℚ // q ∈ Icc (0 : ℚ) 1}) :
      (if (1 : ℝ≥0∞) ≤
          finitePart ν (Iic t₀ ×ˢ Iic (q : ℝ)) - finitePart ν (Iio t₀ ×ˢ Iic (q : ℝ)) then
        ENNReal.ofReal (q : ℝ) else 1) = if v ≤ (q : ℝ) then ENNReal.ofReal (q : ℝ) else 1 := by
    rw [hslice]; by_cases h : v ≤ (q : ℝ) <;> simp [h]
  have hinf : (⨅ q : {q : ℚ // q ∈ Icc (0 : ℚ) 1},
      if v ≤ (q : ℝ) then ENNReal.ofReal (q : ℝ) else 1) = ENNReal.ofReal v := by
    refine le_antisymm ?_ (le_iInf fun q ↦ ?_)
    · rcases eq_or_lt_of_le hv.2 with rfl | hv1
      · exact (iInf_le _ ⟨1, ⟨by norm_num, le_rfl⟩⟩).trans (by simp)
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
        obtain ⟨q, hvq, hqmin⟩ := exists_rat_btwn (lt_min hv1 (by linarith : v < v + (ε : ℝ)))
        refine (iInf_le _ ⟨q, ⟨by exact_mod_cast hv.1.trans hvq.le,
          by exact_mod_cast (hqmin.trans_le (min_le_left _ _)).le⟩⟩).trans ?_
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hvq.le hn)]
        exact (ENNReal.ofReal_le_ofReal (hqmin.trans_le (min_le_right _ _)).le).trans
          (by rw [ENNReal.ofReal_add hv.1 (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal])
    · by_cases h : v ≤ (q : ℝ) <;> simp only [h, ↓reduceIte]
      exacts [ENNReal.ofReal_le_ofReal h, ENNReal.ofReal_le_one.mpr hv.2]
  change markAt ν t₀ = v; rw [markAt_def]; simp_rw [hrew]; rw [hinf, ENNReal.toReal_ofReal hv.1]

variable {d : ℕ}

/-- Cumulative row sum `∑ j, if j.1 ≤ k then P i j else 0` of a square matrix `P`. -/
def cumRowSum (P : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (k : ℕ) : ℝ :=
  ∑ j : Fin d, if j.1 ≤ k then P i j else 0

private def rowCut (P : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (k : ℕ) : ℝ :=
  ∑ j : Fin d, if j.1 < k then P i j else 0

private lemma rowCut_add_entry (P : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    rowCut P i j.1 + P i j = cumRowSum P i j.1 := by
  have hsingle : P i j = ∑ k : Fin d, if j = k then P i k else 0 := by simp
  rw [rowCut, cumRowSum, hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hlt : k.1 < j.1
  · simp [hlt, hlt.le, (Fin.ne_of_lt hlt).symm]
  · by_cases he : j = k
    · subst he; simp
    · simp [hlt, show ¬ k.1 ≤ j.1 from fun hk ↦ he (Fin.ext (le_antisymm (not_lt.mp hlt) hk)), he]

/-- Inverse-CDF transition sampler for row `i` of `P` at uniform coordinate `v ∈ [0, 1)`. -/
def matrixSample [NeZero d] (P : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (v : ℝ) : Fin d :=
  if h : (Finset.univ.filter fun j : Fin d ↦ v < cumRowSum P i j.1).Nonempty then
    (Finset.univ.filter fun j : Fin d ↦ v < cumRowSum P i j.1).min' h else 0

/-- Definitional expansion of `matrixSample`. -/
theorem matrixSample_def [NeZero d] (P : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (v : ℝ) :
    matrixSample P i v =
      if h : (Finset.univ.filter fun j : Fin d ↦ v < cumRowSum P i j.1).Nonempty then
        (Finset.univ.filter fun j : Fin d ↦ v < cumRowSum P i j.1).min' h else 0 := (rfl)

/-- Measurability of `a ↦ matrixSample (P a) i (f a)` from entrywise measurability of `P` and
measurability of `f`. -/
theorem measurable_matrixSample_of_eval [NeZero d] {α : Type*} [MeasurableSpace α]
    {P : α → Matrix (Fin d) (Fin d) ℝ} (hP : ∀ i j : Fin d, Measurable fun a ↦ P a i j)
    {f : α → ℝ} (hf : Measurable f) (i : Fin d) :
    Measurable fun a ↦ matrixSample (P a) i (f a) := by
  let g : (Fin d → Bool) → Fin d := fun b ↦
    if h : (Finset.univ.filter fun k : Fin d ↦ b k = true).Nonempty then
      (Finset.univ.filter fun k : Fin d ↦ b k = true).min' h else 0
  let φ : α → Fin d → Bool := fun a k ↦ decide (f a < cumRowSum (P a) i k.1)
  have hφ : Measurable φ := measurable_pi_iff.mpr fun k ↦ by
    have hcum : Measurable fun a ↦ cumRowSum (P a) i k.1 := Finset.measurable_sum _ fun j _ ↦ by
      by_cases hj : j.1 ≤ k.1 <;> [simp only [hj, ↓reduceIte]; simp only [hj, ↓reduceIte]]
      exacts [hP i j, measurable_const]
    refine measurable_to_countable' fun b ↦ ?_
    cases b
    · simpa [φ, preimage, Set.ofPred_false] using measurableSet_le hcum hf
    · simpa [φ, preimage] using measurableSet_lt hf hcum
  rw [show (fun a ↦ matrixSample (P a) i (f a)) = g ∘ φ from by
    ext a; simp [matrixSample_def, g, φ]]
  exact (measurable_of_countable g).comp hφ

/-- Joint measurability of `(P, v) ↦ matrixSample P i v`. -/
@[fun_prop] theorem measurable_matrixSample [NeZero d] (i : Fin d) :
    Measurable fun p : Matrix (Fin d) (Fin d) ℝ × ℝ ↦ matrixSample p.1 i p.2 :=
  measurable_matrixSample_of_eval
    (fun r c ↦ (measurable_pi_apply c).comp ((measurable_pi_apply r).comp measurable_fst))
    measurable_snd i

theorem measurable_matrixSample_comp [NeZero d] {P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ i j : Fin d, Measurable fun τ ↦ P τ i j) (i : Fin d) :
    Measurable fun q : ℝ × ℝ ↦ matrixSample (P q.1) i q.2 :=
  measurable_matrixSample_of_eval (fun r c ↦ (hP r c).comp measurable_fst) measurable_snd i

private lemma matrixSample_eq_iff_of_mem_Ico [NeZero d] {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (i j : Fin d) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) :
    matrixSample P i v = j ↔ v ∈ Ico (rowCut P i j.1) (cumRowSum P i j.1) := by
  let S := Finset.univ.filter fun k : Fin d ↦ v < cumRowSum P i k.1
  have hS_ne : S.Nonempty := by
    let last : Fin d := ⟨d - 1, Nat.pred_lt (NeZero.ne d)⟩
    refine ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have : ∀ k : Fin d, k.1 ≤ last.1 := fun k ↦ Nat.le_pred_of_lt k.2
    simpa [cumRowSum, this, hP.row_sum i] using hv.2
  rw [matrixSample_def]; split_ifs with hne; swap; · exact absurd hS_ne hne
  constructor
  · intro heq
    refine ⟨?_, (Finset.mem_filter.mp (heq ▸ Finset.min'_mem S hne : j ∈ S)).2⟩
    by_cases hj0 : j.1 = 0
    · simp [rowCut, hj0, hv.1]
    · let j' : Fin d := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
      have hle : cumRowSum P i j'.1 ≤ v := not_lt.mp fun hlt ↦
        not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hj0) one_pos))
          (heq ▸ Finset.min'_le S j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      have hrow : rowCut P i j.1 = cumRowSum P i j'.1 := Finset.sum_congr rfl fun k _ ↦ by
        simp [j', Nat.lt_iff_le_pred (Nat.pos_of_ne_zero hj0)]
      exact hrow ▸ hle
  · rintro ⟨_, hup⟩
    refine le_antisymm (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup⟩))
      (Finset.le_min' S hne j fun k hk ↦ ?_)
    have hk_lt : v < cumRowSum P i k.1 := (Finset.mem_filter.mp hk).2
    by_contra hkj; have hlt : k.1 < j.1 := Fin.lt_def.mp (lt_of_not_ge hkj)
    have hle_cut : cumRowSum P i k.1 ≤ rowCut P i j.1 := Finset.sum_le_sum fun m _ ↦ by
      by_cases hmk : m.1 ≤ k.1
      · simp [hmk, hmk.trans_lt hlt]
      · simp only [hmk, ↓reduceIte]; split_ifs <;> [exact hP.nonneg i m; exact le_rfl]
    linarith

/-- Under `volume.restrict (Icc 0 1)`, `matrixSample P i` has transition probabilities given by
row `i` of `P`. -/
theorem volume_matrixSample_eq [NeZero d] {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (i j : Fin d) :
    (volume.restrict (Icc (0 : ℝ) 1)) {v | matrixSample P i v = j} = ENNReal.ofReal (P i j) := by
  rw [← MeasureTheory.restrict_Ico_eq_restrict_Icc, Measure.restrict_apply' measurableSet_Ico]
  have hinter : {v | matrixSample P i v = j} ∩ Ico (0 : ℝ) 1 =
      Ico (rowCut P i j.1) (cumRowSum P i j.1) := by
    ext v; refine ⟨fun ⟨hv1, hv2⟩ ↦ (matrixSample_eq_iff_of_mem_Ico hP i j hv2).mp hv1, fun hv ↦ ?_⟩
    have h0 : 0 ≤ rowCut P i j.1 :=
      Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hP.nonneg i k; exact le_rfl]
    have h1 : cumRowSum P i j.1 ≤ 1 := (Finset.sum_le_sum fun k _ ↦ by
      split_ifs <;> [exact le_rfl; exact hP.nonneg i k]).trans_eq (hP.row_sum i)
    have hvIco : v ∈ Ico (0 : ℝ) 1 := ⟨h0.trans hv.1, hv.2.trans_le h1⟩
    exact ⟨(matrixSample_eq_iff_of_mem_Ico hP i j hvIco).mpr hv, hvIco⟩
  rw [hinter, Real.volume_Ico, ← rowCut_add_entry P i j, add_sub_cancel_left]

/-- Expectation against `matrixSample P i` over `[0, 1]` equals `∑ j, P i j * f j`. -/
theorem setIntegral_matrixSample [NeZero d] {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (i : Fin d) (f : Fin d → ℝ) :
    ∫ v in Icc (0 : ℝ) 1, f (matrixSample P i v) = ∑ j : Fin d, P i j * f j := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have hpoint (v : ℝ) : f (matrixSample P i v) =
      ∑ j : Fin d, ({w | matrixSample P i w = j}).indicator (fun _ ↦ f j) v := by
    rw [Finset.sum_eq_single (matrixSample P i v)]
    exacts [by simp, fun _ _ hj ↦ by simp [Set.indicator_of_notMem, Ne.symm hj],
      fun hmem ↦ absurd (Finset.mem_univ _) hmem]
  have hmeas (j : Fin d) : MeasurableSet {w : ℝ | matrixSample P i w = j} :=
    (measurable_matrixSample_of_eval (P := fun _ ↦ P) (f := id)
      (fun _ _ ↦ measurable_const) measurable_id i) (measurableSet_singleton j)
  have hint (j : Fin d) : Integrable (({w | matrixSample P i w = j}).indicator (fun _ ↦ f j)) μ :=
    let _ : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    (integrable_const (f j)).indicator (hmeas j)
  simp_rw [hpoint]; rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator_const _ (hmeas j), smul_eq_mul, Measure.real_def,
    volume_matrixSample_eq hP i j, ENNReal.toReal_ofReal (hP.nonneg i j)]

end MarkAndSample

/-! ### 4. Path reconstruction, splitting, and telescoping -/

section EvalPoissonChain
variable {d : ℕ}

/-- Number of jumps carried by the finite truncation of `μ`. -/
def jumpCount (μ : Measure (ℝ × ℝ)) : ℕ := ⌊((finitePart μ) Set.univ).toNNReal⌋₊

/-- Time of the `k`-th jump after `s₀`, computed from occurrence times of `p ↦ (p.1 - s₀)₊`. -/
def jumpTime (s₀ : ℝ) (μ : Measure (ℝ × ℝ)) (k : ℕ) : ℝ :=
  s₀ + (((finitePart μ).map (fun p : ℝ × ℝ ↦ Real.toNNReal (p.1 - s₀))).occurrenceTime k).toReal

private def evalPoissonChainAux [NeZero d] (P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ) (s₀ : ℝ)
    (x₀ : Fin d) (μ : Measure (ℝ × ℝ)) : ℕ → Fin d
  | 0 => x₀
  | k + 1 =>
    let tk := jumpTime s₀ μ k
    matrixSample (P_mat tk) (evalPoissonChainAux P_mat s₀ x₀ μ k) (markAt μ tk)

/-- State at the end of the uniformized CTMC trajectory driven by marked point measure `μ`
starting from state `x₀` at time `s₀`. -/
def evalPoissonChain [NeZero d] (P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ) (s₀ : ℝ) (x₀ : Fin d)
    (μ : Measure (ℝ × ℝ)) : Fin d :=
  evalPoissonChainAux P_mat s₀ x₀ μ (jumpCount μ)

@[simp] theorem evalPoissonChain_zero [NeZero d] (P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ) (s₀ : ℝ)
    (x₀ : Fin d) : evalPoissonChain P_mat s₀ x₀ 0 = x₀ := by
  have hj : jumpCount 0 = 0 := by simp [jumpCount, finitePart_eq_self]
  change evalPoissonChainAux P_mat s₀ x₀ 0 (jumpCount 0) = x₀; rw [hj]; rfl

private lemma measurable_countable_prod {ι α β : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] [MeasurableSpace α] [MeasurableSpace β]
    {f : ι × α → β} (hf : ∀ i : ι, Measurable fun a ↦ f (i, a)) : Measurable f := fun s hs ↦ by
  rw [show f ⁻¹' s = ⋃ i : ι, ({i} : Set ι) ×ˢ ((fun a ↦ f (i, a)) ⁻¹' s) by ext ⟨i, a⟩; simp]
  exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (hf i hs)

@[fun_prop] theorem measurable_jumpCount : Measurable jumpCount :=
  Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
    ((Measure.measurable_coe MeasurableSet.univ).comp measurable_finitePart))

@[fun_prop] theorem measurable_jumpTime (s₀ : ℝ) (k : ℕ) : Measurable (jumpTime s₀ · k) :=
  measurable_const_add _ |>.comp (ENNReal.measurable_toReal.comp
    ((Measure.measurable_occurrenceTime k).comp ((Measure.measurable_map _
      (measurable_real_toNNReal.comp (measurable_fst.sub_const s₀))).comp measurable_finitePart)))

/-- Joint measurability of `(x₀, μ) ↦ evalPoissonChain P_mat s₀ x₀ μ` when `P_mat` has
measurable entries. -/
theorem measurable_evalPoissonChain [NeZero d] {P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ i j : Fin d, Measurable fun t ↦ P_mat t i j) (s₀ : ℝ) :
    Measurable fun p : Fin d × Measure (ℝ × ℝ) ↦ evalPoissonChain P_mat s₀ p.1 p.2 := by
  have hstep (k : ℕ) : Measurable fun q : Fin d × Measure (ℝ × ℝ) ↦
      matrixSample (P_mat (jumpTime s₀ q.2 k)) q.1 (markAt q.2 (jumpTime s₀ q.2 k)) :=
    measurable_countable_prod fun x ↦ measurable_matrixSample_of_eval
      (fun i j ↦ (hP i j).comp (measurable_jumpTime s₀ k))
      (measurable_markAt.comp ((measurable_jumpTime s₀ k).prodMk measurable_id)) x
  have haux (n : ℕ) :
      Measurable fun p : Fin d × Measure (ℝ × ℝ) ↦ evalPoissonChainAux P_mat s₀ p.1 p.2 n := by
    induction n with
    | zero => simpa [evalPoissonChainAux] using measurable_fst
    | succ k ih => exact (hstep k).comp (ih.prodMk measurable_snd)
  exact (measurable_countable_prod
    (f := fun p : ℕ × (Fin d × Measure (ℝ × ℝ)) ↦
      evalPoissonChainAux P_mat s₀ p.2.1 p.2.2 p.1) haux).comp
    ((measurable_jumpCount.comp measurable_snd).prodMk measurable_id)

/-- Pre-jump state `X(t⁻)` obtained by evaluating the chain on jumps strictly before `t`. -/
def Xminus [NeZero d] (P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ) (u : ℝ) (x₀ : Fin d)
    (t : ℝ) (ξ : Measure (ℝ × ℝ)) : Fin d :=
  evalPoissonChain P_mat u x₀ ((finitePart ξ).restrict (Iio t ×ˢ Set.univ))

/-- Definitional expansion of `Xminus`. -/
theorem Xminus_def [NeZero d] (P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ) (u : ℝ) (x₀ : Fin d)
    (t : ℝ) (ξ : Measure (ℝ × ℝ)) :
    Xminus P_mat u x₀ t ξ =
      evalPoissonChain P_mat u x₀ ((finitePart ξ).restrict (Iio t ×ˢ Set.univ)) := (rfl)

/-- Joint measurability of `(t, ξ) ↦ Xminus P_mat u x₀ t ξ`. -/
theorem measurable_Xminus [NeZero d] {P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ i j : Fin d, Measurable fun t ↦ P_mat t i j) (u : ℝ) (x₀ : Fin d) :
    Measurable fun p : ℝ × Measure (ℝ × ℝ) ↦ Xminus P_mat u x₀ p.1 p.2 :=
  (measurable_evalPoissonChain hP u).comp
    (measurable_const.prodMk measurable_finitePart_restrict_Iio)

/-- Adding an atom at time `t` does not change `Xminus` at time `t`. -/
theorem Xminus_add_dirac [NeZero d] (P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ) (u : ℝ) (x₀ : Fin d)
    (t y : ℝ) (ξ : Measure (ℝ × ℝ)) :
    Xminus P_mat u x₀ t (ξ + Measure.dirac (t, y)) = Xminus P_mat u x₀ t ξ := by
  rw [Xminus_def, Xminus_def]; congr 1
  by_cases hfin : ξ Set.univ < ⊤
  · have : IsFiniteMeasure ξ := ⟨hfin⟩
    have hdir : (Measure.dirac (t, y)).restrict (Iio t ×ˢ Set.univ) = 0 :=
      Measure.restrict_eq_zero.mpr
        (by rw [Measure.dirac_apply' _ (measurableSet_Iio.prod MeasurableSet.univ)]; simp)
    simp [finitePart_eq_self, Measure.restrict_add, hdir]
  · rw [finitePart_add_dirac_of_not_lt_top hfin, finitePart_of_not_lt_top hfin]

/-- Sorting a finite configuration with pairwise distinct first coordinates into strictly increasing
time order preserves the counting measure. -/
theorem exists_sorted_sum_dirac {s r : ℝ} {n : ℕ} {q : ℕ → ℝ × ℝ}
    (hq_mem : ∀ k < n, q k ∈ Ioc s r ×ˢ Icc (0 : ℝ) 1)
    (hq_dist : ∀ j k, j < k → k < n → (q j).1 ≠ (q k).1) :
    ∃ p : ℕ → ℝ × ℝ,
      (∑ k ∈ Finset.range n, Measure.dirac (q k)) = ∑ k ∈ Finset.range n, Measure.dirac (p k) ∧
      (∀ k < n, p k ∈ Ioc s r ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ j k, j < k → k < n → (p j).1 < (p k).1) := by
  have hfst_inj : Set.InjOn (fun k ↦ (q k).1) (Finset.range n) := fun j hj k hk hjk ↦ by
    rcases lt_trichotomy j k with h | rfl | h
    · exact False.elim (hq_dist j k h (Finset.mem_range.mp hk) hjk)
    · rfl
    · exact False.elim (hq_dist k j h (Finset.mem_range.mp hj) hjk.symm)
  let T : Finset ℝ := (Finset.range n).image (fun k ↦ (q k).1)
  have hcard : T.card = n := by rw [Finset.card_image_of_injOn hfst_inj, Finset.card_range]
  let e : Fin n ↪o T := (T.orderIsoOfFin hcard).toOrderEmbedding
  let idx : ℕ → ℕ := fun k ↦
    if h : k < n then Classical.choose (Finset.mem_image.mp (e ⟨k, h⟩).2) else 0
  have hidx_spec (k : ℕ) (hk : k < n) :
      idx k ∈ Finset.range n ∧ (q (idx k)).1 = (e ⟨k, hk⟩ : ℝ) := by
    simp only [idx, hk, ↓reduceDIte]
    exact Classical.choose_spec (Finset.mem_image.mp (e ⟨k, hk⟩).2)
  refine ⟨fun k ↦ q (idx k), ?_, fun k hk ↦ hq_mem _ (Finset.mem_range.mp (hidx_spec k hk).1),
    fun j k hjk hkn ↦ ?_⟩
  · refine (Finset.sum_bij (fun k _ ↦ idx k) (fun k hk ↦ (hidx_spec k (Finset.mem_range.mp hk)).1)
      (fun j hj k hk hjk ↦ Fin.ext_iff.mp (e.injective (Subtype.ext
        ((hidx_spec j (Finset.mem_range.mp hj)).2.symm.trans ((congrArg (fun m ↦ (q m).1) hjk).trans
          (hidx_spec k (Finset.mem_range.mp hk)).2)))))
      (fun i hi ↦ ?_) (fun _ _ ↦ rfl)).symm
    obtain ⟨k, hk_eq⟩ := (T.orderIsoOfFin hcard).surjective ⟨(q i).1, Finset.mem_image_of_mem _ hi⟩
    exact ⟨k.1, Finset.mem_range.mpr k.2, hfst_inj (hidx_spec k.1 k.2).1 hi
      ((hidx_spec k.1 k.2).2.trans (congrArg Subtype.val hk_eq))⟩
  · change (q (idx j)).1 < (q (idx k)).1
    rw [(hidx_spec j (hjk.trans hkn)).2, (hidx_spec k hkn).2]
    exact e.strictMono (Fin.mk_lt_mk.mpr hjk)

private def foldChain [NeZero d] (P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d)
    (p : ℕ → ℝ × ℝ) : ℕ → Fin d
  | 0 => x₀
  | k + 1 => matrixSample (P_mat (p k).1) (foldChain P_mat x₀ p k) (p k).2

private lemma foldChain_add [NeZero d] (P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d)
    (p : ℕ → ℝ × ℝ) (a b : ℕ) :
    foldChain P_mat x₀ p (a + b) =
      foldChain P_mat (foldChain P_mat x₀ p a) (fun j ↦ p (a + j)) b := by
  induction b with | zero => simp [foldChain] | succ b ih => simp [foldChain, ih]

theorem jumpCount_sum_dirac {n : ℕ} (p : ℕ → ℝ × ℝ) :
    jumpCount (∑ j ∈ Finset.range n, Measure.dirac (p j)) = n := by
  simp [jumpCount, finitePart_eq_self]

theorem jumpTime_sum_dirac {s₀ : ℝ} {n : ℕ} {p : ℕ → ℝ × ℝ}
    (hp_gt : ∀ k < n, s₀ < (p k).1) (hp_inc : ∀ j k, j < k → k < n → (p j).1 < (p k).1)
    {k : ℕ} (hk : k < n) :
    jumpTime s₀ (∑ j ∈ Finset.range n, Measure.dirac (p j)) k = (p k).1 := by
  let f : ℝ × ℝ → ℝ≥0 := fun q ↦ Real.toNNReal (q.1 - s₀)
  have hf_meas : Measurable f := measurable_real_toNNReal.comp (measurable_fst.sub_const s₀)
  let r : ℕ → ℝ≥0 := fun j ↦ f (p j)
  have hr_inc {i j} (hij : i < j) (hjn : j < n) : r i < r j :=
    (Real.toNNReal_lt_toNNReal_iff (sub_pos.mpr (hp_gt j hjn))).mpr
      (sub_lt_sub_right (hp_inc i j hij hjn) s₀)
  let η : Measure ℝ≥0 := (∑ j ∈ Finset.range n, Measure.dirac (p j)).map f
  have hη_eq : η = ∑ j ∈ Finset.range n, Measure.dirac (r j) := by
    have hsum (m : ℕ) : (∑ j ∈ Finset.range m, Measure.dirac (p j)).map f =
        ∑ j ∈ Finset.range m, Measure.dirac (r j) := by
      induction m with | zero => simp | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Measure.map_add _ _ hf_meas, ih,
          Measure.map_dirac' hf_meas (p m)]
    exact hsum n
  have heval_sum (t : ℝ≥0) : (∑ j ∈ Finset.range n, Measure.dirac (r j)) (Iic t) =
      (((Finset.range n).filter fun j ↦ r j ≤ t).card : ℝ≥0∞) := by
    rw [Finset.card_filter]; simp [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply]
  have hoc : η.occurrenceTime k = (r k : ℝ≥0∞) := by
    refine le_antisymm ?_ (le_of_not_gt fun hlt ↦ ?_)
    · refine η.occurrenceTime_le_of_le ?_; rw [hη_eq, heval_sum]
      have hcard : k + 1 ≤ ((Finset.range n).filter fun j ↦ r j ≤ r k).card :=
        (Finset.card_range (k + 1)).symm ▸ Finset.card_le_card fun j hj ↦ by
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hjk.trans_lt hk), ?_⟩
          rcases eq_or_lt_of_le hjk with rfl | hlt'; exacts [le_rfl, (hr_inc hlt' hk).le]
      simpa [Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ≥0∞)).mpr hcard
    · obtain ⟨t, htr, hmass⟩ := (η.occurrenceTime_lt_iff k (r k)).mp hlt
      have htr' : t < r k := ENNReal.coe_lt_coe.mp htr
      have hsub : (Finset.range n).filter (fun j ↦ r j ≤ t) ⊆ Finset.range k := fun j hj ↦ by
        obtain ⟨hjn, hjt⟩ := Finset.mem_filter.mp hj; refine Finset.mem_range.mpr ?_; by_contra hkj
        rcases eq_or_lt_of_le (not_lt.mp hkj) with rfl | hlt'
        exacts [not_le_of_gt htr' hjt,
          not_le_of_gt htr' ((hr_inc hlt' (Finset.mem_range.mp hjn)).le.trans hjt)]
      exact not_le_of_gt (show η (Iic t) < (k + 1 : ℝ≥0∞) by
        rw [hη_eq, heval_sum]
        exact_mod_cast Nat.lt_succ_of_le
          ((Finset.card_le_card hsub).trans_eq (Finset.card_range k))) hmass
  rw [jumpTime, finitePart_eq_self]
  change s₀ + (η.occurrenceTime k).toReal = (p k).1
  rw [hoc, ENNReal.coe_toReal, Real.coe_toNNReal _ (sub_nonneg.mpr (hp_gt k hk).le)]; ring

theorem markAt_sum_dirac {n : ℕ} {p : ℕ → ℝ × ℝ}
    (hp_mark : ∀ k < n, (p k).2 ∈ Icc (0 : ℝ) 1)
    (hp_inc : ∀ j k, j < k → k < n → (p j).1 < (p k).1) {k : ℕ} (hk : k < n) :
    markAt (∑ j ∈ Finset.range n, Measure.dirac (p j)) (p k).1 = (p k).2 := by
  let ξ' := ∑ j ∈ (Finset.range n).erase k, Measure.dirac (p j)
  have hzero : ξ' ({(p k).1} ×ˢ Set.univ) = 0 := by
    rw [show ξ' ({(p k).1} ×ˢ Set.univ) =
        ∑ j ∈ (Finset.range n).erase k, Measure.dirac (p j) ({(p k).1} ×ˢ Set.univ) by simp [ξ']]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨hne, hjn⟩ := Finset.mem_erase.mp hj
    have hfst : (p j).1 ≠ (p k).1 := by
      rcases lt_or_gt_of_ne hne with h | h
      exacts [(hp_inc j k h hk).ne, (hp_inc k j h (Finset.mem_range.mp hjn)).ne.symm]
    rw [Measure.dirac_apply' _ ((measurableSet_singleton (p k).1).prod .univ)]; simp [hfst]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hk), show p k = ((p k).1, (p k).2) from rfl]
  exact markAt_add_dirac ξ' (hp_mark k hk) hzero

private lemma evalPoissonChain_sum_dirac [NeZero d] (P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s₀ : ℝ) (x₀ : Fin d) {n : ℕ} {p : ℕ → ℝ × ℝ}
    (hp_gt : ∀ k < n, s₀ < (p k).1) (hp_mark : ∀ k < n, (p k).2 ∈ Icc (0 : ℝ) 1)
    (hp_inc : ∀ j k, j < k → k < n → (p j).1 < (p k).1) :
    evalPoissonChain P_mat s₀ x₀ (∑ j ∈ Finset.range n, Measure.dirac (p j)) =
      foldChain P_mat x₀ p n := by
  have haux (m : ℕ) (hm : m ≤ n) : evalPoissonChainAux P_mat s₀ x₀
      (∑ j ∈ Finset.range n, Measure.dirac (p j)) m = foldChain P_mat x₀ p m := by
    induction m with | zero => simp [evalPoissonChainAux, foldChain] | succ k ih =>
      rw [evalPoissonChainAux, foldChain, ih (Nat.le_of_succ_le hm),
        jumpTime_sum_dirac hp_gt hp_inc (Nat.lt_of_succ_le hm),
        markAt_sum_dirac hp_mark hp_inc (Nat.lt_of_succ_le hm)]
  change evalPoissonChainAux P_mat s₀ x₀ _ (jumpCount _) = _
  rw [jumpCount_sum_dirac]; exact haux n le_rfl

private lemma filter_range_downward_eq_range {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hdown : ∀ j k, j < k → k < n → P k → P j) :
    ∃ a ≤ n, (Finset.range n).filter P = Finset.range a := by
  let S := (Finset.range n).filter P
  refine ⟨S.card, (Finset.card_filter_le _ _).trans_eq (Finset.card_range n),
    Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) (by simp [S])⟩
  rw [Finset.mem_range]; by_contra hge
  obtain ⟨hkn, hPk⟩ := Finset.mem_filter.mp hk
  have hsub : Finset.range (k + 1) ⊆ S := fun j hj ↦ by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) with rfl | hlt
    exacts [hk, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt.trans (Finset.mem_range.mp hkn)),
      hdown j k hlt (Finset.mem_range.mp hkn) hPk⟩]
  have hcard : k + 1 ≤ S.card := (Finset.card_range (k + 1)).symm ▸ Finset.card_le_card hsub; omega

private lemma restrict_sum_dirac_of_filter {n : ℕ} {p : ℕ → ℝ × ℝ} (W : Set (ℝ × ℝ))
    (hW : MeasurableSet W) [DecidablePred fun k ↦ p k ∈ W] :
    (∑ k ∈ Finset.range n, Measure.dirac (p k)).restrict W =
      ∑ k ∈ (Finset.range n).filter (fun k ↦ p k ∈ W), Measure.dirac (p k) := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, Measure.restrict_add, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases hmem : p n ∈ W
    · have hd : (Measure.dirac (p n)).restrict W = Measure.dirac (p n) := Measure.ext fun A hA ↦ by
        rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter hW),
          Measure.dirac_apply' _ hA]; by_cases ha : p n ∈ A <;> simp [ha, hmem]
      simp [hmem, hd, Finset.sum_insert, add_comm]
    · have hd : (Measure.dirac (p n)).restrict W = 0 :=
        Measure.restrict_eq_zero.mpr (by rw [Measure.dirac_apply' _ hW]; simp [hmem])
      simp [hmem, hd]

/-- Splitting identity for `evalPoissonChain` on sorted simple configurations over `[s₀, r]`:
for `s₀ ≤ u ≤ v ≤ r`, running from `s₀` up to `v` equals running from `s₀` up to `u` and then
restarting from `u` up to `v`. -/
theorem evalPoissonChain_restrict_split [NeZero d] (P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ)
    {s₀ u v r : ℝ} (hsu : s₀ ≤ u) (huv : u ≤ v) (hvr : v ≤ r) (x₀ : Fin d)
    {n : ℕ} {p : ℕ → ℝ × ℝ}
    (hp_mem : ∀ k < n, p k ∈ Ioc s₀ r ×ˢ Icc (0 : ℝ) 1)
    (hp_inc : ∀ j k, j < k → k < n → (p j).1 < (p k).1) :
    let ξ : Measure (ℝ × ℝ) := ∑ k ∈ Finset.range n, Measure.dirac (p k)
    evalPoissonChain P_mat s₀ x₀ (ξ.restrict (Ioc s₀ v ×ˢ Set.univ)) =
      evalPoissonChain P_mat u
        (evalPoissonChain P_mat s₀ x₀ (ξ.restrict (Ioc s₀ u ×ˢ Set.univ)))
        (ξ.restrict (Ioc u v ×ˢ Set.univ)) := by
  classical
  intro ξ
  have hp_gt : ∀ k < n, s₀ < (p k).1 := fun k hk ↦ (hp_mem k hk).1.1
  have hp_mark : ∀ k < n, (p k).2 ∈ Icc (0 : ℝ) 1 := fun k hk ↦ (hp_mem k hk).2
  obtain ⟨a, ha_le, ha_eq⟩ := filter_range_downward_eq_range (n := n)
    (P := fun k ↦ (p k).1 ≤ u) fun j k hjk hkn hku ↦ (hp_inc j k hjk hkn).le.trans hku
  obtain ⟨b, hb_le, hb_eq⟩ := filter_range_downward_eq_range (n := n)
    (P := fun k ↦ (p k).1 ≤ v) fun j k hjk hkn hkv ↦ (hp_inc j k hjk hkn).le.trans hkv
  have ha_mem (k : ℕ) : k < a ↔ k < n ∧ (p k).1 ≤ u := by
    rw [← Finset.mem_range, ← ha_eq, Finset.mem_filter, Finset.mem_range]
  have hb_mem (k : ℕ) : k < b ↔ k < n ∧ (p k).1 ≤ v := by
    rw [← Finset.mem_range, ← hb_eq, Finset.mem_filter, Finset.mem_range]
  have hab : a ≤ b := Finset.card_range a ▸ Finset.card_range b ▸ Finset.card_le_card fun k hk ↦
    Finset.mem_range.mpr ((hb_mem k).mpr ⟨((ha_mem k).mp (Finset.mem_range.mp hk)).1,
      ((ha_mem k).mp (Finset.mem_range.mp hk)).2.trans huv⟩)
  have hres (w : ℝ) (c : ℕ) (hc : (Finset.range n).filter (fun k ↦ (p k).1 ≤ w) = Finset.range c) :
      ξ.restrict (Ioc s₀ w ×ˢ Set.univ) = ∑ k ∈ Finset.range c, Measure.dirac (p k) := by
    rw [restrict_sum_dirac_of_filter _ (measurableSet_Ioc.prod .univ),
      show (Finset.range n).filter (fun k ↦ p k ∈ Ioc s₀ w ×ˢ Set.univ) = Finset.range c from
        hc ▸ Finset.filter_congr fun k hk ↦ by simp [hp_gt k (Finset.mem_range.mp hk)]]
  have hfilt_uv : (Finset.range n).filter (fun k ↦ p k ∈ Ioc u v ×ˢ Set.univ) =
      (Finset.range (b - a)).image (fun j ↦ a + j) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, mem_prod, mem_Ioc, mem_univ, and_true,
      Finset.mem_image]
    constructor
    · rintro ⟨hkn, hku, hkv⟩
      have hkb := (hb_mem k).mpr ⟨hkn, hkv⟩
      have hka : a ≤ k := not_lt.mp fun hlt ↦ not_le_of_gt hku ((ha_mem k).mp hlt).2
      exact ⟨k - a, by omega, Nat.add_sub_cancel' hka⟩
    · rintro ⟨j, hj, rfl⟩; have hm := (hb_mem (a + j)).mp (by omega)
      exact ⟨hm.1, not_le.mp fun hle ↦ by have := (ha_mem (a + j)).mpr ⟨hm.1, hle⟩; omega, hm.2⟩
  have hres_uv : ξ.restrict (Ioc u v ×ˢ Set.univ) =
      ∑ j ∈ Finset.range (b - a), Measure.dirac (p (a + j)) := by
    rw [restrict_sum_dirac_of_filter _ (measurableSet_Ioc.prod .univ), hfilt_uv,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
  have _ := hsu.trans huv; have _ := huv.trans hvr
  rw [hres v b hb_eq, hres u a ha_eq, hres_uv,
    evalPoissonChain_sum_dirac P_mat s₀ x₀ (fun k hk ↦ hp_gt k (hk.trans_le hb_le))
      (fun k hk ↦ hp_mark k (hk.trans_le hb_le))
      (fun j k hjk hkb ↦ hp_inc j k hjk (hkb.trans_le hb_le)),
    evalPoissonChain_sum_dirac P_mat s₀ x₀ (fun k hk ↦ hp_gt k (hk.trans_le ha_le))
      (fun k hk ↦ hp_mark k (hk.trans_le ha_le))
      (fun j k hjk hka ↦ hp_inc j k hjk (hka.trans_le ha_le)),
    evalPoissonChain_sum_dirac P_mat u _
      (fun j hj ↦ not_le.mp fun hle ↦ by have := (ha_mem (a + j)).mpr ⟨by omega, hle⟩; omega)
      (fun j hj ↦ hp_mark (a + j) (by omega))
      (fun i j hij hj ↦ hp_inc (a + i) (a + j) (by omega) (by omega)),
    ← foldChain_add, Nat.add_sub_of_le hab]

/-- Telescoping identity for `evalPoissonChain` along a finite sorted marked configuration on
`(u, v] × [0, 1]`. -/
theorem evalPoissonChain_telescope [NeZero d] (P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ)
    {u v : ℝ} (x₀ : Fin d) (ψ : Fin d → ℝ) {n : ℕ} {p : ℕ → ℝ × ℝ}
    (hp_mem : ∀ k < n, p k ∈ Ioc u v ×ˢ Icc (0 : ℝ) 1)
    (hp_inc : ∀ j k, j < k → k < n → (p j).1 < (p k).1) :
    let ξ : Measure (ℝ × ℝ) := ∑ k ∈ Finset.range n, Measure.dirac (p k)
    ψ (evalPoissonChain P_mat u x₀ ξ) - ψ x₀ =
      ∫ q, (ψ (matrixSample (P_mat q.1) (Xminus P_mat u x₀ q.1 ξ) q.2) -
        ψ (Xminus P_mat u x₀ q.1 ξ)) ∂ξ := by
  classical
  intro ξ
  have hp_gt : ∀ k < n, u < (p k).1 := fun k hk ↦ (hp_mem k hk).1.1
  have hp_mark : ∀ k < n, (p k).2 ∈ Icc (0 : ℝ) 1 := fun k hk ↦ (hp_mem k hk).2
  have hxminus (k : ℕ) (hk : k < n) : Xminus P_mat u x₀ (p k).1 ξ = foldChain P_mat x₀ p k := by
    rw [Xminus_def, finitePart_eq_self,
      restrict_sum_dirac_of_filter _ (measurableSet_Iio.prod .univ)]
    have hf : (Finset.range n).filter (fun j ↦ p j ∈ Iio (p k).1 ×ˢ Set.univ) = Finset.range k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, mem_prod, mem_Iio, mem_univ, and_true]
      refine ⟨fun ⟨hjn, hjk⟩ ↦ ?_, fun hjk ↦ ⟨hjk.trans hk, hp_inc j k hjk hk⟩⟩
      by_contra hkj; rcases eq_or_lt_of_le (not_lt.mp hkj) with rfl | hlt
      exacts [hjk.false, not_lt_of_gt (hp_inc k j hlt hjn) hjk]
    rw [hf]; exact evalPoissonChain_sum_dirac P_mat u x₀ (fun j hj ↦ hp_gt j (hj.trans hk))
      (fun j hj ↦ hp_mark j (hj.trans hk)) (fun i j hij hjk ↦ hp_inc i j hij (hjk.trans hk))
  let F : ℝ × ℝ → ℝ := fun q ↦
    ψ (matrixSample (P_mat q.1) (Xminus P_mat u x₀ q.1 ξ) q.2) - ψ (Xminus P_mat u x₀ q.1 ξ)
  have hint_m (m : ℕ) : Integrable F (∑ k ∈ Finset.range m, Measure.dirac (p k)) ∧
      ∫ q, F q ∂(∑ k ∈ Finset.range m, Measure.dirac (p k)) = ∑ k ∈ Finset.range m, F (p k) := by
    induction m with | zero => simp | succ m ih =>
      have hd : Integrable F (Measure.dirac (p m)) := integrable_dirac (by simp)
      exact ⟨Finset.sum_range_succ (fun k ↦ Measure.dirac (p k)) m ▸ ih.1.add_measure hd, by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, integral_add_measure ih.1 hd, ih.2,
          integral_dirac _ (p m)]⟩
  change ψ (evalPoissonChain P_mat u x₀ ξ) - ψ x₀ = ∫ q, F q ∂ξ
  rw [evalPoissonChain_sum_dirac P_mat u x₀ hp_gt hp_mark hp_inc, (hint_m n).2]
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      F (p k) = ψ (foldChain P_mat x₀ p (k + 1)) - ψ (foldChain P_mat x₀ p k) := by
    dsimp [F]; rw [hxminus k (Finset.mem_range.mp hk), foldChain]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun k ↦ ψ (foldChain P_mat x₀ p k)) n]
  simp [foldChain]

/-- Outside the finite jump set of `ξ`, `evalPoissonChain` on `(u, t]` equals `Xminus` at `t`. -/
theorem evalPoissonChain_restrict_Ioc_eq_Xminus [NeZero d] (P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ)
    {u v t : ℝ} (x₀ : Fin d) {n : ℕ} {p : ℕ → ℝ × ℝ}
    (hp_mem : ∀ k < n, p k ∈ Ioc u v ×ˢ Icc (0 : ℝ) 1) (ht : ∀ k < n, (p k).1 ≠ t) :
    let ξ : Measure (ℝ × ℝ) := ∑ k ∈ Finset.range n, Measure.dirac (p k)
    evalPoissonChain P_mat u x₀ (ξ.restrict (Ioc u t ×ˢ Set.univ)) = Xminus P_mat u x₀ t ξ := by
  classical
  intro ξ
  rw [Xminus_def, finitePart_eq_self, restrict_sum_dirac_of_filter _ (measurableSet_Ioc.prod .univ),
    restrict_sum_dirac_of_filter _ (measurableSet_Iio.prod .univ)]
  congr 2; ext k; simp only [Finset.mem_filter]; refine and_congr_right fun hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  simp only [mem_prod, mem_Ioc, mem_Iio, mem_univ, and_true, (hp_mem k hk').1.1, true_and]
  exact (lt_iff_le_and_ne.trans (and_iff_left (ht k hk'))).symm

end EvalPoissonChain

end Papers.arxiv_2103_07493
