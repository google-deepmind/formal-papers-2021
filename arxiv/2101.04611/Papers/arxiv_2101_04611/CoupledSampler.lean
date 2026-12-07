module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiandong Wang, Panpan Zhang, "Directed
   Hybrid Random Networks Mixing Preferential Attachment with Uniform Attachment Mechanisms",
   arXiv:2101.04611 (v2), https://arxiv.org/abs/2101.04611. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_04611.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite-Distribution Coupling Samplers on $[0, 1)$ for HRN Transitions

This module constructs uniform-$[0, 1)$ interval samplers and maximal-overlap finite-atom
couplings for the one-step transition mechanism of directed hybrid random networks, supporting the
path-coupling bound in `Papers.«arxiv-2101.04611».DegreeCoupling`.

## Main declarations

* `Papers.«arxiv-2101.04611».U01`, `Papers.«arxiv-2101.04611».uniform01`: the standard Borel
  probability space $[0, 1) \subset \mathbb{R}$.
* `Papers.«arxiv-2101.04611».coupledSample`: explicit $[0, 1)$-driven coupling of two finite
  probability distributions with prescribed overlap weights along an injection $\varphi$.
* `Papers.«arxiv-2101.04611».InAtom`, `Papers.«arxiv-2101.04611».coupledInAtom`,
  `Papers.«arxiv-2101.04611».pairStepSampler`: atom-level coupling of in-attachment choices and
  joint one-step sampler on pairs of HRN states.

## Source correspondence

* Appendix C in `HRN-arxiv.tex` (`arXiv:2101.04611v2`).

## Source discrepancies

None.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### Uniform Measure on $[0, 1)$ and Measurability Helpers -/

/-- The half-open unit interval $[0, 1)$ equipped with the subspace Borel structure. -/
abbrev U01 : Type := Set.Ico (0 : ℝ) 1

/-- Lebesgue probability measure restricted to $[0, 1)$. -/
def uniform01 : Measure U01 :=
  (volume : Measure ℝ).comap Subtype.val

theorem uniform01_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    uniform01 {v : U01 | a ≤ v.1 ∧ v.1 < b} = ENNReal.ofReal (b - a) := by
  have hpre : {v : U01 | a ≤ v.1 ∧ v.1 < b} = Subtype.val ⁻¹' Set.Ico a b := rfl
  have hinter : Set.Ico a b ∩ Set.Ico (0 : ℝ) 1 = Set.Ico a b := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ico]
    exact ⟨fun h => h.1, fun h => ⟨h, ha.trans h.1, h.2.trans_le hb⟩⟩
  rw [hpre, uniform01, ← volume_set_coe_def,
    volume_preimage_coe measurableSet_Ico.nullMeasurableSet measurableSet_Ico,
    hinter, Real.volume_Ico]

theorem uniform01_lt {a : ℝ} (ha1 : a ≤ 1) :
    uniform01 {v : U01 | v.1 < a} = ENNReal.ofReal a := by
  have heq : {v : U01 | v.1 < a} = {v : U01 | 0 ≤ v.1 ∧ v.1 < a} := by
    ext v; simp only [Set.mem_ofPred_eq, iff_and_self]; exact fun _ => v.2.1
  rw [heq, uniform01_Ico le_rfl ha1, sub_zero]

theorem uniform01_ge {a : ℝ} (ha0 : 0 ≤ a) :
    uniform01 {v : U01 | a ≤ v.1} = ENNReal.ofReal (1 - a) := by
  have heq : {v : U01 | a ≤ v.1} = {v : U01 | a ≤ v.1 ∧ v.1 < 1} := by
    ext v; simp only [Set.mem_ofPred_eq, iff_self_and]; exact fun _ => v.2.2
  rw [heq, uniform01_Ico ha0 le_rfl]

instance instIsProbabilityMeasureUniform01 : IsProbabilityMeasure uniform01 where
  measure_univ := by
    have huniv : (Set.univ : Set U01) = {v : U01 | (0 : ℝ) ≤ v.1} := by
      ext v; simp only [Set.mem_univ, Set.mem_ofPred_eq, true_iff]; exact v.2.1
    rw [huniv, uniform01_ge le_rfl, sub_zero, ENNReal.ofReal_one]

theorem integral_indicator_ge_uniform01 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ v : U01, (if a ≤ v.1 then (1 : ℝ) else 0) ∂uniform01 = 1 - a := by
  have hmeas : MeasurableSet {v : U01 | a ≤ v.1} :=
    measurableSet_Ici.preimage measurable_subtype_coe
  have hfun : (fun v : U01 => if a ≤ v.1 then (1 : ℝ) else 0) =
      ({v : U01 | a ≤ v.1}).indicator (fun _ => (1 : ℝ)) := by ext v; simp [Set.indicator]
  rw [hfun, integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one,
    measureReal_def, uniform01_ge ha0, ENNReal.toReal_ofReal (sub_nonneg.mpr ha1)]

private theorem measurable_of_countable_codomain {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] {f : α → β}
    (hf : ∀ b : β, MeasurableSet (f ⁻¹' {b})) : Measurable f := by
  intro S _
  have hS : f ⁻¹' S = ⋃ b ∈ S, f ⁻¹' {b} := by ext x; simp
  rw [hS]; exact MeasurableSet.biUnion S.to_countable (fun b _ => hf b)

/-! ### Finite-Distribution Interval Sampling and Coupling -/

private def cumFin {N : ℕ} (w : Fin N → ℝ) (j : Fin N) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < j.1), w i

private def cumNextFin {N : ℕ} (w : Fin N → ℝ) (j : Fin N) : ℝ := cumFin w j + w j

private theorem cumFin_nonneg {N : ℕ} {w : Fin N → ℝ} (hw0 : ∀ i, 0 ≤ w i) (j : Fin N) :
    0 ≤ cumFin w j := Finset.sum_nonneg fun i _ => hw0 i

private theorem cumNextFin_le_one {N : ℕ} {w : Fin N → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (j : Fin N) : cumNextFin w j ≤ 1 := by
  unfold cumNextFin cumFin; rw [add_comm, ← Finset.sum_insert (by simp)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => hw0 i)).trans_eq hw1

private theorem cumNextFin_le_cumFin {N : ℕ} {w : Fin N → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    {i j : Fin N} (hij : i < j) : cumNextFin w i ≤ cumFin w j := by
  unfold cumNextFin cumFin; rw [add_comm, ← Finset.sum_insert (by simp)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hw0 k)
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  rcases hk with rfl | hki
  · exact hij
  · exact hki.trans hij

private def pickFin {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (v : U01) : Fin N :=
  let S := Finset.univ.filter (fun j : Fin N => v.1 < cumNextFin w j)
  if hS : S.Nonempty then S.min' hS else ⟨0, hN⟩

private theorem pickFin_eq_iff {N : ℕ} (hN : 0 < N) {w : Fin N → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (v : U01) (j : Fin N) :
    pickFin hN w v = j ↔ cumFin w j ≤ v.1 ∧ v.1 < cumNextFin w j := by
  let S := Finset.univ.filter (fun k : Fin N => v.1 < cumNextFin w k)
  have hlast : cumNextFin w ⟨N - 1, by omega⟩ = 1 := by
    unfold cumNextFin cumFin; rw [add_comm, ← Finset.sum_insert (by simp)]
    have hfilt : insert (⟨N - 1, by omega⟩ : Fin N)
        (Finset.univ.filter (fun k : Fin N => k.1 < N - 1)) = Finset.univ := by
      ext k; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true, Fin.ext_iff]; omega
    rw [hfilt, hw1]
  have hS : S.Nonempty := ⟨⟨N - 1, by omega⟩, by simpa [S, hlast] using v.2.2⟩
  rw [show pickFin hN w v = S.min' hS from dite_eq_left hS]
  refine ⟨?_, fun ⟨_, h2⟩ => ?_⟩
  · rintro rfl; refine ⟨?_, by simpa [S] using Finset.min'_mem S hS⟩
    cases h0 : (S.min' hS).1 with
    | zero => rw [show S.min' hS = ⟨0, hN⟩ from Fin.ext h0]; unfold cumFin; simp [v.2.1]
    | succ m =>
      have hi_not : (⟨m, by omega⟩ : Fin N) ∉ S := fun hi =>
        not_lt_of_ge (Finset.min'_le S _ hi) (by simp [Fin.lt_def, h0])
      have hle : cumNextFin w ⟨m, by omega⟩ ≤ v.1 := by simpa [S] using hi_not
      have hsucc : cumFin w ⟨m + 1, by omega⟩ = cumNextFin w ⟨m, by omega⟩ := by
        unfold cumFin cumNextFin
        have hfilt : Finset.univ.filter (fun k : Fin N => k.1 < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter (fun k : Fin N => k.1 < m)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp), add_comm]; rfl
      rw [show S.min' hS = ⟨m + 1, by omega⟩ from Fin.ext h0, hsucc]; exact hle
  · rcases lt_or_eq_of_le (Finset.min'_le S j (by simpa [S] using h2)) with hlt | heq
    · exfalso; have hmin_lt : v.1 < cumNextFin w (S.min' hS) := by
        simpa [S] using Finset.min'_mem S hS
      linarith [cumNextFin_le_cumFin hw0 hlt]
    · exact heq

private def pickIndex {γ : Type*} {N : ℕ} (hN : 0 < N)
    (e : γ ≃ Fin N) (w : γ → ℝ) (v : U01) : γ :=
  e.symm (pickFin hN (fun j => w (e.symm j)) v)

private theorem pickIndex_mem_props {γ : Type*} [Fintype γ] {N : ℕ}
    (hN : 0 < N) (e : γ ≃ Fin N) {w : γ → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (S : Finset γ) :
    MeasurableSet {v : U01 | pickIndex hN e w v ∈ S} ∧
      uniform01 {v : U01 | pickIndex hN e w v ∈ S} = ENNReal.ofReal (∑ x ∈ S, w x) := by
  classical
  let w' : Fin N → ℝ := fun j => w (e.symm j)
  have hw'0 : ∀ j, 0 ≤ w' j := fun j => hw0 _
  have hw'1 : ∑ j, w' j = 1 := (e.symm.sum_comp w).trans hw1
  have hpre : ∀ x : γ, {v : U01 | pickIndex hN e w v = x} =
      {v : U01 | cumFin w' (e x) ≤ v.1 ∧ v.1 < cumNextFin w' (e x)} := by
    intro x; ext v; simp only [Set.mem_ofPred_eq, pickIndex, e.symm_apply_eq]
    exact pickFin_eq_iff hN hw'0 hw'1 v (e x)
  have hmeas : ∀ x : γ, MeasurableSet {v : U01 | pickIndex hN e w v = x} := fun x => by
    rw [hpre x]; exact (measurableSet_Ici.preimage measurable_subtype_coe).inter
      (measurableSet_Iio.preimage measurable_subtype_coe)
  have hmeas_x : ∀ x : γ,
      uniform01 {v : U01 | pickIndex hN e w v = x} = ENNReal.ofReal (w x) := fun x => by
    rw [hpre x, uniform01_Ico (cumFin_nonneg hw'0 _) (cumNextFin_le_one hw'0 hw'1 _)]
    congr 1; unfold cumNextFin w'; simp
  have hunion : {v : U01 | pickIndex hN e w v ∈ S} =
      ⋃ x ∈ S, {v : U01 | pickIndex hN e w v = x} := by ext v; simp
  have hdisj : Set.PairwiseDisjoint (S : Set γ)
      (fun x => {v : U01 | pickIndex hN e w v = x}) := by
    intro x _ y _ hxy; rw [Function.onFun, Set.disjoint_left]; intro v hx hy
    simp only [Set.mem_ofPred_eq] at hx hy; exact hxy (hx.symm.trans hy)
  rw [hunion]; refine ⟨Finset.measurableSet_biUnion S (fun x _ => hmeas x), ?_⟩
  rw [measure_biUnion_finset hdisj (fun x _ => hmeas x)]; simp_rw [hmeas_x]
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => hw0 x)]

private def augEquiv (α β : Type*) [Fintype α] [Fintype β] :
    α ⊕ (α × β) ≃ Fin (Fintype.card α + Fintype.card (α × β)) :=
  (Equiv.sumCongr (Fintype.equivFin α) (Fintype.equivFin (α × β))).trans finSumFinEquiv

private def coupledAugWeight {α β : Type*} [Fintype α] [DecidableEq β]
    (w₁ : α → ℝ) (w₂ : β → ℝ) (φ : α → β) (r : α → ℝ) : α ⊕ (α × β) → ℝ
  | Sum.inl a => r a
  | Sum.inr (a, b) =>
    let R := 1 - ∑ a' : α, r a'
    let r_β := ∑ a' : α, if φ a' = b then r a' else 0
    if R = 0 then 0 else (w₁ a - r a) * (w₂ b - r_β) / R

private theorem sum_ite_eq_le_w₂ {α β : Type*} [Fintype α] [DecidableEq β]
    {w₂ : β → ℝ} (hw₂0 : ∀ b, 0 ≤ w₂ b) {φ : α → β} (hφ : Function.Injective φ)
    {r : α → ℝ} (hr2 : ∀ a, r a ≤ w₂ (φ a)) (b : β) :
    (∑ a' : α, if φ a' = b then r a' else 0) ≤ w₂ b := by
  by_cases hex : ∃ a₀ : α, φ a₀ = b
  · rcases hex with ⟨a₀, rfl⟩
    rw [Finset.sum_eq_single a₀
      (fun a' _ hne => ite_eq_right (fun h => absurd (hφ h) hne))
      (fun h => absurd (Finset.mem_univ a₀) h), ite_eq_left rfl]
    exact hr2 a₀
  · push Not at hex
    rw [Finset.sum_eq_zero (fun a' _ => ite_eq_right (fun h => absurd h (hex a')))]
    exact hw₂0 b

private theorem coupledAugWeight_nonneg {α β : Type*} [Fintype α] [DecidableEq β]
    {w₁ : α → ℝ} (hw₁1 : ∑ a, w₁ a = 1) {w₂ : β → ℝ} (hw₂0 : ∀ b, 0 ≤ w₂ b)
    {φ : α → β} (hφ : Function.Injective φ)
    {r : α → ℝ} (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∀ a, r a ≤ w₁ a) (hr2 : ∀ a, r a ≤ w₂ (φ a))
    (x : α ⊕ (α × β)) : 0 ≤ coupledAugWeight w₁ w₂ φ r x := by
  cases x with
  | inl a => exact hr0 a
  | inr p =>
    rcases p with ⟨a, b⟩; dsimp only [coupledAugWeight]; split_ifs with hR
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hr1 a))
        (sub_nonneg.mpr (sum_ite_eq_le_w₂ hw₂0 hφ hr2 b)))
        (sub_nonneg.mpr ((Finset.sum_le_sum fun a' _ => hr1 a').trans_eq hw₁1))

private theorem sum_coupledAugWeight_inr_fst {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {w₁ : α → ℝ} (hw₁1 : ∑ a, w₁ a = 1) {w₂ : β → ℝ} (hw₂1 : ∑ b, w₂ b = 1)
    {φ : α → β} {r : α → ℝ} (hr1 : ∀ a, r a ≤ w₁ a) (a₀ : α) :
    (∑ b : β, coupledAugWeight w₁ w₂ φ r (Sum.inr (a₀, b))) = w₁ a₀ - r a₀ := by
  dsimp only [coupledAugWeight]
  let R := 1 - ∑ a' : α, r a'
  have hsum_b : ∑ b : β, (w₂ b - ∑ a' : α, if φ a' = b then r a' else 0) = R := by
    rw [Finset.sum_sub_distrib, hw₂1, Finset.sum_comm]; simp [R]
  by_cases hR : R = 0
  · rw [Finset.sum_eq_zero fun _ _ => ite_eq_left hR]
    linarith [(Finset.sum_eq_sum_iff_of_le (fun a _ => hr1 a)).mp
      (by linarith : ∑ a : α, r a = ∑ a : α, w₁ a) a₀ (Finset.mem_univ a₀)]
  · have hpt : ∀ b : β, (if R = 0 then (0 : ℝ) else (w₁ a₀ - r a₀) *
        (w₂ b - ∑ a' : α, if φ a' = b then r a' else 0) / R) =
        (w₁ a₀ - r a₀) * (w₂ b - ∑ a' : α, if φ a' = b then r a' else 0) / R :=
      fun _ => ite_eq_right hR
    dsimp only [R] at hpt hR ⊢
    simp_rw [hpt, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hsum_b]
    dsimp only [R]
    field_simp [hR]

private theorem sum_coupledAugWeight_inr_snd {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {w₁ : α → ℝ} (hw₁1 : ∑ a, w₁ a = 1) {w₂ : β → ℝ} (hw₂0 : ∀ b, 0 ≤ w₂ b)
    (hw₂1 : ∑ b, w₂ b = 1) {φ : α → β} (hφ : Function.Injective φ)
    {r : α → ℝ} (hr2 : ∀ a, r a ≤ w₂ (φ a)) (b₀ : β) :
    (∑ a : α, coupledAugWeight w₁ w₂ φ r (Sum.inr (a, b₀))) =
      w₂ b₀ - ∑ a' : α, if φ a' = b₀ then r a' else 0 := by
  dsimp only [coupledAugWeight]
  let R := 1 - ∑ a' : α, r a'
  let r_β := ∑ a' : α, if φ a' = b₀ then r a' else 0
  have hsum_a : ∑ a : α, (w₁ a - r a) = R := by rw [Finset.sum_sub_distrib, hw₁1]
  by_cases hR : R = 0
  · rw [Finset.sum_eq_zero fun _ _ => ite_eq_left hR]
    have hsum_eq : (∑ b : β, ∑ a' : α, if φ a' = b then r a' else 0) = ∑ b : β, w₂ b := by
      rw [Finset.sum_comm]; simp [hw₂1]; dsimp only [R] at hR; linarith
    linarith [(Finset.sum_eq_sum_iff_of_le (fun b _ => sum_ite_eq_le_w₂ hw₂0 hφ hr2 b)).mp
      hsum_eq b₀ (Finset.mem_univ b₀)]
  · have hpt : ∀ a : α, (if R = 0 then (0 : ℝ) else (w₁ a - r a) * (w₂ b₀ - r_β) / R) =
        (w₁ a - r a) * (w₂ b₀ - r_β) / R := fun _ => ite_eq_right hR
    dsimp only [R, r_β] at hpt hR ⊢
    simp_rw [hpt, div_eq_mul_inv, ← Finset.sum_mul, hsum_a]
    dsimp only [R]
    field_simp [hR]

private theorem coupledAugWeight_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {w₁ : α → ℝ} (hw₁1 : ∑ a, w₁ a = 1) {w₂ : β → ℝ} (hw₂1 : ∑ b, w₂ b = 1)
    {φ : α → β} {r : α → ℝ} (hr1 : ∀ a, r a ≤ w₁ a) :
    ∑ x : α ⊕ (α × β), coupledAugWeight w₁ w₂ φ r x = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [sum_coupledAugWeight_inr_fst hw₁1 hw₂1 hr1]
  rw [← Finset.sum_add_distrib]
  have hsum : ∑ x : α, (r x + (w₁ x - r x)) = ∑ x : α, w₁ x :=
    Finset.sum_congr rfl fun _ _ => by ring
  dsimp only [coupledAugWeight]; rw [hsum]; exact hw₁1

/-- Coupled $[0, 1)$-sampler on `α × β` matching marginals `w₁, w₂` and placing mass `r a` on
diagonal pairs `(a, φ a)`. -/
def coupledSample {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α]
    (w₁ : α → ℝ) (w₂ : β → ℝ) (φ : α → β) (r : α → ℝ) (v : U01) : α × β :=
  match pickIndex (Nat.add_pos_left Fintype.card_pos _)
      (augEquiv α β) (coupledAugWeight w₁ w₂ φ r) v with
  | Sum.inl a => (a, φ a)
  | Sum.inr p => p

private theorem coupledSample_fst_props {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α]
    {w₁ : α → ℝ} (hw₁1 : ∑ a, w₁ a = 1)
    {w₂ : β → ℝ} (hw₂0 : ∀ b, 0 ≤ w₂ b) (hw₂1 : ∑ b, w₂ b = 1)
    {φ : α → β} (hφ : Function.Injective φ)
    {r : α → ℝ} (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∀ a, r a ≤ w₁ a) (hr2 : ∀ a, r a ≤ w₂ (φ a))
    (a₀ : α) :
    MeasurableSet {v : U01 | (coupledSample w₁ w₂ φ r v).1 = a₀} ∧
      uniform01 {v : U01 | (coupledSample w₁ w₂ φ r v).1 = a₀} = ENNReal.ofReal (w₁ a₀) := by
  classical
  have hN : 0 < Fintype.card α + Fintype.card (α × β) := Nat.add_pos_left Fintype.card_pos _
  let S : Finset (α ⊕ (α × β)) :=
    insert (Sum.inl a₀) (Finset.univ.image (fun b : β => Sum.inr (a₀, b)))
  have hset : {v : U01 | (coupledSample w₁ w₂ φ r v).1 = a₀} =
      {v : U01 | pickIndex hN (augEquiv α β) (coupledAugWeight w₁ w₂ φ r) v ∈ S} := by
    ext v; simp only [Set.mem_ofPred_eq, coupledSample]
    cases hx : pickIndex hN (augEquiv α β) (coupledAugWeight w₁ w₂ φ r) v with
    | inl a => simp [S, eq_comm]
    | inr p => rcases p with ⟨a, b⟩; simp [S, eq_comm]
  rw [hset]
  have hp := pickIndex_mem_props hN (augEquiv α β)
    (coupledAugWeight_nonneg hw₁1 hw₂0 hφ hr0 hr1 hr2)
    (coupledAugWeight_sum hw₁1 hw₂1 hr1) S
  refine ⟨hp.1, hp.2.trans ?_⟩
  congr 1; rw [Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)]
  change r a₀ + ∑ b : β, coupledAugWeight w₁ w₂ φ r (Sum.inr (a₀, b)) = w₁ a₀
  rw [sum_coupledAugWeight_inr_fst hw₁1 hw₂1 hr1 a₀]; ring

private theorem coupledSample_snd_props {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α]
    {w₁ : α → ℝ} (hw₁1 : ∑ a, w₁ a = 1)
    {w₂ : β → ℝ} (hw₂0 : ∀ b, 0 ≤ w₂ b) (hw₂1 : ∑ b, w₂ b = 1)
    {φ : α → β} (hφ : Function.Injective φ)
    {r : α → ℝ} (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∀ a, r a ≤ w₁ a) (hr2 : ∀ a, r a ≤ w₂ (φ a))
    (b₀ : β) :
    MeasurableSet {v : U01 | (coupledSample w₁ w₂ φ r v).2 = b₀} ∧
      uniform01 {v : U01 | (coupledSample w₁ w₂ φ r v).2 = b₀} = ENNReal.ofReal (w₂ b₀) := by
  classical
  have hN : 0 < Fintype.card α + Fintype.card (α × β) := Nat.add_pos_left Fintype.card_pos _
  let S₁ : Finset (α ⊕ (α × β)) := (Finset.univ.filter (fun a : α => φ a = b₀)).image Sum.inl
  let S₂ : Finset (α ⊕ (α × β)) := Finset.univ.image (fun a : α => Sum.inr (a, b₀))
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hset : {v : U01 | (coupledSample w₁ w₂ φ r v).2 = b₀} =
      {v : U01 | pickIndex hN (augEquiv α β) (coupledAugWeight w₁ w₂ φ r) v ∈ S₁ ∪ S₂} := by
    ext v; simp only [Set.mem_ofPred_eq, coupledSample, Finset.mem_union]
    cases hx : pickIndex hN (augEquiv α β) (coupledAugWeight w₁ w₂ φ r) v with
    | inl a => simp [S₁, S₂]
    | inr p => rcases p with ⟨a, b⟩; simp [S₁, S₂, eq_comm]
  rw [hset]
  have hp := pickIndex_mem_props hN (augEquiv α β)
    (coupledAugWeight_nonneg hw₁1 hw₂0 hφ hr0 hr1 hr2)
    (coupledAugWeight_sum hw₁1 hw₂1 hr1) (S₁ ∪ S₂)
  refine ⟨hp.1, hp.2.trans ?_⟩
  congr 1; rw [Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
    Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Sum.inr.inj h)).1)]
  change (∑ a ∈ Finset.univ.filter (fun a : α => φ a = b₀), r a) +
    ∑ a : α, coupledAugWeight w₁ w₂ φ r (Sum.inr (a, b₀)) = w₂ b₀
  rw [sum_coupledAugWeight_inr_snd hw₁1 hw₂0 hw₂1 hφ hr2 b₀, Finset.sum_filter]; ring

private theorem coupledSample_eq_of_lt {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α]
    {w₁ : α → ℝ} (hw₁1 : ∑ a, w₁ a = 1)
    {w₂ : β → ℝ} (hw₂0 : ∀ b, 0 ≤ w₂ b) (hw₂1 : ∑ b, w₂ b = 1)
    {φ : α → β} (hφ : Function.Injective φ)
    {r : α → ℝ} (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∀ a, r a ≤ w₁ a) (hr2 : ∀ a, r a ≤ w₂ (φ a))
    {v : U01} (hv : v.1 < ∑ a : α, r a) :
    (coupledSample w₁ w₂ φ r v).2 = φ (coupledSample w₁ w₂ φ r v).1 := by
  classical
  have hN : 0 < Fintype.card α + Fintype.card (α × β) := Nat.add_pos_left Fintype.card_pos _
  dsimp only [coupledSample]
  cases hx : pickIndex hN (augEquiv α β) (coupledAugWeight w₁ w₂ φ r) v with
  | inl a => rfl
  | inr p =>
    exfalso
    let w' := fun j => coupledAugWeight w₁ w₂ φ r ((augEquiv α β).symm j)
    have hw'0 : ∀ j, 0 ≤ w' j := fun _ =>
      coupledAugWeight_nonneg hw₁1 hw₂0 hφ hr0 hr1 hr2 _
    have hw'1 : ∑ j, w' j = 1 :=
      ((augEquiv α β).symm.sum_comp _).trans (coupledAugWeight_sum hw₁1 hw₂1 hr1)
    have hcum := ((pickFin_eq_iff hN hw'0 hw'1 v _).mp (by
      have := congrArg (augEquiv α β) hx; simpa [pickIndex] using this)).1
    let S_inl := Finset.univ.image (fun a : α => augEquiv α β (Sum.inl a))
    have hsub : S_inl ⊆ Finset.univ.filter (fun j => j.1 < (augEquiv α β (Sum.inr p)).1) := by
      intro j hj; rcases Finset.mem_image.mp hj with ⟨a, _, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, augEquiv, Equiv.trans_apply,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
      exact Nat.lt_of_lt_of_le (Fintype.equivFin α a).2 (Nat.le_add_right _ _)
    have hsum_le : ∑ a : α, r a ≤ cumFin w' (augEquiv α β (Sum.inr p)) := by
      have hsum_eq : (∑ a : α, r a) = ∑ j ∈ S_inl, w' j := by
        rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj ((augEquiv α β).injective h))]
        exact Finset.sum_congr rfl fun a _ => by
          dsimp only [w']; rw [(augEquiv α β).symm_apply_apply]; rfl
      rw [hsum_eq]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hw'0 j)
    linarith

/-! ### Atom-Level HRN Samplers and Pair-Step Coupling -/

private instance instNonemptyVertexSet (s : HRNState) : Nonempty ↥s.vertexSet :=
  ⟨⟨1, s.one_mem_vertexSet⟩⟩

/-- Disjoint union of edge atoms `Fin s.edges.length` and baseline vertex atoms `↥s.vertexSet`. -/
abbrev InAtom (s : HRNState) : Type := Fin s.edges.length ⊕ ↥s.vertexSet

private instance instNonemptyInAtom (s : HRNState) : Nonempty (InAtom s) :=
  ⟨Sum.inr ⟨1, s.one_mem_vertexSet⟩⟩

/-- Atom probability weight decomposing `inAttachProb θ s` across edge endpoints and vertices. -/
def inAtomWeight (θ : HRNParams) (s : HRNState) : InAtom s → ℝ
  | Sum.inl _ => θ.p * (1 / ((s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ)))
  | Sum.inr _ =>
    (1 - θ.p) * (1 / (s.vertexCount : ℝ)) +
      θ.p * (θ.deltaIn / ((s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ)))

/-- Projection from an in-attachment atom to its target vertex in `s.vertexSet`. -/
@[expose] def decodeInAtom (s : HRNState) : InAtom s → ↥s.vertexSet
  | Sum.inl idx =>
    have hm := Finset.mem_Icc.mp (s.edges_mem _ (List.getElem_mem idx.2)).2
    ⟨(s.edges[idx.1]).2, (s.mem_vertexSet_iff _).mpr hm⟩
  | Sum.inr i => i

@[simp]
theorem decodeInAtom_inl (s : HRNState) (idx : Fin s.edges.length) :
    (decodeInAtom s (Sum.inl idx)).1 = (s.edges[idx.1]).2 := rfl

@[simp]
theorem decodeInAtom_inr (s : HRNState) (i : ↥s.vertexSet) :
    decodeInAtom s (Sum.inr i) = i := rfl

private theorem inAtomWeight_nonneg (θ : HRNParams) (s : HRNState) (x : InAtom s) :
    0 ≤ inAtomWeight θ s x := by
  have hV : (0 : ℝ) < (s.vertexCount : ℝ) := Nat.cast_pos.mpr s.vertexCount_pos
  have hW : (0 : ℝ) < (s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ) := by
    have := θ.deltaIn_pos; positivity
  have hp0 := θ.p_nonneg; have hp1 := sub_nonneg.mpr θ.p_le_one; have hδ := θ.deltaIn_pos
  cases x <;> dsimp only [inAtomWeight] <;> positivity

private theorem sum_inAtomWeight (θ : HRNParams) (s : HRNState) :
    ∑ x : InAtom s, inAtomWeight θ s x = 1 := by
  have hV : (0 : ℝ) < (s.vertexCount : ℝ) := Nat.cast_pos.mpr s.vertexCount_pos
  have hW : (0 : ℝ) < (s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ) := by
    have := θ.deltaIn_pos; positivity
  rw [Fintype.sum_sum_type]; dsimp only [inAtomWeight]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, s.card_vertexSet, nsmul_eq_mul]
  field_simp [hV.ne', hW.ne']; ring

private theorem card_fin_filter_getElem {α : Type*} (L : List α) (p : α → Bool) :
    (Finset.univ.filter (fun idx : Fin L.length => p L[idx.1] = true)).card =
      (L.filter p).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.filter_cons]
    let S := Finset.univ.filter (fun idx : Fin (a :: L).length => p (a :: L)[idx.1] = true)
    let T := Finset.univ.filter (fun idx : Fin L.length => p L[idx.1] = true)
    have hbij : (S.erase 0).card = T.card := by
      refine Finset.card_bij (fun (idx : Fin (a :: L).length) hidx =>
          idx.pred (Finset.mem_erase.mp hidx).1)
        (fun idx hidx => by
          rcases Finset.mem_erase.mp hidx with ⟨hne, hmem⟩
          simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
          cases idx using Fin.cases with
          | zero => exact absurd rfl hne
          | succ j => simpa using hmem)
        (fun idx₁ h₁ idx₂ h₂ h => by
          have := congrArg Fin.succ h
          rwa [Fin.succ_pred, Fin.succ_pred] at this)
        (fun j hj => ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, by
          simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simpa using hj⟩,
          Fin.pred_succ j⟩)
    by_cases ha : p a = true
    · have h0 : (0 : Fin (a :: L).length) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero,
          List.getElem_cons_zero]
        exact ha
      have hcard := Finset.card_erase_add_one h0
      simp only [ha, ↓reduceIte, List.length_cons]
      change S.card = (L.filter p).length + 1
      have : T.card = (L.filter p).length := ih
      omega
    · have h0 : (0 : Fin (a :: L).length) ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero,
          List.getElem_cons_zero]
        exact ha
      rw [Finset.erase_eq_of_notMem h0] at hbij
      dsimp only [S, T] at hbij
      simp only [ha, Bool.false_eq_true, ↓reduceIte, hbij, ih]

private theorem sum_decodeInAtom_eq (θ : HRNParams) (s : HRNState) (i₀ : ↥s.vertexSet) :
    ∑ x ∈ Finset.univ.filter (fun x : InAtom s => decodeInAtom s x = i₀), inAtomWeight θ s x =
      inAttachProb θ s i₀.1 := by
  let idxFin := Finset.univ.filter
    (fun idx : Fin s.edges.length => decide ((s.edges[idx.1]).2 = i₀.1) = true)
  have hfilt : Finset.univ.filter (fun x : InAtom s => decodeInAtom s x = i₀) =
      insert (Sum.inr i₀) (idxFin.image Sum.inl) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image, idxFin, decide_eq_true_eq]
    cases x with
    | inl idx => simp [decodeInAtom, Subtype.ext_iff]
    | inr i => simp [decodeInAtom]
  rw [hfilt, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
  dsimp only [inAtomWeight]
  rw [Finset.sum_const, nsmul_eq_mul,
    show idxFin.card = s.inDegree i₀.1 by
      rw [s.inDegree_def]
      exact card_fin_filter_getElem s.edges (fun e => decide (e.2 = i₀.1)), inAttachProb_eq]
  have hV : (0 : ℝ) < (s.vertexCount : ℝ) := Nat.cast_pos.mpr s.vertexCount_pos
  have hW : (0 : ℝ) < (s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ) := by
    have := θ.deltaIn_pos; positivity
  field_simp [hV.ne', hW.ne']; ring

/-- Order-preserving vertex index injection skipping `V₀ + 1`. -/
@[expose] def shiftIdx (V₀ k : ℕ) : ℕ := if k ≤ V₀ then k else k + 1

theorem shiftIdx_def (V₀ k : ℕ) : shiftIdx V₀ k = if k ≤ V₀ then k else k + 1 := rfl

theorem shiftIdx_injective (V₀ : ℕ) : Function.Injective (shiftIdx V₀) := by
  intro a b h; unfold shiftIdx at h; split_ifs at h with ha hb hb <;> omega

theorem shiftIdx_ne_succ (V₀ k : ℕ) : shiftIdx V₀ k ≠ V₀ + 1 := by
  unfold shiftIdx; split_ifs <;> omega

/-- Atom injection from `s₁` into `s₂` when `s₂` has one extra vertex at index `V₀ + 1`. -/
@[expose] def shiftInAtom (V₀ : ℕ) {s₁ s₂ : HRNState} (hel : s₁.edges.length = s₂.edges.length)
    (_hV₀ : V₀ ≤ s₁.vertexCount) (hvc : s₂.vertexCount = s₁.vertexCount + 1) :
    InAtom s₁ → InAtom s₂
  | Sum.inl idx => Sum.inl ⟨idx.1, hel ▸ idx.2⟩
  | Sum.inr i =>
    have hi := (s₁.mem_vertexSet_iff _).mp i.2
    have hhi : 1 ≤ shiftIdx V₀ i.1 ∧ shiftIdx V₀ i.1 ≤ s₂.vertexCount := by
      unfold shiftIdx; split_ifs <;> omega
    Sum.inr ⟨shiftIdx V₀ i.1, (s₂.mem_vertexSet_iff _).mpr hhi⟩

@[simp]
theorem decodeInAtom_shiftInAtom_inl (V₀ : ℕ) {s₁ s₂ : HRNState}
    (hel : s₁.edges.length = s₂.edges.length) (hV₀ : V₀ ≤ s₁.vertexCount)
    (hvc : s₂.vertexCount = s₁.vertexCount + 1) (idx : Fin s₁.edges.length) :
    (decodeInAtom s₂ (shiftInAtom V₀ hel hV₀ hvc (Sum.inl idx))).1 =
      (s₂.edges[idx.1]'(hel ▸ idx.2)).2 := rfl

@[simp]
theorem decodeInAtom_shiftInAtom_inr (V₀ : ℕ) {s₁ s₂ : HRNState}
    (hel : s₁.edges.length = s₂.edges.length) (hV₀ : V₀ ≤ s₁.vertexCount)
    (hvc : s₂.vertexCount = s₁.vertexCount + 1) (i : ↥s₁.vertexSet) :
    (decodeInAtom s₂ (shiftInAtom V₀ hel hV₀ hvc (Sum.inr i))).1 =
      shiftIdx V₀ i.1 := rfl

private theorem shiftInAtom_injective (V₀ : ℕ) {s₁ s₂ : HRNState}
    (hel : s₁.edges.length = s₂.edges.length) (hV₀ : V₀ ≤ s₁.vertexCount)
    (hvc : s₂.vertexCount = s₁.vertexCount + 1) :
    Function.Injective (shiftInAtom V₀ hel hV₀ hvc) := by
  intro x y h; unfold shiftInAtom at h
  cases x with
  | inl idx₁ =>
    cases y with
    | inl idx₂ => simp only [Sum.inl.injEq, Fin.mk.injEq] at h; exact congrArg Sum.inl (Fin.ext h)
    | inr _ => cases h
  | inr i₁ =>
    cases y with
    | inl _ => cases h
    | inr i₂ =>
      simp only [Sum.inr.injEq, Subtype.mk.injEq] at h
      exact congrArg Sum.inr (Subtype.ext (shiftIdx_injective V₀ h))

private theorem inAtomWeight_shift_le (θ : HRNParams) (V₀ : ℕ) {s₁ s₂ : HRNState}
    (hel : s₁.edges.length = s₂.edges.length) (hV₀ : V₀ ≤ s₁.vertexCount)
    (hvc : s₂.vertexCount = s₁.vertexCount + 1) (x : InAtom s₁) :
    inAtomWeight θ s₂ (shiftInAtom V₀ hel hV₀ hvc x) ≤ inAtomWeight θ s₁ x := by
  have hV1 : (0 : ℝ) < (s₁.vertexCount : ℝ) := Nat.cast_pos.mpr s₁.vertexCount_pos
  have hV_le : (s₁.vertexCount : ℝ) ≤ (s₂.vertexCount : ℝ) := by
    exact_mod_cast (by omega : s₁.vertexCount ≤ s₂.vertexCount)
  have hW1 : (0 : ℝ) < (s₁.edges.length : ℝ) + θ.deltaIn * (s₁.vertexCount : ℝ) := by
    have := θ.deltaIn_pos; positivity
  have hW_le : (s₁.edges.length : ℝ) + θ.deltaIn * (s₁.vertexCount : ℝ) ≤
      (s₂.edges.length : ℝ) + θ.deltaIn * (s₂.vertexCount : ℝ) := by
    rw [hel]; have := θ.deltaIn_pos.le; nlinarith
  unfold shiftInAtom inAtomWeight
  cases x with
  | inl _ => exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hW1 hW_le) θ.p_nonneg
  | inr _ =>
    exact add_le_add
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hV1 hV_le) (sub_nonneg.mpr θ.p_le_one))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left θ.deltaIn_pos.le hW1 hW_le) θ.p_nonneg)

private theorem sum_inAtomWeight_shift_ge (θ : HRNParams) (V₀ : ℕ) {s₁ s₂ : HRNState}
    (hV₀1 : 1 ≤ V₀) (hel : s₁.edges.length = s₂.edges.length) (hV₀ : V₀ ≤ s₁.vertexCount)
    (hvc : s₂.vertexCount = s₁.vertexCount + 1) :
    (s₁.vertexCount : ℝ) / ((s₁.vertexCount : ℝ) + 1) ≤
      ∑ x : InAtom s₁, inAtomWeight θ s₂ (shiftInAtom V₀ hel hV₀ hvc x) := by
  let y₀ : InAtom s₂ := Sum.inr ⟨V₀ + 1, (s₂.mem_vertexSet_iff _).mpr (by omega)⟩
  have himg : Finset.univ.image (shiftInAtom V₀ hel hV₀ hvc) = Finset.univ.erase y₀ := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true, y₀]
    cases y with
    | inl idx =>
      exact ⟨fun _ => by simp, fun _ => ⟨Sum.inl ⟨idx.1, hel.symm ▸ idx.2⟩, rfl⟩⟩
    | inr j =>
      simp only [ne_eq, Sum.inr.injEq]
      refine ⟨fun ⟨x, hx⟩ => ?_, fun hne => ?_⟩
      · cases x with
        | inl _ => simp [shiftInAtom] at hx
        | inr i =>
          simp only [shiftInAtom, Sum.inr.injEq] at hx
          intro hjeq
          exact shiftIdx_ne_succ V₀ i.1
            ((congrArg Subtype.val hx).trans (congrArg Subtype.val hjeq))
      · have hj_b := (s₂.mem_vertexSet_iff _).mp j.2
        have hj_ne : j.1 ≠ V₀ + 1 := fun h => hne (Subtype.ext h)
        by_cases hj_le : j.1 ≤ V₀
        · refine ⟨Sum.inr ⟨j.1, (s₁.mem_vertexSet_iff _).mpr ⟨hj_b.1, hj_le.trans hV₀⟩⟩, ?_⟩
          apply congrArg Sum.inr; apply Subtype.ext
          change shiftIdx V₀ j.1 = j.1; unfold shiftIdx; exact ite_eq_left hj_le
        · refine ⟨Sum.inr ⟨j.1 - 1, (s₁.mem_vertexSet_iff _).mpr ⟨by omega, by omega⟩⟩, ?_⟩
          apply congrArg Sum.inr; apply Subtype.ext
          change shiftIdx V₀ (j.1 - 1) = j.1; unfold shiftIdx; rw [ite_eq_right (by omega)]; omega
  have hsum_img :
      (∑ x : InAtom s₁, inAtomWeight θ s₂ (shiftInAtom V₀ hel hV₀ hvc x)) =
        1 - inAtomWeight θ s₂ y₀ := by
    rw [← Finset.sum_image (fun _ _ _ _ h => shiftInAtom_injective V₀ hel hV₀ hvc h), himg]
    have h2 := Finset.add_sum_erase Finset.univ (inAtomWeight θ s₂) (Finset.mem_univ y₀)
    rw [sum_inAtomWeight θ s₂] at h2; linarith
  rw [hsum_img]; dsimp only [y₀, inAtomWeight]
  have hV2 : (s₂.vertexCount : ℝ) = (s₁.vertexCount : ℝ) + 1 := by exact_mod_cast hvc
  have hW2 : (0 : ℝ) < (s₂.edges.length : ℝ) + θ.deltaIn * (s₂.vertexCount : ℝ) := by
    have := θ.deltaIn_pos; have := s₂.vertexCount_pos; positivity
  have h_pa : θ.deltaIn / ((s₂.edges.length : ℝ) + θ.deltaIn * (s₂.vertexCount : ℝ)) ≤
      1 / (s₂.vertexCount : ℝ) := by
    rw [div_le_div_iff₀ hW2 (Nat.cast_pos.mpr s₂.vertexCount_pos)]
    have hE : (0 : ℝ) ≤ (s₂.edges.length : ℝ) := Nat.cast_nonneg _; nlinarith [θ.deltaIn_pos]
  have h1 := add_le_add_left (mul_le_mul_of_nonneg_left h_pa θ.p_nonneg)
    ((1 - θ.p) * (1 / (s₂.vertexCount : ℝ)))
  have h2 : (1 - θ.p) * (1 / (s₂.vertexCount : ℝ)) + θ.p * (1 / (s₂.vertexCount : ℝ)) =
      1 / ((s₁.vertexCount : ℝ) + 1) := by rw [hV2]; ring
  have h3 : (s₁.vertexCount : ℝ) / ((s₁.vertexCount : ℝ) + 1) =
      1 - 1 / ((s₁.vertexCount : ℝ) + 1) := by
    field_simp [show (s₁.vertexCount : ℝ) + 1 ≠ 0 by positivity]; ring
  linarith

/-- Canonical identification of in-attachment atoms when `s₁` and `s₂` share vertex and edge
counts. -/
@[expose] def eqInAtom {s₁ s₂ : HRNState} (hvc : s₁.vertexCount = s₂.vertexCount)
    (hel : s₁.edges.length = s₂.edges.length) : InAtom s₁ → InAtom s₂
  | Sum.inl idx => Sum.inl ⟨idx.1, hel ▸ idx.2⟩
  | Sum.inr i => Sum.inr ⟨i.1, (s₂.mem_vertexSet_iff _).mpr (hvc ▸ (s₁.mem_vertexSet_iff _).mp i.2)⟩

@[simp]
theorem decodeInAtom_eqInAtom_inl {s₁ s₂ : HRNState}
    (hvc : s₁.vertexCount = s₂.vertexCount) (hel : s₁.edges.length = s₂.edges.length)
    (idx : Fin s₁.edges.length) :
    (decodeInAtom s₂ (eqInAtom hvc hel (Sum.inl idx))).1 =
      (s₂.edges[idx.1]'(hel ▸ idx.2)).2 := rfl

@[simp]
theorem decodeInAtom_eqInAtom_inr {s₁ s₂ : HRNState}
    (hvc : s₁.vertexCount = s₂.vertexCount) (hel : s₁.edges.length = s₂.edges.length)
    (i : ↥s₁.vertexSet) :
    (decodeInAtom s₂ (eqInAtom hvc hel (Sum.inr i))).1 = i.1 := rfl

private theorem eqInAtom_injective {s₁ s₂ : HRNState} (hvc : s₁.vertexCount = s₂.vertexCount)
    (hel : s₁.edges.length = s₂.edges.length) : Function.Injective (eqInAtom hvc hel) := by
  intro x y h; unfold eqInAtom at h
  cases x with
  | inl idx₁ =>
    cases y with
    | inl idx₂ => simp only [Sum.inl.injEq, Fin.mk.injEq] at h; exact congrArg Sum.inl (Fin.ext h)
    | inr _ => cases h
  | inr i₁ =>
    cases y with
    | inl _ => cases h
    | inr i₂ =>
      simp only [Sum.inr.injEq, Subtype.mk.injEq] at h
      exact congrArg Sum.inr (Subtype.ext h)

private theorem inAtomWeight_eqInAtom (θ : HRNParams) {s₁ s₂ : HRNState}
    (hvc : s₁.vertexCount = s₂.vertexCount) (hel : s₁.edges.length = s₂.edges.length)
    (x : InAtom s₁) :
    inAtomWeight θ s₂ (eqInAtom hvc hel x) = inAtomWeight θ s₁ x := by
  unfold eqInAtom inAtomWeight; cases x <;> simp [hvc, hel]

/-- Uniform-$[0, 1)$ sampler for the out-attachment vertex of a single step. -/
def outSampler (θ : HRNParams) (s : HRNState) (v : U01) : ↥s.vertexSet :=
  pickIndex Fintype.card_pos (Fintype.equivFin ↥s.vertexSet)
    (fun i => outAttachProb θ s i.1) v

private theorem outSampler_props (θ : HRNParams) (s : HRNState) (j₀ : ↥s.vertexSet) :
    MeasurableSet {v : U01 | outSampler θ s v = j₀} ∧
      uniform01 {v : U01 | outSampler θ s v = j₀} = ENNReal.ofReal (outAttachProb θ s j₀.1) := by
  have hset : {v : U01 | outSampler θ s v = j₀} =
      {v : U01 | pickIndex Fintype.card_pos (Fintype.equivFin ↥s.vertexSet)
        (fun i => outAttachProb θ s i.1) v ∈ ({j₀} : Finset ↥s.vertexSet)} := by
    ext v; simp [outSampler]
  have hw1 : ∑ i : ↥s.vertexSet, outAttachProb θ s i.1 = 1 := by
    rw [Finset.sum_coe_sort s.vertexSet (outAttachProb θ s), sum_outAttachProb]
  rw [hset]; have hp := pickIndex_mem_props Fintype.card_pos (Fintype.equivFin ↥s.vertexSet)
    (fun i => outAttachProb_nonneg θ s i.1) hw1 {j₀}
  exact ⟨hp.1, hp.2.trans (by simp)⟩

/-- Coupled $[0, 1)$-sampler for in-attachment atoms across a pair `(s₁, s₂)` of states. -/
def coupledInAtom (θ : HRNParams) (V₀ : ℕ) (s₁ s₂ : HRNState)
    (v : U01) : InAtom s₁ × InAtom s₂ :=
  if h_eq : s₁.vertexCount = s₂.vertexCount ∧ s₁.edges.length = s₂.edges.length then
    let φ := eqInAtom h_eq.1 h_eq.2
    coupledSample (inAtomWeight θ s₁) (inAtomWeight θ s₂) φ (fun x => inAtomWeight θ s₂ (φ x)) v
  else if h_sh : s₂.vertexCount = s₁.vertexCount + 1 ∧ s₁.edges.length = s₂.edges.length ∧
      1 ≤ V₀ ∧ V₀ ≤ s₁.vertexCount then
    let φ := shiftInAtom V₀ h_sh.2.1 h_sh.2.2.2 h_sh.1
    coupledSample (inAtomWeight θ s₁) (inAtomWeight θ s₂) φ (fun x => inAtomWeight θ s₂ (φ x)) v
  else if h_sr : s₁.vertexCount = s₂.vertexCount + 1 ∧ s₂.edges.length = s₁.edges.length ∧
      1 ≤ V₀ ∧ V₀ ≤ s₂.vertexCount then
    let φ := shiftInAtom V₀ h_sr.2.1 h_sr.2.2.2 h_sr.1
    (coupledSample (inAtomWeight θ s₂) (inAtomWeight θ s₁) φ
      (fun x => inAtomWeight θ s₁ (φ x)) v).swap
  else
    (pickIndex Fintype.card_pos (Fintype.equivFin (InAtom s₁)) (inAtomWeight θ s₁) v,
     pickIndex Fintype.card_pos (Fintype.equivFin (InAtom s₂)) (inAtomWeight θ s₂) v)

private theorem decodeInAtom_props_of_pointwise (θ : HRNParams) (s : HRNState)
    (f : U01 → InAtom s)
    (hf : ∀ x : InAtom s, MeasurableSet {v : U01 | f v = x} ∧
      uniform01 {v : U01 | f v = x} = ENNReal.ofReal (inAtomWeight θ s x))
    (i₀ : ↥s.vertexSet) :
    MeasurableSet {v : U01 | decodeInAtom s (f v) = i₀} ∧
      uniform01 {v : U01 | decodeInAtom s (f v) = i₀} =
        ENNReal.ofReal (inAttachProb θ s i₀.1) := by
  let S := Finset.univ.filter (fun x : InAtom s => decodeInAtom s x = i₀)
  have hset : {v : U01 | decodeInAtom s (f v) = i₀} = ⋃ x ∈ S, {v : U01 | f v = x} := by
    ext v; simp [S]
  have hdisj : Set.PairwiseDisjoint (S : Set (InAtom s)) (fun x => {v : U01 | f v = x}) := by
    intro x _ y _ hxy; rw [Function.onFun, Set.disjoint_left]; intro v hx hy
    simp only [Set.mem_ofPred_eq] at hx hy; exact hxy (hx.symm.trans hy)
  rw [hset]; refine ⟨Finset.measurableSet_biUnion S (fun x _ => (hf x).1), ?_⟩
  rw [measure_biUnion_finset hdisj (fun x _ => (hf x).1)]; simp_rw [fun x => (hf x).2]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => inAtomWeight_nonneg θ s x),
    sum_decodeInAtom_eq θ s i₀]

private theorem pickIndex_singleton_props {γ : Type*} [Fintype γ] {N : ℕ}
    (hN : 0 < N) (e : γ ≃ Fin N) {w : γ → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (x : γ) :
    MeasurableSet {v : U01 | pickIndex hN e w v = x} ∧
      uniform01 {v : U01 | pickIndex hN e w v = x} = ENNReal.ofReal (w x) := by
  classical
  have h1 : {v : U01 | pickIndex hN e w v = x} =
      {v : U01 | pickIndex hN e w v ∈ ({x} : Finset γ)} := by ext v; simp
  rw [h1]; have hp := pickIndex_mem_props hN e hw0 hw1 {x}; exact ⟨hp.1, hp.2.trans (by simp)⟩

theorem coupledInAtom_fst_props (θ : HRNParams) (V₀ : ℕ) (s₁ s₂ : HRNState)
    (i₀ : ↥s₁.vertexSet) :
    MeasurableSet {v : U01 | decodeInAtom s₁ (coupledInAtom θ V₀ s₁ s₂ v).1 = i₀} ∧
      uniform01 {v : U01 | decodeInAtom s₁ (coupledInAtom θ V₀ s₁ s₂ v).1 = i₀} =
        ENNReal.ofReal (inAttachProb θ s₁ i₀.1) := by
  unfold coupledInAtom; split_ifs with h_eq h_sh h_sr
  · exact decodeInAtom_props_of_pointwise θ s₁ _ (fun x => coupledSample_fst_props
      (sum_inAtomWeight θ s₁) (inAtomWeight_nonneg θ s₂) (sum_inAtomWeight θ s₂)
      (eqInAtom_injective h_eq.1 h_eq.2) (fun y => inAtomWeight_nonneg θ s₂ _)
      (fun y => le_of_eq (inAtomWeight_eqInAtom θ h_eq.1 h_eq.2 y)) (fun _ => le_rfl) x) i₀
  · exact decodeInAtom_props_of_pointwise θ s₁ _ (fun x => coupledSample_fst_props
      (sum_inAtomWeight θ s₁) (inAtomWeight_nonneg θ s₂) (sum_inAtomWeight θ s₂)
      (shiftInAtom_injective V₀ h_sh.2.1 h_sh.2.2.2 h_sh.1)
      (fun y => inAtomWeight_nonneg θ s₂ _)
      (inAtomWeight_shift_le θ V₀ h_sh.2.1 h_sh.2.2.2 h_sh.1) (fun _ => le_rfl) x) i₀
  · exact decodeInAtom_props_of_pointwise θ s₁ _ (fun x => coupledSample_snd_props
      (sum_inAtomWeight θ s₂) (inAtomWeight_nonneg θ s₁) (sum_inAtomWeight θ s₁)
      (shiftInAtom_injective V₀ h_sr.2.1 h_sr.2.2.2 h_sr.1)
      (fun y => inAtomWeight_nonneg θ s₁ _)
      (inAtomWeight_shift_le θ V₀ h_sr.2.1 h_sr.2.2.2 h_sr.1) (fun _ => le_rfl) x) i₀
  · exact decodeInAtom_props_of_pointwise θ s₁ _ (pickIndex_singleton_props Fintype.card_pos
      (Fintype.equivFin (InAtom s₁)) (inAtomWeight_nonneg θ s₁) (sum_inAtomWeight θ s₁)) i₀

theorem coupledInAtom_snd_props (θ : HRNParams) (V₀ : ℕ) (s₁ s₂ : HRNState)
    (i₀ : ↥s₂.vertexSet) :
    MeasurableSet {v : U01 | decodeInAtom s₂ (coupledInAtom θ V₀ s₁ s₂ v).2 = i₀} ∧
      uniform01 {v : U01 | decodeInAtom s₂ (coupledInAtom θ V₀ s₁ s₂ v).2 = i₀} =
        ENNReal.ofReal (inAttachProb θ s₂ i₀.1) := by
  unfold coupledInAtom; split_ifs with h_eq h_sh h_sr
  · exact decodeInAtom_props_of_pointwise θ s₂ _ (fun x => coupledSample_snd_props
      (sum_inAtomWeight θ s₁) (inAtomWeight_nonneg θ s₂) (sum_inAtomWeight θ s₂)
      (eqInAtom_injective h_eq.1 h_eq.2) (fun y => inAtomWeight_nonneg θ s₂ _)
      (fun y => le_of_eq (inAtomWeight_eqInAtom θ h_eq.1 h_eq.2 y)) (fun _ => le_rfl) x) i₀
  · exact decodeInAtom_props_of_pointwise θ s₂ _ (fun x => coupledSample_snd_props
      (sum_inAtomWeight θ s₁) (inAtomWeight_nonneg θ s₂) (sum_inAtomWeight θ s₂)
      (shiftInAtom_injective V₀ h_sh.2.1 h_sh.2.2.2 h_sh.1)
      (fun y => inAtomWeight_nonneg θ s₂ _)
      (inAtomWeight_shift_le θ V₀ h_sh.2.1 h_sh.2.2.2 h_sh.1) (fun _ => le_rfl) x) i₀
  · exact decodeInAtom_props_of_pointwise θ s₂ _ (fun x => coupledSample_fst_props
      (sum_inAtomWeight θ s₂) (inAtomWeight_nonneg θ s₁) (sum_inAtomWeight θ s₁)
      (shiftInAtom_injective V₀ h_sr.2.1 h_sr.2.2.2 h_sr.1)
      (fun y => inAtomWeight_nonneg θ s₁ _)
      (inAtomWeight_shift_le θ V₀ h_sr.2.1 h_sr.2.2.2 h_sr.1) (fun _ => le_rfl) x) i₀
  · exact decodeInAtom_props_of_pointwise θ s₂ _ (pickIndex_singleton_props Fintype.card_pos
      (Fintype.equivFin (InAtom s₂)) (inAtomWeight_nonneg θ s₂) (sum_inAtomWeight θ s₂)) i₀

theorem coupledInAtom_eq_of_eq (θ : HRNParams) (V₀ : ℕ) {s₁ s₂ : HRNState}
    (hvc : s₁.vertexCount = s₂.vertexCount) (hel : s₁.edges.length = s₂.edges.length)
    (v : U01) :
    (coupledInAtom θ V₀ s₁ s₂ v).2 = eqInAtom hvc hel (coupledInAtom θ V₀ s₁ s₂ v).1 := by
  unfold coupledInAtom; rw [dite_eq_left ⟨hvc, hel⟩]
  have hsum : ∑ x : InAtom s₁, inAtomWeight θ s₂ (eqInAtom hvc hel x) = 1 := by
    simp_rw [inAtomWeight_eqInAtom θ hvc hel]; exact sum_inAtomWeight θ s₁
  exact coupledSample_eq_of_lt (sum_inAtomWeight θ s₁) (inAtomWeight_nonneg θ s₂)
    (sum_inAtomWeight θ s₂) (eqInAtom_injective hvc hel)
    (fun x => inAtomWeight_nonneg θ s₂ _)
    (fun x => le_of_eq (inAtomWeight_eqInAtom θ hvc hel x))
    (fun _ => le_rfl) (hsum.symm ▸ v.2.2)

theorem coupledInAtom_eq_of_shift (θ : HRNParams) {V₀ : ℕ} {s₁ s₂ : HRNState}
    (hV₀1 : 1 ≤ V₀) (hV₀ : V₀ ≤ s₁.vertexCount) (hvc : s₂.vertexCount = s₁.vertexCount + 1)
    (hel : s₁.edges.length = s₂.edges.length) {v : U01}
    (hv : v.1 < (s₁.vertexCount : ℝ) / ((s₁.vertexCount : ℝ) + 1)) :
    (coupledInAtom θ V₀ s₁ s₂ v).2 =
      shiftInAtom V₀ hel hV₀ hvc (coupledInAtom θ V₀ s₁ s₂ v).1 := by
  unfold coupledInAtom
  rw [dite_eq_right (fun h => by omega), dite_eq_left ⟨hvc, hel, hV₀1, hV₀⟩]
  exact coupledSample_eq_of_lt (sum_inAtomWeight θ s₁) (inAtomWeight_nonneg θ s₂)
    (sum_inAtomWeight θ s₂) (shiftInAtom_injective V₀ hel hV₀ hvc)
    (fun x => inAtomWeight_nonneg θ s₂ _)
    (inAtomWeight_shift_le θ V₀ hel hV₀ hvc) (fun _ => le_rfl)
    (lt_of_lt_of_le hv (sum_inAtomWeight_shift_ge θ V₀ hV₀1 hel hV₀ hvc))

theorem coupledInAtom_swap (θ : HRNParams) {V₀ : ℕ} (hV₀1 : 1 ≤ V₀) {s₁ s₂ : HRNState}
    (hV₀ : V₀ ≤ s₂.vertexCount) (hvc : s₁.vertexCount = s₂.vertexCount + 1)
    (hel : s₁.edges.length = s₂.edges.length) (v : U01) :
    coupledInAtom θ V₀ s₁ s₂ v = (coupledInAtom θ V₀ s₂ s₁ v).swap := by
  unfold coupledInAtom
  rw [dite_eq_right (fun h => by omega), dite_eq_right (fun h => by omega),
    dite_eq_left ⟨hvc, hel.symm, hV₀1, hV₀⟩, dite_eq_right (fun h => by omega),
    dite_eq_left ⟨hvc, hel.symm, hV₀1, hV₀⟩]

/-- Three uniform-$[0, 1)$ coordinates driving one coupled transition step. -/
abbrev StepSeed : Type := Fin 3 → U01

/-- Product uniform measure on `StepSeed = Fin 3 → U01`. -/
@[expose] def seedMeasure : Measure StepSeed := Measure.pi (fun _ => uniform01)

instance instIsProbabilityMeasureSeedMeasure : IsProbabilityMeasure seedMeasure :=
  Measure.pi.instIsProbabilityMeasure _

private def rect3 (A₀ A₁ A₂ : Set U01) : Set StepSeed :=
  {y : StepSeed | y 0 ∈ A₀ ∧ y 1 ∈ A₁ ∧ y 2 ∈ A₂}

private theorem rect3_eq_pi (A₀ A₁ A₂ : Set U01) :
    rect3 A₀ A₁ A₂ =
      Set.univ.pi (fun j : Fin 3 => if j = 0 then A₀ else if j = 1 then A₁ else A₂) := by
  ext y; simp only [rect3, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  refine ⟨fun ⟨h0, h1, h2⟩ j => ?_,
    fun h => ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩⟩
  fin_cases j <;> simp [h0, h1, h2]

private theorem measurableSet_rect3 {A₀ A₁ A₂ : Set U01}
    (h0 : MeasurableSet A₀) (h1 : MeasurableSet A₁) (h2 : MeasurableSet A₂) :
    MeasurableSet (rect3 A₀ A₁ A₂) := by
  rw [rect3_eq_pi]; refine MeasurableSet.univ_pi fun j => ?_
  fin_cases j <;> simp [h0, h1, h2]

private theorem seedMeasure_rect3 (A₀ A₁ A₂ : Set U01) :
    seedMeasure (rect3 A₀ A₁ A₂) = uniform01 A₀ * uniform01 A₁ * uniform01 A₂ := by
  rw [rect3_eq_pi, seedMeasure, Measure.pi_pi, Fin.prod_univ_three]; simp [mul_assoc]

/-- Scenario selection from a uniform-$[0, 1)$ coordinate `u₀` and chosen attachment vertices. -/
@[expose] def choiceFromCoords (θ : HRNParams) (s : HRNState)
    (inV outV : ↥s.vertexSet) (u₀ : U01) : StepChoice s :=
  if u₀.1 < θ.alpha then .sc1 inV
  else if u₀.1 < θ.alpha + θ.beta then .sc2 outV inV
  else .sc3 outV

theorem choiceFromCoords_def (θ : HRNParams) (s : HRNState)
    (inV outV : ↥s.vertexSet) (u₀ : U01) :
    choiceFromCoords θ s inV outV u₀ =
      if u₀.1 < θ.alpha then .sc1 inV
      else if u₀.1 < θ.alpha + θ.beta then .sc2 outV inV
      else .sc3 outV := rfl

private theorem preimage_choiceFromCoords (θ : HRNParams) (s : HRNState)
    (fIn fOut : U01 → ↥s.vertexSet) (c : StepChoice s) :
    (fun y : StepSeed => choiceFromCoords θ s (fIn (y 1)) (fOut (y 2)) (y 0)) ⁻¹' {c} =
      match c with
      | .sc1 i => rect3 {u | u.1 < θ.alpha} {v | fIn v = i} Set.univ
      | .sc2 j i => rect3 {u | θ.alpha ≤ u.1 ∧ u.1 < θ.alpha + θ.beta}
          {v | fIn v = i} {v | fOut v = j}
      | .sc3 j => rect3 {u | θ.alpha + θ.beta ≤ u.1} Set.univ {v | fOut v = j} := by
  have hαβ : θ.alpha ≤ θ.alpha + θ.beta := le_add_of_nonneg_right θ.beta_nonneg
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, choiceFromCoords, rect3, Set.mem_ofPred_eq]
  cases c with
  | sc1 i =>
    by_cases h1 : (y 0).1 < θ.alpha <;> by_cases h2 : (y 0).1 < θ.alpha + θ.beta <;>
      simp [h1, h2, eq_comm]
  | sc2 j i =>
    by_cases h1 : (y 0).1 < θ.alpha
    · simp [h1, eq_comm]
    · by_cases h2 : (y 0).1 < θ.alpha + θ.beta
      · simp [h1, h2, not_lt.mp h1, eq_comm, and_comm]
      · simp [h1, h2, eq_comm]
  | sc3 j =>
    by_cases h1 : (y 0).1 < θ.alpha
    · simp only [Fin.isValue, Set.mem_univ, true_and, Set.mem_ofPred_eq, h1, ↓reduceIte,
        reduceCtorEq, false_iff, not_and]
      intro hle; linarith
    · by_cases h2 : (y 0).1 < θ.alpha + θ.beta
      · simp [h1, h2, eq_comm]
      · simp [h1, h2, not_lt.mp h2, eq_comm]

private theorem measurableSet_preimage_choiceFromCoords (θ : HRNParams) (s : HRNState)
    (fIn fOut : U01 → ↥s.vertexSet)
    (hmIn : ∀ i : ↥s.vertexSet, MeasurableSet {v : U01 | fIn v = i})
    (hmOut : ∀ j : ↥s.vertexSet, MeasurableSet {v : U01 | fOut v = j})
    (c : StepChoice s) :
    MeasurableSet
      ((fun y : StepSeed => choiceFromCoords θ s (fIn (y 1)) (fOut (y 2)) (y 0)) ⁻¹' {c}) := by
  rw [preimage_choiceFromCoords]; cases c with
  | sc1 i =>
    exact measurableSet_rect3
      (measurableSet_Iio.preimage measurable_subtype_coe) (hmIn i) MeasurableSet.univ
  | sc2 j i =>
    exact measurableSet_rect3
      ((measurableSet_Ici.preimage measurable_subtype_coe).inter
        (measurableSet_Iio.preimage measurable_subtype_coe))
      (hmIn i) (hmOut j)
  | sc3 j =>
    exact measurableSet_rect3
      (measurableSet_Ici.preimage measurable_subtype_coe) MeasurableSet.univ (hmOut j)

private theorem measurable_stepFromCoords (θ : HRNParams) (s : HRNState)
    (fIn fOut : U01 → ↥s.vertexSet)
    (hmIn : ∀ i : ↥s.vertexSet, MeasurableSet {v : U01 | fIn v = i})
    (hmOut : ∀ j : ↥s.vertexSet, MeasurableSet {v : U01 | fOut v = j}) :
    Measurable (fun y : StepSeed =>
      applyStep s (choiceFromCoords θ s (fIn (y 1)) (fOut (y 2)) (y 0))) := by
  refine measurable_of_countable_codomain fun s' => ?_
  have hpre : (fun y : StepSeed =>
      applyStep s (choiceFromCoords θ s (fIn (y 1)) (fOut (y 2)) (y 0))) ⁻¹' {s'} =
      ⋃ c ∈ Finset.univ.filter (fun c : StepChoice s => applyStep s c = s'),
        ((fun y : StepSeed => choiceFromCoords θ s (fIn (y 1)) (fOut (y 2)) (y 0)) ⁻¹' {c}) := by
    ext y; simp [eq_comm]
  rw [hpre]; exact Finset.measurableSet_biUnion _ fun c _ =>
    measurableSet_preimage_choiceFromCoords θ s fIn fOut hmIn hmOut c

private theorem map_choiceFromCoords (θ : HRNParams) (s : HRNState)
    (fIn fOut : U01 → ↥s.vertexSet)
    (hIn : ∀ i : ↥s.vertexSet, MeasurableSet {v : U01 | fIn v = i} ∧
      uniform01 {v : U01 | fIn v = i} = ENNReal.ofReal (inAttachProb θ s i.1))
    (hOut : ∀ j : ↥s.vertexSet, MeasurableSet {v : U01 | fOut v = j} ∧
      uniform01 {v : U01 | fOut v = j} = ENNReal.ofReal (outAttachProb θ s j.1)) :
    seedMeasure.map (fun y : StepSeed =>
        applyStep s (choiceFromCoords θ s (fIn (y 1)) (fOut (y 2)) (y 0))) =
      (hrnStepPMF θ s).toMeasure := by
  let g : StepSeed → StepChoice s :=
    fun y => choiceFromCoords θ s (fIn (y 1)) (fOut (y 2)) (y 0)
  have hαβ : θ.alpha ≤ θ.alpha + θ.beta := le_add_of_nonneg_right θ.beta_nonneg
  have hαβ1 : θ.alpha + θ.beta ≤ 1 := by linarith [θ.sum_scenarios, θ.gamma_nonneg]
  have hm_g : Measurable g := measurable_of_countable_codomain fun c =>
    measurableSet_preimage_choiceFromCoords θ s fIn fOut
      (fun i => (hIn i).1) (fun j => (hOut j).1) c
  have hmap_g : seedMeasure.map g = (stepChoicePMF θ s).toMeasure := by
    apply Measure.ext_of_singleton; intro c
    rw [Measure.map_apply hm_g (by trivial), PMF.toMeasure_apply_singleton _ _ (by trivial),
      stepChoicePMF_apply, preimage_choiceFromCoords]
    cases c with
    | sc1 i =>
      rw [seedMeasure_rect3, uniform01_lt θ.alpha_le_one, (hIn i).2, measure_univ, mul_one,
        ← ENNReal.ofReal_mul θ.alpha_nonneg, ← ENNReal.ofReal_coe_nnreal, coe_stepWeight_sc1]
    | sc2 j i =>
      rw [seedMeasure_rect3, uniform01_Ico θ.alpha_nonneg hαβ1, (hIn i).2, (hOut j).2,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hαβ),
        ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hαβ) (inAttachProb_nonneg θ s i.1)),
        ← ENNReal.ofReal_coe_nnreal, coe_stepWeight_sc2]
      congr 1; ring
    | sc3 j =>
      rw [seedMeasure_rect3, uniform01_ge θ.alpha_add_beta_nonneg, measure_univ, mul_one,
        (hOut j).2, ← ENNReal.ofReal_mul (sub_nonneg.mpr hαβ1), ← ENNReal.ofReal_coe_nnreal,
        coe_stepWeight_sc3]
      congr 2; linarith [θ.sum_scenarios]
  change seedMeasure.map (applyStep s ∘ g) = (hrnStepPMF θ s).toMeasure
  have hm_app : Measurable (applyStep s) := fun _ _ => trivial
  have hcomp : seedMeasure.map (applyStep s ∘ g) = (seedMeasure.map g).map (applyStep s) :=
    (Measure.map_map (hg := hm_app) (hf := hm_g)).symm
  rw [hcomp, hmap_g, hrnStepPMF_def, PMF.toMeasure_map (hf := hm_app)]

/-- Joint one-step transition sampler on `HRNState × HRNState` driven by `StepSeed`. -/
@[expose] def pairStepSampler (θ : HRNParams) (V₀ : ℕ) (p : HRNState × HRNState)
    (y : StepSeed) : HRNState × HRNState :=
  let atoms := coupledInAtom θ V₀ p.1 p.2 (y 1)
  (applyStep p.1 (choiceFromCoords θ p.1 (decodeInAtom p.1 atoms.1) (outSampler θ p.1 (y 2)) (y 0)),
   applyStep p.2 (choiceFromCoords θ p.2 (decodeInAtom p.2 atoms.2) (outSampler θ p.2 (y 2)) (y 0)))

theorem pairStepSampler_def (θ : HRNParams) (V₀ : ℕ) (p : HRNState × HRNState)
    (y : StepSeed) :
    pairStepSampler θ V₀ p y =
      let atoms := coupledInAtom θ V₀ p.1 p.2 (y 1)
      (applyStep p.1
        (choiceFromCoords θ p.1 (decodeInAtom p.1 atoms.1) (outSampler θ p.1 (y 2)) (y 0)),
       applyStep p.2
        (choiceFromCoords θ p.2 (decodeInAtom p.2 atoms.2) (outSampler θ p.2 (y 2)) (y 0))) := rfl

theorem measurable_pairStepSampler (θ : HRNParams) (V₀ : ℕ) (p : HRNState × HRNState) :
    Measurable (pairStepSampler θ V₀ p) :=
  (measurable_stepFromCoords θ p.1 _ _
    (fun i => (coupledInAtom_fst_props θ V₀ p.1 p.2 i).1)
    (fun j => (outSampler_props θ p.1 j).1)).prodMk
  (measurable_stepFromCoords θ p.2 _ _
    (fun i => (coupledInAtom_snd_props θ V₀ p.1 p.2 i).1)
    (fun j => (outSampler_props θ p.2 j).1))

theorem map_pairStepSampler_fst (θ : HRNParams) (V₀ : ℕ) (p : HRNState × HRNState) :
    seedMeasure.map (fun y => (pairStepSampler θ V₀ p y).1) = (hrnStepPMF θ p.1).toMeasure :=
  map_choiceFromCoords θ p.1
    (fun v => decodeInAtom p.1 (coupledInAtom θ V₀ p.1 p.2 v).1) (outSampler θ p.1)
    (coupledInAtom_fst_props θ V₀ p.1 p.2) (outSampler_props θ p.1)

theorem map_pairStepSampler_snd (θ : HRNParams) (V₀ : ℕ) (p : HRNState × HRNState) :
    seedMeasure.map (fun y => (pairStepSampler θ V₀ p y).2) = (hrnStepPMF θ p.2).toMeasure :=
  map_choiceFromCoords θ p.2
    (fun v => decodeInAtom p.2 (coupledInAtom θ V₀ p.1 p.2 v).2) (outSampler θ p.2)
    (coupledInAtom_snd_props θ V₀ p.1 p.2) (outSampler_props θ p.2)

end

end Papers.arxiv_2101_04611
