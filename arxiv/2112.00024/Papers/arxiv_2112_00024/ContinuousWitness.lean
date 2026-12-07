module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farid Shahandeh, "Quantum computational
   advantage implies contextuality", arXiv:2112.00024, https://arxiv.org/abs/2112.00024.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00024.ApproximateDiscretization

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuous-Variable Discretization Non-Vacuity Witness (`arXiv:2112.00024`)

This module constructs an explicit joint non-vacuity witness for
`DiscretizableMeasurableModel` and `mem_BPP_of_discretizable_measurableFactorizedModel`
(`main.tex:414-420`):

- `cvXorFamily`: uniform 2-qubit CNOT circuit family computing `x₀ ⊕ x₁`.
- `cvXorContinuousModel`: a continuous-variable locally factorized ontological model on
  uncountable `(ℝ, ℝ)` with Lebesgue initial measures `volume.restrict (Ico 0 1)` (`false`)
  and `volume.restrict (Ico 1 2)` (`true`), Borel-measurable `CNOT` map, and threshold readout.
- `cvXorDiscretizableModel`: a `DiscretizableMeasurableModel cvXorFamily 0` obtained from
  `cvXorContinuousModel` via growing `n`-dependent dyadic partitions `k₁ n = 2 ^ (n + 1)` of
  width `2 ^ (-n)` and polynomial-time discrete samplers.
- `cvDiscretization_nonvacuity`: verifies `k₁ 0 = 2`, `k₁ 1 = 4`, `k₁ 2 = 8`, `A_xor ∈ BQP enc`,
  and `A_xor ∈ BPP enc`.
-/

public section

namespace Papers.arxiv_2112_00024

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM Finset
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Section-local `MeasurableSpace` instance on `FactorizedOnticState`. -/
local instance instFactorizedMeasSpaceCW (w : ℕ) (Λ₁ Λ₂ : Type*)
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] :
    MeasurableSpace (FactorizedOnticState w Λ₁ Λ₂) :=
  factorizedMeasSpace w Λ₁ Λ₂

/-- Section-local `Fintype` instance on `FactorizedOnticState` for finite factors. -/
local instance instFintypeFactorizedOnticStateCW (w : ℕ) (Λ₁ Λ₂ : Type*)
    [Fintype Λ₁] [Fintype Λ₂] : Fintype (FactorizedOnticState w Λ₁ Λ₂) :=
  Fintype.ofEquiv ((Fin w → Λ₁) × ({p : Fin w × Fin w // p.1 < p.2} → Λ₂))
    ⟨fun p => ⟨p.1, p.2⟩, fun s => (s.localState, s.pairState),
     fun _ => rfl, fun _ => rfl⟩

/-- Section-local `DecidableEq` instance on `FactorizedOnticState`. -/
noncomputable local instance instDecidableEqFactorizedOnticStateCW (w : ℕ) (Λ₁ Λ₂ : Type*) :
    DecidableEq (FactorizedOnticState w Λ₁ Λ₂) :=
  Classical.decEq _

/-- Concrete uniform 2-qubit CNOT circuit family computing `x₀ ⊕ x₁` on qubit `0`. -/
@[expose] def cvXorFamily : UniformCircuitFamily where
  width n := max n 2
  gates _ := [(false, 0, [1])]
  computableInPolyTime_width :=
    ComputableInPolyTime.unary_max.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2))
  computableInPolyTime_gates := ComputableInPolyTime.const [(false, 0, [1])]
  le_width n := le_max_left n 2
  width_pos n := lt_of_lt_of_le (by decide : 0 < 2) (le_max_right n 2)
  wellFormed n g hg := by
    rw [List.mem_singleton.mp hg]
    have h2 : 2 ≤ max n 2 := le_max_right n 2
    simp only [GateCode.WellFormed, List.length_singleton, Nat.reduceLeDiff, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, Nat.zero_ne_one, not_false_eq_true,
      List.nodup_nil, and_self, forall_eq_or_imp, true_and]
    exact ⟨by omega, by omega⟩

private noncomputable def cvFlip (v : ℝ) : ℝ :=
  if v < 0 then 1 else if v < 1 then v + 1 else if v < 2 then v - 1 else 0

private lemma measurable_cvFlip : Measurable cvFlip := by
  unfold cvFlip
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio (measurable_id.add_const 1)
      (Measurable.ite measurableSet_Iio (measurable_id.sub_const 1) measurable_const))

private lemma le_one_cvFlip_iff (v : ℝ) : 1 ≤ cvFlip v ↔ ¬ (1 ≤ v) := by
  unfold cvFlip
  split_ifs with h0 h1 h2
  · simp [show ¬ (1 ≤ v) by linarith]
  · simp [show 1 ≤ v + 1 by linarith, show ¬ (1 ≤ v) by linarith]
  · simp [show ¬ (1 ≤ v - 1) by linarith, show 1 ≤ v by linarith]
  · simp [show ¬ ((1 : ℝ) ≤ 0) by norm_num, show 1 ≤ v by linarith]

private noncomputable def cvCnotMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, if 1 ≤ p.1 then cvFlip p.2.1 else p.2.1, if 1 ≤ p.1 then cvFlip p.2.2 else p.2.2)

private lemma measurable_cvCnotMap : Measurable cvCnotMap := by
  unfold cvCnotMap
  refine measurable_fst.prodMk ?_
  refine (Measurable.ite (measurable_fst measurableSet_Ici)
    (measurable_cvFlip.comp (measurable_fst.comp measurable_snd))
    (measurable_fst.comp measurable_snd)).prodMk ?_
  exact Measurable.ite (measurable_fst measurableSet_Ici)
    (measurable_cvFlip.comp (measurable_snd.comp measurable_snd))
    (measurable_snd.comp measurable_snd)

private lemma measurable_decide_le_one : Measurable (fun v : ℝ => decide (1 ≤ v)) := by
  have h : (fun v : ℝ => decide (1 ≤ v)) = fun v => if 1 ≤ v then true else false := by
    funext v; by_cases hv : 1 ≤ v <;> simp [hv]
  rw [h]
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

private noncomputable def cvInitMeas (b : Bool) : Measure ℝ :=
  if b then volume.restrict (Set.Ico (1 : ℝ) 2) else volume.restrict (Set.Ico (0 : ℝ) 1)

private lemma isProb_cvInitMeas (b : Bool) : IsProbabilityMeasure (cvInitMeas b) := by
  refine ⟨?_⟩
  cases b
  · simp [cvInitMeas, Measure.restrict_apply, Real.volume_Ico]
  · simp [cvInitMeas, Measure.restrict_apply, Real.volume_Ico]
    norm_num

/-- Concrete continuous-variable locally factorized ontological model on `(ℝ, ℝ)` for
`cvXorFamily.width n`, with Lebesgue initial distributions `volume.restrict (Ico 0 1)` (`false`)
and `volume.restrict (Ico 1 2)` (`true`), Borel-measurable `CV` `CNOT` transform `cvCnotMap`, and
threshold readout `1 ≤ v`. -/
noncomputable def cvXorContinuousModel (n : ℕ) :
    MeasurableFactorizedModel (cvXorFamily.width n) ℝ ℝ where
  pairZero := 0
  initMeas := cvInitMeas
  isProb_init := isProb_cvInitMeas
  updateH := Kernel.deterministic id measurable_id
  updateNot := Kernel.deterministic cvFlip measurable_cvFlip
  updateCnot := Kernel.deterministic cvCnotMap measurable_cvCnotMap
  updateToffoli := Kernel.deterministic id measurable_id
  readout := Kernel.deterministic (fun v : ℝ => decide (1 ≤ v)) measurable_decide_le_one

private lemma cv_cvXorFamily_acceptProb (x : List Bool) :
    cvXorFamily.acceptProb x =
      if (x.getD 0 false ^^ x.getD 1 false) = true then 1 else 0 := by
  set m := max x.length 2
  have hm2 : 2 ≤ m := le_max_right x.length 2
  change Quantum.acceptProb m [(false, 0, [1])] x = _
  rw [Quantum.acceptProb]
  have hcode : GateCode.toPlacedGate? m (false, 0, [1]) =
      some ⟨2, Gate.cnot, ⟨![⟨1, by omega⟩, ⟨0, by omega⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij)⟩⟩ := by
    simp [GateCode.toPlacedGate?, show (1 : ℕ) < m by omega, show (0 : ℕ) < m by omega]
  have hcirc : Circuit.ofCodes m [(false, 0, [1])] =
      [⟨2, Gate.cnot, ⟨![⟨1, by omega⟩, ⟨0, by omega⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij)⟩⟩] := by
    simp [Circuit.ofCodes, hcode]
  rw [Circuit.run, hcirc, Circuit.eval_cons, Circuit.eval_nil]
  have hev := GateCode.eval_toPlacedGate_ket hcode (show 0 < m by omega) (inputState m x)
  rw [hev]
  have hbit1 : (List.ofFn (inputState m x)).getD 1 false = x.getD 1 false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
    rfl
  have hbit0 : inputState m x ⟨0, by omega⟩ = x.getD 0 false := rfl
  set y0 : Fin m → Bool := Function.update (inputState m x) ⟨0, by omega⟩
    (x.getD 0 false ^^ x.getD 1 false)
  have hy0_eq : Function.update (inputState m x) ⟨0, by omega⟩
      (inputState m x ⟨0, by omega⟩ ^^
        ([1] : List ℕ).all fun c => (List.ofFn (inputState m x)).getD c false) = y0 := by
    simp only [y0, List.all_cons, List.all_nil, Bool.and_true, hbit1, hbit0]
  rw [hy0_eq, measureProb_ket]
  have hmem : y0 ∈ accepting m ↔ (x.getD 0 false ^^ x.getD 1 false) = true := by
    rw [mem_accepting (show 0 < m by omega)]
    simp only [y0, Function.update_self]
  by_cases hxor : (x.getD 0 false ^^ x.getD 1 false) = true
  · simp only [hmem.mpr hxor, hxor, ↓reduceIte]
  · simp only [mt hmem.mp hxor, hxor, Bool.false_eq_true, ↓reduceIte]

private lemma cvInitMeas_Ici_one (b : Bool) :
    cvInitMeas b (Set.Ici (1 : ℝ)) = if b then 1 else 0 := by
  cases b
  · have hinter : Set.Ici (1 : ℝ) ∩ Set.Ico 0 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro h1 _ hlt
      linarith
    simp [cvInitMeas, Measure.restrict_apply measurableSet_Ici, hinter]
  · have hinter : Set.Ici (1 : ℝ) ∩ Set.Ico 1 2 = Set.Ico 1 2 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    simp [cvInitMeas, Measure.restrict_apply measurableSet_Ici, hinter, Real.volume_Ico]
    norm_num

private lemma cvInitMeas_Iio_one (b : Bool) :
    cvInitMeas b (Set.Iio (1 : ℝ)) = if b then 0 else 1 := by
  cases b
  · have hinter : Set.Iio (1 : ℝ) ∩ Set.Ico 0 1 = Set.Ico 0 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
      exact ⟨fun h => h.2, fun h => ⟨h.2, h⟩⟩
    simp [cvInitMeas, Measure.restrict_apply measurableSet_Iio, hinter, Real.volume_Ico]
  · have hinter : Set.Iio (1 : ℝ) ∩ Set.Ico 1 2 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hlt h1 _
      linarith
    simp [cvInitMeas, Measure.restrict_apply measurableSet_Iio, hinter]

private lemma cvXorContinuousModel_reproduces (x : List Bool) :
    (cvXorContinuousModel x.length).simulateAcceptProb (cvXorFamily.width_pos x.length)
      (cvXorFamily.gates x.length) (inputState (cvXorFamily.width x.length) x) =
      cvXorFamily.acceptProb x := by
  let m := cvXorFamily.width x.length
  have hm2 : 2 ≤ m := le_max_right x.length 2
  have hc : (1 : ℕ) < m := by omega
  have ht : (0 : ℕ) < m := by omega
  have hct : (1 : ℕ) ≠ 0 := by omega
  let x₀ := inputState m x
  change (cvXorContinuousModel x.length).simulateAcceptProb ht [(false, 0, [1])] x₀ = _
  rw [simulateAcceptProb_single_cnot_deterministic ht (cvXorContinuousModel x.length)
    measurable_cvCnotMap rfl measurable_decide_le_one rfl hc ht hct x₀]
  let i0 : Fin m := ⟨0, ht⟩
  let i1 : Fin m := ⟨1, hc⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let p := orderedPair i1 i0 hne.symm
  let S10 := Set.pi Set.univ fun i : Fin m =>
    if i = i0 then Set.Ici (1 : ℝ) else if i = i1 then Set.Iio (1 : ℝ) else Set.univ
  let S01 := Set.pi Set.univ fun i : Fin m =>
    if i = i0 then Set.Iio (1 : ℝ) else if i = i1 then Set.Ici (1 : ℝ) else Set.univ
  have hpred_eq :
      (fun loc : Fin m → ℝ =>
        decide (1 ≤ (⟨Function.update (Function.update loc i1
              (cvCnotMap (loc i1, loc i0, (cvXorContinuousModel x.length).pairZero)).1)
            i0 (cvCnotMap (loc i1, loc i0, (cvXorContinuousModel x.length).pairZero)).2.1,
          Function.update (fun _ => (cvXorContinuousModel x.length).pairZero) p
            (cvCnotMap (loc i1, loc i0, (cvXorContinuousModel x.length).pairZero)).2.2⟩ :
            FactorizedOnticState m ℝ ℝ).localState i0)) ⁻¹' {true} =
      S10 ∪ S01 := by
    ext loc
    simp only [Set.mem_preimage, Set.mem_singleton_iff, cvXorContinuousModel,
      Function.update_self, cvCnotMap, Set.mem_union, Set.mem_pi, Set.mem_univ,
      forall_true_left, S10, S01]
    by_cases h1 : 1 ≤ loc i1
    · simp only [h1, ↓reduceIte, decide_eq_true_eq, le_one_cvFlip_iff]
      constructor
      · intro h0
        right
        intro i
        split_ifs with ha hb
        · subst ha; exact lt_of_not_ge h0
        · subst hb; exact h1
        · trivial
      · rintro (h | h)
        · have h' := h i1
          rw [ite_eq_right_iff.mpr (fun hEq => absurd hEq hne.symm),
            ite_eq_left_iff.mpr (fun hNe => absurd rfl hNe)] at h'
          linarith [Set.mem_Iio.mp h']
        · have h' := h i0
          rw [ite_eq_left_iff.mpr (fun hNe => absurd rfl hNe)] at h'
          linarith [Set.mem_Iio.mp h']
    · simp only [h1, ↓reduceIte, decide_eq_true_eq]
      constructor
      · intro h0
        left
        intro i
        split_ifs with ha hb
        · subst ha; exact h0
        · subst hb; exact lt_of_not_ge h1
        · trivial
      · rintro (h | h)
        · have h' := h i0
          rw [ite_eq_left_iff.mpr (fun hNe => absurd rfl hNe)] at h'
          exact Set.mem_Ici.mp h'
        · have h' := h i1
          rw [ite_eq_right_iff.mpr (fun hEq => absurd hEq hne.symm),
            ite_eq_left_iff.mpr (fun hNe => absurd rfl hNe)] at h'
          exact absurd (Set.mem_Ici.mp h') h1
  let _ : ∀ b, IsProbabilityMeasure (cvInitMeas b) := isProb_cvInitMeas
  have hdisj : Disjoint S10 S01 := by
    refine Set.disjoint_left.mpr fun loc h1 h2 => ?_
    have ha : loc i0 ∈ Set.Ici (1 : ℝ) := by simpa [S10] using h1 i0 (Set.mem_univ i0)
    have hb : loc i0 ∈ Set.Iio (1 : ℝ) := by simpa [S01] using h2 i0 (Set.mem_univ i0)
    linarith [Set.mem_Ici.mp ha, Set.mem_Iio.mp hb]
  have hm01 : MeasurableSet S01 := MeasurableSet.univ_pi fun i => by
    split_ifs
    · exact measurableSet_Iio
    · exact measurableSet_Ici
    · exact MeasurableSet.univ
  refine Eq.trans (congrArg ENNReal.toReal (congrArg
    (Measure.pi fun i => cvInitMeas (x₀ i)) hpred_eq)) ?_
  rw [measure_union hdisj hm01, Measure.pi_pi, Measure.pi_pi]
  have hprod10 : (∏ i : Fin m, cvInitMeas (x₀ i)
      (if i = i0 then Set.Ici 1 else if i = i1 then Set.Iio 1 else Set.univ)) =
      (if x₀ i0 then 1 else 0) * (if x₀ i1 then 0 else 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase (Finset.univ.erase i0) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
    have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1, cvInitMeas (x₀ i)
        (if i = i0 then Set.Ici 1 else if i = i1 then Set.Iio 1 else Set.univ) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [hne0, hne1, measure_univ]
    simp [hne.symm, cvInitMeas_Ici_one, cvInitMeas_Iio_one, hrest]
  have hprod01 : (∏ i : Fin m, cvInitMeas (x₀ i)
      (if i = i0 then Set.Iio 1 else if i = i1 then Set.Ici 1 else Set.univ)) =
      (if x₀ i0 then 0 else 1) * (if x₀ i1 then 1 else 0) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase (Finset.univ.erase i0) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
    have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1, cvInitMeas (x₀ i)
        (if i = i0 then Set.Iio 1 else if i = i1 then Set.Ici 1 else Set.univ) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [hne0, hne1, measure_univ]
    simp [hne.symm, cvInitMeas_Ici_one, cvInitMeas_Iio_one, hrest]
  rw [hprod10, hprod01, cv_cvXorFamily_acceptProb]
  have hx0 : x₀ i0 = x.getD 0 false := rfl
  have hx1 : x₀ i1 = x.getD 1 false := rfl
  rw [hx0, hx1]
  cases x.getD 0 false <;> cases x.getD 1 false <;> simp

private noncomputable def cvBinIdx (n : ℕ) (v : ℝ) : Fin (2 ^ (n + 1)) :=
  if v < 0 then ⟨0, Nat.two_pow_pos (n + 1)⟩
  else if v < 1 then
    ⟨min (2 ^ n - 1) ⌊v * (2 ^ n : ℝ)⌋₊, by
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega⟩
  else if v < 2 then
    ⟨2 ^ n + min (2 ^ n - 1) ⌊(v - 1) * (2 ^ n : ℝ)⌋₊, by
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega⟩
  else ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)⟩

private lemma measurable_cvBinIdx (n : ℕ) : Measurable (cvBinIdx n) := by
  unfold cvBinIdx
  have hid : Measurable (fun v : ℝ => v) := measurable_id
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  refine Measurable.ite measurableSet_Iio ?_ ?_
  · have hm1 : Measurable (fun k : ℕ => (⟨min (2 ^ n - 1) k, by
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        omega⟩ : Fin (2 ^ (n + 1)))) := measurable_from_top
    exact hm1.comp (Measurable.nat_floor (hid.mul_const (2 ^ n : ℝ)))
  · refine Measurable.ite measurableSet_Iio ?_ measurable_const
    have hm2 : Measurable (fun k : ℕ => (⟨2 ^ n + min (2 ^ n - 1) k, by
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        omega⟩ : Fin (2 ^ (n + 1)))) := measurable_from_top
    exact hm2.comp (Measurable.nat_floor ((hid.sub_const (1 : ℝ)).mul_const (2 ^ n : ℝ)))

private noncomputable def cvPairIdx (p : ℝ) : Fin 2 :=
  if 1 ≤ p then 1 else 0

private lemma measurable_cvPairIdx : Measurable cvPairIdx :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

private lemma cvBinIdx_flip (n : ℕ) (v : ℝ) :
    (cvBinIdx n (cvFlip v)).1 =
      if (cvBinIdx n v).1 < 2 ^ n then (cvBinIdx n v).1 + 2 ^ n
      else (cvBinIdx n v).1 - 2 ^ n := by
  unfold cvBinIdx cvFlip
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  by_cases h0 : v < 0
  · norm_num [h0]
  · by_cases h1 : v < 1
    · have hv0 : ¬ (v + 1 < 0) := by linarith
      have hv1 : ¬ (v + 1 < 1) := by linarith
      have hv2 : v + 1 < 2 := by linarith
      simp [h0, h1, hv0, hv1, hv2, show min (2 ^ n - 1) ⌊v * (2 ^ n : ℝ)⌋₊ < 2 ^ n by omega,
        add_comm]
    · by_cases h2 : v < 2
      · have hv0 : ¬ (v - 1 < 0) := by linarith
        have hv1 : v - 1 < 1 := by linarith
        simp only [h0, h1, h2, hv0, hv1, ↓reduceIte]
        have hnot : ¬ (2 ^ n + min (2 ^ n - 1) ⌊(v - 1) * (2 ^ n : ℝ)⌋₊ < 2 ^ n) := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), Nat.add_sub_cancel_left]
      · simp [h0, h1, h2]

private lemma cvPairIdx_flip (p : ℝ) :
    (cvPairIdx (cvFlip p)).1 = 1 - (cvPairIdx p).1 := by
  unfold cvPairIdx
  by_cases hp : 1 ≤ p
  · have hf : ¬ (1 ≤ cvFlip p) := mt (le_one_cvFlip_iff p).mp (not_not.mpr hp)
    simp [hp, hf]
  · have hf : 1 ≤ cvFlip p := (le_one_cvFlip_iff p).mpr hp
    simp [hp, hf]

private lemma cvBinIdx_ge_pow_iff (n : ℕ) (v : ℝ) :
    2 ^ n ≤ (cvBinIdx n v).1 ↔ 1 ≤ v := by
  unfold cvBinIdx
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  by_cases h0 : v < 0
  · simp [h0, show ¬ (1 ≤ v) by linarith]
  · by_cases h1 : v < 1
    · simp only [h0, h1, ↓reduceIte, show ¬ (1 ≤ v) by linarith, iff_false, not_le]
      omega
    · by_cases h2 : v < 2
      · simp [h0, h1, h2, show 1 ≤ v by linarith]
      · simp [h0, h1, h2, show 1 ≤ v by linarith]

private lemma cvBinIdx_lt_pow_iff (n : ℕ) (v : ℝ) :
    (cvBinIdx n v).1 < 2 ^ n ↔ ¬ (1 ≤ v) := by
  rw [← not_le, cvBinIdx_ge_pow_iff]

private lemma volume_cvBinIdx_Ico01 (n : ℕ) (d : Fin (2 ^ (n + 1))) :
    volume.restrict (Set.Ico (0 : ℝ) 1) (cvBinIdx n ⁻¹' {d}) =
      if d.1 < 2 ^ n then ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [Measure.restrict_apply (measurable_cvBinIdx n MeasurableSet.of_discrete)]
  have hpow_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  by_cases hd : d.1 < 2 ^ n
  · simp only [hd, ↓reduceIte]
    have hinter : cvBinIdx n ⁻¹' {d} ∩ Set.Ico 0 1 =
        Set.Ico ((d.1 : ℝ) / (2 ^ n : ℝ)) (((d.1 + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      constructor
      · rintro ⟨hcv, hv0, hv1⟩
        have hlt : ¬ (v < 0) := not_lt.mpr hv0
        have hfl_lt : ⌊v * (2 ^ n : ℝ)⌋₊ < 2 ^ n :=
          Nat.floor_lt (mul_nonneg hv0 hpow_pos.le) |>.mpr (by
            simpa only [one_mul, Nat.cast_pow, Nat.cast_ofNat] using
              mul_lt_mul_of_pos_right hv1 hpow_pos)
        have hdval : ⌊v * (2 ^ n : ℝ)⌋₊ = d.1 := by
          have h1 := congrArg Fin.val hcv
          simp only [cvBinIdx, hlt, hv1, ↓reduceIte] at h1
          omega
        have hbounds := (Nat.floor_eq_iff (mul_nonneg hv0 hpow_pos.le)).mp hdval
        refine ⟨(div_le_iff₀ hpow_pos).mpr hbounds.1, (lt_div_iff₀ hpow_pos).mpr ?_⟩
        push_cast
        exact hbounds.2
      · rintro ⟨hla, hlb⟩
        have hv0 : 0 ≤ v := le_trans (by positivity) hla
        have hv1 : v < 1 := lt_of_lt_of_le hlb ((div_le_one hpow_pos).mpr (by
          exact_mod_cast (Nat.succ_le_of_lt hd)))
        have hlt : ¬ (v < 0) := not_lt.mpr hv0
        have hbounds : (d.1 : ℝ) ≤ v * (2 ^ n : ℝ) ∧ v * (2 ^ n : ℝ) < ((d.1 + 1 : ℕ) : ℝ) :=
          ⟨(div_le_iff₀ hpow_pos).mp hla, (lt_div_iff₀ hpow_pos).mp hlb⟩
        have hfl : ⌊v * (2 ^ n : ℝ)⌋₊ = d.1 :=
          (Nat.floor_eq_iff (mul_nonneg hv0 hpow_pos.le)).mpr (by
            simpa [Nat.cast_add, Nat.cast_one] using hbounds)
        refine ⟨Fin.ext ?_, hv0, hv1⟩
        simp only [cvBinIdx, hlt, hv1, ↓reduceIte, hfl]
        omega
    rw [hinter, Real.volume_Ico]
    have hdiff : ((d.1 + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) - (d.1 : ℝ) / (2 ^ n : ℝ) =
        ((2 ^ n : ℕ) : ℝ)⁻¹ := by
      push_cast
      field_simp
      ring
    rw [hdiff, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.two_pow_pos n)]
    norm_cast
  · simp only [hd, ↓reduceIte]
    have hinter : cvBinIdx n ⁻¹' {d} ∩ Set.Ico 0 1 = ∅ := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hcv hv0 hv1
      have hge : 2 ^ n ≤ (cvBinIdx n v).1 := by rw [hcv]; exact Nat.le_of_not_lt hd
      rw [cvBinIdx_ge_pow_iff] at hge
      linarith
    rw [hinter, measure_empty]

private lemma volume_cvBinIdx_Ico12 (n : ℕ) (d : Fin (2 ^ (n + 1))) :
    volume.restrict (Set.Ico (1 : ℝ) 2) (cvBinIdx n ⁻¹' {d}) =
      if 2 ^ n ≤ d.1 then ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [Measure.restrict_apply (measurable_cvBinIdx n MeasurableSet.of_discrete)]
  have hpow_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  by_cases hd : 2 ^ n ≤ d.1
  · simp only [hd, ↓reduceIte]
    have hd_sub : d.1 - 2 ^ n < 2 ^ n := by
      have h2 := d.2
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
    have hinter : cvBinIdx n ⁻¹' {d} ∩ Set.Ico 1 2 =
        Set.Ico (1 + ((d.1 - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ))
          (1 + (((d.1 - 2 ^ n + 1 : ℕ) : ℝ) / (2 ^ n : ℝ))) := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      constructor
      · rintro ⟨hcv, hv1, hv2⟩
        have hlt0 : ¬ (v < 0) := by linarith
        have hlt1 : ¬ (v < 1) := not_lt.mpr hv1
        have hsub0 : 0 ≤ v - 1 := by linarith
        have hsub1 : v - 1 < 1 := by linarith
        have hfl_lt : ⌊(v - 1) * (2 ^ n : ℝ)⌋₊ < 2 ^ n :=
          Nat.floor_lt (mul_nonneg hsub0 hpow_pos.le) |>.mpr (by
            simpa only [one_mul, Nat.cast_pow, Nat.cast_ofNat] using
              mul_lt_mul_of_pos_right hsub1 hpow_pos)
        have hdval : ⌊(v - 1) * (2 ^ n : ℝ)⌋₊ = d.1 - 2 ^ n := by
          have h1 := congrArg Fin.val hcv
          simp only [cvBinIdx, hlt0, hlt1, hv2, ↓reduceIte] at h1
          omega
        have hbounds := (Nat.floor_eq_iff (mul_nonneg hsub0 hpow_pos.le)).mp hdval
        refine ⟨?_, ?_⟩
        · have : ((d.1 - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ) ≤ v - 1 :=
            (div_le_iff₀ hpow_pos).mpr hbounds.1
          linarith
        · have hlt : v - 1 < ((d.1 - 2 ^ n + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) := by
            refine (lt_div_iff₀ hpow_pos).mpr ?_
            push_cast
            exact hbounds.2
          linarith
      · rintro ⟨hla, hlb⟩
        have hv1 : 1 ≤ v := by
          have : (0 : ℝ) ≤ ((d.1 - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ) := by positivity
          exact le_trans (le_add_of_nonneg_right this) hla
        have hv2 : v < 2 := by
          have : (((d.1 - 2 ^ n + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) ≤ 1 :=
            (div_le_one hpow_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hd_sub)
          exact lt_of_lt_of_le hlb (by linarith)
        have hlt0 : ¬ (v < 0) := by linarith
        have hlt1 : ¬ (v < 1) := not_lt.mpr hv1
        have hsub0 : 0 ≤ v - 1 := by linarith
        have hbounds : ((d.1 - 2 ^ n : ℕ) : ℝ) ≤ (v - 1) * (2 ^ n : ℝ) ∧
            (v - 1) * (2 ^ n : ℝ) < ((d.1 - 2 ^ n + 1 : ℕ) : ℝ) :=
          ⟨(div_le_iff₀ hpow_pos).mp (by linarith), (lt_div_iff₀ hpow_pos).mp (by linarith)⟩
        have hfl : ⌊(v - 1) * (2 ^ n : ℝ)⌋₊ = d.1 - 2 ^ n :=
          (Nat.floor_eq_iff (mul_nonneg hsub0 hpow_pos.le)).mpr (by
            simpa [Nat.cast_add, Nat.cast_one] using hbounds)
        refine ⟨Fin.ext ?_, hv1, hv2⟩
        simp only [cvBinIdx, hlt0, hlt1, hv2, ↓reduceIte, hfl]
        omega
    rw [hinter, Real.volume_Ico]
    have hdiff : (1 + ((d.1 - 2 ^ n + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) -
        (1 + ((d.1 - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ)) = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
      push_cast
      field_simp
      ring
    rw [hdiff, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.two_pow_pos n)]
    norm_cast
  · simp only [hd, ↓reduceIte]
    have hinter : cvBinIdx n ⁻¹' {d} ∩ Set.Ico 1 2 = ∅ := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hcv hv1 _
      have hge : 2 ^ n ≤ (cvBinIdx n v).1 := (cvBinIdx_ge_pow_iff n v).mpr hv1
      rw [hcv] at hge
      exact hd hge
    rw [hinter, measure_empty]

private lemma uniformPush_subsingleton {U D : Type*} [Fintype U] [Fintype D] [DecidableEq D]
    [Subsingleton U] (hU : 0 < Fintype.card U) (u₀ : U) (f : U → D) :
    uniformPush hU f = PMF.pure (f u₀) := by
  ext d
  have hc1 : Fintype.card U = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨u₀, fun u => Subsingleton.elim u u₀⟩
  simp only [uniformPush_apply, hc1, Nat.cast_one, div_one, PMF.pure_apply]
  by_cases h : d = f u₀
  · subst h
    have hfilt : Finset.univ.filter (fun u : U => f u = f u₀) = Finset.univ := by
      ext u; simp [Subsingleton.elim u u₀]
    simp [hfilt, hc1]
  · have hfilt : Finset.univ.filter (fun u : U => f u = d) = ∅ := by
      ext u; simp [Subsingleton.elim u u₀, Ne.symm h]
    simp [hfilt, h]

private lemma cvInitSample_lt (n : ℕ) (b : Bool) (r : List Bool) :
    (if b then 2 ^ n else 0) + ofBits (r.take n) < 2 ^ (n + 1) := by
  have hof : ofBits (r.take n) < 2 ^ (r.take n).length := ofBits_lt_two_pow _
  have hpow : 2 ^ (r.take n).length ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide) (List.length_take_le n r)
  have hlt : ofBits (r.take n) < 2 ^ n := lt_of_lt_of_le hof hpow
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; omega
  · simp only [↓reduceIte]; omega

private lemma computableInPolyTime_cvInitSample :
    ComputableInPolyTime
      (fun p : (ℕ × Bool) × List Bool =>
        (if p.1.2 then 2 ^ p.1.1 else 0) + ofBits (p.2.take p.1.1))
      (encPair (encPair encUnary encBool) encBits) encNat := by
  let encIn := encPair (encPair encUnary encBool) encBits
  have hp1 : ComputableInPolyTime (fun p : (ℕ × Bool) × List Bool => p.1) encIn
      (encPair encUnary encBool) := ComputableInPolyTime.fst _ _
  have hn : ComputableInPolyTime (fun p : (ℕ × Bool) × List Bool => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hp1
  have hb : ComputableInPolyTime (fun p : (ℕ × Bool) × List Bool => p.1.2) encIn encBool :=
    (ComputableInPolyTime.snd _ _).comp hp1
  have hr : ComputableInPolyTime (fun p : (ℕ × Bool) × List Bool => p.2) encIn encBits :=
    ComputableInPolyTime.snd _ _
  have htake : ComputableInPolyTime (fun p : (ℕ × Bool) × List Bool => p.2.take p.1.1)
      encIn encBits :=
    ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.bitsToList.comp hr) hn)
  have hof : ComputableInPolyTime (fun p : (ℕ × Bool) × List Bool => ofBits (p.2.take p.1.1))
      encIn encNat := ComputableInPolyTime.bitsToNat.comp htake
  have hpow : ComputableInPolyTime (fun p : (ℕ × Bool) × List Bool => 2 ^ p.1.1) encIn encNat :=
    ComputableInPolyTime.binary_two_pow.comp hn
  have hhi : ComputableInPolyTime
      (fun p : (ℕ × Bool) × List Bool => if p.1.2 then 2 ^ p.1.1 else 0) encIn encNat :=
    ComputableInPolyTime.ite' hb hpow (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.binary_add' hhi hof

private lemma computableInPolyTime_cvUpdateNot :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        if p.1.2 < 2 ^ p.1.1 then p.1.2 + 2 ^ p.1.1 else p.1.2 - 2 ^ p.1.1)
      (encPair (encPair encUnary encNat) encBits) encNat := by
  let encIn := encPair (encPair encUnary encNat) encBits
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encNat) encBits
  have hn := (ComputableInPolyTime.fst encUnary encNat).comp hp1
  have hv := (ComputableInPolyTime.snd encUnary encNat).comp hp1
  have hpow := ComputableInPolyTime.binary_two_pow.comp hn
  simpa only [decide_eq_true_eq, Function.comp_def] using
    ComputableInPolyTime.ite' (ComputableInPolyTime.binary_lt' hv hpow)
      (ComputableInPolyTime.binary_add' hv hpow) (ComputableInPolyTime.binary_sub' hv hpow)

private lemma computableInPolyTime_cvUpdateCnot :
    ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool =>
        (p.1.2.1,
         if p.1.2.1 < 2 ^ p.1.1 then p.1.2.2.1
         else (if p.1.2.2.1 < 2 ^ p.1.1 then p.1.2.2.1 + 2 ^ p.1.1
           else p.1.2.2.1 - 2 ^ p.1.1),
         if p.1.2.1 < 2 ^ p.1.1 then p.1.2.2.2 else 1 - p.1.2.2.2))
      (encPair (encPair encUnary (encPair encNat (encPair encNat encNat))) encBits)
      (encPair encNat (encPair encNat encNat)) := by
  let encIn := encPair (encPair encUnary (encPair encNat (encPair encNat encNat))) encBits
  have hp1 : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool => p.1) encIn
      (encPair encUnary (encPair encNat (encPair encNat encNat))) :=
    ComputableInPolyTime.fst _ _
  have hn : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool => p.1.1)
      encIn encUnary := (ComputableInPolyTime.fst encUnary _).comp hp1
  have hst : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool => p.1.2)
      encIn (encPair encNat (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd encUnary _).comp hp1
  have hvc : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool => p.1.2.1)
      encIn encNat := (ComputableInPolyTime.fst encNat _).comp hst
  have htp : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool => p.1.2.2)
      encIn (encPair encNat encNat) := (ComputableInPolyTime.snd encNat _).comp hst
  have hvt : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool => p.1.2.2.1)
      encIn encNat := (ComputableInPolyTime.fst encNat encNat).comp htp
  have hvp : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool => p.1.2.2.2)
      encIn encNat := (ComputableInPolyTime.snd encNat encNat).comp htp
  have hpow : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool => 2 ^ p.1.1)
      encIn encNat := ComputableInPolyTime.binary_two_pow.comp hn
  have hltc : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool => decide (p.1.2.1 < 2 ^ p.1.1))
      encIn encBool := ComputableInPolyTime.binary_lt' hvc hpow
  have hltt : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool => decide (p.1.2.2.1 < 2 ^ p.1.1))
      encIn encBool := ComputableInPolyTime.binary_lt' hvt hpow
  have hflip : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool =>
        if p.1.2.2.1 < 2 ^ p.1.1 then p.1.2.2.1 + 2 ^ p.1.1 else p.1.2.2.1 - 2 ^ p.1.1)
      encIn encNat := by
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite' hltt
        (ComputableInPolyTime.binary_add' hvt hpow) (ComputableInPolyTime.binary_sub' hvt hpow)
  have ht' : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool =>
        if p.1.2.1 < 2 ^ p.1.1 then p.1.2.2.1
        else if p.1.2.2.1 < 2 ^ p.1.1 then p.1.2.2.1 + 2 ^ p.1.1
        else p.1.2.2.1 - 2 ^ p.1.1) encIn encNat := by
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite' hltc hvt hflip
  have hp' : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool =>
        if p.1.2.1 < 2 ^ p.1.1 then p.1.2.2.2 else 1 - p.1.2.2.2) encIn encNat := by
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite' hltc hvp
        (ComputableInPolyTime.binary_sub' (ComputableInPolyTime.const 1) hvp)
  exact hvc.prod (ht'.prod hp')

private lemma computableInPolyTime_cvReadout :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => decide (2 ^ p.1.1 ≤ p.1.2))
      (encPair (encPair encUnary encNat) encBits) encBool := by
  let encIn := encPair (encPair encUnary encNat) encBits
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encNat) encBits
  have hn := (ComputableInPolyTime.fst encUnary encNat).comp hp1
  have hv := (ComputableInPolyTime.snd encUnary encNat).comp hp1
  exact ComputableInPolyTime.binary_le' (ComputableInPolyTime.binary_two_pow.comp hn) hv

private lemma measurableSet_cvBinIdx (n : ℕ) (d : Fin (2 ^ (n + 1))) :
    MeasurableSet (cvBinIdx n ⁻¹' {d}) :=
  (measurable_cvBinIdx n) MeasurableSet.of_discrete

private lemma measurableSet_cvPairIdx (d : Fin 2) :
    MeasurableSet (cvPairIdx ⁻¹' {d}) :=
  measurable_cvPairIdx MeasurableSet.of_discrete

private lemma quantizePMF_eq_of_eq {S D : Type*} [MeasurableSpace S] [Fintype D]
    {μ ν : Measure S} [hμ : IsProbabilityMeasure μ] [hν : IsProbabilityMeasure ν]
    (h : μ = ν) (q : S → D) (hq : ∀ d, MeasurableSet (q ⁻¹' {d})) :
    @quantizePMF S D _ _ μ hμ q hq = @quantizePMF S D _ _ ν hν q hq := by
  ext d
  simp [quantizePMF_apply, h]

private lemma cvInitMeas_quantizePMF (n : ℕ) (b : Bool)
    [IsProbabilityMeasure ((cvXorContinuousModel n).initMeas b)]
    (hq : ∀ d, MeasurableSet (cvBinIdx n ⁻¹' {d})) :
    quantizePMF ((cvXorContinuousModel n).initMeas b) (cvBinIdx n) hq =
      uniformPush (Fintype.card_pos (α := Fin n → Bool))
        (fun r => ⟨(if b then 2 ^ n else 0) + ofBits ((List.ofFn r).take n),
          cvInitSample_lt n b _⟩) := by
  ext d
  rw [quantizePMF_apply, uniformPush_apply]
  have htake : ∀ r : Fin n → Bool, (List.ofFn r).take n = List.ofFn r := fun r =>
    List.take_of_length_le (by simp)
  have hcard_u : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [hcard_u]
  have hfilt : ∀ (target : ℕ) (htarget : target < 2 ^ n),
      (Finset.univ.filter fun r : Fin n → Bool => ofBits (List.ofFn r) = target).card = 1 :=
    fun target htarget => by
      have heq' : (Finset.univ.filter fun r : Fin n → Bool =>
          ofBits (List.ofFn r) = target) =
          { (Cslib.BitString.equivFin n).symm ⟨target, htarget⟩ } := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          ofBits_ofFn, Fin.ext_iff, Equiv.eq_symm_apply]
      rw [heq', Finset.card_singleton]
  have hmeas_eq : ((cvXorContinuousModel n).initMeas b) (cvBinIdx n ⁻¹' {d}) =
      cvInitMeas b (cvBinIdx n ⁻¹' {d}) := rfl
  rw [hmeas_eq]
  cases b
  · simp only [cvInitMeas, Bool.false_eq_true, ↓reduceIte, volume_cvBinIdx_Ico01, zero_add, htake]
    by_cases hd : d.1 < 2 ^ n
    · simp only [hd, ↓reduceIte]
      simp_rw [Fin.ext_iff]
      rw [hfilt d.1 hd, Nat.cast_one, one_div]
    · simp only [hd, ↓reduceIte]
      simp_rw [Fin.ext_iff]
      have hf0 : (Finset.univ.filter fun x : Fin n → Bool =>
          ofBits (List.ofFn x) = d.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _ hEq
        have hlt := ofBits_lt_two_pow (List.ofFn r)
        have hle : (List.ofFn r).length ≤ n := by simp
        have hlt' : ofBits (List.ofFn r) < 2 ^ n :=
          lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle)
        omega
      rw [hf0, Finset.card_empty]
      simp
  · simp only [cvInitMeas, ↓reduceIte, volume_cvBinIdx_Ico12, htake]
    by_cases hd : 2 ^ n ≤ d.1
    · simp only [hd, ↓reduceIte]
      have hdsub : d.1 - 2 ^ n < 2 ^ n := by
        have h2 := d.2
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        omega
      simp_rw [Fin.ext_iff]
      have hf1 : (Finset.univ.filter fun x : Fin n → Bool =>
          2 ^ n + ofBits (List.ofFn x) = d.1) =
          Finset.univ.filter fun r : Fin n → Bool => ofBits (List.ofFn r) = d.1 - 2 ^ n := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hf1, hfilt (d.1 - 2 ^ n) hdsub, Nat.cast_one, one_div]
    · simp only [hd, ↓reduceIte]
      simp_rw [Fin.ext_iff]
      have hf0 : (Finset.univ.filter fun x : Fin n → Bool =>
          2 ^ n + ofBits (List.ofFn x) = d.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _ hEq
        omega
      rw [hf0, Finset.card_empty]
      simp

/-- Concrete `DiscretizableMeasurableModel cvXorFamily 0` built from the continuous-variable
Lebesgue model `cvXorContinuousModel` on `(ℝ, ℝ)` by partitioning `[0, 1) ∪ [1, 2)` into
`k₁ n = 2 ^ (n + 1)` dyadic subintervals of width `2 ^ (-n)` (growing with input length `n`). -/
noncomputable def cvXorDiscretizableModel :
    DiscretizableMeasurableModel cvXorFamily 0 where
  Λ₁ _ := ℝ
  Λ₂ _ := ℝ
  model := cvXorContinuousModel
  continuous_reproduces x _ := cvXorContinuousModel_reproduces x
  stateBits₁ n := n + 1
  stateBits₂ _ := 1
  k₁ n := 2 ^ (n + 1)
  k₂ _ := 2
  hk₁ n := Nat.two_pow_pos (n + 1)
  hk₂ _ := by decide
  hk₁_le _ := le_rfl
  hk₂_le _ := by decide
  poly_stateBits₁ := ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 1)
  poly_stateBits₂ := ComputableInPolyTime.const 1
  initBits n := n
  transBits _ := 0
  readoutBits _ := 0
  poly_initBits := ComputableInPolyTime.id'
  poly_transBits := ComputableInPolyTime.const 0
  poly_readoutBits := ComputableInPolyTime.const 0
  q₁ := cvBinIdx
  hq₁ := measurableSet_cvBinIdx
  q₂ _ := cvPairIdx
  hq₂ _ := measurableSet_cvPairIdx
  hq₂_zero _ := by norm_num [cvXorContinuousModel, cvPairIdx]
  initSample n b r := (if b then 2 ^ n else 0) + ofBits (r.take n)
  initSample_lt := cvInitSample_lt
  poly_initSample := computableInPolyTime_cvInitSample
  updateH _ v _ := v
  updateH_lt _ _ _ h := h
  poly_updateH := (ComputableInPolyTime.snd encUnary encNat).comp (ComputableInPolyTime.fst _ _)
  updateNot n v _ := if v < 2 ^ n then v + 2 ^ n else v - 2 ^ n
  updateNot_lt n v _ hv := by
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    split_ifs <;> omega
  poly_updateNot := computableInPolyTime_cvUpdateNot
  updateCnot n st _ :=
    (st.1,
     if st.1 < 2 ^ n then st.2.1
     else (if st.2.1 < 2 ^ n then st.2.1 + 2 ^ n else st.2.1 - 2 ^ n),
     if st.1 < 2 ^ n then st.2.2 else 1 - st.2.2)
  updateCnot_lt n vc vt vp _ hvc hvt hvp := by
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    dsimp only
    refine ⟨hvc, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
  poly_updateCnot := computableInPolyTime_cvUpdateCnot
  updateToffoli _ st _ := st
  updateToffoli_lt _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 := ⟨h1, h2, h3, h4, h5, h6⟩
  poly_updateToffoli := ComputableInPolyTime.sndWithEncoding
    (ComputableInPolyTime.fst _ encBits) ComputableInPolyTime.id'
  readoutSample n v _ := decide (2 ^ n ≤ v)
  poly_readoutSample := computableInPolyTime_cvReadout
  errInit _ := 0
  errGate _ := 0
  errMeas _ := 0
  herrGate _ := le_rfl
  hinit_err n b := by
    dsimp only
    rw [cvInitMeas_quantizePMF n b (measurableSet_cvBinIdx n), tvDist_self]
  hstep_err n i s := by
    dsimp only
    have hi : i.1 = 0 := Nat.lt_one_iff.mp (by simpa [cvXorFamily] using i.2)
    have hgate : (cvXorFamily.gates n)[i] = (false, 0, [1]) := by
      have : i = ⟨0, by simp [cvXorFamily]⟩ := Fin.ext hi
      subst this
      rfl
    have hm2 : 2 ≤ cvXorFamily.width n := le_max_right n 2
    have hc : (1 : ℕ) < cvXorFamily.width n := by omega
    have ht : (0 : ℕ) < cvXorFamily.width n := by omega
    have hct : (1 : ℕ) ≠ 0 := by omega
    rw [hgate]
    let ic : Fin (cvXorFamily.width n) := ⟨1, hc⟩
    let it : Fin (cvXorFamily.width n) := ⟨0, ht⟩
    let p := orderedPair ic it (by simp [ic, it, Fin.ext_iff, hct])
    let _ : IsProbabilityMeasure (((cvXorContinuousModel n).stepKernel (false, 0, [1])).1 s) :=
      ((cvXorContinuousModel n).stepKernel (false, 0, [1])).2.isProbabilityMeasure s
    have hkern : ((cvXorContinuousModel n).stepKernel (false, 0, [1])).1 s =
        Measure.dirac
          (let out := cvCnotMap (s.localState ic, s.localState it, s.pairState p)
           ⟨Function.update (Function.update s.localState ic out.1) it out.2.1,
             Function.update s.pairState p out.2.2⟩) :=
      stepKernel_cnot_deterministic (cvXorContinuousModel n) measurable_cvCnotMap rfl hc ht hct s
    rw [quantizePMF_eq_of_eq hkern, quantizePMF_dirac]
    rw [uniformPush_subsingleton (Fintype.card_pos (α := Fin 0 → Bool)) (fun j => Fin.elim0 j)]
    have hcomm :
        (⟨fun j => cvBinIdx n ((⟨Function.update (Function.update s.localState ic
            (cvCnotMap (s.localState ic, s.localState it, s.pairState p)).1) it
            (cvCnotMap (s.localState ic, s.localState it, s.pairState p)).2.1,
          Function.update s.pairState p
            (cvCnotMap (s.localState ic, s.localState it, s.pairState p)).2.2⟩ :
            FactorizedOnticState (cvXorFamily.width n) ℝ ℝ).localState j),
          fun q => cvPairIdx ((⟨Function.update (Function.update s.localState ic
            (cvCnotMap (s.localState ic, s.localState it, s.pairState p)).1) it
            (cvCnotMap (s.localState ic, s.localState it, s.pairState p)).2.1,
          Function.update s.pairState p
            (cvCnotMap (s.localState ic, s.localState it, s.pairState p)).2.2⟩ :
            FactorizedOnticState (cvXorFamily.width n) ℝ ℝ).pairState q)⟩ :
          FactorizedOnticState (cvXorFamily.width n) (Fin (2 ^ (n + 1))) (Fin 2)) =
        approxFactorizedStepCode (k₁ := 2 ^ (n + 1)) (k₂ := 2) (w := cvXorFamily.width n)
          (fun v _ => v)
          (fun v _ => ⟨if v.1 < 2 ^ n then v.1 + 2 ^ n else v.1 - 2 ^ n, by
            have := v.2
            have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
            split_ifs <;> omega⟩)
          (fun (vc, vt, vp) _ =>
            (vc,
             ⟨if vc.1 < 2 ^ n then vt.1
              else (if vt.1 < 2 ^ n then vt.1 + 2 ^ n else vt.1 - 2 ^ n), by
                have := vt.2
                have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
                split_ifs <;> omega⟩,
             ⟨if vc.1 < 2 ^ n then vp.1 else 1 - vp.1, by
                have := vp.2
                split_ifs <;> omega⟩))
          (fun st _ => st)
          ⟨fun j => cvBinIdx n (s.localState j), fun q => cvPairIdx (s.pairState q)⟩
          ((false, 0, [1]), List.ofFn fun j : Fin 0 => Fin.elim0 j) := by
      rw [approxFactorizedStepCode_cnot _ _ _ _ _ _ hc ht hct]
      dsimp only
      refine FactorizedOnticState.ext ?_ ?_
      · funext j
        simp only [Function.update_apply, ic, it]
        by_cases hj0 : j = ⟨0, ht⟩
        · subst hj0
          simp only [↓reduceIte, cvCnotMap]
          by_cases h1 : 1 ≤ s.localState ⟨1, hc⟩
          · have hvc : ¬ ((cvBinIdx n (s.localState ⟨1, hc⟩)).1 < 2 ^ n) :=
              not_lt.mpr ((cvBinIdx_ge_pow_iff n _).mpr h1)
            simp only [h1, ↓reduceIte]
            exact Fin.ext (Eq.trans (cvBinIdx_flip n _)
              (ite_eq_right_iff.mpr (fun h => absurd h hvc)).symm)
          · have hvc : (cvBinIdx n (s.localState ⟨1, hc⟩)).1 < 2 ^ n :=
              (cvBinIdx_lt_pow_iff n _).mpr h1
            simp [h1, hvc]
        · by_cases hj1 : j = ⟨1, hc⟩
          · subst hj1
            simp [hj0, cvCnotMap]
          · simp [hj0, hj1]
      · funext q
        simp only [Function.update_apply, ic, it, p]
        by_cases hqp : q = orderedPair ⟨1, hc⟩ ⟨0, ht⟩ (by simp [Fin.ext_iff, hct])
        · subst hqp
          simp only [↓reduceIte, cvCnotMap, cvBinIdx_lt_pow_iff]
          by_cases h1 : 1 ≤ s.localState ⟨1, hc⟩
          · simp only [h1, ↓reduceIte, not_true_eq_false]
            exact Fin.ext (cvPairIdx_flip _)
          · simp [h1]
        · simp [hqp]
    rw [hcomm, tvDist_self]
  hmeas_err n v := by
    dsimp only
    have hread : ((cvXorContinuousModel n).readout v {true}).toReal =
        if 1 ≤ v then 1 else 0 := by
      change (Kernel.deterministic (fun v : ℝ => decide (1 ≤ v)) measurable_decide_le_one v
        {true}).toReal = _
      rw [Kernel.deterministic_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      by_cases hv : 1 ≤ v <;> simp [hv]
    rw [uniformPush_subsingleton (Fintype.card_pos (α := Fin 0 → Bool)) (fun j => Fin.elim0 j),
      PMF.pure_apply, hread]
    have hidx : 2 ^ n ≤ (cvBinIdx n v).1 ↔ 1 ≤ v := cvBinIdx_ge_pow_iff n v
    by_cases hv : 1 ≤ v
    · simp [hv, hidx.mpr hv]
    · simp [hv, mt hidx.mp hv]
  gap := 12
  hgap := by decide
  herror_budget _ _ := by norm_num

/-- **Joint Non-Vacuity Witness** for continuous-variable discretization (`main.tex:414-420`):
`cvXorFamily` decides `A_xor = {x | (x.getD 0 false ^^ x.getD 1 false) = true}` in `BQP`,
`cvXorContinuousModel n` is a continuous-variable ontological model on uncountable `(ℝ, ℝ)` with
Lebesgue initial measures `volume.restrict (Ico 0 1)` / `volume.restrict (Ico 1 2)`,
`cvXorDiscretizableModel` discretizes it onto growing `n`-dependent dyadic grids of size
`k₁ n = 2 ^ (n + 1)`, and `mem_BPP_of_discretizable_measurableFactorizedModel` certifies
`A_xor ∈ BPP (Function.Embedding.refl (List Bool))`. -/
theorem cvDiscretization_nonvacuity :
    let enc : List Bool ↪ List Bool := Function.Embedding.refl (List Bool)
    let A_xor : Set (List Bool) := {x | (x.getD 0 false ^^ x.getD 1 false) = true}
    cvXorDiscretizableModel.k₁ 0 = 2 ∧
      cvXorDiscretizableModel.k₁ 1 = 4 ∧
      cvXorDiscretizableModel.k₁ 2 = 8 ∧
      A_xor ∈ BQP enc ∧
      A_xor ∈ BPP enc := by
  intro enc A_xor
  have hdec : ∀ a : List Bool, (a ∈ A_xor → 2 / 3 ≤ cvXorFamily.acceptProb (enc a)) ∧
      (a ∉ A_xor → cvXorFamily.acceptProb (enc a) ≤ 1 / 3) := fun a => by
    have hprob := cv_cvXorFamily_acceptProb a
    change (a ∈ A_xor → 2 / 3 ≤ cvXorFamily.acceptProb a) ∧
      (a ∉ A_xor → cvXorFamily.acceptProb a ≤ 1 / 3)
    rw [hprob]
    constructor
    · intro ha
      have htr : (a.getD 0 false ^^ a.getD 1 false) = true := ha
      simp only [htr, ↓reduceIte]
      norm_num
    · intro ha
      have hfl : ¬ (a.getD 0 false ^^ a.getD 1 false) = true := ha
      rw [ite_eq_right hfl]
      norm_num
  refine ⟨rfl, rfl, rfl, ⟨cvXorFamily, hdec⟩,
    mem_BPP_of_discretizable_measurableFactorizedModel enc A_xor cvXorFamily 0 hdec
      cvXorDiscretizableModel⟩

end Papers.arxiv_2112_00024
