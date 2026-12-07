module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amie Albrecht, Phil Howlett, Peter Pudney
   (compiled TeX header order: Phil Howlett, Peter Pudney, Amie Albrecht), "Optimal driving
   strategies for a fleet of trains on level track with prescribed intermediate signal times and
   safe separation", arXiv:2104.00135v4, https://arxiv.org/abs/2104.00135.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00135.MultiSectionStrategy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Multi-Section Tractive Cost Differentiation, Optimality Cancellation, and Class 385 Witness

This module establishes the differentiation and first-order optimality cancellation formulas for
the $n$-section realistic tractive energy cost `multiSectionCost` from `arXiv:2104.00135v4` under
standard Lean axioms: the uneliminated derivative in terms of `(V', U', u')`, the speed-eliminated
derivative incorporating local section time constraints, the main cancellation theorem under optimal
switching speeds `switchingSpeed` and optimal braking speed `brakingSpeed` yielding
$-\sum_j \psi(V_j) (g'_{j+1} - g'_j)$ without distinct-speed restrictions, the coordinate partial
derivatives at interior, initial, and terminal signals, and explicit static and differentiable
implicit-curve intended-domain witnesses on `class385Train`.

## Main declarations

* `Papers.arxiv_2104_00135.hasDerivAt_multiSectionCost_raw`
* `Papers.arxiv_2104_00135.hasDerivAt_multiSectionCost_eliminated`
* `Papers.arxiv_2104_00135.hasDerivAt_multiSectionCost_of_switchingSpeed`
* `Papers.arxiv_2104_00135.hasDerivAt_multiSectionCost_coord_interior`
* `Papers.arxiv_2104_00135.hasDerivAt_multiSectionCost_coord_zero`
* `Papers.arxiv_2104_00135.hasDerivAt_multiSectionCost_coord_last`
* `Papers.arxiv_2104_00135.class385TwoSectionTrack`, `class385TwoSectionTrack_signalPos`,
  `class385TwoSectionTrack_twenty_thirty_pos`
* `Papers.arxiv_2104_00135.class385Train_multiSection_witness`
* `Papers.arxiv_2104_00135.exists_class385Train_twoSection_implicit_curve`
* `Papers.arxiv_2104_00135.class385Train_multiSection_curve_witness`

## Source correspondence

* `arXiv:2104.00135v4` (`tsft_arxiv_20220616.tex`), §7 (lines 531–556):
  * Eq. (34): `hasDerivAt_multiSectionCost_raw`.
  * Eq. (35): `hasDerivAt_multiSectionCost_eliminated`.
  * Optimality cancellation via Eqs. (9) and (12) and Kronecker-delta partial
    derivatives: `hasDerivAt_multiSectionCost_of_switchingSpeed`,
    `hasDerivAt_multiSectionCost_coord_interior`, `hasDerivAt_multiSectionCost_coord_zero`,
    `hasDerivAt_multiSectionCost_coord_last`.
  * Concrete Class 385 static and local differentiable implicit-curve non-vacuity checks:
    `class385TwoSectionTrack`, `class385TwoSectionTrack_twenty_thirty_pos`,
    `class385Train_multiSection_witness`, `exists_class385Train_twoSection_implicit_curve`,
    `class385Train_multiSection_curve_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_00135

open MeasureTheory Set

/-! ### Multi-Section Cost Differentiation and Optimality Cancellation -/

section CostGradientTheorem

private lemma accelDistIntegrand_eq (M : TrainPerformance) (v : ℝ) :
    accelDistIntegrand M v = v / (M.tractionBound v - M.resistance v) := by rfl
private lemma accelCostIntegrand_eq (M : TrainPerformance) (v : ℝ) :
    accelCostIntegrand M v = v * M.tractionBound v / (M.tractionBound v - M.resistance v) := by rfl
private lemma coastDistIntegrand_eq (R : TrainResistance) (v : ℝ) :
    coastDistIntegrand R v = v / R.resistance v := by rfl
private lemma brakeDistIntegrand_eq (M : TrainPerformance) (v : ℝ) :
    brakeDistIntegrand M v = v / (M.brakingBound v + M.resistance v) := by rfl

private lemma hasDerivAt_integral_endpoints' {f a b : ℝ → ℝ} {a' b' s₀ : ℝ}
    {sa sb : Set ℝ} (hsa : IsOpen sa) (ha_mem : a s₀ ∈ sa) (hsb : IsOpen sb) (hb_mem : b s₀ ∈ sb)
    (hcont_a : ContinuousOn f sa) (hcont_b : ContinuousOn f sb)
    (hint : IntervalIntegrable f MeasureTheory.volume (a s₀) (b s₀))
    (ha : HasDerivAt a a' s₀) (hb : HasDerivAt b b' s₀) :
    HasDerivAt (fun s ↦ ∫ v in a s..b s, f v) (f (b s₀) * b' - f (a s₀) * a') s₀ := by
  have hfd := intervalIntegral.integral_hasFDerivAt hint
    (hcont_a.stronglyMeasurableAtFilter hsa (a s₀) ha_mem)
    (hcont_b.stronglyMeasurableAtFilter hsb (b s₀) hb_mem)
    (hcont_a.continuousAt (hsa.mem_nhds ha_mem)) (hcont_b.continuousAt (hsb.mem_nhds hb_mem))
  refine (hfd.comp_hasDerivAt s₀ (ha.prodMk hb)).congr_deriv ?_
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]; ring

private lemma hasDerivAt_integral_upper' {f b : ℝ → ℝ} {a b' s₀ : ℝ} {sb : Set ℝ}
    (hsb : IsOpen sb) (hb_mem : b s₀ ∈ sb) (hcont_b : ContinuousOn f sb)
    (hint : IntervalIntegrable f MeasureTheory.volume a (b s₀)) (hb : HasDerivAt b b' s₀) :
    HasDerivAt (fun s ↦ ∫ v in a..b s, f v) (f (b s₀) * b') s₀ :=
  (intervalIntegral.integral_hasDerivAt_right hint
    (hcont_b.stronglyMeasurableAtFilter hsb (b s₀) hb_mem)
    (hcont_b.continuousAt (hsb.mem_nhds hb_mem))).comp s₀ hb

private lemma sum_weighted_hold_zero_to_last {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) :
    (∑ j : Fin n, f j) = f ⟨0, by omega⟩ +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1), f j) +
      f ⟨n - 1, by omega⟩ := by
  have hsplit : (Finset.univ : Finset (Fin n)) = insert ⟨0, by omega⟩ (insert ⟨n - 1, by omega⟩
      (Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1))) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      Fin.ext_iff, true_iff]; omega
  have h0_not : (⟨0, by omega⟩ : Fin n) ∉ insert ⟨n - 1, by omega⟩
      (Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1)) := by
    simp [Finset.mem_insert, Finset.mem_filter, Fin.ext_iff]; omega
  conv_lhs => rw [hsplit]
  rw [Finset.sum_insert h0_not, Finset.sum_insert (by simp [Finset.mem_filter])]; ring

private lemma sum_interior_split {n : ℕ} (hn : 2 ≤ n) (g : Fin (n - 1) → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1),
        g ⟨j.val - 1, by omega⟩) = (∑ k : Fin (n - 1), g k) - g ⟨n - 2, by omega⟩ := by
  have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1),
        g ⟨j.val - 1, by omega⟩) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < n - 2), g k := by
    refine Finset.sum_nbij (fun j ↦ ⟨j.val - 1, by omega⟩)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) ?_ (fun _ _ ↦ rfl)
    · simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
      have := hj₁.2.1; have := hj₂.2.1; have hv := congrArg Fin.val h; dsimp only at hv; ext; omega
    · intro k hk; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.val + 1, by omega⟩,
        by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        by ext; simp⟩
  have huniv : (Finset.univ : Finset (Fin (n - 1))) =
      insert ⟨n - 2, by omega⟩ (Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < n - 2)) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      Fin.ext_iff, true_iff]; omega
  have hsum : (∑ k : Fin (n - 1), g k) = g ⟨n - 2, by omega⟩ +
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < n - 2), g k := by
    conv_lhs => rw [huniv]; exact Finset.sum_insert (by simp [Finset.mem_filter])
  rw [h1]; linarith

private lemma sum_interior_curr {n : ℕ} (hn : 2 ≤ n) (g : Fin (n - 1) → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1),
        if h : j.val < n - 1 then g ⟨j.val, h⟩ else 0) =
      (∑ k : Fin (n - 1), g k) - g ⟨0, by omega⟩ := by
  have hsub : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1),
        if h : j.val < n - 1 then g ⟨j.val, h⟩ else 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ 0 < k.val), g k := by
    refine Finset.sum_nbij' (fun j ↦ ⟨j.val % (n - 1), Nat.mod_lt j.val (Nat.sub_pos_of_lt hn)⟩)
      (fun k ↦ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                     rw [Nat.mod_eq_of_lt hj.2]; exact hj.1)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                     exact ⟨hk, k.isLt⟩)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                     ext; exact Nat.mod_eq_of_lt hj.2)
      (fun k _ ↦ by ext; exact Nat.mod_eq_of_lt k.isLt) fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [hj.2, ↓reduceDIte]; congr 1; ext; exact (Nat.mod_eq_of_lt hj.2).symm
  have huniv : (Finset.univ : Finset (Fin (n - 1))) =
      insert ⟨0, by omega⟩ (Finset.univ.filter (fun k : Fin (n - 1) ↦ 0 < k.val)) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      Fin.ext_iff, true_iff]; have := k.isLt; omega
  have hsum : (∑ k : Fin (n - 1), g k) = g ⟨0, by omega⟩ +
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ 0 < k.val), g k := by
    conv_lhs => rw [huniv]; exact Finset.sum_insert (by simp [Finset.mem_filter])
  rw [hsub]; linarith

private lemma sum_interior_succ_prev {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Fin (n - 1) → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1),
        F j ⟨j.val - 1, by omega⟩) =
      (∑ k : Fin (n - 1), F ⟨k.val + 1, by omega⟩ k) - F ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ := by
  have hsub : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1),
      F j ⟨j.val - 1, by omega⟩ = F ⟨(j.val - 1) + 1, by omega⟩ ⟨j.val - 1, by omega⟩ :=
    fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact congrArg (fun x ↦ F x ⟨j.val - 1, by omega⟩) (by ext; simp; omega)
  rw [Finset.sum_congr rfl hsub]
  have h := sum_interior_split hn (fun k : Fin (n - 1) ↦ F ⟨k.val + 1, by omega⟩ k)
  have hlast : (⟨(n - 2) + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; simp; omega
  simpa [hlast] using h

private lemma sum_telescoping_fin {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) :
    f ⟨0, by omega⟩ + (∑ k : Fin (n - 1), f ⟨k.val + 1, by omega⟩) -
      (∑ k : Fin (n - 1), f ⟨k.val, by omega⟩) - f ⟨n - 1, by omega⟩ = 0 := by
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (by omega)
  have h1 := Fin.sum_univ_succ (fun i ↦ f (e i))
  have h2 := Fin.sum_univ_castSucc (fun i ↦ f (e i))
  rw [Equiv.sum_comp e] at h1 h2
  have hs1 : ∑ i : Fin (n - 1), f (e i.succ) = ∑ k : Fin (n - 1), f ⟨k.val + 1, by omega⟩ :=
    Finset.sum_congr rfl fun k _ ↦ congrArg f (Fin.ext rfl)
  have hs2 : ∑ i : Fin (n - 1), f (e i.castSucc) = ∑ k : Fin (n - 1), f ⟨k.val, by omega⟩ :=
    Finset.sum_congr rfl fun k _ ↦ congrArg f (Fin.ext rfl)
  rw [show e 0 = ⟨0, by omega⟩ from Fin.ext rfl, hs1] at h1
  rw [show e (Fin.last (n - 1)) = ⟨n - 1, by omega⟩ from Fin.ext rfl, hs2] at h2; linarith

private lemma accelCostIntegrand_sub_resistance_mul (M : TrainPerformance) {v : ℝ}
    (hv_pos : 0 < v) (hv_sup : v < M.vSup) (v' : ℝ) :
    accelCostIntegrand M v * v' - M.resistance v * accelDistIntegrand M v * v' = v * v' := by
  have := (M.tractionBound_sub_resistance_pos hv_pos.le hv_sup).ne'
  simp only [accelCostIntegrand_eq, accelDistIntegrand_eq]; field_simp

private lemma transitionCostIntegrand_sub_resistance_mul (M : TrainPerformance) (mode : Bool)
    {v : ℝ} (hv_pos : 0 < v) (hv_sup : v < M.vSup) (v' : ℝ) :
    transitionCostIntegrand M mode v * v' -
      M.resistance v * transitionDistIntegrand M mode v * v' = v * v' := by
  have := transitionAccel_sub_resistance_ne_zero M mode hv_pos hv_sup
  simp only [transitionCostIntegrand_def, transitionDistIntegrand_def]; field_simp

private lemma resistance_mul_transitionDistIntegrand_sub (M : TrainPerformance) (mode : Bool)
    {v : ℝ} (hv_pos : 0 < v) (hv_sup : v < M.vSup) (v' : ℝ) :
    M.resistance v * transitionDistIntegrand M mode v * v' -
      transitionCostIntegrand M mode v * v' = -(v * v') := by
  have := transitionAccel_sub_resistance_ne_zero M mode hv_pos hv_sup
  simp only [transitionCostIntegrand_def, transitionDistIntegrand_def]; field_simp; ring

private lemma resistance_mul_coastDistIntegrand (M : TrainPerformance) {v : ℝ}
    (hv_pos : 0 < v) (v' : ℝ) :
    M.resistance v * coastDistIntegrand M.toTrainResistance v * v' = v * v' := by
  have := (M.resistance_pos hv_pos).ne'; simp only [coastDistIntegrand_eq]; field_simp

private lemma resistance_mul_coast_sub_brake (M : TrainPerformance) {v u : ℝ} (hu_pos : 0 < u) :
    M.resistance v * (coastDistIntegrand M.toTrainResistance u - brakeDistIntegrand M u) =
      M.resistance v * u * M.brakingBound u /
        (M.resistance u * (M.brakingBound u + M.resistance u)) := by
  have := (M.resistance_pos hu_pos).ne'; have := (M.brakingBound_add_resistance_pos hu_pos.le).ne'
  simp only [coastDistIntegrand_eq, brakeDistIntegrand_eq]; field_simp; ring

private lemma resistance_sub_mul_transitionDistIntegrand (M : TrainPerformance) (mode : Bool)
    (v w : ℝ) {u : ℝ} (hu_pos : 0 < u) (hu_sup : u < M.vSup) (u' : ℝ) :
    M.resistance w * transitionDistIntegrand M mode u * u' -
      M.resistance v * transitionDistIntegrand M mode u * u' =
      ((M.resistance w - M.resistance v) * u /
        (transitionAccel M mode u - M.resistance u)) * u' := by
  have := transitionAccel_sub_resistance_ne_zero M mode hu_pos hu_sup
  simp only [transitionDistIntegrand_def]; field_simp

/-- Uneliminated tractive cost derivative formula: for differentiable speed parameterizations
`V`, `U`, `uLast` in `(0, V_{\sup})`, the derivative of `multiSectionCost` splits into the
switching-speed variation sums in `U'` and `uLast'` plus the speedhold sensitivity sum in `V'`. -/
theorem hasDerivAt_multiSectionCost_raw {n : ℕ} (hn : 2 ≤ n) (P : TrackPartition n)
    (M : TrainPerformance) (modes : Fin (n - 1) → Bool)
    (V : ℝ → Fin n → ℝ) (U : ℝ → Fin (n - 1) → ℝ) (uLast : ℝ → ℝ)
    (V' : Fin n → ℝ) (U' : Fin (n - 1) → ℝ) {u' s₀ : ℝ}
    (hV : ∀ j : Fin n, HasDerivAt (fun s ↦ V s j) (V' j) s₀)
    (hU : ∀ k : Fin (n - 1), HasDerivAt (fun s ↦ U s k) (U' k) s₀)
    (hu : HasDerivAt uLast u' s₀)
    (hV_pos : ∀ j : Fin n, 0 < V s₀ j) (hV_sup : ∀ j : Fin n, V s₀ j < M.vSup)
    (hU_pos : ∀ k : Fin (n - 1), 0 < U s₀ k) (hU_sup : ∀ k : Fin (n - 1), U s₀ k < M.vSup)
    (hu_pos : 0 < uLast s₀) :
    HasDerivAt (fun s ↦ multiSectionCost P M modes (V s) (U s) (uLast s))
      ((∑ k : Fin (n - 1),
          ((M.resistance (V s₀ ⟨k.val + 1, by omega⟩) - M.resistance (V s₀ ⟨k.val, by omega⟩)) *
            U s₀ k /
            (transitionAccel M (modes k) (U s₀ k) - M.resistance (U s₀ k))) * U' k) +
        (M.resistance (V s₀ ⟨n - 1, by omega⟩) * uLast s₀ * M.brakingBound (uLast s₀) /
          (M.resistance (uLast s₀) * (M.brakingBound (uLast s₀) + M.resistance (uLast s₀)))) *
          u' +
        ∑ j : Fin n,
          deriv M.resistance (V s₀ j) *
            multiSectionHold P M modes (V s₀) (U s₀) (uLast s₀) j * V' j) s₀ := by
  let j0 : Fin n := ⟨0, by omega⟩; let jl : Fin n := ⟨n - 1, by omega⟩
  have hcost_eq : (fun s ↦ multiSectionCost P M modes (V s) (U s) (uLast s)) =
      fun s ↦ (∫ v in (0 : ℝ)..V s j0, accelCostIntegrand M v) +
        (∑ j : Fin n, M.resistance (V s j) * multiSectionHold P M modes (V s) (U s) (uLast s) j) +
        (∑ k : Fin (n - 1), ∫ v in V s ⟨k.val, by omega⟩..V s ⟨k.val + 1, by omega⟩,
          transitionCostIntegrand M (modes k) v) :=
    funext fun s ↦ multiSectionCost_eq (by omega) P M modes (V s) (U s) (uLast s)
  rw [hcost_eq]
  have hA0 := hasDerivAt_integral_upper' isOpen_Ioo ⟨hV_pos j0, hV_sup j0⟩
    ((continuousOn_accelCostIntegrand M).mono Set.Ioo_subset_Ico_self)
    (intervalIntegrable_accelCostIntegrand M le_rfl (hV_pos j0).le M.vSup_pos (hV_sup j0)) (hV j0)
  set ξ := fun j : Fin n ↦ multiSectionHold P M modes (V s₀) (U s₀) (uLast s₀) j
  let termHold : Fin n → ℝ := fun j ↦
    if j.val = 0 then deriv M.resistance (V s₀ j0) * V' j0 * ξ j0 + M.resistance (V s₀ j0) *
      (-(accelDistIntegrand M (V s₀ j0) * V' j0) -
        (transitionDistIntegrand M (modes ⟨0, by omega⟩) (U s₀ ⟨0, by omega⟩) * U' ⟨0, by omega⟩ -
          transitionDistIntegrand M (modes ⟨0, by omega⟩) (V s₀ j0) * V' j0))
    else if hjl : j.val = n - 1 then deriv M.resistance (V s₀ jl) * V' jl * ξ jl +
      M.resistance (V s₀ jl) *
        (-(transitionDistIntegrand M (modes ⟨n - 2, by omega⟩) (V s₀ jl) * V' jl -
            transitionDistIntegrand M (modes ⟨n - 2, by omega⟩) (U s₀ ⟨n - 2, by omega⟩) *
              U' ⟨n - 2, by omega⟩) -
          (coastDistIntegrand M.toTrainResistance (V s₀ jl) * V' jl -
            coastDistIntegrand M.toTrainResistance (uLast s₀) * u') -
          (brakeDistIntegrand M (uLast s₀) * u'))
    else deriv M.resistance (V s₀ j) * V' j * ξ j + M.resistance (V s₀ j) *
      (-(transitionDistIntegrand M (modes ⟨j.val - 1, by omega⟩) (V s₀ j) * V' j -
          transitionDistIntegrand M (modes ⟨j.val - 1, by omega⟩)
            (U s₀ ⟨j.val - 1, by omega⟩) * U' ⟨j.val - 1, by omega⟩) -
        (transitionDistIntegrand M (modes ⟨j.val, by omega⟩) (U s₀ ⟨j.val, by omega⟩) *
            U' ⟨j.val, by omega⟩ -
          transitionDistIntegrand M (modes ⟨j.val, by omega⟩) (V s₀ j) * V' j))
  have hhold_deriv : ∀ j : Fin n, HasDerivAt (fun s ↦ M.resistance (V s j) *
      multiSectionHold P M modes (V s) (U s) (uLast s) j) (termHold j) s₀ := fun j ↦ by
    have hr := (M.differentiableOn_resistance (V s₀ j) (hV_pos j).le).hasDerivAt.comp s₀ (hV j)
    by_cases hj0 : j.val = 0
    · have hj_eq : j = j0 := Fin.ext hj0; subst hj_eq
      refine (hr.fun_mul (hasDerivAt_multiSectionHold_zero hn P M modes V U uLast (hV j0)
        (hU ⟨0, by omega⟩) (hV_pos j0) (hV_sup j0) (hU_pos ⟨0, by omega⟩)
        (hU_sup ⟨0, by omega⟩))).congr_deriv ?_
      change deriv M.resistance (V s₀ j0) * V' j0 * ξ j0 + M.resistance (V s₀ j0) * _ = termHold j0
      simp [termHold, j0]
    · by_cases hjl : j.val = n - 1
      · have hj_eq : j = jl := Fin.ext hjl; subst hj_eq
        refine (hr.fun_mul (hasDerivAt_multiSectionHold_last hn P M modes V U uLast (hV jl)
          (hU ⟨n - 2, by omega⟩) hu (hV_pos jl) (hV_sup jl) (hU_pos ⟨n - 2, by omega⟩)
          (hU_sup ⟨n - 2, by omega⟩) hu_pos)).congr_deriv ?_
        change deriv M.resistance (V s₀ jl) * V' jl * ξ jl + M.resistance (V s₀ jl) * _ =
          termHold jl
        simp [termHold, hj0, jl]
      · refine (hr.fun_mul (hasDerivAt_multiSectionHold_interior P M modes V U uLast
          (Nat.pos_of_ne_zero hj0) (Nat.lt_of_le_of_ne (Nat.le_pred_of_lt j.isLt) hjl) (hV j)
          (hU ⟨j.val - 1, by omega⟩) (hU ⟨j.val, by omega⟩) (hV_pos j) (hV_sup j)
          (hU_pos ⟨j.val - 1, by omega⟩) (hU_sup ⟨j.val - 1, by omega⟩) (hU_pos ⟨j.val, by omega⟩)
          (hU_sup ⟨j.val, by omega⟩))).congr_deriv ?_
        change deriv M.resistance (V s₀ j) * V' j * ξ j + M.resistance (V s₀ j) * _ = termHold j
        simp [termHold, hj0, hjl]
  have htrans_deriv : ∀ k : Fin (n - 1),
      HasDerivAt (fun s ↦ ∫ v in V s ⟨k.val, by omega⟩..V s ⟨k.val + 1, by omega⟩,
        transitionCostIntegrand M (modes k) v)
        (transitionCostIntegrand M (modes k) (V s₀ ⟨k.val + 1, by omega⟩) *
            V' ⟨k.val + 1, by omega⟩ -
          transitionCostIntegrand M (modes k) (V s₀ ⟨k.val, by omega⟩) *
            V' ⟨k.val, by omega⟩) s₀ := fun k ↦
    hasDerivAt_integral_endpoints'
      isOpen_Ioo ⟨hV_pos ⟨k.val, by omega⟩, hV_sup ⟨k.val, by omega⟩⟩
      isOpen_Ioo ⟨hV_pos ⟨k.val + 1, by omega⟩, hV_sup ⟨k.val + 1, by omega⟩⟩
      (continuousOn_transitionCostIntegrand M (modes k))
      (continuousOn_transitionCostIntegrand M (modes k))
      (intervalIntegrable_transitionCostIntegrand M (modes k) (hV_pos ⟨k.val, by omega⟩)
        (hV_pos ⟨k.val + 1, by omega⟩) (hV_sup ⟨k.val, by omega⟩) (hV_sup ⟨k.val + 1, by omega⟩))
      (hV ⟨k.val, by omega⟩) (hV ⟨k.val + 1, by omega⟩)
  refine ((hA0.fun_add (HasDerivAt.fun_sum fun j _ ↦ hhold_deriv j)).fun_add
    (HasDerivAt.fun_sum fun k _ ↦ htrans_deriv k)).congr_deriv ?_
  rw [sum_weighted_hold_zero_to_last hn termHold]
  have hne0 : (n - 1 : ℕ) ≠ 0 := by omega
  have hterm0 : termHold j0 = deriv M.resistance (V s₀ j0) * ξ j0 * V' j0 -
      M.resistance (V s₀ j0) * accelDistIntegrand M (V s₀ j0) * V' j0 +
      M.resistance (V s₀ j0) * transitionDistIntegrand M (modes ⟨0, by omega⟩) (V s₀ j0) * V' j0 -
      M.resistance (V s₀ j0) *
        transitionDistIntegrand M (modes ⟨0, by omega⟩) (U s₀ ⟨0, by omega⟩) *
        U' ⟨0, by omega⟩ := by simp [termHold, j0]; ring
  have hterml : termHold jl = deriv M.resistance (V s₀ jl) * ξ jl * V' jl -
      M.resistance (V s₀ jl) *
        transitionDistIntegrand M (modes ⟨n - 2, by omega⟩) (V s₀ jl) * V' jl +
      M.resistance (V s₀ jl) *
        transitionDistIntegrand M (modes ⟨n - 2, by omega⟩) (U s₀ ⟨n - 2, by omega⟩) *
          U' ⟨n - 2, by omega⟩ -
      M.resistance (V s₀ jl) * coastDistIntegrand M.toTrainResistance (V s₀ jl) * V' jl +
      M.resistance (V s₀ jl) *
        (coastDistIntegrand M.toTrainResistance (uLast s₀) - brakeDistIntegrand M (uLast s₀)) *
        u' := by simp [termHold, hne0, jl]; ring
  have htermi : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1),
      termHold j = (deriv M.resistance (V s₀ j) * ξ j * V' j +
        ((if h : j.val < n - 1 then
            M.resistance (V s₀ j) * transitionDistIntegrand M (modes ⟨j.val, h⟩) (V s₀ j) * V' j
          else 0) -
          M.resistance (V s₀ j) *
            transitionDistIntegrand M (modes ⟨j.val - 1, by omega⟩) (V s₀ j) * V' j)) +
      (M.resistance (V s₀ j) * transitionDistIntegrand M (modes ⟨j.val - 1, by omega⟩)
          (U s₀ ⟨j.val - 1, by omega⟩) * U' ⟨j.val - 1, by omega⟩ -
        (if h : j.val < n - 1 then M.resistance (V s₀ j) *
          transitionDistIntegrand M (modes ⟨j.val, h⟩) (U s₀ ⟨j.val, h⟩) * U' ⟨j.val, h⟩
        else 0)) := by
    intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [termHold, hj.1.ne', hj.2.ne, hj.2]; ring
  dsimp only [j0, jl] at hterm0 hterml
  rw [hterm0, hterml, Finset.sum_congr rfl htermi]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hU_prev := sum_interior_succ_prev hn (fun j k ↦
    M.resistance (V s₀ j) * transitionDistIntegrand M (modes k) (U s₀ k) * U' k)
  have hU_curr := sum_interior_curr hn (fun k ↦
    M.resistance (V s₀ ⟨k.val, by omega⟩) * transitionDistIntegrand M (modes k) (U s₀ k) * U' k)
  have hV_prev := sum_interior_succ_prev hn (fun j k ↦
    M.resistance (V s₀ j) * transitionDistIntegrand M (modes k) (V s₀ j) * V' j)
  have hV_curr := sum_interior_curr hn (fun k ↦ M.resistance (V s₀ ⟨k.val, by omega⟩) *
    transitionDistIntegrand M (modes k) (V s₀ ⟨k.val, by omega⟩) * V' ⟨k.val, by omega⟩)
  have hsum_V := sum_weighted_hold_zero_to_last hn
    (fun j ↦ deriv M.resistance (V s₀ j) * ξ j * V' j)
  have hcomb1 : (∑ k : Fin (n - 1), transitionCostIntegrand M (modes k)
        (V s₀ ⟨k.val + 1, by omega⟩) * V' ⟨k.val + 1, by omega⟩) -
      (∑ k : Fin (n - 1), M.resistance (V s₀ ⟨k.val + 1, by omega⟩) *
        transitionDistIntegrand M (modes k) (V s₀ ⟨k.val + 1, by omega⟩) *
        V' ⟨k.val + 1, by omega⟩) =
      ∑ k : Fin (n - 1), V s₀ ⟨k.val + 1, by omega⟩ * V' ⟨k.val + 1, by omega⟩ := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦
      transitionCostIntegrand_sub_resistance_mul M (modes k) (hV_pos _) (hV_sup _) _
  have hcomb2 : (∑ k : Fin (n - 1), M.resistance (V s₀ ⟨k.val, by omega⟩) *
        transitionDistIntegrand M (modes k) (V s₀ ⟨k.val, by omega⟩) * V' ⟨k.val, by omega⟩) -
      (∑ k : Fin (n - 1), transitionCostIntegrand M (modes k) (V s₀ ⟨k.val, by omega⟩) *
        V' ⟨k.val, by omega⟩) = -(∑ k : Fin (n - 1), V s₀ ⟨k.val, by omega⟩ *
        V' ⟨k.val, by omega⟩) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦
      resistance_mul_transitionDistIntegrand_sub M (modes k) (hV_pos _) (hV_sup _) _
  have hsum_Uk : (∑ k : Fin (n - 1), M.resistance (V s₀ ⟨k.val + 1, by omega⟩) *
        transitionDistIntegrand M (modes k) (U s₀ k) * U' k) -
      (∑ k : Fin (n - 1), M.resistance (V s₀ ⟨k.val, by omega⟩) *
        transitionDistIntegrand M (modes k) (U s₀ k) * U' k) =
      ∑ k : Fin (n - 1), ((M.resistance (V s₀ ⟨k.val + 1, by omega⟩) -
        M.resistance (V s₀ ⟨k.val, by omega⟩)) * U s₀ k /
          (transitionAccel M (modes k) (U s₀ k) - M.resistance (U s₀ k))) * U' k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦
      resistance_sub_mul_transitionDistIntegrand M (modes k) _ _ (hU_pos k) (hU_sup k) (U' k)
  dsimp only [j0, jl] at hU_prev hV_prev ⊢
  rw [hU_prev, hU_curr, hV_prev, hV_curr, hsum_V,
    resistance_mul_coast_sub_brake M (v := V s₀ ⟨n - 1, by omega⟩) hu_pos]
  linarith [accelCostIntegrand_sub_resistance_mul M (hV_pos ⟨0, by omega⟩) (hV_sup ⟨0, by omega⟩)
      (V' ⟨0, by omega⟩),
    resistance_mul_coastDistIntegrand M (hV_pos ⟨n - 1, by omega⟩) (V' ⟨n - 1, by omega⟩),
    sum_telescoping_fin hn (fun j ↦ V s₀ j * V' j), hcomb1, hcomb2, hsum_Uk]

/-- Speed-eliminated tractive cost derivative formula: substituting the differentiated section
time constraints `multiSectionTime ... j = g s j.succ - g s j.castSucc` into
`hasDerivAt_multiSectionCost_raw` eliminates every driving-speed derivative `V' j` in favour of
the signal-time derivatives `g'` and collected switching-speed terms in `U'` and `u'`. -/
theorem hasDerivAt_multiSectionCost_eliminated {n : ℕ} (hn : 2 ≤ n) (P : TrackPartition n)
    (M : TrainPerformance) (modes : Fin (n - 1) → Bool)
    (V : ℝ → Fin n → ℝ) (U : ℝ → Fin (n - 1) → ℝ) (uLast : ℝ → ℝ) (g : ℝ → Fin (n + 1) → ℝ)
    (V' : Fin n → ℝ) (U' : Fin (n - 1) → ℝ) (g' : Fin (n + 1) → ℝ) {u' s₀ : ℝ}
    (hV : ∀ j : Fin n, HasDerivAt (fun s ↦ V s j) (V' j) s₀)
    (hU : ∀ k : Fin (n - 1), HasDerivAt (fun s ↦ U s k) (U' k) s₀)
    (hu : HasDerivAt uLast u' s₀)
    (hg : ∀ r : Fin (n + 1), HasDerivAt (fun s ↦ g s r) (g' r) s₀)
    (hV_pos : ∀ j : Fin n, 0 < V s₀ j) (hV_sup : ∀ j : Fin n, V s₀ j < M.vSup)
    (hU_pos : ∀ k : Fin (n - 1), 0 < U s₀ k) (hU_sup : ∀ k : Fin (n - 1), U s₀ k < M.vSup)
    (hu_pos : 0 < uLast s₀)
    (htime : ∀ j : Fin n, ∀ᶠ s in nhds s₀,
      multiSectionTime P M modes (V s) (U s) (uLast s) j = g s j.succ - g s j.castSucc) :
    HasDerivAt (fun s ↦ multiSectionCost P M modes (V s) (U s) (uLast s))
      ((∑ k : Fin (n - 1),
          (((M.resistance (V s₀ ⟨k.val + 1, by omega⟩) -
                M.resistance (V s₀ ⟨k.val, by omega⟩)) * U s₀ k -
              M.psi (V s₀ ⟨k.val + 1, by omega⟩) *
                (1 - U s₀ k / V s₀ ⟨k.val + 1, by omega⟩) +
              M.psi (V s₀ ⟨k.val, by omega⟩) *
                (1 - U s₀ k / V s₀ ⟨k.val, by omega⟩)) /
            (transitionAccel M (modes k) (U s₀ k) - M.resistance (U s₀ k))) * U' k) +
        ((M.resistance (V s₀ ⟨n - 1, by omega⟩) * uLast s₀ -
            M.psi (V s₀ ⟨n - 1, by omega⟩) *
              (1 - uLast s₀ / V s₀ ⟨n - 1, by omega⟩)) *
          M.brakingBound (uLast s₀) /
          (M.resistance (uLast s₀) * (M.brakingBound (uLast s₀) + M.resistance (uLast s₀)))) * u' -
        ∑ j : Fin n, M.psi (V s₀ j) * (g' j.succ - g' j.castSucc)) s₀ := by
  have hraw := hasDerivAt_multiSectionCost_raw hn P M modes V U uLast V' U' hV hU hu
    hV_pos hV_sup hU_pos hU_sup hu_pos
  refine hraw.congr_deriv ?_
  let j0 : Fin n := ⟨0, by omega⟩; let jl : Fin n := ⟨n - 1, by omega⟩
  have h0_rel := multiSectionSpeed_deriv_rel_zero hn P M modes V U uLast g (hV j0)
    (hU ⟨0, by omega⟩) (hg 0) (hg ⟨1, by omega⟩) (hV_pos j0) (hV_sup j0)
    (hU_pos ⟨0, by omega⟩) (hU_sup ⟨0, by omega⟩) (htime j0)
  have hl_rel := multiSectionSpeed_deriv_rel_last hn P M modes V U uLast g (hV jl)
    (hU ⟨n - 2, by omega⟩) hu (hg ⟨n - 1, by omega⟩) (hg ⟨n, by omega⟩) (hV_pos jl) (hV_sup jl)
    (hU_pos ⟨n - 2, by omega⟩) (hU_sup ⟨n - 2, by omega⟩) hu_pos
    ((htime jl).mono fun s hs ↦ by
      have hjls : jl.succ = ⟨n, by omega⟩ := by ext; simp [jl]; omega
      have hjlc : jl.castSucc = ⟨n - 1, by omega⟩ := by ext; simp [jl]
      simpa [hjls, hjlc] using hs)
  have hi_rel : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1),
      (multiSectionHold P M modes (V s₀) (U s₀) (uLast s₀) j / (V s₀ j) ^ 2) * V' j =
        -(g' j.succ - g' j.castSucc) -
          ((1 - U s₀ ⟨j.val - 1, by omega⟩ / V s₀ j) /
            (transitionAccel M (modes ⟨j.val - 1, by omega⟩) (U s₀ ⟨j.val - 1, by omega⟩) -
              M.resistance (U s₀ ⟨j.val - 1, by omega⟩))) * U' ⟨j.val - 1, by omega⟩ +
          (if h : j.val < n - 1 then ((1 - U s₀ ⟨j.val, h⟩ / V s₀ j) /
              (transitionAccel M (modes ⟨j.val, h⟩) (U s₀ ⟨j.val, h⟩) -
                M.resistance (U s₀ ⟨j.val, h⟩))) * U' ⟨j.val, h⟩ else 0) := by
    intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [hj.2, ↓reduceDIte]
    exact multiSectionSpeed_deriv_rel_interior P M modes V U uLast g hj.1 hj.2 (hV j)
      (hU ⟨j.val - 1, by omega⟩) (hU ⟨j.val, hj.2⟩) (hg j.castSucc) (hg j.succ) (hV_pos j)
      (hV_sup j) (hU_pos ⟨j.val - 1, by omega⟩) (hU_sup ⟨j.val - 1, by omega⟩)
      (hU_pos ⟨j.val, hj.2⟩) (hU_sup ⟨j.val, hj.2⟩) (htime j)
  have hpsi_rewrite : ∀ j : Fin n,
      deriv M.resistance (V s₀ j) * multiSectionHold P M modes (V s₀) (U s₀) (uLast s₀) j * V' j =
        M.psi (V s₀ j) *
          ((multiSectionHold P M modes (V s₀) (U s₀) (uLast s₀) j / (V s₀ j) ^ 2) * V' j) := by
    intro j; have := (hV_pos j).ne'; rw [TrainResistance.psi_def]; field_simp
  simp_rw [hpsi_rewrite]; rw [sum_weighted_hold_zero_to_last hn]
  dsimp only [j0, jl] at h0_rel hl_rel; rw [h0_rel, hl_rel]
  have hi_subst : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1),
        M.psi (V s₀ j) *
          ((multiSectionHold P M modes (V s₀) (U s₀) (uLast s₀) j / (V s₀ j) ^ 2) * V' j)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1),
        M.psi (V s₀ j) * (-(g' j.succ - g' j.castSucc))) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1),
        M.psi (V s₀ j) * ((1 - U s₀ ⟨j.val - 1, by omega⟩ / V s₀ j) /
          (transitionAccel M (modes ⟨j.val - 1, by omega⟩) (U s₀ ⟨j.val - 1, by omega⟩) -
            M.resistance (U s₀ ⟨j.val - 1, by omega⟩))) * U' ⟨j.val - 1, by omega⟩) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1),
        if h : j.val < n - 1 then M.psi (V s₀ j) * ((1 - U s₀ ⟨j.val, h⟩ / V s₀ j) /
          (transitionAccel M (modes ⟨j.val, h⟩) (U s₀ ⟨j.val, h⟩) -
            M.resistance (U s₀ ⟨j.val, h⟩))) * U' ⟨j.val, h⟩ else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j.val < n - 1 := (Finset.mem_filter.mp hj).2.2
    rw [hi_rel j hj]; simp only [hj_lt, ↓reduceDIte]; ring
  rw [hi_subst]
  have hU_prev_psi := sum_interior_succ_prev hn (fun j k ↦ M.psi (V s₀ j) *
    ((1 - U s₀ k / V s₀ j) / (transitionAccel M (modes k) (U s₀ k) - M.resistance (U s₀ k))) * U' k)
  have hU_curr_psi := sum_interior_curr hn (fun k ↦ M.psi (V s₀ ⟨k.val, by omega⟩) *
    ((1 - U s₀ k / V s₀ ⟨k.val, by omega⟩) /
      (transitionAccel M (modes k) (U s₀ k) - M.resistance (U s₀ k))) * U' k)
  have hsum_neg_psi : -∑ j : Fin n, M.psi (V s₀ j) * (g' j.succ - g' j.castSucc) =
      M.psi (V s₀ j0) * -(g' ⟨1, by omega⟩ - g' 0) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j.val < n - 1),
          M.psi (V s₀ j) * -(g' j.succ - g' j.castSucc)) +
        M.psi (V s₀ jl) * -(g' ⟨n, by omega⟩ - g' ⟨n - 1, by omega⟩) := by
    rw [← Finset.sum_neg_distrib,
      sum_weighted_hold_zero_to_last hn (fun j ↦ -(M.psi (V s₀ j) * (g' j.succ - g' j.castSucc)))]
    rw [show j0.succ = ⟨1, by omega⟩ from by ext; simp [j0],
      show j0.castSucc = 0 from by ext; simp [j0],
      show jl.succ = ⟨n, by omega⟩ from by ext; simp [jl]; omega,
      show jl.castSucc = ⟨n - 1, by omega⟩ from by ext; simp [jl]]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring))
      (by ring)
  have hU_collect : (∑ k : Fin (n - 1),
        (((M.resistance (V s₀ ⟨k.val + 1, by omega⟩) - M.resistance (V s₀ ⟨k.val, by omega⟩)) *
            U s₀ k -
          M.psi (V s₀ ⟨k.val + 1, by omega⟩) * (1 - U s₀ k / V s₀ ⟨k.val + 1, by omega⟩) +
          M.psi (V s₀ ⟨k.val, by omega⟩) * (1 - U s₀ k / V s₀ ⟨k.val, by omega⟩)) /
          (transitionAccel M (modes k) (U s₀ k) - M.resistance (U s₀ k))) * U' k) =
      (∑ k : Fin (n - 1), ((M.resistance (V s₀ ⟨k.val + 1, by omega⟩) -
          M.resistance (V s₀ ⟨k.val, by omega⟩)) * U s₀ k /
          (transitionAccel M (modes k) (U s₀ k) - M.resistance (U s₀ k))) * U' k) -
      (∑ k : Fin (n - 1), M.psi (V s₀ ⟨k.val + 1, by omega⟩) *
        ((1 - U s₀ k / V s₀ ⟨k.val + 1, by omega⟩) /
          (transitionAccel M (modes k) (U s₀ k) - M.resistance (U s₀ k))) * U' k) +
      (∑ k : Fin (n - 1), M.psi (V s₀ ⟨k.val, by omega⟩) *
        ((1 - U s₀ k / V s₀ ⟨k.val, by omega⟩) /
          (transitionAccel M (modes k) (U s₀ k) - M.resistance (U s₀ k))) * U' k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hu_collect : ((M.resistance (V s₀ jl) * uLast s₀ -
          M.psi (V s₀ jl) * (1 - uLast s₀ / V s₀ jl)) * M.brakingBound (uLast s₀) /
        (M.resistance (uLast s₀) * (M.brakingBound (uLast s₀) + M.resistance (uLast s₀)))) * u' =
      (M.resistance (V s₀ jl) * uLast s₀ * M.brakingBound (uLast s₀) /
          (M.resistance (uLast s₀) * (M.brakingBound (uLast s₀) + M.resistance (uLast s₀)))) * u' -
        M.psi (V s₀ jl) * (((1 - uLast s₀ / V s₀ jl) * M.brakingBound (uLast s₀) /
          (M.resistance (uLast s₀) * (M.brakingBound (uLast s₀) + M.resistance (uLast s₀)))) *
          u') := by ring
  dsimp only [j0, jl] at hsum_neg_psi hu_collect
  rw [hU_prev_psi, hU_curr_psi, hU_collect, hu_collect]; linarith [hsum_neg_psi]

/-- Main multi-section realistic cost-gradient theorem: when the switching speeds satisfy the
first-order optimality relations $U_k = U_s(V_k, V_{k+1})$ (`k : Fin (n - 1)`) and
$u_{\mathrm{last}} = U_b(V_{n-1})$, every $U_k'$ and $u_{\mathrm{last}}'$ cancels identically,
yielding
$$\frac{d}{ds} \mathrm{multiSectionCost}(s)\Big|_{s=s_0} =
-\sum_{j : \mathrm{Fin}\,n} \psi(V_j(s_0)) \,(g'_{j+1} - g'_j)$$
for all `2 ≤ n` and arbitrary differentiable signal-time curves $g(s)$. -/
theorem hasDerivAt_multiSectionCost_of_switchingSpeed {n : ℕ} (hn : 2 ≤ n) (P : TrackPartition n)
    (M : TrainPerformance) (modes : Fin (n - 1) → Bool)
    (V : ℝ → Fin n → ℝ) (U : ℝ → Fin (n - 1) → ℝ) (uLast : ℝ → ℝ) (g : ℝ → Fin (n + 1) → ℝ)
    (V' : Fin n → ℝ) (U' : Fin (n - 1) → ℝ) (g' : Fin (n + 1) → ℝ) {u' s₀ : ℝ}
    (hV : ∀ j : Fin n, HasDerivAt (fun s ↦ V s j) (V' j) s₀)
    (hU : ∀ k : Fin (n - 1), HasDerivAt (fun s ↦ U s k) (U' k) s₀)
    (hu : HasDerivAt uLast u' s₀)
    (hg : ∀ r : Fin (n + 1), HasDerivAt (fun s ↦ g s r) (g' r) s₀)
    (hV_pos : ∀ j : Fin n, 0 < V s₀ j) (hV_sup : ∀ j : Fin n, V s₀ j < M.vSup)
    (htime : ∀ j : Fin n, ∀ᶠ s in nhds s₀,
      multiSectionTime P M modes (V s) (U s) (uLast s) j = g s j.succ - g s j.castSucc)
    (hU_opt : ∀ k : Fin (n - 1),
      U s₀ k = M.switchingSpeed (V s₀ ⟨k.val, by omega⟩) (V s₀ ⟨k.val + 1, by omega⟩))
    (hu_opt : uLast s₀ = M.brakingSpeed (V s₀ ⟨n - 1, by omega⟩)) :
    HasDerivAt (fun s ↦ multiSectionCost P M modes (V s) (U s) (uLast s))
      (-∑ j : Fin n, M.psi (V s₀ j) * (g' j.succ - g' j.castSucc)) s₀ := by
  have hU_pos : ∀ k : Fin (n - 1), 0 < U s₀ k := fun k ↦ hU_opt k ▸
    M.switchingSpeed_pos_of_pos (hV_pos ⟨k.val, by omega⟩) (hV_pos ⟨k.val + 1, by omega⟩)
  have hU_sup : ∀ k : Fin (n - 1), U s₀ k < M.vSup := fun k ↦ hU_opt k ▸
    M.switchingSpeed_lt_of_lt (hV_pos ⟨k.val, by omega⟩).le (hV_pos ⟨k.val + 1, by omega⟩).le
      (hV_sup ⟨k.val, by omega⟩) (hV_sup ⟨k.val + 1, by omega⟩)
  have hu_pos : 0 < uLast s₀ := hu_opt ▸ M.brakingSpeed_pos (hV_pos ⟨n - 1, by omega⟩)
  refine (hasDerivAt_multiSectionCost_eliminated hn P M modes V U uLast g V' U' g'
    hV hU hu hg hV_pos hV_sup hU_pos hU_sup hu_pos htime).congr_deriv ?_
  let jl : Fin n := ⟨n - 1, by omega⟩
  have hu_num_zero :
      M.resistance (V s₀ jl) * uLast s₀ - M.psi (V s₀ jl) * (1 - uLast s₀ / V s₀ jl) = 0 := by
    have hopt := M.phiDeriv_mul_brakingSpeed_sub_psi (hV_pos jl); rw [← hu_opt] at hopt
    have hV_ne0 : V s₀ jl ≠ 0 := (hV_pos jl).ne'
    have halg : M.resistance (V s₀ jl) * uLast s₀ - M.psi (V s₀ jl) * (1 - uLast s₀ / V s₀ jl) =
        M.phiDeriv (V s₀ jl) * uLast s₀ - M.psi (V s₀ jl) := by
      rw [M.phiDeriv_eq (hV_pos jl).le, M.psi_def (V s₀ jl)]; field_simp; ring
    exact halg.trans hopt
  have hU_sum_zero : (∑ k : Fin (n - 1),
      (((M.resistance (V s₀ ⟨k.val + 1, by omega⟩) -
            M.resistance (V s₀ ⟨k.val, by omega⟩)) * U s₀ k -
          M.psi (V s₀ ⟨k.val + 1, by omega⟩) * (1 - U s₀ k / V s₀ ⟨k.val + 1, by omega⟩) +
          M.psi (V s₀ ⟨k.val, by omega⟩) * (1 - U s₀ k / V s₀ ⟨k.val, by omega⟩)) /
        (transitionAccel M (modes k) (U s₀ k) - M.resistance (U s₀ k))) * U' k) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    let vk : ℝ := V s₀ ⟨k.val, by omega⟩; let wk : ℝ := V s₀ ⟨k.val + 1, by omega⟩
    have hvk_pos : 0 < vk := hV_pos ⟨k.val, by omega⟩
    have hwk_pos : 0 < wk := hV_pos ⟨k.val + 1, by omega⟩
    have hopt := M.switchingSpeed_linear_cancel hvk_pos.le hwk_pos.le; rw [← hU_opt k] at hopt
    have hnum : (M.resistance wk - M.resistance vk) * U s₀ k -
        M.psi wk * (1 - U s₀ k / wk) + M.psi vk * (1 - U s₀ k / vk) = 0 := by
      have halg : (M.resistance wk - M.resistance vk) * U s₀ k -
          M.psi wk * (1 - U s₀ k / wk) + M.psi vk * (1 - U s₀ k / vk) =
          (M.phiDeriv wk - M.phiDeriv vk) * U s₀ k + M.psi vk - M.psi wk := by
        rw [M.phiDeriv_eq hvk_pos.le, M.phiDeriv_eq hwk_pos.le, M.psi_def vk, M.psi_def wk]
        field_simp [hvk_pos.ne', hwk_pos.ne']; ring
      exact halg.trans hopt
    change (((M.resistance wk - M.resistance vk) * U s₀ k -
        M.psi wk * (1 - U s₀ k / wk) + M.psi vk * (1 - U s₀ k / vk)) /
      (transitionAccel M (modes k) (U s₀ k) - M.resistance (U s₀ k))) * U' k = 0
    rw [hnum, zero_div, zero_mul]
  change (∑ k : Fin (n - 1), _) +
      ((M.resistance (V s₀ jl) * uLast s₀ - M.psi (V s₀ jl) * (1 - uLast s₀ / V s₀ jl)) *
        M.brakingBound (uLast s₀) /
        (M.resistance (uLast s₀) * (M.brakingBound (uLast s₀) + M.resistance (uLast s₀)))) * u' -
      ∑ j : Fin n, M.psi (V s₀ j) * (g' j.succ - g' j.castSucc) = _
  rw [hU_sum_zero, hu_num_zero]; ring

private lemma hasDerivAt_update_coord {q : ℕ} (gFix : Fin q → ℝ) (idx : Fin q) (s₀ : ℝ) :
    ∀ r : Fin q,
      HasDerivAt (fun s ↦ Function.update gFix idx s r) (if r = idx then 1 else 0) s₀ := fun r ↦ by
  by_cases hr : r = idx
  · subst hr; simp only [↓reduceIte, Function.update_self]; exact hasDerivAt_id s₀
  · simp only [hr, ↓reduceIte, Function.update_of_ne hr]; exact hasDerivAt_const s₀ _

/-- Coordinate partial derivative at an interior signal `k : Fin (n - 1)`: varying signal time
`g_{k+1}(s) = s` while keeping all other signal times fixed gives
$\partial J / \partial g_{k+1} = \psi(V_{k+1}) - \psi(V_k)$ (`2 ≤ n`). -/
theorem hasDerivAt_multiSectionCost_coord_interior {n : ℕ} (hn : 2 ≤ n) (P : TrackPartition n)
    (M : TrainPerformance) (modes : Fin (n - 1) → Bool)
    (V : ℝ → Fin n → ℝ) (U : ℝ → Fin (n - 1) → ℝ) (uLast : ℝ → ℝ)
    (gFix : Fin (n + 1) → ℝ) (k : Fin (n - 1))
    (V' : Fin n → ℝ) (U' : Fin (n - 1) → ℝ) {u' s₀ : ℝ}
    (hV : ∀ j : Fin n, HasDerivAt (fun s ↦ V s j) (V' j) s₀)
    (hU : ∀ k' : Fin (n - 1), HasDerivAt (fun s ↦ U s k') (U' k') s₀)
    (hu : HasDerivAt uLast u' s₀)
    (hV_pos : ∀ j : Fin n, 0 < V s₀ j) (hV_sup : ∀ j : Fin n, V s₀ j < M.vSup)
    (htime : ∀ j : Fin n, ∀ᶠ s in nhds s₀,
      multiSectionTime P M modes (V s) (U s) (uLast s) j =
        Function.update gFix ⟨k.val + 1, by omega⟩ s j.succ -
          Function.update gFix ⟨k.val + 1, by omega⟩ s j.castSucc)
    (hU_opt : ∀ k' : Fin (n - 1),
      U s₀ k' = M.switchingSpeed (V s₀ ⟨k'.val, by omega⟩) (V s₀ ⟨k'.val + 1, by omega⟩))
    (hu_opt : uLast s₀ = M.brakingSpeed (V s₀ ⟨n - 1, by omega⟩)) :
    HasDerivAt (fun s ↦ multiSectionCost P M modes (V s) (U s) (uLast s))
      (M.psi (V s₀ ⟨k.val + 1, by omega⟩) - M.psi (V s₀ ⟨k.val, by omega⟩)) s₀ := by
  let idx : Fin (n + 1) := ⟨k.val + 1, by omega⟩
  let g' : Fin (n + 1) → ℝ := fun r ↦ if r = idx then 1 else 0
  refine (hasDerivAt_multiSectionCost_of_switchingSpeed hn P M modes V U uLast
    (fun s ↦ Function.update gFix idx s) V' U' g' hV hU hu (hasDerivAt_update_coord gFix idx s₀)
    hV_pos hV_sup htime hU_opt hu_opt).congr_deriv ?_
  let jL : Fin n := ⟨k.val, by omega⟩; let jR : Fin n := ⟨k.val + 1, by omega⟩
  have hsuc : ∀ j : Fin n, j.succ = idx ↔ j = jL := fun j ↦ by simp [Fin.ext_iff, idx, jL]
  have hcas : ∀ j : Fin n, j.castSucc = idx ↔ j = jR := fun j ↦ by simp [Fin.ext_iff, idx, jR]
  have hsum_eq : (∑ j : Fin n, M.psi (V s₀ j) * (g' j.succ - g' j.castSucc)) =
      (∑ j : Fin n, ((if j = jL then M.psi (V s₀ j) else 0) -
        (if j = jR then M.psi (V s₀ j) else 0))) :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [g', hsuc j, hcas j]; split_ifs <;> ring
  rw [neg_eq_iff_eq_neg, hsum_eq, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [jL, jR]

/-- Coordinate partial derivative at the initial signal `0`: varying `g_0(s) = s` with all other
signal times fixed gives $\partial J / \partial g_0 = \psi(V_0)$ (`2 ≤ n`). -/
theorem hasDerivAt_multiSectionCost_coord_zero {n : ℕ} (hn : 2 ≤ n) (P : TrackPartition n)
    (M : TrainPerformance) (modes : Fin (n - 1) → Bool)
    (V : ℝ → Fin n → ℝ) (U : ℝ → Fin (n - 1) → ℝ) (uLast : ℝ → ℝ)
    (gFix : Fin (n + 1) → ℝ)
    (V' : Fin n → ℝ) (U' : Fin (n - 1) → ℝ) {u' s₀ : ℝ}
    (hV : ∀ j : Fin n, HasDerivAt (fun s ↦ V s j) (V' j) s₀)
    (hU : ∀ k' : Fin (n - 1), HasDerivAt (fun s ↦ U s k') (U' k') s₀)
    (hu : HasDerivAt uLast u' s₀)
    (hV_pos : ∀ j : Fin n, 0 < V s₀ j) (hV_sup : ∀ j : Fin n, V s₀ j < M.vSup)
    (htime : ∀ j : Fin n, ∀ᶠ s in nhds s₀,
      multiSectionTime P M modes (V s) (U s) (uLast s) j =
        Function.update gFix 0 s j.succ - Function.update gFix 0 s j.castSucc)
    (hU_opt : ∀ k' : Fin (n - 1),
      U s₀ k' = M.switchingSpeed (V s₀ ⟨k'.val, by omega⟩) (V s₀ ⟨k'.val + 1, by omega⟩))
    (hu_opt : uLast s₀ = M.brakingSpeed (V s₀ ⟨n - 1, by omega⟩)) :
    HasDerivAt (fun s ↦ multiSectionCost P M modes (V s) (U s) (uLast s))
      (M.psi (V s₀ ⟨0, by omega⟩)) s₀ := by
  let g' : Fin (n + 1) → ℝ := fun r ↦ if r = 0 then 1 else 0
  refine (hasDerivAt_multiSectionCost_of_switchingSpeed hn P M modes V U uLast
    (fun s ↦ Function.update gFix 0 s) V' U' g' hV hU hu (hasDerivAt_update_coord gFix 0 s₀)
    hV_pos hV_sup htime hU_opt hu_opt).congr_deriv ?_
  have hsuc : ∀ j : Fin n, j.succ ≠ 0 := Fin.succ_ne_zero
  have hcas : ∀ j : Fin n, j.castSucc = (0 : Fin (n + 1)) ↔ j = ⟨0, by omega⟩ := fun j ↦ by
    simp [Fin.ext_iff]
  have hsum_eq : (∑ j : Fin n, M.psi (V s₀ j) * (g' j.succ - g' j.castSucc)) =
      -∑ j : Fin n, (if j = ⟨0, by omega⟩ then M.psi (V s₀ j) else 0) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [g', hsuc j, ↓reduceIte, hcas j]; split_ifs <;> ring
  rw [hsum_eq, Finset.sum_ite_eq']; simp

/-- Coordinate partial derivative at the terminal signal `n`: varying `g_n(s) = s` with all other
signal times fixed gives $\partial J / \partial g_n = -\psi(V_{n-1})$ (`2 ≤ n`). -/
theorem hasDerivAt_multiSectionCost_coord_last {n : ℕ} (hn : 2 ≤ n) (P : TrackPartition n)
    (M : TrainPerformance) (modes : Fin (n - 1) → Bool)
    (V : ℝ → Fin n → ℝ) (U : ℝ → Fin (n - 1) → ℝ) (uLast : ℝ → ℝ) (gFix : Fin (n + 1) → ℝ)
    (V' : Fin n → ℝ) (U' : Fin (n - 1) → ℝ) {u' s₀ : ℝ}
    (hV : ∀ j : Fin n, HasDerivAt (fun s ↦ V s j) (V' j) s₀)
    (hU : ∀ k' : Fin (n - 1), HasDerivAt (fun s ↦ U s k') (U' k') s₀)
    (hu : HasDerivAt uLast u' s₀)
    (hV_pos : ∀ j : Fin n, 0 < V s₀ j) (hV_sup : ∀ j : Fin n, V s₀ j < M.vSup)
    (htime : ∀ j : Fin n, ∀ᶠ s in nhds s₀,
      multiSectionTime P M modes (V s) (U s) (uLast s) j =
        Function.update gFix (Fin.last n) s j.succ -
          Function.update gFix (Fin.last n) s j.castSucc)
    (hU_opt : ∀ k' : Fin (n - 1),
      U s₀ k' = M.switchingSpeed (V s₀ ⟨k'.val, by omega⟩) (V s₀ ⟨k'.val + 1, by omega⟩))
    (hu_opt : uLast s₀ = M.brakingSpeed (V s₀ ⟨n - 1, by omega⟩)) :
    HasDerivAt (fun s ↦ multiSectionCost P M modes (V s) (U s) (uLast s))
      (-M.psi (V s₀ ⟨n - 1, by omega⟩)) s₀ := by
  let g' : Fin (n + 1) → ℝ := fun r ↦ if r = Fin.last n then 1 else 0
  refine (hasDerivAt_multiSectionCost_of_switchingSpeed hn P M modes V U uLast
    (fun s ↦ Function.update gFix (Fin.last n) s) V' U' g' hV hU hu
    (hasDerivAt_update_coord gFix (Fin.last n) s₀) hV_pos hV_sup htime hU_opt hu_opt).congr_deriv ?_
  have hcas : ∀ j : Fin n, j.castSucc ≠ Fin.last n := fun j ↦ (Fin.castSucc_lt_last j).ne
  have hsuc : ∀ j : Fin n, j.succ = Fin.last n ↔ j = ⟨n - 1, by omega⟩ := fun j ↦ by
    simp [Fin.ext_iff]; omega
  have hsum_eq : (∑ j : Fin n, M.psi (V s₀ j) * (g' j.succ - g' j.castSucc)) =
      ∑ j : Fin n, (if j = ⟨n - 1, by omega⟩ then M.psi (V s₀ j) else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [g', hcas j, ↓reduceIte, hsuc j]; split_ifs <;> ring
  rw [hsum_eq, Finset.sum_ite_eq']; simp

end CostGradientTheorem

/-! ### Concrete Intended-Domain Witness on `class385Train` -/

section Class385Witness

private lemma class385Train_tractionBound (v : ℝ) :
    class385Train.tractionBound v = powerLimitedBound (84 / 100) (91 / 10) v := by rfl
private lemma class385Train_brakingBound (v : ℝ) :
    class385Train.brakingBound v = powerLimitedBound 1 (1083 / 100) v := by rfl
private lemma class385Train_resistance (v : ℝ) :
    class385Train.resistance v = 12 / 100 + 1 / 10000 * v + 4 / 100000 * v ^ 2 := by rfl

private lemma class385Train_dist_integral_bounds :
    (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 30 →
      ∫ v in a..b, accelDistIntegrand class385Train v ≤ 300 * (b - a)) ∧
    (∀ {a b : ℝ}, 9 ≤ a → a ≤ b → b ≤ 30 →
      ∫ v in a..b, coastDistIntegrand class385Train.toTrainResistance v ≤ 300 * (b - a)) ∧
    (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 10 →
      ∫ v in a..b, brakeDistIntegrand class385Train v ≤ 10 * (b - a)) := by
  have hV_sup1 : (30 : ℝ) < class385Train.vSup :=
    lt_trans (by norm_num) class385Train_vSup_bounds.1
  have hnet_lb : ∀ v ∈ Set.Icc (0 : ℝ) 30,
      1 / 10 ≤ class385Train.tractionBound v - class385Train.resistance v := fun v hv ↦ by
    have hge : class385Train.tractionBound 30 - class385Train.resistance 30 ≤
        class385Train.tractionBound v - class385Train.resistance v :=
      hv.2.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
        (class385Train.strictAntiOn_netMaxAccel hv.1 (by norm_num) hlt).le
    have h30 : (1 / 10 : ℝ) ≤ class385Train.tractionBound 30 - class385Train.resistance 30 := by
      rw [class385Train_tractionBound, class385Train_resistance,
        powerLimitedBound_of_pos (by norm_num)]; norm_num
    exact h30.trans hge
  refine ⟨fun {a b} ha hab hb30 ↦ ?_, fun {a b} ha9 hab hb30 ↦ ?_, fun {a b} ha hab hb10 ↦ ?_⟩
  · have hle : ∫ v in a..b, accelDistIntegrand class385Train v ≤ ∫ _ in a..b, (300 : ℝ) := by
      refine intervalIntegral.integral_mono_on hab
        (intervalIntegrable_accelDistIntegrand class385Train ha (ha.trans hab)
          (lt_of_le_of_lt (hab.trans hb30) hV_sup1) (lt_of_le_of_lt hb30 hV_sup1))
        intervalIntegrable_const fun v hv ↦ ?_
      have hnb := hnet_lb v ⟨ha.trans hv.1, hv.2.trans hb30⟩
      rw [accelDistIntegrand_eq, div_le_iff₀ (class385Train.tractionBound_sub_resistance_pos
        (ha.trans hv.1) (lt_of_le_of_lt (hv.2.trans hb30) hV_sup1))]; nlinarith [hv.2.trans hb30]
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
  · have hint1 : IntervalIntegrable (coastDistIntegrand class385Train.toTrainResistance)
        MeasureTheory.volume a b :=
      intervalIntegrable_coastDistIntegrand class385Train.toTrainResistance
        (by linarith) (by linarith)
    have hle : ∫ v in a..b, coastDistIntegrand class385Train.toTrainResistance v ≤
        ∫ _ in a..b, (300 : ℝ) := by
      refine intervalIntegral.integral_mono_on hab hint1 intervalIntegrable_const fun v hv ↦ ?_
      have hvpos : 0 < v := by linarith [hv.1]
      have hm := class385Train.monotoneOn_resistance le_rfl hvpos.le hvpos.le
      have h0 : class385Train.resistance 0 = 12 / 100 := by rw [class385Train_resistance]; norm_num
      rw [coastDistIntegrand_eq, div_le_iff₀ (class385Train.resistance_pos hvpos)]
      nlinarith [hv.2.trans hb30]
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
  · have hle : ∫ v in a..b, brakeDistIntegrand class385Train v ≤ ∫ _ in a..b, (10 : ℝ) := by
      refine intervalIntegral.integral_mono_on hab
        (intervalIntegrable_brakeDistIntegrand class385Train ha (ha.trans hab))
        intervalIntegrable_const fun v hv ↦ ?_
      have hv0 : 0 ≤ v := ha.trans hv.1
      have h10 : (1 : ℝ) ≤ class385Train.brakingBound 10 := by
        rw [class385Train_brakingBound, powerLimitedBound_of_pos (by norm_num)]; norm_num
      have hK_ge := h10.trans (class385Train.antitoneOn_brakingBound hv0 (by norm_num)
        (hv.2.trans hb10))
      have hr_nn := class385Train.resistance_nonneg hv0
      rw [brakeDistIntegrand_eq, div_le_iff₀ (class385Train.brakingBound_add_resistance_pos hv0)]
      nlinarith [hv.2.trans hb10]
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle

/-- Concrete 2-section benchmark track `[0, 10000, 25000]` (in metres) for `class385Train`
intended-domain speedhold and implicit-curve witnesses. -/
def class385TwoSectionTrack : TrackPartition 2 where
  signalPos := ![0, 10000, 25000]
  signalPos_zero := by simp
  strictMono_signalPos := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j <;> norm_num

@[simp, grind =] theorem class385TwoSectionTrack_signalPos :
    class385TwoSectionTrack.signalPos = ![0, 10000, 25000] := by rfl

/-- On `class385TwoSectionTrack`, driving `class385Train` at nominal speeds `![20, 30]` with
optimal switching speed `switchingSpeed 20 30` and braking speed `brakingSpeed 30` yields strictly
positive speedhold distances and strictly positive traversal times on both sections. -/
theorem class385TwoSectionTrack_twenty_thirty_pos :
    let M := class385Train; let modes : Fin 1 → Bool := fun _ ↦ true
    let V₀ : Fin 2 → ℝ := ![20, 30]; let U₀ : Fin 1 → ℝ := fun _ ↦ M.switchingSpeed 20 30
    let u₀ : ℝ := M.brakingSpeed 30
    (∀ j : Fin 2, 0 < multiSectionHold class385TwoSectionTrack M modes V₀ U₀ u₀ j) ∧
      (∀ j : Fin 2, 0 < multiSectionTime class385TwoSectionTrack M modes V₀ U₀ u₀ j) := by
  let P := class385TwoSectionTrack; let M := class385Train; let modes : Fin 1 → Bool := fun _ ↦ true
  let V₀ : Fin 2 → ℝ := ![20, 30]; let U₀ : Fin 1 → ℝ := fun _ ↦ M.switchingSpeed 20 30
  let u₀ : ℝ := M.brakingSpeed 30
  have hV_sup0 : (20 : ℝ) < M.vSup := lt_trans (by norm_num) class385Train_vSup_bounds.1
  have hV_sup1 : (30 : ℝ) < M.vSup := lt_trans (by norm_num) class385Train_vSup_bounds.1
  have hU_btwn : 20 < U₀ 0 ∧ U₀ 0 < 30 := class385Train_switchingSpeed_twenty_thirty_bounds
  have hu_pos : 0 < u₀ := M.brakingSpeed_pos (by norm_num)
  have hu_lt : u₀ < 30 := M.brakingSpeed_lt_self (by norm_num)
  obtain ⟨haccel_ub, hcoast_ub, hbrake_ub⟩ := class385Train_dist_integral_bounds
  have hhold : ∀ j : Fin 2, 0 < multiSectionHold P M modes V₀ U₀ u₀ j := fun j ↦ by
    fin_cases j
    · change 0 < multiSectionHold P M modes V₀ U₀ u₀ ⟨0, by omega⟩
      rw [multiSectionHold_zero (by omega) P M modes V₀ U₀ u₀]
      have hsec : P.sectionLength ⟨0, by omega⟩ = 10000 := by
        rw [TrackPartition.sectionLength_def]; norm_num [P]
      have hI1 : ∫ v in (0 : ℝ)..20, accelDistIntegrand M v ≤ 6000 :=
        (haccel_ub le_rfl (by norm_num) (by norm_num)).trans (by norm_num)
      have hI2 : ∫ v in (20 : ℝ)..U₀ 0, accelDistIntegrand M v ≤ 3000 :=
        (haccel_ub (by norm_num) hU_btwn.1.le hU_btwn.2.le).trans (by nlinarith [hU_btwn.2])
      dsimp only [modes]; simp_rw [transitionDistIntegrand_true]
      change 0 < P.sectionLength ⟨0, by omega⟩ - (∫ v in (0 : ℝ)..20, accelDistIntegrand M v) -
        (∫ v in (20 : ℝ)..U₀ 0, accelDistIntegrand M v); rw [hsec]; linarith
    · change 0 < multiSectionHold P M modes V₀ U₀ u₀ ⟨2 - 1, by omega⟩
      rw [multiSectionHold_last (by omega) P M modes V₀ U₀ u₀]
      have hsec : P.sectionLength ⟨2 - 1, by omega⟩ = 15000 := by
        rw [TrackPartition.sectionLength_def]; norm_num [P]
      have hUb := class385Train_brakingSpeed_thirty_bounds
      have hI1 : ∫ v in U₀ 0..30, accelDistIntegrand M v ≤ 3000 :=
        (haccel_ub (by linarith [hU_btwn.1]) hU_btwn.2.le (by norm_num)).trans
          (by nlinarith [hU_btwn.1])
      have hI2 : ∫ v in u₀..30, coastDistIntegrand M.toTrainResistance v ≤ 6300 :=
        (hcoast_ub (by dsimp [u₀]; linarith [hUb.1]) hu_lt.le (by norm_num)).trans
          (by dsimp [u₀]; nlinarith [hUb.1])
      have hI3 : ∫ v in (0 : ℝ)..u₀, brakeDistIntegrand M v ≤ 100 :=
        (hbrake_ub le_rfl hu_pos.le (by dsimp [u₀]; linarith [hUb.2])).trans
          (by dsimp [u₀]; nlinarith [hUb.2])
      dsimp only [modes]; simp_rw [transitionDistIntegrand_true]
      change 0 < P.sectionLength ⟨2 - 1, by omega⟩ - (∫ v in U₀ 0..30, accelDistIntegrand M v) -
        (∫ v in u₀..30, coastDistIntegrand M.toTrainResistance v) -
        (∫ v in (0 : ℝ)..u₀, brakeDistIntegrand M v); rw [hsec]; linarith
  refine ⟨hhold, fun j ↦ ?_⟩
  fin_cases j
  · change 0 < multiSectionTime P M modes V₀ U₀ u₀ ⟨0, by omega⟩
    rw [multiSectionTime_zero (by omega) P M modes V₀ U₀ u₀]
    have h1 : 0 ≤ ∫ v in (0 : ℝ)..20, accelTimeIntegrand M v :=
      intervalIntegral.integral_nonneg (by norm_num) fun v hv ↦ one_div_nonneg.mpr
        (M.tractionBound_sub_resistance_pos hv.1 (lt_of_le_of_lt hv.2 hV_sup0)).le
    have h2 : 0 ≤ ∫ v in (20 : ℝ)..U₀ 0, accelTimeIntegrand M v :=
      intervalIntegral.integral_nonneg hU_btwn.1.le fun v hv ↦ one_div_nonneg.mpr
        (M.tractionBound_sub_resistance_pos (by linarith [hv.1])
          (lt_of_le_of_lt hv.2 (hU_btwn.2.trans hV_sup1))).le
    have h3 : 0 < multiSectionHold P M modes V₀ U₀ u₀ 0 / 20 := div_pos (hhold 0) (by norm_num)
    dsimp only [modes]; simp_rw [transitionTimeIntegrand_true]
    change 0 < (∫ v in (0 : ℝ)..20, accelTimeIntegrand M v) +
      (∫ v in (20 : ℝ)..U₀ 0, accelTimeIntegrand M v) + multiSectionHold P M modes V₀ U₀ u₀ 0 / 20
    linarith
  · change 0 < multiSectionTime P M modes V₀ U₀ u₀ ⟨2 - 1, by omega⟩
    rw [multiSectionTime_last (by omega) P M modes V₀ U₀ u₀]
    have h1 : 0 ≤ ∫ v in U₀ 0..30, accelTimeIntegrand M v :=
      intervalIntegral.integral_nonneg hU_btwn.2.le fun v hv ↦ one_div_nonneg.mpr
        (M.tractionBound_sub_resistance_pos (by linarith [hv.1, hU_btwn.1])
          (lt_of_le_of_lt hv.2 hV_sup1)).le
    have h2 : 0 ≤ ∫ v in u₀..30, coastTimeIntegrand M.toTrainResistance v :=
      intervalIntegral.integral_nonneg hu_lt.le fun v hv ↦
        one_div_nonneg.mpr (M.resistance_pos (lt_of_lt_of_le hu_pos hv.1)).le
    have h3 : 0 ≤ ∫ v in (0 : ℝ)..u₀, brakeTimeIntegrand M v :=
      intervalIntegral.integral_nonneg hu_pos.le fun v hv ↦
        one_div_nonneg.mpr (M.brakingBound_add_resistance_pos hv.1).le
    have h4 : 0 < multiSectionHold P M modes V₀ U₀ u₀ 1 / 30 := div_pos (hhold 1) (by norm_num)
    dsimp only [modes]; simp_rw [transitionTimeIntegrand_true]
    change 0 < (∫ v in U₀ 0..30, accelTimeIntegrand M v) +
      (∫ v in u₀..30, coastTimeIntegrand M.toTrainResistance v) +
      (∫ v in (0 : ℝ)..u₀, brakeTimeIntegrand M v) + multiSectionHold P M modes V₀ U₀ u₀ 1 / 30
    linarith

/-- Intended-domain non-vacuity witness on `class385Train`: constructs an explicit 2-section
`TrackPartition 2`, optimal driving speeds `V = ![20, 30]`, `U = ![switchingSpeed 20 30]`,
`uLast = brakingSpeed 30`, and strictly positive speedhold lengths `multiSectionHold > 0`
jointly satisfying all domain hypotheses of `hasDerivAt_multiSectionCost_of_switchingSpeed`. -/
theorem class385Train_multiSection_witness :
    ∃ (P : TrackPartition 2) (modes : Fin 1 → Bool) (V : Fin 2 → ℝ) (U : Fin 1 → ℝ) (uLast : ℝ),
      (∀ j : Fin 2, 0 < V j ∧ V j < class385Train.vSup) ∧
      (∀ k : Fin 1, 0 < U k ∧ U k < class385Train.vSup) ∧
      0 < uLast ∧ V 0 ≠ V 1 ∧ U 0 = class385Train.switchingSpeed (V 0) (V 1) ∧
      uLast = class385Train.brakingSpeed (V 1) ∧
      (∀ j : Fin 2, 0 < multiSectionHold P class385Train modes V U uLast j) := by
  have hV_sup0 : (20 : ℝ) < class385Train.vSup := lt_trans (by norm_num) class385Train_vSup_bounds.1
  have hV_sup1 : (30 : ℝ) < class385Train.vSup := lt_trans (by norm_num) class385Train_vSup_bounds.1
  have hU := class385Train_switchingSpeed_twenty_thirty_bounds
  refine ⟨class385TwoSectionTrack, fun _ ↦ true, ![20, 30],
    fun _ ↦ class385Train.switchingSpeed 20 30, class385Train.brakingSpeed 30,
    fun j ↦ by fin_cases j <;> simp [hV_sup0, hV_sup1],
    fun k ↦ by fin_cases k; exact ⟨lt_trans (by norm_num) hU.1, hU.2.trans hV_sup1⟩,
    class385Train.brakingSpeed_pos (by norm_num), by simp, rfl, rfl,
    class385TwoSectionTrack_twenty_thirty_pos.1⟩

private lemma class385Train_psi_eq (v : ℝ) :
    class385Train.psi v = v ^ 2 * (1 / 10000 + 2 * (4 / 100000) * v) :=
  davisResistance_psi (12 / 100) (1 / 10000) (4 / 100000)
    (by norm_num) (by norm_num) (by norm_num) v

private lemma class385Train_phiDeriv_eq (v : ℝ) :
    class385Train.phiDeriv v = 12 / 100 + 2 * (1 / 10000) * v + 3 * (4 / 100000) * v ^ 2 :=
  davisResistance_phiDeriv (12 / 100) (1 / 10000) (4 / 100000)
    (by norm_num) (by norm_num) (by norm_num) v

private lemma class385Train_switchingSpeed_eq_div {v w : ℝ} (hvw : 0 < v + w) :
    class385Train.switchingSpeed v w =
      (1 / 10000 * (v + w) + 2 * (4 / 100000) * (v * v + v * w + w * w)) /
        (2 * (1 / 10000) + 3 * (4 / 100000) * (v + w)) := by
  rw [TrainResistance.switchingSpeed_def]
  have hden_pos : 0 < 2 * (1 / 10000 : ℝ) + 3 * (4 / 100000) * (v + w) := by linarith
  split_ifs with heq
  · subst heq; exact (eq_div_iff hden_pos.ne').mpr (by ring)
  · rw [class385Train_psi_eq, class385Train_psi_eq, class385Train_phiDeriv_eq,
      class385Train_phiDeriv_eq]
    have hfac : (12 / 100 + 2 * (1 / 10000) * v + 3 * (4 / 100000) * v ^ 2) -
        (12 / 100 + 2 * (1 / 10000) * w + 3 * (4 / 100000) * w ^ 2) =
        (v - w) * (2 * (1 / 10000) + 3 * (4 / 100000) * (v + w)) := by ring
    exact (div_eq_div_iff (hfac ▸ mul_ne_zero (sub_ne_zero.mpr heq) hden_pos.ne')
      hden_pos.ne').mpr (by ring)

private lemma hasStrictFDerivAt_div_real {f g : ℝ × ℝ → ℝ}
    {f' g' : (ℝ × ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasStrictFDerivAt f f' p) (hg : HasStrictFDerivAt g g' p) (hg0 : g p ≠ 0) :
    HasStrictFDerivAt (fun x ↦ f x / g x) (((g p) ^ 2)⁻¹ • (g p • f' - f p • g')) p := by
  have hmul := hf.fun_mul ((hasStrictFDerivAt_inv hg0).comp p hg)
  rw [show (fun x ↦ f x * (g x)⁻¹) = fun x ↦ f x / g x from
    funext fun _ ↦ (div_eq_mul_inv _ _).symm] at hmul
  convert hmul using 1; refine ContinuousLinearMap.ext fun z ↦ ?_
  simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; field_simp [hg0]; ring

private lemma hasStrictFDerivAt_integral_endpoints {f : ℝ → ℝ} {a b : ℝ × ℝ → ℝ}
    {a' b' : (ℝ × ℝ) →L[ℝ] ℝ} {p₀ : ℝ × ℝ} {sa sb : Set ℝ}
    (hsa : IsOpen sa) (ha_mem : a p₀ ∈ sa) (hsb : IsOpen sb) (hb_mem : b p₀ ∈ sb)
    (hcont_a : ContinuousOn f sa) (hcont_b : ContinuousOn f sb)
    (hint : IntervalIntegrable f MeasureTheory.volume (a p₀) (b p₀))
    (ha : HasStrictFDerivAt a a' p₀) (hb : HasStrictFDerivAt b b' p₀) :
    HasStrictFDerivAt (fun p ↦ ∫ v in a p..b p, f v) (f (b p₀) • b' - f (a p₀) • a') p₀ := by
  have hfd := intervalIntegral.integral_hasStrictFDerivAt hint
    (hcont_a.stronglyMeasurableAtFilter hsa (a p₀) ha_mem)
    (hcont_b.stronglyMeasurableAtFilter hsb (b p₀) hb_mem)
    (hcont_a.continuousAt (hsa.mem_nhds ha_mem)) (hcont_b.continuousAt (hsb.mem_nhds hb_mem))
  convert hfd.comp p₀ (ha.prodMk hb) using 1; refine ContinuousLinearMap.ext fun z ↦ ?_
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.prod_apply, smul_eq_mul]; ring

private lemma hasStrictFDerivAt_integral_upper {f : ℝ → ℝ} {a : ℝ} {b : ℝ × ℝ → ℝ}
    {b' : (ℝ × ℝ) →L[ℝ] ℝ} {p₀ : ℝ × ℝ} {sb : Set ℝ}
    (hsb : IsOpen sb) (hb_mem : b p₀ ∈ sb) (hcont_b : ContinuousOn f sb)
    (hint : IntervalIntegrable f MeasureTheory.volume a (b p₀)) (hb : HasStrictFDerivAt b b' p₀) :
    HasStrictFDerivAt (fun p ↦ ∫ v in a..b p, f v) (f (b p₀) • b') p₀ := by
  have hfd := intervalIntegral.integral_hasStrictDerivAt_right hint
    (hcont_b.stronglyMeasurableAtFilter hsb (b p₀) hb_mem)
    (hcont_b.continuousAt (hsb.mem_nhds hb_mem))
  convert hfd.hasStrictFDerivAt.comp p₀ hb using 1; refine ContinuousLinearMap.ext fun z ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring

private lemma hasStrictFDerivAt_class385Train_switchingSpeed {v₀ v₁ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) :
    ∃ LU : (ℝ × ℝ) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun p : ℝ × ℝ ↦ class385Train.switchingSpeed p.1 p.2) LU (v₀, v₁) ∧
      0 < LU (1, 0) ∧ 0 < LU (0, 1) := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ; let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst : HasStrictFDerivAt Prod.fst fstL (v₀, v₁) := hasStrictFDerivAt_fst
  have hsnd : HasStrictFDerivAt Prod.snd sndL (v₀, v₁) := hasStrictFDerivAt_snd
  have hsum := hfst.fun_add hsnd
  have hquad := ((hfst.fun_mul hfst).fun_add (hfst.fun_mul hsnd)).fun_add (hsnd.fun_mul hsnd)
  have hnum := (hsum.const_mul (1 / 10000 : ℝ)).fun_add (hquad.const_mul (2 * (4 / 100000) : ℝ))
  have hden := (hasStrictFDerivAt_const (2 * (1 / 10000) : ℝ) (v₀, v₁)).fun_add
    (hsum.const_mul (3 * (4 / 100000) : ℝ))
  have hden_pos : 0 < 2 * (1 / 10000 : ℝ) + 3 * (4 / 100000) * (v₀ + v₁) := by linarith
  have hquot := hasStrictFDerivAt_div_real hnum hden hden_pos.ne'
  have hev : (fun p : ℝ × ℝ ↦
      (1 / 10000 * (p.1 + p.2) + 2 * (4 / 100000) * (p.1 * p.1 + p.1 * p.2 + p.2 * p.2)) /
        (2 * (1 / 10000) + 3 * (4 / 100000) * (p.1 + p.2))) =ᶠ[nhds (v₀, v₁)]
      fun p : ℝ × ℝ ↦ class385Train.switchingSpeed p.1 p.2 := by
    have hop : IsOpen {p : ℝ × ℝ | 0 < p.1 + p.2} :=
      isOpen_lt continuous_const (continuous_fst.add continuous_snd)
    filter_upwards [hop.mem_nhds (show 0 < v₀ + v₁ by linarith)] with p hp
    exact (class385Train_switchingSpeed_eq_div hp).symm
  refine ⟨_, hquot.congr_of_eventuallyEq hev, ?_, ?_⟩
  · rw [smul_apply, smul_eq_mul]; refine mul_pos (inv_pos.mpr (sq_pos_of_pos hden_pos)) ?_
    simp only [fstL, sndL, sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', zero_apply, smul_eq_mul]
    have hb : (0 : ℝ) < 1 / 50000000 + v₀ * (1 / 31250000) + v₀ * v₁ * (3 / 156250000) +
        v₀ ^ 2 * (3 / 312500000) + v₁ * (1 / 62500000) := by positivity
    exact lt_of_lt_of_eq hb (by ring)
  · rw [smul_apply, smul_eq_mul]; refine mul_pos (inv_pos.mpr (sq_pos_of_pos hden_pos)) ?_
    simp only [fstL, sndL, sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', zero_apply, smul_eq_mul]
    have hb : (0 : ℝ) < 1 / 50000000 + v₁ * (1 / 31250000) + v₁ * v₀ * (3 / 156250000) +
        v₁ ^ 2 * (3 / 312500000) + v₀ * (1 / 62500000) := by positivity
    exact lt_of_lt_of_eq hb (by ring)

private lemma hasStrictFDerivAt_class385Train_brakingSpeed {v₀ v₁ : ℝ} (hv₁ : 0 < v₁) :
    ∃ LB : (ℝ × ℝ) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun p : ℝ × ℝ ↦ class385Train.brakingSpeed p.2) LB (v₀, v₁) ∧
      LB (1, 0) = 0 ∧ 0 < LB (0, 1) := by
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hsnd : HasStrictFDerivAt Prod.snd sndL (v₀, v₁) := hasStrictFDerivAt_snd
  have hsq := hsnd.fun_mul hsnd
  have hnum := hsq.fun_mul ((hasStrictFDerivAt_const (1 / 10000 : ℝ) (v₀, v₁)).fun_add
    (hsnd.const_mul (2 * (4 / 100000) : ℝ)))
  have hden := ((hasStrictFDerivAt_const (12 / 100 : ℝ) (v₀, v₁)).fun_add
    (hsnd.const_mul (2 * (1 / 10000) : ℝ))).fun_add (hsq.const_mul (3 * (4 / 100000) : ℝ))
  have hden_pos : 0 < (12 / 100 : ℝ) + 2 * (1 / 10000) * v₁ + 3 * (4 / 100000) * (v₁ * v₁) := by
    positivity
  have hquot := hasStrictFDerivAt_div_real hnum hden hden_pos.ne'
  have hev : (fun p : ℝ × ℝ ↦ class385Train.brakingSpeed p.2) =ᶠ[nhds (v₀, v₁)]
      fun p : ℝ × ℝ ↦ (p.2 * p.2 * (1 / 10000 + 2 * (4 / 100000) * p.2)) /
        (12 / 100 + 2 * (1 / 10000) * p.2 + 3 * (4 / 100000) * (p.2 * p.2)) := by
    have hop : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    filter_upwards [hop.mem_nhds hv₁] with p (hp : 0 < p.2)
    rw [TrainResistance.brakingSpeed_of_pos _ hp, class385Train_psi_eq, class385Train_phiDeriv_eq]
    ring_nf
  refine ⟨_, hquot.congr_of_eventuallyEq hev.symm, by simp [sndL], ?_⟩
  rw [smul_apply, smul_eq_mul]; refine mul_pos (inv_pos.mpr (sq_pos_of_pos hden_pos)) ?_
  simp only [sndL, sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_snd', zero_apply,
    smul_eq_mul]
  have hb : (0 : ℝ) < v₁ * (3 / 125000) + v₁ ^ 2 * (1441 / 50000000) +
      v₁ ^ 3 * (1 / 31250000) + v₁ ^ 4 * (3 / 312500000) := by positivity
  exact lt_of_lt_of_eq hb (by ring)

private lemma continuousLinearEquiv_of_injective_prod
    (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hinj : ∀ δ : ℝ × ℝ, L δ = (0, 0) → δ = (0, 0)) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L := by
  let a := (L (1, 0)).1; let b := (L (0, 1)).1; let c := (L (1, 0)).2; let d := (L (0, 1)).2
  have hL_eval : ∀ p : ℝ × ℝ, L p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := fun p ↦ by
    have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul]; ext <;> simp [a, b, c, d, mul_comm]
  have hdet : a * d - b * c ≠ 0 := fun hzero ↦ by
    have hba := hinj (b, -a) (by rw [hL_eval]; ext <;> dsimp <;> linarith)
    have hdc := hinj (d, -c) (by rw [hL_eval]; ext <;> dsimp <;> linarith)
    exact one_ne_zero (congrArg Prod.fst (hinj (1, 0) (by
      rw [hL_eval]; simp [show a = 0 by simpa using congrArg Prod.snd hba,
        show c = 0 by simpa using congrArg Prod.snd hdc])))
  let det : ℝ := a * d - b * c
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ; let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  let Linv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((d / det) • fstL - (b / det) • sndL).prod ((-(c / det)) • fstL + (a / det) • sndL)
  have hLinv : ∀ q : ℝ × ℝ,
      Linv q = (d / det * q.1 - b / det * q.2, -(c / det * q.1) + a / det * q.2) := fun q ↦ by
    ext <;> simp [Linv, fstL, sndL]
  refine ⟨ContinuousLinearEquiv.equivOfInverse L Linv (fun p ↦ ?_) (fun q ↦ ?_), rfl⟩
  · rw [hL_eval p, hLinv]; ext <;> dsimp <;> field_simp [det, hdet] <;> ring
  · rw [hLinv q, hL_eval]; ext <;> dsimp <;> field_simp [det, hdet] <;> ring

/-- Smooth local implicit speed parameterization on a 2-section track for `class385Train`: around
any optimal speed pair `0 < v₀ ≤ v₁ < class385Train.vSup` with positive speedhold lengths on both
sections, any differentiable target section-duration curve `s ↦ (d₀ s, d₁ s)` passing through the
nominal section traversal times at `s₀` lifts locally to differentiable speed curves
`s ↦ (V s, U s, uLast s)` with `U s 0 = switchingSpeed (V s 0) (V s 1)` and
`uLast s = brakingSpeed (V s 1)` satisfying `multiSectionTime ... 0 = d₀ s` and
`multiSectionTime ... 1 = d₁ s` on a neighborhood of `s₀`. -/
theorem exists_class385Train_twoSection_implicit_curve (P : TrackPartition 2)
    {v₀ v₁ s₀ d₀' d₁' : ℝ} {d₀ d₁ : ℝ → ℝ}
    (hv₀ : 0 < v₀) (hle : v₀ ≤ v₁) (hv₁ : v₁ < class385Train.vSup)
    (hhold : ∀ j : Fin 2,
      0 < multiSectionHold P class385Train (fun _ ↦ true) ![v₀, v₁]
        (fun _ ↦ class385Train.switchingSpeed v₀ v₁) (class385Train.brakingSpeed v₁) j)
    (hd₀_eq : d₀ s₀ = multiSectionTime P class385Train (fun _ ↦ true) ![v₀, v₁]
      (fun _ ↦ class385Train.switchingSpeed v₀ v₁) (class385Train.brakingSpeed v₁) 0)
    (hd₁_eq : d₁ s₀ = multiSectionTime P class385Train (fun _ ↦ true) ![v₀, v₁]
      (fun _ ↦ class385Train.switchingSpeed v₀ v₁) (class385Train.brakingSpeed v₁) 1)
    (hd₀ : HasDerivAt d₀ d₀' s₀) (hd₁ : HasDerivAt d₁ d₁' s₀) :
    ∃ (V : ℝ → Fin 2 → ℝ) (U : ℝ → Fin 1 → ℝ) (uLast : ℝ → ℝ)
      (V' : Fin 2 → ℝ) (U' : Fin 1 → ℝ) (u' : ℝ),
      V s₀ = ![v₀, v₁] ∧
      (∀ s, U s 0 = class385Train.switchingSpeed (V s 0) (V s 1)) ∧
      (∀ s, uLast s = class385Train.brakingSpeed (V s 1)) ∧
      (∀ j : Fin 2, HasDerivAt (fun s ↦ V s j) (V' j) s₀) ∧
      (∀ k : Fin 1, HasDerivAt (fun s ↦ U s k) (U' k) s₀) ∧ HasDerivAt uLast u' s₀ ∧
      (∀ᶠ s in nhds s₀,
        multiSectionTime P class385Train (fun _ ↦ true) (V s) (U s) (uLast s) 0 = d₀ s) ∧
      (∀ᶠ s in nhds s₀,
        multiSectionTime P class385Train (fun _ ↦ true) (V s) (U s) (uLast s) 1 = d₁ s) := by
  let M := class385Train; let modes : Fin 1 → Bool := fun _ ↦ true; let p₀ : ℝ × ℝ := (v₀, v₁)
  have hv₁_pos : 0 < v₁ := hv₀.trans_le hle; have hv₀_sup : v₀ < M.vSup := lt_of_le_of_lt hle hv₁
  obtain ⟨LU, hU_sfd, hLU10, hLU01⟩ := hasStrictFDerivAt_class385Train_switchingSpeed hv₀ hv₁_pos
  obtain ⟨LB, hu_sfd, hLB10, hLB01⟩ :=
    hasStrictFDerivAt_class385Train_brakingSpeed (v₀ := v₀) hv₁_pos
  let Vp : ℝ × ℝ → Fin 2 → ℝ := fun p ↦ ![p.1, p.2]
  let Up : ℝ × ℝ → Fin 1 → ℝ := fun p _ ↦ M.switchingSpeed p.1 p.2
  let up : ℝ × ℝ → ℝ := fun p ↦ M.brakingSpeed p.2
  let τ₀F : ℝ × ℝ → ℝ := fun p ↦ multiSectionTime P M modes (Vp p) (Up p) (up p) 0
  let τ₁F : ℝ × ℝ → ℝ := fun p ↦ multiSectionTime P M modes (Vp p) (Up p) (up p) 1
  have hU₀_pos : 0 < Up p₀ 0 := M.switchingSpeed_pos_of_pos hv₀ hv₁_pos
  have hU₀_sup : Up p₀ 0 < M.vSup := M.switchingSpeed_lt_of_lt hv₀.le hv₁_pos.le hv₀_sup hv₁
  have hu₀_pos : 0 < up p₀ := M.brakingSpeed_pos hv₁_pos
  have hu₀_lt : up p₀ < v₁ := M.brakingSpeed_lt_self hv₁_pos
  have hfst : HasStrictFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p₀ := hasStrictFDerivAt_fst
  have hsnd : HasStrictFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := hasStrictFDerivAt_snd
  obtain ⟨Lh₀, hh₀_sfd⟩ : ∃ Lh₀ : (ℝ × ℝ) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun p ↦ multiSectionHold P M modes (Vp p) (Up p) (up p) 0) Lh₀ p₀ := by
    have hfun : (fun p ↦ multiSectionHold P M modes (Vp p) (Up p) (up p) 0) = fun p ↦
        P.sectionLength 0 - (∫ v in (0 : ℝ)..p.1, accelDistIntegrand M v) -
          (∫ v in p.1..Up p 0, transitionDistIntegrand M true v) := by
      ext p; simpa [Vp, modes] using multiSectionHold_zero (by omega) P M modes (Vp p) (Up p) (up p)
    rw [hfun]
    exact ⟨_, ((hasStrictFDerivAt_const (P.sectionLength 0) p₀).fun_sub
      (hasStrictFDerivAt_integral_upper isOpen_Ioo ⟨hv₀, hv₀_sup⟩
        ((continuousOn_accelDistIntegrand M).mono Set.Ioo_subset_Ico_self)
        (intervalIntegrable_accelDistIntegrand M le_rfl hv₀.le M.vSup_pos hv₀_sup) hfst)).fun_sub
      (hasStrictFDerivAt_integral_endpoints isOpen_Ioo ⟨hv₀, hv₀_sup⟩ isOpen_Ioo ⟨hU₀_pos, hU₀_sup⟩
        (continuousOn_transitionDistIntegrand M true) (continuousOn_transitionDistIntegrand M true)
        (intervalIntegrable_transitionDistIntegrand M true hv₀ hU₀_pos hv₀_sup hU₀_sup)
        hfst hU_sfd)⟩
  obtain ⟨L₀, hτ₀_sfd⟩ : ∃ L₀ : (ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt τ₀F L₀ p₀ := by
    have hfun : τ₀F = fun p ↦ (∫ v in (0 : ℝ)..p.1, accelTimeIntegrand M v) +
        (∫ v in p.1..Up p 0, transitionTimeIntegrand M true v) +
        multiSectionHold P M modes (Vp p) (Up p) (up p) 0 / p.1 := by
      ext p; simpa [τ₀F, Vp, modes] using
        multiSectionTime_zero (by omega) P M modes (Vp p) (Up p) (up p)
    rw [hfun]
    exact ⟨_, ((hasStrictFDerivAt_integral_upper isOpen_Ioo ⟨hv₀, hv₀_sup⟩
        ((continuousOn_accelTimeIntegrand M).mono Set.Ioo_subset_Ico_self)
        (intervalIntegrable_accelTimeIntegrand M le_rfl hv₀.le M.vSup_pos hv₀_sup) hfst).fun_add
      (hasStrictFDerivAt_integral_endpoints isOpen_Ioo ⟨hv₀, hv₀_sup⟩ isOpen_Ioo ⟨hU₀_pos, hU₀_sup⟩
        (continuousOn_transitionTimeIntegrand M true) (continuousOn_transitionTimeIntegrand M true)
        (intervalIntegrable_transitionTimeIntegrand M true hv₀ hU₀_pos hv₀_sup hU₀_sup)
        hfst hU_sfd)).fun_add (hasStrictFDerivAt_div_real hh₀_sfd hfst hv₀.ne')⟩
  obtain ⟨Lh₁, hh₁_sfd⟩ : ∃ Lh₁ : (ℝ × ℝ) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun p ↦ multiSectionHold P M modes (Vp p) (Up p) (up p) 1) Lh₁ p₀ := by
    have hfun : (fun p ↦ multiSectionHold P M modes (Vp p) (Up p) (up p) 1) = fun p ↦
        P.sectionLength 1 - (∫ v in Up p 0..p.2, transitionDistIntegrand M true v) -
          (∫ v in up p..p.2, coastDistIntegrand M.toTrainResistance v) -
          (∫ v in (0 : ℝ)..up p, brakeDistIntegrand M v) := by
      ext p; simpa [Vp, modes] using multiSectionHold_last (by omega) P M modes (Vp p) (Up p) (up p)
    rw [hfun]
    exact ⟨_, (((hasStrictFDerivAt_const (P.sectionLength 1) p₀).fun_sub
      (hasStrictFDerivAt_integral_endpoints isOpen_Ioo ⟨hU₀_pos, hU₀_sup⟩ isOpen_Ioo ⟨hv₁_pos, hv₁⟩
        (continuousOn_transitionDistIntegrand M true) (continuousOn_transitionDistIntegrand M true)
        (intervalIntegrable_transitionDistIntegrand M true hU₀_pos hv₁_pos hU₀_sup hv₁)
        hU_sfd hsnd)).fun_sub
      (hasStrictFDerivAt_integral_endpoints isOpen_Ioi hu₀_pos isOpen_Ioi hv₁_pos
        (continuousOn_coastDistIntegrand M.toTrainResistance)
        (continuousOn_coastDistIntegrand M.toTrainResistance)
        (intervalIntegrable_coastDistIntegrand M.toTrainResistance hu₀_pos hv₁_pos)
        hu_sfd hsnd)).fun_sub
      (hasStrictFDerivAt_integral_upper isOpen_Ioi hu₀_pos
        ((continuousOn_brakeDistIntegrand M).mono Set.Ioi_subset_Ici_self)
        (intervalIntegrable_brakeDistIntegrand M le_rfl hu₀_pos.le) hu_sfd)⟩
  obtain ⟨L₁, hτ₁_sfd⟩ : ∃ L₁ : (ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt τ₁F L₁ p₀ := by
    have hfun : τ₁F = fun p ↦ (∫ v in Up p 0..p.2, transitionTimeIntegrand M true v) +
        (∫ v in up p..p.2, coastTimeIntegrand M.toTrainResistance v) +
        (∫ v in (0 : ℝ)..up p, brakeTimeIntegrand M v) +
        multiSectionHold P M modes (Vp p) (Up p) (up p) 1 / p.2 := by
      ext p; simpa [τ₁F, Vp, modes] using
        multiSectionTime_last (by omega) P M modes (Vp p) (Up p) (up p)
    rw [hfun]
    exact ⟨_, (((hasStrictFDerivAt_integral_endpoints isOpen_Ioo ⟨hU₀_pos, hU₀_sup⟩
        isOpen_Ioo ⟨hv₁_pos, hv₁⟩ (continuousOn_transitionTimeIntegrand M true)
        (continuousOn_transitionTimeIntegrand M true)
        (intervalIntegrable_transitionTimeIntegrand M true hU₀_pos hv₁_pos hU₀_sup hv₁)
        hU_sfd hsnd).fun_add
      (hasStrictFDerivAt_integral_endpoints isOpen_Ioi hu₀_pos isOpen_Ioi hv₁_pos
        (continuousOn_coastTimeIntegrand M.toTrainResistance)
        (continuousOn_coastTimeIntegrand M.toTrainResistance)
        (intervalIntegrable_coastTimeIntegrand M.toTrainResistance hu₀_pos hv₁_pos)
        hu_sfd hsnd)).fun_add
      (hasStrictFDerivAt_integral_upper isOpen_Ioi hu₀_pos
        ((continuousOn_brakeTimeIntegrand M).mono Set.Ioi_subset_Ici_self)
        (intervalIntegrable_brakeTimeIntegrand M le_rfl hu₀_pos.le) hu_sfd)).fun_add
      (hasStrictFDerivAt_div_real hh₁_sfd hsnd hv₁_pos.ne')⟩
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (τ₀F p, τ₁F p)
  have hF_sfd : HasStrictFDerivAt F (L₀.prod L₁) p₀ := hτ₀_sfd.prodMk hτ₁_sfd
  have hinj : ∀ δ : ℝ × ℝ, (L₀.prod L₁) δ = (0, 0) → δ = (0, 0) := fun δ hδ ↦ by
    have hL₀ : L₀ δ = 0 := congrArg Prod.fst hδ; have hL₁ : L₁ δ = 0 := congrArg Prod.snd hδ
    let c : ℝ → ℝ × ℝ := fun s ↦ (v₀ + s * δ.1, v₁ + s * δ.2)
    have hc0 : c 0 = p₀ := by ext <;> simp [c, p₀]
    have hc0_d : HasDerivAt (fun s ↦ v₀ + s * δ.1) δ.1 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const δ.1).const_add v₀).congr_deriv (one_mul _)
    have hc1_d : HasDerivAt (fun s ↦ v₁ + s * δ.2) δ.2 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const δ.2).const_add v₁).congr_deriv (one_mul _)
    have hc_deriv : HasDerivAt c δ 0 := hc0_d.prodMk hc1_d
    have hV0_d : HasDerivAt (fun s ↦ Vp (c s) 0) δ.1 0 :=
      hc0_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [Vp, c])
    have hV1_d : HasDerivAt (fun s ↦ Vp (c s) 1) δ.2 0 :=
      hc1_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [Vp, c])
    have hU_d : HasDerivAt (fun s ↦ Up (c s) 0) (LU δ) 0 :=
      (by rw [hc0]; exact hU_sfd.hasFDerivAt :
        HasFDerivAt (fun p : ℝ × ℝ ↦ M.switchingSpeed p.1 p.2) LU (c 0)).comp_hasDerivAt 0 hc_deriv
    have hu_d : HasDerivAt (fun s ↦ up (c s)) (LB δ) 0 :=
      (by rw [hc0]; exact hu_sfd.hasFDerivAt :
        HasFDerivAt (fun p : ℝ × ℝ ↦ M.brakingSpeed p.2) LB (c 0)).comp_hasDerivAt 0 hc_deriv
    have hτ₀_d : HasDerivAt (fun s ↦ τ₀F (c s)) 0 0 :=
      ((by rw [hc0]; exact hτ₀_sfd.hasFDerivAt : HasFDerivAt τ₀F L₀ (c 0)).comp_hasDerivAt 0
        hc_deriv).congr_deriv hL₀
    have hτ₁_d : HasDerivAt (fun s ↦ τ₁F (c s)) 0 0 :=
      ((by rw [hc0]; exact hτ₁_sfd.hasFDerivAt : HasFDerivAt τ₁F L₁ (c 0)).comp_hasDerivAt 0
        hc_deriv).congr_deriv hL₁
    let g : ℝ → Fin 3 → ℝ := fun s r ↦
      if r.val = 0 then 0 else if r.val = 1 then τ₀F (c s) else τ₀F (c s) + τ₁F (c s)
    have hrel0 := multiSectionSpeed_deriv_rel_zero (by omega) P M modes
      (fun s ↦ Vp (c s)) (fun s ↦ Up (c s)) (fun s ↦ up (c s)) g hV0_d hU_d
      ((hasDerivAt_const 0 0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))
      (hτ₀_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))
      (by simpa [hc0, Vp, p₀] using hv₀) (by simpa [hc0, Vp, p₀] using hv₀_sup)
      (by simpa [hc0] using hU₀_pos) (by simpa [hc0] using hU₀_sup)
      (Filter.Eventually.of_forall fun s ↦ by change τ₀F (c s) = τ₀F (c s) - 0; ring)
    have hrel1 := multiSectionSpeed_deriv_rel_last (by omega) P M modes
      (fun s ↦ Vp (c s)) (fun s ↦ Up (c s)) (fun s ↦ up (c s)) g hV1_d hU_d hu_d
      (hτ₀_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))
      (((hτ₀_d.fun_add hτ₁_d).congr_deriv (add_zero 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl))
      (by simpa [hc0, Vp, p₀] using hv₁_pos) (by simpa [hc0, Vp, p₀] using hv₁)
      (by simpa [hc0] using hU₀_pos) (by simpa [hc0] using hU₀_sup) (by simpa [hc0] using hu₀_pos)
      (Filter.Eventually.of_forall fun s ↦ by
        change τ₁F (c s) = τ₀F (c s) + τ₁F (c s) - τ₀F (c s); ring)
    simp only [hc0, sub_self, neg_zero, zero_add, zero_sub] at hrel0 hrel1
    have hp : δ = δ.1 • ((1 : ℝ), (0 : ℝ)) + δ.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hLU_expand : LU δ = LU (1, 0) * δ.1 + LU (0, 1) * δ.2 := by
      conv_lhs => rw [hp]
      rw [map_add, map_smul, map_smul]; simp [mul_comm]
    have hLB_expand : LB δ = LB (0, 1) * δ.2 := by
      conv_lhs => rw [hp]
      rw [map_add, map_smul, map_smul]; simp [hLB10, mul_comm]
    have hU_bounds : v₀ ≤ Up p₀ 0 ∧ Up p₀ 0 ≤ v₁ := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp [Up, p₀]
      · exact ⟨(M.lt_switchingSpeed_and_lt hv₀.le hlt).1.le,
          (M.lt_switchingSpeed_and_lt hv₀.le hlt).2.le⟩
    have hdenU_pos : 0 < transitionAccel M true (Up p₀ 0) - M.resistance (Up p₀ 0) := by
      rw [transitionAccel_true]; exact M.tractionBound_sub_resistance_pos hU₀_pos.le hU₀_sup
    let p₀_c : ℝ := multiSectionHold P M modes (Vp p₀) (Up p₀) (up p₀) 0 / v₀ ^ 2
    let q₀ : ℝ := (Up p₀ 0 / v₀ - 1) / (transitionAccel M true (Up p₀ 0) - M.resistance (Up p₀ 0))
    let q₁ : ℝ := (1 - Up p₀ 0 / v₁) / (transitionAccel M true (Up p₀ 0) - M.resistance (Up p₀ 0))
    let κ : ℝ := (1 - up p₀ / v₁) * M.brakingBound (up p₀) /
      (M.resistance (up p₀) * (M.brakingBound (up p₀) + M.resistance (up p₀)))
    let p₁_c : ℝ := multiSectionHold P M modes (Vp p₀) (Up p₀) (up p₀) 1 / v₁ ^ 2 + κ * LB (0, 1)
    have hp₀_pos : 0 < p₀_c := div_pos (hhold 0) (sq_pos_of_pos hv₀)
    have hq₀_nn : 0 ≤ q₀ :=
      div_nonneg (sub_nonneg.mpr ((le_div_iff₀ hv₀).mpr (by linarith))) hdenU_pos.le
    have hq₁_nn : 0 ≤ q₁ :=
      div_nonneg (sub_nonneg.mpr ((div_le_one hv₁_pos).mpr hU_bounds.2)) hdenU_pos.le
    have hκ_pos : 0 < κ := div_pos
      (mul_pos (sub_pos.mpr ((div_lt_one hv₁_pos).mpr hu₀_lt)) (M.brakingBound_pos hu₀_pos.le))
      (mul_pos (M.resistance_pos hu₀_pos) (M.brakingBound_add_resistance_pos hu₀_pos.le))
    have hp₁_pos : 0 < p₁_c :=
      add_pos (div_pos (hhold 1) (sq_pos_of_pos hv₁_pos)) (mul_pos hκ_pos hLB01)
    have hVp₀0 : Vp p₀ 0 = v₀ := by simp [Vp, p₀]
    have hVp₀1 : Vp p₀ 1 = v₁ := by simp [Vp, p₀]
    have heq0 : p₀_c * δ.1 + q₀ * LU δ = 0 := by
      change (multiSectionHold P M modes (Vp p₀) (Up p₀) (up p₀) 0 / (Vp p₀ 0) ^ 2) * δ.1 =
        ((1 - Up p₀ 0 / Vp p₀ 0) / (transitionAccel M true (Up p₀ 0) - M.resistance (Up p₀ 0))) *
          LU δ at hrel0
      rw [hVp₀0] at hrel0; dsimp only [p₀_c, q₀]
      have hq : ((1 - Up p₀ 0 / v₀) / (transitionAccel M true (Up p₀ 0) - M.resistance (Up p₀ 0))) *
          LU δ = -(((Up p₀ 0 / v₀ - 1) /
            (transitionAccel M true (Up p₀ 0) - M.resistance (Up p₀ 0))) * LU δ) := by ring
      linarith
    have heq1 : p₁_c * δ.2 + q₁ * LU δ = 0 := by
      change (multiSectionHold P M modes (Vp p₀) (Up p₀) (up p₀) 1 / (Vp p₀ 1) ^ 2) * δ.2 =
        -(((1 - Up p₀ 0 / Vp p₀ 1) / (transitionAccel M true (Up p₀ 0) - M.resistance (Up p₀ 0))) *
            LU δ) -
          (((1 - up p₀ / Vp p₀ 1) * M.brakingBound (up p₀) /
            (M.resistance (up p₀) * (M.brakingBound (up p₀) + M.resistance (up p₀)))) * LB δ)
        at hrel1
      rw [hVp₀1, hLB_expand] at hrel1; dsimp only [p₁_c, q₁, κ]; linarith
    have hcomb : (p₀_c * p₁_c + LU (1, 0) * p₁_c * q₀ + LU (0, 1) * p₀_c * q₁) * LU δ = 0 := by
      have h1 := congrArg (LU (1, 0) * p₁_c * ·) heq0
      have h2 := congrArg (LU (0, 1) * p₀_c * ·) heq1
      simp only [mul_zero] at h1 h2
      have h3 : p₀_c * p₁_c * LU δ =
          LU (1, 0) * p₁_c * (p₀_c * δ.1) + LU (0, 1) * p₀_c * (p₁_c * δ.2) := by
        rw [hLU_expand]; ring
      linarith
    have hpref_pos : 0 < p₀_c * p₁_c + LU (1, 0) * p₁_c * q₀ + LU (0, 1) * p₀_c * q₁ := by
      positivity
    have hLU_zero : LU δ = 0 := (mul_eq_zero.mp hcomb).resolve_left hpref_pos.ne'
    rw [hLU_zero, mul_zero, add_zero] at heq0 heq1
    exact Prod.ext ((mul_eq_zero.mp heq0).resolve_left hp₀_pos.ne')
      ((mul_eq_zero.mp heq1).resolve_left hp₁_pos.ne')
  obtain ⟨e, he⟩ := continuousLinearEquiv_of_injective_prod (L₀.prod L₁) hinj
  have hF_eq : HasStrictFDerivAt F (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p₀ := he ▸ hF_sfd
  let G : ℝ × ℝ → ℝ × ℝ := hF_eq.localInverse F e p₀; let dPair : ℝ → ℝ × ℝ := fun s ↦ (d₀ s, d₁ s)
  have hdPair_eq : dPair s₀ = F p₀ := Prod.ext hd₀_eq hd₁_eq
  have hdPair : HasDerivAt dPair (d₀', d₁') s₀ := hd₀.prodMk hd₁
  have hG_at : G (dPair s₀) = p₀ := by rw [hdPair_eq]; exact hF_eq.localInverse_apply_image
  have hG_deriv : HasDerivAt (fun s ↦ G (dPair s)) (e.symm (d₀', d₁')) s₀ :=
    (by rw [hdPair_eq]; exact hF_eq.to_localInverse.hasFDerivAt :
      HasFDerivAt G (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (dPair s₀)).comp_hasDerivAt s₀ hdPair
  let V : ℝ → Fin 2 → ℝ := fun s ↦ ![(G (dPair s)).1, (G (dPair s)).2]
  let U : ℝ → Fin 1 → ℝ := fun s _ ↦ M.switchingSpeed (V s 0) (V s 1)
  let uLast : ℝ → ℝ := fun s ↦ M.brakingSpeed (V s 1)
  have hV_s₀ : V s₀ = ![v₀, v₁] := by ext j; fin_cases j <;> simp [V, hG_at, p₀]
  have hV0_d : HasDerivAt (fun s ↦ V s 0) (e.symm (d₀', d₁')).1 s₀ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s₀ hG_deriv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [V])
  have hV1_d : HasDerivAt (fun s ↦ V s 1) (e.symm (d₀', d₁')).2 s₀ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s₀ hG_deriv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [V])
  have hU_d : HasDerivAt (fun s ↦ U s 0) (LU (e.symm (d₀', d₁'))) s₀ :=
    ((by rw [hG_at]; exact hU_sfd.hasFDerivAt :
      HasFDerivAt (fun p : ℝ × ℝ ↦ M.switchingSpeed p.1 p.2) LU (G (dPair s₀))).comp_hasDerivAt s₀
        hG_deriv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [U, V])
  have hu_d : HasDerivAt uLast (LB (e.symm (d₀', d₁'))) s₀ :=
    ((by rw [hG_at]; exact hu_sfd.hasFDerivAt :
      HasFDerivAt (fun p : ℝ × ℝ ↦ M.brakingSpeed p.2) LB (G (dPair s₀))).comp_hasDerivAt s₀
        hG_deriv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [uLast, V])
  have hev_inv : ∀ᶠ s in nhds s₀, F (G (dPair s)) = dPair s :=
    hdPair.continuousAt.eventually (by rw [hdPair_eq]; exact hF_eq.eventually_right_inverse)
  have hVUu : ∀ s, Up (G (dPair s)) = U s ∧ up (G (dPair s)) = uLast s :=
    fun s ↦ ⟨by ext; simp [Up, U, V], by simp [up, uLast, V]⟩
  refine ⟨V, U, uLast, ![(e.symm (d₀', d₁')).1, (e.symm (d₀', d₁')).2],
    fun _ ↦ LU (e.symm (d₀', d₁')), LB (e.symm (d₀', d₁')), hV_s₀, (fun _ ↦ rfl), (fun _ ↦ rfl),
    (fun j ↦ by fin_cases j; exacts [hV0_d, hV1_d]),
    (fun k ↦ by rw [show k = 0 from Fin.ext (by omega)]; exact hU_d), hu_d,
    hev_inv.mono (fun s hs ↦ by
      have h0 := congrArg Prod.fst hs; simp only [F, τ₀F, (hVUu s).1, (hVUu s).2] at h0; exact h0),
    hev_inv.mono (fun s hs ↦ by
      have h1 := congrArg Prod.snd hs; simp only [F, τ₁F, (hVUu s).1, (hVUu s).2] at h1; exact h1)⟩

/-- Differentiable local implicit-curve witness on `class385Train`: exhibits a 2-section
`TrackPartition 2`, strictly increasing timetable `gFix : Fin 3 → ℝ` (`gFix 0 = 0`), and
differentiable speed curves `s ↦ (V s, U s, uLast s)` around `s₀ = gFix 1` with distinct nominal
speeds `V s₀ = ![20, 30]`, positive speedhold lengths, optimal switching and braking speeds for all
`s`, local section time constraints `∀ᶠ s in nhds s₀`, and exact interior cost derivative
`class385Train.psi 30 - class385Train.psi 20 > 0`. -/
theorem class385Train_multiSection_curve_witness :
    ∃ (P : TrackPartition 2) (gFix : Fin 3 → ℝ)
      (V : ℝ → Fin 2 → ℝ) (U : ℝ → Fin 1 → ℝ) (uLast : ℝ → ℝ)
      (V' : Fin 2 → ℝ) (U' : Fin 1 → ℝ) (u' : ℝ),
      let modes : Fin 1 → Bool := fun _ ↦ true; let s₀ : ℝ := gFix 1
      StrictMono gFix ∧ gFix 0 = 0 ∧ V s₀ = ![20, 30] ∧
      (∀ s, U s 0 = class385Train.switchingSpeed (V s 0) (V s 1)) ∧
      (∀ s, uLast s = class385Train.brakingSpeed (V s 1)) ∧
      (∀ j : Fin 2, 0 < multiSectionHold P class385Train modes (V s₀) (U s₀) (uLast s₀) j) ∧
      (∀ j : Fin 2, HasDerivAt (fun s ↦ V s j) (V' j) s₀) ∧
      (∀ k : Fin 1, HasDerivAt (fun s ↦ U s k) (U' k) s₀) ∧ HasDerivAt uLast u' s₀ ∧
      (∀ j : Fin 2, ∀ᶠ s in nhds s₀,
        multiSectionTime P class385Train modes (V s) (U s) (uLast s) j =
          Function.update gFix 1 s j.succ - Function.update gFix 1 s j.castSucc) ∧
      HasDerivAt (fun s ↦ multiSectionCost P class385Train modes (V s) (U s) (uLast s))
        (class385Train.psi (V s₀ 1) - class385Train.psi (V s₀ 0)) s₀ ∧
      0 < class385Train.psi (V s₀ 1) - class385Train.psi (V s₀ 0) := by
  let P := class385TwoSectionTrack; let M := class385Train; let modes : Fin 1 → Bool := fun _ ↦ true
  let V₀ : Fin 2 → ℝ := ![20, 30]; let U₀ : Fin 1 → ℝ := fun _ ↦ M.switchingSpeed 20 30
  let u₀ : ℝ := M.brakingSpeed 30
  have hV_sup0 : (20 : ℝ) < M.vSup := lt_trans (by norm_num) class385Train_vSup_bounds.1
  have hV_sup1 : (30 : ℝ) < M.vSup := lt_trans (by norm_num) class385Train_vSup_bounds.1
  obtain ⟨hhold, htime_pos⟩ := class385TwoSectionTrack_twenty_thirty_pos
  let τ₀ := multiSectionTime P M modes V₀ U₀ u₀ 0; let τ₁ := multiSectionTime P M modes V₀ U₀ u₀ 1
  let gFix : Fin 3 → ℝ := ![0, τ₀, τ₀ + τ₁]
  have hg_sm : StrictMono gFix := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    fin_cases j <;> simpa [gFix] using htime_pos _
  let d₀ : ℝ → ℝ := fun s ↦ Function.update gFix 1 s 1 - Function.update gFix 1 s 0
  let d₁ : ℝ → ℝ := fun s ↦ Function.update gFix 1 s 2 - Function.update gFix 1 s 1
  obtain ⟨V, U, uLast, V', U', u', hVs₀, hU_all, hu_all, hVd, hUd, hud, htime0, htime1⟩ :=
    exists_class385Train_twoSection_implicit_curve P (v₀ := 20) (v₁ := 30) (s₀ := τ₀)
      (by norm_num) (by norm_num) hV_sup1 hhold
      (show d₀ τ₀ = τ₀ by simp [d₀, gFix]) (show d₁ τ₀ = τ₁ by simp [d₁, gFix])
      (by
        simpa [d₀] using (hasDerivAt_update_coord gFix 1 τ₀ 1).fun_sub
          (hasDerivAt_update_coord gFix 1 τ₀ 0))
      (by
        simpa [d₁] using (hasDerivAt_update_coord gFix 1 τ₀ 2).fun_sub
          (hasDerivAt_update_coord gFix 1 τ₀ 1))
  have hU_s₀ : U τ₀ = U₀ := by ext k; rw [show k = 0 from Fin.ext (by omega), hU_all, hVs₀]; rfl
  have hu_s₀ : uLast τ₀ = u₀ := by rw [hu_all, hVs₀]; rfl
  have htime_all : ∀ j : Fin 2, ∀ᶠ s in nhds τ₀,
      multiSectionTime P M modes (V s) (U s) (uLast s) j =
        Function.update gFix 1 s j.succ - Function.update gFix 1 s j.castSucc :=
    fun j ↦ by fin_cases j; exacts [htime0, htime1]
  have hcost_deriv := hasDerivAt_multiSectionCost_coord_interior (by omega) P M modes V U uLast
    gFix 0 V' U' hVd hUd hud (fun j ↦ by rw [hVs₀]; fin_cases j <;> norm_num)
    (fun j ↦ by rw [hVs₀]; fin_cases j <;> simp [hV_sup0, hV_sup1]) htime_all
    (fun k ↦ by rw [show k = 0 from Fin.ext (by omega)]; simpa using hU_all τ₀) (hu_all τ₀)
  refine ⟨P, gFix, V, U, uLast, V', U', u', hg_sm, rfl, hVs₀, hU_all, hu_all,
    fun j ↦ by change 0 < multiSectionHold P M modes (V τ₀) (U τ₀) (uLast τ₀) j
               rw [hVs₀, hU_s₀, hu_s₀]; exact hhold j,
    hVd, hUd, hud, htime_all, hcost_deriv, by
      change 0 < M.psi (V τ₀ 1) - M.psi (V τ₀ 0); rw [hVs₀]
      exact sub_pos.mpr (M.strictMonoOn_psi (by norm_num) (by norm_num) (by norm_num))⟩

end Class385Witness

end Papers.arxiv_2104_00135
