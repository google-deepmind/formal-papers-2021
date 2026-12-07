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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2104_00135.ConstantSpeedOpt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FinCases

/-!
# Tridiagonal Hessian Minors, Fleet Strict Convexity, and Stationary-Point Optimality

This module formalizes the single-train tridiagonal Hessian, its exact analytic identification with
the interior second partial derivatives of `trainConstSpeedCost`, its quadratic form and leading
principal minors, strict convexity of the multi-train constant-speed fleet cost on the feasible
timetable set, and the necessary and sufficient first-order optimality conditions from
`arXiv:2104.00135v4` under standard Lean axioms:

1. **Single-train curvature weights, tridiagonal Hessian, and principal minors**: concrete section
   curvature weights `sectionCurvatureWeight` (`sectionCurvatureWeight_pos`,
   `sectionCurvatureWeight_pos_davisResistance`), symmetric `(n - 1) × (n - 1)` tridiagonal Hessian
   `singleTrainHessian`, interior first and second partial derivative bridges
   `hasDerivAt_trainConstSpeedCost_signal` and
   `hasDerivAt_deriv_trainConstSpeedCost_eq_singleTrainHessian`, sum-of-squares quadratic form
   `dotProduct_mulVec_singleTrainHessian`, positive definiteness `posDef_singleTrainHessian`,
   leading principal submatrix `leadingMinor`, exact `r`-th leading principal minor determinant
   `det_leadingMinor`, positivity `det_leadingMinor_pos`, and upper-index counterexample
   `erratum1_minor_counterexample`.
2. **Fleet strict convexity and global optimality**: single-train convexity
   `convexOn_trainConstSpeedCost`, multi-train strict convexity `strictConvexOn_fleetConstSpeedCost`
   on `feasibleParamSet m n T`, stationary-point sufficiency
   `isMinOn_of_deriv_update_fleetConstSpeedCost_eq_zero`, exact `↔` optimality characterization
   `isMinOn_fleetConstSpeedCost_iff_deriv_eq_zero` (and explicit `ψ`-balance form
   `isMinOn_fleetConstSpeedCost_iff_psi_eq`), and uniqueness of stationary points
   `eq_of_deriv_update_fleetConstSpeedCost_eq_zero`.

## Main declarations

* `Papers.arxiv_2104_00135.sectionCurvatureWeight`, `sectionCurvatureWeight_pos`,
  `sectionCurvatureWeight_pos_davisResistance`, `singleTrainHessian`,
  `hasDerivAt_trainConstSpeedCost_signal`,
  `hasDerivAt_deriv_trainConstSpeedCost_eq_singleTrainHessian`,
  `dotProduct_mulVec_singleTrainHessian`, `posDef_singleTrainHessian`
* `Papers.arxiv_2104_00135.leadingMinor`, `det_leadingMinor`, `det_leadingMinor_pos`
* `Papers.arxiv_2104_00135.convexOn_trainConstSpeedCost`, `strictConvexOn_fleetConstSpeedCost`
* `Papers.arxiv_2104_00135.isMinOn_of_deriv_update_fleetConstSpeedCost_eq_zero`,
  `isMinOn_fleetConstSpeedCost_iff_deriv_eq_zero`, `isMinOn_fleetConstSpeedCost_iff_psi_eq`,
  `eq_of_deriv_update_fleetConstSpeedCost_eq_zero`

## Source correspondence

* `tsft_arxiv_20220616.tex` (`arXiv:2104.00135v4`):
  * §6, Eqs. (17), (19)–(20), and `P_i` / `det P_{i,r}` displays (lines 434–457):
    `sectionCurvatureWeight`, `sectionCurvatureWeight_pos`,
    `sectionCurvatureWeight_pos_davisResistance`, `singleTrainHessian`,
    `hasDerivAt_trainConstSpeedCost_signal`,
    `hasDerivAt_deriv_trainConstSpeedCost_eq_singleTrainHessian`,
    `dotProduct_mulVec_singleTrainHessian`, `posDef_singleTrainHessian`, `leadingMinor`,
    `det_leadingMinor`, `det_leadingMinor_pos`, `erratum1_minor_counterexample`,
    `convexOn_trainConstSpeedCost`, `strictConvexOn_fleetConstSpeedCost`,
    `isMinOn_of_deriv_update_fleetConstSpeedCost_eq_zero`,
    `isMinOn_fleetConstSpeedCost_iff_deriv_eq_zero`, `isMinOn_fleetConstSpeedCost_iff_psi_eq`,
    `eq_of_deriv_update_fleetConstSpeedCost_eq_zero`.

## Formalization Notes

* Section 6 (lines 444–456 of `arXiv:2104.00135v4`, `tsft_arxiv_20220616.tex`): the text writes
  `j = 1, …, n` and `P_i ∈ ℝ^{n × n}` on line 444 (rather than the `n - 1` free interior signal
  times `j = 1, …, n - 1` and `(n - 1) × (n - 1)` matrix `P_i`), and on line 456 writes the `r`-th
  leading principal minor of `P_i` as a sum over `r`-element subsets `S ⊆ {1, …, n}` rather than
  `S ⊆ {1, …, r + 1}`. For `n = 3` and `r = 1`, the `(1, 1)` entry is `β_1 + β_2` whereas summing
  over `1`-element subsets of `{1, 2, 3}` gives `β_1 + β_2 + β_3` (`erratum1_minor_counterexample`);
  the sharp identity over subsets of `Fin (r + 1)` is proved in `det_leadingMinor`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2104_00135

section ConstSpeedHessian

/-! ### Single-Train Tridiagonal Hessian, Principal Minors, and Positive Definiteness -/

/-- Concrete section curvature weight $\beta_j = W_j \psi'(W_j) / (g_{j+1} - g_j)$ of a single
train's constant-speed cost on section `j` under signal timetable `g : Fin (n + 1) → ℝ`. -/
noncomputable def sectionCurvatureWeight {n : ℕ} (P : TrackPartition n) (R : TrainResistance)
    (g : Fin (n + 1) → ℝ) (j : Fin n) : ℝ :=
  let W := P.sectionLength j / (g j.succ - g j.castSucc)
  W * deriv R.psi W / (g j.succ - g j.castSucc)

/-- Unfolding lemma for `sectionCurvatureWeight`. -/
theorem sectionCurvatureWeight_def {n : ℕ} (P : TrackPartition n) (R : TrainResistance)
    (g : Fin (n + 1) → ℝ) (j : Fin n) :
    sectionCurvatureWeight P R g j =
      (P.sectionLength j / (g j.succ - g j.castSucc)) *
        deriv R.psi (P.sectionLength j / (g j.succ - g j.castSucc)) /
        (g j.succ - g j.castSucc) := by rfl

/-- Strict positivity of `sectionCurvatureWeight P R g j` whenever `g` is strictly increasing and
`deriv R.psi` is strictly positive at the section speed `W_j`. -/
theorem sectionCurvatureWeight_pos {n : ℕ} (P : TrackPartition n) (R : TrainResistance)
    {g : Fin (n + 1) → ℝ} (hg : StrictMono g) {j : Fin n}
    (hpsi : 0 < deriv R.psi (P.sectionLength j / (g j.succ - g j.castSucc))) :
    0 < sectionCurvatureWeight P R g j := by
  have hdur : 0 < g j.succ - g j.castSucc := sub_pos.mpr (hg Fin.castSucc_lt_succ)
  have hW : 0 < P.sectionLength j / (g j.succ - g j.castSucc) :=
    div_pos (P.sectionLength_pos j) hdur
  rw [sectionCurvatureWeight_def P R]
  exact div_pos (mul_pos hW hpsi) hdur

private lemma hasDerivAt_davisResistance_psi (r₀ r₁ r₂ : ℝ) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 < r₂) (v : ℝ) :
    HasDerivAt (davisResistance r₀ r₁ r₂ hr₀ hr₁ hr₂).psi (2 * r₁ * v + 6 * r₂ * v ^ 2) v := by
  have hfun : (davisResistance r₀ r₁ r₂ hr₀ hr₁ hr₂).psi =
      fun w ↦ r₁ * w ^ 2 + (2 * r₂) * w ^ 3 := by
    ext w; rw [davisResistance_psi]; ring
  rw [hfun]
  have h1 := (hasDerivAt_pow 2 v).const_mul r₁
  have h2 := (hasDerivAt_pow 3 v).const_mul (2 * r₂)
  refine (h1.fun_add h2).congr_deriv ?_
  ring

/-- Unconditional strict positivity of `sectionCurvatureWeight` for any quadratic Davis resistance
`davisResistance r₀ r₁ r₂ hr₀ hr₁ hr₂` and strictly increasing signal schedule `g`. -/
theorem sectionCurvatureWeight_pos_davisResistance {n : ℕ} (P : TrackPartition n)
    (r₀ r₁ r₂ : ℝ) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂)
    {g : Fin (n + 1) → ℝ} (hg : StrictMono g) (j : Fin n) :
    0 < sectionCurvatureWeight P (davisResistance r₀ r₁ r₂ hr₀ hr₁ hr₂) g j := by
  refine sectionCurvatureWeight_pos P _ hg ?_
  have hdur : 0 < g j.succ - g j.castSucc := sub_pos.mpr (hg Fin.castSucc_lt_succ)
  have hW : 0 < P.sectionLength j / (g j.succ - g j.castSucc) :=
    div_pos (P.sectionLength_pos j) hdur
  rw [(hasDerivAt_davisResistance_psi r₀ r₁ r₂ hr₀ hr₁ hr₂ _).deriv]
  have h1 : 0 ≤ 2 * r₁ * (P.sectionLength j / (g j.succ - g j.castSucc)) := by positivity
  have h2 : 0 < 6 * r₂ * (P.sectionLength j / (g j.succ - g j.castSucc)) ^ 2 := by positivity
  linarith

/-- Symmetric `(n - 1) × (n - 1)` tridiagonal Hessian matrix `P_i` of `trainConstSpeedCost` with
respect to the `n - 1` interior signal times, built from section curvature weights
`β : Fin n → ℝ`. -/
def singleTrainHessian {n : ℕ} (β : Fin n → ℝ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun k ℓ ↦
    if k = ℓ then β ⟨k.val, by omega⟩ + β ⟨k.val + 1, by omega⟩
    else if k.val + 1 = ℓ.val then -β ⟨k.val + 1, by omega⟩
    else if ℓ.val + 1 = k.val then -β ⟨ℓ.val + 1, by omega⟩
    else 0

/-- Entry unfolding lemma for `singleTrainHessian`. -/
theorem singleTrainHessian_apply {n : ℕ} (β : Fin n → ℝ) (k ℓ : Fin (n - 1)) :
    singleTrainHessian β k ℓ =
      if k = ℓ then β ⟨k.val, by omega⟩ + β ⟨k.val + 1, by omega⟩
      else if k.val + 1 = ℓ.val then -β ⟨k.val + 1, by omega⟩
      else if ℓ.val + 1 = k.val then -β ⟨ℓ.val + 1, by omega⟩
      else 0 := by rfl

/-- Exact interior first partial derivative of `trainConstSpeedCost P R` with respect to interior
signal time `g_{k+1}` (`2 ≤ n`, `StrictMono g`, `k : Fin (n - 1)`):
`∂L / ∂g_{k+1} = ψ(W_{k+1}) - ψ(W_k)`. -/
theorem hasDerivAt_trainConstSpeedCost_signal {n : ℕ} (P : TrackPartition n)
    (R : TrainResistance) (hn : 2 ≤ n) {g : Fin (n + 1) → ℝ} (hg : StrictMono g)
    (k : Fin (n - 1)) :
    HasDerivAt
      (fun s ↦ trainConstSpeedCost P R (Function.update g ⟨k.val + 1, by omega⟩ s))
      (R.psi (P.sectionLength ⟨k.val + 1, by omega⟩ /
          (g ⟨k.val + 2, by omega⟩ - g ⟨k.val + 1, by omega⟩)) -
        R.psi (P.sectionLength ⟨k.val, by omega⟩ /
          (g ⟨k.val + 1, by omega⟩ - g ⟨k.val, by omega⟩)))
      (g ⟨k.val + 1, by omega⟩) := by
  let idx : Fin (n + 1) := ⟨k.val + 1, by omega⟩
  let j₀ : Fin n := ⟨k.val, by omega⟩
  let j₁ : Fin n := ⟨k.val + 1, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := fun h ↦ absurd (congrArg Fin.val h) (by simp [j₀, j₁])
  let d : Fin n → ℝ := fun j ↦
    if j = j₁ then R.psi (P.sectionLength j₁ / (g j₁.succ - g j₁.castSucc))
    else if j = j₀ then -R.psi (P.sectionLength j₀ / (g j₀.succ - g j₀.castSucc))
    else 0
  have hd_sum : ∑ j : Fin n, d j =
      R.psi (P.sectionLength j₁ / (g j₁.succ - g j₁.castSucc)) -
        R.psi (P.sectionLength j₀ / (g j₀.succ - g j₀.castSucc)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj₀₁, Finset.mem_univ j₀⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j₁).erase j₀, d j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [d, (Finset.mem_erase.mp hj).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1]
    rw [hrest, add_zero]
    simp only [d, ↓reduceIte, hj₀₁]
    ring
  have htarget :
      R.psi (P.sectionLength ⟨k.val + 1, by omega⟩ /
          (g ⟨k.val + 2, by omega⟩ - g ⟨k.val + 1, by omega⟩)) -
        R.psi (P.sectionLength ⟨k.val, by omega⟩ /
          (g ⟨k.val + 1, by omega⟩ - g ⟨k.val, by omega⟩)) =
      ∑ j : Fin n, d j := by
    rw [hd_sum]
    have hj₁_s : j₁.succ = ⟨k.val + 2, by omega⟩ := by ext; simp [j₁]
    have hj₁_c : j₁.castSucc = ⟨k.val + 1, by omega⟩ := rfl
    have hj₀_s : j₀.succ = ⟨k.val + 1, by omega⟩ := rfl
    have hj₀_c : j₀.castSucc = ⟨k.val, by omega⟩ := rfl
    rw [hj₁_s, hj₁_c, hj₀_s, hj₀_c]
  rw [htarget]
  simp only [trainConstSpeedCost_def]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  by_cases hj1 : j = j₁
  · subst hj1
    simp only [d, ↓reduceIte]
    have hcs : j₁.castSucc = idx := rfl
    have hs_ne : j₁.succ ≠ idx := fun h ↦ by have := congrArg Fin.val h; simp [j₁, idx] at this
    have hfun : (fun s ↦ R.resistance (P.sectionLength j₁ /
          (Function.update g idx s j₁.succ - Function.update g idx s j₁.castSucc)) *
          P.sectionLength j₁) =
        fun s ↦ R.resistance (P.sectionLength j₁ / (g j₁.succ - s)) * P.sectionLength j₁ := by
      ext s; rw [hcs, Function.update_self, Function.update_of_ne hs_ne]
    rw [hfun]
    have hdur : 0 < g j₁.succ - g idx := hcs ▸ sub_pos.mpr (hg Fin.castSucc_lt_succ)
    have hlin : HasDerivAt (fun s : ℝ ↦ g j₁.succ - s) (-1) (g idx) := by
      simpa using (hasDerivAt_id (g idx)).const_sub (g j₁.succ)
    have hcomp := (hasDerivAt_sectionCost R (P.sectionLength_pos j₁) hdur).comp (g idx) hlin
    change HasDerivAt (fun s ↦ R.resistance (P.sectionLength j₁ / (g j₁.succ - s)) *
      P.sectionLength j₁) _ (g idx) at hcomp
    refine hcomp.congr_deriv ?_
    rw [← hcs]; ring
  · by_cases hj0 : j = j₀
    · subst hj0
      simp only [d, hj1, ↓reduceIte]
      have hs_eq : j₀.succ = idx := rfl
      have hcs_ne : j₀.castSucc ≠ idx := fun h ↦ by
        have := congrArg Fin.val h; simp [j₀, idx] at this
      have hfun : (fun s ↦ R.resistance (P.sectionLength j₀ /
            (Function.update g idx s j₀.succ - Function.update g idx s j₀.castSucc)) *
            P.sectionLength j₀) =
          fun s ↦ R.resistance (P.sectionLength j₀ / (s - g j₀.castSucc)) *
            P.sectionLength j₀ := by
        ext s; rw [hs_eq, Function.update_self, Function.update_of_ne hcs_ne]
      rw [hfun]
      have hdur : 0 < g idx - g j₀.castSucc := hs_eq ▸ sub_pos.mpr (hg Fin.castSucc_lt_succ)
      have hlin : HasDerivAt (fun s : ℝ ↦ s - g j₀.castSucc) 1 (g idx) := by
        simpa using (hasDerivAt_id (g idx)).sub_const (g j₀.castSucc)
      have hcomp := (hasDerivAt_sectionCost R (P.sectionLength_pos j₀) hdur).comp (g idx) hlin
      change HasDerivAt (fun s ↦ R.resistance (P.sectionLength j₀ / (s - g j₀.castSucc)) *
        P.sectionLength j₀) _ (g idx) at hcomp
      refine hcomp.congr_deriv ?_
      rw [← hs_eq]; ring
    · simp only [d, hj1, hj0, ↓reduceIte]
      have hs_ne : j.succ ≠ idx := fun h ↦
        hj0 (Fin.ext (by have := congrArg Fin.val h; simp [idx] at this; omega))
      have hcs_ne : j.castSucc ≠ idx := fun h ↦
        hj1 (Fin.ext (by have := congrArg Fin.val h; simp [j₁, idx] at this ⊢; omega))
      have hfun : (fun s ↦ R.resistance (P.sectionLength j /
            (Function.update g idx s j.succ - Function.update g idx s j.castSucc)) *
            P.sectionLength j) =
          fun _ ↦ R.resistance (P.sectionLength j / (g j.succ - g j.castSucc)) *
            P.sectionLength j := by
        ext s; rw [Function.update_of_ne hs_ne, Function.update_of_ne hcs_ne]
      rw [hfun]
      exact hasDerivAt_const (g idx) _

private lemma hasDerivAt_psi_section_right {n : ℕ} (P : TrackPartition n) (R : TrainResistance)
    {g : Fin (n + 1) → ℝ} (hg : StrictMono g) (j : Fin n)
    (hpsi : DifferentiableAt ℝ R.psi (P.sectionLength j / (g j.succ - g j.castSucc))) :
    HasDerivAt (fun s ↦ R.psi (P.sectionLength j / (s - g j.castSucc)))
      (-sectionCurvatureWeight P R g j) (g j.succ) := by
  have hdur : 0 < g j.succ - g j.castSucc := sub_pos.mpr (hg Fin.castSucc_lt_succ)
  have hbase := hasDerivAt_psi_div R (P.sectionLength j) hdur hpsi
  have hlin : HasDerivAt (fun s : ℝ ↦ s - g j.castSucc) 1 (g j.succ) := by
    simpa using (hasDerivAt_id (g j.succ)).sub_const (g j.castSucc)
  have hcomp := hbase.comp (g j.succ) hlin
  change HasDerivAt (fun s ↦ R.psi (P.sectionLength j / (s - g j.castSucc))) _ (g j.succ) at hcomp
  refine hcomp.congr_deriv ?_
  rw [sectionCurvatureWeight_def]; ring

private lemma hasDerivAt_psi_section_left {n : ℕ} (P : TrackPartition n) (R : TrainResistance)
    {g : Fin (n + 1) → ℝ} (hg : StrictMono g) (j : Fin n)
    (hpsi : DifferentiableAt ℝ R.psi (P.sectionLength j / (g j.succ - g j.castSucc))) :
    HasDerivAt (fun s ↦ R.psi (P.sectionLength j / (g j.succ - s)))
      (sectionCurvatureWeight P R g j) (g j.castSucc) := by
  have hdur : 0 < g j.succ - g j.castSucc := sub_pos.mpr (hg Fin.castSucc_lt_succ)
  have hbase := hasDerivAt_psi_div R (P.sectionLength j) hdur hpsi
  have hlin : HasDerivAt (fun s : ℝ ↦ g j.succ - s) (-1) (g j.castSucc) := by
    simpa using (hasDerivAt_id (g j.castSucc)).const_sub (g j.succ)
  have hcomp := hbase.comp (g j.castSucc) hlin
  change HasDerivAt (fun s ↦ R.psi (P.sectionLength j / (g j.succ - s))) _ (g j.castSucc) at hcomp
  refine hcomp.congr_deriv ?_
  rw [sectionCurvatureWeight_def]; ring

/-- Unified Hessian bridge theorem: for `2 ≤ n`, any strictly increasing signal schedule
`g : Fin (n + 1) → ℝ`, and all interior signal indices `k ℓ : Fin (n - 1)`, the `(k, ℓ)`-th
interior second partial derivative of `trainConstSpeedCost P R` equals
`singleTrainHessian (sectionCurvatureWeight P R g) k ℓ`. -/
theorem hasDerivAt_deriv_trainConstSpeedCost_eq_singleTrainHessian {n : ℕ}
    (P : TrackPartition n) (R : TrainResistance) (hn : 2 ≤ n) {g : Fin (n + 1) → ℝ}
    (hg : StrictMono g) (k ℓ : Fin (n - 1))
    (hpsi : ∀ j : Fin n,
      DifferentiableAt ℝ R.psi (P.sectionLength j / (g j.succ - g j.castSucc))) :
    HasDerivAt
      (fun s ↦ deriv (fun u ↦ trainConstSpeedCost P R
        (Function.update (Function.update g ⟨ℓ.val + 1, by omega⟩ s) ⟨k.val + 1, by omega⟩ u))
        (Function.update g ⟨ℓ.val + 1, by omega⟩ s ⟨k.val + 1, by omega⟩))
      (singleTrainHessian (sectionCurvatureWeight P R g) k ℓ)
      (g ⟨ℓ.val + 1, by omega⟩) := by
  let idxℓ : Fin (n + 1) := ⟨ℓ.val + 1, by omega⟩
  let j₀ : Fin n := ⟨k.val, by omega⟩
  let j₁ : Fin n := ⟨k.val + 1, by omega⟩
  have hj₁_s : j₁.succ = ⟨k.val + 2, by omega⟩ := by ext; simp [j₁]
  have hj₁_c : j₁.castSucc = ⟨k.val + 1, by omega⟩ := rfl
  have hj₀_s : j₀.succ = ⟨k.val + 1, by omega⟩ := rfl
  have hj₀_c : j₀.castSucc = ⟨k.val, by omega⟩ := rfl
  have hopen : IsOpen {g' : Fin (n + 1) → ℝ | StrictMono g'} := by
    have heq : {g' : Fin (n + 1) → ℝ | StrictMono g'} =
        ⋂ j : Fin n, {g' : Fin (n + 1) → ℝ | g' j.castSucc < g' j.succ} := by
      ext g'; simp [Fin.strictMono_iff_lt_succ]
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (continuous_apply _) (continuous_apply _)
  have hcont : Continuous (fun s : ℝ ↦ Function.update g idxℓ s) :=
    continuous_pi fun r ↦ by
      by_cases hr : r = idxℓ
      · subst hr; simp [continuous_id']
      · simp [hr, continuous_const]
  have hnhds : {s : ℝ | StrictMono (Function.update g idxℓ s)} ∈ nhds (g idxℓ) :=
    (hopen.preimage hcont).mem_nhds (by simpa [Function.update_eq_self] using hg)
  have hev :
      (fun s ↦ deriv (fun u ↦ trainConstSpeedCost P R
        (Function.update (Function.update g idxℓ s) ⟨k.val + 1, by omega⟩ u))
        (Function.update g idxℓ s ⟨k.val + 1, by omega⟩)) =ᶠ[nhds (g idxℓ)]
      fun s ↦
        R.psi (P.sectionLength j₁ /
            (Function.update g idxℓ s j₁.succ - Function.update g idxℓ s j₁.castSucc)) -
          R.psi (P.sectionLength j₀ /
            (Function.update g idxℓ s j₀.succ - Function.update g idxℓ s j₀.castSucc)) := by
    filter_upwards [hnhds] with s hs
    rw [(hasDerivAt_trainConstSpeedCost_signal P R hn hs k).deriv,
      hj₁_s, hj₁_c, hj₀_s, hj₀_c]
  change HasDerivAt
    (fun s ↦ deriv (fun u ↦ trainConstSpeedCost P R
      (Function.update (Function.update g idxℓ s) ⟨k.val + 1, by omega⟩ u))
      (Function.update g idxℓ s ⟨k.val + 1, by omega⟩))
    _ (g idxℓ)
  rw [Filter.EventuallyEq.hasDerivAt_iff hev, singleTrainHessian_apply]
  by_cases hkℓ : k = ℓ
  · subst hkℓ
    have hc1 : j₁.castSucc = idxℓ := rfl
    have hs1 : j₁.succ ≠ idxℓ := fun h ↦ by have := congrArg Fin.val h; simp [j₁, idxℓ] at this
    have hs0 : j₀.succ = idxℓ := rfl
    have hc0 : j₀.castSucc ≠ idxℓ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, idxℓ] at this
    have hf : (fun s ↦ R.psi (P.sectionLength j₁ /
            (Function.update g idxℓ s j₁.succ - Function.update g idxℓ s j₁.castSucc)) -
          R.psi (P.sectionLength j₀ /
            (Function.update g idxℓ s j₀.succ - Function.update g idxℓ s j₀.castSucc))) =
        fun s ↦ R.psi (P.sectionLength j₁ / (g j₁.succ - s)) -
          R.psi (P.sectionLength j₀ / (s - g j₀.castSucc)) := by
      ext s
      rw [hc1, hs0, Function.update_self, Function.update_of_ne hs1, Function.update_of_ne hc0]
    rw [hf]
    have hd1 := hc1 ▸ hasDerivAt_psi_section_left P R hg j₁ (hpsi j₁)
    have hd2 := hs0 ▸ hasDerivAt_psi_section_right P R hg j₀ (hpsi j₀)
    refine (hd1.fun_sub hd2).congr_deriv ?_
    simp only [↓reduceIte, j₀, j₁]
    ring
  · by_cases h1 : k.val + 1 = ℓ.val
    · have hs1 : j₁.succ = idxℓ := by ext; simp [j₁, idxℓ, h1]
      have hc1 : j₁.castSucc ≠ idxℓ := fun h ↦ hkℓ (Fin.ext (by
        have := congrArg Fin.val h; simp [j₁, idxℓ] at this; omega))
      have hs0 : j₀.succ ≠ idxℓ := hc1
      have hc0 : j₀.castSucc ≠ idxℓ := fun h ↦ by
        have := congrArg Fin.val h; simp [j₀, idxℓ] at this; omega
      have hf : (fun s ↦ R.psi (P.sectionLength j₁ /
              (Function.update g idxℓ s j₁.succ - Function.update g idxℓ s j₁.castSucc)) -
            R.psi (P.sectionLength j₀ /
              (Function.update g idxℓ s j₀.succ - Function.update g idxℓ s j₀.castSucc))) =
          fun s ↦ R.psi (P.sectionLength j₁ / (s - g j₁.castSucc)) -
            R.psi (P.sectionLength j₀ / (g j₀.succ - g j₀.castSucc)) := by
        ext s
        rw [hs1, Function.update_self, Function.update_of_ne hc1, Function.update_of_ne hs0,
          Function.update_of_ne hc0]
      rw [hf]
      have hd1 := hs1 ▸ hasDerivAt_psi_section_right P R hg j₁ (hpsi j₁)
      have hd2 := hasDerivAt_const (g idxℓ)
        (R.psi (P.sectionLength j₀ / (g j₀.succ - g j₀.castSucc)))
      refine (hd1.fun_sub hd2).congr_deriv ?_
      simp [hkℓ, h1, j₁]
    · by_cases h2 : ℓ.val + 1 = k.val
      · have hs1 : j₁.succ ≠ idxℓ := fun h ↦ by
          have := congrArg Fin.val h; simp [j₁, idxℓ] at this; omega
        have hc1 : j₁.castSucc ≠ idxℓ := fun h ↦ hkℓ (Fin.ext (by
          have := congrArg Fin.val h; simp [j₁, idxℓ] at this; omega))
        have hs0 : j₀.succ ≠ idxℓ := hc1
        have hc0 : j₀.castSucc = idxℓ := by ext; simp [j₀, idxℓ, h2]
        have hf : (fun s ↦ R.psi (P.sectionLength j₁ /
                (Function.update g idxℓ s j₁.succ - Function.update g idxℓ s j₁.castSucc)) -
              R.psi (P.sectionLength j₀ /
                (Function.update g idxℓ s j₀.succ - Function.update g idxℓ s j₀.castSucc))) =
            fun s ↦ R.psi (P.sectionLength j₁ / (g j₁.succ - g j₁.castSucc)) -
              R.psi (P.sectionLength j₀ / (g j₀.succ - s)) := by
          ext s
          rw [hc0, Function.update_self, Function.update_of_ne hs1, Function.update_of_ne hc1,
            Function.update_of_ne hs0]
        rw [hf]
        have hd1 := hasDerivAt_const (g idxℓ)
          (R.psi (P.sectionLength j₁ / (g j₁.succ - g j₁.castSucc)))
        have hd2 := hc0 ▸ hasDerivAt_psi_section_left P R hg j₀ (hpsi j₀)
        refine (hd1.fun_sub hd2).congr_deriv ?_
        have hj₀_eq : j₀ = ⟨ℓ.val + 1, by omega⟩ := Fin.ext h2.symm
        simp [hkℓ, h1, h2, hj₀_eq]
      · have hkℓ_val : k.val ≠ ℓ.val := fun h ↦ hkℓ (Fin.ext h)
        have hs1 : j₁.succ ≠ idxℓ := fun h ↦ h1 (by
          have := congrArg Fin.val h; simp [j₁, idxℓ] at this; omega)
        have hc1 : j₁.castSucc ≠ idxℓ := fun h ↦ hkℓ_val (by
          have := congrArg Fin.val h; simp [j₁, idxℓ] at this; omega)
        have hs0 : j₀.succ ≠ idxℓ := hc1
        have hc0 : j₀.castSucc ≠ idxℓ := fun h ↦ h2 (by
          have := congrArg Fin.val h; simp [j₀, idxℓ] at this; omega)
        have hf : (fun s ↦ R.psi (P.sectionLength j₁ /
                (Function.update g idxℓ s j₁.succ - Function.update g idxℓ s j₁.castSucc)) -
              R.psi (P.sectionLength j₀ /
                (Function.update g idxℓ s j₀.succ - Function.update g idxℓ s j₀.castSucc))) =
            fun _ ↦ R.psi (P.sectionLength j₁ / (g j₁.succ - g j₁.castSucc)) -
              R.psi (P.sectionLength j₀ / (g j₀.succ - g j₀.castSucc)) := by
          ext s
          rw [Function.update_of_ne hs1, Function.update_of_ne hc1, Function.update_of_ne hs0,
            Function.update_of_ne hc0]
        rw [hf]
        have hd := hasDerivAt_const (g idxℓ)
          (R.psi (P.sectionLength j₁ / (g j₁.succ - g j₁.castSucc)) -
            R.psi (P.sectionLength j₀ / (g j₀.succ - g j₀.castSucc)))
        refine hd.congr_deriv ?_
        simp [hkℓ, h1, h2]

private def tridiagMat (m : ℕ) (β : Fin (m + 1) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun k ℓ ↦
    if k = ℓ then β ⟨k.val, by omega⟩ + β ⟨k.val + 1, by omega⟩
    else if k.val + 1 = ℓ.val then -β ⟨k.val + 1, by omega⟩
    else if ℓ.val + 1 = k.val then -β ⟨ℓ.val + 1, by omega⟩
    else 0

private lemma dotProduct_mulVec_tridiagMat :
    ∀ (d : ℕ) (β : Fin (d + 2) → ℝ) (x : Fin (d + 1) → ℝ),
      x ⬝ᵥ (tridiagMat (d + 1) β *ᵥ x) =
        β 0 * (x 0) ^ 2 +
          (∑ k : Fin d,
            β ⟨k.val + 1, by omega⟩ * (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) ^ 2) +
          β (Fin.last (d + 1)) * (x (Fin.last d)) ^ 2
  | 0, β, x => by
    dsimp only [dotProduct, Matrix.mulVec]
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_zero]
    simp only [tridiagMat, Matrix.of_apply, ↓reduceIte, add_zero]
    change x 0 * ((β 0 + β 1) * x 0) = β 0 * (x 0) ^ 2 + β 1 * (x 0) ^ 2
    ring
  | d + 1, β, x => by
    let β' : Fin (d + 2) → ℝ := fun j ↦ β j.castSucc
    let x' : Fin (d + 1) → ℝ := fun k ↦ x k.castSucc
    have ih := dotProduct_mulVec_tridiagMat d β' x'
    simp only [dotProduct, Matrix.mulVec] at ih ⊢
    rw [Fin.sum_univ_castSucc]
    have hrow_cast (k : Fin (d + 1)) :
        (∑ j : Fin (d + 2), tridiagMat (d + 2) β k.castSucc j * x j) =
          (∑ j : Fin (d + 1), tridiagMat (d + 1) β' k j * x' j) +
            if k = Fin.last d then -β ⟨d + 1, by omega⟩ * x (Fin.last (d + 1)) else 0 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [tridiagMat, Matrix.of_apply, Fin.castSucc_inj, Fin.val_castSucc, β', x']
        rfl
      · simp only [tridiagMat, Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
        have hne : k.castSucc ≠ Fin.last (d + 1) := (Fin.castSucc_lt_last k).ne
        have hnot2 : ¬(d + 1 + 1 = k.val) := by omega
        by_cases hklast : k = Fin.last d
        · subst hklast
          simp [hne]
        · have hklt : k.val < d :=
            lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) fun h ↦ hklast (Fin.ext h)
          simp [hklast, hne, show k.val ≠ d by omega, hnot2]
    have hrow_last :
        (∑ j : Fin (d + 2), tridiagMat (d + 2) β (Fin.last (d + 1)) j * x j) =
          -β ⟨d + 1, by omega⟩ * x' (Fin.last d) +
            (β ⟨d + 1, by omega⟩ + β (Fin.last (d + 2))) * x (Fin.last (d + 1)) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last d))]
        have hrest :
            ∑ j ∈ Finset.univ.erase (Fin.last d),
              tridiagMat (d + 2) β (Fin.last (d + 1)) j.castSucc * x j.castSucc = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjne : j ≠ Fin.last d := (Finset.mem_erase.mp hj).1
          have hjlt : j.val < d :=
            lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun h ↦ hjne (Fin.ext h)
          have hne : Fin.last (d + 1) ≠ j.castSucc := (Fin.castSucc_lt_last j).ne.symm
          simp only [tridiagMat, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
          have h1 : ¬(d + 1 + 1 = j.val) := by omega
          simp [hne, h1, show j.val ≠ d by omega]
        rw [hrest, add_zero]
        have hne : Fin.last (d + 1) ≠ (Fin.last d).castSucc :=
          (Fin.castSucc_lt_last (Fin.last d)).ne.symm
        simp only [tridiagMat, Matrix.of_apply, Fin.val_last, Fin.val_castSucc, hne, ↓reduceIte]
        have h1 : ¬(d + 1 + 1 = d) := by omega
        simp [h1, x']
      · simp only [tridiagMat, Matrix.of_apply, ↓reduceIte, Fin.val_last]
        congr 2
    have hsum_cast :
        (∑ i : Fin (d + 1), x i.castSucc * ∑ j : Fin (d + 2),
            tridiagMat (d + 2) β i.castSucc j * x j) =
          (∑ i : Fin (d + 1), x' i * ∑ j : Fin (d + 1), tridiagMat (d + 1) β' i j * x' j) +
            x' (Fin.last d) * (-β ⟨d + 1, by omega⟩ * x (Fin.last (d + 1))) := by
      simp_rw [hrow_cast, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last d))]
      simp only [↓reduceIte, x']
      have hzero :
          ∑ i ∈ Finset.univ.erase (Fin.last d),
            x i.castSucc *
              (if i = Fin.last d then -β ⟨d + 1, by omega⟩ * x (Fin.last (d + 1)) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
      rw [hzero, add_zero]
    rw [hsum_cast, hrow_last, ih]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have h0_β : β' 0 = β 0 := rfl
    have h0_x : x' 0 = x 0 := rfl
    have hlast_β : β' (Fin.last (d + 1)) = β ⟨d + 1, by omega⟩ := rfl
    have hmid_eq :
        (∑ k : Fin d,
            β' ⟨k.val + 1, by omega⟩ * (x' ⟨k.val + 1, by omega⟩ - x' ⟨k.val, by omega⟩) ^ 2) =
          ∑ i : Fin d,
            β ⟨i.castSucc.val + 1, by omega⟩ *
              (x ⟨i.castSucc.val + 1, by omega⟩ - x ⟨i.castSucc.val, by omega⟩) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ rfl
    have hx_last1 : (⟨(Fin.last d).val + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) := by
      ext; simp
    have hx_last0 : x ⟨(Fin.last d).val, by omega⟩ = x' (Fin.last d) := rfl
    have hβ_last : β ⟨(Fin.last d).val + 1, by omega⟩ = β ⟨d + 1, by omega⟩ := by
      congr 1
    rw [h0_β, h0_x, hlast_β, hmid_eq, hx_last1, hx_last0, hβ_last]
    ring

/-- Exact sum-of-squares quadratic form of `singleTrainHessian β`:
`x ⬝ᵥ (singleTrainHessian β *ᵥ x) = β 0 * (x 0)^2 +`
`(∑ k : Fin (n - 2), β (k + 1) * (x (k + 1) - x k)^2) + β (n - 1) * (x (n - 2))^2`. -/
theorem dotProduct_mulVec_singleTrainHessian {n : ℕ} (hn : 2 ≤ n) (β : Fin n → ℝ)
    (x : Fin (n - 1) → ℝ) :
    x ⬝ᵥ (singleTrainHessian β *ᵥ x) =
      β ⟨0, by omega⟩ * (x ⟨0, by omega⟩) ^ 2 +
        (∑ k : Fin (n - 2),
          β ⟨k.val + 1, by omega⟩ * (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) ^ 2) +
        β ⟨n - 1, by omega⟩ * (x ⟨n - 2, by omega⟩) ^ 2 := by
  let d : ℕ := n - 2
  let βd : Fin (d + 2) → ℝ := fun j ↦ β ⟨j.val, by omega⟩
  let xd : Fin (d + 1) → ℝ := fun k ↦ x ⟨k.val, by omega⟩
  have hbase := dotProduct_mulVec_tridiagMat d βd xd
  let eqv : Fin (d + 1) ≃ Fin (n - 1) := finCongr (by omega)
  have hlhs : x ⬝ᵥ (singleTrainHessian β *ᵥ x) = xd ⬝ᵥ (tridiagMat (d + 1) βd *ᵥ xd) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    congr 1
    simp only [singleTrainHessian, tridiagMat, Matrix.of_apply, eqv.injective.eq_iff, βd]
    rfl
  have h1 : βd 0 * xd 0 ^ 2 = β ⟨0, by omega⟩ * x ⟨0, by omega⟩ ^ 2 := rfl
  have h2 : βd (Fin.last (d + 1)) * xd (Fin.last d) ^ 2 =
      β ⟨n - 1, by omega⟩ * x ⟨n - 2, by omega⟩ ^ 2 := by
    have hb : βd (Fin.last (d + 1)) = β ⟨n - 1, by omega⟩ :=
      congrArg β (Fin.ext (by simp [d]; omega))
    have hx : xd (Fin.last d) = x ⟨n - 2, by omega⟩ := rfl
    rw [hb, hx]
  rw [hlhs, hbase, h1, h2]

/-- `singleTrainHessian β` is positive definite whenever `2 ≤ n` and every `β j > 0`. -/
theorem posDef_singleTrainHessian {n : ℕ} (hn : 2 ≤ n) {β : Fin n → ℝ}
    (hβ : ∀ j : Fin n, 0 < β j) : (singleTrainHessian β).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext k ℓ
    simp only [Matrix.conjTranspose_apply, star_trivial, singleTrainHessian, Matrix.of_apply]
    by_cases hkl : k = ℓ
    · subst hkl; simp
    · have hlk : ℓ ≠ k := Ne.symm hkl
      by_cases h1 : k.val + 1 = ℓ.val
      · have h2 : ¬(ℓ.val + 1 = k.val) := by omega
        simp [hkl, hlk, h1, h2]
      · by_cases h2 : ℓ.val + 1 = k.val
        · simp [hkl, hlk, h1, h2]
        · simp [hkl, hlk, h1, h2]
  · simp only [star_trivial, dotProduct_mulVec_singleTrainHessian hn β x]
    have hnonneg0 : 0 ≤ β ⟨0, by omega⟩ * (x ⟨0, by omega⟩) ^ 2 :=
      mul_nonneg (hβ _).le (sq_nonneg _)
    have hnonneg_mid : 0 ≤ ∑ k : Fin (n - 2),
        β ⟨k.val + 1, by omega⟩ * (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hβ _).le (sq_nonneg _)
    have hnonneg_last : 0 ≤ β ⟨n - 1, by omega⟩ * (x ⟨n - 2, by omega⟩) ^ 2 :=
      mul_nonneg (hβ _).le (sq_nonneg _)
    have hnotzero : 0 < β ⟨0, by omega⟩ * (x ⟨0, by omega⟩) ^ 2 +
        (∑ k : Fin (n - 2),
          β ⟨k.val + 1, by omega⟩ * (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) ^ 2) := by
      by_contra hle
      push Not at hle
      have hsum_zero : β ⟨0, by omega⟩ * (x ⟨0, by omega⟩) ^ 2 = 0 ∧
          (∑ k : Fin (n - 2),
            β ⟨k.val + 1, by omega⟩ *
              (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) ^ 2) = 0 := by
        constructor <;> linarith
      have hx0 : x ⟨0, by omega⟩ = 0 := by
        have hsq := (mul_eq_zero.mp hsum_zero.1).resolve_left (hβ _).ne'
        exact sq_eq_zero_iff.mp hsq
      have hx_all : ∀ k : ℕ, (hk : k < n - 1) → x ⟨k, hk⟩ = 0 := by
        intro k hk
        induction k with
        | zero => exact hx0
        | succ k ih =>
          have hterm := Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦
            mul_nonneg (hβ ⟨p.val + 1, by omega⟩).le (sq_nonneg _)) |>.mp
            hsum_zero.2 ⟨k, by omega⟩ (Finset.mem_univ _)
          have hsq := (mul_eq_zero.mp hterm).resolve_left (hβ _).ne'
          have hdiff := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
          rw [hdiff, ih (by omega)]
      exact hx (funext fun k ↦ hx_all k.val k.isLt)
    linarith

/-- Leading `r × r` principal submatrix of an `N × N` matrix `M` (`r ≤ N`). -/
def leadingMinor {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) (hr : r ≤ N) :
    Matrix (Fin r) (Fin r) ℝ :=
  M.submatrix (Fin.castLE hr) (Fin.castLE hr)

/-- Unfolding lemma for `leadingMinor`. -/
theorem leadingMinor_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) (hr : r ≤ N)
    (i j : Fin r) :
    leadingMinor M r hr i j = M (Fin.castLE hr i) (Fin.castLE hr j) := by rfl

private lemma sum_powersetCard_compl (r : ℕ) (β : Fin (r + 1) → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin (r + 1))).powersetCard r, ∏ j ∈ S, β j) =
      ∑ m : Fin (r + 1), ∏ j ∈ Finset.univ.erase m, β j := by
  symm
  refine Finset.sum_bij (fun m _ ↦ Finset.univ.erase m) ?_ ?_ ?_ ?_
  · intro m _
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
    omega
  · intro m₁ _ m₂ _ heq
    have hm₁ : m₁ ∉ Finset.univ.erase m₂ := by rw [← heq]; exact Finset.notMem_erase m₁ _
    exact by_contra fun hne ↦ hm₁ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m₁⟩)
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hcard : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset hS.1, Finset.card_univ, Fintype.card_fin, hS.2]
      omega
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
    refine ⟨m, Finset.mem_univ m, ?_⟩
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    have hx : x ∈ Finset.univ \ S ↔ x = m := by rw [hm, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
    tauto
  · intro _ _; rfl

private lemma prod_erase_eq_prod_succAbove {k : ℕ} (γ : Fin (k + 1) → ℝ) (p : Fin (k + 1)) :
    (∏ j ∈ Finset.univ.erase p, γ j) = ∏ j : Fin k, γ (p.succAbove j) := by
  have herase :
      (Finset.univ : Finset (Fin (k + 1))).erase p =
        Finset.univ.map ⟨p.succAbove, Fin.succAbove_right_injective⟩ := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Function.Embedding.coeFn_mk, true_and]
    refine ⟨fun hne ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ p.succAbove_ne y⟩
    have hval : x.val ≠ p.val := Fin.val_ne_of_ne hne
    by_cases hxp : x.val < p.val
    · refine ⟨⟨x.val, by omega⟩, ?_⟩
      rw [Fin.succAbove_of_castSucc_lt p ⟨x.val, by omega⟩ (Fin.mk_lt_mk.mpr hxp)]
      rfl
    · refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
      rw [Fin.succAbove_of_le_castSucc p ⟨x.val - 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]; omega)]
      ext; simp; omega
  rw [herase, Finset.prod_map]
  rfl

private lemma sum_erase_prod_succ (d : ℕ) (γ : Fin (d + 2) → ℝ) :
    (∑ p : Fin (d + 2), ∏ j ∈ Finset.univ.erase p, γ j) =
      γ (Fin.last (d + 1)) *
        (∑ p : Fin (d + 1), ∏ j ∈ Finset.univ.erase p, γ j.castSucc) +
        ∏ j : Fin (d + 1), γ j.castSucc := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [prod_erase_eq_prod_succAbove, prod_erase_eq_prod_succAbove, Fin.prod_univ_castSucc,
      mul_comm]
    congr 1
    · rw [Fin.succAbove_of_le_castSucc]
      · rfl
      · simp [Fin.le_iff_val_le_val]; omega
    · refine Finset.prod_congr rfl fun q _ ↦ congrArg γ ?_
      by_cases hqi : q.val < i.val
      · rw [Fin.succAbove_of_castSucc_lt i.castSucc q.castSucc (Fin.mk_lt_mk.mpr hqi),
          Fin.succAbove_of_castSucc_lt i q (Fin.mk_lt_mk.mpr hqi)]
      · rw [Fin.succAbove_of_le_castSucc i.castSucc q.castSucc
            (by simp [Fin.le_iff_val_le_val]; omega),
          Fin.succAbove_of_le_castSucc i q (by simp [Fin.le_iff_val_le_val]; omega)]
        rfl
  · rw [prod_erase_eq_prod_succAbove]
    refine Finset.prod_congr rfl fun j _ ↦ by simp [Fin.succAbove_last]

private lemma det_tridiagMat_eq (r : ℕ) (β : Fin (r + 1) → ℝ) :
    (tridiagMat r β).det = ∑ m : Fin (r + 1), ∏ j ∈ Finset.univ.erase m, β j := by
  suffices hstrong : ∀ m : ℕ, m ≤ r → ∀ β : Fin (m + 1) → ℝ,
      (tridiagMat m β).det = ∑ p : Fin (m + 1), ∏ j ∈ Finset.univ.erase p, β j from
    hstrong r le_rfl β
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm β
    rcases m with _ | m
    · simp [tridiagMat]
    · rcases m with _ | m
      · have hdet : (tridiagMat 1 β).det = β 0 + β 1 := by
          rw [Matrix.det_fin_one]; simp [tridiagMat]
        rw [hdet, Fin.sum_univ_two]
        have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
        have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
        rw [h0, h1, Finset.prod_singleton, Finset.prod_singleton, add_comm]
      · let A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := tridiagMat (m + 2) β
        have hrow : A.det =
            ∑ j : Fin (m + 2), (-1 : ℝ) ^ ((Fin.last (m + 1)).val + j.val) *
              A (Fin.last (m + 1)) j *
              (A.submatrix (Fin.last (m + 1)).succAbove j.succAbove).det :=
          Matrix.det_succ_row A (Fin.last (m + 1))
        let j₀ : Fin (m + 2) := ⟨m, by omega⟩
        let j₁ : Fin (m + 2) := Fin.last (m + 1)
        have hj₀₁ : j₀ ≠ j₁ := fun h ↦ absurd (congrArg Fin.val h) (by simp [j₀, j₁])
        have hrow_two : A.det =
            (-1 : ℝ) ^ (m + 1 + m) * (-β ⟨m + 1, by omega⟩) *
              (A.submatrix j₁.succAbove j₀.succAbove).det +
            (-1 : ℝ) ^ (m + 1 + (m + 1)) * (β ⟨m + 1, by omega⟩ + β ⟨m + 2, by omega⟩) *
              (A.submatrix j₁.succAbove j₁.succAbove).det := by
          rw [hrow]
          have hrest : ∀ j : Fin (m + 2), j ≠ j₀ → j ≠ j₁ →
              (-1 : ℝ) ^ ((Fin.last (m + 1)).val + j.val) * A (Fin.last (m + 1)) j *
                (A.submatrix (Fin.last (m + 1)).succAbove j.succAbove).det = 0 := by
            intro j hj0 hj1
            have hA0 : A (Fin.last (m + 1)) j = 0 := by
              have hne : (Fin.last (m + 1) : Fin (m + 2)) ≠ j := hj1.symm
              have h1 : ¬(m + 1 + 1 = j.val) := by omega
              have h2 : ¬(j.val + 1 = m + 1) := by
                intro heq; apply hj0; ext; simp only [j₀]; omega
              simp only [A, tridiagMat, Matrix.of_apply, hne, ↓reduceIte, Fin.val_last, h1, h2]
            simp [hA0]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj₀₁, Finset.mem_univ j₀⟩)]
          have hsum0 : ∑ x ∈ (Finset.univ.erase j₁).erase j₀,
              (-1 : ℝ) ^ ((Fin.last (m + 1)).val + x.val) * A (Fin.last (m + 1)) x *
                (A.submatrix (Fin.last (m + 1)).succAbove x.succAbove).det = 0 :=
            Finset.sum_eq_zero fun x hx ↦
              hrest x (Finset.mem_erase.mp hx).1
                (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          rw [hsum0, add_zero]
          have hAj1 : A (Fin.last (m + 1)) j₁ = β ⟨m + 1, by omega⟩ + β ⟨m + 2, by omega⟩ := by
            simp [A, tridiagMat, j₁]
          have hAj0 : A (Fin.last (m + 1)) j₀ = -β ⟨m + 1, by omega⟩ := by
            have hne : (Fin.last (m + 1) : Fin (m + 2)) ≠ ⟨m, by omega⟩ := hj₀₁.symm
            have h1 : ¬(m + 1 + 1 = m) := by omega
            simp only [A, tridiagMat, Matrix.of_apply, j₀, hne, ↓reduceIte, Fin.val_last, h1]
          change (-1 : ℝ) ^ ((Fin.last (m + 1)).val + j₁.val) * A (Fin.last (m + 1)) j₁ *
              (A.submatrix j₁.succAbove j₁.succAbove).det +
            (-1 : ℝ) ^ ((Fin.last (m + 1)).val + j₀.val) * A (Fin.last (m + 1)) j₀ *
              (A.submatrix j₁.succAbove j₀.succAbove).det = _
          rw [hAj1, hAj0]
          dsimp only [j₀, j₁, Fin.val_last]
          ring
        have hM₁ : A.submatrix j₁.succAbove j₁.succAbove =
            tridiagMat (m + 1) (fun j ↦ β j.castSucc) := by
          ext k ℓ
          have hs_val : ∀ p : Fin (m + 1), (j₁.succAbove p).val = p.val := fun p ↦ by
            simp [j₁, Fin.succAbove_last]
          simp only [Matrix.submatrix_apply, A, tridiagMat, Matrix.of_apply]
          have hinj : j₁.succAbove k = j₁.succAbove ℓ ↔ k = ℓ :=
            (Fin.succAbove_right_injective).eq_iff
          simp only [hinj, hs_val]
          rfl
        have hM₀_col : (A.submatrix j₁.succAbove j₀.succAbove).det =
            (-β ⟨m + 1, by omega⟩) *
              (tridiagMat m (fun j ↦ β j.castSucc.castSucc)).det := by
          let B := A.submatrix j₁.succAbove j₀.succAbove
          rw [Matrix.det_succ_column B (Fin.last m)]
          have hj₀_succ : ∀ q : Fin (m + 1), q.val < m → (j₀.succAbove q).val = q.val :=
            fun q hq ↦ congrArg Fin.val (Fin.succAbove_of_castSucc_lt j₀ q (Fin.mk_lt_mk.mpr hq))
          have hj₀_last : j₀.succAbove (Fin.last m) = j₁ := by
            rw [Fin.succAbove_of_le_castSucc]
            · ext; simp [j₁]
            · simp [j₀, Fin.le_iff_val_le_val]
          have hj₁_succ : ∀ p : Fin (m + 1), (j₁.succAbove p).val = p.val := fun p ↦ by
            simp [j₁, Fin.succAbove_last]
          have hcol : ∀ i : Fin (m + 1), i ≠ Fin.last m → B i (Fin.last m) = 0 := by
            intro i hi
            have hi_lt : i.val < m := lt_of_le_of_ne (by omega) (fun h ↦ hi (by ext; simp [h]))
            simp only [B, Matrix.submatrix_apply, A, tridiagMat, Matrix.of_apply, hj₀_last]
            have hne : j₁.succAbove i ≠ j₁ := by
              intro h; exact absurd (congrArg Fin.val h) (by rw [hj₁_succ]; simp [j₁]; omega)
            have h1 : ¬((j₁.succAbove i).val + 1 = j₁.val) := by
              rw [hj₁_succ]; simp [j₁]; omega
            have h2 : ¬(j₁.val + 1 = (j₁.succAbove i).val) := by
              rw [hj₁_succ]; simp [j₁]; omega
            simp [hne, h1, h2]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last m))]
          have hsum0 : ∑ i ∈ Finset.univ.erase (Fin.last m),
              (-1 : ℝ) ^ (i.val + (Fin.last m).val) * B i (Fin.last m) *
                (B.submatrix i.succAbove (Fin.last m).succAbove).det = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [hcol i (Finset.mem_erase.mp hi).1]; ring
          rw [hsum0, add_zero]
          have hBlast : B (Fin.last m) (Fin.last m) = -β ⟨m + 1, by omega⟩ := by
            simp only [B, Matrix.submatrix_apply, A, tridiagMat, Matrix.of_apply, hj₀_last]
            have h1 : j₁.succAbove (Fin.last m) = ⟨m, by omega⟩ := by
              ext; rw [hj₁_succ]; simp
            rw [h1]
            have hne : (⟨m, by omega⟩ : Fin (m + 2)) ≠ j₁ := by
              intro h; exact absurd (congrArg Fin.val h) (by simp [j₁])
            have heq : (⟨m, by omega⟩ : Fin (m + 2)).val + 1 = j₁.val := by simp [j₁]
            simp [hne, heq]
          have hBsub : B.submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
              tridiagMat m (fun j ↦ β j.castSucc.castSucc) := by
            ext k ℓ
            simp only [B, Matrix.submatrix_apply, A, tridiagMat, Matrix.of_apply]
            have hk_val : (j₁.succAbove ((Fin.last m).succAbove k)).val = k.val := by
              rw [hj₁_succ, Fin.succAbove_last]; rfl
            have hℓ_val : (j₀.succAbove ((Fin.last m).succAbove ℓ)).val = ℓ.val := by
              rw [Fin.succAbove_last]; exact hj₀_succ ℓ.castSucc (by simp)
            have hinj : j₁.succAbove ((Fin.last m).succAbove k) =
                j₀.succAbove ((Fin.last m).succAbove ℓ) ↔ k = ℓ := by
              rw [Fin.ext_iff, hk_val, hℓ_val, Fin.ext_iff]
            simp only [hinj, hk_val, hℓ_val]
            rfl
          rw [hBlast, hBsub]
          have hp_one : (-1 : ℝ) ^ ((Fin.last m).val + (Fin.last m).val) = 1 := by
            rw [← two_mul, pow_mul]; norm_num
          rw [hp_one, one_mul]
        have hm1 : (-1 : ℝ) ^ (m + 1 + m) = -1 := by
          have hexp : m + 1 + m = 2 * m + 1 := by omega
          rw [hexp, pow_add, pow_mul]; norm_num
        have hp1 : (-1 : ℝ) ^ (m + 1 + (m + 1)) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        rw [hrow_two, hm1, hp1, hM₁, hM₀_col]
        rw [ih (m + 1) (by omega) (by omega) (fun j ↦ β j.castSucc),
          ih m (by omega) (by omega) (fun j ↦ β j.castSucc.castSucc)]
        rw [sum_erase_prod_succ (m + 1) β, sum_erase_prod_succ m (fun j ↦ β j.castSucc),
          Fin.prod_univ_castSucc (n := m + 1) (f := fun j ↦ β j.castSucc)]
        have hβ1 : β (Fin.last (m + 1)).castSucc = β ⟨m + 1, by omega⟩ := rfl
        have hβ2 : β (Fin.last (m + 2)) = β ⟨m + 2, by omega⟩ := rfl
        rw [hβ1, hβ2]
        ring

/-- Exact leading principal minor determinant formula (`1 ≤ n`, `r ≤ n - 1`):
`det (leadingMinor (singleTrainHessian β) r hr) =`
`∑ S ∈ univ.powersetCard r, ∏ j ∈ S, β ⟨j.val, ...⟩`. -/
theorem det_leadingMinor {n : ℕ} (hn : 1 ≤ n) (β : Fin n → ℝ) (r : ℕ) (hr : r ≤ n - 1) :
    (leadingMinor (singleTrainHessian β) r hr).det =
      ∑ S ∈ (Finset.univ : Finset (Fin (r + 1))).powersetCard r,
        ∏ j ∈ S, β ⟨j.val, by omega⟩ := by
  have heq : leadingMinor (singleTrainHessian β) r hr =
      tridiagMat r (fun j ↦ β ⟨j.val, by omega⟩) := by
    ext k ℓ
    simp only [leadingMinor_apply, singleTrainHessian, tridiagMat, Matrix.of_apply, Fin.val_castLE]
    by_cases hkl : k = ℓ
    · subst hkl; simp
    · have hne : Fin.castLE hr k ≠ Fin.castLE hr ℓ := fun h ↦ hkl (Fin.castLE_injective hr h)
      simp [hkl, hne]
  rw [heq, det_tridiagMat_eq r (fun j ↦ β ⟨j.val, by omega⟩),
    ← sum_powersetCard_compl r (fun j ↦ β ⟨j.val, by omega⟩)]

/-- Strict positivity of every `r`-th leading principal minor (`1 ≤ n`, `r ≤ n - 1`) when
`∀ j, 0 < β j`. -/
theorem det_leadingMinor_pos {n : ℕ} (hn : 1 ≤ n) {β : Fin n → ℝ} (hβ : ∀ j : Fin n, 0 < β j)
    (r : ℕ) (hr : r ≤ n - 1) :
    0 < (leadingMinor (singleTrainHessian β) r hr).det := by
  rw [det_leadingMinor hn β r hr, sum_powersetCard_compl r (fun j ↦ β ⟨j.val, by omega⟩)]
  exact Finset.sum_pos (fun m _ ↦ Finset.prod_pos fun j _ ↦ hβ _) Finset.univ_nonempty

/-- Counterexample showing that indexing subsets up to `n` instead of `r + 1` in the `r`-th
leading principal minor fails: on an explicit 3-section track `P : TrackPartition 3`
(`signalPos = ![0, 1000, 3000, 6000]`) with feasible schedule `g = ![0, 100, 200, 300]` and
`class385Train.toTrainResistance`, the curvature weights
`β = sectionCurvatureWeight P class385Train.toTrainResistance g` are all strictly positive, and
for `r = 1` the first leading principal minor of `singleTrainHessian β` equals `β 0 + β 1`, which
is strictly less than `β 0 + β 1 + β 2`. -/
theorem erratum1_minor_counterexample :
    let P : TrackPartition 3 := {
      signalPos := ![0, 1000, 3000, 6000]
      signalPos_zero := by simp
      strictMono_signalPos := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j <;> norm_num }
    let g : Fin 4 → ℝ := ![0, 100, 200, 300]
    let β : Fin 3 → ℝ := sectionCurvatureWeight P class385Train.toTrainResistance g
    StrictMono g ∧
    (∀ j : Fin 3, 0 < β j) ∧
    (leadingMinor (singleTrainHessian β) 1 (by decide)).det = β 0 + β 1 ∧
    (leadingMinor (singleTrainHessian β) 1 (by decide)).det ≠
      ∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 1, ∏ j ∈ S, β j := by
  dsimp only
  let P : TrackPartition 3 := {
    signalPos := ![0, 1000, 3000, 6000]
    signalPos_zero := by simp
    strictMono_signalPos := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j <;> norm_num }
  let g : Fin 4 → ℝ := ![0, 100, 200, 300]
  have hg : StrictMono g :=
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j <;> norm_num [g]
  have htr : class385Train.toTrainResistance = davisResistance (12 / 100) (1 / 10000) (4 / 100000)
      (by norm_num) (by norm_num) (by norm_num) := rfl
  let β : Fin 3 → ℝ := sectionCurvatureWeight P class385Train.toTrainResistance g
  have hβ_pos : ∀ j : Fin 3, 0 < β j := fun j ↦ by
    dsimp only [β]
    rw [htr]
    exact sectionCurvatureWeight_pos_davisResistance P (12 / 100) (1 / 10000) (4 / 100000)
      (by norm_num) (by norm_num) (by norm_num) hg j
  have hdet : (leadingMinor (singleTrainHessian β) 1 (by decide)).det = β 0 + β 1 := by
    rw [Matrix.det_fin_one]; simp [leadingMinor_apply, singleTrainHessian]
  have hrhs : (∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 1, ∏ j ∈ S, β j) =
      β 0 + β 1 + β 2 := by
    rw [Finset.powersetCard_one, Finset.sum_map, Fin.sum_univ_three]
    simp
  refine ⟨hg, hβ_pos, hdet, ?_⟩
  rw [hdet, hrhs]
  linarith [hβ_pos 2]

/-! ### Fleet Strict Convexity and Stationary-Point Optimality -/

/-- Single-train cost `h ↦ trainConstSpeedCost P R (fleetSchedule m n T h i)` is convex on
`feasibleParamSet m n T`. -/
theorem convexOn_trainConstSpeedCost {m n : ℕ} (P : TrackPartition n) (R : TrainResistance)
    (T : ℝ) (i : Fin m) :
    ConvexOn ℝ (feasibleParamSet m n T)
      (fun h ↦ trainConstSpeedCost P R (fleetSchedule m n T h i)) := by
  refine ⟨convex_feasibleParamSet m n T, fun h₁ hh₁ h₂ hh₂ a b ha hb hab ↦ ?_⟩
  simp only [trainConstSpeedCost_def]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdur_aff :
      (fleetSchedule m n T (a • h₁ + b • h₂) i j.succ -
        fleetSchedule m n T (a • h₁ + b • h₂) i j.castSucc) =
      a * (fleetSchedule m n T h₁ i j.succ - fleetSchedule m n T h₁ i j.castSucc) +
        b * (fleetSchedule m n T h₂ i j.succ - fleetSchedule m n T h₂ i j.castSucc) := by
    have hlin (r : Fin (n + 1)) :
        fleetSchedule m n T (a • h₁ + b • h₂) i r =
          a * fleetSchedule m n T h₁ i r + b * fleetSchedule m n T h₂ i r := by
      rw [fleetSchedule_eq_coord m n T (a • h₁ + b • h₂),
        fleetSchedule_eq_coord m n T h₁, fleetSchedule_eq_coord m n T h₂]
      cases (fleetScheduleCoord m n i r).1 with
      | none => simp only [zero_add]; rw [← add_mul, hab, one_mul]
      | some k =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : (a + b) * (((fleetScheduleCoord m n i r).2 : ℝ) * T) =
            1 * (((fleetScheduleCoord m n i r).2 : ℝ) * T) := by rw [hab]
        linarith
    rw [hlin j.succ, hlin j.castSucc]; ring
  rw [hdur_aff]
  exact (convexOn_sectionCost R (P.sectionLength_pos j)).2
    (section_duration_pos hh₁ i j) (section_duration_pos hh₂ i j) ha hb hab

/-- Strict convexity of the total fleet constant-speed cost `fleetConstSpeedCost P R T` on
`feasibleParamSet m n T` (`1 ≤ m`, `2 ≤ n`). -/
theorem strictConvexOn_fleetConstSpeedCost {m n : ℕ} (P : TrackPartition n)
    (R : Fin m → TrainResistance) (T : ℝ) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    StrictConvexOn ℝ (feasibleParamSet m n T) (fleetConstSpeedCost P R T) := by
  refine ⟨convex_feasibleParamSet m n T, fun h₁ hh₁ h₂ hh₂ hne a b ha hb hab ↦ ?_⟩
  have hnotall : ¬∀ (i : Fin m) (j : Fin n),
      fleetSchedule m n T h₁ i j.succ - fleetSchedule m n T h₁ i j.castSucc =
        fleetSchedule m n T h₂ i j.succ - fleetSchedule m n T h₂ i j.castSucc :=
    fun heq ↦ hne (eq_of_section_durations_eq_fleetSchedule hm hn T heq)
  push Not at hnotall
  obtain ⟨i₀, j₀, hdiff⟩ := hnotall
  have hlin (i : Fin m) (r : Fin (n + 1)) :
      fleetSchedule m n T (a • h₁ + b • h₂) i r =
        a * fleetSchedule m n T h₁ i r + b * fleetSchedule m n T h₂ i r := by
    rw [fleetSchedule_eq_coord m n T (a • h₁ + b • h₂),
      fleetSchedule_eq_coord m n T h₁, fleetSchedule_eq_coord m n T h₂]
    cases (fleetScheduleCoord m n i r).1 with
    | none => simp only [zero_add]; rw [← add_mul, hab, one_mul]
    | some k =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (a + b) * (((fleetScheduleCoord m n i r).2 : ℝ) * T) =
          1 * (((fleetScheduleCoord m n i r).2 : ℝ) * T) := by rw [hab]
      linarith
  have h_le (i : Fin m) (j : Fin n) :
      (R i).resistance (P.sectionLength j /
          (fleetSchedule m n T (a • h₁ + b • h₂) i j.succ -
            fleetSchedule m n T (a • h₁ + b • h₂) i j.castSucc)) * P.sectionLength j ≤
        a * ((R i).resistance (P.sectionLength j /
            (fleetSchedule m n T h₁ i j.succ - fleetSchedule m n T h₁ i j.castSucc)) *
          P.sectionLength j) +
        b * ((R i).resistance (P.sectionLength j /
            (fleetSchedule m n T h₂ i j.succ - fleetSchedule m n T h₂ i j.castSucc)) *
          P.sectionLength j) := by
    rw [hlin i j.succ, hlin i j.castSucc, show a * fleetSchedule m n T h₁ i j.succ +
        b * fleetSchedule m n T h₂ i j.succ -
        (a * fleetSchedule m n T h₁ i j.castSucc + b * fleetSchedule m n T h₂ i j.castSucc) =
      a * (fleetSchedule m n T h₁ i j.succ - fleetSchedule m n T h₁ i j.castSucc) +
        b * (fleetSchedule m n T h₂ i j.succ - fleetSchedule m n T h₂ i j.castSucc) by ring]
    exact (convexOn_sectionCost (R i) (P.sectionLength_pos j)).2
      (section_duration_pos hh₁ i j) (section_duration_pos hh₂ i j) ha.le hb.le hab
  have h_lt :
      (R i₀).resistance (P.sectionLength j₀ /
          (fleetSchedule m n T (a • h₁ + b • h₂) i₀ j₀.succ -
            fleetSchedule m n T (a • h₁ + b • h₂) i₀ j₀.castSucc)) * P.sectionLength j₀ <
        a * ((R i₀).resistance (P.sectionLength j₀ /
            (fleetSchedule m n T h₁ i₀ j₀.succ - fleetSchedule m n T h₁ i₀ j₀.castSucc)) *
          P.sectionLength j₀) +
        b * ((R i₀).resistance (P.sectionLength j₀ /
            (fleetSchedule m n T h₂ i₀ j₀.succ - fleetSchedule m n T h₂ i₀ j₀.castSucc)) *
          P.sectionLength j₀) := by
    rw [hlin i₀ j₀.succ, hlin i₀ j₀.castSucc, show a * fleetSchedule m n T h₁ i₀ j₀.succ +
        b * fleetSchedule m n T h₂ i₀ j₀.succ -
        (a * fleetSchedule m n T h₁ i₀ j₀.castSucc +
          b * fleetSchedule m n T h₂ i₀ j₀.castSucc) =
      a * (fleetSchedule m n T h₁ i₀ j₀.succ - fleetSchedule m n T h₁ i₀ j₀.castSucc) +
        b * (fleetSchedule m n T h₂ i₀ j₀.succ - fleetSchedule m n T h₂ i₀ j₀.castSucc) by ring]
    exact (strictConvexOn_sectionCost (R i₀) (P.sectionLength_pos j₀)).2
      (section_duration_pos hh₁ i₀ j₀) (section_duration_pos hh₂ i₀ j₀) hdiff ha hb hab
  simp only [fleetConstSpeedCost_def, trainConstSpeedCost_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ h_le i j
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun j _ ↦ h_le i₀ j) ⟨j₀, Finset.mem_univ j₀, h_lt⟩

/-- Exact coordinate partial derivative of `fleetConstSpeedCost` on `feasibleParamSet m n T`. -/
theorem hasDerivAt_fleetConstSpeedCost_update {m n : ℕ} (P : TrackPartition n)
    (R : Fin m → TrainResistance) (T : ℝ) (hn : 2 ≤ n)
    {h : Fin (n + m - 2) → ℝ} (hh : h ∈ feasibleParamSet m n T) (k : Fin (n + m - 2)) :
    HasDerivAt (fun s ↦ fleetConstSpeedCost P R T (Function.update h k s))
      (∑ i : Fin m,
        ((∑ j : Fin n,
            if j.castSucc ∈ fleetScheduleIndexSet m n i k then
              (R i).psi (constSpeedSection P (fleetSchedule m n T h) i j) else 0) -
          ∑ j : Fin n,
            if j.succ ∈ fleetScheduleIndexSet m n i k then
              (R i).psi (constSpeedSection P (fleetSchedule m n T h) i j) else 0))
      (h k) := by
  simp only [fleetConstSpeedCost_def]
  exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_trainConstSpeedCost_update P (R i) T hn hh i k

/-- Vanishing of all coordinate partial derivatives of `fleetConstSpeedCost` at a feasible point
`h₀ ∈ feasibleParamSet m n T` implies global optimality `IsMinOn` over `feasibleParamSet m n T`. -/
theorem isMinOn_of_deriv_update_fleetConstSpeedCost_eq_zero {m n : ℕ} (P : TrackPartition n)
    (R : Fin m → TrainResistance) (T : ℝ) (hm : 1 ≤ m) (hn : 2 ≤ n)
    {h₀ : Fin (n + m - 2) → ℝ} (hh₀ : h₀ ∈ feasibleParamSet m n T)
    (hstat : ∀ k : Fin (n + m - 2),
      deriv (fun s ↦ fleetConstSpeedCost P R T (Function.update h₀ k s)) (h₀ k) = 0) :
    IsMinOn (fleetConstSpeedCost P R T) (feasibleParamSet m n T) h₀ := by
  have hfderiv :
      HasFDerivAt (fleetConstSpeedCost P R T) (0 : (Fin (n + m - 2) → ℝ) →L[ℝ] ℝ) h₀ := by
    have hsec (i : Fin m) (j : Fin n) :
        ∃ g' : (Fin (n + m - 2) → ℝ) →L[ℝ] ℝ,
          HasFDerivAt (fun h ↦ (R i).resistance (P.sectionLength j /
            (fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc)) *
            P.sectionLength j) g' h₀ := by
      have hcoord (r : Fin (n + 1)) : ∃ c' : (Fin (n + m - 2) → ℝ) →L[ℝ] ℝ,
          HasFDerivAt (fun h ↦ fleetSchedule m n T h i r) c' h₀ := by
        have hfun : (fun h ↦ fleetSchedule m n T h i r) =
            fun h ↦ (match (fleetScheduleCoord m n i r).1 with | none => 0 | some k => h k) +
              ((fleetScheduleCoord m n i r).2 : ℝ) * T := by
          ext h; exact fleetSchedule_eq_coord m n T h i r
        rw [hfun]
        cases (fleetScheduleCoord m n i r).1 with
        | none =>
          dsimp only
          simp only [zero_add]
          exact ⟨0, hasFDerivAt_const _ h₀⟩
        | some k =>
          dsimp only
          let pk : (Fin (n + m - 2) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
          have hpk : HasFDerivAt (fun h : Fin (n + m - 2) → ℝ ↦ h k) pk h₀ := pk.hasFDerivAt
          exact ⟨pk, hpk.add_const _⟩
      obtain ⟨c₁', hc₁⟩ := hcoord j.succ
      obtain ⟨c₀', hc₀⟩ := hcoord j.castSucc
      have hd := (hasDerivAt_sectionCost (R i) (P.sectionLength_pos j)
        (section_duration_pos hh₀ i j)).comp_hasFDerivAt h₀ (hc₁.fun_sub hc₀)
      exact ⟨_, hd⟩
    choose g' hg' using hsec
    have htot :
        HasFDerivAt (fleetConstSpeedCost P R T) (∑ i : Fin m, ∑ j : Fin n, g' i j) h₀ := by
      have hfn : fleetConstSpeedCost P R T =
          fun h ↦ ∑ i : Fin m, ∑ j : Fin n,
            (R i).resistance (P.sectionLength j /
              (fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc)) *
              P.sectionLength j := by
        ext h; simp [fleetConstSpeedCost_def, trainConstSpeedCost_def]
      rw [hfn]
      exact HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hg' i j
    have hsingle (k : Fin (n + m - 2)) :
        (∑ i : Fin m, ∑ j : Fin n, g' i j) (Pi.single k 1) = 0 := by
      let ek : Fin (n + m - 2) → ℝ := Pi.single k 1
      have hcomp :
          HasDerivAt (fun s : ℝ ↦ fleetConstSpeedCost P R T (h₀ + (s - h₀ k) • ek))
            ((∑ i : Fin m, ∑ j : Fin n, g' i j) ek) (h₀ k) := by
        have hline : HasDerivAt (fun s : ℝ ↦ h₀ + (s - h₀ k) • ek) ek (h₀ k) := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (s - h₀ k) • ek) ek (h₀ k) := by
            simpa using ((hasDerivAt_id (h₀ k)).sub_const (h₀ k)).smul_const ek
          simpa using (hasDerivAt_const (h₀ k) h₀).fun_add h1
        have htot' : HasFDerivAt (fleetConstSpeedCost P R T)
            (∑ i : Fin m, ∑ j : Fin n, g' i j) (h₀ + (h₀ k - h₀ k) • ek) := by
          simpa using htot
        exact htot'.comp_hasDerivAt (h₀ k) hline
      have hfun_eq :
          (fun s : ℝ ↦ fleetConstSpeedCost P R T (h₀ + (s - h₀ k) • ek)) =
            fun s ↦ fleetConstSpeedCost P R T (Function.update h₀ k s) := by
        ext s; congr 1; ext r; by_cases hr : r = k <;> simp [ek, hr]
      rw [hfun_eq] at hcomp
      rw [← hcomp.deriv, hstat k]
    have hzero : (∑ i : Fin m, ∑ j : Fin n, g' i j) = 0 := by
      ext v
      have hv : v = ∑ k : Fin (n + m - 2), v k • Pi.single k (1 : ℝ) := by
        ext r; simp [Pi.single_apply]
      rw [hv, map_sum]
      simp [map_smul, hsingle]
    simpa [hzero] using htot
  rw [isMinOn_iff]
  intro h₁ hh₁
  rcases eq_or_ne h₁ h₀ with rfl | hne
  · exact le_rfl
  · have hseg_mem :
        ∀ t ∈ Set.Icc (0 : ℝ) 1, h₀ + t • (h₁ - h₀) ∈ feasibleParamSet m n T := by
      intro t ht
      have heq : h₀ + t • (h₁ - h₀) = (1 - t) • h₀ + t • h₁ := by
        ext r; simp; ring
      rw [heq]
      exact (convex_feasibleParamSet m n T) hh₀ hh₁ (by linarith [ht.2]) ht.1 (by ring)
    let φ : ℝ → ℝ := fun t ↦ fleetConstSpeedCost P R T (h₀ + t • (h₁ - h₀))
    have hφ_conv : ConvexOn ℝ (Set.Icc 0 1) φ := by
      refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
      have heq : h₀ + (a * t₁ + b * t₂) • (h₁ - h₀) =
          a • (h₀ + t₁ • (h₁ - h₀)) + b • (h₀ + t₂ • (h₁ - h₀)) := by
        ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        have hunit : a * h₀ r + b * h₀ r = h₀ r := by rw [← add_mul, hab, one_mul]
        linarith
      simp only [φ, smul_eq_mul, heq]
      exact (strictConvexOn_fleetConstSpeedCost P R T hm hn).convexOn.2
        (hseg_mem t₁ ht₁) (hseg_mem t₂ ht₂) ha hb hab
    have hφ_deriv : HasDerivAt φ 0 (0 : ℝ) := by
      have hline : HasDerivAt (fun t : ℝ ↦ h₀ + t • (h₁ - h₀)) (h₁ - h₀) (0 : ℝ) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t • (h₁ - h₀)) (h₁ - h₀) (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const (h₁ - h₀)
        simpa using (hasDerivAt_const (0 : ℝ) h₀).fun_add h1
      have hfderiv' : HasFDerivAt (fleetConstSpeedCost P R T)
          (0 : (Fin (n + m - 2) → ℝ) →L[ℝ] ℝ) (h₀ + (0 : ℝ) • (h₁ - h₀)) := by
        simpa using hfderiv
      have hc := hfderiv'.comp_hasDerivAt (0 : ℝ) hline
      exact hc.congr_deriv (by simp)
    have hslope := hφ_conv.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
      (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) zero_lt_one hφ_deriv
    rw [slope_def_field, sub_zero, div_one] at hslope
    have hφ0 : φ 0 = fleetConstSpeedCost P R T h₀ := by simp [φ]
    have hφ1 : φ 1 = fleetConstSpeedCost P R T h₁ := by simp [φ]
    linarith

/-- Exact necessary and sufficient first-order optimality condition for `fleetConstSpeedCost` on
the open convex feasible set `feasibleParamSet m n T`: a feasible parameter vector `h₀` globally
minimizes `fleetConstSpeedCost P R T` on `feasibleParamSet m n T` if and only if every coordinate
partial derivative vanishes at `h₀`. -/
theorem isMinOn_fleetConstSpeedCost_iff_deriv_eq_zero {m n : ℕ} (P : TrackPartition n)
    (R : Fin m → TrainResistance) (T : ℝ) (hm : 1 ≤ m) (hn : 2 ≤ n)
    {h₀ : Fin (n + m - 2) → ℝ} (hh₀ : h₀ ∈ feasibleParamSet m n T) :
    IsMinOn (fleetConstSpeedCost P R T) (feasibleParamSet m n T) h₀ ↔
      ∀ k : Fin (n + m - 2),
        deriv (fun s ↦ fleetConstSpeedCost P R T (Function.update h₀ k s)) (h₀ k) = 0 := by
  refine ⟨fun hmin k ↦ ?_, isMinOn_of_deriv_update_fleetConstSpeedCost_eq_zero P R T hm hn hh₀⟩
  let S : Set ℝ := {s : ℝ | Function.update h₀ k s ∈ feasibleParamSet m n T}
  have hcont : Continuous (fun s : ℝ ↦ Function.update h₀ k s) :=
    continuous_pi fun r ↦ by
      by_cases hr : r = k
      · subst hr; simp [continuous_id']
      · simp [hr, continuous_const]
  have hS_open : IsOpen S := (isOpen_feasibleParamSet m n T).preimage hcont
  have hmem0 : h₀ k ∈ S := by simpa [S, Function.update_eq_self] using hh₀
  have hmin_S : IsMinOn (fun s ↦ fleetConstSpeedCost P R T (Function.update h₀ k s)) S (h₀ k) := by
    intro s hs
    simpa [Function.update_eq_self] using hmin hs
  have hloc : IsLocalMin (fun s ↦ fleetConstSpeedCost P R T (Function.update h₀ k s)) (h₀ k) :=
    hmin_S.isLocalMin (hS_open.mem_nhds hmem0)
  have hd := hasDerivAt_fleetConstSpeedCost_update P R T hn hh₀ k
  rw [hd.deriv]
  exact hloc.hasDerivAt_eq_zero hd

/-- Explicit `ψ`-balance characterization of global optimality for `fleetConstSpeedCost` on
`feasibleParamSet m n T`. -/
theorem isMinOn_fleetConstSpeedCost_iff_psi_eq {m n : ℕ} (P : TrackPartition n)
    (R : Fin m → TrainResistance) (T : ℝ) (hm : 1 ≤ m) (hn : 2 ≤ n)
    {h₀ : Fin (n + m - 2) → ℝ} (hh₀ : h₀ ∈ feasibleParamSet m n T) :
    IsMinOn (fleetConstSpeedCost P R T) (feasibleParamSet m n T) h₀ ↔
      ∀ k : Fin (n + m - 2),
        ∑ i : Fin m,
          ((∑ j : Fin n,
              if j.castSucc ∈ fleetScheduleIndexSet m n i k then
                (R i).psi (constSpeedSection P (fleetSchedule m n T h₀) i j) else 0) -
            ∑ j : Fin n,
              if j.succ ∈ fleetScheduleIndexSet m n i k then
                (R i).psi (constSpeedSection P (fleetSchedule m n T h₀) i j) else 0) = 0 := by
  rw [isMinOn_fleetConstSpeedCost_iff_deriv_eq_zero P R T hm hn hh₀]
  refine forall_congr' fun k ↦ ?_
  rw [(hasDerivAt_fleetConstSpeedCost_update P R T hn hh₀ k).deriv]

/-- Uniqueness of stationary points of `fleetConstSpeedCost P R T` on `feasibleParamSet m n T`:
any two feasible parameter vectors with vanishing partial derivatives coincide. -/
theorem eq_of_deriv_update_fleetConstSpeedCost_eq_zero {m n : ℕ} (P : TrackPartition n)
    (R : Fin m → TrainResistance) (T : ℝ) (hm : 1 ≤ m) (hn : 2 ≤ n)
    {h₁ h₂ : Fin (n + m - 2) → ℝ} (hh₁ : h₁ ∈ feasibleParamSet m n T)
    (hh₂ : h₂ ∈ feasibleParamSet m n T)
    (hstat₁ : ∀ k : Fin (n + m - 2),
      deriv (fun s ↦ fleetConstSpeedCost P R T (Function.update h₁ k s)) (h₁ k) = 0)
    (hstat₂ : ∀ k : Fin (n + m - 2),
      deriv (fun s ↦ fleetConstSpeedCost P R T (Function.update h₂ k s)) (h₂ k) = 0) :
    h₁ = h₂ :=
  (strictConvexOn_fleetConstSpeedCost P R T hm hn).eq_of_isMinOn
    (isMinOn_of_deriv_update_fleetConstSpeedCost_eq_zero P R T hm hn hh₁ hstat₁)
    (isMinOn_of_deriv_update_fleetConstSpeedCost_eq_zero P R T hm hn hh₂ hstat₂)
    hh₁ hh₂

end ConstSpeedHessian

end Papers.arxiv_2104_00135
