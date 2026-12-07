module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourbh Bhadane, Aaron B. Wagner, Jayadev
   Acharya, "Principal Bit Analysis: Autoencoding with Schur-Concave Loss", arXiv:2106.02796
   (v1), https://arxiv.org/abs/2106.02796. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02796.PBAStructure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Principal Bit Analysis: Algorithm and Global Lagrangian Optimality (`alg:PBA`)

This module formalizes Algorithm 1 (`alg:PBA`) and Theorem 3 (`eq:PBA_OPT_LAGRANGE`,
`pbca.tex:177-230, 336-338`) of Bhadane, Wagner, and Acharya (2021), *Principal Bit Analysis:
Autoencoding with Schur-Concave Loss* (`arXiv:2106.02796v2`):

1. **Active-component cutoff (`pbaCutoffCount`)**:
   `d̄ = #{i : Fin d | μ < σ_i² / (4 * (α - 1))}` where `α = γ * noiseVar > 2` and
   `μ = lam / (2 * α)`.
2. **Candidate distortion-rate table (`pbaAlgDist`, `pbaAlgRate`, `pbaCandidateList`)**:
   - The `r = 0` all-zero-rate candidate (`D_opt = ∑ σ_i²`, `R_opt = 0`), plus
   - For each `r ∈ {1, ..., d̄}`, the odd candidate (`2r - 1` in 1-based indexing: top `r` roots
     `pbaRootMinus`) and even candidate (`2r`: top `r - 1` roots `pbaRootMinus` and `r`-th root
     `pbaClampedRootPlus`), proved algebraically equivalent to `R̄(2r-1)` and `R̄(2r)` of `alg:PBA`
     (`half_pbaRateTerm_rootMinus`, `half_pbaRateTerm_rootPlus`).
   - Also provides `literalAlgPBACandidateList` and `literalAlgPBAObj` recording the unscaled
     literal formulas in `pbca.tex:190-202` for comparison in `Errata.lean`.
3. **Global Lagrangian optimality (`eq_PBA_OPT_LAGRANGE`)**:
   `pbaAlgorithmDR` achieves the exact global infimum of `pbaLagrangian K noiseVar γ lam W`
   over all encoders `W : Matrix (Fin d) (Fin d) ℝ`, realized by an explicit eigenbasis-aligned
   diagonal matrix `pbaAlgorithmEncoder`.

## Formalization Notes

In `pbca.tex:190-202, 226, 241-269`:
- Scaling consistency: substituting `α = γ * noiseVar` and `s_i'² = γ * s_i²` scales the MMSE
  term by `α` (`pbaDiagLagrangian_eq_mul_pbaReducedObj`), so the reduced multiplier is
  `μ = lam / (2 * α)` (not `lam`) and the reduced distortion sums must be multiplied by `α` to
  match `eq:PBA_OPT_LAGRANGE`.
- Candidate set when `1 ≤ d̄`: `alg:PBA` Step 2–7 omits the `r = 0` candidate (`D̄ = ∑ σ_i²`,
  `R̄ = 0`) whenever `d̄ ≥ 1`, even though `r = 0` can strictly beat all `r ≥ 1` candidates, and
  for `μ < σ_r² / α²` the concave root `pbaRootPlus` exceeds the upper feasibility bound `σ_r² / α`.
-/

@[expose] public section

namespace Papers.arxiv_2106_02796

open Finset Matrix TauCeti
open scoped Matrix

section PBACandidateDefinitions

/-- Number of eigenvalues satisfying the subcritical threshold `μ < σ_i² / (4 * (α - 1))`. -/
noncomputable def pbaCutoffCount {d : ℕ} (σSq : Fin d → ℝ) (α μ : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ μ < σSq i / (4 * (α - 1))).card

/-- Definitional unfolding of `pbaCutoffCount`. -/
theorem pbaCutoffCount_def {d : ℕ} (σSq : Fin d → ℝ) (α μ : ℝ) :
    pbaCutoffCount σSq α μ =
      (Finset.univ.filter fun i : Fin d ↦ μ < σSq i / (4 * (α - 1))).card := rfl

/-- `pbaCutoffCount` is at most `d`. -/
theorem pbaCutoffCount_le {d : ℕ} (σSq : Fin d → ℝ) (α μ : ℝ) :
    pbaCutoffCount σSq α μ ≤ d :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)

/-- Prefix characterization of `pbaCutoffCount` when `σSq` is antitone and `1 < α`. -/
theorem lt_pbaCutoffCount_iff {d : ℕ} {σSq : Fin d → ℝ} (hanti : Antitone σSq) {α : ℝ}
    (hα : 1 < α) (μ : ℝ) (i : Fin d) :
    i.1 < pbaCutoffCount σSq α μ ↔ μ < σSq i / (4 * (α - 1)) := by
  have hden : 0 < 4 * (α - 1) := by linarith
  have hanti_diff : Antitone (fun j : Fin d ↦ σSq j / (4 * (α - 1)) - μ) := fun _ _ hij ↦
    sub_le_sub_right (div_le_div_of_nonneg_right (hanti hij) hden.le) μ
  have hcard := antitone_pos_iff_lt_card hanti_diff i
  have hfilt : (Finset.univ.filter fun j : Fin d ↦ 0 < σSq j / (4 * (α - 1)) - μ) =
      Finset.univ.filter fun j : Fin d ↦ μ < σSq j / (4 * (α - 1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_pos]
  rw [pbaCutoffCount_def, ← hfilt, ← hcard]
  exact sub_pos

/-- Feasible concave-region root `min (pbaRootPlus σSq_i α μ) (σSq_i / α)` clamped to the upper
distortion constraint `D_i ≤ σSq_i / α`. Equals `pbaRootPlus` whenever `σSq_i / α² ≤ μ`. -/
noncomputable def pbaClampedRootPlus (σSq_i α μ : ℝ) : ℝ :=
  min (pbaRootPlus σSq_i α μ) (σSq_i / α)

/-- Definitional unfolding of `pbaClampedRootPlus`. -/
theorem pbaClampedRootPlus_def (σSq_i α μ : ℝ) :
    pbaClampedRootPlus σSq_i α μ = min (pbaRootPlus σSq_i α μ) (σSq_i / α) := rfl

/-- Candidate distortion profile `D : Fin d → ℝ` for `r : ℕ` active coordinates and parity
`isEven : Bool` (`false` = all `r` active coordinates at `pbaRootMinus`; `true` = top `r - 1`
at `pbaRootMinus` and `(r - 1)`-th at `pbaClampedRootPlus`; remaining `i.1 ≥ r` at `σSq i / α`). -/
noncomputable def pbaAlgDistVec {d : ℕ} (σSq : Fin d → ℝ) (α μ : ℝ) (r : ℕ) (isEven : Bool) :
    Fin d → ℝ :=
  fun i ↦
    if !isEven then
      if i.1 < r then pbaRootMinus (σSq i) α μ else σSq i / α
    else
      if i.1 + 1 < r then pbaRootMinus (σSq i) α μ
      else if i.1 + 1 = r then pbaClampedRootPlus (σSq i) α μ
      else σSq i / α

/-- Definitional unfolding of `pbaAlgDistVec`. -/
theorem pbaAlgDistVec_def {d : ℕ} (σSq : Fin d → ℝ) (α μ : ℝ) (r : ℕ) (isEven : Bool)
    (i : Fin d) :
    pbaAlgDistVec σSq α μ r isEven i =
      if !isEven then
        if i.1 < r then pbaRootMinus (σSq i) α μ else σSq i / α
      else
        if i.1 + 1 < r then pbaRootMinus (σSq i) α μ
        else if i.1 + 1 = r then pbaClampedRootPlus (σSq i) α μ
        else σSq i / α := rfl

/-- Total MMSE distortion `D̄(r, isEven) = α * ∑ i, D_i` of the `(r, isEven)` PBA candidate. -/
noncomputable def pbaAlgDist {d : ℕ} (σSq : Fin d → ℝ) (noiseVar γ lam : ℝ) (r : ℕ)
    (isEven : Bool) : ℝ :=
  let α := γ * noiseVar
  let μ := lam / (2 * α)
  ∑ i : Fin d, α * pbaAlgDistVec σSq α μ r isEven i

/-- Definitional unfolding of `pbaAlgDist`. -/
theorem pbaAlgDist_def {d : ℕ} (σSq : Fin d → ℝ) (noiseVar γ lam : ℝ) (r : ℕ) (isEven : Bool) :
    pbaAlgDist σSq noiseVar γ lam r isEven =
      let α := γ * noiseVar
      let μ := lam / (2 * α)
      ∑ i : Fin d, α * pbaAlgDistVec σSq α μ r isEven i := rfl

/-- Total PBA rate `R̄(r, isEven) = ∑ i, (1/2) * pbaRateTerm (σSq i) α (D_i)` of the
`(r, isEven)` candidate. -/
noncomputable def pbaAlgRate {d : ℕ} (σSq : Fin d → ℝ) (noiseVar γ lam : ℝ) (r : ℕ)
    (isEven : Bool) : ℝ :=
  let α := γ * noiseVar
  let μ := lam / (2 * α)
  ∑ i : Fin d, (1 / 2 : ℝ) * pbaRateTerm (σSq i) α (pbaAlgDistVec σSq α μ r isEven i)

/-- Definitional unfolding of `pbaAlgRate`. -/
theorem pbaAlgRate_def {d : ℕ} (σSq : Fin d → ℝ) (noiseVar γ lam : ℝ) (r : ℕ) (isEven : Bool) :
    pbaAlgRate σSq noiseVar γ lam r isEven =
      let α := γ * noiseVar
      let μ := lam / (2 * α)
      ∑ i : Fin d, (1 / 2 : ℝ) * pbaRateTerm (σSq i) α (pbaAlgDistVec σSq α μ r isEven i) := rfl

/-- At `r = 0, isEven = false`, `pbaAlgDist` equals `∑ i, σSq i` whenever `γ * noiseVar ≠ 0`. -/
theorem pbaAlgDist_zero {d : ℕ} (σSq : Fin d → ℝ) {noiseVar γ : ℝ} (hγ : γ ≠ 0)
    (hσ : noiseVar ≠ 0) (lam : ℝ) :
    pbaAlgDist σSq noiseVar γ lam 0 false = ∑ i : Fin d, σSq i := by
  rw [pbaAlgDist_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [pbaAlgDistVec_def, Bool.not_false, ↓reduceIte, not_lt_zero]
  exact mul_div_cancel₀ _ (mul_ne_zero hγ hσ)

/-- At `r = 0, isEven = false`, `pbaAlgRate` equals `0` whenever `σSq i ≠ 0` and
`γ * noiseVar ≠ 0`. -/
theorem pbaAlgRate_zero {d : ℕ} {σSq : Fin d → ℝ} (hσSq : ∀ i, σSq i ≠ 0) {noiseVar γ : ℝ}
    (hγ : γ ≠ 0) (hσ : noiseVar ≠ 0) (lam : ℝ) :
    pbaAlgRate σSq noiseVar γ lam 0 false = 0 := by
  rw [pbaAlgRate_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [pbaAlgDistVec_def, pbaRateTerm_def, Bool.not_false, ↓reduceIte, not_lt_zero]
  have hdiv : σSq i / (σSq i / (γ * noiseVar)) = γ * noiseVar := by
    field_simp [hσSq i, hγ, hσ]
  rw [hdiv]
  simp

/-- Algebraic identity connecting `(1/2) * pbaRateTerm` at `pbaRootMinus` with the closed-form
logarithmic expression `(1/2) log (σ_i² / (4μ)) + log (1 + c_i)`. -/
theorem half_pbaRateTerm_rootMinus {σSq_i α μ : ℝ} (hσSq : 0 < σSq_i) (hα : 2 < α)
    (hμ_pos : 0 < μ) (hμ_lt : μ < σSq_i / (4 * (α - 1))) :
    (1 / 2 : ℝ) * pbaRateTerm σSq_i α (pbaRootMinus σSq_i α μ) =
      (1 / 2 : ℝ) * Real.log (σSq_i / (4 * μ)) +
        Real.log (1 + pbaDiscriminant σSq_i α μ) := by
  have hα1 : 0 < α - 1 := by linarith
  obtain ⟨_, hc_lt, _, _, _, _, _⟩ := pbaRoots_bounds hσSq hα hμ_pos hμ_lt
  set c := pbaDiscriminant σSq_i α μ
  have harg_nn : 0 ≤ 1 - 4 * μ * (α - 1) / σSq_i := by
    have := (lt_div_iff₀ (by positivity : 0 < 4 * (α - 1))).mp hμ_lt
    rw [sub_nonneg, div_le_one hσSq]; linarith
  have hc2 : c ^ 2 = 1 - 4 * μ * (α - 1) / σSq_i := Real.sq_sqrt harg_nn
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc_lt
  have h1pc_pos : 0 < 1 + c := by linarith
  have h1mc2_eq : (1 - c) * (1 + c) = 4 * μ * (α - 1) / σSq_i := by
    calc (1 - c) * (1 + c) = 1 - c ^ 2 := by ring
      _ = 4 * μ * (α - 1) / σSq_i := by rw [hc2]; ring
  have harg_eq : σSq_i / pbaRootMinus σSq_i α μ - (α - 1) =
      (σSq_i / (4 * μ)) * (1 + c) ^ 2 := by
    rw [pbaRootMinus_def]
    have hstep1 : σSq_i / (σSq_i / (2 * (α - 1)) * (1 - c)) - (α - 1) =
        (α - 1) * (1 + c) / (1 - c) := by
      field_simp [hσSq.ne', hα1.ne', h1mc_pos.ne']
      ring
    rw [hstep1]
    have hstep2 : (α - 1) * (1 + c) / (1 - c) * ((1 - c) * (1 + c)) =
        (σSq_i / (4 * μ)) * (1 + c) ^ 2 * (4 * μ * (α - 1) / σSq_i) := by
      field_simp [h1mc_pos.ne', hμ_pos.ne', hσSq.ne']
    rw [h1mc2_eq] at hstep2
    have hfac_ne : 4 * μ * (α - 1) / σSq_i ≠ 0 :=
      (div_pos (mul_pos (mul_pos (by norm_num) hμ_pos) hα1) hσSq).ne'
    exact mul_right_cancel₀ hfac_ne hstep2
  rw [pbaRateTerm_def, harg_eq,
    Real.log_mul (div_pos hσSq (by positivity)).ne' (pow_ne_zero 2 h1pc_pos.ne'),
    Real.log_pow, Nat.cast_ofNat]
  ring

/-- Algebraic identity connecting `(1/2) * pbaRateTerm` at `pbaRootPlus` with the closed-form
logarithmic expression `(1/2) log (σ_i² / (4μ)) + log (1 - c_i)`. -/
theorem half_pbaRateTerm_rootPlus {σSq_i α μ : ℝ} (hσSq : 0 < σSq_i) (hα : 2 < α)
    (hμ_pos : 0 < μ) (hμ_lt : μ < σSq_i / (4 * (α - 1))) :
    (1 / 2 : ℝ) * pbaRateTerm σSq_i α (pbaRootPlus σSq_i α μ) =
      (1 / 2 : ℝ) * Real.log (σSq_i / (4 * μ)) +
        Real.log (1 - pbaDiscriminant σSq_i α μ) := by
  have hα1 : 0 < α - 1 := by linarith
  obtain ⟨_, hc_lt, _, _, _, _, _⟩ := pbaRoots_bounds hσSq hα hμ_pos hμ_lt
  set c := pbaDiscriminant σSq_i α μ
  have harg_nn : 0 ≤ 1 - 4 * μ * (α - 1) / σSq_i := by
    have := (lt_div_iff₀ (by positivity : 0 < 4 * (α - 1))).mp hμ_lt
    rw [sub_nonneg, div_le_one hσSq]; linarith
  have hc2 : c ^ 2 = 1 - 4 * μ * (α - 1) / σSq_i := Real.sq_sqrt harg_nn
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc_lt
  have h1pc_pos : 0 < 1 + c := by linarith
  have h1mc2_eq : (1 + c) * (1 - c) = 4 * μ * (α - 1) / σSq_i := by
    calc (1 + c) * (1 - c) = 1 - c ^ 2 := by ring
      _ = 4 * μ * (α - 1) / σSq_i := by rw [hc2]; ring
  have harg_eq : σSq_i / pbaRootPlus σSq_i α μ - (α - 1) =
      (σSq_i / (4 * μ)) * (1 - c) ^ 2 := by
    rw [pbaRootPlus_def]
    have hstep1 : σSq_i / (σSq_i / (2 * (α - 1)) * (1 + c)) - (α - 1) =
        (α - 1) * (1 - c) / (1 + c) := by
      field_simp [hσSq.ne', hα1.ne', h1pc_pos.ne']
      ring
    rw [hstep1]
    have hstep2 : (α - 1) * (1 - c) / (1 + c) * ((1 + c) * (1 - c)) =
        (σSq_i / (4 * μ)) * (1 - c) ^ 2 * (4 * μ * (α - 1) / σSq_i) := by
      field_simp [h1pc_pos.ne', hμ_pos.ne', hσSq.ne']
    rw [h1mc2_eq] at hstep2
    have hfac_ne : 4 * μ * (α - 1) / σSq_i ≠ 0 :=
      (div_pos (mul_pos (mul_pos (by norm_num) hμ_pos) hα1) hσSq).ne'
    exact mul_right_cancel₀ hfac_ne hstep2
  rw [pbaRateTerm_def, harg_eq,
    Real.log_mul (div_pos hσSq (by positivity)).ne' (pow_ne_zero 2 h1mc_pos.ne'),
    Real.log_pow, Nat.cast_ofNat]
  ring

/-- Unscaled PBA candidate distortion-rate list using raw `lam` in place of `μ = lam / (2 * α)`,
unscaled distortion sums for `r ≥ 1`, and omitting `r = 0` when `1 ≤ pbaCutoffCount σSq α lam`. -/
noncomputable def literalAlgPBACandidateList {d : ℕ} (σSq : Fin d → ℝ) (α lam : ℝ) :
    List (ℝ × ℝ) :=
  let dBar := pbaCutoffCount σSq α lam
  if dBar = 0 then
    [(∑ i : Fin d, σSq i, 0)]
  else
    (List.range dBar).flatMap fun k ↦
      let r := k + 1
      let dOdd := ∑ i : Fin d,
        if i.1 < r then pbaRootMinus (σSq i) α lam else σSq i / α
      let rOdd := ∑ i : Fin d, (1 / 2 : ℝ) * pbaRateTerm (σSq i) α
        (if i.1 < r then pbaRootMinus (σSq i) α lam else σSq i / α)
      let dEven := ∑ i : Fin d,
        if i.1 + 1 < r then pbaRootMinus (σSq i) α lam
        else if i.1 + 1 = r then pbaRootPlus (σSq i) α lam
        else σSq i / α
      let rEven := ∑ i : Fin d, (1 / 2 : ℝ) * pbaRateTerm (σSq i) α
        (if i.1 + 1 < r then pbaRootMinus (σSq i) α lam
        else if i.1 + 1 = r then pbaRootPlus (σSq i) α lam
        else σSq i / α)
      [(dOdd, rOdd), (dEven, rEven)]

/-- Minimum Lagrangian value over `literalAlgPBACandidateList`. -/
noncomputable def literalAlgPBAObj {d : ℕ} (σSq : Fin d → ℝ) (α lam : ℝ) : ℝ :=
  match literalAlgPBACandidateList σSq α lam with
  | [] => ∑ i : Fin d, σSq i
  | p :: ps => ps.foldl (fun acc q ↦ min acc (q.1 + lam * q.2)) (p.1 + lam * p.2)

/-- Evaluation of `literalAlgPBACandidateList` when `pbaCutoffCount σSq α lam = 0`. -/
theorem literalAlgPBACandidateList_of_cutoff_zero {d : ℕ} {σSq : Fin d → ℝ} {α lam : ℝ}
    (h0 : pbaCutoffCount σSq α lam = 0) :
    literalAlgPBACandidateList σSq α lam = [(∑ i : Fin d, σSq i, 0)] := by
  simp [literalAlgPBACandidateList, h0]

/-- Evaluation of `literalAlgPBAObj` when `pbaCutoffCount σSq α lam = 0`. -/
theorem literalAlgPBAObj_of_cutoff_zero {d : ℕ} {σSq : Fin d → ℝ} {α lam : ℝ}
    (h0 : pbaCutoffCount σSq α lam = 0) :
    literalAlgPBAObj σSq α lam = ∑ i : Fin d, σSq i := by
  simp [literalAlgPBAObj, literalAlgPBACandidateList_of_cutoff_zero h0]

end PBACandidateDefinitions

section PBAAlgorithmAndOptimality

/-- PBA candidate `(D̄, R̄)` list including `(∑ σ_i², 0)` (`r = 0`) together with the odd and even
candidates for `r = 1, ..., d̄`, using `α = γ * noiseVar` and `μ = lam / (2 * α)`. -/
noncomputable def pbaCandidateList {d : ℕ} (σSq : Fin d → ℝ) (noiseVar γ lam : ℝ) :
    List (ℝ × ℝ) :=
  let dBar := pbaCutoffCount σSq (γ * noiseVar) (lam / (2 * (γ * noiseVar)))
  (pbaAlgDist σSq noiseVar γ lam 0 false, pbaAlgRate σSq noiseVar γ lam 0 false) ::
    ((List.range dBar).flatMap fun k ↦
      let r := k + 1
      [(pbaAlgDist σSq noiseVar γ lam r false, pbaAlgRate σSq noiseVar γ lam r false),
       (pbaAlgDist σSq noiseVar γ lam r true, pbaAlgRate σSq noiseVar γ lam r true)])

/-- Minimum Lagrangian value `min_{(D̄, R̄) ∈ pbaCandidateList} (D̄ + lam * R̄)` achieved by the
PBA candidate list. -/
noncomputable def pbaAlgorithmObj {d : ℕ} (σSq : Fin d → ℝ) (noiseVar γ lam : ℝ) : ℝ :=
  let p0 := (pbaAlgDist σSq noiseVar γ lam 0 false, pbaAlgRate σSq noiseVar γ lam 0 false)
  (pbaCandidateList σSq noiseVar γ lam).foldl (fun acc p ↦ min acc (p.1 + lam * p.2))
    (p0.1 + lam * p0.2)

/-- Optimal `(D̄_opt, R̄_opt)` pair minimizing `D̄ + lam * R̄` over `pbaCandidateList`. -/
noncomputable def pbaAlgorithmDR {d : ℕ} (σSq : Fin d → ℝ) (noiseVar γ lam : ℝ) : ℝ × ℝ :=
  let p0 := (pbaAlgDist σSq noiseVar γ lam 0 false, pbaAlgRate σSq noiseVar γ lam 0 false)
  (pbaCandidateList σSq noiseVar γ lam).foldl
    (fun best p ↦ if p.1 + lam * p.2 < best.1 + lam * best.2 then p else best) p0

private lemma foldl_min_eq_foldl_argMin {α : Type*} (f : α → ℝ) (x₀ : α) (xs : List α) :
    xs.foldl (fun acc x ↦ min acc (f x)) (f x₀) =
      f (xs.foldl (fun best x ↦ if f x < f best then x else best) x₀) := by
  induction xs generalizing x₀ with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split_ifs with hlt
    · have hmin : min (f x₀) (f x) = f x := min_eq_right hlt.le
      rw [hmin]
      exact ih x
    · have hmin : min (f x₀) (f x) = f x₀ := min_eq_left (not_lt.mp hlt)
      rw [hmin]
      exact ih x₀

private lemma foldl_min_le_init {β : Type*} (f : β → ℝ) (a : ℝ) (ys : List β) :
    ys.foldl (fun acc x ↦ min acc (f x)) a ≤ a := by
  induction ys generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (ih (min a (f x))).trans (min_le_left _ _)

private lemma foldl_min_le_of_mem {β : Type*} (f : β → ℝ) (x₀ : β) (xs : List β) {y : β}
    (hy : y ∈ x₀ :: xs) :
    xs.foldl (fun acc x ↦ min acc (f x)) (f x₀) ≤ f y := by
  have hgen : ∀ (a : ℝ) (ys : List β) (z : β), z ∈ ys →
      ys.foldl (fun acc x ↦ min acc (f x)) a ≤ f z := by
    intro a ys
    induction ys generalizing a with
    | nil => intro _ hz; cases hz
    | cons x xs ih =>
      intro z hz
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact (foldl_min_le_init f (min a (f z)) xs).trans (min_le_right _ _)
      · exact ih (min a (f x)) z hz'
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact foldl_min_le_init f (f y) xs
  · exact hgen (f x₀) xs y hy'

/-- The optimal pair `(D̄_opt, R̄_opt) := pbaAlgorithmDR ...` achieves
`D̄_opt + lam * R̄_opt = pbaAlgorithmObj ...`. -/
theorem pbaAlgorithmDR_obj {d : ℕ} (σSq : Fin d → ℝ) (noiseVar γ lam : ℝ) :
    (pbaAlgorithmDR σSq noiseVar γ lam).1 + lam * (pbaAlgorithmDR σSq noiseVar γ lam).2 =
      pbaAlgorithmObj σSq noiseVar γ lam := by
  rw [pbaAlgorithmDR, pbaAlgorithmObj, pbaCandidateList]
  exact (foldl_min_eq_foldl_argMin (fun p : ℝ × ℝ ↦ p.1 + lam * p.2) _ _).symm

/-- For every `(r, isEven)` candidate with `r ≤ d̄` (`r = 0` when `isEven = false`, or `1 ≤ r ≤ d̄`
for either parity), `pbaAlgorithmObj` is at most `pbaAlgDist ... + lam * pbaAlgRate ...`. -/
theorem pbaAlgorithmObj_le_candidate {d : ℕ} (σSq : Fin d → ℝ) (noiseVar γ lam : ℝ)
    {r : ℕ} {isEven : Bool}
    (hr : (r = 0 ∧ isEven = false) ∨
      (1 ≤ r ∧ r ≤ pbaCutoffCount σSq (γ * noiseVar) (lam / (2 * (γ * noiseVar))))) :
    pbaAlgorithmObj σSq noiseVar γ lam ≤
      pbaAlgDist σSq noiseVar γ lam r isEven +
        lam * pbaAlgRate σSq noiseVar γ lam r isEven := by
  set p0 := (pbaAlgDist σSq noiseVar γ lam 0 false, pbaAlgRate σSq noiseVar γ lam 0 false)
  have hmem : (pbaAlgDist σSq noiseVar γ lam r isEven,
      pbaAlgRate σSq noiseVar γ lam r isEven) ∈ p0 :: pbaCandidateList σSq noiseVar γ lam := by
    rcases hr with ⟨rfl, rfl⟩ | ⟨hr1, hrd⟩
    · exact List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      rw [List.mem_flatMap]
      refine ⟨r - 1, List.mem_range.mpr (by omega), ?_⟩
      have hsub : r - 1 + 1 = r := by omega
      rw [hsub]
      cases isEven <;> simp
  exact foldl_min_le_of_mem (fun p : ℝ × ℝ ↦ p.1 + lam * p.2) p0
    (pbaCandidateList σSq noiseVar γ lam) hmem

/-- Every valid candidate `(r, isEven)` (`r = 0` or `1 ≤ r ≤ d̄`) yields a distortion vector
`D = pbaAlgDistVec σSq α μ r isEven` with `D i ∈ Set.Ioc 0 (σSq i / α)` and
`pbaAlgDist ... + lam * pbaAlgRate ... = α * pbaReducedObj σSq α μ D`. -/
theorem pbaAlgDistVec_mem_and_obj {d : ℕ} {σSq : Fin d → ℝ} (hanti : Antitone σSq)
    (hσSq : ∀ i, 0 < σSq i) {noiseVar γ lam : ℝ} (hσ : 0 < noiseVar) (hγ : 0 < γ)
    (hα2 : 2 < γ * noiseVar) (hlam : 0 < lam) {r : ℕ} {isEven : Bool}
    (hr : (r = 0 ∧ isEven = false) ∨
      (1 ≤ r ∧ r ≤ pbaCutoffCount σSq (γ * noiseVar) (lam / (2 * (γ * noiseVar))))) :
    let α := γ * noiseVar
    let μ := lam / (2 * α)
    let D := pbaAlgDistVec σSq α μ r isEven
    (∀ i, D i ∈ Set.Ioc 0 (σSq i / α)) ∧
      pbaAlgDist σSq noiseVar γ lam r isEven +
        lam * pbaAlgRate σSq noiseVar γ lam r isEven =
      α * pbaReducedObj σSq α μ D := by
  intro α μ D
  have hα1 : 1 < α := lt_trans one_lt_two hα2
  have hα_pos : 0 < α := by linarith
  have hμ_pos : 0 < μ := div_pos hlam (by positivity)
  have hμ_lt_of_lt_r : ∀ i : Fin d, i.1 < r → μ < σSq i / (4 * (α - 1)) := by
    intro i hi
    rcases hr with ⟨rfl, _⟩ | ⟨_, hrd⟩
    · omega
    · exact (lt_pbaCutoffCount_iff hanti hα1 μ i).mp (lt_of_lt_of_le hi hrd)
  have hmem : ∀ i : Fin d, D i ∈ Set.Ioc 0 (σSq i / α) := fun i ↦ by
    dsimp only [D, pbaAlgDistVec]
    cases isEven
    · simp only [Bool.not_false, ↓reduceIte]
      split_ifs with hi
      · obtain ⟨_, _, hm_pos, hm_lt, hmid_lt, _, _⟩ :=
          pbaRoots_bounds (hσSq i) hα2 hμ_pos (hμ_lt_of_lt_r i hi)
        exact ⟨hm_pos, (hm_lt.trans hmid_lt).le⟩
      · exact ⟨div_pos (hσSq i) hα_pos, le_rfl⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hi1 hi2
      · obtain ⟨_, _, hm_pos, hm_lt, hmid_lt, _, _⟩ :=
          pbaRoots_bounds (hσSq i) hα2 hμ_pos (hμ_lt_of_lt_r i (by omega))
        exact ⟨hm_pos, (hm_lt.trans hmid_lt).le⟩
      · obtain ⟨_, _, _, _, _, hp_gt, _⟩ :=
          pbaRoots_bounds (hσSq i) hα2 hμ_pos (hμ_lt_of_lt_r i (by omega))
        rw [pbaClampedRootPlus_def]
        exact ⟨lt_min (lt_trans (div_pos (hσSq i) (by positivity)) hp_gt)
          (div_pos (hσSq i) hα_pos), min_le_right _ _⟩
      · exact ⟨div_pos (hσSq i) hα_pos, le_rfl⟩
  refine ⟨hmem, ?_⟩
  rw [pbaAlgDist_def, pbaAlgRate_def, pbaReducedObj_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pbaReducedTerm_def]
  have hα0 : α ≠ 0 := hα_pos.ne'
  dsimp only [α, μ, D]
  field_simp [hα0]

private lemma pbaRootMinus_term_sub_right_antitone {α μ : ℝ} (hα : 2 < α) (hμ : 0 < μ) :
    AntitoneOn
      (fun s ↦ pbaReducedTerm s α μ (pbaRootMinus s α μ) - pbaReducedTerm s α μ (s / α))
      (Set.Ioi (4 * μ * (α - 1))) := by
  have hα1 : 0 < α - 1 := by linarith
  have hα_pos : 0 < α := by linarith
  let g : ℝ → ℝ := fun s ↦
    pbaReducedTerm s α μ (pbaRootMinus s α μ) - pbaReducedTerm s α μ (s / α)
  let h : ℝ → ℝ := fun s ↦
    s / (2 * (α - 1)) * (1 - pbaDiscriminant s α μ) +
      μ * (Real.log (s / (4 * μ)) + 2 * Real.log (1 + pbaDiscriminant s α μ)) - s / α
  have heq : Set.EqOn g h (Set.Ioi (4 * μ * (α - 1))) := by
    intro s hs
    have hs_gt : 4 * μ * (α - 1) < s := hs
    have hs_pos : 0 < s := lt_trans (by positivity) hs_gt
    have hμ_lt : μ < s / (4 * (α - 1)) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have h1 := half_pbaRateTerm_rootMinus hs_pos hα hμ hμ_lt
    have hdiv_s : s / (s / α) = α := by field_simp [hs_pos.ne', hα_pos.ne']
    have h2 : pbaRateTerm s α (s / α) = 0 := by
      rw [pbaRateTerm_def, hdiv_s]
      simp
    have h1' : pbaRateTerm s α (pbaRootMinus s α μ) =
        Real.log (s / (4 * μ)) + 2 * Real.log (1 + pbaDiscriminant s α μ) := by linarith
    dsimp only [g, h]
    rw [pbaReducedTerm_def, pbaReducedTerm_def]
    rw [pbaRootMinus_def] at h1' ⊢
    rw [h2, h1']
    ring
  have hderiv : ∀ s ∈ Set.Ioi (4 * μ * (α - 1)),
      HasDerivAt h (2 * μ / (s * (1 + pbaDiscriminant s α μ)) - 1 / α) s := by
    intro s hs
    have hs_gt : 4 * μ * (α - 1) < s := hs
    have hs_pos : 0 < s := lt_trans (by positivity) hs_gt
    have hμ_lt : μ < s / (4 * (α - 1)) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    obtain ⟨hc_pos, hc_lt, _, _, _, _, _⟩ := pbaRoots_bounds hs_pos hα hμ hμ_lt
    set c := pbaDiscriminant s α μ
    have harg_pos : 0 < 1 - 4 * μ * (α - 1) / s := by
      rw [sub_pos, div_lt_one hs_pos]; exact hs_gt
    have hc2 : c ^ 2 = 1 - 4 * μ * (α - 1) / s := Real.sq_sqrt harg_pos.le
    have h1pc_pos : 0 < 1 + c := by linarith
    have hd_arg : HasDerivAt (fun x ↦ 1 - 4 * μ * (α - 1) / x)
        (4 * μ * (α - 1) / s ^ 2) s := by
      have hdiv := (hasDerivAt_const s (4 * μ * (α - 1))).div (hasDerivAt_id s) hs_pos.ne'
      refine (hdiv.const_sub 1).congr_deriv ?_
      change -((0 * id s - 4 * μ * (α - 1) * 1) / id s ^ 2) = 4 * μ * (α - 1) / s ^ 2
      simp only [id_eq]
      ring
    have hd_c : HasDerivAt (fun x ↦ pbaDiscriminant x α μ)
        (2 * μ * (α - 1) / (s ^ 2 * c)) s := by
      have hsq := (hd_arg.sqrt harg_pos.ne')
      refine hsq.congr_deriv ?_
      change (4 * μ * (α - 1) / s ^ 2) / (2 * c) = 2 * μ * (α - 1) / (s ^ 2 * c)
      field_simp [hs_pos.ne', hc_pos.ne']
      ring
    have hd_lin : HasDerivAt (fun x ↦ x / (2 * (α - 1)) * (1 - pbaDiscriminant x α μ))
        ((1 - c) / (2 * (α - 1)) - s / (2 * (α - 1)) * (2 * μ * (α - 1) / (s ^ 2 * c))) s := by
      have h1 := ((hasDerivAt_id s).div_const (2 * (α - 1))).mul (hd_c.const_sub 1)
      refine h1.congr_deriv ?_
      change 1 / (2 * (α - 1)) * (1 - c) + s / (2 * (α - 1)) * -(2 * μ * (α - 1) / (s ^ 2 * c)) =
        (1 - c) / (2 * (α - 1)) - s / (2 * (α - 1)) * (2 * μ * (α - 1) / (s ^ 2 * c))
      ring
    have hd_log1 : HasDerivAt (fun x ↦ Real.log (x / (4 * μ))) (1 / s) s := by
      have hdiv : HasDerivAt (fun x ↦ x / (4 * μ)) (1 / (4 * μ)) s := by
        simpa using (hasDerivAt_id s).div_const (4 * μ)
      refine (hdiv.log (div_pos hs_pos (by positivity)).ne').congr_deriv ?_
      field_simp [hs_pos.ne', hμ.ne']
    have hd_log2 : HasDerivAt (fun x ↦ 2 * Real.log (1 + pbaDiscriminant x α μ))
        (2 * ((2 * μ * (α - 1) / (s ^ 2 * c)) / (1 + c))) s := by
      have hlog := (hd_c.const_add 1).log h1pc_pos.ne'
      exact hlog.const_mul 2
    have hd_all := ((hd_lin.add ((hd_log1.add hd_log2).const_mul μ)).sub
      ((hasDerivAt_id s).div_const α))
    refine hd_all.congr_deriv ?_
    have hsub_c : 4 * μ * (α - 1) = s * (1 - c ^ 2) := by
      rw [hc2]; field_simp [hs_pos.ne']; ring
    have h1 : (1 - c) / (2 * (α - 1)) = 2 * μ / (s * (1 + c)) := by
      rw [div_eq_div_iff (by positivity) (mul_pos hs_pos h1pc_pos).ne']
      calc (1 - c) * (s * (1 + c)) = s * (1 - c ^ 2) := by ring
        _ = 4 * μ * (α - 1) := hsub_c.symm
        _ = 2 * μ * (2 * (α - 1)) := by ring
    have h2 : s / (2 * (α - 1)) * (2 * μ * (α - 1) / (s ^ 2 * c)) = μ / (s * c) := by
      field_simp [hα1.ne', hs_pos.ne', hc_pos.ne']
    have h3 : μ * (2 * ((2 * μ * (α - 1) / (s ^ 2 * c)) / (1 + c))) =
        μ / (s * c) - μ / s := by
      have h4 : 4 * μ * (α - 1) = s * (1 - c) * (1 + c) := by
        calc 4 * μ * (α - 1) = s * (1 - c ^ 2) := hsub_c
          _ = s * (1 - c) * (1 + c) := by ring
      field_simp [hs_pos.ne', hc_pos.ne', h1pc_pos.ne']
      calc μ * 2 ^ 2 * (α - 1) = 4 * μ * (α - 1) := by ring
        _ = s * (1 - c) * (1 + c) := h4
        _ = s * (1 + c) * (1 - c) := by ring
    rw [h1, h2]
    linear_combination h3
  have hanti_h : AntitoneOn h (Set.Ioi (4 * μ * (α - 1))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Ioi] at hs
    rw [(hderiv s hs).deriv]
    have hs_gt : 4 * μ * (α - 1) < s := hs
    have hs_pos : 0 < s := lt_trans (by positivity) hs_gt
    have hμ_lt : μ < s / (4 * (α - 1)) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    obtain ⟨hc_pos, _, _, _, _, _, _⟩ := pbaRoots_bounds hs_pos hα hμ hμ_lt
    have hbig : 2 * α * μ < s * (1 + pbaDiscriminant s α μ) := by
      have h1 : 4 * μ * (α - 1) < s * (1 + pbaDiscriminant s α μ) := by nlinarith
      nlinarith
    rw [sub_nonpos, div_le_div_iff₀ (mul_pos hs_pos (by linarith)) hα_pos]
    nlinarith
  intro x hx y hy hxy
  change g y ≤ g x
  rw [heq hx, heq hy]
  exact hanti_h hx hy hxy

/-- **Reduced global optimality of `pbaAlgorithmObj`**: for antitone positive `σSq`, `0 < noiseVar`,
`2 < γ * noiseVar`, `0 < lam`, and any `D` in `∏ i, (0, σSq i / (γ * noiseVar)]`,
`pbaAlgorithmObj σSq noiseVar γ lam ≤`
`(γ * noiseVar) * pbaReducedObj σSq (γ * noiseVar) (lam / (2 * (γ * noiseVar))) D`. -/
theorem pbaAlgorithmObj_le_mul_pbaReducedObj {d : ℕ} {σSq : Fin d → ℝ} (hanti : Antitone σSq)
    (hσSq : ∀ i, 0 < σSq i) {noiseVar γ lam : ℝ} (hσ : 0 < noiseVar) (hγ : 0 < γ)
    (hα2 : 2 < γ * noiseVar) (hlam : 0 < lam) {D : Fin d → ℝ}
    (hD : ∀ i, D i ∈ Set.Ioc 0 (σSq i / (γ * noiseVar))) :
    pbaAlgorithmObj σSq noiseVar γ lam ≤
      (γ * noiseVar) * pbaReducedObj σSq (γ * noiseVar) (lam / (2 * (γ * noiseVar))) D := by
  set α := γ * noiseVar
  set μ := lam / (2 * α)
  set dBar := pbaCutoffCount σSq α μ
  have hα1 : 1 < α := lt_trans one_lt_two hα2
  have hα_pos : 0 < α := by linarith
  have hμ_pos : 0 < μ := div_pos hlam (by positivity)
  let P : Fin d → Prop := fun i ↦
    i.1 < dBar ∧
      pbaReducedTerm (σSq i) α μ (pbaRootMinus (σSq i) α μ) ≤
        pbaReducedTerm (σSq i) α μ (σSq i / α)
  classical
  let F : Finset (Fin d) := Finset.univ.filter P
  have hdown : ∀ i j : Fin d, j ≤ i → P i → P j := by
    intro i j hji ⟨hi_lt, hi_le⟩
    have hj_lt : j.1 < dBar := lt_of_le_of_lt hji hi_lt
    refine ⟨hj_lt, ?_⟩
    have hi_gt : σSq i ∈ Set.Ioi (4 * μ * (α - 1)) := by
      rw [Set.mem_Ioi]
      have h1 := (lt_pbaCutoffCount_iff hanti hα1 μ i).mp hi_lt
      have h2 := (lt_div_iff₀ (by positivity : 0 < 4 * (α - 1))).mp h1
      linarith
    have hj_gt : σSq j ∈ Set.Ioi (4 * μ * (α - 1)) := by
      rw [Set.mem_Ioi]
      have h1 := (lt_pbaCutoffCount_iff hanti hα1 μ j).mp hj_lt
      have h2 := (lt_div_iff₀ (by positivity : 0 < 4 * (α - 1))).mp h1
      linarith
    have hdiff := pbaRootMinus_term_sub_right_antitone hα2 hμ_pos hi_gt hj_gt (hanti hji)
    linarith
  have hF_prefix : ∀ i : Fin d, P i ↔ i.1 < F.card := by
    let ind : Fin d → ℝ := fun i ↦ if P i then 1 else 0
    have hind_anti : Antitone ind := fun j i hji ↦ by
      dsimp only [ind]
      split_ifs with hi hj
      · exact le_rfl
      · exact absurd (hdown i j hji hi) hj
      · exact zero_le_one
      · exact le_rfl
    have hcard_eq : (Finset.univ.filter fun i : Fin d ↦ 0 < ind i) = F := by
      ext i
      simp only [F, ind, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h <;> simp [h]
    intro i
    have h := antitone_pos_iff_lt_card hind_anti i
    rw [hcard_eq] at h
    dsimp only [ind] at h
    split_ifs at h with hp
    · exact ⟨fun _ ↦ h.mp zero_lt_one, fun _ ↦ hp⟩
    · exact ⟨fun h0 ↦ absurd h0 hp, fun hlt ↦ absurd (h.mpr hlt) (by norm_num)⟩
  set r := F.card
  have hr_le : r ≤ dBar := by
    have hsub : F ⊆ Finset.univ.filter fun i : Fin d ↦ i.1 < dBar := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    calc F.card ≤ (Finset.univ.filter fun i : Fin d ↦ i.1 < dBar).card :=
          Finset.card_le_card hsub
      _ ≤ dBar := by
          have hd_le : dBar ≤ d := pbaCutoffCount_le σSq α μ
          have himg : (Finset.univ.filter fun i : Fin d ↦ i.1 < dBar) =
              Finset.univ.map (Fin.castLEEmb hd_le) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Fin.castLEEmb_apply]
            exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
          rw [himg, Finset.card_map, Finset.card_fin]
  have hr_valid : (r = 0 ∧ false = false) ∨ (1 ≤ r ∧ r ≤ dBar) := by
    by_cases hr0 : r = 0
    · exact Or.inl ⟨hr0, rfl⟩
    · exact Or.inr ⟨Nat.pos_of_ne_zero hr0, hr_le⟩
  have hcand_le : pbaReducedObj σSq α μ (pbaAlgDistVec σSq α μ r false) ≤
      pbaReducedObj σSq α μ D := by
    rw [pbaReducedObj_def, pbaReducedObj_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [pbaAlgDistVec_def, Bool.not_false, ↓reduceIte]
    by_cases hir : i.1 < r
    · simp only [hir, ↓reduceIte]
      obtain ⟨hi_dbar, hi_le⟩ := (hF_prefix i).mpr hir
      have hμ_lt := (lt_pbaCutoffCount_iff hanti hα1 μ i).mp hi_dbar
      have hmin := pbaReducedTerm_min_le_of_lt_cutoff (hσSq i) hα2 hμ_pos hμ_lt
        (hD i).1 (hD i).2
      exact (le_min le_rfl hi_le).trans hmin
    · simp only [hir, ↓reduceIte]
      by_cases hid : i.1 < dBar
      · have hnotP : ¬ P i := fun hp ↦ hir ((hF_prefix i).mp hp)
        have hgt : pbaReducedTerm (σSq i) α μ (σSq i / α) ≤
            pbaReducedTerm (σSq i) α μ (pbaRootMinus (σSq i) α μ) := by
          by_contra hlt
          exact hnotP ⟨hid, le_of_not_ge hlt⟩
        have hμ_lt := (lt_pbaCutoffCount_iff hanti hα1 μ i).mp hid
        have hmin := pbaReducedTerm_min_le_of_lt_cutoff (hσSq i) hα2 hμ_pos hμ_lt
          (hD i).1 (hD i).2
        exact (le_min hgt le_rfl).trans hmin
      · have hμ_ge : σSq i / (4 * (α - 1)) ≤ μ :=
          not_lt.mp (mt (lt_pbaCutoffCount_iff hanti hα1 μ i).mpr hid)
        exact pbaReducedTerm_ge_right_of_cutoff_le (hσSq i) hα2 hμ_ge (hD i).1 (hD i).2
  have hcand := pbaAlgorithmObj_le_candidate σSq noiseVar γ lam hr_valid
  obtain ⟨_, hobj_eq⟩ := pbaAlgDistVec_mem_and_obj hanti hσSq hσ hγ hα2 hlam hr_valid
  have hmul : α * pbaReducedObj σSq α μ (pbaAlgDistVec σSq α μ r false) ≤
      α * pbaReducedObj σSq α μ D := mul_le_mul_of_nonneg_left hcand_le hα_pos.le
  linarith

/-- Explicit eigenbasis-aligned encoder matrix realizing the `(D̄_opt, R̄_opt)` pair returned by
`pbaAlgorithmDR`. -/
noncomputable def pbaAlgorithmEncoder {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.IsHermitian)
    (noiseVar γ lam : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let σSq := sortedEigenvalues hK
  let α := γ * noiseVar
  let μ := lam / (2 * α)
  let p0 := (pbaAlgDist σSq noiseVar γ lam 0 false, pbaAlgRate σSq noiseVar γ lam 0 false)
  let bestVec :=
    (List.range (pbaCutoffCount σSq α μ)).foldl
      (fun (acc : ℝ × (Fin d → ℝ)) k ↦
        let r := k + 1
        let dOdd := pbaAlgDistVec σSq α μ r false
        let vOdd := pbaAlgDist σSq noiseVar γ lam r false +
          lam * pbaAlgRate σSq noiseVar γ lam r false
        let acc1 := if vOdd < acc.1 then (vOdd, dOdd) else acc
        let dEven := pbaAlgDistVec σSq α μ r true
        let vEven := pbaAlgDist σSq noiseVar γ lam r true +
          lam * pbaAlgRate σSq noiseVar γ lam r true
        if vEven < acc1.1 then (vEven, dEven) else acc1)
      (p0.1 + lam * p0.2, pbaAlgDistVec σSq α μ 0 false)
  sortedEigenMatrix hK * diagonal fun i ↦
    pbaScalingOfDistortion (σSq i) noiseVar γ (bestVec.2 i)

private lemma foldl_range_obj_vec_eq {d : ℕ} {σSq : Fin d → ℝ} (hanti : Antitone σSq)
    (hσSq : ∀ i, 0 < σSq i) {noiseVar γ lam : ℝ} (hσ : 0 < noiseVar) (hγ : 0 < γ)
    (hα2 : 2 < γ * noiseVar) (hlam : 0 < lam) :
    let α := γ * noiseVar
    let μ := lam / (2 * α)
    let p0 := (pbaAlgDist σSq noiseVar γ lam 0 false, pbaAlgRate σSq noiseVar γ lam 0 false)
    let res := (List.range (pbaCutoffCount σSq α μ)).foldl
      (fun (acc : ℝ × (Fin d → ℝ)) k ↦
        let r := k + 1
        let dOdd := pbaAlgDistVec σSq α μ r false
        let vOdd := pbaAlgDist σSq noiseVar γ lam r false +
          lam * pbaAlgRate σSq noiseVar γ lam r false
        let acc1 := if vOdd < acc.1 then (vOdd, dOdd) else acc
        let dEven := pbaAlgDistVec σSq α μ r true
        let vEven := pbaAlgDist σSq noiseVar γ lam r true +
          lam * pbaAlgRate σSq noiseVar γ lam r true
        if vEven < acc1.1 then (vEven, dEven) else acc1)
      (p0.1 + lam * p0.2, pbaAlgDistVec σSq α μ 0 false)
    res.1 = pbaAlgorithmObj σSq noiseVar γ lam ∧
      (∀ i, res.2 i ∈ Set.Ioc 0 (σSq i / α)) ∧
      α * pbaReducedObj σSq α μ res.2 = res.1 := by
  intro α μ p0 res
  set dBar := pbaCutoffCount σSq α μ
  have h0_mem_obj := pbaAlgDistVec_mem_and_obj hanti hσSq hσ hγ hα2 hlam
    (Or.inl ⟨rfl, rfl⟩ : (0 = 0 ∧ false = false) ∨ (1 ≤ 0 ∧ 0 ≤ dBar))
  have hinv : ∀ n : ℕ, n ≤ dBar →
      let r_n := (List.range n).foldl
        (fun (acc : ℝ × (Fin d → ℝ)) k ↦
          let r := k + 1
          let dOdd := pbaAlgDistVec σSq α μ r false
          let vOdd := pbaAlgDist σSq noiseVar γ lam r false +
            lam * pbaAlgRate σSq noiseVar γ lam r false
          let acc1 := if vOdd < acc.1 then (vOdd, dOdd) else acc
          let dEven := pbaAlgDistVec σSq α μ r true
          let vEven := pbaAlgDist σSq noiseVar γ lam r true +
            lam * pbaAlgRate σSq noiseVar γ lam r true
          if vEven < acc1.1 then (vEven, dEven) else acc1)
        (p0.1 + lam * p0.2, pbaAlgDistVec σSq α μ 0 false)
      r_n.1 = ((List.range n).flatMap fun k ↦
        let r := k + 1
        [(pbaAlgDist σSq noiseVar γ lam r false, pbaAlgRate σSq noiseVar γ lam r false),
         (pbaAlgDist σSq noiseVar γ lam r true, pbaAlgRate σSq noiseVar γ lam r true)]).foldl
        (fun acc p ↦ min acc (p.1 + lam * p.2)) (p0.1 + lam * p0.2) ∧
      (∀ i, r_n.2 i ∈ Set.Ioc 0 (σSq i / α)) ∧
      α * pbaReducedObj σSq α μ r_n.2 = r_n.1 := by
    intro n hn
    induction n with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, List.flatMap_nil]
      exact ⟨trivial, h0_mem_obj.1, h0_mem_obj.2.symm⟩
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih (Nat.le_of_succ_le hn)
      rw [List.range_succ, List.foldl_append, List.flatMap_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, List.flatMap_cons, List.flatMap_nil]
      have hodd := pbaAlgDistVec_mem_and_obj hanti hσSq hσ hγ hα2 hlam
        (Or.inr ⟨by omega, hn⟩ : (k + 1 = 0 ∧ false = false) ∨ (1 ≤ k + 1 ∧ k + 1 ≤ dBar))
      have heven := pbaAlgDistVec_mem_and_obj hanti hσSq hσ hγ hα2 hlam
        (Or.inr ⟨by omega, hn⟩ : (k + 1 = 0 ∧ true = false) ∨ (1 ≤ k + 1 ∧ k + 1 ≤ dBar))
      rw [← ih1]
      split_ifs with h1 h2 h3
      · exact ⟨by simp [min_eq_right h1.le, min_eq_right h2.le], heven.1, heven.2.symm⟩
      · exact ⟨by simp [min_eq_right h1.le, min_eq_left (not_lt.mp h2)], hodd.1, hodd.2.symm⟩
      · exact ⟨by simp [min_eq_left (not_lt.mp h1), min_eq_right h3.le], heven.1, heven.2.symm⟩
      · exact ⟨by simp [min_eq_left (not_lt.mp h1), min_eq_left (not_lt.mp h3)], ih2, ih3⟩
  obtain ⟨h1, h2, h3⟩ := hinv dBar le_rfl
  refine ⟨?_, h2, h3⟩
  rw [pbaAlgorithmObj, pbaCandidateList, List.foldl_cons, min_self]
  exact h1

/-- `pbaAlgorithmEncoder` achieves `pbaLagrangian K noiseVar γ lam (pbaAlgorithmEncoder ...) =
pbaAlgorithmObj (sortedEigenvalues hK.isHermitian) noiseVar γ lam`. -/
theorem pbaLagrangian_pbaAlgorithmEncoder {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    {noiseVar γ lam : ℝ} (hσ : 0 < noiseVar) (hγ : 0 < γ) (hα2 : 2 < γ * noiseVar)
    (hlam : 0 < lam) :
    pbaLagrangian K noiseVar γ lam (pbaAlgorithmEncoder hK.isHermitian noiseVar γ lam) =
      pbaAlgorithmObj (sortedEigenvalues hK.isHermitian) noiseVar γ lam := by
  obtain ⟨h1, h2, h3⟩ := foldl_range_obj_vec_eq (sortedEigenvalues_antitone hK.isHermitian)
    (sortedEigenvalues_pos hK) hσ hγ hα2 hlam
  rw [pbaAlgorithmEncoder, pbaLagrangian_diagEncoder hK.posSemidef hσ,
    pbaDiagLagrangian_pbaScalingOfDistortion (sortedEigenvalues_pos hK) hσ hγ lam h2, h3, h1]

/-- **Global Lagrangian optimality of the PBA algorithm**:
For `K.PosDef`, `0 < noiseVar`, `0 < γ`, `2 < γ * noiseVar` (`γ > 2 / noiseVar`), and `0 < lam`,
the output `(D̄_opt, R̄_opt) = pbaAlgorithmDR (sortedEigenvalues hK.isHermitian) noiseVar γ lam`
satisfies:
1. `D̄_opt + lam * R̄_opt` equals the global infimum of `pbaLagrangian K noiseVar γ lam W` over all
   encoder matrices `W : Matrix (Fin d) (Fin d) ℝ`, and
2. `D̄_opt + lam * R̄_opt` is attained by
   `W_opt = pbaAlgorithmEncoder hK.isHermitian noiseVar γ lam`.
-/
theorem eq_PBA_OPT_LAGRANGE {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    {noiseVar γ lam : ℝ} (hσ : 0 < noiseVar) (hγ : 0 < γ) (hα2 : 2 < γ * noiseVar)
    (hlam : 0 < lam) :
    let σSq := sortedEigenvalues hK.isHermitian
    let out := pbaAlgorithmDR σSq noiseVar γ lam
    let Wopt := pbaAlgorithmEncoder hK.isHermitian noiseVar γ lam
    out.1 + lam * out.2 =
      sInf {v : ℝ | ∃ W : Matrix (Fin d) (Fin d) ℝ, pbaLagrangian K noiseVar γ lam W = v} ∧
    pbaLagrangian K noiseVar γ lam Wopt = out.1 + lam * out.2 ∧
    (∀ W : Matrix (Fin d) (Fin d) ℝ, out.1 + lam * out.2 ≤ pbaLagrangian K noiseVar γ lam W) := by
  intro σSq out Wopt
  have hobj_eq : out.1 + lam * out.2 = pbaAlgorithmObj σSq noiseVar γ lam :=
    pbaAlgorithmDR_obj σSq noiseVar γ lam
  have hach : pbaLagrangian K noiseVar γ lam Wopt = out.1 + lam * out.2 :=
    (pbaLagrangian_pbaAlgorithmEncoder hK hσ hγ hα2 hlam).trans hobj_eq.symm
  have hlb : ∀ W : Matrix (Fin d) (Fin d) ℝ,
      out.1 + lam * out.2 ≤ pbaLagrangian K noiseVar γ lam W := by
    intro W
    obtain ⟨s, hs_le⟩ := pbaDiagLagrangian_le_pbaLagrangian hK hσ hγ hlam.le W
    rw [pbaDiagLagrangian_eq_mul_pbaReducedObj (sortedEigenvalues_pos hK) hσ hγ lam s] at hs_le
    have hD_mem : ∀ i, pbaDistortionOfScaling (σSq i) noiseVar γ (s i) ∈
        Set.Ioc 0 (σSq i / (γ * noiseVar)) := fun i ↦
      pbaDistortionOfScaling_mem_Ioc (sortedEigenvalues_pos hK i) hσ hγ (s i)
    have halg_le := pbaAlgorithmObj_le_mul_pbaReducedObj
      (sortedEigenvalues_antitone hK.isHermitian) (sortedEigenvalues_pos hK) hσ hγ hα2 hlam
      hD_mem
    linarith
  set S : Set ℝ := {v : ℝ | ∃ W : Matrix (Fin d) (Fin d) ℝ, pbaLagrangian K noiseVar γ lam W = v}
  have hne : S.Nonempty := ⟨_, Wopt, rfl⟩
  have hbdd : BddBelow S := ⟨out.1 + lam * out.2, fun v ⟨W, hv⟩ ↦ hv ▸ hlb W⟩
  have hsinf : sInf S = out.1 + lam * out.2 :=
    le_antisymm (csInf_le hbdd ⟨Wopt, hach⟩) (le_csInf hne fun v ⟨W, hv⟩ ↦ hv ▸ hlb W)
  exact ⟨hsinf.symm, hach, hlb⟩

end PBAAlgorithmAndOptimality

end Papers.arxiv_2106_02796
