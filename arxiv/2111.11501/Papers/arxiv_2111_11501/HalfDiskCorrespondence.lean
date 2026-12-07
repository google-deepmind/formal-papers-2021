module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Emmanuel Frion,
   Jean-Pierre Gazeau, "Quantum Description of Angles in the Plane", arXiv:2111.11501 (v2),
   https://arxiv.org/abs/2111.11501, DOI: https://doi.org/10.14311/AP.2022.62.0008. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11501.QuantumAnglesDefs

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper Half-Disk Parameterization of Real `2 × 2` Density Matrices

This module formalizes the one-to-one correspondence between the upper half-disk `(r, φ)`
(`0 ≤ r ≤ 1`, `0 ≤ φ < π`, collapsed at `r = 0`) and real `2 × 2` density matrices in
Section 3.1 of Beneduci, Frion, and Gazeau, *Quantum Description of Angles in the Plane*
(`arXiv:2111.11501v2`), under standard Lean axioms.

## Main declarations

- `UpperHalfDisk`: upper closed unit half-disk `{(x, y) | x² + y² ≤ 1 ∧ (y > 0 ∨ y = 0 ∧ x ≥ 0)}`.
- `exists_mixedState_eq_of_isDensityMatrix`, `mixedState_injOn`: surjectivity of `(r, φ) ↦ ρ_{r,φ}`
  on `[0, 1] × [0, π)` and polar injectivity on `(0, 1] × [0, π)`.
- `upperHalfDiskEquivDensityMatrix`: explicit bijection between `UpperHalfDisk` and real `2 × 2`
  `Matrix.IsDensityMatrix` states.

## Source correspondence

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`), Section 3.1:
- Lines 384–395: `UpperHalfDisk`,
  `exists_mixedState_eq_of_isDensityMatrix`, `mixedState_injOn`,
  `upperHalfDiskEquivDensityMatrix`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2111_11501

section HalfDiskCorrespondence

/-- The upper half-disk `D₊ = {(x, y) ∈ ℝ² | x² + y² ≤ 1 ∧ (0 < y ∨ (y = 0 ∧ 0 ≤ x))}`,
parameterized in polar coordinates by `(r, φ) ∈ [0, 1] × [0, π)` with origin at `r = 0`. -/
def UpperHalfDisk : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ (0 < p.2 ∨ (p.2 = 0 ∧ 0 ≤ p.1))}

lemma mem_upperHalfDisk_iff (p : ℝ × ℝ) :
    p ∈ UpperHalfDisk ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ (0 < p.2 ∨ (p.2 = 0 ∧ 0 ≤ p.1)) := Iff.rfl

private noncomputable def polarToHalfDisk (r φ : ℝ) : ℝ × ℝ :=
  (r * Real.cos φ, r * Real.sin φ)

private lemma polarToHalfDisk_mem {r φ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hφ0 : 0 ≤ φ) (hφπ : φ < Real.pi) :
    polarToHalfDisk r φ ∈ UpperHalfDisk := by
  refine ⟨?_, ?_⟩
  · simp only [polarToHalfDisk]
    calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
        = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ ≤ 1 := by nlinarith
  · by_cases hr : r = 0
    · right; simp [polarToHalfDisk, hr]
    · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      by_cases hφ : φ = 0
      · right; simp [polarToHalfDisk, hφ, hr0]
      · left
        exact mul_pos hrp (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hφ0 (Ne.symm hφ)) hφπ)

private noncomputable def halfDiskToMatrix (p : UpperHalfDisk) :
    {ρ : Matrix (Fin 2) (Fin 2) ℝ // ρ.IsDensityMatrix} :=
  ⟨let r := Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2)
   if r = 0 then (1 / 2 : ℝ) • 1
   else mixedState r (Complex.arg ((p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I)),
   by
    dsimp only
    split_ifs with hr
    · exact Matrix.isDensityMatrix_iff.mpr ⟨(Matrix.PosSemidef.one).smul (by norm_num), by
        rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; norm_num⟩
    · have hr_le : Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt p.2.1
      exact mixedState_isDensityMatrix (Real.sqrt_nonneg _) hr_le _⟩

private lemma halfDiskToMatrix_polar {r φ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hφ0 : 0 ≤ φ) (hφπ : φ < Real.pi) :
    (halfDiskToMatrix ⟨polarToHalfDisk r φ, polarToHalfDisk_mem hr0 hr1 hφ0 hφπ⟩).1 =
      mixedState r φ := by
  dsimp only [halfDiskToMatrix, polarToHalfDisk]
  have hsq : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
        = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hsqrt : Real.sqrt ((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) = r := by
    rw [hsq, Real.sqrt_sq hr0]
  rw [hsqrt]
  split_ifs with hr
  · simp [hr]
  · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hmul : ((r * Real.cos φ : ℝ) : ℂ) + ((r * Real.sin φ : ℝ) : ℂ) * Complex.I =
        (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]; push_cast; ring
    have harg :
        Complex.arg (((r * Real.cos φ : ℝ) : ℂ) + ((r * Real.sin φ : ℝ) : ℂ) * Complex.I) =
          φ := by
      rw [hmul, Complex.arg_real_mul _ hrp, Complex.arg_exp_mul_I]
      have hsub : φ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith⟩
      exact (toIocMod_eq_self Real.two_pi_pos).mpr hsub
    change mixedState r
        (Complex.arg (((r * Real.cos φ : ℝ) : ℂ) + ((r * Real.sin φ : ℝ) : ℂ) * Complex.I)) =
      mixedState r φ
    rw [harg]

private lemma densityMatrix_polar_params {ρ : Matrix (Fin 2) (Fin 2) ℝ}
    (hρ : ρ.IsDensityMatrix) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ φ ∈ Set.Ico (0 : ℝ) Real.pi, mixedState r φ = ρ := by
  let u := 2 * ρ 0 0 - 1
  let v := 2 * ρ 0 1
  let r := Real.sqrt (u ^ 2 + v ^ 2)
  have hsym : ρ 1 0 = ρ 0 1 := hρ.posSemidef.1.apply 0 1
  have htr : ρ 0 0 + ρ 1 1 = 1 := by simpa [Matrix.trace_fin_two] using hρ.trace
  have h11 : ρ 1 1 = 1 - ρ 0 0 := by linarith
  have hdet : 0 ≤ ρ.det := hρ.posSemidef.det_nonneg
  rw [Matrix.det_fin_two, hsym, h11] at hdet
  have huv : u ^ 2 + v ^ 2 ≤ 1 := by dsimp only [u, v]; nlinarith
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt huv
  by_cases hr : r = 0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, Real.pi_pos⟩, ?_⟩
    have huv0 : u ^ 2 + v ^ 2 = 0 := by
      have := congrArg (· ^ 2) hr
      rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
    have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have h00 : ρ 0 0 = 1 / 2 := by dsimp only [u] at hu; linarith
    have h01 : ρ 0 1 = 0 := by dsimp only [v] at hv; linarith
    rw [mixedState_zero_left]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, hsym, h11]; norm_num
  · have hpos : 0 < u ^ 2 + v ^ 2 :=
      lt_of_le_of_ne (by positivity) (fun h ↦ hr (by simp [r, ← h]))
    set z : ℂ := u + v * Complex.I
    have hz : z ≠ 0 := by
      intro h0
      have hx : u = 0 := by simpa [z] using congrArg Complex.re h0
      have hy : v = 0 := by simpa [z] using congrArg Complex.im h0
      simp [hx, hy] at hpos
    have hnormz : ‖z‖ = r := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [z, r, sq]
    let α := if 0 ≤ v then Complex.arg z else 2 * Real.pi + Complex.arg z
    have hα0 : 0 ≤ α / 2 := by
      dsimp only [α]
      split_ifs with hv
      · exact div_nonneg (Complex.arg_nonneg_iff.mpr (by simp [z, hv])) (by norm_num)
      · have hlb := Complex.neg_pi_lt_arg z
        linarith [Real.pi_pos]
    have hαπ : α / 2 < Real.pi := by
      dsimp only [α]
      split_ifs with hv
      · by_cases hv0 : v = 0
        · have hu_lt : u < 0 ∨ 0 < u := lt_or_gt_of_ne (fun hu0 ↦ by simp [hu0, hv0] at hpos)
          rcases hu_lt with hu_lt | hu_gt
          · have : Complex.arg z = Real.pi :=
              Complex.arg_eq_pi_iff.mpr ⟨by simp [z, hu_lt], by simp [z, hv0]⟩
            rw [this]; linarith [Real.pi_pos]
          · have : Complex.arg z = 0 :=
              Complex.arg_eq_zero_iff.mpr ⟨by simp [z, hu_gt.le], by simp [z, hv0]⟩
            rw [this]; linarith [Real.pi_pos]
        · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
          have hlt : Complex.arg z < Real.pi := by
            refine lt_of_le_of_ne (Complex.arg_le_pi z) (fun hpi ↦ ?_)
            have him : v = 0 := by simpa [z] using (Complex.arg_eq_pi_iff.mp hpi).2
            linarith
          linarith [Real.pi_pos]
      · have harg : Complex.arg z < 0 := by
          by_contra hge
          have hzim : 0 ≤ z.im := Complex.arg_nonneg_iff.mp (not_lt.mp hge)
          exact hv (by simpa [z] using hzim)
        linarith [Real.pi_pos]
    refine ⟨r, ⟨hr0, hr1⟩, α / 2, ⟨hα0, hαπ⟩, ?_⟩
    have hcos : Real.cos α = u / r := by
      dsimp only [α]
      split_ifs
      · rw [Complex.cos_arg hz, hnormz]; simp [z]
      · rw [add_comm (2 * Real.pi), Real.cos_add_two_pi, Complex.cos_arg hz, hnormz]; simp [z]
    have hsin : Real.sin α = v / r := by
      dsimp only [α]
      split_ifs
      · rw [Complex.sin_arg, hnormz]; simp [z]
      · rw [add_comm (2 * Real.pi), Real.sin_add_two_pi, Complex.sin_arg, hnormz]; simp [z]
    have h2α : 2 * (α / 2) = α := by ring
    rw [mixedState_eq_matrix]
    have h00' : ρ 0 0 = 1 / 2 + u / 2 := by dsimp only [u]; ring
    have h01' : ρ 0 1 = v / 2 := by dsimp only [v]; ring
    have h10' : ρ 1 0 = v / 2 := by rw [hsym]; dsimp only [v]; ring
    have h11' : ρ 1 1 = 1 / 2 - u / 2 := by rw [h11]; dsimp only [u]; ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h2α, hcos, hsin, h00', h01', h10', h11'] <;>
      field_simp [hr]

/-- Surjectivity of `(r, φ) ↦ ρ_{r,φ}` on `[0, 1] × [0, π)`. -/
theorem exists_mixedState_eq_of_isDensityMatrix {ρ : Matrix (Fin 2) (Fin 2) ℝ}
    (hρ : ρ.IsDensityMatrix) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ φ ∈ Set.Ico (0 : ℝ) Real.pi, mixedState r φ = ρ :=
  densityMatrix_polar_params hρ

/-- Injectivity of `(r, φ) ↦ ρ_{r,φ}` on `(0, 1] × [0, π)`. -/
theorem mixedState_injOn {r₁ φ₁ r₂ φ₂ : ℝ}
    (hr₁ : 0 < r₁) (hφ₁0 : 0 ≤ φ₁) (hφ₁π : φ₁ < Real.pi)
    (hr₂ : 0 < r₂) (hφ₂0 : 0 ≤ φ₂) (hφ₂π : φ₂ < Real.pi)
    (heq : mixedState r₁ φ₁ = mixedState r₂ φ₂) : r₁ = r₂ ∧ φ₁ = φ₂ := by
  have h00 : r₁ * Real.cos (2 * φ₁) = r₂ * Real.cos (2 * φ₂) := by
    have := congrFun (congrFun heq 0) 0
    simp only [mixedState_00] at this; linarith
  have h01 : r₁ * Real.sin (2 * φ₁) = r₂ * Real.sin (2 * φ₂) := by
    have := congrFun (congrFun heq 0) 1
    simp only [mixedState_01] at this; linarith
  have hsq : r₁ ^ 2 = r₂ ^ 2 := by
    calc r₁ ^ 2 = (r₁ * Real.cos (2 * φ₁)) ^ 2 + (r₁ * Real.sin (2 * φ₁)) ^ 2 := by
          nlinarith [Real.cos_sq_add_sin_sq (2 * φ₁)]
      _ = (r₂ * Real.cos (2 * φ₂)) ^ 2 + (r₂ * Real.sin (2 * φ₂)) ^ 2 := by rw [h00, h01]
      _ = r₂ ^ 2 := by nlinarith [Real.cos_sq_add_sin_sq (2 * φ₂)]
  have hr : r₁ = r₂ := by nlinarith
  refine ⟨hr, ?_⟩
  subst hr
  have hcos : Real.cos (2 * φ₁) = Real.cos (2 * φ₂) := mul_left_cancel₀ hr₁.ne' h00
  have hsin : Real.sin (2 * φ₁) = Real.sin (2 * φ₂) := mul_left_cancel₀ hr₁.ne' h01
  have hcexp : Complex.exp (((2 * φ₁ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * φ₂ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  rw [Complex.exp_eq_exp_iff_exists_int] at hcexp
  obtain ⟨k, hk⟩ := hcexp
  have hre : 2 * φ₁ = 2 * φ₂ + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa [Complex.add_im, Complex.mul_im] using this
  have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hk_gt : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have hlt : k < 1 := by exact_mod_cast hk_lt
    have hgt : -1 < k := by exact_mod_cast hk_gt
    omega
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero] at hre
  linarith

private noncomputable def matrixToHalfDisk
    (ρ : {M : Matrix (Fin 2) (Fin 2) ℝ // M.IsDensityMatrix}) : UpperHalfDisk :=
  let r := Classical.choose (densityMatrix_polar_params ρ.2)
  let hr := Classical.choose_spec (densityMatrix_polar_params ρ.2)
  let φ := Classical.choose hr.2
  let hφ := Classical.choose_spec hr.2
  ⟨polarToHalfDisk r φ, polarToHalfDisk_mem hr.1.1 hr.1.2 hφ.1.1 hφ.1.2⟩

/-- One-to-one correspondence between `UpperHalfDisk` and real `2 × 2` density matrices. -/
noncomputable def upperHalfDiskEquivDensityMatrix :
    UpperHalfDisk ≃ {ρ : Matrix (Fin 2) (Fin 2) ℝ // ρ.IsDensityMatrix} where
  toFun := halfDiskToMatrix
  invFun := matrixToHalfDisk
  left_inv p := by
    classical
    ext : 1
    dsimp only [matrixToHalfDisk]
    set r' := Classical.choose (densityMatrix_polar_params (halfDiskToMatrix p).2)
    have hr' := Classical.choose_spec (densityMatrix_polar_params (halfDiskToMatrix p).2)
    set φ' := Classical.choose hr'.2
    have hφ' := Classical.choose_spec hr'.2
    by_cases hp0 : p.1.1 ^ 2 + p.1.2 ^ 2 = 0
    · have px0 : p.1.1 = 0 := by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2]
      have py0 : p.1.2 = 0 := by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2]
      have hM : (halfDiskToMatrix p).1 = (1 / 2 : ℝ) • 1 := by
        dsimp only [halfDiskToMatrix]
        exact ite_eq_left (by simp [hp0])
      have hm : mixedState r' φ' = (1 / 2 : ℝ) • 1 := hφ'.2.trans hM
      have hr0 : r' = 0 := by
        have h00 := congrFun (congrFun hm 0) 0
        have h01 := congrFun (congrFun hm 0) 1
        simp only [mixedState_00, mixedState_01, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one,
          mul_zero] at h00 h01
        have hcos0 : r' * Real.cos (2 * φ') = 0 := by linarith
        have hsin0 : r' * Real.sin (2 * φ') = 0 := by linarith
        have hr2 : r' ^ 2 = 0 := by
          calc r' ^ 2 = (r' * Real.cos (2 * φ')) ^ 2 + (r' * Real.sin (2 * φ')) ^ 2 := by
                nlinarith [Real.cos_sq_add_sin_sq (2 * φ')]
            _ = 0 := by rw [hcos0, hsin0]; ring
        exact sq_eq_zero_iff.mp hr2
      have hpolar : polarToHalfDisk r' φ' = (0, 0) := by simp [polarToHalfDisk, hr0]
      rw [hpolar]
      ext <;> simp [px0, py0]
    · have hpos : 0 < p.1.1 ^ 2 + p.1.2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hp0)
      set r := Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2)
      set φ := Complex.arg ((p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hφ0 : 0 ≤ φ := by
        rcases p.2.2 with hy | ⟨hy, _⟩
        · exact Complex.arg_nonneg_iff.mpr (by simp [hy.le])
        · exact Complex.arg_nonneg_iff.mpr (by simp [hy])
      have hφπ : φ < Real.pi := by
        rcases p.2.2 with hy | ⟨hy, hx⟩
        · refine lt_of_le_of_ne (Complex.arg_le_pi _) (fun hpi ↦ ?_)
          have him := (Complex.arg_eq_pi_iff.mp hpi).2
          simp at him; linarith
        · have hxp : 0 < p.1.1 := lt_of_le_of_ne hx (fun h ↦ by simp [← h, hy] at hpos)
          have h0 : φ = 0 := Complex.arg_eq_zero_iff.mpr ⟨by simp [hxp.le], by simp [hy]⟩
          rw [h0]; exact Real.pi_pos
      have hM : (halfDiskToMatrix p).1 = mixedState r φ := by
        dsimp only [halfDiskToMatrix]
        exact ite_eq_right hr_pos.ne'
      have heq : mixedState r' φ' = mixedState r φ := hφ'.2.trans hM
      have hr'_pos : 0 < r' := by
        by_contra hle
        have hr'0 : r' = 0 := le_antisymm (not_lt.mp hle) hr'.1.1
        rw [hr'0, mixedState_zero_left] at heq
        have h00 := congrFun (congrFun heq 0) 0
        have h01 := congrFun (congrFun heq 0) 1
        simp only [mixedState_00, mixedState_01, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one,
          mul_zero] at h00 h01
        have hcos0 : r * Real.cos (2 * φ) = 0 := by linarith
        have hsin0 : r * Real.sin (2 * φ) = 0 := by linarith
        have hr2 : r ^ 2 = 0 := by
          calc r ^ 2 = (r * Real.cos (2 * φ)) ^ 2 + (r * Real.sin (2 * φ)) ^ 2 := by
                nlinarith [Real.cos_sq_add_sin_sq (2 * φ)]
            _ = 0 := by rw [hcos0, hsin0]; ring
        exact hr_pos.ne' (sq_eq_zero_iff.mp hr2)
      obtain ⟨r_eq, φ_eq⟩ := mixedState_injOn hr'_pos hφ'.1.1 hφ'.1.2 hr_pos hφ0 hφπ heq
      have hpolar : polarToHalfDisk r' φ' = polarToHalfDisk r φ :=
        congrArg₂ polarToHalfDisk r_eq φ_eq
      rw [hpolar]
      set z : ℂ := (p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I
      have hz : z ≠ 0 := by
        intro h0
        have hx : p.1.1 = 0 := by simpa [z] using congrArg Complex.re h0
        have hy : p.1.2 = 0 := by simpa [z] using congrArg Complex.im h0
        simp [hx, hy] at hpos
      have hnormz : ‖z‖ = r := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [z, r, sq]
      ext <;> simp [polarToHalfDisk, φ, Complex.cos_arg hz, Complex.sin_arg, hnormz, z,
        mul_div_cancel₀ _ hr_pos.ne']
  right_inv ρ := by
    classical
    ext : 1
    dsimp only [matrixToHalfDisk]
    set r := Classical.choose (densityMatrix_polar_params ρ.2)
    have hr := Classical.choose_spec (densityMatrix_polar_params ρ.2)
    set φ := Classical.choose hr.2
    have hφ := Classical.choose_spec hr.2
    rw [halfDiskToMatrix_polar hr.1.1 hr.1.2 hφ.1.1 hφ.1.2, hφ.2]

end HalfDiskCorrespondence

end Papers.arxiv_2111_11501

end
