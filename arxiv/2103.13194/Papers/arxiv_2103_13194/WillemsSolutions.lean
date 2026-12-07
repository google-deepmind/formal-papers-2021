module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Benjamin Unger, "Passivity
   preserving model reduction via spectral factorization", arXiv:2103.13194,
   https://arxiv.org/abs/2103.13194. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13194.Defs
public import Papers.arxiv_2103_13194.MimoKYP

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Willems' Minimal and Maximal KYP Solutions via Available Storage

This module formalizes the existence of Willems' extremal solutions `X_min` and `X_max` of the
Kalman–Yakubovich–Popov (KYP) inequality `W(X) ≥ 0` (`0 < X_min ≤ X ≤ X_max`) for general
(including singular `D + Dᵀ`) minimal Hurwitz-stable positive real systems from Section 2.2 of
Tobias Breiten and Benjamin Unger, *Passivity preserving model reduction via spectral factorization*
(`arXiv:2103.13194v3`).

## Main declarations

* `IsMaximalKYPSolution`, `supplyIntegral`, `availableStorage` (using `duhamelState` imported
  from `Defs.lean`).
* `exists_isMinimalKYPSolution`: existence of `X_min > 0` via the parallelogram law and
  Jordan–von Neumann polarization of the available storage `S_a`.
* `exists_isMaximalKYPSolution`: existence of `X_max > 0` by duality from the minimal KYP solution
  of `(Aᵀ, Cᵀ, Bᵀ, Dᵀ)`.

## Source correspondence

Corresponds to `BreU21.tex` (`arXiv:2103.13194v3`), Section 2.2
(Willems' extremal KYP solutions `X_min` and `X_max` in both regular and singular cases).

## Formalization Notes

None.
-/

open Complex Filter Matrix MeasureTheory Set Topology
open scoped Matrix ComplexOrder

public section

noncomputable section

namespace Papers.arxiv_2103_13194

/-! ### 4. Willems' Minimal & Maximal KYP Solutions via Available Storage -/

section WillemsSolutions

variable {n m : Type*}

/-- Maximal solution `X_max` of the KYP inequality `W(X) ≥ 0`: a symmetric positive semidefinite
KYP solution such that `X_max - X ≥ 0` for every symmetric positive semidefinite KYP solution. -/
def IsMaximalKYPSolution [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) (Xmax : Matrix n n ℝ) : Prop :=
  Xmax.PosSemidef ∧ (kypMatrix A B C D Xmax).PosSemidef ∧
    ∀ X : Matrix n n ℝ, X.PosSemidef → (kypMatrix A B C D X).PosSemidef →
      (Xmax - X).PosSemidef

theorem isMaximalKYPSolution_def [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) (Xmax : Matrix n n ℝ) :
    IsMaximalKYPSolution A B C D Xmax =
      (Xmax.PosSemidef ∧ (kypMatrix A B C D Xmax).PosSemidef ∧
        ∀ X : Matrix n n ℝ, X.PosSemidef → (kypMatrix A B C D X).PosSemidef →
          (Xmax - X).PosSemidef) := by rfl

@[simp]
theorem isMaximalKYPSolution_iff [Fintype n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix m n ℝ} {D : Matrix m m ℝ} {Xmax : Matrix n n ℝ} :
    IsMaximalKYPSolution A B C D Xmax ↔
      Xmax.PosSemidef ∧ (kypMatrix A B C D Xmax).PosSemidef ∧
        ∀ X : Matrix n n ℝ, X.PosSemidef → (kypMatrix A B C D X).PosSemidef →
          (Xmax - X).PosSemidef := by exact Iff.rfl

/-- Supply integral `∫_0^T y(τ) ⬝ᵥ u(τ) dτ` along the Duhamel trajectory starting at `x₀`. -/
def supplyIntegral [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (x₀ : n → ℝ) (u : ℝ → m → ℝ) (T : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..T, (C *ᵥ duhamelState A B x₀ u τ + D *ᵥ u τ) ⬝ᵥ u τ

theorem supplyIntegral_def [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (x₀ : n → ℝ) (u : ℝ → m → ℝ) (T : ℝ) :
    supplyIntegral A B C D x₀ u T =
      ∫ τ in (0 : ℝ)..T, (C *ᵥ duhamelState A B x₀ u τ + D *ᵥ u τ) ⬝ᵥ u τ := by rfl

/-- **Willems' available storage** `S_a(x₀) = sup { -∫_0^T yᵀ u | T ≥ 0, continuous u }` for an
LTI system `(A, B, C, D)`. -/
def availableStorage [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (x₀ : n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (T : ℝ) (u : ℝ → m → ℝ), 0 ≤ T ∧ Continuous u ∧
    r = -supplyIntegral A B C D x₀ u T}

theorem availableStorage_def [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (x₀ : n → ℝ) :
    availableStorage A B C D x₀ =
      sSup {r : ℝ | ∃ (T : ℝ) (u : ℝ → m → ℝ), 0 ≤ T ∧ Continuous u ∧
        r = -supplyIntegral A B C D x₀ u T} := by rfl

private lemma continuous_exp_smul_real' [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  open scoped Matrix.Norms.L2Operator in
  have hcont : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  open scoped Matrix.Norms.L2Operator in
  exact ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).continuous.comp hcont

private lemma duhamelState_add [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₁ x₂ : n → ℝ)
    {u₁ u₂ : ℝ → m → ℝ} (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) (t : ℝ) :
    duhamelState A B (x₁ + x₂) (u₁ + u₂) t =
      duhamelState A B x₁ u₁ t + duhamelState A B x₂ u₂ t := by
  have hg₁ : Continuous fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u₁ s) :=
    ((continuous_exp_smul_real' A).comp continuous_neg).matrix_mulVec
      (continuous_const.matrix_mulVec hu₁)
  have hg₂ : Continuous fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u₂ s) :=
    ((continuous_exp_smul_real' A).comp continuous_neg).matrix_mulVec
      (continuous_const.matrix_mulVec hu₂)
  simp only [duhamelState_def]
  have hint : (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (u₁ + u₂) s)) =
      (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u₁ s)) +
        ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u₂ s) := by
    simp only [Pi.add_apply, Matrix.mulVec_add]
    exact intervalIntegral.integral_add (hg₁.intervalIntegrable 0 t) (hg₂.intervalIntegrable 0 t)
  rw [hint, ← Matrix.mulVec_add]; congr 1; abel

private lemma duhamelState_smul [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (c : ℝ) (x₀ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    duhamelState A B (c • x₀) (c • u) t = c • duhamelState A B x₀ u t := by
  simp only [duhamelState_def]
  have hint : (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (c • u) s)) =
      c • ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s) := by
    simp only [Pi.smul_apply, Matrix.mulVec_smul]; exact intervalIntegral.integral_smul c _
  rw [hint, ← smul_add, Matrix.mulVec_smul]

private lemma duhamelState_sub [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₁ x₂ : n → ℝ)
    {u₁ u₂ : ℝ → m → ℝ} (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) (t : ℝ) :
    duhamelState A B (x₁ - x₂) (u₁ - u₂) t =
      duhamelState A B x₁ u₁ t - duhamelState A B x₂ u₂ t := by
  have h1 : x₁ - x₂ = x₁ + (-1 : ℝ) • x₂ := by ext i; simp [sub_eq_add_neg]
  have h2 : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by ext s j; simp [sub_eq_add_neg]
  rw [h1, h2, duhamelState_add A B x₁ ((-1 : ℝ) • x₂) hu₁ (hu₂.const_smul (-1 : ℝ)),
    duhamelState_smul]
  ext i; simp [sub_eq_add_neg]

private lemma duhamelState_congr [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) {u v : ℝ → m → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (huv : ∀ s ∈ Set.Icc (0 : ℝ) t, u s = v s) :
    duhamelState A B x₀ u t = duhamelState A B x₀ v t := by
  simp only [duhamelState_def]; congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs; rw [huv s hs]

private lemma duhamelState_shift [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) {u : ℝ → m → ℝ}
    (hu : Continuous u) (t₁ s : ℝ) :
    duhamelState A B x₀ u (t₁ + s) =
      duhamelState A B (duhamelState A B x₀ u t₁) (fun r ↦ u (t₁ + r)) s := by
  have hg : Continuous fun r ↦ NormedSpace.exp ((-r) • A) *ᵥ (B *ᵥ u r) :=
    ((continuous_exp_smul_real' A).comp continuous_neg).matrix_mulVec
      (continuous_const.matrix_mulVec hu)
  have hexp_add : ∀ a b : ℝ,
      NormedSpace.exp (a • A) * NormedSpace.exp (b • A) = NormedSpace.exp ((a + b) • A) := by
    intro a b; open scoped Matrix.Norms.L2Operator in
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left a).smul_right b), ← add_smul]
  simp only [duhamelState_def]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 t₁)
    (hg.intervalIntegrable t₁ (t₁ + s)), ← add_assoc, Matrix.mulVec_add, Matrix.mulVec_add]
  have h1 : NormedSpace.exp (s • A) *ᵥ
      (NormedSpace.exp (t₁ • A) *ᵥ
        (x₀ + ∫ r in (0 : ℝ)..t₁, NormedSpace.exp ((-r) • A) *ᵥ (B *ᵥ u r))) =
      NormedSpace.exp ((t₁ + s) • A) *ᵥ x₀ +
        NormedSpace.exp ((t₁ + s) • A) *ᵥ
          ∫ r in (0 : ℝ)..t₁, NormedSpace.exp ((-r) • A) *ᵥ (B *ᵥ u r) := by
    rw [Matrix.mulVec_mulVec, hexp_add s t₁, add_comm s t₁, Matrix.mulVec_add]
  rw [Matrix.mulVec_add (NormedSpace.exp (s • A)), h1]
  congr 1
  have hshift : (∫ r in t₁..(t₁ + s), NormedSpace.exp ((-r) • A) *ᵥ (B *ᵥ u r)) =
      NormedSpace.exp ((-t₁) • A) *ᵥ
        ∫ r in (0 : ℝ)..s, NormedSpace.exp ((-r) • A) *ᵥ (B *ᵥ u (t₁ + r)) := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun r ↦ NormedSpace.exp ((-r) • A) *ᵥ (B *ᵥ u r)) t₁ (a := 0) (b := s)
    simp only [add_zero] at hcomp; rw [← hcomp]
    have hcont_r : Continuous fun r : ℝ ↦ NormedSpace.exp ((-r) • A) *ᵥ (B *ᵥ u (t₁ + r)) :=
      ((continuous_exp_smul_real' A).comp continuous_neg).matrix_mulVec
        (continuous_const.matrix_mulVec (hu.comp (continuous_const.add continuous_id)))
    have hcomm :=
      ((NormedSpace.exp ((-t₁) • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm
        (hcont_r.intervalIntegrable (μ := volume) 0 s))
    refine (intervalIntegral.integral_congr fun r _ ↦ ?_).trans hcomm
    change NormedSpace.exp (-(t₁ + r) • A) *ᵥ (B *ᵥ u (t₁ + r)) =
      NormedSpace.exp ((-t₁) • A) *ᵥ (NormedSpace.exp ((-r) • A) *ᵥ (B *ᵥ u (t₁ + r)))
    conv_rhs =>
      rw [Matrix.mulVec_mulVec, hexp_add (-t₁) (-r), show -t₁ + -r = -(t₁ + r) by ring]
  rw [hshift, Matrix.mulVec_mulVec, hexp_add (t₁ + s) (-t₁)]
  rw [show t₁ + s + -t₁ = s by ring]

private lemma supplyIntegral_continuous_cont [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (x₀ : n → ℝ) {u : ℝ → m → ℝ} (hu : Continuous u) :
    Continuous fun τ ↦ (C *ᵥ duhamelState A B x₀ u τ + D *ᵥ u τ) ⬝ᵥ u τ := by
  have hx : Continuous (duhamelState A B x₀ u) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ((isLTITrajectory_iff.mp (duhamelState_isLTITrajectory A B C D x₀ hu)).2.1 t).continuousAt
  exact ((continuous_const.matrix_mulVec hx).add (continuous_const.matrix_mulVec hu)).dotProduct hu

private lemma mulVec_norm_le_card_sum {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (v : q → ℝ) :
    ‖M *ᵥ v‖ ≤ (∑ j : q, ‖fun i : p ↦ M i j‖) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (norm_nonneg _))]
  intro i
  rw [Real.norm_eq_abs, Finset.sum_mul]
  calc |∑ j : q, M i j * v j| ≤ ∑ j : q, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : q, ‖fun a : p ↦ M a j‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm (fun a : p ↦ M a j) i) (norm_le_pi_norm v j)
          (abs_nonneg _) (norm_nonneg _)

private lemma norm_exp_mulVec_bound [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (a b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc a b, ∀ v : n → ℝ,
      ‖NormedSpace.exp (t • A) *ᵥ v‖ ≤ K * ‖v‖ := by
  have hcont : Continuous fun t : ℝ ↦ ∑ j : n, ‖fun i : n ↦ NormedSpace.exp (t • A) i j‖ := by
    have hpt : ∀ j : n, Continuous fun t : ℝ ↦ ‖fun i : n ↦ NormedSpace.exp (t • A) i j‖ :=
      fun j ↦ continuous_norm.comp
        (continuous_pi fun i ↦ ((continuous_exp_smul_real' A).matrix_elem i j))
    induction (Finset.univ : Finset n) using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s _ ih =>
      have hsum : (fun t : ℝ ↦ ∑ j ∈ Finset.cons a s ‹_›,
            ‖fun i : n ↦ NormedSpace.exp (t • A) i j‖) =
          fun t : ℝ ↦ ‖fun i : n ↦ NormedSpace.exp (t • A) i a‖ +
            ∑ j ∈ s, ‖fun i : n ↦ NormedSpace.exp (t • A) i j‖ := by
        ext t; exact Finset.sum_cons _
      rw [hsum]
      exact (hpt a).add ih
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Set.Icc a b))
  refine ⟨max K 0, le_max_right K 0, fun t ht v ↦ ?_⟩
  have hle : (∑ j : n, ‖fun i : n ↦ NormedSpace.exp (t • A) i j‖) ≤ max K 0 := by
    have hb := hK t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hb
    exact hb.trans (le_max_left K 0)
  exact (mulVec_norm_le_card_sum _ v).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg v))

private lemma norm_duhamelState_le [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x₀ : n → ℝ) (u : ℝ → m → ℝ) (M : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) T, ‖u s‖ ≤ M) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ‖duhamelState A B x₀ u t‖ ≤ K * (‖x₀‖ + T * M) := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := norm_exp_mulVec_bound A 0 T
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := norm_exp_mulVec_bound A (-T) 0
  set Bnorm : ℝ := ∑ j : m, ‖fun i : n ↦ B i j‖
  have hB_nn : 0 ≤ Bnorm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨K₁ * max 1 (K₂ * Bnorm), by positivity, fun x₀ u M hM t ht ↦ ?_⟩
  have hM_nn : 0 ≤ M := (norm_nonneg (u 0)).trans (hM 0 ⟨le_rfl, hT⟩)
  have hint_le : ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)‖ ≤
      (K₂ * Bnorm * M) * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Set.uIoc_of_le ht.1] at hs
    have hs_mem : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hns : -s ∈ Set.Icc (-T) 0 := ⟨by linarith [hs_mem.2], by linarith [hs_mem.1]⟩
    calc ‖NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)‖
        ≤ K₂ * ‖B *ᵥ u s‖ := hK₂ (-s) hns (B *ᵥ u s)
      _ ≤ K₂ * (Bnorm * ‖u s‖) := mul_le_mul_of_nonneg_left (mulVec_norm_le_card_sum B (u s)) hK₂_nn
      _ ≤ K₂ * (Bnorm * M) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hM s hs_mem) hB_nn) hK₂_nn
      _ = K₂ * Bnorm * M := by ring
  have ht_abs : |t - 0| ≤ T := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
  have hnorm_sum : ‖x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)‖ ≤
      max 1 (K₂ * Bnorm) * (‖x₀‖ + T * M) := by
    have htri := norm_add_le x₀ (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s))
    have h1' : ‖x₀‖ ≤ max 1 (K₂ * Bnorm) * ‖x₀‖ :=
      le_mul_of_one_le_left (norm_nonneg x₀) (le_max_left 1 _)
    have h2' : (K₂ * Bnorm * M) * |t - 0| ≤ max 1 (K₂ * Bnorm) * (T * M) := by
      have : (K₂ * Bnorm * M) * |t - 0| = (K₂ * Bnorm) * (|t - 0| * M) := by ring
      rw [this]
      exact mul_le_mul (le_max_right 1 _) (mul_le_mul_of_nonneg_right ht_abs hM_nn)
        (mul_nonneg (abs_nonneg _) hM_nn) (by positivity)
    linarith [htri, hint_le]
  rw [duhamelState_def]
  calc ‖NormedSpace.exp (t • A) *ᵥ
          (x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s))‖
      ≤ K₁ * ‖x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)‖ := hK₁ t ht _
    _ ≤ K₁ * (max 1 (K₂ * Bnorm) * (‖x₀‖ + T * M)) := mul_le_mul_of_nonneg_left hnorm_sum hK₁_nn
    _ = K₁ * max 1 (K₂ * Bnorm) * (‖x₀‖ + T * M) := by ring

private lemma dotProduct_le_card_mul_norm [Fintype m] (v w : m → ℝ) :
    |v ⬝ᵥ w| ≤ (Fintype.card m : ℝ) * (‖v‖ * ‖w‖) := by
  calc |v ⬝ᵥ w| = |∑ j : m, v j * w j| := rfl
    _ ≤ ∑ j : m, |v j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : m, (‖v‖ * ‖w‖) := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm v j) (norm_le_pi_norm w j) (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card m : ℝ) * (‖v‖ * ‖w‖) := by simp

private lemma availableStorage_nonempty [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (x₀ : n → ℝ) :
    {r : ℝ | ∃ (T : ℝ) (u : ℝ → m → ℝ), 0 ≤ T ∧ Continuous u ∧
      r = -supplyIntegral A B C D x₀ u T}.Nonempty :=
  ⟨0, 0, fun _ ↦ 0, le_rfl, continuous_const, by simp [supplyIntegral]⟩

private lemma neg_supplyIntegral_le_of_kyp [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (hkyp : (kypMatrix A B C D X).PosSemidef)
    (x₀ : n → ℝ) {T : ℝ} (hT : 0 ≤ T) {u : ℝ → m → ℝ} (hu : Continuous u) :
    -supplyIntegral A B C D x₀ u T ≤ (1 / 2 : ℝ) * (x₀ ⬝ᵥ (X *ᵥ x₀)) := by
  have hdiss := kyp_dissipation_inequality hX.isHermitian.isSymm hkyp
    (duhamelState_isLTITrajectory A B C D x₀ hu) hT
  rw [duhamelState_zero] at hdiss
  have hnn : 0 ≤ duhamelState A B x₀ u T ⬝ᵥ (X *ᵥ duhamelState A B x₀ u T) := by
    simpa [star_trivial] using hX.dotProduct_mulVec_nonneg (duhamelState A B x₀ u T)
  change -(∫ τ in (0 : ℝ)..T, (C *ᵥ duhamelState A B x₀ u τ + D *ᵥ u τ) ⬝ᵥ u τ) ≤ _
  linarith

private lemma availableStorage_bddAbove [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (hkyp : (kypMatrix A B C D X).PosSemidef)
    (x₀ : n → ℝ) :
    BddAbove {r : ℝ | ∃ (T : ℝ) (u : ℝ → m → ℝ), 0 ≤ T ∧ Continuous u ∧
      r = -supplyIntegral A B C D x₀ u T} := by
  refine ⟨(1 / 2 : ℝ) * (x₀ ⬝ᵥ (X *ᵥ x₀)), ?_⟩
  rintro _ ⟨T, u, hT, hu, rfl⟩
  exact neg_supplyIntegral_le_of_kyp hX hkyp x₀ hT hu

private lemma availableStorage_nonneg [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (hkyp : (kypMatrix A B C D X).PosSemidef)
    (x₀ : n → ℝ) :
    0 ≤ availableStorage A B C D x₀ := by
  rw [availableStorage_def]
  exact le_csSup (availableStorage_bddAbove hX hkyp x₀)
    ⟨0, fun _ ↦ 0, le_rfl, continuous_const, by simp [supplyIntegral]⟩

private lemma availableStorage_le_quad [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (hkyp : (kypMatrix A B C D X).PosSemidef)
    (x₀ : n → ℝ) :
    availableStorage A B C D x₀ ≤ (1 / 2 : ℝ) * (x₀ ⬝ᵥ (X *ᵥ x₀)) := by
  rw [availableStorage_def]
  refine csSup_le (availableStorage_nonempty A B C D x₀) ?_
  rintro _ ⟨T, u, hT, hu, rfl⟩
  exact neg_supplyIntegral_le_of_kyp hX hkyp x₀ hT hu

private lemma availableStorage_smul [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (hkyp : (kypMatrix A B C D X).PosSemidef)
    (c : ℝ) (x₀ : n → ℝ) :
    availableStorage A B C D (c • x₀) = c ^ 2 * availableStorage A B C D x₀ := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_smul, zero_pow two_ne_zero, zero_mul]
    exact le_antisymm
      (by simpa using availableStorage_le_quad hX hkyp (0 : n → ℝ))
      (availableStorage_nonneg hX hkyp 0)
  · have hscale : ∀ (k : ℝ) (y₀ : n → ℝ),
        k ^ 2 * availableStorage A B C D y₀ ≤ availableStorage A B C D (k • y₀) := fun k y₀ ↦ by
      by_cases hk : k = 0
      · subst hk; simpa using availableStorage_nonneg hX hkyp 0
      · have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
        rw [availableStorage_def, ← le_div_iff₀' hk2]
        refine csSup_le (availableStorage_nonempty A B C D y₀) ?_
        rintro _ ⟨T, u, hT, hu, rfl⟩
        rw [le_div_iff₀' hk2]
        have hmem : k ^ 2 * (-supplyIntegral A B C D y₀ u T) =
            -supplyIntegral A B C D (k • y₀) (k • u) T := by
          dsimp only [supplyIntegral]
          have hpt : ∀ τ : ℝ,
              (C *ᵥ duhamelState A B (k • y₀) (k • u) τ + D *ᵥ (k • u) τ) ⬝ᵥ (k • u) τ =
                k ^ 2 * ((C *ᵥ duhamelState A B y₀ u τ + D *ᵥ u τ) ⬝ᵥ u τ) := fun τ ↦ by
            rw [duhamelState_smul, Pi.smul_apply, Matrix.mulVec_smul, Matrix.mulVec_smul,
              ← smul_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
          simp_rw [hpt, intervalIntegral.integral_const_mul]; ring
        rw [hmem, availableStorage_def]
        exact le_csSup (availableStorage_bddAbove hX hkyp (k • y₀))
          ⟨T, k • u, hT, hu.const_smul k, rfl⟩
    refine le_antisymm ?_ (hscale c x₀)
    have hinv := hscale c⁻¹ (c • x₀)
    rw [inv_smul_smul₀ hc] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (sq_pos_of_ne_zero hc).le
    rwa [← mul_assoc, show c ^ 2 * c⁻¹ ^ 2 = 1 by field_simp [hc], one_mul] at hmul

/-- Continuous linear ramp from `u(T₁)` to `0` on `[T₁, T₁ + δ]` extends a continuous input `u`
on `[0, T₁]` to `[0, T]` (`T ≥ T₁`) with supply integral changing by at most `ε`. -/
private lemma exists_extend_supplyIntegral [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (x₀ : n → ℝ) {T₁ T : ℝ} (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T)
    {u : ℝ → m → ℝ} (hu : Continuous u) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ → m → ℝ, Continuous v ∧
      |supplyIntegral A B C D x₀ v T - supplyIntegral A B C D x₀ u T₁| ≤ ε := by
  by_cases heq : T₁ = T
  · subst heq; exact ⟨u, hu, by simp [hε.le]⟩
  have hlt : T₁ < T := lt_of_le_of_ne hT heq
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuousOn (s := Set.Icc 0 T₁))
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hu_le : ∀ s ∈ Set.Icc (0 : ℝ) T₁, ‖u s‖ ≤ M := fun s hs ↦
    (hM₀ s hs).trans (le_max_left M₀ 0)
  obtain ⟨Kx, hKx_nn, hKx⟩ := norm_duhamelState_le A B (hT₁.trans hT)
  set Xb : ℝ := Kx * (‖x₀‖ + T * M)
  set Cnorm : ℝ := ∑ j : n, ‖fun i : m ↦ C i j‖
  set Dnorm : ℝ := ∑ j : m, ‖fun i : m ↦ D i j‖
  have hC_nn : 0 ≤ Cnorm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hD_nn : 0 ≤ Dnorm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hXb_nn : 0 ≤ Xb := mul_nonneg hKx_nn (add_nonneg (norm_nonneg _)
    (mul_nonneg (hT₁.trans hT) hM_nn))
  set Bnd : ℝ := (Fintype.card m : ℝ) * ((Cnorm * Xb + Dnorm * M) * M)
  have hBnd_nn : 0 ≤ Bnd := by positivity
  set δ : ℝ := min ((T - T₁) / 2) (ε / (Bnd + 1))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε (by linarith))
  have hT₁δ_le : T₁ + δ ≤ T := by linarith [min_le_left ((T - T₁) / 2) (ε / (Bnd + 1))]
  let v : ℝ → m → ℝ := fun t ↦
    if t ≤ T₁ then u t else if t ≤ T₁ + δ then ((T₁ + δ - t) / δ) • u T₁ else 0
  have hv_cont : Continuous v := by
    have h1 : Continuous fun t : ℝ ↦
        if t ≤ T₁ + δ then ((T₁ + δ - t) / δ) • u T₁ else (0 : m → ℝ) :=
      Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const fun t ht ↦ by
        simp [ht]
    exact Continuous.if_le hu h1 continuous_id continuous_const fun t ht ↦ by
      simp [ht, hδ_pos.le, div_self hδ_pos.ne']
  have hv_le : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖v s‖ ≤ M := fun s hs ↦ by
    dsimp only [v]; split_ifs with h1 h2
    · exact hu_le s ⟨hs.1, h1⟩
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hδ_pos.le)]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hδ_pos).mpr (by linarith))).trans
        (hu_le T₁ ⟨hT₁, le_rfl⟩)
    · simpa using hM_nn
  refine ⟨v, hv_cont, ?_⟩
  have hf_cont := supplyIntegral_continuous_cont A B C D x₀ hv_cont
  have hsplit1 : supplyIntegral A B C D x₀ v T =
      supplyIntegral A B C D x₀ v T₁ +
        (∫ τ in T₁..(T₁ + δ), (C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ) ⬝ᵥ v τ) +
        (∫ τ in (T₁ + δ)..T, (C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ) ⬝ᵥ v τ) := by
    dsimp only [supplyIntegral]
    rw [intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 T₁)
      (hf_cont.intervalIntegrable T₁ (T₁ + δ)),
      intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 (T₁ + δ))
      (hf_cont.intervalIntegrable (T₁ + δ) T)]
  have hmatch : supplyIntegral A B C D x₀ v T₁ = supplyIntegral A B C D x₀ u T₁ := by
    dsimp only [supplyIntegral]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hT₁] at hτ
    have hv_eq : ∀ s ∈ Set.Icc (0 : ℝ) τ, v s = u s := fun s hs ↦ by
      dsimp only [v]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.trans hτ.2) h]
    rw [duhamelState_congr A B x₀ hτ.1 hv_eq, hv_eq τ ⟨hτ.1, le_rfl⟩]
  have htail : (∫ τ in (T₁ + δ)..T, (C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ) ⬝ᵥ v τ) = 0 := by
    rw [← intervalIntegral.integral_zero (a := T₁ + δ) (b := T)]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [Set.uIoc_of_le hT₁δ_le] at hτ
    have hv0 : v τ = 0 := by
      dsimp only [v]
      have h1 : ¬ τ ≤ T₁ := not_le.mpr (by linarith [hτ.1])
      have h2 : ¬ τ ≤ T₁ + δ := not_le.mpr hτ.1
      simp [h1, h2]
    simp [hv0]
  rw [hsplit1, hmatch, htail, add_zero, add_sub_cancel_left]
  have hnorm_le : |∫ τ in T₁..(T₁ + δ), (C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ) ⬝ᵥ v τ| ≤
      Bnd * |(T₁ + δ) - T₁| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le (by linarith : T₁ ≤ T₁ + δ)] at hτ
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) T := ⟨hT₁.trans hτ.1.le, hτ.2.trans hT₁δ_le⟩
    rw [Real.norm_eq_abs]
    have h1 := dotProduct_le_card_mul_norm (C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ) (v τ)
    have h2 : ‖C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ‖ ≤ Cnorm * Xb + Dnorm * M := by
      have hC := (mulVec_norm_le_card_sum C (duhamelState A B x₀ v τ)).trans
        (mul_le_mul_of_nonneg_left (hKx x₀ v M hv_le τ hτ_mem) hC_nn)
      have hD := (mulVec_norm_le_card_sum D (v τ)).trans
        (mul_le_mul_of_nonneg_left (hv_le τ hτ_mem) hD_nn)
      exact (norm_add_le _ _).trans (add_le_add hC hD)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul h2 (hv_le τ hτ_mem) (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _))
  rw [add_sub_cancel_left, abs_of_pos hδ_pos] at hnorm_le
  have hδ_le : δ ≤ ε / (Bnd + 1) := min_le_right _ _
  calc |∫ τ in T₁..(T₁ + δ), (C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ) ⬝ᵥ v τ|
      ≤ Bnd * δ := hnorm_le
    _ ≤ (Bnd + 1) * δ := by nlinarith
    _ ≤ (Bnd + 1) * (ε / (Bnd + 1)) := mul_le_mul_of_nonneg_left hδ_le (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Continuous ramp concatenation for the dissipation inequality of `S_a` along a constant input
`u ≡ u₀` over `[0, h]`. -/
private lemma availableStorage_dissipation_const [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (hkyp : (kypMatrix A B C D X).PosSemidef)
    (x₀ : n → ℝ) (u₀ : m → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    availableStorage A B C D (duhamelState A B x₀ (fun _ ↦ u₀) h) -
        availableStorage A B C D x₀ ≤
      supplyIntegral A B C D x₀ (fun _ ↦ u₀) h := by
  set xh : n → ℝ := duhamelState A B x₀ (fun _ ↦ u₀) h
  rw [sub_le_iff_le_add, availableStorage_def]
  refine csSup_le (availableStorage_nonempty A B C D xh) ?_
  rintro _ ⟨T, u₂, hT, hu₂, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu₂.continuousOn (s := Set.Icc 0 T))
  set M : ℝ := max (max M₀ 0) ‖u₀‖
  have hM_nn : 0 ≤ M := (norm_nonneg u₀).trans (le_max_right _ _)
  have hu₂_le : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖u₂ s‖ ≤ M := fun s hs ↦
    ((hM₀ s hs).trans (le_max_left M₀ 0)).trans (le_max_left _ _)
  have hu₀_le : ‖u₀‖ ≤ M := le_max_right _ _
  set Ttot : ℝ := h + 1 + T
  obtain ⟨Kx, hKx_nn, hKx⟩ := norm_duhamelState_le A B (by linarith : 0 ≤ Ttot)
  obtain ⟨KL, hKL_nn, hKL⟩ := norm_exp_mulVec_bound A 0 T
  set Xb : ℝ := Kx * (‖x₀‖ + Ttot * M)
  have hXb_nn : 0 ≤ Xb := mul_nonneg hKx_nn (add_nonneg (norm_nonneg _)
    (mul_nonneg (by linarith) hM_nn))
  set Anorm : ℝ := ∑ j : n, ‖fun i : n ↦ A i j‖
  set Bnorm : ℝ := ∑ j : m, ‖fun i : n ↦ B i j‖
  set Cnorm : ℝ := ∑ j : n, ‖fun i : m ↦ C i j‖
  set Dnorm : ℝ := ∑ j : m, ‖fun i : m ↦ D i j‖
  have hA_nn : 0 ≤ Anorm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hB_nn : 0 ≤ Bnorm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC_nn : 0 ≤ Cnorm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hD_nn : 0 ≤ Dnorm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set B1 : ℝ := (Fintype.card m : ℝ) * ((Cnorm * Xb + Dnorm * M) * M)
  set B2 : ℝ := (Fintype.card m : ℝ) * (Cnorm * (KL * (Anorm * Xb + Bnorm * M)) * M) * T
  have hB1_nn : 0 ≤ B1 := by positivity
  have hB2_nn : 0 ≤ B2 := by positivity
  set δ : ℝ := min 1 (ε / (B1 + B2 + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  let v : ℝ → m → ℝ := fun t ↦
    if t ≤ h then u₀
    else if t ≤ h + δ then ((h + δ - t) / δ) • u₀ + ((t - h) / δ) • u₂ 0
    else u₂ (min (t - (h + δ)) T)
  have hv_cont : Continuous v := by
    have htail_cont : Continuous fun t : ℝ ↦ u₂ (min (t - (h + δ)) T) :=
      hu₂.comp ((continuous_id.sub continuous_const).min continuous_const)
    have h1 : Continuous fun t : ℝ ↦
        if t ≤ h + δ then ((h + δ - t) / δ) • u₀ + ((t - h) / δ) • u₂ 0
        else u₂ (min (t - (h + δ)) T) :=
      Continuous.if_le (by fun_prop) htail_cont continuous_id continuous_const fun t ht ↦ by
        simp [ht, div_self hδ_pos.ne', min_eq_left hT]
    exact Continuous.if_le continuous_const h1 continuous_id continuous_const fun t ht ↦ by
      simp [ht, hδ_pos.le, div_self hδ_pos.ne']
  have hv_le : ∀ s ∈ Set.Icc (0 : ℝ) Ttot, ‖v s‖ ≤ M := fun s _ ↦ by
    dsimp only [v]; split_ifs with h1 h2
    · exact hu₀_le
    · have ha : 0 ≤ (h + δ - s) / δ := div_nonneg (by linarith) hδ_pos.le
      have hb : 0 ≤ (s - h) / δ := div_nonneg (by linarith) hδ_pos.le
      have hab : (h + δ - s) / δ + (s - h) / δ = 1 := by field_simp [hδ_pos.ne']; ring
      calc ‖((h + δ - s) / δ) • u₀ + ((s - h) / δ) • u₂ 0‖
          ≤ ‖((h + δ - s) / δ) • u₀‖ + ‖((s - h) / δ) • u₂ 0‖ := norm_add_le _ _
        _ = (h + δ - s) / δ * ‖u₀‖ + (s - h) / δ * ‖u₂ 0‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ (h + δ - s) / δ * M + (s - h) / δ * M :=
            add_le_add (mul_le_mul_of_nonneg_left hu₀_le ha)
              (mul_le_mul_of_nonneg_left (hu₂_le 0 ⟨le_rfl, hT⟩) hb)
        _ = M := by rw [← add_mul, hab, one_mul]
    · exact hu₂_le (min (s - (h + δ)) T) ⟨le_min (by linarith) hT, min_le_right _ _⟩
  have hSa_ge : -supplyIntegral A B C D x₀ v (h + δ + T) ≤ availableStorage A B C D x₀ := by
    rw [availableStorage_def]
    exact le_csSup (availableStorage_bddAbove hX hkyp x₀)
      ⟨h + δ + T, v, by linarith, hv_cont, rfl⟩
  have hf_cont := supplyIntegral_continuous_cont A B C D x₀ hv_cont
  have hsplit : supplyIntegral A B C D x₀ v (h + δ + T) =
      supplyIntegral A B C D x₀ v h +
        (∫ τ in h..(h + δ), (C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ) ⬝ᵥ v τ) +
        (∫ τ in (h + δ)..(h + δ + T), (C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ) ⬝ᵥ v τ) := by
    dsimp only [supplyIntegral]
    rw [intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 h)
      (hf_cont.intervalIntegrable h (h + δ)),
      intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 (h + δ))
      (hf_cont.intervalIntegrable (h + δ) (h + δ + T))]
  have hv_on_h : ∀ s ∈ Set.Icc (0 : ℝ) h, v s = u₀ := fun s hs ↦ by
    dsimp only [v]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hs.2 hnot
  have hmatch1 : supplyIntegral A B C D x₀ v h = supplyIntegral A B C D x₀ (fun _ ↦ u₀) h := by
    dsimp only [supplyIntegral]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hh] at hτ
    rw [duhamelState_congr A B x₀ hτ.1 (fun s hs ↦ hv_on_h s ⟨hs.1, hs.2.trans hτ.2⟩),
      hv_on_h τ hτ]
  have hxh_eq : duhamelState A B x₀ v h = xh := duhamelState_congr A B x₀ hh hv_on_h
  have herr_mid : |∫ τ in h..(h + δ), (C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ) ⬝ᵥ v τ| ≤
      B1 * δ := by
    have hle : ‖∫ τ in h..(h + δ), (C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ) ⬝ᵥ v τ‖ ≤
        B1 * |(h + δ) - h| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le (by linarith : h ≤ h + δ)] at hτ
      have hτ_mem : τ ∈ Set.Icc (0 : ℝ) Ttot := ⟨hh.trans hτ.1.le, by linarith [hτ.2, hδ_le1, hT]⟩
      rw [Real.norm_eq_abs]
      have h1 := dotProduct_le_card_mul_norm (C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ) (v τ)
      have h2 : ‖C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ‖ ≤ Cnorm * Xb + Dnorm * M :=
        (norm_add_le _ _).trans (add_le_add
          ((mulVec_norm_le_card_sum C _).trans
            (mul_le_mul_of_nonneg_left (hKx x₀ v M hv_le τ hτ_mem) hC_nn))
          ((mulVec_norm_le_card_sum D _).trans
            (mul_le_mul_of_nonneg_left (hv_le τ hτ_mem) hD_nn)))
      exact h1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul h2 (hv_le τ hτ_mem) (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _))
    rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hδ_pos] at hle
    exact hle
  set xhd : n → ℝ := duhamelState A B x₀ v (h + δ)
  have hxd_diff : ‖xhd - xh‖ ≤ (Anorm * Xb + Bnorm * M) * δ := by
    have hderiv := (isLTITrajectory_iff.mp (duhamelState_isLTITrajectory A B C D x₀ hv_cont)).2.1
    have hcont_d : Continuous fun τ : ℝ ↦ A *ᵥ duhamelState A B x₀ v τ + B *ᵥ v τ :=
      (continuous_const.matrix_mulVec (continuous_iff_continuousAt.mpr fun t ↦
        (hderiv t).continuousAt)).add (continuous_const.matrix_mulVec hv_cont)
    have hftc : (∫ τ in h..(h + δ), (A *ᵥ duhamelState A B x₀ v τ + B *ᵥ v τ)) = xhd - xh := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
        (hcont_d.intervalIntegrable h (h + δ)), hxh_eq]
    have hle : ‖∫ τ in h..(h + δ), (A *ᵥ duhamelState A B x₀ v τ + B *ᵥ v τ)‖ ≤
        (Anorm * Xb + Bnorm * M) * |(h + δ) - h| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le (by linarith : h ≤ h + δ)] at hτ
      have hτ_mem : τ ∈ Set.Icc (0 : ℝ) Ttot := ⟨hh.trans hτ.1.le, by linarith [hτ.2, hδ_le1, hT]⟩
      exact (norm_add_le _ _).trans (add_le_add
        ((mulVec_norm_le_card_sum A _).trans
          (mul_le_mul_of_nonneg_left (hKx x₀ v M hv_le τ hτ_mem) hA_nn))
        ((mulVec_norm_le_card_sum B _).trans
          (mul_le_mul_of_nonneg_left (hv_le τ hτ_mem) hB_nn)))
    rw [hftc, add_sub_cancel_left, abs_of_pos hδ_pos] at hle
    exact hle
  have htail_shift : (∫ τ in (h + δ)..(h + δ + T),
      (C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ) ⬝ᵥ v τ) =
      supplyIntegral A B C D xhd u₂ T := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun τ ↦ (C *ᵥ duhamelState A B x₀ v τ + D *ᵥ v τ) ⬝ᵥ v τ) (h + δ) (a := 0) (b := T)
    simp only [add_zero] at hcomp
    rw [← hcomp]
    dsimp only [supplyIntegral]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hT] at hr
    have hv_shift : ∀ s ∈ Set.Icc (0 : ℝ) r, v (h + δ + s) = u₂ s := fun s hs ↦ by
      dsimp only [v]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · have h1 : ¬ h + δ ≤ h := by linarith
        simp [h1, div_self hδ_pos.ne']
      · have h1 : ¬ h + δ + s ≤ h := by linarith
        have h2 : ¬ h + δ + s ≤ h + δ := by linarith
        simp [h1, h2, min_eq_left (hs.2.trans hr.2)]
    rw [duhamelState_shift A B x₀ hv_cont (h + δ) r,
      duhamelState_congr A B xhd hr.1 hv_shift, hv_shift r ⟨hr.1, le_rfl⟩]
  have herr_tail : |supplyIntegral A B C D xhd u₂ T - supplyIntegral A B C D xh u₂ T| ≤
      B2 * δ := by
    dsimp only [supplyIntegral]
    rw [← intervalIntegral.integral_sub
      ((supplyIntegral_continuous_cont A B C D xhd hu₂).intervalIntegrable 0 T)
      ((supplyIntegral_continuous_cont A B C D xh hu₂).intervalIntegrable 0 T),
      ← Real.norm_eq_abs]
    have hle : ‖∫ r in (0 : ℝ)..T,
        ((C *ᵥ duhamelState A B xhd u₂ r + D *ᵥ u₂ r) ⬝ᵥ u₂ r -
          (C *ᵥ duhamelState A B xh u₂ r + D *ᵥ u₂ r) ⬝ᵥ u₂ r)‖ ≤
        ((Fintype.card m : ℝ) * (Cnorm * (KL * ((Anorm * Xb + Bnorm * M) * δ)) * M)) *
          |T - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
      rw [Set.uIoc_of_le hT] at hr
      have hr_mem : r ∈ Set.Icc (0 : ℝ) T := ⟨hr.1.le, hr.2⟩
      rw [Real.norm_eq_abs]
      have hsub_pt : (C *ᵥ duhamelState A B xhd u₂ r + D *ᵥ u₂ r) ⬝ᵥ u₂ r -
          (C *ᵥ duhamelState A B xh u₂ r + D *ᵥ u₂ r) ⬝ᵥ u₂ r =
          (C *ᵥ (NormedSpace.exp (r • A) *ᵥ (xhd - xh))) ⬝ᵥ u₂ r := by
        have hst : duhamelState A B xhd u₂ r - duhamelState A B xh u₂ r =
            NormedSpace.exp (r • A) *ᵥ (xhd - xh) := by
          simp only [duhamelState_def]; rw [← Matrix.mulVec_sub]; congr 1; abel
        rw [← sub_dotProduct, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, hst]
      rw [hsub_pt]
      have h1 := dotProduct_le_card_mul_norm (C *ᵥ (NormedSpace.exp (r • A) *ᵥ (xhd - xh))) (u₂ r)
      have h2 : ‖C *ᵥ (NormedSpace.exp (r • A) *ᵥ (xhd - xh))‖ ≤
          Cnorm * (KL * ((Anorm * Xb + Bnorm * M) * δ)) :=
        (mulVec_norm_le_card_sum C _).trans (mul_le_mul_of_nonneg_left
          ((hKL r hr_mem (xhd - xh)).trans (mul_le_mul_of_nonneg_left hxd_diff hKL_nn)) hC_nn)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul h2 (hu₂_le r hr_mem) (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _))
    rw [sub_zero, abs_of_nonneg hT] at hle
    exact hle.trans_eq (by dsimp only [B2]; ring)
  have hδ_le : δ ≤ ε / (B1 + B2 + 1) := min_le_right _ _
  have hB12 : (B1 + B2) * δ ≤ ε := by
    calc (B1 + B2) * δ ≤ (B1 + B2 + 1) * δ := by nlinarith
      _ ≤ (B1 + B2 + 1) * (ε / (B1 + B2 + 1)) := mul_le_mul_of_nonneg_left hδ_le (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  rw [hsplit, hmatch1, htail_shift] at hSa_ge
  rw [abs_le] at herr_mid herr_tail
  linarith

/-- **Exact parallelogram law for available storage**:
`S_a(x₁ + x₂) + S_a(x₁ - x₂) = 2 S_a(x₁) + 2 S_a(x₂)`. -/
private lemma availableStorage_parallelogram [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (hkyp : (kypMatrix A B C D X).PosSemidef)
    (x₁ x₂ : n → ℝ) :
    availableStorage A B C D (x₁ + x₂) + availableStorage A B C D (x₁ - x₂) =
      2 * availableStorage A B C D x₁ + 2 * availableStorage A B C D x₂ := by
  have hle : ∀ a b : n → ℝ,
      availableStorage A B C D (a + b) + availableStorage A B C D (a - b) ≤
        2 * availableStorage A B C D a + 2 * availableStorage A B C D b := fun a b ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨T₁, u₁, hT₁, hu₁, rfl⟩, hlt₁⟩ :=
      exists_lt_of_lt_csSup (availableStorage_nonempty A B C D (a + b))
        (by rw [← availableStorage_def]; linarith :
          availableStorage A B C D (a + b) - ε / 4 < _)
    obtain ⟨_, ⟨T₂, u₂, hT₂, hu₂, rfl⟩, hlt₂⟩ :=
      exists_lt_of_lt_csSup (availableStorage_nonempty A B C D (a - b))
        (by rw [← availableStorage_def]; linarith :
          availableStorage A B C D (a - b) - ε / 4 < _)
    set T := max T₁ T₂
    obtain ⟨v₁, hv₁_cont, hv₁_err⟩ :=
      exists_extend_supplyIntegral A B C D (a + b) hT₁ (le_max_left T₁ T₂) hu₁
        (by linarith : 0 < ε / 4)
    obtain ⟨v₂, hv₂_cont, hv₂_err⟩ :=
      exists_extend_supplyIntegral A B C D (a - b) hT₂ (le_max_right T₁ T₂) hu₂
        (by linarith : 0 < ε / 4)
    let w₁ : ℝ → m → ℝ := (1 / 2 : ℝ) • (v₁ + v₂)
    let w₂ : ℝ → m → ℝ := (1 / 2 : ℝ) • (v₁ - v₂)
    have hw₁_cont : Continuous w₁ := (hv₁_cont.add hv₂_cont).const_smul (1 / 2 : ℝ)
    have hw₂_cont : Continuous w₂ := (hv₁_cont.sub hv₂_cont).const_smul (1 / 2 : ℝ)
    have ha_eq : a = (1 / 2 : ℝ) • ((a + b) + (a - b)) := by ext i; simp; ring
    have hb_eq : b = (1 / 2 : ℝ) • ((a + b) - (a - b)) := by ext i; simp; ring
    have hpara_int : supplyIntegral A B C D (a + b) v₁ T + supplyIntegral A B C D (a - b) v₂ T =
        2 * supplyIntegral A B C D a w₁ T + 2 * supplyIntegral A B C D b w₂ T := by
      dsimp only [supplyIntegral]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add
          ((supplyIntegral_continuous_cont A B C D (a + b) hv₁_cont).intervalIntegrable 0 T)
          ((supplyIntegral_continuous_cont A B C D (a - b) hv₂_cont).intervalIntegrable 0 T),
        ← intervalIntegral.integral_add
          (((supplyIntegral_continuous_cont A B C D a hw₁_cont).const_mul 2).intervalIntegrable 0 T)
          (((supplyIntegral_continuous_cont A B C D b hw₂_cont).const_mul 2).intervalIntegrable
            0 T)]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hx₁ : duhamelState A B a w₁ τ =
          (1 / 2 : ℝ) • (duhamelState A B (a + b) v₁ τ + duhamelState A B (a - b) v₂ τ) := by
        conv_lhs => rw [ha_eq]
        rw [duhamelState_smul, duhamelState_add A B (a + b) (a - b) hv₁_cont hv₂_cont]
      have hx₂ : duhamelState A B b w₂ τ =
          (1 / 2 : ℝ) • (duhamelState A B (a + b) v₁ τ - duhamelState A B (a - b) v₂ τ) := by
        conv_lhs => rw [hb_eq]
        rw [duhamelState_smul, duhamelState_sub A B (a + b) (a - b) hv₁_cont hv₂_cont]
      rw [hx₁, hx₂]
      simp only [w₁, w₂, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_smul,
        Matrix.mulVec_add, Matrix.mulVec_sub, ← smul_add, smul_dotProduct, dotProduct_smul,
        add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_eq_mul]
      ring
    have hw₁_le : -supplyIntegral A B C D a w₁ T ≤ availableStorage A B C D a :=
      le_csSup (availableStorage_bddAbove hX hkyp a)
        ⟨T, w₁, hT₁.trans (le_max_left _ _), hw₁_cont, rfl⟩
    have hw₂_le : -supplyIntegral A B C D b w₂ T ≤ availableStorage A B C D b :=
      le_csSup (availableStorage_bddAbove hX hkyp b)
        ⟨T, w₂, hT₁.trans (le_max_left _ _), hw₂_cont, rfl⟩
    rw [abs_le] at hv₁_err hv₂_err
    linarith
  refine le_antisymm (hle x₁ x₂) ?_
  have hrev := hle (x₁ + x₂) (x₁ - x₂)
  have h1 : (x₁ + x₂) + (x₁ - x₂) = (2 : ℝ) • x₁ := by ext i; simp; ring
  have h2 : (x₁ + x₂) - (x₁ - x₂) = (2 : ℝ) • x₂ := by ext i; simp; ring
  rw [h1, h2, availableStorage_smul hX hkyp 2 x₁, availableStorage_smul hX hkyp 2 x₂] at hrev
  linarith

/-- **Jordan–von Neumann polarization**: Any function `q : (n → ℝ) → ℝ` satisfying the
parallelogram law and `0 ≤ q x ≤ C * (x ⬝ᵥ x)` is a symmetric positive semidefinite quadratic
form `q x = (1 / 2) * (x ⬝ᵥ (X *ᵥ x))`. -/
private lemma exists_matrix_of_parallelogram [Fintype n]
    {q : (n → ℝ) → ℝ} (hq_nn : ∀ x, 0 ≤ q x)
    (hq_bd : ∃ C : ℝ, ∀ x, q x ≤ C * (x ⬝ᵥ x))
    (hq_para : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) :
    ∃ X : Matrix n n ℝ, X.PosSemidef ∧ ∀ x : n → ℝ, q x = (1 / 2 : ℝ) * (x ⬝ᵥ (X *ᵥ x)) := by
  classical
  have hq0 : q 0 = 0 := by have h := hq_para 0 0; simp at h; linarith
  have hq_neg : ∀ x, q (-x) = q x := fun x ↦ by have h := hq_para 0 x; simp [hq0] at h; linarith
  have hq_two : ∀ x, q (x + x) = 4 * q x := fun x ↦ by
    have h := hq_para x x; simp [hq0] at h; linarith
  let B : (n → ℝ) → (n → ℝ) → ℝ := fun x y ↦ (1 / 2 : ℝ) * (q (x + y) - q (x - y))
  have hB_symm : ∀ x y, B x y = B y x := fun x y ↦ by
    dsimp only [B]; rw [add_comm, ← neg_sub x y, hq_neg]
  have hB_diag : ∀ x, B x x = 2 * q x := fun x ↦ by
    dsimp only [B]; rw [sub_self, hq0, hq_two]; ring
  have hB_add : ∀ x y z, B (x + y) z = B x z + B y z := fun x y z ↦ by
    have h1 := hq_para (x + z) y; have h2 := hq_para (x - z) y
    have h3 : (x + z) + y = (x + y) + z := by abel
    have h4 : (x - z) + y = (x + y) - z := by abel
    have h5 : (x + z) - y = (x - y) + z := by abel
    have h6 : (x - z) - y = (x - y) - z := by abel
    rw [h3, h5] at h1; rw [h4, h6] at h2
    have hsum : B (x + y) z + B (x - y) z = 2 * B x z := by dsimp only [B]; linarith
    have h7 := hq_para (y + z) x; have h8 := hq_para (y - z) x
    have h9 : (y + z) + x = (x + y) + z := by abel
    have h10 : (y - z) + x = (x + y) - z := by abel
    have h11 : (y + z) - x = -((x - y) - z) := by abel
    have h12 : (y - z) - x = -((x - y) + z) := by abel
    rw [h9, h11, hq_neg] at h7; rw [h10, h12, hq_neg] at h8
    have hdiff : B (x + y) z - B (x - y) z = 2 * B y z := by dsimp only [B]; linarith
    linarith
  have hB_nat : ∀ (k : ℕ) (x y : n → ℝ), B ((k : ℝ) • x) y = (k : ℝ) * B x y := fun k x y ↦ by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_smul, zero_mul]
      have h := hB_add 0 0 y; rw [add_zero] at h; linarith
    | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, hB_add, ih, add_mul, one_mul]
  have hB_neg : ∀ x y, B (-x) y = -B x y := fun x y ↦ by
    have h0 := hB_nat 0 x y; simp only [Nat.cast_zero, zero_smul, zero_mul] at h0
    have h := hB_add x (-x) y; rw [add_neg_cancel, h0] at h; linarith
  have hB_int : ∀ (k : ℤ) (x y : n → ℝ), B ((k : ℝ) • x) y = (k : ℝ) * B x y := fun k x y ↦ by
    cases k with
    | ofNat m => simpa using hB_nat m x y
    | negSucc m =>
      rw [Int.cast_negSucc, neg_smul, hB_neg, hB_nat (m + 1), neg_mul]
  have hB_rat : ∀ (r : ℚ) (x y : n → ℝ), B ((r : ℝ) • x) y = (r : ℝ) * B x y := fun r x y ↦ by
    have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hmul : (r.den : ℝ) * B ((r : ℝ) • x) y = (r.num : ℝ) * B x y := by
      rw [← hB_nat r.den, smul_smul, show (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) by
        rw [Rat.cast_def]; field_simp [hden], hB_int]
    refine mul_left_cancel₀ hden ?_
    rw [hmul, Rat.cast_def]
    field_simp [hden]
  have hB_nonneg : ∀ x, 0 ≤ B x x := fun x ↦ by rw [hB_diag]; linarith [hq_nn x]
  have hB_smul : ∀ (c : ℝ) (x y : n → ℝ), B (c • x) y = c * B x y := fun c x y ↦ by
    obtain ⟨C, hC⟩ := hq_bd
    have hcs_sq : ∀ u v : n → ℝ, (B u v) ^ 2 ≤ B u u * B v v := fun u v ↦ by
      have hpoly : ∀ r : ℚ, 0 ≤ (r : ℝ) ^ 2 * B u u + 2 * (r : ℝ) * B u v + B v v := fun r ↦ by
        have h := hB_nonneg ((r : ℝ) • u + v)
        rw [hB_add] at h
        rw [hB_symm ((r : ℝ) • u), hB_add, hB_symm v ((r : ℝ) • u + v), hB_add,
          hB_rat, hB_symm u, hB_rat, hB_symm v ((r : ℝ) • u), hB_rat] at h
        linarith
      have hpoly_real : ∀ t : ℝ, 0 ≤ t ^ 2 * B u u + 2 * t * B u v + B v v := fun t ↦ by
        have hcl : IsClosed {s : ℝ | 0 ≤ s ^ 2 * B u u + 2 * s * B u v + B v v} :=
          isClosed_le continuous_const (by fun_prop)
        have hmem : t ∈ closure (Set.range (Rat.cast : ℚ → ℝ)) := by
          rw [Rat.denseRange_cast.closure_eq]; exact Set.mem_univ t
        exact hcl.closure_subset_iff.mpr (by rintro _ ⟨r, rfl⟩; exact hpoly r) hmem
      rcases (hB_nonneg u).eq_or_lt with hu0 | hu_pos
      · rw [← hu0, zero_mul]
        by_contra hlt; push Not at hlt
        have hne : B u v ≠ 0 := by intro h0; rw [h0] at hlt; norm_num at hlt
        have h := hpoly_real ((-B v v - 1) / (2 * B u v))
        rw [← hu0, mul_zero, zero_add] at h
        have hsimp : 2 * ((-B v v - 1) / (2 * B u v)) * B u v = -B v v - 1 := by field_simp [hne]
        linarith
      · have h := hpoly_real (-B u v / B u u)
        have hmul := mul_nonneg hu_pos.le h
        have hsimp : B u u * ((-B u v / B u u) ^ 2 * B u u + 2 * (-B u v / B u u) * B u v +
            B v v) = B u u * B v v - (B u v) ^ 2 := by field_simp [hu_pos.ne']; ring
        linarith
    have hB_sub : ∀ u v z, B (u - v) z = B u z - B v z := fun u v z ↦ by
      rw [sub_eq_add_neg, hB_add, hB_neg, sub_eq_add_neg]
    have hdiff_eq : ∀ r : ℚ, B (c • x) y - c * B x y =
        B ((c - r) • x) y - (c - r) * B x y := fun r ↦ by
      rw [sub_smul, hB_sub, hB_rat]; ring
    have hB_err : ∀ t : ℝ, (B (t • x) y) ^ 2 ≤
        (2 * max C 0 * t ^ 2 * (x ⬝ᵥ x)) * B y y := fun t ↦ by
      have h1 := hcs_sq (t • x) y
      have h2 : B (t • x) (t • x) ≤ 2 * max C 0 * t ^ 2 * (x ⬝ᵥ x) := by
        rw [hB_diag]
        have h3 := (hC (t • x)).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
          (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
        have hd : (t • x) ⬝ᵥ (t • x) = t ^ 2 * (x ⬝ᵥ x) := by
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        rw [hd] at h3; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (hB_nonneg y))
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Real.dist_eq]
    set S : ℝ := Real.sqrt (2 * max C 0 * (x ⬝ᵥ x) * B y y)
    set K : ℝ := S + |B x y| + 1
    have hK_pos : 0 < K := by positivity
    obtain ⟨r, hr⟩ := exists_rat_btwn (show c - ε / K < c + ε / K by linarith [div_pos hε hK_pos])
    have hcr : |c - (r : ℝ)| < ε / K := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [hdiff_eq r]
    have hterm1 : |B ((c - r) • x) y| ≤ |c - r| * S := by
      have hsq : (B ((c - r) • x) y) ^ 2 ≤ (|c - r| * S) ^ 2 := by
        have hS2 : S ^ 2 = 2 * max C 0 * (x ⬝ᵥ x) * B y y :=
          Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_max_right C 0))
            (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)) (hB_nonneg y))
        rw [mul_pow (|c - (r : ℝ)|) S, sq_abs, hS2]
        have herr := hB_err (c - r)
        linarith
      have hsq' : |B ((c - r) • x) y| ^ 2 ≤ (|c - r| * S) ^ 2 := by
        rwa [sq_abs (B ((c - r) • x) y)]
      nlinarith [abs_nonneg (B ((c - r) • x) y),
        mul_nonneg (abs_nonneg (c - (r : ℝ))) (Real.sqrt_nonneg (2 * max C 0 * (x ⬝ᵥ x) * B y y))]
    have htri : |B ((c - r) • x) y - (c - r) * B x y| ≤ |c - r| * K := by
      have hab : |(c - r) * B x y| = |c - r| * |B x y| := abs_mul _ _
      calc |B ((c - r) • x) y - (c - r) * B x y|
          ≤ |B ((c - r) • x) y| + |(c - r) * B x y| := abs_sub _ _
        _ = |B ((c - r) • x) y| + |c - r| * |B x y| := by rw [hab]
        _ ≤ |c - r| * S + |c - r| * |B x y| := by linarith
        _ ≤ |c - r| * K := by dsimp only [K]; nlinarith [abs_nonneg (c - (r : ℝ))]
    calc |B ((c - r) • x) y - (c - r) * B x y|
        ≤ |c - r| * K := htri
      _ ≤ (ε / K) * K := mul_le_mul_of_nonneg_right hcr.le hK_pos.le
      _ = ε := div_mul_cancel₀ ε hK_pos.ne'
  let X : Matrix n n ℝ := Matrix.of fun i j ↦ B (Pi.single i 1) (Pi.single j 1)
  have hB_eq : ∀ x y : n → ℝ, B x y = x ⬝ᵥ (X *ᵥ y) := by
    have hsum_left : ∀ (s : Finset n) (f : n → n → ℝ) (y : n → ℝ),
        B (∑ i ∈ s, f i) y = ∑ i ∈ s, B (f i) y := fun s f y ↦ by
      induction s using Finset.cons_induction with
      | empty => simp only [Finset.sum_empty]; have h := hB_smul 0 0 y; simpa using h
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hB_add, ih]
    have hsum_right : ∀ (x : n → ℝ) (s : Finset n) (f : n → n → ℝ),
        B x (∑ j ∈ s, f j) = ∑ j ∈ s, B x (f j) := fun x s f ↦ by
      rw [hB_symm, hsum_left]; exact Finset.sum_congr rfl fun j _ ↦ hB_symm _ _
    intro x y
    have hx_repr : x = ∑ i : n, x i • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hy_repr : y = ∑ j : n, y j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx_repr, hy_repr]
    rw [hsum_left]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hB_smul, hsum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hB_symm, hB_smul, hB_symm]
    change x i * (y j * X i j) = x i * (X i j * y j); ring
  refine ⟨X, ?_, fun x ↦ by linarith [hB_diag x, hB_eq x x]⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [X, hB_symm], fun v ↦ ?_⟩
  rw [star_trivial, ← hB_eq v v]
  exact hB_nonneg v

/-- **Existence of Willems' minimal KYP solution `X_min`** (`BreU21.tex` Section 2.2): For every
minimal, Hurwitz-stable, positive real system `(A, B, C, D)` — regular or singular — there exists
a symmetric positive definite minimal solution `Xmin` of the KYP inequality `W(X) ≥ 0` such that
`(X - Xmin).PosSemidef` for every symmetric positive semidefinite KYP solution `X`. -/
theorem exists_isMinimalKYPSolution [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {B : Matrix n m ℝ} {C : Matrix m n ℝ}
    (hmin : IsMinimal A B C) {D : Matrix m m ℝ} (hpr : IsPositiveReal A B C D) :
    ∃ Xmin : Matrix n n ℝ, Xmin.PosDef ∧ IsMinimalKYPSolution A B C D Xmin := by
  obtain ⟨X₀, hX₀_pd, hX₀_kyp⟩ := exists_posDef_kypMatrix_posSemidef_of_isPositiveReal hA hmin D hpr
  have hq_bd : ∃ K : ℝ, ∀ x : n → ℝ, availableStorage A B C D x ≤ K * (x ⬝ᵥ x) := by
    refine ⟨(1 / 2 : ℝ) * ∑ i : n, ∑ j : n, |X₀ i j|, fun x ↦ ?_⟩
    have hle := availableStorage_le_quad hX₀_pd.posSemidef hX₀_kyp x
    have hquad : x ⬝ᵥ (X₀ *ᵥ x) ≤ (∑ i : n, ∑ j : n, |X₀ i j|) * (x ⬝ᵥ x) := by
      have h1 : x ⬝ᵥ (X₀ *ᵥ x) ≤ ∑ i : n, ∑ j : n, |X₀ i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have habs : x i * (X₀ i j * x j) ≤ |X₀ i j| * |x i * x j| := by
          calc x i * (X₀ i j * x j) ≤ |x i * (X₀ i j * x j)| := le_abs_self _
            _ = |X₀ i j| * |x i * x j| := by rw [abs_mul, abs_mul, abs_mul]; ring
        have hamgm : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
          rw [abs_mul]; nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
        exact habs.trans (mul_le_mul_of_nonneg_left hamgm (abs_nonneg _))
      have h2 : ∑ i : n, ∑ j : n, |X₀ i j| * ((x i ^ 2 + x j ^ 2) / 2) ≤
          (∑ i : n, ∑ j : n, |X₀ i j|) * (x ⬝ᵥ x) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hi : x i ^ 2 ≤ x ⬝ᵥ x := by
          rw [sq, dotProduct]
          exact Finset.single_le_sum (f := fun k ↦ x k * x k)
            (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ i)
        have hj : x j ^ 2 ≤ x ⬝ᵥ x := by
          rw [sq, dotProduct]
          exact Finset.single_le_sum (f := fun k ↦ x k * x k)
            (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ j)
        linarith
      exact h1.trans h2
    linarith
  obtain ⟨Xmin, hXmin_psd, hSa_eq⟩ := exists_matrix_of_parallelogram
    (availableStorage_nonneg hX₀_pd.posSemidef hX₀_kyp) hq_bd
    (availableStorage_parallelogram hX₀_pd.posSemidef hX₀_kyp)
  have hXmin_symm : Xmin.IsSymm := hXmin_psd.isHermitian.isSymm
  have hXmin_kyp : (kypMatrix A B C D Xmin).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (kypMatrix_isSymm A B C D hXmin_symm), fun v ↦ ?_⟩
    rw [star_trivial]
    set x₀ : n → ℝ := v ∘ Sum.inl
    set u₀ : m → ℝ := v ∘ Sum.inr
    have hv : v = Sum.elim x₀ u₀ := by ext (_ | _) <;> rfl
    rw [hv, dotProduct_kypMatrix_mulVec A B C D hXmin_symm x₀ u₀]
    let x : ℝ → n → ℝ := duhamelState A B x₀ (fun _ ↦ u₀)
    have htraj := duhamelState_isLTITrajectory A B C D x₀ (continuous_const : Continuous fun _ ↦ u₀)
    have hx_deriv := (isLTITrajectory_iff.mp htraj).2.1
    let F : ℝ → ℝ := fun h ↦
      supplyIntegral A B C D x₀ (fun _ ↦ u₀) h -
        ((1 / 2 : ℝ) * (x h ⬝ᵥ (Xmin *ᵥ x h)) - (1 / 2 : ℝ) * (x₀ ⬝ᵥ (Xmin *ᵥ x₀)))
    have hF0 : F 0 = 0 := by simp [F, supplyIntegral, x, duhamelState_zero]
    have hF_nn : ∀ h : ℝ, 0 ≤ h → 0 ≤ F h := fun h hh ↦ by
      have hd := availableStorage_dissipation_const hX₀_pd.posSemidef hX₀_kyp x₀ u₀ hh
      rw [hSa_eq, hSa_eq] at hd; dsimp only [F, x]; linarith
    have hF_deriv : HasDerivAt F
        ((C *ᵥ x₀ + D *ᵥ u₀) ⬝ᵥ u₀ - x₀ ⬝ᵥ (Xmin *ᵥ (A *ᵥ x₀ + B *ᵥ u₀))) 0 := by
      have hg_cont := supplyIntegral_continuous_cont A B C D x₀
        (continuous_const : Continuous fun _ ↦ u₀)
      have h1 : HasDerivAt (fun h ↦ supplyIntegral A B C D x₀ (fun _ ↦ u₀) h)
          ((C *ᵥ x₀ + D *ᵥ u₀) ⬝ᵥ u₀) 0 := by
        have h := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 0)
          hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
        simpa [supplyIntegral, duhamelState_zero] using h
      have h2 : HasDerivAt (fun h ↦ (1 / 2 : ℝ) * (x h ⬝ᵥ (Xmin *ᵥ x h)) -
            (1 / 2 : ℝ) * (x₀ ⬝ᵥ (Xmin *ᵥ x₀)))
          (x₀ ⬝ᵥ (Xmin *ᵥ (A *ᵥ x₀ + B *ᵥ u₀))) 0 := by
        have h := Matrix.hasDerivAt_half_dotProduct_mulVec hXmin_psd.isHermitian (hx_deriv 0)
        simpa [x, duhamelState_zero] using h.sub_const ((1 / 2 : ℝ) * (x₀ ⬝ᵥ (Xmin *ᵥ x₀)))
      exact h1.sub h2
    have hderiv_nn : 0 ≤ (C *ᵥ x₀ + D *ᵥ u₀) ⬝ᵥ u₀ - x₀ ⬝ᵥ (Xmin *ᵥ (A *ᵥ x₀ + B *ᵥ u₀)) := by
      have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_gt hx
      have hslope : Tendsto (fun h : ℝ ↦ (F h - F 0) / h) (𝓝[>] 0)
          (𝓝 ((C *ᵥ x₀ + D *ᵥ u₀) ⬝ᵥ u₀ - x₀ ⬝ᵥ (Xmin *ᵥ (A *ᵥ x₀ + B *ᵥ u₀)))) := by
        have h := (hasDerivAt_iff_tendsto_slope.mp hF_deriv).mono_left (nhdsWithin_mono 0 hsub)
        exact h.congr fun t ↦ by simp [slope_def_field]
      refine ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
      rw [hF0, sub_zero]
      exact div_nonneg (hF_nn h hh.le) hh.le
    linarith
  have hXmin_pd : Xmin.PosDef :=
    posDef_of_posSemidef_kypMatrix_of_isObservable (isMinimal_iff.mp hmin).2 hXmin_psd hXmin_kyp
  refine ⟨Xmin, hXmin_pd, isMinimalKYPSolution_iff.mpr ⟨hXmin_psd, hXmin_kyp, fun X hX hkyp ↦ ?_⟩⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hX.isHermitian.isSymm.sub hXmin_symm), fun v ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  have hle := availableStorage_le_quad hX hkyp v
  rw [hSa_eq v] at hle; linarith

/-- **Existence of Willems' maximal KYP solution `X_max`** (`BreU21.tex` Section 2.2): Obtained by
duality from the minimal KYP solution `Ymin` of the transposed system `(Aᵀ, Cᵀ, Bᵀ, Dᵀ)` as
`Xmax = Ymin⁻¹`, satisfying `0 < Xmin ≤ X ≤ Xmax` for every symmetric positive semidefinite KYP
solution `X`. -/
theorem exists_isMaximalKYPSolution [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {B : Matrix n m ℝ} {C : Matrix m n ℝ}
    (hmin : IsMinimal A B C) {D : Matrix m m ℝ} (hpr : IsPositiveReal A B C D) :
    ∃ Xmax : Matrix n n ℝ, Xmax.PosDef ∧ IsMaximalKYPSolution A B C D Xmax := by
  classical
  have hAt_hurw : Aᵀ.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro μ v hv heig
    have hdet : ((Aᵀ).map (algebraMap ℝ ℂ) - μ • (1 : Matrix n n ℂ)).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]⟩
    have hdet' : (A.map (algebraMap ℝ ℂ) - μ • (1 : Matrix n n ℂ)).det = 0 := by
      have htr : ((A.map (algebraMap ℝ ℂ) - μ • (1 : Matrix n n ℂ))ᵀ).det =
          (A.map (algebraMap ℝ ℂ) - μ • (1 : Matrix n n ℂ)).det := Matrix.det_transpose _
      rw [← htr, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
      simpa [Matrix.transpose_map] using hdet
    obtain ⟨w, hw, hw_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet'
    have heig' : (A.map (algebraMap ℝ ℂ)) *ᵥ w = μ • w := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw_eq
      exact hw_eq
    exact (Matrix.isHurwitzStable_iff_forall_eigenvector A).mp hA μ w hw heig'
  have hdual_min : IsMinimal Aᵀ Cᵀ Bᵀ := by
    rw [isMinimal_iff] at hmin ⊢
    exact ⟨Matrix.isControllable_iff_isObservable_transpose_field.mpr (by simpa using hmin.2),
      Matrix.isObservable_iff_isControllable_transpose_field.mpr (by simpa using hmin.1)⟩
  have hdual_pr : IsPositiveReal Aᵀ Cᵀ Bᵀ Dᵀ := by
    rw [isPositiveReal_iff] at hpr ⊢
    intro ω
    have htr : popovFun Aᵀ Cᵀ Bᵀ Dᵀ (I * (ω : ℂ)) = (popovFun A B C D (I * (ω : ℂ)))ᵀ := by
      rw [popovFun_def, popovFun_def, Matrix.transpose_add, Matrix.transpose_transpose]
      have hG : ∀ s : ℂ, transferFun Aᵀ Cᵀ Bᵀ Dᵀ s = (transferFun A B C D s)ᵀ := fun s ↦ by
        rw [transferFun_eq, transferFun_eq, Matrix.transpose_add, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_sub,
          Matrix.transpose_smul, Matrix.transpose_one]
        simp [Matrix.transpose_map, Matrix.mul_assoc]
      rw [hG, hG, Matrix.transpose_transpose, add_comm]
    rw [htr]
    exact (hpr ω).transpose
  obtain ⟨Ymin, hYmin_pd, hYmin⟩ := exists_isMinimalKYPSolution hAt_hurw hdual_min hdual_pr
  have hYmin_inv_pd : Ymin⁻¹.PosDef := hYmin_pd.inv
  have hY_kyp_iff : ∀ Y : Matrix n n ℝ, Y.PosDef →
      ((kypMatrix Aᵀ Cᵀ Bᵀ Dᵀ Y).PosSemidef ↔ (kypMatrix A B C D Y⁻¹).PosSemidef) := fun Y hY ↦ by
    have hY_det : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY.det_pos.ne'
    have hY_inv_mul : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y hY_det
    have hY_mul_inv : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y hY_det
    have hYi_symm : (Y⁻¹)ᵀ = Y⁻¹ := hY.inv.isHermitian.isSymm.eq
    set U : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
      Matrix.fromBlocks Y⁻¹ (0 : Matrix n m ℝ) (0 : Matrix m n ℝ) (-1 : Matrix m m ℝ)
    have hU_unit : IsUnit U :=
      Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hY.inv.isUnit, isUnit_one.neg⟩
    have hU_symm : star U = U := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.fromBlocks_transpose, hYi_symm, Matrix.transpose_zero, Matrix.transpose_zero,
        Matrix.transpose_neg, Matrix.transpose_one]
    have hcong : kypMatrix A B C D Y⁻¹ = star U * kypMatrix Aᵀ Cᵀ Bᵀ Dᵀ Y * U := by
      rw [hU_symm, kypMatrix_def, kypMatrix_def, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one, neg_neg, Matrix.transpose_transpose]
      have h11 : Y⁻¹ * (-(A * Y) - Y * Aᵀ) * Y⁻¹ = -(Aᵀ * Y⁻¹) - Y⁻¹ * A := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
          Matrix.mul_assoc Y⁻¹ (A * Y) Y⁻¹, Matrix.mul_assoc A Y Y⁻¹, hY_mul_inv, Matrix.mul_one,
          ← Matrix.mul_assoc Y⁻¹ Y Aᵀ, hY_inv_mul, Matrix.one_mul]
        ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply]; ring
      have h12 : -(Y⁻¹ * (B - Y * Cᵀ)) = Cᵀ - Y⁻¹ * B := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc Y⁻¹ Y Cᵀ, hY_inv_mul, Matrix.one_mul]
        ext i j; simp only [Matrix.neg_apply, Matrix.sub_apply]; ring
      have h21 : -((Bᵀ - C * Y) * Y⁻¹) = C - Bᵀ * Y⁻¹ := by
        rw [Matrix.sub_mul, Matrix.mul_assoc C Y Y⁻¹, hY_mul_inv, Matrix.mul_one]
        ext i j; simp only [Matrix.neg_apply, Matrix.sub_apply]; ring
      ext (i | i) (j | j)
      · rw [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁, h11]
      · rw [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₂, h12]
      · rw [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₁, h21]
      · simp [add_comm]
    rw [hcong, hU_unit.posSemidef_star_left_conjugate_iff]
  have hYmin_kyp : (kypMatrix A B C D Ymin⁻¹).PosSemidef :=
    (hY_kyp_iff Ymin hYmin_pd).mp (isMinimalKYPSolution_iff.mp hYmin).2.1
  have hinv_antitone : ∀ {P Q : Matrix n n ℝ}, P.PosDef → Q.PosDef → (Q - P).PosSemidef →
      (P⁻¹ - Q⁻¹).PosSemidef := by
    intro P Q hP hQ hQP
    have hP_symm : Pᵀ = P := hP.isHermitian.isSymm.eq
    have hQ_symm : Qᵀ = Q := hQ.isHermitian.isSymm.eq
    have hPi_symm : (P⁻¹)ᵀ = P⁻¹ := hP.inv.isHermitian.isSymm.eq
    have hQi_symm : (Q⁻¹)ᵀ = Q⁻¹ := hQ.inv.isHermitian.isSymm.eq
    have hP_det : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
    have hQ_det : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
    have hP_mul_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det
    have hQ_mul_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_det
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr
      (hP.inv.isHermitian.isSymm.sub hQ.inv.isHermitian.isSymm), fun v ↦ ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    let u : n → ℝ := P⁻¹ *ᵥ v - Q⁻¹ *ᵥ v
    let w : n → ℝ := Q⁻¹ *ᵥ v
    have h1 : 0 ≤ u ⬝ᵥ (P *ᵥ u) := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP.posSemidef).2 u
      rwa [star_trivial] at h
    have h2 : 0 ≤ w ⬝ᵥ ((Q - P) *ᵥ w) := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQP).2 w
      rwa [star_trivial] at h
    have hPu : P *ᵥ u = v - P *ᵥ w := by
      simp only [u, w, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP_mul_inv, Matrix.one_mulVec]
    have hQw : Q *ᵥ w = v := by
      simp only [w, Matrix.mulVec_mulVec, hQ_mul_inv, Matrix.one_mulVec]
    have hcross : (P⁻¹ *ᵥ v) ⬝ᵥ (P *ᵥ w) = v ⬝ᵥ w := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hP_symm, Matrix.mulVec_mulVec, hP_mul_inv,
        Matrix.one_mulVec]
    have h1_eq : u ⬝ᵥ (P *ᵥ u) = v ⬝ᵥ (P⁻¹ *ᵥ v) - 2 * (v ⬝ᵥ w) + w ⬝ᵥ (P *ᵥ w) := by
      rw [hPu]
      simp only [u, sub_dotProduct, dotProduct_sub, hcross]
      have hs1 : (P⁻¹ *ᵥ v) ⬝ᵥ v = v ⬝ᵥ (P⁻¹ *ᵥ v) := dotProduct_comm _ _
      have hs2 : w ⬝ᵥ v = v ⬝ᵥ w := dotProduct_comm _ _
      linarith
    have h2_eq : w ⬝ᵥ ((Q - P) *ᵥ w) = v ⬝ᵥ w - w ⬝ᵥ (P *ᵥ w) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hQw, dotProduct_comm w v]
    linarith
  refine ⟨Ymin⁻¹, hYmin_inv_pd, isMaximalKYPSolution_iff.mpr
    ⟨hYmin_inv_pd.posSemidef, hYmin_kyp, fun X hX hkyp ↦ ?_⟩⟩
  have hX_pd : X.PosDef :=
    posDef_of_posSemidef_kypMatrix_of_isObservable (isMinimal_iff.mp hmin).2 hX hkyp
  have hX_inv_inv : (X⁻¹)⁻¹ = X := by
    have hX_det : IsUnit X.det := isUnit_iff_ne_zero.mpr hX_pd.det_pos.ne'
    exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul X hX_det)
  have hX_inv_kyp : (kypMatrix Aᵀ Cᵀ Bᵀ Dᵀ X⁻¹).PosSemidef :=
    (hY_kyp_iff X⁻¹ hX_pd.inv).mpr (by rwa [hX_inv_inv])
  have hle : (X⁻¹ - Ymin).PosSemidef :=
    (isMinimalKYPSolution_iff.mp hYmin).2.2 X⁻¹ hX_pd.inv.posSemidef hX_inv_kyp
  have hres := hinv_antitone hYmin_pd hX_pd.inv hle
  rwa [hX_inv_inv] at hres

end WillemsSolutions

end Papers.arxiv_2103_13194
