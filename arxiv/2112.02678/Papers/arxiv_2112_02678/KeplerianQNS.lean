module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ethan R. Burnett and Hanspeter Schaub, "Spacecraft Relative Motion Dynamics and Control Using
Fundamental Solution Constants", arXiv:2112.02678 (v1), https://arxiv.org/abs/2112.02678.
Original paper copyright (c) 2021 Ethan R. Burnett and Hanspeter Schaub, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_02678.KeplerianOrbit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quasi-Nonsingular Lyapunov–Floquet Matrix and Spherical Coordinate Maps

Formalization of the quasi-nonsingular (QNS) orbital-element Lyapunov–Floquet transformation
`[P_{δoe}(θ)]` and the spherical/Cartesian linearized coordinate maps `[F(θ)]` and `[G_s(θ)]`
from Section 2.1 of Burnett and Schaub (`arXiv:2112.02678v1`):
- Integral auxiliary functions `F21`, `F24`, `F25`, matrix entries `P21`, `P22`, `P24`, `P25`,
  exact derivatives, explicit inverse `PdoeInv`, and matrix differential equation
  `Pdoe'(θ) = Adoe(θ) Pdoe(θ) - Pdoe(θ) Λ_{δoe}`.
- Cartesian-to-spherical map `Fmat` / `FmatInv` and QNS-to-spherical map `GsMat` / `GsMatInv` with
  closed-form inverse identities.
- Mapped spherical Lyapunov–Floquet matrix `Pxs` and LTI matrix `LambdaXs`.

## Main declarations

- `Papers.arxiv_2112_02678.KeplerChiefOrbit.F21`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.F24`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.F25`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.P21`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.P22`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.P24`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.P25`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.Pdoe`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.PdoeInv`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.Adoe`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.LambdaDoe`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.hasDerivAt_Pdoe`.
- `Papers.arxiv_2112_02678.KeplerChiefOrbit.Fmat`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.FmatInv`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.GsMat`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.GsMatInv`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.GsMat_mulVec_phase`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.Pxs`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.LambdaXs`.

## Source correspondence

Read against `Burnett_JGCD_arXiv_winter2021.tex`
(`arXiv:2112.02678v1`), Section 2.1 (Eqs. (18)–(22)).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2112_02678

namespace KeplerChiefOrbit

/-! ### QNS Lyapunov–Floquet Matrix `[P_{δoe}(θ)]` and Matrix ODE -/

section QNSLF

variable (o : KeplerChiefOrbit)

/-- Auxiliary integral function `𝔽₂₁(θ)` in Eq. (20b). -/
noncomputable def F21 (θ : ℝ) : ℝ :=
  (6 / o.eta ^ 3) * (Real.arctan ((o.q2 + (1 - o.q1) * Real.tan (θ / 2)) / o.eta) - θ / 2) +
    3 * (o.q2 + (o.q1 ^ 2 + o.q2 ^ 2) * Real.sin θ) /
      (o.q1 * (o.q1 ^ 2 + o.q2 ^ 2 - 1) * o.kappa θ)

/-- Auxiliary integral function `𝔽₂₄(θ)` in Eq. (20e). -/
noncomputable def F24 (θ : ℝ) : ℝ :=
  4 * (o.q2 + Real.sin θ) / (o.kappa θ) ^ 2 + 4 * Real.sin θ / o.kappa θ

/-- Auxiliary integral function `𝔽₂₅(θ)` in Eq. (20g). -/
noncomputable def F25 (θ : ℝ) : ℝ :=
  4 * (1 - o.q1 ^ 2 + o.q2 * Real.sin θ) / (o.q1 * (o.kappa θ) ^ 2) +
    4 * o.q2 * Real.sin θ / (o.q1 * o.kappa θ)

/-- Entry `P₂₁(θ)` of `[P_{δoe}(θ)]`. -/
noncomputable def P21 (θ : ℝ) : ℝ := (o.kappa θ) ^ 2 / (2 * o.a) * (o.F21 o.θ₀ - o.F21 θ)
/-- Entry `P₂₂(θ)` of `[P_{δoe}(θ)]`. -/
noncomputable def P22 (θ : ℝ) : ℝ := (o.kappa θ) ^ 2 / o.kappa0 ^ 2
/-- Entry `P₂₄(θ)` of `[P_{δoe}(θ)]`. -/
noncomputable def P24 (θ : ℝ) : ℝ :=
  (o.kappa θ) ^ 2 / (4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1)) * (o.F24 o.θ₀ - o.F24 θ)
/-- Entry `P₂₅(θ)` of `[P_{δoe}(θ)]`. -/
noncomputable def P25 (θ : ℝ) : ℝ :=
  (o.kappa θ) ^ 2 / (4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1)) * (o.F25 o.θ₀ - o.F25 θ)

/-- Unfolded formula for `F21`. -/
theorem F21_def (θ : ℝ) : o.F21 θ =
    (6 / o.eta ^ 3) * (Real.arctan ((o.q2 + (1 - o.q1) * Real.tan (θ / 2)) / o.eta) - θ / 2) +
    3 * (o.q2 + (o.q1 ^ 2 + o.q2 ^ 2) * Real.sin θ) /
      (o.q1 * (o.q1 ^ 2 + o.q2 ^ 2 - 1) * o.kappa θ) := by rfl
/-- Unfolded formula for `F24`. -/
theorem F24_def (θ : ℝ) :
    o.F24 θ = 4 * (o.q2 + Real.sin θ) / (o.kappa θ) ^ 2 +
      4 * Real.sin θ / o.kappa θ := by rfl
/-- Unfolded formula for `F25`. -/
theorem F25_def (θ : ℝ) : o.F25 θ =
    4 * (1 - o.q1 ^ 2 + o.q2 * Real.sin θ) / (o.q1 * (o.kappa θ) ^ 2) +
      4 * o.q2 * Real.sin θ / (o.q1 * o.kappa θ) := by rfl
/-- Unfolded formula for `P21`. -/
theorem P21_def (θ : ℝ) :
    o.P21 θ = (o.kappa θ) ^ 2 / (2 * o.a) * (o.F21 o.θ₀ - o.F21 θ) := by rfl
/-- Unfolded formula for `P22`. -/
theorem P22_def (θ : ℝ) : o.P22 θ = (o.kappa θ) ^ 2 / o.kappa0 ^ 2 := by rfl
/-- Unfolded formula for `P24`. -/
theorem P24_def (θ : ℝ) :
    o.P24 θ = (o.kappa θ) ^ 2 / (4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1)) * (o.F24 o.θ₀ - o.F24 θ) := by
  rfl
/-- Unfolded formula for `P25`. -/
theorem P25_def (θ : ℝ) :
    o.P25 θ = (o.kappa θ) ^ 2 / (4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1)) * (o.F25 o.θ₀ - o.F25 θ) := by
  rfl

/-- Initial-epoch vanishing `P₂₁(θ₀) = 0`. -/
@[simp, grind =] theorem P21_self : o.P21 o.θ₀ = 0 := by simp [P21]
/-- Initial-epoch normalization `P₂₂(θ₀) = 1`. -/
@[simp, grind =] theorem P22_self (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) : o.P22 o.θ₀ = 1 := by
  rw [P22, ← kappa0_def, div_self (pow_ne_zero 2 (o.kappa0_ne_zero he_nonneg he_lt))]
/-- Initial-epoch vanishing `P₂₄(θ₀) = 0`. -/
@[simp, grind =] theorem P24_self : o.P24 o.θ₀ = 0 := by simp [P24]
/-- Initial-epoch vanishing `P₂₅(θ₀) = 0`. -/
@[simp, grind =] theorem P25_self : o.P25 o.θ₀ = 0 := by simp [P25]

/-- Exact invariance identity `P₂₂(θ) - q₂ P₂₄(θ) + q₁ P₂₅(θ) = 1`. -/
theorem P22_sub_q2_P24_add_q1_P25 (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (hq1 : o.q1 ≠ 0)
    (θ : ℝ) : o.P22 θ - o.q2 * o.P24 θ + o.q1 * o.P25 θ = 1 := by
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ; have hk0_ne := o.kappa0_ne_zero he_nonneg he_lt
  have h1e_ne : o.q1 ^ 2 + o.q2 ^ 2 - 1 ≠ 0 := by
    rw [o.q1_sq_add_q2_sq]; linarith [o.one_sub_e_sq_pos (by linarith) he_lt]
  have hid : ∀ x : ℝ, o.kappa x ≠ 0 →
      -o.q2 * o.F24 x + o.q1 * o.F25 x = -4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1) / (o.kappa x) ^ 2 := by
    intro x hkx; rw [F24, F25]; field_simp [hq1, hkx]; ring
  rw [P22, P24, P25]
  have h0 := hid o.θ₀ (o.kappa_ne_zero he_nonneg he_lt o.θ₀)
  rw [← kappa0_def] at h0
  calc
    o.kappa θ ^ 2 / o.kappa0 ^ 2 -
        o.q2 * (o.kappa θ ^ 2 / (4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1)) * (o.F24 o.θ₀ - o.F24 θ)) +
        o.q1 * (o.kappa θ ^ 2 / (4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1)) * (o.F25 o.θ₀ - o.F25 θ))
        = o.kappa θ ^ 2 / o.kappa0 ^ 2 + o.kappa θ ^ 2 / (4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1)) *
            ((-o.q2 * o.F24 o.θ₀ + o.q1 * o.F25 o.θ₀) - (-o.q2 * o.F24 θ + o.q1 * o.F25 θ)) := by
          ring
    _ = o.kappa θ ^ 2 / o.kappa0 ^ 2 + o.kappa θ ^ 2 / (4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1)) *
          ((-4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1) / o.kappa0 ^ 2) -
            (-4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1) / o.kappa θ ^ 2)) := by rw [h0, hid θ hk_ne]
    _ = 1 := by field_simp [hk_ne, hk0_ne, h1e_ne]; ring

/-- QNS orbital-element Lyapunov–Floquet matrix `[P_{δoe}(θ)]` (Eq. (19)). -/
noncomputable def Pdoe (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦
  if i.1 = 1 ∧ j.1 = 0 then o.P21 θ else if i.1 = 1 ∧ j.1 = 1 then o.P22 θ
  else if i.1 = 1 ∧ j.1 = 3 then o.P24 θ else if i.1 = 1 ∧ j.1 = 4 then o.P25 θ
  else if i = j then 1 else 0

/-- Explicit inverse `[P_{δoe}(θ)]⁻¹` of `[P_{δoe}(θ)]`. -/
noncomputable def PdoeInv (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦
  if i.1 = 1 ∧ j.1 = 0 then -o.P21 θ / o.P22 θ else if i.1 = 1 ∧ j.1 = 1 then 1 / o.P22 θ
  else if i.1 = 1 ∧ j.1 = 3 then -o.P24 θ / o.P22 θ
  else if i.1 = 1 ∧ j.1 = 4 then -o.P25 θ / o.P22 θ else if i = j then 1 else 0

/-- Linearized QNS orbital-element plant matrix `[A_{δoe}(θ)]`. -/
noncomputable def Adoe (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦
  if i.1 = 1 ∧ j.1 = 0 then -3 / (2 * o.a)
  else if i.1 = 1 ∧ j.1 = 1 then 2 * (o.q2 * Real.cos θ - o.q1 * Real.sin θ) / o.kappa θ
  else if i.1 = 1 ∧ j.1 = 3 then 2 * Real.cos θ / o.kappa θ + 3 * o.q1 / (1 - o.e ^ 2)
  else if i.1 = 1 ∧ j.1 = 4 then 2 * Real.sin θ / o.kappa θ + 3 * o.q2 / (1 - o.e ^ 2) else 0

/-- Constant LTI matrix `[Λ_{δoe}]` with single nonzero entry `(1, 0) = R₂₁`. -/
noncomputable def LambdaDoe : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 0 then o.R21 else 0

@[simp, grind =] lemma Pdoe_apply (θ : ℝ) (i j : Fin 6) : o.Pdoe θ i j =
    if i.1 = 1 ∧ j.1 = 0 then o.P21 θ else if i.1 = 1 ∧ j.1 = 1 then o.P22 θ
    else if i.1 = 1 ∧ j.1 = 3 then o.P24 θ else if i.1 = 1 ∧ j.1 = 4 then o.P25 θ
    else if i = j then 1 else 0 := by rfl

@[simp, grind =] lemma PdoeInv_apply (θ : ℝ) (i j : Fin 6) : o.PdoeInv θ i j =
    if i.1 = 1 ∧ j.1 = 0 then -o.P21 θ / o.P22 θ else if i.1 = 1 ∧ j.1 = 1 then 1 / o.P22 θ
    else if i.1 = 1 ∧ j.1 = 3 then -o.P24 θ / o.P22 θ
    else if i.1 = 1 ∧ j.1 = 4 then -o.P25 θ / o.P22 θ else if i = j then 1 else 0 := by rfl

@[simp, grind =] lemma Adoe_apply (θ : ℝ) (i j : Fin 6) : o.Adoe θ i j =
    if i.1 = 1 ∧ j.1 = 0 then -3 / (2 * o.a)
    else if i.1 = 1 ∧ j.1 = 1 then 2 * (o.q2 * Real.cos θ - o.q1 * Real.sin θ) / o.kappa θ
    else if i.1 = 1 ∧ j.1 = 3 then 2 * Real.cos θ / o.kappa θ + 3 * o.q1 / (1 - o.e ^ 2)
    else if i.1 = 1 ∧ j.1 = 4 then 2 * Real.sin θ / o.kappa θ + 3 * o.q2 / (1 - o.e ^ 2)
    else 0 := by
  rfl

@[simp, grind =] lemma LambdaDoe_apply (i j : Fin 6) : o.LambdaDoe i j =
    if i.1 = 1 ∧ j.1 = 0 then o.R21 else 0 := by rfl

/-- At `θ = θ₀`, `[P_{δoe}(θ₀)] = I₆`. -/
theorem Pdoe_self (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) : o.Pdoe o.θ₀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Pdoe_apply, o.P21_self, o.P22_self he_nonneg he_lt, o.P24_self, o.P25_self]

/-- Nonvanishing of `P₂₂(θ)`. -/
theorem P22_ne_zero (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) : o.P22 θ ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 (o.kappa_ne_zero he_nonneg he_lt θ))
    (pow_ne_zero 2 (o.kappa0_ne_zero he_nonneg he_lt))

/-- Right inverse identity `[P_{δoe}(θ)] [P_{δoe}(θ)]⁻¹ = I₆`. -/
theorem Pdoe_mul_PdoeInv (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) :
    o.Pdoe θ * o.PdoeInv θ = 1 := by
  have hp22 := o.P22_ne_zero he_nonneg he_lt θ
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, Pdoe_apply, PdoeInv_apply] <;>
    field_simp [hp22] <;> ring

/-- Left inverse identity `[P_{δoe}(θ)]⁻¹ [P_{δoe}(θ)] = I₆`. -/
theorem PdoeInv_mul_Pdoe (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) :
    o.PdoeInv θ * o.Pdoe θ = 1 := mul_eq_one_comm.mp (o.Pdoe_mul_PdoeInv he_nonneg he_lt θ)

/-- Invertibility of `[P_{δoe}(θ)]` for `0 ≤ e < 1`. -/
theorem isUnit_Pdoe (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) : IsUnit (o.Pdoe θ) :=
  ⟨⟨o.Pdoe θ, o.PdoeInv θ, o.Pdoe_mul_PdoeInv he_nonneg he_lt θ,
    o.PdoeInv_mul_Pdoe he_nonneg he_lt θ⟩, rfl⟩

/-- Explicit inverse equality `(o.Pdoe θ)⁻¹ = o.PdoeInv θ`. -/
theorem Pdoe_inv_eq (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) :
    (o.Pdoe θ)⁻¹ = o.PdoeInv θ := Matrix.inv_eq_right_inv (o.Pdoe_mul_PdoeInv he_nonneg he_lt θ)

/-- Exact derivative of `𝔽₂₄(θ)` in Eq. (20e). -/
theorem hasDerivAt_F24 (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) :
    HasDerivAt o.F24
      (8 * (1 - o.e ^ 2) * Real.cos θ / (o.kappa θ) ^ 3 + 12 * o.q1 / (o.kappa θ) ^ 2) θ := by
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ; have hk := o.hasDerivAt_kappa θ
  have hk2 : HasDerivAt (fun x ↦ o.kappa x ^ 2)
      (2 * o.kappa θ * (-o.q1 * Real.sin θ + o.q2 * Real.cos θ)) θ :=
    (hk.fun_pow 2).congr_deriv (by ring)
  have hd1 := (((hasDerivAt_const θ o.q2).fun_add (Real.hasDerivAt_sin θ)).const_mul 4).fun_div
    hk2 (pow_ne_zero 2 hk_ne)
  have hd2 := ((Real.hasDerivAt_sin θ).const_mul 4).fun_div hk hk_ne
  refine (hd1.fun_add hd2).congr_deriv ?_
  have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have hs3 : Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) := by rw [pow_succ, hs2]; ring
  rw [← o.q1_sq_add_q2_sq]; field_simp [hk_ne]; rw [kappa_def]; ring_nf; rw [hs3, hs2]; ring

/-- Exact derivative of `𝔽₂₅(θ)` in Eq. (20g). -/
theorem hasDerivAt_F25 (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (hq1 : o.q1 ≠ 0) (θ : ℝ) :
    HasDerivAt o.F25
      (8 * (1 - o.e ^ 2) * Real.sin θ / (o.kappa θ) ^ 3 + 12 * o.q2 / (o.kappa θ) ^ 2) θ := by
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ; have hk := o.hasDerivAt_kappa θ
  have hk2 : HasDerivAt (fun x ↦ o.kappa x ^ 2)
      (2 * o.kappa θ * (-o.q1 * Real.sin θ + o.q2 * Real.cos θ)) θ :=
    (hk.fun_pow 2).congr_deriv (by ring)
  have hd1 := (((hasDerivAt_const θ (1 - o.q1 ^ 2)).fun_add
    ((Real.hasDerivAt_sin θ).const_mul o.q2)).const_mul 4).fun_div
      (hk2.const_mul o.q1) (mul_ne_zero hq1 (pow_ne_zero 2 hk_ne))
  have hd2 := ((Real.hasDerivAt_sin θ).const_mul (4 * o.q2)).fun_div
    (hk.const_mul o.q1) (mul_ne_zero hq1 hk_ne)
  refine (hd1.fun_add hd2).congr_deriv ?_
  have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have hs3 : Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) := by rw [pow_succ, hs2]; ring
  rw [← o.q1_sq_add_q2_sq]; field_simp [hq1, hk_ne]; rw [kappa_def]; ring_nf; rw [hs3, hs2]; ring

/-- Exact derivative of `𝔽₂₁(θ)` in Eq. (20b). -/
theorem hasDerivAt_F21 (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (hq1 : o.q1 ≠ 0)
    {θ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) :
    HasDerivAt o.F21 (3 / (o.kappa θ) ^ 2 - 3 / o.eta ^ 3) θ := by
  have heta_ne := o.eta_ne_zero (by linarith) he_lt; have heta_sq := o.eta_sq he_lt (by linarith)
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ
  have h1e_ne : o.q1 ^ 2 + o.q2 ^ 2 - 1 ≠ 0 := by
    rw [o.q1_sq_add_q2_sq]; linarith [o.one_sub_e_sq_pos (by linarith) he_lt]
  have hhalf : HasDerivAt (fun x ↦ x / 2) (1 / 2) θ :=
    ((hasDerivAt_id θ).div_const 2).congr_deriv (by ring)
  have htan : HasDerivAt (fun x ↦ Real.tan (x / 2)) ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2)) θ :=
    HasDerivAt.comp (h₂ := Real.tan) (h := fun x ↦ x / 2) θ (Real.hasDerivAt_tan hcos) hhalf
  have harg := (((hasDerivAt_const θ o.q2).fun_add (htan.const_mul (1 - o.q1))).div_const o.eta)
  have hterm1 := (harg.arctan.fun_sub hhalf).const_mul (6 / o.eta ^ 3)
  have hterm2 := (((hasDerivAt_const θ o.q2).fun_add
    ((Real.hasDerivAt_sin θ).const_mul (o.q1 ^ 2 + o.q2 ^ 2))).const_mul 3).fun_div
      ((o.hasDerivAt_kappa θ).const_mul (o.q1 * (o.q1 ^ 2 + o.q2 ^ 2 - 1)))
      (mul_ne_zero (mul_ne_zero hq1 h1e_ne) hk_ne)
  refine (hterm1.fun_add hterm2).congr_deriv ?_
  have hid1 : 1 + ((o.q2 + (1 - o.q1) * Real.tan (θ / 2)) / o.eta) ^ 2 =
      (1 - o.q1) * o.kappa θ / (o.eta ^ 2 * Real.cos (θ / 2) ^ 2) := by
    rw [Real.tan_eq_sin_div_cos, o.kappa_mul_one_sub_q1_eq he_lt (by linarith) θ]
    field_simp [heta_ne, hcos]
  have h1q1_ne : 1 - o.q1 ≠ 0 := (o.one_sub_q1_pos he_nonneg he_lt).ne'
  have hval1 : (6 / o.eta ^ 3) * (1 / (1 + ((o.q2 + (1 - o.q1) * Real.tan (θ / 2)) / o.eta) ^ 2) *
      ((0 + (1 - o.q1) * ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2))) / o.eta) - 1 / 2) =
      3 / (o.eta ^ 2 * o.kappa θ) - 3 / o.eta ^ 3 := by
    rw [hid1]; field_simp [heta_ne, hk_ne, hcos, h1q1_ne]; ring
  have hval2 : (3 * (0 + (o.q1 ^ 2 + o.q2 ^ 2) * Real.cos θ) *
        (o.q1 * (o.q1 ^ 2 + o.q2 ^ 2 - 1) * o.kappa θ) -
        3 * (o.q2 + (o.q1 ^ 2 + o.q2 ^ 2) * Real.sin θ) *
          (o.q1 * (o.q1 ^ 2 + o.q2 ^ 2 - 1) * (-o.q1 * Real.sin θ + o.q2 * Real.cos θ))) /
        (o.q1 * (o.q1 ^ 2 + o.q2 ^ 2 - 1) * o.kappa θ) ^ 2 =
      -3 / (o.eta ^ 2 * o.kappa θ) + 3 / o.kappa θ ^ 2 := by
    have h1e_eq : o.q1 ^ 2 + o.q2 ^ 2 - 1 = -(o.eta ^ 2) := by
      rw [o.q1_sq_add_q2_sq, heta_sq]; ring
    have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
    rw [h1e_eq]; field_simp [hq1, heta_ne, hk_ne]
    rw [kappa_def, heta_sq, ← o.q1_sq_add_q2_sq]; ring_nf; rw [hs2]; ring
  rw [hval1, hval2]; ring

private lemma hasDerivAt_P2j {o : KeplerChiefOrbit} (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    {F : ℝ → ℝ} (c : ℝ) {dF θ : ℝ} (hF : HasDerivAt F dF θ) :
    HasDerivAt (fun x ↦ o.kappa x ^ 2 / c * (F o.θ₀ - F x))
      ((2 * (o.q2 * Real.cos θ - o.q1 * Real.sin θ) / o.kappa θ) *
          (o.kappa θ ^ 2 / c * (F o.θ₀ - F θ)) - o.kappa θ ^ 2 / c * dF) θ := by
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ
  have hk2 : HasDerivAt (fun x ↦ o.kappa x ^ 2)
      (2 * o.kappa θ * (-o.q1 * Real.sin θ + o.q2 * Real.cos θ)) θ :=
    ((o.hasDerivAt_kappa θ).fun_pow 2).congr_deriv (by ring)
  have hdiff := (hasDerivAt_const θ (F o.θ₀)).fun_sub hF
  refine ((hk2.div_const c).fun_mul hdiff).congr_deriv ?_
  by_cases hc : c = 0
  · subst hc; simp
  · field_simp [hk_ne, hc]; ring

/-- Exact QNS Lyapunov–Floquet differential equation
`[P_{δoe}'(θ)] = [A_{δoe}(θ)][P_{δoe}(θ)] - [P_{δoe}(θ)][Λ_{δoe}]` (Eq. (4)). -/
theorem hasDerivAt_Pdoe (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (hq1 : o.q1 ≠ 0)
    {θ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) :
    HasDerivAt o.Pdoe (o.Adoe θ * o.Pdoe θ - o.Pdoe θ * o.LambdaDoe) θ := by
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ; have hk0_ne := o.kappa0_ne_zero he_nonneg he_lt
  have heta_ne := o.eta_ne_zero (by linarith) he_lt
  have h1e_ne : 1 - o.e ^ 2 ≠ 0 := (o.one_sub_e_sq_pos (by linarith) he_lt).ne'
  have he1_ne : o.e ^ 2 - 1 ≠ 0 := by linarith [o.one_sub_e_sq_pos (by linarith) he_lt]
  have hd21 := hasDerivAt_P2j he_nonneg he_lt (2 * o.a) (o.hasDerivAt_F21 he_nonneg he_lt hq1 hcos)
  have hd22 : HasDerivAt o.P22
      ((2 * (o.q2 * Real.cos θ - o.q1 * Real.sin θ) / o.kappa θ) * o.P22 θ) θ := by
    refine (((o.hasDerivAt_kappa θ).fun_pow 2).div_const (o.kappa0 ^ 2)).congr_deriv ?_
    rw [P22]; field_simp [hk_ne, hk0_ne]; ring
  have hd24 := hasDerivAt_P2j he_nonneg he_lt (4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1))
    (o.hasDerivAt_F24 he_nonneg he_lt θ)
  have hd25 := hasDerivAt_P2j he_nonneg he_lt (4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1))
    (o.hasDerivAt_F25 he_nonneg he_lt hq1 θ)
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    try exact (hasDerivAt_const θ _).congr_deriv (by
      simp [Pdoe_apply, Adoe_apply, LambdaDoe_apply, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_six])
  · refine hd21.congr_deriv ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_six, Pdoe_apply, Adoe_apply,
      LambdaDoe_apply, Fin.ext_iff, Fin.isValue, Fin.val_one, Fin.val_zero, Fin.val_two,
      show ((3 : Fin 6).1) = 3 from rfl, show ((4 : Fin 6).1) = 4 from rfl,
      show ((5 : Fin 6).1) = 5 from rfl, and_self, and_false, false_and, ↓reduceIte,
      Nat.reduceEqDiff, one_ne_zero, zero_ne_one, mul_zero, add_zero, zero_add, mul_one]
    rw [P21, o.R21_eq_kappa0 ha he_nonneg he_lt, P22]
    field_simp [ha.ne', heta_ne, hk_ne, hk0_ne]; ring
  · refine hd22.congr_deriv ?_
    simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_six, Pdoe_apply, Adoe_apply,
      LambdaDoe_apply]
  · refine hd24.congr_deriv ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_six, Pdoe_apply, Adoe_apply,
      LambdaDoe_apply, Fin.ext_iff, Fin.isValue, Fin.val_one, Fin.val_zero, Fin.val_two,
      show ((3 : Fin 6).1) = 3 from rfl, show ((4 : Fin 6).1) = 4 from rfl,
      show ((5 : Fin 6).1) = 5 from rfl, and_self, and_false, false_and, ↓reduceIte,
      Nat.reduceEqDiff, one_ne_zero, zero_ne_one, mul_zero, add_zero, zero_add, mul_one,
      sub_zero]
    rw [P24, o.q1_sq_add_q2_sq]
    field_simp [hk_ne, h1e_ne, he1_ne]; ring
  · refine hd25.congr_deriv ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_six, Pdoe_apply, Adoe_apply,
      LambdaDoe_apply, Fin.ext_iff, Fin.isValue, Fin.val_one, Fin.val_zero, Fin.val_two,
      show ((3 : Fin 6).1) = 3 from rfl, show ((4 : Fin 6).1) = 4 from rfl,
      show ((5 : Fin 6).1) = 5 from rfl, and_self, and_false, false_and, ↓reduceIte,
      Nat.reduceEqDiff, one_ne_zero, zero_ne_one, mul_zero, add_zero, zero_add, mul_one,
      sub_zero]
    rw [P25, o.q1_sq_add_q2_sq]
    field_simp [hk_ne, h1e_ne, he1_ne]; ring

end QNSLF

/-! ### Coordinate Transformations `[F(θ)]` and `[G_s(θ)]` -/

section Transformations

variable (o : KeplerChiefOrbit)

/-- Linear map `[F(θ)]` from Cartesian LVLH coordinates to spherical relative coordinates
(Eq. (21)). -/
noncomputable def Fmat (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦
  if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 1 ∧ j.1 = 1 then 1 / o.radius θ
  else if i.1 = 2 ∧ j.1 = 2 then 1 / o.radius θ else if i.1 = 3 ∧ j.1 = 3 then 1
  else if i.1 = 4 ∧ j.1 = 1 then -o.vr θ / (o.radius θ) ^ 2
  else if i.1 = 4 ∧ j.1 = 4 then 1 / o.radius θ
  else if i.1 = 5 ∧ j.1 = 2 then -o.vr θ / (o.radius θ) ^ 2
  else if i.1 = 5 ∧ j.1 = 5 then 1 / o.radius θ else 0

/-- Explicit inverse `[F(θ)]⁻¹` mapping spherical relative coordinates to Cartesian LVLH
coordinates. -/
noncomputable def FmatInv (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦
  if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 1 ∧ j.1 = 1 then o.radius θ
  else if i.1 = 2 ∧ j.1 = 2 then o.radius θ else if i.1 = 3 ∧ j.1 = 3 then 1
  else if i.1 = 4 ∧ j.1 = 1 then o.vr θ else if i.1 = 4 ∧ j.1 = 4 then o.radius θ
  else if i.1 = 5 ∧ j.1 = 2 then o.vr θ else if i.1 = 5 ∧ j.1 = 5 then o.radius θ else 0

@[simp, grind =] lemma Fmat_apply (θ : ℝ) (i j : Fin 6) : o.Fmat θ i j =
    if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 1 ∧ j.1 = 1 then 1 / o.radius θ
    else if i.1 = 2 ∧ j.1 = 2 then 1 / o.radius θ else if i.1 = 3 ∧ j.1 = 3 then 1
    else if i.1 = 4 ∧ j.1 = 1 then -o.vr θ / (o.radius θ) ^ 2
    else if i.1 = 4 ∧ j.1 = 4 then 1 / o.radius θ
    else if i.1 = 5 ∧ j.1 = 2 then -o.vr θ / (o.radius θ) ^ 2
    else if i.1 = 5 ∧ j.1 = 5 then 1 / o.radius θ else 0 := by rfl

@[simp, grind =] lemma FmatInv_apply (θ : ℝ) (i j : Fin 6) : o.FmatInv θ i j =
    if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 1 ∧ j.1 = 1 then o.radius θ
    else if i.1 = 2 ∧ j.1 = 2 then o.radius θ else if i.1 = 3 ∧ j.1 = 3 then 1
    else if i.1 = 4 ∧ j.1 = 1 then o.vr θ else if i.1 = 4 ∧ j.1 = 4 then o.radius θ
    else if i.1 = 5 ∧ j.1 = 2 then o.vr θ else if i.1 = 5 ∧ j.1 = 5 then o.radius θ else 0 := by
  rfl

/-- Right inverse identity `[F(θ)] [F(θ)]⁻¹ = I₆`. -/
theorem Fmat_mul_FmatInv (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) :
    o.Fmat θ * o.FmatInv θ = 1 := by
  have hr_ne := o.radius_ne_zero ha he_nonneg he_lt θ
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, Fmat_apply, FmatInv_apply] <;>
    field_simp [hr_ne] <;> ring

/-- Left inverse identity `[F(θ)]⁻¹ [F(θ)] = I₆`. -/
theorem FmatInv_mul_Fmat (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) :
    o.FmatInv θ * o.Fmat θ = 1 := mul_eq_one_comm.mp (o.Fmat_mul_FmatInv ha he_nonneg he_lt θ)

/-- Invertibility of `[F(θ)]`. -/
theorem isUnit_Fmat (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) :
    IsUnit (o.Fmat θ) :=
  ⟨⟨o.Fmat θ, o.FmatInv θ, o.Fmat_mul_FmatInv ha he_nonneg he_lt θ,
    o.FmatInv_mul_Fmat ha he_nonneg he_lt θ⟩, rfl⟩

/-- Explicit inverse equality `(o.Fmat θ)⁻¹ = o.FmatInv θ`. -/
theorem Fmat_inv_eq (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) :
    (o.Fmat θ)⁻¹ = o.FmatInv θ := Matrix.inv_eq_right_inv (o.Fmat_mul_FmatInv ha he_nonneg he_lt θ)

/-- Linearized transformation `[G_s(θ)]` from QNS orbital-element differences to spherical relative
coordinates (Eq. (22)). -/
noncomputable def GsMat (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let r := o.radius θ; let dr := o.vr θ; let td := o.thetaDot θ
  let ct := Real.cos θ; let st := Real.sin θ; let si := Real.sin o.inc
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then r / o.a else if i.1 = 0 ∧ j.1 = 1 then (dr / o.vt θ) * r
    else if i.1 = 0 ∧ j.1 = 3 then -(r / o.p) * (2 * o.a * o.q1 + r * ct)
    else if i.1 = 0 ∧ j.1 = 4 then -(r / o.p) * (2 * o.a * o.q2 + r * st)
    else if i.1 = 1 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 5 then Real.cos o.inc
    else if i.1 = 2 ∧ j.1 = 2 then st else if i.1 = 2 ∧ j.1 = 5 then -ct * si
    else if i.1 = 3 ∧ j.1 = 0 then -dr / (2 * o.a)
    else if i.1 = 3 ∧ j.1 = 1 then (1 / r - 1 / o.p) * o.h
    else if i.1 = 3 ∧ j.1 = 3 then (1 / o.p) * (dr * o.a * o.q1 + o.h * st)
    else if i.1 = 3 ∧ j.1 = 4 then (1 / o.p) * (dr * o.a * o.q2 - o.h * ct)
    else if i.1 = 4 ∧ j.1 = 0 then -3 * td / (2 * o.a) else if i.1 = 4 ∧ j.1 = 1 then -2 * dr / r
    else if i.1 = 4 ∧ j.1 = 3 then (td / o.p) * (3 * o.a * o.q1 + 2 * r * ct)
    else if i.1 = 4 ∧ j.1 = 4 then (td / o.p) * (3 * o.a * o.q2 + 2 * r * st)
    else if i.1 = 5 ∧ j.1 = 2 then td * ct else if i.1 = 5 ∧ j.1 = 5 then td * st * si else 0

/-- Explicit closed-form inverse `[G_s(θ)]⁻¹` of `[G_s(θ)]`. -/
noncomputable def GsMatInv (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let r := o.radius θ; let dr := o.vr θ; let vt := o.vt θ; let td := o.thetaDot θ
  let ct := Real.cos θ; let st := Real.sin θ; let si := Real.sin o.inc
  let cotI := Real.cos o.inc / si
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 2 * (o.a ^ 2 / r ^ 2) * (1 + o.p / r)
    else if i.1 = 0 ∧ j.1 = 3 then 2 * o.a ^ 2 * dr / o.μ
    else if i.1 = 0 ∧ j.1 = 4 then 2 * o.h * o.a ^ 2 / o.μ
    else if i.1 = 1 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 2 then ct * cotI
    else if i.1 = 1 ∧ j.1 = 5 then -st * cotI / td
    else if i.1 = 2 ∧ j.1 = 2 then st else if i.1 = 2 ∧ j.1 = 5 then ct / td
    else if i.1 = 3 ∧ j.1 = 0 then (3 * o.p / r ^ 2) * ct + (2 * dr * vt / o.μ) * st
    else if i.1 = 3 ∧ j.1 = 1 then -o.q2 else if i.1 = 3 ∧ j.1 = 2 then -o.q2 * ct * cotI
    else if i.1 = 3 ∧ j.1 = 3 then (o.h / o.μ) * st
    else if i.1 = 3 ∧ j.1 = 4 then (2 * o.h * r / o.μ) * ct + (r ^ 2 * dr / o.μ) * st
    else if i.1 = 3 ∧ j.1 = 5 then o.q2 * st * cotI / td
    else if i.1 = 4 ∧ j.1 = 0 then (3 * o.p / r ^ 2) * st - (2 * dr * vt / o.μ) * ct
    else if i.1 = 4 ∧ j.1 = 1 then o.q1 else if i.1 = 4 ∧ j.1 = 2 then o.q1 * ct * cotI
    else if i.1 = 4 ∧ j.1 = 3 then -(o.h / o.μ) * ct
    else if i.1 = 4 ∧ j.1 = 4 then (2 * o.h * r / o.μ) * st - (r ^ 2 * dr / o.μ) * ct
    else if i.1 = 4 ∧ j.1 = 5 then -o.q1 * st * cotI / td
    else if i.1 = 5 ∧ j.1 = 2 then -ct / si else if i.1 = 5 ∧ j.1 = 5 then st / (td * si) else 0

@[simp, grind =] lemma GsMat_apply (θ : ℝ) (i j : Fin 6) : o.GsMat θ i j =
    let r := o.radius θ; let dr := o.vr θ; let td := o.thetaDot θ
    let ct := Real.cos θ; let st := Real.sin θ; let si := Real.sin o.inc
    if i.1 = 0 ∧ j.1 = 0 then r / o.a else if i.1 = 0 ∧ j.1 = 1 then (dr / o.vt θ) * r
    else if i.1 = 0 ∧ j.1 = 3 then -(r / o.p) * (2 * o.a * o.q1 + r * ct)
    else if i.1 = 0 ∧ j.1 = 4 then -(r / o.p) * (2 * o.a * o.q2 + r * st)
    else if i.1 = 1 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 5 then Real.cos o.inc
    else if i.1 = 2 ∧ j.1 = 2 then st else if i.1 = 2 ∧ j.1 = 5 then -ct * si
    else if i.1 = 3 ∧ j.1 = 0 then -dr / (2 * o.a)
    else if i.1 = 3 ∧ j.1 = 1 then (1 / r - 1 / o.p) * o.h
    else if i.1 = 3 ∧ j.1 = 3 then (1 / o.p) * (dr * o.a * o.q1 + o.h * st)
    else if i.1 = 3 ∧ j.1 = 4 then (1 / o.p) * (dr * o.a * o.q2 - o.h * ct)
    else if i.1 = 4 ∧ j.1 = 0 then -3 * td / (2 * o.a) else if i.1 = 4 ∧ j.1 = 1 then -2 * dr / r
    else if i.1 = 4 ∧ j.1 = 3 then (td / o.p) * (3 * o.a * o.q1 + 2 * r * ct)
    else if i.1 = 4 ∧ j.1 = 4 then (td / o.p) * (3 * o.a * o.q2 + 2 * r * st)
    else if i.1 = 5 ∧ j.1 = 2 then td * ct
    else if i.1 = 5 ∧ j.1 = 5 then td * st * si else 0 := by rfl

@[simp, grind =] lemma GsMatInv_apply (θ : ℝ) (i j : Fin 6) : o.GsMatInv θ i j =
    let r := o.radius θ; let dr := o.vr θ; let vt := o.vt θ; let td := o.thetaDot θ
    let ct := Real.cos θ; let st := Real.sin θ; let si := Real.sin o.inc
    let cotI := Real.cos o.inc / si
    if i.1 = 0 ∧ j.1 = 0 then 2 * (o.a ^ 2 / r ^ 2) * (1 + o.p / r)
    else if i.1 = 0 ∧ j.1 = 3 then 2 * o.a ^ 2 * dr / o.μ
    else if i.1 = 0 ∧ j.1 = 4 then 2 * o.h * o.a ^ 2 / o.μ
    else if i.1 = 1 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 2 then ct * cotI
    else if i.1 = 1 ∧ j.1 = 5 then -st * cotI / td
    else if i.1 = 2 ∧ j.1 = 2 then st else if i.1 = 2 ∧ j.1 = 5 then ct / td
    else if i.1 = 3 ∧ j.1 = 0 then (3 * o.p / r ^ 2) * ct + (2 * dr * vt / o.μ) * st
    else if i.1 = 3 ∧ j.1 = 1 then -o.q2 else if i.1 = 3 ∧ j.1 = 2 then -o.q2 * ct * cotI
    else if i.1 = 3 ∧ j.1 = 3 then (o.h / o.μ) * st
    else if i.1 = 3 ∧ j.1 = 4 then (2 * o.h * r / o.μ) * ct + (r ^ 2 * dr / o.μ) * st
    else if i.1 = 3 ∧ j.1 = 5 then o.q2 * st * cotI / td
    else if i.1 = 4 ∧ j.1 = 0 then (3 * o.p / r ^ 2) * st - (2 * dr * vt / o.μ) * ct
    else if i.1 = 4 ∧ j.1 = 1 then o.q1 else if i.1 = 4 ∧ j.1 = 2 then o.q1 * ct * cotI
    else if i.1 = 4 ∧ j.1 = 3 then -(o.h / o.μ) * ct
    else if i.1 = 4 ∧ j.1 = 4 then (2 * o.h * r / o.μ) * st - (r ^ 2 * dr / o.μ) * ct
    else if i.1 = 4 ∧ j.1 = 5 then -o.q1 * st * cotI / td
    else if i.1 = 5 ∧ j.1 = 2 then -ct / si
    else if i.1 = 5 ∧ j.1 = 5 then st / (td * si) else 0 := by rfl

/-- Exact phase-shift image `[G_s(θ)] *ᵥ ![0, 1, 0, -q₂, q₁, 0] = ![0, 1, 0, 0, 0, 0]`. -/
theorem GsMat_mulVec_phase (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (θ : ℝ) :
    o.GsMat θ *ᵥ ![0, 1, 0, -o.q2, o.q1, 0] = ![0, 1, 0, 0, 0, 0] := by
  have hp_ne := o.p_ne_zero ha (by linarith) he_lt
  have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, GsMat_apply]
  all_goals
    simp only [vt_def, thetaDot_def, vr_def, radius_def]
    field_simp [hp_ne, hh_ne, hk_ne]; rw [kappa_def]; ring

private lemma GsMat_mul_GsMatInv_inPlane (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (θ : ℝ) {i j : Fin 6} (hi : i = 0 ∨ i = 3 ∨ i = 4)
    (hj : j = 0 ∨ j = 3 ∨ j = 4) : (o.GsMat θ * o.GsMatInv θ) i j = if i = j then 1 else 0 := by
  have hp_ne := o.p_ne_zero ha (by linarith) he_lt
  have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ
  have hh_sq := o.h_sq hμ ha (by linarith) he_lt
  have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have hs3 : Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) := by rw [pow_succ, hs2]; ring
  have hs4 : Real.sin θ ^ 4 = (1 - Real.cos θ ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]
  have hs5 : Real.sin θ ^ 5 = Real.sin θ * (1 - Real.cos θ ^ 2) ^ 2 := by rw [pow_succ, hs4]; ring
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, GsMat_apply, GsMatInv_apply] <;>
    simp only [vt_def, thetaDot_def, vr_def, radius_def] <;>
    field_simp [hμ.ne', ha.ne', hp_ne, hh_ne, hk_ne] <;>
    simp only [hh_sq, p_def, kappa_def, ← o.q1_sq_add_q2_sq] <;>
    ring_nf <;> simp only [hs5, hs4, hs3, hs2] <;> ring

/-- Right inverse identity `[G_s(θ)] [G_s(θ)]⁻¹ = I₆`. -/
theorem GsMat_mul_GsMatInv (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hinc : Real.sin o.inc ≠ 0) (θ : ℝ) : o.GsMat θ * o.GsMatInv θ = 1 := by
  have htd_ne := o.thetaDot_ne_zero hμ ha he_nonneg he_lt θ
  have hph := o.GsMat_mulVec_phase hμ ha he_nonneg he_lt θ
  have hph_i : ∀ i : Fin 6, o.GsMat θ i 1 - o.q2 * o.GsMat θ i 3 + o.q1 * o.GsMat θ i 4 =
      if i.1 = 1 then 1 else 0 := fun i ↦ by
    have h := congr_fun hph i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h ⊢ <;> linarith
  have hcs := Real.cos_sq_add_sin_sq θ
  ext i j
  by_cases hi : i = 0 ∨ i = 3 ∨ i = 4
  · by_cases hj : j = 0 ∨ j = 3 ∨ j = 4
    · simpa [Matrix.one_apply] using o.GsMat_mul_GsMatInv_inPlane hμ ha he_nonneg he_lt θ hi hj
    · have hj' : j = 1 ∨ j = 2 ∨ j = 5 := by fin_cases j <;> simp_all
      have h0 : o.GsMat θ i 1 - o.q2 * o.GsMat θ i 3 + o.q1 * o.GsMat θ i 4 = 0 := by
        have := hph_i i; rcases hi with rfl | rfl | rfl <;> simpa using this
      rcases hi with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_six, GsMat_apply, GsMatInv_apply] at h0 ⊢ <;>
        field_simp [hinc, htd_ne] <;>
        first | linear_combination h0 | linear_combination (Real.cos θ * Real.cos o.inc) * h0
              | linear_combination (-Real.sin θ * Real.cos o.inc) * h0
  · fin_cases i <;> try (simp at hi; done)
    all_goals
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six, GsMat_apply, GsMatInv_apply] <;>
        field_simp [hinc, htd_ne] <;> nlinarith [hcs]

/-- Left inverse identity `[G_s(θ)]⁻¹ [G_s(θ)] = I₆`. -/
theorem GsMatInv_mul_GsMat (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hinc : Real.sin o.inc ≠ 0) (θ : ℝ) : o.GsMatInv θ * o.GsMat θ = 1 :=
  mul_eq_one_comm.mp (o.GsMat_mul_GsMatInv hμ ha he_nonneg he_lt hinc θ)

/-- Invertibility of `[G_s(θ)]`. -/
theorem isUnit_GsMat (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hinc : Real.sin o.inc ≠ 0) (θ : ℝ) : IsUnit (o.GsMat θ) :=
  ⟨⟨o.GsMat θ, o.GsMatInv θ, o.GsMat_mul_GsMatInv hμ ha he_nonneg he_lt hinc θ,
    o.GsMatInv_mul_GsMat hμ ha he_nonneg he_lt hinc θ⟩, rfl⟩

/-- Explicit inverse equality `(o.GsMat θ)⁻¹ = o.GsMatInv θ`. -/
theorem GsMat_inv_eq (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hinc : Real.sin o.inc ≠ 0) (θ : ℝ) : (o.GsMat θ)⁻¹ = o.GsMatInv θ :=
  Matrix.inv_eq_right_inv (o.GsMat_mul_GsMatInv hμ ha he_nonneg he_lt hinc θ)

/-- Mapped spherical-coordinate LF matrix `[P_{x_s}(θ)] = [G_s(θ)] [P_{δoe}(θ)] [G_s(θ₀)]⁻¹`
(Eq. (18)). -/
noncomputable def Pxs (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  o.GsMat θ * o.Pdoe θ * (o.GsMat o.θ₀)⁻¹

/-- Mapped spherical-coordinate LTI matrix `[Λ_{x_s}] = [G_s(θ₀)] [Λ_{δoe}] [G_s(θ₀)]⁻¹`
(Eq. (11)). -/
noncomputable def LambdaXs : Matrix (Fin 6) (Fin 6) ℝ :=
  o.GsMat o.θ₀ * o.LambdaDoe * (o.GsMat o.θ₀)⁻¹

/-- Unfolded formula for `Pxs`. -/
theorem Pxs_def (θ : ℝ) : o.Pxs θ = o.GsMat θ * o.Pdoe θ * (o.GsMat o.θ₀)⁻¹ := by rfl
/-- Unfolded formula for `LambdaXs`. -/
theorem LambdaXs_def : o.LambdaXs = o.GsMat o.θ₀ * o.LambdaDoe * (o.GsMat o.θ₀)⁻¹ := by rfl

/-- Initial-epoch identity `[P_{x_s}(θ₀)] = I₆`. -/
theorem Pxs_self (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hinc : Real.sin o.inc ≠ 0) : o.Pxs o.θ₀ = 1 := by
  rw [Pxs, o.Pdoe_self he_nonneg he_lt, Matrix.mul_one, o.GsMat_inv_eq hμ ha he_nonneg he_lt hinc,
    o.GsMat_mul_GsMatInv hμ ha he_nonneg he_lt hinc]

/-- Invertibility of `[P_{x_s}(θ)]`. -/
theorem isUnit_Pxs (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hinc : Real.sin o.inc ≠ 0) (θ : ℝ) : IsUnit (o.Pxs θ) := by
  rw [Pxs, o.GsMat_inv_eq hμ ha he_nonneg he_lt hinc]
  exact ((o.isUnit_GsMat hμ ha he_nonneg he_lt hinc θ).mul (o.isUnit_Pdoe he_nonneg he_lt θ)).mul
    ⟨⟨o.GsMatInv o.θ₀, o.GsMat o.θ₀, o.GsMatInv_mul_GsMat hμ ha he_nonneg he_lt hinc o.θ₀,
      o.GsMat_mul_GsMatInv hμ ha he_nonneg he_lt hinc o.θ₀⟩, rfl⟩

end Transformations

end KeplerChiefOrbit

end Papers.arxiv_2112_02678
