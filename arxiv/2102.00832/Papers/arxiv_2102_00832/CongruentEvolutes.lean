module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hermann Karcher, Ekkehard-H. Tjaden,
   "ccc-Autoevolutes", arXiv:2102.00832 (v2), https://arxiv.org/abs/2102.00832. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_00832.DihedralClosure
public import Papers.arxiv_2102_00832.ShootingExistence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Higher-Dimensional Fourier Families, Odd-$k$ Congruent Evolutes, and Canal-Surface Witness

This module completes the remaining geometric and parametric results from Hermann Karcher and
Ekkehard-H. Tjaden, *ccc-Autoevolutes*, `arXiv:2102.00832v2`, under standard Lean axioms:

1. **Higher-dimensional odd-harmonic Fourier deformation families**: `oddFourierSeries`,
   `oddAlgVelocity`, and `oddExpVelocity` formalize adding arbitrary finite odd-harmonic sine
   terms $h(t) = \sum_{j=0}^{m-1} c_j \sin((2j + 1) t)$ and prove that both algebraic and
   exponential velocity families satisfy `IsAutoevoluteVelocity`, extending `fourierProfile`.
2. **Odd-$k$ dihedral closure and closed curves with congruent evolutes**:
   `congruent_evolute_modifiedFrenetCurve_of_oddQuarterSymmetry` proves that for any `Odd k` with
   `0 < k < n`, coplanarity of $L_0$ and $M_\pi$ at quarter-angle $k \pi / (2n)$ closes the
   curve periodically with period $2 n \pi$, makes $g^n$ a $180^\circ$ rotation around the central
   axis, and exhibits a proper rigid-motion congruence carrying `c` onto `curveEvolute c`.
   `exists_congruent_evolute_odd_quarter` and `exists_congruent_evolute_two_one` establish
   unconditional existence for every `Odd k`, `0 < k < n` (in particular `(2, 1)`).
3. **Intended-domain canal-surface geodesic instantiations**:
   `covariantAccel_canalSurface_unitSpeedHelix_zero` and
   `exists_trefoil_autoevolute_canalSurface_geodesic` verify joint non-vacuity of the canal
   surface and intrinsic geodesic theorems on `unitSpeedHelix` and a `(3, 2)` trefoil
   `IsCccAutoevolute`.

## Main declarations

- `Papers.«arxiv-2102.00832».oddFourierSeries`,
  `Papers.«arxiv-2102.00832».oddAlgVelocity`, `Papers.«arxiv-2102.00832».oddExpVelocity`,
  `Papers.«arxiv-2102.00832».isAutoevoluteVelocity_oddAlgVelocity`,
  `Papers.«arxiv-2102.00832».isAutoevoluteVelocity_oddExpVelocity`,
  `Papers.«arxiv-2102.00832».oddFourierSeries_two_eq_fourierProfile`: higher-dimensional
  odd-harmonic Fourier deformation families.
- `Papers.«arxiv-2102.00832».congruent_evolute_modifiedFrenetCurve_of_oddQuarterSymmetry`,
  `Papers.«arxiv-2102.00832».exists_congruent_evolute_odd_quarter`,
  `Papers.«arxiv-2102.00832».exists_congruent_evolute_two_one`: odd-$k$ congruent-evolute
  companion and unconditional existence.
- `Papers.«arxiv-2102.00832».covariantAccel_canalSurface_unitSpeedHelix_zero`,
  `Papers.«arxiv-2102.00832».exists_trefoil_autoevolute_canalSurface_geodesic`: concrete canal
  surface geodesic witnesses.

## Source correspondence

- `autoevolute3.tex`, lines 218–220: `oddFourierSeries`, `oddAlgVelocity`, `oddExpVelocity`,
  `isAutoevoluteVelocity_oddAlgVelocity`, `isAutoevoluteVelocity_oddExpVelocity`.
- `autoevolute3.tex`, line 67 (`\label{fig:ae0}`, left):
  `congruent_evolute_modifiedFrenetCurve_of_oddQuarterSymmetry`,
  `exists_congruent_evolute_odd_quarter`, `exists_congruent_evolute_two_one`.
- `autoevolute3.tex`, lines 67–68, 123–133, 222–223:
  `covariantAccel_canalSurface_unitSpeedHelix_zero`,
  `exists_trefoil_autoevolute_canalSurface_geodesic`.

## Formalization notes

None.
-/

public section

open Filter Function InnerProductGeometry ParametricSurface Set WithLp
open scoped ContDiff EuclideanSpace RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2102_00832

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Higher-Dimensional Odd-Harmonic Fourier Deformation Families -/

/-- Finite odd-harmonic sine series $h(t) = \sum_{j=0}^{m-1} c_j \sin((2 j + 1) t)$, generalizing
`fourierProfile` to higher-dimensional deformation families. -/
def oddFourierSeries {m : ℕ} (coeff : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin m, coeff j * Real.sin (((2 * (j : ℕ) + 1 : ℕ) : ℝ) * t)

/-- Definitional unfolding of `oddFourierSeries`. -/
lemma oddFourierSeries_def {m : ℕ} (coeff : Fin m → ℝ) (t : ℝ) :
    oddFourierSeries coeff t =
      ∑ j : Fin m, coeff j * Real.sin (((2 * (j : ℕ) + 1 : ℕ) : ℝ) * t) := by
  rfl

/-- Specialization of `oddFourierSeries` at $m = 2$ with coefficients `![a, a * b₃]` equals
`fourierProfile a b₃`. -/
theorem oddFourierSeries_two_eq_fourierProfile (a b₃ t : ℝ) :
    oddFourierSeries ![a, a * b₃] t = fourierProfile a b₃ t := by
  rw [oddFourierSeries_def, Fin.sum_univ_two, fourierProfile_def]
  simp [mul_add, mul_assoc]

/-- Smoothness of `oddFourierSeries coeff` on $\mathbb{R}$. -/
theorem contDiff_oddFourierSeries {m : ℕ} (coeff : Fin m → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (oddFourierSeries coeff) := by
  rw [funext (oddFourierSeries_def coeff)]
  exact ContDiff.sum fun j _ ↦
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- Odd-harmonic half-period antisymmetry $h(t + \pi) = -h(t)$. -/
@[simp, grind =]
theorem oddFourierSeries_add_pi {m : ℕ} (coeff : Fin m → ℝ) (t : ℝ) :
    oddFourierSeries coeff (t + Real.pi) = -oddFourierSeries coeff t := by
  rw [oddFourierSeries_def, oddFourierSeries_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : ((2 * (j : ℕ) + 1 : ℕ) : ℝ) * (t + Real.pi) =
      ((2 * (j : ℕ) + 1 : ℕ) : ℝ) * t + ((2 * (j : ℕ) : ℕ) : ℝ) * Real.pi + Real.pi := by
    push_cast; ring
  have h2j : Real.sin (((2 * (j : ℕ) + 1 : ℕ) : ℝ) * t + (j : ℕ) * (2 * Real.pi)) =
      Real.sin (((2 * (j : ℕ) + 1 : ℕ) : ℝ) * t) := by
    simp
  have hrew : ((2 * (j : ℕ) + 1 : ℕ) : ℝ) * (t + Real.pi) =
      (((2 * (j : ℕ) + 1 : ℕ) : ℝ) * t + (j : ℕ) * (2 * Real.pi)) + Real.pi := by
    push_cast; ring
  rw [hrew, Real.sin_add_pi, h2j]
  ring

/-- $2\pi$-periodicity of `oddFourierSeries coeff`. -/
theorem periodic_oddFourierSeries {m : ℕ} (coeff : Fin m → ℝ) :
    Function.Periodic (oddFourierSeries coeff) (2 * Real.pi) := fun t ↦ by
  have h : t + 2 * Real.pi = (t + Real.pi) + Real.pi := by ring
  rw [h, oddFourierSeries_add_pi, oddFourierSeries_add_pi, neg_neg]

/-- Evenness of `oddFourierSeries coeff` around $t^* = \pi / 2$. -/
theorem oddFourierSeries_even_pi_div_two {m : ℕ} (coeff : Fin m → ℝ) (u : ℝ) :
    oddFourierSeries coeff (Real.pi / 2 - u) = oddFourierSeries coeff (Real.pi / 2 + u) := by
  rw [oddFourierSeries_def, oddFourierSeries_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  let k : ℕ := 2 * (j : ℕ) + 1
  have hcos : Real.sin ((k : ℝ) * (Real.pi / 2 - u)) =
      Real.sin ((k : ℝ) * (Real.pi / 2 + u)) := by
    have hk_add : (k : ℝ) * (Real.pi / 2 + u) =
        (k : ℝ) * Real.pi - (k : ℝ) * (Real.pi / 2 - u) := by ring
    rw [hk_add]
    have hsin_odd : Real.sin ((k : ℝ) * Real.pi - (k : ℝ) * (Real.pi / 2 - u)) =
        Real.sin ((k : ℝ) * (Real.pi / 2 - u)) := by
      have harg : (k : ℝ) * Real.pi - (k : ℝ) * (Real.pi / 2 - u) =
          (Real.pi - (k : ℝ) * (Real.pi / 2 - u)) + (j : ℕ) * (2 * Real.pi) := by
        dsimp [k]; push_cast; ring
      rw [harg]
      have hp := (Real.sin_periodic.nat_mul (j : ℕ)) (Real.pi - (k : ℝ) * (Real.pi / 2 - u))
      rw [hp, Real.sin_pi_sub]
    exact hsin_odd.symm
  exact hcos

/-- Algebraic autoevolute velocity family $v(t) = \sqrt{1 + h(t)^2} - h(t)$ for an arbitrary
finite odd-harmonic Fourier series $h = \mathrm{oddFourierSeries}\,\mathrm{coeff}$. -/
def oddAlgVelocity {m : ℕ} (coeff : Fin m → ℝ) (t : ℝ) : ℝ :=
  √(1 + oddFourierSeries coeff t ^ 2) - oddFourierSeries coeff t

/-- Definitional unfolding of `oddAlgVelocity`. -/
lemma oddAlgVelocity_def {m : ℕ} (coeff : Fin m → ℝ) (t : ℝ) :
    oddAlgVelocity coeff t =
      √(1 + oddFourierSeries coeff t ^ 2) - oddFourierSeries coeff t := by
  rfl

/-- Exponential autoevolute velocity family $v(t) = \exp(h(t))$ for an arbitrary finite
odd-harmonic Fourier series $h = \mathrm{oddFourierSeries}\,\mathrm{coeff}$. -/
def oddExpVelocity {m : ℕ} (coeff : Fin m → ℝ) (t : ℝ) : ℝ :=
  Real.exp (oddFourierSeries coeff t)

/-- Definitional unfolding of `oddExpVelocity`. -/
lemma oddExpVelocity_def {m : ℕ} (coeff : Fin m → ℝ) (t : ℝ) :
    oddExpVelocity coeff t = Real.exp (oddFourierSeries coeff t) := by
  rfl

private lemma sqrt_one_add_sq_sub_mul_add_ce (x : ℝ) :
    (√(1 + x ^ 2) - x) * (√(1 + x ^ 2) + x) = 1 := by
  have hsq : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := Real.mul_self_sqrt (by positivity)
  linear_combination hsq

private lemma sqrt_one_add_sq_sub_pos_ce (x : ℝ) : 0 < √(1 + x ^ 2) - x := by
  have hsum : 0 < √(1 + x ^ 2) + x := by
    by_cases hx : 0 ≤ x
    · linarith [Real.sqrt_pos.mpr (show 0 < 1 + x ^ 2 by positivity)]
    · push Not at hx
      have hsq : -x < √(1 + x ^ 2) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ -x)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      linarith
  nlinarith [sqrt_one_add_sq_sub_mul_add_ce x]

/-- For every dimension $m$ and coefficient vector `coeff : Fin m → ℝ`, `oddAlgVelocity coeff`
is an `IsAutoevoluteVelocity`. -/
theorem isAutoevoluteVelocity_oddAlgVelocity {m : ℕ} (coeff : Fin m → ℝ) :
    IsAutoevoluteVelocity (oddAlgVelocity coeff) := by
  refine ⟨?_, fun t ↦ sqrt_one_add_sq_sub_pos_ce _,
    fun t ↦ by simp only [oddAlgVelocity_def, periodic_oddFourierSeries coeff t],
    fun t ↦ ?_,
    fun u ↦ by simp only [oddAlgVelocity_def, oddFourierSeries_even_pi_div_two coeff u]⟩
  · rw [funext (oddAlgVelocity_def coeff)]
    exact ((contDiff_const.add ((contDiff_oddFourierSeries coeff).pow 2)).sqrt
      fun t ↦ by positivity).sub (contDiff_oddFourierSeries coeff)
  · rw [oddAlgVelocity_def, oddAlgVelocity_def, oddFourierSeries_add_pi, neg_sq, sub_neg_eq_add]
    exact eq_inv_of_mul_eq_one_right (sqrt_one_add_sq_sub_mul_add_ce _)

/-- For every dimension $m$ and coefficient vector `coeff : Fin m → ℝ`, `oddExpVelocity coeff`
is an `IsAutoevoluteVelocity`. -/
theorem isAutoevoluteVelocity_oddExpVelocity {m : ℕ} (coeff : Fin m → ℝ) :
    IsAutoevoluteVelocity (oddExpVelocity coeff) := by
  refine ⟨?_, fun _ ↦ Real.exp_pos _,
    fun t ↦ by simp only [oddExpVelocity_def, periodic_oddFourierSeries coeff t],
    fun t ↦ by rw [oddExpVelocity_def, oddExpVelocity_def, oddFourierSeries_add_pi, Real.exp_neg],
    fun u ↦ by simp only [oddExpVelocity_def, oddFourierSeries_even_pi_div_two coeff u]⟩
  rw [funext (oddExpVelocity_def coeff)]
  exact Real.contDiff_exp.comp (contDiff_oddFourierSeries coeff)

/-! ### Odd-$k$ Dihedral Closure and Closed Curves with Congruent Evolutes -/

private lemma orthonormal_pair_frame_ce {u v : ℝ³} (hu : ‖u‖ = 1) (hcr : cross3 u v ≠ 0) :
    let v₂ := ‖v - ⟪u, v⟫ • u‖⁻¹ • (v - ⟪u, v⟫ • u)
    v - ⟪u, v⟫ • u ≠ 0 ∧ ‖v₂‖ = 1 ∧ ⟪u, v₂⟫ = 0 ∧ IsRightHandedFrame3 u v₂ (cross3 u v₂) ∧
      cross3 u v₂ = ‖v - ⟪u, v⟫ • u‖⁻¹ • cross3 u v ∧
      v = ⟪u, v⟫ • u + ‖v - ⟪u, v⟫ • u‖ • v₂ := by
  intro v₂
  have hv2_ne : v - ⟪u, v⟫ • u ≠ 0 := by
    intro hz
    apply hcr
    rw [sub_eq_zero.mp hz, cross3_smul_right, cross3_self, smul_zero]
  have hv2_norm : ‖v₂‖ = 1 := by
    dsimp [v₂]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv2_ne)
  have huv2 : ⟪u, v₂⟫ = 0 := by
    dsimp [v₂]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu, one_pow, mul_one, sub_self, mul_zero]
  have hfr : IsRightHandedFrame3 u v₂ (cross3 u v₂) :=
    (isRightHandedFrame3_iff _ _ _).mpr ⟨hu, hv2_norm, huv2, rfl⟩
  have hcr_e : cross3 u v₂ = ‖v - ⟪u, v⟫ • u‖⁻¹ • cross3 u v := by
    dsimp [v₂]
    rw [cross3_smul_right, cross3_sub_right, cross3_smul_right, cross3_self, smul_zero, sub_zero]
  have hv_exp : v = ⟪u, v⟫ • u + ‖v - ⟪u, v⟫ • u‖ • v₂ := by
    have h1 : v - ⟪u, v⟫ • u = ‖v - ⟪u, v⟫ • u‖ • v₂ := by
      dsimp [v₂]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv2_ne), one_smul]
    rw [← h1]
    abel
  exact ⟨hv2_ne, hv2_norm, huv2, hfr, hcr_e, hv_exp⟩

private lemma exists_line_intersection_of_coplanar_ce {m₀ m₁ u v : ℝ³} (hu : ‖u‖ = 1)
    (hcopl : tripleProduct3 (m₁ - m₀) u v = 0) (hcr : cross3 u v ≠ 0) :
    ∃ s₀ s₁ : ℝ, m₀ + s₀ • u = m₁ + s₁ • v := by
  let v₂ := ‖v - ⟪u, v⟫ • u‖⁻¹ • (v - ⟪u, v⟫ • u)
  obtain ⟨hv2_ne, _, _, hfr, hcr_e, hv_exp⟩ := orthonormal_pair_frame_ce hu hcr
  change v - ⟪u, v⟫ • u ≠ 0 at hv2_ne
  change cross3 u v₂ = ‖v - ⟪u, v⟫ • u‖⁻¹ • cross3 u v at hcr_e
  change v = ⟪u, v⟫ • u + ‖v - ⟪u, v⟫ • u‖ • v₂ at hv_exp
  have hdiff_orth : ⟪cross3 u v₂, m₁ - m₀⟫ = 0 := by
    have hcomm : ⟪cross3 u v, m₁ - m₀⟫ = ⟪m₁ - m₀, cross3 u v⟫ := real_inner_comm _ _
    rw [hcr_e, real_inner_smul_left, hcomm, ← tripleProduct3_def, hcopl, mul_zero]
  have hdiff_exp : m₁ - m₀ = ⟪u, m₁ - m₀⟫ • u + ⟪v₂, m₁ - m₀⟫ • v₂ := by
    have h := hfr.eq_inner_smul_add (m₁ - m₀)
    change m₁ - m₀ = ⟪u, m₁ - m₀⟫ • u + ⟪v₂, m₁ - m₀⟫ • v₂ +
      ⟪cross3 u v₂, m₁ - m₀⟫ • cross3 u v₂ at h
    rw [hdiff_orth, zero_smul, add_zero] at h
    exact h
  let s₁ := -⟪v₂, m₁ - m₀⟫ / ‖v - ⟪u, v⟫ • u‖
  let s₀ := ⟪u, m₁ - m₀⟫ + s₁ * ⟪u, v⟫
  refine ⟨s₀, s₁, ?_⟩
  have hm1_eq : m₁ = m₀ + (⟪u, m₁ - m₀⟫ • u + ⟪v₂, m₁ - m₀⟫ • v₂) := by
    rw [← hdiff_exp]; abel
  have hcancel : ⟪v₂, m₁ - m₀⟫ + s₁ * ‖v - ⟪u, v⟫ • u‖ = 0 := by
    dsimp [s₁]
    have hn : ‖v - ⟪u, v⟫ • u‖ ≠ 0 := norm_ne_zero_iff.mpr hv2_ne
    field_simp [hn]
    ring
  have hs1v : s₁ • v = (s₁ * ⟪u, v⟫) • u + (s₁ * ‖v - ⟪u, v⟫ • u‖) • v₂ := by
    nth_rw 1 [hv_exp]
    rw [smul_add, smul_smul, smul_smul]
  have hrhs : m₁ + s₁ • v = m₀ + s₀ • u + (⟪v₂, m₁ - m₀⟫ + s₁ * ‖v - ⟪u, v⟫ • u‖) • v₂ := by
    nth_rw 1 [hm1_eq]
    rw [hs1v]
    dsimp [s₀]
    rw [add_smul, add_smul]
    abel
  rw [hrhs, hcancel, zero_smul, add_zero]

private lemma eq_of_on_frame_ce {b₁ b₂ b₃ : ℝ³} (hfr : IsRightHandedFrame3 b₁ b₂ b₃)
    {f g : ℝ³ → ℝ³}
    (hf_lin : ∀ a b : ℝ, ∀ u v : ℝ³, f (a • u + b • v) = a • f u + b • f v)
    (hg_lin : ∀ a b : ℝ, ∀ u v : ℝ³, g (a • u + b • v) = a • g u + b • g v)
    (h1 : f b₁ = g b₁) (h2 : f b₂ = g b₂) (h3 : f b₃ = g b₃) (z : ℝ³) : f z = g z := by
  have hf_add3 : ∀ a₁ a₂ a₃ : ℝ, f (a₁ • b₁ + a₂ • b₂ + a₃ • b₃) =
      a₁ • f b₁ + a₂ • f b₂ + a₃ • f b₃ := fun a₁ a₂ a₃ ↦ by
    have ha := hf_lin 1 a₃ (a₁ • b₁ + a₂ • b₂) b₃
    rw [one_smul, one_smul] at ha
    rw [ha, hf_lin a₁ a₂ b₁ b₂]
  have hg_add3 : ∀ a₁ a₂ a₃ : ℝ, g (a₁ • b₁ + a₂ • b₂ + a₃ • b₃) =
      a₁ • g b₁ + a₂ • g b₂ + a₃ • g b₃ := fun a₁ a₂ a₃ ↦ by
    have ha := hg_lin 1 a₃ (a₁ • b₁ + a₂ • b₂) b₃
    rw [one_smul, one_smul] at ha
    rw [ha, hg_lin a₁ a₂ b₁ b₂]
  nth_rw 1 [hfr.eq_inner_smul_add z]
  rw [hf_add3, h1, h2, h3, ← hg_add3, ← hfr.eq_inner_smul_add z]

private lemma linearIsometryEquiv_iterate_apply_lin_ce (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (m : ℕ) (a b : ℝ)
    (u v : ℝ³) :
    (ρ : ℝ³ → ℝ³)^[m] (a • u + b • v) = a • (ρ : ℝ³ → ℝ³)^[m] u + b • (ρ : ℝ³ → ℝ³)^[m] v := by
  induction m generalizing a b u v with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_add, map_smul, map_smul]

/-- **Odd-$k$ congruent-evolute companion** (`autoevolute3.tex` line 67, Fig. 1 left):
if $L_0$ at $\pi / 2$ and the quarter-symmetry axis $M_\pi$ at $\pi$ are coplanar and intersect at
angle $k \pi / (2 n)$ with `Odd k`, `0 < k`, `k < n` (including `(n, k) = (2, 1)`), then
`c := modifiedFrenetCurve κ v t₀ c₀ X₀` is a $C^\infty$ regular closed curve of period $2 n \pi$
and constant positive curvature $\kappa$, and `g := halfPeriodMap` is a proper Euclidean rigid
motion of order dividing $2 n$ whose $n$-th iterate is a $180^\circ$ rotation around a central
axis and which globally maps `c` onto `curveEvolute c` (`g (c t) = curveEvolute c (t + π)` and
`Set.range (curveEvolute c) = g '' Set.range c`). -/
theorem congruent_evolute_modifiedFrenetCurve_of_oddQuarterSymmetry
    {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v)
    {n k : ℕ} (hk_odd : Odd k) (hk_pos : 0 < k) (hkn : k < n)
    (t₀ : ℝ) (c₀ : EuclideanSpace ℝ (Fin 3))
    {X₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2))
    (hcopl :
      let c := modifiedFrenetCurve κ v t₀ c₀ X₀
      let X := modifiedFrenetFrame κ v t₀ X₀
      tripleProduct3 (midpointCurve c Real.pi - midpointCurve c (Real.pi / 2))
        (X (Real.pi / 2) 1) ((√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)) = 0)
    (hang :
      let X := modifiedFrenetFrame κ v t₀ X₀
      ⟪X (Real.pi / 2) 1, (√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)⟫ =
        Real.cos ((k : ℝ) * Real.pi / (2 * (n : ℝ)))) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    let g := halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀
    ContDiff ℝ ∞ c ∧
      (∀ t : ℝ, deriv c t ≠ 0) ∧
      (∀ t : ℝ, frenetCurvature c t = κ) ∧
      Function.Periodic c (2 * (n : ℝ) * Real.pi) ∧
      (∀ x : ℝ³, g^[2 * n] x = x) ∧
      (∃ P₀ b₃ : ℝ³, ‖b₃‖ = 1 ∧ ∀ x : ℝ³, g^[n] x = symmetryNormalRot P₀ b₃ x) ∧
      (∀ t : ℝ, g (c t) = curveEvolute c (t + Real.pi)) ∧
      (∀ t : ℝ, g (curveEvolute c t) = c (t + Real.pi)) ∧
      Set.range (curveEvolute c) = g '' Set.range c := by
  intro c g
  let X := modifiedFrenetFrame κ v t₀ X₀
  let N₀ := X (Real.pi / 2) 1
  let eπ := quarterAxis κ v t₀ X₀
  have hN0_norm : ‖N₀‖ = 1 :=
    (isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hv.ne_zero t₀ hX₀ (Real.pi / 2)).norm_n
  have heπ_norm : ‖eπ‖ = 1 := norm_quarterAxis κ hv.continuous hv.ne_zero t₀ hX₀
  let α : ℝ := (k : ℝ) * Real.pi / (2 * (n : ℝ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := div_pos (mul_pos (Nat.cast_pos.mpr hk_pos) Real.pi_pos) (by positivity)
  have hα_lt_pi2 : α < Real.pi / 2 := by
    dsimp [α]; rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hk_lt : (k : ℝ) < n := by exact_mod_cast hkn
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin α ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hα_pos (lt_trans hα_lt_pi2 (half_lt_self Real.pi_pos))).ne'
  have hnonpar_eπ : cross3 N₀ eπ ≠ 0 := by
    intro hcr
    have hlag := norm_cross3_sq N₀ eπ
    rw [hcr, norm_zero, zero_pow two_ne_zero, hN0_norm, heπ_norm, one_pow, mul_one] at hlag
    change 0 = 1 - ⟪X (Real.pi / 2) 1, (√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)⟫ ^ 2 at hlag
    rw [hang] at hlag
    have hsq : Real.sin α ^ 2 = 0 := by linarith [Real.cos_sq_add_sin_sq α]
    exact hsin_ne (sq_eq_zero_iff.mp hsq)
  obtain ⟨s₀, sπ, hP_inter⟩ := exists_line_intersection_of_coplanar_ce hN0_norm hcopl hnonpar_eπ
  let P₀ := midpointCurve c (Real.pi / 2) + s₀ • N₀
  have hS0_fix : symmetryNormalRot (c (symmetryParam 0)) (principalNormal c (symmetryParam 0)) P₀ =
      P₀ := by
    have hN0_eq : principalNormal c (symmetryParam 0) = N₀ := by
      rw [symmetryParam_zero]
      exact principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀
        (Real.pi / 2)
    have hm_eq : midpointCurve c (Real.pi / 2) = c (Real.pi / 2) + (2 * κ)⁻¹ • N₀ :=
      midpointCurve_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀ (Real.pi / 2)
    have hP0_c : P₀ = c (Real.pi / 2) + ((2 * κ)⁻¹ + s₀) • N₀ := by
      dsimp [P₀]; rw [hm_eq, add_smul, add_assoc]
    rw [hN0_eq, symmetryParam_zero, hP0_c, symmetryNormalRot_axis_point]
  have hWπ_fix : quarterSymmetryRot κ v t₀ c₀ X₀ P₀ = P₀ := by
    have hP_eq : P₀ = midpointCurve c Real.pi + sπ • eπ := hP_inter
    rw [quarterSymmetryRot_def, hP_eq, symmetryNormalRot_axis_point]
  let R := (rotPiAround N₀).trans (rotPiAround eπ)
  have hg_vec : ∀ z : ℝ³, g (P₀ + z) = P₀ + R z := fun z ↦ by
    have h := quarterSymmetryRot_comp_symmetryNormalRot_zero hκ hv t₀ c₀ hX₀ (P₀ + z)
    dsimp only at h
    rw [show halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀ (P₀ + z) = g (P₀ + z) from rfl] at h
    rw [← h]
    have hS0 : symmetryNormalRot (c (symmetryParam 0)) (principalNormal c (symmetryParam 0))
        (P₀ + z) = P₀ + rotPiAround N₀ z := by
      have hN0_eq : principalNormal c (symmetryParam 0) = N₀ := by
        rw [symmetryParam_zero]
        exact principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀
          (Real.pi / 2)
      rw [symmetryNormalRot_def, show P₀ + z - c (symmetryParam 0) =
          (P₀ - c (symmetryParam 0)) + z by abel, map_add, hN0_eq]
      have hfix0 : c (symmetryParam 0) +
          rotPiAround N₀ (P₀ - c (symmetryParam 0)) = P₀ := by
        have h0 := hS0_fix
        rw [symmetryNormalRot_def, hN0_eq] at h0
        exact h0
      calc
        c (symmetryParam 0) + (rotPiAround N₀ (P₀ - c (symmetryParam 0)) + rotPiAround N₀ z)
          = (c (symmetryParam 0) + rotPiAround N₀ (P₀ - c (symmetryParam 0))) +
              rotPiAround N₀ z := by abel
        _ = P₀ + rotPiAround N₀ z := by rw [hfix0]
    have hW : quarterSymmetryRot κ v t₀ c₀ X₀ (P₀ + rotPiAround N₀ z) = P₀ + R z := by
      rw [quarterSymmetryRot_def, symmetryNormalRot_def,
        show P₀ + rotPiAround N₀ z - midpointCurve c Real.pi =
          (P₀ - midpointCurve c Real.pi) + rotPiAround N₀ z by abel,
        map_add]
      have hfixW : midpointCurve c Real.pi + rotPiAround eπ (P₀ - midpointCurve c Real.pi) =
          P₀ := by
        have hW0 := hWπ_fix
        rw [quarterSymmetryRot_def, symmetryNormalRot_def] at hW0
        exact hW0
      calc
        midpointCurve c Real.pi +
            (rotPiAround eπ (P₀ - midpointCurve c Real.pi) + rotPiAround eπ (rotPiAround N₀ z))
          = (midpointCurve c Real.pi + rotPiAround eπ (P₀ - midpointCurve c Real.pi)) +
              R z := by abel
        _ = P₀ + R z := by rw [hfixW]
    exact (congrArg (quarterSymmetryRot κ v t₀ c₀ X₀) hS0).trans hW
  have hg_iter : ∀ m : ℕ, ∀ z : ℝ³, g^[m] (P₀ + z) = P₀ + R^[m] z := fun m z ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hg_vec]
  obtain ⟨hfr, hrot⟩ := iterate_rotPiAround_comp_basis hN0_norm heπ_norm hang hsin_ne
  let b₁ := N₀
  let b₂ := (Real.sin α)⁻¹ • (eπ - Real.cos α • N₀)
  let b₃ := cross3 b₁ b₂
  have hRn_rot : ∀ z : ℝ³, R^[n] z = rotPiAround b₃ z := fun z ↦ by
    have hn_rot := hrot n
    have harg : 2 * (n : ℝ) * α = (k : ℝ) * Real.pi := by
      dsimp [α]; field_simp [hn_pos.ne']
    obtain ⟨j, hj⟩ := hk_odd
    have hcos_n : Real.cos (2 * (n : ℝ) * α) = -1 := by
      rw [harg, show (k : ℝ) = (k : ℕ) from rfl, hj]
      push_cast
      rw [show (2 * (j : ℝ) + 1) * Real.pi = (2 * (j : ℕ) : ℕ) * Real.pi + Real.pi by
          push_cast; ring,
        Real.cos_add_pi, Real.cos_nat_mul_pi]
      simp [pow_mul]
    have hsin_n : Real.sin (2 * (n : ℝ) * α) = 0 := by
      rw [harg, show (k : ℝ) = (k : ℕ) from rfl, Real.sin_nat_mul_pi]
    have h1 : R^[n] b₁ = -b₁ := by
      have ht := hn_rot.1
      rw [hcos_n, hsin_n, zero_smul, add_zero, neg_one_smul] at ht
      exact ht
    have h2 : R^[n] b₂ = -b₂ := by
      have hn2 := hn_rot.2.1
      rw [hcos_n, hsin_n, neg_zero, zero_smul, zero_add, neg_one_smul] at hn2
      exact hn2
    exact eq_of_on_frame_ce hfr
      (fun a b u v ↦ linearIsometryEquiv_iterate_apply_lin_ce R n a b u v)
      (fun a b u v ↦ by rw [map_add, map_smul, map_smul])
      (h1.trans (rotPiAround_of_inner_eq_zero hfr.inner_b_t).symm)
      (h2.trans (rotPiAround_of_inner_eq_zero hfr.inner_b_n).symm)
      (hn_rot.2.2.trans (rotPiAround_self b₃).symm) z
  have hR2n_id : ∀ z : ℝ³, R^[2 * n] z = z := fun z ↦ by
    rw [show 2 * n = n + n by omega, Function.iterate_add_apply, hRn_rot, hRn_rot,
      rotPiAround_involutive]
  have hg2n_id : ∀ x : ℝ³, g^[2 * n] x = x := fun x ↦ by
    have hx : x = P₀ + (x - P₀) := (add_sub_cancel P₀ x).symm
    nth_rw 1 [hx]
    rw [hg_iter (2 * n) (x - P₀), hR2n_id (x - P₀), add_sub_cancel]
  have hgn_sym : ∀ x : ℝ³, g^[n] x = symmetryNormalRot P₀ b₃ x := fun x ↦ by
    have hx : x = P₀ + (x - P₀) := (add_sub_cancel P₀ x).symm
    nth_rw 1 [hx]
    rw [hg_iter n (x - P₀), hRn_rot (x - P₀), symmetryNormalRot_def]
  have hper : Function.Periodic c (2 * (n : ℝ) * Real.pi) := fun t ↦ by
    have hiter := iterate_even_halfPeriodMap_modifiedFrenetCurve hκ hv.contDiff_one hv.pos
      hv.add_pi t₀ c₀ hX₀ n t
    exact (hiter.symm.trans (hg2n_id (c t)))
  have hgc : ∀ t : ℝ, g (c t) = curveEvolute c (t + Real.pi) := fun t ↦
    halfPeriodMap_modifiedFrenetCurve hκ hv.contDiff_one hv.pos hv.add_pi t₀ c₀ hX₀ t
  have hge : ∀ t : ℝ, g (curveEvolute c t) = c (t + Real.pi) := fun t ↦
    halfPeriodMap_curveEvolute_modifiedFrenetCurve hκ hv.contDiff_one hv.pos hv.add_pi t₀ c₀ hX₀ t
  have hrange : Set.range (curveEvolute c) = g '' Set.range c := by
    ext y; constructor
    · rintro ⟨t, rfl⟩
      refine ⟨c (t - Real.pi), ⟨t - Real.pi, rfl⟩, ?_⟩
      simpa [sub_add_cancel] using hgc (t - Real.pi)
    · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
      exact ⟨t + Real.pi, (hgc t).symm⟩
  exact ⟨contDiff_top_modifiedFrenetCurve κ hv.contDiff_top hv.pos t₀ c₀ X₀,
    fun t ↦ deriv_modifiedFrenetCurve_ne_zero κ hv.continuous hv.pos t₀ c₀ hX₀ t,
    fun t ↦ frenetCurvature_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀ t,
    hper, hg2n_id, ⟨P₀, b₃, hfr.norm_b, hgn_sym⟩, hgc, hge, hrange⟩

/-- **Unconditional existence of closed non-planar constant-curvature curves congruent to their
evolutes** (`autoevolute3.tex` line 67, Fig. 1 left): for every `Odd k` with `0 < k < n`, there
exist curvature $\kappa > 0$ and a genuine $C^\infty$ autoevolute velocity $v$
(`smoothedExpVelocity ε lam`) such that `c := modifiedFrenetCurve κ v (π / 2) 0 stdFrame3` is
a $C^\infty$ regular periodic curve of period $2 n \pi$ and constant positive curvature $\kappa$,
with strictly positive non-constant torsion, globally congruent to `curveEvolute c` via a proper
Euclidean rigid motion $g$ of order dividing $2 n$ whose $n$-th iterate is a $180^\circ$ rotation
around a central axis. -/
theorem exists_congruent_evolute_odd_quarter {n k : ℕ}
    (hk_odd : Odd k) (hk_pos : 0 < k) (hkn : k < n) :
    ∃ (κ : ℝ) (v : ℝ → ℝ) (_ : 0 < κ) (_ : IsAutoevoluteVelocity v)
      (g : ℝ³ → ℝ³) (P₀ b₃ : ℝ³),
      let c := modifiedFrenetCurve κ v (Real.pi / 2) 0 stdFrame3
      Isometry g ∧ ‖b₃‖ = 1 ∧
        (∀ x : ℝ³, g^[2 * n] x = x) ∧
        (∀ x : ℝ³, g^[n] x = symmetryNormalRot P₀ b₃ x) ∧
        ContDiff ℝ ∞ c ∧
        (∀ t : ℝ, deriv c t ≠ 0) ∧
        (∀ t : ℝ, frenetCurvature c t = κ) ∧
        Function.Periodic c (2 * (n : ℝ) * Real.pi) ∧
        (∀ t : ℝ, g (c t) = curveEvolute c (t + Real.pi)) ∧
        (∀ t : ℝ, g (curveEvolute c t) = c (t + Real.pi)) ∧
        Set.range (curveEvolute c) = g '' Set.range c ∧
        (∀ t : ℝ, 0 < frenetTorsion c t) ∧
        frenetTorsion c 0 ≠ frenetTorsion c (Real.pi / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let α : ℝ := (k : ℝ) * Real.pi / (2 * (n : ℝ))
  have hα_pos : 0 < α := div_pos (mul_pos (Nat.cast_pos.mpr hk_pos) Real.pi_pos) (by positivity)
  have hα_lt_pi2 : α < Real.pi / 2 := by
    dsimp [α]; rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hk_lt : (k : ℝ) < n := by exact_mod_cast hkn
    nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt_pi2⟩
  have hcos_lt : Real.cos α < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα_pos.le, by linarith [Real.pi_pos]⟩ hα_pos
  obtain ⟨κ, ε, lam, hκ_pos, hε_pos, hlam_gt1, hcopl, hang⟩ :=
    exists_coplanar_and_quarter_angle_eq hcos_pos hcos_lt
  have hv := isAutoevoluteVelocity_smoothedExpVelocity hε_pos (lt_trans zero_lt_one hlam_gt1)
  let g := halfPeriodMap κ hv.continuous hv.ne_zero (Real.pi / 2) 0 isRightHandedFrame3_stdFrame3
  obtain ⟨hc_inf, hreg, hcurv, hper, hg2n, ⟨P₀, b₃, hb3, hgn⟩, hgc, hge, hrange⟩ :=
    congruent_evolute_modifiedFrenetCurve_of_oddQuarterSymmetry hκ_pos hv hk_odd hk_pos hkn
      (Real.pi / 2) 0 isRightHandedFrame3_stdFrame3 hcopl hang
  have hg_iso : Isometry g := by
    rw [isometry_iff_dist_eq]; intro x y
    simp only [g, halfPeriodMap_def, dist_eq_norm_sub]
    have hsub : (halfPeriodRot κ hv.continuous hv.ne_zero (Real.pi / 2) (Real.pi / 2)
          isRightHandedFrame3_stdFrame3 x +
        halfPeriodTrans κ hv.continuous hv.ne_zero (Real.pi / 2) (Real.pi / 2) 0
          isRightHandedFrame3_stdFrame3) -
      (halfPeriodRot κ hv.continuous hv.ne_zero (Real.pi / 2) (Real.pi / 2)
          isRightHandedFrame3_stdFrame3 y +
        halfPeriodTrans κ hv.continuous hv.ne_zero (Real.pi / 2) (Real.pi / 2) 0
          isRightHandedFrame3_stdFrame3) =
      halfPeriodRot κ hv.continuous hv.ne_zero (Real.pi / 2) (Real.pi / 2)
        isRightHandedFrame3_stdFrame3 (x - y) := by
      rw [add_sub_add_right_eq_sub, ← map_sub]
    rw [hsub, (halfPeriodRot κ hv.continuous hv.ne_zero (Real.pi / 2) (Real.pi / 2)
      isRightHandedFrame3_stdFrame3).norm_map]
  refine ⟨κ, smoothedExpVelocity ε lam, hκ_pos, hv, g, P₀, b₃, hg_iso, hb3, hg2n, hgn, hc_inf,
    hreg, hcurv, hper, hgc, hge, hrange, fun t ↦ ?_, fun htor ↦ ?_⟩
  · rw [frenetTorsion_modifiedFrenetCurve hκ_pos hv.contDiff_one hv.pos (Real.pi / 2) 0
      isRightHandedFrame3_stdFrame3]
    exact div_pos hκ_pos (sq_pos_of_pos (hv.pos t))
  · rw [frenetTorsion_modifiedFrenetCurve hκ_pos hv.contDiff_one hv.pos (Real.pi / 2) 0
        isRightHandedFrame3_stdFrame3,
      frenetTorsion_modifiedFrenetCurve hκ_pos hv.contDiff_one hv.pos (Real.pi / 2) 0
        isRightHandedFrame3_stdFrame3] at htor
    have hvsq : smoothedExpVelocity ε lam 0 ^ 2 = smoothedExpVelocity ε lam (Real.pi / 2) ^ 2 := by
      have h0 := (hv.pos 0).ne'
      have hp := (hv.pos (Real.pi / 2)).ne'
      have hκne := hκ_pos.ne'
      field_simp [h0, hp, hκne] at htor
      exact htor.symm
    have hveq : smoothedExpVelocity ε lam 0 = smoothedExpVelocity ε lam (Real.pi / 2) :=
      (sq_eq_sq₀ (hv.pos 0).le (hv.pos (Real.pi / 2)).le).mp hvsq
    exact smoothedExpVelocity_zero_ne_pi_div_two hε_pos hlam_gt1 hveq

/-- Concrete `(n, k) = (2, 1)` closed constant-curvature curve with congruent evolute
(`autoevolute3.tex`, line 67, Fig. 1 left), periodic of period $4\pi$, where $g$ has order
dividing $4$ and $g^2$ is a $180^\circ$ rotation around the central axis. -/
theorem exists_congruent_evolute_two_one :
    ∃ (κ : ℝ) (v : ℝ → ℝ) (_ : 0 < κ) (_ : IsAutoevoluteVelocity v) (g : ℝ³ → ℝ³),
      let c := modifiedFrenetCurve κ v (Real.pi / 2) 0 stdFrame3
      Isometry g ∧ (∀ x : ℝ³, g^[4] x = x) ∧
        Function.Periodic c (4 * Real.pi) ∧
        (∀ t : ℝ, frenetCurvature c t = κ) ∧
        Set.range (curveEvolute c) = g '' Set.range c ∧
        (∀ t : ℝ, 0 < frenetTorsion c t) := by
  obtain ⟨κ, v, hκ, hv, g, _, _, hg_iso, _, hg4, _, _, _, hcurv, hper, _, _, hrange, hτ, _⟩ :=
    exists_congruent_evolute_odd_quarter (n := 2) (k := 1) odd_one (by decide) (by decide)
  have h4 : (2 : ℝ) * ((2 : ℕ) : ℝ) * Real.pi = 4 * Real.pi := by norm_num
  rw [h4] at hper
  exact ⟨κ, v, hκ, hv, g, hg_iso, hg4, hper, hcurv, hrange, hτ⟩

/-! ### Intended-Domain Canal-Surface Geodesic Witnesses -/

/-- Intrinsic geodesic property of `unitSpeedHelix κ τ` (`0 < κ`) on its enveloping
`canalSurface (unitSpeedHelix κ τ) κ`: the coordinate curve $u \mapsto (u, 0)$ has vanishing
covariant acceleration everywhere. -/
theorem covariantAccel_canalSurface_unitSpeedHelix_zero {κ : ℝ} (hκ : 0 < κ) (τ s : ℝ)
    (k : Fin 2) :
    covariantAccel (canalSurface (unitSpeedHelix κ τ) κ) (fun u ↦ toLp 2 ![u, 0]) s k = 0 :=
  covariantAccel_canalSurface_curve_zero (contDiff_unitSpeedHelix κ τ).contDiffAt
    (Eventually.of_forall fun u ↦ norm_deriv_unitSpeedHelix (by positivity) u) hκ
    (Eventually.of_forall fun u ↦ frenetCurvature_unitSpeedHelix hκ τ u) k

/-- Joint non-vacuity of the `(3, 2)` trefoil `IsCccAutoevolute` existence theorem and the
canal-surface envelope / normal / geodesic curvature characterizations on `canalSurface c κ`. -/
theorem exists_trefoil_autoevolute_canalSurface_geodesic :
    ∃ (κ : ℝ) (c : ℝ → ℝ³),
      IsCccAutoevolute c κ ∧
      Function.Periodic c (6 * Real.pi) ∧
      (∀ t : ℝ, curveEvolute c (t + 3 * Real.pi) = c t) ∧
      (∀ t : ℝ, 0 < frenetTorsion c t) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2),
        canalSurface c κ p ∈ Metric.sphere (midpointCurve c (p.ofLp 0)) (2 * κ)⁻¹) ∧
      (∀ s : ℝ, unitNormal (canalSurface c κ) (toLp 2 ![s, 0]) = principalNormal c s) ∧
      (∀ s : ℝ, unitNormal (canalSurface c κ) (toLp 2 ![s, Real.pi]) =
        principalNormal (curveEvolute c) s) ∧
      (∀ s : ℝ, ∀ m : Fin 2,
        ⟪curveNormalAccel (curveEvolute c) s,
          paramTangent (canalSurface c κ) (toLp 2 ![s, Real.pi]) m⟫ = 0) := by
  obtain ⟨κ, v, hκ, hv, hccc, hper, hev, hτ_pos, _⟩ :=
    exists_isCccAutoevolute_odd_even (n := 3) (k := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  let c := modifiedFrenetCurve κ v (Real.pi / 2) 0 stdFrame3
  have hc4 : ContDiff ℝ 4 c :=
    (contDiff_top_modifiedFrenetCurve κ hv.contDiff_top hv.pos (Real.pi / 2) 0
      stdFrame3).of_le (by norm_num)
  have h6 : (2 : ℝ) * ((3 : ℕ) : ℝ) * Real.pi = 6 * Real.pi := by norm_num
  have h3 : ((3 : ℕ) : ℝ) * Real.pi = 3 * Real.pi := by norm_num
  rw [h6] at hper
  rw [h3] at hev
  refine ⟨κ, c, hccc, hper, hev, hτ_pos, ?_, ?_, ?_, ?_⟩
  · intro p
    exact canalSurface_mem_sphere (c := c) hκ p (hccc.frenetCurvature_eq (p.ofLp 0))
  · intro s
    exact unitNormal_canalSurface_zero (c := c) hc4.contDiffAt hκ
      (Eventually.of_forall hccc.frenetCurvature_eq)
  · intro s
    exact (unitNormal_canalSurface_pi (c := c) hc4.contDiffAt hκ
      (Eventually.of_forall hccc.frenetCurvature_eq) (hτ_pos s).ne').1
  · intro s m
    exact inner_curveNormalAccel_curveEvolute_paramTangent_canalSurface (c := c)
      hc4.contDiffAt hκ (Eventually.of_forall hccc.frenetCurvature_eq) (hτ_pos s).ne' m

end Papers.arxiv_2102_00832
