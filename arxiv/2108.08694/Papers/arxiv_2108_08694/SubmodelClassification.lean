module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Syahreza Fadhilla, Bobby Eka Gunara,
   Ardian Nata Atmaja, "BPS Skyrmions of Generalized Skyrme Model In Higher Dimensions",
   arXiv:2108.08694 (v3), https://arxiv.org/abs/2108.08694. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2108_08694.HedgehogWindingAndLagrangian
public import Papers.arxiv_2108_08694.SkyrmeModel

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval

/-!
# BPS Lagrangian Method and Unconditional Submodel Classification

Formalization of Section 2.2 (eq. (211)–(224)) of `arXiv:2108.08694v3` (Fadhilla–Gunara–Atmaja)
under standard Lean axioms:

* `bpsLagrangian`, `effectiveQuadA`, `effectiveQuadC`, and `effectiveHedgehogLagrangian`: the
  BPS Lagrangian `-(Q(ξ r) / r^(d-1)) * ξ'(r)` and the quadratic equation `A (ξ')² - B ξ' + C = 0`
  arising from `ℒ_eff - ℒ_BPS = 0` (eq. (212));
* `quadratic_eq_zero_unique_iff`, `bpsQuadratic_unique_iff_discriminant`: unique real root iff
  the discriminant vanishes (eq. (216));
* `bpsCoeff`, `bpsDiscriminantPoly`, `bpsDiscriminant_mul_pow_eq_eval_poly`, and
  `bpsCoeff_eq_zero_of_discriminant_eq_zero_on_Ioo`: polynomial-in-`r` coefficient extraction from
  eq. (216) to the repaired coefficient system (eq. (220)–(222)), recovering the omitted `k = 1`
  condition `γ₀ γ₁ V = 0` and the `windingK d (d - 1) w = B²` factor in eq. (222);
* `submodel_classification`: unconditional classification for `2 ≤ d`, `∀ i, w i ≠ 0`, and
  arbitrary real couplings `γ : ℕ → ℝ` (with no positivity or same-sign assumptions) into the
  First Submodel (`∀ k ∈ Ico 1 d, γ k = 0`) and the Second Submodel (`Even d`, `γ₀ * V = 0`,
  `∀ k ∈ Icc 1 d, k ≠ d / 2 → γ k = 0`);
* forward Bogomolnyi recovery for both submodels and the `d = 1` specialization.
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2108_08694

/-! ### 1. BPS Lagrangian and Effective Quadratic Equation (eq. (211)–(216)) -/

/-- BPS Lagrangian `ℒ_BPS = -(Q(ξ r) / r^(d - 1)) * ξ'(r)` (Section 2.2 of `arXiv:2108.08694v3`).
-/
def bpsLagrangian (d : ℕ) (Q : ℝ → ℝ) (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(Q (ξ r) / r ^ (d - 1)) * deriv ξ r

/-- Definitional unfolding of `bpsLagrangian`. -/
theorem bpsLagrangian_def (d : ℕ) (Q : ℝ → ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    bpsLagrangian d Q ξ r = -(Q (ξ r) / r ^ (d - 1)) * deriv ξ r := by
  rfl

/-- Evaluation formula for `bpsLagrangian`. -/
@[simp]
theorem bpsLagrangian_apply (d : ℕ) (Q : ℝ → ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    bpsLagrangian d Q ξ r = -(Q (ξ r) / r ^ (d - 1)) * deriv ξ r := by
  rfl

/-- Quadratic leading coefficient `A(s, r) = ∑_{n=1}^d γ_n (sin s / r)^{2(n-1)} {}_dK_{n-1}`
in eq. (212). -/
def effectiveQuadA (d : ℕ) (γ : ℕ → ℝ) (w : Fin (d / 2) → ℤ) (s r : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 d, γ n * (Real.sin s / r) ^ (2 * (n - 1)) * windingK d (n - 1) w

/-- Definitional unfolding of `effectiveQuadA`. -/
theorem effectiveQuadA_def (d : ℕ) (γ : ℕ → ℝ) (w : Fin (d / 2) → ℤ) (s r : ℝ) :
    effectiveQuadA d γ w s r =
      ∑ n ∈ Finset.Icc 1 d, γ n * (Real.sin s / r) ^ (2 * (n - 1)) * windingK d (n - 1) w := by
  rfl

/-- Evaluation formula for `effectiveQuadA`. -/
@[simp]
theorem effectiveQuadA_apply (d : ℕ) (γ : ℕ → ℝ) (w : Fin (d / 2) → ℤ) (s r : ℝ) :
    effectiveQuadA d γ w s r =
      ∑ n ∈ Finset.Icc 1 d, γ n * (Real.sin s / r) ^ (2 * (n - 1)) * windingK d (n - 1) w := by
  rfl

/-- Quadratic constant coefficient `C(s, r) = γ₀ V + ∑_{n=1}^d γ_n (sin s / r)^{2n} {}_dK_n`
in eq. (212). -/
def effectiveQuadC (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (w : Fin (d / 2) → ℤ)
    (s r : ℝ) : ℝ :=
  γ₀ * V + ∑ n ∈ Finset.Icc 1 d, γ n * (Real.sin s / r) ^ (2 * n) * windingK d n w

/-- Definitional unfolding of `effectiveQuadC`. -/
theorem effectiveQuadC_def (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (w : Fin (d / 2) → ℤ)
    (s r : ℝ) :
    effectiveQuadC d γ₀ γ V w s r =
      γ₀ * V + ∑ n ∈ Finset.Icc 1 d, γ n * (Real.sin s / r) ^ (2 * n) * windingK d n w := by
  rfl

/-- Evaluation formula for `effectiveQuadC`. -/
@[simp]
theorem effectiveQuadC_apply (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (w : Fin (d / 2) → ℤ)
    (s r : ℝ) :
    effectiveQuadC d γ₀ γ V w s r =
      γ₀ * V + ∑ n ∈ Finset.Icc 1 d, γ n * (Real.sin s / r) ^ (2 * n) * windingK d n w := by
  rfl

/-- Effective static hedgehog Skyrme Lagrangian `ℒ_eff` in spatial dimension `d` (eq. (192)). -/
def effectiveHedgehogLagrangian (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (w : Fin (d / 2) → ℤ)
    (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(deriv ξ r ^ 2 * effectiveQuadA d γ w (ξ r) r + effectiveQuadC d γ₀ γ V w (ξ r) r)

/-- Definitional unfolding of `effectiveHedgehogLagrangian`. -/
theorem effectiveHedgehogLagrangian_def (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (w : Fin (d / 2) → ℤ) (ξ : ℝ → ℝ) (r : ℝ) :
    effectiveHedgehogLagrangian d γ₀ γ V w ξ r =
      -(deriv ξ r ^ 2 * effectiveQuadA d γ w (ξ r) r + effectiveQuadC d γ₀ γ V w (ξ r) r) := by
  rfl

/-- Evaluation formula for `effectiveHedgehogLagrangian`. -/
@[simp]
theorem effectiveHedgehogLagrangian_apply (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (w : Fin (d / 2) → ℤ) (ξ : ℝ → ℝ) (r : ℝ) :
    effectiveHedgehogLagrangian d γ₀ γ V w ξ r =
      -(deriv ξ r ^ 2 * effectiveQuadA d γ w (ξ r) r + effectiveQuadC d γ₀ γ V w (ξ r) r) := by
  rfl

/-- Bridge from `generalizedSkyrmeLagrangian_hedgehogEven_of_inv` to
`effectiveHedgehogLagrangian` in even spatial dimension `2 * N`. -/
theorem generalizedSkyrmeLagrangian_hedgehogEven_eq_effective {N : ℕ} (γ₀ : ℝ) (γ : ℕ → ℝ)
    (V : ℝ) {ξ : ℝ → ℝ} {w : Fin N → ℤ} {r : ℝ} {θ : Fin (N - 1) → ℝ} (φ : Fin N → ℝ)
    {gInv : Fin (2 * N) → ℝ}
    (hg : ∀ k : Fin (2 * N), gInv k =
      (if h0 : k.val = 0 then 1
       else if h : k.val < N then
         r ^ 2 * ∏ c : Fin (N - 1) with c.val < k.val - 1, Real.sin (θ c) ^ 2
       else
         have := k.isLt
         r ^ 2 * Geometry.Polyspherical.polysphericalCosineEven N θ ⟨k.val - N, by omega⟩ ^ 2)⁻¹)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r) :
    generalizedSkyrmeLagrangian (2 * N) γ₀ γ V
        (weightedJacobian (hedgehogJacobianEven N ξ w r θ φ) gInv) =
      effectiveHedgehogLagrangian (2 * N) γ₀ γ V (w ∘ Fin.cast (by omega)) ξ r := by
  rw [generalizedSkyrmeLagrangian_hedgehogEven_of_inv γ₀ γ V φ hg hr hsin hcos hξ,
    effectiveHedgehogLagrangian_apply, effectiveQuadA_apply, effectiveQuadC_apply]
  ring

/-- Bridge from `generalizedSkyrmeLagrangian_hedgehogOdd_of_inv` to
`effectiveHedgehogLagrangian` in odd spatial dimension `2 * N + 1`. -/
theorem generalizedSkyrmeLagrangian_hedgehogOdd_eq_effective {N : ℕ} (γ₀ : ℝ) (γ : ℕ → ℝ)
    (V : ℝ) {ξ : ℝ → ℝ} {w : Fin N → ℤ} {r : ℝ} {θ : Fin N → ℝ} (φ : Fin N → ℝ)
    {gInv : Fin (2 * N + 1) → ℝ}
    (hg : ∀ k : Fin (2 * N + 1), gInv k =
      (if h0 : k.val = 0 then 1
       else if h : k.val < N + 1 then
         r ^ 2 * ∏ c : Fin N with c.val < k.val - 1, Real.sin (θ c) ^ 2
       else
         have := k.isLt
         r ^ 2 *
           Geometry.Polyspherical.polysphericalCosineOdd N θ ⟨k.val - (N + 1) + 1, by omega⟩ ^ 2)⁻¹)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0)
    (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r) :
    generalizedSkyrmeLagrangian (2 * N + 1) γ₀ γ V
        (weightedJacobian (hedgehogJacobianOdd N ξ w r θ φ) gInv) =
      effectiveHedgehogLagrangian (2 * N + 1) γ₀ γ V (w ∘ Fin.cast (by omega)) ξ r := by
  rw [generalizedSkyrmeLagrangian_hedgehogOdd_of_inv γ₀ γ V φ hg hr hsin hcos hξ,
    effectiveHedgehogLagrangian_apply, effectiveQuadA_apply, effectiveQuadC_apply]
  ring

/-- Exact difference identity between `effectiveHedgehogLagrangian` and `bpsLagrangian`
(eq. (212)): `ℒ_eff - ℒ_BPS = -(A (ξ')² - (Q / r^(d-1)) ξ' + C)`. -/
theorem effectiveHedgehogLagrangian_sub_bpsLagrangian (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (w : Fin (d / 2) → ℤ) (Q : ℝ → ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    effectiveHedgehogLagrangian d γ₀ γ V w ξ r - bpsLagrangian d Q ξ r =
      -(effectiveQuadA d γ w (ξ r) r * deriv ξ r ^ 2 -
        (Q (ξ r) / r ^ (d - 1)) * deriv ξ r + effectiveQuadC d γ₀ γ V w (ξ r) r) := by
  rw [effectiveHedgehogLagrangian_apply, bpsLagrangian_apply]; ring

/-- Equivalence `ℒ_eff - ℒ_BPS = 0 ↔ A (ξ')² - (Q / r^(d-1)) ξ' + C = 0` (eq. (212)). -/
theorem effectiveHedgehogLagrangian_eq_bpsLagrangian_iff (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (w : Fin (d / 2) → ℤ) (Q : ℝ → ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    effectiveHedgehogLagrangian d γ₀ γ V w ξ r - bpsLagrangian d Q ξ r = 0 ↔
      effectiveQuadA d γ w (ξ r) r * deriv ξ r ^ 2 -
        (Q (ξ r) / r ^ (d - 1)) * deriv ξ r + effectiveQuadC d γ₀ γ V w (ξ r) r = 0 := by
  rw [effectiveHedgehogLagrangian_sub_bpsLagrangian, neg_eq_zero]

/-- Completing-the-square unique-root criterion: for `A ≠ 0`, `A y² - B y + C = 0` has a unique
real root `y` if and only if the discriminant `B² - 4 A C = 0`. -/
theorem quadratic_eq_zero_unique_iff {A B C : ℝ} (hA : A ≠ 0) :
    (∃! y : ℝ, A * y ^ 2 - B * y + C = 0) ↔ B ^ 2 - 4 * A * C = 0 := by
  have hsq : ∀ y : ℝ, 4 * A * (A * y ^ 2 - B * y + C) =
      (2 * A * y - B) ^ 2 - (B ^ 2 - 4 * A * C) := fun y ↦ by ring
  constructor
  · rintro ⟨y₀, hy₀, huniq⟩
    set Δ : ℝ := B ^ 2 - 4 * A * C
    rcases lt_trichotomy Δ 0 with hlt | heq | hgt
    · have hpos := hsq y₀
      rw [hy₀, mul_zero] at hpos
      have : (2 * A * y₀ - B) ^ 2 - Δ > 0 := by linarith [sq_nonneg (2 * A * y₀ - B)]
      linarith
    · exact heq
    · set y₁ : ℝ := (B + Real.sqrt Δ) / (2 * A)
      set y₂ : ℝ := (B - Real.sqrt Δ) / (2 * A)
      have h2A : 2 * A ≠ 0 := mul_ne_zero two_ne_zero hA
      have hr₁ : A * y₁ ^ 2 - B * y₁ + C = 0 := by
        have hm1 : 4 * A * (A * y₁ ^ 2 - B * y₁ + C) = 0 := by
          rw [hsq, show 2 * A * y₁ - B = Real.sqrt Δ by dsimp [y₁]; field_simp [h2A]; ring,
            Real.sq_sqrt hgt.le, sub_self]
        exact (mul_eq_zero.mp hm1).resolve_left (mul_ne_zero (by norm_num) hA)
      have hr₂ : A * y₂ ^ 2 - B * y₂ + C = 0 := by
        have hm2 : 4 * A * (A * y₂ ^ 2 - B * y₂ + C) = 0 := by
          rw [hsq, show 2 * A * y₂ - B = -Real.sqrt Δ by dsimp [y₂]; field_simp [h2A]; ring,
            neg_sq, Real.sq_sqrt hgt.le, sub_self]
        exact (mul_eq_zero.mp hm2).resolve_left (mul_ne_zero (by norm_num) hA)
      have hy₁ : y₁ = y₀ := huniq y₁ hr₁
      have hy₂ : y₂ = y₀ := huniq y₂ hr₂
      have hdiff : y₁ - y₂ = Real.sqrt Δ / A := by dsimp [y₁, y₂]; field_simp [h2A]; ring
      rw [hy₁, hy₂, sub_self, eq_comm, div_eq_zero_iff] at hdiff
      rcases hdiff with hsqrt | hA0
      · exact absurd hsqrt (Real.sqrt_pos.mpr hgt).ne'
      · exact absurd hA0 hA
  · intro hΔ
    refine ⟨B / (2 * A), ?_, fun y hy ↦ ?_⟩
    · have hm0 : 4 * A * (A * (B / (2 * A)) ^ 2 - B * (B / (2 * A)) + C) = 0 := by
        rw [hsq, hΔ, sub_zero, show 2 * A * (B / (2 * A)) - B = 0 by field_simp [hA]; ring, sq,
          mul_zero]
      exact (mul_eq_zero.mp hm0).resolve_left (mul_ne_zero (by norm_num) hA)
    · have h0 := hsq y
      rw [hy, mul_zero, hΔ, sub_zero, eq_comm, sq_eq_zero_iff] at h0
      have h2A : 2 * A ≠ 0 := mul_ne_zero two_ne_zero hA
      field_simp [h2A]; linarith

/-- When `A ≠ 0` and `B² - 4 A C = 0`, the unique root of `A y² - B y + C = 0` is `B / (2 A)`. -/
theorem quadratic_eq_zero_unique_root {A B C y : ℝ} (hA : A ≠ 0) (hΔ : B ^ 2 - 4 * A * C = 0) :
    A * y ^ 2 - B * y + C = 0 ↔ y = B / (2 * A) := by
  have hsq : 4 * A * (A * y ^ 2 - B * y + C) = (2 * A * y - B) ^ 2 - (B ^ 2 - 4 * A * C) := by
    ring
  rw [hΔ, sub_zero] at hsq
  have h2A : 2 * A ≠ 0 := mul_ne_zero two_ne_zero hA
  constructor
  · intro hy
    rw [hy, mul_zero, eq_comm, sq_eq_zero_iff] at hsq
    field_simp [h2A]; linarith
  · intro hy
    have hm : 4 * A * (A * y ^ 2 - B * y + C) = 0 := by
      rw [hsq, hy, show 2 * A * (B / (2 * A)) - B = 0 by field_simp [h2A]; ring, sq, mul_zero]
    exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (by norm_num) hA)

/-- Discriminant equivalence for the effective BPS quadratic equation (eq. (216)): when
`effectiveQuadA ≠ 0` and `r ≠ 0`, unique solvability in `y = ξ'` is equivalent to
`Q(ξ r)² / (4 r^{2(d-1)}) - A * C = 0`. -/
theorem bpsQuadratic_unique_iff_discriminant (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (w : Fin (d / 2) → ℤ) (Q : ℝ → ℝ) (ξ : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0)
    (hA : effectiveQuadA d γ w (ξ r) r ≠ 0) :
    (∃! y : ℝ, effectiveQuadA d γ w (ξ r) r * y ^ 2 -
        (Q (ξ r) / r ^ (d - 1)) * y + effectiveQuadC d γ₀ γ V w (ξ r) r = 0) ↔
      Q (ξ r) ^ 2 / (4 * r ^ (2 * (d - 1))) -
        effectiveQuadA d γ w (ξ r) r * effectiveQuadC d γ₀ γ V w (ξ r) r = 0 := by
  rw [quadratic_eq_zero_unique_iff hA]
  have hrpow : (r ^ (d - 1)) ^ 2 = r ^ (2 * (d - 1)) := by rw [← pow_mul, mul_comm]
  have hr_ne : r ^ (2 * (d - 1)) ≠ 0 := pow_ne_zero _ hr
  have hid : (Q (ξ r) / r ^ (d - 1)) ^ 2 -
        4 * effectiveQuadA d γ w (ξ r) r * effectiveQuadC d γ₀ γ V w (ξ r) r =
      4 * (Q (ξ r) ^ 2 / (4 * r ^ (2 * (d - 1))) -
        effectiveQuadA d γ w (ξ r) r * effectiveQuadC d γ₀ γ V w (ξ r) r) := by
    rw [div_pow, hrpow]; field_simp [hr_ne]
  rw [hid, mul_eq_zero]
  simp only [OfNat.ofNat_ne_zero, false_or]

/-! ### 2. Polynomial-in-`r` Coefficient Extraction (eq. (216) → Repaired eq. (220)–(222)) -/

/-- The `k`-th radial BPS coefficient in eq. (220)–(222) (including `k = 1`, which gives
`γ₀ γ₁ V {}_dK₀ = 0`, omitted from eq. (220) in `arXiv:2108.08694v3`). -/
def bpsCoeff (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (w : Fin (d / 2) → ℤ) (k : ℕ) : ℝ :=
  (if k ≤ d then γ₀ * γ k * V * windingK d (k - 1) w else 0) +
    ∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
      if n + m = k then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0

/-- Definitional unfolding of `bpsCoeff`. -/
theorem bpsCoeff_def (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (w : Fin (d / 2) → ℤ) (k : ℕ) :
    bpsCoeff d γ₀ γ V w k =
      (if k ≤ d then γ₀ * γ k * V * windingK d (k - 1) w else 0) +
        ∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
          if n + m = k then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0 := by
  rfl

/-- Evaluation formula for `bpsCoeff`. -/
@[simp]
theorem bpsCoeff_apply (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (w : Fin (d / 2) → ℤ) (k : ℕ) :
    bpsCoeff d γ₀ γ V w k =
      (if k ≤ d then γ₀ * γ k * V * windingK d (k - 1) w else 0) +
        ∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
          if n + m = k then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0 := by
  rfl

/-- `windingK d 0 w = 1` for every `d` and `w`. -/
theorem windingK_zero (d : ℕ) (w : Fin (d / 2) → ℤ) : windingK d 0 w = 1 := by
  simp

/-- Exact value of the `k = 1` coefficient omitted from eq. (220) of `arXiv:2108.08694v3`:
`bpsCoeff d γ₀ γ V w 1 = γ₀ * γ 1 * V` for `1 ≤ d`. -/
theorem bpsCoeff_one {d : ℕ} (hd : 1 ≤ d) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (w : Fin (d / 2) → ℤ) :
    bpsCoeff d γ₀ γ V w 1 = γ₀ * γ 1 * V := by
  rw [bpsCoeff_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Nat.sub_self, windingK_zero,
    mul_one]
  have hsum : (∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
      if n + m = 1 then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_Icc] at hn hm
      rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  rw [hsum, add_zero]

/-- Polynomial in `r` obtained by clearing denominators in eq. (216) via `r^{2(2d-1)}`. -/
def bpsDiscriminantPoly (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (w : Fin (d / 2) → ℤ)
    (QVal xiVal : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.Icc 1 (2 * d),
    Polynomial.C ((if k = d then QVal ^ 2 / 4 else 0) -
      Real.sin xiVal ^ (2 * (k - 1)) * bpsCoeff d γ₀ γ V w k) *
      Polynomial.X ^ (2 * (2 * d - k))

/-- Definitional unfolding of `bpsDiscriminantPoly`. -/
theorem bpsDiscriminantPoly_def (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (w : Fin (d / 2) → ℤ)
    (QVal xiVal : ℝ) :
    bpsDiscriminantPoly d γ₀ γ V w QVal xiVal =
      ∑ k ∈ Finset.Icc 1 (2 * d),
        Polynomial.C ((if k = d then QVal ^ 2 / 4 else 0) -
          Real.sin xiVal ^ (2 * (k - 1)) * bpsCoeff d γ₀ γ V w k) *
          Polynomial.X ^ (2 * (2 * d - k)) := by
  rfl

/-- Coefficient of degree `2 * (2 * d - k)` in `bpsDiscriminantPoly` for `k ∈ Icc 1 (2 * d)`. -/
theorem coeff_bpsDiscriminantPoly (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (w : Fin (d / 2) → ℤ)
    (QVal xiVal : ℝ) {k : ℕ} (hk : k ∈ Finset.Icc 1 (2 * d)) :
    (bpsDiscriminantPoly d γ₀ γ V w QVal xiVal).coeff (2 * (2 * d - k)) =
      (if k = d then QVal ^ 2 / 4 else 0) -
        Real.sin xiVal ^ (2 * (k - 1)) * bpsCoeff d γ₀ γ V w k := by
  have hlcoeff : ∀ p : Polynomial ℝ,
      p.coeff (2 * (2 * d - k)) = Polynomial.lcoeff ℝ (2 * (2 * d - k)) p := fun _ ↦ rfl
  rw [hlcoeff, bpsDiscriminantPoly_def, map_sum]
  simp_rw [← hlcoeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro m hm hmk
    rw [Finset.mem_Icc] at hk hm
    exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hmk
  · intro hk_abs; exact (hk_abs hk).elim

/-- Algebraic expansion of `r^{2(2d-1)} (Q² / (4 r^{2(d-1)}) - A(r) C(r))` as
`Polynomial.eval r (bpsDiscriminantPoly ...)` for `1 ≤ d` and `r ≠ 0`. -/
theorem bpsDiscriminant_mul_pow_eq_eval_poly {d : ℕ} (hd : 1 ≤ d) (γ₀ : ℝ) (γ : ℕ → ℝ)
    (V : ℝ) (w : Fin (d / 2) → ℤ) (QVal xiVal : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r ^ (2 * (2 * d - 1)) * (QVal ^ 2 / (4 * r ^ (2 * (d - 1))) -
        effectiveQuadA d γ w xiVal r * effectiveQuadC d γ₀ γ V w xiVal r) =
      (bpsDiscriminantPoly d γ₀ γ V w QVal xiVal).eval r := by
  have hQ : r ^ (2 * (2 * d - 1)) * (QVal ^ 2 / (4 * r ^ (2 * (d - 1)))) =
      (QVal ^ 2 / 4) * r ^ (2 * (2 * d - d)) := by
    have hr_pow : r ^ (2 * (2 * d - 1)) = r ^ (2 * (d - 1)) * r ^ (2 * (2 * d - d)) := by
      rw [← pow_add]; congr 1; omega
    rw [hr_pow]
    have hne : r ^ (2 * (d - 1)) ≠ 0 := pow_ne_zero _ hr
    field_simp [hne]
  have hQ_sum : (∑ k ∈ Finset.Icc 1 (2 * d), (if k = d then QVal ^ 2 / 4 else 0) *
      r ^ (2 * (2 * d - k))) = (QVal ^ 2 / 4) * r ^ (2 * (2 * d - d)) := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro k _ hkd; simp [hkd]
    · intro hd_mem; exfalso; exact hd_mem (Finset.mem_Icc.mpr ⟨hd, by omega⟩)
  have hlin : r ^ (2 * (2 * d - 1)) * (effectiveQuadA d γ w xiVal r * (γ₀ * V)) =
      ∑ k ∈ Finset.Icc 1 (2 * d),
        Real.sin xiVal ^ (2 * (k - 1)) *
          (if k ≤ d then γ₀ * γ k * V * windingK d (k - 1) w else 0) *
          r ^ (2 * (2 * d - k)) := by
    have hsub : Finset.Icc 1 d ⊆ Finset.Icc 1 (2 * d) :=
      Finset.Icc_subset_Icc_right (by omega)
    rw [effectiveQuadA_apply, Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkd h), div_pow]
      have hrk : r ^ (2 * (2 * d - 1)) = r ^ (2 * (k - 1)) * r ^ (2 * (2 * d - k)) := by
        rw [← pow_add]; congr 1; omega
      rw [hrk]
      have hne : r ^ (2 * (k - 1)) ≠ 0 := pow_ne_zero _ hr
      field_simp [hne]
    · intro k hk hkd
      rw [Finset.mem_Icc] at hk hkd
      have hgt : ¬ (k ≤ d) := fun h ↦ hkd ⟨hk.1, h⟩
      simp [hgt]
  have hquad : r ^ (2 * (2 * d - 1)) * (effectiveQuadA d γ w xiVal r *
        ∑ m ∈ Finset.Icc 1 d, γ m * (Real.sin xiVal / r) ^ (2 * m) * windingK d m w) =
      ∑ k ∈ Finset.Icc 1 (2 * d), Real.sin xiVal ^ (2 * (k - 1)) *
        (∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
          if n + m = k then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0) *
        r ^ (2 * (2 * d - k)) := by
    rw [effectiveQuadA_apply, Finset.sum_mul_sum, Finset.mul_sum]
    have hterm : ∀ n ∈ Finset.Icc 1 d, ∀ m ∈ Finset.Icc 1 d,
        r ^ (2 * (2 * d - 1)) *
          ((γ n * (Real.sin xiVal / r) ^ (2 * (n - 1)) * windingK d (n - 1) w) *
            (γ m * (Real.sin xiVal / r) ^ (2 * m) * windingK d m w)) =
        ∑ k ∈ Finset.Icc 1 (2 * d),
          if n + m = k then
            Real.sin xiVal ^ (2 * (k - 1)) *
              (γ n * γ m * windingK d (n - 1) w * windingK d m w) * r ^ (2 * (2 * d - k))
          else 0 := fun n hn m hm ↦ by
      rw [Finset.mem_Icc] at hn hm
      have hmem : n + m ∈ Finset.Icc 1 (2 * d) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (n + m)]
      · simp only [↓reduceIte]
        have hrnm : r ^ (2 * (2 * d - 1)) =
            r ^ (2 * (n - 1)) * r ^ (2 * m) * r ^ (2 * (2 * d - (n + m))) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hsnm : Real.sin xiVal ^ (2 * (n + m - 1)) =
            Real.sin xiVal ^ (2 * (n - 1)) * Real.sin xiVal ^ (2 * m) := by
          rw [← pow_add]; congr 1; omega
        rw [div_pow, div_pow, hrnm, hsnm]
        have hn1 : r ^ (2 * (n - 1)) ≠ 0 := pow_ne_zero _ hr
        have hm1 : r ^ (2 * m) ≠ 0 := pow_ne_zero _ hr
        field_simp [hn1, hm1]
      · intro k _ hnk; simp [hnk.symm]
      · intro hk_abs; exact (hk_abs hmem).elim
    calc
      ∑ n ∈ Finset.Icc 1 d, r ^ (2 * (2 * d - 1)) *
          ∑ m ∈ Finset.Icc 1 d,
            (γ n * (Real.sin xiVal / r) ^ (2 * (n - 1)) * windingK d (n - 1) w) *
              (γ m * (Real.sin xiVal / r) ^ (2 * m) * windingK d m w) =
          ∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
            r ^ (2 * (2 * d - 1)) *
              ((γ n * (Real.sin xiVal / r) ^ (2 * (n - 1)) * windingK d (n - 1) w) *
                (γ m * (Real.sin xiVal / r) ^ (2 * m) * windingK d m w)) := by
        refine Finset.sum_congr rfl fun n _ ↦ Finset.mul_sum _ _ _
      _ = ∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d, ∑ k ∈ Finset.Icc 1 (2 * d),
            if n + m = k then
              Real.sin xiVal ^ (2 * (k - 1)) *
                (γ n * γ m * windingK d (n - 1) w * windingK d m w) * r ^ (2 * (2 * d - k))
            else 0 :=
        Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦ hterm n hn m hm
      _ = ∑ n ∈ Finset.Icc 1 d, ∑ k ∈ Finset.Icc 1 (2 * d), ∑ m ∈ Finset.Icc 1 d,
            if n + m = k then
              Real.sin xiVal ^ (2 * (k - 1)) *
                (γ n * γ m * windingK d (n - 1) w * windingK d m w) * r ^ (2 * (2 * d - k))
            else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 1 (2 * d), ∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
            if n + m = k then
              Real.sin xiVal ^ (2 * (k - 1)) *
                (γ n * γ m * windingK d (n - 1) w * windingK d m w) * r ^ (2 * (2 * d - k))
            else 0 :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> simp [mul_assoc]
  rw [bpsDiscriminantPoly_def, ← Polynomial.coe_evalRingHom r, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, sub_mul, Finset.sum_sub_distrib, hQ_sum]
  rw [effectiveQuadC_apply, mul_add, mul_sub, mul_add, hQ, hlin, hquad, ← Finset.sum_add_distrib]
  have hcomb : (∑ k ∈ Finset.Icc 1 (2 * d),
      Real.sin xiVal ^ (2 * (k - 1)) * bpsCoeff d γ₀ γ V w k * r ^ (2 * (2 * d - k))) =
      ∑ k ∈ Finset.Icc 1 (2 * d),
        (Real.sin xiVal ^ (2 * (k - 1)) *
            (if k ≤ d then γ₀ * γ k * V * windingK d (k - 1) w else 0) * r ^ (2 * (2 * d - k)) +
          Real.sin xiVal ^ (2 * (k - 1)) *
            (∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
              if n + m = k then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0) *
            r ^ (2 * (2 * d - k))) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [bpsCoeff_apply]; ring
  rw [hcomb]

/-- Coefficient extraction from eq. (216) on an interval `(a, b)` with `a < b` and
`sin xiVal ≠ 0`: all off-middle coefficients `bpsCoeff d γ₀ γ V w k` (`k ≠ d`, including `k = 1`)
vanish, and the `k = d` coefficient matches `QVal² / 4` (repaired eq. (220)–(222)). -/
theorem bpsCoeff_eq_zero_of_discriminant_eq_zero_on_Ioo {d : ℕ} (hd : 1 ≤ d)
    (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (w : Fin (d / 2) → ℤ) (QVal xiVal : ℝ)
    {a b : ℝ} (hab : a < b) (hsin : Real.sin xiVal ≠ 0)
    (hdisc : ∀ r ∈ Set.Ioo a b, r ≠ 0 →
      QVal ^ 2 / (4 * r ^ (2 * (d - 1))) -
        effectiveQuadA d γ w xiVal r * effectiveQuadC d γ₀ γ V w xiVal r = 0) :
    (∀ k ∈ (Finset.Icc 1 (2 * d)).erase d, bpsCoeff d γ₀ γ V w k = 0) ∧
      Real.sin xiVal ^ (2 * (d - 1)) * bpsCoeff d γ₀ γ V w d = QVal ^ 2 / 4 := by
  let P := bpsDiscriminantPoly d γ₀ γ V w QVal xiVal
  have hinf : ((Set.Ioo a b) \ {0}).Infinite :=
    (Set.Ioo_infinite hab).sdiff (Set.finite_singleton 0)
  have hroots : Set.Infinite { r : ℝ | P.IsRoot r } :=
    hinf.mono fun r hr ↦ by
      rw [Set.mem_sdiff, Set.mem_singleton_iff] at hr
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, ← bpsDiscriminant_mul_pow_eq_eval_poly hd _ _ _
        _ _ _ hr.2, hdisc r hr.1 hr.2, mul_zero]
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hroots
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [Finset.mem_erase] at hk
    have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff (2 * (2 * d - k))) hP0
    rw [coeff_bpsDiscriminantPoly _ _ _ _ _ _ _ hk.2, Polynomial.coeff_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk.1), zero_sub, neg_eq_zero, mul_eq_zero] at hcoeff
    exact hcoeff.resolve_left (pow_ne_zero _ hsin)
  · have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff (2 * (2 * d - d))) hP0
    rw [coeff_bpsDiscriminantPoly _ _ _ _ _ _ _ (Finset.mem_Icc.mpr ⟨hd, by omega⟩),
      Polynomial.coeff_zero, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), sub_eq_zero] at hcoeff
    exact hcoeff.symm

/-- For `2 ≤ d`, the `k = 1` equation omitted from eq. (220) forces `γ₀ * γ 1 * V = 0` directly
under the discriminant-vanishing hypothesis on `(a, b)`. -/
theorem bps_dim_ge_two_coeff_one_eq_zero {d : ℕ} (hd : 2 ≤ d) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (w : Fin (d / 2) → ℤ) (QVal xiVal : ℝ) {a b : ℝ} (hab : a < b) (hsin : Real.sin xiVal ≠ 0)
    (hdisc : ∀ r ∈ Set.Ioo a b, r ≠ 0 →
      QVal ^ 2 / (4 * r ^ (2 * (d - 1))) -
        effectiveQuadA d γ w xiVal r * effectiveQuadC d γ₀ γ V w xiVal r = 0) :
    γ₀ * γ 1 * V = 0 := by
  have h1 := (bpsCoeff_eq_zero_of_discriminant_eq_zero_on_Ioo (by omega : 1 ≤ d) γ₀ γ V w QVal
    xiVal hab hsin hdisc).1 1
    (Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
  rwa [bpsCoeff_one (by omega : 1 ≤ d)] at h1

/-! ### 3. Unconditional BPS Submodel Classification (eq. (220)–(223)) -/

/-- **Unconditional BPS submodel classification theorem**: for spatial dimension `2 ≤ d`,
nonzero winding numbers `∀ i, w i ≠ 0`, and arbitrary real couplings `γ : ℕ → ℝ` (with NO
positivity or same-sign assumptions), vanishing of `bpsCoeff d γ₀ γ V w k` for all
`k ∈ Icc 1 (2 * d)` with `k ≠ d` forces either:
1. the **First Submodel**: `∀ k ∈ Ico 1 d, γ k = 0`, or
2. the **Second Submodel**: `Even d ∧ γ₀ * V = 0 ∧ ∀ k ∈ Icc 1 d, k ≠ d / 2 → γ k = 0`. -/
theorem submodel_classification {d : ℕ} (hd : 2 ≤ d) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    {w : Fin (d / 2) → ℤ} (hw : ∀ i, w i ≠ 0)
    (hcoeff : ∀ k ∈ Finset.Icc 1 (2 * d), k ≠ d → bpsCoeff d γ₀ γ V w k = 0) :
    (∀ k ∈ Finset.Ico 1 d, γ k = 0) ∨
      (Even d ∧ γ₀ * V = 0 ∧ ∀ k ∈ Finset.Icc 1 d, k ≠ d / 2 → γ k = 0) := by
  by_cases hfirst : ∀ k ∈ Finset.Ico 1 d, γ k = 0
  · exact Or.inl hfirst
  · right
    let S : Finset ℕ := (Finset.Ico 1 d).filter (fun n ↦ γ n ≠ 0)
    have hS : S.Nonempty := by
      push Not at hfirst
      rcases hfirst with ⟨n, hn, hne⟩
      exact ⟨n, Finset.mem_filter.mpr ⟨hn, hne⟩⟩
    let p : ℕ := S.min' hS
    let q : ℕ := S.max' hS
    have hp_mem : p ∈ S := S.min'_mem hS
    have hq_mem : q ∈ S := S.max'_mem hS
    have hp_range := Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1
    have hq_range := Finset.mem_Ico.mp (Finset.mem_filter.mp hq_mem).1
    have hp_ne : γ p ≠ 0 := (Finset.mem_filter.mp hp_mem).2
    have hq_ne : γ q ≠ 0 := (Finset.mem_filter.mp hq_mem).2
    have hp_min : ∀ n ∈ Finset.Ico 1 d, γ n ≠ 0 → p ≤ n := fun n hn hne ↦
      S.min'_le n (Finset.mem_filter.mpr ⟨hn, hne⟩)
    have hq_max : ∀ n ∈ Finset.Ico 1 d, γ n ≠ 0 → n ≤ q := fun n hn hne ↦
      S.le_max' n (Finset.mem_filter.mpr ⟨hn, hne⟩)
    have hpq : p ≤ q := hp_min q (Finset.mem_Ico.mpr hq_range) hq_ne
    have hK_pos : ∀ n ≤ d - 1, 0 < windingK d n w := fun n hn ↦
      windingK_pos (by omega : 1 ≤ d) hn hw
    -- Step 1: `k = p` gives `γ₀ * V = 0`.
    have hγ₀V : γ₀ * V = 0 := by
      have hp_coeff := hcoeff p (Finset.mem_Icc.mpr ⟨hp_range.1, by omega⟩) (by omega)
      have hdouble0 : (∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
          if n + m = p then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun m hm ↦ by
          rw [Finset.mem_Icc] at hn hm
          split_ifs with hnm
          · have hγn : γ n = 0 := by
              by_contra hne
              have := hp_min n (Finset.mem_Ico.mpr ⟨hn.1, by omega⟩) hne
              omega
            simp [hγn]
          · rfl
      rw [bpsCoeff_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : p ≤ d) h),
        hdouble0, add_zero] at hp_coeff
      have hKp := (hK_pos (p - 1) (by omega)).ne'
      have hmul : (γ₀ * V) * (γ p * windingK d (p - 1) w) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hp_ne hKp)
    -- Step 2: `k = q + d` gives `γ d = 0` since `windingK d d w = 0`.
    have hγd : γ d = 0 := by
      have hd1 : 1 ≤ d := by omega
      have hqd_coeff := hcoeff (q + d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
      rw [bpsCoeff_apply, ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add] at hqd_coeff
      have hsingle : (∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
          if n + m = q + d then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0) =
          γ d * γ q * windingK d (d - 1) w * windingK d q w := by
        rw [Finset.sum_eq_single d]
        · rw [Finset.sum_eq_single q]
          · exact ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim
          · intro m hm hmq
            rw [Finset.mem_Icc] at hm
            exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hmq
          · intro hq; exact (hq (Finset.mem_Icc.mpr ⟨hq_range.1, by omega⟩)).elim
        · intro n hn hnd
          rw [Finset.mem_Icc] at hn
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          split_ifs with hnm
          · by_cases hmd : m = d
            · rw [hmd, windingK_top_eq_zero hd1 w, mul_zero]
            · have hγn : γ n = 0 := by
                by_contra hne
                have := hq_max n (Finset.mem_Ico.mpr ⟨hn.1, by omega⟩) hne
                omega
              simp [hγn]
          · rfl
        · intro hd_mem; exact (hd_mem (Finset.mem_Icc.mpr ⟨hd1, le_rfl⟩)).elim
      rw [hsingle] at hqd_coeff
      have hKd := (hK_pos (d - 1) le_rfl).ne'
      have hKq := (hK_pos q (by omega)).ne'
      have hmul : γ d * (γ q * windingK d (d - 1) w * windingK d q w) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero (mul_ne_zero hq_ne hKd) hKq)
    -- Step 3: `k = 2 * q` forces `2 * q ≤ d`.
    have h2q_le : 2 * q ≤ d := by
      by_contra hgt
      push Not at hgt
      have h2q_coeff := hcoeff (2 * q) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
      rw [bpsCoeff_apply, ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add] at h2q_coeff
      have hsingle : (∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
          if n + m = 2 * q then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0) =
          γ q * γ q * windingK d (q - 1) w * windingK d q w := by
        rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single q]
          · exact ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim
          · intro m hm hmq
            rw [Finset.mem_Icc] at hm
            exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hmq
          · intro hq; exact (hq (Finset.mem_Icc.mpr ⟨hq_range.1, by omega⟩)).elim
        · intro n hn hnq
          rw [Finset.mem_Icc] at hn
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          split_ifs with hnm
          · by_cases hnd : n = d
            · simp [hnd, hγd]
            · by_cases hmd : m = d
              · simp [hmd, hγd]
              · have hγ_zero : γ n = 0 ∨ γ m = 0 := by
                  by_contra hboth; push Not at hboth
                  have hn_le := hq_max n (Finset.mem_Ico.mpr ⟨hn.1, by omega⟩) hboth.1
                  have hm_le := hq_max m (Finset.mem_Ico.mpr ⟨hm.1, by omega⟩) hboth.2
                  omega
                rcases hγ_zero with h0 | h0 <;> simp [h0]
          · rfl
        · intro hq; exact (hq (Finset.mem_Icc.mpr ⟨hq_range.1, by omega⟩)).elim
      rw [hsingle] at h2q_coeff
      have hKq1 := (hK_pos (q - 1) (by omega)).ne'
      have hKq2 := (hK_pos q (by omega)).ne'
      have hmul : (γ q * γ q) * (windingK d (q - 1) w * windingK d q w) = 0 := by linarith
      have hqq : γ q * γ q = 0 := (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hKq1 hKq2)
      exact hq_ne (mul_self_eq_zero.mp hqq)
    -- Step 4: `k = 2 * p` forces `2 * p = d`.
    have h2p_eq : 2 * p = d := by
      by_contra hne
      have h2p_lt : 2 * p < d := by omega
      have h2p_coeff := hcoeff (2 * p) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
      rw [bpsCoeff_apply, ite_eq_left_iff.mpr (fun h ↦ absurd h2p_lt.le h),
        show γ₀ * γ (2 * p) * V * windingK d (2 * p - 1) w =
          (γ₀ * V) * (γ (2 * p) * windingK d (2 * p - 1) w) by ring,
        hγ₀V, zero_mul, zero_add] at h2p_coeff
      have hsingle : (∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
          if n + m = 2 * p then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0) =
          γ p * γ p * windingK d (p - 1) w * windingK d p w := by
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single p]
          · exact ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim
          · intro m hm hmp
            rw [Finset.mem_Icc] at hm
            exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hmp
          · intro hp; exact (hp (Finset.mem_Icc.mpr ⟨hp_range.1, by omega⟩)).elim
        · intro n hn hnp
          rw [Finset.mem_Icc] at hn
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          split_ifs with hnm
          · have hγ_zero : γ n = 0 ∨ γ m = 0 := by
              by_contra hboth; push Not at hboth
              have hn_ge := hp_min n (Finset.mem_Ico.mpr ⟨hn.1, by omega⟩) hboth.1
              have hm_ge := hp_min m (Finset.mem_Ico.mpr ⟨hm.1, by omega⟩) hboth.2
              omega
            rcases hγ_zero with h0 | h0 <;> simp [h0]
          · rfl
        · intro hp; exact (hp (Finset.mem_Icc.mpr ⟨hp_range.1, by omega⟩)).elim
      rw [hsingle] at h2p_coeff
      have hKp1 := (hK_pos (p - 1) (by omega)).ne'
      have hKp2 := (hK_pos p (by omega)).ne'
      have hmul : (γ p * γ p) * (windingK d (p - 1) w * windingK d p w) = 0 := by linarith
      have hpp : γ p * γ p = 0 := (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hKp1 hKp2)
      exact hp_ne (mul_self_eq_zero.mp hpp)
    -- Step 5: Assemble the Second Submodel conclusions.
    refine ⟨⟨p, by omega⟩, hγ₀V, fun k hk hkne ↦ ?_⟩
    rw [Finset.mem_Icc] at hk
    by_cases hkd : k = d
    · exact hkd ▸ hγd
    · by_contra hγk
      have hle := hp_min k (Finset.mem_Ico.mpr ⟨hk.1, by omega⟩) hγk
      have hge := hq_max k (Finset.mem_Ico.mpr ⟨hk.1, by omega⟩) hγk
      omega

/-- End-to-end classification starting directly from eq. (216) vanishing on an interval
`(a, b)` with `a < b` and `sin xiVal ≠ 0`. -/
theorem submodel_classification_of_discriminant_eq_zero_on_Ioo {d : ℕ} (hd : 2 ≤ d)
    (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) {w : Fin (d / 2) → ℤ} (hw : ∀ i, w i ≠ 0)
    (QVal xiVal : ℝ) {a b : ℝ} (hab : a < b) (hsin : Real.sin xiVal ≠ 0)
    (hdisc : ∀ r ∈ Set.Ioo a b, r ≠ 0 →
      QVal ^ 2 / (4 * r ^ (2 * (d - 1))) -
        effectiveQuadA d γ w xiVal r * effectiveQuadC d γ₀ γ V w xiVal r = 0) :
    (∀ k ∈ Finset.Ico 1 d, γ k = 0) ∨
      (Even d ∧ γ₀ * V = 0 ∧ ∀ k ∈ Finset.Icc 1 d, k ≠ d / 2 → γ k = 0) :=
  submodel_classification hd γ₀ γ V hw fun k hk hne ↦
    (bpsCoeff_eq_zero_of_discriminant_eq_zero_on_Ioo (by omega : 1 ≤ d) γ₀ γ V w QVal xiVal
      hab hsin hdisc).1 k (Finset.mem_erase.mpr ⟨hne, hk⟩)

/-! ### 4. Forward Consistency and Bogomolnyi Recovery -/

/-- Forward consistency of the First Submodel: when `1 ≤ d` and `∀ k ∈ Ico 1 d, γ k = 0`,
`effectiveQuadA` and `effectiveQuadC` collapse to their single top-order and potential terms, and
the discriminant eq. (216) vanishes whenever `QVal² / 4 = sin^{2(d-1)} ξ * γ₀ * γ d * K_{d-1} * V`.
-/
theorem firstSubmodel_discriminant_eq_zero {d : ℕ} (hd : 1 ≤ d) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (w : Fin (d / 2) → ℤ) (hγ : ∀ k ∈ Finset.Ico 1 d, γ k = 0) (QVal xiVal : ℝ)
    (hQ : QVal ^ 2 / 4 =
      Real.sin xiVal ^ (2 * (d - 1)) * (γ₀ * γ d * windingK d (d - 1) w * V))
    {r : ℝ} (hr : r ≠ 0) :
    effectiveQuadA d γ w xiVal r =
        γ d * (Real.sin xiVal / r) ^ (2 * (d - 1)) * windingK d (d - 1) w ∧
      effectiveQuadC d γ₀ γ V w xiVal r = γ₀ * V ∧
      QVal ^ 2 / (4 * r ^ (2 * (d - 1))) -
        effectiveQuadA d γ w xiVal r * effectiveQuadC d γ₀ γ V w xiVal r = 0 := by
  have hA : effectiveQuadA d γ w xiVal r =
      γ d * (Real.sin xiVal / r) ^ (2 * (d - 1)) * windingK d (d - 1) w := by
    rw [effectiveQuadA_apply, Finset.sum_eq_single d]
    · intro k hk hkd
      rw [Finset.mem_Icc] at hk
      rw [hγ k (Finset.mem_Ico.mpr ⟨hk.1, by omega⟩), zero_mul, zero_mul]
    · intro hd_abs; exact (hd_abs (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩)).elim
  have hC : effectiveQuadC d γ₀ γ V w xiVal r = γ₀ * V := by
    rw [effectiveQuadC_apply]
    have hsum0 : (∑ n ∈ Finset.Icc 1 d,
        γ n * (Real.sin xiVal / r) ^ (2 * n) * windingK d n w) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        by_cases hnd : n = d
        · subst hnd; rw [windingK_top_eq_zero hd w, mul_zero]
        · rw [hγ n (Finset.mem_Ico.mpr ⟨hn.1, by omega⟩), zero_mul, zero_mul]
    rw [hsum0, add_zero]
  refine ⟨hA, hC, ?_⟩
  rw [hA, hC, div_pow]
  have hne : r ^ (2 * (d - 1)) ≠ 0 := pow_ne_zero _ hr
  have hQ4 : QVal ^ 2 / (4 * r ^ (2 * (d - 1))) = (QVal ^ 2 / 4) / r ^ (2 * (d - 1)) := by ring
  rw [hQ4, hQ]
  field_simp [hne]; ring

/-- Recovery of the First Submodel Bogomolnyi equation (eq. (314)) from the unique root of the
effective BPS quadratic eq. (212). -/
theorem firstSubmodel_bogomolnyi_recovery {d : ℕ} (hd : 1 ≤ d) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀)
    (γ : ℕ → ℝ) (hγd : 0 < γ d) {V : ℝ} (hV : 0 ≤ V) {w : Fin (d / 2) → ℤ}
    (hw : ∀ i, w i ≠ 0) (hγ : ∀ k ∈ Finset.Ico 1 d, γ k = 0) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {ξ : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0) (hsin : Real.sin (ξ r) ≠ 0) :
    let B : ℝ := ∏ k : Fin (d / 2), (w k : ℝ)
    let Q : ℝ → ℝ := fun θ ↦ 2 * σ * B * Real.sin θ ^ (d - 1) * Real.sqrt (γ₀ * γ d * V)
    (effectiveQuadA d γ w (ξ r) r * deriv ξ r ^ 2 -
        (Q (ξ r) / r ^ (d - 1)) * deriv ξ r + effectiveQuadC d γ₀ γ V w (ξ r) r = 0) ↔
      B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r -
        σ * Real.sqrt (γ₀ / γ d) * Real.sqrt V = 0 := by
  intro B Q
  have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ Int.cast_ne_zero.mpr (hw i)
  have hK : windingK d (d - 1) w = B ^ 2 := by
    rw [windingK_pred_eq_prod_sq hd w, Finset.prod_pow]
  have hQsq : Q (ξ r) ^ 2 / 4 =
      Real.sin (ξ r) ^ (2 * (d - 1)) * (γ₀ * γ d * windingK d (d - 1) w * V) := by
    dsimp only [Q]
    have hnonneg : 0 ≤ γ₀ * γ d * V := mul_nonneg (mul_nonneg hγ₀ hγd.le) hV
    have hpow : (Real.sin (ξ r) ^ (d - 1)) ^ 2 = Real.sin (ξ r) ^ (2 * (d - 1)) := by
      rw [← pow_mul, mul_comm]
    calc
      (2 * σ * B * Real.sin (ξ r) ^ (d - 1) * Real.sqrt (γ₀ * γ d * V)) ^ 2 / 4 =
          σ ^ 2 * B ^ 2 * (Real.sin (ξ r) ^ (d - 1)) ^ 2 * (Real.sqrt (γ₀ * γ d * V)) ^ 2 := by
        ring
      _ = 1 * B ^ 2 * Real.sin (ξ r) ^ (2 * (d - 1)) * (γ₀ * γ d * V) := by
        rw [hσ, hpow, Real.sq_sqrt hnonneg]
      _ = Real.sin (ξ r) ^ (2 * (d - 1)) * (γ₀ * γ d * windingK d (d - 1) w * V) := by
        rw [hK]; ring
  have hdis := firstSubmodel_discriminant_eq_zero hd γ₀ γ V w hγ (Q (ξ r)) (ξ r) hQsq hr
  have hA_ne : effectiveQuadA d γ w (ξ r) r ≠ 0 := by
    rw [hdis.1, hK]
    exact mul_ne_zero (mul_ne_zero hγd.ne' (pow_ne_zero _ (div_ne_zero hsin hr)))
      (pow_ne_zero _ hB_ne)
  have hΔ : (Q (ξ r) / r ^ (d - 1)) ^ 2 -
      4 * effectiveQuadA d γ w (ξ r) r * effectiveQuadC d γ₀ γ V w (ξ r) r = 0 := by
    have h4 := hdis.2.2
    have hrpow : (r ^ (d - 1)) ^ 2 = r ^ (2 * (d - 1)) := by rw [← pow_mul, mul_comm]
    have hr_ne : r ^ (2 * (d - 1)) ≠ 0 := pow_ne_zero _ hr
    rw [div_pow, hrpow]; field_simp [hr_ne] at h4 ⊢; linarith
  rw [quadratic_eq_zero_unique_root hA_ne hΔ, hdis.1, hK]
  have hsr_ne : (Real.sin (ξ r) / r) ^ (d - 1) ≠ 0 := pow_ne_zero _ (div_ne_zero hsin hr)
  have hsqrt_id : Real.sqrt (γ₀ * γ d * V) / γ d = Real.sqrt (γ₀ / γ d) * Real.sqrt V := by
    rw [show γ₀ * γ d * V = (γ₀ * V) * γ d by ring,
      Real.sqrt_mul (mul_nonneg hγ₀ hV), Real.sqrt_mul hγ₀ V, Real.sqrt_div hγ₀ (γ d)]
    field_simp [(Real.sqrt_pos.mpr hγd).ne', hγd.ne']
    rw [Real.sq_sqrt hγd.le]
  have hroot_eq : (Q (ξ r) / r ^ (d - 1)) /
        (2 * (γ d * (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * B ^ 2)) =
      σ * Real.sqrt (γ₀ / γ d) * Real.sqrt V / (B * (Real.sin (ξ r) / r) ^ (d - 1)) := by
    dsimp only [Q]
    have hpow2 : (Real.sin (ξ r) / r) ^ (2 * (d - 1)) =
        (Real.sin (ξ r) / r) ^ (d - 1) * (Real.sin (ξ r) / r) ^ (d - 1) := by
      rw [← pow_add, two_mul]
    rw [hpow2, div_pow, mul_assoc σ (Real.sqrt (γ₀ / γ d)), ← hsqrt_id]
    have hr_ne : r ^ (d - 1) ≠ 0 := pow_ne_zero _ hr
    have hsin_ne : Real.sin (ξ r) ^ (d - 1) ≠ 0 := pow_ne_zero _ hsin
    field_simp [hγd.ne', hB_ne, hr_ne, hsin_ne]
  rw [hroot_eq, sub_eq_zero, eq_div_iff (mul_ne_zero hB_ne hsr_ne)]; ring_nf

/-- Forward consistency of the Second Submodel: when `2 ≤ d`, `Even d`, `γ₀ * V = 0`, and
`∀ k ∈ Icc 1 d, k ≠ d / 2 → γ k = 0`, `effectiveQuadA` and `effectiveQuadC` collapse to their
`k = d / 2` terms, and the discriminant eq. (216) vanishes whenever
`QVal² / 4 = γ_{d/2}² * K_{d/2 - 1} * K_{d/2} * sin^{2(d-1)} ξ`. -/
theorem secondSubmodel_discriminant_eq_zero {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (w : Fin (d / 2) → ℤ)
    (hγ₀V : γ₀ * V = 0) (hγ : ∀ k ∈ Finset.Icc 1 d, k ≠ d / 2 → γ k = 0)
    (QVal xiVal : ℝ)
    (hQ : QVal ^ 2 / 4 =
      γ (d / 2) ^ 2 * windingK d (d / 2 - 1) w * windingK d (d / 2) w *
        Real.sin xiVal ^ (2 * (d - 1)))
    {r : ℝ} (hr : r ≠ 0) :
    effectiveQuadA d γ w xiVal r =
        γ (d / 2) * (Real.sin xiVal / r) ^ (2 * (d / 2 - 1)) * windingK d (d / 2 - 1) w ∧
      effectiveQuadC d γ₀ γ V w xiVal r =
        γ (d / 2) * (Real.sin xiVal / r) ^ (2 * (d / 2)) * windingK d (d / 2) w ∧
      QVal ^ 2 / (4 * r ^ (2 * (d - 1))) -
        effectiveQuadA d γ w xiVal r * effectiveQuadC d γ₀ γ V w xiVal r = 0 := by
  obtain ⟨m, rfl⟩ := hd_even
  have hm1 : 1 ≤ m := by omega
  have hm_div : (m + m) / 2 = m := by omega
  have hA : effectiveQuadA (m + m) γ w xiVal r =
      γ m * (Real.sin xiVal / r) ^ (2 * (m - 1)) * windingK (m + m) (m - 1) w := by
    rw [effectiveQuadA_apply, Finset.sum_eq_single m]
    · intro k hk hkm
      rw [hγ k hk (by omega), zero_mul, zero_mul]
    · intro hm_abs; exact (hm_abs (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)).elim
  have hC : effectiveQuadC (m + m) γ₀ γ V w xiVal r =
      γ m * (Real.sin xiVal / r) ^ (2 * m) * windingK (m + m) m w := by
    rw [effectiveQuadC_apply, hγ₀V, zero_add, Finset.sum_eq_single m]
    · intro k hk hkm
      rw [hγ k hk (by omega), zero_mul, zero_mul]
    · intro hm_abs; exact (hm_abs (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)).elim
  rw [hm_div] at hQ ⊢
  refine ⟨hA, hC, ?_⟩
  rw [hA, hC, div_pow, div_pow]
  have hQ4 : QVal ^ 2 / (4 * r ^ (2 * (m + m - 1))) =
      (QVal ^ 2 / 4) / r ^ (2 * (m + m - 1)) := by ring
  have hsin_pow : Real.sin xiVal ^ (2 * (m + m - 1)) =
      Real.sin xiVal ^ (2 * (m - 1)) * Real.sin xiVal ^ (2 * m) := by
    rw [← pow_add]; congr 1; omega
  have hr_pow : r ^ (2 * (m + m - 1)) = r ^ (2 * (m - 1)) * r ^ (2 * m) := by
    rw [← pow_add]; congr 1; omega
  rw [hQ4, hQ, hsin_pow, hr_pow]
  have h1 : r ^ (2 * (m - 1)) ≠ 0 := pow_ne_zero _ hr
  have h2 : r ^ (2 * m) ≠ 0 := pow_ne_zero _ hr
  field_simp [h1, h2]; ring

/-- Recovery of the Second Submodel Bogomolnyi equation
`ξ'(r) + σ √(K_{d/2} / K_{d/2 - 1}) sin(ξ r) / r = 0` from the unique root of eq. (212). -/
theorem secondSubmodel_bogomolnyi_recovery {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (γ₀ : ℝ) (γ : ℕ → ℝ) (hγm : γ (d / 2) ≠ 0) (V : ℝ) {w : Fin (d / 2) → ℤ}
    (hw : ∀ i, w i ≠ 0) (hγ₀V : γ₀ * V = 0)
    (hγ : ∀ k ∈ Finset.Icc 1 d, k ≠ d / 2 → γ k = 0) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {ξ : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0) (hsin : Real.sin (ξ r) ≠ 0) :
    let m := d / 2
    let Q : ℝ → ℝ := fun θ ↦
      -2 * σ * γ m * Real.sqrt (windingK d (m - 1) w * windingK d m w) * Real.sin θ ^ (d - 1)
    (effectiveQuadA d γ w (ξ r) r * deriv ξ r ^ 2 -
        (Q (ξ r) / r ^ (d - 1)) * deriv ξ r + effectiveQuadC d γ₀ γ V w (ξ r) r = 0) ↔
      deriv ξ r + σ * Real.sqrt (windingK d m w / windingK d (m - 1) w) *
        (Real.sin (ξ r) / r) = 0 := by
  intro m Q
  have hγm' : γ m ≠ 0 := hγm
  have hm_eq : 2 * m = d := by obtain ⟨k, rfl⟩ := hd_even; dsimp [m]; omega
  have hm1 : 1 ≤ m := by omega
  have hK1_pos : 0 < windingK d (m - 1) w := windingK_pos (by omega : 1 ≤ d) (by omega) hw
  have hK2_pos : 0 < windingK d m w := windingK_pos (by omega : 1 ≤ d) (by omega) hw
  have hQsq : Q (ξ r) ^ 2 / 4 =
      γ m ^ 2 * windingK d (m - 1) w * windingK d m w * Real.sin (ξ r) ^ (2 * (d - 1)) := by
    dsimp only [Q]
    have hpow : (Real.sin (ξ r) ^ (d - 1)) ^ 2 = Real.sin (ξ r) ^ (2 * (d - 1)) := by
      rw [← pow_mul, mul_comm]
    calc
      (-2 * σ * γ m * Real.sqrt (windingK d (m - 1) w * windingK d m w) *
          Real.sin (ξ r) ^ (d - 1)) ^ 2 / 4 =
          σ ^ 2 * γ m ^ 2 * (Real.sqrt (windingK d (m - 1) w * windingK d m w)) ^ 2 *
            (Real.sin (ξ r) ^ (d - 1)) ^ 2 := by ring
      _ = _ := by
        rw [hσ, Real.sq_sqrt (mul_pos hK1_pos hK2_pos).le, hpow]; ring
  have hdis := secondSubmodel_discriminant_eq_zero hd hd_even γ₀ γ V w hγ₀V hγ
    (Q (ξ r)) (ξ r) hQsq hr
  have hA_ne : effectiveQuadA d γ w (ξ r) r ≠ 0 := by
    rw [hdis.1]
    exact mul_ne_zero (mul_ne_zero hγm' (pow_ne_zero _ (div_ne_zero hsin hr))) hK1_pos.ne'
  have hΔ : (Q (ξ r) / r ^ (d - 1)) ^ 2 -
      4 * effectiveQuadA d γ w (ξ r) r * effectiveQuadC d γ₀ γ V w (ξ r) r = 0 := by
    have h4 := hdis.2.2
    have hrpow : (r ^ (d - 1)) ^ 2 = r ^ (2 * (d - 1)) := by rw [← pow_mul, mul_comm]
    have hr_ne : r ^ (2 * (d - 1)) ≠ 0 := pow_ne_zero _ hr
    rw [div_pow, hrpow]; field_simp [hr_ne] at h4 ⊢; linarith
  rw [quadratic_eq_zero_unique_root hA_ne hΔ, hdis.1]
  have hsqrt_div :
      Real.sqrt (windingK d (m - 1) w * windingK d m w) / windingK d (m - 1) w =
        Real.sqrt (windingK d m w / windingK d (m - 1) w) := by
    rw [Real.sqrt_mul hK1_pos.le, Real.sqrt_div hK2_pos.le]
    have hK1_eq : windingK d (m - 1) w =
        Real.sqrt (windingK d (m - 1) w) * Real.sqrt (windingK d (m - 1) w) :=
      (Real.mul_self_sqrt hK1_pos.le).symm
    conv_lhs => rhs; rw [hK1_eq]
    field_simp [(Real.sqrt_pos.mpr hK1_pos).ne']
  have hpow_split : Real.sin (ξ r) ^ (d - 1) =
      Real.sin (ξ r) ^ (2 * (m - 1)) * Real.sin (ξ r) := by
    rw [← pow_succ]; congr 1; omega
  have hr_split : r ^ (d - 1) = r ^ (2 * (m - 1)) * r := by
    rw [← pow_succ]; congr 1; omega
  have hroot_eq : (Q (ξ r) / r ^ (d - 1)) /
        (2 * (γ m * (Real.sin (ξ r) / r) ^ (2 * (m - 1)) * windingK d (m - 1) w)) =
      -(σ * Real.sqrt (windingK d m w / windingK d (m - 1) w) * (Real.sin (ξ r) / r)) := by
    dsimp only [Q]
    rw [hpow_split, hr_split, div_pow]
    have hr1 : r ^ (2 * (m - 1)) ≠ 0 := pow_ne_zero _ hr
    have hsin1 : Real.sin (ξ r) ^ (2 * (m - 1)) ≠ 0 := pow_ne_zero _ hsin
    rw [← hsqrt_div]
    field_simp [hγm', hK1_pos.ne', hr, hr1, hsin1]
  rw [hroot_eq, eq_neg_iff_add_eq_zero]

/-! ### 5. Specialization to Spatial Dimension `d = 1` -/

/-- In spatial dimension `d = 1`, `bpsCoeff` has `k = 1` equal to `γ₀ * γ 1 * V`, `k = 2`
identically `0`, and no intermediate coupling constraints (`Finset.Ico 1 1 = ∅`). -/
theorem bpsCoeff_dim_one (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (w : Fin (1 / 2) → ℤ) :
    bpsCoeff 1 γ₀ γ V w 1 = γ₀ * γ 1 * V ∧
      bpsCoeff 1 γ₀ γ V w 2 = 0 ∧
      Finset.Ico 1 1 = ∅ := by
  refine ⟨bpsCoeff_one le_rfl γ₀ γ V w, ?_, Finset.Ico_self 1⟩
  rw [bpsCoeff_apply, ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add]
  have h11 : (Finset.Icc 1 1 : Finset ℕ) = {1} := rfl
  simp only [h11, Finset.sum_singleton, Nat.reduceAdd, ↓reduceIte,
    windingK_top_eq_zero le_rfl w, mul_zero]

/-- Forward consistency and Bogomolnyi recovery for `d = 1`, where every model `(γ₀, γ 1, V)`
is already a First Submodel with `A = γ 1` and `C = γ₀ * V`. -/
theorem firstSubmodel_dim_one_bogomolnyi_recovery {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀)
    (γ : ℕ → ℝ) (hγ1 : 0 < γ 1) {V : ℝ} (hV : 0 ≤ V) (w : Fin (1 / 2) → ℤ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (ξ : ℝ → ℝ) (r : ℝ) :
    let Q : ℝ → ℝ := fun _ ↦ 2 * σ * Real.sqrt (γ₀ * γ 1 * V)
    effectiveQuadA 1 γ w (ξ r) r = γ 1 ∧
      effectiveQuadC 1 γ₀ γ V w (ξ r) r = γ₀ * V ∧
      ((effectiveQuadA 1 γ w (ξ r) r * deriv ξ r ^ 2 -
          (Q (ξ r) / r ^ (1 - 1)) * deriv ξ r + effectiveQuadC 1 γ₀ γ V w (ξ r) r = 0) ↔
        deriv ξ r - σ * Real.sqrt (γ₀ / γ 1) * Real.sqrt V = 0) := by
  intro Q
  have h11 : (Finset.Icc 1 1 : Finset ℕ) = {1} := rfl
  have hA : effectiveQuadA 1 γ w (ξ r) r = γ 1 := by
    simp only [effectiveQuadA_apply, h11, Finset.sum_singleton, Nat.sub_self, mul_zero, pow_zero,
      mul_one, windingK_zero]
  have hC : effectiveQuadC 1 γ₀ γ V w (ξ r) r = γ₀ * V := by
    simp only [effectiveQuadC_apply, h11, Finset.sum_singleton, windingK_top_eq_zero le_rfl w,
      mul_zero, add_zero]
  refine ⟨hA, hC, ?_⟩
  have hΔ : (Q (ξ r) / r ^ (1 - 1)) ^ 2 -
      4 * effectiveQuadA 1 γ w (ξ r) r * effectiveQuadC 1 γ₀ γ V w (ξ r) r = 0 := by
    dsimp only [Q]
    rw [hA, hC, Nat.sub_self, pow_zero, div_one]
    have hsq : (2 * σ * Real.sqrt (γ₀ * γ 1 * V)) ^ 2 =
        4 * σ ^ 2 * Real.sqrt (γ₀ * γ 1 * V) ^ 2 := by ring
    rw [hsq, hσ, Real.sq_sqrt (mul_nonneg (mul_nonneg hγ₀ hγ1.le) hV)]
    ring
  have hA_ne : effectiveQuadA 1 γ w (ξ r) r ≠ 0 := by rw [hA]; exact hγ1.ne'
  rw [quadratic_eq_zero_unique_root hA_ne hΔ, hA]
  have hsqrt_id : Real.sqrt (γ₀ * γ 1 * V) / γ 1 = Real.sqrt (γ₀ / γ 1) * Real.sqrt V := by
    rw [show γ₀ * γ 1 * V = (γ₀ * V) * γ 1 by ring,
      Real.sqrt_mul (mul_nonneg hγ₀ hV), Real.sqrt_mul hγ₀ V, Real.sqrt_div hγ₀ (γ 1)]
    field_simp [(Real.sqrt_pos.mpr hγ1).ne', hγ1.ne']
    rw [Real.sq_sqrt hγ1.le]
  dsimp only [Q]
  rw [Nat.sub_self, pow_zero, div_one,
    show 2 * σ * Real.sqrt (γ₀ * γ 1 * V) / (2 * γ 1) =
      σ * (Real.sqrt (γ₀ * γ 1 * V) / γ 1) by ring,
    hsqrt_id, sub_eq_zero, mul_assoc]

end Papers.arxiv_2108_08694
