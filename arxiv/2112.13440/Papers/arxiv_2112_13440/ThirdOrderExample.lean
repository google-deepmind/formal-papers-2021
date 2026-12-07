module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege Coban, Ilmar Gahramanov, Dilara Kosva,
   "Variational symmetries of Lagrangian systems with higher-order derivatives",
   arXiv:2112.13440 (v2), https://arxiv.org/abs/2112.13440, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04241-5. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13440.HighOrder

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Third-Order Lagrangian Example (Section 5)

Section 5 of Coban–Gahramanov–Kosva (`varsym.tex:481–519`, `arXiv:2112.13440v2`): third-order
Lagrangian $L = \dddot{x}^2 / 2$, sixth-order EL $x^{(6)} = 0$, 9-parameter symmetry family,
conserved integrals $I_1,\dots,I_9$, Erratum 6 (non-conservation of literal $I_4$), conservation
of repaired integrals, and joint non-vacuity. The necessity classification is proved in
`ThirdOrderClassification`.

## Main declarations

* `thirdOrderLagrangian`, `eulerLagrangeHigh_thirdOrderLagrangian`,
  `isEulerLagrangeOn_thirdOrderLagrangian_iff`.
* `thirdOrderZeta`, `thirdOrderEta`, `thirdOrderGauge`,
  `variationalSymmetryLHS_thirdOrderLagrangian`, `variationalSymmetryCondHigh_thirdOrderFamily`.
* `thirdOrderIntegral1`..`thirdOrderIntegral9`, `thirdOrderIntegral4Lit`,
  `thirdOrderIntegral4Lit_not_conserved`, `conservedChargeHigh_thirdOrderFamily`,
  `thirdOrderIntegral1_const`..`thirdOrderIntegral9_const`, `thirdOrder_nonvacuity_witness`.

## Source correspondence & errata

* `varsym.tex:481–516`: Lagrangian `(483)`, EL `(487)`, symmetry `(491),(497),(503)`, `I₁..I₉`
  `(507)–(515)`. Erratum 6 (`varsym.tex:510`): `I₄` has `+ 20 \dddot{x} t^2` instead of `t^3`
  (`thirdOrderIntegral4Lit_not_conserved` vs `thirdOrderIntegral4_const`).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_13440

private lemma hasDerivAt_iter {k m : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f t) (hm : k + 1 ≤ m) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv_of_contDiffAt
    (hf.of_le (by exact_mod_cast hm))).hasDerivAt

private lemma contDiffAt_curve1D_iff {m : WithTop ℕ∞} {x : ℝ → ℝ} {t : ℝ} :
    ContDiffAt ℝ m (curve1D x) t ↔ ContDiffAt ℝ m x t :=
  ⟨fun h ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.contDiffAt.comp
      t h).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (curve1D_apply x s 0).symm),
    contDiffAt_curve1D⟩

private lemma id_derivs (t : ℝ) : deriv (id : ℝ → ℝ) t = 1 ∧
    iteratedDeriv 2 (id : ℝ → ℝ) t = 0 ∧ iteratedDeriv 3 (id : ℝ → ℝ) t = 0 := by
  have h1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun s ↦ (hasDerivAt_id s).deriv
  have h2 : iteratedDeriv 2 (id : ℝ → ℝ) = 0 := funext fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]; simp
  have h3 : iteratedDeriv 3 (id : ℝ → ℝ) = 0 := funext fun s ↦ by
    rw [iteratedDeriv_succ, h2]; simp
  exact ⟨congrFun h1 t, congrFun h2 t, congrFun h3 t⟩

private lemma iter2_mul {f g : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t)
    (hg : ContDiffAt ℝ 2 g t) : iteratedDeriv 2 (fun s ↦ f s * g s) t =
      f t * iteratedDeriv 2 g t + 2 * deriv f t * deriv g t + iteratedDeriv 2 f t * g t := by
  have hm := iteratedDeriv_fun_mul (n := 2) hf hg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hm
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
    Nat.choose_one_right, Nat.reduceSub, iteratedDeriv_one, Nat.choose_self, Nat.sub_self] at hm
  rw [hm]; norm_num

private lemma iter3_mul {f g : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 3 f t)
    (hg : ContDiffAt ℝ 3 g t) : iteratedDeriv 3 (fun s ↦ f s * g s) t =
      f t * iteratedDeriv 3 g t + 3 * deriv f t * iteratedDeriv 2 g t +
        3 * iteratedDeriv 2 f t * deriv g t + iteratedDeriv 3 f t * g t := by
  have hm := iteratedDeriv_fun_mul (n := 3) hf hg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hm
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
    Nat.choose_one_right, Nat.reduceSub, iteratedDeriv_one, Nat.choose_self, Nat.sub_self,
    Nat.choose_succ_self_right] at hm
  rw [hm]; norm_num

private def poly5 (a₅ a₄ a₃ a₂ a₁ a₀ t : ℝ) : ℝ :=
  a₅ * t ^ 5 + a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀
private lemma contDiff_poly5 (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    ContDiff ℝ ⊤ (poly5 a₅ a₄ a₃ a₂ a₁ a₀) := by
  change ContDiff ℝ ⊤ (fun t ↦ a₅ * t ^ 5 + a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀)
  fun_prop
private lemma poly5_hasDerivAt (a₅ a₄ a₃ a₂ a₁ a₀ t : ℝ) :
    HasDerivAt (poly5 a₅ a₄ a₃ a₂ a₁ a₀)
      (poly5 0 (5 * a₅) (4 * a₄) (3 * a₃) (2 * a₂) a₁ t) t :=
  (((((((hasDerivAt_pow 5 t).const_mul a₅).add ((hasDerivAt_pow 4 t).const_mul a₄)).add
    ((hasDerivAt_pow 3 t).const_mul a₃)).add ((hasDerivAt_pow 2 t).const_mul a₂)).add
    ((hasDerivAt_id' t).const_mul a₁)).add_const a₀).congr_deriv (by simp only [poly5]; ring)
private lemma poly5_deriv (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    deriv (poly5 a₅ a₄ a₃ a₂ a₁ a₀) = poly5 0 (5 * a₅) (4 * a₄) (3 * a₃) (2 * a₂) a₁ :=
  funext fun t ↦ (poly5_hasDerivAt a₅ a₄ a₃ a₂ a₁ a₀ t).deriv
private lemma poly5_iter2 (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    iteratedDeriv 2 (poly5 a₅ a₄ a₃ a₂ a₁ a₀) =
      poly5 0 0 (20 * a₅) (12 * a₄) (6 * a₃) (2 * a₂) := funext fun t ↦ by
  rw [iteratedDeriv_succ, iteratedDeriv_one, poly5_deriv, poly5_deriv]; simp only [poly5]; ring
private lemma poly5_iter3 (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    iteratedDeriv 3 (poly5 a₅ a₄ a₃ a₂ a₁ a₀) = poly5 0 0 0 (60 * a₅) (24 * a₄) (6 * a₃) :=
  funext fun t ↦ by rw [iteratedDeriv_succ, poly5_iter2, poly5_deriv]; simp only [poly5]; ring
private lemma poly5_iter4 (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    iteratedDeriv 4 (poly5 a₅ a₄ a₃ a₂ a₁ a₀) = poly5 0 0 0 0 (120 * a₅) (24 * a₄) :=
  funext fun t ↦ by rw [iteratedDeriv_succ, poly5_iter3, poly5_deriv]; simp only [poly5]; ring
private lemma poly5_iter5 (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    iteratedDeriv 5 (poly5 a₅ a₄ a₃ a₂ a₁ a₀) = poly5 0 0 0 0 0 (120 * a₅) :=
  funext fun t ↦ by rw [iteratedDeriv_succ, poly5_iter4, poly5_deriv]; simp only [poly5]; ring

/-! ### 1. Third-Order Lagrangian and Sixth-Order Euler–Lagrange Equation -/

section ThirdOrderEL

/-- Third-order Lagrangian `L(x, x', x'', x'''; t) = x'''^2 / 2`. -/
noncomputable def thirdOrderLagrangian (J : Fin 4 → Fin 1 → ℝ) (_ : ℝ) : ℝ := J 3 0 ^ 2 / 2
/-- Definitional unfolding of `thirdOrderLagrangian`. -/
theorem thirdOrderLagrangian_def :
    thirdOrderLagrangian = fun (J : Fin 4 → Fin 1 → ℝ) (_ : ℝ) ↦ J 3 0 ^ 2 / 2 := (rfl)
/-- Pointwise evaluation of `thirdOrderLagrangian`. -/
@[simp] theorem thirdOrderLagrangian_apply (J : Fin 4 → Fin 1 → ℝ) (t : ℝ) :
    thirdOrderLagrangian J t = J 3 0 ^ 2 / 2 := (rfl)
/-- Smoothness of `thirdOrderLagrangian`. -/
theorem contDiff_thirdOrderLagrangian : ContDiff ℝ ⊤ (Function.uncurry thirdOrderLagrangian) := by
  simp only [Function.uncurry_def, thirdOrderLagrangian_apply]; fun_prop
/-- Zeroth jet partial derivative of `thirdOrderLagrangian`. -/
@[simp] theorem jetPartial_thirdOrderLagrangian_zero (J : Fin 4 → Fin 1 → ℝ) (t : ℝ) :
    jetPartial thirdOrderLagrangian 0 0 J t = 0 := by simp [jetPartial_def, patchJet_apply]
/-- First jet partial derivative of `thirdOrderLagrangian`. -/
@[simp] theorem jetPartial_thirdOrderLagrangian_one (J : Fin 4 → Fin 1 → ℝ) (t : ℝ) :
    jetPartial thirdOrderLagrangian 1 0 J t = 0 := by simp [jetPartial_def, patchJet_apply]
/-- Second jet partial derivative of `thirdOrderLagrangian`. -/
@[simp] theorem jetPartial_thirdOrderLagrangian_two (J : Fin 4 → Fin 1 → ℝ) (t : ℝ) :
    jetPartial thirdOrderLagrangian 2 0 J t = 0 := by simp [jetPartial_def, patchJet_apply]
/-- Third jet partial derivative of `thirdOrderLagrangian`. -/
@[simp] theorem jetPartial_thirdOrderLagrangian_three (J : Fin 4 → Fin 1 → ℝ) (t : ℝ) :
    jetPartial thirdOrderLagrangian 3 0 J t = J 3 0 := by
  simp only [jetPartial_def, thirdOrderLagrangian_apply, patchJet_apply, and_self, ↓reduceIte]
  exact (((hasDerivAt_pow 2 (J 3 0)).div_const 2).deriv).trans (by ring)
/-- Explicit time partial derivative of `thirdOrderLagrangian`. -/
@[simp] theorem timePartial_thirdOrderLagrangian (J : Fin 4 → Fin 1 → ℝ) (t : ℝ) :
    timePartial thirdOrderLagrangian J t = 0 := by simp [timePartial_def]

/-- Third-order Euler–Lagrange expression for `thirdOrderLagrangian` along a 1D curve `x`. -/
theorem eulerLagrangeHigh_thirdOrderLagrangian (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrangeHigh 3 thirdOrderLagrangian (curve1D x) t 0 = -iteratedDeriv 6 x t := by
  rw [eulerLagrangeHigh_def, Fin.sum_univ_four]
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [show (fun s ↦ jetPartial thirdOrderLagrangian 0 0 (jetVec 3 (curve1D x) s) s) = 0 from
      funext fun s ↦ jetPartial_thirdOrderLagrangian_zero _ s,
    show (fun s ↦ jetPartial thirdOrderLagrangian 1 0 (jetVec 3 (curve1D x) s) s) = 0 from
      funext fun s ↦ jetPartial_thirdOrderLagrangian_one _ s,
    show (fun s ↦ jetPartial thirdOrderLagrangian 2 0 (jetVec 3 (curve1D x) s) s) = 0 from
      funext fun s ↦ jetPartial_thirdOrderLagrangian_two _ s,
    show (fun s ↦ jetPartial thirdOrderLagrangian 3 0 (jetVec 3 (curve1D x) s) s) =
      iteratedDeriv 3 x from funext fun s ↦ by
        rw [jetPartial_thirdOrderLagrangian_three, jetVec_apply]; simp [curve1D_apply]]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, iteratedDeriv_zero, Pi.zero_apply,
    mul_zero, zero_add]
  have i1 : iteratedDeriv 1 (0 : ℝ → ℝ) t = 0 := by simp
  have i2 : iteratedDeriv 2 (0 : ℝ → ℝ) t = 0 := by rw [iteratedDeriv_succ]; simp
  have i6 : iteratedDeriv 3 (iteratedDeriv 3 x) t = iteratedDeriv 6 x t := by
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  rw [i1, i2, i6]; ring

/-- Characterization of `C^6` Euler–Lagrange solutions for `thirdOrderLagrangian` on `I`. -/
theorem isEulerLagrangeOn_thirdOrderLagrangian_iff (I : Set ℝ) (x : ℝ → ℝ) :
    IsEulerLagrangeOn 3 thirdOrderLagrangian I (curve1D x) ↔
      (∀ t ∈ I, ContDiffAt ℝ 6 x t) ∧ ∀ t ∈ I, iteratedDeriv 6 x t = 0 := by
  rw [isEulerLagrangeOn_iff]
  refine ⟨fun ⟨hr, hel⟩ ↦ ⟨fun t ht ↦ by simpa using contDiffAt_curve1D_iff.mp (hr t ht),
      fun t ht ↦ by have h := hel t ht 0; rwa [eulerLagrangeHigh_thirdOrderLagrangian,
        neg_eq_zero] at h⟩,
    fun ⟨hr, hel⟩ ↦ ⟨fun t ht ↦ by simpa using contDiffAt_curve1D (hr t ht), fun t ht i ↦ by
      fin_cases i; dsimp; rw [eulerLagrangeHigh_thirdOrderLagrangian, hel t ht, neg_zero]⟩⟩

end ThirdOrderEL

/-! ### 2. 9-Parameter Variational Symmetry Family and Classification -/

section ThirdOrderSymmetry

/-- Time generator `ζ` of the 9-parameter symmetry family. -/
def thirdOrderZeta (c₁ c₂ c₃ : ℝ) : (Fin 1 → ℝ) → ℝ → ℝ := fun _ t ↦ c₁ * t ^ 2 + c₂ * t + c₃
/-- Definitional unfolding of `thirdOrderZeta`. -/
theorem thirdOrderZeta_def (c₁ c₂ c₃ : ℝ) :
    thirdOrderZeta c₁ c₂ c₃ = fun (_ : Fin 1 → ℝ) (t : ℝ) ↦ c₁ * t ^ 2 + c₂ * t + c₃ := (rfl)
/-- Pointwise evaluation of `thirdOrderZeta`. -/
@[simp] theorem thirdOrderZeta_apply (c₁ c₂ c₃ : ℝ) (q : Fin 1 → ℝ) (t : ℝ) :
    thirdOrderZeta c₁ c₂ c₃ q t = c₁ * t ^ 2 + c₂ * t + c₃ := (rfl)

/-- Space generator `η` of the 9-parameter symmetry family. -/
noncomputable def thirdOrderEta (c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ) :
    (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun q t _ ↦
  5 * c₁ * q 0 * t + (5 / 2 : ℝ) * c₂ * q 0 + c₄ * t ^ 5 + c₅ * t ^ 4 + c₆ * t ^ 3 +
    c₇ * t ^ 2 + c₈ * t + c₉
/-- Definitional unfolding of `thirdOrderEta`. -/
theorem thirdOrderEta_def (c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ) :
    thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉ = fun (q : Fin 1 → ℝ) (t : ℝ) (_ : Fin 1) ↦
      5 * c₁ * q 0 * t + (5 / 2 : ℝ) * c₂ * q 0 + c₄ * t ^ 5 + c₅ * t ^ 4 + c₆ * t ^ 3 +
        c₇ * t ^ 2 + c₈ * t + c₉ := (rfl)
/-- Pointwise evaluation of `thirdOrderEta`. -/
@[simp] theorem thirdOrderEta_apply (c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ) (q : Fin 1 → ℝ) (t : ℝ)
    (i : Fin 1) : thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉ q t i = 5 * c₁ * q 0 * t +
      (5 / 2 : ℝ) * c₂ * q 0 + c₄ * t ^ 5 + c₅ * t ^ 4 + c₆ * t ^ 3 + c₇ * t ^ 2 + c₈ * t + c₉ :=
  (rfl)

/-- Gauge function `G` of the 9-parameter symmetry family (up to an additive constant). -/
noncomputable def thirdOrderGauge (c₁ c₄ c₅ c₆ : ℝ) : (Fin 3 → Fin 1 → ℝ) → ℝ → ℝ := fun J t ↦
  c₁ * (9 / 2 : ℝ) * J 2 0 ^ 2 + c₄ * (60 * J 2 0 * t ^ 2 - 120 * J 1 0 * t + 120 * J 0 0) +
    c₅ * (24 * J 2 0 * t - 24 * J 1 0) + c₆ * 6 * J 2 0
/-- Definitional unfolding of `thirdOrderGauge`. -/
theorem thirdOrderGauge_def (c₁ c₄ c₅ c₆ : ℝ) : thirdOrderGauge c₁ c₄ c₅ c₆ =
    fun (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) ↦ c₁ * (9 / 2 : ℝ) * J 2 0 ^ 2 +
      c₄ * (60 * J 2 0 * t ^ 2 - 120 * J 1 0 * t + 120 * J 0 0) +
      c₅ * (24 * J 2 0 * t - 24 * J 1 0) + c₆ * 6 * J 2 0 := (rfl)
/-- Pointwise evaluation of `thirdOrderGauge`. -/
@[simp] theorem thirdOrderGauge_apply (c₁ c₄ c₅ c₆ : ℝ) (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    thirdOrderGauge c₁ c₄ c₅ c₆ J t = c₁ * (9 / 2 : ℝ) * J 2 0 ^ 2 +
      c₄ * (60 * J 2 0 * t ^ 2 - 120 * J 1 0 * t + 120 * J 0 0) +
      c₅ * (24 * J 2 0 * t - 24 * J 1 0) + c₆ * 6 * J 2 0 := (rfl)

private lemma contDiff_thirdOrderZeta (c₁ c₂ c₃ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (thirdOrderZeta c₁ c₂ c₃)) := by
  simp only [Function.uncurry_def, thirdOrderZeta_apply]; fun_prop

private lemma contDiff_thirdOrderEta (c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry fun q s ↦ thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉ q s) :=
  contDiff_pi.2 fun _ ↦ by simp only [Function.uncurry_def, thirdOrderEta_apply]; fun_prop

/-- Exact variational symmetry left-hand side for `thirdOrderLagrangian` along a 1D curve `x`. -/
theorem variationalSymmetryLHS_thirdOrderLagrangian
    (η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)) (ζ : (Fin 1 → ℝ) → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    variationalSymmetryLHS 3 thirdOrderLagrangian η ζ (curve1D x) t =
      iteratedDeriv 3 x t * prolongationHigh 3 η ζ (curve1D x) t 0 +
        iteratedDeriv 3 x t ^ 2 / 2 * deriv (fun s ↦ ζ (curve1D x s) s) t := by
  rw [variationalSymmetryLHS_def, Fin.sum_univ_one, Fin.sum_univ_four]
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, jetPartial_thirdOrderLagrangian_zero,
    jetPartial_thirdOrderLagrangian_one, jetPartial_thirdOrderLagrangian_two,
    jetPartial_thirdOrderLagrangian_three, timePartial_thirdOrderLagrangian,
    thirdOrderLagrangian_apply, zero_mul, add_zero, zero_add]
  simp [jetVec_apply, curve1D_apply]

private lemma prolongation3_eq {η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)}
    {ζ : (Fin 1 → ℝ) → ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hη : ContDiffAt ℝ 3 (Function.uncurry fun q s ↦ η q s) (curve1D x t, t))
    (hζ : ContDiffAt ℝ 3 (Function.uncurry ζ) (curve1D x t, t)) (hx : ContDiffAt ℝ 4 x t) :
    prolongationHigh 3 η ζ (curve1D x) t 0 = iteratedDeriv 3 (fun s ↦ η (curve1D x s) s 0) t -
      3 * iteratedDeriv 3 x t * deriv (fun s ↦ ζ (curve1D x s) s) t -
      3 * iteratedDeriv 2 x t * iteratedDeriv 2 (fun s ↦ ζ (curve1D x s) s) t -
      deriv x t * iteratedDeriv 3 (fun s ↦ ζ (curve1D x s) s) t := by
  have hcx3 : ContDiffAt ℝ 3 (curve1D x) t := (contDiffAt_curve1D hx).of_le (by norm_num)
  have hηc : ContDiffAt ℝ 3 (fun s ↦ η (curve1D x s) s 0) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.contDiffAt.comp t
      (hη.comp₂ hcx3 contDiffAt_id)
  have hζc : ContDiffAt ℝ 3 (fun s ↦ ζ (curve1D x s) s) t := hζ.comp₂ hcx3 contDiffAt_id
  have hdx : ContDiffAt ℝ 3 (deriv x) t := by
    simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv_of_add (k := 1) (m := 3) hx
  have hevo : (fun s ↦ evoChar η ζ (curve1D x) s 0) =
      fun s ↦ η (curve1D x s) s 0 - deriv x s * ζ (curve1D x s) s :=
    funext fun s ↦ by simp [evoChar_def, curve1D_apply]
  have hd : deriv (deriv x) t = iteratedDeriv 2 x t := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have h2 : iteratedDeriv 2 (deriv x) t = iteratedDeriv 3 x t :=
    congrFun (iteratedDeriv_succ' (n := 2) (f := x)).symm t
  have h3 : iteratedDeriv 3 (deriv x) t = iteratedDeriv 4 x t :=
    congrFun (iteratedDeriv_succ' (n := 3) (f := x)).symm t
  have h4 : iteratedDeriv 4 (fun s ↦ curve1D x s 0) t = iteratedDeriv 4 x t := by
    simp [curve1D_apply]
  rw [prolongationHigh_def, hevo, iteratedDeriv_fun_sub hηc (hdx.mul hζc), iter3_mul hdx hζc,
    hd, h2, h3, h4]; ring

/-- Expanded variational symmetry left-hand side for `thirdOrderLagrangian` under `C³` `η, ζ` and
`C⁴` `x`. -/
theorem variationalSymmetryLHS_thirdOrderLagrangian_of_contDiffAt
    {η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)} {ζ : (Fin 1 → ℝ) → ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hη : ContDiffAt ℝ 3 (Function.uncurry fun q s ↦ η q s) (curve1D x t, t))
    (hζ : ContDiffAt ℝ 3 (Function.uncurry ζ) (curve1D x t, t)) (hx : ContDiffAt ℝ 4 x t) :
    variationalSymmetryLHS 3 thirdOrderLagrangian η ζ (curve1D x) t =
      iteratedDeriv 3 x t * (iteratedDeriv 3 (fun s ↦ η (curve1D x s) s 0) t -
        3 * iteratedDeriv 2 x t * iteratedDeriv 2 (fun s ↦ ζ (curve1D x s) s) t -
        deriv x t * iteratedDeriv 3 (fun s ↦ ζ (curve1D x s) s) t) -
        5 / 2 * iteratedDeriv 3 x t ^ 2 * deriv (fun s ↦ ζ (curve1D x s) s) t := by
  rw [variationalSymmetryLHS_thirdOrderLagrangian, prolongation3_eq hη hζ hx]; ring

/-- Sufficiency: the 9-parameter family satisfies `VariationalSymmetryCondHigh 3` along any
`C⁴` curve `x`. -/
theorem variationalSymmetryCondHigh_thirdOrderFamily (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ)
    (I : Set ℝ) {x : ℝ → ℝ} (hx : ∀ t ∈ I, ContDiffAt ℝ 4 x t) :
    VariationalSymmetryCondHigh 3 thirdOrderLagrangian
      (thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉) (thirdOrderZeta c₁ c₂ c₃)
      (fun J t ↦ thirdOrderGauge c₁ c₄ c₅ c₆ J t + c₀) I (curve1D x) := by
  rw [variationalSymmetryCondHigh_iff]; intro t ht; have hxt := hx t ht
  have hx3 : ContDiffAt ℝ 3 x t := hxt.of_le (by norm_num)
  rw [variationalSymmetryLHS_thirdOrderLagrangian_of_contDiffAt
    ((contDiff_thirdOrderEta _ _ _ _ _ _ _ _).contDiffAt.of_le le_top)
    ((contDiff_thirdOrderZeta _ _ _).contDiffAt.of_le le_top) hxt]
  have hζf : (fun s ↦ thirdOrderZeta c₁ c₂ c₃ (curve1D x s) s) = poly5 0 0 0 c₁ c₂ c₃ :=
    funext fun s ↦ by simp [poly5]
  obtain ⟨hid1, hid2, hid3⟩ := id_derivs t
  have hxs3 : iteratedDeriv 3 (fun s ↦ x s * s) t =
      t * iteratedDeriv 3 x t + 3 * iteratedDeriv 2 x t := by
    have hm := iter3_mul hx3 (contDiffAt_id (x := t)); simp only [id_eq] at hm
    rw [hm, hid1, hid2, hid3]; ring
  have hηf : (fun s ↦ thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉ (curve1D x s) s 0) = fun s ↦
      5 * c₁ * (x s * s) + (5 / 2 : ℝ) * c₂ * x s + poly5 c₄ c₅ c₆ c₇ c₈ c₉ s :=
    funext fun s ↦ by simp [thirdOrderEta_apply, poly5, curve1D_apply]; ring
  have hη3 : iteratedDeriv 3 (fun s ↦ thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉ (curve1D x s) s 0) t
      = 5 * c₁ * (t * iteratedDeriv 3 x t + 3 * iteratedDeriv 2 x t) +
        (5 / 2 : ℝ) * c₂ * iteratedDeriv 3 x t + poly5 0 0 0 (60 * c₄) (24 * c₅) (6 * c₆) t := by
    have cd1 : ContDiffAt ℝ 3 (fun s ↦ 5 * c₁ * (x s * s)) t :=
      contDiffAt_const.mul (hx3.mul contDiffAt_id)
    have cd2 : ContDiffAt ℝ 3 (fun s ↦ (5 / 2 : ℝ) * c₂ * x s) t := contDiffAt_const.mul hx3
    rw [hηf, iteratedDeriv_fun_add (cd1.add cd2) ((contDiff_poly5 _ _ _ _ _ _).contDiffAt.of_le
      le_top), iteratedDeriv_fun_add cd1 cd2, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, hxs3, poly5_iter3]
  have hx0 := (hxt.differentiableAt (by norm_num)).hasDerivAt
  have hx1 : HasDerivAt (deriv x) (iteratedDeriv 2 x t) t := by
    simpa only [iteratedDeriv_one] using hasDerivAt_iter (k := 1) hxt (by norm_num)
  have hx2 := hasDerivAt_iter (k := 2) hxt (by norm_num)
  have hG_eq : (fun s ↦ thirdOrderGauge c₁ c₄ c₅ c₆ (jetTrunc 3 (jetVec 3 (curve1D x) s)) s + c₀)
      = fun s ↦ c₁ * (9 / 2 : ℝ) * iteratedDeriv 2 x s ^ 2 +
        c₄ * (60 * iteratedDeriv 2 x s * s ^ 2 - 120 * deriv x s * s + 120 * x s) +
        c₅ * (24 * iteratedDeriv 2 x s * s - 24 * deriv x s) +
          c₆ * 6 * iteratedDeriv 2 x s + c₀ :=
    funext fun s ↦ by simp [thirdOrderGauge_apply, jetTrunc_apply, jetVec_apply, curve1D_apply]
  have hGd : HasDerivAt (fun s ↦ thirdOrderGauge c₁ c₄ c₅ c₆
      (jetTrunc 3 (jetVec 3 (curve1D x) s)) s + c₀)
      (9 * c₁ * iteratedDeriv 2 x t * iteratedDeriv 3 x t +
        (60 * c₄ * t ^ 2 + 24 * c₅ * t + 6 * c₆) * iteratedDeriv 3 x t) t := by
    rw [hG_eq]
    have t1 := ((hasDerivAt_pow 2 (iteratedDeriv 2 x t)).comp t hx2).const_mul (c₁ * (9 / 2 : ℝ))
    have t2 := ((((hx2.const_mul 60).fun_mul (hasDerivAt_pow 2 t)).fun_sub
      ((hx1.const_mul 120).fun_mul (hasDerivAt_id' t))).fun_add (hx0.const_mul 120)).const_mul c₄
    have t3 := (((hx2.const_mul 24).fun_mul (hasDerivAt_id' t)).fun_sub
      (hx1.const_mul 24)).const_mul c₅
    exact (((t1.fun_add t2).fun_add t3).fun_add (hx2.const_mul (c₆ * 6))).add_const
      c₀ |>.congr_deriv (by norm_num; ring)
  rw [hGd.deriv, hζf, poly5_deriv, poly5_iter2, poly5_iter3, hη3]
  simp only [poly5]; ring

end ThirdOrderSymmetry

/-! ### 3. Nine Conserved Integrals and Erratum 6 Disproof -/

section ThirdOrderIntegrals

/-- First integral of motion `I₁`. -/
noncomputable def thirdOrderIntegral1 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(9 / 2 : ℝ) * iteratedDeriv 2 x t ^ 2 + 8 * deriv x t * iteratedDeriv 3 x t -
    5 * x t * iteratedDeriv 4 x t + (iteratedDeriv 2 x t * iteratedDeriv 3 x t -
      3 * deriv x t * iteratedDeriv 4 x t + 5 * x t * iteratedDeriv 5 x t) * t +
    (-(iteratedDeriv 3 x t ^ 2 / 2) + iteratedDeriv 2 x t * iteratedDeriv 4 x t -
      deriv x t * iteratedDeriv 5 x t) * t ^ 2
/-- Definitional unfolding of `thirdOrderIntegral1`. -/
theorem thirdOrderIntegral1_def : thirdOrderIntegral1 = fun x t ↦
    -(9 / 2 : ℝ) * iteratedDeriv 2 x t ^ 2 + 8 * deriv x t * iteratedDeriv 3 x t -
      5 * x t * iteratedDeriv 4 x t + (iteratedDeriv 2 x t * iteratedDeriv 3 x t -
        3 * deriv x t * iteratedDeriv 4 x t + 5 * x t * iteratedDeriv 5 x t) * t +
      (-(iteratedDeriv 3 x t ^ 2 / 2) + iteratedDeriv 2 x t * iteratedDeriv 4 x t -
        deriv x t * iteratedDeriv 5 x t) * t ^ 2 := (rfl)
/-- Pointwise evaluation of `thirdOrderIntegral1`. -/
@[simp] theorem thirdOrderIntegral1_apply (x : ℝ → ℝ) (t : ℝ) : thirdOrderIntegral1 x t =
    -(9 / 2 : ℝ) * iteratedDeriv 2 x t ^ 2 + 8 * deriv x t * iteratedDeriv 3 x t -
      5 * x t * iteratedDeriv 4 x t + (iteratedDeriv 2 x t * iteratedDeriv 3 x t -
        3 * deriv x t * iteratedDeriv 4 x t + 5 * x t * iteratedDeriv 5 x t) * t +
      (-(iteratedDeriv 3 x t ^ 2 / 2) + iteratedDeriv 2 x t * iteratedDeriv 4 x t -
        deriv x t * iteratedDeriv 5 x t) * t ^ 2 := (rfl)

/-- Second integral of motion `I₂`. -/
noncomputable def thirdOrderIntegral2 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 x t * iteratedDeriv 3 x t - 3 * deriv x t * iteratedDeriv 4 x t +
    5 * x t * iteratedDeriv 5 x t + (2 * iteratedDeriv 2 x t * iteratedDeriv 4 x t -
      2 * deriv x t * iteratedDeriv 5 x t - iteratedDeriv 3 x t ^ 2) * t
/-- Definitional unfolding of `thirdOrderIntegral2`. -/
theorem thirdOrderIntegral2_def : thirdOrderIntegral2 = fun x t ↦
    iteratedDeriv 2 x t * iteratedDeriv 3 x t - 3 * deriv x t * iteratedDeriv 4 x t +
      5 * x t * iteratedDeriv 5 x t + (2 * iteratedDeriv 2 x t * iteratedDeriv 4 x t -
        2 * deriv x t * iteratedDeriv 5 x t - iteratedDeriv 3 x t ^ 2) * t := (rfl)
/-- Pointwise evaluation of `thirdOrderIntegral2`. -/
@[simp] theorem thirdOrderIntegral2_apply (x : ℝ → ℝ) (t : ℝ) : thirdOrderIntegral2 x t =
    iteratedDeriv 2 x t * iteratedDeriv 3 x t - 3 * deriv x t * iteratedDeriv 4 x t +
      5 * x t * iteratedDeriv 5 x t + (2 * iteratedDeriv 2 x t * iteratedDeriv 4 x t -
        2 * deriv x t * iteratedDeriv 5 x t - iteratedDeriv 3 x t ^ 2) * t := (rfl)

/-- Third integral of motion `I₃`. -/
noncomputable def thirdOrderIntegral3 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(iteratedDeriv 3 x t ^ 2) + 2 * iteratedDeriv 2 x t * iteratedDeriv 4 x t -
    2 * deriv x t * iteratedDeriv 5 x t
/-- Definitional unfolding of `thirdOrderIntegral3`. -/
theorem thirdOrderIntegral3_def : thirdOrderIntegral3 = fun x t ↦ -(iteratedDeriv 3 x t ^ 2) +
    2 * iteratedDeriv 2 x t * iteratedDeriv 4 x t - 2 * deriv x t * iteratedDeriv 5 x t := (rfl)
/-- Pointwise evaluation of `thirdOrderIntegral3`. -/
@[simp] theorem thirdOrderIntegral3_apply (x : ℝ → ℝ) (t : ℝ) : thirdOrderIntegral3 x t =
    -(iteratedDeriv 3 x t ^ 2) + 2 * iteratedDeriv 2 x t * iteratedDeriv 4 x t -
      2 * deriv x t * iteratedDeriv 5 x t := (rfl)

/-- Literal printed fourth integral containing the `t^2` exponent typo. -/
noncomputable def thirdOrderIntegral4Lit (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  -120 * x t + 120 * deriv x t * t - 60 * iteratedDeriv 2 x t * t ^ 2 +
    20 * iteratedDeriv 3 x t * t ^ 2 - 5 * iteratedDeriv 4 x t * t ^ 4 +
    iteratedDeriv 5 x t * t ^ 5
/-- Definitional unfolding of `thirdOrderIntegral4Lit`. -/
theorem thirdOrderIntegral4Lit_def : thirdOrderIntegral4Lit = fun x t ↦ -120 * x t +
    120 * deriv x t * t - 60 * iteratedDeriv 2 x t * t ^ 2 + 20 * iteratedDeriv 3 x t * t ^ 2 -
      5 * iteratedDeriv 4 x t * t ^ 4 + iteratedDeriv 5 x t * t ^ 5 := (rfl)
/-- Pointwise evaluation of `thirdOrderIntegral4Lit`. -/
@[simp] theorem thirdOrderIntegral4Lit_apply (x : ℝ → ℝ) (t : ℝ) : thirdOrderIntegral4Lit x t =
    -120 * x t + 120 * deriv x t * t - 60 * iteratedDeriv 2 x t * t ^ 2 +
      20 * iteratedDeriv 3 x t * t ^ 2 - 5 * iteratedDeriv 4 x t * t ^ 4 +
      iteratedDeriv 5 x t * t ^ 5 := (rfl)

/-- Repaired fourth integral of motion `I₄` with `+ 20 x''' t^3`. -/
noncomputable def thirdOrderIntegral4 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  -120 * x t + 120 * deriv x t * t - 60 * iteratedDeriv 2 x t * t ^ 2 +
    20 * iteratedDeriv 3 x t * t ^ 3 - 5 * iteratedDeriv 4 x t * t ^ 4 +
    iteratedDeriv 5 x t * t ^ 5
/-- Definitional unfolding of `thirdOrderIntegral4`. -/
theorem thirdOrderIntegral4_def : thirdOrderIntegral4 = fun x t ↦
    -120 * x t + 120 * deriv x t * t - 60 * iteratedDeriv 2 x t * t ^ 2 +
      20 * iteratedDeriv 3 x t * t ^ 3 - 5 * iteratedDeriv 4 x t * t ^ 4 +
      iteratedDeriv 5 x t * t ^ 5 := (rfl)
/-- Pointwise evaluation of `thirdOrderIntegral4`. -/
@[simp] theorem thirdOrderIntegral4_apply (x : ℝ → ℝ) (t : ℝ) : thirdOrderIntegral4 x t =
    -120 * x t + 120 * deriv x t * t - 60 * iteratedDeriv 2 x t * t ^ 2 +
      20 * iteratedDeriv 3 x t * t ^ 3 - 5 * iteratedDeriv 4 x t * t ^ 4 +
      iteratedDeriv 5 x t * t ^ 5 := (rfl)

/-- Fifth integral of motion `I₅`. -/
noncomputable def thirdOrderIntegral5 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  24 * deriv x t - 24 * iteratedDeriv 2 x t * t + 12 * iteratedDeriv 3 x t * t ^ 2 -
    4 * iteratedDeriv 4 x t * t ^ 3 + iteratedDeriv 5 x t * t ^ 4
/-- Definitional unfolding of `thirdOrderIntegral5`. -/
theorem thirdOrderIntegral5_def : thirdOrderIntegral5 = fun x t ↦ 24 * deriv x t -
    24 * iteratedDeriv 2 x t * t + 12 * iteratedDeriv 3 x t * t ^ 2 -
      4 * iteratedDeriv 4 x t * t ^ 3 + iteratedDeriv 5 x t * t ^ 4 := (rfl)
/-- Pointwise evaluation of `thirdOrderIntegral5`. -/
@[simp] theorem thirdOrderIntegral5_apply (x : ℝ → ℝ) (t : ℝ) : thirdOrderIntegral5 x t =
    24 * deriv x t - 24 * iteratedDeriv 2 x t * t + 12 * iteratedDeriv 3 x t * t ^ 2 -
      4 * iteratedDeriv 4 x t * t ^ 3 + iteratedDeriv 5 x t * t ^ 4 := (rfl)

/-- Sixth integral of motion `I₆`. -/
noncomputable def thirdOrderIntegral6 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  -6 * iteratedDeriv 2 x t + 6 * iteratedDeriv 3 x t * t - 3 * iteratedDeriv 4 x t * t ^ 2 +
    iteratedDeriv 5 x t * t ^ 3
/-- Definitional unfolding of `thirdOrderIntegral6`. -/
theorem thirdOrderIntegral6_def : thirdOrderIntegral6 = fun x t ↦ -6 * iteratedDeriv 2 x t +
    6 * iteratedDeriv 3 x t * t - 3 * iteratedDeriv 4 x t * t ^ 2 +
      iteratedDeriv 5 x t * t ^ 3 := (rfl)
/-- Pointwise evaluation of `thirdOrderIntegral6`. -/
@[simp] theorem thirdOrderIntegral6_apply (x : ℝ → ℝ) (t : ℝ) : thirdOrderIntegral6 x t =
    -6 * iteratedDeriv 2 x t + 6 * iteratedDeriv 3 x t * t - 3 * iteratedDeriv 4 x t * t ^ 2 +
      iteratedDeriv 5 x t * t ^ 3 := (rfl)

/-- Seventh integral of motion `I₇`. -/
noncomputable def thirdOrderIntegral7 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * iteratedDeriv 3 x t - 2 * iteratedDeriv 4 x t * t + iteratedDeriv 5 x t * t ^ 2
/-- Definitional unfolding of `thirdOrderIntegral7`. -/
theorem thirdOrderIntegral7_def : thirdOrderIntegral7 = fun x t ↦
    2 * iteratedDeriv 3 x t - 2 * iteratedDeriv 4 x t * t + iteratedDeriv 5 x t * t ^ 2 := (rfl)
/-- Pointwise evaluation of `thirdOrderIntegral7`. -/
@[simp] theorem thirdOrderIntegral7_apply (x : ℝ → ℝ) (t : ℝ) : thirdOrderIntegral7 x t =
    2 * iteratedDeriv 3 x t - 2 * iteratedDeriv 4 x t * t + iteratedDeriv 5 x t * t ^ 2 := (rfl)

/-- Eighth integral of motion `I₈`. -/
noncomputable def thirdOrderIntegral8 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  -iteratedDeriv 4 x t + iteratedDeriv 5 x t * t
/-- Definitional unfolding of `thirdOrderIntegral8`. -/
theorem thirdOrderIntegral8_def :
    thirdOrderIntegral8 = fun x t ↦ -iteratedDeriv 4 x t + iteratedDeriv 5 x t * t := (rfl)
/-- Pointwise evaluation of `thirdOrderIntegral8`. -/
@[simp] theorem thirdOrderIntegral8_apply (x : ℝ → ℝ) (t : ℝ) :
    thirdOrderIntegral8 x t = -iteratedDeriv 4 x t + iteratedDeriv 5 x t * t := (rfl)

/-- Ninth integral of motion `I₉`. -/
noncomputable def thirdOrderIntegral9 (x : ℝ → ℝ) (t : ℝ) : ℝ := iteratedDeriv 5 x t
/-- Definitional unfolding of `thirdOrderIntegral9`. -/
theorem thirdOrderIntegral9_def : thirdOrderIntegral9 = fun x t ↦ iteratedDeriv 5 x t := (rfl)
/-- Pointwise evaluation of `thirdOrderIntegral9`. -/
@[simp] theorem thirdOrderIntegral9_apply (x : ℝ → ℝ) (t : ℝ) :
    thirdOrderIntegral9 x t = iteratedDeriv 5 x t := (rfl)

/-- Disproof of conservation for the literal printed fourth integral along `x(t) = t^3 / 6`. -/
theorem thirdOrderIntegral4Lit_not_conserved : ∃ x : ℝ → ℝ, ContDiff ℝ ⊤ x ∧
    IsEulerLagrangeOn 3 thirdOrderLagrangian Set.univ (curve1D x) ∧
    thirdOrderIntegral4Lit x 2 ≠ thirdOrderIntegral4Lit x 0 := by
  let x : ℝ → ℝ := fun t ↦ t ^ 3 / 6
  have hx_cd : ContDiff ℝ ⊤ x := by fun_prop
  have hd1 : deriv x = fun t ↦ t ^ 2 / 2 := funext fun t ↦
    ((hasDerivAt_pow 3 t).div_const 6).deriv.trans (by ring)
  have hd2 : iteratedDeriv 2 x = fun t ↦ t := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact ((hasDerivAt_pow 2 t).div_const 2).deriv.trans (by ring)
  have hd3 : iteratedDeriv 3 x = fun _ ↦ 1 := funext fun t ↦ by
    rw [iteratedDeriv_succ, hd2]; exact (hasDerivAt_id' t).deriv
  have hd4 : iteratedDeriv 4 x = 0 := funext fun t ↦ by rw [iteratedDeriv_succ, hd3]; simp
  have hd5 : iteratedDeriv 5 x = 0 := funext fun t ↦ by rw [iteratedDeriv_succ, hd4]; simp
  have hd6 : iteratedDeriv 6 x = 0 := funext fun t ↦ by rw [iteratedDeriv_succ, hd5]; simp
  refine ⟨x, hx_cd, (isEulerLagrangeOn_thirdOrderLagrangian_iff Set.univ x).mpr
    ⟨fun t _ ↦ hx_cd.contDiffAt.of_le le_top, fun t _ ↦ congrFun hd6 t⟩, ?_⟩
  simp only [thirdOrderIntegral4Lit_apply, x, hd1, hd2, hd3, hd4, hd5, Pi.zero_apply]; norm_num

/-- Exact evaluation of `conservedChargeHigh 3` for the 9-parameter symmetry family. -/
theorem conservedChargeHigh_thirdOrderFamily
    (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ) {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 5 x t) :
    conservedChargeHigh 3 thirdOrderLagrangian
      (thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉) (thirdOrderZeta c₁ c₂ c₃)
      (fun J s ↦ thirdOrderGauge c₁ c₄ c₅ c₆ J s + c₀) (curve1D x) t =
      c₁ * thirdOrderIntegral1 x t + (c₂ / 2) * thirdOrderIntegral2 x t +
        (c₃ / 2) * thirdOrderIntegral3 x t + c₄ * thirdOrderIntegral4 x t +
        c₅ * thirdOrderIntegral5 x t + c₆ * thirdOrderIntegral6 x t +
        c₇ * thirdOrderIntegral7 x t + c₈ * thirdOrderIntegral8 x t +
        c₉ * thirdOrderIntegral9 x t - c₀ := by
  rw [conservedChargeHigh_def, Fin.sum_univ_one, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have hk0 : (∑ j : Fin 1, (-1 : ℝ) ^ (j.1 + 1) *
      iteratedDeriv (0 - j.1) (fun s ↦ evoChar (thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉)
        (thirdOrderZeta c₁ c₂ c₃) (curve1D x) s 0) t *
      iteratedDeriv j.1 (fun s ↦ jetPartial thirdOrderLagrangian (0 : Fin 3).succ 0
        (jetVec 3 (curve1D x) s) s) t) = 0 := by simp
  have hk1 : (∑ j : Fin 2, (-1 : ℝ) ^ (j.1 + 1) *
      iteratedDeriv (1 - j.1) (fun s ↦ evoChar (thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉)
        (thirdOrderZeta c₁ c₂ c₃) (curve1D x) s 0) t *
      iteratedDeriv j.1 (fun s ↦ jetPartial thirdOrderLagrangian (1 : Fin 3).succ 0
        (jetVec 3 (curve1D x) s) s) t) = 0 := by simp
  rw [hk0, hk1, zero_add, zero_add, Fin.sum_univ_three]
  have hjp3 : (fun s ↦ jetPartial thirdOrderLagrangian (2 : Fin 3).succ 0
      (jetVec 3 (curve1D x) s) s) = iteratedDeriv 3 x := funext fun s ↦ by
    rw [show (2 : Fin 3).succ = (3 : Fin 4) from rfl, jetPartial_thirdOrderLagrangian_three,
      jetVec_apply]; simp [curve1D_apply]
  have hj1 : iteratedDeriv 1 (iteratedDeriv 3 x) t = iteratedDeriv 4 x t := by
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  have hj2 : iteratedDeriv 2 (iteratedDeriv 3 x) t = iteratedDeriv 5 x t := by
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  let w : ℝ → ℝ := fun s ↦
    evoChar (thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉) (thirdOrderZeta c₁ c₂ c₃) (curve1D x) s 0
  have hw_eq : w = fun s ↦ 5 * c₁ * (x s * s) + (5 / 2 : ℝ) * c₂ * x s +
      poly5 c₄ c₅ c₆ c₇ c₈ c₉ s - deriv x s * poly5 0 0 0 c₁ c₂ c₃ s := funext fun s ↦ by
    simp only [w, evoChar_def, thirdOrderEta_apply, thirdOrderZeta_apply, curve1D_apply, poly5]
    ring
  have hx2_cd : ContDiffAt ℝ 2 x t := hx.of_le (by norm_num)
  have hdx2_cd : ContDiffAt ℝ 2 (deriv x) t := by
    simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv_of_add (k := 1) (m := 2)
      (hx.of_le (by norm_num))
  have hx0 := (hx2_cd.differentiableAt (by norm_num)).hasDerivAt
  have hx1 : HasDerivAt (deriv x) (iteratedDeriv 2 x t) t := by
    simpa only [iteratedDeriv_one] using hasDerivAt_iter (k := 1) hx (by norm_num)
  have hw_d1 : deriv w t = 5 * c₁ * (deriv x t * t + x t) + (5 / 2 : ℝ) * c₂ * deriv x t +
      poly5 0 (5 * c₄) (4 * c₅) (3 * c₆) (2 * c₇) c₈ t - (iteratedDeriv 2 x t * poly5 0 0 0 c₁ c₂
        c₃ t + deriv x t * poly5 0 0 0 0 (2 * c₁) c₂ t) := by
    rw [hw_eq]
    have d1 := (hx0.fun_mul (hasDerivAt_id' t)).const_mul (5 * c₁)
    exact ((((d1.fun_add (hx0.const_mul ((5 / 2 : ℝ) * c₂))).fun_add
      (poly5_hasDerivAt c₄ c₅ c₆ c₇ c₈ c₉ t)).fun_sub
      (hx1.fun_mul (poly5_hasDerivAt 0 0 0 c₁ c₂ c₃ t))).deriv).trans
      (by simp only [poly5]; ring)
  obtain ⟨hid1, hid2, _⟩ := id_derivs t
  have hw_d2 : iteratedDeriv 2 w t = 5 * c₁ * (iteratedDeriv 2 x t * t + 2 * deriv x t) +
      (5 / 2 : ℝ) * c₂ * iteratedDeriv 2 x t +
      poly5 0 0 (20 * c₄) (12 * c₅) (6 * c₆) (2 * c₇) t - (iteratedDeriv 3 x t * poly5 0 0 0 c₁ c₂
        c₃ t + 2 * iteratedDeriv 2 x t * poly5 0 0 0 0 (2 * c₁) c₂ t +
        deriv x t * poly5 0 0 0 0 0 (2 * c₁) t) := by
    have cd1 : ContDiffAt ℝ 2 (fun s ↦ 5 * c₁ * (x s * s)) t :=
      contDiffAt_const.mul (hx2_cd.mul contDiffAt_id)
    have cd2 : ContDiffAt ℝ 2 (fun s ↦ (5 / 2 : ℝ) * c₂ * x s) t := contDiffAt_const.mul hx2_cd
    have cd3 : ContDiffAt ℝ 2 (poly5 c₄ c₅ c₆ c₇ c₈ c₉) t :=
      (contDiff_poly5 c₄ c₅ c₆ c₇ c₈ c₉).contDiffAt.of_le le_top
    have cd4 : ContDiffAt ℝ 2 (fun s ↦ deriv x s * poly5 0 0 0 c₁ c₂ c₃ s) t :=
      hdx2_cd.mul ((contDiff_poly5 0 0 0 c₁ c₂ c₃).contDiffAt.of_le le_top)
    have hxs2 : iteratedDeriv 2 (fun s ↦ x s * s) t =
        iteratedDeriv 2 x t * t + 2 * deriv x t := by
      have hm := iter2_mul hx2_cd (contDiffAt_id (x := t))
      simp only [id_eq] at hm; rw [hm, hid1, hid2]; ring
    have hd_prod : iteratedDeriv 2 (fun s ↦ deriv x s * poly5 0 0 0 c₁ c₂ c₃ s) t =
        iteratedDeriv 3 x t * poly5 0 0 0 c₁ c₂ c₃ t + 2 * iteratedDeriv 2 x t * poly5 0 0 0 0
          (2 * c₁) c₂ t + deriv x t * poly5 0 0 0 0 0 (2 * c₁) t := by
      have hm := iter2_mul hdx2_cd ((contDiff_poly5 0 0 0 c₁ c₂ c₃).contDiffAt.of_le le_top)
      rw [hm, show deriv (deriv x) t = iteratedDeriv 2 x t by simp [iteratedDeriv_succ],
        congrFun (iteratedDeriv_succ' (n := 2) (f := x)).symm t, poly5_deriv, poly5_iter2]
      simp only [poly5]; ring
    rw [hw_eq, iteratedDeriv_fun_sub ((cd1.add cd2).add cd3) cd4,
      iteratedDeriv_fun_add (cd1.add cd2) cd3, iteratedDeriv_fun_add cd1 cd2,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hxs2, poly5_iter2, hd_prod]
  have hw0 : w t = 5 * c₁ * (x t * t) + (5 / 2 : ℝ) * c₂ * x t +
      poly5 c₄ c₅ c₆ c₇ c₈ c₉ t - deriv x t * poly5 0 0 0 c₁ c₂ c₃ t := congrFun hw_eq t
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceSub, Nat.zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, hjp3, hj1, hj2]
  rw [show (fun s ↦ evoChar (thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉)
      (thirdOrderZeta c₁ c₂ c₃) (curve1D x) s 0) = w from rfl,
    show evoChar (thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉)
      (thirdOrderZeta c₁ c₂ c₃) (curve1D x) t 0 = w t from rfl, hw0, hw_d1, hw_d2]
  simp only [thirdOrderZeta_apply, thirdOrderLagrangian_apply, thirdOrderGauge_apply,
    jetTrunc_apply, jetVec_apply, curve1D_apply, poly5, thirdOrderIntegral1_apply,
    thirdOrderIntegral2_apply, thirdOrderIntegral3_apply, thirdOrderIntegral4_apply,
    thirdOrderIntegral5_apply, thirdOrderIntegral6_apply, thirdOrderIntegral7_apply,
    thirdOrderIntegral8_apply, thirdOrderIntegral9_apply]
  norm_num; ring

private lemma thirdOrderIntegral_family_const
    (c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ) {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → ℝ} (hEL : IsEulerLagrangeOn 3 thirdOrderLagrangian I (curve1D x))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    c₁ * thirdOrderIntegral1 x t₁ + (c₂ / 2) * thirdOrderIntegral2 x t₁ +
      (c₃ / 2) * thirdOrderIntegral3 x t₁ + c₄ * thirdOrderIntegral4 x t₁ +
      c₅ * thirdOrderIntegral5 x t₁ + c₆ * thirdOrderIntegral6 x t₁ +
      c₇ * thirdOrderIntegral7 x t₁ + c₈ * thirdOrderIntegral8 x t₁ +
      c₉ * thirdOrderIntegral9 x t₁ =
    c₁ * thirdOrderIntegral1 x t₂ + (c₂ / 2) * thirdOrderIntegral2 x t₂ +
      (c₃ / 2) * thirdOrderIntegral3 x t₂ + c₄ * thirdOrderIntegral4 x t₂ +
      c₅ * thirdOrderIntegral5 x t₂ + c₆ * thirdOrderIntegral6 x t₂ +
      c₇ * thirdOrderIntegral7 x t₂ + c₈ * thirdOrderIntegral8 x t₂ +
      c₉ * thirdOrderIntegral9 x t₂ := by
  have hx := ((isEulerLagrangeOn_thirdOrderLagrangian_iff I x).mp hEL).1
  have hG_cd : ContDiff ℝ ⊤ (Function.uncurry (thirdOrderGauge c₁ c₄ c₅ c₆)) := by
    simp only [Function.uncurry_def, thirdOrderGauge_apply]; fun_prop
  have hSym : VariationalSymmetryCondHigh 3 thirdOrderLagrangian
      (thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉) (thirdOrderZeta c₁ c₂ c₃)
      (fun J t ↦ thirdOrderGauge c₁ c₄ c₅ c₆ J t) I (curve1D x) := by
    simpa only [add_zero] using variationalSymmetryCondHigh_thirdOrderFamily
      0 c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ I (fun t ht ↦ (hx t ht).of_le (by norm_num))
  have hconst := conservedChargeHigh_const hI hIc hEL hSym
    (fun _ _ ↦ contDiff_thirdOrderLagrangian.contDiffAt.of_le le_top)
    (fun _ _ ↦ (contDiff_thirdOrderEta _ _ _ _ _ _ _ _).contDiffAt.of_le le_top)
    (fun _ _ ↦ (contDiff_thirdOrderZeta _ _ _).contDiffAt.of_le le_top)
    (fun _ _ ↦ hG_cd.contDiffAt.of_le le_top) ht₁ ht₂
  have hc1 := conservedChargeHigh_thirdOrderFamily 0 c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉
    ((hx t₁ ht₁).of_le (by norm_num))
  have hc2 := conservedChargeHigh_thirdOrderFamily 0 c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉
    ((hx t₂ ht₂).of_le (by norm_num))
  simp only [add_zero, sub_zero] at hc1 hc2; rwa [hc1, hc2] at hconst

/-- Conservation of `thirdOrderIntegral1` along any `C^6` Euler–Lagrange solution. -/
theorem thirdOrderIntegral1_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → ℝ} (hEL : IsEulerLagrangeOn 3 thirdOrderLagrangian I (curve1D x)) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : thirdOrderIntegral1 x t₁ = thirdOrderIntegral1 x t₂ := by
  simpa using thirdOrderIntegral_family_const 1 0 0 0 0 0 0 0 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `thirdOrderIntegral2` along any `C^6` Euler–Lagrange solution. -/
theorem thirdOrderIntegral2_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → ℝ} (hEL : IsEulerLagrangeOn 3 thirdOrderLagrangian I (curve1D x)) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : thirdOrderIntegral2 x t₁ = thirdOrderIntegral2 x t₂ := by
  simpa using thirdOrderIntegral_family_const 0 2 0 0 0 0 0 0 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `thirdOrderIntegral3` along any `C^6` Euler–Lagrange solution. -/
theorem thirdOrderIntegral3_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → ℝ} (hEL : IsEulerLagrangeOn 3 thirdOrderLagrangian I (curve1D x)) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : thirdOrderIntegral3 x t₁ = thirdOrderIntegral3 x t₂ := by
  simpa using thirdOrderIntegral_family_const 0 0 2 0 0 0 0 0 0 hI hIc hEL ht₁ ht₂
/-- Conservation of repaired `thirdOrderIntegral4` along any `C^6` Euler–Lagrange solution. -/
theorem thirdOrderIntegral4_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → ℝ} (hEL : IsEulerLagrangeOn 3 thirdOrderLagrangian I (curve1D x)) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : thirdOrderIntegral4 x t₁ = thirdOrderIntegral4 x t₂ := by
  simpa using thirdOrderIntegral_family_const 0 0 0 1 0 0 0 0 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `thirdOrderIntegral5` along any `C^6` Euler–Lagrange solution. -/
theorem thirdOrderIntegral5_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → ℝ} (hEL : IsEulerLagrangeOn 3 thirdOrderLagrangian I (curve1D x)) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : thirdOrderIntegral5 x t₁ = thirdOrderIntegral5 x t₂ := by
  simpa using thirdOrderIntegral_family_const 0 0 0 0 1 0 0 0 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `thirdOrderIntegral6` along any `C^6` Euler–Lagrange solution. -/
theorem thirdOrderIntegral6_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → ℝ} (hEL : IsEulerLagrangeOn 3 thirdOrderLagrangian I (curve1D x)) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : thirdOrderIntegral6 x t₁ = thirdOrderIntegral6 x t₂ := by
  simpa using thirdOrderIntegral_family_const 0 0 0 0 0 1 0 0 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `thirdOrderIntegral7` along any `C^6` Euler–Lagrange solution. -/
theorem thirdOrderIntegral7_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → ℝ} (hEL : IsEulerLagrangeOn 3 thirdOrderLagrangian I (curve1D x)) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : thirdOrderIntegral7 x t₁ = thirdOrderIntegral7 x t₂ := by
  simpa using thirdOrderIntegral_family_const 0 0 0 0 0 0 1 0 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `thirdOrderIntegral8` along any `C^6` Euler–Lagrange solution. -/
theorem thirdOrderIntegral8_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → ℝ} (hEL : IsEulerLagrangeOn 3 thirdOrderLagrangian I (curve1D x)) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : thirdOrderIntegral8 x t₁ = thirdOrderIntegral8 x t₂ := by
  simpa using thirdOrderIntegral_family_const 0 0 0 0 0 0 0 1 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `thirdOrderIntegral9` along any `C^6` Euler–Lagrange solution. -/
theorem thirdOrderIntegral9_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → ℝ} (hEL : IsEulerLagrangeOn 3 thirdOrderLagrangian I (curve1D x)) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : thirdOrderIntegral9 x t₁ = thirdOrderIntegral9 x t₂ := by
  simpa using thirdOrderIntegral_family_const 0 0 0 0 0 0 0 0 1 hI hIc hEL ht₁ ht₂

/-- **Joint non-vacuity witness** on `x(t) = 1 + t^5 / 120`: `IsEulerLagrangeOn 3`, the full
9-parameter variational symmetry condition, and explicit constant values for all nine repaired
integrals hold simultaneously on `ℝ`. -/
theorem thirdOrder_nonvacuity_witness :
    let x : ℝ → ℝ := fun t ↦ 1 + t ^ 5 / 120
    IsEulerLagrangeOn 3 thirdOrderLagrangian Set.univ (curve1D x) ∧
      (∀ c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ, VariationalSymmetryCondHigh 3 thirdOrderLagrangian
        (thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉) (thirdOrderZeta c₁ c₂ c₃)
        (fun J t ↦ thirdOrderGauge c₁ c₄ c₅ c₆ J t + c₀) Set.univ (curve1D x)) ∧
      ∀ t : ℝ, thirdOrderIntegral1 x t = 0 ∧ thirdOrderIntegral2 x t = 5 ∧
        thirdOrderIntegral3 x t = 0 ∧ thirdOrderIntegral4 x t = -120 ∧
        thirdOrderIntegral5 x t = 0 ∧ thirdOrderIntegral6 x t = 0 ∧
        thirdOrderIntegral7 x t = 0 ∧ thirdOrderIntegral8 x t = 0 ∧
        thirdOrderIntegral9 x t = 1 := by
  intro x
  have hx_eq : x = poly5 (1 / 120 : ℝ) 0 0 0 0 1 := funext fun t ↦ by simp only [x, poly5]; ring
  have hx_cd : ContDiff ℝ ⊤ x := by simp only [x]; fun_prop
  have hd1 : deriv x = poly5 0 (5 * (1 / 120 : ℝ)) 0 0 0 0 := by rw [hx_eq, poly5_deriv]; simp
  have hd2 : iteratedDeriv 2 x = poly5 0 0 (20 * (1 / 120 : ℝ)) 0 0 0 := by
    rw [hx_eq, poly5_iter2]; simp
  have hd3 : iteratedDeriv 3 x = poly5 0 0 0 (60 * (1 / 120 : ℝ)) 0 0 := by
    rw [hx_eq, poly5_iter3]; simp
  have hd4 : iteratedDeriv 4 x = poly5 0 0 0 0 (120 * (1 / 120 : ℝ)) 0 := by
    rw [hx_eq, poly5_iter4]; simp
  have hd5 : iteratedDeriv 5 x = fun _ ↦ 1 := by
    rw [hx_eq, poly5_iter5]; ext t; simp [poly5]
  refine ⟨(isEulerLagrangeOn_thirdOrderLagrangian_iff Set.univ x).mpr
      ⟨fun t _ ↦ hx_cd.contDiffAt.of_le le_top, fun t _ ↦ by rw [iteratedDeriv_succ, hd5]; simp⟩,
    fun c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ ↦ variationalSymmetryCondHigh_thirdOrderFamily c₀ c₁ c₂ c₃
      c₄ c₅ c₆ c₇ c₈ c₉ Set.univ fun t _ ↦ hx_cd.contDiffAt.of_le le_top,
    fun t ↦ ?_⟩
  simp only [thirdOrderIntegral1_apply, thirdOrderIntegral2_apply, thirdOrderIntegral3_apply,
    thirdOrderIntegral4_apply, thirdOrderIntegral5_apply, thirdOrderIntegral6_apply,
    thirdOrderIntegral7_apply, thirdOrderIntegral8_apply, thirdOrderIntegral9_apply,
    hd1, hd2, hd3, hd4, hd5]
  dsimp only [x, poly5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> ring

end ThirdOrderIntegrals

end Papers.arxiv_2112_13440
