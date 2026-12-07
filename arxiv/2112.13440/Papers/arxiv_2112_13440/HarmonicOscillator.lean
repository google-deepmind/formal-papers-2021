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

public import PaperLib.Analysis.ODE.ConstCoeffODE.Operator
public import Papers.arxiv_2112_13440.HighOrder

import PaperLib.Analysis.Calculus.PlanarPartial
import PaperLib.Analysis.ODE.ConstCoeffODE.ExponentialBasis
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Higher-Derivative Harmonic Oscillator (Section 4.1, Part I)

Formalization of the Euler–Lagrange equation, variational symmetry PDE classification via
`ODE.sinusoidalBasis` and `ODE.sinusoidalBasisOn`, and five conserved integrals `I_1..I_5` for
the higher-derivative harmonic oscillator in Section 4.1 of Coban, Gahramanov, and Kosva
(`varsym.tex:262–286`). Cyclic-coordinate reduction is formalized in
`Papers.arxiv_2112_13440.HarmonicOscillatorReduction`.

## Main declarations

* Euler–Lagrange equation: `Papers.arxiv_2112_13440.hoLagrangian`,
  `Papers.arxiv_2112_13440.eulerLagrange2_hoLagrangian`,
  `Papers.arxiv_2112_13440.isEulerLagrange2On_hoLagrangian_iff`,
  `Papers.arxiv_2112_13440.isEulerLagrange2On_hoLagrangian_iff_isConstCoeffSolOn`.
* Symmetry classification: `Papers.arxiv_2112_13440.hoEta`,
  `Papers.arxiv_2112_13440.hoZeta`, `Papers.arxiv_2112_13440.hoGauge`,
  `Papers.arxiv_2112_13440.variationalSymmetryLHS2_hoLagrangian`,
  `Papers.arxiv_2112_13440.variationalSymmetryCond2_hoFamily`,
  `Papers.arxiv_2112_13440.hoODE_solOn_decomp`, `Papers.arxiv_2112_13440.hoODE_sol_decomp`,
  `Papers.arxiv_2112_13440.hoSymmetry_classification_on`,
  `Papers.arxiv_2112_13440.hoSymmetry_classification`.
* Integrals of motion: `Papers.arxiv_2112_13440.hoIntegral1`,
  `Papers.arxiv_2112_13440.hoIntegral2`, `Papers.arxiv_2112_13440.hoIntegral3`,
  `Papers.arxiv_2112_13440.hoIntegral4`, `Papers.arxiv_2112_13440.hoIntegral5`,
  `Papers.arxiv_2112_13440.conservedCharge2_hoFamily`,
  `Papers.arxiv_2112_13440.hoIntegral1_const`,
  `Papers.arxiv_2112_13440.hoIntegral2_const`,
  `Papers.arxiv_2112_13440.hoIntegral3_const`,
  `Papers.arxiv_2112_13440.hoIntegral4_const`,
  `Papers.arxiv_2112_13440.hoIntegral5_const`.

## Source correspondence

Read against `varsym.tex` (`arXiv:2112.13440v2`,
Section 4.1, lines 262–286): eq.  (line 267, Lagrangian), line 271 (unsplit
variational symmetry condition), lines 275–277 (5-parameter symmetry family), and lines 281–285
(generators `Γ_1..Γ_5` and integrals of motion `I_1..I_5`).

## Formalization Notes

* `varsym.tex:271` prints `η_i`, `\ddot{q_i}`, `\dot{q}` for the 1D variables `η`, `\ddot{x}`,
  `\dot{x}` in the unsplit symmetry equation; `variationalSymmetryLHS2_hoLagrangian` formalizes
  the exact 1D expression.
-/

public section

open Filter PaperLib Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_13440

private lemma hasDerivAt_iter {k m : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f t) (hm : k + 1 ≤ m) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv_of_contDiffAt
    (hf.of_le (by exact_mod_cast hm))).hasDerivAt
private lemma hasDerivAt_deriv {m : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f t) (hm : 2 ≤ m) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  simpa only [iteratedDeriv_one] using hasDerivAt_iter (k := 1) hf hm
private lemma contDiffAt_curve1D_iff {m : WithTop ℕ∞} {x : ℝ → ℝ} {t : ℝ} :
    ContDiffAt ℝ m (curve1D x) t ↔ ContDiffAt ℝ m x t :=
  ⟨fun h ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.contDiffAt.comp
    t h).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (curve1D_apply x s 0).symm),
    contDiffAt_curve1D⟩
private lemma hoDiffOp_eq (x : ℝ → ℝ) (t : ℝ) :
    ODE.constCoeffDiffOp 4 ![-1, 0, 0, 0, 1] x t = iteratedDeriv 4 x t - x t := by
  rw [ODE.constCoeffDiffOp_apply, Fin.sum_univ_five]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-! ### 1. Harmonic Oscillator Lagrangian and Euler–Lagrange Equation -/
section HarmonicOscillatorEL
/-- Second-order Lagrangian of the 1D higher-derivative harmonic oscillator. -/
noncomputable def hoLagrangian (J : Fin 3 → Fin 1 → ℝ) (_ : ℝ) : ℝ := (J 2 0 ^ 2 - J 0 0 ^ 2) / 2
/-- Definitional unfolding of `hoLagrangian`. -/
theorem hoLagrangian_def :
    hoLagrangian = fun (J : Fin 3 → Fin 1 → ℝ) (_ : ℝ) ↦ (J 2 0 ^ 2 - J 0 0 ^ 2) / 2 := (rfl)
/-- Pointwise evaluation of `hoLagrangian`. -/
@[simp] theorem hoLagrangian_apply (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    hoLagrangian J t = (J 2 0 ^ 2 - J 0 0 ^ 2) / 2 := (rfl)
/-- Zeroth jet partial derivative of `hoLagrangian`. -/
@[simp] theorem jetPartial_hoLagrangian_zero (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    jetPartial hoLagrangian 0 0 J t = -J 0 0 := by
  rw [jetPartial_def, show (fun u : ℝ ↦ hoLagrangian (patchJet J 0 0 u) t) =
      fun u ↦ (J 2 0 ^ 2 - u ^ 2) / 2 from funext fun u ↦ by simp [patchJet_apply]]
  exact (((hasDerivAt_pow 2 (J 0 0)).const_sub _).div_const 2).deriv.trans (by ring)
/-- First jet partial derivative of `hoLagrangian`. -/
@[simp] theorem jetPartial_hoLagrangian_one (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    jetPartial hoLagrangian 1 0 J t = 0 := by simp [jetPartial_def, patchJet_apply]
/-- Second jet partial derivative of `hoLagrangian`. -/
@[simp] theorem jetPartial_hoLagrangian_two (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    jetPartial hoLagrangian 2 0 J t = J 2 0 := by
  simp [jetPartial_def, patchJet_apply]
/-- Time partial derivative of `hoLagrangian`. -/
@[simp] theorem timePartial_hoLagrangian (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    timePartial hoLagrangian J t = 0 := by simp [timePartial_def]
/-- Second-order Euler–Lagrange expression for `hoLagrangian`. -/
theorem eulerLagrange2_hoLagrangian (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange2 hoLagrangian (curve1D x) t 0 = iteratedDeriv 4 x t - x t := by
  rw [eulerLagrange2_def, jetPartial_hoLagrangian_zero,
    show (fun s ↦ jetPartial hoLagrangian 1 0 (jetVec 2 (curve1D x) s) s) = 0 from
      funext fun s ↦ jetPartial_hoLagrangian_one _ s,
    show (fun s ↦ jetPartial hoLagrangian 2 0 (jetVec 2 (curve1D x) s) s) = iteratedDeriv 2 x from
      funext fun s ↦ by simp [jetVec_apply, curve1D_apply]]
  simp [iteratedDeriv_eq_iterate, jetVec_apply, curve1D_apply]; ring
/-- Characterization of `C^4` Euler–Lagrange solutions for `hoLagrangian` on `I`. -/
theorem isEulerLagrange2On_hoLagrangian_iff (I : Set ℝ) (x : ℝ → ℝ) :
    IsEulerLagrange2On hoLagrangian I (curve1D x) ↔
      (∀ t ∈ I, ContDiffAt ℝ 4 x t) ∧ ∀ t ∈ I, iteratedDeriv 4 x t - x t = 0 := by
  rw [isEulerLagrange2On_iff_high, isEulerLagrangeOn_iff]
  refine ⟨fun ⟨hr, hel⟩ ↦ ⟨fun t ht ↦ contDiffAt_curve1D_iff.mp (hr t ht), fun t ht ↦ by
      have h := hel t ht 0; rwa [← eulerLagrange2_eq_high, eulerLagrange2_hoLagrangian] at h⟩,
    fun ⟨hr, hel⟩ ↦ ⟨fun t ht ↦ contDiffAt_curve1D (hr t ht), fun t ht i ↦ by
      fin_cases i; dsimp
      rw [← eulerLagrange2_eq_high, eulerLagrange2_hoLagrangian]; exact hel t ht⟩⟩
/-- Equivalence between `IsEulerLagrange2On hoLagrangian` and `y^{(4)} - y = 0`. -/
theorem isEulerLagrange2On_hoLagrangian_iff_isConstCoeffSolOn (I : Set ℝ) (x : ℝ → ℝ) :
    IsEulerLagrange2On hoLagrangian I (curve1D x) ↔
      ODE.IsConstCoeffSolOn 4 ![-1, 0, 0, 0, 1] I x := by
  rw [isEulerLagrange2On_hoLagrangian_iff, ODE.isConstCoeffSolOn_iff]
  exact and_congr Iff.rfl (forall₂_congr fun t _ ↦ by rw [hoDiffOp_eq])
end HarmonicOscillatorEL

/-! ### 2. Variational Symmetry PDE, ODE Classification, and 5-Parameter Family -/
section HarmonicOscillatorSymmetry
/-- Five-parameter infinitesimal space variation `η`. -/
noncomputable def hoEta (c₂ c₃ c₄ c₅ : ℝ) : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) :=
  fun _ t _ ↦ c₂ * Real.exp t + c₃ * Real.exp (-t) + c₄ * Real.cos t + c₅ * Real.sin t
/-- Pointwise evaluation of `hoEta`. -/
@[simp] theorem hoEta_apply (c₂ c₃ c₄ c₅ : ℝ) (q : Fin 1 → ℝ) (t : ℝ) (i : Fin 1) :
    hoEta c₂ c₃ c₄ c₅ q t i =
      c₂ * Real.exp t + c₃ * Real.exp (-t) + c₄ * Real.cos t + c₅ * Real.sin t := (rfl)
/-- Infinitesimal time variation `ζ`. -/
def hoZeta (c₁ : ℝ) : (Fin 1 → ℝ) → ℝ → ℝ := fun _ _ ↦ c₁
/-- Pointwise evaluation of `hoZeta`. -/
@[simp] theorem hoZeta_apply (c₁ : ℝ) (q : Fin 1 → ℝ) (t : ℝ) : hoZeta c₁ q t = c₁ := (rfl)
/-- Gauge function `G` for the five-parameter symmetry family. -/
noncomputable def hoGauge (c₂ c₃ c₄ c₅ : ℝ) : (Fin 2 → Fin 1 → ℝ) → ℝ → ℝ := fun J t ↦
  c₂ * Real.exp t * (J 1 0 - J 0 0) + c₃ * Real.exp (-t) * (J 1 0 + J 0 0) +
    c₄ * (-J 1 0 * Real.cos t - J 0 0 * Real.sin t) +
    c₅ * (-J 1 0 * Real.sin t + J 0 0 * Real.cos t)
/-- Pointwise evaluation of `hoGauge`. -/
@[simp] theorem hoGauge_apply (c₂ c₃ c₄ c₅ : ℝ) (J : Fin 2 → Fin 1 → ℝ) (t : ℝ) :
    hoGauge c₂ c₃ c₄ c₅ J t = c₂ * Real.exp t * (J 1 0 - J 0 0) + c₃ * Real.exp (-t) *
      (J 1 0 + J 0 0) + c₄ * (-J 1 0 * Real.cos t - J 0 0 * Real.sin t) +
      c₅ * (-J 1 0 * Real.sin t + J 0 0 * Real.cos t) := (rfl)
/-- Exact variational symmetry left-hand side for `hoLagrangian` along a 1D curve `x`. -/
theorem variationalSymmetryLHS2_hoLagrangian (η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ))
    (ζ : (Fin 1 → ℝ) → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    variationalSymmetryLHS2 hoLagrangian η ζ (curve1D x) t =
      -x t * η (curve1D x t) t 0 + iteratedDeriv 2 x t * (iteratedDeriv 2 (fun s ↦
        η (curve1D x s) s 0) t - 2 * iteratedDeriv 2 x t * deriv (fun s ↦ ζ (curve1D x s) s) t -
        deriv x t * iteratedDeriv 2 (fun s ↦ ζ (curve1D x s) s) t) +
        (iteratedDeriv 2 x t ^ 2 - x t ^ 2) / 2 * deriv (fun s ↦ ζ (curve1D x s) s) t := by
  rw [variationalSymmetryLHS2_def, Fin.sum_univ_one, jetPartial_hoLagrangian_zero,
    jetPartial_hoLagrangian_one, jetPartial_hoLagrangian_two, timePartial_hoLagrangian,
    hoLagrangian_apply]; simp [jetVec_apply, curve1D_apply]

private noncomputable def hoWave (a b c d t : ℝ) : ℝ :=
  a * Real.exp t + b * Real.exp (-t) + c * Real.cos t + d * Real.sin t
private lemma hoCombo_hasDerivAt (a b c d t : ℝ) :
    HasDerivAt (hoWave a b c d) (hoWave a (-b) d (-c) t) t :=
  ((((Real.hasDerivAt_exp t).const_mul a).add ((hasDerivAt_neg t).exp.const_mul b)).add
    ((Real.hasDerivAt_cos t).const_mul c)).add ((Real.hasDerivAt_sin t).const_mul d)
      |>.congr_deriv (by simp only [hoWave]; ring)
private lemma hoCombo_deriv2 (a b c d t : ℝ) :
    iteratedDeriv 2 (hoWave a b c d) t = hoWave a b (-c) (-d) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (hoWave a b c d) = hoWave a (-b) d (-c)
    from funext fun s ↦ (hoCombo_hasDerivAt a b c d s).deriv]
  exact (hoCombo_hasDerivAt a (-b) d (-c) t).deriv.trans (by simp only [hoWave]; ring)
private lemma hoCombo_deriv3 (a b c d t : ℝ) :
    iteratedDeriv 3 (hoWave a b c d) t = hoWave a (-b) (-d) c t := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 (hoWave a b c d) = hoWave a b (-c) (-d) from
    funext (hoCombo_deriv2 a b c d)]
  exact (hoCombo_hasDerivAt a b (-c) (-d) t).deriv.trans (by simp only [hoWave]; ring)

/-- Sufficiency: `(hoEta, hoZeta, hoGauge)` satisfies `VariationalSymmetryCond2` on `I`. -/
theorem variationalSymmetryCond2_hoFamily (c₁ c₂ c₃ c₄ c₅ : ℝ) (I : Set ℝ) {x : ℝ → ℝ}
    (hx : ∀ t ∈ I, ContDiffAt ℝ 2 x t) : VariationalSymmetryCond2 hoLagrangian
      (hoEta c₂ c₃ c₄ c₅) (hoZeta c₁) (hoGauge c₂ c₃ c₄ c₅) I (curve1D x) := by
  rw [variationalSymmetryCond2_iff]; intro t ht; rw [variationalSymmetryLHS2_hoLagrangian]
  have hx0 := ((hx t ht).differentiableAt (by norm_num)).hasDerivAt
  have hx1 := hasDerivAt_deriv (hx t ht) le_rfl
  have hGd := (((((((Real.hasDerivAt_exp t).const_mul c₂).fun_mul (hx1.fun_sub hx0)).fun_add
      (((hasDerivAt_neg t).exp.const_mul c₃).fun_mul (hx1.fun_add hx0))).fun_add
      (((hx1.fun_neg.fun_mul (Real.hasDerivAt_cos t)).fun_sub
        (hx0.fun_mul (Real.hasDerivAt_sin t))).const_mul c₄)).fun_add
      (((hx1.fun_neg.fun_mul (Real.hasDerivAt_sin t)).fun_add
        (hx0.fun_mul (Real.hasDerivAt_cos t))).const_mul c₅)).congr_deriv (by
      simp only [hoWave]; ring : _ = hoWave c₂ c₃ (-c₄) (-c₅) t * iteratedDeriv 2 x t -
        hoWave c₂ c₃ c₄ c₅ t * x t))
  rw [show (fun s ↦ hoGauge c₂ c₃ c₄ c₅ (jetTrunc 2 (jetVec 2 (curve1D x) s)) s) = fun s ↦
      c₂ * Real.exp s * (deriv x s - x s) + c₃ * Real.exp (-s) * (deriv x s + x s) +
        c₄ * (-deriv x s * Real.cos s - x s * Real.sin s) + c₅ * (-deriv x s * Real.sin s +
          x s * Real.cos s) from funext fun s ↦ by
      rw [hoGauge_apply]; simp [jetTrunc_apply, jetVec_apply, curve1D_apply], hGd.deriv,
    show (fun s ↦ hoZeta c₁ (curve1D x s) s) = fun _ ↦ c₁ from funext fun _ ↦ rfl, deriv_const,
    show iteratedDeriv 2 (fun _ : ℝ ↦ c₁) t = 0 from by simp [iteratedDeriv_const],
    show (fun s ↦ hoEta c₂ c₃ c₄ c₅ (curve1D x s) s 0) = hoWave c₂ c₃ c₄ c₅ from
      funext fun _ ↦ rfl, hoCombo_deriv2, hoEta_apply]; dsimp only [hoWave]; ring

private def hoCoeffs : Fin 5 → ℝ := ![-1, 0, 0, 0, 1]
private lemma hoCharPoly_split : ODE.constCoeffCharPoly 4 hoCoeffs =
    Polynomial.C (hoCoeffs (Fin.last 4)) * (∏ r : Fin 2, (Polynomial.X - Polynomial.C
      ((![1, -1] : Fin 2 → ℝ) r)) ^ (![1, 1] r)) * ∏ s : Fin 1, ((Polynomial.X - Polynomial.C
      ((![0] : Fin 1 → ℝ) s)) ^ 2 + Polynomial.C ((![1] : Fin 1 → ℝ) s ^ 2)) ^ (![1] s) := by
  rw [ODE.constCoeffCharPoly_def, Fin.sum_univ_five, Fin.prod_univ_two, Fin.prod_univ_one]
  simp [hoCoeffs]; ring
private lemma hoRho_inj : Function.Injective (![1, -1] : Fin 2 → ℝ) := fun i j h ↦ by
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at h
private lemma hoAlphaBeta_inj : Function.Injective
    (fun s : Fin 1 ↦ ((![0] : Fin 1 → ℝ) s, (![1] : Fin 1 → ℝ) s)) :=
  fun i j _ ↦ Subsingleton.elim i j
private lemma hoSinusoidalFamily_sum (g : ((r : Fin 2) × Fin (![1, 1] r)) ⊕
    ((s : Fin 1) × Fin (![1] s)) ⊕ ((s : Fin 1) × Fin (![1] s)) →₀ ℝ) (t : ℝ) :
    (∑ x, g x * ODE.sinusoidalFamily ![1, -1] ![1, 1] ![0] ![1] ![1] x t) =
      g (Sum.inl ⟨0, ⟨0, Nat.one_pos⟩⟩) * Real.exp t +
        g (Sum.inl ⟨1, ⟨0, Nat.one_pos⟩⟩) * Real.exp (-t) +
        g (Sum.inr (Sum.inl ⟨0, ⟨0, Nat.one_pos⟩⟩)) * Real.cos t +
        g (Sum.inr (Sum.inr ⟨0, ⟨0, Nat.one_pos⟩⟩)) * Real.sin t := by
  have h1 : ∀ {m : ℕ} (hm : m = 1) (f : Fin m → ℝ), ∑ i : Fin m, f i =
      f ⟨0, hm ▸ Nat.one_pos⟩ := fun hm f ↦ by subst hm; exact Fin.sum_univ_one f
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma,
    Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one,
    h1 (by decide : (![1, 1] : Fin 2 → ℕ) 0 = 1), h1 (by decide : (![1, 1] : Fin 2 → ℕ) 1 = 1),
    h1 (by decide : (![1] : Fin 1 → ℕ) 0 = 1), h1 (by decide : (![1] : Fin 1 → ℕ) 0 = 1)]
  simp only [ODE.sinusoidalFamily_inl, ODE.sinusoidalFamily_inr_inl, ODE.sinusoidalFamily_inr_inr,
    ODE.expMonomial_real, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, one_mul, mul_one,
    zero_mul, Real.exp_zero, neg_one_mul]; ring

/-- ODE uniqueness on a nonempty open convex interval `I ⊆ ℝ` via `ODE.sinusoidalBasisOn`. -/
theorem hoODE_solOn_decomp {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hIne : I.Nonempty)
    {A : ℝ → ℝ} (hA : ODE.IsConstCoeffSolOn 4 ![-1, 0, 0, 0, 1] I A) : ∃ c₂ c₃ c₄ c₅ : ℝ,
      ∀ t ∈ I, A t =
        c₂ * Real.exp t + c₃ * Real.exp (-t) + c₄ * Real.cos t + c₅ * Real.sin t := by
  have hc : hoCoeffs (Fin.last 4) ≠ 0 := by simp [hoCoeffs]
  let B := ODE.sinusoidalBasisOn (by decide) hc hoRho_inj ![1, 1] (fun _ ↦ by norm_num)
    hoAlphaBeta_inj ![1] hoCharPoly_split hI hIc hIne
  have hm := (ODE.mem_constCoeffSolSpaceOn_restrict_iff 4 hoCoeffs hI A).mpr hA
  let g := B.repr ⟨I.domRestrict A, hm⟩
  refine ⟨g (Sum.inl ⟨0, ⟨0, Nat.one_pos⟩⟩), g (Sum.inl ⟨1, ⟨0, Nat.one_pos⟩⟩),
    g (Sum.inr (Sum.inl ⟨0, ⟨0, Nat.one_pos⟩⟩)), g (Sum.inr (Sum.inr ⟨0, ⟨0, Nat.one_pos⟩⟩)),
    fun t ht ↦ ?_⟩
  have hrep := congrArg (fun v : ODE.constCoeffSolSpaceOn 4 hoCoeffs I ↦ (v : I → ℝ) ⟨t, ht⟩)
    (B.sum_repr ⟨I.domRestrict A, hm⟩).symm
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    B, ODE.sinusoidalBasisOn_apply, Set.domRestrict_apply] at hrep
  exact hrep.trans (hoSinusoidalFamily_sum g t)

/-- Global ODE uniqueness on `ℝ` via `ODE.sinusoidalBasis`. -/
theorem hoODE_sol_decomp {A : ℝ → ℝ} (hA : ODE.IsConstCoeffSol 4 ![-1, 0, 0, 0, 1] A) :
    ∃ c₂ c₃ c₄ c₅ : ℝ, ∀ t : ℝ,
      A t = c₂ * Real.exp t + c₃ * Real.exp (-t) + c₄ * Real.cos t + c₅ * Real.sin t := by
  have hc : hoCoeffs (Fin.last 4) ≠ 0 := by simp [hoCoeffs]
  let B := ODE.sinusoidalBasis (by decide) hc hoRho_inj ![1, 1] (fun _ ↦ by norm_num)
    hoAlphaBeta_inj ![1] hoCharPoly_split
  have hm := (ODE.mem_constCoeffSolSpace_iff 4 hoCoeffs A).mpr hA; let g := B.repr ⟨A, hm⟩
  refine ⟨g (Sum.inl ⟨0, ⟨0, Nat.one_pos⟩⟩), g (Sum.inl ⟨1, ⟨0, Nat.one_pos⟩⟩),
    g (Sum.inr (Sum.inl ⟨0, ⟨0, Nat.one_pos⟩⟩)), g (Sum.inr (Sum.inr ⟨0, ⟨0, Nat.one_pos⟩⟩)),
    fun t ↦ ?_⟩
  have hrep := congrArg (fun v : ODE.constCoeffSolSpace 4 hoCoeffs ↦ (v : ℝ → ℝ) t)
    (B.sum_repr ⟨A, hm⟩).symm
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    B, ODE.sinusoidalBasis_apply] at hrep; exact hrep.trans (hoSinusoidalFamily_sum g t)

private def hoJet2 (q v : ℝ) : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then q else v
private lemma jetTrunc_jetVec_curve1D (x : ℝ → ℝ) (s : ℝ) :
    jetTrunc 2 (jetVec 2 (curve1D x) s) = hoJet2 (x s) (deriv x s) := by
  ext k i; fin_cases k <;> fin_cases i <;>
    simp [hoJet2, jetTrunc_apply, jetVec_apply, curve1D_apply]
private lemma patchJet_hoJet2 (q v u : ℝ) :
    patchJet (hoJet2 q v) 0 0 u = hoJet2 u v ∧ patchJet (hoJet2 q v) 1 0 u = hoJet2 q u :=
  ⟨by ext k i; fin_cases k <;> fin_cases i <;> simp [hoJet2, patchJet_apply],
   by ext k i; fin_cases k <;> fin_cases i <;> simp [hoJet2, patchJet_apply]⟩
private lemma contDiff_hoJet2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ hoJet2 p.1 p.2) :=
  contDiff_pi.2 fun k ↦ contDiff_pi.2 fun _ ↦ by
    fin_cases k <;> [simpa [hoJet2] using contDiff_fst; simpa [hoJet2] using contDiff_snd]
private lemma eq_zero_of_quad {A B C : ℝ} (h : ∀ a : ℝ, A * a ^ 2 + B * a + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); norm_num at h0 h1 hm1
  exact ⟨by linarith, by linarith, h0⟩
private lemma eq_of_hasDerivAt_univ {f g : ℝ → ℝ}
    (h : ∀ v, HasDerivAt (fun u ↦ f u - g u) 0 v) (v₀ : ℝ) : f v₀ = g v₀ + (f 0 - g 0) := by
  linarith [isOpen_univ.is_const_of_deriv_eq_zero convex_univ.isPreconnected (fun v _ ↦
    (h v).differentiableAt.differentiableWithinAt) (fun v _ ↦ (h v).deriv) (x := v₀) (y := 0)
    trivial trivial]
private lemma eq_add_fst_mul_of_partialFst {I : Set ℝ} (hI : IsOpen I) {f : ℝ × ℝ → ℝ}
    {g : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f ((Set.univ : Set ℝ) ×ˢ I))
    (h : ∀ p ∈ (Set.univ : Set ℝ) ×ˢ I, partialFst f p = g p.2) (q₀ : ℝ) {t : ℝ} (ht : t ∈ I) :
    f (q₀, t) = q₀ * g t + f (0, t) := by
  have h0 := eq_of_hasDerivAt_univ (f := fun u ↦ f (u, t)) (g := fun u ↦ u * g t) (fun v ↦
    ((hf.differentiableAt_fst (isOpen_univ.prod hI) le_rfl (p := (v, t))
      ⟨trivial, ht⟩).hasDerivAt.sub ((hasDerivAt_id' v).mul_const (g t))).congr_deriv
      (by rw [← partialFst_def f (v, t), h (v, t) ⟨trivial, ht⟩]; ring)) q₀
  linarith
private lemma iteratedDeriv_two_comp_graph_left {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) {x : ℝ → ℝ} {t : ℝ} (ht : (x t, t) ∈ Ω) (hx : ContDiffAt ℝ 2 x t) :
    iteratedDeriv 2 (fun s ↦ f (x s, s)) t = iteratedDeriv 2 x t * partialFst f (x t, t) +
      deriv x t ^ 2 * partialFst (partialFst f) (x t, t) + 2 * deriv x t *
      partialFst (partialSnd f) (x t, t) + partialSnd (partialSnd f) (x t, t) := by
  have hdev : (fun s ↦ deriv (fun r ↦ f (x r, r)) s) =ᶠ[𝓝 t]
      fun s ↦ deriv x s * partialFst f (x s, s) + partialSnd f (x s, s) := by
    filter_upwards [(hx.continuousAt.prodMk continuous_id.continuousAt).preimage_mem_nhds
      (hΩ.mem_nhds ht), hx.eventually (by simp)] with s hsΩ hxs
    simpa [smul_eq_mul] using (hasDerivAt_comp_curve hΩ (hf.of_le one_le_two) hsΩ
      ((hxs.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt (hasDerivAt_id' s)).deriv
  have hx0 := (hx.differentiableAt (by norm_num)).hasDerivAt
  have hfst := hasDerivAt_comp_curve hΩ (hf.partialFst hΩ) ht hx0 (hasDerivAt_id' t)
  have hsnd := hasDerivAt_comp_curve hΩ (hf.partialSnd hΩ) ht hx0 (hasDerivAt_id' t)
  simp only [smul_eq_mul, one_mul] at hfst hsnd
  rw [iteratedDeriv_succ, iteratedDeriv_one, hdev.deriv_eq, (((hasDerivAt_deriv hx le_rfl).fun_mul
    hfst).fun_add hsnd).deriv, partialFst_partialSnd_eq_partialSnd_partialFst hΩ hf ht]; ring
private lemma contDiffOn_succ_of_deriv {k : ℕ} {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f I) (hdf : ContDiffOn ℝ k (deriv f) I) :
    ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f I := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hI]
  exact ⟨hf1.differentiableOn one_ne_zero, fun h ↦ absurd h WithTop.coe_ne_top, hdf⟩
private lemma contDiffOn_add_two_of_iter {k : ℕ} {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f I)
    (hdf : ContDiffOn ℝ 1 (iteratedDeriv (k + 1) f) I) :
    ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) f I := by
  induction k generalizing f with
  | zero => exact contDiffOn_succ_of_deriv hI hf (by simpa [iteratedDeriv_one] using hdf)
  | succ k ih => exact contDiffOn_succ_of_deriv hI (hf.of_le (by exact_mod_cast (by omega :
      1 ≤ k + 2))) (ih (hf.deriv_of_isOpen hI (by exact_mod_cast (by omega :
        k + 2 ≤ k + 2))) (by simpa [iteratedDeriv_succ'] using hdf))

/-- Necessity and full symmetry classification on any nonempty open convex interval `I`. -/
theorem hoSymmetry_classification_on {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hIne : I.Nonempty) {η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)} {ζ : (Fin 1 → ℝ) → ℝ → ℝ}
    {G : (Fin 2 → Fin 1 → ℝ) → ℝ → ℝ}
    (hη : ContDiffOn ℝ 2 (Function.uncurry fun q s ↦ η q s) ((Set.univ : Set (Fin 1 → ℝ)) ×ˢ I))
    (hζ : ContDiffOn ℝ 2 (Function.uncurry ζ) ((Set.univ : Set (Fin 1 → ℝ)) ×ˢ I))
    (hG : ContDiffOn ℝ 2 (Function.uncurry G) ((Set.univ : Set (Fin 2 → Fin 1 → ℝ)) ×ˢ I))
    (hSym : ∀ q₀ v₀ a t₀, t₀ ∈ I → VariationalSymmetryCond2 hoLagrangian η ζ G I
      (curve1D fun t ↦ q₀ + v₀ * (t - t₀) + a * (t - t₀) ^ 2 / 2)) :
    ∃ c₀ c₁ c₂ c₃ c₄ c₅ : ℝ, (∀ q : Fin 1 → ℝ, ∀ t ∈ I, ζ q t = hoZeta c₁ q t) ∧
      (∀ q : Fin 1 → ℝ, ∀ t ∈ I, η q t = hoEta c₂ c₃ c₄ c₅ q t) ∧
      (∀ J : Fin 2 → Fin 1 → ℝ, ∀ t ∈ I, G J t = hoGauge c₂ c₃ c₄ c₅ J t + c₀) := by
  let ηp : ℝ × ℝ → ℝ := fun p ↦ η (fun _ ↦ p.1) p.2 0
  let ζp : ℝ × ℝ → ℝ := fun p ↦ ζ (fun _ ↦ p.1) p.2
  let Ω : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ I; have hΩ : IsOpen Ω := isOpen_univ.prod hI
  have hpl : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ ((fun _ : Fin 1 ↦ p.1), p.2)) Ω :=
    ((contDiff_pi.2 fun _ ↦ contDiff_fst).prodMk contDiff_snd).contDiffOn
  have hηp_cd : ContDiffOn ℝ 2 ηp Ω := ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp_contDiffOn hη).comp (hpl.of_le le_top)
    fun _ h ↦ ⟨trivial, h.2⟩
  have hζp_cd : ContDiffOn ℝ 2 ζp Ω := hζ.comp (hpl.of_le le_top) fun _ h ↦ ⟨trivial, h.2⟩
  have hs0 : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ ((0 : ℝ), t)) I := contDiffOn_const.prodMk contDiffOn_id
  have hGcdAt : ∀ J {t}, t ∈ I → ContDiffAt ℝ 2 (Function.uncurry G) (J, t) := fun J {_} ht ↦
    hG.contDiffAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, ht⟩)
  have hCoeffs (q₀ v₀ : ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
      (-3 / 2 * (v₀ * partialFst ζp (q₀, t₀) + partialSnd ζp (q₀, t₀)) +
        partialFst ηp (q₀, t₀) - v₀ * partialFst ζp (q₀, t₀) = 0) ∧
      (v₀ ^ 2 * partialFst (partialFst ηp) (q₀, t₀) + 2 * v₀ * partialFst (partialSnd ηp)
        (q₀, t₀) + partialSnd (partialSnd ηp) (q₀, t₀) - v₀ * (v₀ ^ 2 * partialFst
          (partialFst ζp) (q₀, t₀) + 2 * v₀ * partialFst (partialSnd ζp) (q₀, t₀) +
          partialSnd (partialSnd ζp) (q₀, t₀)) - jetPartial G 1 0 (hoJet2 q₀ v₀) t₀ = 0) ∧
      (-q₀ * ηp (q₀, t₀) - q₀ ^ 2 / 2 * (v₀ * partialFst ζp (q₀, t₀) + partialSnd ζp (q₀, t₀)) -
        (timePartial G (hoJet2 q₀ v₀) t₀ + jetPartial G 0 0 (hoJet2 q₀ v₀) t₀ * v₀) = 0) := by
    refine eq_zero_of_quad fun a ↦ ?_
    let x : ℝ → ℝ := fun t ↦ q₀ + v₀ * (t - t₀) + a * (t - t₀) ^ 2 / 2
    have hx_cd : ContDiff ℝ ⊤ x := by fun_prop
    have hxd : deriv x = fun t ↦ v₀ + a * (t - t₀) := funext fun t ↦
      ((((hasDerivAt_id' t).sub_const t₀).const_mul v₀ |>.const_add q₀).add
        ((((hasDerivAt_id' t).sub_const t₀).pow 2).const_mul a |>.div_const 2)).deriv.trans
        (by ring)
    have hx0 : x t₀ = q₀ := by simp [x]
    have hx1 : deriv x t₀ = v₀ := by simp [hxd]
    have hx2 : iteratedDeriv 2 x t₀ = a := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hxd]
      exact (((hasDerivAt_id' t₀).sub_const t₀).const_mul a |>.const_add v₀).deriv.trans (by ring)
    have hcond := (variationalSymmetryCond2_iff hoLagrangian η ζ G I (curve1D x)).mp
      (hSym q₀ v₀ a t₀ ht₀) t₀ ht₀
    rw [variationalSymmetryLHS2_hoLagrangian] at hcond
    have hcc : ∀ s, curve1D x s = fun _ ↦ x s := fun s ↦ funext (curve1D_apply x s)
    have hηf : (fun s ↦ η (curve1D x s) s 0) = fun s ↦ ηp (x s, s) := funext fun s ↦ by rw [hcc]
    have hζf : (fun s ↦ ζ (curve1D x s) s) = fun s ↦ ζp (x s, s) := funext fun s ↦ by rw [hcc]
    have hζd : deriv (fun s ↦ ζp (x s, s)) t₀ =
        v₀ * partialFst ζp (q₀, t₀) + partialSnd ζp (q₀, t₀) := by
      simpa [smul_eq_mul, hx0, hx1] using (hasDerivAt_comp_curve hΩ (hζp_cd.of_le one_le_two)
        ⟨trivial, ht₀⟩ (hx_cd.differentiable (by simp) t₀).hasDerivAt (hasDerivAt_id' t₀)).deriv
    have hGL := ((hGcdAt (hoJet2 q₀ v₀) ht₀).of_le one_le_two).differentiableAt
      one_ne_zero |>.hasFDerivAt
    rw [← hx0, ← hx1, ← jetTrunc_jetVec_curve1D x t₀] at hGL
    have hGd := (hasDerivAt_jet_comp hGL (hasDerivAt_jetTrunc_jetVec
      (contDiffAt_curve1D (hx_cd.contDiffAt.of_le le_top)))).deriv
    rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one, jetTrunc_jetVec_curve1D, hx0,
      hx1] at hGd
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, iteratedDeriv_one, curve1D_apply,
      hx2] at hGd
    rw [show η (curve1D x t₀) t₀ 0 = ηp (q₀, t₀) from hx0 ▸ congrFun hηf t₀, hηf, hζf,
      iteratedDeriv_two_comp_graph_left hΩ hηp_cd ⟨trivial, ht₀⟩ (hx_cd.contDiffAt.of_le le_top),
      hζd, iteratedDeriv_two_comp_graph_left hΩ hζp_cd ⟨trivial, ht₀⟩
      (hx_cd.contDiffAt.of_le le_top), hGd, hx0, hx1, hx2] at hcond; linarith
  have hζ_fst : ∀ p ∈ Ω, partialFst ζp p = 0 := fun ⟨q₀, t₀⟩ ⟨_, ht₀⟩ ↦ by
    linarith [(hCoeffs q₀ 0 ht₀).1, (hCoeffs q₀ 1 ht₀).1]
  let Z : ℝ → ℝ := fun t ↦ ζp (0, t); let A : ℝ → ℝ := fun t ↦ ηp (0, t)
  have hζ_eq : ∀ q₀, ∀ t ∈ I, ζp (q₀, t) = Z t := fun q₀ t ht ↦ eq_of_partialFst_eq_zero
    isOpen_univ convex_univ hI (hζp_cd.of_le one_le_two) hζ_fst trivial trivial ht
  have hZ_cd2 : ContDiffOn ℝ 2 Z I := hζp_cd.comp (hs0.of_le le_top) fun t ht ↦ ⟨trivial, ht⟩
  have hA_cd2 : ContDiffOn ℝ 2 A I := hηp_cd.comp (hs0.of_le le_top) fun t ht ↦ ⟨trivial, ht⟩
  have hsnd_Z : EqOn (partialSnd ζp) (fun p ↦ deriv Z p.2) Ω := fun ⟨q₀, t₀⟩ ⟨_, ht₀⟩ ↦ by
    rw [partialSnd_def]; exact (eventuallyEq_iff_exists_mem.mpr
      ⟨I, hI.mem_nhds ht₀, fun s hs ↦ hζ_eq q₀ s hs⟩).deriv_eq
  have hη_fst : EqOn (partialFst ηp) (fun p ↦ 3 / 2 * deriv Z p.2) Ω := fun ⟨q₀, t₀⟩ ⟨_, ht₀⟩ ↦ by
    have h0 := (hCoeffs q₀ 0 ht₀).1
    rw [hζ_fst (q₀, t₀) ⟨trivial, ht₀⟩, hsnd_Z ⟨trivial, ht₀⟩] at h0; linarith
  have hdZ_cd1 : ContDiffOn ℝ 1 (deriv Z) I := ((hζp_cd.partialSnd hΩ).comp (hs0.of_le le_top)
    fun t ht ↦ ⟨trivial, ht⟩).congr fun t ht ↦ (hsnd_Z (x := (0, t)) ⟨trivial, ht⟩).symm
  have hη_eq : ∀ q₀, ∀ t ∈ I, ηp (q₀, t) = 3 / 2 * q₀ * deriv Z t + A t := fun q₀ t ht ↦ by
    linarith [eq_add_fst_mul_of_partialFst hI (hηp_cd.of_le one_le_two)
      (g := fun t ↦ 3 / 2 * deriv Z t) (fun p hp ↦ hη_fst hp) q₀ ht]
  have hdZ_cd2 : ContDiffOn ℝ 2 (deriv Z) I := ((contDiffOn_const (c := (2 / 3 : ℝ))).mul
    ((hηp_cd.comp ((contDiffOn_const (c := (1 : ℝ))).prodMk contDiffOn_id) fun t ht ↦
      ⟨trivial, ht⟩).sub hA_cd2)).congr fun t ht ↦ by
      rw [Function.comp_apply, id_eq, hη_eq 1 t ht]; ring
  have hZ_cd3 : ContDiffOn ℝ 3 Z I := contDiffOn_succ_of_deriv hI (hZ_cd2.of_le one_le_two) hdZ_cd2
  have hsnd_η : EqOn (partialSnd ηp)
      (fun p ↦ 3 / 2 * p.1 * iteratedDeriv 2 Z p.2 + deriv A p.2) Ω := fun ⟨q, t⟩ ⟨_, ht⟩ ↦ by
    rw [partialSnd_def, (eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, fun s hs ↦
      hη_eq q s hs⟩).deriv_eq, (((hasDerivAt_deriv (hZ_cd3.contDiffAt (hI.mem_nhds ht))
      (by norm_num)).const_mul (3 / 2 * q)).fun_add (((hA_cd2.of_le one_le_two).contDiffAt
        (hI.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt).deriv]
  have hG_deriv_v : ∀ q₀ v₀, ∀ t ∈ I, jetPartial G 1 0 (hoJet2 q₀ v₀) t = 2 * v₀ *
      iteratedDeriv 2 Z t + 3 / 2 * q₀ * iteratedDeriv 3 Z t + iteratedDeriv 2 A t := by
    intro q₀ v₀ t₀ ht₀; have hp0 : (q₀, t₀) ∈ Ω := ⟨trivial, ht₀⟩
    have h1 := (hCoeffs q₀ v₀ ht₀).2.1
    have hη_fs : partialFst (partialSnd ηp) (q₀, t₀) = 3 / 2 * iteratedDeriv 2 Z t₀ := by
      rw [partialFst_congrOn hΩ hp0 hsnd_η, partialFst_def]
      exact ((((hasDerivAt_id' q₀).const_mul (3 / 2)).mul_const
        (iteratedDeriv 2 Z t₀)).add_const (deriv A t₀)).deriv.trans (by ring)
    have hη_ss : partialSnd (partialSnd ηp) (q₀, t₀) =
        3 / 2 * q₀ * iteratedDeriv 3 Z t₀ + iteratedDeriv 2 A t₀ := by
      rw [partialSnd_congrOn hΩ hp0 hsnd_η, partialSnd_def]
      exact (((hasDerivAt_iter (k := 2) (hZ_cd3.contDiffAt (hI.mem_nhds ht₀)) le_rfl).const_mul
        (3 / 2 * q₀)).fun_add (hasDerivAt_deriv (hA_cd2.contDiffAt (hI.mem_nhds ht₀))
          le_rfl)).deriv.trans (by ring)
    rw [partialFst_congrOn hΩ hp0 hζ_fst, partialFst_const, partialFst_congrOn hΩ hp0 hsnd_Z,
      partialFst_comp_snd, partialSnd_congrOn hΩ hp0 hsnd_Z, partialSnd_comp_snd,
      partialFst_congrOn hΩ hp0 hη_fst, partialFst_comp_snd (fun s ↦ 3 / 2 * deriv Z s),
      show (q₀, t₀).2 = t₀ from rfl, show deriv (deriv Z) t₀ = iteratedDeriv 2 Z t₀ by
        rw [iteratedDeriv_succ, iteratedDeriv_one], hη_fs, hη_ss] at h1; linarith
  have hd2A_cd1 : ContDiffOn ℝ 1 (iteratedDeriv 2 A) I := (hI.contDiffOn_iff.mpr fun t ht ↦
    (contDiffAt_jetPartial (m := 1) (hGcdAt (hoJet2 0 0) ht) 1 0).comp t
      (contDiffAt_const.prodMk contDiffAt_id)).congr fun t ht ↦ by
      dsimp; rw [hG_deriv_v 0 0 t ht]; ring
  have hA_cd3 : ContDiffOn ℝ 3 A I := contDiffOn_add_two_of_iter hI hA_cd2 hd2A_cd1
  let B : ℝ × ℝ → ℝ := fun p ↦ G (hoJet2 p.1 0) p.2
  have hB_cd2 : ContDiffOn ℝ 2 B Ω := hG.comp (((contDiff_hoJet2.comp (contDiff_fst.prodMk
    (contDiff_const (c := (0 : ℝ))))).prodMk contDiff_snd).contDiffOn.of_le le_top)
    fun _ hp ↦ ⟨trivial, hp.2⟩
  have hG_formula_raw : ∀ q₀ v₀, ∀ t ∈ I, G (hoJet2 q₀ v₀) t = v₀ ^ 2 * iteratedDeriv 2 Z t +
      3 / 2 * q₀ * v₀ * iteratedDeriv 3 Z t + v₀ * iteratedDeriv 2 A t + B (q₀, t) := by
    intro q₀ v₀ t ht; let p : ℝ → ℝ := fun u ↦ u ^ 2 * iteratedDeriv 2 Z t +
      3 / 2 * q₀ * u * iteratedDeriv 3 Z t + u * iteratedDeriv 2 A t
    have h := eq_of_hasDerivAt_univ (f := fun u ↦ G (hoJet2 q₀ u) t) (g := p) (fun v ↦ by
      have hGd : HasDerivAt (fun u ↦ G (hoJet2 q₀ u) t) (jetPartial G 1 0 (hoJet2 q₀ v) t) v := by
        refine ((((hGcdAt (hoJet2 q₀ v) ht).of_le one_le_two).differentiableAt
          one_ne_zero).comp v ((contDiff_hoJet2.comp ((contDiff_const (c := q₀)).prodMk
            contDiff_id)).prodMk (contDiff_const (c := t)) |>.contDiffAt.differentiableAt
            (x := v) (by simp))).hasDerivAt.congr_deriv ?_
        rw [jetPartial_def]; simp_rw [(patchJet_hoJet2 q₀ v _).2]; rfl
      have hpd := (((hasDerivAt_pow 2 v).mul_const (iteratedDeriv 2 Z t)).add
        (((hasDerivAt_id' v).const_mul (3 / 2 * q₀)).mul_const (iteratedDeriv 3 Z t))).add
        ((hasDerivAt_id' v).mul_const (iteratedDeriv 2 A t))
      exact (hGd.sub hpd).congr_deriv (by rw [hG_deriv_v q₀ v t ht]; simp)) v₀
    simp only [p, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero, sub_zero] at h
    exact h.trans (by ring)
  have hG_q : ∀ q₀ v₀, ∀ t ∈ I, jetPartial G 0 0 (hoJet2 q₀ v₀) t =
      3 / 2 * v₀ * iteratedDeriv 3 Z t + partialFst B (q₀, t) := fun q₀ v₀ t₀ ht₀ ↦ by
    rw [jetPartial_def, show (fun u ↦ G (patchJet (hoJet2 q₀ v₀) 0 0 u) t₀) = fun u ↦ 3 / 2 *
        v₀ * iteratedDeriv 3 Z t₀ * u + (v₀ ^ 2 * iteratedDeriv 2 Z t₀ + v₀ *
        iteratedDeriv 2 A t₀) + B (u, t₀) from funext fun u ↦ by
      rw [(patchJet_hoJet2 q₀ v₀ u).1, hG_formula_raw u v₀ t₀ ht₀]; ring]
    exact (((((hasDerivAt_id' q₀).const_mul (3 / 2 * v₀ * iteratedDeriv 3 Z t₀)).add_const
      _).add ((hB_cd2.of_le one_le_two).differentiableAt_fst hΩ le_rfl (p := (q₀, t₀))
      ⟨trivial, ht₀⟩).hasDerivAt)).deriv.trans (by rw [← partialFst_def]; ring)
  have hGt_of : ∀ {q₀ v₀ t₀}, t₀ ∈ I → (∀ s ∈ I, G (hoJet2 q₀ v₀) s = v₀ ^ 2 *
        iteratedDeriv 2 Z s + v₀ * iteratedDeriv 2 A s + B (q₀, s)) → timePartial G (hoJet2 q₀ v₀)
      t₀ = v₀ ^ 2 * iteratedDeriv 3 Z t₀ + v₀ * iteratedDeriv 3 A t₀ + partialSnd B (q₀, t₀) := by
    intro q₀ v₀ t₀ ht₀ hEq
    rw [timePartial_def, (eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht₀, hEq⟩).deriv_eq]
    exact ((((hasDerivAt_iter (k := 2) (hZ_cd3.contDiffAt (hI.mem_nhds ht₀)) le_rfl).const_mul
      (v₀ ^ 2)).add ((hasDerivAt_iter (k := 2) (hA_cd3.contDiffAt (hI.mem_nhds ht₀))
      le_rfl).const_mul v₀)).add ((hB_cd2.of_le one_le_two).differentiableAt_snd hΩ le_rfl
      (p := (q₀, t₀)) ⟨trivial, ht₀⟩).hasDerivAt).deriv
  have hZ3_zero : ∀ t ∈ I, iteratedDeriv 3 Z t = 0 := fun t₀ ht₀ ↦ by
    have ⟨h, _⟩ := eq_zero_of_quad (A := -5 / 2 * iteratedDeriv 3 Z t₀)
      (B := -(partialFst B (0, t₀) + iteratedDeriv 3 A t₀)) (C := -partialSnd B (0, t₀))
      fun v₀ ↦ by have h0 := (hCoeffs 0 v₀ ht₀).2.2; rw [hG_q 0 v₀ t₀ ht₀, hGt_of ht₀ fun s hs ↦ by
        simpa using hG_formula_raw 0 v₀ s hs] at h0; linarith
    linarith
  have hG_formula : ∀ q₀ v₀, ∀ t ∈ I, G (hoJet2 q₀ v₀) t = v₀ ^ 2 * iteratedDeriv 2 Z t +
      v₀ * iteratedDeriv 2 A t + B (q₀, t) :=
    fun q₀ v₀ t ht ↦ by rw [hG_formula_raw q₀ v₀ t ht, hZ3_zero t ht]; ring
  have hB_eq : ∀ q₀, ∀ t ∈ I, partialFst B (q₀, t) = -iteratedDeriv 3 A t ∧
      partialSnd B (q₀, t) = -2 * q₀ ^ 2 * deriv Z t - q₀ * A t := fun q₀ t₀ ht₀ ↦ by
    have hval : ∀ v₀ : ℝ, -(partialFst B (q₀, t₀) + iteratedDeriv 3 A t₀) * v₀ -
        (partialSnd B (q₀, t₀) + 2 * q₀ ^ 2 * deriv Z t₀ + q₀ * A t₀) = 0 := fun v₀ ↦ by
      have h0 := (hCoeffs q₀ v₀ ht₀).2.2; rw [hη_eq q₀ t₀ ht₀, hζ_fst (q₀, t₀) ⟨trivial, ht₀⟩,
        hsnd_Z ⟨trivial, ht₀⟩, hG_q q₀ v₀ t₀ ht₀, hGt_of ht₀ (fun s hs ↦ hG_formula q₀ v₀ s hs),
        hZ3_zero t₀ ht₀] at h0; linarith
    exact ⟨by linarith [hval 0, hval 1], by linarith [hval 0, hval 1]⟩
  have hd3A_cd1 : ContDiffOn ℝ 1 (iteratedDeriv 3 A) I :=
    (((hB_cd2.partialFst hΩ).comp (hs0.of_le le_top) fun t ht ↦ ⟨trivial, ht⟩).neg).congr
      fun t ht ↦ by rw [Function.comp_apply, (hB_eq 0 t ht).1, neg_neg]
  have hA_cd4 : ContDiffOn ℝ 4 A I := contDiffOn_add_two_of_iter hI hA_cd3 hd3A_cd1
  have hSchwarz : ∀ q₀, ∀ t ∈ I, -iteratedDeriv 4 A t = -4 * q₀ * deriv Z t - A t := by
    intro q₀ t₀ ht₀; have hp0 : (q₀, t₀) ∈ Ω := ⟨trivial, ht₀⟩
    have hsymm := partialFst_partialSnd_eq_partialSnd_partialFst hΩ hB_cd2 hp0
    rw [partialSnd_congrOn hΩ hp0 (fun p hp ↦ (hB_eq p.1 p.2 hp.2).1),
      partialFst_congrOn hΩ hp0 (fun p hp ↦ (hB_eq p.1 p.2 hp.2).2)] at hsymm
    have h1 : partialSnd (fun p : ℝ × ℝ ↦ -iteratedDeriv 3 A p.2) (q₀, t₀) =
        -iteratedDeriv 4 A t₀ := by rw [partialSnd_def]; exact (hasDerivAt_iter (k := 3)
      (hA_cd4.contDiffAt (hI.mem_nhds ht₀)) le_rfl).neg.deriv
    have h2 : partialFst (fun p : ℝ × ℝ ↦ -2 * p.1 ^ 2 * deriv Z p.2 - p.1 * A p.2) (q₀, t₀) =
        -4 * q₀ * deriv Z t₀ - A t₀ := by
      rw [partialFst_def]; exact ((((hasDerivAt_pow 2 q₀).const_mul (-2)).mul_const
        (deriv Z t₀)).fun_sub ((hasDerivAt_id' q₀).mul_const (A t₀))).deriv.trans (by ring)
    rw [h1, h2] at hsymm; exact hsymm.symm
  have hdZ_zero : ∀ t ∈ I, deriv Z t = 0 :=
    fun t ht ↦ by linarith [hSchwarz 0 t ht, hSchwarz 1 t ht]
  have hA_sol : ODE.IsConstCoeffSolOn 4 ![-1, 0, 0, 0, 1] I A := by
    rw [ODE.isConstCoeffSolOn_iff]; exact ⟨fun t ht ↦ hA_cd4.contDiffAt (hI.mem_nhds ht),
      fun t ht ↦ by rw [hoDiffOp_eq]; linarith [hSchwarz 0 t ht]⟩
  let t_anchor := hIne.some; have ht_anchor := hIne.some_mem
  have hZ_const : ∀ t ∈ I, Z t = Z t_anchor := fun t ht ↦ hI.is_const_of_deriv_eq_zero
    hIc.isPreconnected (fun s hs ↦ ((hZ_cd2.contDiffAt (hI.mem_nhds hs)).differentiableAt
      (by norm_num)).differentiableWithinAt) hdZ_zero ht ht_anchor
  obtain ⟨c₂, c₃, c₄, c₅, hA_eq⟩ := hoODE_solOn_decomp hI hIc hIne hA_sol
  have hB_fst : ∀ q₀, ∀ t ∈ I, B (q₀, t) = -q₀ * iteratedDeriv 3 A t + B (0, t) := fun q₀ t ht ↦ by
    linarith [eq_add_fst_mul_of_partialFst hI (hB_cd2.of_le one_le_two)
      (g := fun t ↦ -iteratedDeriv 3 A t)
      (fun p hp ↦ show partialFst B p = -iteratedDeriv 3 A p.2 from
        (hB_eq p.1 p.2 hp.2).1) q₀ ht]
  have hB0_const : ∀ t ∈ I, B (0, t) = B (0, t_anchor) := fun t ht ↦ hI.is_const_of_deriv_eq_zero
    (f := fun s ↦ B (0, s)) hIc.isPreconnected (fun s hs ↦ ((hB_cd2.of_le
      one_le_two).differentiableAt_snd hΩ le_rfl (p := (0, s))
      ⟨trivial, hs⟩).differentiableWithinAt)
    (fun s hs ↦ (partialSnd_def B (0, s)).symm.trans (by rw [(hB_eq 0 s hs).2]; simp))
    ht ht_anchor
  refine ⟨B (0, t_anchor), Z t_anchor, c₂, c₃, c₄, c₅, fun q t ht ↦ ?_, fun q t ht ↦ ?_,
    fun J t ht ↦ ?_⟩
  · rw [show q = fun _ ↦ q 0 from funext fun i ↦ by rw [Subsingleton.elim i 0], hoZeta_apply]
    exact (hζ_eq (q 0) t ht).trans (hZ_const t ht)
  · ext i; fin_cases i; rw [show q = fun _ ↦ q 0 from funext fun j ↦ by
      rw [Subsingleton.elim j 0], hoEta_apply]
    exact (hη_eq (q 0) t ht).trans (by rw [hdZ_zero t ht, mul_zero, zero_add, hA_eq t ht])
  · conv_lhs =>
      rw [show J = hoJet2 (J 0 0) (J 1 0) from by ext k i; fin_cases k <;> fin_cases i <;> rfl]
    rw [hG_formula (J 0 0) (J 1 0) t ht, hoGauge_apply]
    have hZ2_0 : iteratedDeriv 2 Z t = 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one,
      (eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, hdZ_zero⟩).deriv_eq, deriv_const]
    have hA_ev : A =ᶠ[𝓝 t] hoWave c₂ c₃ c₄ c₅ :=
      eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, hA_eq⟩
    rw [hZ2_0, hB_fst (J 0 0) t ht, hB0_const t ht, hA_ev.iteratedDeriv_eq 2,
      hA_ev.iteratedDeriv_eq 3, hoCombo_deriv2, hoCombo_deriv3]; dsimp only [hoWave]; ring

/-- Global necessity and symmetry classification on `ℝ`, using `ODE.sinusoidalBasis`. -/
theorem hoSymmetry_classification {η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)}
    {ζ : (Fin 1 → ℝ) → ℝ → ℝ} {G : (Fin 2 → Fin 1 → ℝ) → ℝ → ℝ}
    (hη : ContDiff ℝ 2 (Function.uncurry fun q s ↦ η q s))
    (hζ : ContDiff ℝ 2 (Function.uncurry ζ)) (hG : ContDiff ℝ 2 (Function.uncurry G))
    (hSym : ∀ q₀ v₀ a t₀, VariationalSymmetryCond2 hoLagrangian η ζ G Set.univ
      (curve1D fun t ↦ q₀ + v₀ * (t - t₀) + a * (t - t₀) ^ 2 / 2)) :
    ∃ c₀ c₁ c₂ c₃ c₄ c₅ : ℝ, ζ = hoZeta c₁ ∧ η = hoEta c₂ c₃ c₄ c₅ ∧
      ∀ (J : Fin 2 → Fin 1 → ℝ) (t : ℝ), G J t = hoGauge c₂ c₃ c₄ c₅ J t + c₀ := by
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, hZ, hE, hG_eq⟩ := hoSymmetry_classification_on isOpen_univ
    convex_univ Set.univ_nonempty hη.contDiffOn hζ.contDiffOn hG.contDiffOn
    (fun q₀ v₀ a t₀ _ ↦ hSym q₀ v₀ a t₀)
  exact ⟨c₀, c₁, c₂, c₃, c₄, c₅, funext fun q ↦ funext fun t ↦ hZ q t trivial,
    funext fun q ↦ funext fun t ↦ hE q t trivial, fun J t ↦ hG_eq J t trivial⟩
end HarmonicOscillatorSymmetry

/-! ### 3. Five Integrals of Motion and Conservation Theorems -/
section HarmonicOscillatorIntegrals
/-- First integral of motion `I_1 = x' x''' - x^2 / 2 - x''^2 / 2`. -/
noncomputable def hoIntegral1 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv x t * iteratedDeriv 3 x t - x t ^ 2 / 2 - iteratedDeriv 2 x t ^ 2 / 2
/-- Pointwise evaluation of `hoIntegral1`. -/
@[simp] theorem hoIntegral1_apply (x : ℝ → ℝ) (t : ℝ) : hoIntegral1 x t =
  deriv x t * iteratedDeriv 3 x t - x t ^ 2 / 2 - iteratedDeriv 2 x t ^ 2 / 2 := (rfl)
/-- Second integral of motion `I_2 = (x - x' + x'' - x''') exp t`. -/
noncomputable def hoIntegral2 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (x t - deriv x t + iteratedDeriv 2 x t - iteratedDeriv 3 x t) * Real.exp t
/-- Pointwise evaluation of `hoIntegral2`. -/
@[simp] theorem hoIntegral2_apply (x : ℝ → ℝ) (t : ℝ) : hoIntegral2 x t =
  (x t - deriv x t + iteratedDeriv 2 x t - iteratedDeriv 3 x t) * Real.exp t := (rfl)
/-- Third integral of motion `I_3 = (x + x' + x'' + x''') exp (-t)`. -/
noncomputable def hoIntegral3 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (x t + deriv x t + iteratedDeriv 2 x t + iteratedDeriv 3 x t) * Real.exp (-t)
/-- Pointwise evaluation of `hoIntegral3`. -/
@[simp] theorem hoIntegral3_apply (x : ℝ → ℝ) (t : ℝ) : hoIntegral3 x t =
  (x t + deriv x t + iteratedDeriv 2 x t + iteratedDeriv 3 x t) * Real.exp (-t) := (rfl)
/-- Fourth integral of motion `I_4 = (x' - x''') cos t + (x - x'') sin t`. -/
noncomputable def hoIntegral4 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv x t - iteratedDeriv 3 x t) * Real.cos t + (x t - iteratedDeriv 2 x t) * Real.sin t
/-- Pointwise evaluation of `hoIntegral4`. -/
@[simp] theorem hoIntegral4_apply (x : ℝ → ℝ) (t : ℝ) : hoIntegral4 x t = (deriv x t -
    iteratedDeriv 3 x t) * Real.cos t + (x t - iteratedDeriv 2 x t) * Real.sin t := (rfl)
/-- Fifth integral of motion `I_5 = (x' - x''') sin t + (-x + x'') cos t`. -/
noncomputable def hoIntegral5 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv x t - iteratedDeriv 3 x t) * Real.sin t + (-x t + iteratedDeriv 2 x t) * Real.cos t
/-- Pointwise evaluation of `hoIntegral5`. -/
@[simp] theorem hoIntegral5_apply (x : ℝ → ℝ) (t : ℝ) : hoIntegral5 x t = (deriv x t -
    iteratedDeriv 3 x t) * Real.sin t + (-x t + iteratedDeriv 2 x t) * Real.cos t := (rfl)

/-- Exact evaluation of `conservedCharge2` for the five-parameter symmetry family. -/
theorem conservedCharge2_hoFamily (c₁ c₂ c₃ c₄ c₅ : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) :
    conservedCharge2 hoLagrangian (hoEta c₂ c₃ c₄ c₅) (hoZeta c₁) (hoGauge c₂ c₃ c₄ c₅)
        (curve1D x) t = c₁ * hoIntegral1 x t + c₂ * hoIntegral2 x t - c₃ * hoIntegral3 x t +
        c₄ * hoIntegral4 x t + c₅ * hoIntegral5 x t := by
  rw [conservedCharge2_def, Fin.sum_univ_one]
  simp only [jetPartial_hoLagrangian_one, jetPartial_hoLagrangian_two, mul_zero, zero_add]
  have hevo : (fun s ↦ evoChar (hoEta c₂ c₃ c₄ c₅) (hoZeta c₁) (curve1D x) s 0) =
      fun s ↦ hoWave c₂ c₃ c₄ c₅ s - deriv x s * c₁ := funext fun s ↦ by
    rw [evoChar_def, hoEta_apply, hoZeta_apply]; simp [hoWave]
  rw [hoZeta_apply, hoLagrangian_apply, hoGauge_apply, congrFun hevo t, show deriv (fun s ↦
      evoChar (hoEta c₂ c₃ c₄ c₅) (hoZeta c₁) (curve1D x) s 0) t = hoWave c₂ (-c₃) c₅ (-c₄) t -
        iteratedDeriv 2 x t * c₁ by rw [hevo]; exact ((hoCombo_hasDerivAt c₂ c₃ c₄ c₅ t).fun_sub
          ((hasDerivAt_deriv hx (by norm_num)).mul_const c₁)).deriv,
    show deriv (fun s ↦ jetVec 2 (curve1D x) s 2 0) t = iteratedDeriv 3 x t by
      rw [show (fun s ↦ jetVec 2 (curve1D x) s 2 0) = iteratedDeriv 2 x from funext fun s ↦ by
        simp [jetVec_apply, curve1D_apply], ← iteratedDeriv_succ],
    hoIntegral1_apply, hoIntegral2_apply, hoIntegral3_apply, hoIntegral4_apply, hoIntegral5_apply]
  simp [jetTrunc_apply, jetVec_apply, curve1D_apply, hoWave]; ring

/-- First basis symmetry charge equals `hoIntegral1`. -/
theorem conservedCharge2_hoSymmetry1 {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 3 x t) :
    conservedCharge2 hoLagrangian (hoEta 0 0 0 0) (hoZeta 1) (hoGauge 0 0 0 0) (curve1D x) t =
      hoIntegral1 x t := by simpa using conservedCharge2_hoFamily 1 0 0 0 0 hx
/-- Second basis symmetry charge equals `hoIntegral2`. -/
theorem conservedCharge2_hoSymmetry2 {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 3 x t) :
    conservedCharge2 hoLagrangian (hoEta 1 0 0 0) (hoZeta 0) (hoGauge 1 0 0 0) (curve1D x) t =
      hoIntegral2 x t := by simpa using conservedCharge2_hoFamily 0 1 0 0 0 hx
/-- Third basis symmetry charge equals `-hoIntegral3`. -/
theorem conservedCharge2_hoSymmetry3 {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 3 x t) :
    conservedCharge2 hoLagrangian (hoEta 0 1 0 0) (hoZeta 0) (hoGauge 0 1 0 0) (curve1D x) t =
      -hoIntegral3 x t := by simpa using conservedCharge2_hoFamily 0 0 1 0 0 hx
/-- Fourth basis symmetry charge equals `hoIntegral4`. -/
theorem conservedCharge2_hoSymmetry4 {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 3 x t) :
    conservedCharge2 hoLagrangian (hoEta 0 0 1 0) (hoZeta 0) (hoGauge 0 0 1 0) (curve1D x) t =
      hoIntegral4 x t := by simpa using conservedCharge2_hoFamily 0 0 0 1 0 hx
/-- Fifth basis symmetry charge equals `hoIntegral5`. -/
theorem conservedCharge2_hoSymmetry5 {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 3 x t) :
    conservedCharge2 hoLagrangian (hoEta 0 0 0 1) (hoZeta 0) (hoGauge 0 0 0 1) (curve1D x) t =
      hoIntegral5 x t := by simpa using conservedCharge2_hoFamily 0 0 0 0 1 hx

private lemma hoIntegral_family_const (c₁ c₂ c₃ c₄ c₅ : ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {x : ℝ → ℝ} (hEL : IsEulerLagrange2On hoLagrangian I (curve1D x))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    c₁ * hoIntegral1 x t₁ + c₂ * hoIntegral2 x t₁ - c₃ * hoIntegral3 x t₁ +
        c₄ * hoIntegral4 x t₁ + c₅ * hoIntegral5 x t₁ =
      c₁ * hoIntegral1 x t₂ + c₂ * hoIntegral2 x t₂ - c₃ * hoIntegral3 x t₂ +
        c₄ * hoIntegral4 x t₂ + c₅ * hoIntegral5 x t₂ := by
  have hx := (isEulerLagrange2On_hoLagrangian_iff I x).mp hEL |>.1
  have hLcd : ContDiff ℝ ⊤ (Function.uncurry hoLagrangian) := by
    simp only [Function.uncurry_def, hoLagrangian_apply]; fun_prop
  have hηcd : ContDiff ℝ ⊤ (Function.uncurry fun q s ↦ hoEta c₂ c₃ c₄ c₅ q s) :=
    contDiff_pi.2 fun _ ↦ by simp only [Function.uncurry_def, hoEta_apply]; fun_prop
  have hζcd : ContDiff ℝ ⊤ (Function.uncurry (hoZeta c₁)) := by
    simp only [Function.uncurry_def, hoZeta_apply]; fun_prop
  have hGcd : ContDiff ℝ ⊤ (Function.uncurry (hoGauge c₂ c₃ c₄ c₅)) := by
    simp only [Function.uncurry_def, hoGauge_apply]; fun_prop
  have hconst := conservedCharge2_const hI hIc hEL
    (variationalSymmetryCond2_hoFamily c₁ c₂ c₃ c₄ c₅ I fun t ht ↦ (hx t ht).of_le (by norm_num))
    (fun _ _ ↦ hLcd.contDiffAt.of_le le_top) (fun _ _ ↦ hηcd.contDiffAt.of_le le_top)
    (fun _ _ ↦ hζcd.contDiffAt.of_le le_top) (fun _ _ ↦ hGcd.contDiffAt.of_le le_top) ht₁ ht₂
  rwa [conservedCharge2_hoFamily c₁ c₂ c₃ c₄ c₅ ((hx t₁ ht₁).of_le (by norm_num)),
    conservedCharge2_hoFamily c₁ c₂ c₃ c₄ c₅ ((hx t₂ ht₂).of_le (by norm_num))] at hconst

/-- Conservation of `hoIntegral1` along any `C^4` Euler–Lagrange solution. -/
theorem hoIntegral1_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On hoLagrangian I (curve1D x)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : hoIntegral1 x t₁ = hoIntegral1 x t₂ := by
  simpa using hoIntegral_family_const 1 0 0 0 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `hoIntegral2` along any `C^4` Euler–Lagrange solution. -/
theorem hoIntegral2_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On hoLagrangian I (curve1D x)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : hoIntegral2 x t₁ = hoIntegral2 x t₂ := by
  simpa using hoIntegral_family_const 0 1 0 0 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `hoIntegral3` along any `C^4` Euler–Lagrange solution. -/
theorem hoIntegral3_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On hoLagrangian I (curve1D x)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : hoIntegral3 x t₁ = hoIntegral3 x t₂ := by
  simpa using hoIntegral_family_const 0 0 1 0 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `hoIntegral4` along any `C^4` Euler–Lagrange solution. -/
theorem hoIntegral4_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On hoLagrangian I (curve1D x)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : hoIntegral4 x t₁ = hoIntegral4 x t₂ := by
  simpa using hoIntegral_family_const 0 0 0 1 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `hoIntegral5` along any `C^4` Euler–Lagrange solution. -/
theorem hoIntegral5_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On hoLagrangian I (curve1D x)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : hoIntegral5 x t₁ = hoIntegral5 x t₂ := by
  simpa using hoIntegral_family_const 0 0 0 0 1 hI hIc hEL ht₁ ht₂
end HarmonicOscillatorIntegrals

end Papers.arxiv_2112_13440
