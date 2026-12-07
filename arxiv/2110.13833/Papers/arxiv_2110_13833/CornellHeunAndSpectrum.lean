module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Confined Klein-Gordon
   oscillator from a (2+1)-dimensional G\"{u}rses to a G\"{u}rses or a pseudo-G\"{u}rses
   space-time backgrounds: Invariance and isospectrality", arXiv:2110.13833 (v2),
   https://arxiv.org/abs/2110.13833, DOI: https://doi.org/10.1140/epjc/s10052-022-10085-7.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BiconfluentHeun
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2110_13833.EnergySpectrum
public import Papers.arxiv_2110_13833.KleinGordonOscillator

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cornell Biconfluent Heun Solution, Quantization, and Spectral Insufficiency

Formalizes Section 2 (Eqs. 17–21, lines 215–247) of
`Gurses-PDM.tex` (`arXiv:2110.13833v2`) under standard Lean axioms:

* Real-axis reality, smoothness, and ODE transfer for `SpecialFunctions.biconfluentHeun`.
* Cornell biconfluent Heun radial solution `cornellHeunRadial` (Eq. 17),
  exact ODE verification `cornellHeunRadial_ode`, and full 3D KG-oscillator PDE linkage
  `gursesKgOscillator_cornellHeun_sol`.
* Kummer confluent hypergeometric specialization at `A = B = 0` (Eq. 18),
  generalized Laguerre reduction to `radialHOEigenfun`, and collapse
  of `cornellTildeLambda`, `cornellBetaSq`, and `cornellTildeEllSq` (line 247).
* Algebraic equivalences for Eqs. (19)–(21) (`gamma_alpha_relation_iff`,
  `cornellTildeLambda_quantization_iff`, `cornellTildeLambda_eq_energyEq_iff`).
* **Note 1**: when `(A, B) ≠ (0, 0)`, the truncation relation Eq. (19) (`γ' = 4 n_r + α' + 2`)
  does not make `H_B` a polynomial (`cornell_bhe_const_obstruction`,
  `cornell_bhe_no_poly_zero_nr`), and Eq. (17) together with Eqs. (19)–(21) can produce an
  unbounded, non-`L²(0, ∞)` solution diverging to `+∞` as `r → +∞`
  (`erratum1_counterexample_tendsto_atTop`, `erratum1_counterexample_unbounded_not_l2`).

## Formalization notes
* **Note 1 (Section 2, Eqs. 17, 19–21, lines 229–246)**: adopting `γ' = 4 n_r + α' + 2` is not
  sufficient for `H_B(α', β', γ', δ'; √β r)` to truncate to a polynomial or yield a bounded,
  square-integrable radial wave function when `(A, B) ≠ (0, 0)`. At `m = η = A = B = 1`,
  `Ω = 0`, `ℓ = 0`, `n_r = 0`, and `E = √(9/2 + 4√2)`, Eq. (21) holds, yet `cornellHeunRadial`
  diverges to `+∞`, is unbounded, and is not square-integrable on `(0, ∞)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_13833

open Filter MeasureTheory Polynomial Topology
open scoped ContDiff Nat

/-! ### 1. Real-Axis Reality, Smoothness, and ODE Transfer for `biconfluentHeun` -/

private lemma ofReal_add_nat_add_one_ne_zero {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    (α : ℂ) + (n : ℂ) + 1 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.one_re,
    Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma biconfluentHeunCoeff_ofReal (α β γ δ : ℝ) (k : ℕ) :
    ((SpecialFunctions.biconfluentHeunCoeff α β γ δ k : ℝ) : ℂ) =
      SpecialFunctions.biconfluentHeunCoeff (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ) k := by
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [SpecialFunctions.biconfluentHeunCoeff_zero]
    · simp [SpecialFunctions.biconfluentHeunCoeff_one]
    · have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      simp only [SpecialFunctions.biconfluentHeunCoeff_succ_succ]
      push_cast
      rw [ih1, ih0]

/-- Along the real axis with real parameters, `SpecialFunctions.biconfluentHeun` has zero
imaginary part. -/
theorem biconfluentHeun_ofReal_im_eq_zero {α : ℝ}
    (hα : ∀ n : ℕ, (α : ℂ) + (n : ℂ) + 1 ≠ 0) (β γ δ z : ℝ) :
    (SpecialFunctions.biconfluentHeun (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ) (z : ℂ)).im = 0 := by
  have hsum : HasSum (fun k : ℕ ↦
      ((SpecialFunctions.biconfluentHeunCoeff α β γ δ k * z ^ k : ℝ) : ℂ))
      (SpecialFunctions.biconfluentHeun (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ) (z : ℂ)) :=
    (SpecialFunctions.hasSum_biconfluentHeun hα (β : ℂ) (γ : ℂ) (δ : ℂ) (z : ℂ)).congr_fun
      fun k ↦ by rw [Complex.ofReal_mul, Complex.ofReal_pow, biconfluentHeunCoeff_ofReal]
  have him : HasSum (fun _ : ℕ ↦ (0 : ℝ))
      (SpecialFunctions.biconfluentHeun (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ) (z : ℂ)).im := by
    simpa only [Complex.ofReal_im] using Complex.hasSum_im hsum
  exact him.unique (hasSum_zero (α := ℝ))

private lemma contDiff_biconfluentHeun_re {α : ℝ}
    (hα : ∀ n : ℕ, (α : ℂ) + (n : ℂ) + 1 ≠ 0) (β γ δ : ℝ) :
    ContDiff ℝ 2 (fun x : ℝ ↦
      (SpecialFunctions.biconfluentHeun (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ) (x : ℂ)).re) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hc : ContDiffAt ℝ 2
      (SpecialFunctions.biconfluentHeun (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ)) (x : ℂ) :=
    ((SpecialFunctions.analyticOnNhd_biconfluentHeun hα (β : ℂ) (γ : ℂ) (δ : ℂ)
      (x : ℂ) (Set.mem_univ _)).contDiffAt (n := 2)).restrict_scalars ℝ
  exact (Complex.reCLM.contDiff.contDiffAt.comp (x : ℂ) hc).comp x
    Complex.ofRealCLM.contDiff.contDiffAt

private lemma hasDerivAt_biconfluentHeun_re {α : ℝ}
    (hα : ∀ n : ℕ, (α : ℂ) + (n : ℂ) + 1 ≠ 0) (β γ δ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦
        (SpecialFunctions.biconfluentHeun (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ) (t : ℂ)).re)
      ((deriv (SpecialFunctions.biconfluentHeun (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ)) (x : ℂ)).re)
      x ∧
    HasDerivAt (deriv fun t : ℝ ↦
        (SpecialFunctions.biconfluentHeun (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ) (t : ℂ)).re)
      ((deriv (deriv (SpecialFunctions.biconfluentHeun (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ)))
        (x : ℂ)).re) x := by
  let f := SpecialFunctions.biconfluentHeun (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ)
  have hfan : AnalyticOnNhd ℂ f Set.univ :=
    SpecialFunctions.analyticOnNhd_biconfluentHeun hα (β : ℂ) (γ : ℂ) (δ : ℂ)
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (f (s : ℂ)).re) ((deriv f (t : ℂ)).re) t :=
    fun t ↦
      ((hfan (t : ℂ) (Set.mem_univ _)).differentiableAt.hasDerivAt).real_of_complex
  have hderiv_eq : (deriv fun s : ℝ ↦ (f (s : ℂ)).re) = fun s : ℝ ↦ (deriv f (s : ℂ)).re :=
    funext fun s ↦ (h1 s).deriv
  refine ⟨h1 x, ?_⟩
  rw [hderiv_eq]
  exact ((hfan.deriv (x : ℂ) (Set.mem_univ _)).differentiableAt.hasDerivAt).real_of_complex

/-- Real-axis biconfluent Heun ODE for the real-valued function
`z ↦ (biconfluentHeun α β γ δ z).re`. -/
theorem biconfluentHeun_ofReal_ode {α : ℝ}
    (hα : ∀ n : ℕ, (α : ℂ) + (n : ℂ) + 1 ≠ 0) (β γ δ z : ℝ) :
    let H : ℝ → ℝ := fun t ↦
      (SpecialFunctions.biconfluentHeun (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ) (t : ℂ)).re
    z * deriv (deriv H) z + (1 + α - β * z - 2 * z ^ 2) * deriv H z +
      ((γ - α - 2) * z - (δ + (1 + α) * β) / 2) * H z = 0 := by
  intro H
  have hd := hasDerivAt_biconfluentHeun_re hα β γ δ z
  have hre := congrArg Complex.re
    (SpecialFunctions.biconfluentHeun_ode hα (β : ℂ) (γ : ℂ) (δ : ℂ) (z : ℂ))
  have hc1 : ((1 + α - β * z - 2 * z ^ 2 : ℝ) : ℂ) =
      1 + (α : ℂ) - (β : ℂ) * (z : ℂ) - 2 * (z : ℂ) ^ 2 := by push_cast; ring
  have hc0 : (((γ - α - 2) * z - (δ + (1 + α) * β) / 2 : ℝ) : ℂ) =
      ((γ : ℂ) - (α : ℂ) - 2) * (z : ℂ) - ((δ : ℂ) + (1 + (α : ℂ)) * (β : ℂ)) / 2 := by
    push_cast; ring
  rw [← hc1, ← hc0] at hre
  simpa only [Complex.add_re, Complex.zero_re, Complex.re_ofReal_mul, hd.1.deriv,
    hd.2.deriv, H] using hre

/-! ### 2. Cornell Biconfluent Heun Solution and 3D KG-Oscillator PDE (Eq. 17) -/

/-- First biconfluent Heun parameter `α' = 2 |ℓ̃|` in Eq. (17). -/
def cornellHeunAlpha (tℓ : ℝ) : ℝ := 2 * |tℓ|

theorem cornellHeunAlpha_def (tℓ : ℝ) : cornellHeunAlpha tℓ = 2 * |tℓ| := by
  dsimp [cornellHeunAlpha]

/-- Second biconfluent Heun parameter `β' = 2 m A / β^{3/2}` in Eq. (17). -/
def cornellHeunBeta (m A β : ℝ) : ℝ := 2 * m * A / β ^ (3 / 2 : ℝ)

theorem cornellHeunBeta_def (m A β : ℝ) :
    cornellHeunBeta m A β = 2 * m * A / β ^ (3 / 2 : ℝ) := by
  dsimp [cornellHeunBeta]

/-- Third biconfluent Heun parameter `γ' = (A^2 m^2 + λ̃ β^2) / β^3` in Eq. (17). -/
def cornellHeunGamma (m A lamTilde β : ℝ) : ℝ := (A ^ 2 * m ^ 2 + lamTilde * β ^ 2) / β ^ 3

theorem cornellHeunGamma_def (m A lamTilde β : ℝ) :
    cornellHeunGamma m A lamTilde β = (A ^ 2 * m ^ 2 + lamTilde * β ^ 2) / β ^ 3 := by
  dsimp [cornellHeunGamma]

/-- Fourth biconfluent Heun parameter `δ' = 4 m B / √β` in Eq. (17). -/
def cornellHeunDelta (m B β : ℝ) : ℝ := 4 * m * B / Real.sqrt β

theorem cornellHeunDelta_def (m B β : ℝ) :
    cornellHeunDelta m B β = 4 * m * B / Real.sqrt β := by
  dsimp [cornellHeunDelta]

/-- Exact Cornell radial wave function `R(r)` in terms of `biconfluentHeun` (Eq. 17). -/
def cornellHeunRadial (m A B β tℓ lamTilde r : ℝ) : ℝ :=
  r ^ (|tℓ| + 1 / 2) * Real.exp (-(β ^ 2 * r ^ 2 + 2 * A * m * r) / (2 * β)) *
    (SpecialFunctions.biconfluentHeun (cornellHeunAlpha tℓ : ℂ) (cornellHeunBeta m A β : ℂ)
      (cornellHeunGamma m A lamTilde β : ℂ) (cornellHeunDelta m B β : ℂ)
      ((Real.sqrt β * r : ℝ) : ℂ)).re

theorem cornellHeunRadial_def (m A B β tℓ lamTilde r : ℝ) :
    cornellHeunRadial m A B β tℓ lamTilde r =
      r ^ (|tℓ| + 1 / 2) * Real.exp (-(β ^ 2 * r ^ 2 + 2 * A * m * r) / (2 * β)) *
        (SpecialFunctions.biconfluentHeun (cornellHeunAlpha tℓ : ℂ)
          (cornellHeunBeta m A β : ℂ) (cornellHeunGamma m A lamTilde β : ℂ)
          (cornellHeunDelta m B β : ℂ) ((Real.sqrt β * r : ℝ) : ℂ)).re := by
  dsimp [cornellHeunRadial]

theorem cornellHeunRadial_abs_tEll (m A B β tℓ lamTilde r : ℝ) :
    cornellHeunRadial m A B β |tℓ| lamTilde r = cornellHeunRadial m A B β tℓ lamTilde r := by
  simp only [cornellHeunRadial_def, cornellHeunAlpha_def, abs_abs]

private lemma cornellHeunAlpha_nonneg (tℓ : ℝ) : 0 ≤ cornellHeunAlpha tℓ := by
  rw [cornellHeunAlpha_def]; positivity

private lemma cornellHeunAlpha_add_nat_add_one_ne_zero (tℓ : ℝ) (n : ℕ) :
    (cornellHeunAlpha tℓ : ℂ) + (n : ℂ) + 1 ≠ 0 :=
  ofReal_add_nat_add_one_ne_zero (cornellHeunAlpha_nonneg tℓ) n

/-- Complex lift identity for `cornellHeunRadial`. -/
theorem cornellHeunRadial_ofReal (m A B β tℓ lamTilde r : ℝ) :
    ((cornellHeunRadial m A B β tℓ lamTilde r : ℝ) : ℂ) =
      ((r ^ (|tℓ| + 1 / 2) * Real.exp (-(β ^ 2 * r ^ 2 + 2 * A * m * r) / (2 * β)) : ℝ) : ℂ) *
        SpecialFunctions.biconfluentHeun (cornellHeunAlpha tℓ : ℂ)
          (cornellHeunBeta m A β : ℂ) (cornellHeunGamma m A lamTilde β : ℂ)
          (cornellHeunDelta m B β : ℂ) ((Real.sqrt β * r : ℝ) : ℂ) := by
  have him : (SpecialFunctions.biconfluentHeun (cornellHeunAlpha tℓ : ℂ)
      (cornellHeunBeta m A β : ℂ) (cornellHeunGamma m A lamTilde β : ℂ)
      (cornellHeunDelta m B β : ℂ) ((Real.sqrt β * r : ℝ) : ℂ)).im = 0 :=
    biconfluentHeun_ofReal_im_eq_zero (cornellHeunAlpha_add_nat_add_one_ne_zero tℓ) _ _ _ _
  rw [cornellHeunRadial_def, Complex.ofReal_mul]
  congr 1
  exact Complex.ext rfl him.symm

/-- Regularity of `cornellHeunRadial` on `(0, ∞)`. -/
theorem contDiffAt_cornellHeunRadial (m A B β tℓ lamTilde : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (cornellHeunRadial m A B β tℓ lamTilde) r := by
  have hpow : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ (|tℓ| + 1 / 2)) r :=
    Real.contDiffAt_rpow_const_of_ne hr.ne'
  have hexp : ContDiffAt ℝ 2
      (fun s : ℝ ↦ Real.exp (-(β ^ 2 * s ^ 2 + 2 * A * m * s) / (2 * β))) r :=
    Real.contDiff_exp.contDiffAt.comp r
      ((((contDiffAt_const.mul (contDiffAt_id.pow 2)).add
        (contDiffAt_const.mul contDiffAt_id)).neg).div_const (2 * β))
  have hheun : ContDiffAt ℝ 2 (fun s : ℝ ↦
      (SpecialFunctions.biconfluentHeun (cornellHeunAlpha tℓ : ℂ)
        (cornellHeunBeta m A β : ℂ) (cornellHeunGamma m A lamTilde β : ℂ)
        (cornellHeunDelta m B β : ℂ) ((Real.sqrt β * s : ℝ) : ℂ)).re) r :=
    (contDiff_biconfluentHeun_re (cornellHeunAlpha_add_nat_add_one_ne_zero tℓ)
      (cornellHeunBeta m A β) (cornellHeunGamma m A lamTilde β)
      (cornellHeunDelta m B β)).contDiffAt.comp r (contDiffAt_const.mul contDiffAt_id)
  change ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ (|tℓ| + 1 / 2) *
    Real.exp (-(β ^ 2 * s ^ 2 + 2 * A * m * s) / (2 * β)) *
      (SpecialFunctions.biconfluentHeun (cornellHeunAlpha tℓ : ℂ)
        (cornellHeunBeta m A β : ℂ) (cornellHeunGamma m A lamTilde β : ℂ)
        (cornellHeunDelta m B β : ℂ) ((Real.sqrt β * s : ℝ) : ℂ)).re) r
  exact (hpow.mul hexp).mul hheun

private lemma hasDerivAt_cornell_prefactor {β : ℝ} (hβ : 0 < β) (m A tℓ : ℝ)
    {s : ℝ} (hs : 0 < s) :
    let F : ℝ → ℝ := fun u ↦ u ^ (|tℓ| + 1 / 2) *
      Real.exp (-(β ^ 2 * u ^ 2 + 2 * A * m * u) / (2 * β))
    HasDerivAt F (((|tℓ| + 1 / 2) / s - (β * s + A * m / β)) * F s) s := by
  intro F
  have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (|tℓ| + 1 / 2))
      (((|tℓ| + 1 / 2) / s) * s ^ (|tℓ| + 1 / 2)) s := by
    refine (Real.hasDerivAt_rpow_const (p := |tℓ| + 1 / 2) (Or.inl hs.ne')).congr_deriv ?_
    rw [Real.rpow_sub hs, Real.rpow_one]
    field_simp [hs.ne']
  have harg : HasDerivAt (fun u : ℝ ↦ -(β ^ 2 * u ^ 2 + 2 * A * m * u) / (2 * β))
      (-(β * s + A * m / β)) s := by
    have hp := (((hasDerivAt_pow 2 s).const_mul (β ^ 2)).add
      ((hasDerivAt_id s).const_mul (2 * A * m))).neg.div_const (2 * β)
    refine hp.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    field_simp [hβ.ne']
  refine (hpow.mul harg.exp).congr_deriv ?_
  dsimp only [F]
  ring

/-- **Eq. (17) exact radial Cornell ODE**: for `0 < β` and `0 < r`, `cornellHeunRadial` solves
`cornellRadialOp` identically for any `m, A, B, tℓ, lamTilde : ℝ`. -/
theorem cornellHeunRadial_ode {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (m A B tℓ lamTilde : ℝ) :
    cornellRadialOp lamTilde (β ^ 2) (tℓ ^ 2) m A B
      (cornellHeunRadial m A B β tℓ lamTilde) r = 0 := by
  let α' := cornellHeunAlpha tℓ
  let β' := cornellHeunBeta m A β
  let γ' := cornellHeunGamma m A lamTilde β
  let δ' := cornellHeunDelta m B β
  let σ := Real.sqrt β
  let F : ℝ → ℝ := fun s ↦ s ^ (|tℓ| + 1 / 2) *
    Real.exp (-(β ^ 2 * s ^ 2 + 2 * A * m * s) / (2 * β))
  let A_fun : ℝ → ℝ := fun s ↦ (|tℓ| + 1 / 2) / s - (β * s + A * m / β)
  let H : ℝ → ℝ := fun z ↦
    (SpecialFunctions.biconfluentHeun (α' : ℂ) (β' : ℂ) (γ' : ℂ) (δ' : ℂ) (z : ℂ)).re
  let R := cornellHeunRadial m A B β tℓ lamTilde
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hβ
  have hσ_sq : σ ^ 2 = β := Real.sq_sqrt hβ.le
  have hβ32 : β ^ (3 / 2 : ℝ) = β * σ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hβ, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hH_deriv : ∀ z : ℝ,
      HasDerivAt H (deriv H z) z ∧ HasDerivAt (deriv H) (deriv (deriv H) z) z :=
    fun z ↦ by
      have hd := hasDerivAt_biconfluentHeun_re
        (cornellHeunAlpha_add_nat_add_one_ne_zero tℓ) β' γ' δ' z
      exact ⟨hd.1.deriv ▸ hd.1, hd.2.deriv ▸ hd.2⟩
  have hQ_deriv : ∀ s : ℝ,
      HasDerivAt (fun u ↦ H (σ * u)) (σ * deriv H (σ * s)) s := fun s ↦ by
    have ha : HasDerivAt (fun u : ℝ ↦ σ * u) σ s := by
      simpa using (hasDerivAt_id s).const_mul σ
    exact ((hH_deriv (σ * s)).1.comp s ha).congr_deriv (mul_comm _ _)
  have hQ'_deriv :
      HasDerivAt (fun u ↦ deriv H (σ * u)) (σ * deriv (deriv H) (σ * r)) r := by
    have ha : HasDerivAt (fun u : ℝ ↦ σ * u) σ r := by
      simpa using (hasDerivAt_id r).const_mul σ
    exact ((hH_deriv (σ * r)).2.comp r ha).congr_deriv (mul_comm _ _)
  have hR_eq : R = fun u ↦ F u * H (σ * u) :=
    funext fun u ↦ cornellHeunRadial_def m A B β tℓ lamTilde u
  have hev : deriv R =ᶠ[𝓝 r]
      fun s ↦ F s * (A_fun s * H (σ * s) + σ * deriv H (σ * s)) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hF := hasDerivAt_cornell_prefactor hβ m A tℓ hs
    have hR : HasDerivAt R (F s * (A_fun s * H (σ * s) + σ * deriv H (σ * s))) s :=
      ((hF.mul (hQ_deriv s)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ (congrFun hR_eq u).symm)).congr_deriv
        (by dsimp only [F, A_fun]; ring)
    exact hR.deriv
  have hA_deriv : HasDerivAt A_fun (-(|tℓ| + 1 / 2) / r ^ 2 - β) r :=
    ((((hasDerivAt_const r (|tℓ| + 1 / 2)).div (hasDerivAt_id r) hr.ne').sub
      (((hasDerivAt_id r).const_mul β).add_const (A * m / β)))).congr_deriv
      (by simp only [id_eq, mul_one]; ring)
  have hW_deriv := ((hA_deriv.mul (hQ_deriv r)).add (hQ'_deriv.const_mul σ))
  have hR2 := hev.deriv_eq.trans ((hasDerivAt_cornell_prefactor hβ m A tℓ hr).mul hW_deriv).deriv
  set P : ℝ := F r
  set y₀ : ℝ := H (σ * r)
  set y₁ : ℝ := deriv H (σ * r)
  set y₂ : ℝ := deriv (deriv H) (σ * r)
  have hR_val : cornellHeunRadial m A B β tℓ lamTilde r = P * y₀ := by
    change R r = P * y₀
    rw [hR_eq]
  have hR2_val : deriv (deriv R) r =
      P * (A_fun r * (A_fun r * y₀ + σ * y₁) +
        ((-(|tℓ| + 1 / 2) / r ^ 2 - β) * y₀ + A_fun r * (σ * y₁) + σ * (σ * y₂))) := by
    rw [hR2]
    dsimp only [Pi.mul_apply, Pi.add_apply, P, y₀, y₁, y₂]
    ring
  have hode := biconfluentHeun_ofReal_ode
    (cornellHeunAlpha_add_nat_add_one_ne_zero tℓ) β' γ' δ' (σ * r)
  change σ * r * y₂ + (1 + α' - β' * (σ * r) - 2 * (σ * r) ^ 2) * y₁ +
      ((γ' - α' - 2) * (σ * r) - (δ' + (1 + α') * β') / 2) * y₀ = 0 at hode
  dsimp only [α', β', γ', δ', cornellHeunAlpha, cornellHeunBeta, cornellHeunGamma,
    cornellHeunDelta] at hode
  rw [hβ32] at hode
  have hσ_cu : σ ^ 3 = β * σ := by rw [pow_succ, hσ_sq, mul_comm]
  have htℓ_sq : |tℓ| ^ 2 = tℓ ^ 2 := sq_abs tℓ
  have hscale :
      P * (A_fun r * (A_fun r * y₀ + σ * y₁) +
          ((-(|tℓ| + 1 / 2) / r ^ 2 - β) * y₀ + A_fun r * (σ * y₁) + σ * (σ * y₂))) +
        (lamTilde - (tℓ ^ 2 - 1 / 4) / r ^ 2 - β ^ 2 * r ^ 2 - 2 * m * A * r - 2 * m * B / r) *
          (P * y₀) =
      (P * σ / r) *
        (σ * r * y₂ + (1 + 2 * |tℓ| - 2 * m * A / (β * σ) * (σ * r) - 2 * (σ * r) ^ 2) * y₁ +
          (((A ^ 2 * m ^ 2 + lamTilde * β ^ 2) / β ^ 3 - 2 * |tℓ| - 2) * (σ * r) -
            (4 * m * B / σ + (1 + 2 * |tℓ|) * (2 * m * A / (β * σ))) / 2) * y₀) := by
    dsimp only [A_fun]
    field_simp [hr.ne', hβ.ne', hσ_pos.ne']
    ring_nf
    simp only [hσ_cu, hσ_sq, htℓ_sq]
    ring
  rw [cornellRadialOp_def, hR2_val, hR_val, hscale, hode, mul_zero]

/-- **Full 3D separated KG-oscillator PDE linkage** (Eqs. 7–17): for any parameters with
`0 < cornellBetaSq Ω E η A` and `0 < x.2.1`, the separated wave function built from
`cornellHeunRadial` is `C²` and solves the covariant KG-oscillator PDE in the Gürses metric. -/
theorem gursesKgOscillator_cornellHeun_sol (Ω η m E ℓ A B : ℝ)
    (hβSq : 0 < cornellBetaSq Ω E η A) {x : ℝ × ℝ × ℝ} (hr : 0 < x.2.1) :
    let β := Real.sqrt (cornellBetaSq Ω E η A)
    let tℓ := Real.sqrt (cornellTildeEllSq ℓ B)
    let lamTilde := cornellTildeLambda E Ω ℓ η m A B
    let R := cornellHeunRadial m A B β tℓ lamTilde
    ContDiffAt ℝ 2 (separatedWavefun E ℓ (fun r ↦ (R r : ℂ))) x ∧
      kgOscillatorOp (gursesInvMatrix Ω) id gursesChi η
          (separatedWavefun E ℓ (fun r ↦ (R r : ℂ))) x -
        ((m + cornellPotential A B x.2.1 : ℝ) : ℂ) ^ 2 *
          separatedWavefun E ℓ (fun r ↦ (R r : ℂ)) x = 0 := by
  intro β tℓ lamTilde R
  have hRc2 : ContDiffAt ℝ 2 R x.2.1 := contDiffAt_cornellHeunRadial m A B β tℓ lamTilde hr
  refine ⟨contDiffAt_separatedWavefun hr (Complex.ofRealCLM.contDiff.contDiffAt.comp x.2.1 hRc2),
    ?_⟩
  rw [gursesKgOscillator_cornell_separated_iff Ω η m E ℓ A B hr hRc2]
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hβSq
  have htℓ_sq : tℓ ^ 2 = cornellTildeEllSq ℓ B := by
    dsimp only [tℓ]
    rw [Real.sq_sqrt (by rw [cornellTildeEllSq_def]; positivity)]
  have hβ_sq : β ^ 2 = cornellBetaSq Ω E η A := Real.sq_sqrt hβSq.le
  rw [← hβ_sq, ← htℓ_sq]
  exact cornellHeunRadial_ode hβ_pos hr m A B tℓ lamTilde

/-! ### 3. Kummer Specialization and Unconfined Collapse at `A = B = 0` (Eq. 18 & L247) -/

/-- **Eq. (18) Kummer specialization of `biconfluentHeun` at `A = B = 0`**:
`H_B(2|ℓ|, 0, λ / ω̃, 0; √ω̃ r) = ₁F₁(1/2 + |ℓ|/2 - λ/(4 ω̃); 1 + |ℓ|; ω̃ r²)`. -/
theorem biconfluentHeun_zero_cornell_kummer {ωTilde : ℝ} (hω : 0 < ωTilde)
    (m ℓ lam r : ℝ) :
    SpecialFunctions.biconfluentHeun (cornellHeunAlpha |ℓ| : ℂ)
        (cornellHeunBeta m 0 ωTilde : ℂ) (cornellHeunGamma m 0 lam ωTilde : ℂ)
        (cornellHeunDelta m 0 ωTilde : ℂ) ((Real.sqrt ωTilde * r : ℝ) : ℂ) =
      Complex.kummerM ((1 / 2 + |ℓ| / 2 - lam / (4 * ωTilde) : ℝ) : ℂ)
        ((1 + |ℓ| : ℝ) : ℂ) ((ωTilde * r ^ 2 : ℝ) : ℂ) := by
  have hα : ∀ n : ℕ, (cornellHeunAlpha |ℓ| : ℂ) + (n : ℂ) + 1 ≠ 0 :=
    cornellHeunAlpha_add_nat_add_one_ne_zero |ℓ|
  have hα2 : ∀ n : ℕ, 1 + (cornellHeunAlpha |ℓ| : ℂ) / 2 + (n : ℂ) ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [cornellHeunAlpha_def, abs_abs, Complex.add_re, Complex.one_re,
      Complex.div_ofNat_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [abs_nonneg ℓ, Nat.cast_nonneg (α := ℝ) n]
  have hβ0 : (cornellHeunBeta m 0 ωTilde : ℂ) = 0 := by
    simp [cornellHeunBeta_def]
  have hδ0 : (cornellHeunDelta m 0 ωTilde : ℂ) = 0 := by
    simp [cornellHeunDelta_def]
  rw [hβ0, hδ0, SpecialFunctions.biconfluentHeun_zero_zero hα hα2]
  congr 1
  · simp only [cornellHeunAlpha_def, cornellHeunGamma_def, abs_abs]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hω.ne']
    ring
  · simp only [cornellHeunAlpha_def, abs_abs]
    push_cast
    ring
  · rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt hω.le]

/-- **Eq. (18) Kummer form of `cornellHeunRadial` at `A = B = 0`**. -/
theorem cornellHeunRadial_zero_cornell_kummer {ωTilde : ℝ} (hω : 0 < ωTilde)
    (m ℓ lam r : ℝ) :
    cornellHeunRadial m 0 0 ωTilde |ℓ| lam r =
      r ^ (|ℓ| + 1 / 2) * Real.exp (-ωTilde * r ^ 2 / 2) *
        (Complex.kummerM ((1 / 2 + |ℓ| / 2 - lam / (4 * ωTilde) : ℝ) : ℂ)
          ((1 + |ℓ| : ℝ) : ℂ) ((ωTilde * r ^ 2 : ℝ) : ℂ)).re := by
  rw [cornellHeunRadial_def, biconfluentHeun_zero_cornell_kummer hω m ℓ lam r, abs_abs]
  congr 2
  congr 1
  field_simp [hω.ne']
  ring

private lemma ascPochhammer_eval_pos {α : ℝ} (hα : 0 < α) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval α := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma ring_choose_add_pos {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    0 < Ring.choose (α + (n : ℝ)) n := by
  have h1 : (n ! : ℝ) * Ring.multichoose (α + 1) n = (ascPochhammer ℕ n).smeval (α + 1) := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (α + 1) n
  rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1
  have h2 : (n ! : ℝ) * Ring.choose (α + (n : ℝ)) n = (ascPochhammer ℝ n).eval (α + 1) := by
    simpa [show α + 1 + (n : ℝ) - 1 = α + (n : ℝ) by ring] using h1
  have hpos : 0 < (ascPochhammer ℝ n).eval (α + 1) := ascPochhammer_eval_pos (by linarith) n
  nlinarith [show (0 : ℝ) < (n ! : ℝ) by positivity]

/-- **Unconfined radial eigenfunction collapse at `A = B = 0`** (Eq. 18 & L247): when `A = B = 0`
and `λ = radialHOEigenvalue ω̃ ℓ n_r`, `cornellHeunRadial` collapses to
`radialHOEigenfun ω̃ ℓ n_r / Ring.choose (|ℓ| + n_r) n_r`. -/
theorem cornellHeunRadial_zero_cornell_eq_genLaguerre {ωTilde : ℝ} (hω : 0 < ωTilde)
    (m ℓ : ℝ) (n_r : ℕ) (r : ℝ) :
    cornellHeunRadial m 0 0 ωTilde |ℓ| (radialHOEigenvalue ωTilde ℓ n_r) r =
      radialHOEigenfun ωTilde ℓ n_r r / Ring.choose (|ℓ| + (n_r : ℝ)) n_r := by
  rw [cornellHeunRadial_zero_cornell_kummer hω m ℓ _ r, radialHOEigenfun_def,
    radialHOEigenvalue_def]
  have hparam : ((1 / 2 + |ℓ| / 2 -
      2 * ωTilde * (2 * (n_r : ℝ) + |ℓ| + 1) / (4 * ωTilde) : ℝ) : ℂ) = -(n_r : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hω.ne']
    ring
  have hαC : ∀ j < n_r, ((|ℓ| : ℝ) : ℂ) + 1 + (j : ℂ) ≠ 0 := fun j _ h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.natCast_re,
      Complex.zero_re] at hre
    linarith [abs_nonneg ℓ, Nat.cast_nonneg (α := ℝ) j]
  have hmap := Polynomial.map_genLaguerre Complex.ofRealHom |ℓ| n_r
  have hchoose_eq : ((Ring.choose (|ℓ| + (n_r : ℝ)) n_r : ℝ) : ℂ) =
      Ring.choose (((|ℓ| : ℝ) : ℂ) + (n_r : ℂ)) n_r := by
    have he0 := congrArg (Polynomial.eval (Complex.ofRealHom 0)) hmap
    rw [Polynomial.eval_map_apply, Polynomial.eval_zero_genLaguerre, map_zero,
      Polynomial.eval_zero_genLaguerre, Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe] at he0
    exact he0
  have hchoose_pos : 0 < Ring.choose (|ℓ| + (n_r : ℝ)) n_r :=
    ring_choose_add_pos (abs_nonneg ℓ) n_r
  have hchoose_ne : Ring.choose (((|ℓ| : ℝ) : ℂ) + (n_r : ℂ)) n_r ≠ 0 :=
    hchoose_eq ▸ Complex.ofReal_ne_zero.mpr hchoose_pos.ne'
  have heval_eq :
      Polynomial.aeval ((ωTilde * r ^ 2 : ℝ) : ℂ)
        (Polynomial.genLaguerre ℂ ((|ℓ| : ℝ) : ℂ) n_r) =
        ((Polynomial.eval (ωTilde * r ^ 2) (Polynomial.genLaguerre ℝ |ℓ| n_r) : ℝ) : ℂ) := by
    have he := congrArg (Polynomial.eval (Complex.ofRealHom (ωTilde * r ^ 2))) hmap.symm
    rw [Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe,
      Complex.ofRealHom_eq_coe] at he
    simpa only [Polynomial.coe_aeval_eq_eval] using he
  rw [hparam, show ((1 + |ℓ| : ℝ) : ℂ) = ((|ℓ| : ℝ) : ℂ) + 1 by push_cast; ring,
    SpecialFunctions.kummerM_neg_nat_eq_genLaguerre hαC hchoose_ne, heval_eq, ← hchoose_eq,
    ← Complex.ofReal_div, Complex.ofReal_re]
  ring

/-- Collapse of the Cornell shifted parameters `cornellTildeLambda`, `cornellBetaSq`, and
`cornellTildeEllSq` at `A = B = 0` to the unconfined parameters of Eq. (11) (L247). -/
theorem cornell_params_zero_cornell (E Ω ℓ η m : ℝ) :
    cornellTildeLambda E Ω ℓ η m 0 0 = kgLambda E Ω ℓ η m ∧
      cornellBetaSq Ω E η 0 = kgTildeOmegaSq Ω E η ∧
      cornellTildeEllSq ℓ 0 = ℓ ^ 2 := by
  simp [cornellTildeLambda_def, kgLambda_def, cornellBetaSq_def, kgTildeOmegaSq_def,
    cornellTildeEllSq_def]

/-! ### 4. Algebraic Equivalences for Quantization and Energy Equation (Eqs. 19–21) -/

/-- **Eq. (19)**: algebraic equivalence between the Kummer
termination condition, `γ' = 4 n_r + α' + 2`, and `α' = γ' - 2 (2 n_r + 1)`. -/
theorem gamma_alpha_relation_iff (α' γ' : ℝ) (n_r : ℕ) :
    (1 / 2 + α' / 4 - γ' / 4 = -(n_r : ℝ) ↔ γ' = 4 * (n_r : ℝ) + α' + 2) ∧
      (γ' = 4 * (n_r : ℝ) + α' + 2 ↔ α' = γ' - 2 * (2 * (n_r : ℝ) + 1)) := by
  constructor <;> constructor <;> intro h <;> linarith

/-- **Eq. (20)**: for `0 < β`, the Cornell eigenvalue quantization
relation in `γ'` and `λ̃`. -/
theorem cornellTildeLambda_quantization_iff {β : ℝ} (hβ : 0 < β)
    (m A tℓ lamTilde : ℝ) (n_r : ℕ) :
    (A ^ 2 * m ^ 2 + lamTilde * β ^ 2) / β ^ 3 = 2 * (2 * (n_r : ℝ) + |tℓ| + 1) ↔
      lamTilde = 2 * β * (2 * (n_r : ℝ) + |tℓ| + 1) - m ^ 2 * A ^ 2 / β ^ 2 := by
  constructor <;> intro h <;>
    · field_simp [hβ.ne'] at h ⊢
      linarith

/-- Bridge from Eq. (19) (`γ' = 4 n_r + α' + 2`) on the Cornell parameters to Eq. (20). -/
theorem cornellHeunGamma_quantized_iff {β : ℝ} (hβ : 0 < β)
    (m A tℓ lamTilde : ℝ) (n_r : ℕ) :
    cornellHeunGamma m A lamTilde β = 4 * (n_r : ℝ) + cornellHeunAlpha tℓ + 2 ↔
      lamTilde = 2 * β * (2 * (n_r : ℝ) + |tℓ| + 1) - m ^ 2 * A ^ 2 / β ^ 2 := by
  rw [cornellHeunGamma_def, cornellHeunAlpha_def,
    show 4 * (n_r : ℝ) + 2 * |tℓ| + 2 = 2 * (2 * (n_r : ℝ) + |tℓ| + 1) by ring]
  exact cornellTildeLambda_quantization_iff hβ m A tℓ lamTilde n_r

/-- **Eq. (21)**: when `0 < cornellBetaSq Ω E η A`, the quantized
`cornellTildeLambda` condition is equivalent to `energyEq m η A B Ω ℓ n_r E`. -/
theorem cornellTildeLambda_eq_energyEq_iff {Ω E η A : ℝ}
    (hβSq : 0 < cornellBetaSq Ω E η A) (m B ℓ : ℝ) (n_r : ℕ) :
    let β := Real.sqrt (cornellBetaSq Ω E η A)
    let tℓ := Real.sqrt (cornellTildeEllSq ℓ B)
    cornellTildeLambda E Ω ℓ η m A B =
        2 * β * (2 * (n_r : ℝ) + |tℓ| + 1) - m ^ 2 * A ^ 2 / β ^ 2 ↔
      energyEq m η A B Ω ℓ n_r E := by
  intro β tℓ
  have hβ_sq : β ^ 2 = cornellBetaSq Ω E η A := Real.sq_sqrt hβSq.le
  have htℓ_abs : |tℓ| = Real.sqrt (ℓ ^ 2 + B ^ 2) := by
    dsimp only [tℓ]
    rw [cornellTildeEllSq_def, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [energyEq_iff, energyEqResidual_def, cornellTildeLambda_def, hβ_sq, htℓ_abs,
    cornellBetaSq_def]
  rw [cornellBetaSq_def] at hβSq
  dsimp only [β]
  rw [cornellBetaSq_def]
  constructor <;> intro h
  · exact ⟨hβSq, by linarith⟩
  · linarith [h.2]

/-! ### 5. Note 1: Insufficiency of Eqs. (19)–(21) when `(A, B) ≠ (0, 0)` -/

/-- **Constant-solution obstruction (Erratum 1)**: by `SpecialFunctions.bhe_const_cond`, a nonzero
constant polynomial `C c` solves the Cornell biconfluent Heun ODE only if
`4 m B / √β + (1 + 2 |ℓ̃|) (2 m A / β^{3/2}) = 0`, which is impossible for `0 < β` whenever
`0 ≤ m * A`, `0 ≤ m * B`, and `(m * A, m * B) ≠ (0, 0)`. -/
theorem cornell_bhe_const_obstruction {β : ℝ} (hβ : 0 < β) (m A B tℓ lamTilde : ℝ) :
    (∀ c : ℂ, c ≠ 0 →
      (∀ z : ℂ,
        z * deriv (deriv (fun w : ℂ ↦ (Polynomial.C c).eval w)) z +
          (1 + (cornellHeunAlpha tℓ : ℂ) - (cornellHeunBeta m A β : ℂ) * z - 2 * z ^ 2) *
            deriv (fun w : ℂ ↦ (Polynomial.C c).eval w) z +
          (((cornellHeunGamma m A lamTilde β : ℂ) - (cornellHeunAlpha tℓ : ℂ) - 2) * z -
            ((cornellHeunDelta m B β : ℂ) +
              (1 + (cornellHeunAlpha tℓ : ℂ)) * (cornellHeunBeta m A β : ℂ)) / 2) *
            (Polynomial.C c).eval z = 0) →
      4 * m * B / Real.sqrt β + (1 + 2 * |tℓ|) * (2 * m * A / β ^ (3 / 2 : ℝ)) = 0) ∧
    (0 ≤ m * A → 0 ≤ m * B → (m * A ≠ 0 ∨ m * B ≠ 0) →
      4 * m * B / Real.sqrt β + (1 + 2 * |tℓ|) * (2 * m * A / β ^ (3 / 2 : ℝ)) ≠ 0) := by
  refine ⟨fun c hc hODE ↦ ?_, fun hmA hmB hne ↦ ?_⟩
  · have hre := congrArg Complex.re (SpecialFunctions.bhe_const_cond hc hODE)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.one_re,
      Complex.ofReal_im, Complex.zero_re, cornellHeunDelta_def, cornellHeunAlpha_def,
      cornellHeunBeta_def] at hre
    linarith
  · have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    have hpow_pos : 0 < β ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hβ _
    have ht1 : 0 ≤ 4 * m * B / Real.sqrt β := by
      rw [show 4 * m * B / Real.sqrt β = 4 * (m * B) / Real.sqrt β by ring]; positivity
    have ht2 : 0 ≤ (1 + 2 * |tℓ|) * (2 * m * A / β ^ (3 / 2 : ℝ)) := by
      rw [show 2 * m * A / β ^ (3 / 2 : ℝ) = 2 * (m * A) / β ^ (3 / 2 : ℝ) by ring]; positivity
    rcases hne with hA | hB
    · have hmA_pos : 0 < m * A := lt_of_le_of_ne hmA (Ne.symm hA)
      have ht2_pos : 0 < (1 + 2 * |tℓ|) * (2 * m * A / β ^ (3 / 2 : ℝ)) := by
        rw [show 2 * m * A / β ^ (3 / 2 : ℝ) = 2 * (m * A) / β ^ (3 / 2 : ℝ) by ring]
        exact mul_pos (by linarith [abs_nonneg tℓ]) (div_pos (by linarith) hpow_pos)
      linarith
    · have hmB_pos : 0 < m * B := lt_of_le_of_ne hmB (Ne.symm hB)
      have ht1_pos : 0 < 4 * m * B / Real.sqrt β := by
        rw [show 4 * m * B / Real.sqrt β = 4 * (m * B) / Real.sqrt β by ring]
        exact div_pos (by linarith) hsqrt_pos
      linarith

/-- **No nonzero polynomial solution at `n_r = 0` when `(m A, m B) ≠ (0, 0)`**: combining
`SpecialFunctions.bhe_poly_deg_cond` with `cornell_bhe_const_obstruction`, no nonzero polynomial
solves the Cornell biconfluent Heun ODE at `n_r = 0` when `0 < β`, `0 ≤ m * A`, `0 ≤ m * B`,
and `(m * A, m * B) ≠ (0, 0)`. -/
theorem cornell_bhe_no_poly_zero_nr {β : ℝ} (hβ : 0 < β) {m A B tℓ lamTilde : ℝ}
    (hmA : 0 ≤ m * A) (hmB : 0 ≤ m * B) (hne : m * A ≠ 0 ∨ m * B ≠ 0)
    (hγ : cornellHeunGamma m A lamTilde β = cornellHeunAlpha tℓ + 2)
    {P : ℂ[X]} (hP : P ≠ 0)
    (hODE : ∀ z : ℂ,
      z * deriv (deriv (fun w : ℂ ↦ P.eval w)) z +
        (1 + (cornellHeunAlpha tℓ : ℂ) - (cornellHeunBeta m A β : ℂ) * z - 2 * z ^ 2) *
          deriv (fun w : ℂ ↦ P.eval w) z +
        (((cornellHeunGamma m A lamTilde β : ℂ) - (cornellHeunAlpha tℓ : ℂ) - 2) * z -
          ((cornellHeunDelta m B β : ℂ) +
            (1 + (cornellHeunAlpha tℓ : ℂ)) * (cornellHeunBeta m A β : ℂ)) / 2) *
          P.eval z = 0) : False := by
  have hdegC := SpecialFunctions.bhe_poly_deg_cond hP hODE
  have hγC : (cornellHeunGamma m A lamTilde β : ℂ) - (cornellHeunAlpha tℓ : ℂ) - 2 = 0 := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) hγ
    rw [Complex.ofReal_add, Complex.ofReal_ofNat] at h
    exact sub_eq_zero.mpr (by linear_combination h)
  rw [hγC, zero_eq_mul] at hdegC
  have hnat : P.natDegree = 0 := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    exact Nat.cast_eq_zero.mp (hdegC.resolve_left h2)
  have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnat
  have hc0 : P.coeff 0 ≠ 0 := fun h ↦ hP (by rw [hPC, h, map_zero])
  have hcond := (cornell_bhe_const_obstruction hβ m A B tℓ lamTilde).1 (P.coeff 0) hc0
    (by simpa [← hPC] using hODE)
  exact (cornell_bhe_const_obstruction hβ m A B tℓ lamTilde).2 hmA hmB hne hcond

/-- **Note 1 concrete counterexample (`energyEq` holds)**: at `m = η = A = B = 1`, `Ω = 0`,
`ℓ = 0`, `n_r = 0`, the positive energy `E = √(9/2 + 4√2)` satisfies Eq. (21) (and equals
`energyPos 1 1 1 1 0 0 0`). -/
theorem erratum1_counterexample_energyEq :
    energyEq 1 1 1 1 0 0 0 (Real.sqrt (9 / 2 + 4 * Real.sqrt 2)) ∧
      energyPos 1 1 1 1 0 0 0 = Real.sqrt (9 / 2 + 4 * Real.sqrt 2) := by
  have hE : energyEq 1 1 1 1 0 0 0 (Real.sqrt (9 / 2 + 4 * Real.sqrt 2)) := by
    rw [energyEq_iff, energyEqResidual_def]
    have hsq : Real.sqrt (9 / 2 + 4 * Real.sqrt 2) ^ 2 = 9 / 2 + 4 * Real.sqrt 2 :=
      Real.sq_sqrt (by positivity)
    refine ⟨by norm_num, ?_⟩
    rw [show (0 : ℝ) ^ 2 * Real.sqrt (9 / 2 + 4 * Real.sqrt 2) ^ 2 + 1 ^ 2 + 1 ^ 2 = 2 by ring,
      show (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), hsq]
    ring
  refine ⟨hE, ?_⟩
  symm
  exact energyPos_unique (by norm_num) (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hE

/-- **Note 1 concrete counterexample (super-exponential divergence)**: at the concrete ground
state `m = η = A = B = 1`, `Ω = 0`, `ℓ = 0`, `n_r = 0`, `E = √(9/2 + 4√2)` solving Eq. (21),
the corresponding Eq. (17) radial wave function diverges to `+∞` as `r → +∞`. -/
theorem erratum1_counterexample_tendsto_atTop :
    let E := Real.sqrt (9 / 2 + 4 * Real.sqrt 2)
    let β := Real.sqrt 2
    let lamTilde := cornellTildeLambda E 0 0 1 1 1 1
    Tendsto (cornellHeunRadial 1 1 1 β 1 lamTilde) atTop atTop := by
  intro E β lamTilde
  have hβ : 0 < β := Real.sqrt_pos.mpr (by norm_num)
  have hβ_sq : β ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hE_sq : E ^ 2 = 9 / 2 + 4 * Real.sqrt 2 := Real.sq_sqrt (by positivity)
  have hγ : cornellHeunGamma 1 1 lamTilde β = cornellHeunAlpha 1 + 2 := by
    dsimp only [lamTilde]
    rw [cornellHeunGamma_def, cornellHeunAlpha_def, cornellTildeLambda_def, hβ_sq,
      show β ^ 3 = 2 * β by rw [pow_succ, hβ_sq], hE_sq]
    norm_num
    field_simp [hβ.ne']
    dsimp only [β]
    ring
  let α' := cornellHeunAlpha 1
  let β' := cornellHeunBeta 1 1 β
  let δ' := cornellHeunDelta 1 1 β
  let κ : ℝ := 1 / (β * Real.sqrt β)
  have hα' : 0 ≤ α' := cornellHeunAlpha_nonneg 1
  have hβ' : 0 < β' := by dsimp [β', cornellHeunBeta]; positivity
  have hδ' : 0 < δ' := by dsimp [δ', cornellHeunDelta]; positivity
  have hgrow := SpecialFunctions.tendsto_exp_neg_mul_biconfluentHeun_atTop hα' hβ' hδ' κ
  have hσ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hcomp : Tendsto (fun r : ℝ ↦
      Real.exp (-((Real.sqrt β * r) ^ 2 / 2 + κ * (Real.sqrt β * r))) *
        (SpecialFunctions.biconfluentHeun (α' : ℂ) (β' : ℂ) ((α' + 2 : ℝ) : ℂ)
          (δ' : ℂ) ((Real.sqrt β * r : ℝ) : ℂ)).re) atTop atTop :=
    hgrow.comp (tendsto_id.const_mul_atTop hσ_pos)
  have hrpow : Tendsto (fun r : ℝ ↦ r ^ ((|(1 : ℝ)| : ℝ) + 1 / 2)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < |(1 : ℝ)| + 1 / 2)
  refine (hrpow.atTop_mul_atTop₀ hcomp).congr' (Eventually.of_forall fun r ↦ ?_)
  have hexp_arg : -(β ^ 2 * r ^ 2 + 2 * 1 * 1 * r) / (2 * β) =
      -((Real.sqrt β * r) ^ 2 / 2 + κ * (Real.sqrt β * r)) := by
    rw [mul_pow, Real.sq_sqrt hβ.le]
    dsimp only [κ]
    field_simp [hβ.ne', hσ_pos.ne']
  rw [cornellHeunRadial_def, hexp_arg, hγ, mul_assoc]

/-- **Note 1 concrete counterexample (unbounded and not `L²`)**: the exact Eq. (17) radial wave
function at `m = η = A = B = 1`, `Ω = 0`, `ℓ = 0`, `n_r = 0`, `E = √(9/2 + 4√2)` solves both the
radial ODE and the 3D KG-oscillator PDE while satisfying Eq. (21), yet is unbounded and not
square-integrable on `(0, ∞)`. -/
theorem erratum1_counterexample_unbounded_not_l2 :
    let E := Real.sqrt (9 / 2 + 4 * Real.sqrt 2)
    let β := Real.sqrt 2
    let lamTilde := cornellTildeLambda E 0 0 1 1 1 1
    let R := cornellHeunRadial 1 1 1 β 1 lamTilde
    energyEq 1 1 1 1 0 0 0 E ∧
    (∀ r : ℝ, 0 < r → cornellRadialOp lamTilde 2 1 1 1 1 R r = 0) ∧
    (∀ x : ℝ × ℝ × ℝ, 0 < x.2.1 →
      kgOscillatorOp (gursesInvMatrix 0) id gursesChi 1
          (separatedWavefun E 0 (fun r ↦ (R r : ℂ))) x -
        ((1 + cornellPotential 1 1 x.2.1 : ℝ) : ℂ) ^ 2 *
          separatedWavefun E 0 (fun r ↦ (R r : ℂ)) x = 0) ∧
    ¬ BddAbove (Set.range R) ∧
    ¬ IntegrableOn (fun r : ℝ ↦ R r ^ 2) (Set.Ioi 0) := by
  intro E β lamTilde R
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by norm_num)
  have hβ_sq : β ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htend := erratum1_counterexample_tendsto_atTop
  refine ⟨erratum1_counterexample_energyEq.1, fun r hr ↦ ?_, fun x hx ↦ ?_,
    Filter.not_bddAbove_of_tendsto_atTop htend, fun hint ↦ ?_⟩
  · have hode := cornellHeunRadial_ode hβ_pos hr 1 1 1 1 lamTilde
    rwa [hβ_sq, one_pow] at hode
  · have hsol :=
      gursesKgOscillator_cornellHeun_sol 0 1 1 E 0 1 1 (by norm_num [cornellBetaSq_def]) hx
    have hβ_eq : Real.sqrt (cornellBetaSq 0 E 1 1) = β := by
      simp only [cornellBetaSq_def, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add]
      norm_num [β]
    have htℓ_eq : Real.sqrt (cornellTildeEllSq 0 1) = 1 := by
      simp [cornellTildeEllSq_def]
    simpa only [hβ_eq, htℓ_eq] using hsol.2
  · obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually_ge_atTop 1)
    let r₀ := max M 1
    have hsub : Set.Ici r₀ ⊆ Set.Ioi 0 := fun r hr ↦ lt_of_lt_of_le (by positivity) hr
    have hge : ∀ r ∈ Set.Ici r₀, ‖(1 : ℝ)‖ ≤ R r ^ 2 := fun r hr ↦ by
      have h1 : 1 ≤ R r := hM r ((le_max_left M 1).trans hr)
      rw [Real.norm_of_nonneg zero_le_one]
      nlinarith
    have hint_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici r₀) :=
      (hint.mono_set hsub).mono' continuous_const.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ici).mono hge)
    have hbad := (integrableOn_const_iff (C := (1 : ℝ))).mp hint_one
    simp [Real.volume_Ici] at hbad

end Papers.arxiv_2110_13833

end
