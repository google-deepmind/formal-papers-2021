module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.ULDProcess
public import TauCeti.Analysis.ODE.GlobalSolution

import TauCeti.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shifted ODE Method, Coupled Arc Flows, Adaptedness, and `L_p` Moments

Constructs the discrete-time shifted ODE approximation `(\widetilde{x}_n, \widetilde{v}_n)`
(`def:shifted_ode` / `eq:linULE_2`), the auxiliary one-step shifted ODE `(x'_n, v'_n)` starting from
`(x_{t_n}, v_{t_n})`, the continuous-time arc flows `(\widehat{x}^n_t, \widehat{v}^n_t)` and
`(\wx_t, \wv_t)`, and the transformed error processes `y_n`, `\widetilde{y}_n`, `y'_n`:

* `IsTimeGrid`, `stepSize`, `constGrid`: strictly increasing time grids starting at `t_0 = 0`.
* `shiftedOdeField`, `rescaledShiftedField`, `rescaledFlow_eq_arcFlowFrom`: equivalence between
  the `[0, 1]` rescaled ODE (`eq:linULE`) in `def:shifted_ode` and the `[t_n, t_{n+1}]` formulation
  (`eq:linULE_2`).
* `arcFlowFrom`, `shiftedStepMap`, `shiftedApprox`, `hatFlow`, `arcFlow`, `primeApprox`,
  `coordTransform`, `yErr`, `yTildeErr`, `yPrimeErr`.
* `dist_arcFlowFrom_le`, `continuous_arcFlowFrom_params`: Grönwall stability in initial value,
  driving triple `(W_n, H_n, K_n)`, and time; measurability, adaptedness, and finite `L_p` moments.
* `arcV_sub_uldV_eq_integral`, `uldV_sub_arcV_eq_integral`: exact pathwise velocity expansion
  (`eq:v_expansion`) on `[t_n, t_{n+1}]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section TimeGrids

/-- A sequence of grid times `t : ℕ → ℝ` with `t 0 = 0` and strictly increasing steps
`t n < t (n + 1)`. -/
structure IsTimeGrid (t : ℕ → ℝ) : Prop where
  init_zero : t 0 = 0
  strictMono : ∀ n : ℕ, t n < t (n + 1)

/-- Step size `h_n = t_{n+1} - t_n` on a time grid `t`. -/
def stepSize (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  t (n + 1) - t n

lemma stepSize_def (t : ℕ → ℝ) (n : ℕ) : stepSize t n = t (n + 1) - t n := rfl

lemma IsTimeGrid.stepSize_pos {t : ℕ → ℝ} (ht : IsTimeGrid t) (n : ℕ) : 0 < stepSize t n :=
  sub_pos.mpr (ht.strictMono n)

lemma IsTimeGrid.le_succ {t : ℕ → ℝ} (ht : IsTimeGrid t) (n : ℕ) : t n ≤ t (n + 1) :=
  (ht.strictMono n).le

lemma IsTimeGrid.nonneg {t : ℕ → ℝ} (ht : IsTimeGrid t) : ∀ n : ℕ, 0 ≤ t n
  | 0 => ht.init_zero.symm.le
  | n + 1 => (ht.nonneg n).trans (ht.le_succ n)

lemma IsTimeGrid.mono {t : ℕ → ℝ} (ht : IsTimeGrid t) {m n : ℕ} (hmn : m ≤ n) : t m ≤ t n := by
  induction n with
  | zero =>
      have hm0 : m = 0 := Nat.le_zero.mp hmn
      subst hm0; exact le_rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (ht.le_succ k)

/-- Constant step-size grid `t_n = n * h`. -/
def constGrid (h : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * h

lemma constGrid_def (h : ℝ) (n : ℕ) : constGrid h n = (n : ℝ) * h := rfl

lemma isTimeGrid_constGrid {h : ℝ} (hh : 0 < h) : IsTimeGrid (constGrid h) where
  init_zero := by simp [constGrid]
  strictMono n := by
    simp only [constGrid, Nat.cast_add, Nat.cast_one]
    linarith

@[simp]
lemma stepSize_constGrid (h : ℝ) (n : ℕ) : stepSize (constGrid h) n = h := by
  simp [stepSize, constGrid, add_mul]

end TimeGrids

section ShiftedODEField

/-- Autonomous vector field on `Euc2 d` governing `(\widehat{x}^n, \widehat{v}^n)` and
`(\wx, \wv)` in `eq:linULE_2`. -/
noncomputable def shiftedOdeField {d : ℕ} (γ u h : ℝ) (f : Euc d → ℝ) (W_n H_n K_n : Euc d)
    (z : Euc2 d) : Euc2 d :=
  let σ := sigmaVal γ u
  let shift := σ • (H_n + (6 : ℝ) • K_n)
  vec2 (z 1 + shift)
    (-γ • (z 1 + shift) - u • gradient f (z 0) + (σ / h) • (W_n - (12 : ℝ) • K_n))

lemma shiftedOdeField_def {d : ℕ} (γ u h : ℝ) (f : Euc d → ℝ) (W_n H_n K_n : Euc d)
    (z : Euc2 d) :
    shiftedOdeField γ u h f W_n H_n K_n z =
      vec2 (z 1 + sigmaVal γ u • (H_n + (6 : ℝ) • K_n))
        (-γ • (z 1 + sigmaVal γ u • (H_n + (6 : ℝ) • K_n)) - u • gradient f (z 0) +
          (sigmaVal γ u / h) • (W_n - (12 : ℝ) • K_n)) :=
  rfl

@[simp]
lemma shiftedOdeField_zero {d : ℕ} (γ u h : ℝ) (f : Euc d → ℝ) (W_n H_n K_n : Euc d)
    (z : Euc2 d) :
    shiftedOdeField γ u h f W_n H_n K_n z 0 = z 1 + sigmaVal γ u • (H_n + (6 : ℝ) • K_n) :=
  rfl

@[simp]
lemma shiftedOdeField_one {d : ℕ} (γ u h : ℝ) (f : Euc d → ℝ) (W_n H_n K_n : Euc d)
    (z : Euc2 d) :
    shiftedOdeField γ u h f W_n H_n K_n z 1 =
      -γ • (z 1 + sigmaVal γ u • (H_n + (6 : ℝ) • K_n)) - u • gradient f (z 0) +
        (sigmaVal γ u / h) • (W_n - (12 : ℝ) • K_n) :=
  rfl

lemma shiftedOdeField_sub_eq_uldDrift_sub {d : ℕ} (γ u h : ℝ) (f : Euc d → ℝ)
    (W_n H_n K_n : Euc d) (z₁ z₂ : Euc2 d) :
    shiftedOdeField γ u h f W_n H_n K_n z₁ - shiftedOdeField γ u h f W_n H_n K_n z₂ =
      uldDrift γ u f z₁ - uldDrift γ u f z₂ := by
  apply vec2_ext
  · simp [shiftedOdeField_def, uldDrift_def]
  · simp [shiftedOdeField_def, uldDrift_def]; abel

/-- Lipschitz bound `1 + |γ| + |u| * M` for `shiftedOdeField` when `∇f` is `M`-Lipschitz. -/
lemma lipschitzWith_shiftedOdeField {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u h : ℝ) (W_n H_n K_n : Euc d) :
    LipschitzWith ⟨1 + |γ| + |u| * M, by have := hf.hM; positivity⟩
      (shiftedOdeField γ u h f W_n H_n K_n) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, shiftedOdeField_sub_eq_uldDrift_sub]
  simpa only [dist_eq_norm] using (lipschitzWith_uldDrift hf γ u).dist_le_mul z₁ z₂

/-- Rescaled shifted ODE vector field on `[0, 1]` from `def:shifted_ode` (`eq:linULE`). -/
noncomputable def rescaledShiftedField {d : ℕ} (γ u h : ℝ) (f : Euc d → ℝ) (W_n K_n : Euc d)
    (z : Euc2 d) : Euc2 d :=
  vec2 (h • z 1) (h • (-γ • z 1 - u • gradient f (z 0)) + sigmaVal γ u • (W_n - (12 : ℝ) • K_n))

lemma rescaledShiftedField_def {d : ℕ} (γ u h : ℝ) (f : Euc d → ℝ) (W_n K_n : Euc d)
    (z : Euc2 d) :
    rescaledShiftedField γ u h f W_n K_n z =
      vec2 (h • z 1)
        (h • (-γ • z 1 - u • gradient f (z 0)) + sigmaVal γ u • (W_n - (12 : ℝ) • K_n)) :=
  rfl

/-- Lipschitz bound `|h| * (1 + |γ| + |u| * M)` for `rescaledShiftedField`. -/
lemma lipschitzWith_rescaledShiftedField {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u h : ℝ) (W_n K_n : Euc d) :
    LipschitzWith ⟨|h| * (1 + |γ| + |u| * M), by have := hf.hM; positivity⟩
      (rescaledShiftedField γ u h f W_n K_n) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : rescaledShiftedField γ u h f W_n K_n z₁ -
      rescaledShiftedField γ u h f W_n K_n z₂ =
      h • (uldDrift γ u f z₁ - uldDrift γ u f z₂) := by
    apply vec2_ext <;> simp [rescaledShiftedField_def, uldDrift_def, smul_sub]
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  have hL := (lipschitzWith_uldDrift hf γ u).dist_le_mul z₁ z₂
  simp only [dist_eq_norm] at hL ⊢
  calc |h| * ‖uldDrift γ u f z₁ - uldDrift γ u f z₂‖
      ≤ |h| * ((1 + |γ| + |u| * M) * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left hL (abs_nonneg h)
    _ = |h| * (1 + |γ| + |u| * M) * ‖z₁ - z₂‖ := by ring

end ShiftedODEField

section ShiftedFlowsAndEquivalence

/-- Continuous-time local shifted ODE solution over duration `τ` starting from initial value `z`
under fixed `(W_n, H_n, K_n)` and step size `h`. -/
noncomputable def arcFlowFrom {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u h : ℝ) (W_n H_n K_n : Euc d) (z : Euc2 d) (τ : ℝ) : Euc2 d :=
  ODE.globalSolution (shiftedOdeField γ u h f W_n H_n K_n)
    (lipschitzWith_shiftedOdeField hf γ u h W_n H_n K_n) z τ

lemma arcFlowFrom_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u h : ℝ) (W_n H_n K_n : Euc d) (z : Euc2 d) (τ : ℝ) :
    arcFlowFrom hf γ u h W_n H_n K_n z τ =
      ODE.globalSolution (shiftedOdeField γ u h f W_n H_n K_n)
        (lipschitzWith_shiftedOdeField hf γ u h W_n H_n K_n) z τ :=
  rfl

@[simp]
lemma arcFlowFrom_zero {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u h : ℝ) (W_n H_n K_n : Euc d) (z : Euc2 d) :
    arcFlowFrom hf γ u h W_n H_n K_n z 0 = z :=
  ODE.globalSolution_zero _ _ _

lemma continuous_arcFlowFrom {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u h : ℝ) (W_n H_n K_n : Euc d) (z : Euc2 d) :
    Continuous (arcFlowFrom hf γ u h W_n H_n K_n z) :=
  ODE.continuous_globalSolution_apply _ _ _

lemma hasDerivAt_arcFlowFrom {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u h : ℝ) (W_n H_n K_n : Euc d) (z : Euc2 d) (τ : ℝ) :
    HasDerivAt (arcFlowFrom hf γ u h W_n H_n K_n z)
      (shiftedOdeField γ u h f W_n H_n K_n (arcFlowFrom hf γ u h W_n H_n K_n z τ)) τ :=
  ODE.hasDerivAt_globalSolution _ _ _ _

lemma arcFlowFrom_eq_integral {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u h : ℝ) (W_n H_n K_n : Euc d) (z : Euc2 d) (τ : ℝ) :
    arcFlowFrom hf γ u h W_n H_n K_n z τ =
      z + ∫ s in (0 : ℝ)..τ,
        shiftedOdeField γ u h f W_n H_n K_n (arcFlowFrom hf γ u h W_n H_n K_n z s) :=
  ODE.globalSolution_eq_integral _ _ _ _

lemma arcFlowFrom_sub_eq_integral {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u h : ℝ) (W_n H_n K_n : Euc d) (z : Euc2 d) (a b : ℝ) :
    arcFlowFrom hf γ u h W_n H_n K_n z b - arcFlowFrom hf γ u h W_n H_n K_n z a =
      ∫ s in a..b,
        shiftedOdeField γ u h f W_n H_n K_n (arcFlowFrom hf γ u h W_n H_n K_n z s) := by
  have hcont : Continuous fun s ↦
      shiftedOdeField γ u h f W_n H_n K_n (arcFlowFrom hf γ u h W_n H_n K_n z s) :=
    (lipschitzWith_shiftedOdeField hf γ u h W_n H_n K_n).continuous.comp
      (continuous_arcFlowFrom hf γ u h W_n H_n K_n z)
  have hb := arcFlowFrom_eq_integral hf γ u h W_n H_n K_n z b
  have ha := arcFlowFrom_eq_integral hf γ u h W_n H_n K_n z a
  rw [hb, ha]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 a) (hcont.intervalIntegrable (μ := volume) a b)
  rw [← hadd]
  abel

/-- One step of the shifted ODE method (`Section 2.4` item 2). -/
noncomputable def shiftedStepMap {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u h : ℝ) (W_n H_n K_n : Euc d) (z : Euc2 d) : Euc2 d :=
  arcFlowFrom hf γ u h W_n H_n K_n z h + vec2 0 (((12 : ℝ) * sigmaVal γ u) • K_n)

lemma shiftedStepMap_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u h : ℝ) (W_n H_n K_n : Euc d) (z : Euc2 d) :
    shiftedStepMap hf γ u h W_n H_n K_n z =
      arcFlowFrom hf γ u h W_n H_n K_n z h + vec2 0 (((12 : ℝ) * sigmaVal γ u) • K_n) :=
  rfl

/-- Rescaled `[0, 1]` flow `(\overline{x}^n_s, \overline{v}^n_s)` from `def:shifted_ode`
(`eq:linULE`). -/
noncomputable def rescaledFlow {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u h : ℝ) (W_n H_n K_n : Euc d) (z : Euc2 d) (s : ℝ) : Euc2 d :=
  ODE.globalSolution (rescaledShiftedField γ u h f W_n K_n)
    (lipschitzWith_rescaledShiftedField hf γ u h W_n K_n)
    (z + vec2 0 (sigmaVal γ u • (H_n + (6 : ℝ) • K_n))) s

/-- Equivalence between `def:shifted_ode` (`eq:linULE`) and `Section 2.4` (`eq:linULE_2`):
reparameterizing `s ↦ s * h` with initial shift `σ (H_n + 6 K_n)` recovers `rescaledFlow`. -/
theorem rescaledFlow_eq_arcFlowFrom {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {h : ℝ} (hh : h ≠ 0) (W_n H_n K_n : Euc d) (z : Euc2 d) (s : ℝ) :
    rescaledFlow hf γ u h W_n H_n K_n z s =
      arcFlowFrom hf γ u h W_n H_n K_n z (s * h) +
        vec2 0 (sigmaVal γ u • (H_n + (6 : ℝ) • K_n)) := by
  let shiftVec : Euc2 d := vec2 0 (sigmaVal γ u • (H_n + (6 : ℝ) • K_n))
  let ψ : ℝ → Euc2 d := fun r ↦ arcFlowFrom hf γ u h W_n H_n K_n z (r * h) + shiftVec
  have hψ_deriv : ∀ r : ℝ, HasDerivAt ψ (rescaledShiftedField γ u h f W_n K_n (ψ r)) r := by
    intro r
    have hc : HasDerivAt (fun τ ↦ τ * h) h r := by simpa using (hasDerivAt_id r).mul_const h
    have hd := ((hasDerivAt_arcFlowFrom hf γ u h W_n H_n K_n z (r * h)).scomp r hc).add_const
      shiftVec
    refine hd.congr_deriv ?_
    apply vec2_ext
    · simp [ψ, shiftVec, rescaledShiftedField_def, smul_add]
    · dsimp only [ψ, shiftVec, rescaledShiftedField_def]
      rw [PiLp.smul_apply, shiftedOdeField_one]
      simp only [vec2_zero, vec2_one, PiLp.add_apply, add_zero]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
  have heq := ODE.eq_globalSolution (rescaledShiftedField γ u h f W_n K_n)
    (lipschitzWith_rescaledShiftedField hf γ u h W_n K_n) hψ_deriv
  have hψ0 : ψ 0 = z + shiftVec := by simp [ψ]
  rw [hψ0] at heq
  exact (congrFun heq s).symm

/-- Exact match at `s = 1` between `def:shifted_ode` and `shiftedStepMap` (`eq:linULE_2`). -/
theorem rescaledFlow_one_sub_eq_shiftedStepMap {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u : ℝ) {h : ℝ} (hh : h ≠ 0) (W_n H_n K_n : Euc d)
    (z : Euc2 d) :
    rescaledFlow hf γ u h W_n H_n K_n z 1 - vec2 0 (sigmaVal γ u • (H_n - (6 : ℝ) • K_n)) =
      shiftedStepMap hf γ u h W_n H_n K_n z := by
  rw [rescaledFlow_eq_arcFlowFrom hf γ u hh W_n H_n K_n z 1, one_mul, shiftedStepMap_def]
  apply vec2_ext
  · simp
  · simp; module

/-- Shifted ODE approximation chain `{(\widetilde{x}_n, \widetilde{v}_n)}_{n ≥ 0}` on grid `t`
driven by Brownian path `W` from initial state `zTilde₀`. -/
noncomputable def shiftedApprox {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (zTilde₀ : Euc2 d) : ℕ → Euc2 d
  | 0 => zTilde₀
  | n + 1 =>
      let W_n := W (t (n + 1)) - W (t n)
      let H_n := brownianH W (t n) (t (n + 1))
      let K_n := brownianK W (t n) (t (n + 1))
      shiftedStepMap hf γ u (stepSize t n) W_n H_n K_n (shiftedApprox hf γ u t W zTilde₀ n)

/-- Shifted position `\widetilde{x}_n`. -/
noncomputable def shiftedX {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (zTilde₀ : Euc2 d) (n : ℕ) : Euc d :=
  shiftedApprox hf γ u t W zTilde₀ n 0

/-- Shifted velocity `\widetilde{v}_n`. -/
noncomputable def shiftedV {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (zTilde₀ : Euc2 d) (n : ℕ) : Euc d :=
  shiftedApprox hf γ u t W zTilde₀ n 1

/-- Continuous-time shifted ODE arc `(\widehat{x}^n_s, \widehat{v}^n_s)` starting from
`(\widetilde{x}_n, \widetilde{v}_n)` at `s = t_n`. -/
noncomputable def hatFlow {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (zTilde₀ : Euc2 d) (n : ℕ) (s : ℝ) : Euc2 d :=
  let W_n := W (t (n + 1)) - W (t n)
  let H_n := brownianH W (t n) (t (n + 1))
  let K_n := brownianK W (t n) (t (n + 1))
  arcFlowFrom hf γ u (stepSize t n) W_n H_n K_n (shiftedApprox hf γ u t W zTilde₀ n) (s - t n)

/-- Continuous-time shifted ODE arc `(\wx_s, \wv_s)` starting from the true diffusion
`(x_{t_n}, v_{t_n})` at `s = t_n`. -/
noncomputable def arcFlow {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) (s : ℝ) : Euc2 d :=
  let W_n := W (t (n + 1)) - W (t n)
  let H_n := brownianH W (t n) (t (n + 1))
  let K_n := brownianK W (t n) (t (n + 1))
  arcFlowFrom hf γ u (stepSize t n) W_n H_n K_n (uldFlow γ u f W z₀ (t n)) (s - t n)

/-- Auxiliary one-step shifted ODE position component `\wx_s`. -/
noncomputable def arcX {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) (s : ℝ) : Euc d :=
  arcFlow hf γ u t W z₀ n s 0

/-- Auxiliary one-step shifted ODE velocity component `\wv_s`. -/
noncomputable def arcV {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) (s : ℝ) : Euc d :=
  arcFlow hf γ u t W z₀ n s 1

/-- Auxiliary one-step shifted ODE sequence `{(x'_n, v'_n)}_{n ≥ 0}` from `Section 2.4`
item 3 (`(x'_0, v'_0) = (x_0, v_0)`). -/
noncomputable def primeApprox {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) : ℕ → Euc2 d
  | 0 => z₀
  | n + 1 =>
      let W_n := W (t (n + 1)) - W (t n)
      let H_n := brownianH W (t n) (t (n + 1))
      let K_n := brownianK W (t n) (t (n + 1))
      shiftedStepMap hf γ u (stepSize t n) W_n H_n K_n (uldFlow γ u f W z₀ (t n))

/-- Auxiliary position `x'_n`. -/
noncomputable def primeX {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) : Euc d :=
  primeApprox hf γ u t W z₀ n 0

/-- Auxiliary velocity `v'_n`. -/
noncomputable def primeV {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) : Euc d :=
  primeApprox hf γ u t W z₀ n 1

lemma shiftedApprox_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (zTilde₀ : Euc2 d) (n : ℕ) :
    shiftedApprox hf γ u t W zTilde₀ n =
      Nat.rec zTilde₀
        (fun k acc ↦ shiftedStepMap hf γ u (stepSize t k) (W (t (k + 1)) - W (t k))
          (brownianH W (t k) (t (k + 1))) (brownianK W (t k) (t (k + 1))) acc) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simpa only [shiftedApprox] using
      congrArg (shiftedStepMap hf γ u (stepSize t k) (W (t (k + 1)) - W (t k))
        (brownianH W (t k) (t (k + 1))) (brownianK W (t k) (t (k + 1)))) ih

lemma shiftedX_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (zTilde₀ : Euc2 d) (n : ℕ) :
    shiftedX hf γ u t W zTilde₀ n = shiftedApprox hf γ u t W zTilde₀ n 0 := rfl

lemma shiftedV_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (zTilde₀ : Euc2 d) (n : ℕ) :
    shiftedV hf γ u t W zTilde₀ n = shiftedApprox hf γ u t W zTilde₀ n 1 := rfl

lemma arcX_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) (s : ℝ) :
    arcX hf γ u t W z₀ n s = arcFlow hf γ u t W z₀ n s 0 := rfl

lemma arcV_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) (s : ℝ) :
    arcV hf γ u t W z₀ n s = arcFlow hf γ u t W z₀ n s 1 := rfl

lemma primeApprox_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) :
    primeApprox hf γ u t W z₀ n =
      Nat.rec z₀
        (fun k _ ↦ shiftedStepMap hf γ u (stepSize t k) (W (t (k + 1)) - W (t k))
          (brownianH W (t k) (t (k + 1))) (brownianK W (t k) (t (k + 1)))
          (uldFlow γ u f W z₀ (t k))) n := by
  cases n <;> rfl

lemma primeX_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) :
    primeX hf γ u t W z₀ n = primeApprox hf γ u t W z₀ n 0 := rfl

lemma primeV_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) :
    primeV hf γ u t W z₀ n = primeApprox hf γ u t W z₀ n 1 := rfl

lemma hatFlow_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (zTilde₀ : Euc2 d) (n : ℕ) (s : ℝ) :
    hatFlow hf γ u t W zTilde₀ n s =
      arcFlowFrom hf γ u (stepSize t n) (W (t (n + 1)) - W (t n))
        (brownianH W (t n) (t (n + 1))) (brownianK W (t n) (t (n + 1)))
        (shiftedApprox hf γ u t W zTilde₀ n) (s - t n) :=
  rfl

lemma arcFlow_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) (s : ℝ) :
    arcFlow hf γ u t W z₀ n s =
      arcFlowFrom hf γ u (stepSize t n) (W (t (n + 1)) - W (t n))
        (brownianH W (t n) (t (n + 1))) (brownianK W (t n) (t (n + 1)))
        (uldFlow γ u f W z₀ (t n)) (s - t n) :=
  rfl

lemma shiftedApprox_zero {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (zTilde₀ : Euc2 d) :
    shiftedApprox hf γ u t W zTilde₀ 0 = zTilde₀ := rfl

lemma shiftedApprox_succ_step {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (zTilde₀ : Euc2 d) (n : ℕ) :
    shiftedApprox hf γ u t W zTilde₀ (n + 1) =
      shiftedStepMap hf γ u (stepSize t n) (W (t (n + 1)) - W (t n))
        (brownianH W (t n) (t (n + 1))) (brownianK W (t n) (t (n + 1)))
        (shiftedApprox hf γ u t W zTilde₀ n) :=
  rfl

lemma shiftedApprox_succ {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (zTilde₀ : Euc2 d) (n : ℕ) :
    shiftedApprox hf γ u t W zTilde₀ (n + 1) =
      hatFlow hf γ u t W zTilde₀ n (t (n + 1)) +
        vec2 0 (((12 : ℝ) * sigmaVal γ u) • brownianK W (t n) (t (n + 1))) := by
  simp [shiftedApprox, hatFlow, shiftedStepMap, stepSize]

lemma primeApprox_zero {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) :
    primeApprox hf γ u t W z₀ 0 = z₀ := rfl

lemma primeApprox_succ {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) :
    primeApprox hf γ u t W z₀ (n + 1) =
      arcFlow hf γ u t W z₀ n (t (n + 1)) +
        vec2 0 (((12 : ℝ) * sigmaVal γ u) • brownianK W (t n) (t (n + 1))) := by
  simp [primeApprox, arcFlow, shiftedStepMap, stepSize]

lemma shiftedApprox_succ_sub_primeApprox_succ {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ zTilde₀ : Euc2 d)
    (n : ℕ) :
    shiftedApprox hf γ u t W zTilde₀ (n + 1) - primeApprox hf γ u t W z₀ (n + 1) =
      hatFlow hf γ u t W zTilde₀ n (t (n + 1)) - arcFlow hf γ u t W z₀ n (t (n + 1)) := by
  rw [shiftedApprox_succ, primeApprox_succ]
  abel

@[simp]
lemma arcFlow_start {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) :
    arcFlow hf γ u t W z₀ n (t n) = uldFlow γ u f W z₀ (t n) := by
  simp [arcFlow]

@[simp]
lemma arcX_start {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) :
    arcX hf γ u t W z₀ n (t n) = uldX γ u f W z₀ (t n) := by
  rw [arcX, arcFlow_start, uldX_def]

@[simp]
lemma arcV_start {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) :
    arcV hf γ u t W z₀ n (t n) = uldV γ u f W z₀ (t n) := by
  rw [arcV, arcFlow_start, uldV_def]

lemma continuous_arcFlow {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) :
    Continuous (arcFlow hf γ u t W z₀ n) :=
  (continuous_arcFlowFrom hf γ u (stepSize t n) _ _ _ _).comp (continuous_id.sub continuous_const)

lemma continuous_arcX {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) :
    Continuous (arcX hf γ u t W z₀ n) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp (continuous_arcFlow hf γ u t W z₀ n)

lemma continuous_arcV {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) :
    Continuous (arcV hf γ u t W z₀ n) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp (continuous_arcFlow hf γ u t W z₀ n)

lemma continuous_hatFlow {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (zTilde₀ : Euc2 d) (n : ℕ) :
    Continuous (hatFlow hf γ u t W zTilde₀ n) :=
  (continuous_arcFlowFrom hf γ u (stepSize t n) _ _ _ _).comp (continuous_id.sub continuous_const)

/-- Linear coordinate transformation `z = (x, v) ↦ (λ x + v, η x + v)` from
`eq:coordinate_change` (`η = γ - λ`). -/
def coordTransform {d : ℕ} (γ lam : ℝ) (z : Euc2 d) : Euc2 d :=
  vec2 (lam • z 0 + z 1) (etaVal γ lam • z 0 + z 1)

lemma coordTransform_def {d : ℕ} (γ lam : ℝ) (z : Euc2 d) :
    coordTransform γ lam z = vec2 (lam • z 0 + z 1) (etaVal γ lam • z 0 + z 1) :=
  rfl

@[simp]
lemma coordTransform_zero {d : ℕ} (γ lam : ℝ) (z : Euc2 d) :
    coordTransform γ lam z 0 = lam • z 0 + z 1 := rfl

@[simp]
lemma coordTransform_one {d : ℕ} (γ lam : ℝ) (z : Euc2 d) :
    coordTransform γ lam z 1 = etaVal γ lam • z 0 + z 1 := rfl

lemma coordTransform_sub {d : ℕ} (γ lam : ℝ) (z₁ z₂ : Euc2 d) :
    coordTransform γ lam (z₁ - z₂) = coordTransform γ lam z₁ - coordTransform γ lam z₂ := by
  apply vec2_ext <;> simp [coordTransform_def, smul_sub] <;> abel

lemma coordTransform_add {d : ℕ} (γ lam : ℝ) (z₁ z₂ : Euc2 d) :
    coordTransform γ lam (z₁ + z₂) = coordTransform γ lam z₁ + coordTransform γ lam z₂ := by
  apply vec2_ext <;> simp [coordTransform_def, smul_add] <;> abel

lemma continuous_coordTransform {d : ℕ} (γ lam : ℝ) :
    Continuous (coordTransform (d := d) γ lam) := by
  refine continuous_vec2.comp (Continuous.prodMk ?_ ?_)
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).const_smul lam).add
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1)
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).const_smul (etaVal γ lam)).add
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1)

lemma norm_coordTransform_le {d : ℕ} (γ lam : ℝ) (z : Euc2 d) :
    ‖coordTransform γ lam z‖ ≤ (|lam| + |etaVal γ lam| + 2) * ‖z‖ := by
  have h0 : ‖z 0‖ ≤ ‖z‖ := norm_fst_le_vec2 z
  have h1 : ‖z 1‖ ≤ ‖z‖ := norm_snd_le_vec2 z
  have hsq : ‖coordTransform γ lam z‖ ^ 2 ≤ ((|lam| + |etaVal γ lam| + 2) * ‖z‖) ^ 2 := by
    rw [coordTransform_def, norm_vec2_sq]
    have ha : ‖lam • z 0 + z 1‖ ≤ (|lam| + 1) * ‖z‖ := by
      calc ‖lam • z 0 + z 1‖ ≤ ‖lam • z 0‖ + ‖z 1‖ := norm_add_le _ _
        _ = |lam| * ‖z 0‖ + ‖z 1‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |lam| * ‖z‖ + ‖z‖ := by gcongr
        _ = (|lam| + 1) * ‖z‖ := by ring
    have hb : ‖etaVal γ lam • z 0 + z 1‖ ≤ (|etaVal γ lam| + 1) * ‖z‖ := by
      calc ‖etaVal γ lam • z 0 + z 1‖ ≤ ‖etaVal γ lam • z 0‖ + ‖z 1‖ := norm_add_le _ _
        _ = |etaVal γ lam| * ‖z 0‖ + ‖z 1‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |etaVal γ lam| * ‖z‖ + ‖z‖ := by gcongr
        _ = (|etaVal γ lam| + 1) * ‖z‖ := by ring
    have ha2 : ‖lam • z 0 + z 1‖ ^ 2 ≤ ((|lam| + 1) * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ha 2
    have hb2 : ‖etaVal γ lam • z 0 + z 1‖ ^ 2 ≤ ((|etaVal γ lam| + 1) * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hsum : ((|lam| + 1) * ‖z‖) ^ 2 + ((|etaVal γ lam| + 1) * ‖z‖) ^ 2 ≤
        ((|lam| + |etaVal γ lam| + 2) * ‖z‖) ^ 2 := by
      have ha_nn : 0 ≤ (|lam| + 1) * ‖z‖ := by positivity
      have hb_nn : 0 ≤ (|etaVal γ lam| + 1) * ‖z‖ := by positivity
      nlinarith
    exact (add_le_add ha2 hb2).trans hsum
  exact le_of_sq_le_sq hsq (by positivity)

/-- Error process `y_n` between `(\widetilde{x}_n, \widetilde{v}_n)` and `(x_{t_n}, v_{t_n})`
in the `(\lambda, \eta)` coordinates (`Section 2.4`). -/
noncomputable def yErr {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (lam : ℝ) (W : ℝ → Euc d) (z₀ zTilde₀ : Euc2 d) (n : ℕ) : Euc2 d :=
  coordTransform γ lam (shiftedApprox hf γ u t W zTilde₀ n - uldFlow γ u f W z₀ (t n))

/-- Contracted error `\widetilde{y}_n` between `(\widetilde{x}_n, \widetilde{v}_n)` and
`(x'_n, v'_n)`. -/
noncomputable def yTildeErr {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (lam : ℝ) (W : ℝ → Euc d) (z₀ zTilde₀ : Euc2 d) (n : ℕ) : Euc2 d :=
  coordTransform γ lam (shiftedApprox hf γ u t W zTilde₀ n - primeApprox hf γ u t W z₀ n)

/-- Local error `y'_n` between `(x'_n, v'_n)` and `(x_{t_n}, v_{t_n})`. -/
noncomputable def yPrimeErr {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (lam : ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) : Euc2 d :=
  coordTransform γ lam (primeApprox hf γ u t W z₀ n - uldFlow γ u f W z₀ (t n))

lemma yErr_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (lam : ℝ) (W : ℝ → Euc d) (z₀ zTilde₀ : Euc2 d) (n : ℕ) :
    yErr hf γ u t lam W z₀ zTilde₀ n =
      coordTransform γ lam (shiftedApprox hf γ u t W zTilde₀ n - uldFlow γ u f W z₀ (t n)) :=
  rfl

lemma yTildeErr_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (lam : ℝ) (W : ℝ → Euc d) (z₀ zTilde₀ : Euc2 d) (n : ℕ) :
    yTildeErr hf γ u t lam W z₀ zTilde₀ n =
      coordTransform γ lam (shiftedApprox hf γ u t W zTilde₀ n - primeApprox hf γ u t W z₀ n) :=
  rfl

lemma yPrimeErr_def {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (lam : ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) :
    yPrimeErr hf γ u t lam W z₀ n =
      coordTransform γ lam (primeApprox hf γ u t W z₀ n - uldFlow γ u f W z₀ (t n)) :=
  rfl

lemma yErr_eq_yPrimeErr_add_yTildeErr {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u : ℝ) (t : ℕ → ℝ) (lam : ℝ) (W : ℝ → Euc d)
    (z₀ zTilde₀ : Euc2 d) (n : ℕ) :
    yErr hf γ u t lam W z₀ zTilde₀ n =
      yPrimeErr hf γ u t lam W z₀ n + yTildeErr hf γ u t lam W z₀ zTilde₀ n := by
  simp only [yErr, yPrimeErr, yTildeErr, ← coordTransform_add]
  congr 1
  abel

end ShiftedFlowsAndEquivalence

section ArcIntegralsAndVExpansion

lemma arcX_sub_eq_integral {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) (a b : ℝ) :
    arcX hf γ u t W z₀ n b - arcX hf γ u t W z₀ n a =
      ∫ r in a..b, (arcV hf γ u t W z₀ n r +
        sigmaVal γ u • (brownianH W (t n) (t (n + 1)) +
          (6 : ℝ) • brownianK W (t n) (t (n + 1)))) := by
  let W_n := W (t (n + 1)) - W (t n)
  let H_n := brownianH W (t n) (t (n + 1))
  let K_n := brownianK W (t n) (t (n + 1))
  let z_n := uldFlow γ u f W z₀ (t n)
  let L0 : Euc2 d →L[ℝ] Euc d := PiLp.proj 2 (fun _ : Fin 2 ↦ Euc d) 0
  have hsub := arcFlowFrom_sub_eq_integral hf γ u (stepSize t n) W_n H_n K_n z_n (a - t n) (b - t n)
  have hL0 := congrArg L0 hsub
  have hcont : Continuous fun s ↦ shiftedOdeField γ u (stepSize t n) f W_n H_n K_n
      (arcFlowFrom hf γ u (stepSize t n) W_n H_n K_n z_n s) :=
    (lipschitzWith_shiftedOdeField hf γ u (stepSize t n) W_n H_n K_n).continuous.comp
      (continuous_arcFlowFrom hf γ u (stepSize t n) W_n H_n K_n z_n)
  have hcomm := L0.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) (a - t n) (b - t n))
  change arcX hf γ u t W z₀ n b - arcX hf γ u t W z₀ n a =
    L0 (∫ s in (a - t n)..(b - t n), _) at hL0
  rw [← hcomm] at hL0
  rw [hL0]
  have hpt : (fun s ↦ L0 (shiftedOdeField γ u (stepSize t n) f W_n H_n K_n
      (arcFlowFrom hf γ u (stepSize t n) W_n H_n K_n z_n s))) =
      fun s ↦ arcFlowFrom hf γ u (stepSize t n) W_n H_n K_n z_n s 1 +
        sigmaVal γ u • (H_n + (6 : ℝ) • K_n) := rfl
  rw [hpt]
  have hcomp := intervalIntegral.integral_comp_sub_right
    (fun s ↦ arcFlowFrom hf γ u (stepSize t n) W_n H_n K_n z_n s 1 +
      sigmaVal γ u • (H_n + (6 : ℝ) • K_n)) (t n) (a := a) (b := b)
  exact hcomp.symm

lemma hasDerivAt_arcX {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) (r : ℝ) :
    HasDerivAt (arcX hf γ u t W z₀ n)
      (arcV hf γ u t W z₀ n r +
        sigmaVal γ u • (brownianH W (t n) (t (n + 1)) +
          (6 : ℝ) • brownianK W (t n) (t (n + 1)))) r := by
  have hcont : Continuous fun r' ↦ arcV hf γ u t W z₀ n r' +
      sigmaVal γ u • (brownianH W (t n) (t (n + 1)) +
        (6 : ℝ) • brownianK W (t n) (t (n + 1))) :=
    (continuous_arcV hf γ u t W z₀ n).add continuous_const
  have hprim := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable (μ := volume) (t n) r)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 r)) hcont.continuousAt
  refine (hprim.const_add (arcX hf γ u t W z₀ n (t n))).congr_of_eventuallyEq
    (.of_forall fun s ↦ ?_)
  exact eq_add_of_sub_eq' (arcX_sub_eq_integral hf γ u t W z₀ n (t n) s)

lemma arcV_sub_eq_integral {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) (a b : ℝ) :
    arcV hf γ u t W z₀ n b - arcV hf γ u t W z₀ n a =
      -γ • (∫ r in a..b, (arcV hf γ u t W z₀ n r +
        sigmaVal γ u • (brownianH W (t n) (t (n + 1)) +
          (6 : ℝ) • brownianK W (t n) (t (n + 1))))) -
        u • (∫ r in a..b, gradient f (arcX hf γ u t W z₀ n r)) +
        ((b - a) / stepSize t n * sigmaVal γ u) •
          (W (t (n + 1)) - W (t n) - (12 : ℝ) • brownianK W (t n) (t (n + 1))) := by
  let W_n := W (t (n + 1)) - W (t n)
  let H_n := brownianH W (t n) (t (n + 1))
  let K_n := brownianK W (t n) (t (n + 1))
  let z_n := uldFlow γ u f W z₀ (t n)
  let h_n := stepSize t n
  let L1 : Euc2 d →L[ℝ] Euc d := PiLp.proj 2 (fun _ : Fin 2 ↦ Euc d) 1
  have hsub := arcFlowFrom_sub_eq_integral hf γ u h_n W_n H_n K_n z_n (a - t n) (b - t n)
  have hL1 := congrArg L1 hsub
  have hcont : Continuous fun s ↦ shiftedOdeField γ u h_n f W_n H_n K_n
      (arcFlowFrom hf γ u h_n W_n H_n K_n z_n s) :=
    (lipschitzWith_shiftedOdeField hf γ u h_n W_n H_n K_n).continuous.comp
      (continuous_arcFlowFrom hf γ u h_n W_n H_n K_n z_n)
  have hcomm := L1.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) (a - t n) (b - t n))
  change arcV hf γ u t W z₀ n b - arcV hf γ u t W z₀ n a =
    L1 (∫ s in (a - t n)..(b - t n), _) at hL1
  rw [← hcomm] at hL1
  have hcomp := intervalIntegral.integral_comp_sub_right
    (fun s ↦ L1 (shiftedOdeField γ u h_n f W_n H_n K_n
      (arcFlowFrom hf γ u h_n W_n H_n K_n z_n s))) (t n) (a := a) (b := b)
  rw [hL1, ← hcomp]
  have hv_int : IntervalIntegrable (fun r ↦ -γ • (arcV hf γ u t W z₀ n r +
      sigmaVal γ u • (H_n + (6 : ℝ) • K_n))) volume a b :=
    (((continuous_arcV hf γ u t W z₀ n).add continuous_const).const_smul
      (-γ)).intervalIntegrable (μ := volume) a b
  have hg_int : IntervalIntegrable (fun r ↦ u • gradient f (arcX hf γ u t W z₀ n r))
      volume a b :=
    ((hf.lipschitzWith_gradient.continuous.comp
      (continuous_arcX hf γ u t W z₀ n)).const_smul u).intervalIntegrable (μ := volume) a b
  have hc_int : IntervalIntegrable (fun _ : ℝ ↦
      (sigmaVal γ u / h_n) • (W_n - (12 : ℝ) • K_n)) volume a b :=
    intervalIntegrable_const (μ := volume)
  have hpt : (fun r ↦ L1 (shiftedOdeField γ u h_n f W_n H_n K_n
      (arcFlowFrom hf γ u h_n W_n H_n K_n z_n (r - t n)))) =
      fun r ↦ (-γ • (arcV hf γ u t W z₀ n r + sigmaVal γ u • (H_n + (6 : ℝ) • K_n)) -
        u • gradient f (arcX hf γ u t W z₀ n r)) +
        (sigmaVal γ u / h_n) • (W_n - (12 : ℝ) • K_n) := by
    funext r; rfl
  rw [hpt, intervalIntegral.integral_add (hv_int.sub hg_int) hc_int,
    intervalIntegral.integral_sub hv_int hg_int, intervalIntegral.integral_smul,
    intervalIntegral.integral_smul, intervalIntegral.integral_const, smul_smul,
    show (b - a) * (sigmaVal γ u / h_n) = (b - a) / h_n * sigmaVal γ u by ring]

/-- Velocity expansion (`eq:v_expansion`) on `[t_n, t_{n+1}]`:
`\wv_r - v_r = γ ∫_{t_n}^r (v_s - \wv_s) ds + u ∫_{t_n}^r (∇f(x_s) - ∇f(\wx_s)) ds`
`- σ B_{t_n, r} - γ σ (H_n + 6 K_n)(r - t_n) - 12 σ K_n ((r - t_n) / h_n)`. -/
theorem arcV_sub_uldV_eq_integral {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (n : ℕ) {r : ℝ}
    (_hr : r ∈ Icc (t n) (t (n + 1))) :
    arcV hf γ u t W z₀ n r - uldV γ u f W z₀ r =
      γ • (∫ s in (t n)..r, (uldV γ u f W z₀ s - arcV hf γ u t W z₀ n s)) +
        u • (∫ s in (t n)..r, (gradient f (uldX γ u f W z₀ s) -
          gradient f (arcX hf γ u t W z₀ n s))) -
        sigmaVal γ u • (brownianBridgePiecewise W (t n) (t (n + 1)) r -
          brownianBridgePiecewise W (t n) (t (n + 1)) (t n)) -
        (γ * sigmaVal γ u * (r - t n)) • (brownianH W (t n) (t (n + 1)) +
          (6 : ℝ) • brownianK W (t n) (t (n + 1))) -
        ((12 : ℝ) * sigmaVal γ u * ((r - t n) / stepSize t n)) •
          brownianK W (t n) (t (n + 1)) := by
  let W_n := W (t (n + 1)) - W (t n)
  let H_n := brownianH W (t n) (t (n + 1))
  let K_n := brownianK W (t n) (t (n + 1))
  let σ := sigmaVal γ u
  let h_n := stepSize t n
  have h_arc := arcV_sub_eq_integral hf γ u t W z₀ n (t n) r
  have h_uld := uldV_sub_eq_integral hf γ u hW z₀ (t n) r
  have h_start : arcV hf γ u t W z₀ n (t n) = uldV γ u f W z₀ (t n) :=
    arcV_start hf γ u t W z₀ n
  have hsub : arcV hf γ u t W z₀ n r - uldV γ u f W z₀ r =
      (arcV hf γ u t W z₀ n r - arcV hf γ u t W z₀ n (t n)) -
        (uldV γ u f W z₀ r - uldV γ u f W z₀ (t n)) := by
    rw [h_start]; abel
  rw [hsub, h_arc, h_uld]
  have hv_arc : IntervalIntegrable (arcV hf γ u t W z₀ n) volume (t n) r :=
    (continuous_arcV hf γ u t W z₀ n).intervalIntegrable (μ := volume) _ _
  have hv_uld : IntervalIntegrable (uldV γ u f W z₀) volume (t n) r :=
    (continuous_uldV hf γ u hW z₀).intervalIntegrable (μ := volume) _ _
  have hg_arc : IntervalIntegrable (fun s ↦ gradient f (arcX hf γ u t W z₀ n s))
      volume (t n) r :=
    (hf.lipschitzWith_gradient.continuous.comp
      (continuous_arcX hf γ u t W z₀ n)).intervalIntegrable (μ := volume) _ _
  have hg_uld : IntervalIntegrable (fun s ↦ gradient f (uldX γ u f W z₀ s)) volume (t n) r :=
    (hf.lipschitzWith_gradient.continuous.comp
      (continuous_uldX hf γ u hW z₀)).intervalIntegrable (μ := volume) _ _
  have hint_v : (∫ s in (t n)..r, (arcV hf γ u t W z₀ n s + σ • (H_n + (6 : ℝ) • K_n))) =
      (∫ s in (t n)..r, arcV hf γ u t W z₀ n s) +
        ((r - t n) * σ) • (H_n + (6 : ℝ) • K_n) := by
    rw [intervalIntegral.integral_add hv_arc (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const, smul_smul]
  have hint_v_diff : (∫ s in (t n)..r, (uldV γ u f W z₀ s - arcV hf γ u t W z₀ n s)) =
      (∫ s in (t n)..r, uldV γ u f W z₀ s) - ∫ s in (t n)..r, arcV hf γ u t W z₀ n s :=
    intervalIntegral.integral_sub hv_uld hv_arc
  have hint_g_diff : (∫ s in (t n)..r, (gradient f (uldX γ u f W z₀ s) -
      gradient f (arcX hf γ u t W z₀ n s))) =
      (∫ s in (t n)..r, gradient f (uldX γ u f W z₀ s)) -
        ∫ s in (t n)..r, gradient f (arcX hf γ u t W z₀ n s) :=
    intervalIntegral.integral_sub hg_uld hg_arc
  have hB : brownianBridgePiecewise W (t n) (t (n + 1)) r -
      brownianBridgePiecewise W (t n) (t (n + 1)) (t n) =
      (W r - W (t n)) - ((r - t n) / h_n) • W_n := by
    rw [brownianBridgePiecewise_sub_left, brownianBridgePiecewise_def]
    simp only [h_n, stepSize, W_n]
    abel
  change (-γ • ∫ s in t n..r, arcV hf γ u t W z₀ n s + σ • (H_n + (6 : ℝ) • K_n)) -
      u • (∫ s in t n..r, gradient f (arcX hf γ u t W z₀ n s)) +
      ((r - t n) / h_n * σ) • (W_n - (12 : ℝ) • K_n) -
      (-γ • (∫ s in t n..r, uldV γ u f W z₀ s) -
        u • (∫ s in t n..r, gradient f (uldX γ u f W z₀ s)) + σ • (W r - W (t n))) = _
  rw [hint_v, hint_v_diff, hint_g_diff, hB]
  have h_ne : h_n ≠ 0 := (ht.stepSize_pos n).ne'
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, neg_smul]
  change -(γ * ((∫ s in t n..r, arcV hf γ u t W z₀ n s) i +
      (r - t n) * σ * (H_n i + 6 * K_n i))) -
      u * (∫ s in t n..r, gradient f (arcX hf γ u t W z₀ n s)) i +
      (r - t n) / h_n * σ * (W_n i - 12 * K_n i) -
      (-(γ * (∫ s in t n..r, uldV γ u f W z₀ s) i) -
        u * (∫ s in t n..r, gradient f (uldX γ u f W z₀ s)) i + σ * (W r i - W (t n) i)) =
    γ * ((∫ s in t n..r, uldV γ u f W z₀ s) i - (∫ s in t n..r, arcV hf γ u t W z₀ n s) i) +
      u * ((∫ s in t n..r, gradient f (uldX γ u f W z₀ s)) i -
        (∫ s in t n..r, gradient f (arcX hf γ u t W z₀ n s)) i) -
      σ * ((W r i - W (t n) i) - (r - t n) / h_n * W_n i) -
      γ * σ * (r - t n) * (H_n i + 6 * K_n i) -
      12 * σ * ((r - t n) / h_n) * K_n i
  ring

/-- Shifted-bridge form of `eq:v_expansion` used in `thm:inside_estimate` (`L1565`) and
`thm:fx_hessian_estimate` (`L1964`):
`v_r - \wv_r = γ ∫_{t_n}^r (\wv_s - v_s + σ (H_n + 6 K_n)) ds +`
`u ∫_{t_n}^r (∇f(\wx_s) - ∇f(x_s)) ds + σ \widetilde{B}_{t_n, r}`. -/
theorem uldV_sub_arcV_eq_integral {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (n : ℕ) {r : ℝ}
    (hr : r ∈ Icc (t n) (t (n + 1))) :
    uldV γ u f W z₀ r - arcV hf γ u t W z₀ n r =
      γ • (∫ s in (t n)..r, (arcV hf γ u t W z₀ n s - uldV γ u f W z₀ s +
          sigmaVal γ u • (brownianH W (t n) (t (n + 1)) +
            (6 : ℝ) • brownianK W (t n) (t (n + 1))))) +
        u • (∫ s in (t n)..r, (gradient f (arcX hf γ u t W z₀ n s) -
          gradient f (uldX γ u f W z₀ s))) +
        sigmaVal γ u • (shiftedBrownianBridge W (t n) (t (n + 1)) r -
          shiftedBrownianBridge W (t n) (t (n + 1)) (t n)) := by
  let H_n := brownianH W (t n) (t (n + 1))
  let K_n := brownianK W (t n) (t (n + 1))
  let σ := sigmaVal γ u
  let h_n := stepSize t n
  have hexp := arcV_sub_uldV_eq_integral hf γ u ht hW z₀ n hr
  have hv_int : IntervalIntegrable (fun s ↦ arcV hf γ u t W z₀ n s - uldV γ u f W z₀ s)
      volume (t n) r :=
    ((continuous_arcV hf γ u t W z₀ n).sub (continuous_uldV hf γ u hW z₀)).intervalIntegrable
      (μ := volume) _ _
  have hg_int : IntervalIntegrable (fun s ↦ gradient f (arcX hf γ u t W z₀ n s) -
      gradient f (uldX γ u f W z₀ s)) volume (t n) r :=
    ((hf.lipschitzWith_gradient.continuous.comp (continuous_arcX hf γ u t W z₀ n)).sub
      (hf.lipschitzWith_gradient.continuous.comp
        (continuous_uldX hf γ u hW z₀))).intervalIntegrable (μ := volume) _ _
  have h_add_const : ∫ s in (t n)..r, (arcV hf γ u t W z₀ n s - uldV γ u f W z₀ s +
      σ • (H_n + (6 : ℝ) • K_n)) =
      -(∫ s in (t n)..r, (uldV γ u f W z₀ s - arcV hf γ u t W z₀ n s)) +
        ((r - t n) * σ) • (H_n + (6 : ℝ) • K_n) := by
    rw [intervalIntegral.integral_add hv_int (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const, smul_smul, ← intervalIntegral.integral_neg]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by abel
  have h_neg_g : ∫ s in (t n)..r, (gradient f (arcX hf γ u t W z₀ n s) -
      gradient f (uldX γ u f W z₀ s)) =
      -(∫ s in (t n)..r, (gradient f (uldX γ u f W z₀ s) -
        gradient f (arcX hf γ u t W z₀ n s))) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by abel
  have h_sb : shiftedBrownianBridge W (t n) (t (n + 1)) r -
      shiftedBrownianBridge W (t n) (t (n + 1)) (t n) =
      (brownianBridgePiecewise W (t n) (t (n + 1)) r -
        brownianBridgePiecewise W (t n) (t (n + 1)) (t n)) +
        ((12 : ℝ) * ((r - t n) / h_n)) • K_n := by
    rw [shiftedBrownianBridge_sub_left, shiftedBrownianBridge_def,
      brownianBridgePiecewise_sub_left]
    rfl
  have hneg : uldV γ u f W z₀ r - arcV hf γ u t W z₀ n r =
      -(arcV hf γ u t W z₀ n r - uldV γ u f W z₀ r) := by abel
  rw [hneg, hexp]
  change _ = γ • (∫ s in t n..r, (arcV hf γ u t W z₀ n s - uldV γ u f W z₀ s +
      σ • (H_n + (6 : ℝ) • K_n))) + _ +
    σ • (shiftedBrownianBridge W (t n) (t (n + 1)) r -
      shiftedBrownianBridge W (t n) (t (n + 1)) (t n))
  rw [h_add_const, h_neg_g, h_sb]
  ext i
  simp only [brownianBridgePiecewise_self_left, sub_zero, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  dsimp only [H_n, K_n, σ, h_n]
  ring


end ArcIntegralsAndVExpansion

end Papers.arxiv_2101_03446
