module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Guo, Junya Chen, Dong Wang, Yuewei
   Yang, Xinwei Deng, Lawrence Carin, Fan Li, Jing Huang, Chenyang Tao, "Tight Mutual
   Information Estimation With Contrastive Fenchel-Legendre Optimization", arXiv:2107.01131
   (v1), https://arxiv.org/abs/2107.01131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2107_01131.Convergence
public import Papers.arxiv_2107_01131.MetaLearning
public import Papers.arxiv_2107_01131.StochasticApproximation
public import Papers.arxiv_2107_01131.VariationalBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Counterexamples for Compiled Source Discrepancies in `arXiv:2107.01131v3`

Formalizes concrete, unconditional, standard-Lean-axioms counterexamples refuting each compiled
source discrepancy in `FLO-neurips-2022-camera-ready.tex`:

1. **Table 1 (`TUBA` sign error)**: `printedTable1TUBA`, `table1_tuba_printed_not_lower_bound`.
2. **Table 1 ($\alpha$-`InfoNCE` interpolation swap)**: `alphaInfoNCENormalizer`,
   `table1_alphaInfoNCE_direction_swapped`.
3. **Table 1 & Appendix D (`FLO` missing `+ 1`)**: `floObjWithoutOne`,
   `floObjWithoutOne_le_toReal_mutualInfo_sub_one`, `table1_flo_without_one_not_tight`.
4. **Equation (`eq:fdv`) (`FDV` gradient sign error)**: `empiricalContrastDV`, `printedFDV`,
   `eq9_fdv_printed_opposite_gradient`.
5. **Section 2.4 & Proposition 2.5 (spatially varying ratio `E_hat / E ∈ [a, b]`)**:
   `prop25_bounded_ratio_nonzero_grad_at_optimum`, `prop25_bounded_ratio_opposite_grad`.
6. **Proposition 2.5 (convex-maximization sign error)**: `prop25_convex_ascent_diverges`.
7. **Appendix E (`thm:weak_conv`, missing boundedness of `f`)**:
   `appE_weak_conv_unbounded_linear_counterexample`.
8. **Appendix E (`thm:gsa`, expectation-only step-size condition)**:
   `appE_gsa_expectation_stepsize_counterexample`,
   `appE_gsa_expectation_stepsize_pos_counterexample`.
9. **Section 3 (`Meta-FLO` upper-bound claim at line 1359)**:
   `metaflo_suboptimal_not_upper_bound`.

## Source correspondence

`FLO-neurips-2022-camera-ready.tex`:
Table 1 (lines 791, 805, 815, 823), Eq. (``, lines 847–848), Section 2.4 (line 953),
Proposition 2.5 (``, lines 959–962), Section 3 (`Meta-FLO`, line 1359), Appendix D
(line 1775), and Appendix E (``, line 1841; ``, lines
1860–1862).

## Formalization notes

Every counterexample theorem in this module directly supports an entry under
`## Formalization Notes` in `Papers/arxiv_2107_01131/README.md`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2107_01131

section Table1TUBA

/-- Population objective corresponding to the printed `TUBA` entry in Table 1:
$\int (g(x, y) + u(x) + 1 - \int \exp(g(x, y') - u(x)) \, \mathrm{d}\rho_2(y')) \,
\mathrm{d}\rho(x, y)$, with the misprinted `+ u(x)` sign in place of `- u(x)`. -/
noncomputable def printedTable1TUBA {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) (g : α → β → ℝ) (u : α → ℝ) : ℝ :=
  ∫ z : α × β,
    (g z.1 z.2 + u z.1 + 1 - ∫ y' : β, Real.exp (g z.1 y' - u z.1) ∂ρ.snd) ∂ρ

/-- Definitional unfolding of `printedTable1TUBA`. -/
theorem printedTable1TUBA_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) (g : α → β → ℝ) (u : α → ℝ) :
    printedTable1TUBA ρ g u =
      ∫ z : α × β,
        (g z.1 z.2 + u z.1 + 1 - ∫ y' : β, Real.exp (g z.1 y' - u z.1) ∂ρ.snd) ∂ρ := (rfl)

/-- Pointwise evaluation of `printedTable1TUBA`. -/
@[simp]
theorem printedTable1TUBA_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) (g : α → β → ℝ) (u : α → ℝ) :
    printedTable1TUBA ρ g u =
      ∫ z : α × β,
        (g z.1 z.2 + u z.1 + 1 - ∫ y' : β, Real.exp (g z.1 y' - u z.1) ∂ρ.snd) ∂ρ := (rfl)

/-- Exact evaluation of `printedTable1TUBA` on `diagonalBoolMeasure` with zero critic `g = 0` and
constant baseline `u = c`: the printed objective equals `c + 1 - exp (-c)`. -/
theorem printedTable1TUBA_diagonalBoolMeasure_zero_const (c : ℝ) :
    printedTable1TUBA diagonalBoolMeasure (fun _ _ ↦ 0) (fun _ ↦ c) =
      c + 1 - Real.exp (-c) := by
  rw [printedTable1TUBA_def, snd_diagonalBoolMeasure]
  simp only [zero_add, zero_sub, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Counterexample 1 (Table 1 `TUBA` `+u(x_i)` sign error)**: on `diagonalBoolMeasure`, the
printed `TUBA` formula with `g = 0` and `u = 2` strictly exceeds
`(mutualInfo diagonalBoolMeasure).toReal = Real.log 2`, and as `u = c` varies over `ℝ`, the printed
objective is unbounded above. -/
theorem table1_tuba_printed_not_lower_bound :
    (mutualInfo diagonalBoolMeasure).toReal <
        printedTable1TUBA diagonalBoolMeasure (fun _ _ ↦ 0) (fun _ ↦ 2) ∧
      ∀ M : ℝ, ∃ c : ℝ,
        M < printedTable1TUBA diagonalBoolMeasure (fun _ _ ↦ 0) (fun _ ↦ c) := by
  refine ⟨?_, fun M ↦ ?_⟩
  · rw [printedTable1TUBA_diagonalBoolMeasure_zero_const, mutualInfo_diagonalBoolMeasure,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · refine ⟨max M 0 + 1, ?_⟩
    rw [printedTable1TUBA_diagonalBoolMeasure_zero_const]
    have hexp : Real.exp (-(max M 0 + 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [le_max_right M 0])
    linarith [le_max_left M 0]

end Table1TUBA

section Table1AlphaInfoNCE

/-- The $\alpha$-`InfoNCE` interpolated normalizer from Table 1:
$m_{t, u}(x, y_{1:K}) = t \cdot \frac{1}{K} \sum_{k=1}^K \exp(g(x, y_k)) + (1 - t) \exp(u(x))$. -/
noncomputable def alphaInfoNCENormalizer {α β : Type*} {K : ℕ}
    (g : α → β → ℝ) (u : α → ℝ) (t : ℝ) (x : α) (ys : Fin K → β) : ℝ :=
  t * ((1 / (K : ℝ)) * ∑ k : Fin K, Real.exp (g x (ys k))) + (1 - t) * Real.exp (u x)

/-- Definitional unfolding of `alphaInfoNCENormalizer`. -/
theorem alphaInfoNCENormalizer_def {α β : Type*} {K : ℕ}
    (g : α → β → ℝ) (u : α → ℝ) (t : ℝ) (x : α) (ys : Fin K → β) :
    alphaInfoNCENormalizer g u t x ys =
      t * ((1 / (K : ℝ)) * ∑ k : Fin K, Real.exp (g x (ys k))) + (1 - t) * Real.exp (u x) := (rfl)

/-- Pointwise evaluation of `alphaInfoNCENormalizer`. -/
@[simp]
theorem alphaInfoNCENormalizer_apply {α β : Type*} {K : ℕ}
    (g : α → β → ℝ) (u : α → ℝ) (t : ℝ) (x : α) (ys : Fin K → β) :
    alphaInfoNCENormalizer g u t x ys =
      t * ((1 / (K : ℝ)) * ∑ k : Fin K, Real.exp (g x (ys k))) + (1 - t) * Real.exp (u x) := (rfl)

/-- At `t = 1`, `alphaInfoNCENormalizer` reduces to the `InfoNCE` empirical average (not
`exp(u x)`). -/
theorem alphaInfoNCENormalizer_one {α β : Type*} {K : ℕ}
    (g : α → β → ℝ) (u : α → ℝ) (x : α) (ys : Fin K → β) :
    alphaInfoNCENormalizer g u 1 x ys =
      (1 / (K : ℝ)) * ∑ k : Fin K, Real.exp (g x (ys k)) := by
  simp

/-- At `t = 0`, `alphaInfoNCENormalizer` reduces to the `NWJ`/`TUBA` baseline `exp(u x)` (not
`InfoNCE`). -/
theorem alphaInfoNCENormalizer_zero {α β : Type*} {K : ℕ}
    (g : α → β → ℝ) (u : α → ℝ) (x : α) (ys : Fin K → β) :
    alphaInfoNCENormalizer g u 0 x ys = Real.exp (u x) := by
  simp

/-- **Counterexample 2 (Table 1 $\alpha$-`InfoNCE` interpolation direction reversed)**: under the
paper's definition of `m_{α,u}`, `α = 1` recovers the `InfoNCE` empirical average and `α = 0`
recovers the `NWJ`/`TUBA` baseline `exp(u x)`, and on `Bool` with `g x y = if x = y then 1 else 0`,
`u x = 0`, `K = 2`, the two endpoints are strictly distinct. -/
theorem table1_alphaInfoNCE_direction_swapped :
    let g : Bool → Bool → ℝ := fun x y ↦ if x = y then 1 else 0
    let u : Bool → ℝ := fun _ ↦ 0
    let ys : Fin 2 → Bool := fun k ↦ decide (k = 0)
    alphaInfoNCENormalizer g u 1 true ys =
        (1 / (2 : ℝ)) * ∑ k : Fin 2, Real.exp (g true (ys k)) ∧
      alphaInfoNCENormalizer g u 0 true ys = Real.exp (u true) ∧
      alphaInfoNCENormalizer g u 1 true ys ≠ alphaInfoNCENormalizer g u 0 true ys := by
  intro g u ys
  refine ⟨alphaInfoNCENormalizer_one g u true ys, alphaInfoNCENormalizer_zero g u true ys, ?_⟩
  rw [alphaInfoNCENormalizer_one, alphaInfoNCENormalizer_zero, Fin.sum_univ_two]
  simp only [g, u, ys, Fin.isValue, decide_true, ↓reduceIte, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_one, decide_false, Bool.true_eq_false, Real.exp_zero]
  have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

end Table1AlphaInfoNCE

section Table1FLOMissingOne

/-- Population `FLO` objective without the additive `+ 1` constant, matching the misprinted formulas
in Table 1 and Appendix D. -/
noncomputable def floObjWithoutOne {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) (g u : α → β → ℝ) : ℝ :=
  ∫ z : α × β,
    -(u z.1 z.2 + Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ∂ρ

/-- Definitional unfolding of `floObjWithoutOne`. -/
theorem floObjWithoutOne_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) (g u : α → β → ℝ) :
    floObjWithoutOne ρ g u =
      ∫ z : α × β,
        -(u z.1 z.2 + Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ∂ρ := (rfl)

/-- Pointwise evaluation of `floObjWithoutOne`. -/
@[simp]
theorem floObjWithoutOne_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) (g u : α → β → ℝ) :
    floObjWithoutOne ρ g u =
      ∫ z : α × β,
        -(u z.1 z.2 + Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ∂ρ := (rfl)

/-- `floObjWithoutOne` is strictly shifted below `floLowerBound` by `1`. -/
theorem floObjWithoutOne_eq_floLowerBound_sub_one {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) (g u : α → β → ℝ) :
    floObjWithoutOne ρ g u = floLowerBound ρ g u - 1 := by
  rw [floObjWithoutOne_def, floLowerBound_def]
  ring

/-- General shortfall of the misprinted `FLO` objective without `+ 1`: for every joint probability
measure `ρ` with finite mutual information and integrable critics `(g, u)`,
`floObjWithoutOne ρ g u ≤ (mutualInfo ρ).toReal - 1`. -/
theorem floObjWithoutOne_le_toReal_mutualInfo_sub_one {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g u : α → β → ℝ) (hg : Measurable (Function.uncurry g))
    (huInt : Integrable (fun z : α × β ↦
      u z.1 z.2 + Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ρ)
    (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd)
    (hLogInt : Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst)
    (hfin : mutualInfo ρ ≠ ⊤) :
    floObjWithoutOne ρ g u ≤ (mutualInfo ρ).toReal - 1 := by
  rw [floObjWithoutOne_eq_floLowerBound_sub_one]
  linarith [floLowerBound_le_toReal_mutualInfo ρ g u hg huInt hgInt hExpInt hLogInt hfin]

/-- **Counterexample 3 (Table 1 & Appendix D `FLO` objective missing `+ 1`)**:
1. On `diagonalBoolMeasure` (whose mutual information is `Real.log 2`), every pair of critics
   `(g, u)` satisfies `floObjWithoutOne diagonalBoolMeasure g u ≤ Real.log 2 - 1 < Real.log 2`;
2. On `correlatedBoolMeasure`, the exact optimal critic pair `(g*, u*)` attains
   `floLowerBound correlatedBoolMeasure g* u* = (mutualInfo correlatedBoolMeasure).toReal`, whereas
   `floObjWithoutOne correlatedBoolMeasure g* u* = (mutualInfo correlatedBoolMeasure).toReal - 1 <
   (mutualInfo correlatedBoolMeasure).toReal`. -/
theorem table1_flo_without_one_not_tight :
    (∀ g u : Bool → Bool → ℝ,
      floObjWithoutOne diagonalBoolMeasure g u ≤ Real.log 2 - 1 ∧
        Real.log 2 - 1 < (mutualInfo diagonalBoolMeasure).toReal) ∧
      ∃ gStar uStar : Bool → Bool → ℝ,
        floLowerBound correlatedBoolMeasure gStar uStar =
            (mutualInfo correlatedBoolMeasure).toReal ∧
          floObjWithoutOne correlatedBoolMeasure gStar uStar =
            (mutualInfo correlatedBoolMeasure).toReal - 1 ∧
          floObjWithoutOne correlatedBoolMeasure gStar uStar <
            (mutualInfo correlatedBoolMeasure).toReal := by
  refine ⟨fun g u ↦ ?_, ?_⟩
  · have hmi : (mutualInfo diagonalBoolMeasure).toReal = Real.log 2 := by
      rw [mutualInfo_diagonalBoolMeasure, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
    have hfin : mutualInfo diagonalBoolMeasure ≠ ⊤ := by
      rw [mutualInfo_diagonalBoolMeasure]; exact ENNReal.ofReal_ne_top
    have hle := floObjWithoutOne_le_toReal_mutualInfo_sub_one diagonalBoolMeasure g u
      (by fun_prop) .of_finite .of_finite (fun _ ↦ .of_finite) .of_finite hfin
    rw [hmi] at hle ⊢
    exact ⟨hle, by linarith⟩
  · have : IsProbabilityMeasure correlatedBoolMeasure := isProbabilityMeasure_correlatedBoolMeasure
    let p : Bool → Bool → ℝ := fun x y ↦ if x = y then 3 / 2 else 1 / 2
    have hp_pos : ∀ x y, 0 < p x y := fun x y ↦ by dsimp [p]; split_ifs <;> norm_num
    have hp_int_y : ∀ x, ∫ y, p x y ∂uniformBoolMeasure = 1 := fun x ↦ by
      rw [integral_uniformBoolMeasure]; cases x <;> simp [p] <;> norm_num
    have hp_int_x : ∀ y, ∫ x, p x y ∂uniformBoolMeasure = 1 := fun y ↦ by
      rw [integral_uniformBoolMeasure]; cases y <;> simp [p] <;> norm_num
    have htight := floLowerBound_eq_toReal_mutualInfo_of_density
      uniformBoolMeasure uniformBoolMeasure p (fun _ ↦ 1) (fun _ ↦ 1)
      (by fun_prop) hp_pos (fun _ ↦ one_pos) (fun _ ↦ one_pos) hp_int_y hp_int_x
      correlatedBoolMeasure correlatedBoolMeasure_eq_withDensity (fun _ ↦ 0)
      mutualInfo_correlatedBoolMeasure_ne_top
    refine ⟨fun x y ↦ Real.log (p x y / 1) + 0, fun x y ↦ -Real.log (p x y / (1 * 1)), htight,
      by rw [floObjWithoutOne_eq_floLowerBound_sub_one, htight],
      by rw [floObjWithoutOne_eq_floLowerBound_sub_one, htight]; linarith⟩

end Table1FLOMissingOne

section Eq9FDV

/-- Batch-averaged empirical contrastive Donsker–Varadhan (`DV`) objective on a `K`-sample batch:
$(1 / K) \sum_i \mathrm{empiricalDV}(g(\theta), K, \mathrm{batch}, i)$. -/
noncomputable def empiricalContrastDV {α β : Type*} {K : ℕ}
    (batch : Fin K → α × β) (g : ℝ → α → β → ℝ) (θ : ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ i : Fin K, empiricalDV (g θ) K batch i

/-- Definitional unfolding of `empiricalContrastDV`. -/
theorem empiricalContrastDV_def {α β : Type*} {K : ℕ}
    (batch : Fin K → α × β) (g : ℝ → α → β → ℝ) (θ : ℝ) :
    empiricalContrastDV batch g θ =
      (1 / (K : ℝ)) * ∑ i : Fin K, empiricalDV (g θ) K batch i := (rfl)

/-- Pointwise evaluation of `empiricalContrastDV`. -/
@[simp]
theorem empiricalContrastDV_apply {α β : Type*} {K : ℕ}
    (batch : Fin K → α × β) (g : ℝ → α → β → ℝ) (θ : ℝ) :
    empiricalContrastDV batch g θ =
      (1 / (K : ℝ)) * ∑ i : Fin K,
        -Real.log ((1 / (K : ℝ)) * ∑ j : Fin K,
          Real.exp (g θ (batch i).1 (batch j).2 - g θ (batch i).1 (batch i).2)) := by
  simp only [empiricalContrastDV_def, empiricalDV_apply]

/-- Printed `FDV` objective from Eq. (`eq:fdv`) with stop-gradient frozen at parameter `θ₀` and
active parameter `θ`:
$(1 / K) \sum_i \mathrm{empiricalFDV}(g(\theta), g(\theta_0), K, \mathrm{batch}, i)$. -/
noncomputable def printedFDV {α β : Type*} {K : ℕ}
    (batch : Fin K → α × β) (g : ℝ → α → β → ℝ) (θ₀ θ : ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ i : Fin K, empiricalFDV (g θ) (g θ₀) K batch i

/-- Definitional unfolding of `printedFDV`. -/
theorem printedFDV_def {α β : Type*} {K : ℕ}
    (batch : Fin K → α × β) (g : ℝ → α → β → ℝ) (θ₀ θ : ℝ) :
    printedFDV batch g θ₀ θ =
      (1 / (K : ℝ)) * ∑ i : Fin K, empiricalFDV (g θ) (g θ₀) K batch i := (rfl)

/-- Pointwise evaluation of `printedFDV`. -/
@[simp]
theorem printedFDV_apply {α β : Type*} {K : ℕ}
    (batch : Fin K → α × β) (g : ℝ → α → β → ℝ) (θ₀ θ : ℝ) :
    printedFDV batch g θ₀ θ =
      (1 / (K : ℝ)) * ∑ i : Fin K,
        (-Real.log ((1 / (K : ℝ)) * ∑ j : Fin K,
          Real.exp (g θ₀ (batch i).1 (batch j).2 - g θ₀ (batch i).1 (batch i).2)) +
        (∑ j : Fin K, Real.exp (g θ (batch i).1 (batch j).2 - g θ (batch i).1 (batch i).2)) /
          (∑ j : Fin K,
            Real.exp (g θ₀ (batch i).1 (batch j).2 - g θ₀ (batch i).1 (batch i).2)) - 1) := by
  simp only [printedFDV_def, empiricalFDV_apply, empiricalDV_apply]

/-- **Counterexample 4 (Eq. `eq:fdv` gradient sign error)**: on the concrete 2-sample batch
`batch 0 = (true, true)`, `batch 1 = (false, false)` with linear critic
`g θ x y = if x = y then θ else 0`, the derivative of the printed `FDV` objective at `θ = 0`
equals the exact negation of the derivative of `empiricalContrastDV` at `θ = 0`, and is strictly
negative while `deriv (empiricalContrastDV batch g) 0` is strictly positive. -/
theorem eq9_fdv_printed_opposite_gradient :
    let batch : Fin 2 → Bool × Bool := fun i ↦ if i = 0 then (true, true) else (false, false)
    let g : ℝ → Bool → Bool → ℝ := fun θ x y ↦ if x = y then θ else 0
    deriv (fun θ ↦ printedFDV batch g 0 θ) 0 = -deriv (fun θ ↦ empiricalContrastDV batch g θ) 0 ∧
      deriv (fun θ ↦ printedFDV batch g 0 θ) 0 < 0 ∧
      0 < deriv (fun θ ↦ empiricalContrastDV batch g θ) 0 := by
  intro batch g
  have hdv_eq : (fun θ ↦ empiricalContrastDV batch g θ) =
      fun θ ↦ -Real.log ((1 + Real.exp (-θ)) / 2) := by
    ext θ
    simp only [empiricalContrastDV_apply, Fin.sum_univ_two, batch, g, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, sub_self, Real.exp_zero, Bool.true_eq_false,
      Bool.false_eq_true, zero_sub, Nat.cast_ofNat]
    ring_nf
  have hfdv_eq : (fun θ ↦ printedFDV batch g 0 θ) = fun θ ↦ (Real.exp (-θ) - 1) / 2 := by
    ext θ
    simp only [printedFDV_apply, Fin.sum_univ_two, batch, g,
      Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, sub_self, Real.exp_zero,
      Bool.true_eq_false, Bool.false_eq_true, zero_sub, Nat.cast_ofNat]
    have hlog1 : Real.log (1 / (2 : ℝ) * (1 + 1)) = 0 := by norm_num
    rw [hlog1]
    ring
  have h1 : HasDerivAt (fun θ : ℝ ↦ Real.exp (-θ)) (-1) 0 := by
    simpa using (hasDerivAt_neg (0 : ℝ)).exp
  have hderiv_dv : HasDerivAt (fun θ : ℝ ↦ -Real.log ((1 + Real.exp (-θ)) / 2)) (1 / 2) 0 := by
    have h2 : HasDerivAt (fun θ : ℝ ↦ (1 + Real.exp (-θ)) / 2) (-(1 / 2)) 0 := by
      convert (h1.const_add (1 : ℝ)).div_const 2 using 1; norm_num
    have h3 : HasDerivAt (fun θ : ℝ ↦ Real.log ((1 + Real.exp (-θ)) / 2)) (-(1 / 2)) 0 := by
      convert h2.log (by norm_num : ((1 + Real.exp (-(0 : ℝ))) / 2 : ℝ) ≠ 0) using 1; norm_num
    convert h3.fun_neg using 1; norm_num
  have hderiv_fdv : HasDerivAt (fun θ : ℝ ↦ (Real.exp (-θ) - 1) / 2) (-(1 / 2)) 0 := by
    convert (h1.sub_const (1 : ℝ)).div_const 2 using 1; norm_num
  rw [hdv_eq, hfdv_eq, hderiv_dv.deriv, hderiv_fdv.deriv]
  norm_num

end Eq9FDV

section Prop25SpatiallyVaryingRatio

private def diagSignCritic (θ : ℝ) (x y : Bool) : ℝ :=
  θ * if x = y then 1 else -1

private lemma contrastNormalizer_diagSignCritic (θ : ℝ) (x y : Bool) :
    contrastNormalizer uniformBoolMeasure (diagSignCritic θ) x y =
      if x = y then (1 + Real.exp (-(2 * θ))) / 2 else (Real.exp (2 * θ) + 1) / 2 := by
  rw [contrastNormalizer_apply, integral_uniformBoolMeasure]
  cases x <;> cases y <;> simp [diagSignCritic] <;> ring_nf

private lemma ubaLowerBound_correlatedBool_diagSign (θ : ℝ) :
    ubaLowerBound correlatedBoolMeasure (diagSignCritic θ) =
      (1 / 2) * θ - Real.log ((Real.exp θ + Real.exp (-θ)) / 2) := by
  rw [ubaLowerBound_def, fst_correlatedBoolMeasure, snd_correlatedBoolMeasure,
    integral_correlatedBoolMeasure, integral_uniformBoolMeasure]
  have hinner : ∀ x : Bool,
      ∫ y' : Bool, Real.exp (diagSignCritic θ x y') ∂uniformBoolMeasure =
        (Real.exp θ + Real.exp (-θ)) / 2 := fun x ↦ by
    rw [integral_uniformBoolMeasure]; cases x <;> simp [diagSignCritic] <;> ring
  rw [hinner false, hinner true]
  simp only [diagSignCritic, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  ring

private lemma hasDerivAt_ubaLowerBound_correlatedBool (θ : ℝ) :
    HasDerivAt (fun t ↦ ubaLowerBound correlatedBoolMeasure (diagSignCritic t))
      (1 / 2 - (Real.exp θ - Real.exp (-θ)) / (Real.exp θ + Real.exp (-θ))) θ := by
  rw [show (fun t ↦ ubaLowerBound correlatedBoolMeasure (diagSignCritic t)) =
      fun t ↦ (1 / 2) * t - Real.log ((Real.exp t + Real.exp (-t)) / 2) from
    funext ubaLowerBound_correlatedBool_diagSign]
  have hsum_pos : 0 < Real.exp θ + Real.exp (-θ) := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).const_mul (1 / 2 : ℝ)
  have hneg : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-θ)) θ := by
    simpa using (hasDerivAt_neg θ).exp
  have h2 : HasDerivAt (fun t : ℝ ↦ (Real.exp t + Real.exp (-t)) / 2)
      ((Real.exp θ - Real.exp (-θ)) / 2) θ :=
    ((Real.hasDerivAt_exp θ).add hneg).div_const 2
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.log ((Real.exp t + Real.exp (-t)) / 2))
      ((Real.exp θ - Real.exp (-θ)) / (Real.exp θ + Real.exp (-θ))) θ := by
    convert h2.log (by positivity : ((Real.exp θ + Real.exp (-θ)) / 2 : ℝ) ≠ 0) using 1
    field_simp [hsum_pos.ne']
  exact h1.sub h3

private lemma strictConcaveOn_ubaLowerBound_correlatedBool :
    StrictConcaveOn ℝ Set.univ (fun θ ↦ ubaLowerBound correlatedBoolMeasure (diagSignCritic θ))
      := by
  let f : ℝ → ℝ := fun θ ↦ ubaLowerBound correlatedBoolMeasure (diagSignCritic θ)
  let f' : ℝ → ℝ := fun θ ↦ 1 / 2 - (Real.exp θ - Real.exp (-θ)) / (Real.exp θ + Real.exp (-θ))
  have hf_cont : ContinuousOn f Set.univ :=
    (continuous_iff_continuousAt.mpr fun θ ↦
      (hasDerivAt_ubaLowerBound_correlatedBool θ).continuousAt).continuousOn
  refine strictConcaveOn_of_deriv2_neg convex_univ hf_cont fun θ _ ↦ ?_
  have hpos : 0 < Real.exp θ + Real.exp (-θ) := by positivity
  have hneg : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-θ)) θ := by
    simpa using (hasDerivAt_neg θ).exp
  have hd_num : HasDerivAt (fun t : ℝ ↦ Real.exp t - Real.exp (-t))
      (Real.exp θ + Real.exp (-θ)) θ := by
    convert (Real.hasDerivAt_exp θ).sub hneg using 1; ring
  have hd_den : HasDerivAt (fun t : ℝ ↦ Real.exp t + Real.exp (-t))
      (Real.exp θ - Real.exp (-θ)) θ :=
    (Real.hasDerivAt_exp θ).add hneg
  have hd_q : HasDerivAt (fun t : ℝ ↦ (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)))
      (4 / (Real.exp θ + Real.exp (-θ)) ^ 2) θ := by
    convert hd_num.div hd_den hpos.ne' using 1
    have hprod : Real.exp θ * Real.exp (-θ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [hpos.ne']
    nlinarith [hprod]
  have hd2 : HasDerivAt f' (-(4 / (Real.exp θ + Real.exp (-θ)) ^ 2)) θ :=
    hd_q.const_sub (1 / 2 : ℝ)
  have heq_d : deriv f = f' := funext fun t ↦ (hasDerivAt_ubaLowerBound_correlatedBool t).deriv
  change deriv^[2] f θ < 0
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, heq_d,
    hd2.deriv]
  linarith [div_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hpos)]

private lemma floLowerBound_correlatedBool_diagSign (u_d u_o θ : ℝ) :
    floLowerBound correlatedBoolMeasure (diagSignCritic θ) (fun x y ↦ if x = y then u_d else u_o) =
      1 - (3 / 4) * (u_d + Real.exp (-u_d) * ((1 + Real.exp (-(2 * θ))) / 2)) -
        (1 / 4) * (u_o + Real.exp (-u_o) * ((Real.exp (2 * θ) + 1) / 2)) := by
  rw [floLowerBound_def, snd_correlatedBoolMeasure, integral_correlatedBoolMeasure]
  simp only [contrastNormalizer_diagSignCritic, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  ring

private lemma hasDerivAt_floLowerBound_correlatedBool (u_d u_o θ : ℝ) :
    HasDerivAt
      (fun t ↦ floLowerBound correlatedBoolMeasure (diagSignCritic t)
        (fun x y ↦ if x = y then u_d else u_o))
      ((3 / 4) * Real.exp (-u_d) * Real.exp (-(2 * θ)) -
        (1 / 4) * Real.exp (-u_o) * Real.exp (2 * θ)) θ := by
  rw [show (fun t ↦ floLowerBound correlatedBoolMeasure (diagSignCritic t)
        (fun x y ↦ if x = y then u_d else u_o)) =
      fun t ↦ 1 - (3 / 4) * (u_d + Real.exp (-u_d) * ((1 + Real.exp (-(2 * t))) / 2)) -
        (1 / 4) * (u_o + Real.exp (-u_o) * ((Real.exp (2 * t) + 1) / 2)) from
    funext (floLowerBound_correlatedBool_diagSign u_d u_o)]
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have hterm1 : HasDerivAt
      (fun t : ℝ ↦ (3 / 4 : ℝ) * (u_d + Real.exp (-u_d) * ((1 + Real.exp (-(2 * t))) / 2)))
      (-(3 / 4) * Real.exp (-u_d) * Real.exp (-(2 * θ))) θ := by
    convert ((((h2t.fun_neg.exp.const_add 1).div_const 2).const_mul (Real.exp (-u_d))).const_add
      u_d).const_mul (3 / 4 : ℝ) using 1
    ring
  have hterm2 : HasDerivAt
      (fun t : ℝ ↦ (1 / 4 : ℝ) * (u_o + Real.exp (-u_o) * ((Real.exp (2 * t) + 1) / 2)))
      ((1 / 4) * Real.exp (-u_o) * Real.exp (2 * θ)) θ := by
    convert ((((h2t.exp.add_const 1).div_const 2).const_mul (Real.exp (-u_o))).const_add
      u_o).const_mul (1 / 4 : ℝ) using 1
    ring
  convert (hterm1.const_sub (1 : ℝ)).sub hterm2 using 1
  ring

private lemma ubaDeriv_sign (t : ℝ) :
    1 / 2 - (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) =
      (3 - Real.exp (2 * t)) / (2 * (Real.exp (2 * t) + 1)) := by
  have hpos1 : 0 < Real.exp t + Real.exp (-t) := by positivity
  have hpos2 : 0 < Real.exp (2 * t) + 1 := by positivity
  have hmul : Real.exp t * Real.exp t = Real.exp (2 * t) := by rw [← Real.exp_add, ← two_mul]
  have hinv : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  have hne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  rw [hinv]
  field_simp [hpos1.ne', hpos2.ne', hne]
  nlinarith [hmul]

/-- **Counterexample 5a (Section 2.4 & Proposition 2.5, nonzero `FLO` gradient at unique global
maximizer of strictly concave `I_UBA`)**: on `correlatedBoolMeasure` with critic
`g θ x y = θ * (if x = y then 1 else -1)`, `I_UBA(g_θ)` is strictly concave with unique global
maximizer `θ* = (1 / 2) * Real.log 3` where `deriv I_UBA θ* = 0`; yet there exists `u` such that
`1 / 2 ≤ exp (-u x y) / contrastInvNormalizer ρ.snd (g θ*) x y ≤ 2` for every `(x, y)` while
`deriv (fun θ ↦ floLowerBound ρ (g θ) u) θ* = 9 / 16 ≠ 0`. -/
theorem prop25_bounded_ratio_nonzero_grad_at_optimum :
    let g : ℝ → Bool → Bool → ℝ := fun θ x y ↦ θ * if x = y then 1 else -1
    let θStar : ℝ := (1 / 2) * Real.log 3
    let u : Bool → Bool → ℝ := fun x y ↦ if x = y then -Real.log 3 else Real.log 4
    StrictConcaveOn ℝ Set.univ (fun θ ↦ ubaLowerBound correlatedBoolMeasure (g θ)) ∧
      deriv (fun θ ↦ ubaLowerBound correlatedBoolMeasure (g θ)) θStar = 0 ∧
      (∀ θ, θ ≠ θStar →
        ubaLowerBound correlatedBoolMeasure (g θ) <
          ubaLowerBound correlatedBoolMeasure (g θStar)) ∧
      (∀ x y : Bool,
        (1 / 2 : ℝ) ≤
            Real.exp (-u x y) / contrastInvNormalizer correlatedBoolMeasure.snd (g θStar) x y ∧
          Real.exp (-u x y) / contrastInvNormalizer correlatedBoolMeasure.snd (g θStar) x y ≤ 2) ∧
      deriv (fun θ ↦ floLowerBound correlatedBoolMeasure (g θ) u) θStar = 9 / 16 ∧
      deriv (fun θ ↦ floLowerBound correlatedBoolMeasure (g θ) u) θStar ≠ 0 := by
  intro g θStar u
  have hg_eq : g = diagSignCritic := rfl
  rw [hg_eq]
  have h2θ : 2 * θStar = Real.log 3 := by dsimp [θStar]; ring
  have hexp2 : Real.exp (2 * θStar) = 3 := by rw [h2θ, Real.exp_log (by norm_num)]
  have hexpn2 : Real.exp (-(2 * θStar)) = 1 / 3 := by rw [Real.exp_neg, hexp2]; norm_num
  have hderiv_zero :
      deriv (fun θ ↦ ubaLowerBound correlatedBoolMeasure (diagSignCritic θ)) θStar = 0 := by
    rw [(hasDerivAt_ubaLowerBound_correlatedBool θStar).deriv, ubaDeriv_sign, hexp2]
    norm_num
  have hmax : ∀ θ, θ ≠ θStar →
      ubaLowerBound correlatedBoolMeasure (diagSignCritic θ) <
        ubaLowerBound correlatedBoolMeasure (diagSignCritic θStar) := by
    intro θ hne
    let f : ℝ → ℝ := fun t ↦ ubaLowerBound correlatedBoolMeasure (diagSignCritic t)
    have hf_cont : Continuous f :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_ubaLowerBound_correlatedBool t).continuousAt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, ⟨_, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hf_cont.continuousOn
        (fun x _ ↦ hasDerivAt_ubaLowerBound_correlatedBool x)
      have hc_exp : Real.exp (2 * c) < 3 := by
        rw [← hexp2]; exact Real.exp_lt_exp.mpr (by linarith)
      have hpos : 0 < (3 - Real.exp (2 * c)) / (2 * (Real.exp (2 * c) + 1)) :=
        div_pos (by linarith) (by positivity)
      rw [ubaDeriv_sign] at hslope
      have hdiv : 0 < (f θStar - f θ) / (θStar - θ) := hslope ▸ hpos
      have hsub : 0 < f θStar - f θ := by
        have := mul_pos hdiv (sub_pos.mpr hlt)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at this
      linarith
    · obtain ⟨c, ⟨hc1, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope f _ hgt hf_cont.continuousOn
        (fun x _ ↦ hasDerivAt_ubaLowerBound_correlatedBool x)
      have hc_exp : 3 < Real.exp (2 * c) := by
        rw [← hexp2]; exact Real.exp_lt_exp.mpr (by linarith)
      have hneg : (3 - Real.exp (2 * c)) / (2 * (Real.exp (2 * c) + 1)) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by positivity)
      rw [ubaDeriv_sign] at hslope
      have hdiv : (f θ - f θStar) / (θ - θStar) < 0 := hslope ▸ hneg
      have hsub : f θ - f θStar < 0 := by
        have := mul_neg_of_neg_of_pos hdiv (sub_pos.mpr hgt)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')] at this
      linarith
  have hratio : ∀ x y : Bool,
      (1 / 2 : ℝ) ≤
          Real.exp (-u x y) / contrastInvNormalizer correlatedBoolMeasure.snd
            (diagSignCritic θStar) x y ∧
        Real.exp (-u x y) / contrastInvNormalizer correlatedBoolMeasure.snd
          (diagSignCritic θStar) x y ≤ 2 := by
    intro x y
    rw [snd_correlatedBoolMeasure, contrastInvNormalizer_def, div_inv_eq_mul,
      contrastNormalizer_diagSignCritic]
    dsimp only [u]
    split_ifs
    · rw [neg_neg, Real.exp_log (by norm_num), hexpn2]; norm_num
    · rw [Real.exp_neg, Real.exp_log (by norm_num), hexp2]; norm_num
  have hflo_deriv :
      deriv (fun θ ↦ floLowerBound correlatedBoolMeasure (diagSignCritic θ) u) θStar = 9 / 16 := by
    rw [(hasDerivAt_floLowerBound_correlatedBool (-Real.log 3) (Real.log 4) θStar).deriv,
      hexp2, hexpn2, neg_neg, Real.exp_neg, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  exact ⟨strictConcaveOn_ubaLowerBound_correlatedBool, hderiv_zero, hmax, hratio, hflo_deriv, by
    rw [hflo_deriv]; norm_num⟩

/-- **Counterexample 5b (Section 2.4 & Proposition 2.5, opposite-sign `FLO` gradient despite
uniformly bounded ratio `E_hat / E ∈ [1/2, 2]`)**: on `correlatedBoolMeasure` at `θ₀ = 0`, the
`UBA` gradient is `+1 / 2 > 0`, yet there exists `u` with
`1 / 2 ≤ exp (-u x y) / contrastInvNormalizer ρ.snd (g 0) x y ≤ 2` everywhere whose `FLO` gradient
is `-1 / 8 < 0` (strictly opposite direction to `∇ I_UBA`). -/
theorem prop25_bounded_ratio_opposite_grad :
    let g : ℝ → Bool → Bool → ℝ := fun θ x y ↦ θ * if x = y then 1 else -1
    let u : Bool → Bool → ℝ := fun x y ↦ if x = y then Real.log 2 else -Real.log 2
    0 < deriv (fun θ ↦ ubaLowerBound correlatedBoolMeasure (g θ)) 0 ∧
      (∀ x y : Bool,
        (1 / 2 : ℝ) ≤
            Real.exp (-u x y) / contrastInvNormalizer correlatedBoolMeasure.snd (g 0) x y ∧
          Real.exp (-u x y) / contrastInvNormalizer correlatedBoolMeasure.snd (g 0) x y ≤ 2) ∧
      deriv (fun θ ↦ floLowerBound correlatedBoolMeasure (g θ) u) 0 < 0 := by
  intro g u
  have hg_eq : g = diagSignCritic := rfl
  rw [hg_eq]
  refine ⟨by rw [(hasDerivAt_ubaLowerBound_correlatedBool 0).deriv]; norm_num, ?_, ?_⟩
  · intro x y
    rw [snd_correlatedBoolMeasure, contrastInvNormalizer_def, div_inv_eq_mul,
      contrastNormalizer_diagSignCritic]
    dsimp only [u]
    split_ifs
    · rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    · rw [neg_neg, Real.exp_log (by norm_num)]; norm_num
  · rw [(hasDerivAt_floLowerBound_correlatedBool (Real.log 2) (-Real.log 2) 0).deriv,
      Real.exp_neg, neg_neg, Real.exp_log (by norm_num)]
    norm_num

end Prop25SpatiallyVaryingRatio

section Prop25ConvexAscent

/-- **Counterexample 6 (Proposition 2.5 convex-maximization sign error)**: for the strictly convex
smooth function `f(θ) = (1 / 2) * θ ^ 2` (`deriv f θ = θ`) and any positive step-size sequence
`η : ℕ → ℝ`, gradient ascent `θ (t + 1) = θ t + η t * deriv f (θ t)` initialized at `θ 0 = 1`
satisfies `1 ≤ θ t` and `1 ≤ |deriv f (θ t)|` for all `t`, so neither `θ` nor `|deriv f ∘ θ|`
converges to `0`. -/
theorem prop25_convex_ascent_diverges (η θ : ℕ → ℝ) (hη : ∀ t, 0 < η t)
    (h0 : θ 0 = 1)
    (hstep : ∀ t, θ (t + 1) = θ t + η t * deriv (fun x : ℝ ↦ (1 / 2) * x ^ 2) (θ t)) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ (1 / 2) * x ^ 2) ∧
      (∀ t, 1 ≤ θ t) ∧
      (∀ t, 1 ≤ |deriv (fun x : ℝ ↦ (1 / 2) * x ^ 2) (θ t)|) ∧
      ¬ Tendsto (fun t ↦ |deriv (fun x : ℝ ↦ (1 / 2) * x ^ 2) (θ t)|) atTop (𝓝 0) ∧
      ¬ Tendsto θ atTop (𝓝 0) := by
  have hderiv : ∀ x : ℝ, deriv (fun y : ℝ ↦ (1 / 2) * y ^ 2) x = x := fun x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x := by
      convert ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)) using 1; ring
    exact hd.deriv
  have hsc : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ (1 / 2) * x ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hdiff : (a * ((1 / 2 : ℝ) * x ^ 2) + b * ((1 / 2 : ℝ) * y ^ 2)) -
        (1 / 2 : ℝ) * (a * x + b * y) ^ 2 = (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by
      rw [show a = 1 - b by linarith]; ring
    have hpos : 0 < (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by
      have : x - y ≠ 0 := sub_ne_zero.mpr hxy
      positivity
    simp only [smul_eq_mul]; linarith
  have hge : ∀ t, 1 ≤ θ t := by
    intro t
    induction t with
    | zero => linarith [h0]
    | succ t ih => rw [hstep t, hderiv (θ t)]; nlinarith [hη t]
  have habs : ∀ t, 1 ≤ |deriv (fun x : ℝ ↦ (1 / 2) * x ^ 2) (θ t)| := fun t ↦ by
    rw [hderiv (θ t), abs_of_nonneg (by linarith [hge t])]; exact hge t
  exact ⟨hsc, hge, habs,
    fun ht ↦ by linarith [ge_of_tendsto' ht habs],
    fun ht ↦ by linarith [ge_of_tendsto' ht hge]⟩

end Prop25ConvexAscent

section AppEWeakConv

/-- **Counterexample 7 (Appendix E `thm:weak_conv` missing boundedness of `f`)**: the linear
objective `f(θ) = θ` on `ℝ` is `C^∞` (Assumption B1), has constant `0`-Lipschitz gradient with
vanishing second derivative (Assumption B2), has zero-variance gradient evaluations (Assumption B3),
and uses the canonical deterministic Robbins–Monro schedule `η t = 1 / (t + 1)`, yet gradient
ascent `θ (t + 1) = θ t + η t * deriv f (θ t)` satisfies `(deriv f (θ t)) ^ 2 = 1` for all `t`,
diverges to `+∞`, and violates `(deriv f (θ t)) ^ 2 → 0`. -/
theorem appE_weak_conv_unbounded_linear_counterexample (θ : ℕ → ℝ)
    (hstep : ∀ t, θ (t + 1) = θ t + (1 / ((t : ℝ) + 1)) * deriv (fun x : ℝ ↦ x) (θ t)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x) ∧
      LipschitzWith 0 (deriv (fun x : ℝ ↦ x)) ∧
      (∀ x : ℝ, deriv (deriv (fun y : ℝ ↦ y)) x = 0) ∧
      IsRobbinsMonroStepSize (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) ∧
      (∀ t, (deriv (fun x : ℝ ↦ x) (θ t)) ^ 2 = 1) ∧
      ¬ Tendsto (fun t ↦ (deriv (fun x : ℝ ↦ x) (θ t)) ^ 2) atTop (𝓝 0) ∧
      Tendsto θ atTop atTop := by
  have hd : deriv (fun x : ℝ ↦ x) = fun _ ↦ (1 : ℝ) := deriv_id''
  have hrm : IsRobbinsMonroStepSize (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) :=
    isRobbinsMonroStepSize_one_div_succ
  have hsq : ∀ t, (deriv (fun x : ℝ ↦ x) (θ t)) ^ 2 = 1 := fun t ↦ by rw [hd]; norm_num
  have hθ_eq : ∀ t, θ t = θ 0 + stepClock (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [hstep t, hd, mul_one, ih, stepClock_succ]; ring
  exact ⟨contDiff_id, by rw [hd]; exact LipschitzWith.const (1 : ℝ),
    fun x ↦ by rw [hd]; exact deriv_const x (1 : ℝ), hrm, hsq,
    fun ht ↦ by linarith [ge_of_tendsto' ht fun t ↦ (hsq t).ge],
    (tendsto_atTop_add_const_left atTop (θ 0) hrm.tendsto_stepClock_atTop).congr
      fun t ↦ (hθ_eq t).symm⟩

end AppEWeakConv

section AppEGSA

private lemma not_ae_tendsto_zero_of_false_ge {θ : ℕ → Bool → ℝ} {c : ℝ} (hc : 0 < c)
    (hfalse : ∀ t, c ≤ θ t false) :
    ¬ (∀ᵐ ω ∂uniformBoolMeasure, Tendsto (fun t ↦ θ t ω) atTop (𝓝 0)) := by
  intro hae
  have hfalse_tendsto : Tendsto (fun t ↦ θ t false) atTop (𝓝 0) := by
    rw [ae_iff] at hae
    by_contra hnf
    have hzero : uniformBoolMeasure {false} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hnf) hae
    rw [uniformBoolMeasure_singleton] at hzero
    norm_num at hzero
  linarith [ge_of_tendsto' hfalse_tendsto hfalse]

/-- **Counterexample 8 (Appendix E `thm:gsa` expectation-only step-size condition)**: on
`uniformBoolMeasure` with randomized step size `tildeEta t ω = if ω then 1 / (t + 1) else 0`,
1-Lipschitz ODE `h θ = -θ` (unique globally asymptotically stable equilibrium `θ* = 0`), zero
noise, and deterministic initial condition `θ 0 ω = 1`, the iterates remain bounded in `[0, 1]` and
satisfy both `∑ 𝔼[tildeEta t] = ∞` and `∑ 𝔼[tildeEta t ^ 2] < ∞`, yet `θ t false = 1` for all `t`,
so almost-sure convergence to `0` fails on an event of measure `1 / 2`. -/
theorem appE_gsa_expectation_stepsize_counterexample (θ : ℕ → Bool → ℝ)
    (h0 : ∀ ω, θ 0 ω = 1)
    (hstep : ∀ t ω,
      θ (t + 1) ω = θ t ω + (if ω then 1 / ((t : ℝ) + 1) else 0) * (-θ t ω)) :
    let tildeEta : ℕ → Bool → ℝ := fun t ω ↦ if ω then 1 / ((t : ℝ) + 1) else 0
    LipschitzWith 1 (fun x : ℝ ↦ -x) ∧
      (∀ t ω, θ t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      ¬ Summable (fun t ↦ ∫ ω, tildeEta t ω ∂uniformBoolMeasure) ∧
      Summable (fun t ↦ ∫ ω, (tildeEta t ω) ^ 2 ∂uniformBoolMeasure) ∧
      (∀ t, θ t false = 1) ∧
      ¬ (∀ᵐ ω ∂uniformBoolMeasure, Tendsto (fun t ↦ θ t ω) atTop (𝓝 0)) := by
  intro tildeEta
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ -x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq]
  have hfalse : ∀ t, θ t false = 1 := by
    intro t
    induction t with
    | zero => exact h0 false
    | succ t ih => rw [hstep t false]; simp [ih]
  have hbdd : ∀ t ω, θ t ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ω
    induction t with
    | zero => rw [h0 ω]; exact ⟨zero_le_one, le_rfl⟩
    | succ t ih =>
      rw [hstep t ω]
      cases ω
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]; exact ih
      · simp only [↓reduceIte]
        rw [show θ t true + 1 / ((t : ℝ) + 1) * -θ t true = (1 - 1 / ((t : ℝ) + 1)) * θ t true by
          ring]
        have hle1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) t]
        have hpos : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
        have hsub_le : 1 - 1 / ((t : ℝ) + 1) ≤ 1 := by linarith
        exact ⟨mul_nonneg (by linarith) ih.1,
          (mul_le_mul_of_nonneg_right hsub_le ih.1).trans (by linarith [ih.2])⟩
  have hrm := isRobbinsMonroStepSize_one_div_succ
  have hnot_sum : ¬ Summable (fun t : ℕ ↦ ∫ ω, tildeEta t ω ∂uniformBoolMeasure) := by
    rw [show (fun t : ℕ ↦ ∫ ω, tildeEta t ω ∂uniformBoolMeasure) =
        fun t : ℕ ↦ (2⁻¹ : ℝ) * (1 / ((t : ℝ) + 1)) from
      funext fun t ↦ by rw [integral_uniformBoolMeasure]; simp [tildeEta]]
    exact fun hs ↦ hrm.not_summable ((hs.mul_left (2 : ℝ)).congr fun t ↦ by ring)
  have hsum_sq : Summable (fun t : ℕ ↦ ∫ ω, (tildeEta t ω) ^ 2 ∂uniformBoolMeasure) := by
    rw [show (fun t : ℕ ↦ ∫ ω, (tildeEta t ω) ^ 2 ∂uniformBoolMeasure) =
        fun t : ℕ ↦ (2⁻¹ : ℝ) * (1 / ((t : ℝ) + 1)) ^ 2 from
      funext fun t ↦ by rw [integral_uniformBoolMeasure]; simp [tildeEta]]
    exact hrm.summable_sq.mul_left (2⁻¹ : ℝ)
  exact ⟨hlip, hbdd, hnot_sum, hsum_sq, hfalse,
    not_ae_tendsto_zero_of_false_ge one_pos fun t ↦ (hfalse t).ge⟩

/-- **Counterexample 8 (strictly positive perturbation variant)**: even when the random
perturbation `ξ_t > 0` is strictly positive everywhere (`tildeEta t ω > 0` for all `t, ω`),
choosing `tildeEta t ω = if ω then 1 / (t + 1) else 1 / (2 * (t + 2) ^ 2)` on `uniformBoolMeasure`
still satisfies `∑ 𝔼[tildeEta t] = ∞`, `∑ 𝔼[tildeEta t ^ 2] < ∞`, and `θ t ω ∈ [0, 1]`, yet
`θ t false ≥ 1 / 2` for all `t`, refuting almost-sure convergence to `0`. -/
theorem appE_gsa_expectation_stepsize_pos_counterexample (θ : ℕ → Bool → ℝ)
    (h0 : ∀ ω, θ 0 ω = 1)
    (hstep : ∀ t ω,
      θ (t + 1) ω =
        θ t ω + (if ω then 1 / ((t : ℝ) + 1) else 1 / (2 * ((t : ℝ) + 2) ^ 2)) * (-θ t ω)) :
    let tildeEta : ℕ → Bool → ℝ :=
      fun t ω ↦ if ω then 1 / ((t : ℝ) + 1) else 1 / (2 * ((t : ℝ) + 2) ^ 2)
    (∀ t ω, 0 < tildeEta t ω) ∧
      (∀ t ω, θ t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      ¬ Summable (fun t ↦ ∫ ω, tildeEta t ω ∂uniformBoolMeasure) ∧
      Summable (fun t ↦ ∫ ω, (tildeEta t ω) ^ 2 ∂uniformBoolMeasure) ∧
      (∀ t, (1 / 2 : ℝ) ≤ θ t false) ∧
      ¬ (∀ᵐ ω ∂uniformBoolMeasure, Tendsto (fun t ↦ θ t ω) atTop (𝓝 0)) := by
  intro tildeEta
  let a : ℕ → ℝ := fun t ↦ 1 / (2 * ((t : ℝ) + 2) ^ 2)
  have ha_pos : ∀ t, 0 < a t := fun t ↦ by dsimp [a]; positivity
  have ha_le : ∀ t, a t ≤ 1 := fun t ↦ by
    dsimp [a]; rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hpos : ∀ t ω, 0 < tildeEta t ω := fun t ω ↦ by
    cases ω
    · simp only [tildeEta, Bool.false_eq_true, ↓reduceIte]; exact ha_pos t
    · simp only [tildeEta, ↓reduceIte]; positivity
  have hbdd : ∀ t ω, θ t ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ω
    induction t with
    | zero => rw [h0 ω]; exact ⟨zero_le_one, le_rfl⟩
    | succ t ih =>
      rw [hstep t ω, show θ t ω + (if ω then 1 / ((t : ℝ) + 1) else 1 / (2 * ((t : ℝ) + 2) ^ 2)) *
          -θ t ω = (1 - tildeEta t ω) * θ t ω by simp only [tildeEta]; ring]
      have hle1 : tildeEta t ω ≤ 1 := by
        cases ω
        · simp only [tildeEta, Bool.false_eq_true, ↓reduceIte]; exact ha_le t
        · simp only [tildeEta, ↓reduceIte]; rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) t]
      have hsub_le : 1 - tildeEta t ω ≤ 1 := by linarith [hpos t ω]
      exact ⟨mul_nonneg (by linarith) ih.1,
        (mul_le_mul_of_nonneg_right hsub_le ih.1).trans (by linarith [ih.2])⟩
  have hsum_a_le : ∀ n : ℕ, ∑ k ∈ Finset.range n, a k ≤ 1 / 2 := by
    intro n
    have htele : ∀ k : ℕ, a k ≤ (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := fun k ↦ by
      dsimp [a]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [show (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
          1 / (2 * (((k : ℝ) + 1) * ((k : ℝ) + 2))) by field_simp [hk1.ne', hk2.ne']; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hsum_tele :
        ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
          1 - 1 / ((n : ℝ) + 1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    calc ∑ k ∈ Finset.range n, a k
        ≤ ∑ k ∈ Finset.range n, (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
          Finset.sum_le_sum fun k _ ↦ htele k
      _ = (1 / 2 : ℝ) * (1 - 1 / ((n : ℝ) + 1)) := by rw [← Finset.mul_sum, hsum_tele]
      _ ≤ 1 / 2 := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hfalse_ge_sum : ∀ t : ℕ, 1 - ∑ k ∈ Finset.range t, a k ≤ θ t false := by
    intro t
    induction t with
    | zero => simp [h0 false]
    | succ t ih =>
      rw [hstep t false, Finset.sum_range_succ]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change 1 - (∑ k ∈ Finset.range t, a k + a t) ≤ θ t false + a t * -θ t false
      rw [show θ t false + a t * -θ t false = (1 - a t) * θ t false by ring]
      have hS_nn : 0 ≤ ∑ k ∈ Finset.range t, a k := Finset.sum_nonneg fun k _ ↦ (ha_pos k).le
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith [ha_le t] : 0 ≤ 1 - a t)
      nlinarith [ha_pos t, hS_nn]
  have hfalse_ge : ∀ t, (1 / 2 : ℝ) ≤ θ t false := fun t ↦ by
    linarith [hfalse_ge_sum t, hsum_a_le t]
  have hrm := isRobbinsMonroStepSize_one_div_succ
  have hnot_sum : ¬ Summable (fun t : ℕ ↦ ∫ ω, tildeEta t ω ∂uniformBoolMeasure) := by
    intro hs
    have hlow : Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) * (1 / ((t : ℝ) + 1))) := by
      refine Summable.of_nonneg_of_le (fun t : ℕ ↦ by positivity) (fun t ↦ ?_) hs
      rw [integral_uniformBoolMeasure]
      simp only [tildeEta, Bool.false_eq_true, ↓reduceIte]
      have : (0 : ℝ) < a t := ha_pos t
      dsimp [a] at this
      linarith
    exact hrm.not_summable ((hlow.mul_left (2 : ℝ)).congr fun t ↦ by ring)
  have hsum_sq : Summable (fun t : ℕ ↦ ∫ ω, (tildeEta t ω) ^ 2 ∂uniformBoolMeasure) := by
    refine Summable.of_nonneg_of_le (fun t ↦ by rw [integral_uniformBoolMeasure]; positivity)
      (fun t ↦ ?_) hrm.summable_sq
    rw [integral_uniformBoolMeasure]
    simp only [tildeEta, Bool.false_eq_true, ↓reduceIte]
    have ha_lt : a t ≤ 1 / ((t : ℝ) + 1) := by
      dsimp [a]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) t])
    have ha_sq : a t ^ 2 ≤ (1 / ((t : ℝ) + 1)) ^ 2 := sq_le_sq' (by linarith [ha_pos t]) ha_lt
    dsimp [a] at ha_sq
    linarith
  exact ⟨hpos, hbdd, hnot_sum, hsum_sq, hfalse_ge,
    not_ae_tendsto_zero_of_false_ge (by norm_num) hfalse_ge⟩

end AppEGSA

section MetaFLOUpperBound

private lemma snd_diagonalFinOneBool_ce :
    diagonalFinOneBoolMeasure.snd = Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure := by
  have hpi : (Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure) =
      uniformBoolMeasure.map fun b (_ : Fin 1) ↦ b := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
    have hpre : (fun (b : Bool) (_ : Fin 1) ↦ b) ⁻¹' (Set.univ.pi s) = s 0 := by
      ext b; simp [Fin.forall_fin_one]
    rw [hpre, Fin.prod_univ_one]
  rw [diagonalFinOneBoolMeasure_def, Measure.snd, Measure.map_map measurable_snd (by fun_prop),
    show (Prod.snd ∘ Prod.map (id : Bool → Bool) (fun (b : Bool) (_ : Fin 1) ↦ b)) =
      (fun b (_ : Fin 1) ↦ b) ∘ Prod.snd from rfl,
    ← Measure.map_map (by fun_prop) measurable_snd, ← Measure.snd, snd_diagonalBoolMeasure, hpi]

private lemma integral_diagonalFinOneBool_ce (f : Bool × (Fin 1 → Bool) → ℝ) :
    ∫ p : Bool × (Fin 1 → Bool), f p ∂diagonalFinOneBoolMeasure =
      2⁻¹ * f (false, fun _ ↦ false) + 2⁻¹ * f (true, fun _ ↦ true) := by
  rw [diagonalFinOneBoolMeasure_def, integral_map (by fun_prop) (by fun_prop),
    diagonalBoolMeasure_def, integral_map (by fun_prop) (by fun_prop), integral_uniformBoolMeasure]
  rfl

private lemma integral_piFinOne_uniformBool_ce (f : (Fin 1 → Bool) → ℝ) :
    ∫ S : Fin 1 → Bool, f S ∂(Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure) =
      2⁻¹ * f (fun _ ↦ false) + 2⁻¹ * f (fun _ ↦ true) := by
  have hpi : (Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure) =
      uniformBoolMeasure.map fun b (_ : Fin 1) ↦ b := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
    have hpre : (fun (b : Bool) (_ : Fin 1) ↦ b) ⁻¹' (Set.univ.pi s) = s 0 := by
      ext b; simp [Fin.forall_fin_one]
    rw [hpre, Fin.prod_univ_one]
  rw [hpi, integral_map (by fun_prop) (by fun_prop), integral_uniformBoolMeasure]

/-- **Counterexample 9 (Section 3 `Meta-FLO` upper-bound claim at line 1359)**:
on `diagonalFinOneBoolMeasure` with bounded $0$–$1$ loss `boolZeroOneLoss` ($m = 1$, $\sigma = 1/2$,
$\lambda = \sqrt{2\sigma^2/m} = 1/\sqrt{2}$), all standing hypotheses of Xu–Raginsky Theorem 1
hold (`IsProbabilityMeasure`, product data marginal, $\sigma^2$-sub-Gaussianity, finite mutual
information), yet for suboptimal critics — both trivial $(0, 0)$ (where
$\mathcal{L}_{\texttt{Meta-FLO}} = 0$) and strictly positive-`FLO` critics
$g_1(w, S) = \mathbf{1}_{w = S_0}\log(5/4)$, $u_1 = \log(9/10)$ (where
$0 < I_{\mathrm{FLO}} = \log(10/9)$ and $0 < \mathcal{L}_{\texttt{Meta-FLO}}$) —
the `Meta-FLO` objective strictly underestimates the expected population risk $\mathbb{E}[R] = 1/2$.
-/
theorem metaflo_suboptimal_not_upper_bound :
    let ρ := diagonalFinOneBoolMeasure
    let μ := uniformBoolMeasure
    let ℓ := boolZeroOneLoss
    let σ : ℝ≥0 := 1 / 2
    let lam : ℝ := √(2 * (σ : ℝ) ^ 2 / (1 : ℝ))
    let rHat := ∫ p : Bool × (Fin 1 → Bool), empiricalRisk 1 ℓ p.1 p.2 ∂ρ
    let rTrue := ∫ p : Bool × (Fin 1 → Bool), trueRisk μ ℓ p.1 ∂ρ
    let g₁ : Bool → (Fin 1 → Bool) → ℝ := fun w S ↦ if w = S 0 then Real.log (5 / 4) else 0
    let u₁ : Bool → (Fin 1 → Bool) → ℝ := fun _ _ ↦ Real.log (9 / 10)
    IsProbabilityMeasure ρ ∧
      ρ.snd = (Measure.pi fun _ : Fin 1 ↦ μ) ∧
      (∀ w : Bool, HasSubgaussianMGF (fun z ↦ ℓ w z - trueRisk μ ℓ w) (σ ^ 2) μ) ∧
      mutualInfo ρ ≠ ⊤ ∧
      rHat = 0 ∧
      rTrue = 1 / 2 ∧
      metaFLOObjective rHat lam ρ (fun _ _ ↦ 0) (fun _ _ ↦ 0) = 0 ∧
      metaFLOObjective rHat lam ρ (fun _ _ ↦ 0) (fun _ _ ↦ 0) < rTrue ∧
      0 < floLowerBound ρ g₁ u₁ ∧
      0 < metaFLOObjective rHat lam ρ g₁ u₁ ∧
      metaFLOObjective rHat lam ρ g₁ u₁ < rTrue := by
  intro ρ μ ℓ σ lam rHat rTrue g₁ u₁
  have hρ_prob : IsProbabilityMeasure ρ := by
    rw [show ρ = diagonalBoolMeasure.map (Prod.map id fun b (_ : Fin 1) ↦ b) from
      diagonalFinOneBoolMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hSubG : ∀ w : Bool,
      HasSubgaussianMGF (fun z ↦ ℓ w z - trueRisk μ ℓ w) (σ ^ 2) μ := fun w ↦ by
    have hσ : σ = ‖(1 : ℝ) - 0‖₊ / 2 := by ext; norm_num [σ]
    rw [hσ, trueRisk_apply]
    exact hasSubgaussianMGF_of_mem_Icc Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun z ↦ by cases w <;> cases z <;> simp [ℓ, boolZeroOneLoss_apply])
  have hmi_ne : mutualInfo ρ ≠ ⊤ := by
    let e₁ : Bool ≃ᵐ Bool := MeasurableEquiv.refl Bool
    let e₂ : Bool ≃ᵐ (Fin 1 → Bool) := (MeasurableEquiv.funUnique (Fin 1) Bool).symm
    have hmap : ρ = diagonalBoolMeasure.map (Prod.map e₁ e₂) := by
      rw [show ρ = diagonalFinOneBoolMeasure from rfl, diagonalFinOneBoolMeasure_def]; rfl
    have hmi_le : mutualInfo ρ ≤ mutualInfo diagonalBoolMeasure := by
      rw [hmap]; exact mutualInfo_map_prodMap_le diagonalBoolMeasure e₁.measurable e₂.measurable
    have hdiag_ne : mutualInfo diagonalBoolMeasure ≠ ⊤ := by
      rw [mutualInfo_diagonalBoolMeasure]; exact ENNReal.ofReal_ne_top
    exact (lt_of_le_of_lt hmi_le (lt_top_iff_ne_top.mpr hdiag_ne)).ne
  have hrHat : rHat = 0 := by
    dsimp only [rHat, ρ]
    rw [integral_diagonalFinOneBool_ce]
    simp [empiricalRisk_apply, ℓ, boolZeroOneLoss_apply]
  have htrue_w : ∀ w : Bool, trueRisk μ ℓ w = 1 / 2 := fun w ↦ by
    rw [trueRisk_apply, integral_uniformBoolMeasure]
    cases w <;> simp [ℓ, boolZeroOneLoss_apply]
  have hrTrue : rTrue = 1 / 2 := by
    dsimp only [rTrue, ρ]
    rw [integral_diagonalFinOneBool_ce, htrue_w false, htrue_w true]
    norm_num
  have hflo0 : floLowerBound ρ (fun _ _ ↦ 0) (fun _ _ ↦ 0) = 0 := by
    rw [floLowerBound_def, snd_diagonalFinOneBool_ce]
    simp only [contrastNormalizer_apply, sub_self, Real.exp_zero, neg_zero, one_mul,
      integral_const, probReal_univ, smul_eq_mul, zero_add]
    norm_num
  have hobj0 : metaFLOObjective rHat lam ρ (fun _ _ ↦ 0) (fun _ _ ↦ 0) = 0 := by
    rw [metaFLOObjective_apply, hrHat, hflo0, max_self, Real.sqrt_zero, mul_zero, add_zero]
  have hnorm₁ : ∀ b : Bool,
      contrastNormalizer ρ.snd g₁ b (fun _ ↦ b) = 9 / 10 := fun b ↦ by
    rw [snd_diagonalFinOneBool_ce, contrastNormalizer_apply, integral_piFinOne_uniformBool_ce]
    cases b <;> simp [g₁, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4)] <;>
      norm_num
  have hflo1 : floLowerBound ρ g₁ u₁ = Real.log (10 / 9) := by
    rw [floLowerBound_def]
    dsimp only [ρ]
    rw [integral_diagonalFinOneBool_ce]
    have hnorm_f : contrastNormalizer diagonalFinOneBoolMeasure.snd g₁ false (fun _ ↦ false) =
        9 / 10 := hnorm₁ false
    have hnorm_t : contrastNormalizer diagonalFinOneBoolMeasure.snd g₁ true (fun _ ↦ true) =
        9 / 10 := hnorm₁ true
    rw [hnorm_f, hnorm_t]
    simp only [u₁, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 9 / 10)]
    rw [show (10 / 9 : ℝ) = (9 / 10)⁻¹ by norm_num, Real.log_inv]
    norm_num
    ring
  have hflo1_pos : 0 < floLowerBound ρ g₁ u₁ := by
    rw [hflo1]; exact Real.log_pos (by norm_num)
  have hlam_sq : lam ^ 2 = 1 / 2 := by
    dsimp only [lam, σ]
    rw [Real.sq_sqrt (by positivity)]
    norm_num
  have hlam_pos : 0 < lam := by dsimp only [lam, σ]; positivity
  have hobj1_pos : 0 < metaFLOObjective rHat lam ρ g₁ u₁ := by
    rw [metaFLOObjective_apply, hrHat, zero_add, max_eq_right hflo1_pos.le]
    exact mul_pos hlam_pos (Real.sqrt_pos.mpr hflo1_pos)
  have hobj1_lt : metaFLOObjective rHat lam ρ g₁ u₁ < rTrue := by
    rw [metaFLOObjective_apply, hrHat, hrTrue, zero_add, max_eq_right hflo1_pos.le]
    have hlog_lt : Real.log (10 / 9 : ℝ) < 1 / 2 := by
      have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
      linarith
    have hsq_lt : (lam * √(floLowerBound ρ g₁ u₁)) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, hlam_sq, Real.sq_sqrt hflo1_pos.le, hflo1]
      linarith
    have hprod_nn : 0 ≤ lam * √(floLowerBound ρ g₁ u₁) :=
      mul_nonneg hlam_pos.le (Real.sqrt_nonneg _)
    nlinarith
  exact ⟨hρ_prob, snd_diagonalFinOneBool_ce, hSubG, hmi_ne, hrHat, hrTrue, hobj0,
    by rw [hobj0, hrTrue]; norm_num, hflo1_pos, hobj1_pos, hobj1_lt⟩

end MetaFLOUpperBound

end Papers.arxiv_2107_01131
