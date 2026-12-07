module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luofeng Liao, Li Shen, Jia Duan, Mladen
   Kolar, Dacheng Tao, "Local AdaGrad-Type Algorithm for Stochastic Convex-Concave
   Optimization", arXiv:2106.10022 (v2), https://arxiv.org/abs/2106.10022. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10022.SequenceBounds
public import Papers.arxiv_2106_10022.SaddleProblem
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Stochastic Gradient Oracle and LocalAdaSEG Algorithm

Formalizes the unbiased stochastic saddle-gradient oracle, regularity assumptions, and pathwise
multi-worker `LocalAdaSEG` algorithm from Luofeng Liao, Li Shen, Jia Duan, Mladen Kolar, and
Dacheng Tao, *"Local AdaGrad-Type Algorithm for Stochastic Convex-Concave Optimization"*
(`arXiv:2106.10022v2`), under standard Lean axioms.

## Main declarations
- `ConvexConcaveProblem.IsSmooth`, `StochasticGradientOracle` (`meanGrad`, `IsBounded`,
  `HasBoundedVariance`), `localState`, `accumSq`, `prevEndIter`, `stepSize`, `serverWeight`,
  `serverAvg`, `syncAnchor`, `midGrad`, `midIter`, `extGrad`, `endIter`, `gradProxySq`,
  `localAdaSEGHorizon`, `localAdaSEG`, `gradNoise`, `smoothDualNoise`, `termI`, `smoothNoiseTerm`,
  `cumGradNorm`, plus monotonicity, `domZ` invariance, locality, measurability, and equivariance.

## Source correspondence
Anchored to `sn-article.tex` (`arXiv:2106.10022v2`): Section 3.1
(`\eqref{eq:gradient}`), Section 3.2
Algorithm 1, Section 3.3 `\eqref{eq:defcVmT}`, and Appendix C `\eqref{eq:defI}`,
`\eqref{eq:defV}`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2106_10022
open Finset MeasureTheory
open scoped BigOperators InnerProductSpace

section Smoothness
variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Smoothness of the saddle gradient operator `P.gradOp` with constant `L ≥ 0` on `P.domZ`. -/
def ConvexConcaveProblem.IsSmooth (P : ConvexConcaveProblem X Y) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ z ∈ P.domZ, ∀ z' ∈ P.domZ, ‖P.gradOp z - P.gradOp z'‖ ≤ L * ‖z - z'‖
/-- Definitional unfolding of `ConvexConcaveProblem.IsSmooth`. -/
theorem ConvexConcaveProblem.isSmooth_def (P : ConvexConcaveProblem X Y) : P.IsSmooth =
    fun L ↦ 0 ≤ L ∧ ∀ z ∈ P.domZ, ∀ z' ∈ P.domZ, ‖P.gradOp z - P.gradOp z'‖ ≤ L * ‖z - z'‖ := by
  rfl
/-- Characterization of `ConvexConcaveProblem.IsSmooth`. -/
@[simp, grind =] theorem ConvexConcaveProblem.isSmooth_iff
    (P : ConvexConcaveProblem X Y) (L : ℝ) : P.IsSmooth L ↔
      0 ≤ L ∧ ∀ z ∈ P.domZ, ∀ z' ∈ P.domZ, ‖P.gradOp z - P.gradOp z'‖ ≤ L * ‖z - z'‖ := by rfl
end Smoothness

section OracleAndTrajectory
variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]

/-- Unbiased stochastic saddle-gradient oracle for `P` over a measurable noise space `Ξ`. -/
structure StochasticGradientOracle (P : ConvexConcaveProblem X Y) (Ξ : Type*) [MeasurableSpace Ξ]
    where
  /-- Probability distribution of a single oracle query sample. -/
  law : Measure Ξ
  /-- `law` is a probability measure on `Ξ`. -/
  isProb : IsProbabilityMeasure law
  /-- Stochastic saddle-gradient evaluation `(z, ξ) ↦ eval z ξ`. -/
  eval : WithLp 2 (X × Y) → Ξ → WithLp 2 (X × Y)
  /-- Joint measurability of `(z, ξ) ↦ eval z ξ`. -/
  eval_measurable : Measurable (Function.uncurry eval)
  /-- Bochner integrability of `ξ ↦ eval z ξ` under `law` for every feasible `z ∈ P.domZ`. -/
  eval_integrable : ∀ z ∈ P.domZ, Integrable (eval z) law
  /-- Unbiasedness `∫ ξ, eval z ξ ∂law = P.gradOp z` for every feasible `z ∈ P.domZ`. -/
  eval_unbiased : ∀ z ∈ P.domZ, ∫ ξ, eval z ξ ∂law = P.gradOp z

section OracleAPI
variable {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Expected saddle-gradient map `z ↦ ∫ ξ, O.eval z ξ ∂O.law`, equal to `P.gradOp` on `P.domZ`. -/
noncomputable def StochasticGradientOracle.meanGrad
    (O : StochasticGradientOracle P Ξ) (z : WithLp 2 (X × Y)) : WithLp 2 (X × Y) :=
  ∫ ξ, O.eval z ξ ∂O.law
/-- Definitional unfolding of `StochasticGradientOracle.meanGrad`. -/
theorem StochasticGradientOracle.meanGrad_def
    (O : StochasticGradientOracle P Ξ) (z : WithLp 2 (X × Y)) :
    O.meanGrad z = ∫ ξ, O.eval z ξ ∂O.law := by rfl
/-- Borel measurability of `O.meanGrad` on `WithLp 2 (X × Y)`. -/
theorem StochasticGradientOracle.measurable_meanGrad [BorelSpace X] [BorelSpace Y]
    (O : StochasticGradientOracle P Ξ) : Measurable O.meanGrad := by
  have : IsProbabilityMeasure O.law := O.isProb
  exact O.eval_measurable.stronglyMeasurable.integral_prod_right.measurable
/-- On `P.domZ`, `O.meanGrad` coincides with `P.gradOp`. -/
@[simp] theorem StochasticGradientOracle.meanGrad_eq_gradOp
    (O : StochasticGradientOracle P Ξ) {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) :
    O.meanGrad z = P.gradOp z := by exact O.eval_unbiased z hz
/-- Almost-sure uniform norm bound `G > 0` on stochastic gradient evaluations over `P.domZ`. -/
def StochasticGradientOracle.IsBounded (O : StochasticGradientOracle P Ξ) (G : ℝ) : Prop :=
  0 < G ∧ ∀ᵐ ξ ∂O.law, ∀ z ∈ P.domZ, ‖O.eval z ξ‖ ≤ G
/-- Definitional unfolding of `StochasticGradientOracle.IsBounded`. -/
theorem StochasticGradientOracle.isBounded_def (O : StochasticGradientOracle P Ξ) :
    O.IsBounded = fun G ↦ 0 < G ∧ ∀ᵐ ξ ∂O.law, ∀ z ∈ P.domZ, ‖O.eval z ξ‖ ≤ G := by rfl
/-- Characterization of `StochasticGradientOracle.IsBounded`. -/
@[simp, grind =] theorem StochasticGradientOracle.isBounded_iff
    (O : StochasticGradientOracle P Ξ) (G : ℝ) :
    O.IsBounded G ↔ 0 < G ∧ ∀ᵐ ξ ∂O.law, ∀ z ∈ P.domZ, ‖O.eval z ξ‖ ≤ G := by rfl
/-- Under an almost-sure `G`-bounded oracle, `‖P.gradOp z‖ ≤ G` for all `z ∈ P.domZ`. -/
theorem StochasticGradientOracle.norm_gradOp_le_of_isBounded
    {O : StochasticGradientOracle P Ξ} {G : ℝ} (hG : O.IsBounded G)
    {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) : ‖P.gradOp z‖ ≤ G := by
  have : IsProbabilityMeasure O.law := O.isProb
  rw [← O.eval_unbiased z hz]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (O.eval_integrable z hz).norm (integrable_const G) ?_).trans_eq (by simp))
  filter_upwards [hG.2] with ξ hξ; exact hξ z hz
/-- Uniform variance bound `σ ^ 2` (with explicit integrability) for `O` over `P.domZ`. -/
def StochasticGradientOracle.HasBoundedVariance
    (O : StochasticGradientOracle P Ξ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ z ∈ P.domZ, Integrable (fun ξ ↦ ‖P.gradOp z - O.eval z ξ‖ ^ 2) O.law ∧
    ∫ ξ, ‖P.gradOp z - O.eval z ξ‖ ^ 2 ∂O.law ≤ σ ^ 2
/-- Definitional unfolding of `StochasticGradientOracle.HasBoundedVariance`. -/
theorem StochasticGradientOracle.hasBoundedVariance_def (O : StochasticGradientOracle P Ξ) :
    O.HasBoundedVariance = fun σ ↦ 0 ≤ σ ∧ ∀ z ∈ P.domZ,
      Integrable (fun ξ ↦ ‖P.gradOp z - O.eval z ξ‖ ^ 2) O.law ∧
        ∫ ξ, ‖P.gradOp z - O.eval z ξ‖ ^ 2 ∂O.law ≤ σ ^ 2 := by rfl
/-- Characterization of `StochasticGradientOracle.HasBoundedVariance`. -/
@[simp, grind =] theorem StochasticGradientOracle.hasBoundedVariance_iff
    (O : StochasticGradientOracle P Ξ) (σ : ℝ) :
    O.HasBoundedVariance σ ↔ 0 ≤ σ ∧ ∀ z ∈ P.domZ,
      Integrable (fun ξ ↦ ‖P.gradOp z - O.eval z ξ‖ ^ 2) O.law ∧
        ∫ ξ, ‖P.gradOp z - O.eval z ξ‖ ^ 2 ∂O.law ≤ σ ^ 2 := by rfl
end OracleAPI

section ExplicitPO
variable (P : ConvexConcaveProblem X Y) {Ξ : Type*} [MeasurableSpace Ξ]
  (O : StochasticGradientOracle P Ξ)

section Defs
variable (G₀ α : ℝ) (K R : ℕ)

/-- Joint worker state `(accumSq, prevEndIter)` at 0-indexed step `t`, defined recursively. -/
noncomputable def localState {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) :
    ℕ → (Fin M → ℝ) × (Fin M → WithLp 2 (X × Y))
  | 0 => (fun _ ↦ 0, fun _ ↦ 0)
  | t + 1 =>
    let st := localState ξ t
    let η : Fin M → ℝ := fun m ↦ P.domRadius * α / Real.sqrt (G₀ ^ 2 + st.1 m)
    let w : Fin M → ℝ := fun m ↦ (η m)⁻¹ / ∑ m' : Fin M, (η m')⁻¹
    let zAvg : WithLp 2 (X × Y) := ∑ m' : Fin M, w m' • st.2 m'
    let zSync : Fin M → WithLp 2 (X × Y) := fun m ↦ if t ∈ commTimes K R then zAvg else st.2 m
    let zMid : Fin M → WithLp 2 (X × Y) :=
      fun m ↦ P.projZ (zSync m - η m • O.eval (zSync m) (ξ (t, m, false)))
    let zEnd : Fin M → WithLp 2 (X × Y) :=
      fun m ↦ P.projZ (zSync m - η m • O.eval (zMid m) (ξ (t, m, true)))
    (fun m ↦ st.1 m + (‖zMid m - zSync m‖ ^ 2 + ‖zMid m - zEnd m‖ ^ 2) / (5 * η m ^ 2), zEnd)
/-- Accumulated squared gradient-proxy sum `∑_{τ < t} (Z_τ^m)^2` on worker `m` prior to `t`. -/
noncomputable def accumSq {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) : ℝ :=
  (localState P O G₀ α K R ξ t).1 m
/-- Previous end-of-step iterate `z̃_{t-1}^m` on worker `m` prior to step `t` (`0` at `t = 0`). -/
noncomputable def prevEndIter {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) :
    WithLp 2 (X × Y) := (localState P O G₀ α K R ξ t).2 m
/-- Local adaptive step size `η_t^m = D * α / √(G₀^2 + accumSq t m)` on worker `m` at step `t`. -/
noncomputable def stepSize {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) : ℝ :=
  P.domRadius * α / Real.sqrt (G₀ ^ 2 + accumSq P O G₀ α K R ξ t m)
/-- Inverse-step-size averaging weight `w_t^m = (η_t^m)⁻¹ / ∑_{m'} (η_t^{m'})⁻¹` at step `t`. -/
noncomputable def serverWeight {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) : ℝ :=
  (stepSize P O G₀ α K R ξ t m)⁻¹ / ∑ m' : Fin M, (stepSize P O G₀ α K R ξ t m')⁻¹
/-- Server-averaged iterate `z̃_{t-1}^∘ = ∑_{m'} w_t^{m'} • z̃_{t-1}^{m'}` at step `t`. -/
noncomputable def serverAvg {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) : WithLp 2 (X × Y) :=
  ∑ m' : Fin M, serverWeight P O G₀ α K R ξ t m' • prevEndIter P O G₀ α K R ξ t m'
/-- Pre-extragradient anchor `z̃_{t-1}^{m,*}` (`serverAvg t` if `t ∈ commTimes K R`). -/
noncomputable def syncAnchor {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) :
    WithLp 2 (X × Y) :=
  if t ∈ commTimes K R then serverAvg P O G₀ α K R ξ t else prevEndIter P O G₀ α K R ξ t m
/-- First-stage stochastic gradient `M_t^m = O.eval (syncAnchor t m) (ξ (t, m, false))`. -/
noncomputable def midGrad {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) :
    WithLp 2 (X × Y) := O.eval (syncAnchor P O G₀ α K R ξ t m) (ξ (t, m, false))
/-- Extragradient midpoint iterate `z_t^m = Π_{domZ}(syncAnchor t m - η_t^m • M_t^m)`. -/
noncomputable def midIter {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) :
    WithLp 2 (X × Y) := P.projZ (syncAnchor P O G₀ α K R ξ t m -
  stepSize P O G₀ α K R ξ t m • midGrad P O G₀ α K R ξ t m)
/-- Second-stage stochastic gradient `g_t^m = O.eval (midIter t m) (ξ (t, m, true))`. -/
noncomputable def extGrad {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) :
    WithLp 2 (X × Y) := O.eval (midIter P O G₀ α K R ξ t m) (ξ (t, m, true))
/-- End-of-step iterate `z̃_t^m = Π_{domZ}(syncAnchor t m - η_t^m • g_t^m)`. -/
noncomputable def endIter {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) :
    WithLp 2 (X × Y) := P.projZ (syncAnchor P O G₀ α K R ξ t m -
  stepSize P O G₀ α K R ξ t m • extGrad P O G₀ α K R ξ t m)
/-- Squared gradient-norm proxy `(Z_t^m)^2`. -/
noncomputable def gradProxySq {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) : ℝ :=
  (‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ^ 2 +
    ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2) /
    (5 * stepSize P O G₀ α K R ξ t m ^ 2)
/-- Ergodic midpoint average `(T * M)⁻¹ • ∑_{t < T} ∑_m z_t^m` over horizon `T`. -/
noncomputable def localAdaSEGHorizon (T : ℕ) {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) :
    WithLp 2 (X × Y) :=
  (((T * M : ℕ) : ℝ)⁻¹) • ∑ t ∈ Finset.range T, ∑ m : Fin M, midIter P O G₀ α K R ξ t m
/-- Output `(K * R * M)⁻¹ • ∑_{t < K * R} ∑_m z_t^m` of `LocalAdaSEG`. -/
noncomputable def localAdaSEG {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) : WithLp 2 (X × Y) :=
  localAdaSEGHorizon P O G₀ α K R (K * R) ξ
/-- Extragradient martingale noise difference `ξ_t^m = P.gradOp (z_t^m) - g_t^m`. -/
noncomputable def gradNoise {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) :
    WithLp 2 (X × Y) := P.gradOp (midIter P O G₀ α K R ξ t m) - extGrad P O G₀ α K R ξ t m
/-- Combined dual stochastic gradient noise `ζ_t^m`. -/
noncomputable def smoothDualNoise {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) :
    WithLp 2 (X × Y) :=
  (extGrad P O G₀ α K R ξ t m - P.gradOp (midIter P O G₀ α K R ξ t m)) +
    (midGrad P O G₀ α K R ξ t m - P.gradOp (syncAnchor P O G₀ α K R ξ t m))
/-- Linear stochastic-noise regret sum `I(z) = ∑_{t < T} ∑_m ⟪z_t^m - z, ξ_t^m⟫`. -/
noncomputable def termI (T : ℕ) {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (z : WithLp 2 (X × Y)) : ℝ :=
  ∑ t ∈ Finset.range T, ∑ m : Fin M,
    inner ℝ (midIter P O G₀ α K R ξ t m - z) (gradNoise P O G₀ α K R ξ t m)
/-- Cumulative smooth noise-displacement sum `V = ∑_{t < T} ∑_m ‖ζ_t^m‖ * ‖z_t^m - z̃_t^m‖`. -/
noncomputable def smoothNoiseTerm (T : ℕ) {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) : ℝ :=
  ∑ t ∈ Finset.range T, ∑ m : Fin M,
    ‖smoothDualNoise P O G₀ α K R ξ t m‖ *
      ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖
/-- Expected square-root cumulative squared stochastic gradient norm `𝒱_m(T)` on worker `m`. -/
noncomputable def cumGradNorm (T : ℕ) {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ℕ × Fin M × Bool → Ω → Ξ) (m : Fin M) : ℝ :=
  ∫ ω, Real.sqrt (∑ t ∈ Finset.range T,
    (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2)) ∂μ
end Defs

section UnfoldingAPI
variable (G₀ α : ℝ) (K R : ℕ) {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ)

/-- Definitional unfolding of `accumSq`. -/
theorem accumSq_def (t : ℕ) (m : Fin M) :
    accumSq P O G₀ α K R ξ t m = (localState P O G₀ α K R ξ t).1 m := by rfl
/-- Definitional unfolding of `prevEndIter`. -/
theorem prevEndIter_def (t : ℕ) (m : Fin M) :
    prevEndIter P O G₀ α K R ξ t m = (localState P O G₀ α K R ξ t).2 m := by rfl
/-- At `t = 0`, `accumSq` is initialized to `0`. -/
@[simp] theorem accumSq_zero (m : Fin M) : accumSq P O G₀ α K R ξ 0 m = 0 := by rfl
/-- One-step recursion for `accumSq`. -/
@[simp] theorem accumSq_succ (t : ℕ) (m : Fin M) : accumSq P O G₀ α K R ξ (t + 1) m =
    accumSq P O G₀ α K R ξ t m + gradProxySq P O G₀ α K R ξ t m := by rfl
/-- At `t = 0`, `prevEndIter` is initialized to `0`. -/
@[simp] theorem prevEndIter_zero (m : Fin M) : prevEndIter P O G₀ α K R ξ 0 m = 0 := by rfl
/-- One-step recursion `prevEndIter (t + 1) m = endIter t m`. -/
@[simp] theorem prevEndIter_succ (t : ℕ) (m : Fin M) :
    prevEndIter P O G₀ α K R ξ (t + 1) m = endIter P O G₀ α K R ξ t m := by rfl
/-- Definitional unfolding of `stepSize`. -/
theorem stepSize_def (t : ℕ) (m : Fin M) : stepSize P O G₀ α K R ξ t m =
    P.domRadius * α / Real.sqrt (G₀ ^ 2 + accumSq P O G₀ α K R ξ t m) := by rfl
/-- Definitional unfolding of `serverWeight`. -/
theorem serverWeight_def (t : ℕ) (m : Fin M) : serverWeight P O G₀ α K R ξ t m =
    (stepSize P O G₀ α K R ξ t m)⁻¹ / ∑ m' : Fin M, (stepSize P O G₀ α K R ξ t m')⁻¹ := by rfl
/-- Definitional unfolding of `serverAvg`. -/
theorem serverAvg_def (t : ℕ) : serverAvg P O G₀ α K R ξ t =
    ∑ m' : Fin M, serverWeight P O G₀ α K R ξ t m' • prevEndIter P O G₀ α K R ξ t m' := by rfl
/-- Definitional unfolding of `syncAnchor`. -/
theorem syncAnchor_def (t : ℕ) (m : Fin M) : syncAnchor P O G₀ α K R ξ t m = if t ∈ commTimes K R
    then serverAvg P O G₀ α K R ξ t else prevEndIter P O G₀ α K R ξ t m := by rfl
/-- Definitional unfolding of `midGrad`. -/
theorem midGrad_def (t : ℕ) (m : Fin M) : midGrad P O G₀ α K R ξ t m =
    O.eval (syncAnchor P O G₀ α K R ξ t m) (ξ (t, m, false)) := by rfl
/-- Definitional unfolding of `midIter`. -/
theorem midIter_def (t : ℕ) (m : Fin M) : midIter P O G₀ α K R ξ t m =
    P.projZ (syncAnchor P O G₀ α K R ξ t m -
      stepSize P O G₀ α K R ξ t m • midGrad P O G₀ α K R ξ t m) := by rfl
/-- Definitional unfolding of `extGrad`. -/
theorem extGrad_def (t : ℕ) (m : Fin M) :
    extGrad P O G₀ α K R ξ t m = O.eval (midIter P O G₀ α K R ξ t m) (ξ (t, m, true)) := by rfl
/-- Definitional unfolding of `endIter`. -/
theorem endIter_def (t : ℕ) (m : Fin M) : endIter P O G₀ α K R ξ t m =
    P.projZ (syncAnchor P O G₀ α K R ξ t m -
      stepSize P O G₀ α K R ξ t m • extGrad P O G₀ α K R ξ t m) := by rfl
/-- Definitional unfolding of `gradProxySq`. -/
theorem gradProxySq_def (t : ℕ) (m : Fin M) : gradProxySq P O G₀ α K R ξ t m =
    (‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ^ 2 +
      ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2) /
      (5 * stepSize P O G₀ α K R ξ t m ^ 2) := by rfl
/-- Definitional unfolding of `localAdaSEGHorizon`. -/
theorem localAdaSEGHorizon_def (T : ℕ) : localAdaSEGHorizon P O G₀ α K R T ξ = (((T * M : ℕ) :
    ℝ)⁻¹) • ∑ t ∈ Finset.range T, ∑ m : Fin M, midIter P O G₀ α K R ξ t m := by rfl
/-- Definitional unfolding of `localAdaSEG`. -/
theorem localAdaSEG_def :
    localAdaSEG P O G₀ α K R ξ = localAdaSEGHorizon P O G₀ α K R (K * R) ξ := by rfl
/-- Definitional unfolding of `gradNoise`. -/
theorem gradNoise_def (t : ℕ) (m : Fin M) : gradNoise P O G₀ α K R ξ t m =
    P.gradOp (midIter P O G₀ α K R ξ t m) - extGrad P O G₀ α K R ξ t m := by rfl
/-- Definitional unfolding of `smoothDualNoise`. -/
theorem smoothDualNoise_def (t : ℕ) (m : Fin M) : smoothDualNoise P O G₀ α K R ξ t m =
    (extGrad P O G₀ α K R ξ t m - P.gradOp (midIter P O G₀ α K R ξ t m)) +
      (midGrad P O G₀ α K R ξ t m - P.gradOp (syncAnchor P O G₀ α K R ξ t m)) := by rfl
/-- Definitional unfolding of `termI`. -/
theorem termI_def (T : ℕ) (z : WithLp 2 (X × Y)) : termI P O G₀ α K R T ξ z =
    ∑ t ∈ Finset.range T, ∑ m : Fin M,
      inner ℝ (midIter P O G₀ α K R ξ t m - z) (gradNoise P O G₀ α K R ξ t m) := by rfl
/-- Definitional unfolding of `smoothNoiseTerm`. -/
theorem smoothNoiseTerm_def (T : ℕ) : smoothNoiseTerm P O G₀ α K R T ξ =
    ∑ t ∈ Finset.range T, ∑ m : Fin M, ‖smoothDualNoise P O G₀ α K R ξ t m‖ *
      ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ := by rfl
/-- Definitional unfolding of `cumGradNorm`. -/
theorem cumGradNorm_def (T : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξs : ℕ × Fin M × Bool → Ω → Ξ) (m : Fin M) :
    cumGradNorm P O G₀ α K R T μ ξs m = ∫ ω, Real.sqrt (∑ t ∈ Finset.range T,
      (‖extGrad P O G₀ α K R (fun q ↦ ξs q ω) t m‖ ^ 2 +
        ‖midGrad P O G₀ α K R (fun q ↦ ξs q ω) t m‖ ^ 2)) ∂μ := by rfl
/-- Nonnegativity of the squared gradient proxy `gradProxySq`. -/
theorem gradProxySq_nonneg (t : ℕ) (m : Fin M) : 0 ≤ gradProxySq P O G₀ α K R ξ t m := by
  rw [gradProxySq_def]; positivity
/-- Nonnegativity of the accumulated squared proxy `accumSq`. -/
theorem accumSq_nonneg (t : ℕ) (m : Fin M) : 0 ≤ accumSq P O G₀ α K R ξ t m := by
  induction t with
  | zero => simp
  | succ t ih => rw [accumSq_succ]; linarith [gradProxySq_nonneg P O G₀ α K R ξ t m]
/-- Explicit finite-sum representation `accumSq t m = ∑_{τ < t} gradProxySq τ m`. -/
theorem accumSq_eq_sum (t : ℕ) (m : Fin M) :
    accumSq P O G₀ α K R ξ t m = ∑ τ ∈ Finset.range t, gradProxySq P O G₀ α K R ξ τ m := by
  induction t with
  | zero => simp
  | succ t ih => rw [accumSq_succ, ih, Finset.sum_range_succ]
/-- Explicit representation of `stepSize t m` in terms of the partial sum of `gradProxySq`. -/
theorem stepSize_eq_div_sqrt_sum (t : ℕ) (m : Fin M) : stepSize P O G₀ α K R ξ t m =
    P.domRadius * α /
      Real.sqrt (G₀ ^ 2 + ∑ τ ∈ Finset.range t, gradProxySq P O G₀ α K R ξ τ m) := by
  rw [stepSize_def, accumSq_eq_sum]
/-- Initial adaptive step size `stepSize 0 m = P.domRadius * α / G₀` when `0 < G₀`. -/
@[simp] theorem stepSize_zero (hG₀ : 0 < G₀) (m : Fin M) :
    stepSize P O G₀ α K R ξ 0 m = P.domRadius * α / G₀ := by
  rw [stepSize_def, accumSq_zero, add_zero, Real.sqrt_sq hG₀.le]
/-- At `t = 0`, the server-averaged iterate vanishes. -/
@[simp] theorem serverAvg_zero : serverAvg P O G₀ α K R ξ 0 = 0 := by simp [serverAvg_def]
/-- At `t = 0`, the synchronization anchor vanishes on every worker. -/
@[simp] theorem syncAnchor_zero (m : Fin M) : syncAnchor P O G₀ α K R ξ 0 m = 0 := by
  simp [syncAnchor_def]
end UnfoldingAPI

/-- Monotonicity of `t ↦ accumSq P O G₀ α K R ξ t m`. -/
theorem monotone_accumSq (G₀ α : ℝ) (K R : ℕ) {M : ℕ}
    (ξ : ℕ × Fin M × Bool → Ξ) (m : Fin M) : Monotone (fun t ↦ accumSq P O G₀ α K R ξ t m) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [accumSq_succ]; linarith [gradProxySq_nonneg P O G₀ α K R ξ t m]

section PosStep
variable {G₀ α : ℝ} (hG₀ : 0 < G₀) (hα : 0 < α) (K R : ℕ)
include hG₀ hα

/-- Strict positivity of `stepSize` whenever `0 < G₀` and `0 < α`. -/
theorem stepSize_pos {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) :
    0 < stepSize P O G₀ α K R ξ t m := by
  rw [stepSize_def]; have := P.domRadius_pos; have := accumSq_nonneg P O G₀ α K R ξ t m
  exact div_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
/-- Antitonicity of the local adaptive learning rate `t ↦ stepSize P O G₀ α K R ξ t m`. -/
theorem antitone_stepSize {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (m : Fin M) :
    Antitone (fun t ↦ stepSize P O G₀ α K R ξ t m) := by
  intro t₁ t₂ ht; simp only [stepSize_def]; have := accumSq_nonneg P O G₀ α K R ξ t₁ m
  exact div_le_div_of_nonneg_left (mul_nonneg P.domRadius_pos.le hα.le)
    (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (add_le_add_right (monotone_accumSq P O G₀ α K R ξ m ht) _))
/-- Nonnegativity of the inverse-step-size server weights `serverWeight`. -/
theorem serverWeight_nonneg {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) :
    0 ≤ serverWeight P O G₀ α K R ξ t m := by
  rw [serverWeight_def]; have hpos := stepSize_pos P O hG₀ hα K R ξ t
  exact div_nonneg (inv_nonneg.mpr (hpos m).le)
    (Finset.sum_nonneg fun m' _ ↦ inv_nonneg.mpr (hpos m').le)
private theorem sum_inv_stepSize_pos {M : ℕ} (hM : 0 < M) (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) :
    0 < ∑ m' : Fin M, (stepSize P O G₀ α K R ξ t m')⁻¹ := by
  have : NeZero M := ⟨hM.ne'⟩
  exact sum_pos (fun m' _ ↦ inv_pos.mpr (stepSize_pos P O hG₀ hα K R ξ t m')) univ_nonempty
/-- For `0 < M`, the server weights at step `t` sum to `1`. -/
theorem sum_serverWeight {M : ℕ} (hM : 0 < M) (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) :
    ∑ m : Fin M, serverWeight P O G₀ α K R ξ t m = 1 := by
  simp_rw [serverWeight_def, ← Finset.sum_div]
  exact div_self (sum_inv_stepSize_pos P O hG₀ hα K R hM ξ t).ne'
/-- Normalization identity `(∑_{m'} (η_t^{m'})⁻¹) * w_t^m = (η_t^m)⁻¹`. -/
theorem sum_inv_stepSize_mul_serverWeight {M : ℕ}
    (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) :
    (∑ m' : Fin M, (stepSize P O G₀ α K R ξ t m')⁻¹) * serverWeight P O G₀ α K R ξ t m =
      (stepSize P O G₀ α K R ξ t m)⁻¹ := by
  rw [serverWeight_def]
  exact mul_div_cancel₀ _ (sum_inv_stepSize_pos P O hG₀ hα K R m.pos ξ t).ne'
end PosStep

/-- Every midpoint iterate `midIter` lies in `P.domZ`. -/
theorem midIter_mem_domZ (G₀ α : ℝ) (K R : ℕ) {M : ℕ}
    (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) : midIter P O G₀ α K R ξ t m ∈ P.domZ := by
  rw [midIter_def]; exact P.projZ_mem _
/-- Every end-of-step iterate `endIter` lies in `P.domZ`. -/
theorem endIter_mem_domZ (G₀ α : ℝ) (K R : ℕ) {M : ℕ}
    (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) : endIter P O G₀ α K R ξ t m ∈ P.domZ := by
  rw [endIter_def]; exact P.projZ_mem _
/-- Every previous end-of-step iterate `prevEndIter` lies in `P.domZ`. -/
theorem prevEndIter_mem_domZ (G₀ α : ℝ) (K R : ℕ) {M : ℕ}
    (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) : prevEndIter P O G₀ α K R ξ t m ∈ P.domZ := by
  rcases t with _ | s <;> simp only [prevEndIter_zero, prevEndIter_succ]
  exacts [P.zero_mem_domZ, endIter_mem_domZ P O G₀ α K R ξ s m]
/-- For `0 < M`, `0 < G₀`, and `0 < α`, `serverAvg` lies in `P.domZ`. -/
theorem serverAvg_mem_domZ {G₀ α : ℝ} (hG₀ : 0 < G₀) (hα : 0 < α) (K R : ℕ) {M : ℕ}
    (hM : 0 < M) (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) : serverAvg P O G₀ α K R ξ t ∈ P.domZ := by
  rw [serverAvg_def]
  exact P.domZ_convex.sum_mem (fun m' _ ↦ serverWeight_nonneg P O hG₀ hα K R ξ t m')
    (sum_serverWeight P O hG₀ hα K R hM ξ t) (fun m' _ ↦ prevEndIter_mem_domZ P O G₀ α K R ξ t m')
/-- For `0 < G₀` and `0 < α`, every synchronization anchor `syncAnchor` lies in `P.domZ`. -/
theorem syncAnchor_mem_domZ {G₀ α : ℝ} (hG₀ : 0 < G₀) (hα : 0 < α) (K R : ℕ) {M : ℕ}
    (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) : syncAnchor P O G₀ α K R ξ t m ∈ P.domZ := by
  rw [syncAnchor_def]; split_ifs
  exacts [serverAvg_mem_domZ P O hG₀ hα K R m.pos ξ t, prevEndIter_mem_domZ P O G₀ α K R ξ t m]
/-- For `0 < T` and `0 < M`, `localAdaSEGHorizon` lies in `P.domZ`. -/
theorem localAdaSEGHorizon_mem_domZ (G₀ α : ℝ) (K R : ℕ) {T M : ℕ}
    (hT : 0 < T) (hM : 0 < M) (ξ : ℕ × Fin M × Bool → Ξ) :
    localAdaSEGHorizon P O G₀ α K R T ξ ∈ P.domZ := by
  rw [localAdaSEGHorizon_def, ← Finset.sum_product', Finset.smul_sum]
  have hpos : (0 : ℝ) < (T * M : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hT hM)
  refine P.domZ_convex.sum_mem (fun _ _ ↦ by positivity) ?_
    (fun p _ ↦ midIter_mem_domZ P O G₀ α K R ξ p.1 p.2)
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
/-- For `0 < K`, `0 < R`, and `0 < M`, the `LocalAdaSEG` output lies in `P.domZ`. -/
theorem localAdaSEG_mem_domZ (G₀ α : ℝ) {K R M : ℕ}
    (hK : 0 < K) (hR : 0 < R) (hM : 0 < M) (ξ : ℕ × Fin M × Bool → Ξ) :
    localAdaSEG P O G₀ α K R ξ ∈ P.domZ := by
  rw [localAdaSEG_def]; exact localAdaSEGHorizon_mem_domZ P O G₀ α K R (Nat.mul_pos hK hR) hM ξ

section WorkerPermutation
variable (G₀ α : ℝ) (K R : ℕ) {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (π : Equiv.Perm (Fin M))

private theorem state_pair_perm (t : ℕ) :
    (∀ m, accumSq P O G₀ α K R (fun (t, m, b) ↦ ξ (t, π m, b)) t m =
        accumSq P O G₀ α K R ξ t (π m)) ∧
      (∀ m, prevEndIter P O G₀ α K R (fun (t, m, b) ↦ ξ (t, π m, b)) t m =
        prevEndIter P O G₀ α K R ξ t (π m)) := by
  let ξ' : ℕ × Fin M × Bool → Ξ := fun (t, m, b) ↦ ξ (t, π m, b)
  change (∀ m, accumSq P O G₀ α K R ξ' t m = accumSq P O G₀ α K R ξ t (π m)) ∧
    (∀ m, prevEndIter P O G₀ α K R ξ' t m = prevEndIter P O G₀ α K R ξ t (π m))
  induction t with
  | zero => simp
  | succ s ih =>
    have hs (m) : stepSize P O G₀ α K R ξ' s m = stepSize P O G₀ α K R ξ s (π m) := by
      simp only [stepSize_def, ih.1 m]
    have hw (k) : serverWeight P O G₀ α K R ξ' s k = serverWeight P O G₀ α K R ξ s (π k) := by
      simp only [serverWeight_def, hs]; congr 1
      exact Equiv.sum_comp π fun j ↦ (stepSize P O G₀ α K R ξ s j)⁻¹
    have havg : serverAvg P O G₀ α K R ξ' s = serverAvg P O G₀ α K R ξ s := by
      simp only [serverAvg_def, hw, ih.2]
      exact Equiv.sum_comp π fun k ↦
        serverWeight P O G₀ α K R ξ s k • prevEndIter P O G₀ α K R ξ s k
    have hsy (m) : syncAnchor P O G₀ α K R ξ' s m = syncAnchor P O G₀ α K R ξ s (π m) := by
      simp only [syncAnchor_def, havg, ih.2 m]
    have hmi (m) : midIter P O G₀ α K R ξ' s m = midIter P O G₀ α K R ξ s (π m) := by
      simp only [midIter_def, midGrad_def, hsy m, hs m, ξ']
    have hei (m) : endIter P O G₀ α K R ξ' s m = endIter P O G₀ α K R ξ s (π m) := by
      simp only [endIter_def, extGrad_def, hsy m, hs m, hmi m, ξ']
    exact ⟨fun m ↦ by simp only [accumSq_succ, gradProxySq_def, ih.1 m, hmi m, hsy m, hei m, hs m],
      fun m ↦ by simp only [prevEndIter_succ, hei m]⟩

/-- Equivariance of `accumSq` under worker permutations. -/
theorem accumSq_perm (t : ℕ) (m : Fin M) : accumSq P O G₀ α K R (fun (t, m, b) ↦ ξ (t, π m, b))
    t m = accumSq P O G₀ α K R ξ t (π m) := by exact (state_pair_perm P O G₀ α K R ξ π t).1 m
/-- Equivariance of `prevEndIter` under worker permutations. -/
theorem prevEndIter_perm (t : ℕ) (m : Fin M) : prevEndIter P O G₀ α K R
    (fun (t, m, b) ↦ ξ (t, π m, b)) t m = prevEndIter P O G₀ α K R ξ t (π m) := by
  exact (state_pair_perm P O G₀ α K R ξ π t).2 m
/-- Equivariance of `stepSize` under worker permutations. -/
theorem stepSize_perm (t : ℕ) (m : Fin M) : stepSize P O G₀ α K R (fun (t, m, b) ↦ ξ (t, π m, b))
    t m = stepSize P O G₀ α K R ξ t (π m) := by simp only [stepSize_def, accumSq_perm]
/-- Equivariance of `serverWeight` under worker permutations. -/
theorem serverWeight_perm (t : ℕ) (m : Fin M) : serverWeight P O G₀ α K R
    (fun (t, m, b) ↦ ξ (t, π m, b)) t m = serverWeight P O G₀ α K R ξ t (π m) := by
  rw [serverWeight_def, serverWeight_def, stepSize_perm]; congr 1
  simp_rw [stepSize_perm]; exact Equiv.sum_comp π fun m' ↦ (stepSize P O G₀ α K R ξ t m')⁻¹
/-- Invariance of `serverAvg` under worker permutations. -/
theorem serverAvg_perm (t : ℕ) :
    serverAvg P O G₀ α K R (fun (t, m, b) ↦ ξ (t, π m, b)) t = serverAvg P O G₀ α K R ξ t := by
  simp only [serverAvg_def, serverWeight_perm, prevEndIter_perm]
  exact Equiv.sum_comp π fun k ↦ serverWeight P O G₀ α K R ξ t k • prevEndIter P O G₀ α K R ξ t k
/-- Equivariance of `syncAnchor` under worker permutations. -/
theorem syncAnchor_perm (t : ℕ) (m : Fin M) : syncAnchor P O G₀ α K R
    (fun (t, m, b) ↦ ξ (t, π m, b)) t m = syncAnchor P O G₀ α K R ξ t (π m) := by
  simp only [syncAnchor_def, serverAvg_perm, prevEndIter_perm]
/-- Equivariance of `midGrad` under worker permutations. -/
theorem midGrad_perm (t : ℕ) (m : Fin M) : midGrad P O G₀ α K R (fun (t, m, b) ↦ ξ (t, π m, b))
    t m = midGrad P O G₀ α K R ξ t (π m) := by simp only [midGrad_def, syncAnchor_perm]
/-- Equivariance of `midIter` under worker permutations. -/
theorem midIter_perm (t : ℕ) (m : Fin M) : midIter P O G₀ α K R (fun (t, m, b) ↦ ξ (t, π m, b))
    t m = midIter P O G₀ α K R ξ t (π m) := by
  simp only [midIter_def, syncAnchor_perm, stepSize_perm, midGrad_perm]
/-- Equivariance of `extGrad` under worker permutations. -/
theorem extGrad_perm (t : ℕ) (m : Fin M) : extGrad P O G₀ α K R (fun (t, m, b) ↦ ξ (t, π m, b))
    t m = extGrad P O G₀ α K R ξ t (π m) := by simp only [extGrad_def, midIter_perm]
/-- Equivariance of `endIter` under worker permutations. -/
theorem endIter_perm (t : ℕ) (m : Fin M) : endIter P O G₀ α K R (fun (t, m, b) ↦ ξ (t, π m, b))
    t m = endIter P O G₀ α K R ξ t (π m) := by
  simp only [endIter_def, syncAnchor_perm, stepSize_perm, extGrad_perm]
/-- Equivariance of `gradProxySq` under worker permutations. -/
theorem gradProxySq_perm (t : ℕ) (m : Fin M) : gradProxySq P O G₀ α K R
    (fun (t, m, b) ↦ ξ (t, π m, b)) t m = gradProxySq P O G₀ α K R ξ t (π m) := by
  simp only [gradProxySq_def, midIter_perm, syncAnchor_perm, endIter_perm, stepSize_perm]
/-- Invariance of `localAdaSEGHorizon` under worker permutations. -/
theorem localAdaSEGHorizon_perm (T : ℕ) : localAdaSEGHorizon P O G₀ α K R T
    (fun (t, m, b) ↦ ξ (t, π m, b)) = localAdaSEGHorizon P O G₀ α K R T ξ := by
  simp only [localAdaSEGHorizon_def, midIter_perm]
  congr 2; ext t; exact Equiv.sum_comp π fun m ↦ midIter P O G₀ α K R ξ t m
/-- Invariance of `localAdaSEG` under worker permutations. -/
theorem localAdaSEG_perm :
    localAdaSEG P O G₀ α K R (fun (t, m, b) ↦ ξ (t, π m, b)) = localAdaSEG P O G₀ α K R ξ := by
  simp only [localAdaSEG_def, localAdaSEGHorizon_perm]
end WorkerPermutation
end ExplicitPO

section Locality
variable {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]
  {O : StochasticGradientOracle P Ξ} {G₀ α : ℝ} {K R M : ℕ} {ξ₁ ξ₂ : ℕ × Fin M × Bool → Ξ}

private theorem state_pair_congr {t : ℕ}
    (h : ∀ τ < t, ∀ (m' : Fin M) (b : Bool), ξ₁ (τ, m', b) = ξ₂ (τ, m', b)) :
    (∀ m : Fin M, accumSq P O G₀ α K R ξ₁ t m = accumSq P O G₀ α K R ξ₂ t m) ∧
      (∀ m : Fin M, prevEndIter P O G₀ α K R ξ₁ t m = prevEndIter P O G₀ α K R ξ₂ t m) := by
  induction t with
  | zero => simp
  | succ s ih =>
    obtain ⟨hacc, hprev⟩ := ih fun τ hτ m' b ↦ h τ (Nat.lt_succ_of_lt hτ) m' b
    have hs (m') : stepSize P O G₀ α K R ξ₁ s m' = stepSize P O G₀ α K R ξ₂ s m' := by
      simp only [stepSize_def, hacc m']
    have hsy (m') : syncAnchor P O G₀ α K R ξ₁ s m' = syncAnchor P O G₀ α K R ξ₂ s m' := by
      simp only [syncAnchor_def, serverAvg_def, serverWeight_def, hs, hprev]
    have hmi (m') : midIter P O G₀ α K R ξ₁ s m' = midIter P O G₀ α K R ξ₂ s m' := by
      simp only [midIter_def, midGrad_def, hsy m', hs m', h s (Nat.lt_succ_self s) m' false]
    have hei (m') : endIter P O G₀ α K R ξ₁ s m' = endIter P O G₀ α K R ξ₂ s m' := by
      simp only [endIter_def, extGrad_def, hsy m', hs m', hmi m', h s (Nat.lt_succ_self s) m' true]
    exact ⟨fun m ↦ by simp only [accumSq_succ, gradProxySq_def, hacc m, hmi m, hsy m, hei m, hs m],
      fun m ↦ by simp only [prevEndIter_succ, hei m]⟩

variable {t : ℕ} {m : Fin M}
  (h : ∀ τ < t, ∀ (m' : Fin M) (b : Bool), ξ₁ (τ, m', b) = ξ₂ (τ, m', b))
include h

/-- `accumSq` at step `t` depends only on oracle samples strictly prior to `t`. -/
theorem accumSq_congr : accumSq P O G₀ α K R ξ₁ t m = accumSq P O G₀ α K R ξ₂ t m := by
  exact (state_pair_congr h).1 m
/-- `prevEndIter` at step `t` depends only on oracle samples strictly prior to `t`. -/
theorem prevEndIter_congr :
    prevEndIter P O G₀ α K R ξ₁ t m = prevEndIter P O G₀ α K R ξ₂ t m := by
  exact (state_pair_congr h).2 m
/-- `stepSize` at step `t` depends only on oracle samples strictly prior to `t`. -/
theorem stepSize_congr : stepSize P O G₀ α K R ξ₁ t m = stepSize P O G₀ α K R ξ₂ t m := by
  simp only [stepSize_def, accumSq_congr h]
/-- `serverWeight` at step `t` depends only on oracle samples strictly prior to `t`. -/
theorem serverWeight_congr :
    serverWeight P O G₀ α K R ξ₁ t m = serverWeight P O G₀ α K R ξ₂ t m := by
  simp only [serverWeight_def, stepSize_congr h]
/-- `serverAvg` at step `t` depends only on oracle samples strictly prior to `t`. -/
theorem serverAvg_congr : serverAvg P O G₀ α K R ξ₁ t = serverAvg P O G₀ α K R ξ₂ t := by
  simp only [serverAvg_def, serverWeight_congr h, prevEndIter_congr h]
/-- `syncAnchor` at step `t` depends only on oracle samples strictly prior to `t`. -/
theorem syncAnchor_congr : syncAnchor P O G₀ α K R ξ₁ t m = syncAnchor P O G₀ α K R ξ₂ t m := by
  simp only [syncAnchor_def, serverAvg_congr h, prevEndIter_congr h]
/-- `midGrad` at `(t, m)` depends only on samples prior to `t` and `ξ (t, m, false)`. -/
theorem midGrad_congr (hmid : ξ₁ (t, m, false) = ξ₂ (t, m, false)) :
    midGrad P O G₀ α K R ξ₁ t m = midGrad P O G₀ α K R ξ₂ t m := by
  simp only [midGrad_def, syncAnchor_congr h, hmid]
/-- `midIter` at `(t, m)` depends only on samples prior to `t` and `ξ (t, m, false)`. -/
theorem midIter_congr (hmid : ξ₁ (t, m, false) = ξ₂ (t, m, false)) :
    midIter P O G₀ α K R ξ₁ t m = midIter P O G₀ α K R ξ₂ t m := by
  simp only [midIter_def, syncAnchor_congr h, stepSize_congr h, midGrad_congr h hmid]

section FullStep
variable (hmid : ξ₁ (t, m, false) = ξ₂ (t, m, false)) (hext : ξ₁ (t, m, true) = ξ₂ (t, m, true))
include hmid hext

/-- `extGrad` at `(t, m)` depends only on past and step-`t` worker-`m` samples. -/
theorem extGrad_congr : extGrad P O G₀ α K R ξ₁ t m = extGrad P O G₀ α K R ξ₂ t m := by
  let _ := hext; simp only [extGrad_def, midIter_congr h hmid, hext]
/-- `endIter` at `(t, m)` depends only on past and step-`t` worker-`m` samples. -/
theorem endIter_congr : endIter P O G₀ α K R ξ₁ t m = endIter P O G₀ α K R ξ₂ t m := by
  simp only [endIter_def, syncAnchor_congr h, stepSize_congr h, extGrad_congr h hmid hext]
/-- `gradProxySq` at `(t, m)` depends only on past and step-`t` worker-`m` samples. -/
theorem gradProxySq_congr :
    gradProxySq P O G₀ α K R ξ₁ t m = gradProxySq P O G₀ α K R ξ₂ t m := by
  simp only [gradProxySq_def, midIter_congr h hmid, syncAnchor_congr h,
    endIter_congr h hmid hext, stepSize_congr h]
/-- `gradNoise` at `(t, m)` depends only on past and step-`t` worker-`m` samples. -/
theorem gradNoise_congr : gradNoise P O G₀ α K R ξ₁ t m = gradNoise P O G₀ α K R ξ₂ t m := by
  simp only [gradNoise_def, midIter_congr h hmid, extGrad_congr h hmid hext]
/-- `smoothDualNoise` at `(t, m)` depends only on past and step-`t` worker-`m` samples. -/
theorem smoothDualNoise_congr :
    smoothDualNoise P O G₀ α K R ξ₁ t m = smoothDualNoise P O G₀ α K R ξ₂ t m := by
  simp only [smoothDualNoise_def, extGrad_congr h hmid hext, midIter_congr h hmid,
    midGrad_congr h hmid, syncAnchor_congr h]
end FullStep
end Locality

section Measurability
variable [BorelSpace X] [BorelSpace Y] (P : ConvexConcaveProblem X Y) {Ξ : Type*}
  [MeasurableSpace Ξ] (O : StochasticGradientOracle P Ξ)

section Unconditional
variable (G₀ α : ℝ) (K R : ℕ) {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hξ : ∀ q, Measurable (ξ q))
include hξ

private theorem m_sync {t : ℕ} {m : Fin M}
    (hs : ∀ m', Measurable (fun ω ↦ stepSize P O G₀ α K R (fun q ↦ ξ q ω) t m'))
    (hp : ∀ m', Measurable (fun ω ↦ prevEndIter P O G₀ α K R (fun q ↦ ξ q ω) t m')) :
    Measurable (fun ω ↦ syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
  let _ := hξ; simp only [syncAnchor_def]; split_ifs
  · simp only [serverAvg_def, serverWeight_def]
    exact Finset.measurable_sum univ fun k _ ↦ ((hs k).inv.div
      (Finset.measurable_sum univ fun j _ ↦ (hs j).inv)).smul (hp k)
  · exact hp m

private theorem measurable_state_pair (t : ℕ) :
    (∀ m : Fin M, Measurable (fun ω ↦ accumSq P O G₀ α K R (fun q ↦ ξ q ω) t m)) ∧
      (∀ m : Fin M, Measurable (fun ω ↦ prevEndIter P O G₀ α K R (fun q ↦ ξ q ω) t m)) := by
  induction t with
  | zero =>
    let _ := hξ; simp only [accumSq_zero, prevEndIter_zero]
    exact ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
  | succ s ih =>
    have hs (m) : Measurable (fun ω ↦ stepSize P O G₀ α K R (fun q ↦ ξ q ω) s m) := by
      simp only [stepSize_def]; exact measurable_const.div (measurable_const.add (ih.1 m)).sqrt
    have hsy (m) := m_sync P O G₀ α K R hξ hs ih.2 (m := m)
    have hmi (m) : Measurable (fun ω ↦ midIter P O G₀ α K R (fun q ↦ ξ q ω) s m) := by
      simp only [midIter_def, midGrad_def]; exact P.measurable_projZ.comp
        ((hsy m).sub ((hs m).smul (O.eval_measurable.comp ((hsy m).prodMk (hξ (s, m, false))))))
    have hei (m) : Measurable (fun ω ↦ endIter P O G₀ α K R (fun q ↦ ξ q ω) s m) := by
      simp only [endIter_def, extGrad_def]; exact P.measurable_projZ.comp
        ((hsy m).sub ((hs m).smul (O.eval_measurable.comp ((hmi m).prodMk (hξ (s, m, true))))))
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · simp only [accumSq_succ, gradProxySq_def]
      exact (ih.1 m).add (((((hmi m).sub (hsy m)).norm.pow_const 2).add
        (((hmi m).sub (hei m)).norm.pow_const 2)).div (measurable_const.mul ((hs m).pow_const 2)))
    · simp only [prevEndIter_succ]; exact hei m

/-- Measurability of `ω ↦ accumSq ... (fun q ↦ ξ q ω) t m`. -/
theorem measurable_accumSq (t : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ accumSq P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
  exact (measurable_state_pair P O G₀ α K R hξ t).1 m
/-- Measurability of `ω ↦ prevEndIter ... (fun q ↦ ξ q ω) t m`. -/
theorem measurable_prevEndIter (t : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ prevEndIter P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
  exact (measurable_state_pair P O G₀ α K R hξ t).2 m
/-- Measurability of `ω ↦ stepSize ... (fun q ↦ ξ q ω) t m`. -/
theorem measurable_stepSize (t : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ stepSize P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
  simp only [stepSize_def]
  exact measurable_const.div (measurable_const.add (measurable_accumSq P O G₀ α K R hξ t m)).sqrt
/-- Measurability of `ω ↦ serverWeight ... (fun q ↦ ξ q ω) t m`. -/
theorem measurable_serverWeight (t : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ serverWeight P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
  simp only [serverWeight_def]; exact (measurable_stepSize P O G₀ α K R hξ t m).inv.div
    (Finset.measurable_sum univ fun m' _ ↦ (measurable_stepSize P O G₀ α K R hξ t m').inv)
/-- Measurability of `ω ↦ serverAvg ... (fun q ↦ ξ q ω) t`. -/
theorem measurable_serverAvg (t : ℕ) :
    Measurable (fun ω ↦ serverAvg P O G₀ α K R (fun q ↦ ξ q ω) t) := by
  simp only [serverAvg_def]; exact Finset.measurable_sum univ fun m' _ ↦
    (measurable_serverWeight P O G₀ α K R hξ t m').smul
      (measurable_prevEndIter P O G₀ α K R hξ t m')
/-- Measurability of `ω ↦ syncAnchor ... (fun q ↦ ξ q ω) t m`. -/
theorem measurable_syncAnchor (t : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
  exact m_sync P O G₀ α K R hξ (measurable_stepSize P O G₀ α K R hξ t)
    (measurable_prevEndIter P O G₀ α K R hξ t)
/-- Measurability of `ω ↦ midGrad ... (fun q ↦ ξ q ω) t m`. -/
theorem measurable_midGrad (t : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
  simp only [midGrad_def]; exact O.eval_measurable.comp
    ((measurable_syncAnchor P O G₀ α K R hξ t m).prodMk (hξ (t, m, false)))
/-- Measurability of `ω ↦ midIter ... (fun q ↦ ξ q ω) t m`. -/
theorem measurable_midIter (t : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ midIter P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
  simp only [midIter_def]; exact P.measurable_projZ.comp ((measurable_syncAnchor P O G₀ α K R hξ
    t m).sub ((measurable_stepSize P O G₀ α K R hξ t m).smul
    (measurable_midGrad P O G₀ α K R hξ t m)))
/-- Measurability of `ω ↦ extGrad ... (fun q ↦ ξ q ω) t m`. -/
theorem measurable_extGrad (t : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
  simp only [extGrad_def]
  exact O.eval_measurable.comp ((measurable_midIter P O G₀ α K R hξ t m).prodMk (hξ (t, m, true)))
/-- Measurability of `ω ↦ endIter ... (fun q ↦ ξ q ω) t m`. -/
theorem measurable_endIter (t : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ endIter P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
  simp only [endIter_def]; exact P.measurable_projZ.comp ((measurable_syncAnchor P O G₀ α K R hξ
    t m).sub ((measurable_stepSize P O G₀ α K R hξ t m).smul
    (measurable_extGrad P O G₀ α K R hξ t m)))
/-- Measurability of `ω ↦ gradProxySq ... (fun q ↦ ξ q ω) t m`. -/
theorem measurable_gradProxySq (t : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
  simp only [gradProxySq_def]; have hm := measurable_midIter P O G₀ α K R hξ t m
  exact (((hm.sub (measurable_syncAnchor P O G₀ α K R hξ t m)).norm.pow_const 2).add
    ((hm.sub (measurable_endIter P O G₀ α K R hξ t m)).norm.pow_const 2)).div
    (measurable_const.mul ((measurable_stepSize P O G₀ α K R hξ t m).pow_const 2))
/-- Measurability of `ω ↦ gradNoise ... (fun q ↦ ξ q ω) t m`. -/
theorem measurable_gradNoise (t : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
  simp_rw [gradNoise_def, ← O.meanGrad_eq_gradOp (midIter_mem_domZ P O G₀ α K R _ t m)]
  exact (O.measurable_meanGrad.comp (measurable_midIter P O G₀ α K R hξ t m)).sub
    (measurable_extGrad P O G₀ α K R hξ t m)
/-- Measurability of `ω ↦ termI ... (fun q ↦ ξ q ω) z`. -/
theorem measurable_termI (T : ℕ) (z : WithLp 2 (X × Y)) :
    Measurable (fun ω ↦ termI P O G₀ α K R T (fun q ↦ ξ q ω) z) := by
  simp only [termI_def]; exact Finset.measurable_sum (Finset.range T) fun t _ ↦
    Finset.measurable_sum Finset.univ fun m _ ↦ continuous_inner.measurable.comp
      (((measurable_midIter P O G₀ α K R hξ t m).sub measurable_const).prodMk
        (measurable_gradNoise P O G₀ α K R hξ t m))
/-- Measurability of `ω ↦ localAdaSEGHorizon ... (fun q ↦ ξ q ω)`. -/
theorem measurable_localAdaSEGHorizon (T : ℕ) :
    Measurable (fun ω ↦ localAdaSEGHorizon P O G₀ α K R T (fun q ↦ ξ q ω)) := by
  simp only [localAdaSEGHorizon_def]; exact (Finset.measurable_sum (Finset.range T) fun t _ ↦
    Finset.measurable_sum Finset.univ fun m _ ↦ measurable_midIter P O G₀ α K R hξ t m).const_smul
    (((T * M : ℕ) : ℝ)⁻¹)
/-- Measurability of `ω ↦ localAdaSEG ... (fun q ↦ ξ q ω)`. -/
theorem measurable_localAdaSEG :
    Measurable (fun ω ↦ localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) := by
  simp only [localAdaSEG_def]; exact measurable_localAdaSEGHorizon P O G₀ α K R hξ (K * R)
end Unconditional

/-- Measurability of `ω ↦ smoothDualNoise ... (fun q ↦ ξ q ω) t m` when `0 < G₀` and `0 < α`. -/
theorem measurable_smoothDualNoise {G₀ α : ℝ} (hG₀ : 0 < G₀) (hα : 0 < α) (K R : ℕ) {M : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hξ : ∀ q, Measurable (ξ q)) (t : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
  simp_rw [smoothDualNoise_def, ← O.meanGrad_eq_gradOp (midIter_mem_domZ P O G₀ α K R _ t m),
    ← O.meanGrad_eq_gradOp (syncAnchor_mem_domZ P O hG₀ hα K R _ t m)]
  exact ((measurable_extGrad P O G₀ α K R hξ t m).sub
    (O.measurable_meanGrad.comp (measurable_midIter P O G₀ α K R hξ t m))).add
    ((measurable_midGrad P O G₀ α K R hξ t m).sub
      (O.measurable_meanGrad.comp (measurable_syncAnchor P O G₀ α K R hξ t m)))
/-- Measurability of `ω ↦ smoothNoiseTerm ... (fun q ↦ ξ q ω)` when `0 < G₀` and `0 < α`. -/
theorem measurable_smoothNoiseTerm {G₀ α : ℝ} (hG₀ : 0 < G₀) (hα : 0 < α) (K R T : ℕ) {M : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hξ : ∀ q, Measurable (ξ q)) :
    Measurable (fun ω ↦ smoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω)) := by
  simp only [smoothNoiseTerm_def]; exact Finset.measurable_sum (range T) fun t _ ↦
    Finset.measurable_sum univ fun m _ ↦ (measurable_smoothDualNoise P O hG₀ hα K R hξ
      t m).norm.mul ((measurable_midIter P O G₀ α K R hξ t m).sub
      (measurable_endIter P O G₀ α K R hξ t m)).norm
end Measurability
end OracleAndTrajectory
end Papers.arxiv_2106_10022
