module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_14840.AdamFamily
public import Papers.arxiv_2104_14840.DualSidePL

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder

/-!
# Primal–Dual Stochastic Momentum and Adaptive Min-Max One-Step Recursions

Formalizes the trajectory definitions, stochastic oracle predicate, closest-maximizer projection,
and one-step descent and error recursions from Section 5 (Assumption 3, Algorithm 3 PDSM/PDAda,
Lemmas 3–5) and Appendices F & G (Lemmas 6–8, Lemma 10) of Guo–Xu–Yin–Jin–Yang
(`arXiv:2104.14840v7`), over `EuclideanSpace ℝ (Fin d)` and `EuclideanSpace ℝ (Fin d')`.
Re-exported by `Papers.«arxiv-2104.14840».MinMaxPDAda`.

## Main declarations

* `Papers.«arxiv-2104.14840».pdadaSeq`, `Papers.«arxiv-2104.14840».pdsmSeq`,
  `Papers.«arxiv-2104.14840».pdadaSeq_shbScaling_eq_pdsmSeq`,
  `Papers.«arxiv-2104.14840».stronglyMeasurable_pdadaSeq`,
  `Papers.«arxiv-2104.14840».memLp_pdadaSeq`, `Papers.«arxiv-2104.14840».pdadaSeq_meas_and_memLp`,
  `Papers.«arxiv-2104.14840».IsFilteredMinMaxOracle`.
* `Papers.«arxiv-2104.14840».yProj`, `Papers.«arxiv-2104.14840».isMaxOn_yProj`,
  `Papers.«arxiv-2104.14840».continuous_yProj`,
  `Papers.«arxiv-2104.14840».stronglyMeasurable_yProj`,
  `Papers.«arxiv-2104.14840».memLp_yProj`.
* `Papers.«arxiv-2104.14840».pdada_smooth_descent_le`,
  `Papers.«arxiv-2104.14840».integral_pdada_smooth_descent_le`,
  `Papers.«arxiv-2104.14840».integral_pdada_primal_var_step_le`,
  `Papers.«arxiv-2104.14840».integral_pdada_dual_sc_step_le`,
  `Papers.«arxiv-2104.14840».integral_pdada_dual_pl_step_le`,
  `Papers.«arxiv-2104.14840».exists_maximizer_dual_pl_step_le`.

## Source correspondence

From `main.tex` (`arXiv:2104.14840v7`):

* Section 5, Assumption 3 (`\label{ass:3}`, `lines 633–641`) & Algorithm 3 (`\label{alg:pdadam}`,
  `\label{eqn:sgdama}`, `lines 644–667`): `pdadaSeq`, `pdsmSeq`, `IsFilteredMinMaxOracle`.
* Section 5, Lemma 3 (`\label{lem:005_1}`) & Appendix F, Lemma 6 (`\label{lem:005}`):
  `pdada_smooth_descent_le`, `integral_pdada_smooth_descent_le`.
* Section 5, Lemma 4 (`\label{lem:var_x_1}`) & Appendix F, Lemma 7 (`\label{lem:var_x}`):
  `integral_pdada_primal_var_step_le`.
* Section 5, Lemma 5 (`\label{lem:03_1}`) & Appendix F, Lemma 8 (`\label{lem:03}`):
  `integral_pdada_dual_sc_step_le`.
* Appendix G, Lemma 10 (`\label{lem:03_withoutSC}`):
  `integral_pdada_dual_pl_step_le`, `exists_maximizer_dual_pl_step_le`.

## Formalization notes

* Section 5, Lemma 5 (`\label{lem:03_1}`, `line 743`) writes `η_y ≤ λ` instead of `η_y ≤ λ / L_f^2`
  (corrected in Appendix F, Lemma 8 `\label{lem:03}`, `line 1119`); counterexample in
  `Papers.«arxiv-2104.14840».exists_lem03_1_large_eta_y_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2104_14840

/-! ### Primal–Dual Stochastic Momentum and Adaptive Trajectories -/

section AlgorithmThree

variable {d d' : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d')))
  (x₀ v₀ : EuclideanSpace ℝ (Fin d)) (y₀ : EuclideanSpace ℝ (Fin d'))
  (β η_x η_y : ℝ) (s Ox : ℕ → EuclideanSpace ℝ (Fin d)) (Oy : ℕ → EuclideanSpace ℝ (Fin d'))

/-- Primal–Dual Adaptive (PDAda) trajectory returning `(x t, v t, y t)`:
`v (t + 1) = β • v t + (1 - β) • Ox t`, `x (t + 1) = x t - η_x • hadamard (s t) (v (t + 1))`,
and `y (t + 1) = Optimization.metricProj Y (y t + η_y • Oy t)`. -/
def pdadaSeq :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d')
  | 0 => (x₀, v₀, y₀)
  | t + 1 =>
    let p := pdadaSeq t
    let vNext := β • p.2.1 + (1 - β) • Ox t
    (p.1 - η_x • hadamard (s t) vNext, vNext, Optimization.metricProj Y (p.2.2 + η_y • Oy t))

/-- Defining recurrence for `Papers.«arxiv-2104.14840».pdadaSeq`. -/
theorem pdadaSeq_def (t : ℕ) :
    pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy t =
      Nat.casesOn t (x₀, v₀, y₀) fun k ↦
        let p := pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy k
        let vNext := β • p.2.1 + (1 - β) • Ox k
        (p.1 - η_x • hadamard (s k) vNext, vNext,
          Optimization.metricProj Y (p.2.2 + η_y • Oy k)) := by cases t <;> rfl

/-- Initial state `(x₀, v₀, y₀)` of `pdadaSeq`. -/
@[simp, grind =]
theorem pdadaSeq_zero : pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy 0 = (x₀, v₀, y₀) := rfl

/-- Full one-step transition of `pdadaSeq`. -/
theorem pdadaSeq_succ (t : ℕ) :
    pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy (t + 1) =
      let p := pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy t
      let vNext := β • p.2.1 + (1 - β) • Ox t
      (p.1 - η_x • hadamard (s t) vNext, vNext,
        Optimization.metricProj Y (p.2.2 + η_y • Oy t)) := rfl

/-- Primal momentum update of `pdadaSeq`. -/
@[simp, grind =]
theorem pdadaSeq_succ_v (t : ℕ) :
    (pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy (t + 1)).2.1 =
      β • (pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy t).2.1 + (1 - β) • Ox t := rfl

/-- Primal iterate update `x (t + 1) = x t - η_x • hadamard (s t) (v (t + 1))`. -/
theorem pdadaSeq_x_succ (t : ℕ) :
    (pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy (t + 1)).1 =
      (pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy t).1 -
        η_x • hadamard (s t) (pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy (t + 1)).2.1 := rfl

/-- Dual iterate update of `pdadaSeq`. -/
@[simp, grind =]
theorem pdadaSeq_succ_y (t : ℕ) :
    (pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy (t + 1)).2.2 =
      Optimization.metricProj Y
        ((pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy t).2.2 + η_y • Oy t) := rfl

/-- Dual feasibility along `pdadaSeq` on any nonempty closed convex `Y` when `y₀ ∈ Y`. -/
theorem pdadaSeq_y_mem {Y : Set (EuclideanSpace ℝ (Fin d'))}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {x₀ v₀ : EuclideanSpace ℝ (Fin d)} {y₀ : EuclideanSpace ℝ (Fin d')} (hy₀ : y₀ ∈ Y)
    (β η_x η_y : ℝ) (s Ox : ℕ → EuclideanSpace ℝ (Fin d))
    (Oy : ℕ → EuclideanSpace ℝ (Fin d')) (t : ℕ) :
    (pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy t).2.2 ∈ Y := by
  cases t with
  | zero => exact hy₀
  | succ k => rw [pdadaSeq_succ_y]; exact Optimization.metricProj_mem hYne hYcl hYconv _

/-- Step displacement bound `‖x (t + 1) - x t‖ ^ 2 ≤ η_x ^ 2 * c_u ^ 2 * ‖v (t + 1)‖ ^ 2`. -/
theorem norm_pdadaSeq_x_succ_sub_sq_le {c_l c_u : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d)}
    (hs : IsAdaptiveScalingBound s c_l c_u) (t : ℕ) :
    ‖(pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy (t + 1)).1 -
        (pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy t).1‖ ^ 2 ≤
      η_x ^ 2 * c_u ^ 2 * ‖(pdadaSeq Y x₀ v₀ y₀ β η_x η_y s Ox Oy (t + 1)).2.1‖ ^ 2 := by
  rw [pdadaSeq_x_succ, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_hadamard_sq_le hs.1.le (hs.2.2 t) _) (sq_nonneg _)

/-- Primal–Dual Stochastic Momentum (PDSM) trajectory returning `(x t, v t, y t)`. -/
def pdsmSeq :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d')
  | 0 => (x₀, v₀, y₀)
  | t + 1 =>
    let p := pdsmSeq t
    let vNext := β • p.2.1 + (1 - β) • Ox t
    (p.1 - η_x • vNext, vNext, Optimization.metricProj Y (p.2.2 + η_y • Oy t))

/-- Defining recurrence for `Papers.«arxiv-2104.14840».pdsmSeq`. -/
theorem pdsmSeq_def (t : ℕ) :
    pdsmSeq Y x₀ v₀ y₀ β η_x η_y Ox Oy t =
      Nat.casesOn t (x₀, v₀, y₀) fun k ↦
        let p := pdsmSeq Y x₀ v₀ y₀ β η_x η_y Ox Oy k
        let vNext := β • p.2.1 + (1 - β) • Ox k
        (p.1 - η_x • vNext, vNext, Optimization.metricProj Y (p.2.2 + η_y • Oy k)) := by
  cases t <;> rfl

/-- Initial state `(x₀, v₀, y₀)` of `pdsmSeq`. -/
@[simp, grind =]
theorem pdsmSeq_zero : pdsmSeq Y x₀ v₀ y₀ β η_x η_y Ox Oy 0 = (x₀, v₀, y₀) := rfl

/-- Full one-step transition of `pdsmSeq`. -/
theorem pdsmSeq_succ (t : ℕ) :
    pdsmSeq Y x₀ v₀ y₀ β η_x η_y Ox Oy (t + 1) =
      let p := pdsmSeq Y x₀ v₀ y₀ β η_x η_y Ox Oy t
      let vNext := β • p.2.1 + (1 - β) • Ox t
      (p.1 - η_x • vNext, vNext, Optimization.metricProj Y (p.2.2 + η_y • Oy t)) := rfl

/-- Under `shbScaling`, `pdadaSeq` coincides identically with `pdsmSeq`. -/
theorem pdadaSeq_shbScaling_eq_pdsmSeq (t : ℕ) :
    pdadaSeq Y x₀ v₀ y₀ β η_x η_y (shbScaling (d := d)) Ox Oy t =
      pdsmSeq Y x₀ v₀ y₀ β η_x η_y Ox Oy t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hhad : ∀ v : EuclideanSpace ℝ (Fin d), hadamard (shbScaling (d := d) t) v = v :=
      fun v ↦ by ext i; simp
    simp only [pdadaSeq_succ, pdsmSeq_succ, ih, hhad]

end AlgorithmThree

/-! ### Adaptedness, `L²` Integrability, Filtered Min-Max Oracle, and `yProj` -/

section HelpersAndOracle

private lemma memLp_metricProj {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsFiniteMeasure P] (Y : Set H) {z : Ω → H} (hz : MemLp z 2 P) :
    MemLp (fun ω ↦ Optimization.metricProj Y (z ω)) 2 P := by
  refine ((memLp_const ‖Optimization.metricProj Y 0‖).add hz.norm).mono'
    ((Optimization.continuous_metricProj Y).comp_aestronglyMeasurable hz.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hl := (Optimization.lipschitzWith_one_metricProj Y).dist_le_mul (z ω) 0
  simp only [dist_eq_norm, NNReal.coe_one, one_mul, sub_zero] at hl
  change ‖Optimization.metricProj Y (z ω)‖ ≤ ‖Optimization.metricProj Y 0‖ + ‖z ω‖
  linarith [norm_le_insert' (Optimization.metricProj Y (z ω)) (Optimization.metricProj Y 0)]

/-- Adaptedness (`ℱ t`-strong measurability) of the stochastic `pdadaSeq` trajectory. -/
theorem stronglyMeasurable_pdadaSeq {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {ℱ : Filtration ℕ m} {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y₀ : Ω → EuclideanSpace ℝ (Fin d')}
    {β η_x η_y : ℝ} {s Ox : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {Oy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hv₀ : StronglyMeasurable[ℱ 0] v₀)
    (hy₀ : StronglyMeasurable[ℱ 0] y₀) (hs : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t))
    (hOx : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Ox t))
    (hOy : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Oy t)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
        (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).1) ∧
      StronglyMeasurable[ℱ t] (fun ω ↦ (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
        (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).2.1) ∧
      StronglyMeasurable[ℱ t] (fun ω ↦ (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
        (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).2.2) := by
  induction t with
  | zero => exact ⟨hx₀, hv₀, hy₀⟩
  | succ t ih =>
    have hvNext : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
        (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) (t + 1)).2.1) := by
      simp only [pdadaSeq_succ_v]
      exact ((ih.2.1.mono (ℱ.mono (Nat.le_succ t))).const_smul β).add ((hOx t).const_smul (1 - β))
    refine ⟨?_, hvNext, ?_⟩
    · simp only [pdadaSeq_x_succ]
      exact (ih.1.mono (ℱ.mono (Nat.le_succ t))).sub
        ((stronglyMeasurable_hadamard (hs t) hvNext).const_smul η_x)
    · simp only [pdadaSeq_succ_y]
      exact (Optimization.continuous_metricProj Y).comp_stronglyMeasurable
        ((ih.2.2.mono (ℱ.mono (Nat.le_succ t))).add ((hOy t).const_smul η_y))

/-- Square-integrability (`L²(P)`) of the stochastic `pdadaSeq` trajectory. -/
theorem memLp_pdadaSeq {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m} {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y₀ : Ω → EuclideanSpace ℝ (Fin d')}
    {β η_x η_y c_l c_u : ℝ} {s Ox : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {Oy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    (hx₀ : MemLp x₀ 2 P) (hv₀ : MemLp v₀ 2 P) (hy₀ : MemLp y₀ 2 P)
    (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t))
    (hOx_L2 : ∀ t, MemLp (Ox t) 2 P) (hOy_L2 : ∀ t, MemLp (Oy t) 2 P) (t : ℕ) :
    MemLp (fun ω ↦ (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
        (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).1) 2 P ∧
      MemLp (fun ω ↦ (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
        (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).2.1) 2 P ∧
      MemLp (fun ω ↦ (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
        (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).2.2) 2 P := by
  induction t with
  | zero => exact ⟨hx₀, hv₀, hy₀⟩
  | succ t ih =>
    have hvNext : MemLp (fun ω ↦ (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
        (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) (t + 1)).2.1) 2 P := by
      simp only [pdadaSeq_succ_v]; exact (ih.2.1.const_smul β).add ((hOx_L2 t).const_smul (1 - β))
    refine ⟨?_, hvNext, ?_⟩
    · simp only [pdadaSeq_x_succ]
      exact ih.1.sub
        ((memLp_hadamard_of_isStochasticAdaptiveBound hs_bd (hs_meas t) hvNext).const_smul η_x)
    · simp only [pdadaSeq_succ_y]
      exact memLp_metricProj Y (ih.2.2.add ((hOy_L2 t).const_smul η_y))

/-- Unpacks coordinatewise equalities, adaptedness, and `L²(P)` membership for trajectories
satisfying `hseq : ∀ t ω, (x t ω, v t ω, y t ω) = pdadaSeq ... t`. -/
theorem pdadaSeq_meas_and_memLp {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m} {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y₀ : Ω → EuclideanSpace ℝ (Fin d')}
    {β η_x η_y c_l c_u : ℝ} {s Ox x v : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {Oy y : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0] v₀)
    (hy₀_meas : StronglyMeasurable[ℱ 0] y₀)
    (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t))
    (hOx_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Ox t))
    (hOy_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Oy t))
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P) (hy₀_L2 : MemLp y₀ 2 P)
    (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (hOx_L2 : ∀ t, MemLp (Ox t) 2 P) (hOy_L2 : ∀ t, MemLp (Oy t) 2 P)
    (hseq : ∀ t ω, (x t ω, v t ω, y t ω) = pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
      (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t) :
    (∀ t ω, x t ω = (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
        (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).1) ∧
      (∀ t ω, v t ω = (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
        (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).2.1) ∧
      (∀ t ω, y t ω = (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
        (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).2.2) ∧
      (∀ t, StronglyMeasurable[ℱ t] (x t) ∧ StronglyMeasurable[ℱ t] (v t) ∧
        StronglyMeasurable[ℱ t] (y t)) ∧
      (∀ t, MemLp (x t) 2 P ∧ MemLp (v t) 2 P ∧ MemLp (y t) 2 P) := by
  have hx_eq : ∀ t ω, x t ω = (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
      (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).1 :=
    fun t ω ↦ congrArg Prod.fst (hseq t ω)
  have hv_eq : ∀ t ω, v t ω = (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
      (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).2.1 :=
    fun t ω ↦ congrArg (fun p ↦ p.2.1) (hseq t ω)
  have hy_eq : ∀ t ω, y t ω = (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) β η_x η_y
      (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).2.2 :=
    fun t ω ↦ congrArg (fun p ↦ p.2.2) (hseq t ω)
  refine ⟨hx_eq, hv_eq, hy_eq, fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa only [← hx_eq, ← hv_eq, ← hy_eq] using
      stronglyMeasurable_pdadaSeq (Y := Y) (β := β) (η_x := η_x) (η_y := η_y)
        hx₀_meas hv₀_meas hy₀_meas hs_meas hOx_meas hOy_meas t
  · simpa only [← hx_eq, ← hv_eq, ← hy_eq] using
      memLp_pdadaSeq (Y := Y) (β := β) (η_x := η_x) (η_y := η_y)
        hx₀_L2 hv₀_L2 hy₀_L2 hs_bd hs_meas hOx_L2 hOy_L2 t

section Oracle
variable {Ω E H : Type*} {m : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Filtered unbiased stochastic min-max gradient oracle with conditional variances `≤ σ ^ 2`. -/
def IsFilteredMinMaxOracle (P : Measure Ω) (ℱ : Filtration ℕ m) (gx : E → H → E) (gy : E → H → H)
    (x Ox : ℕ → Ω → E) (y Oy : ℕ → Ω → H) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ t : ℕ, MemLp (Ox t) 2 P ∧ MemLp (Oy t) 2 P ∧
    (P[Ox t | ℱ t] =ᵐ[P] fun ω ↦ gx (x t ω) (y t ω)) ∧
    (P[Oy t | ℱ t] =ᵐ[P] fun ω ↦ gy (x t ω) (y t ω)) ∧
    (P[fun ω ↦ ‖Ox t ω - gx (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
    (P[fun ω ↦ ‖Oy t ω - gy (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2)

/-- Defining condition for `Papers.«arxiv-2104.14840».IsFilteredMinMaxOracle`. -/
theorem isFilteredMinMaxOracle_def (P : Measure Ω) (ℱ : Filtration ℕ m) (gx : E → H → E)
    (gy : E → H → H) (x Ox : ℕ → Ω → E) (y Oy : ℕ → Ω → H) (σ : ℝ) :
    IsFilteredMinMaxOracle P ℱ gx gy x Ox y Oy σ =
      (0 ≤ σ ∧ ∀ t : ℕ, MemLp (Ox t) 2 P ∧ MemLp (Oy t) 2 P ∧
        (P[Ox t | ℱ t] =ᵐ[P] fun ω ↦ gx (x t ω) (y t ω)) ∧
        (P[Oy t | ℱ t] =ᵐ[P] fun ω ↦ gy (x t ω) (y t ω)) ∧
        (P[fun ω ↦ ‖Ox t ω - gx (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
        (P[fun ω ↦ ‖Oy t ω - gy (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2)) := rfl

/-- Characterization of `Papers.«arxiv-2104.14840».IsFilteredMinMaxOracle`. -/
@[simp, grind =]
theorem isFilteredMinMaxOracle_iff {P : Measure Ω} {ℱ : Filtration ℕ m} {gx : E → H → E}
    {gy : E → H → H} {x Ox : ℕ → Ω → E} {y Oy : ℕ → Ω → H} {σ : ℝ} :
    IsFilteredMinMaxOracle P ℱ gx gy x Ox y Oy σ ↔
      0 ≤ σ ∧ ∀ t : ℕ, MemLp (Ox t) 2 P ∧ MemLp (Oy t) 2 P ∧
        (P[Ox t | ℱ t] =ᵐ[P] fun ω ↦ gx (x t ω) (y t ω)) ∧
        (P[Oy t | ℱ t] =ᵐ[P] fun ω ↦ gy (x t ω) (y t ω)) ∧
        (P[fun ω ↦ ‖Ox t ω - gx (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
        (P[fun ω ↦ ‖Oy t ω - gy (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) := Iff.rfl

/-- Unconditional primal oracle variance bound `∫ ‖Ox t - gx (x t) (y t)‖ ^ 2 ∂P ≤ σ ^ 2`. -/
theorem IsFilteredMinMaxOracle.integral_sq_sub_x_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {gx : E → H → E} {gy : E → H → H}
    {x Ox : ℕ → Ω → E} {y Oy : ℕ → Ω → H} {σ : ℝ}
    (hor : IsFilteredMinMaxOracle P ℱ gx gy x Ox y Oy σ) (t : ℕ) :
    ∫ ω, ‖Ox t ω - gx (x t ω) (y t ω)‖ ^ 2 ∂P ≤ σ ^ 2 := by
  have h := integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) (hor.2 t).2.2.2.2.1
  rwa [integral_condExp (ℱ.le t), integral_const, probReal_univ, one_smul] at h

/-- Unconditional dual oracle variance bound `∫ ‖Oy t - gy (x t) (y t)‖ ^ 2 ∂P ≤ σ ^ 2`. -/
theorem IsFilteredMinMaxOracle.integral_sq_sub_y_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {gx : E → H → E} {gy : E → H → H}
    {x Ox : ℕ → Ω → E} {y Oy : ℕ → Ω → H} {σ : ℝ}
    (hor : IsFilteredMinMaxOracle P ℱ gx gy x Ox y Oy σ) (t : ℕ) :
    ∫ ω, ‖Oy t ω - gy (x t ω) (y t ω)‖ ^ 2 ∂P ≤ σ ^ 2 := by
  have h := integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) (hor.2 t).2.2.2.2.2
  rwa [integral_condExp (ℱ.le t), integral_const, probReal_univ, one_smul] at h
end Oracle

/-- Orthogonality expansion `E‖A + c • (O - g)‖ ^ 2 = E‖A‖ ^ 2 + c ^ 2 * E‖O - g‖ ^ 2` when
`A, g` are `ℱ t`-measurable and `E[O | ℱ t] =ᵐ g`. -/
theorem integral_sq_add_smul_eq {Ω H : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m} {t : ℕ} {c : ℝ} {A O g : Ω → H}
    (hA_meas : StronglyMeasurable[ℱ t] A) (hA_L2 : MemLp A 2 P)
    (hg_meas : StronglyMeasurable[ℱ t] g) (hg_L2 : MemLp g 2 P)
    (hO_L2 : MemLp O 2 P) (hO_cond : P[O | ℱ t] =ᵐ[P] g) :
    ∫ ω, ‖A ω + c • (O ω - g ω)‖ ^ 2 ∂P =
      ∫ ω, ‖A ω‖ ^ 2 ∂P + c ^ 2 * ∫ ω, ‖O ω - g ω‖ ^ 2 ∂P := by
  let D : Ω → H := fun ω ↦ O ω - g ω
  have hD_L2 : MemLp D 2 P := hO_L2.sub hg_L2
  have hAD_int : Integrable (fun ω ↦ ⟪A ω, D ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hA_L2 hD_L2)
  have hD_cond : P[D | ℱ t] =ᵐ[P] 0 := by
    have hcg : P[g | ℱ t] = g :=
      condExp_of_stronglyMeasurable (ℱ.le t) hg_meas (hg_L2.integrable one_le_two)
    filter_upwards [condExp_sub (hO_L2.integrable one_le_two) (hg_L2.integrable one_le_two) (ℱ t),
      hO_cond] with ω hsub hO
    change P[D | ℱ t] ω = (P[O | ℱ t] - P[g | ℱ t]) ω at hsub
    rw [hsub, Pi.sub_apply, hO, hcg, sub_self, Pi.zero_apply]
  have hcross : ∫ ω, ⟪A ω, D ω⟫ ∂P = 0 := by
    have hpull : P[fun ω ↦ ⟪A ω, D ω⟫ | ℱ t] =ᵐ[P] fun ω ↦ ⟪A ω, P[D | ℱ t] ω⟫ :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hA_meas hAD_int
        (hD_L2.integrable one_le_two)
    have hz : P[fun ω ↦ ⟪A ω, D ω⟫ | ℱ t] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hpull, hD_cond] with ω hp h0
      simp only [Pi.zero_apply] at h0; rw [hp, h0, inner_zero_right]
    rw [← integral_condExp (ℱ.le t), integral_congr_ae hz, integral_zero]
  have h1 : Integrable (fun ω ↦ ‖A ω‖ ^ 2) P := hA_L2.integrable_norm_pow (by norm_num)
  have h2 : Integrable (fun ω ↦ (2 * c) * ⟪A ω, D ω⟫) P := hAD_int.const_mul (2 * c)
  have h3 : Integrable (fun ω ↦ c ^ 2 * ‖D ω‖ ^ 2) P :=
    (hD_L2.integrable_norm_pow (by norm_num)).const_mul (c ^ 2)
  have hfun : (fun ω ↦ ‖A ω + c • D ω‖ ^ 2) =
      fun ω ↦ (‖A ω‖ ^ 2 + (2 * c) * ⟪A ω, D ω⟫) + c ^ 2 * ‖D ω‖ ^ 2 := funext fun ω ↦ by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [show (fun ω ↦ ‖A ω + c • (O ω - g ω)‖ ^ 2) = fun ω ↦ ‖A ω + c • D ω‖ ^ 2 from rfl, hfun,
    integral_add (f := fun ω ↦ ‖A ω‖ ^ 2 + (2 * c) * ⟪A ω, D ω⟫)
      (g := fun ω ↦ c ^ 2 * ‖D ω‖ ^ 2) (h1.add h2) h3,
    integral_add (f := fun ω ↦ ‖A ω‖ ^ 2) (g := fun ω ↦ (2 * c) * ⟪A ω, D ω⟫) h1 h2,
    integral_const_mul, integral_const_mul, hcross, mul_zero, add_zero]

/-- Expectation form of Young's inequality:
`E‖u + v‖ ^ 2 ≤ (1 + a) * E‖u‖ ^ 2 + (1 + a⁻¹) * E‖v‖ ^ 2`. -/
theorem integral_sq_add_young_le {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} {a : ℝ} (ha : 0 < a) {u v : Ω → H} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    ∫ ω, ‖u ω + v ω‖ ^ 2 ∂P ≤
      (1 + a) * ∫ ω, ‖u ω‖ ^ 2 ∂P + (1 + a⁻¹) * ∫ ω, ‖v ω‖ ^ 2 ∂P := by
  have hu2 : Integrable (fun ω ↦ (1 + a) * ‖u ω‖ ^ 2) P :=
    (hu.integrable_norm_pow (by norm_num)).const_mul (1 + a)
  have hv2 : Integrable (fun ω ↦ (1 + a⁻¹) * ‖v ω‖ ^ 2) P :=
    (hv.integrable_norm_pow (by norm_num)).const_mul (1 + a⁻¹)
  have hm := integral_mono ((hu.add hv).integrable_norm_pow (by norm_num))
    (hu2.add hv2) (fun ω ↦ norm_add_sq_young ha (u ω) (v ω))
  simp only [Pi.add_apply] at hm
  rwa [integral_add hu2 hv2, integral_const_mul, integral_const_mul] at hm

private lemma integral_norm_sq_le_mul_sq {Ω H K : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [NormedAddCommGroup K] {P : Measure Ω} {c : ℝ}
    {u : Ω → H} {v : Ω → K} (hu : MemLp u 2 P) (hv : MemLp v 2 P)
    (hpt : ∀ ω, ‖u ω‖ ≤ c * ‖v ω‖) :
    ∫ ω, ‖u ω‖ ^ 2 ∂P ≤ c ^ 2 * ∫ ω, ‖v ω‖ ^ 2 ∂P := by
  have hm := integral_mono (hu.integrable_norm_pow (by norm_num))
    ((hv.integrable_norm_pow (by norm_num)).const_mul (c ^ 2)) fun ω ↦ by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hpt ω) 2
  rwa [integral_const_mul] at hm

/-- Joint continuity of `Function.uncurry g` from separate `L`-Lipschitz bounds
in both variables. -/
theorem continuous_uncurry_of_lipschitz {E H K : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup H] [NormedAddCommGroup K]
    {g : E → H → K} {L : ℝ} (hL : 0 ≤ L)
    (hlip_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L * ‖x₁ - x₂‖)
    (hlip_y : ∀ x y₁ y₂, ‖g x y₁ - g x y₂‖ ≤ L * ‖y₁ - y₂‖) :
    Continuous (Function.uncurry g) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (2 * L)) fun p q ↦ ?_).continuous
  simp only [dist_eq_norm, Real.coe_toNNReal (2 * L) (by linarith)]
  change ‖g p.1 p.2 - g q.1 q.2‖ ≤ 2 * L * ‖p - q‖
  have h1 := (hlip_x p.1 q.1 p.2).trans
    (mul_le_mul_of_nonneg_left (le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖) hL)
  have h2 := (hlip_y q.1 p.2 q.2).trans
    (mul_le_mul_of_nonneg_left (le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖) hL)
  change ‖g p.1 p.2 - g q.1 p.2‖ ≤ L * ‖p - q‖ at h1
  change ‖g q.1 p.2 - g q.1 q.2‖ ≤ L * ‖p - q‖ at h2
  linarith [norm_sub_le_norm_sub_add_norm_sub (g p.1 p.2) (g q.1 p.2) (g q.1 q.2)]

/-- `L²(P)` membership of `ω ↦ g (x ω) (y ω)` when `g` is separately `L`-Lipschitz and
`x, y ∈ L²(P)`. -/
theorem memLp_uncurry_of_lipschitz {Ω E H K : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup H] [NormedAddCommGroup K]
    {P : Measure Ω} [IsFiniteMeasure P] {g : E → H → K} {L : ℝ} (hL : 0 ≤ L)
    (hlip_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L * ‖x₁ - x₂‖)
    (hlip_y : ∀ x y₁ y₂, ‖g x y₁ - g x y₂‖ ≤ L * ‖y₁ - y₂‖)
    {x : Ω → E} {y : Ω → H} (hx : MemLp x 2 P) (hy : MemLp y 2 P) :
    MemLp (fun ω ↦ g (x ω) (y ω)) 2 P := by
  refine (((memLp_const ‖g 0 0‖).add (hx.norm.const_mul L)).add (hy.norm.const_mul L)).mono'
    ((continuous_uncurry_of_lipschitz hL hlip_x hlip_y).comp_aestronglyMeasurable
      (hx.aestronglyMeasurable.prodMk hy.aestronglyMeasurable))
    (Eventually.of_forall fun ω ↦ ?_)
  have h1 := hlip_x (x ω) 0 (y ω); rw [sub_zero] at h1
  have h2 := hlip_y 0 (y ω) 0; rw [sub_zero] at h2
  change ‖g (x ω) (y ω)‖ ≤ ‖g 0 0‖ + L * ‖x ω‖ + L * ‖y ω‖
  linarith [norm_le_insert' (g (x ω) (y ω)) (g 0 0),
    norm_sub_le_norm_sub_add_norm_sub (g (x ω) (y ω)) (g 0 (y ω)) (g 0 0)]

/-- Shifted geometric-decay telescoping bound on `∑ t ∈ range (T + 1), a (t + 1)` from
`a (t + 1) ≤ (1 - α) * a t + b t` with `0 < α ≤ 1`. -/
theorem sum_succ_le_of_one_step_geom_decay {a b : ℕ → ℝ} {α : ℝ} {T : ℕ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (ha0 : 0 ≤ a 0) (haT : 0 ≤ a (T + 1))
    (hstep : ∀ t ≤ T, a (t + 1) ≤ (1 - α) * a t + b t) :
    ∑ t ∈ Finset.range (T + 1), a (t + 1) ≤
      a 0 / α + (1 / α) * ∑ t ∈ Finset.range (T + 1), b t := by
  have hsum := sum_le_of_one_step_geom_decay hα_pos haT hstep
  have h1 : ∑ t ∈ Finset.range (T + 1), a (t + 1) ≤
      (1 - α) * (∑ t ∈ Finset.range (T + 1), a t) + ∑ t ∈ Finset.range (T + 1), b t := by
    calc ∑ t ∈ Finset.range (T + 1), a (t + 1)
        ≤ ∑ t ∈ Finset.range (T + 1), ((1 - α) * a t + b t) :=
          Finset.sum_le_sum fun t ht ↦ hstep t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
      _ = (1 - α) * (∑ t ∈ Finset.range (T + 1), a t) + ∑ t ∈ Finset.range (T + 1), b t := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have h2 := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hα_le)
  have hid : (1 - α) * (a 0 / α + (1 / α) * ∑ t ∈ Finset.range (T + 1), b t) +
      ∑ t ∈ Finset.range (T + 1), b t =
      (a 0 / α + (1 / α) * ∑ t ∈ Finset.range (T + 1), b t) - a 0 := by
    field_simp [hα_pos.ne']; ring
  linarith

section YProj
variable {E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Closest-maximizer projection `Optimization.metricProj {z | IsMaxOn (f x) Set.univ z} y`. -/
def yProj (f : E → H → ℝ) (x : E) (y : H) : H :=
  Optimization.metricProj {z : H | IsMaxOn (f x) Set.univ z} y

/-- Definitional formula for `Papers.«arxiv-2104.14840».yProj`. -/
theorem yProj_def (f : E → H → ℝ) (x : E) (y : H) :
    yProj f x y = Optimization.metricProj {z : H | IsMaxOn (f x) Set.univ z} y := rfl

/-- Under concavity and dual-side `lam`-PL, `yProj f x y` is a global maximizer of `f x`. -/
theorem isMaxOn_yProj {f : E → H → ℝ} {gy : E → H → H} {lam : ℝ} {x : E}
    (hconc : ConcaveOn ℝ Set.univ (f x))
    (hdy : ∀ y : H, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hpl : TauCeti.IsPolyakLojasiewicz lam (-sSup (Set.range (f x)))
      (fun y ↦ -f x y) (fun y ↦ -gy x y)) (y : H) :
    IsMaxOn (f x) Set.univ (yProj f x y) :=
  Optimization.metricProj_mem (nonempty_isMaxOn_of_isPolyakLojasiewicz_neg hdy hpl)
    (isClosed_isMaxOn (continuous_iff_continuousAt.2 fun z ↦ (hdy z).continuousAt))
    (convex_isMaxOn_of_concaveOn hconc) y

private lemma norm_sub_yProj_le_of_isMaxOn {f : E → H → ℝ} {gy : E → H → H} {lam : ℝ} {x : E}
    (hconc : ConcaveOn ℝ Set.univ (f x))
    (hdy : ∀ y : H, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hpl : TauCeti.IsPolyakLojasiewicz lam (-sSup (Set.range (f x)))
      (fun y ↦ -f x y) (fun y ↦ -gy x y)) (y : H) {z : H} (hz : IsMaxOn (f x) Set.univ z) :
    ‖y - yProj f x y‖ ≤ ‖y - z‖ := by
  rw [yProj_def, ← infDist_eq_norm_sub_metricProj
    (nonempty_isMaxOn_of_isPolyakLojasiewicz_neg hdy hpl)
    (isClosed_isMaxOn (continuous_iff_continuousAt.2 fun w ↦ (hdy w).continuousAt))
    (convex_isMaxOn_of_concaveOn hconc) y]
  simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := y) hz

/-- Joint continuity of `(x, y) ↦ yProj f x y` under concavity, dual-side `lam`-PL, and
`L_f`-Lipschitz variation of `gy` in `x`. -/
theorem continuous_yProj [NormedAddCommGroup E] {f : E → H → ℝ} {gy : E → H → H} {L_f lam : ℝ}
    (hL_f : 0 ≤ L_f) (hconc : ∀ x : E, ConcaveOn ℝ Set.univ (f x))
    (hdy : ∀ x : E, ∀ y : H, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ x₁ x₂ : E, ∀ y : H, ‖gy x₁ y - gy x₂ y‖ ≤ L_f * ‖x₁ - x₂‖)
    (hpl : ∀ x : E, TauCeti.IsPolyakLojasiewicz lam (-sSup (Set.range (f x)))
      (fun y ↦ -f x y) (fun y ↦ -gy x y)) : Continuous (Function.uncurry (yProj f)) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x, y⟩
  have hlam : 0 < lam := (hpl x).pos
  set κ : ℝ := L_f / lam; have hκ_nn : 0 ≤ κ := div_nonneg hL_f hlam.le
  set M₁ : Set H := {z : H | IsMaxOn (f x) Set.univ z}; set p : H := yProj f x y
  have hp : p ∈ M₁ := isMaxOn_yProj (hconc x) (hdy x) (hpl x) y
  let bound : E × H → ℝ := fun w ↦ κ * ‖x - w.1‖ +
    Real.sqrt (2 * (2 * ‖y - w.2‖ + 2 * κ * ‖x - w.1‖) * ‖y - p‖ +
      (2 * ‖y - w.2‖ + 2 * κ * ‖x - w.1‖) ^ 2)
  have hbound : ∀ w : E × H, ‖yProj f w.1 w.2 - p‖ ≤ bound w := by
    rintro ⟨x', y'⟩; set p' : H := yProj f x' y'
    have hp' := isMaxOn_yProj (hconc x') (hdy x') (hpl x') y'
    obtain ⟨hq_max, hq_dist⟩ := norm_sub_metricProj_isMaxOn_le hdy hlip hconc hpl (x₂ := x') hp
    obtain ⟨hr_max, hr_dist⟩ := norm_sub_metricProj_isMaxOn_le hdy hlip hconc hpl (x₂ := x) hp'
    set q := Optimization.metricProj {z : H | IsMaxOn (f x') Set.univ z} p
    set r := Optimization.metricProj M₁ p'
    have hvi : ⟪y - p, r - p⟫ ≤ 0 := Optimization.inner_sub_metricProj_le_zero
      (nonempty_isMaxOn_of_isPolyakLojasiewicz_neg (hdy x) (hpl x))
      (isClosed_isMaxOn (continuous_iff_continuousAt.2 fun z ↦ (hdy x z).continuousAt))
      (convex_isMaxOn_of_concaveOn (hconc x)) y hr_max
    have hpyth : ‖p - r‖ ^ 2 ≤ ‖y - r‖ ^ 2 - ‖y - p‖ ^ 2 := by
      have hexp : ‖y - r‖ ^ 2 = ‖y - p‖ ^ 2 + 2 * ⟪y - p, p - r⟫ + ‖p - r‖ ^ 2 := by
        simpa only [sub_add_sub_cancel] using norm_add_sq_real (y - p) (p - r)
      have hneg : ⟪y - p, p - r⟫ = -⟪y - p, r - p⟫ := by
        rw [show p - r = -(r - p) by abel, inner_neg_right]
      linarith
    have hy'p' := norm_sub_yProj_le_of_isMaxOn (hconc x') (hdy x') (hpl x') y' hq_max
    have hyr : ‖y - r‖ ≤ ‖y - p‖ + (2 * ‖y - y'‖ + 2 * κ * ‖x - x'‖) := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub y' y q
      rw [norm_sub_rev y' y] at h1; rw [norm_sub_rev x' x] at hr_dist
      linarith [norm_sub_le_norm_sub_add_norm_sub y p q, norm_sub_le_norm_sub_add_norm_sub y y' r,
        norm_sub_le_norm_sub_add_norm_sub y' p' r]
    set δ : ℝ := 2 * ‖y - y'‖ + 2 * κ * ‖x - x'‖
    have hpr_sq : ‖p - r‖ ^ 2 ≤ 2 * δ * ‖y - p‖ + δ ^ 2 := by
      nlinarith [norm_nonneg (y - r), norm_nonneg (y - p), show 0 ≤ δ from by positivity]
    have hpr : ‖p - r‖ ≤ Real.sqrt (2 * δ * ‖y - p‖ + δ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (p - r))]; exact Real.sqrt_le_sqrt hpr_sq
    rw [norm_sub_rev x' x] at hr_dist
    linarith [norm_sub_le_norm_sub_add_norm_sub p' r p,
      show ‖r - p‖ = ‖p - r‖ from norm_sub_rev _ _]
  have hlim : Tendsto bound (𝓝 (x, y)) (𝓝 0) := by
    have hc : Continuous bound := by dsimp only [bound]; fun_prop
    simpa only [bound, sub_self, norm_zero, mul_zero, add_zero, zero_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sqrt_zero] using
      (hc.continuousAt (x := (x, y))).tendsto
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim)

/-- Adaptedness (`ℱ t`-strong measurability) of `ω ↦ yProj f (x ω) (y ω)`. -/
theorem stronglyMeasurable_yProj {Ω : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    {ℱ : Filtration ℕ m} {t : ℕ} {f : E → H → ℝ} {gy : E → H → H} {L_f lam : ℝ} (hL_f : 0 ≤ L_f)
    (hconc : ∀ x : E, ConcaveOn ℝ Set.univ (f x))
    (hdy : ∀ x : E, ∀ y : H, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ x₁ x₂ : E, ∀ y : H, ‖gy x₁ y - gy x₂ y‖ ≤ L_f * ‖x₁ - x₂‖)
    (hpl : ∀ x : E, TauCeti.IsPolyakLojasiewicz lam (-sSup (Set.range (f x)))
      (fun y ↦ -f x y) (fun y ↦ -gy x y))
    {x : Ω → E} {y : Ω → H} (hx : StronglyMeasurable[ℱ t] x) (hy : StronglyMeasurable[ℱ t] y) :
    StronglyMeasurable[ℱ t] (fun ω ↦ yProj f (x ω) (y ω)) :=
  (continuous_yProj hL_f hconc hdy hlip hpl).comp_stronglyMeasurable (hx.prodMk hy)

/-- Square-integrability (`L²(P)`) of `ω ↦ yProj f (x ω) (y ω)` when `x, y ∈ L²(P)`. -/
theorem memLp_yProj {Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsFiniteMeasure P] {f : E → H → ℝ} {gy : E → H → H} {L_f lam : ℝ}
    (hL_f : 0 ≤ L_f) (hconc : ∀ x : E, ConcaveOn ℝ Set.univ (f x))
    (hdy : ∀ x : E, ∀ y : H, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ x₁ x₂ : E, ∀ y : H, ‖gy x₁ y - gy x₂ y‖ ≤ L_f * ‖x₁ - x₂‖)
    (hpl : ∀ x : E, TauCeti.IsPolyakLojasiewicz lam (-sSup (Set.range (f x)))
      (fun y ↦ -f x y) (fun y ↦ -gy x y))
    {x : Ω → E} {y : Ω → H} (hx : MemLp x 2 P) (hy : MemLp y 2 P) :
    MemLp (fun ω ↦ yProj f (x ω) (y ω)) 2 P := by
  set p₀ : H := yProj f 0 0
  have hp₀ : IsMaxOn (f 0) Set.univ p₀ := isMaxOn_yProj (hconc 0) (hdy 0) (hpl 0) 0
  refine (((memLp_const ‖p₀‖).add (hx.norm.const_mul (L_f / lam))).add (hy.norm.const_mul 2)).mono'
    ((continuous_yProj hL_f hconc hdy hlip hpl).comp_aestronglyMeasurable
      (hx.aestronglyMeasurable.prodMk hy.aestronglyMeasurable))
    (Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨hq_max, hq_dist⟩ := norm_sub_metricProj_isMaxOn_le hdy hlip hconc hpl (x₂ := x ω) hp₀
  set q := Optimization.metricProj {z : H | IsMaxOn (f (x ω)) Set.univ z} p₀
  have hd := norm_sub_yProj_le_of_isMaxOn (hconc (x ω)) (hdy (x ω)) (hpl (x ω)) (y ω) hq_max
  rw [zero_sub, norm_neg] at hq_dist
  change ‖yProj f (x ω) (y ω)‖ ≤ ‖p₀‖ + (L_f / lam) * ‖x ω‖ + 2 * ‖y ω‖
  linarith [norm_le_insert' q p₀, show ‖q - p₀‖ = ‖p₀ - q‖ from norm_sub_rev q p₀,
    norm_sub_le (y ω) q, norm_le_insert' (yProj f (x ω) (y ω)) (y ω),
    show ‖yProj f (x ω) (y ω) - y ω‖ = ‖y ω - yProj f (x ω) (y ω)‖ from norm_sub_rev _ _]
end YProj

end HelpersAndOracle

/-! ### Smooth Primal–Dual Descent and One-Step Error Recursions -/

section OneStepRecursions

/-- Pointwise coordinatewise smooth descent for a primal–dual adaptive update when `yStar ∈ Y`
maximizes `f x` over `Y` and `F x' = sSup (f x' '' Y)`. -/
theorem pdada_smooth_descent_le {d d' : ℕ} {L_F c_l c_u η_x : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {gx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {Y : Set (EuclideanSpace ℝ (Fin d'))}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hF_eq : ∀ x', F x' = sSup (f x' '' Y))
    (hbdd : ∀ x', BddAbove (f x' '' Y)) (hc_l : 0 < c_l) (hcu : c_l ≤ c_u) (hη_x : 0 ≤ η_x)
    (hηL : η_x * L_F ≤ c_l / (2 * c_u ^ 2)) {x v_next s : EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin d')} (hs : ∀ i, c_l ≤ s i ∧ s i ≤ c_u)
    (hyStar : yStar ∈ Y) (hmax : IsMaxOn (f x) Y yStar)
    (hfx_deriv : HasFDerivAt (fun x' ↦ f x' yStar) (innerSL ℝ (gx x yStar)) x) :
    F (x - η_x • hadamard s v_next) ≤
      F x + (η_x * c_u / 2) * ‖gx x yStar - v_next‖ ^ 2 -
        (η_x * c_l / 2) * ‖gradF x‖ ^ 2 - (η_x * c_l / 4) * ‖v_next‖ ^ 2 := by
  rw [← grad_eq_gradX_of_isMaxOn (hF.hasFDerivAt x) hF_eq hbdd hyStar hmax hfx_deriv]
  exact smooth_adaptive_descent_le hF hc_l hcu hη_x hs hηL

/-- Unconditional expectation form of coordinatewise smooth primal–dual descent. -/
theorem integral_pdada_smooth_descent_le {Ω : Type*} [MeasurableSpace Ω] {d d' : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {L_F c_l c_u η_x : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {gx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {Y : Set (EuclideanSpace ℝ (Fin d'))}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hF_eq : ∀ x', F x' = sSup (f x' '' Y))
    (hbdd : ∀ x', BddAbove (f x' '' Y)) (hc_l : 0 < c_l) (hcu : c_l ≤ c_u) (hη_x : 0 ≤ η_x)
    (hηL : η_x * L_F ≤ c_l / (2 * c_u ^ 2))
    {x x_next v_next s : Ω → EuclideanSpace ℝ (Fin d)} {yStar : Ω → EuclideanSpace ℝ (Fin d')}
    (hx_L2 : MemLp x 2 P) (hv_L2 : MemLp v_next 2 P) (hs_meas : AEStronglyMeasurable s P)
    (hs : ∀ᵐ ω ∂P, ∀ i, c_l ≤ s ω i ∧ s ω i ≤ c_u)
    (hx_next : x_next =ᵐ[P] fun ω ↦ x ω - η_x • hadamard (s ω) (v_next ω))
    (hyStar : ∀ ω, yStar ω ∈ Y) (hmax : ∀ ω, IsMaxOn (f (x ω)) Y (yStar ω))
    (hfx_deriv : ∀ ω,
      HasFDerivAt (fun x' ↦ f x' (yStar ω)) (innerSL ℝ (gx (x ω) (yStar ω))) (x ω)) :
    ∫ ω, F (x_next ω) ∂P ≤
      ∫ ω, F (x ω) ∂P + (η_x * c_u / 2) * ∫ ω, ‖gx (x ω) (yStar ω) - v_next ω‖ ^ 2 ∂P -
        (η_x * c_l / 2) * ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂P -
        (η_x * c_l / 4) * ∫ ω, ‖v_next ω‖ ^ 2 ∂P := by
  have hcongr : (fun ω ↦ ‖gx (x ω) (yStar ω) - v_next ω‖ ^ 2) =
      fun ω ↦ ‖gradF (x ω) - v_next ω‖ ^ 2 := funext fun ω ↦ by
    rw [grad_eq_gradX_of_isMaxOn (hF.hasFDerivAt (x ω)) hF_eq hbdd
      (hyStar ω) (hmax ω) (hfx_deriv ω)]
  rw [hcongr]
  exact integral_smooth_adaptive_descent_le hF hc_l hcu hη_x hηL hx_L2 hv_L2 hs_meas hs hx_next

/-- One-step expectation recursion for primal gradient-tracking error along a primal–dual SEMA
update (`0 < γ ≤ 1`). -/
theorem integral_pdada_primal_var_step_le {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {t : ℕ} {γ L_F L_f σ : ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hL_F : 0 ≤ L_F) (hlip_F : ∀ a b, ‖gradF a - gradF b‖ ≤ L_F * ‖a - b‖)
    (hL_f : 0 ≤ L_f) (hlip_gx_x : ∀ x₁ x₂ y, ‖gx x₁ y - gx x₂ y‖ ≤ L_f * ‖x₁ - x₂‖)
    (hlip_gx_y : ∀ x y₁ y₂, ‖gx x y₁ - gx x y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    {x_prev x_curr v_curr v_next Ox_curr : Ω → EuclideanSpace ℝ (Fin d)}
    {y_curr yStar_curr : Ω → EuclideanSpace ℝ (Fin d')}
    (hx_prev_meas : StronglyMeasurable[ℱ t] x_prev) (hx_curr_meas : StronglyMeasurable[ℱ t] x_curr)
    (hv_curr_meas : StronglyMeasurable[ℱ t] v_curr) (hy_curr_meas : StronglyMeasurable[ℱ t] y_curr)
    (hx_prev_L2 : MemLp x_prev 2 P) (hx_curr_L2 : MemLp x_curr 2 P) (hv_curr_L2 : MemLp v_curr 2 P)
    (hy_curr_L2 : MemLp y_curr 2 P) (hyStar_curr_L2 : MemLp yStar_curr 2 P)
    (hOx_L2 : MemLp Ox_curr 2 P)
    (hOx_cond : P[Ox_curr | ℱ t] =ᵐ[P] fun ω ↦ gx (x_curr ω) (y_curr ω))
    (hOx_var : ∫ ω, ‖Ox_curr ω - gx (x_curr ω) (y_curr ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hgrad_eq : ∀ ω, gradF (x_curr ω) = gx (x_curr ω) (yStar_curr ω))
    (hv_next : v_next =ᵐ[P] fun ω ↦ (1 - γ) • v_curr ω + γ • Ox_curr ω) :
    ∫ ω, ‖v_next ω - gradF (x_curr ω)‖ ^ 2 ∂P ≤
      (1 - γ / 2) * ∫ ω, ‖v_curr ω - gradF (x_prev ω)‖ ^ 2 ∂P + 4 * γ ^ 2 * σ ^ 2 +
        10 * γ * L_f ^ 2 * ∫ ω, ‖y_curr ω - yStar_curr ω‖ ^ 2 ∂P +
        (2 * L_F ^ 2 / γ) * ∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P := by
  have hcont_F : Continuous gradF := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_F)
    fun a b ↦ by simpa only [dist_eq_norm, Real.coe_toNNReal L_F hL_F] using hlip_F a b).continuous
  have hgF_L2 : ∀ {z : Ω → EuclideanSpace ℝ (Fin d)}, MemLp z 2 P →
      MemLp (fun ω ↦ gradF (z ω)) 2 P := fun {z} hz ↦
    ((memLp_const ‖gradF 0‖).add (hz.norm.const_mul L_F)).mono'
      (hcont_F.comp_aestronglyMeasurable hz.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
        have h0 := hlip_F (z ω) 0; rw [sub_zero] at h0
        change ‖gradF (z ω)‖ ≤ ‖gradF 0‖ + L_F * ‖z ω‖
        linarith [norm_le_insert' (gradF (z ω)) (gradF 0)])
  have hg_prev_L2 := hgF_L2 hx_prev_L2; have hg_curr_L2 := hgF_L2 hx_curr_L2
  have hgx_meas : StronglyMeasurable[ℱ t] (fun ω ↦ gx (x_curr ω) (y_curr ω)) :=
    (continuous_uncurry_of_lipschitz hL_f hlip_gx_x hlip_gx_y).comp_stronglyMeasurable
      (hx_curr_meas.prodMk hy_curr_meas)
  have hgx_L2 := memLp_uncurry_of_lipschitz hL_f hlip_gx_x hlip_gx_y hx_curr_L2 hy_curr_L2
  let e := fun ω ↦ (1 - γ) • (gradF (x_curr ω) - gradF (x_prev ω))
  let D := fun ω ↦ v_curr ω - gradF (x_prev ω)
  let B := fun ω ↦ gx (x_curr ω) (y_curr ω) - gradF (x_curr ω)
  let A := fun ω ↦ (1 - γ) • D ω + γ • B ω
  have he_L2 : MemLp e 2 P := (hg_curr_L2.sub hg_prev_L2).const_smul (1 - γ)
  have hD_L2 : MemLp D 2 P := hv_curr_L2.sub hg_prev_L2
  have hB_L2 : MemLp B 2 P := hgx_L2.sub hg_curr_L2
  have hA_meas : StronglyMeasurable[ℱ t] A :=
    ((hv_curr_meas.sub (hcont_F.comp_stronglyMeasurable hx_prev_meas)).const_smul (1 - γ)).add
      ((hgx_meas.sub (hcont_F.comp_stronglyMeasurable hx_curr_meas)).const_smul γ)
  have hA_L2 : MemLp A 2 P := (hD_L2.const_smul (1 - γ)).add (hB_L2.const_smul γ)
  have hv_next_L2 : MemLp v_next 2 P :=
    ((hv_curr_L2.const_smul (1 - γ)).add (hOx_L2.const_smul γ)).ae_eq hv_next.symm
  have hstep1 : ∫ ω, ‖v_next ω - gradF (x_curr ω) + e ω‖ ^ 2 ∂P =
      ∫ ω, ‖A ω‖ ^ 2 ∂P + γ ^ 2 * ∫ ω, ‖Ox_curr ω - gx (x_curr ω) (y_curr ω)‖ ^ 2 ∂P := by
    have hae : (fun ω ↦ ‖v_next ω - gradF (x_curr ω) + e ω‖ ^ 2) =ᵐ[P]
        fun ω ↦ ‖A ω + γ • (Ox_curr ω - gx (x_curr ω) (y_curr ω))‖ ^ 2 := by
      filter_upwards [hv_next] with ω hω; congr 2; rw [hω]; dsimp only [e, A, D, B]; module
    rw [integral_congr_ae hae,
      integral_sq_add_smul_eq hA_meas hA_L2 hgx_meas hgx_L2 hOx_L2 hOx_cond]
  have hA_int : ∫ ω, ‖A ω‖ ^ 2 ∂P ≤
      ((1 - γ) ^ 2 + γ / 4) * ∫ ω, ‖D ω‖ ^ 2 ∂P + (4 * γ + γ ^ 2) * ∫ ω, ‖B ω‖ ^ 2 ∂P := by
    have hD2 := (hD_L2.integrable_norm_pow (by norm_num)).const_mul ((1 - γ) ^ 2 + γ / 4)
    have hB2 := (hB_L2.integrable_norm_pow (by norm_num)).const_mul (4 * γ + γ ^ 2)
    have hm := integral_mono (hA_L2.integrable_norm_pow (by norm_num)) (hD2.add hB2) fun ω ↦ by
      change ‖A ω‖ ^ 2 ≤ ((1 - γ) ^ 2 + γ / 4) * ‖D ω‖ ^ 2 + (4 * γ + γ ^ 2) * ‖B ω‖ ^ 2
      have hexp : ‖A ω‖ ^ 2 = (1 - γ) ^ 2 * ‖D ω‖ ^ 2 + 2 * (1 - γ) * γ * ⟪D ω, B ω⟫ +
          γ ^ 2 * ‖B ω‖ ^ 2 := by
        dsimp only [A]; rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
          real_inner_smul_right]; ring
      have h1 : 2 * (1 - γ) * γ * ⟪D ω, B ω⟫ ≤ 2 * γ * (‖D ω‖ * ‖B ω‖) := by
        have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (D ω) (B ω))
          (by nlinarith [sub_nonneg.mpr hγ_le] : 0 ≤ 2 * (1 - γ) * γ)
        nlinarith [mul_le_mul_of_nonneg_right (show 1 - γ ≤ 1 by linarith)
          (by positivity : 0 ≤ 2 * γ * (‖D ω‖ * ‖B ω‖))]
      nlinarith [mul_nonneg hγ_pos.le (sq_nonneg (‖D ω‖ / 2 - 2 * ‖B ω‖))]
    simp only [Pi.add_apply] at hm
    rwa [integral_add hD2 hB2, integral_const_mul, integral_const_mul] at hm
  have hB_int := integral_norm_sq_le_mul_sq hB_L2 (hy_curr_L2.sub hyStar_curr_L2) fun ω ↦ by
    dsimp only [B]; rw [hgrad_eq ω]; exact hlip_gx_y (x_curr ω) (y_curr ω) (yStar_curr ω)
  simp only [Pi.sub_apply] at hB_int
  have he_int : ∫ ω, ‖e ω‖ ^ 2 ∂P ≤
      (1 - γ) ^ 2 * L_F ^ 2 * ∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P := by
    have h0 := integral_norm_sq_le_mul_sq he_L2 (hx_curr_L2.sub hx_prev_L2)
      (c := (1 - γ) * L_F) fun ω ↦ by
        dsimp only [e]; rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hγ_le), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hlip_F (x_curr ω) (x_prev ω)) (sub_nonneg.mpr hγ_le)
    simp only [Pi.sub_apply] at h0; rwa [mul_pow] at h0
  have hyoung := integral_sq_add_young_le hγ_pos ((hv_next_L2.sub hg_curr_L2).add he_L2) he_L2.neg
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, add_neg_cancel_right, norm_neg] at hyoung
  have hc1 : (1 + γ) * ((1 - γ) ^ 2 + γ / 4) ≤ 1 - γ / 2 := by
    nlinarith [mul_nonneg hγ_pos.le (sub_nonneg.mpr hγ_le)]
  have hc2 : (1 + γ) * γ ^ 2 ≤ 4 * γ ^ 2 := by nlinarith [sq_nonneg γ]
  have hc3 : (1 + γ) * (4 * γ + γ ^ 2) ≤ 10 * γ := by
    nlinarith [mul_nonneg hγ_pos.le (sub_nonneg.mpr hγ_le)]
  have hc4 : (1 + γ⁻¹) * (1 - γ) ^ 2 ≤ 2 / γ := by
    rw [show (1 + γ⁻¹) * (1 - γ) ^ 2 = ((1 + γ) * (1 - γ) ^ 2) / γ by
      field_simp [hγ_pos.ne']; ring]
    exact div_le_div_of_nonneg_right
      (by nlinarith [mul_nonneg hγ_pos.le (sub_nonneg.mpr hγ_le), sq_nonneg γ]) hγ_pos.le
  set ID := ∫ ω, ‖D ω‖ ^ 2 ∂P; set Iy := ∫ ω, ‖y_curr ω - yStar_curr ω‖ ^ 2 ∂P
  set Ix := ∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P
  have hID : 0 ≤ ID := integral_nonneg fun _ ↦ sq_nonneg _
  have hIy : 0 ≤ Iy := integral_nonneg fun _ ↦ sq_nonneg _
  have hIx : 0 ≤ Ix := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : ∫ ω, ‖v_next ω - gradF (x_curr ω) + e ω‖ ^ 2 ∂P ≤
      ((1 - γ) ^ 2 + γ / 4) * ID + γ ^ 2 * σ ^ 2 + (4 * γ + γ ^ 2) * (L_f ^ 2 * Iy) := by
    nlinarith [mul_le_mul_of_nonneg_left hB_int (by positivity : 0 ≤ 4 * γ + γ ^ 2),
      mul_le_mul_of_nonneg_left hOx_var (sq_nonneg γ)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + γ),
    mul_le_mul_of_nonneg_left he_int (by positivity : 0 ≤ 1 + γ⁻¹),
    mul_le_mul_of_nonneg_right hc1 hID, mul_le_mul_of_nonneg_right hc2 (sq_nonneg σ),
    mul_le_mul_of_nonneg_right hc3 (mul_nonneg (sq_nonneg L_f) hIy),
    mul_le_mul_of_nonneg_right hc4 (mul_nonneg (sq_nonneg L_F) hIx),
    show (2 / γ) * (L_F ^ 2 * Ix) = (2 * L_F ^ 2 / γ) * Ix by ring]

private lemma dual_step_young_combine {α A B C X η_y σ κ : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hA : 0 ≤ A) (hX : 0 ≤ X)
    (hstep1 : B ≤ (1 - 2 * α) * A + η_y ^ 2 * σ ^ 2)
    (hstep2 : C ≤ (1 + α) * B + (1 + α⁻¹) * (κ ^ 2 * X)) :
    C ≤ (1 - α) * A + 2 * η_y ^ 2 * σ ^ 2 + (2 * κ ^ 2 / α) * X := by
  have hc1 : (1 + α) * (1 - 2 * α) ≤ 1 - α := by nlinarith [sq_nonneg α]
  have hc3 : 1 + α⁻¹ ≤ 2 / α := by
    rw [le_div_iff₀ hα_pos]; linarith [show (1 + α⁻¹) * α = α + 1 by field_simp [hα_pos.ne']]
  nlinarith [mul_le_mul_of_nonneg_left hstep1 (by linarith : 0 ≤ 1 + α),
    mul_le_mul_of_nonneg_right hc1 hA,
    mul_le_mul_of_nonneg_right (show 1 + α ≤ 2 by linarith)
      (mul_nonneg (sq_nonneg η_y) (sq_nonneg σ)),
    mul_le_mul_of_nonneg_right hc3 (mul_nonneg (sq_nonneg κ) hX),
    show (2 / α) * (κ ^ 2 * X) = (2 * κ ^ 2 / α) * X by ring]

private lemma continuous_argmaxMap_stronglyConcave {E H : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : E → H → ℝ} {gy : E → H → H} {Y : Set H} {lam L_f : ℝ}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hlam : 0 < lam) (hL_f : 0 ≤ L_f)
    (hconc : ∀ x : E, StrongConcaveOn Y lam (f x))
    (hdy : ∀ x : E, ∀ y : H, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ x₁ x₂ : E, ∀ y : H, ‖gy x₁ y - gy x₂ y‖ ≤ L_f * ‖x₁ - x₂‖) :
    Continuous (argmaxMap f Y) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (L_f / lam)) fun x₁ x₂ ↦ by
    simpa only [dist_eq_norm, Real.coe_toNNReal (L_f / lam) (div_nonneg hL_f hlam.le)] using
      argmaxMap_stronglyConcave_lipschitz hYne hYcl hlam hconc hdy hlip x₁ x₂).continuous

/-- `L²(P)` membership of `ω ↦ argmaxMap f Y (x ω)` under strong concavity and `x ∈ L²(P)`. -/
theorem memLp_argmaxMap_stronglyConcave {Ω E H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsFiniteMeasure P] {f : E → H → ℝ} {gy : E → H → H} {Y : Set H} {lam L_f : ℝ}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hlam : 0 < lam) (hL_f : 0 ≤ L_f)
    (hconc : ∀ x : E, StrongConcaveOn Y lam (f x))
    (hdy : ∀ x : E, ∀ y : H, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ x₁ x₂ : E, ∀ y : H, ‖gy x₁ y - gy x₂ y‖ ≤ L_f * ‖x₁ - x₂‖)
    {x : Ω → E} (hx : MemLp x 2 P) : MemLp (fun ω ↦ argmaxMap f Y (x ω)) 2 P :=
  ((memLp_const ‖argmaxMap f Y 0‖).add (hx.norm.const_mul (L_f / lam))).mono'
    ((continuous_argmaxMap_stronglyConcave hYne hYcl hlam hL_f hconc hdy
      hlip).comp_aestronglyMeasurable hx.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
      have h0 := argmaxMap_stronglyConcave_lipschitz hYne hYcl hlam hconc hdy hlip (x ω) 0
      rw [sub_zero] at h0
      change ‖argmaxMap f Y (x ω)‖ ≤ ‖argmaxMap f Y 0‖ + (L_f / lam) * ‖x ω‖
      linarith [norm_le_insert' (argmaxMap f Y (x ω)) (argmaxMap f Y 0)])

/-- Strong concavity parameter `lam` is bounded above by the gradient Lipschitz constant `L_f`
whenever `Y` is not a subsingleton. -/
theorem lam_le_Lf_of_strongConcave_nontrivial {d d' : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d'))} {lam L_f : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    (hnot : ¬ Y.Subsingleton) (hconc : ∀ x, StrongConcaveOn Y lam (f x))
    (hdy : ∀ x y, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip_y : ∀ x y₁ y₂, ‖gy x y₁ - gy x y₂‖ ≤ L_f * ‖y₁ - y₂‖) : lam ≤ L_f := by
  rw [Set.not_subsingleton_iff] at hnot; obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := hnot
  have ham := Optimization.mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn
    (hconc 0) hy₁ hy₂ (hdy 0 y₁) (hdy 0 y₂)
  have hcs : -⟪gy 0 y₂ - gy 0 y₁, y₂ - y₁⟫ ≤ ‖gy 0 y₂ - gy 0 y₁‖ * ‖y₂ - y₁‖ := by
    simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-(gy 0 y₂ - gy 0 y₁)) (y₂ - y₁)
  have hpos : 0 < ‖y₂ - y₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hm := mul_le_mul_of_nonneg_right (hlip_y 0 y₂ y₁) (norm_nonneg (y₂ - y₁))
  nlinarith [show L_f * ‖y₂ - y₁‖ * ‖y₂ - y₁‖ = L_f * ‖y₂ - y₁‖ ^ 2 by ring]

/-- One-step expectation recursion for dual tracking error `∫ ‖y - argmaxMap f Y x‖ ^ 2 ∂P`
under `lam`-strong concavity of `f x` on nonempty closed convex `Y` (`0 < η_y ≤ lam / L_f ^ 2`). -/
theorem integral_pdada_dual_sc_step_le {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {t : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d'))} {lam L_f η_y σ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    (hlam : 0 < lam) (hL_f : 0 ≤ L_f) (hηy_pos : 0 < η_y) (hηy_le : η_y ≤ lam / L_f ^ 2)
    (hconc : ∀ x, StrongConcaveOn Y lam (f x))
    (hdy : ∀ x y, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip_gy_x : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ L_f * ‖x₁ - x₂‖)
    (hlip_gy_y : ∀ x y₁ y₂, ‖gy x y₁ - gy x y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    {x_curr x_next : Ω → EuclideanSpace ℝ (Fin d)}
    {y_curr y_next Oy_curr : Ω → EuclideanSpace ℝ (Fin d')}
    (hx_curr_meas : StronglyMeasurable[ℱ t] x_curr) (hy_curr_meas : StronglyMeasurable[ℱ t] y_curr)
    (hx_curr_L2 : MemLp x_curr 2 P) (hx_next_L2 : MemLp x_next 2 P)
    (hy_curr_L2 : MemLp y_curr 2 P) (hOy_L2 : MemLp Oy_curr 2 P)
    (hy_curr_mem : ∀ ω, y_curr ω ∈ Y)
    (hOy_cond : P[Oy_curr | ℱ t] =ᵐ[P] fun ω ↦ gy (x_curr ω) (y_curr ω))
    (hOy_var : ∫ ω, ‖Oy_curr ω - gy (x_curr ω) (y_curr ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hy_next : y_next =ᵐ[P] fun ω ↦ Optimization.metricProj Y (y_curr ω + η_y • Oy_curr ω)) :
    ∫ ω, ‖y_next ω - argmaxMap f Y (x_next ω)‖ ^ 2 ∂P ≤
      (1 - η_y * lam / 2) * ∫ ω, ‖y_curr ω - argmaxMap f Y (x_curr ω)‖ ^ 2 ∂P +
        2 * η_y ^ 2 * σ ^ 2 +
        (4 * (L_f / lam) ^ 2 / (η_y * lam)) * ∫ ω, ‖x_curr ω - x_next ω‖ ^ 2 ∂P := by
  have hcont_f : ∀ x, ContinuousOn (f x) Y := fun x ↦
    (continuous_iff_continuousAt.2 fun y ↦ (hdy x y).continuousAt).continuousOn
  by_cases hsub : Y.Subsingleton
  · have hcurr0 : ∀ ω, ‖y_curr ω - argmaxMap f Y (x_curr ω)‖ ^ 2 = 0 := fun ω ↦ by
      rw [hsub (hy_curr_mem ω)
          (argmaxMap_stronglyConcave hYne hYcl hlam hconc hcont_f (x_curr ω)).1.1,
        sub_self, norm_zero, zero_pow two_ne_zero]
    have hnext0 : (fun ω ↦ ‖y_next ω - argmaxMap f Y (x_next ω)‖ ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hy_next] with ω hω
      rw [hω, hsub (Optimization.metricProj_mem hYne hYcl hYconv _)
        (argmaxMap_stronglyConcave hYne hYcl hlam hconc hcont_f (x_next ω)).1.1,
        sub_self, norm_zero, zero_pow two_ne_zero]
    rw [integral_congr_ae hnext0, integral_zero]
    simp only [hcurr0, integral_zero, mul_zero, zero_add]
    have hx_nn : 0 ≤ ∫ ω, ‖x_curr ω - x_next ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    positivity
  · have hlam_le_Lf := lam_le_Lf_of_strongConcave_nontrivial hsub hconc hdy hlip_gy_y
    have hL_f_pos : 0 < L_f := hlam.trans_le hlam_le_Lf
    have hη_lam_le1 : η_y * lam ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right hηy_le hlam.le
      have hdiv : lam / L_f ^ 2 * lam = (lam / L_f) ^ 2 := by ring
      nlinarith [(div_le_one hL_f_pos).mpr hlam_le_Lf, div_nonneg hlam.le hL_f_pos.le]
    let yS := fun ω ↦ argmaxMap f Y (x_curr ω); let ySn := fun ω ↦ argmaxMap f Y (x_next ω)
    have hcont_gy := continuous_uncurry_of_lipschitz hL_f hlip_gy_x hlip_gy_y
    have hyS_meas : StronglyMeasurable[ℱ t] yS :=
      (continuous_argmaxMap_stronglyConcave hYne hYcl hlam hL_f hconc hdy
        hlip_gy_x).comp_stronglyMeasurable hx_curr_meas
    have hyS_L2 :=
      memLp_argmaxMap_stronglyConcave hYne hYcl hlam hL_f hconc hdy hlip_gy_x hx_curr_L2
    have hySn_L2 :=
      memLp_argmaxMap_stronglyConcave hYne hYcl hlam hL_f hconc hdy hlip_gy_x hx_next_L2
    have hgy_c_meas : StronglyMeasurable[ℱ t] (fun ω ↦ gy (x_curr ω) (y_curr ω)) :=
      hcont_gy.comp_stronglyMeasurable (hx_curr_meas.prodMk hy_curr_meas)
    have hgy_S_meas : StronglyMeasurable[ℱ t] (fun ω ↦ gy (x_curr ω) (yS ω)) :=
      hcont_gy.comp_stronglyMeasurable (hx_curr_meas.prodMk hyS_meas)
    have hgy_c_L2 := memLp_uncurry_of_lipschitz hL_f hlip_gy_x hlip_gy_y hx_curr_L2 hy_curr_L2
    have hgy_S_L2 := memLp_uncurry_of_lipschitz hL_f hlip_gy_x hlip_gy_y hx_curr_L2 hyS_L2
    have hy_next_L2 : MemLp y_next 2 P :=
      (memLp_metricProj Y (hy_curr_L2.add (hOy_L2.const_smul η_y))).ae_eq hy_next.symm
    let U := fun ω ↦
      (y_curr ω + η_y • gy (x_curr ω) (y_curr ω)) - (yS ω + η_y • gy (x_curr ω) (yS ω))
    have hU_meas : StronglyMeasurable[ℱ t] U :=
      (hy_curr_meas.add (hgy_c_meas.const_smul η_y)).sub (hyS_meas.add (hgy_S_meas.const_smul η_y))
    have hU_L2 : MemLp U 2 P :=
      (hy_curr_L2.add (hgy_c_L2.const_smul η_y)).sub (hyS_L2.add (hgy_S_L2.const_smul η_y))
    have hstep1 : ∫ ω, ‖y_next ω - yS ω‖ ^ 2 ∂P ≤
        (1 - 2 * (η_y * lam / 2)) * ∫ ω, ‖y_curr ω - yS ω‖ ^ 2 ∂P + η_y ^ 2 * σ ^ 2 := by
      have hae : (fun ω ↦ ‖y_next ω - yS ω‖ ^ 2) ≤ᵐ[P]
          fun ω ↦ ‖U ω + η_y • (Oy_curr ω - gy (x_curr ω) (y_curr ω))‖ ^ 2 := by
        filter_upwards [hy_next] with ω hω
        have hsp := (argmaxMap_stronglyConcave hYne hYcl hlam hconc hcont_f (x_curr ω)).1
        have hfp : Optimization.metricProj Y (yS ω + η_y • gy (x_curr ω) (yS ω)) = yS ω :=
          metricProj_add_smul_eq_self_of_isMaxOn hYcl hYconv hsp.1 hsp.2
            (hdy (x_curr ω) (yS ω)) hηy_pos.le
        have hl := (Optimization.lipschitzWith_one_metricProj Y).dist_le_mul
          (y_curr ω + η_y • Oy_curr ω) (yS ω + η_y • gy (x_curr ω) (yS ω))
        simp only [dist_eq_norm, NNReal.coe_one, one_mul] at hl
        rw [hfp] at hl
        have hid : (y_curr ω + η_y • Oy_curr ω) - (yS ω + η_y • gy (x_curr ω) (yS ω)) =
            U ω + η_y • (Oy_curr ω - gy (x_curr ω) (y_curr ω)) := by dsimp only [U]; module
        rw [hω, ← hid]; exact pow_le_pow_left₀ (norm_nonneg _) hl 2
      have hm := integral_mono_ae ((hy_next_L2.sub hyS_L2).integrable_norm_pow (by norm_num))
        ((hU_L2.add ((hOy_L2.sub hgy_c_L2).const_smul η_y)).integrable_norm_pow (by norm_num)) hae
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hm
      rw [integral_sq_add_smul_eq hU_meas hU_L2 hgy_c_meas hgy_c_L2 hOy_L2 hOy_cond] at hm
      have hU_int : ∫ ω, ‖U ω‖ ^ 2 ∂P ≤ (1 - η_y * lam) * ∫ ω, ‖y_curr ω - yS ω‖ ^ 2 ∂P := by
        have h1 := integral_mono (hU_L2.integrable_norm_pow (by norm_num))
          (((hy_curr_L2.sub hyS_L2).integrable_norm_pow (by norm_num)).const_mul (1 - η_y * lam))
          fun ω ↦ by
            change ‖U ω‖ ^ 2 ≤ (1 - η_y * lam) * ‖y_curr ω - yS ω‖ ^ 2
            have hid : U ω = (y_curr ω - yS ω) +
                η_y • (gy (x_curr ω) (y_curr ω) - gy (x_curr ω) (yS ω)) := by dsimp only [U]; module
            rw [hid, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
              sq_abs]
            have hsp := (argmaxMap_stronglyConcave hYne hYcl hlam hconc hcont_f (x_curr ω)).1
            have ham := Optimization.mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn
              (hconc (x_curr ω)) hsp.1 (hy_curr_mem ω)
              (hdy (x_curr ω) (yS ω)) (hdy (x_curr ω) (y_curr ω))
            rw [real_inner_comm] at ham
            have hlip_y : ‖gy (x_curr ω) (y_curr ω) - gy (x_curr ω) (yS ω)‖ ^ 2 ≤
                L_f ^ 2 * ‖y_curr ω - yS ω‖ ^ 2 := by
              simpa only [mul_pow] using
                pow_le_pow_left₀ (norm_nonneg _) (hlip_gy_y (x_curr ω) (y_curr ω) (yS ω)) 2
            have hη2L : η_y ^ 2 * L_f ^ 2 ≤ η_y * lam := by
              have h0 := mul_le_mul_of_nonneg_right hηy_le (sq_nonneg L_f)
              rw [div_mul_cancel₀ lam (pow_ne_zero 2 hL_f_pos.ne')] at h0
              nlinarith [mul_le_mul_of_nonneg_left h0 hηy_pos.le]
            nlinarith [mul_le_mul_of_nonneg_left hlip_y (sq_nonneg η_y),
              mul_le_mul_of_nonneg_right hη2L (sq_nonneg ‖y_curr ω - yS ω‖)]
        simp only [Pi.sub_apply] at h1; rwa [integral_const_mul] at h1
      nlinarith [mul_le_mul_of_nonneg_left hOy_var (sq_nonneg η_y)]
    have ha_pos : 0 < η_y * lam / 2 := half_pos (mul_pos hηy_pos hlam)
    have hstep2 : ∫ ω, ‖y_next ω - ySn ω‖ ^ 2 ∂P ≤
        (1 + η_y * lam / 2) * ∫ ω, ‖y_next ω - yS ω‖ ^ 2 ∂P +
          (1 + (η_y * lam / 2)⁻¹) * ((L_f / lam) ^ 2 * ∫ ω, ‖x_curr ω - x_next ω‖ ^ 2 ∂P) := by
      have hy := integral_sq_add_young_le ha_pos (hy_next_L2.sub hyS_L2) (hyS_L2.sub hySn_L2)
      simp only [Pi.sub_apply, sub_add_sub_cancel] at hy
      have harg := integral_norm_sq_le_mul_sq (hyS_L2.sub hySn_L2) (hx_curr_L2.sub hx_next_L2)
        fun ω ↦ argmaxMap_stronglyConcave_lipschitz hYne hYcl hlam hconc hdy hlip_gy_x
          (x_curr ω) (x_next ω)
      simp only [Pi.sub_apply] at harg
      nlinarith [mul_le_mul_of_nonneg_left harg (by positivity : 0 ≤ 1 + (η_y * lam / 2)⁻¹)]
    have hcomb := dual_step_young_combine ha_pos (by linarith)
      (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _) hstep1 hstep2
    refine hcomb.trans_eq ?_; ring

/-- Dual-side PL constant `lam` is bounded above by the gradient Lipschitz constant `L_f` whenever
`f x` is not everywhere maximized. -/
theorem lam_le_Lf_of_dualPL_not_const {d d' : ℕ} {lam L_f : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    (hL_f : 0 ≤ L_f) (hconc : ∀ x, ConcaveOn ℝ Set.univ (f x))
    (hdy : ∀ x y, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip_y : ∀ x y₁ y₂, ‖gy x y₁ - gy x y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hpl : ∀ x, TauCeti.IsPolyakLojasiewicz lam (-sSup (Set.range (f x)))
      (fun y ↦ -f x y) (fun y ↦ -gy x y))
    (hnot : ¬ ∀ x y, IsMaxOn (f x) Set.univ y) : lam ≤ L_f := by
  push Not at hnot; obtain ⟨x₀, y₀, hnotmax⟩ := hnot
  let p₀ := yProj f x₀ y₀
  have hp₀ : IsMaxOn (f x₀) Set.univ p₀ := isMaxOn_yProj (hconc x₀) (hdy x₀) (hpl x₀) y₀
  have hne : y₀ ≠ p₀ := fun heq ↦ hnotmax (heq ▸ hp₀)
  have hsmooth : TauCeti.HasLipschitzGrad L_f (fun y ↦ -f x₀ y) (fun y ↦ -gy x₀ y) :=
    ⟨hL_f, fun y ↦ ((hdy x₀ y).neg).congr_fderiv (by rw [map_neg]),
      fun y₁ y₂ ↦ by rw [neg_sub_neg, norm_sub_rev]; exact hlip_y x₀ y₁ y₂⟩
  have hupp := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin
    (fun z _ ↦ neg_le_neg (hp₀ (mem_univ z))) y₀
  have hlow := half_mul_norm_sub_metricProj_sq_le_of_concave_isYPL (hconc x₀) (hdy x₀) (hpl x₀) y₀
  have hgr : IsGreatest (Set.range (f x₀)) (f x₀ p₀) :=
    ⟨mem_range_self p₀, fun _ ⟨z, hz⟩ ↦ hz ▸ hp₀ (mem_univ z)⟩
  rw [hgr.csSup_eq] at hlow
  have hpos : 0 < ‖y₀ - p₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  change (lam / 2) * ‖y₀ - p₀‖ ^ 2 ≤ f x₀ p₀ - f x₀ y₀ at hlow
  nlinarith

/-- Self-consistent expectation recursion for the projected dual distance
`∫ ‖y - yProj f x y‖ ^ 2 ∂P` on `Y = Set.univ` under concavity and dual-side `lam`-PL
(`0 < η_y ≤ lam / (2 * L_f ^ 2)`). -/
theorem integral_pdada_dual_pl_step_le {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {t : ℕ} {lam L_f η_y σ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    (hL_f : 0 ≤ L_f) (hηy_pos : 0 < η_y) (hηy_le : η_y ≤ lam / (2 * L_f ^ 2))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (f x))
    (hdy : ∀ x y, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip_gy_x : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ L_f * ‖x₁ - x₂‖)
    (hlip_gy_y : ∀ x y₁ y₂, ‖gy x y₁ - gy x y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hpl : ∀ x, TauCeti.IsPolyakLojasiewicz lam (-sSup (Set.range (f x)))
      (fun y ↦ -f x y) (fun y ↦ -gy x y))
    {x_curr x_next : Ω → EuclideanSpace ℝ (Fin d)}
    {y_curr y_next Oy_curr : Ω → EuclideanSpace ℝ (Fin d')}
    (hx_curr_meas : StronglyMeasurable[ℱ t] x_curr) (hy_curr_meas : StronglyMeasurable[ℱ t] y_curr)
    (hx_curr_L2 : MemLp x_curr 2 P) (hx_next_L2 : MemLp x_next 2 P)
    (hy_curr_L2 : MemLp y_curr 2 P) (hOy_L2 : MemLp Oy_curr 2 P)
    (hOy_cond : P[Oy_curr | ℱ t] =ᵐ[P] fun ω ↦ gy (x_curr ω) (y_curr ω))
    (hOy_var : ∫ ω, ‖Oy_curr ω - gy (x_curr ω) (y_curr ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hy_next : y_next =ᵐ[P] fun ω ↦ y_curr ω + η_y • Oy_curr ω) :
    ∫ ω, ‖y_next ω - yProj f (x_next ω) (y_next ω)‖ ^ 2 ∂P ≤
      (1 - η_y * lam / 4) * ∫ ω, ‖y_curr ω - yProj f (x_curr ω) (y_curr ω)‖ ^ 2 ∂P +
        2 * η_y ^ 2 * σ ^ 2 +
        (8 * (L_f / lam) ^ 2 / (η_y * lam)) * ∫ ω, ‖x_curr ω - x_next ω‖ ^ 2 ∂P := by
  have hlam : 0 < lam := (hpl 0).pos
  by_cases hall : ∀ x y, IsMaxOn (f x) Set.univ y
  · have hproj_id : ∀ x y, yProj f x y = y := fun x y ↦
      Optimization.metricProj_eq_self (Set.mem_ofPred.2 (hall x y))
    simp only [hproj_id, sub_self, norm_zero, zero_pow two_ne_zero, integral_zero, mul_zero,
      zero_add]
    have hx_nn : 0 ≤ ∫ ω, ‖x_curr ω - x_next ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    positivity
  · have hlam_le_Lf := lam_le_Lf_of_dualPL_not_const hL_f hconc hdy hlip_gy_y hpl hall
    have hL_f_pos : 0 < L_f := hlam.trans_le hlam_le_Lf
    have hη_lam_le : η_y * lam ≤ 1 / 2 := by
      have hm := mul_le_mul_of_nonneg_right hηy_le hlam.le
      have hdiv : lam / (2 * L_f ^ 2) * lam = (lam / L_f) ^ 2 / 2 := by ring
      nlinarith [(div_le_one hL_f_pos).mpr hlam_le_Lf, div_nonneg hlam.le hL_f_pos.le]
    let pC := fun ω ↦ yProj f (x_curr ω) (y_curr ω); let pN := fun ω ↦ yProj f (x_next ω) (y_next ω)
    have hy_next_L2 : MemLp y_next 2 P :=
      (hy_curr_L2.add (hOy_L2.const_smul η_y)).ae_eq hy_next.symm
    have hpC_meas := stronglyMeasurable_yProj hL_f hconc hdy hlip_gy_x hpl hx_curr_meas hy_curr_meas
    have hpC_L2 := memLp_yProj hL_f hconc hdy hlip_gy_x hpl hx_curr_L2 hy_curr_L2
    have hpN_L2 := memLp_yProj hL_f hconc hdy hlip_gy_x hpl hx_next_L2 hy_next_L2
    have hgy_c_meas : StronglyMeasurable[ℱ t] (fun ω ↦ gy (x_curr ω) (y_curr ω)) :=
      (continuous_uncurry_of_lipschitz hL_f hlip_gy_x hlip_gy_y).comp_stronglyMeasurable
        (hx_curr_meas.prodMk hy_curr_meas)
    have hgy_c_L2 := memLp_uncurry_of_lipschitz hL_f hlip_gy_x hlip_gy_y hx_curr_L2 hy_curr_L2
    let U := fun ω ↦ y_curr ω + η_y • gy (x_curr ω) (y_curr ω) - pC ω
    have hU_meas : StronglyMeasurable[ℱ t] U :=
      (hy_curr_meas.add (hgy_c_meas.const_smul η_y)).sub hpC_meas
    have hU_L2 : MemLp U 2 P := (hy_curr_L2.add (hgy_c_L2.const_smul η_y)).sub hpC_L2
    have hstep1 : ∫ ω, ‖y_next ω - pC ω‖ ^ 2 ∂P ≤
        (1 - 2 * (η_y * lam / 4)) * ∫ ω, ‖y_curr ω - pC ω‖ ^ 2 ∂P + η_y ^ 2 * σ ^ 2 := by
      have hae : (fun ω ↦ ‖y_next ω - pC ω‖ ^ 2) =ᵐ[P]
          fun ω ↦ ‖U ω + η_y • (Oy_curr ω - gy (x_curr ω) (y_curr ω))‖ ^ 2 := by
        filter_upwards [hy_next] with ω hω; congr 2; rw [hω]; dsimp only [U]; module
      rw [integral_congr_ae hae,
        integral_sq_add_smul_eq hU_meas hU_L2 hgy_c_meas hgy_c_L2 hOy_L2 hOy_cond]
      have hU_int : ∫ ω, ‖U ω‖ ^ 2 ∂P ≤ (1 - η_y * lam / 2) * ∫ ω, ‖y_curr ω - pC ω‖ ^ 2 ∂P := by
        have h1 := integral_mono (hU_L2.integrable_norm_pow (by norm_num))
          (((hy_curr_L2.sub hpC_L2).integrable_norm_pow (by norm_num)).const_mul
            (1 - η_y * lam / 2))
          fun ω ↦ by
            change ‖U ω‖ ^ 2 ≤ (1 - η_y * lam / 2) * ‖y_curr ω - pC ω‖ ^ 2
            have hid : U ω = (y_curr ω - pC ω) + η_y • gy (x_curr ω) (y_curr ω) := by
              dsimp only [U]; abel
            rw [hid, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
              sq_abs]
            have hpC_max :=
              isMaxOn_yProj (hconc (x_curr ω)) (hdy (x_curr ω)) (hpl (x_curr ω)) (y_curr ω)
            have hgy0 : gy (x_curr ω) (pC ω) = 0 :=
              (Optimization.isMaxOn_univ_iff_grad_eq_zero_of_concaveOn
                (hconc (x_curr ω)) (hdy (x_curr ω) (pC ω))).1 hpC_max
            have hlip_y : ‖gy (x_curr ω) (y_curr ω)‖ ^ 2 ≤ L_f ^ 2 * ‖y_curr ω - pC ω‖ ^ 2 := by
              have h0 := hlip_gy_y (x_curr ω) (y_curr ω) (pC ω); rw [hgy0, sub_zero] at h0
              simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h0 2
            have hconc_ineq : ⟪y_curr ω - pC ω, gy (x_curr ω) (y_curr ω)⟫ ≤
                f (x_curr ω) (y_curr ω) - f (x_curr ω) (pC ω) := by
              have hsup := (hconc (x_curr ω)).neg.add_inner_le_of_hasFDerivAt
                (g := fun z ↦ -gy (x_curr ω) z)
                (((hdy (x_curr ω) (y_curr ω)).neg).congr_fderiv (by rw [map_neg])) (pC ω)
              simp only [Pi.neg_apply, inner_neg_left] at hsup
              rw [real_inner_comm, show pC ω - y_curr ω = -(y_curr ω - pC ω) by abel,
                inner_neg_left, neg_neg] at hsup
              linarith
            have hqg := half_mul_norm_sub_metricProj_sq_le_of_concave_isYPL
              (hconc (x_curr ω)) (hdy (x_curr ω)) (hpl (x_curr ω)) (y_curr ω)
            have hgr : IsGreatest (Set.range (f (x_curr ω))) (f (x_curr ω) (pC ω)) :=
              ⟨mem_range_self (pC ω), fun _ ⟨z, hz⟩ ↦ hz ▸ hpC_max (mem_univ z)⟩
            rw [hgr.csSup_eq] at hqg
            have hη2L : η_y ^ 2 * L_f ^ 2 ≤ η_y * lam / 2 := by
              have h0 := mul_le_mul_of_nonneg_right hηy_le (sq_nonneg L_f)
              rw [show lam / (2 * L_f ^ 2) * L_f ^ 2 = lam / 2 by field_simp [hL_f_pos.ne']] at h0
              nlinarith [mul_le_mul_of_nonneg_left h0 hηy_pos.le]
            change (lam / 2) * ‖y_curr ω - pC ω‖ ^ 2 ≤ f (x_curr ω) (pC ω) - f (x_curr ω) (y_curr ω)
              at hqg
            have hterm1 : 2 * (η_y * ⟪y_curr ω - pC ω, gy (x_curr ω) (y_curr ω)⟫) ≤
                -(η_y * lam) * ‖y_curr ω - pC ω‖ ^ 2 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left hlip_y (sq_nonneg η_y),
              mul_le_mul_of_nonneg_right hη2L (sq_nonneg ‖y_curr ω - pC ω‖)]
        simp only [Pi.sub_apply] at h1; rwa [integral_const_mul] at h1
      nlinarith [mul_le_mul_of_nonneg_left hOy_var (sq_nonneg η_y)]
    have ha_pos : 0 < η_y * lam / 4 := div_pos (mul_pos hηy_pos hlam) (by norm_num)
    have hstep2 : ∫ ω, ‖y_next ω - pN ω‖ ^ 2 ∂P ≤
        (1 + η_y * lam / 4) * ∫ ω, ‖y_next ω - pC ω‖ ^ 2 ∂P +
          (1 + (η_y * lam / 4)⁻¹) * ((L_f / lam) ^ 2 * ∫ ω, ‖x_curr ω - x_next ω‖ ^ 2 ∂P) := by
      have ht1 : Integrable (fun ω ↦ (1 + η_y * lam / 4) * ‖y_next ω - pC ω‖ ^ 2) P :=
        ((hy_next_L2.sub hpC_L2).integrable_norm_pow (by norm_num)).const_mul _
      have ht2 : Integrable (fun ω ↦ (1 + (η_y * lam / 4)⁻¹) *
          ((L_f / lam) ^ 2 * ‖x_curr ω - x_next ω‖ ^ 2)) P :=
        (((hx_curr_L2.sub hx_next_L2).integrable_norm_pow (by norm_num)).const_mul _).const_mul _
      have hm := integral_mono ((hy_next_L2.sub hpN_L2).integrable_norm_pow (by norm_num))
        (ht1.add ht2) fun ω ↦ by
          change ‖y_next ω - pN ω‖ ^ 2 ≤ (1 + η_y * lam / 4) * ‖y_next ω - pC ω‖ ^ 2 +
            (1 + (η_y * lam / 4)⁻¹) * ((L_f / lam) ^ 2 * ‖x_curr ω - x_next ω‖ ^ 2)
          obtain ⟨hq_max, hq_dist⟩ := norm_sub_metricProj_isMaxOn_le hdy hlip_gy_x hconc hpl
            (x₂ := x_next ω)
            (isMaxOn_yProj (hconc (x_curr ω)) (hdy (x_curr ω)) (hpl (x_curr ω)) (y_curr ω))
          set q := Optimization.metricProj {z | IsMaxOn (f (x_next ω)) Set.univ z} (pC ω)
          have hcl := pow_le_pow_left₀ (norm_nonneg _)
            (norm_sub_yProj_le_of_isMaxOn (hconc (x_next ω)) (hdy (x_next ω)) (hpl (x_next ω))
              (y_next ω) hq_max) 2
          have hy := norm_add_sq_young ha_pos (y_next ω - pC ω) (pC ω - q)
          rw [sub_add_sub_cancel] at hy
          have hq_sq : ‖pC ω - q‖ ^ 2 ≤ (L_f / lam) ^ 2 * ‖x_curr ω - x_next ω‖ ^ 2 := by
            simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hq_dist 2
          nlinarith [mul_le_mul_of_nonneg_left hq_sq (by positivity : 0 ≤ 1 + (η_y * lam / 4)⁻¹)]
      simp only [Pi.add_apply, Pi.sub_apply] at hm
      rwa [integral_add ht1 ht2, integral_const_mul, integral_const_mul, integral_const_mul] at hm
    have hcomb := dual_step_young_combine ha_pos (by linarith)
      (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _) hstep1 hstep2
    refine hcomb.trans_eq ?_; ring

/-- Existential one-step dual tracking recursion under concavity and dual-side `lam`-PL. -/
theorem exists_maximizer_dual_pl_step_le {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {t : ℕ} {lam L_f η_y σ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    (hlam_le : lam ≤ L_f) (hηy_pos : 0 < η_y) (hηy_le : η_y ≤ lam / (2 * L_f ^ 2))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (f x))
    (hdy : ∀ x y, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip_gy_x : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ L_f * ‖x₁ - x₂‖)
    (hlip_gy_y : ∀ x y₁ y₂, ‖gy x y₁ - gy x y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hpl : ∀ x, TauCeti.IsPolyakLojasiewicz lam (-sSup (Set.range (f x)))
      (fun y ↦ -f x y) (fun y ↦ -gy x y))
    {x_curr x_next : Ω → EuclideanSpace ℝ (Fin d)}
    {y_curr y_next Oy_curr yStar_curr : Ω → EuclideanSpace ℝ (Fin d')}
    (hx_curr_meas : StronglyMeasurable[ℱ t] x_curr) (hy_curr_meas : StronglyMeasurable[ℱ t] y_curr)
    (hx_next_meas : StronglyMeasurable[ℱ (t + 1)] x_next)
    (hy_next_meas : StronglyMeasurable[ℱ (t + 1)] y_next)
    (hx_curr_L2 : MemLp x_curr 2 P) (hx_next_L2 : MemLp x_next 2 P) (hy_curr_L2 : MemLp y_curr 2 P)
    (hOy_L2 : MemLp Oy_curr 2 P) (hyStar_curr_L2 : MemLp yStar_curr 2 P)
    (hyStar_curr_max : ∀ ω, IsMaxOn (f (x_curr ω)) Set.univ (yStar_curr ω))
    (hOy_cond : P[Oy_curr | ℱ t] =ᵐ[P] fun ω ↦ gy (x_curr ω) (y_curr ω))
    (hOy_var : ∫ ω, ‖Oy_curr ω - gy (x_curr ω) (y_curr ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hy_next : y_next =ᵐ[P] fun ω ↦ y_curr ω + η_y • Oy_curr ω) :
    ∃ yStar_next : Ω → EuclideanSpace ℝ (Fin d'),
      StronglyMeasurable[ℱ (t + 1)] yStar_next ∧ MemLp yStar_next 2 P ∧
      (∀ ω, IsMaxOn (f (x_next ω)) Set.univ (yStar_next ω)) ∧
      ∫ ω, ‖y_next ω - yStar_next ω‖ ^ 2 ∂P ≤
        (1 - η_y * lam / 4) * ∫ ω, ‖y_curr ω - yStar_curr ω‖ ^ 2 ∂P + 2 * η_y ^ 2 * σ ^ 2 +
          (8 * (L_f / lam) ^ 2 / (η_y * lam)) * ∫ ω, ‖x_curr ω - x_next ω‖ ^ 2 ∂P := by
  have hlam : 0 < lam := (hpl 0).pos; have hL_f_pos : 0 < L_f := hlam.trans_le hlam_le
  have hy_next_L2 : MemLp y_next 2 P := (hy_curr_L2.add (hOy_L2.const_smul η_y)).ae_eq hy_next.symm
  refine ⟨fun ω ↦ yProj f (x_next ω) (y_next ω),
    stronglyMeasurable_yProj hL_f_pos.le hconc hdy hlip_gy_x hpl hx_next_meas hy_next_meas,
    memLp_yProj hL_f_pos.le hconc hdy hlip_gy_x hpl hx_next_L2 hy_next_L2,
    fun ω ↦ isMaxOn_yProj (hconc (x_next ω)) (hdy (x_next ω)) (hpl (x_next ω)) (y_next ω), ?_⟩
  have hstep := integral_pdada_dual_pl_step_le hL_f_pos.le hηy_pos hηy_le hconc hdy hlip_gy_x
    hlip_gy_y hpl hx_curr_meas hy_curr_meas hx_curr_L2 hx_next_L2 hy_curr_L2 hOy_L2 hOy_cond
    hOy_var hy_next
  have hcoef_nn : 0 ≤ 1 - η_y * lam / 4 := by
    have hm := mul_le_mul_of_nonneg_right hηy_le hlam.le
    have hdiv : lam / (2 * L_f ^ 2) * lam = (lam / L_f) ^ 2 / 2 := by ring
    nlinarith [(div_le_one hL_f_pos).mpr hlam_le, div_nonneg hlam.le hL_f_pos.le]
  have hpC_L2 := memLp_yProj hL_f_pos.le hconc hdy hlip_gy_x hpl hx_curr_L2 hy_curr_L2
  have hm := integral_mono ((hy_curr_L2.sub hpC_L2).integrable_norm_pow (by norm_num))
    ((hy_curr_L2.sub hyStar_curr_L2).integrable_norm_pow (by norm_num)) fun ω ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_yProj_le_of_isMaxOn (hconc (x_curr ω))
        (hdy (x_curr ω)) (hpl (x_curr ω)) (y_curr ω) (hyStar_curr_max ω)) 2
  simp only [Pi.sub_apply] at hm
  nlinarith [mul_le_mul_of_nonneg_left hm hcoef_nn]

end OneStepRecursions

end Papers.arxiv_2104_14840

end
