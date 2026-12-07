module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_14840.BilevelHypergrad
public import Papers.arxiv_2104_14840.MinMaxSteps

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Momentum Method for Non-Convex Bilevel Optimization (SMB)

Formalizes Algorithm 4 (`alg:smb`), Assumption 5 (`ass:5`), Lemma 13 (`lem:sbo_y_recursion`),
Lemma 15 (`lem:sbo_var_1`), Theorem 5 (`thm:5`), and the `Õ(1 / ε ^ 4)` oracle complexity remark
from Appendix H of Guo–Xu–Yin–Jin–Yang (`arXiv:2104.14840v7`, `lines 1575–2013`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2104_14840

local notation "Eu[" n "]" => EuclideanSpace ℝ (Fin n)

/-! ### Algorithm 4 (SMB), Variance Constant `smbC1`, and Filtered Bilevel Oracle -/

section AlgorithmFour

/-- Stochastic bilevel hypergradient estimator `O_fx - O_gxy (neumannInvEst ... O_fy)`. -/
def smbHypergradEst {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (C_gyy : ℝ) (k p : ℕ) (O_fx : E) (O_fy : H)
    (O_gxy : H →L[ℝ] E) (O_gyy : ℕ → H →L[ℝ] H) : E :=
  O_fx - O_gxy (neumannInvEst C_gyy k p O_gyy O_fy)
/-- Defining formula for `Papers.«arxiv-2104.14840».smbHypergradEst`. -/
theorem smbHypergradEst_def {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (C_gyy : ℝ) (k p : ℕ) (O_fx : E) (O_fy : H)
    (O_gxy : H →L[ℝ] E) (O_gyy : ℕ → H →L[ℝ] H) :
    smbHypergradEst C_gyy k p O_fx O_fy O_gxy O_gyy =
      O_fx - O_gxy (neumannInvEst C_gyy k p O_gyy O_fy) := rfl

variable {d d' : ℕ} (Y : Set Eu[d']) (x₀ z₀ : Eu[d]) (y₀ : Eu[d']) (β η_x η_y C_gyy : ℝ)
  (k p : ℕ → ℕ) (O_fx : ℕ → Eu[d]) (O_fy O_gy : ℕ → Eu[d'])
  (O_gxy : ℕ → (Eu[d'] →L[ℝ] Eu[d])) (O_gyy : ℕ → ℕ → (Eu[d'] →L[ℝ] Eu[d']))

/-- Algorithm 4 (SMB) returning `(x t, z t, y t)`: `z (t + 1) = β • z t + (1 - β) • G t`,
`x (t + 1) = x t - η_x • z (t + 1)`, `y (t + 1) = metricProj Y (y t - η_y • O_gy t)`. -/
def smbSeq : ℕ → Eu[d] × Eu[d] × Eu[d']
  | 0 => (x₀, z₀, y₀)
  | t + 1 =>
    let st := smbSeq t
    let zN := β • st.2.1 +
      (1 - β) • smbHypergradEst C_gyy (k t) (p t) (O_fx t) (O_fy t) (O_gxy t) (O_gyy t)
    (st.1 - η_x • zN, zN, Optimization.metricProj Y (st.2.2 - η_y • O_gy t))
/-- Defining recurrence for `Papers.«arxiv-2104.14840».smbSeq`. -/
theorem smbSeq_def (t : ℕ) :
    smbSeq Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t =
      Nat.casesOn t (x₀, z₀, y₀) fun n ↦
        let st := smbSeq Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy n
        let zN := β • st.2.1 +
          (1 - β) • smbHypergradEst C_gyy (k n) (p n) (O_fx n) (O_fy n) (O_gxy n) (O_gyy n)
        (st.1 - η_x • zN, zN, Optimization.metricProj Y (st.2.2 - η_y • O_gy n)) := by
  cases t <;> rfl
/-- Initial state `(x₀, z₀, y₀)` of `smbSeq`. -/
@[simp, grind =] theorem smbSeq_zero :
    smbSeq Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy 0 = (x₀, z₀, y₀) := rfl
/-- Full one-step transition of `smbSeq`. -/
theorem smbSeq_succ (t : ℕ) :
    smbSeq Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy (t + 1) =
      let st := smbSeq Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t
      let zN := β • st.2.1 +
        (1 - β) • smbHypergradEst C_gyy (k t) (p t) (O_fx t) (O_fy t) (O_gxy t) (O_gyy t)
      (st.1 - η_x • zN, zN, Optimization.metricProj Y (st.2.2 - η_y • O_gy t)) := rfl
/-- Outer primal iterate `x t` of `smbSeq`. -/
def smbX (t : ℕ) : Eu[d] :=
  (smbSeq Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t).1
/-- Defining equation for `Papers.«arxiv-2104.14840».smbX`. -/
theorem smbX_def (t : ℕ) : smbX Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t =
    (smbSeq Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t).1 := rfl
/-- Initial outer iterate `smbX ... 0 = x₀`. -/
@[simp, grind =] theorem smbX_zero :
    smbX Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy 0 = x₀ := rfl
/-- Hypergradient momentum iterate `z t` of `smbSeq`. -/
def smbZ (t : ℕ) : Eu[d] :=
  (smbSeq Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t).2.1
/-- Defining equation for `Papers.«arxiv-2104.14840».smbZ`. -/
theorem smbZ_def (t : ℕ) : smbZ Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t =
    (smbSeq Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t).2.1 := rfl
/-- Initial momentum iterate `smbZ ... 0 = z₀`. -/
@[simp, grind =] theorem smbZ_zero :
    smbZ Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy 0 = z₀ := rfl
/-- Lower-level iterate `y t` of `smbSeq`. -/
def smbY (t : ℕ) : Eu[d'] :=
  (smbSeq Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t).2.2
/-- Defining equation for `Papers.«arxiv-2104.14840».smbY`. -/
theorem smbY_def (t : ℕ) : smbY Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t =
    (smbSeq Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t).2.2 := rfl
/-- Initial lower-level iterate `smbY ... 0 = y₀`. -/
@[simp, grind =] theorem smbY_zero :
    smbY Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy 0 = y₀ := rfl
/-- One-step hypergradient momentum update `smbZ ... (t + 1)`. -/
@[simp, grind =] theorem smbZ_succ (t : ℕ) :
    smbZ Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy (t + 1) =
      β • smbZ Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t +
        (1 - β) • smbHypergradEst C_gyy (k t) (p t) (O_fx t) (O_fy t) (O_gxy t) (O_gyy t) := rfl
/-- One-step outer primal update `smbX ... (t + 1)`. -/
theorem smbX_succ (t : ℕ) :
    smbX Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy (t + 1) =
      smbX Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t -
        η_x • smbZ Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy (t + 1) := rfl
/-- One-step projected lower-level update `smbY ... (t + 1)`. -/
@[simp, grind =] theorem smbY_succ (t : ℕ) :
    smbY Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy (t + 1) =
      Optimization.metricProj Y
        (smbY Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t - η_y • O_gy t) := rfl
/-- Lower-level feasibility `smbY ... t ∈ Y` on nonempty closed convex `Y` when `y₀ ∈ Y`. -/
theorem smbY_mem (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hYconv : Convex ℝ Y) (hy₀ : y₀ ∈ Y)
    (t : ℕ) : smbY Y x₀ z₀ y₀ β η_x η_y C_gyy k p O_fx O_fy O_gy O_gxy O_gyy t ∈ Y := by
  cases t with | zero => exact hy₀ | succ n => exact Optimization.metricProj_mem hYne hYcl hYconv _

end AlgorithmFour

section AdaptedAndOracle

private lemma memLp_comp_lipschitz {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsFiniteMeasure P] {L : ℝ} {g : E → E} (hL : 0 ≤ L)
    (hlip : ∀ a b, ‖g a - g b‖ ≤ L * ‖a - b‖) {z : Ω → E} (hz : MemLp z 2 P) :
    MemLp (fun ω ↦ g (z ω)) 2 P :=
  ((memLp_const ‖g 0‖).add (hz.norm.const_mul L)).mono'
    ((LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun a b ↦ by
      simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using hlip a b).continuous
      |>.comp_aestronglyMeasurable hz.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by
      have h0 := hlip (z ω) 0; rw [sub_zero] at h0
      change ‖g (z ω)‖ ≤ ‖g 0‖ + L * ‖z ω‖; linarith [norm_le_insert' (g (z ω)) (g 0)])

private lemma stronglyMeasurable_smbHypergradEst {Ω E H : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (C_gyy : ℝ) (k : ℕ) {p : Ω → ℕ} (hp : Measurable[m₀] p) {O_fx : Ω → E} {O_fy : Ω → H}
    {O_gxy : Ω → (H →L[ℝ] E)} {O_gyy : ℕ → Ω → (H →L[ℝ] H)}
    (hfx : StronglyMeasurable[m₀] O_fx) (hfy : StronglyMeasurable[m₀] O_fy)
    (hgxy : StronglyMeasurable[m₀] O_gxy) (hgyy : ∀ i, StronglyMeasurable[m₀] (O_gyy i)) :
    StronglyMeasurable[m₀] (fun ω ↦ smbHypergradEst C_gyy k (p ω)
      (O_fx ω) (O_fy ω) (O_gxy ω) (fun i ↦ O_gyy i ω)) := by
  have hm : ∀ q, StronglyMeasurable[m₀] (fun ω ↦ neumannInvEst C_gyy k q fun i ↦ O_gyy i ω) :=
    fun q ↦ (continuous_const_smul ((k : ℝ) / C_gyy)).comp_stronglyMeasurable <| by
      induction q with
      | zero => exact stronglyMeasurable_const
      | succ r ih => exact (show Continuous fun z : (H →L[ℝ] H) × (H →L[ℝ] H) ↦ z.1.comp z.2 by
          simpa only [← ContinuousLinearMap.mul_def] using continuous_mul (M := H →L[ℝ] H)
          ).comp_stronglyMeasurable (ih.prodMk (stronglyMeasurable_const.sub
            ((hgyy r).const_smul C_gyy⁻¹)))
  have hnest : StronglyMeasurable[m₀] (fun ω ↦ neumannInvEst C_gyy k (p ω) fun i ↦ O_gyy i ω) :=
    stronglyMeasurable_of_tendsto atTop (fun N ↦ Finset.stronglyMeasurable_sum (range N)
      fun n _ ↦ (hm n).indicator (hp (measurableSet_singleton n))) (tendsto_pi_nhds.mpr fun ω ↦
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨p ω + 1, fun N hN ↦ by
          dsimp only; rw [Finset.sum_apply, Finset.sum_eq_single (p ω)
            (fun n _ hne ↦ Set.indicator_of_notMem (by simp [Ne.symm hne]) _)
            (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
            Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton _))]⟩))
  exact hfx.sub ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := H) (F := E)).continuous
    |>.comp_stronglyMeasurable (hgxy.prodMk ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := H)
      (F := H)).continuous.comp_stronglyMeasurable (hnest.prodMk hfy))))

/-- Adaptedness (`ℱ t`-strong measurability) and `L²(P)` membership for trajectories
satisfying `hseq : ∀ t ω, (x t ω, z t ω, y t ω) = smbSeq ... t`. -/
theorem smbSeq_meas_and_memLp {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m} {Y : Set Eu[d']}
    {x₀ z₀ : Ω → Eu[d]} {y₀ : Ω → Eu[d']} {β η_x η_y C_gyy : ℝ} {k : ℕ → ℕ} {p : ℕ → Ω → ℕ}
    {O_fx x z : ℕ → Ω → Eu[d]} {O_fy O_gy y : ℕ → Ω → Eu[d']}
    {O_gxy : ℕ → Ω → (Eu[d'] →L[ℝ] Eu[d])} {O_gyy : ℕ → ℕ → Ω → (Eu[d'] →L[ℝ] Eu[d'])}
    (hx₀_m : StronglyMeasurable[ℱ 0] x₀) (hz₀_m : StronglyMeasurable[ℱ 0] z₀)
    (hy₀_m : StronglyMeasurable[ℱ 0] y₀) (hp_m : ∀ t, Measurable[ℱ (t + 1)] (p t))
    (hfx_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_fx t))
    (hfy_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_fy t))
    (hgy_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_gy t))
    (hgxy_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_gxy t))
    (hgyy_m : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (O_gyy t i))
    (hx₀_L2 : MemLp x₀ 2 P) (hz₀_L2 : MemLp z₀ 2 P) (hy₀_L2 : MemLp y₀ 2 P)
    (hEst_L2 : ∀ t, MemLp (fun ω ↦ smbHypergradEst C_gyy (k t) (p t ω)
      (O_fx t ω) (O_fy t ω) (O_gxy t ω) (fun i ↦ O_gyy t i ω)) 2 P)
    (hgy_L2 : ∀ t, MemLp (O_gy t) 2 P)
    (hseq : ∀ t ω, (x t ω, z t ω, y t ω) = smbSeq Y (x₀ ω) (z₀ ω) (y₀ ω) β η_x η_y C_gyy k
      (fun n ↦ p n ω) (fun n ↦ O_fx n ω) (fun n ↦ O_fy n ω) (fun n ↦ O_gy n ω)
      (fun n ↦ O_gxy n ω) (fun n i ↦ O_gyy n i ω) t) :
    (∀ t, StronglyMeasurable[ℱ t] (x t) ∧ StronglyMeasurable[ℱ t] (z t) ∧
        StronglyMeasurable[ℱ t] (y t)) ∧
      (∀ t, MemLp (x t) 2 P ∧ MemLp (z t) 2 P ∧ MemLp (y t) 2 P) := by
  have hst : ∀ t, x (t + 1) = (fun ω ↦ x t ω - η_x • z (t + 1) ω) ∧
      z (t + 1) = (fun ω ↦ β • z t ω + (1 - β) • smbHypergradEst C_gyy (k t) (p t ω) (O_fx t ω)
        (O_fy t ω) (O_gxy t ω) (fun i ↦ O_gyy t i ω)) ∧
      y (t + 1) = fun ω ↦ Optimization.metricProj Y (y t ω - η_y • O_gy t ω) := fun t ↦ by
    have h : ∀ ω, _ := fun ω ↦ by
      have h' := hseq (t + 1) ω; rw [smbSeq_succ, ← hseq t ω] at h'
      simp only [Prod.mk.injEq] at h'; exact h'
    exact ⟨funext fun ω ↦ by rw [(h ω).1, (h ω).2.1], funext fun ω ↦ (h ω).2.1,
      funext fun ω ↦ (h ω).2.2⟩
  have h0 : x 0 = x₀ ∧ z 0 = z₀ ∧ y 0 = y₀ := ⟨funext fun ω ↦ congrArg Prod.fst (hseq 0 ω),
    funext fun ω ↦ congrArg (fun q ↦ q.2.1) (hseq 0 ω),
    funext fun ω ↦ congrArg (fun q ↦ q.2.2) (hseq 0 ω)⟩
  constructor
  · intro t; induction t with
    | zero => rw [h0.1, h0.2.1, h0.2.2]; exact ⟨hx₀_m, hz₀_m, hy₀_m⟩
    | succ t ih =>
      obtain ⟨hx1, hz1, hy1⟩ := hst t
      have hzn : StronglyMeasurable[ℱ (t + 1)] (z (t + 1)) := hz1 ▸
        ((ih.2.1.mono (ℱ.mono (Nat.le_succ t))).const_smul β).add
          ((stronglyMeasurable_smbHypergradEst C_gyy (k t) (hp_m t) (hfx_m t) (hfy_m t)
            (hgxy_m t) (hgyy_m t)).const_smul (1 - β))
      exact ⟨hx1 ▸ (ih.1.mono (ℱ.mono (Nat.le_succ t))).sub (hzn.const_smul η_x), hzn,
        hy1 ▸ (Optimization.continuous_metricProj Y).comp_stronglyMeasurable
          ((ih.2.2.mono (ℱ.mono (Nat.le_succ t))).sub ((hgy_m t).const_smul η_y))⟩
  · intro t; induction t with
    | zero => rw [h0.1, h0.2.1, h0.2.2]; exact ⟨hx₀_L2, hz₀_L2, hy₀_L2⟩
    | succ t ih =>
      obtain ⟨hx1, hz1, hy1⟩ := hst t
      have hzn : MemLp (z (t + 1)) 2 P :=
        hz1 ▸ (ih.2.1.const_smul β).add ((hEst_L2 t).const_smul (1 - β))
      exact ⟨hx1 ▸ ih.1.sub (hzn.const_smul η_x), hzn,
        hy1 ▸ memLp_comp_lipschitz zero_le_one (fun a b ↦ by
          simpa only [dist_eq_norm, NNReal.coe_one] using
            (Optimization.lipschitzWith_one_metricProj Y).dist_le_mul a b)
          (ih.2.2.sub ((hgy_L2 t).const_smul η_y))⟩

/-- Variance constant `C₁` for the stochastic bilevel hypergradient estimator in Lemma 15. -/
def smbC1 (σ C_fy C_gxy C_gyy : ℝ) (k : ℕ) : ℝ :=
  2 * σ ^ 2 + 6 * σ ^ 2 * ((k : ℝ) ^ 2 / C_gyy ^ 2) * (C_fy ^ 2 + σ ^ 2) +
    24 * C_gxy ^ 2 * ((k : ℝ) ^ 2 / C_gyy ^ 2) * (C_fy ^ 2 + σ ^ 2) +
    6 * C_gxy ^ 2 * ((k : ℝ) ^ 2 / C_gyy ^ 2) * σ ^ 2
/-- Defining formula for `Papers.«arxiv-2104.14840».smbC1`. -/
@[simp, grind =] theorem smbC1_def (σ C_fy C_gxy C_gyy : ℝ) (k : ℕ) :
    smbC1 σ C_fy C_gxy C_gyy k =
      2 * σ ^ 2 + 6 * σ ^ 2 * ((k : ℝ) ^ 2 / C_gyy ^ 2) * (C_fy ^ 2 + σ ^ 2) +
        24 * C_gxy ^ 2 * ((k : ℝ) ^ 2 / C_gyy ^ 2) * (C_fy ^ 2 + σ ^ 2) +
        6 * C_gxy ^ 2 * ((k : ℝ) ^ 2 / C_gyy ^ 2) * σ ^ 2 := rfl
/-- Nonnegativity of `smbC1`. -/
theorem smbC1_nonneg (σ C_fy C_gxy C_gyy : ℝ) (k : ℕ) : 0 ≤ smbC1 σ C_fy C_gxy C_gyy k := by
  rw [smbC1_def]; positivity

/-- Operator-norm bound `‖neumannPartialSum C_gyy k A‖ ≤ k / C_gyy` under
`IsLoewnerBounds A lam C_gyy` with `0 ≤ lam` and `0 < C_gyy`. -/
theorem opNorm_neumannPartialSum_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →L[ℝ] H} {lam C_gyy : ℝ}
    (hA : IsLoewnerBounds A lam C_gyy) (hlam : 0 ≤ lam) (hC : 0 < C_gyy) (k : ℕ) :
    ‖neumannPartialSum C_gyy k A‖ ≤ (k : ℝ) / C_gyy := by
  have hT := opNorm_id_sub_smul_le_one_of_isLoewnerBounds ⟨hA.isSelfAdjoint, fun v ↦
    ⟨by simpa only [zero_mul] using (mul_nonneg hlam (sq_nonneg ‖v‖)).trans (hA.lower_le v),
     hA.le_upper v⟩⟩ hC
  have hpow : ∀ j : ℕ, ‖((1 : H →L[ℝ] H) - C_gyy⁻¹ • A) ^ j‖ ≤ 1 := by
    intro j; induction j with
    | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ q ih =>
      rw [pow_succ, ContinuousLinearMap.mul_def]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul ih hT (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [neumannPartialSum_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun j _ ↦ hpow j).trans_eq (by simp)) (inv_nonneg.mpr hC.le)

end AdaptedAndOracle

section FilteredBilevelOracle

variable {Ω E H : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : Measure Ω) (ℱ : Filtration ℕ m) (gx_f : E → H → E) (gy_f gy : E → H → H)
  (Gxy : E → H → (H →L[ℝ] E)) (Gyy : E → H → (H →L[ℝ] H)) (C_gyy : ℝ) (k : ℕ → ℕ)
  (p : ℕ → Ω → ℕ) (x O_fx : ℕ → Ω → E) (y O_fy O_gy : ℕ → Ω → H)
  (O_gxy : ℕ → Ω → (H →L[ℝ] E)) (O_gyy : ℕ → ℕ → Ω → (H →L[ℝ] H)) (σ : ℝ)

/-- Filtered stochastic bilevel oracle predicate (Assumption 5 & Algorithm 4): unbiased gradient
and Jacobian oracles with conditional variances `≤ σ ^ 2`, Loewner-bounded Hessian samples
`0 ⪯ O_gyy t i ω ⪯ C_gyy I`, and conditional independence of `(O_fx, O_fy, O_gxy, h_est)`. -/
def IsFilteredBilevelOracle : Prop :=
  0 ≤ σ ∧ 0 < C_gyy ∧ ∀ t : ℕ,
    let h_est := fun ω ↦ neumannInvEst C_gyy (k t) (p t ω) (fun i ↦ O_gyy t i ω)
    let g_est := fun ω ↦
      smbHypergradEst C_gyy (k t) (p t ω) (O_fx t ω) (O_fy t ω) (O_gxy t ω) (fun i ↦ O_gyy t i ω)
    let h_bar := fun ω ↦ neumannPartialSum C_gyy (k t) (Gyy (x t ω) (y t ω))
    MemLp (O_fx t) 2 P ∧ MemLp (O_fy t) 2 P ∧ MemLp (O_gy t) 2 P ∧ MemLp (O_gxy t) 2 P ∧
      MemLp g_est 2 P ∧
      Integrable (fun ω ↦ ‖O_gxy t ω - Gxy (x t ω) (y t ω)‖ ^ 2 * ‖O_fy t ω‖ ^ 2) P ∧
      (P[O_fx t | ℱ t] =ᵐ[P] fun ω ↦ gx_f (x t ω) (y t ω)) ∧
      (P[O_fy t | ℱ t] =ᵐ[P] fun ω ↦ gy_f (x t ω) (y t ω)) ∧
      (P[O_gy t | ℱ t] =ᵐ[P] fun ω ↦ gy (x t ω) (y t ω)) ∧
      (P[O_gxy t | ℱ t] =ᵐ[P] fun ω ↦ Gxy (x t ω) (y t ω)) ∧ (P[h_est | ℱ t] =ᵐ[P] h_bar) ∧
      (P[fun ω ↦ ‖O_fx t ω - gx_f (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
      (P[fun ω ↦ ‖O_fy t ω - gy_f (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
      (P[fun ω ↦ ‖O_gy t ω - gy (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
      (P[fun ω ↦ ‖O_gxy t ω - Gxy (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
      (∀ᵐ ω ∂P, ∀ i < p t ω, IsLoewnerBounds (O_gyy t i ω) 0 C_gyy) ∧
      (P[fun ω ↦ (O_gxy t ω) (h_est ω (O_fy t ω)) | ℱ t] =ᵐ[P]
        fun ω ↦ Gxy (x t ω) (y t ω) (h_bar ω (gy_f (x t ω) (y t ω)))) ∧
      (P[fun ω ↦ ‖O_gxy t ω - Gxy (x t ω) (y t ω)‖ ^ 2 * ‖O_fy t ω‖ ^ 2 | ℱ t] =ᵐ[P] fun ω ↦
        P[fun ω' ↦ ‖O_gxy t ω' - Gxy (x t ω') (y t ω')‖ ^ 2 | ℱ t] ω *
          P[fun ω' ↦ ‖O_fy t ω'‖ ^ 2 | ℱ t] ω)
/-- Defining condition for `Papers.«arxiv-2104.14840».IsFilteredBilevelOracle`. -/
theorem isFilteredBilevelOracle_def :
    IsFilteredBilevelOracle P ℱ gx_f gy_f gy Gxy Gyy C_gyy k p x O_fx y O_fy O_gy O_gxy O_gyy σ =
      (0 ≤ σ ∧ 0 < C_gyy ∧ ∀ t : ℕ,
        let h_est := fun ω ↦ neumannInvEst C_gyy (k t) (p t ω) (fun i ↦ O_gyy t i ω)
        let g_est := fun ω ↦ smbHypergradEst C_gyy (k t) (p t ω) (O_fx t ω) (O_fy t ω)
          (O_gxy t ω) (fun i ↦ O_gyy t i ω)
        let h_bar := fun ω ↦ neumannPartialSum C_gyy (k t) (Gyy (x t ω) (y t ω))
        MemLp (O_fx t) 2 P ∧ MemLp (O_fy t) 2 P ∧ MemLp (O_gy t) 2 P ∧ MemLp (O_gxy t) 2 P ∧
          MemLp g_est 2 P ∧
          Integrable (fun ω ↦ ‖O_gxy t ω - Gxy (x t ω) (y t ω)‖ ^ 2 * ‖O_fy t ω‖ ^ 2) P ∧
          (P[O_fx t | ℱ t] =ᵐ[P] fun ω ↦ gx_f (x t ω) (y t ω)) ∧
          (P[O_fy t | ℱ t] =ᵐ[P] fun ω ↦ gy_f (x t ω) (y t ω)) ∧
          (P[O_gy t | ℱ t] =ᵐ[P] fun ω ↦ gy (x t ω) (y t ω)) ∧
          (P[O_gxy t | ℱ t] =ᵐ[P] fun ω ↦ Gxy (x t ω) (y t ω)) ∧ (P[h_est | ℱ t] =ᵐ[P] h_bar) ∧
          (P[fun ω ↦ ‖O_fx t ω - gx_f (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
          (P[fun ω ↦ ‖O_fy t ω - gy_f (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
          (P[fun ω ↦ ‖O_gy t ω - gy (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
          (P[fun ω ↦ ‖O_gxy t ω - Gxy (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
          (∀ᵐ ω ∂P, ∀ i < p t ω, IsLoewnerBounds (O_gyy t i ω) 0 C_gyy) ∧
          (P[fun ω ↦ (O_gxy t ω) (h_est ω (O_fy t ω)) | ℱ t] =ᵐ[P]
            fun ω ↦ Gxy (x t ω) (y t ω) (h_bar ω (gy_f (x t ω) (y t ω)))) ∧
          (P[fun ω ↦ ‖O_gxy t ω - Gxy (x t ω) (y t ω)‖ ^ 2 * ‖O_fy t ω‖ ^ 2 | ℱ t] =ᵐ[P]
            fun ω ↦ P[fun ω' ↦ ‖O_gxy t ω' - Gxy (x t ω') (y t ω')‖ ^ 2 | ℱ t] ω *
              P[fun ω' ↦ ‖O_fy t ω'‖ ^ 2 | ℱ t] ω)) := rfl

end FilteredBilevelOracle

section OracleProps

variable {Ω E H : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {P : Measure Ω} {ℱ : Filtration ℕ m} {gx_f : E → H → E} {gy_f gy : E → H → H}
  {Gxy : E → H → (H →L[ℝ] E)} {Gyy : E → H → (H →L[ℝ] H)} {C_gyy : ℝ}
  {k : ℕ → ℕ} {p : ℕ → Ω → ℕ} {x O_fx : ℕ → Ω → E} {y O_fy O_gy : ℕ → Ω → H}
  {O_gxy : ℕ → Ω → (H →L[ℝ] E)} {O_gyy : ℕ → ℕ → Ω → (H →L[ℝ] H)} {σ : ℝ}

/-- Unconditional lower-level oracle variance bound `∫ ‖O_gy t - gy (x t) (y t)‖ ^ 2 ∂P ≤ σ ^ 2`. -/
theorem IsFilteredBilevelOracle.integral_sq_sub_gy_le [IsProbabilityMeasure P]
    (hor : IsFilteredBilevelOracle P ℱ gx_f gy_f gy Gxy Gyy C_gyy k p x O_fx y O_fy O_gy
      O_gxy O_gyy σ) (t : ℕ) : ∫ ω, ‖O_gy t ω - gy (x t ω) (y t ω)‖ ^ 2 ∂P ≤ σ ^ 2 := by
  have h := integral_mono_ae integrable_condExp (integrable_const (σ ^ 2))
    (hor.2.2 t).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rwa [integral_condExp (ℱ.le t), integral_const, probReal_univ, one_smul] at h

/-- Conditional unbiasedness of `smbHypergradEst`: `P[G_t | ℱ t] =ᵐ[P] ∇̂F(x_t, y_t)`. -/
theorem IsFilteredBilevelOracle.condExp_hypergradEst [CompleteSpace E] [IsFiniteMeasure P]
    (hor : IsFilteredBilevelOracle P ℱ gx_f gy_f gy Gxy Gyy C_gyy k p x O_fx y O_fy O_gy
      O_gxy O_gyy σ) (t : ℕ) :
    P[fun ω ↦ smbHypergradEst C_gyy (k t) (p t ω) (O_fx t ω) (O_fy t ω) (O_gxy t ω)
        (fun i ↦ O_gyy t i ω) | ℱ t] =ᵐ[P]
      fun ω ↦ bilevelApproxGrad gx_f gy_f Gxy
        (fun x' y' ↦ neumannPartialSum C_gyy (k t) (Gyy x' y')) (x t ω) (y t ω) := by
  have ht := hor.2.2 t
  let t2 := fun ω ↦ (O_gxy t ω) (neumannInvEst C_gyy (k t) (p t ω) (fun i ↦ O_gyy t i ω) (O_fy t ω))
  have h2_int : Integrable t2 P := by
    rw [show t2 = fun ω ↦ O_fx t ω - smbHypergradEst C_gyy (k t) (p t ω) (O_fx t ω) (O_fy t ω)
        (O_gxy t ω) (fun i ↦ O_gyy t i ω) from funext fun _ ↦ by simp [t2, smbHypergradEst]]
    exact (ht.1.integrable one_le_two).sub (ht.2.2.2.2.1.integrable one_le_two)
  filter_upwards [condExp_sub (ht.1.integrable one_le_two) h2_int (ℱ t), ht.2.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] with ω hs h1 h2
  change P[O_fx t - t2 | ℱ t] ω = _; rw [hs, Pi.sub_apply, h1, h2]; rfl

omit [CompleteSpace H] in
private lemma continuous_neumannPartialSum (C_gyy : ℝ) (k : ℕ) :
    Continuous (neumannPartialSum (H := H) C_gyy k) := by
  rw [show (neumannPartialSum (H := H) C_gyy k) = _ from funext (neumannPartialSum_def C_gyy k)]
  fun_prop

private lemma memLp_bilevelApproxGrad_neumann [IsFiniteMeasure P] {m₀ : MeasurableSpace Ω}
    (hm₀ : m₀ ≤ m) {lam C_fy C_gxy : ℝ} (k : ℕ) {x : Ω → E} {y : Ω → H} (hlam : 0 ≤ lam)
    (hC_gyy : 0 < C_gyy) (hGyy_loew : ∀ x' y', IsLoewnerBounds (Gyy x' y') lam C_gyy)
    (hC_fy : ∀ x' y', ‖gy_f x' y'‖ ≤ C_fy) (hC_gxy : ∀ x' y', ‖Gxy x' y'‖ ≤ C_gxy)
    (hgy_f_m : StronglyMeasurable[m₀] (fun ω ↦ gy_f (x ω) (y ω)))
    (hGxy_m : StronglyMeasurable[m₀] (fun ω ↦ Gxy (x ω) (y ω)))
    (hGyy_m : StronglyMeasurable[m₀] (fun ω ↦ Gyy (x ω) (y ω)))
    (hgx_f_L2 : MemLp (fun ω ↦ gx_f (x ω) (y ω)) 2 P) :
    MemLp (fun ω ↦ bilevelApproxGrad gx_f gy_f Gxy
      (fun x' y' ↦ neumannPartialSum C_gyy k (Gyy x' y')) (x ω) (y ω)) 2 P :=
  hgx_f_L2.sub <| (memLp_const (C_gxy * ((k : ℝ) / C_gyy) * C_fy)).mono'
    (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := H) (F := E)).continuous.comp_stronglyMeasurable
      (hGxy_m.prodMk ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := H) (F := H)).continuous
        |>.comp_stronglyMeasurable (((continuous_neumannPartialSum (H := H) C_gyy k)
          |>.comp_stronglyMeasurable hGyy_m).prodMk hgy_f_m)))).mono hm₀).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul (hC_gxy _ _) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (opNorm_neumannPartialSum_le (hGyy_loew _ _) hlam hC_gyy k) (hC_fy _ _)
          (norm_nonneg _) (by positivity))) (norm_nonneg _)
        ((norm_nonneg _).trans (hC_gxy (x ω) (y ω)))).trans_eq (by ring))

private lemma bilevel_oracle_sq_decomposition {lam C_gxy : ℝ} {k p : ℕ} {x : E} {y : H} {O_fx : E}
    {O_fy : H} {O_gxy : H →L[ℝ] E} {O_gyy : ℕ → H →L[ℝ] H} (hlam : 0 ≤ lam) (hC_gyy : 0 < C_gyy)
    (hGyy : IsLoewnerBounds (Gyy x y) lam C_gyy) (hC_gxy : ‖Gxy x y‖ ≤ C_gxy)
    (hO_gyy : ∀ i < p, IsLoewnerBounds (O_gyy i) 0 C_gyy) :
    ‖smbHypergradEst C_gyy k p O_fx O_fy O_gxy O_gyy - bilevelApproxGrad gx_f gy_f Gxy
        (fun x' y' ↦ neumannPartialSum C_gyy k (Gyy x' y')) x y‖ ^ 2 ≤
      2 * ‖O_fx - gx_f x y‖ ^ 2 + 6 * ((k : ℝ) ^ 2 / C_gyy ^ 2) *
        (‖O_gxy - Gxy x y‖ ^ 2 * ‖O_fy‖ ^ 2) + 24 * C_gxy ^ 2 * ((k : ℝ) ^ 2 / C_gyy ^ 2) *
        ‖O_fy‖ ^ 2 + 6 * C_gxy ^ 2 * ((k : ℝ) ^ 2 / C_gyy ^ 2) * ‖O_fy - gy_f x y‖ ^ 2 := by
  set H_est := neumannInvEst C_gyy k p O_gyy; set H_bar := neumannPartialSum C_gyy k (Gyy x y)
  have hH_est := opNorm_neumannInvEst_le (k := k) hC_gyy hO_gyy
  have hH_bar := opNorm_neumannPartialSum_le hGyy hlam hC_gyy k
  have hH_diff : ‖H_est - H_bar‖ ≤ 2 * ((k : ℝ) / C_gyy) := by linarith [norm_sub_le H_est H_bar]
  have hCg := (norm_nonneg (Gxy x y)).trans hC_gxy
  have hop2 : ∀ (A : H →L[ℝ] E) (B : H →L[ℝ] H) (v : H) {cA cB : ℝ},
      ‖A‖ ≤ cA → ‖B‖ ≤ cB → 0 ≤ cA → 0 ≤ cB → ‖A (B v)‖ ^ 2 ≤ cA ^ 2 * cB ^ 2 * ‖v‖ ^ 2 :=
    fun A B v _ _ hA hB hcA hcB ↦ (pow_le_pow_left₀ (norm_nonneg _)
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
        (norm_nonneg _) hcA)) 2).trans_eq (by ring)
  have ht1 := (hop2 _ _ O_fy le_rfl hH_est (norm_nonneg _) (by positivity)).trans_eq
    (by rw [div_pow]; ring : _ = ((k : ℝ) ^ 2 / C_gyy ^ 2) * (‖O_gxy - Gxy x y‖ ^ 2 * ‖O_fy‖ ^ 2))
  have ht2 := (hop2 _ _ O_fy hC_gxy hH_diff hCg (by positivity)).trans_eq
    (by rw [mul_pow, div_pow]; ring : _ = 4 * C_gxy ^ 2 * ((k : ℝ) ^ 2 / C_gyy ^ 2) * ‖O_fy‖ ^ 2)
  have ht3 := (hop2 _ _ (O_fy - gy_f x y) hC_gxy hH_bar hCg (by positivity)).trans_eq
    (by rw [div_pow])
  set u₁ := (O_gxy - Gxy x y) (H_est O_fy); set u₂ := Gxy x y ((H_est - H_bar) O_fy)
  set u₃ := Gxy x y (H_bar (O_fy - gy_f x y))
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (O_fx - gx_f x y) (u₁ + u₂ + u₃)) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le (u₁ + u₂) u₃).trans (add_le_add (norm_add_le u₁ u₂) le_rfl)) 2
  rw [show smbHypergradEst C_gyy k p O_fx O_fy O_gxy O_gyy - bilevelApproxGrad gx_f gy_f Gxy
      (fun x' y' ↦ neumannPartialSum C_gyy k (Gyy x' y')) x y = (O_fx - gx_f x y) - (u₁ + u₂ + u₃)
    by simp only [smbHypergradEst_def, bilevelApproxGrad_def, u₁, u₂, u₃, H_est, H_bar, sub_apply,
      map_sub]; abel]
  nlinarith [sq_nonneg (‖O_fx - gx_f x y‖ - ‖u₁ + u₂ + u₃‖), sq_nonneg (‖u₁‖ - ‖u₂‖),
    sq_nonneg (‖u₂‖ - ‖u₃‖), sq_nonneg (‖u₃‖ - ‖u₁‖)]

private lemma condExp_norm_sq_add_le_of_zero [IsFiniteMeasure P] {m₀ : MeasurableSpace Ω}
    (hm₀ : m₀ ≤ m) {g Y : Ω → H} {b : ℝ} (hg_m : StronglyMeasurable[m₀] g) (hg_L2 : MemLp g 2 P)
    (hY_L2 : MemLp Y 2 P) (hY_cond : P[Y | m₀] =ᵐ[P] 0)
    (hY_var : P[fun ω ↦ ‖Y ω‖ ^ 2 | m₀] ≤ᵐ[P] fun _ ↦ b) :
    P[fun ω ↦ ‖g ω + Y ω‖ ^ 2 | m₀] ≤ᵐ[P] fun ω ↦ ‖g ω‖ ^ 2 + b := by
  have hcr : Integrable (fun ω ↦ ((innerSL ℝ) (g ω)) (Y ω)) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hg_L2 hY_L2)
  have hgi := hg_L2.integrable_norm_pow (by norm_num)
  have hYi := hY_L2.integrable_norm_pow (by norm_num)
  have hce4 : P[fun ω ↦ ‖g ω‖ ^ 2 | m₀] = fun ω ↦ ‖g ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable hm₀ ((continuous_norm.pow 2).comp_stronglyMeasurable hg_m) hgi
  rw [show (fun ω ↦ ‖g ω + Y ω‖ ^ 2) =
      fun ω ↦ (‖g ω‖ ^ 2 + 2 * ((innerSL ℝ) (g ω)) (Y ω)) + ‖Y ω‖ ^ 2 from
    funext fun ω ↦ by simp only [innerSL_apply_apply]; exact norm_add_sq_real (g ω) (Y ω)]
  filter_upwards [condExp_add (hgi.add (hcr.smul (2 : ℝ))) hYi m₀,
    condExp_add hgi (hcr.smul (2 : ℝ)) m₀, condExp_smul (μ := P) (2 : ℝ)
      (fun ω ↦ ((innerSL ℝ) (g ω)) (Y ω)) m₀, condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
      hg_m hcr (hY_L2.integrable one_le_two), hY_cond, hY_var] with ω c1 c2 c3 hp h0 hv
  change P[((fun ω' ↦ ‖g ω'‖ ^ 2) + (2 : ℝ) • fun ω' ↦ ((innerSL ℝ) (g ω')) (Y ω')) +
    fun ω' ↦ ‖Y ω'‖ ^ 2 | m₀] ω ≤ _
  rw [c1, Pi.add_apply, c2, Pi.add_apply, hce4, c3, Pi.smul_apply, smul_eq_mul, hp,
    show P[Y | m₀] ω = 0 from h0, map_zero, mul_zero, add_zero]; linarith only [hv]

section VarBounds

variable {lam C_fy C_gxy : ℝ} (hor : IsFilteredBilevelOracle P ℱ gx_f gy_f gy Gxy Gyy C_gyy k p
    x O_fx y O_fy O_gy O_gxy O_gyy σ) (t : ℕ) (hlam : 0 ≤ lam)
  (hGyy_loew : ∀ x' y', IsLoewnerBounds (Gyy x' y') lam C_gyy)
  (hC_fy : ∀ x' y', ‖gy_f x' y'‖ ≤ C_fy) (hC_gxy : ∀ x' y', ‖Gxy x' y'‖ ≤ C_gxy)
  (hgy_f_m : StronglyMeasurable[ℱ t] (fun ω ↦ gy_f (x t ω) (y t ω)))
  (hGxy_m : StronglyMeasurable[ℱ t] (fun ω ↦ Gxy (x t ω) (y t ω)))
  (hGyy_m : StronglyMeasurable[ℱ t] (fun ω ↦ Gyy (x t ω) (y t ω)))
  (hgx_f_L2 : MemLp (fun ω ↦ gx_f (x t ω) (y t ω)) 2 P)
  (hgy_f_L2 : MemLp (fun ω ↦ gy_f (x t ω) (y t ω)) 2 P)

include hor hlam hGyy_loew hC_fy hC_gxy hgy_f_m hGxy_m hGyy_m hgx_f_L2 hgy_f_L2

/-- Conditional variance bound `P[‖G_t - ∇̂F(x_t, y_t)‖ ^ 2 | ℱ t] ≤ᵐ[P] smbC1 ...`. -/
theorem IsFilteredBilevelOracle.condExp_hypergradEst_sq_sub_le [IsFiniteMeasure P] :
    P[fun ω ↦ ‖smbHypergradEst C_gyy (k t) (p t ω) (O_fx t ω) (O_fy t ω) (O_gxy t ω)
        (fun i ↦ O_gyy t i ω) - bilevelApproxGrad gx_f gy_f Gxy
        (fun x' y' ↦ neumannPartialSum C_gyy (k t) (Gyy x' y')) (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun _ ↦ smbC1 σ C_fy C_gxy C_gyy (k t) := by
  have hσ_nn := hor.1; have hC_gyy := hor.2.1; have ht := hor.2.2 t
  have hOfy_sq : P[fun ω ↦ ‖O_fy t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ C_fy ^ 2 + σ ^ 2 := by
    have hsum := condExp_norm_sq_add_le_of_zero (ℱ.le t) hgy_f_m hgy_f_L2 (ht.2.1.sub hgy_f_L2)
      (by have hcg := condExp_of_stronglyMeasurable (ℱ.le t) hgy_f_m
            (hgy_f_L2.integrable one_le_two)
          filter_upwards [condExp_sub (ht.2.1.integrable one_le_two)
            (hgy_f_L2.integrable one_le_two) (ℱ t), ht.2.2.2.2.2.2.2.1] with ω hsub hO
          change P[O_fy t - fun ω' ↦ gy_f (x t ω') (y t ω') | ℱ t] ω = _
          rw [hsub, Pi.sub_apply, hO, hcg, sub_self, Pi.zero_apply])
      ht.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [Pi.sub_apply, add_sub_cancel] at hsum
    exact hsum.mono fun ω hω ↦
      hω.trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hC_fy _ _) 2) le_rfl)
  have hghat_L2 := memLp_bilevelApproxGrad_neumann (ℱ.le t) (k t) hlam hC_gyy hGyy_loew hC_fy hC_gxy
    hgy_f_m hGxy_m hGyy_m hgx_f_L2
  let r_k := (k t : ℝ) ^ 2 / C_gyy ^ 2
  let f1 := fun ω ↦ ‖O_fx t ω - gx_f (x t ω) (y t ω)‖ ^ 2
  let f2 := fun ω ↦ ‖O_gxy t ω - Gxy (x t ω) (y t ω)‖ ^ 2 * ‖O_fy t ω‖ ^ 2
  let f3 := fun ω ↦ ‖O_fy t ω‖ ^ 2; let f4 := fun ω ↦ ‖O_fy t ω - gy_f (x t ω) (y t ω)‖ ^ 2
  have hi1 : Integrable f1 P := (ht.1.sub hgx_f_L2).integrable_norm_pow (by norm_num)
  have hi2 : Integrable f2 P := ht.2.2.2.2.2.1
  have hi3 : Integrable f3 P := ht.2.1.integrable_norm_pow (by norm_num)
  have hi4 : Integrable f4 P := (ht.2.1.sub hgy_f_L2).integrable_norm_pow (by norm_num)
  let c1 : ℝ := 2; let c2 := 6 * r_k; let c3 := 24 * C_gxy ^ 2 * r_k; let c4 := 6 * C_gxy ^ 2 * r_k
  have hmono := condExp_mono (m := ℱ t) ((ht.2.2.2.2.1.sub hghat_L2).integrable_norm_pow
      (by norm_num)) ((((hi1.smul c1).add (hi2.smul c2)).add (hi3.smul c3)).add (hi4.smul c4))
    (ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono fun ω hO ↦
      bilevel_oracle_sq_decomposition hlam hC_gyy (hGyy_loew _ _) (hC_gxy _ _) hO)
  filter_upwards [hmono, condExp_add (((hi1.smul c1).add (hi2.smul c2)).add (hi3.smul c3))
      (hi4.smul c4) (ℱ t), condExp_add ((hi1.smul c1).add (hi2.smul c2)) (hi3.smul c3) (ℱ t),
    condExp_add (hi1.smul c1) (hi2.smul c2) (ℱ t), condExp_smul c1 f1 (ℱ t),
    condExp_smul c2 f2 (ℱ t), condExp_smul c3 f3 (ℱ t), condExp_smul c4 f4 (ℱ t),
    ht.2.2.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hOfy_sq, ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    condExp_nonneg (m := ℱ t) (μ := P) (f := f3) (Eventually.of_forall fun _ ↦ sq_nonneg _)] with
    ω hm a1 a2 a3 m1 m2 m3 m4 v1 v2 v3 vfy hf0 hn2
  have hprod : P[f2 | ℱ t] ω ≤ σ ^ 2 * (C_fy ^ 2 + σ ^ 2) := by
    rw [show P[f2 | ℱ t] ω = _ from hf0]; exact mul_le_mul v3 vfy hn2 (sq_nonneg σ)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a1 a2 a3 m1 m2 m3 m4 hm
  rw [a1, a2, a3, m1, m2, m3, m4] at hm; rw [smbC1_def]
  exact hm.trans <| (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v1
    (by positivity)) (mul_le_mul_of_nonneg_left hprod (by positivity))) (mul_le_mul_of_nonneg_left
    vfy (by positivity))) (mul_le_mul_of_nonneg_left v2 (by positivity))).trans_eq
      (by dsimp only [c1, c2, c3, c4, r_k]; ring)

/-- Unconditional variance bound `∫ ‖G_t - ∇̂F(x_t, y_t)‖ ^ 2 ∂P ≤ smbC1 ...`. -/
theorem IsFilteredBilevelOracle.integral_hypergradEst_sq_sub_le [IsProbabilityMeasure P] :
    ∫ ω, ‖smbHypergradEst C_gyy (k t) (p t ω) (O_fx t ω) (O_fy t ω) (O_gxy t ω)
        (fun i ↦ O_gyy t i ω) - bilevelApproxGrad gx_f gy_f Gxy
        (fun x' y' ↦ neumannPartialSum C_gyy (k t) (Gyy x' y')) (x t ω) (y t ω)‖ ^ 2 ∂P ≤
      smbC1 σ C_fy C_gxy C_gyy (k t) := by
  have h := integral_mono_ae integrable_condExp (integrable_const _)
    (hor.condExp_hypergradEst_sq_sub_le t hlam hGyy_loew hC_fy hC_gxy
      hgy_f_m hGxy_m hGyy_m hgx_f_L2 hgy_f_L2)
  rwa [integral_condExp (ℱ.le t), integral_const, probReal_univ, one_smul] at h

end VarBounds

end OracleProps

/-! ### Algebraic Helpers, One-Step Recursions (Lemmas 13 & 15), and Theorem 5 -/

section AlgebraHelpers

private lemma sq_add_le_young {a u v : ℝ} (ha : 0 < a) :
    (u + v) ^ 2 ≤ (1 + a) * u ^ 2 + (1 + a⁻¹) * v ^ 2 := by
  have h1 := sq_nonneg (Real.sqrt a * u - (Real.sqrt a)⁻¹ * v)
  have h2 := Real.sq_sqrt ha.le; have h3 : (Real.sqrt a)⁻¹ ^ 2 = a⁻¹ := by rw [inv_pow, h2]
  have h4 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ha); nlinarith

private lemma smb_Ae_norm_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {γ C₀ L_F Bias dy_sq dx : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2)
    (hC₀ : 0 ≤ C₀) (hBias : 0 ≤ Bias) (hdy : 0 ≤ dy_sq) {z_curr g_prev g_curr ghat gApprox : E}
    (hb1 : ‖ghat - gApprox‖ ^ 2 ≤ Bias) (hb2 : ‖gApprox - g_curr‖ ^ 2 ≤ C₀ * dy_sq)
    (hg : ‖g_curr - g_prev‖ ≤ L_F * dx) :
    ‖((1 - γ) • (z_curr - g_prev) + γ • (ghat - g_curr)) - (1 - γ) • (g_curr - g_prev)‖ ^ 2 ≤
      (1 - γ / 2) * ‖z_curr - g_prev‖ ^ 2 + 8 * γ * Bias + 8 * γ * C₀ * dy_sq +
        (2 / γ) * L_F ^ 2 * dx ^ 2 := by
  set D := z_curr - g_prev; set B := ghat - g_curr
  set A := (1 - γ) • D + γ • B; set e := (1 - γ) • (g_curr - g_prev)
  have h1g : 0 ≤ 1 - γ := by linarith only [hγ_le]
  have hy1 := (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A e) 2).trans (sq_add_le_young hγ_pos)
  have hy2 : ‖A‖ ^ 2 ≤ (1 + γ / 2) * (1 - γ) ^ 2 * ‖D‖ ^ 2 + (1 + 2 / γ) * γ ^ 2 * ‖B‖ ^ 2 := by
    have hy := (pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [norm_smul, Real.norm_of_nonneg h1g, Real.norm_of_nonneg hγ_pos.le] using
        norm_add_le ((1 - γ) • D) (γ • B)) 2).trans (sq_add_le_young (half_pos hγ_pos))
    rw [show (γ / 2)⁻¹ = 2 / γ by field_simp [hγ_pos.ne']] at hy; exact hy.trans_eq (by ring)
  have hB_sq : ‖B‖ ^ 2 ≤ 2 * Bias + 2 * C₀ * dy_sq := by
    have := pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [sub_add_sub_cancel] using norm_add_le (ghat - gApprox) (gApprox - g_curr)) 2
    nlinarith [sq_nonneg (‖ghat - gApprox‖ - ‖gApprox - g_curr‖)]
  have he_sq : ‖e‖ ^ 2 ≤ (1 - γ) ^ 2 * (L_F ^ 2 * dx ^ 2) := by
    rw [show ‖e‖ = (1 - γ) * ‖g_curr - g_prev‖ by
      dsimp only [e]; rw [norm_smul, Real.norm_of_nonneg h1g], mul_pow]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hg 2).trans_eq (mul_pow _ _ _)) (sq_nonneg _)
  have hc1 : (1 + γ) * ((1 + γ / 2) * (1 - γ) ^ 2) ≤ 1 - γ / 2 := by
    nlinarith [sq_nonneg γ, sq_nonneg (γ ^ 2)]
  have hc2 : (1 + γ) * ((1 + 2 / γ) * γ ^ 2) ≤ 4 * γ := by
    rw [show (1 + γ) * ((1 + 2 / γ) * γ ^ 2) = ((1 + γ) * (γ + 2)) * γ by field_simp [hγ_pos.ne']]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hγ_pos.le
  have hc3 : (1 + γ⁻¹) * (1 - γ) ^ 2 ≤ 2 / γ := by
    rw [show (1 + γ⁻¹) * (1 - γ) ^ 2 = ((1 + γ) * (1 - γ) ^ 2) / γ by field_simp [hγ_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg γ]) hγ_pos.le
  linarith [hy1, mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ 1 + γ),
    mul_le_mul_of_nonneg_left hB_sq (by positivity : 0 ≤ (1 + γ) * ((1 + 2 / γ) * γ ^ 2)),
    mul_le_mul_of_nonneg_left he_sq (by positivity : 0 ≤ 1 + γ⁻¹),
    mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖D‖),
    mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ 2 * Bias + 2 * C₀ * dy_sq),
    mul_le_mul_of_nonneg_right hc3 (by positivity : 0 ≤ L_F ^ 2 * dx ^ 2)]

private lemma smb_neumann_bias_le {C_gxy C_fy lam C_gyy ε : ℝ} {k : ℕ}
    (hlam : 0 < lam) (hlamC : lam ≤ C_gyy) (hε : 0 < ε)
    (hk : (C_gyy / (2 * lam)) * Real.log (64 * C_gxy ^ 2 * C_fy ^ 2 / (lam ^ 2 * ε ^ 2)) ≤ k) :
    16 * C_gxy ^ 2 * C_fy ^ 2 / lam ^ 2 * (1 - lam / C_gyy) ^ (2 * k) ≤ ε ^ 2 / 4 := by
  have hC_gyy : 0 < C_gyy := hlam.trans_le hlamC
  by_cases h0 : C_gxy * C_fy = 0
  · rw [show 16 * C_gxy ^ 2 * C_fy ^ 2 / lam ^ 2 * (1 - lam / C_gyy) ^ (2 * k) =
        16 * (C_gxy * C_fy) ^ 2 / lam ^ 2 * (1 - lam / C_gyy) ^ (2 * k) by ring, h0]
    simp only [zero_pow two_ne_zero, mul_zero, zero_div, zero_mul]; positivity
  · set M := 64 * C_gxy ^ 2 * C_fy ^ 2 / (lam ^ 2 * ε ^ 2)
    have hM : 0 < M := div_pos (mul_pos (mul_pos (by norm_num)
      (sq_pos_of_ne_zero (left_ne_zero_of_mul h0))) (sq_pos_of_ne_zero (right_ne_zero_of_mul h0)))
      (mul_pos (sq_pos_of_ne_zero hlam.ne') (sq_pos_of_ne_zero hε.ne'))
    have hpow : (1 - lam / C_gyy) ^ (2 * k) ≤ Real.exp (-(2 * (k : ℝ) * (lam / C_gyy))) := by
      have h2 := pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hC_gyy).mpr hlamC))
        (by linarith [Real.add_one_le_exp (-(lam / C_gyy))] :
          1 - lam / C_gyy ≤ Real.exp (-(lam / C_gyy))) (2 * k)
      rw [← Real.exp_nat_mul] at h2; exact h2.trans_eq (congrArg Real.exp (by push_cast; ring))
    have hlog : Real.log M ≤ 2 * (k : ℝ) * (lam / C_gyy) := by
      have hm := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2 * lam / C_gyy)
      linarith only [hm, show 2 * lam / C_gyy * ((C_gyy / (2 * lam)) * Real.log M) = Real.log M by
        field_simp [hlam.ne', hC_gyy.ne'],
        show 2 * lam / C_gyy * (k : ℝ) = 2 * (k : ℝ) * (lam / C_gyy) by ring]
    exact (mul_le_mul_of_nonneg_left (hpow.trans <|
      (Real.exp_le_exp.mpr (neg_le_neg hlog)).trans_eq (by rw [Real.exp_neg, Real.exp_log hM]))
      (by positivity : 0 ≤ 16 * C_gxy ^ 2 * C_fy ^ 2 / lam ^ 2)).trans_eq (by
        dsimp only [M]; field_simp [hlam.ne', left_ne_zero_of_mul h0, right_ne_zero_of_mul h0]
        norm_num)

private lemma pos_of_le_div_mul {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (h : x ≤ a / b) : 0 < b :=
  lt_of_not_ge fun hle ↦ by linarith only [hx, h, div_nonpos_of_nonneg_of_nonpos ha hle]

private lemma smb_combine_bounds {C₀ L_y L_F lam σ η_x η_y γ ε Δ_F Δ₀ δ₀ C₁ SG SΔ Sδ Sδn SZ N : ℝ}
    (hC₀ : 0 ≤ C₀) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (hηx_pos : 0 < η_x) (hηy_pos : 0 < η_y) (hγ_pos : 0 < γ) (hε : 0 < ε) (hN : 0 < N)
    (hSδ : 0 ≤ Sδ) (hSZ : 0 ≤ SZ) (hG_sum : SG ≤ (2 / η_x) * Δ_F + SΔ - (1 / 2) * SZ)
    (hΔ_sum : SΔ ≤ (2 / γ) * Δ₀ + (ε ^ 2 / 4) * N + 16 * C₀ * Sδn + 2 * γ * C₁ * N +
      (4 * L_F ^ 2 * η_x ^ 2 / γ ^ 2) * SZ)
    (hδ_sum : Sδ ≤ (2 / (η_y * lam)) * δ₀ + (4 * η_y * σ ^ 2 / lam) * N +
      (8 * L_y ^ 2 * η_x ^ 2 / (η_y ^ 2 * lam ^ 2)) * SZ)
    (hδn_sum : Sδn ≤ (2 / (η_y * lam)) * δ₀ + (4 * η_y * σ ^ 2 / lam) * N +
      (8 * L_y ^ 2 * η_x ^ 2 / (η_y ^ 2 * lam ^ 2)) * SZ)
    (hZ_le : SZ ≤ 2 * SΔ + 2 * SG) (hγ_eps : γ ≤ ε ^ 2 / (20 * C₁))
    (hηy_eps : η_y ≤ lam * ε ^ 2 / (640 * C₀ * σ ^ 2))
    (hηx_le1 : η_x ≤ η_y * lam / (32 * Real.sqrt C₀ * L_y)) (hηx_le2 : η_x ≤ γ / (8 * L_F))
    (hT1 : 20 * Δ_F / (η_x * ε ^ 2) ≤ N) (hT2 : 20 * Δ₀ / (γ * ε ^ 2) ≤ N)
    (hT3 : 320 * C₀ * δ₀ / (η_y * lam * ε ^ 2) ≤ N) :
    N⁻¹ * SG ≤ ε ^ 2 ∧ N⁻¹ * (SΔ + C₀ * Sδ) ≤ 5 * ε ^ 2 ∧ N⁻¹ * SΔ ≤ 5 * ε ^ 2 := by
  have hd1 := pos_of_le_div_mul hηx_pos (mul_nonneg hηy_pos.le hlam.le) hηx_le1
  have hLy_pos : 0 < L_y := pos_of_mul_pos_right hd1 (by positivity)
  have hLF_pos : 0 < L_F :=
    pos_of_mul_pos_right (pos_of_le_div_mul hηx_pos hγ_pos.le hηx_le2) (by norm_num)
  have hC₀_pos : 0 < C₀ :=
    Real.sqrt_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_left hd1 hLy_pos.le) (by norm_num))
  have hC₁_pos : 0 < C₁ :=
    pos_of_mul_pos_right (pos_of_le_div_mul hγ_pos (sq_nonneg ε) hγ_eps) (by norm_num)
  have hσ_pos : 0 < σ := lt_of_not_ge fun hle ↦ by
    have h0 : σ ^ 2 = 0 := by nlinarith only [hσ, hle]
    rw [h0, mul_zero, div_zero] at hηy_eps; linarith only [hηy_pos, hηy_eps]
  set Ry := C₀ * L_y ^ 2 * η_x ^ 2 / (η_y ^ 2 * lam ^ 2); set Rx := L_F ^ 2 * η_x ^ 2 / γ ^ 2
  have hy_ratio : Ry ≤ 1 / 1024 := by
    rw [le_div_iff₀ (by positivity)] at hηx_le1
    have hsq := pow_le_pow_left₀ (by positivity) hηx_le1 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₀] at hsq
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 1024)]; linarith [hsq]
  have hx_ratio : Rx ≤ 1 / 64 := by
    rw [le_div_iff₀ (by positivity)] at hηx_le2
    have hsq := pow_le_pow_left₀ (by positivity) hηx_le2 2; rw [mul_pow, mul_pow] at hsq
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]; linarith [hsq]
  set A1 := (2 / η_x) * Δ_F; set A2 := (2 / γ) * Δ₀; set A3 := (32 * C₀ / (η_y * lam)) * δ₀
  set A4 := (64 * C₀ * η_y * σ ^ 2 / lam) * N; set A5 := (2 * γ * C₁) * N
  have ht : ∀ {a b : ℝ}, 0 < b → 10 * a / (b * ε ^ 2) ≤ N → a / b ≤ (ε ^ 2 / 10) * N :=
    fun {a b} hb h ↦ by
      rw [div_le_iff₀ (mul_pos hb (sq_pos_of_ne_zero hε.ne'))] at h; rw [div_le_iff₀ hb]; linarith
  have ht1 : A1 ≤ (ε ^ 2 / 10) * N := by
    simpa only [A1, div_mul_eq_mul_div] using ht (a := 2 * Δ_F) hηx_pos
      (by simpa only [show 10 * (2 * Δ_F) = 20 * Δ_F by ring] using hT1)
  have ht2 : A2 ≤ (ε ^ 2 / 10) * N := by
    simpa only [A2, div_mul_eq_mul_div] using ht (a := 2 * Δ₀) hγ_pos
      (by simpa only [show 10 * (2 * Δ₀) = 20 * Δ₀ by ring] using hT2)
  have ht3 : A3 ≤ (ε ^ 2 / 10) * N := by
    simpa only [A3, div_mul_eq_mul_div] using ht (a := 32 * C₀ * δ₀) (mul_pos hηy_pos hlam)
      (by simpa only [show 10 * (32 * C₀ * δ₀) = 320 * C₀ * δ₀ by ring] using hT3)
  have hs1 : A4 ≤ (ε ^ 2 / 10) * N := by
    rw [le_div_iff₀ (by positivity)] at hηy_eps
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ hlam (by norm_num : (0 : ℝ) < 10)).mpr (by linarith [hηy_eps])) hN.le
  have hs2 : A5 ≤ (ε ^ 2 / 10) * N := by
    rw [le_div_iff₀ (by positivity)] at hγ_eps
    exact mul_le_mul_of_nonneg_right (by linarith [hγ_eps]) hN.le
  have h16C : 16 * C₀ * Sδn ≤ A3 + A4 + 128 * Ry * SZ :=
    (mul_le_mul_of_nonneg_left hδn_sum (by positivity : 0 ≤ 16 * C₀)).trans_eq (by ring)
  have h1C : C₀ * Sδ ≤ (1 / 16) * A3 + (1 / 16) * A4 + 8 * Ry * SZ :=
    (mul_le_mul_of_nonneg_left hδ_sum hC₀).trans_eq (by ring)
  have hΔ_rw : SΔ ≤ A2 + (ε ^ 2 / 4) * N + 16 * C₀ * Sδn + A5 + 4 * Rx * SZ := by
    simpa only [A2, A5, Rx, show (4 * L_F ^ 2 * η_x ^ 2 / γ ^ 2) * SZ =
      4 * (L_F ^ 2 * η_x ^ 2 / γ ^ 2) * SZ by ring] using hΔ_sum
  have hZ1 := mul_nonpos_of_nonpos_of_nonneg
    (by linarith only [hy_ratio, hx_ratio] : 128 * Ry + 4 * Rx - 1 / 2 ≤ 0) hSZ
  have hZ2 := mul_le_mul_of_nonneg_right
    (by linarith only [hy_ratio, hx_ratio] : 136 * Ry + 4 * Rx ≤ 1 / 3) hSZ
  have hεN : 0 ≤ ε ^ 2 * N := mul_nonneg (sq_nonneg ε) hN.le
  have hSG_N : SG ≤ ε ^ 2 * N := by
    linarith only [hG_sum, hΔ_rw, h16C, hZ1, ht1, ht2, ht3, hs1, hs2, hεN]
  have hC_out : N⁻¹ * (SΔ + C₀ * Sδ) ≤ 5 * ε ^ 2 := by
    rw [inv_mul_eq_div, div_le_iff₀ hN]; have hCδ := mul_nonneg hC₀ hSδ
    linarith only [hΔ_rw, h16C, h1C, hZ2, hZ_le, hCδ, ht2, ht3, hs1, hs2, hSG_N, hεN]
  exact ⟨by rw [inv_mul_eq_div, div_le_iff₀ hN]; exact hSG_N, hC_out, by
    have hnn := mul_nonneg (inv_nonneg.mpr hN.le) (mul_nonneg hC₀ hSδ)
    linarith only [hC_out, hnn, show N⁻¹ * (SΔ + C₀ * Sδ) = N⁻¹ * SΔ + N⁻¹ * (C₀ * Sδ) by ring]⟩

private lemma integral_norm_sq_le_two_mul_add {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {u v : Ω → E}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    ∫ ω, ‖u ω‖ ^ 2 ∂P ≤ 2 * ∫ ω, ‖u ω - v ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖v ω‖ ^ 2 ∂P := by
  have h1 := ((hu.sub hv).integrable_norm_pow (by simp)).const_mul 2
  have h2 := (hv.integrable_norm_pow (by simp)).const_mul 2
  have hm := integral_mono (hu.integrable_norm_pow (by simp)) (h1.add h2) fun ω ↦ by
    have := pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [sub_add_cancel] using norm_add_le (u ω - v ω) (v ω)) 2
    change ‖u ω‖ ^ 2 ≤ 2 * ‖u ω - v ω‖ ^ 2 + 2 * ‖v ω‖ ^ 2
    nlinarith [sq_nonneg (‖u ω - v ω‖ - ‖v ω‖)]
  simp only [Pi.add_apply] at hm
  rwa [integral_add h1 h2, integral_const_mul, integral_const_mul] at hm

private lemma smb_sum_delta_var_le {Δ δ Z : ℕ → ℝ} {γ C₀ C₁ L_F η_x B_const ε : ℝ} (T : ℕ)
    (hγ_pos : 0 < γ) (hΔ_T : 0 ≤ Δ (T + 1))
    (hΔ_one : ∀ t : ℕ, Δ (t + 1) ≤ (1 - γ / 2) * Δ t +
      (B_const + 8 * γ * C₀ * δ (t + 1) + γ ^ 2 * C₁ + (2 / γ) * L_F ^ 2 * η_x ^ 2 * Z t))
    (hbias : (2 / γ) * B_const ≤ ε ^ 2 / 4) :
    ∑ t ∈ Finset.range (T + 1), Δ t ≤ (2 / γ) * Δ 0 + (ε ^ 2 / 4) * ((T : ℝ) + 1) +
      16 * C₀ * (∑ t ∈ Finset.range (T + 1), δ (t + 1)) + 2 * γ * C₁ * ((T : ℝ) + 1) +
      (4 * L_F ^ 2 * η_x ^ 2 / γ ^ 2) * (∑ t ∈ Finset.range (T + 1), Z t) := by
  have hsh := sum_le_of_one_step_geom_decay (half_pos hγ_pos) hΔ_T fun t _ ↦ hΔ_one t
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, Nat.cast_add, Nat.cast_one] at hsh
  linarith only [hsh, mul_le_mul_of_nonneg_right hbias (by positivity : 0 ≤ (T : ℝ) + 1),
    show Δ 0 / (γ / 2) + 1 / (γ / 2) * (((T : ℝ) + 1) * B_const +
        8 * γ * C₀ * ∑ t ∈ Finset.range (T + 1), δ (t + 1) + ((T : ℝ) + 1) * (γ ^ 2 * C₁) +
        (2 / γ) * L_F ^ 2 * η_x ^ 2 * ∑ t ∈ Finset.range (T + 1), Z t) =
      (2 / γ) * Δ 0 + ((2 / γ) * B_const) * ((T : ℝ) + 1) +
        16 * C₀ * (∑ t ∈ Finset.range (T + 1), δ (t + 1)) + 2 * γ * C₁ * ((T : ℝ) + 1) +
        (4 * L_F ^ 2 * η_x ^ 2 / γ ^ 2) * (∑ t ∈ Finset.range (T + 1), Z t) by
      field_simp [hγ_pos.ne']; ring]

end AlgebraHelpers

section Convergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {Y : Set Eu[d']}
  {f g : Eu[d] → Eu[d'] → ℝ} {gradF : Eu[d] → Eu[d]} {gx_f : Eu[d] → Eu[d'] → Eu[d]}
  {gy_f gy : Eu[d] → Eu[d'] → Eu[d']} {Gxy : Eu[d] → Eu[d'] → (Eu[d'] →L[ℝ] Eu[d])}
  {Gyy Gyy_inv : Eu[d] → Eu[d'] → (Eu[d'] →L[ℝ] Eu[d'])}

/-- **Lemma 13 (`lem:sbo_y_recursion`)**: One-step expectation recursion for lower-level tracking
error `∫ ‖y - bilevelArgmin g Y x‖ ^ 2 ∂P` under `lam`-strong convexity of `g x` on nonempty
closed convex `Y` with the repaired step-size condition `0 < η_y ≤ lam / L_gy ^ 2` and minus
sign `y_next =ᵐ[P] fun ω ↦ Optimization.metricProj Y (y_curr ω - η_y • O_gy_curr ω)`. -/
theorem integral_sbo_y_recursion_le {t : ℕ} {lam L_gy η_y σ : ℝ}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    (hlam : 0 < lam) (hL_gy : 0 ≤ L_gy) (hηy_pos : 0 < η_y) (hηy_le : η_y ≤ lam / L_gy ^ 2)
    (hconv : ∀ x, StrongConvexOn Y lam (g x))
    (hdy : ∀ x y, HasFDerivAt (g x) (innerSL ℝ (gy x y)) y)
    (hlip_gy_x : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ L_gy * ‖x₁ - x₂‖)
    (hlip_gy_y : ∀ x y₁ y₂, ‖gy x y₁ - gy x y₂‖ ≤ L_gy * ‖y₁ - y₂‖)
    {x_curr x_next : Ω → Eu[d]} {y_curr y_next O_gy_curr : Ω → Eu[d']}
    (hx_curr_meas : StronglyMeasurable[ℱ t] x_curr) (hy_curr_meas : StronglyMeasurable[ℱ t] y_curr)
    (hx_curr_L2 : MemLp x_curr 2 P) (hx_next_L2 : MemLp x_next 2 P)
    (hy_curr_L2 : MemLp y_curr 2 P) (hOgy_L2 : MemLp O_gy_curr 2 P)
    (hy_curr_mem : ∀ ω, y_curr ω ∈ Y)
    (hOgy_cond : P[O_gy_curr | ℱ t] =ᵐ[P] fun ω ↦ gy (x_curr ω) (y_curr ω))
    (hOgy_var : ∫ ω, ‖O_gy_curr ω - gy (x_curr ω) (y_curr ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hy_next : y_next =ᵐ[P] fun ω ↦ Optimization.metricProj Y (y_curr ω - η_y • O_gy_curr ω)) :
    ∫ ω, ‖y_next ω - bilevelArgmin g Y (x_next ω)‖ ^ 2 ∂P ≤
      (1 - η_y * lam / 2) * ∫ ω, ‖y_curr ω - bilevelArgmin g Y (x_curr ω)‖ ^ 2 ∂P +
        2 * η_y ^ 2 * σ ^ 2 +
        (4 * (L_gy / lam) ^ 2 / (η_y * lam)) * ∫ ω, ‖x_next ω - x_curr ω‖ ^ 2 ∂P := by
  have hneg_cond : P[fun ω ↦ -O_gy_curr ω | ℱ t] =ᵐ[P] fun ω ↦ -gy (x_curr ω) (y_curr ω) := by
    filter_upwards [condExp_neg O_gy_curr (ℱ t), hOgy_cond] with ω hn hc
    change P[fun ω' ↦ -O_gy_curr ω' | ℱ t] ω = -P[O_gy_curr | ℱ t] ω at hn; rw [hn, hc]
  have hneg_L2 : MemLp (fun ω ↦ -O_gy_curr ω) 2 P := hOgy_L2.neg
  have hsc := integral_pdada_dual_sc_step_le (f := fun x y ↦ -g x y) (gy := fun x y ↦ -gy x y)
    hYne hYcl hYconv hlam hL_gy hηy_pos hηy_le (fun x ↦ (hconv x).neg)
    (fun x y ↦ ((hdy x y).neg).congr_fderiv (by rw [map_neg]))
    (fun a b y ↦ by simpa only [neg_sub_neg, norm_sub_rev] using hlip_gy_x a b y)
    (fun x a b ↦ by simpa only [neg_sub_neg, norm_sub_rev] using hlip_gy_y x a b)
    hx_curr_meas hy_curr_meas hx_curr_L2 hx_next_L2 hy_curr_L2 hneg_L2 hy_curr_mem hneg_cond
    (by simpa only [neg_sub_neg, norm_sub_rev] using hOgy_var)
    (hy_next.mono fun ω hω ↦ by simpa only [smul_neg, sub_eq_add_neg] using hω)
  simpa only [bilevelArgmin_def, norm_sub_rev (x_next _)] using hsc

/-- **Lemma 15 (`lem:sbo_var_1`)**: One-step expectation recursion for hypergradient momentum
tracking error `∫ ‖z_{t+1} - ∇F(x_t)‖ ^ 2 ∂P` under `0 < γ ≤ 1 / 2` and Assumption 5, with the
repaired `C_{fy} ^ 2` factor in the Neumann bias term. -/
theorem integral_smb_var_step_le {t : ℕ}
    {L_fx L_fy L_gxy L_gyy C_fy C_gxy lam C_gyy L_y σ γ : ℝ} {k : ℕ → ℕ} {p : ℕ → Ω → ℕ}
    {x_prev x_curr z_curr z_next O_fx_curr : Ω → Eu[d]} {y_curr O_fy_curr : Ω → Eu[d']}
    {O_gxy_curr : Ω → (Eu[d'] →L[ℝ] Eu[d])} {O_gyy_curr : ℕ → Ω → (Eu[d'] →L[ℝ] Eu[d'])}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2) (hlam : 0 < lam) (hlamC : lam ≤ C_gyy)
    (hL_fx : 0 ≤ L_fx) (hL_fy : 0 ≤ L_fy) (hL_gxy : 0 ≤ L_gxy) (hL_gyy : 0 ≤ L_gyy)
    (hGyy_loew : ∀ x' y', IsLoewnerBounds (Gyy x' y') lam C_gyy)
    (hGyy_right : ∀ x' y', (Gyy x' y').comp (Gyy_inv x' y') = 1)
    (hGyy_left : ∀ x' y', (Gyy_inv x' y').comp (Gyy x' y') = 1)
    (hC_fy : ∀ x' y', ‖gy_f x' y'‖ ≤ C_fy) (hC_gxy : ∀ x' y', ‖Gxy x' y'‖ ≤ C_gxy)
    (hlip_gx_x : ∀ x₁ x₂ y', ‖gx_f x₁ y' - gx_f x₂ y'‖ ≤ L_fx * ‖x₁ - x₂‖)
    (hlip_gx_y : ∀ x' y₁ y₂, ‖gx_f x' y₁ - gx_f x' y₂‖ ≤ L_fx * ‖y₁ - y₂‖)
    (hlip_gy_x : ∀ x₁ x₂ y', ‖gy_f x₁ y' - gy_f x₂ y'‖ ≤ L_fy * ‖x₁ - x₂‖)
    (hlip_gy_y : ∀ x' y₁ y₂, ‖gy_f x' y₁ - gy_f x' y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hlip_Gxy_x : ∀ x₁ x₂ y', ‖Gxy x₁ y' - Gxy x₂ y'‖ ≤ L_gxy * ‖x₁ - x₂‖)
    (hlip_Gxy_y : ∀ x' y₁ y₂, ‖Gxy x' y₁ - Gxy x' y₂‖ ≤ L_gxy * ‖y₁ - y₂‖)
    (hlip_Gyy_x : ∀ x₁ x₂ y', ‖Gyy x₁ y' - Gyy x₂ y'‖ ≤ L_gyy * ‖x₁ - x₂‖)
    (hlip_Gyy_y : ∀ x' y₁ y₂, ‖Gyy x' y₁ - Gyy x' y₂‖ ≤ L_gyy * ‖y₁ - y₂‖)
    (hgrad_eq : ∀ x', gradF x' = bilevelHypergrad gx_f gy_f Gxy Gyy_inv (bilevelArgmin g Y) x')
    (hlip_F : ∀ a b,
      ‖gradF a - gradF b‖ ≤ bilevelLF L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y * ‖a - b‖)
    (hx_prev_meas : StronglyMeasurable[ℱ t] x_prev) (hx_curr_meas : StronglyMeasurable[ℱ t] x_curr)
    (hz_curr_meas : StronglyMeasurable[ℱ t] z_curr) (hy_curr_meas : StronglyMeasurable[ℱ t] y_curr)
    (hx_prev_L2 : MemLp x_prev 2 P) (hx_curr_L2 : MemLp x_curr 2 P)
    (hz_curr_L2 : MemLp z_curr 2 P) (hy_curr_L2 : MemLp y_curr 2 P)
    (hyStar_curr_L2 : MemLp (fun ω ↦ bilevelArgmin g Y (x_curr ω)) 2 P)
    (hGest_L2 : MemLp (fun ω ↦ smbHypergradEst C_gyy (k t) (p t ω) (O_fx_curr ω)
      (O_fy_curr ω) (O_gxy_curr ω) (fun i ↦ O_gyy_curr i ω)) 2 P)
    (hGest_cond : P[fun ω ↦ smbHypergradEst C_gyy (k t) (p t ω) (O_fx_curr ω)
        (O_fy_curr ω) (O_gxy_curr ω) (fun i ↦ O_gyy_curr i ω) | ℱ t] =ᵐ[P]
      fun ω ↦ bilevelApproxGrad gx_f gy_f Gxy
        (fun x' y' ↦ neumannPartialSum C_gyy (k t) (Gyy x' y')) (x_curr ω) (y_curr ω))
    (hGest_var : ∫ ω, ‖smbHypergradEst C_gyy (k t) (p t ω) (O_fx_curr ω)
        (O_fy_curr ω) (O_gxy_curr ω) (fun i ↦ O_gyy_curr i ω) -
      bilevelApproxGrad gx_f gy_f Gxy
        (fun x' y' ↦ neumannPartialSum C_gyy (k t) (Gyy x' y')) (x_curr ω) (y_curr ω)‖ ^ 2 ∂P ≤
      smbC1 σ C_fy C_gxy C_gyy (k t))
    (hz_next : z_next =ᵐ[P] fun ω ↦ (1 - γ) • z_curr ω +
      γ • smbHypergradEst C_gyy (k t) (p t ω) (O_fx_curr ω) (O_fy_curr ω)
        (O_gxy_curr ω) (fun i ↦ O_gyy_curr i ω)) :
    ∫ ω, ‖z_next ω - gradF (x_curr ω)‖ ^ 2 ∂P ≤
      (1 - γ / 2) * ∫ ω, ‖z_curr ω - gradF (x_prev ω)‖ ^ 2 ∂P +
        8 * γ * C_gxy ^ 2 * C_fy ^ 2 / lam ^ 2 * (1 - lam / C_gyy) ^ (2 * k t) +
        8 * γ * bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam *
          ∫ ω, ‖y_curr ω - bilevelArgmin g Y (x_curr ω)‖ ^ 2 ∂P +
        γ ^ 2 * smbC1 σ C_fy C_gxy C_gyy (k t) +
        (2 / γ) * bilevelLF L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y ^ 2 *
          ∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P := by
  have hC_gyy : 0 < C_gyy := hlam.trans_le hlamC
  set C₀ := bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam
  set L_F := bilevelLF L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y
  set Bias := C_gxy ^ 2 * C_fy ^ 2 / lam ^ 2 * (1 - lam / C_gyy) ^ (2 * k t)
  have hC₀ : 0 ≤ C₀ := bilevelC0_nonneg _ _ _ _ _ _ _
  have hLF_nn : 0 ≤ L_F := bilevelLF_nonneg _ _ _ _ _ _ _ _
  have hBias : 0 ≤ Bias := by have := sub_nonneg.mpr ((div_le_one hC_gyy).mpr hlamC); positivity
  have hcont_F : Continuous gradF := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_F)
    fun a b ↦ by
      simpa only [dist_eq_norm, Real.coe_toNNReal L_F hLF_nn] using hlip_F a b).continuous
  have hg_prev_L2 := memLp_comp_lipschitz hLF_nn hlip_F hx_prev_L2
  have hg_curr_L2 := memLp_comp_lipschitz hLF_nn hlip_F hx_curr_L2
  let ghat : Ω → Eu[d] := fun ω ↦ bilevelApproxGrad gx_f gy_f Gxy
    (fun x' y' ↦ neumannPartialSum C_gyy (k t) (Gyy x' y')) (x_curr ω) (y_curr ω)
  have hp_m := hx_curr_meas.prodMk hy_curr_meas
  have hgy_m := (continuous_uncurry_of_lipschitz hL_fy hlip_gy_x hlip_gy_y).comp_stronglyMeasurable
    hp_m
  have hGxy_m :=
    (continuous_uncurry_of_lipschitz hL_gxy hlip_Gxy_x hlip_Gxy_y).comp_stronglyMeasurable hp_m
  have hGyy_m :=
    (continuous_uncurry_of_lipschitz hL_gyy hlip_Gyy_x hlip_Gyy_y).comp_stronglyMeasurable hp_m
  have hghat_L2 : MemLp ghat 2 P := memLp_bilevelApproxGrad_neumann (ℱ.le t) (k t) hlam.le hC_gyy
    hGyy_loew hC_fy hC_gxy hgy_m hGxy_m hGyy_m
    (memLp_uncurry_of_lipschitz hL_fx hlip_gx_x hlip_gx_y hx_curr_L2 hy_curr_L2)
  have hghat_m : StronglyMeasurable[ℱ t] ghat :=
    ((continuous_uncurry_of_lipschitz hL_fx hlip_gx_x hlip_gx_y).comp_stronglyMeasurable hp_m).sub
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Eu[d']) (F := Eu[d])).continuous
        |>.comp_stronglyMeasurable (hGxy_m.prodMk ((isBoundedBilinearMap_apply (𝕜 := ℝ)
          (E := Eu[d']) (F := Eu[d'])).continuous.comp_stronglyMeasurable
            (((continuous_neumannPartialSum C_gyy (k t)).comp_stronglyMeasurable hGyy_m).prodMk
              hgy_m))))
  let Ae : Ω → Eu[d] := fun ω ↦
    ((1 - γ) • (z_curr ω - gradF (x_prev ω)) + γ • (ghat ω - gradF (x_curr ω))) -
      (1 - γ) • (gradF (x_curr ω) - gradF (x_prev ω))
  have hAe_L2 : MemLp Ae 2 P := (((hz_curr_L2.sub hg_prev_L2).const_smul (1 - γ)).add
    ((hghat_L2.sub hg_curr_L2).const_smul γ)).sub ((hg_curr_L2.sub hg_prev_L2).const_smul (1 - γ))
  have hAe_m : StronglyMeasurable[ℱ t] Ae :=
    (((hz_curr_meas.sub (hcont_F.comp_stronglyMeasurable hx_prev_meas)).const_smul (1 - γ)).add
      ((hghat_m.sub (hcont_F.comp_stronglyMeasurable hx_curr_meas)).const_smul γ)).sub
      (((hcont_F.comp_stronglyMeasurable hx_curr_meas).sub
        (hcont_F.comp_stronglyMeasurable hx_prev_meas)).const_smul (1 - γ))
  let G : Ω → Eu[d] := fun ω ↦ smbHypergradEst C_gyy (k t) (p t ω) (O_fx_curr ω) (O_fy_curr ω)
    (O_gxy_curr ω) (fun i ↦ O_gyy_curr i ω)
  have hstep1 : ∫ ω, ‖z_next ω - gradF (x_curr ω)‖ ^ 2 ∂P =
      ∫ ω, ‖Ae ω‖ ^ 2 ∂P + γ ^ 2 * ∫ ω, ‖G ω - ghat ω‖ ^ 2 ∂P := by
    have heq : ∫ ω, ‖z_next ω - gradF (x_curr ω)‖ ^ 2 ∂P =
        ∫ ω, ‖Ae ω + γ • (G ω - ghat ω)‖ ^ 2 ∂P :=
      integral_congr_ae (hz_next.mono fun ω hω ↦ congrArg (fun v ↦ ‖v‖ ^ 2) <| by
        rw [hω]
        change (1 - γ) • z_curr ω + γ • G ω - gradF (x_curr ω) =
          Ae ω + γ • (G ω - ghat ω)
        dsimp only [Ae]; simp only [smul_sub, sub_smul, one_smul]; abel)
    rw [heq, integral_sq_add_smul_eq (c := γ) hAe_m hAe_L2 hghat_m hghat_L2 hGest_L2 hGest_cond]
  have hB1 : ∀ ω, ‖ghat ω - bilevelApproxGrad gx_f gy_f Gxy Gyy_inv (x_curr ω) (y_curr ω)‖ ^ 2 ≤
      Bias := fun ω ↦ by
    have hn : ‖ghat ω - bilevelApproxGrad gx_f gy_f Gxy Gyy_inv (x_curr ω) (y_curr ω)‖ ≤
        C_gxy * (lam⁻¹ * (1 - lam / C_gyy) ^ k t) * C_fy := by
      rw [show ghat ω - bilevelApproxGrad gx_f gy_f Gxy Gyy_inv (x_curr ω) (y_curr ω) =
        -(Gxy (x_curr ω) (y_curr ω) ((neumannPartialSum C_gyy (k t) (Gyy (x_curr ω) (y_curr ω)) -
          Gyy_inv (x_curr ω) (y_curr ω)) (gy_f (x_curr ω) (y_curr ω)))) by
        simp only [ghat, bilevelApproxGrad_def, sub_apply, map_sub]; abel, norm_neg]
      have hr := mul_nonneg (inv_nonneg.mpr hlam.le)
        (pow_nonneg (sub_nonneg.mpr ((div_le_one hC_gyy).mpr hlamC)) (k t))
      exact (ContinuousLinearMap.le_opNorm _ _).trans <| (mul_le_mul (hC_gxy _ _)
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (opNorm_neumannPartialSum_sub_inv_le
          (hGyy_loew _ _) hlam hlamC (hGyy_right _ _) (k t)) (hC_fy _ _) (norm_nonneg _) hr))
        (norm_nonneg _) ((norm_nonneg _).trans (hC_gxy (x_curr ω) (y_curr ω)))).trans_eq (by ring)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [mul_pow, mul_pow, mul_pow, inv_pow, ← pow_mul, mul_comm (k t) 2] at hsq
    exact hsq.trans_eq (by dsimp only [Bias]; ring)
  let f1 := fun ω ↦ (1 - γ / 2) * ‖z_curr ω - gradF (x_prev ω)‖ ^ 2
  let f2 := fun ω ↦ 8 * γ * C₀ * ‖y_curr ω - bilevelArgmin g Y (x_curr ω)‖ ^ 2
  let f3 := fun ω ↦ (2 / γ) * L_F ^ 2 * ‖x_curr ω - x_prev ω‖ ^ 2
  have i1 : Integrable f1 P :=
    ((hz_curr_L2.sub hg_prev_L2).integrable_norm_pow (by simp)).const_mul _
  have i2 : Integrable f2 P :=
    ((hy_curr_L2.sub hyStar_curr_L2).integrable_norm_pow (by simp)).const_mul _
  have i3 : Integrable f3 P :=
    ((hx_curr_L2.sub hx_prev_L2).integrable_norm_pow (by simp)).const_mul _
  have hm := integral_mono (hAe_L2.integrable_norm_pow (by simp))
    (((i1.add (integrable_const (8 * γ * Bias))).add i2).add i3) fun ω ↦
      smb_Ae_norm_sq_le hγ_pos hγ_le hC₀ hBias (sq_nonneg _) (hB1 ω) (by
        rw [hgrad_eq, bilevelHypergrad_def]
        exact norm_bilevelApproxGrad_sub_sq_le hlam (hGyy_loew _) (hGyy_right _) (hGyy_left _)
          (hC_fy _) (hC_gxy _) (hlip_gx_y _) (hlip_gy_y _) (hlip_Gxy_y _) (hlip_Gyy_y _) _ _)
        (hlip_F (x_curr ω) (x_prev ω))
  simp only [Pi.add_apply] at hm
  rw [integral_add (f := fun ω ↦ (f1 ω + 8 * γ * Bias) + f2 ω) (g := f3)
      ((i1.add (integrable_const _)).add i2) i3,
    integral_add (f := fun ω ↦ f1 ω + 8 * γ * Bias) (g := f2) (i1.add (integrable_const _)) i2,
    integral_add (f := f1) (g := fun _ ↦ 8 * γ * Bias) i1 (integrable_const _),
    integral_const, probReal_univ, one_smul] at hm
  dsimp only [f1, f2, f3] at hm
  rw [integral_const_mul, integral_const_mul, integral_const_mul] at hm
  linarith only [hstep1, hm, mul_le_mul_of_nonneg_left hGest_var (sq_nonneg γ),
    show 8 * γ * Bias = 8 * γ * C_gxy ^ 2 * C_fy ^ 2 / lam ^ 2 * (1 - lam / C_gyy) ^ (2 * k t) by
      dsimp only [Bias]; ring]

private lemma smb_sum_grad_le {F : Eu[d] → ℝ} {L_F F_star Δ_F η_x : ℝ} {x z : ℕ → Ω → Eu[d]}
    (T : ℕ) (hF_lip : TauCeti.HasLipschitzGrad L_F F gradF) (hF_low : ∀ x', F_star ≤ F x')
    (hΔF : ∫ ω, F (x 0 ω) ∂P - F_star ≤ Δ_F) (hηx_pos : 0 < η_x) (hηxL_F : η_x * L_F ≤ 1 / 2)
    (hx_L2 : ∀ t, MemLp (x t) 2 P) (hz_L2 : ∀ t, MemLp (z t) 2 P)
    (hx_step : ∀ t ω, x (t + 1) ω = x t ω - η_x • z (t + 1) ω) :
    ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P ≤ (2 / η_x) * Δ_F +
      ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖z (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P -
      (1 / 2) * ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖z (t + 1) ω‖ ^ 2 ∂P := by
  set SG := ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P
  set SΔ := ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖z (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P
  set SZ := ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖z (t + 1) ω‖ ^ 2 ∂P
  have hsum_d : (η_x / 2) * SG ≤ (∫ ω, F (x 0 ω) ∂P - ∫ ω, F (x (T + 1) ω) ∂P) +
      (η_x / 2) * SΔ - (η_x / 4) * SZ := by
    have hs := Finset.sum_le_sum (s := Finset.range (T + 1))
      (f := fun t ↦ (η_x / 2) * ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P)
      (g := fun t ↦ ((∫ ω, F (x t ω) ∂P - ∫ ω, F (x (t + 1) ω) ∂P) +
        (η_x / 2) * ∫ ω, ‖z (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P) -
        (η_x / 4) * ∫ ω, ‖z (t + 1) ω‖ ^ 2 ∂P) fun t _ ↦ by
        have hd := integral_sbo_smooth_descent_le hF_lip hηx_pos.le hηxL_F (hx_L2 t) (hz_L2 (t + 1))
          (Eventually.of_forall (hx_step t))
        rw [show ∫ ω, ‖gradF (x t ω) - z (t + 1) ω‖ ^ 2 ∂P =
            ∫ ω, ‖z (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P
          from integral_congr_ae (Eventually.of_forall fun _ ↦ by
            dsimp only; rw [norm_sub_rev])] at hd
        linarith only [hd]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_range_sub' (fun t ↦ ∫ ω, F (x t ω) ∂P) (T + 1)] at hs
    exact hs
  have hF_bd : ∫ ω, F (x 0 ω) ∂P - ∫ ω, F (x (T + 1) ω) ∂P ≤ Δ_F := by
    have hm := integral_mono (integrable_const F_star)
      (integrable_comp_of_hasLipschitzGrad hF_lip (hx_L2 (T + 1))) (fun ω ↦ hF_low (x (T + 1) ω))
    rw [integral_const, probReal_univ, one_smul] at hm; linarith only [hΔF, hm]
  linarith only [mul_le_mul_of_nonneg_left (by linarith only [hsum_d, hF_bd] :
    (η_x / 2) * SG ≤ Δ_F + (η_x / 2) * SΔ - (η_x / 4) * SZ) (by positivity : 0 ≤ 2 / η_x),
    show (2 / η_x) * ((η_x / 2) * SG) = SG by field_simp [hηx_pos.ne'],
    show (2 / η_x) * (Δ_F + (η_x / 2) * SΔ - (η_x / 4) * SZ) =
      (2 / η_x) * Δ_F + SΔ - (1 / 2) * SZ by field_simp [hηx_pos.ne']; ring]

omit [IsProbabilityMeasure P] in
private lemma smb_sum_y_le {lam L_gy L_y σ η_x η_y : ℝ}
    {x : ℕ → Ω → Eu[d]} {y : ℕ → Ω → Eu[d']} {Z : ℕ → ℝ} (T : ℕ)
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hlam : 0 < lam)
    (hηy_pos : 0 < η_y) (hηy_le : η_y ≤ lam / L_gy ^ 2)
    (hconv : ∀ x', StrongConvexOn Y lam (g x'))
    (hdy : ∀ x' y', HasFDerivAt (g x') (innerSL ℝ (gy x' y')) y')
    (hlip_gy_y : ∀ x' y₁ y₂, ‖gy x' y₁ - gy x' y₂‖ ≤ L_gy * ‖y₁ - y₂‖)
    (hy_mem : ∀ t ω, y t ω ∈ Y) (hZ_nn : ∀ t, 0 ≤ Z t)
    (hδ_one : ∀ t : ℕ, ∫ ω, ‖y (t + 1) ω - bilevelArgmin g Y (x (t + 1) ω)‖ ^ 2 ∂P ≤
      (1 - η_y * lam / 2) * ∫ ω, ‖y t ω - bilevelArgmin g Y (x t ω)‖ ^ 2 ∂P +
        (2 * η_y ^ 2 * σ ^ 2 + (4 * L_y ^ 2 * η_x ^ 2 / (η_y * lam)) * Z t)) :
    let δ : ℕ → ℝ := fun t ↦ ∫ ω, ‖y t ω - bilevelArgmin g Y (x t ω)‖ ^ 2 ∂P
    let Y_bd : ℝ := (2 / (η_y * lam)) * δ 0 + (4 * η_y * σ ^ 2 / lam) * ((T : ℝ) + 1) +
      (8 * L_y ^ 2 * η_x ^ 2 / (η_y ^ 2 * lam ^ 2)) * ∑ t ∈ Finset.range (T + 1), Z t
    (∑ t ∈ Finset.range (T + 1), δ t ≤ Y_bd) ∧ (∑ t ∈ Finset.range (T + 1), δ (t + 1) ≤ Y_bd) := by
  intro δ Y_bd
  have hδ_nn : ∀ n, 0 ≤ δ n := fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hY_sum_eq : δ 0 / (η_y * lam / 2) + (1 / (η_y * lam / 2)) * ∑ t ∈ Finset.range (T + 1),
      (2 * η_y ^ 2 * σ ^ 2 + (4 * L_y ^ 2 * η_x ^ 2 / (η_y * lam)) * Z t) = Y_bd := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, Nat.cast_add, Nat.cast_one]
    dsimp only [Y_bd]; field_simp [hηy_pos.ne', hlam.ne']; ring
  refine ⟨(sum_le_of_one_step_geom_decay (half_pos (mul_pos hηy_pos hlam)) (hδ_nn (T + 1))
    fun t _ ↦ hδ_one t).trans_eq hY_sum_eq, ?_⟩
  by_cases hsub : Y.Subsingleton
  · have hδ0 : ∀ n, δ n = 0 := fun n ↦ by
      have hpt : ∀ ω, ‖y n ω - bilevelArgmin g Y (x n ω)‖ ^ 2 = 0 := fun ω ↦ by
        rw [hsub (hy_mem n ω) (bilevelArgmin_stronglyConvex hYne hYcl hlam hconv
          (fun x' ↦ (continuous_iff_continuousAt.2 fun y' ↦ (hdy x' y').continuousAt).continuousOn)
          (x n ω)).1.1, sub_self, norm_zero, zero_pow two_ne_zero]
      simp [δ, hpt]
    have := hδ_nn 0; have := Finset.sum_nonneg fun t (_ : t ∈ Finset.range (T + 1)) ↦ hZ_nn t
    simpa only [hδ0, Finset.sum_const_zero] using (by positivity : 0 ≤ Y_bd)
  · have hlam_le_Lgy : lam ≤ L_gy := lam_le_Lf_of_strongConcave_nontrivial
      (f := fun x' y' ↦ -g x' y') (gy := fun x' y' ↦ -gy x' y') hsub (fun x' ↦ (hconv x').neg)
      (fun x' y' ↦ ((hdy x' y').neg).congr_fderiv (by rw [map_neg]))
      (fun x' a b ↦ by simpa only [neg_sub_neg, norm_sub_rev] using hlip_gy_y x' a b)
    have hLgy_pos : 0 < L_gy := hlam.trans_le hlam_le_Lgy
    have h1 : η_y * lam ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right hηy_le hlam.le
      have hdiv : lam / L_gy ^ 2 * lam = (lam / L_gy) ^ 2 := by ring
      nlinarith [(div_le_one hLgy_pos).mpr hlam_le_Lgy, div_nonneg hlam.le hLgy_pos.le]
    exact (sum_succ_le_of_one_step_geom_decay (half_pos (mul_pos hηy_pos hlam))
      (by linarith only [h1]) (hδ_nn 0) (hδ_nn (T + 1)) fun t _ ↦ hδ_one t).trans_eq hY_sum_eq

/-- **Theorem 5 (`thm:5`)**: Non-convex stochastic bilevel convergence of Algorithm 4 (SMB).
Under Assumption 5 and the repaired constant-`k` step-size and horizon conditions, SMB achieves
average expected squared hypergradient norm `≤ ε ^ 2` (and `IsEpsStationary` on the uniform
iterate distribution) and average tracking error `E[Δ_{z,t} + C₀ * δ_{y,t}] ≤ 5 * ε ^ 2`. -/
theorem smb_convergence (T : ℕ)
    {L_fx L_fy L_gy L_gxy L_gyy C_fy C_gxy lam C_gyy L_y σ F_star Δ_F β η_x η_y γ ε : ℝ}
    {k : ℕ → ℕ} {p : ℕ → Ω → ℕ} {x z O_fx : ℕ → Ω → Eu[d]} {y O_fy O_gy : ℕ → Ω → Eu[d']}
    {O_gxy : ℕ → Ω → (Eu[d'] →L[ℝ] Eu[d])} {O_gyy : ℕ → ℕ → Ω → (Eu[d'] →L[ℝ] Eu[d'])}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    (hlam : 0 < lam) (hlamC : lam ≤ C_gyy) (hL_fx : 0 ≤ L_fx) (hL_fy : 0 ≤ L_fy) (hL_gy : 0 ≤ L_gy)
    (hL_gxy : 0 ≤ L_gxy) (hL_gyy : 0 ≤ L_gyy) (hLy_def : L_y = L_gy / lam)
    (hconv : ∀ x', StrongConvexOn Y lam (g x'))
    (hdy : ∀ x' y', HasFDerivAt (g x') (innerSL ℝ (gy x' y')) y')
    (hGyy_loew : ∀ x' y', IsLoewnerBounds (Gyy x' y') lam C_gyy)
    (hGyy_right : ∀ x' y', (Gyy x' y').comp (Gyy_inv x' y') = 1)
    (hGyy_left : ∀ x' y', (Gyy_inv x' y').comp (Gyy x' y') = 1)
    (hC_fy : ∀ x' y', ‖gy_f x' y'‖ ≤ C_fy) (hC_gxy : ∀ x' y', ‖Gxy x' y'‖ ≤ C_gxy)
    (hlip_gx_x : ∀ x₁ x₂ y', ‖gx_f x₁ y' - gx_f x₂ y'‖ ≤ L_fx * ‖x₁ - x₂‖)
    (hlip_gx_y : ∀ x' y₁ y₂, ‖gx_f x' y₁ - gx_f x' y₂‖ ≤ L_fx * ‖y₁ - y₂‖)
    (hlip_gyf_x : ∀ x₁ x₂ y', ‖gy_f x₁ y' - gy_f x₂ y'‖ ≤ L_fy * ‖x₁ - x₂‖)
    (hlip_gyf_y : ∀ x' y₁ y₂, ‖gy_f x' y₁ - gy_f x' y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hlip_gy_x : ∀ x₁ x₂ y', ‖gy x₁ y' - gy x₂ y'‖ ≤ L_gy * ‖x₁ - x₂‖)
    (hlip_gy_y : ∀ x' y₁ y₂, ‖gy x' y₁ - gy x' y₂‖ ≤ L_gy * ‖y₁ - y₂‖)
    (hlip_Gxy_x : ∀ x₁ x₂ y', ‖Gxy x₁ y' - Gxy x₂ y'‖ ≤ L_gxy * ‖x₁ - x₂‖)
    (hlip_Gxy_y : ∀ x' y₁ y₂, ‖Gxy x' y₁ - Gxy x' y₂‖ ≤ L_gxy * ‖y₁ - y₂‖)
    (hlip_Gyy_x : ∀ x₁ x₂ y', ‖Gyy x₁ y' - Gyy x₂ y'‖ ≤ L_gyy * ‖x₁ - x₂‖)
    (hlip_Gyy_y : ∀ x' y₁ y₂, ‖Gyy x' y₁ - Gyy x' y₂‖ ≤ L_gyy * ‖y₁ - y₂‖)
    (hgrad_eq : ∀ x', gradF x' = bilevelHypergrad gx_f gy_f Gxy Gyy_inv (bilevelArgmin g Y) x')
    (hF_lip : TauCeti.HasLipschitzGrad (bilevelLF L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y)
      (fun x' ↦ f x' (bilevelArgmin g Y x')) gradF)
    (hF_low : ∀ x', F_star ≤ f x' (bilevelArgmin g Y x'))
    (hΔF : ∫ ω, f (x 0 ω) (bilevelArgmin g Y (x 0 ω)) ∂P - F_star ≤ Δ_F) (hy0_mem : ∀ ω, y 0 ω ∈ Y)
    (hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t)) (hz_meas : ∀ t, StronglyMeasurable[ℱ t] (z t))
    (hy_meas : ∀ t, StronglyMeasurable[ℱ t] (y t))
    (hx_L2 : ∀ t, MemLp (x t) 2 P) (hz_L2 : ∀ t, MemLp (z t) 2 P) (hy_L2 : ∀ t, MemLp (y t) 2 P)
    (hor : IsFilteredBilevelOracle P ℱ gx_f gy_f gy Gxy Gyy C_gyy k p x O_fx y O_fy O_gy
      O_gxy O_gyy σ)
    (hseq : ∀ t ω, (x t ω, z t ω, y t ω) = smbSeq Y (x 0 ω) (z 0 ω) (y 0 ω) β η_x η_y C_gyy k
      (fun n ↦ p n ω) (fun n ↦ O_fx n ω) (fun n ↦ O_fy n ω) (fun n ↦ O_gy n ω)
      (fun n ↦ O_gxy n ω) (fun n i ↦ O_gyy n i ω) t)
    (hε : 0 < ε) (hk_const : ∃ k₀ : ℕ, (∀ t, k t = k₀) ∧
      (C_gyy / (2 * lam)) * Real.log (64 * C_gxy ^ 2 * C_fy ^ 2 / (lam ^ 2 * ε ^ 2)) ≤ (k₀ : ℝ))
    (hβ : 1 - β = γ) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2)
    (hγ_eps : ∀ t, γ ≤ ε ^ 2 / (20 * smbC1 σ C_fy C_gxy C_gyy (k t)))
    (hηy_pos : 0 < η_y) (hηy_le : η_y ≤ lam / L_gy ^ 2)
    (hηy_eps : η_y ≤ lam * ε ^ 2 / (640 * bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam * σ ^ 2))
    (hηx_pos : 0 < η_x) (hηx_le1 : η_x ≤ η_y * lam /
      (32 * Real.sqrt (bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam) * L_y))
    (hηx_le2 : η_x ≤ γ / (8 * bilevelLF L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y))
    (hηx_le3 : η_x ≤ 1 / (2 * bilevelLF L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y))
    (hT1 : 20 * Δ_F / (η_x * ε ^ 2) ≤ (T : ℝ) + 1)
    (hT2 : 20 * (∫ ω, ‖z 1 ω - gradF (x 0 ω)‖ ^ 2 ∂P) / (γ * ε ^ 2) ≤ (T : ℝ) + 1)
    (hT3 : 320 * bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam *
      (∫ ω, ‖y 0 ω - bilevelArgmin g Y (x 0 ω)‖ ^ 2 ∂P) / (η_y * lam * ε ^ 2) ≤ (T : ℝ) + 1) :
    (((T : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P ≤ ε ^ 2) ∧
      (((T : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1),
        (∫ ω, ‖z (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P +
          bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam *
            ∫ ω, ‖y t ω - bilevelArgmin g Y (x t ω)‖ ^ 2 ∂P) ≤ 5 * ε ^ 2) ∧
      (((T : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, ‖z (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P ≤ 5 * ε ^ 2) ∧
      IsEpsStationary (P.prod (uniformFinMeasure (T + 1) (Nat.succ_pos T))) gradF
        (fun q : Ω × Fin (T + 1) ↦ x q.2.1 q.1) ε := by
  obtain ⟨k₀, hk_eq, hk₀_lb⟩ := hk_const
  set C₀ := bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam
  set L_F := bilevelLF L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y
  set C₁ := smbC1 σ C_fy C_gxy C_gyy k₀
  have hC₀ : 0 ≤ C₀ := bilevelC0_nonneg _ _ _ _ _ _ _
  have hLF_nn : 0 ≤ L_F := bilevelLF_nonneg _ _ _ _ _ _ _ _
  have hηxL_F : η_x * L_F ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hLF_nn with h0 | hpos
    · rw [← h0, mul_zero]; norm_num
    · rw [le_div_iff₀ (by positivity)] at hηx_le3; linarith only [hηx_le3]
  have hstep : ∀ t ω, x (t + 1) ω = x t ω - η_x • z (t + 1) ω ∧
      z (t + 1) ω = (1 - γ) • z t ω + γ • smbHypergradEst C_gyy (k t) (p t ω) (O_fx t ω)
        (O_fy t ω) (O_gxy t ω) (fun i ↦ O_gyy t i ω) ∧
      y (t + 1) ω = Optimization.metricProj Y (y t ω - η_y • O_gy t ω) := fun t ω ↦ by
    have h := hseq (t + 1) ω; rw [smbSeq_succ, ← hseq t ω] at h; simp only [Prod.mk.injEq] at h
    exact ⟨by rw [h.1, h.2.1], by rw [h.2.1, hβ, show β = 1 - γ by linarith only [hβ]], h.2.2⟩
  have hy_mem : ∀ t ω, y t ω ∈ Y := fun t ω ↦ by
    induction t with
    | zero => exact hy0_mem ω
    | succ n _ => rw [(hstep n ω).2.2]; exact Optimization.metricProj_mem hYne hYcl hYconv _
  let Z := fun t ↦ ∫ ω, ‖z (t + 1) ω‖ ^ 2 ∂P
  let Δ := fun t ↦ ∫ ω, ‖z (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P
  let δ := fun t ↦ ∫ ω, ‖y t ω - bilevelArgmin g Y (x t ω)‖ ^ 2 ∂P
  have hZ_nn : ∀ t, 0 ≤ Z t := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hδ_nn : ∀ t, 0 ≤ δ t := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hxdiff : ∀ t, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ 2 ∂P = η_x ^ 2 * Z t := fun t ↦ by
    rw [show (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ 2) = fun ω ↦ η_x ^ 2 * ‖z (t + 1) ω‖ ^ 2 from
      funext fun ω ↦ by rw [(hstep t ω).1, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs], integral_const_mul]
  have hG_sum := smb_sum_grad_le T hF_lip hF_low hΔF hηx_pos hηxL_F hx_L2 hz_L2 fun t ω ↦
    (hstep t ω).1
  obtain ⟨hδ_sum, hδn_sum⟩ := smb_sum_y_le (L_y := L_y) (σ := σ) (η_x := η_x) (Z := Z) T hYne hYcl
    hlam hηy_pos hηy_le hconv hdy hlip_gy_y hy_mem hZ_nn fun t ↦ by
      have hr := integral_sbo_y_recursion_le hYne hYcl hYconv hlam hL_gy hηy_pos hηy_le hconv hdy
        hlip_gy_x hlip_gy_y (hx_meas t) (hy_meas t) (hx_L2 t) (hx_L2 (t + 1)) (hy_L2 t)
        (hor.2.2 t).2.2.1 (hy_mem t) (hor.2.2 t).2.2.2.2.2.2.2.2.1 (hor.integral_sq_sub_gy_le t)
        (Eventually.of_forall fun ω ↦ (hstep t ω).2.2)
      rw [hxdiff t, ← hLy_def] at hr; exact hr.trans_eq (by ring)
  set B_const := 8 * γ * C_gxy ^ 2 * C_fy ^ 2 / lam ^ 2 * (1 - lam / C_gyy) ^ (2 * k₀)
  have hΔ_sum := smb_sum_delta_var_le (Δ := Δ) (δ := δ) (Z := Z) (C₀ := C₀) (C₁ := C₁)
    (L_F := L_F) (η_x := η_x) (B_const := B_const) (ε := ε) T hγ_pos
    (integral_nonneg fun _ ↦ sq_nonneg _) (fun t ↦ by
      have hp_m := (hx_meas (t + 1)).prodMk (hy_meas (t + 1))
      have hv := integral_smb_var_step_le (t := t + 1) hγ_pos hγ_le hlam hlamC
        hL_fx hL_fy hL_gxy hL_gyy hGyy_loew hGyy_right hGyy_left hC_fy hC_gxy
        hlip_gx_x hlip_gx_y hlip_gyf_x hlip_gyf_y hlip_Gxy_x hlip_Gxy_y hlip_Gyy_x hlip_Gyy_y
        hgrad_eq hF_lip.2.2 ((hx_meas t).mono (ℱ.mono (Nat.le_succ t)))
        (hx_meas (t + 1)) (hz_meas (t + 1)) (hy_meas (t + 1))
        (hx_L2 t) (hx_L2 (t + 1)) (hz_L2 (t + 1)) (hy_L2 (t + 1))
        (memLp_argmaxMap_stronglyConcave hYne hYcl hlam hL_gy (fun x' ↦ (hconv x').neg)
          (fun x' y' ↦ ((hdy x' y').neg).congr_fderiv (by rw [map_neg]))
          (fun a b y' ↦ by simpa only [neg_sub_neg, norm_sub_rev] using hlip_gy_x a b y')
          (hx_L2 (t + 1)))
        (hor.2.2 (t + 1)).2.2.2.2.1 (hor.condExp_hypergradEst (t + 1))
        (hor.integral_hypergradEst_sq_sub_le (t + 1) hlam.le hGyy_loew hC_fy hC_gxy
          ((continuous_uncurry_of_lipschitz hL_fy hlip_gyf_x hlip_gyf_y).comp_stronglyMeasurable
            hp_m)
          ((continuous_uncurry_of_lipschitz hL_gxy hlip_Gxy_x hlip_Gxy_y).comp_stronglyMeasurable
            hp_m)
          ((continuous_uncurry_of_lipschitz hL_gyy hlip_Gyy_x hlip_Gyy_y).comp_stronglyMeasurable
            hp_m)
          (memLp_uncurry_of_lipschitz hL_fx hlip_gx_x hlip_gx_y (hx_L2 (t + 1)) (hy_L2 (t + 1)))
          (memLp_uncurry_of_lipschitz hL_fy hlip_gyf_x hlip_gyf_y (hx_L2 (t + 1)) (hy_L2 (t + 1))))
        (Eventually.of_forall fun ω ↦ (hstep (t + 1) ω).2.1)
      rw [hxdiff t, hk_eq (t + 1)] at hv
      linarith only [hv, show (2 / γ) * L_F ^ 2 * (η_x ^ 2 * Z t) =
        (2 / γ) * L_F ^ 2 * η_x ^ 2 * Z t by ring]) (by
      rw [show (2 / γ) * B_const =
          16 * C_gxy ^ 2 * C_fy ^ 2 / lam ^ 2 * (1 - lam / C_gyy) ^ (2 * k₀) by
        dsimp only [B_const]; field_simp [hγ_pos.ne']; ring]
      exact smb_neumann_bias_le hlam hlamC hε hk₀_lb)
  have hgF_L2 : ∀ t, MemLp (fun ω ↦ gradF (x t ω)) 2 P := fun t ↦
    memLp_comp_lipschitz hLF_nn hF_lip.2.2 (hx_L2 t)
  have hZ_le : ∑ t ∈ Finset.range (T + 1), Z t ≤ 2 * ∑ t ∈ Finset.range (T + 1), Δ t +
      2 * ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ ↦ integral_norm_sq_le_two_mul_add (hz_L2 (t + 1)) (hgF_L2 t)
  obtain ⟨h1, h2, h3⟩ := smb_combine_bounds hC₀ hlam hor.1 hηx_pos hηy_pos hγ_pos hε
    (by positivity : 0 < (T : ℝ) + 1) (Finset.sum_nonneg fun t _ ↦ hδ_nn t)
    (Finset.sum_nonneg fun t _ ↦ hZ_nn t) hG_sum hΔ_sum hδ_sum hδn_sum hZ_le
    (by dsimp only [C₁]; rw [← hk_eq 0]; exact hγ_eps 0) hηy_eps hηx_le1 hηx_le2 hT1 hT2 hT3
  rw [Finset.mul_sum, ← Finset.sum_add_distrib] at h2
  exact ⟨h1, h2, h3, isEpsStationary_uniform_of_avg_sq_le hε.le (fun t _ ↦ hgF_L2 t) h1⟩

end Convergence

/-- **Remark (`line 1662`)**: Total stochastic oracle complexity bound `O(∑_t k_t) = Õ(1 / ε ^ 4)`
when `k t ≤ K_log` and `(T : ℝ) + 1 ≤ c_T / ε ^ 4`. -/
theorem smb_oracle_complexity_scaling {T : ℕ} {k : ℕ → ℕ} {K_log c_T ε : ℝ}
    (hK : 0 ≤ K_log) (hk : ∀ t ∈ Finset.range (T + 1), (k t : ℝ) ≤ K_log)
    (hT : (T : ℝ) + 1 ≤ c_T / ε ^ 4) :
    ∑ t ∈ Finset.range (T + 1), (k t : ℝ) ≤ (c_T * K_log) / ε ^ 4 :=
  ((Finset.sum_le_sum hk).trans_eq (by simp [Nat.cast_add, Nat.cast_one])).trans <|
    (mul_le_mul_of_nonneg_right hT hK).trans_eq (by ring)


end Papers.arxiv_2104_14840
