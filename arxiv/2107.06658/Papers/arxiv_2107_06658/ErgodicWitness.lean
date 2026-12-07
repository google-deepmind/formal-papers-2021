module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06658.Defs

import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Papers.arxiv_2107_06658.HolderFlow
import TauCeti.Topology.MetricSpace.Holder

/-!
# Intended-Domain Non-Vacuity Witness for Ergodic Learning Theory (`arXiv:2107.06658`)

Constructs an explicit intended-domain witness inhabiting all hypotheses of Lemma 8.1
(`\label{lem:1}`), Lemma 8.2 (`\label{lem:2}`), and Theorem 5.2 (`\label{t:erge}`) of Matthew E.
Levine and Andrew M. Stuart, *A Framework for Machine Learning of Model Error in Dynamical Systems*
(`arXiv:2107.06658v3`):

Uniform unit-speed planar rotation `Φ_t(x₀, x₁) = (cos t x₀ - sin t x₁, sin t x₀ + cos t x₁)` on
the compact unit-circle attractor `𝒜 = S¹ ⊆ ℝ²` with normalized arc-length Haar measure `μ` pushed
forward from `AddCircle (2π)`, paired with dictionary basis `f₀(x) = x` (`p = 1`) and
`m†(x) = 2 • x`, simultaneously satisfying:
* non-trivial flow action (`Φ_π(1, 0) ≠ (1, 0)`),
* `IsErgodicFlowCLTLIL Φ 𝒜 μ` (including `MeasureTheory.IsErgodicSemiflow`, CLT, and LIL), and
* `IsHolderInvertibleBasis μ f mDag` (with `popGram μ f = 1` and `m† ∈ C¹`).

## Main declarations

* `Papers.arxiv_2107_06658.witness_ergodic_learning_theory`: intended-domain non-vacuity
  witness on planar rotation over `S¹ ⊆ ℝ²`.

## Source correspondence

Supports the non-vacuity of Section 5.2 (`\label{asp:1}`, `\label{asp:2}`, `\label{t:erge}`) and
Section 8.1 / Appendix (`\label{lem:1}`, `\label{lem:2}`) in
`main.tex` (`arXiv:2107.06658v3`).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_06658

section Witness

private abbrev TwoPiCircle := AddCircle (2 * Real.pi)

private def circleEmbed (θ : TwoPiCircle) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos_periodic.lift θ, Real.sin_periodic.lift θ]

private lemma continuous_circleEmbed : Continuous circleEmbed := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_cos.quotient_liftOn' _
  · exact Real.continuous_sin.quotient_liftOn' _

private lemma norm_circleEmbed (θ : TwoPiCircle) : ‖circleEmbed θ‖ = 1 := by
  induction θ using QuotientAddGroup.induction_on with | H t =>
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [circleEmbed, Function.Periodic.lift_coe, Real.cos_sq_add_sin_sq]

private lemma circleEmbed_mem_sphere (θ : TwoPiCircle) :
    circleEmbed θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  simp [norm_circleEmbed]

private def planarRotFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t x := WithLp.toLp 2
    ![Real.cos t * x.ofLp 0 - Real.sin t * x.ofLp 1,
      Real.sin t * x.ofLp 0 + Real.cos t * x.ofLp 1]
  cont' := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    have hx0 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2.ofLp 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
    have hx1 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2.ofLp 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd
    fin_cases i <;> dsimp
    · exact (Real.continuous_cos.comp continuous_fst).mul hx0 |>.sub
        ((Real.continuous_sin.comp continuous_fst).mul hx1)
    · exact (Real.continuous_sin.comp continuous_fst).mul hx0 |>.add
        ((Real.continuous_cos.comp continuous_fst).mul hx1)
  map_add' t₁ t₂ x := by
    ext i
    fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring
  map_zero' x := by
    ext i
    fin_cases i <;> simp

private lemma planarRotFlow_circleEmbed (t : ℝ) (θ : TwoPiCircle) :
    planarRotFlow t (circleEmbed θ) = circleEmbed ((t : TwoPiCircle) + θ) := by
  induction θ using QuotientAddGroup.induction_on with | H s =>
  have hadd : ((t : TwoPiCircle) + (s : TwoPiCircle)) = ((t + s : ℝ) : TwoPiCircle) := rfl
  rw [hadd]
  ext i
  fin_cases i <;>
    simp only [planarRotFlow, circleEmbed, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Function.Periodic.lift_coe, Real.cos_add, Real.sin_add]

private lemma norm_planarRotFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarRotFlow t x‖ = ‖x‖ := by
  have hsq : ‖planarRotFlow t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [planarRotFlow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    calc
      (Real.cos t * x.ofLp 0 - Real.sin t * x.ofLp 1) ^ 2 +
          (Real.sin t * x.ofLp 0 + Real.cos t * x.ofLp 1) ^ 2
          = (Real.cos t ^ 2 + Real.sin t ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by ring
      _ = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  nlinarith [norm_nonneg (planarRotFlow t x), norm_nonneg x]

/-- **Intended-domain non-vacuity witness for Lemma 8.1, Lemma 8.2, and Theorem 5.2**:
on `EuclideanSpace ℝ (Fin 2)` (`d = 2, p = 1`), the genuine non-constant planar harmonic rotation
flow `Φ_t(x₀, x₁) = (cos t x₀ - sin t x₁, sin t x₀ + cos t x₁)` on the compact unit-circle
attractor `𝒜 = S¹ = Metric.sphere 0 1` with normalized arc-length Haar measure `μ` pushed forward
from `AddCircle (2π)`, dictionary basis `f₀(x) = x`, and target `m†(x) = 2 • x` simultaneously
satisfies `IsErgodicFlowCLTLIL Φ 𝒜 μ`, `IsHolderInvertibleBasis μ f mDag`, non-trivial flow action
(`Φ_π(1, 0) ≠ (1, 0)`), and invertible Gram matrix `popGram μ f = 1`. -/
theorem witness_ergodic_learning_theory :
    ∃ (Φ : Flow ℝ (EuclideanSpace ℝ (Fin 2)))
      (𝒜 : Set (EuclideanSpace ℝ (Fin 2)))
      (μ : Measure (EuclideanSpace ℝ (Fin 2)))
      (f : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (mDag : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∃ x ∈ 𝒜, Φ Real.pi x ≠ x) ∧
      IsErgodicFlowCLTLIL Φ 𝒜 μ ∧
      IsHolderInvertibleBasis μ f mDag := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let haar : Measure TwoPiCircle := AddCircle.haarAddCircle
  let Φ := planarRotFlow
  let 𝒜 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := haar.map circleEmbed
  let f : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
  let mDag : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ) • x
  have hμ_prob : IsProbabilityMeasure μ := by
    have _ : AEMeasurable circleEmbed haar := continuous_circleEmbed.measurable.aemeasurable
    infer_instance
  have hmove : ∃ x ∈ 𝒜, Φ Real.pi x ≠ x := by
    refine ⟨circleEmbed (0 : TwoPiCircle), circleEmbed_mem_sphere (0 : TwoPiCircle), ?_⟩
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    have hlift0 : Real.cos_periodic.lift (0 : TwoPiCircle) = 1 := by
      change Real.cos_periodic.lift ((0 : ℝ) : TwoPiCircle) = 1
      rw [Function.Periodic.lift_coe, Real.cos_zero]
    have hsin0 : Real.sin_periodic.lift (0 : TwoPiCircle) = 0 := by
      change Real.sin_periodic.lift ((0 : ℝ) : TwoPiCircle) = 0
      rw [Function.Periodic.lift_coe, Real.sin_zero]
    simp only [Φ, planarRotFlow, circleEmbed, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hlift0, hsin0, Real.cos_pi, Real.sin_pi] at h0
    linarith
  have h𝒜_inv : ∀ x ∈ 𝒜, ∀ t ≥ (0 : ℝ), Φ t x ∈ 𝒜 := by
    intro x hx t _
    simp only [𝒜, Metric.mem_sphere, dist_zero_right] at hx ⊢
    rw [norm_planarRotFlow, hx]
  have hμ_compl : μ 𝒜ᶜ = 0 := by
    have hmeas_compl : MeasurableSet (𝒜ᶜ) :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).isClosed.measurableSet.compl
    rw [Measure.map_apply continuous_circleEmbed.measurable hmeas_compl]
    have hpre : circleEmbed ⁻¹' 𝒜ᶜ = ∅ := by
      ext θ
      simp [𝒜, norm_circleEmbed]
    simp [hpre]
  have hmp : ∀ t ≥ (0 : ℝ), MeasurePreserving (Φ t) μ μ := by
    intro t _
    have hΦ_meas : Measurable (Φ t) :=
      (Φ.continuous continuous_const continuous_id).measurable
    refine ⟨hΦ_meas, ?_⟩
    dsimp [μ]
    rw [Measure.map_map hΦ_meas continuous_circleEmbed.measurable]
    have hcomp : Φ t ∘ circleEmbed =
        circleEmbed ∘ (fun θ : TwoPiCircle ↦ (t : TwoPiCircle) + θ) :=
      funext (planarRotFlow_circleEmbed t)
    rw [hcomp, ← Measure.map_map continuous_circleEmbed.measurable
      (measurable_const_add (t : TwoPiCircle)), map_add_left_eq_self haar (t : TwoPiCircle)]
  have herg_semi : MeasureTheory.IsErgodicSemiflow (fun t x ↦ Φ t x) μ := by
    rw [isErgodicSemiflow_iff]
    intro A hA_meas hA_inv
    rcases (circleEmbed ⁻¹' A).eq_empty_or_nonempty with hempty | ⟨θ₀, hθ₀⟩
    · left
      rw [Measure.map_apply continuous_circleEmbed.measurable hA_meas, hempty, measure_empty]
    · right
      have hfull : circleEmbed ⁻¹' A = Set.univ := by
        ext θ
        refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (θ₀ - θ)
        let t : ℝ := Int.fract (r / (2 * Real.pi)) * (2 * Real.pi)
        have ht : 0 ≤ t := (Int.fract_div_mul_self_mem_Ico (2 * Real.pi) r Real.two_pi_pos).1
        have hdecomp : t + ⌊r / (2 * Real.pi)⌋ • (2 * Real.pi) = r :=
          Int.fract_div_mul_self_add_zsmul_eq (2 * Real.pi) r Real.two_pi_pos.ne'
        have hcoe : (t : TwoPiCircle) = (r : TwoPiCircle) := by
          have h0 : ((2 * Real.pi : ℝ) : TwoPiCircle) = 0 := AddCircle.coe_period (2 * Real.pi)
          have hmk : (r : TwoPiCircle) =
              (t : TwoPiCircle) +
                ⌊r / (2 * Real.pi)⌋ • ((2 * Real.pi : ℝ) : TwoPiCircle) := by
            conv_lhs => rw [← hdecomp]
            rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul]
          rw [h0, smul_zero, add_zero] at hmk
          exact hmk.symm
        have hrot : Φ t (circleEmbed θ) = circleEmbed θ₀ := by
          change planarRotFlow t (circleEmbed θ) = circleEmbed θ₀
          rw [planarRotFlow_circleEmbed, hcoe]
          have hmk : (r : TwoPiCircle) = θ₀ - θ := hr
          rw [hmk, sub_add_cancel]
        have hmem : Φ t (circleEmbed θ) ∈ A := hrot ▸ hθ₀
        have hpre : circleEmbed θ ∈ Φ t ⁻¹' A := hmem
        rwa [hA_inv t ht] at hpre
      rw [Measure.map_apply continuous_circleEmbed.measurable hA_meas.compl]
      have hpre_compl : circleEmbed ⁻¹' Aᶜ = ∅ := by
        rw [Set.preimage_compl, hfull, Set.compl_univ]
      rw [hpre_compl, measure_empty]
  have hcentered_bound : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous φ →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (θ : TwoPiCircle) {T : ℝ}, 0 < T →
        |centeredTimeAvg μ Φ φ T (circleEmbed θ)| ≤ K / T := by
    intro φ hφ
    obtain ⟨M₀, hM₀⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn
        hφ.continuousOn
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right M₀ 0
    have hM : ∀ θ : TwoPiCircle, |φ (circleEmbed θ)| ≤ M := fun θ ↦ by
      have h1 : ‖φ (circleEmbed θ)‖ ≤ M₀ := hM₀ (circleEmbed θ) (circleEmbed_mem_sphere θ)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left M₀ 0)
    refine ⟨4 * Real.pi * M, by positivity, fun θ {T} hT ↦ ?_⟩
    let g : TwoPiCircle → ℝ := fun ψ ↦ φ (circleEmbed ψ)
    have hg_cont : Continuous g := hφ.comp continuous_circleEmbed
    let G : ℝ → ℝ := fun s ↦ g ((s : TwoPiCircle) + θ)
    have hG_cont : Continuous G :=
      hg_cont.comp ((AddCircle.continuous_mk' (2 * Real.pi)).add continuous_const)
    have hG_per : Function.Periodic G (2 * Real.pi) := fun s ↦ by
      dsimp [G]
      have hcast : ((s + 2 * Real.pi : ℝ) : TwoPiCircle) = (s : TwoPiCircle) :=
        AddCircle.coe_add_period (2 * Real.pi) s
      change g (((s + 2 * Real.pi : ℝ) : TwoPiCircle) + θ) = g ((s : TwoPiCircle) + θ)
      rw [hcast]
    have hG_bound : ∀ s : ℝ, |G s| ≤ M := fun s ↦ hM _
    have hμ_int : ∫ y, φ y ∂μ = ∫ ψ, g ψ ∂haar :=
      integral_map continuous_circleEmbed.measurable.aemeasurable hφ.aestronglyMeasurable
    have hperiod_int : ∫ s in (0 : ℝ)..(2 * Real.pi), G s = (2 * Real.pi) * ∫ y, φ y ∂μ := by
      have hhaar_eq : ∫ ψ, g ψ ∂haar = (2 * Real.pi)⁻¹ * ∫ ψ : TwoPiCircle, g ψ := by
        simpa [haar, smul_eq_mul] using
          (AddCircle.integral_haarAddCircle (T := 2 * Real.pi) (f := g))
      have htrans : (∫ ψ : TwoPiCircle, g (ψ + θ)) = ∫ ψ : TwoPiCircle, g ψ :=
        integral_add_right_eq_self g θ
      have hpre : ∫ s in (0 : ℝ)..(0 + 2 * Real.pi), g ((s : TwoPiCircle) + θ) =
          ∫ ψ : TwoPiCircle, g (ψ + θ) :=
        AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun ψ ↦ g (ψ + θ))
      rw [zero_add] at hpre
      change ∫ s in (0 : ℝ)..(2 * Real.pi), g ((s : TwoPiCircle) + θ) = _
      rw [hpre, htrans, hμ_int, hhaar_eq]
      field_simp [Real.two_pi_pos.ne']
    have hint_rem : |(∫ s in (0 : ℝ)..T, G s) - T * ∫ y, φ y ∂μ| ≤ 4 * Real.pi * M := by
      let P : ℝ := 2 * Real.pi
      have hP : 0 < P := Real.two_pi_pos
      let k : ℤ := ⌊T / P⌋
      let r : ℝ := Int.fract (T / P) * P
      have hr_mem : r ∈ Set.Ico 0 P := Int.fract_div_mul_self_mem_Ico P T hP
      have hT_decomp : r + k • P = T := Int.fract_div_mul_self_add_zsmul_eq P T hP.ne'
      have hG_int : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b ↦
        hG_cont.intervalIntegrable a b
      have hsplit : ∫ s in (0 : ℝ)..T, G s =
          (∫ s in (0 : ℝ)..r, G s) + (k : ℝ) * (P * ∫ y, φ y ∂μ) := by
        conv_lhs => rw [← hT_decomp]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hG_int 0 r) (hG_int r (r + k • P)),
          hG_per.intervalIntegral_add_zsmul_eq k r hG_int,
          hG_per.intervalIntegral_add_eq r 0, zero_add]
        dsimp [P]
        rw [hperiod_int, zsmul_eq_mul]
      have h1 : |∫ s in (0 : ℝ)..r, G s| ≤ P * M := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r) (C := M)
          fun s _ ↦ by rw [Real.norm_eq_abs]; exact hG_bound s
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hr_mem.1] at hle
        exact hle.trans ((mul_le_mul_of_nonneg_left hr_mem.2.le hM_nn).trans_eq (mul_comm M P))
      have hμ_le : |∫ y, φ y ∂μ| ≤ M := by
        rw [hμ_int]
        have hg_int : Integrable (fun ψ ↦ |g ψ|) haar :=
          Integrable.of_bound hg_cont.abs.aestronglyMeasurable M
            (ae_of_all _ fun ψ ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hM ψ)
        calc
          |∫ ψ, g ψ ∂haar| ≤ ∫ ψ, |g ψ| ∂haar := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
          _ ≤ ∫ _ψ, M ∂haar := integral_mono_ae hg_int (integrable_const M) (ae_of_all _ hM)
          _ = M := by simp [haar]
      have hrem_eq : (∫ s in (0 : ℝ)..T, G s) - T * ∫ y, φ y ∂μ =
          (∫ s in (0 : ℝ)..r, G s) - r * ∫ y, φ y ∂μ := by
        rw [hsplit]
        have hTk : T = r + (k : ℝ) * P := by
          simpa [zsmul_eq_mul] using hT_decomp.symm
        conv_lhs => rw [hTk]
        ring
      rw [hrem_eq]
      have h2 : |r * ∫ y, φ y ∂μ| ≤ P * M := by
        rw [abs_mul, abs_of_nonneg hr_mem.1]
        exact mul_le_mul hr_mem.2.le hμ_le (abs_nonneg _) hP.le
      calc
        |(∫ s in (0 : ℝ)..r, G s) - r * ∫ y, φ y ∂μ|
            ≤ |∫ s in (0 : ℝ)..r, G s| + |r * ∫ y, φ y ∂μ| := abs_sub _ _
        _ ≤ P * M + P * M := add_le_add h1 h2
        _ = 4 * Real.pi * M := by dsimp [P]; ring
    have htraj_eq : ∫ s in (0 : ℝ)..T, φ (Φ s (circleEmbed θ)) = ∫ s in (0 : ℝ)..T, G s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [G, g, Φ, planarRotFlow_circleEmbed]
    have hdiff_eq : centeredTimeAvg μ Φ φ T (circleEmbed θ) =
        T⁻¹ * ((∫ s in (0 : ℝ)..T, G s) - T * ∫ y, φ y ∂μ) := by
      rw [centeredTimeAvg_def, timeAvg_def, htraj_eq]
      field_simp [hT.ne']
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hT), div_eq_mul_inv, mul_comm (4 * Real.pi * M)]
    exact mul_le_mul_of_nonneg_left hint_rem (inv_nonneg.mpr hT.le)
  have hae_circle : ∀ᵐ x ∂μ, ∃ θ : TwoPiCircle, x = circleEmbed θ := by
    rw [ae_iff]
    rw [Measure.map_apply continuous_circleEmbed.measurable]
    · have hpre : circleEmbed ⁻¹' {x | ¬ ∃ θ, x = circleEmbed θ} = ∅ := by
        ext θ; simp
      rw [hpre, measure_empty]
    · have hclosed : IsClosed (Set.range circleEmbed) :=
        (isCompact_range continuous_circleEmbed).isClosed
      have hcompl : {x | ¬ ∃ θ, x = circleEmbed θ} = (Set.range circleEmbed)ᶜ := by
        ext x; simp [eq_comm]
      rw [hcompl]
      exact hclosed.measurableSet.compl
  have hErg : IsErgodicFlowCLTLIL Φ 𝒜 μ := by
    refine ⟨hμ_prob, isCompact_sphere 0 1, h𝒜_inv, hμ_compl, hmp, herg_semi, fun φ hφ ↦ ?_⟩
    obtain ⟨K, hK_nn, hK⟩ := hcentered_bound φ hφ.continuous
    refine ⟨0, ?_, ?_⟩
    · have hmeas_X (T : ℝ) :
          AEMeasurable (fun x ↦ Real.sqrt T * centeredTimeAvg μ Φ φ T x) μ := by
        have hc : Measurable (centeredTimeAvg μ Φ φ T) :=
          (measurable_const.mul (measurable_intervalIntegral_flow hφ.continuous T)).sub
            measurable_const
        exact (measurable_const.mul hc).aemeasurable
      have hzero_clt :
          TendstoInDistribution (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) ↦ (0 : ℝ))
            atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 (0 ^ 2)) := by
        refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, ?_⟩
        have _ : AEMeasurable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) μ :=
          aemeasurable_const
        have _ : AEMeasurable (id : ℝ → ℝ) (gaussianReal 0 (0 ^ 2)) := aemeasurable_id
        have hpm_eq : (⟨μ.map (fun _ ↦ (0 : ℝ)), inferInstance⟩ : ProbabilityMeasure ℝ) =
            ⟨(gaussianReal 0 (0 ^ 2)).map id, inferInstance⟩ :=
          Subtype.ext (by
            change μ.map (fun _ ↦ (0 : ℝ)) = (gaussianReal 0 (0 ^ 2)).map id
            simp)
        exact tendsto_const_nhds.congr fun _ ↦ hpm_eq.symm
      refine tendstoInDistribution_of_tendsto_measure_dist_ge hzero_clt hmeas_X fun ε hε ↦ ?_
      have hvanish : ∀ᶠ T : ℝ in atTop,
          μ.real {x | ε ≤ dist (Real.sqrt T * centeredTimeAvg μ Φ φ T x) 0} = 0 := by
        have hlim : Tendsto (fun T : ℝ ↦ K / Real.sqrt T) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv, Function.comp_def] using
            (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul K
        filter_upwards [eventually_gt_atTop (0 : ℝ),
          hlim.eventually (gt_mem_nhds hε)] with T hT hKT
        have hnull : μ {x | ε ≤ dist (Real.sqrt T * centeredTimeAvg μ Φ φ T x) 0} = 0 := by
          refine measure_mono_null (t := {x | ¬ ∃ θ, x = circleEmbed θ}) ?_
            (ae_iff.mp hae_circle)
          rintro x hx ⟨θ, rfl⟩
          simp only [Set.mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg T)] at hx
          have h1 := mul_le_mul_of_nonneg_left (hK θ hT) (Real.sqrt_nonneg T)
          have h2 : Real.sqrt T * (K / T) = K / Real.sqrt T := by
            have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
            have hpos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
            field_simp [hT.ne', hpos.ne']
            nlinarith
          linarith
        rw [Measure.real, hnull, ENNReal.toReal_zero]
      exact tendsto_const_nhds.congr' (hvanish.mono fun _ h ↦ h.symm)
    · filter_upwards [hae_circle] with x hx
      rcases hx with ⟨θ, rfl⟩
      have hzero_lil : Tendsto (fun T : ℝ ↦
          Real.sqrt (T / Real.log (Real.log T)) *
            centeredTimeAvg μ Φ φ T (circleEmbed θ)) atTop (𝓝 0) := by
        have hbound_T : ∀ᶠ T : ℝ in atTop,
            ‖Real.sqrt (T / Real.log (Real.log T)) *
              centeredTimeAvg μ Φ φ T (circleEmbed θ)‖ ≤ K / Real.sqrt T := by
          filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with T hT
          have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
          have hexp_pos : 0 < Real.exp (Real.exp 1) := Real.exp_pos _
          have hT_pos : 0 < T := hexp_pos.trans hT
          have hlogT : Real.exp 1 < Real.log T := by
            rw [← Real.log_exp (Real.exp 1)]
            exact Real.log_lt_log hexp_pos hT
          have hloglogT : 1 < Real.log (Real.log T) := by
            rw [← Real.log_exp 1]
            exact Real.log_lt_log (Real.exp_pos 1) hlogT
          have hdiv_le : T / Real.log (Real.log T) ≤ T :=
            div_le_self hT_pos.le hloglogT.le
          have hsqrt_le : Real.sqrt (T / Real.log (Real.log T)) ≤ Real.sqrt T :=
            Real.sqrt_le_sqrt hdiv_le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          calc
            Real.sqrt (T / Real.log (Real.log T)) * |centeredTimeAvg μ Φ φ T (circleEmbed θ)|
                ≤ Real.sqrt T * (K / T) :=
              mul_le_mul hsqrt_le (hK θ hT_pos) (abs_nonneg _) (Real.sqrt_nonneg T)
            _ = K / Real.sqrt T := by
              have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
              have hpos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
              field_simp [hT_pos.ne', hpos.ne']
              nlinarith
        have hlim : Tendsto (fun T : ℝ ↦ K / Real.sqrt T) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv, Function.comp_def] using
            (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul K
        exact squeeze_zero_norm' hbound_T hlim
      refine ⟨hzero_lil.isBoundedUnder_le, ?_⟩
      simpa using hzero_lil.limsup_eq
  have hBas : IsHolderInvertibleBasis μ f mDag := by
    refine ⟨fun _ ↦ isHolderContinuous_def.mpr ⟨1, 1, zero_lt_one, le_rfl, ?_⟩,
      contDiff_id.const_smul (2 : ℝ), ?_⟩
    · exact holderOnWith_univ.mp (HolderOnWith.of_dist_le fun a _ b _ ↦ by simp [f])
    · have hgram : popGram μ f = 1 := by
        ext i j
        fin_cases i; fin_cases j
        simp only [popGram_apply, f, Matrix.one_apply_eq]
        rw [integral_map continuous_circleEmbed.measurable.aemeasurable
          (continuous_id.inner continuous_id).aestronglyMeasurable]
        simp_rw [real_inner_self_eq_norm_sq, norm_circleEmbed]
        simp [haar]
      rw [hgram]
      exact isUnit_one
  exact ⟨Φ, 𝒜, μ, f, mDag, hmove, hErg, hBas⟩

end Witness

end Papers.arxiv_2107_06658
