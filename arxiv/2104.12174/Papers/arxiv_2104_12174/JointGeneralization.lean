module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Y. Tyukin, Alexander N. Gorban,
   Muhammad H. Alkhudaydi, Qinghua Zhou, "Demystification of Few-shot and One-shot Learning",
   arXiv:2104.12174 (v2), https://arxiv.org/abs/2104.12174, DOI:
   https://doi.org/10.1109/IJCNN52387.2021.9534395.. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12174.FewShotGeneralization

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# Unconditional Joint Few-Shot Generalization, Asymptotics, and Non-Vacuity Witnesses

Formalization of the unconditional joint product-distribution form of Theorem 2 (`(Measure.pi
P_new).prod P_new`), Remark 5 exponential asymptotics as $n \to \infty$, and concrete
intended-domain non-vacuity witnesses for Section III.B of `arXiv:2104.12174v2`.

## Main declarations

- **Unconditional Joint Product-Distribution Theorem 2 (`(Measure.pi P_new).prod P_new`)**:
  - `Papers.arxiv_2104_12174.measureReal_learning_from_few_examples_joint_ge_of_le_one`,
    `Papers.arxiv_2104_12174.measureReal_learning_from_few_examples_joint_ge_general`: under
    deterministic center separation $\Delta_0 + 2 \sqrt{U(k, \delta)} \le \|c\|$ and
    $R_\delta \le 1$, the unconditional joint probability over `(Measure.pi P_new).prod P_new`
    meets the exact product bound `newClassProbBound n k C_new_x ρ v δ Δ₀ θ` (Eq. (23)), while
    preservation holds with sample probability at least $1 - R_\delta$.
- **High-Dimensional Asymptotics (Remark 5)**:
  - `Papers.arxiv_2104_12174.tendsto_newClassCondProbBound_one`,
    `Papers.arxiv_2104_12174.tendsto_orthogonalityErrorBound_zero`,
    `Papers.arxiv_2104_12174.tendsto_newClassProbBound_one`: exponential convergence
    $p_n \to 1$ as $n \to \infty$.
- **Intended-Domain Non-Vacuity Witnesses**:
  - `Papers.arxiv_2104_12174.exists_learning_from_few_examples_witness`,
    `Papers.arxiv_2104_12174.exists_learning_from_few_examples_joint_witness`: concrete joint
    inhabitation in arbitrary dimension $n \ge 1$.

## Source correspondence

- `geomtery_few_shot_learning_v2.tex` (`arXiv:2104.12174v2`):
  - Section III.B, Theorem 2 (`\label{thm:learning_from_few_examples}`, Eq. (23), lines 512–570):
    `measureReal_learning_from_few_examples_joint_ge_of_le_one`,
    `measureReal_learning_from_few_examples_joint_ge_general`.
  - Section III.B, Remark 5 (lines 572–573): `tendsto_newClassCondProbBound_one`,
    `tendsto_orthogonalityErrorBound_zero`, `tendsto_newClassProbBound_one`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2104_12174/Counterexamples.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2104_12174

/-! ### 1. Unconditional Joint Product-Distribution Theorem 2 -/

/-- If `P.map f` is a probability measure for a measurable map $f$, then `P` is a probability
measure. -/
private lemma isProbabilityMeasure_of_map_joint {U α : Type*}
    [MeasurableSpace U] [MeasurableSpace α]
    {P : Measure U} {f : U → α} (hf : Measurable f)
    [IsProbabilityMeasure (P.map f)] :
    IsProbabilityMeasure P := by
  refine ⟨?_⟩
  have hmap := Measure.map_apply hf MeasurableSet.univ (μ := P)
  rw [Set.preimage_univ] at hmap
  exact hmap.symm.trans (measure_univ (μ := P.map f))

/-- `NormedSpace.normalize` is Borel measurable on `EuclideanSpace ℝ (Fin n)`. -/
private lemma measurable_normalize {n : ℕ} :
    Measurable (NormedSpace.normalize : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  change Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖⁻¹ • x)
  exact continuous_norm.measurable.inv.smul measurable_id

/-- Shared Fubini step for the unconditional joint `(Measure.pi P_new).prod P_new` bound of
Theorem 2 under uniform center separation $\Delta_0 + 2 \sqrt{U(k, \delta)} \le \|c\|$. -/
private lemma measureReal_learning_from_few_examples_joint_aux
    {U L : Type*} [MeasurableSpace U]
    {n k : ℕ} (hn : 0 < n)
    {P_u P_new : Measure U} {f : U → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    {C_x r : ℝ} (hP_u : IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new_x ρ : ℝ}
    (hP_new : IsBoundedBallDensityMeasure (P_new.map f) c v C_new_x ρ)
    {δ Δ₀ θ R : ℝ}
    (hΔ₀_pos : 0 < Δ₀)
    (hsep : Δ₀ + 2 * Real.sqrt (centroidUpperBound k v δ) ≤ ‖c‖)
    (hθ0 : 0 ≤ θ) (hθΔ : θ ≤ Δ₀)
    (hR_bound : 1 - R ≤ (Measure.pi fun _ : Fin k ↦ P_new.map f).real
      {x : Fin k → EuclideanSpace ℝ (Fin n) |
        ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ})
    (hguard : 0 ≤ newClassCondProbBound n C_new_x ρ v Δ₀ θ ∨ R ≤ 1) :
    newClassCondProbBound n C_new_x ρ v Δ₀ θ * (1 - R) ≤
      ((Measure.pi fun _ : Fin k ↦ P_new).prod P_new).real
        {p : (Fin k → U) × U |
          compositeClassifier f
            (linearThresholdHead g l_new (empiricalMean (f ∘ p.1)) θ) p.2 = l_new} ∧
    1 - R ≤ (Measure.pi fun _ : Fin k ↦ P_new).real
      {u_new : Fin k → U |
        preserveProbBound n C_x r θ ≤
          P_u.real {u : U |
            compositeClassifier f
              (linearThresholdHead g l_new (empiricalMean (f ∘ u_new)) θ) u =
              compositeClassifier f g u}} := by
  let P_new_x : Measure (EuclideanSpace ℝ (Fin n)) := P_new.map f
  have hP_new' := hP_new
  rw [isBoundedBallDensityMeasure_iff] at hP_new'
  have : IsProbabilityMeasure P_new_x := hP_new'.1
  have : IsProbabilityMeasure P_new := isProbabilityMeasure_of_map_joint hf
  let μ_sample : Measure (Fin k → U) := Measure.pi fun _ : Fin k ↦ P_new
  let E_x : Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
    {x | ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ}
  let E_u : Set (Fin k → U) := (fun u_new : Fin k → U ↦ f ∘ u_new) ⁻¹' E_x
  have hE_x_meas : MeasurableSet E_x := measurableSet_norm_empiricalMean_sub_sq_le c _
  have htuple_meas : Measurable (fun u_new : Fin k → U ↦ f ∘ u_new) :=
    Measurable.of_eval (fun i ↦ hf.comp (measurable_pi_apply i))
  have hE_u_eq : μ_sample.real E_u = (Measure.pi fun _ : Fin k ↦ P_new_x).real E_x := by
    have hmap_pi : μ_sample.map (fun u_new (i : Fin k) ↦ f (u_new i)) =
        Measure.pi (fun _ : Fin k ↦ P_new_x) := by
      simpa [μ_sample, P_new_x] using (Measure.pi_map_pi (fun _ : Fin k ↦ hf.aemeasurable))
    rw [measureReal_def, measureReal_def, ← Measure.map_apply htuple_meas hE_x_meas]
    exact congrArg (fun μ ↦ (μ E_x).toReal) hmap_pi
  have hmargin_ge : ∀ u_new ∈ E_u, Δ₀ ≤ separationMargin (f ∘ u_new) v δ := by
    intro u_new hu
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hu
    have hdist : ‖empiricalMean (f ∘ u_new) - c‖ ≤ Real.sqrt (centroidUpperBound k v δ) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hu
    have htri : ‖c‖ - ‖empiricalMean (f ∘ u_new)‖ ≤ ‖empiricalMean (f ∘ u_new) - c‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le c (empiricalMean (f ∘ u_new))
    rw [separationMargin_def]
    linarith
  have hpres_part : 1 - R ≤ μ_sample.real
      {u_new : Fin k → U |
        preserveProbBound n C_x r θ ≤
          P_u.real {u : U |
            compositeClassifier f
              (linearThresholdHead g l_new (empiricalMean (f ∘ u_new)) θ) u =
              compositeClassifier f g u}} := by
    refine (hR_bound.trans hE_u_eq.symm.le).trans (measureReal_mono ?_)
    intro u_new hu
    have hΔ_pos : 0 < separationMargin (f ∘ u_new) v δ :=
      lt_of_lt_of_le hΔ₀_pos (hmargin_ge u_new hu)
    have hmean_ne : empiricalMean (f ∘ u_new) ≠ 0 :=
      empiricalMean_ne_zero_of_separationMargin_pos hΔ_pos
    exact measureReal_linearThresholdHead_comp_eq_ge hn hf hP_u g l_new hmean_ne hθ0
  let B : ℝ := newClassCondProbBound n C_new_x ρ v Δ₀ θ
  let J : Set ((Fin k → U) × U) :=
    {p | compositeClassifier f
      (linearThresholdHead g l_new (empiricalMean (f ∘ p.1)) θ) p.2 = l_new}
  refine ⟨?_, hpres_part⟩
  by_cases hB : B ≤ 0
  · rcases hguard with hB0 | hR1
    · have hB_eq : B = 0 := le_antisymm hB hB0
      change B * (1 - R) ≤ _
      rw [hB_eq, zero_mul]
      exact measureReal_nonneg
    · have hprod_nonpos : B * (1 - R) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB (sub_nonneg.mpr hR1)
      exact hprod_nonpos.trans measureReal_nonneg
  · push Not at hB
    let S_joint : Set ((Fin k → U) × U) :=
      {p | 0 ≤ ⟪NormedSpace.normalize (empiricalMean (f ∘ p.1)), f p.2⟫ - θ}
    have hS_meas : MeasurableSet S_joint := by
      have hfst : Measurable (fun p : (Fin k → U) × U ↦
          NormedSpace.normalize (empiricalMean (f ∘ p.1))) :=
        measurable_normalize.comp (continuous_empiricalMean.measurable.comp
          (htuple_meas.comp measurable_fst))
      have hsnd : Measurable (fun p : (Fin k → U) × U ↦ f p.2) := hf.comp measurable_snd
      have hfn : Measurable (fun p : (Fin k → U) × U ↦
          ⟪NormedSpace.normalize (empiricalMean (f ∘ p.1)), f p.2⟫ - θ) :=
        ((continuous_fst.inner continuous_snd).measurable.comp (hfst.prodMk hsnd)).sub
          measurable_const
      exact measurableSet_le measurable_const hfn
    have hS_sub : S_joint ⊆ J := by
      intro p hp
      simp only [S_joint, Set.mem_ofPred_eq] at hp
      simp only [J, Set.mem_ofPred_eq, compositeClassifier_apply]
      exact linearThresholdHead_of_nonneg g l_new (empiricalMean (f ∘ p.1)) θ hp
    have hcond_slice : ∀ u_new ∈ E_u, ENNReal.ofReal B ≤ P_new (Prod.mk u_new ⁻¹' S_joint) := by
      intro u_new hu
      have hΔ_ge : Δ₀ ≤ separationMargin (f ∘ u_new) v δ := hmargin_ge u_new hu
      have hΔ_pos : 0 < separationMargin (f ∘ u_new) v δ := lt_of_lt_of_le hΔ₀_pos hΔ_ge
      have hθ_le : θ ≤ separationMargin (f ∘ u_new) v δ := hθΔ.trans hΔ_ge
      have hcond_mono : B ≤
          newClassCondProbBound n C_new_x ρ v (separationMargin (f ∘ u_new) v δ) θ := by
        dsimp only [B]
        rw [newClassCondProbBound_def, newClassCondProbBound_def]
        have hC : 0 ≤ C_new_x := hP_new'.2.2.1.le
        have hρ : 0 ≤ ρ := hP_new'.2.2.2.1.le
        have hsq_le : (Δ₀ - θ) ^ 2 ≤ (separationMargin (f ∘ u_new) v δ - θ) ^ 2 := by
          have h0 : 0 ≤ Δ₀ - θ := sub_nonneg.mpr hθΔ
          have h1 : Δ₀ - θ ≤ separationMargin (f ∘ u_new) v δ - θ := sub_le_sub_right hΔ_ge θ
          nlinarith
        have hsqrt_le : Real.sqrt (v ^ 2 - (separationMargin (f ∘ u_new) v δ - θ) ^ 2) ≤
            Real.sqrt (v ^ 2 - (Δ₀ - θ) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
        have hpow_le : (ρ * Real.sqrt (v ^ 2 - (separationMargin (f ∘ u_new) v δ - θ) ^ 2)) ^ n ≤
            (ρ * Real.sqrt (v ^ 2 - (Δ₀ - θ) ^ 2)) ^ n := by
          gcongr
        gcongr
      have hcomp := measureReal_linearThresholdHead_newClass_comp_ge hn hf hP_new
        (fun _ : EuclideanSpace ℝ (Fin n) ↦ False) u_new True hu hΔ_pos hθ_le
      dsimp only at hcomp
      have hset_eq : {u : U |
          compositeClassifier f (linearThresholdHead (fun _ ↦ False) True
            (empiricalMean (f ∘ u_new)) θ) u = True} = Prod.mk u_new ⁻¹' S_joint := by
        ext u
        simp [S_joint, linearThresholdHead_def]
      rw [hset_eq] at hcomp
      have hB_le_real : B ≤ P_new.real (Prod.mk u_new ⁻¹' S_joint) := hcond_mono.trans hcomp
      rw [← ENNReal.ofReal_toReal (measure_ne_top P_new _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal hB_le_real
    have hprod_ge : ENNReal.ofReal B * μ_sample E_u ≤ (μ_sample.prod P_new) S_joint := by
      rw [Measure.prod_apply hS_meas]
      have hpt : ∀ u_new : Fin k → U,
          E_u.indicator (fun _ ↦ ENNReal.ofReal B) u_new ≤
            P_new (Prod.mk u_new ⁻¹' S_joint) := by
        intro u_new
        by_cases hu : u_new ∈ E_u
        · simp [hu, hcond_slice u_new hu]
        · simp [hu]
      have hlin := lintegral_mono (μ := μ_sample) hpt
      rw [lintegral_indicator (hE_x_meas.preimage htuple_meas), lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hlin
      exact hlin
    have hprod_real : B * μ_sample.real E_u ≤ (μ_sample.prod P_new).real S_joint := by
      have hne_top : ENNReal.ofReal B * μ_sample E_u ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ_sample E_u)
      have htoReal := ENNReal.toReal_mono (measure_ne_top (μ_sample.prod P_new) S_joint) hprod_ge
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB.le, ← measureReal_def,
        ← measureReal_def] at htoReal
      exact htoReal
    have hS_le_J : (μ_sample.prod P_new).real S_joint ≤ (μ_sample.prod P_new).real J :=
      measureReal_mono hS_sub
    have hmul_R : B * (1 - R) ≤ B * μ_sample.real E_u := by
      refine mul_le_mul_of_nonneg_left ?_ hB.le
      linarith [hR_bound, hE_u_eq]
    exact hmul_R.trans (hprod_real.trans hS_le_J)

/-- **Unconditional joint product-distribution Theorem 2 for $v \le 1$**:
without any sample-level centering condition, if the true cluster center $c$ satisfies uniform
separation $\Delta_0 + 2 \sqrt{U(k, \delta)} \le \|c\|$ with $\Delta_0 > 0$, $\delta \ge 0$, and
$0 \le \theta \le \Delta_0$, and either `0 ≤ newClassCondProbBound n C_new_x ρ v Δ₀ θ` or
`orthogonalityErrorBound n k C_new_x v ρ δ ≤ 1`, then:
1. Over the joint i.i.d. sample and test point `(u_new, u) ~ (Measure.pi P_new).prod P_new`,
   the classifier assigns $\ell_{\mathrm{new}}$ with probability at least
   `newClassProbBound n k C_new_x ρ v δ Δ₀ θ` (Eq. (23));
2. Over `u_new ~ Measure.pi P_new`, the preservation guarantee
   $P_u(g^\ast(f(u)) = g(f(u))) \ge p_e$ holds with sample probability at least $1 - R_\delta$. -/
theorem measureReal_learning_from_few_examples_joint_ge_of_le_one
    {U L : Type*} [MeasurableSpace U]
    {n k : ℕ} (hn : 0 < n) [NeZero k]
    {P_u P_new : Measure U} {f : U → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    {C_x r : ℝ} (hP_u : IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new_x ρ : ℝ}
    (hP_new : IsBoundedBallDensityMeasure (P_new.map f) c v C_new_x ρ) (hv1 : v ≤ 1)
    {δ Δ₀ θ : ℝ} (hδ : 0 ≤ δ) (hΔ₀_pos : 0 < Δ₀)
    (hsep : Δ₀ + 2 * Real.sqrt (centroidUpperBound k v δ) ≤ ‖c‖)
    (hθ0 : 0 ≤ θ) (hθΔ : θ ≤ Δ₀)
    (hguard : 0 ≤ newClassCondProbBound n C_new_x ρ v Δ₀ θ ∨
      orthogonalityErrorBound n k C_new_x v ρ δ ≤ 1) :
    newClassProbBound n k C_new_x ρ v δ Δ₀ θ ≤
      ((Measure.pi fun _ : Fin k ↦ P_new).prod P_new).real
        {p : (Fin k → U) × U |
          compositeClassifier f
            (linearThresholdHead g l_new (empiricalMean (f ∘ p.1)) θ) p.2 = l_new} ∧
    1 - orthogonalityErrorBound n k C_new_x v ρ δ ≤
      (Measure.pi fun _ : Fin k ↦ P_new).real
        {u_new : Fin k → U |
          preserveProbBound n C_x r θ ≤
            P_u.real {u : U |
              compositeClassifier f
                (linearThresholdHead g l_new (empiricalMean (f ∘ u_new)) θ) u =
                compositeClassifier f g u}} := by
  rw [newClassProbBound_def]
  exact measureReal_learning_from_few_examples_joint_aux hn hf g l_new hP_u hP_new hΔ₀_pos hsep
    hθ0 hθΔ (measureReal_centroid_upper_ge_of_le_one (k := k) hn hP_new hv1 hδ) hguard

/-- **Unconditional joint product-distribution Theorem 2 for arbitrary $v > 0$**:
using `newClassGeneralProbBound` and `generalOrthogonalityErrorBound` without $v \le 1$. -/
theorem measureReal_learning_from_few_examples_joint_ge_general
    {U L : Type*} [MeasurableSpace U]
    {n k : ℕ} (hn : 0 < n) [NeZero k]
    {P_u P_new : Measure U} {f : U → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    {C_x r : ℝ} (hP_u : IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new_x ρ : ℝ}
    (hP_new : IsBoundedBallDensityMeasure (P_new.map f) c v C_new_x ρ)
    {δ Δ₀ θ : ℝ} (hδ : 0 ≤ δ) (hΔ₀_pos : 0 < Δ₀)
    (hsep : Δ₀ + 2 * Real.sqrt (centroidUpperBound k v δ) ≤ ‖c‖)
    (hθ0 : 0 ≤ θ) (hθΔ : θ ≤ Δ₀)
    (hguard : 0 ≤ newClassCondProbBound n C_new_x ρ v Δ₀ θ ∨
      generalOrthogonalityErrorBound n k C_new_x v ρ δ ≤ 1) :
    newClassGeneralProbBound n k C_new_x ρ v δ Δ₀ θ ≤
      ((Measure.pi fun _ : Fin k ↦ P_new).prod P_new).real
        {p : (Fin k → U) × U |
          compositeClassifier f
            (linearThresholdHead g l_new (empiricalMean (f ∘ p.1)) θ) p.2 = l_new} ∧
    1 - generalOrthogonalityErrorBound n k C_new_x v ρ δ ≤
      (Measure.pi fun _ : Fin k ↦ P_new).real
        {u_new : Fin k → U |
          preserveProbBound n C_x r θ ≤
            P_u.real {u : U |
              compositeClassifier f
                (linearThresholdHead g l_new (empiricalMean (f ∘ u_new)) θ) u =
                compositeClassifier f g u}} := by
  rw [newClassGeneralProbBound_def]
  exact measureReal_learning_from_few_examples_joint_aux hn hf g l_new hP_u hP_new hΔ₀_pos hsep
    hθ0 hθΔ (measureReal_centroid_upper_ge_general (k := k) hn hP_new hδ) hguard

/-! ### 2. Exponential High-Dimensional Convergence of $p_n$ (Remark 5) -/

/-- When $0 \le \rho \sqrt{v^2 - (\Delta - \theta)^2} < 1$, the conditional new-class success
probability bound `newClassCondProbBound n C_new_x ρ v Δ θ` converges to $1$ as $n \to \infty$. -/
theorem tendsto_newClassCondProbBound_one (C_new_x ρ v Δ θ : ℝ)
    (h0 : 0 ≤ ρ * Real.sqrt (v ^ 2 - (Δ - θ) ^ 2))
    (hlt : ρ * Real.sqrt (v ^ 2 - (Δ - θ) ^ 2) < 1) :
    Tendsto (fun n : ℕ ↦ newClassCondProbBound n C_new_x ρ v Δ θ) atTop (𝓝 1) := by
  have hpow : Tendsto (fun n : ℕ ↦ (ρ * Real.sqrt (v ^ 2 - (Δ - θ) ^ 2)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt
  have hmul : Tendsto
      (fun n : ℕ ↦ (C_new_x / 2) * (ρ * Real.sqrt (v ^ 2 - (Δ - θ) ^ 2)) ^ n) atTop (𝓝 0) := by
    simpa using hpow.const_mul (C_new_x / 2)
  have hsub : Tendsto
      (fun n : ℕ ↦ 1 - (C_new_x / 2) * (ρ * Real.sqrt (v ^ 2 - (Δ - θ) ^ 2)) ^ n)
      atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hmul
  simpa [newClassCondProbBound_def] using hsub

/-- When $0 \le \rho v \sqrt{1 - \delta^2} < 1$, the quasi-orthogonality tail error bound
`orthogonalityErrorBound n k C_new_x v ρ δ` converges to $0$ as $n \to \infty$. -/
theorem tendsto_orthogonalityErrorBound_zero (k : ℕ) (C_new_x v ρ δ : ℝ)
    (h0 : 0 ≤ ρ * v * Real.sqrt (1 - δ ^ 2))
    (hlt : ρ * v * Real.sqrt (1 - δ ^ 2) < 1) :
    Tendsto (fun n : ℕ ↦ orthogonalityErrorBound n k C_new_x v ρ δ) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (ρ * v * Real.sqrt (1 - δ ^ 2)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt
  have hmul : Tendsto
      (fun n : ℕ ↦
        (C_new_x * ((k : ℝ) * ((k : ℝ) - 1) / 2)) * (ρ * v * Real.sqrt (1 - δ ^ 2)) ^ n)
      atTop (𝓝 0) := by
    simpa using hpow.const_mul (C_new_x * ((k : ℝ) * ((k : ℝ) - 1) / 2))
  simpa [orthogonalityErrorBound_def] using hmul

/-- When $0 \le \rho \sqrt{v^2 - (\Delta - \theta)^2} < 1$ and
$0 \le \rho v \sqrt{1 - \delta^2} < 1$, the full new-class classification success probability bound
`newClassProbBound n k C_new_x ρ v δ Δ θ` converges to $1$ as the latent dimension
$n \to \infty$. -/
theorem tendsto_newClassProbBound_one (k : ℕ) (C_new_x ρ v δ Δ θ : ℝ)
    (h0_cond : 0 ≤ ρ * Real.sqrt (v ^ 2 - (Δ - θ) ^ 2))
    (hlt_cond : ρ * Real.sqrt (v ^ 2 - (Δ - θ) ^ 2) < 1)
    (h0_orth : 0 ≤ ρ * v * Real.sqrt (1 - δ ^ 2))
    (hlt_orth : ρ * v * Real.sqrt (1 - δ ^ 2) < 1) :
    Tendsto (fun n : ℕ ↦ newClassProbBound n k C_new_x ρ v δ Δ θ) atTop (𝓝 1) := by
  have h1 := tendsto_newClassCondProbBound_one C_new_x ρ v Δ θ h0_cond hlt_cond
  have h2 := tendsto_orthogonalityErrorBound_zero k C_new_x v ρ δ h0_orth hlt_orth
  have h2' : Tendsto
      (fun n : ℕ ↦ 1 - orthogonalityErrorBound n k C_new_x v ρ δ) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h2
  have hprod := h1.mul h2'
  simpa [newClassProbBound_def] using hprod

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

/-- Joint intended-domain non-vacuity witness for `learning_from_few_examples`: in every positive
dimension $n \ge 1$, `TauCeti.Probability.uniformBallMeasure 0 1` ($C_x = 1, r = 1$),
`TauCeti.Probability.uniformBallMeasure c 1` with $c = \frac{8}{5} e_0$
($v = 1, C_{\mathrm{new}, x} = 1, \rho = 1$), sample size $k = 2$, $\delta = 7/25 \in (0, 1)$,
$x_1 = x_2 = c$, and $\theta = 4/5$ jointly satisfy all hypotheses of `learning_from_few_examples`
with $\Delta = 4/5 > 0$, $p_n = \frac{1}{2}(1 - (24/25)^n) > 0$, and
$p_e = 1 - \frac{1}{2}(3/5)^n > 0$. -/
theorem exists_learning_from_few_examples_witness {n : ℕ} (hn : 0 < n) :
    ∃ (P_x P_new_x : Measure (EuclideanSpace ℝ (Fin n)))
      (c : EuclideanSpace ℝ (Fin n))
      (x : Fin 2 → EuclideanSpace ℝ (Fin n)),
      IsBoundedUnitBallDensityMeasure P_x 1 1 ∧
      IsBoundedBallDensityMeasure P_new_x c 1 1 1 ∧
      (∀ i : Fin 2, x i ∈ Metric.closedBall c 1) ∧
      ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound 2 1 (7 / 25) ∧
      separationMargin x 1 (7 / 25) = 4 / 5 ∧
      0 < separationMargin x 1 (7 / 25) ∧
      (4 / 5 : ℝ) ∈ Set.Icc (max (separationMargin x 1 (7 / 25) - 1) 0)
        (separationMargin x 1 (7 / 25)) ∧
      orthogonalityErrorBound n 2 1 1 1 (7 / 25) ≤ 1 ∧
      0 < newClassProbBound n 2 1 1 1 (7 / 25) (separationMargin x 1 (7 / 25)) (4 / 5) ∧
      0 < preserveProbBound n 1 1 (4 / 5) ∧
      IsFewShotGeneralizationSolution P_x P_new_x id (fun _ ↦ false)
        (linearThresholdHead (fun _ ↦ false) true (empiricalMean x) (4 / 5))
        true
        (newClassProbBound n 2 1 1 1 (7 / 25) (separationMargin x 1 (7 / 25)) (4 / 5))
        (preserveProbBound n 1 1 (4 / 5)) := by
  let i0 : Fin n := ⟨0, hn⟩
  let c : EuclideanSpace ℝ (Fin n) := (8 / 5 : ℝ) • EuclideanSpace.single i0 (1 : ℝ)
  let x : Fin 2 → EuclideanSpace ℝ (Fin n) := fun _ ↦ c
  let P_x : Measure (EuclideanSpace ℝ (Fin n)) := TauCeti.Probability.uniformBallMeasure 0 1
  let P_new_x : Measure (EuclideanSpace ℝ (Fin n)) := TauCeti.Probability.uniformBallMeasure c 1
  have hP_x : IsBoundedUnitBallDensityMeasure P_x 1 1 :=
    isBoundedUnitBallDensityMeasure_uniformBallMeasure hn
  have hP_new_x : IsBoundedBallDensityMeasure P_new_x c 1 1 1 := by
    simpa [P_new_x] using isBoundedBallDensityMeasure_uniformBallMeasure hn c one_pos
  have hc_norm : ‖c‖ = 8 / 5 := by
    rw [norm_smul, PiLp.norm_single]
    norm_num
  have hmean_eq : empiricalMean x = c := empiricalMean_const c
  have hmem : ∀ i : Fin 2, x i ∈ Metric.closedBall c 1 := by
    intro _
    simp [x]
  have hU : centroidUpperBound 2 1 (7 / 25) = (4 / 5 : ℝ) ^ 2 := by
    rw [centroidUpperBound_def]
    norm_num
  have hcenter : ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound 2 1 (7 / 25) := by
    rw [hmean_eq, sub_self, norm_zero, hU]
    norm_num
  have hΔ_eq : separationMargin x 1 (7 / 25) = 4 / 5 := by
    rw [separationMargin_def, hmean_eq, hc_norm, hU, Real.sqrt_sq (by norm_num)]
    norm_num
  have hΔ_pos : 0 < separationMargin x 1 (7 / 25) := by
    rw [hΔ_eq]
    norm_num
  have hθ_mem : (4 / 5 : ℝ) ∈ Set.Icc (max (separationMargin x 1 (7 / 25) - 1) 0)
      (separationMargin x 1 (7 / 25)) := by
    rw [hΔ_eq]
    constructor <;> norm_num
  have hsqrt_δ : Real.sqrt (1 - (7 / 25 : ℝ) ^ 2) = 24 / 25 := by
    have h1 : (1 : ℝ) - (7 / 25 : ℝ) ^ 2 = (24 / 25 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have horth_eq : orthogonalityErrorBound n 2 1 1 1 (7 / 25) = (24 / 25 : ℝ) ^ n := by
    rw [orthogonalityErrorBound_def, hsqrt_δ]
    norm_num
  have horth_lt_one : orthogonalityErrorBound n 2 1 1 1 (7 / 25) < 1 := by
    rw [horth_eq]
    exact pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  have hcond_eq : newClassCondProbBound n 1 1 1 (separationMargin x 1 (7 / 25)) (4 / 5) =
      1 / 2 := by
    rw [hΔ_eq, newClassCondProbBound_def]
    have hsqrt1 : Real.sqrt (1 ^ 2 - (4 / 5 - 4 / 5 : ℝ) ^ 2) = 1 := by norm_num
    rw [hsqrt1, one_mul, one_pow]
    norm_num
  have hpn_pos :
      0 < newClassProbBound n 2 1 1 1 (7 / 25) (separationMargin x 1 (7 / 25)) (4 / 5) := by
    rw [newClassProbBound_def, hcond_eq]
    linarith
  have hpe_pos : 0 < preserveProbBound n 1 1 (4 / 5) := by
    rw [preserveProbBound_def]
    have hsqrt_θ : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
      have h1 : (1 : ℝ) - (4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 := by norm_num
      rw [h1, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_θ, one_mul]
    have hpow_le : (3 / 5 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hmap_x : P_x.map id = P_x := Measure.map_id
  have hmap_new : P_new_x.map id = P_new_x := Measure.map_id
  refine ⟨P_x, P_new_x, c, x, hP_x, hP_new_x, hmem, hcenter, hΔ_eq, hΔ_pos, hθ_mem,
    horth_lt_one.le, hpn_pos, hpe_pos, ?_⟩
  exact learning_from_few_examples hn measurable_id (fun _ ↦ false) x true
    (by rwa [hmap_x]) (by rwa [hmap_new]) hcenter hΔ_pos hθ_mem horth_lt_one.le

/-- Joint intended-domain non-vacuity witness for
`measureReal_learning_from_few_examples_joint_ge_of_le_one`: in every dimension $n \ge 1$, taking
$P_x = \mathrm{TauCeti.Probability.uniformBallMeasure}\ 0\ 1$,
$P_{\mathrm{new}, x} = \mathrm{TauCeti.Probability.uniformBallMeasure}\ c\ 1$ with
$c = \frac{12}{5} e_0$, $k = 2$, $\delta = 7/25$, $\Delta_0 = 4/5$, and $\theta = 4/5$ jointly
satisfies all hypotheses with $p_n = \frac{1}{2}(1 - (24/25)^n) > 0$ and
$p_e = 1 - \frac{1}{2}(3/5)^n > 0$. -/
theorem exists_learning_from_few_examples_joint_witness {n : ℕ} (hn : 0 < n) :
    ∃ (P_x P_new_x : Measure (EuclideanSpace ℝ (Fin n)))
      (c : EuclideanSpace ℝ (Fin n)),
      IsBoundedUnitBallDensityMeasure P_x 1 1 ∧
      IsBoundedBallDensityMeasure P_new_x c 1 1 1 ∧
      (4 / 5 : ℝ) + 2 * Real.sqrt (centroidUpperBound 2 1 (7 / 25)) ≤ ‖c‖ ∧
      0 < newClassProbBound n 2 1 1 1 (7 / 25) (4 / 5) (4 / 5) ∧
      0 < preserveProbBound n 1 1 (4 / 5) ∧
      newClassProbBound n 2 1 1 1 (7 / 25) (4 / 5) (4 / 5) ≤
        ((Measure.pi fun _ : Fin 2 ↦ P_new_x).prod P_new_x).real
          {p : (Fin 2 → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) |
            compositeClassifier id
              (linearThresholdHead (fun _ ↦ false) true (empiricalMean p.1) (4 / 5))
              p.2 = true} ∧
      1 - orthogonalityErrorBound n 2 1 1 1 (7 / 25) ≤
        (Measure.pi fun _ : Fin 2 ↦ P_new_x).real
          {x : Fin 2 → EuclideanSpace ℝ (Fin n) |
            preserveProbBound n 1 1 (4 / 5) ≤
              P_x.real {y : EuclideanSpace ℝ (Fin n) |
                compositeClassifier id
                  (linearThresholdHead (fun _ ↦ false) true (empiricalMean x) (4 / 5)) y =
                  compositeClassifier id (fun _ ↦ false) y}} := by
  let i0 : Fin n := ⟨0, hn⟩
  let c : EuclideanSpace ℝ (Fin n) := (12 / 5 : ℝ) • EuclideanSpace.single i0 (1 : ℝ)
  let P_x : Measure (EuclideanSpace ℝ (Fin n)) := TauCeti.Probability.uniformBallMeasure 0 1
  let P_new_x : Measure (EuclideanSpace ℝ (Fin n)) := TauCeti.Probability.uniformBallMeasure c 1
  have hP_x : IsBoundedUnitBallDensityMeasure P_x 1 1 :=
    isBoundedUnitBallDensityMeasure_uniformBallMeasure hn
  have hP_new_x : IsBoundedBallDensityMeasure P_new_x c 1 1 1 := by
    simpa [P_new_x] using isBoundedBallDensityMeasure_uniformBallMeasure hn c one_pos
  have hc_norm : ‖c‖ = 12 / 5 := by
    rw [norm_smul, PiLp.norm_single]
    norm_num
  have hU : centroidUpperBound 2 1 (7 / 25) = (4 / 5 : ℝ) ^ 2 := by
    rw [centroidUpperBound_def]
    norm_num
  have hsep : (4 / 5 : ℝ) + 2 * Real.sqrt (centroidUpperBound 2 1 (7 / 25)) ≤ ‖c‖ := by
    rw [hU, Real.sqrt_sq (by norm_num), hc_norm]
    norm_num
  have hsqrt_δ : Real.sqrt (1 - (7 / 25 : ℝ) ^ 2) = 24 / 25 := by
    have h1 : (1 : ℝ) - (7 / 25 : ℝ) ^ 2 = (24 / 25 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have horth_eq : orthogonalityErrorBound n 2 1 1 1 (7 / 25) = (24 / 25 : ℝ) ^ n := by
    rw [orthogonalityErrorBound_def, hsqrt_δ]
    norm_num
  have horth_lt_one : orthogonalityErrorBound n 2 1 1 1 (7 / 25) < 1 := by
    rw [horth_eq]
    exact pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  have hcond_eq : newClassCondProbBound n 1 1 1 (4 / 5) (4 / 5) = 1 / 2 := by
    rw [newClassCondProbBound_def]
    have hsqrt1 : Real.sqrt (1 ^ 2 - (4 / 5 - 4 / 5 : ℝ) ^ 2) = 1 := by norm_num
    rw [hsqrt1, one_mul, one_pow]
    norm_num
  have hpn_pos : 0 < newClassProbBound n 2 1 1 1 (7 / 25) (4 / 5) (4 / 5) := by
    rw [newClassProbBound_def, hcond_eq]
    linarith
  have hpe_pos : 0 < preserveProbBound n 1 1 (4 / 5) := by
    rw [preserveProbBound_def]
    have hsqrt_θ : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
      have h1 : (1 : ℝ) - (4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 := by norm_num
      rw [h1, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_θ, one_mul]
    have hpow_le : (3 / 5 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hmap_x : P_x.map id = P_x := Measure.map_id
  have hmap_new : P_new_x.map id = P_new_x := Measure.map_id
  have hjoint := measureReal_learning_from_few_examples_joint_ge_of_le_one (k := 2) hn
    measurable_id (fun _ ↦ false) true (by rwa [hmap_x]) (by rwa [hmap_new]) le_rfl
    (by norm_num) (by norm_num) hsep (by norm_num) le_rfl (Or.inr horth_lt_one.le)
  exact ⟨P_x, P_new_x, c, hP_x, hP_new_x, hsep, hpn_pos, hpe_pos, hjoint.1, hjoint.2⟩

end Papers.arxiv_2104_12174
