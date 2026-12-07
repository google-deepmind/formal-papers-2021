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

public import Papers.arxiv_2104_12174.CentroidConcentration
public import Papers.arxiv_2104_12174.FewShotMemorization

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-!
# Counterexamples for Statement Discrepancies in Section III.B

Explicit counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
showing why the repaired conditions documented in `README.md#formalization-notes` are
necessary:

1. `exists_counterexample_orthogonality_gt_one` and
   `exists_counterexample_orthogonality_joint_gt_one`: for $v > 1$ (specifically $n = 1$, $k = 2$,
   $v = 25$, $\rho = 1/25$, $\delta = 4/5$, $\varepsilon = 999/1000$), the unscaled Lemma 1
   bounds Eq. (11)–(12) using $v (1 - \delta^2)^{1/2}$ fail on
   `TauCeti.Probability.uniformBallMeasure 0 25` even though $\rho v (1 - \delta^2)^{1/2} < 1$.
2. `exists_counterexample_centering_gt_one`: for $v > 1$ ($n = 1$, $k = 3$, $c = 0$, $v = 100$,
   $\rho = 1/15$, $\delta = 9999/10001$, $\varepsilon = 999/1000$, and
   $P = \mathrm{TauCeti.Probability.uniformBallMeasure}\ (85 e_0)\ 15$), both Lemma 2 bounds
   Eq. (19) and Eq. (20) fail even though $\rho v (1 - \delta^2)^{1/2} < 1$,
   $\rho v (1 - \varepsilon) < 1$, and $1 - R_{\varepsilon, \delta} > 0$.
3. `exists_counterexample_learning_from_few_without_centering`: even with $v = 1$,
   $P_u = P_{\mathrm{new}} = \mathrm{TauCeti.Probability.uniformBallMeasure}\ 0\ 1$,
   $x_i \in \mathbb{B}_n$, $\Delta > 0$, $\theta \in [\max(\Delta - v, 0), \Delta]$, and
   $R_\delta < 1$, the deterministic realization-level statement of Theorem 2 without the
   centering condition $\|\bar{x} - c\|^2 \le U(k, \delta)$ fails in dimension $n = 26$, $k = 10$.
4. `exists_counterexample_learning_from_few_neg_factors`: even with $v = 1$ and the centering
   condition $\|\bar{x} - c\|^2 \le U(k, \delta)$ satisfied, when $R_\delta > 1$ and the
   conditional bound factor is negative ($C_{\mathrm{new}, x} = 10$, $n = 1$, $k = 2$,
   $\delta = 3/5$), the bare product formula Eq. (23) evaluates to $28 > 1$, refuting Theorem 2
   without a factor sign guard such as $R_\delta \le 1$.

## Source correspondence

- `geomtery_few_shot_learning_v2.tex` (`arXiv:2104.12174v2`):
  - Section III.B, Lemma 1 (`\label{lem:orthogonality}`, Eq. (11)–(12), lines 319–338, and proof
    Eq. (13), line 368): `exists_counterexample_orthogonality_gt_one`,
    `exists_counterexample_orthogonality_joint_gt_one`.
  - Section III.B, Lemma 2 (`\label{lem:centering}`, Eq. (19)–(20), lines 464–496):
    `exists_counterexample_centering_gt_one`.
  - Section III.B, Theorem 2 (`\label{thm:learning_from_few_examples}`, Eq. (23), lines 512–542):
    `exists_counterexample_learning_from_few_without_centering`,
    `exists_counterexample_learning_from_few_neg_factors`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2104_12174

/-- On `EuclideanSpace ℝ (Fin 1)`, the norm of a vector equals `|a 0|`. -/
private lemma norm_fin_one (a : EuclideanSpace ℝ (Fin 1)) : ‖a‖ = |a 0| := by
  have h1 := PiLp.norm_eq_of_L2 a
  simpa [Real.sqrt_sq_eq_abs] using h1

/-- On `EuclideanSpace ℝ (Fin 1)`, $|\langle a, b \rangle| = \|a\| \|b\|$. -/
private lemma abs_inner_eq_norm_mul_norm_fin_one
    (a b : EuclideanSpace ℝ (Fin 1)) :
    |⟪a, b⟫| = ‖a‖ * ‖b‖ := by
  have ha : ‖a‖ = |a 0| := norm_fin_one a
  have hb : ‖b‖ = |b 0| := norm_fin_one b
  have hinner : ⟪a, b⟫ = a 0 * b 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hinner, abs_mul, ha, hb]

/-- Explicit counterexample showing that for $v > 1$, Lemma 1 Eq. (11) with
$v (1 - \delta^2)^{1/2}$ does not hold in general: on `EuclideanSpace ℝ (Fin 1)` ($n = 1$) with
$k = 2$, $c = 0$, $v = 25 > 1$, $C_{\mathrm{new}} = 1$, $\rho = 1/25$, and
$\delta = 4/5 \in (0, 1)$, the uniform ball measure
$P = \mathrm{TauCeti.Probability.uniformBallMeasure}\ 0\ 25$ satisfies
`IsBoundedBallDensityMeasure P 0 25 1 (1 / 25)` and $\rho v (1 - \delta^2)^{1/2} = 3/5 < 1$, yet
$$P^{\otimes 2}(A_1) \le \frac{9}{25} < \frac{2}{5} =
1 - C_{\mathrm{new}} \frac{k(k-1)}{2} \left[\rho v (1 - \delta^2)^{1/2}\right]^n.$$ -/
theorem exists_counterexample_orthogonality_gt_one :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1)))
      (c : EuclideanSpace ℝ (Fin 1)) (v C_new ρ δ : ℝ),
      1 < v ∧
      δ ∈ Set.Ioo 0 1 ∧
      ρ * v * Real.sqrt (1 - δ ^ 2) < 1 ∧
      IsBoundedBallDensityMeasure P c v C_new ρ ∧
      (Measure.pi fun _ : Fin 2 ↦ P).real (quasiOrthogonalEvent (k := 2) c v δ) <
        1 - orthogonalityErrorBound 1 2 C_new v ρ δ := by
  let c : EuclideanSpace ℝ (Fin 1) := 0
  let v : ℝ := 25
  let C_new : ℝ := 1
  let ρ : ℝ := 1 / 25
  let δ : ℝ := 4 / 5
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := TauCeti.Probability.uniformBallMeasure c v
  have hP : IsBoundedBallDensityMeasure P c v C_new ρ := by
    simpa [P, c, v, C_new, ρ] using
      isBoundedBallDensityMeasure_uniformBallMeasure Nat.one_pos c (by norm_num : (0 : ℝ) < 25)
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  have hsqrt : Real.sqrt (1 - δ ^ 2) = 3 / 5 := by
    have h1 : 1 - δ ^ 2 = (3 / 5 : ℝ) ^ 2 := by norm_num [δ]
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hclaim : 1 - orthogonalityErrorBound 1 2 C_new v ρ δ = 2 / 5 := by
    rw [orthogonalityErrorBound_def, hsqrt]
    norm_num [C_new, v, ρ]
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (9 / 2)
  have hB_le : P.real B ≤ 9 / 50 := by
    have h1 := hP.measureReal_le (S := B) measurableSet_closedBall
    have hinter : B ∩ Metric.closedBall c v = B :=
      Set.inter_eq_self_of_subset_left (Metric.closedBall_subset_closedBall (by norm_num [v]))
    rw [hinter, measureReal_closedBall_eq Nat.one_pos 0 (by norm_num : (0 : ℝ) ≤ 9 / 2)] at h1
    have hvol_ne : Metric.unitBallVolume 1 ≠ 0 := Metric.unitBallVolume_ne_zero 1
    have hsimp : (C_new / Metric.unitBallVolume 1) * ρ ^ 1 *
        ((9 / 2 : ℝ) ^ 1 * Metric.unitBallVolume 1) = 9 / 50 := by
      field_simp [hvol_ne]
      norm_num [C_new, ρ]
    linarith
  let μ₂ : Measure (Fin 2 → EuclideanSpace ℝ (Fin 1)) := Measure.pi fun _ : Fin 2 ↦ P
  have hsub : quasiOrthogonalEvent (k := 2) c v δ ⊆
      (Function.eval (0 : Fin 2) ⁻¹' B) ∪ (Function.eval (1 : Fin 2) ⁻¹' B) := by
    intro x hx
    rw [mem_quasiOrthogonalEvent_iff] at hx
    simp only [Set.mem_union, Set.mem_preimage, Function.eval, B, Metric.mem_closedBall,
      dist_zero_right]
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h0, h1⟩
    have hpair := hx 0 1 (by decide)
    simp only [c, sub_zero, abs_inner_eq_norm_mul_norm_fin_one] at hpair
    have hmul : (9 / 2 : ℝ) * (9 / 2) < ‖x 0‖ * ‖x 1‖ :=
      mul_lt_mul'' h0 h1 (by norm_num) (by norm_num)
    norm_num [δ, v] at hpair hmul
    linarith
  have hμ_le : μ₂.real (quasiOrthogonalEvent (k := 2) c v δ) ≤ 9 / 25 := by
    have h1 : μ₂.real (quasiOrthogonalEvent (k := 2) c v δ) ≤
        μ₂.real ((Function.eval (0 : Fin 2) ⁻¹' B) ∪ (Function.eval (1 : Fin 2) ⁻¹' B)) :=
      measureReal_mono hsub
    have h2 : μ₂.real ((Function.eval (0 : Fin 2) ⁻¹' B) ∪ (Function.eval (1 : Fin 2) ⁻¹' B)) ≤
        μ₂.real (Function.eval (0 : Fin 2) ⁻¹' B) +
          μ₂.real (Function.eval (1 : Fin 2) ⁻¹' B) :=
      measureReal_union_le _ _
    have h0_eq : μ₂.real (Function.eval (0 : Fin 2) ⁻¹' B) = P.real B :=
      measureReal_eval_preimage_pi P 0 measurableSet_closedBall
    have h1_eq : μ₂.real (Function.eval (1 : Fin 2) ⁻¹' B) = P.real B :=
      measureReal_eval_preimage_pi P 1 measurableSet_closedBall
    linarith
  refine ⟨P, c, v, C_new, ρ, δ, by norm_num [v], ⟨by norm_num [δ], by norm_num [δ]⟩, ?_, hP, ?_⟩
  · rw [hsqrt]
    norm_num [ρ, v]
  · linarith

/-- Explicit counterexample showing that for $v > 1$, the joint Lemma 1 bound Eq. (12) using
$v (1 - \delta^2)^{1/2}$ also fails in general: extending
`exists_counterexample_orthogonality_gt_one` with $\varepsilon = 999/1000 \in (0, 1)$, we have
$\rho v (1 - \varepsilon) = 1/1000 < 1$ and
$1 - R_{\varepsilon, \delta} = 199/500 > 9/25 \ge P^{\otimes 2}(A_1 \cap A_2)$. -/
theorem exists_counterexample_orthogonality_joint_gt_one :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1)))
      (c : EuclideanSpace ℝ (Fin 1)) (v C_new ρ δ ε : ℝ),
      1 < v ∧
      δ ∈ Set.Ioo 0 1 ∧
      ε ∈ Set.Ioo 0 1 ∧
      ρ * v * Real.sqrt (1 - δ ^ 2) < 1 ∧
      ρ * v * (1 - ε) < 1 ∧
      IsBoundedBallDensityMeasure P c v C_new ρ ∧
      (Measure.pi fun _ : Fin 2 ↦ P).real
          (quasiOrthogonalEvent (k := 2) c v δ ∩ annulusNormEvent (k := 2) c v ε) <
        1 - jointOrthogonalityErrorBound 1 2 C_new v ρ δ ε := by
  rcases exists_counterexample_orthogonality_gt_one with
    ⟨P, c, v, C_new, ρ, δ, hv, hδ, hrad, hP, hlt⟩
  let ε : ℝ := 999 / 1000
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  have hle : (Measure.pi fun _ : Fin 2 ↦ P).real
      (quasiOrthogonalEvent (k := 2) c v δ ∩ annulusNormEvent (k := 2) c v ε) ≤
      (Measure.pi fun _ : Fin 2 ↦ P).real (quasiOrthogonalEvent (k := 2) c v δ) :=
    measureReal_mono Set.inter_subset_left
  -- Witness the same parameters as `exists_counterexample_orthogonality_gt_one` directly
  let c₀ : EuclideanSpace ℝ (Fin 1) := 0
  let v₀ : ℝ := 25
  let C₀ : ℝ := 1
  let ρ₀ : ℝ := 1 / 25
  let δ₀ : ℝ := 4 / 5
  let P₀ : Measure (EuclideanSpace ℝ (Fin 1)) := TauCeti.Probability.uniformBallMeasure c₀ v₀
  have hP₀ : IsBoundedBallDensityMeasure P₀ c₀ v₀ C₀ ρ₀ := by
    simpa [P₀, c₀, v₀, C₀, ρ₀] using
      isBoundedBallDensityMeasure_uniformBallMeasure Nat.one_pos c₀ (by norm_num : (0 : ℝ) < 25)
  have hP₀' := hP₀
  rw [isBoundedBallDensityMeasure_iff] at hP₀'
  have : IsProbabilityMeasure P₀ := hP₀'.1
  have hsqrt : Real.sqrt (1 - δ₀ ^ 2) = 3 / 5 := by
    have h1 : 1 - δ₀ ^ 2 = (3 / 5 : ℝ) ^ 2 := by norm_num [δ₀]
    rw [h1, Real.sqrt_sq (by norm_num)]
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (9 / 2)
  have hB_le : P₀.real B ≤ 9 / 50 := by
    have h1 := hP₀.measureReal_le (S := B) measurableSet_closedBall
    have hinter : B ∩ Metric.closedBall c₀ v₀ = B :=
      Set.inter_eq_self_of_subset_left (Metric.closedBall_subset_closedBall (by norm_num [v₀]))
    rw [hinter, measureReal_closedBall_eq Nat.one_pos 0 (by norm_num : (0 : ℝ) ≤ 9 / 2)] at h1
    have hvol_ne : Metric.unitBallVolume 1 ≠ 0 := Metric.unitBallVolume_ne_zero 1
    have hsimp : (C₀ / Metric.unitBallVolume 1) * ρ₀ ^ 1 *
        ((9 / 2 : ℝ) ^ 1 * Metric.unitBallVolume 1) = 9 / 50 := by
      field_simp [hvol_ne]
      norm_num [C₀, ρ₀]
    linarith
  let μ₂ : Measure (Fin 2 → EuclideanSpace ℝ (Fin 1)) := Measure.pi fun _ : Fin 2 ↦ P₀
  have hsub : quasiOrthogonalEvent (k := 2) c₀ v₀ δ₀ ⊆
      (Function.eval (0 : Fin 2) ⁻¹' B) ∪ (Function.eval (1 : Fin 2) ⁻¹' B) := by
    intro x hx
    rw [mem_quasiOrthogonalEvent_iff] at hx
    simp only [Set.mem_union, Set.mem_preimage, Function.eval, B, Metric.mem_closedBall,
      dist_zero_right]
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h0, h1⟩
    have hpair := hx 0 1 (by decide)
    simp only [c₀, sub_zero, abs_inner_eq_norm_mul_norm_fin_one] at hpair
    have hmul : (9 / 2 : ℝ) * (9 / 2) < ‖x 0‖ * ‖x 1‖ :=
      mul_lt_mul'' h0 h1 (by norm_num) (by norm_num)
    norm_num [δ₀, v₀] at hpair hmul
    linarith
  have hμ_le : μ₂.real (quasiOrthogonalEvent (k := 2) c₀ v₀ δ₀ ∩
      annulusNormEvent (k := 2) c₀ v₀ ε) ≤ 9 / 25 := by
    have h0 : μ₂.real (quasiOrthogonalEvent (k := 2) c₀ v₀ δ₀ ∩
        annulusNormEvent (k := 2) c₀ v₀ ε) ≤
        μ₂.real (quasiOrthogonalEvent (k := 2) c₀ v₀ δ₀) :=
      measureReal_mono Set.inter_subset_left
    have h1 : μ₂.real (quasiOrthogonalEvent (k := 2) c₀ v₀ δ₀) ≤
        μ₂.real ((Function.eval (0 : Fin 2) ⁻¹' B) ∪ (Function.eval (1 : Fin 2) ⁻¹' B)) :=
      measureReal_mono hsub
    have h2 : μ₂.real ((Function.eval (0 : Fin 2) ⁻¹' B) ∪ (Function.eval (1 : Fin 2) ⁻¹' B)) ≤
        μ₂.real (Function.eval (0 : Fin 2) ⁻¹' B) +
          μ₂.real (Function.eval (1 : Fin 2) ⁻¹' B) :=
      measureReal_union_le _ _
    have h0_eq : μ₂.real (Function.eval (0 : Fin 2) ⁻¹' B) = P₀.real B :=
      measureReal_eval_preimage_pi P₀ 0 measurableSet_closedBall
    have h1_eq : μ₂.real (Function.eval (1 : Fin 2) ⁻¹' B) = P₀.real B :=
      measureReal_eval_preimage_pi P₀ 1 measurableSet_closedBall
    linarith
  have hbound : 1 - jointOrthogonalityErrorBound 1 2 C₀ v₀ ρ₀ δ₀ ε = 199 / 500 := by
    rw [jointOrthogonalityErrorBound_def, orthogonalityErrorBound_def, hsqrt]
    norm_num [C₀, v₀, ρ₀, ε]
  refine ⟨P₀, c₀, v₀, C₀, ρ₀, δ₀, ε, by norm_num [v₀],
    ⟨by norm_num [δ₀], by norm_num [δ₀]⟩, ⟨by norm_num [ε], by norm_num [ε]⟩,
    ?_, ?_, hP₀, ?_⟩
  · rw [hsqrt]; norm_num [ρ₀, v₀]
  · norm_num [ρ₀, v₀, ε]
  · linarith

/-- Explicit counterexample showing that for $v > 1$, both Lemma 2 bounds Eq. (19) and Eq. (20)
with $v (1 - \delta^2)^{1/2}$ fail in general: on `EuclideanSpace ℝ (Fin 1)` ($n = 1$) with $k = 3$,
$c = 0$, $v = 100 > 1$, $C_{\mathrm{new}} = 1$, $\rho = 1/15$, $\delta = 9999/10001 \in (0, 1)$,
$\varepsilon = 999/1000 \in (0, 1)$, and
$P = \mathrm{TauCeti.Probability.uniformBallMeasure}\ (85 e_0)\ 15$
(uniform on $[70, 100] \subset [-100, 100]$), we have $\rho v (1 - \delta^2)^{1/2} < 1$,
$\rho v (1 - \varepsilon) < 1$, and $0 < 1 - R_{\varepsilon, \delta} \le 1 - R_\delta$, yet
both empirical centroid events have probability $0$ because $\|\bar{x} - c\|^2 \ge 4900 > 3400 >
U(3, \delta)$ almost surely under $P^{\otimes 3}$. -/
theorem exists_counterexample_centering_gt_one :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1)))
      (c : EuclideanSpace ℝ (Fin 1)) (v C_new ρ δ ε : ℝ),
      1 < v ∧
      δ ∈ Set.Ioo 0 1 ∧
      ε ∈ Set.Ioo 0 1 ∧
      ρ * v * Real.sqrt (1 - δ ^ 2) < 1 ∧
      ρ * v * (1 - ε) < 1 ∧
      0 < 1 - jointOrthogonalityErrorBound 1 3 C_new v ρ δ ε ∧
      0 < 1 - orthogonalityErrorBound 1 3 C_new v ρ δ ∧
      IsBoundedBallDensityMeasure P c v C_new ρ ∧
      (Measure.pi fun _ : Fin 3 ↦ P).real
          {x : Fin 3 → EuclideanSpace ℝ (Fin 1) |
            centroidLowerBound 3 v δ ε ≤ ‖empiricalMean x - c‖ ^ 2 ∧
              ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound 3 v δ} <
        1 - jointOrthogonalityErrorBound 1 3 C_new v ρ δ ε ∧
      (Measure.pi fun _ : Fin 3 ↦ P).real
          {x : Fin 3 → EuclideanSpace ℝ (Fin 1) |
            ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound 3 v δ} <
        1 - orthogonalityErrorBound 1 3 C_new v ρ δ := by
  let c : EuclideanSpace ℝ (Fin 1) := 0
  let v : ℝ := 100
  let C_new : ℝ := 1
  let ρ : ℝ := 1 / 15
  let δ : ℝ := 9999 / 10001
  let ε : ℝ := 999 / 1000
  let x0 : EuclideanSpace ℝ (Fin 1) := (85 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := TauCeti.Probability.uniformBallMeasure x0 15
  have hprob : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure (by norm_num)
  have hx0_norm : ‖x0‖ = 85 := by
    rw [norm_smul, PiLp.norm_single]
    norm_num
  have hball_sub : Metric.ball x0 15 ⊆ Metric.closedBall c v := by
    intro y hy
    rw [Metric.mem_ball] at hy
    rw [Metric.mem_closedBall]
    have htri : dist y c ≤ dist y x0 + dist x0 c := dist_triangle y x0 c
    have hdx0 : dist x0 c = 85 := by simpa [c, dist_zero_right] using hx0_norm
    linarith
  let M : ℝ := (C_new / Metric.unitBallVolume 1) * ρ ^ 1
  let p : EuclideanSpace ℝ (Fin 1) → ℝ := Set.indicator (Metric.ball x0 15) (fun _ ↦ M)
  have hp_meas : Measurable p := measurable_const.indicator measurableSet_ball
  have hvol_pos : 0 < Metric.unitBallVolume 1 := Metric.unitBallVolume_pos 1
  have hvol_ne : Metric.unitBallVolume 1 ≠ 0 := Metric.unitBallVolume_ne_zero 1
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  have hp_bound : ∀ y ∈ Metric.closedBall c v, 0 ≤ p y ∧ p y ≤ M := by
    intro y _
    by_cases hy : y ∈ Metric.ball x0 15
    · simp [p, hy, hM_nonneg]
    · simp [p, hy, hM_nonneg]
  have hball_vol : volume (Metric.ball x0 15) =
      ENNReal.ofReal (Metric.unitBallVolume 1 * 15 ^ 1) := by
    rw [← MeasureTheory.ofReal_measureReal measure_ball_lt_top.ne, measureReal_def,
      Measure.addHaar_ball_center volume x0 15, ← measureReal_def,
      Metric.volume_real_ball_euclideanSpace_of_pos 1 (by norm_num)]
  have hM_val : M = (Metric.unitBallVolume 1 * 15 ^ 1)⁻¹ := by
    dsimp [M, C_new, ρ]
    field_simp [hvol_ne]
  have hP_eq : P = (volume.restrict (Metric.closedBall c v)).withDensity
      (fun y ↦ ENNReal.ofReal (p y)) := by
    dsimp [P]
    rw [TauCeti.Probability.uniformBallMeasure_eq_withDensity (by norm_num : (15 : ℝ) ≠ 0)]
    have hfn : (volume (Metric.ball x0 15))⁻¹ • (1 : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞) =
        fun _ ↦ (volume (Metric.ball x0 15))⁻¹ := by
      ext y
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    have hindL : (fun y ↦ MeasureTheory.pdf.uniformPDF (Metric.ball x0 15) y volume) =
        Set.indicator (Metric.ball x0 15) (fun _ ↦ ENNReal.ofReal M) := by
      ext y
      rw [MeasureTheory.pdf.uniformPDF, hfn, hball_vol,
        ← ENNReal.ofReal_inv_of_pos (mul_pos hvol_pos (by norm_num)), hM_val]
    have hindR : (fun y ↦ ENNReal.ofReal (p y)) =
        Set.indicator (Metric.ball x0 15) (fun _ ↦ ENNReal.ofReal M) := by
      ext y
      by_cases hy : y ∈ Metric.ball x0 15
      · simp [p, hy]
      · simp [p, hy]
    rw [hindL, hindR, withDensity_indicator measurableSet_ball,
      withDensity_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      Set.inter_eq_left.mpr hball_sub]
  have hP : IsBoundedBallDensityMeasure P c v C_new ρ := by
    rw [isBoundedBallDensityMeasure_iff]
    exact ⟨hprob, by norm_num [v], by norm_num [C_new], by norm_num [ρ], p, hp_meas, hp_bound,
      hP_eq⟩
  have hsqrt : Real.sqrt (1 - δ ^ 2) = 200 / 10001 := by
    have h1 : 1 - δ ^ 2 = (200 / 10001 : ℝ) ^ 2 := by norm_num [δ]
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hRδ_pos : 0 < 1 - orthogonalityErrorBound 1 3 C_new v ρ δ := by
    rw [orthogonalityErrorBound_def, hsqrt]
    norm_num [C_new, v, ρ]
  have hRεδ_pos : 0 < 1 - jointOrthogonalityErrorBound 1 3 C_new v ρ δ ε := by
    rw [jointOrthogonalityErrorBound_def, orthogonalityErrorBound_def, hsqrt]
    norm_num [C_new, v, ρ, ε]
  let μ₃ : Measure (Fin 3 → EuclideanSpace ℝ (Fin 1)) := Measure.pi fun _ : Fin 3 ↦ P
  let S_supp : Set (Fin 3 → EuclideanSpace ℝ (Fin 1)) :=
    {x | ∀ i : Fin 3, x i ∈ Metric.closedBall x0 15}
  have hS_supp_compl : μ₃ S_suppᶜ = 0 := by
    have hae : P (Metric.closedBall x0 15)ᶜ = 0 :=
      ae_iff.mp (TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure x0 15)
    have hsub : S_suppᶜ ⊆ ⋃ i : Fin 3, Function.eval i ⁻¹' (Metric.closedBall x0 15)ᶜ := by
      intro x hx
      simp only [S_supp, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hx
      rcases hx with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    refine measure_mono_null hsub ?_
    rw [measure_iUnion_null_iff]
    intro i
    rw [(measurePreserving_eval (fun _ : Fin 3 ↦ P) i).measure_preimage
      measurableSet_closedBall.compl.nullMeasurableSet]
    exact hae
  have hU_lt : centroidUpperBound 3 v δ < 3400 := by
    rw [centroidUpperBound_def]
    norm_num [v, δ]
  have hdisj : {x : Fin 3 → EuclideanSpace ℝ (Fin 1) |
      ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound 3 v δ} ⊆ S_suppᶜ := by
    intro x hx
    by_contra hx_supp
    rw [Set.notMem_compl_iff] at hx_supp
    have hcoord : ∀ i : Fin 3, 70 ≤ x i 0 := by
      intro i
      have hi := hx_supp i
      rw [Metric.mem_closedBall, dist_eq_norm, norm_fin_one] at hi
      have hsub0 : (x i - x0) 0 = x i 0 - 85 := by
        simp [x0]
      rw [hsub0, abs_le] at hi
      linarith
    have hmean0 : 70 ≤ (empiricalMean x) 0 := by
      rw [empiricalMean_def]
      have heval : (((3 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 3, x i) 0 =
          (3 : ℝ)⁻¹ * (x 0 0 + x 1 0 + x 2 0) := by
        simp [Fin.sum_univ_three]
        ring
      rw [heval]
      linarith [hcoord 0, hcoord 1, hcoord 2]
    have hnorm_ge : 4900 ≤ ‖empiricalMean x - c‖ ^ 2 := by
      dsimp [c]
      rw [sub_zero, norm_fin_one, sq_abs]
      nlinarith
    have hx' : ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound 3 v δ := hx
    linarith [hx', hU_lt]
  have hμ_upper_zero : μ₃.real {x : Fin 3 → EuclideanSpace ℝ (Fin 1) |
      ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound 3 v δ} = 0 := by
    have hzero : μ₃ {x : Fin 3 → EuclideanSpace ℝ (Fin 1) |
        ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound 3 v δ} = 0 :=
      measure_mono_null hdisj hS_supp_compl
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  have hμ_two_zero : μ₃.real {x : Fin 3 → EuclideanSpace ℝ (Fin 1) |
      centroidLowerBound 3 v δ ε ≤ ‖empiricalMean x - c‖ ^ 2 ∧
        ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound 3 v δ} = 0 := by
    have hle : μ₃.real {x : Fin 3 → EuclideanSpace ℝ (Fin 1) |
        centroidLowerBound 3 v δ ε ≤ ‖empiricalMean x - c‖ ^ 2 ∧
          ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound 3 v δ} ≤
        μ₃.real {x : Fin 3 → EuclideanSpace ℝ (Fin 1) |
          ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound 3 v δ} :=
      measureReal_mono (fun _ h ↦ h.2)
    have hnn : 0 ≤ μ₃.real {x : Fin 3 → EuclideanSpace ℝ (Fin 1) |
        centroidLowerBound 3 v δ ε ≤ ‖empiricalMean x - c‖ ^ 2 ∧
          ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound 3 v δ} :=
      measureReal_nonneg
    linarith
  refine ⟨P, c, v, C_new, ρ, δ, ε, by norm_num [v],
    ⟨by norm_num [δ], by norm_num [δ]⟩, ⟨by norm_num [ε], by norm_num [ε]⟩,
    ?_, ?_, hRεδ_pos, hRδ_pos, hP, ?_, ?_⟩
  · rw [hsqrt]; norm_num [ρ, v]
  · norm_num [ρ, v, ε]
  · linarith
  · linarith

/-- Explicit counterexample showing that the literal realization-level reading of Theorem 2 without
the centering condition $\|\bar{x} - c\|^2 \le U(k, \delta)$ fails even for $v = 1$,
$P_u = P_{\mathrm{new}} = \mathrm{TauCeti.Probability.uniformBallMeasure}\ 0\ 1$,
$x_i \in \mathbb{B}_n$, $\Delta > 0$, $\theta \in [\max(\Delta - v, 0), \Delta]$, and
$R_\delta < 1$: in dimension $n = 26$ with $k = 10$, $\delta = 3/5$, $x_i = e_0$, and
$\theta = \Delta = 1/5$, we have $p_n = \frac{1}{2}(1 - 45 (4/5)^{26}) > 2/5$ whereas
$P_{\mathrm{new}}(g^\ast = \ell_{\mathrm{new}}) \le \frac{1}{2}(24/25)^{13} < 3/10$. -/
theorem exists_counterexample_learning_from_few_without_centering :
    ∃ (P_u P_new : Measure (EuclideanSpace ℝ (Fin 26)))
      (c : EuclideanSpace ℝ (Fin 26))
      (x : Fin 10 → EuclideanSpace ℝ (Fin 26)),
      IsBoundedUnitBallDensityMeasure P_u 1 1 ∧
      IsBoundedBallDensityMeasure P_new c 1 1 1 ∧
      (∀ i : Fin 10, x i ∈ Metric.closedBall c 1) ∧
      0 < separationMargin x 1 (3 / 5) ∧
      (1 / 5 : ℝ) ∈ Set.Icc (max (separationMargin x 1 (3 / 5) - 1) 0)
        (separationMargin x 1 (3 / 5)) ∧
      orthogonalityErrorBound 26 10 1 1 1 (3 / 5) ≤ 1 ∧
      newClassProbBound 26 10 1 1 1 (3 / 5) (separationMargin x 1 (3 / 5)) (1 / 5) ∈ Set.Ioc 0 1 ∧
      preserveProbBound 26 1 1 (1 / 5) ∈ Set.Ioc 0 1 ∧
      ¬ IsFewShotGeneralizationSolution P_u P_new id (fun _ ↦ false)
        (linearThresholdHead (fun _ ↦ false) true (empiricalMean x) (1 / 5))
        true
        (newClassProbBound 26 10 1 1 1 (3 / 5) (separationMargin x 1 (3 / 5)) (1 / 5))
        (preserveProbBound 26 1 1 (1 / 5)) := by
  let c : EuclideanSpace ℝ (Fin 26) := 0
  let e0 : EuclideanSpace ℝ (Fin 26) := EuclideanSpace.single ⟨0, by decide⟩ (1 : ℝ)
  let x : Fin 10 → EuclideanSpace ℝ (Fin 26) := fun _ ↦ e0
  let P_u : Measure (EuclideanSpace ℝ (Fin 26)) := TauCeti.Probability.uniformBallMeasure 0 1
  let P_new : Measure (EuclideanSpace ℝ (Fin 26)) := TauCeti.Probability.uniformBallMeasure 0 1
  have hP_u : IsBoundedUnitBallDensityMeasure P_u 1 1 :=
    isBoundedUnitBallDensityMeasure_uniformBallMeasure (by decide)
  have hP_new_unit : IsBoundedUnitBallDensityMeasure P_new 1 1 :=
    isBoundedUnitBallDensityMeasure_uniformBallMeasure (by decide)
  have hP_new : IsBoundedBallDensityMeasure P_new c 1 1 1 :=
    hP_new_unit.isBoundedBallDensityMeasure
  have he0_norm : ‖e0‖ = 1 := by
    rw [PiLp.norm_single]
    norm_num
  have he0_ne : e0 ≠ 0 := by
    rw [← norm_ne_zero_iff, he0_norm]
    norm_num
  have hmean_eq : empiricalMean x = e0 := empiricalMean_const e0
  have hmem : ∀ i : Fin 10, x i ∈ Metric.closedBall c 1 := by
    intro _
    simp [x, c, Metric.mem_closedBall, dist_zero_right, he0_norm]
  have hU : centroidUpperBound 10 1 (3 / 5) = (4 / 5 : ℝ) ^ 2 := by
    rw [centroidUpperBound_def]
    norm_num
  have hΔ_eq : separationMargin x 1 (3 / 5) = 1 / 5 := by
    rw [separationMargin_def, hmean_eq, he0_norm, hU, Real.sqrt_sq (by norm_num)]
    norm_num
  have hΔ_pos : 0 < separationMargin x 1 (3 / 5) := by
    rw [hΔ_eq]; norm_num
  have hθ_mem : (1 / 5 : ℝ) ∈ Set.Icc (max (separationMargin x 1 (3 / 5) - 1) 0)
      (separationMargin x 1 (3 / 5)) := by
    rw [hΔ_eq]
    constructor <;> norm_num
  have hsqrt_δ : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    have h1 : (1 : ℝ) - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have horth_eq : orthogonalityErrorBound 26 10 1 1 1 (3 / 5) = 45 * (4 / 5 : ℝ) ^ 26 := by
    rw [orthogonalityErrorBound_def, hsqrt_δ]
    norm_num
  have horth_lt : orthogonalityErrorBound 26 10 1 1 1 (3 / 5) < 1 / 5 := by
    rw [horth_eq]
    norm_num
  have hpn_eq : newClassProbBound 26 10 1 1 1 (3 / 5) (separationMargin x 1 (3 / 5)) (1 / 5) =
      (1 / 2) * (1 - 45 * (4 / 5 : ℝ) ^ 26) := by
    rw [hΔ_eq, newClassProbBound_def, newClassCondProbBound_def, horth_eq]
    have hsqrt1 : Real.sqrt (1 ^ 2 - (1 / 5 - 1 / 5 : ℝ) ^ 2) = 1 := by norm_num
    rw [hsqrt1, one_mul, one_pow]
    norm_num
  have hpn_mem : newClassProbBound 26 10 1 1 1 (3 / 5)
      (separationMargin x 1 (3 / 5)) (1 / 5) ∈ Set.Ioc 0 1 := by
    rw [hpn_eq]
    constructor <;> norm_num
  have hpow26 : (Real.sqrt (1 - (1 / 5 : ℝ) ^ 2)) ^ 26 = (24 / 25 : ℝ) ^ 13 := by
    have h1 : 1 - (1 / 5 : ℝ) ^ 2 = 24 / 25 := by norm_num
    have hpow2 : (26 : ℕ) = 2 * 13 := by decide
    rw [h1, hpow2, pow_mul, Real.sq_sqrt (by norm_num)]
  have hpe_eq : preserveProbBound 26 1 1 (1 / 5) = 1 - (1 / 2) * (24 / 25 : ℝ) ^ 13 := by
    rw [preserveProbBound_def, one_mul, hpow26]
  have hpe_mem : preserveProbBound 26 1 1 (1 / 5) ∈ Set.Ioc 0 1 := by
    rw [hpe_eq]
    constructor <;> norm_num
  have hprob_new_le : P_new.real {y : EuclideanSpace ℝ (Fin 26) |
      compositeClassifier id
        (linearThresholdHead (fun _ ↦ false) true (empiricalMean x) (1 / 5)) y = true} ≤
      (1 / 2) * (24 / 25 : ℝ) ^ 13 := by
    have hset : {y : EuclideanSpace ℝ (Fin 26) |
        compositeClassifier id
          (linearThresholdHead (fun _ ↦ false) true (empiricalMean x) (1 / 5)) y = true} =
        {y : EuclideanSpace ℝ (Fin 26) | 0 ≤ ⟪NormedSpace.normalize e0, y⟫ - 1 / 5} := by
      ext y
      simp only [Set.mem_ofPred_eq, compositeClassifier_apply, id_eq, hmean_eq,
        linearThresholdHead_def]
      split_ifs with hy
      · exact iff_of_true rfl hy
      · exact iff_of_false not_false hy
    rw [hset]
    have hbound := hP_new_unit.measureReal_halfSpace_le (by decide : 0 < 26) he0_ne
      (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [one_mul, hpow26] at hbound
    exact hbound
  have hlt_pn : (1 / 2 : ℝ) * (24 / 25 : ℝ) ^ 13 <
      newClassProbBound 26 10 1 1 1 (3 / 5) (separationMargin x 1 (3 / 5)) (1 / 5) := by
    rw [hpn_eq]
    norm_num
  refine ⟨P_u, P_new, c, x, hP_u, hP_new, hmem, hΔ_pos, hθ_mem,
    by linarith, hpn_mem, hpe_mem, ?_⟩
  intro hsol
  rw [isFewShotGeneralizationSolution_def] at hsol
  linarith [hsol.1]

/-- Explicit counterexample showing that even with $v = 1$ and the centering condition
$\|\bar{x} - c\|^2 \le U(k, \delta)$ satisfied, when $R_\delta > 1$ and the conditional factor is
negative ($n = 1$, $k = 2$, $c = 2 e_0$, $v = 1$, $C_{\mathrm{new}, x} = 10$, $\rho = 1$,
$\delta = 3/5$, $\theta = \Delta$), the unguarded product `newClassProbBound` evaluates to $28 > 1$,
so `IsFewShotGeneralizationSolution` fails. -/
theorem exists_counterexample_learning_from_few_neg_factors :
    ∃ (P_u P_new : Measure (EuclideanSpace ℝ (Fin 1)))
      (c : EuclideanSpace ℝ (Fin 1))
      (x : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      IsBoundedUnitBallDensityMeasure P_u 1 1 ∧
      IsBoundedBallDensityMeasure P_new c 1 10 1 ∧
      (∀ i : Fin 2, x i ∈ Metric.closedBall c 1) ∧
      ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound 2 1 (3 / 5) ∧
      0 < separationMargin x 1 (3 / 5) ∧
      separationMargin x 1 (3 / 5) ∈ Set.Icc (max (separationMargin x 1 (3 / 5) - 1) 0)
        (separationMargin x 1 (3 / 5)) ∧
      newClassProbBound 1 2 10 1 1 (3 / 5) (separationMargin x 1 (3 / 5))
        (separationMargin x 1 (3 / 5)) = 28 ∧
      ¬ IsFewShotGeneralizationSolution P_u P_new id (fun _ ↦ false)
        (linearThresholdHead (fun _ ↦ false) true (empiricalMean x)
          (separationMargin x 1 (3 / 5)))
        true
        (newClassProbBound 1 2 10 1 1 (3 / 5) (separationMargin x 1 (3 / 5))
          (separationMargin x 1 (3 / 5)))
        (preserveProbBound 1 1 1 (separationMargin x 1 (3 / 5))) := by
  let c : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ c
  let P_u : Measure (EuclideanSpace ℝ (Fin 1)) := TauCeti.Probability.uniformBallMeasure 0 1
  let P_new : Measure (EuclideanSpace ℝ (Fin 1)) := TauCeti.Probability.uniformBallMeasure c 1
  have hP_u : IsBoundedUnitBallDensityMeasure P_u 1 1 :=
    isBoundedUnitBallDensityMeasure_uniformBallMeasure Nat.one_pos
  have hP_new_1 : IsBoundedBallDensityMeasure P_new c 1 1 1 := by
    simpa [P_new] using isBoundedBallDensityMeasure_uniformBallMeasure Nat.one_pos c one_pos
  have hP_new : IsBoundedBallDensityMeasure P_new c 1 10 1 := by
    rw [isBoundedBallDensityMeasure_iff] at hP_new_1 ⊢
    rcases hP_new_1 with ⟨hprob, hv, _, hρ, p, hp_meas, hp_bound, hP_eq⟩
    refine ⟨hprob, hv, by norm_num, hρ, p, hp_meas, fun y hy ↦ ⟨(hp_bound y hy).1, ?_⟩, hP_eq⟩
    refine (hp_bound y hy).2.trans ?_
    have hvol_pos : 0 < Metric.unitBallVolume 1 := Metric.unitBallVolume_pos 1
    gcongr
    norm_num
  have hP_new' := hP_new
  rw [isBoundedBallDensityMeasure_iff] at hP_new'
  have : IsProbabilityMeasure P_new := hP_new'.1
  have hc_norm : ‖c‖ = 2 := by
    rw [norm_smul, PiLp.norm_single]
    norm_num
  have hmean_eq : empiricalMean x = c := empiricalMean_const c
  have hmem : ∀ i : Fin 2, x i ∈ Metric.closedBall c 1 := by
    intro _
    simp [x]
  have hU : centroidUpperBound 2 1 (3 / 5) = 4 / 5 := by
    rw [centroidUpperBound_def]
    norm_num
  have hcenter : ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound 2 1 (3 / 5) := by
    rw [hmean_eq, sub_self, norm_zero, hU]
    norm_num
  have hΔ_pos : 0 < separationMargin x 1 (3 / 5) := by
    rw [separationMargin_def, hmean_eq, hc_norm, hU]
    have hsqrt_lt : Real.sqrt (4 / 5 : ℝ) < 2 := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        have hsq : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [hsq, Real.sqrt_sq (by norm_num)]
      rw [h4]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hθ_mem : separationMargin x 1 (3 / 5) ∈ Set.Icc (max (separationMargin x 1 (3 / 5) - 1) 0)
      (separationMargin x 1 (3 / 5)) := by
    refine ⟨max_le (by linarith) hΔ_pos.le, le_rfl⟩
  have hsqrt_δ : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    have h1 : (1 : ℝ) - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hpn_eq : newClassProbBound 1 2 10 1 1 (3 / 5) (separationMargin x 1 (3 / 5))
      (separationMargin x 1 (3 / 5)) = 28 := by
    rw [newClassProbBound_def, newClassCondProbBound_def, orthogonalityErrorBound_def, hsqrt_δ]
    have hsqrt1 : Real.sqrt (1 ^ 2 - (separationMargin x 1 (3 / 5) -
        separationMargin x 1 (3 / 5)) ^ 2) = 1 := by norm_num
    rw [hsqrt1]
    norm_num
  refine ⟨P_u, P_new, c, x, hP_u, hP_new, hmem, hcenter, hΔ_pos, hθ_mem, hpn_eq, ?_⟩
  intro hsol
  rw [isFewShotGeneralizationSolution_def, hpn_eq] at hsol
  have hle1 : P_new.real {u : EuclideanSpace ℝ (Fin 1) |
      compositeClassifier id
        (linearThresholdHead (fun _ ↦ false) true (empiricalMean x)
          (separationMargin x 1 (3 / 5))) u = true} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  linarith [hsol.1]

end Papers.arxiv_2104_12174
