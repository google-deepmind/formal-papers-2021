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

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2104_12174.SphericalCap

import Mathlib.Data.Finset.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# Pairwise Inner-Product Tail Bounds and Product-Measure Projections

Measurability, radius scaling identities, finite product-measure coordinate projections, `iIndepFun`
product reductions, and two-variable Fubini tail bounds for pairwise quasi-orthogonality and
spherical-shell events in `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Measurability and Scaling Identities**:
  - `Papers.arxiv_2104_12174.measurableSet_quasiOrthogonalEvent`,
    `Papers.arxiv_2104_12174.measurableSet_quasiOrthogonalScaledEvent`,
    `Papers.arxiv_2104_12174.measurableSet_annulusNormEvent`: Borel measurability of $A_1$,
    $A_{1,\mathrm{scaled}}$, and $A_2$.
  - `Papers.arxiv_2104_12174.quasiOrthogonalScaledEvent_eq_quasiOrthogonalEvent_mul`,
    `Papers.arxiv_2104_12174.generalOrthogonalityErrorBound_mul_eq`,
    `Papers.arxiv_2104_12174.generalJointOrthogonalityErrorBound_mul_eq`,
    `Papers.arxiv_2104_12174.generalOrthogonalityErrorBound_le_of_le_one`,
    `Papers.arxiv_2104_12174.generalJointOrthogonalityErrorBound_le_of_le_one`: exact scaling
    relations and $v \le 1$ comparisons for the error bounds.
- **Product-Measure Projections and `iIndepFun` Transfer**:
  - `Papers.arxiv_2104_12174.measurePreserving_pair_pi`,
    `Papers.arxiv_2104_12174.measureReal_eval_preimage_pi`,
    `Papers.arxiv_2104_12174.measureReal_pair_preimage_pi`,
    `Papers.arxiv_2104_12174.measureReal_iIndepFun_eq_pi`: measure-preserving coordinate
    projections and law equality for independent identically distributed random families.
- **Two-Variable Fubini Tail Bounds and Union-Bound Complement Estimates**:
  - `IsBoundedBallDensityMeasure.measureReal_prod_abs_inner_gt_le_of_bound`,
    `IsBoundedBallDensityMeasure.measureReal_prod_abs_inner_gt_le`,
    `IsBoundedBallDensityMeasure.measureReal_prod_abs_inner_gt_le_of_le_one`,
    `IsBoundedBallDensityMeasure.measureReal_prod_abs_inner_gt_sq_le`
    (in `Papers.arxiv_2104_12174`): two-variable Fubini probability bounds on $P \otimes P$.
  - `Papers.arxiv_2104_12174.measureReal_compl_quasiOrthogonalEvent_le_general`,
    `Papers.arxiv_2104_12174.measureReal_compl_annulusNormEvent_le`: Boole union-bound
    estimates for $A_1^c$ and $A_2^c$ under `Measure.pi`.

## Source correspondence

- `geomtery_few_shot_learning_v2.tex` (`arXiv:2104.12174v2`):
  - Section III.B, proof of Lemma 1 (`\label{eq:lem:orthogonality:1}`–
    `\label{eq:lem:orthogonality:5}`, lines 356–449): Fubini single-pair bounds and union bounds for
    $E_i$ and $B_i$.

## Formalization Notes

See `README.md#formalization-notes` regarding the radius-$v$ cap bound
`\label{eq:lem:orthogonality:2}` for $v > 1$ versus $v \le 1$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2104_12174

/-! ### 1. Measurability and Scaling Identities for Quasi-Orthogonality Events -/

/-- The pairwise quasi-orthogonality event `quasiOrthogonalEvent c v δ` is Borel measurable. -/
theorem measurableSet_quasiOrthogonalEvent {n k : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (v δ : ℝ) :
    MeasurableSet (quasiOrthogonalEvent (k := k) c v δ) := by
  have hEq : quasiOrthogonalEvent (k := k) c v δ =
      ⋂ i : Fin k, ⋂ j : Fin k,
        if i ≠ j then
          {x : Fin k → EuclideanSpace ℝ (Fin n) | |⟪x i - c, x j - c⟫| ≤ δ * v}
        else Set.univ := by
    ext x
    simp [quasiOrthogonalEvent_def]
  rw [hEq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  split_ifs
  · exact (isClosed_le
      ((((continuous_apply i).sub continuous_const).inner
        ((continuous_apply j).sub continuous_const)).abs)
      continuous_const).measurableSet
  · exact MeasurableSet.univ

/-- The homogeneously scaled event `quasiOrthogonalScaledEvent c v δ` coincides with
`quasiOrthogonalEvent c v (δ * v)`. -/
theorem quasiOrthogonalScaledEvent_eq_quasiOrthogonalEvent_mul {n k : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (v δ : ℝ) :
    quasiOrthogonalScaledEvent (k := k) c v δ =
      quasiOrthogonalEvent (k := k) c v (δ * v) := by
  ext x
  simp only [mem_quasiOrthogonalScaledEvent_iff, mem_quasiOrthogonalEvent_iff]
  have hmul : δ * v * v = δ * v ^ 2 := by ring
  simp [hmul]

/-- The homogeneously scaled quasi-orthogonality event `quasiOrthogonalScaledEvent c v δ` is Borel
measurable. -/
theorem measurableSet_quasiOrthogonalScaledEvent {n k : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (v δ : ℝ) :
    MeasurableSet (quasiOrthogonalScaledEvent (k := k) c v δ) := by
  rw [quasiOrthogonalScaledEvent_eq_quasiOrthogonalEvent_mul]
  exact measurableSet_quasiOrthogonalEvent c v (δ * v)

/-- The spherical-shell event `annulusNormEvent c v ε` is Borel measurable. -/
theorem measurableSet_annulusNormEvent {n k : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (v ε : ℝ) :
    MeasurableSet (annulusNormEvent (k := k) c v ε) := by
  have hEq : annulusNormEvent (k := k) c v ε =
      ⋂ i : Fin k, {x : Fin k → EuclideanSpace ℝ (Fin n) | (1 - ε) * v ≤ ‖x i - c‖} := by
    ext x
    simp [annulusNormEvent_def]
  rw [hEq]
  refine MeasurableSet.iInter fun i ↦ ?_
  exact (isClosed_le continuous_const
    (((continuous_apply i).sub continuous_const).norm)).measurableSet

/-- For $v \ge 0$, `generalOrthogonalityErrorBound n k C_new v ρ (δ * v)` equals
`orthogonalityErrorBound n k C_new v ρ δ`. -/
theorem generalOrthogonalityErrorBound_mul_eq (n k : ℕ) (C_new : ℝ) {v : ℝ}
    (hv : 0 ≤ v) (ρ δ : ℝ) :
    generalOrthogonalityErrorBound n k C_new v ρ (δ * v) =
      orthogonalityErrorBound n k C_new v ρ δ := by
  rw [generalOrthogonalityErrorBound_def, orthogonalityErrorBound_def]
  have hrad : ρ * Real.sqrt (v ^ 2 - (δ * v) ^ 2) = ρ * v * Real.sqrt (1 - δ ^ 2) := by
    have hEq : v ^ 2 - (δ * v) ^ 2 = v ^ 2 * (1 - δ ^ 2) := by ring
    rw [hEq, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv, ← mul_assoc]
  rw [hrad]

/-- For $v \ge 0$, `generalJointOrthogonalityErrorBound n k C_new v ρ (δ * v) ε` equals
`jointOrthogonalityErrorBound n k C_new v ρ δ ε`. -/
theorem generalJointOrthogonalityErrorBound_mul_eq (n k : ℕ) (C_new : ℝ) {v : ℝ}
    (hv : 0 ≤ v) (ρ δ ε : ℝ) :
    generalJointOrthogonalityErrorBound n k C_new v ρ (δ * v) ε =
      jointOrthogonalityErrorBound n k C_new v ρ δ ε := by
  rw [generalJointOrthogonalityErrorBound_def, jointOrthogonalityErrorBound_def,
    generalOrthogonalityErrorBound_mul_eq n k C_new hv ρ δ]

/-- For $0 \le v \le 1$, $C_{\mathrm{new}} \ge 0$, and $\rho \ge 0$,
`generalOrthogonalityErrorBound n k C_new v ρ δ ≤ orthogonalityErrorBound n k C_new v ρ δ`. -/
theorem generalOrthogonalityErrorBound_le_of_le_one (n k : ℕ) {C_new v ρ : ℝ}
    (hC : 0 ≤ C_new) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hρ : 0 ≤ ρ) (δ : ℝ) :
    generalOrthogonalityErrorBound n k C_new v ρ δ ≤
      orthogonalityErrorBound n k C_new v ρ δ := by
  rw [generalOrthogonalityErrorBound_def, orthogonalityErrorBound_def]
  have hk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rcases k with _ | k
    · norm_num
    · push_cast
      ring_nf
      positivity
  have hrad : ρ * Real.sqrt (v ^ 2 - δ ^ 2) ≤ ρ * v * Real.sqrt (1 - δ ^ 2) := by
    calc ρ * Real.sqrt (v ^ 2 - δ ^ 2)
        ≤ ρ * (v * Real.sqrt (1 - δ ^ 2)) :=
          mul_le_mul_of_nonneg_left (sqrt_sq_sub_sq_le_mul_sqrt_one_sub_sq hv0 hv1) hρ
      _ = ρ * v * Real.sqrt (1 - δ ^ 2) := by ring
  gcongr

/-- For $0 \le v \le 1$, $C_{\mathrm{new}} \ge 0$, and $\rho \ge 0$,
`generalJointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
jointOrthogonalityErrorBound n k C_new v ρ δ ε`. -/
theorem generalJointOrthogonalityErrorBound_le_of_le_one (n k : ℕ) {C_new v ρ : ℝ}
    (hC : 0 ≤ C_new) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hρ : 0 ≤ ρ) (δ ε : ℝ) :
    generalJointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      jointOrthogonalityErrorBound n k C_new v ρ δ ε := by
  rw [generalJointOrthogonalityErrorBound_def, jointOrthogonalityErrorBound_def]
  linarith [generalOrthogonalityErrorBound_le_of_le_one n k hC hv0 hv1 hρ δ]

/-! ### 2. Product-Measure Coordinate Projections and `iIndepFun` Transfer -/

/-- For distinct indices $i \ne j$ in a finite index type $\iota$ and a probability measure $P$,
the pair projection $x \mapsto (x_i, x_j)$ is measure-preserving from
`Measure.pi (fun _ : ι ↦ P)` to `P.prod P`. -/
theorem measurePreserving_pair_pi {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun x : ι → α ↦ (x i, x j))
      (Measure.pi fun _ : ι ↦ P) (P.prod P) := by
  classical
  have hmeas : Measurable (fun x : ι → α ↦ (x i, x j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  refine ⟨hmeas, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (hs.prod ht)]
  let f : ι → Set α := fun l ↦ if l = i then s else t
  have hpre : (fun x : ι → α ↦ (x i, x j)) ⁻¹' (s ×ˢ t) =
      ((({i, j} : Finset ι) : Set ι).pi f) := by
    ext x
    simp [f, hij.symm]
  rw [hpre, Measure.pi_pi_finset, Finset.prod_pair hij]
  simp [f, hij.symm]

/-- Under `Measure.pi (fun _ : ι ↦ P)` for a probability measure $P$, the real measure of the
single-coordinate preimage `Function.eval i ⁻¹' S` of a measurable set $S$ equals `P.real S`. -/
theorem measureReal_eval_preimage_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (i : ι) {S : Set α} (hS : MeasurableSet S) :
    (Measure.pi fun _ : ι ↦ P).real (Function.eval i ⁻¹' S) = P.real S := by
  rw [measureReal_def, measureReal_def,
    (measurePreserving_eval (fun _ : ι ↦ P) i).measure_preimage hS.nullMeasurableSet]

/-- Under `Measure.pi (fun _ : ι ↦ P)` for a probability measure $P$, the real measure of a
pair-coordinate preimage `(fun x ↦ (x i, x j)) ⁻¹' S` ($i \ne j$) of a measurable set
$S \subseteq \alpha \times \alpha$ equals `(P.prod P).real S`. -/
theorem measureReal_pair_preimage_pi {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {i j : ι} (hij : i ≠ j) {S : Set (α × α)} (hS : MeasurableSet S) :
    (Measure.pi fun _ : ι ↦ P).real ((fun x : ι → α ↦ (x i, x j)) ⁻¹' S) =
      (P.prod P).real S := by
  rw [measureReal_def, measureReal_def,
    (measurePreserving_pair_pi P hij).measure_preimage hS.nullMeasurableSet]

/-- If `X : Fin k → Ω → EuclideanSpace ℝ (Fin n)` is an independent family of random vectors on a
probability space `(Ω, μ)` with common marginal `P`, then the real probability of any measurable
sample event `S` under `μ` equals its probability under `Measure.pi (fun _ : Fin k ↦ P)`. -/
theorem measureReal_iIndepFun_eq_pi {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n k : ℕ}
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hX_law : ∀ i, μ.map (X i) = P)
    {S : Set (Fin k → EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    μ.real {ω : Ω | (fun i ↦ X i ω) ∈ S} =
      (Measure.pi fun _ : Fin k ↦ P).real S := by
  have htuple_meas : Measurable (fun ω (i : Fin k) ↦ X i ω) :=
    Measurable.of_eval hX_meas
  have hmap : μ.map (fun ω (i : Fin k) ↦ X i ω) = Measure.pi (fun _ : Fin k ↦ P) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)).mp h_indep]
    simp [hX_law]
  change μ.real ((fun ω (i : Fin k) ↦ X i ω) ⁻¹' S) = (Measure.pi fun _ : Fin k ↦ P).real S
  rw [measureReal_def, measureReal_def, ← Measure.map_apply htuple_meas hS, hmap]

/-! ### 3. Two-Variable Fubini Bounds and Union-Bound Complement Estimates -/

/-- Parametric Fubini bound for the two-variable inner-product tail event under `P.prod P`:
if $P$ is supported on `Metric.closedBall c v` with $v > 0$ and for every $z \ne 0$ we have
$P(|\langle \frac{z}{\|z\|}, y - c \rangle| > \delta_{\mathrm{cut}}) \le B$
($\delta_{\mathrm{cut}} \ge 0$, $B \ge 0$), then
$(P \otimes P)(|\langle x - c, y - c \rangle| > \delta_{\mathrm{cut}} v) \le B$. -/
theorem IsBoundedBallDensityMeasure.measureReal_prod_abs_inner_gt_le_of_bound {n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C ρ)
    {δ_cut B : ℝ} (hδ : 0 ≤ δ_cut) (hB : 0 ≤ B)
    (hbound : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 →
      P.real {y : EuclideanSpace ℝ (Fin n) | δ_cut < |⟪NormedSpace.normalize z, y - c⟫|} ≤ B) :
    (P.prod P).real
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        δ_cut * v < |⟪p.1 - c, p.2 - c⟫|} ≤ B := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  have hv : 0 < v := hP'.2.1
  let S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p | δ_cut * v < |⟪p.1 - c, p.2 - c⟫|}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const
      (((continuous_fst.sub continuous_const).inner
        (continuous_snd.sub continuous_const)).abs)).measurableSet
  have hae_ball : ∀ᵐ x ∂P, x ∈ Metric.closedBall c v := by
    rw [ae_iff]
    exact hP.measure_compl_closedBall
  have hae_slice : ∀ᵐ x ∂P, P (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal B := by
    filter_upwards [hae_ball] with x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    by_cases hxc : x - c = 0
    · have hemp : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, hxc, inner_zero_left, abs_zero,
          Set.mem_empty_iff_false, iff_false, not_lt]
        positivity
      simp [hemp]
    · have hsub : Prod.mk x ⁻¹' S ⊆
          {y : EuclideanSpace ℝ (Fin n) |
            δ_cut < |⟪NormedSpace.normalize (x - c), y - c⟫|} := by
        intro y hy
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq] at hy ⊢
        have hnorm_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr hxc
        have hinner_eq : |⟪x - c, y - c⟫| =
            ‖x - c‖ * |⟪NormedSpace.normalize (x - c), y - c⟫| := by
          rw [NormedSpace.normalize, real_inner_smul_left, abs_mul, abs_inv, abs_norm,
             mul_inv_cancel_left₀ hnorm_pos.ne']
        have hle : |⟪x - c, y - c⟫| ≤ |⟪NormedSpace.normalize (x - c), y - c⟫| * v := by
          rw [hinner_eq, mul_comm]
          exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
        exact lt_of_mul_lt_mul_right (hy.trans_le hle) hv.le
      have h1 : P (Prod.mk x ⁻¹' S) ≤
          P {y : EuclideanSpace ℝ (Fin n) |
            δ_cut < |⟪NormedSpace.normalize (x - c), y - c⟫|} :=
        measure_mono hsub
      have h2 : P {y : EuclideanSpace ℝ (Fin n) |
            δ_cut < |⟪NormedSpace.normalize (x - c), y - c⟫|} ≤
          ENNReal.ofReal B := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
        exact ENNReal.ofReal_le_ofReal (hbound (x - c) hxc)
      exact h1.trans h2
  have hprod_le : (P.prod P) S ≤ ENNReal.ofReal B := by
    rw [Measure.prod_apply hS_meas]
    calc ∫⁻ x, P (Prod.mk x ⁻¹' S) ∂P
        ≤ ∫⁻ _, ENNReal.ofReal B ∂P := lintegral_mono_ae hae_slice
      _ = ENNReal.ofReal B := by simp
  rw [measureReal_def, ← ENNReal.toReal_ofReal hB]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le

/-- Under `IsBoundedBallDensityMeasure P c v C ρ` ($n > 0$, $\delta \ge 0$), two independent draws
$(x_1, x_2) \sim P \otimes P$ satisfy
$$(P \otimes P)(|\langle x_1 - c, x_2 - c \rangle| > \delta v) \le
C \left(\rho \sqrt{v^2 - \delta^2}\right)^n.$$ -/
theorem IsBoundedBallDensityMeasure.measureReal_prod_abs_inner_gt_le {n : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C ρ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (P.prod P).real
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        δ * v < |⟪p.1 - c, p.2 - c⟫|} ≤
      C * (ρ * Real.sqrt (v ^ 2 - δ ^ 2)) ^ n := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have hC : 0 ≤ C := hP'.2.2.1.le
  have hρ : 0 ≤ ρ := hP'.2.2.2.1.le
  refine hP.measureReal_prod_abs_inner_gt_le_of_bound hδ (by positivity) ?_
  intro z hz
  exact hP.measureReal_abs_inner_gt_le hn hz hδ

/-- Under `IsBoundedBallDensityMeasure P c v C ρ` with $v \le 1$ ($n > 0$, $\delta \ge 0$), two
independent draws $(x_1, x_2) \sim P \otimes P$ satisfy
$$(P \otimes P)(|\langle x_1 - c, x_2 - c \rangle| > \delta v) \le
C \left(\rho v \sqrt{1 - \delta^2}\right)^n.$$ -/
theorem IsBoundedBallDensityMeasure.measureReal_prod_abs_inner_gt_le_of_le_one {n : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C ρ) (hv1 : v ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (P.prod P).real
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        δ * v < |⟪p.1 - c, p.2 - c⟫|} ≤
      C * (ρ * v * Real.sqrt (1 - δ ^ 2)) ^ n := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have hv0 : 0 ≤ v := hP'.2.1.le
  have hC : 0 ≤ C := hP'.2.2.1.le
  have hρ : 0 ≤ ρ := hP'.2.2.2.1.le
  refine hP.measureReal_prod_abs_inner_gt_le_of_bound hδ (by positivity) ?_
  intro z hz
  exact hP.measureReal_abs_inner_gt_le_of_le_one hn hv1 hz hδ

/-- Under `IsBoundedBallDensityMeasure P c v C ρ` for arbitrary $v > 0$ ($n > 0$, $\delta \ge 0$),
two independent draws $(x_1, x_2) \sim P \otimes P$ satisfy the homogeneously scaled bound
$$(P \otimes P)(|\langle x_1 - c, x_2 - c \rangle| > \delta v^2) \le
C \left(\rho v \sqrt{1 - \delta^2}\right)^n.$$ -/
theorem IsBoundedBallDensityMeasure.measureReal_prod_abs_inner_gt_sq_le {n : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C ρ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (P.prod P).real
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        δ * v ^ 2 < |⟪p.1 - c, p.2 - c⟫|} ≤
      C * (ρ * v * Real.sqrt (1 - δ ^ 2)) ^ n := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have hv0 : 0 ≤ v := hP'.2.1.le
  have h1 := hP.measureReal_prod_abs_inner_gt_le hn (mul_nonneg hδ hv0)
  have hmul : δ * v * v = δ * v ^ 2 := by ring
  have hrad : ρ * Real.sqrt (v ^ 2 - (δ * v) ^ 2) = ρ * v * Real.sqrt (1 - δ ^ 2) := by
    have hEq : v ^ 2 - (δ * v) ^ 2 = v ^ 2 * (1 - δ ^ 2) := by ring
    rw [hEq, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv0, ← mul_assoc]
  rwa [hmul, hrad] at h1

/-- The cardinality of the strictly ordered pair set
$\{(i, j) \in \mathrm{Fin}\ k \times \mathrm{Fin}\ k \mid i < j\}$, cast to $\mathbb{R}$, equals
$\frac{k(k - 1)}{2}$. -/
private lemma card_upperPairs_cast_real (k : ℕ) :
    (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2)).card : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  let s : Finset (Fin k) := Finset.univ
  let u : Finset (Fin k × Fin k) :=
    (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2)
  let v : Finset (Fin k × Fin k) :=
    (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.2 < p.1)
  have hdisj : Disjoint u v := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [u, v, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hunion : u ∪ v = s.offDiag := by
    ext ⟨i, j⟩
    simp only [u, v, s, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_iff_lt_or_gt]
  have hswap : u.card = v.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [u, v, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
      simp only [u, v, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hcard_off : (s.offDiag).card = k * k - k := by
    simp [s]
  have htwo_nat : 2 * u.card = k * k - k := by
    have h1 : (u ∪ v).card = u.card + v.card := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard_off, ← hswap] at h1
    omega
  have htwo_real : 2 * (u.card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    have hcast : ((2 * u.card : ℕ) : ℝ) = ((k * k - k : ℕ) : ℝ) := by
      exact_mod_cast htwo_nat
    have hle : k ≤ k * k := Nat.le_mul_self k
    rw [Nat.cast_mul, Nat.cast_two, Nat.cast_sub hle, Nat.cast_mul] at hcast
    linarith
  linarith

/-- Upper bound on the complement probability of `quasiOrthogonalEvent c v δ` under
`Measure.pi (fun _ : Fin k ↦ P)` for arbitrary $v > 0$:
$$P^{\otimes k}(A_1^c) \le R_{\delta,\mathrm{gen}}(n, k, v, \rho, \delta).$$ -/
theorem measureReal_compl_quasiOrthogonalEvent_le_general {n k : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin k ↦ P).real (quasiOrthogonalEvent (k := k) c v δ)ᶜ ≤
      generalOrthogonalityErrorBound n k C_new v ρ δ := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  let μ_k : Measure (Fin k → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin k ↦ P
  let u : Finset (Fin k × Fin k) :=
    (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2)
  let S_pair : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {q | δ * v < |⟪q.1 - c, q.2 - c⟫|}
  have hS_pair_meas : MeasurableSet S_pair :=
    (isOpen_lt continuous_const
      (((continuous_fst.sub continuous_const).inner
        (continuous_snd.sub continuous_const)).abs)).measurableSet
  let badPair : Fin k × Fin k → Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
    fun p ↦ (fun x : Fin k → EuclideanSpace ℝ (Fin n) ↦ (x p.1, x p.2)) ⁻¹' S_pair
  have hsub : (quasiOrthogonalEvent (k := k) c v δ)ᶜ ⊆ ⋃ p ∈ u, badPair p := by
    intro x hx
    simp only [quasiOrthogonalEvent_def, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
      not_le] at hx
    rcases hx with ⟨i, j, hij, hgt⟩
    simp only [Set.mem_iUnion, exists_prop]
    rcases lt_or_gt_of_ne hij with hlt | hgt_idx
    · refine ⟨(i, j), ?_, hgt⟩
      simp [u, hlt]
    · refine ⟨(j, i), ?_, ?_⟩
      · simp [u, hgt_idx]
      · simp only [badPair, S_pair, Set.mem_preimage, Set.mem_ofPred_eq,
          real_inner_comm (x i - c) (x j - c)]
        exact hgt
  have h1 : μ_k.real (quasiOrthogonalEvent (k := k) c v δ)ᶜ ≤
      μ_k.real (⋃ p ∈ u, badPair p) :=
    measureReal_mono hsub (measure_ne_top μ_k _)
  have h2 : μ_k.real (⋃ p ∈ u, badPair p) ≤ ∑ p ∈ u, μ_k.real (badPair p) :=
    measureReal_biUnion_finset_le u badPair
  have hpair_le : ∀ p ∈ u, μ_k.real (badPair p) ≤
      C_new * (ρ * Real.sqrt (v ^ 2 - δ ^ 2)) ^ n := by
    intro p hp
    simp only [u, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [measureReal_pair_preimage_pi P hp.ne hS_pair_meas]
    exact hP.measureReal_prod_abs_inner_gt_le hn hδ
  have h3 : ∑ p ∈ u, μ_k.real (badPair p) ≤
      ∑ _p ∈ u, C_new * (ρ * Real.sqrt (v ^ 2 - δ ^ 2)) ^ n :=
    Finset.sum_le_sum hpair_le
  rw [Finset.sum_const, nsmul_eq_mul, card_upperPairs_cast_real k] at h3
  have hEq : ((k : ℝ) * ((k : ℝ) - 1) / 2) * (C_new * (ρ * Real.sqrt (v ^ 2 - δ ^ 2)) ^ n) =
      generalOrthogonalityErrorBound n k C_new v ρ δ := by
    rw [generalOrthogonalityErrorBound_def]
    ring
  linarith

/-- Upper bound on the complement probability of `annulusNormEvent c v ε` under
`Measure.pi (fun _ : Fin k ↦ P)` ($n > 0$, $\varepsilon \le 1$):
$$P^{\otimes k}(A_2^c) \le C_{\mathrm{new}} k (\rho v (1 - \varepsilon))^n.$$ -/
theorem measureReal_compl_annulusNormEvent_le {n k : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) {ε : ℝ} (hε1 : ε ≤ 1) :
    (Measure.pi fun _ : Fin k ↦ P).real (annulusNormEvent (k := k) c v ε)ᶜ ≤
      C_new * (k : ℝ) * (ρ * v * (1 - ε)) ^ n := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  let μ_k : Measure (Fin k → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin k ↦ P
  let S_norm : Set (EuclideanSpace ℝ (Fin n)) := {y | ‖y - c‖ < (1 - ε) * v}
  have hS_norm_meas : MeasurableSet S_norm :=
    (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const).measurableSet
  have hsub : (annulusNormEvent (k := k) c v ε)ᶜ ⊆
      ⋃ i : Fin k, Function.eval i ⁻¹' S_norm := by
    intro x hx
    simp only [annulusNormEvent_def, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
      not_le] at hx
    rcases hx with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have h1 : μ_k.real (annulusNormEvent (k := k) c v ε)ᶜ ≤
      μ_k.real (⋃ i : Fin k, Function.eval i ⁻¹' S_norm) :=
    measureReal_mono hsub (measure_ne_top μ_k _)
  have h2 : μ_k.real (⋃ i : Fin k, Function.eval i ⁻¹' S_norm) ≤
      ∑ i : Fin k, μ_k.real (Function.eval i ⁻¹' S_norm) :=
    measureReal_iUnion_fintype_le _
  have h3 : ∑ i : Fin k, μ_k.real (Function.eval i ⁻¹' S_norm) ≤
      ∑ _i : Fin k, C_new * (ρ * v * (1 - ε)) ^ n := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [measureReal_eval_preimage_pi P i hS_norm_meas]
    exact hP.measureReal_norm_sub_lt_le hn hε1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

end Papers.arxiv_2104_12174
