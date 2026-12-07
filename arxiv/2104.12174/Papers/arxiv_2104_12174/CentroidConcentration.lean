module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Y. Tyukin, Alexander N. Gorban,
   Muhammad H. Alkhudaydi, Qinghua Zhou, "Demystification of Few-shot and One-shot Learning",
   arXiv:2104.12174 (v2), https://arxiv.org/abs/2104.12174, DOI:
   https://doi.org/10.1109/IJCNN52387.2021.9534395. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12174.QuasiOrthogonality

import Mathlib.Data.Finset.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Empirical Centroid Concentration in High Dimension

Formalization of Lemma 2 of Section III.B of `arXiv:2104.12174v2`: algebraic expansion of the
empirical centroid squared error $\|\bar{x} - c\|^2$, deterministic two-sided bounds on
quasi-orthogonal and shell-concentrated samples, Borel measurability of centroid events, and
high-dimensional concentration bounds under both `Measure.pi` and `ProbabilityTheory.iIndepFun`
across all three valid radius-$v$ scaling regimes ($v \le 1$, arbitrary $v > 0$ with
$\sqrt{v^2 - \delta^2}$, and homogeneously scaled $\delta v^2$).

## Main declarations

- **Empirical Mean Squared-Distance Identity and Deterministic Centroid Bounds**:
  - `Papers.arxiv_2104_12174.continuous_empiricalMean`,
    `Papers.arxiv_2104_12174.measurableSet_norm_empiricalMean_sub_sq_le`,
    `Papers.arxiv_2104_12174.measurableSet_norm_empiricalMean_sub_sq_mem_Icc`: continuity of the
    empirical mean and Borel measurability of centroid concentration events.
  - `Papers.arxiv_2104_12174.empiricalMean_sub_eq`,
    `Papers.arxiv_2104_12174.norm_empiricalMean_sub_sq_eq`: algebraic decomposition
    $$\|\bar{x} - c\|^2 = \frac{1}{k^2} \sum_{i=1}^k \|x_i - c\|^2 +
    \frac{1}{k^2} \sum_{i \ne j} \langle x_i - c, x_j - c \rangle.$$
  - `Papers.arxiv_2104_12174.abs_offDiag_inner_sum_le`,
    `Papers.arxiv_2104_12174.norm_empiricalMean_sub_sq_le_of_quasiOrthogonal`,
    `Papers.arxiv_2104_12174.centroidLowerBound_le_norm_empiricalMean_sub_sq`: deterministic
    bounds $L(k, \delta, \varepsilon) \le \|\bar{x} - c\|^2 \le U(k, \delta)$.
  - `Papers.arxiv_2104_12174.centroidUpperBound_mul_eq`,
    `Papers.arxiv_2104_12174.centroidLowerBound_mul_eq`: scaling identities relating
    $U, L$ at $\delta v$ with $U_{\mathrm{scaled}}, L_{\mathrm{scaled}}$.
- **High-Dimensional Centroid Concentration (`Measure.pi` and `iIndepFun`)**:
  - `Papers.arxiv_2104_12174.measure_compl_forall_mem_closedBall_eq_zero`: product support has
    full `Measure.pi` probability.
  - `Papers.arxiv_2104_12174.measureReal_centroid_twoSided_ge_general`,
    `Papers.arxiv_2104_12174.measureReal_centroid_upper_ge_general`,
    `Papers.arxiv_2104_12174.measureReal_centroid_twoSided_ge_of_le_one`,
    `Papers.arxiv_2104_12174.measureReal_centroid_upper_ge_of_le_one`,
    `Papers.arxiv_2104_12174.measureReal_centroidScaled_twoSided_ge`,
    `Papers.arxiv_2104_12174.measureReal_centroidScaled_upper_ge`: Lemma 2 under `Measure.pi`.
  - `Papers.arxiv_2104_12174.measureReal_iIndepFun_centroid_twoSided_ge_general`,
    `Papers.arxiv_2104_12174.measureReal_iIndepFun_centroid_upper_ge_general`,
    `Papers.arxiv_2104_12174.measureReal_iIndepFun_centroid_twoSided_ge_of_le_one`,
    `Papers.arxiv_2104_12174.measureReal_iIndepFun_centroid_upper_ge_of_le_one`,
    `Papers.arxiv_2104_12174.measureReal_iIndepFun_centroidScaled_twoSided_ge`,
    `Papers.arxiv_2104_12174.measureReal_iIndepFun_centroidScaled_upper_ge`: Lemma 2 for any
    `ProbabilityTheory.iIndepFun` family of random vectors.

## Source correspondence

- `geomtery_few_shot_learning_v2.tex` (`arXiv:2104.12174v2`):
  - Section III.B, Lemma 2 (Eq. (19)–(20), lines 464–510): all declarations above.

## Formalization notes

- Lemma 2 inherits the radius-$v$ cap-scaling behavior of Lemma 1
  through $R_\delta(n, k, v, \rho, \delta)$ and $R_{\varepsilon,\delta}$: the stated bounds hold
  for $0 < v \le 1$, and for arbitrary $v > 0$ hold either with $(v^2 - \delta^2)^{1/2}$ or with
  the homogeneously scaled bounds $U_{\mathrm{scaled}}, L_{\mathrm{scaled}}$. For $v > 1$ the
  unscaled bounds are refuted in `Papers/arxiv_2104_12174/Counterexamples.lean`. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2104_12174

/-! ### 1. Continuity, Measurability, and Algebraic Centroid Identities -/

/-- Continuity of `empiricalMean` on `Fin k → EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_empiricalMean {n k : ℕ} :
    Continuous (fun x : Fin k → EuclideanSpace ℝ (Fin n) ↦ empiricalMean x) := by
  simp_rw [empiricalMean_def]
  fun_prop

/-- Borel measurability of the upper centroid concentration event
$\{x \mid \|\bar{x} - c\|^2 \le U\}$. -/
theorem measurableSet_norm_empiricalMean_sub_sq_le {n k : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (U : ℝ) :
    MeasurableSet
      {x : Fin k → EuclideanSpace ℝ (Fin n) | ‖empiricalMean x - c‖ ^ 2 ≤ U} :=
  (isClosed_le (((continuous_empiricalMean.sub continuous_const).norm).pow 2)
    continuous_const).measurableSet

/-- Borel measurability of the two-sided centroid concentration event
$\{x \mid L \le \|\bar{x} - c\|^2 \le U\}$. -/
theorem measurableSet_norm_empiricalMean_sub_sq_mem_Icc {n k : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (L U : ℝ) :
    MeasurableSet
      {x : Fin k → EuclideanSpace ℝ (Fin n) |
        L ≤ ‖empiricalMean x - c‖ ^ 2 ∧ ‖empiricalMean x - c‖ ^ 2 ≤ U} :=
  (isClosed_le continuous_const
    (((continuous_empiricalMean.sub continuous_const).norm).pow 2)).measurableSet.inter
    (measurableSet_norm_empiricalMean_sub_sq_le c U)

/-- For a nonempty sample $x : \mathrm{Fin}\ k \to \mathbb{R}^n$ and center $c \in \mathbb{R}^n$,
$$\bar{x} - c = \frac{1}{k} \sum_{i=1}^k (x_i - c).$$ -/
theorem empiricalMean_sub_eq {n k : ℕ} [NeZero k]
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) :
    empiricalMean x - c = (k : ℝ)⁻¹ • ∑ i : Fin k, (x i - c) := by
  rw [Finset.sum_sub_distrib, smul_sub, ← empiricalMean_def, ← empiricalMean_def,
    empiricalMean_const]

/-- Algebraic expansion of the squared distance $\|\bar{x} - c\|^2$ into diagonal and off-diagonal
inner-product sums:
$$\|\bar{x} - c\|^2 = \frac{1}{k^2} \sum_{i=1}^k \|x_i - c\|^2 +
\frac{1}{k^2} \sum_{i \ne j} \langle x_i - c, x_j - c \rangle.$$ -/
theorem norm_empiricalMean_sub_sq_eq {n k : ℕ} [NeZero k]
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) :
    ‖empiricalMean x - c‖ ^ 2 =
      (1 / (k : ℝ) ^ 2) * ∑ i : Fin k, ‖x i - c‖ ^ 2 +
        (1 / (k : ℝ) ^ 2) *
          ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, ⟪x p.1 - c, x p.2 - c⟫ := by
  rw [← real_inner_self_eq_norm_sq, empiricalMean_sub_eq, real_inner_smul_left,
    real_inner_smul_right]
  have hsum : ⟪∑ i : Fin k, (x i - c), ∑ j : Fin k, (x j - c)⟫ =
      ∑ i : Fin k, ‖x i - c‖ ^ 2 +
        ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, ⟪x p.1 - c, x p.2 - c⟫ := by
    let s : Finset (Fin k) := Finset.univ
    rw [sum_inner]
    simp_rw [inner_sum]
    have hprod : (∑ i ∈ s, ∑ j ∈ s, ⟪x i - c, x j - c⟫) =
        ∑ p ∈ s ×ˢ s, ⟪x p.1 - c, x p.2 - c⟫ :=
      (Finset.sum_product' s s (fun i j ↦ ⟪x i - c, x j - c⟫)).symm
    change (∑ i ∈ s, ∑ j ∈ s, ⟪x i - c, x j - c⟫) =
      ∑ i ∈ s, ‖x i - c‖ ^ 2 + ∑ p ∈ s.offDiag, ⟪x p.1 - c, x p.2 - c⟫
    rw [hprod, ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag s)]
    congr 1
    rw [Finset.diag, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact real_inner_self_eq_norm_sq (x i - c)
  rw [hsum]
  ring

/-- The cardinality of `(Finset.univ : Finset (Fin k)).offDiag`, cast to $\mathbb{R}$, equals
$k (k - 1)$. -/
private lemma card_offDiag_univ_cast_real (k : ℕ) :
    (((Finset.univ : Finset (Fin k)).offDiag).card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  have hcard : ((Finset.univ : Finset (Fin k)).offDiag).card = k * k - k := by
    simp
  have hle : k ≤ k * k := Nat.le_mul_self k
  rw [hcard, Nat.cast_sub hle, Nat.cast_mul]
  ring

/-- On the pairwise quasi-orthogonality event `quasiOrthogonalEvent c v δ`, the off-diagonal sum
satisfies
$$\left|\frac{1}{k^2} \sum_{i \ne j} \langle x_i - c, x_j - c \rangle\right| \le
\frac{k - 1}{k} v \delta.$$ -/
theorem abs_offDiag_inner_sum_le {n k : ℕ} [NeZero k]
    {c : EuclideanSpace ℝ (Fin n)} {v δ : ℝ}
    {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (h₁ : x ∈ quasiOrthogonalEvent c v δ) :
    |(1 / (k : ℝ) ^ 2) *
      ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, ⟪x p.1 - c, x p.2 - c⟫| ≤
      ((k : ℝ) - 1) / k * v * δ := by
  rw [mem_quasiOrthogonalEvent_iff] at h₁
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hk_sq_pos : 0 < (k : ℝ) ^ 2 := by positivity
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hk_sq_pos)]
  have hsum_le : |∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, ⟪x p.1 - c, x p.2 - c⟫| ≤
      ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, |⟪x p.1 - c, x p.2 - c⟫| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm_le : ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, |⟪x p.1 - c, x p.2 - c⟫| ≤
      ∑ _p ∈ (Finset.univ : Finset (Fin k)).offDiag, (δ * v) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [Finset.mem_offDiag] at hp
    exact h₁ p.1 p.2 hp.2.2
  rw [Finset.sum_const, nsmul_eq_mul, card_offDiag_univ_cast_real k] at hterm_le
  calc (1 / (k : ℝ) ^ 2) *
        |∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, ⟪x p.1 - c, x p.2 - c⟫|
      ≤ (1 / (k : ℝ) ^ 2) * (((k : ℝ) * ((k : ℝ) - 1)) * (δ * v)) := by
        gcongr
        exact hsum_le.trans hterm_le
    _ = ((k : ℝ) - 1) / k * v * δ := by
        field_simp [hk_ne]

/-- Deterministic upper bound on $\|\bar{x} - c\|^2$: if every sample point $x_i$ lies in
`Metric.closedBall c v` ($v \ge 0$) and $x \in \mathrm{quasiOrthogonalEvent}\ c\ v\ \delta$, then
$$\|\bar{x} - c\|^2 \le U(k, \delta) = \frac{v^2}{k} + \frac{k - 1}{k} v \delta.$$ -/
theorem norm_empiricalMean_sub_sq_le_of_quasiOrthogonal {n k : ℕ} [NeZero k]
    {c : EuclideanSpace ℝ (Fin n)} {v δ : ℝ} (hv : 0 ≤ v)
    {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hball : ∀ i : Fin k, x i ∈ Metric.closedBall c v)
    (h₁ : x ∈ quasiOrthogonalEvent c v δ) :
    ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [norm_empiricalMean_sub_sq_eq, centroidUpperBound_def]
  have hdiag : (1 / (k : ℝ) ^ 2) * ∑ i : Fin k, ‖x i - c‖ ^ 2 ≤ v ^ 2 / k := by
    have hsum : ∑ i : Fin k, ‖x i - c‖ ^ 2 ≤ ∑ _i : Fin k, v ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : ‖x i - c‖ ≤ v := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hball i
      exact sq_le_sq' (by linarith [norm_nonneg (x i - c)]) hi
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    calc (1 / (k : ℝ) ^ 2) * ∑ i : Fin k, ‖x i - c‖ ^ 2
        ≤ (1 / (k : ℝ) ^ 2) * ((k : ℝ) * v ^ 2) := by gcongr
      _ = v ^ 2 / k := by field_simp [hk_ne]
  have hoff : (1 / (k : ℝ) ^ 2) *
      ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, ⟪x p.1 - c, x p.2 - c⟫ ≤
      ((k : ℝ) - 1) / k * v * δ :=
    (le_abs_self _).trans (abs_offDiag_inner_sum_le h₁)
  linarith

/-- Deterministic lower bound on $\|\bar{x} - c\|^2$: if
$x \in \mathrm{quasiOrthogonalEvent}\ c\ v\ \delta$ and
$x \in \mathrm{annulusNormEvent}\ c\ v\ \varepsilon$ (with $v \ge 0$ and $\varepsilon \le 1$),
then
$$L(k, \delta, \varepsilon) = \frac{(1 - \varepsilon)^2 v^2}{k} - \frac{k - 1}{k} v \delta \le
\|\bar{x} - c\|^2.$$ -/
theorem centroidLowerBound_le_norm_empiricalMean_sub_sq {n k : ℕ} [NeZero k]
    {c : EuclideanSpace ℝ (Fin n)} {v δ ε : ℝ} (hv : 0 ≤ v) (hε1 : ε ≤ 1)
    {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (h₁ : x ∈ quasiOrthogonalEvent c v δ)
    (h₂ : x ∈ annulusNormEvent c v ε) :
    centroidLowerBound k v δ ε ≤ ‖empiricalMean x - c‖ ^ 2 := by
  rw [mem_annulusNormEvent_iff] at h₂
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [norm_empiricalMean_sub_sq_eq, centroidLowerBound_def]
  have hdiag : ((1 - ε) ^ 2 * v ^ 2) / k ≤ (1 / (k : ℝ) ^ 2) * ∑ i : Fin k, ‖x i - c‖ ^ 2 := by
    have hlow_nonneg : 0 ≤ (1 - ε) * v := mul_nonneg (sub_nonneg.mpr hε1) hv
    have hsum : ∑ _i : Fin k, ((1 - ε) * v) ^ 2 ≤ ∑ i : Fin k, ‖x i - c‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : (1 - ε) * v ≤ ‖x i - c‖ := h₂ i
      exact sq_le_sq' (by linarith) hi
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    calc ((1 - ε) ^ 2 * v ^ 2) / k
        = (1 / (k : ℝ) ^ 2) * ((k : ℝ) * ((1 - ε) * v) ^ 2) := by
          field_simp [hk_ne]
      _ ≤ (1 / (k : ℝ) ^ 2) * ∑ i : Fin k, ‖x i - c‖ ^ 2 := by gcongr
  have hoff : -(((k : ℝ) - 1) / k * v * δ) ≤
      (1 / (k : ℝ) ^ 2) *
        ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, ⟪x p.1 - c, x p.2 - c⟫ :=
    neg_le_of_abs_le (abs_offDiag_inner_sum_le h₁)
  linarith

/-- Scaling identity: `centroidUpperBound k v (δ * v) = centroidScaledUpperBound k v δ`. -/
theorem centroidUpperBound_mul_eq (k : ℕ) (v δ : ℝ) :
    centroidUpperBound k v (δ * v) = centroidScaledUpperBound k v δ := by
  rw [centroidUpperBound_def, centroidScaledUpperBound_def]
  ring

/-- Scaling identity: `centroidLowerBound k v (δ * v) ε = centroidScaledLowerBound k v δ ε`. -/
theorem centroidLowerBound_mul_eq (k : ℕ) (v δ ε : ℝ) :
    centroidLowerBound k v (δ * v) ε = centroidScaledLowerBound k v δ ε := by
  rw [centroidLowerBound_def, centroidScaledLowerBound_def]
  ring

/-! ### 2. High-Dimensional Centroid Concentration (`Measure.pi`) -/

/-- Under `IsBoundedBallDensityMeasure P c v C_new ρ`, the complement of the product support
$\{x : \mathrm{Fin}\ k \to \mathbb{R}^n \mid \forall i,\ x_i \in \mathbb{B}_n(v, c)\}$ has zero
measure under `Measure.pi (fun _ : Fin k ↦ P)`. -/
theorem measure_compl_forall_mem_closedBall_eq_zero {n k : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) :
    (Measure.pi fun _ : Fin k ↦ P)
      {x : Fin k → EuclideanSpace ℝ (Fin n) | ∀ i : Fin k, x i ∈ Metric.closedBall c v}ᶜ = 0 := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  have hsub : {x : Fin k → EuclideanSpace ℝ (Fin n) | ∀ i : Fin k, x i ∈ Metric.closedBall c v}ᶜ ⊆
      ⋃ i : Fin k, Function.eval i ⁻¹' (Metric.closedBall c v)ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hx
    rcases hx with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  refine measure_mono_null hsub ?_
  rw [measure_iUnion_null_iff]
  intro i
  rw [(measurePreserving_eval (fun _ : Fin k ↦ P) i).measure_preimage
    measurableSet_closedBall.compl.nullMeasurableSet]
  exact hP.measure_compl_closedBall

/-- Intersecting any event $E$ with the support event
$\{x : \mathrm{Fin}\ k \to \mathbb{R}^n \mid \forall i,\ x_i \in \mathbb{B}_n(v, c)\}$ preserves its
real probability under `Measure.pi (fun _ : Fin k ↦ P)`. -/
private lemma measureReal_inter_forall_mem_closedBall_ge {n k : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ)
    (E : Set (Fin k → EuclideanSpace ℝ (Fin n))) :
    (Measure.pi fun _ : Fin k ↦ P).real E ≤
      (Measure.pi fun _ : Fin k ↦ P).real
        (E ∩ {x : Fin k → EuclideanSpace ℝ (Fin n) |
          ∀ i : Fin k, x i ∈ Metric.closedBall c v}) := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  let μ_k : Measure (Fin k → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin k ↦ P
  let B_all : Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
    {x | ∀ i : Fin k, x i ∈ Metric.closedBall c v}
  have hsub : E ⊆ (E ∩ B_all) ∪ B_allᶜ := fun x hx ↦ by
    by_cases h : x ∈ B_all
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have h1 : μ_k.real E ≤ μ_k.real ((E ∩ B_all) ∪ B_allᶜ) :=
    measureReal_mono hsub (measure_ne_top μ_k _)
  have h2 : μ_k.real ((E ∩ B_all) ∪ B_allᶜ) ≤ μ_k.real (E ∩ B_all) + μ_k.real B_allᶜ :=
    measureReal_union_le _ _
  have h3 : μ_k.real B_allᶜ = 0 := by
    rw [measureReal_def, measure_compl_forall_mem_closedBall_eq_zero hP, ENNReal.toReal_zero]
  linarith

/-- Arbitrary-radius two-sided centroid concentration bound under
`IsBoundedBallDensityMeasure P c v C_new ρ` ($n > 0$, `[NeZero k]`, $\delta \ge 0$,
$\varepsilon \le 1$):
$$P^{\otimes k}\left(L(k, \delta, \varepsilon) \le \|\bar{x} - c\|^2 \le U(k, \delta)\right) \ge
1 - R_{\varepsilon, \delta, \mathrm{gen}}(n, k, v, \rho, \delta, \varepsilon).$$ -/
theorem measureReal_centroid_twoSided_ge_general {n k : ℕ} (hn : 0 < n) [NeZero k]
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε1 : ε ≤ 1) :
    1 - generalJointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      (Measure.pi fun _ : Fin k ↦ P).real
        {x : Fin k → EuclideanSpace ℝ (Fin n) |
          centroidLowerBound k v δ ε ≤ ‖empiricalMean x - c‖ ^ 2 ∧
            ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ} := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  let μ_k : Measure (Fin k → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin k ↦ P
  have h1 := measureReal_quasiOrthogonal_and_annulus_ge_general (k := k) hn hP hδ hε1
  have h2 := measureReal_inter_forall_mem_closedBall_ge hP
    (quasiOrthogonalEvent (k := k) c v δ ∩ annulusNormEvent (k := k) c v ε)
  refine (h1.trans h2).trans ?_
  refine measureReal_mono ?_ (measure_ne_top μ_k _)
  rintro x ⟨⟨hx₁, hx₂⟩, hball⟩
  exact ⟨centroidLowerBound_le_norm_empiricalMean_sub_sq hP'.2.1.le hε1 hx₁ hx₂,
    norm_empiricalMean_sub_sq_le_of_quasiOrthogonal hP'.2.1.le hball hx₁⟩

/-- Arbitrary-radius upper centroid concentration bound under
`IsBoundedBallDensityMeasure P c v C_new ρ` ($n > 0$, `[NeZero k]`, $\delta \ge 0$):
$$P^{\otimes k}\left(\|\bar{x} - c\|^2 \le U(k, \delta)\right) \ge
1 - R_{\delta, \mathrm{gen}}(n, k, v, \rho, \delta).$$ -/
theorem measureReal_centroid_upper_ge_general {n k : ℕ} (hn : 0 < n) [NeZero k]
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - generalOrthogonalityErrorBound n k C_new v ρ δ ≤
      (Measure.pi fun _ : Fin k ↦ P).real
        {x : Fin k → EuclideanSpace ℝ (Fin n) |
          ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ} := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  let μ_k : Measure (Fin k → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin k ↦ P
  have h1 := measureReal_quasiOrthogonalEvent_ge_general (k := k) hn hP hδ
  have h2 := measureReal_inter_forall_mem_closedBall_ge hP
    (quasiOrthogonalEvent (k := k) c v δ)
  refine (h1.trans h2).trans ?_
  refine measureReal_mono ?_ (measure_ne_top μ_k _)
  rintro x ⟨hx₁, hball⟩
  exact norm_empiricalMean_sub_sq_le_of_quasiOrthogonal hP'.2.1.le hball hx₁

/-- Two-sided centroid concentration bound under `IsBoundedBallDensityMeasure P c v C_new ρ` with
$v \le 1$ ($n > 0$, `[NeZero k]`, $\delta \ge 0$, $\varepsilon \le 1$):
$$P^{\otimes k}\left(L(k, \delta, \varepsilon) \le \|\bar{x} - c\|^2 \le U(k, \delta)\right) \ge
1 - R_{\varepsilon, \delta}(n, k, v, \rho, \delta, \varepsilon).$$ -/
theorem measureReal_centroid_twoSided_ge_of_le_one {n k : ℕ} (hn : 0 < n) [NeZero k]
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) (hv1 : v ≤ 1)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε1 : ε ≤ 1) :
    1 - jointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      (Measure.pi fun _ : Fin k ↦ P).real
        {x : Fin k → EuclideanSpace ℝ (Fin n) |
          centroidLowerBound k v δ ε ≤ ‖empiricalMean x - c‖ ^ 2 ∧
            ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ} := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have h1 := measureReal_centroid_twoSided_ge_general (k := k) hn hP hδ hε1
  have h2 := generalJointOrthogonalityErrorBound_le_of_le_one n k
    hP'.2.2.1.le hP'.2.1.le hv1 hP'.2.2.2.1.le δ ε
  linarith

/-- Upper centroid concentration bound under `IsBoundedBallDensityMeasure P c v C_new ρ` with
$v \le 1$ ($n > 0$, `[NeZero k]`, $\delta \ge 0$):
$$P^{\otimes k}\left(\|\bar{x} - c\|^2 \le U(k, \delta)\right) \ge
1 - R_\delta(n, k, v, \rho, \delta).$$ -/
theorem measureReal_centroid_upper_ge_of_le_one {n k : ℕ} (hn : 0 < n) [NeZero k]
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) (hv1 : v ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - orthogonalityErrorBound n k C_new v ρ δ ≤
      (Measure.pi fun _ : Fin k ↦ P).real
        {x : Fin k → EuclideanSpace ℝ (Fin n) |
          ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ} := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have h1 := measureReal_centroid_upper_ge_general (k := k) hn hP hδ
  have h2 := generalOrthogonalityErrorBound_le_of_le_one n k
    hP'.2.2.1.le hP'.2.1.le hv1 hP'.2.2.2.1.le δ
  linarith

/-- Homogeneously scaled two-sided centroid concentration bound under
`IsBoundedBallDensityMeasure P c v C_new ρ` for arbitrary $v > 0$ ($n > 0$, `[NeZero k]`,
$\delta \ge 0$, $\varepsilon \le 1$):
$$P^{\otimes k}\left(L_{\mathrm{scaled}}(k, \delta, \varepsilon) \le \|\bar{x} - c\|^2 \le
U_{\mathrm{scaled}}(k, \delta)\right) \ge
1 - R_{\varepsilon, \delta}(n, k, v, \rho, \delta, \varepsilon).$$ -/
theorem measureReal_centroidScaled_twoSided_ge {n k : ℕ} (hn : 0 < n) [NeZero k]
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε1 : ε ≤ 1) :
    1 - jointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      (Measure.pi fun _ : Fin k ↦ P).real
        {x : Fin k → EuclideanSpace ℝ (Fin n) |
          centroidScaledLowerBound k v δ ε ≤ ‖empiricalMean x - c‖ ^ 2 ∧
            ‖empiricalMean x - c‖ ^ 2 ≤ centroidScaledUpperBound k v δ} := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have hv0 : 0 ≤ v := hP'.2.1.le
  simp_rw [← centroidLowerBound_mul_eq, ← centroidUpperBound_mul_eq,
    ← generalJointOrthogonalityErrorBound_mul_eq n k C_new hv0 ρ δ ε]
  exact measureReal_centroid_twoSided_ge_general hn hP (mul_nonneg hδ hv0) hε1

/-- Homogeneously scaled upper centroid concentration bound under
`IsBoundedBallDensityMeasure P c v C_new ρ` for arbitrary $v > 0$ ($n > 0$, `[NeZero k]`,
$\delta \ge 0$):
$$P^{\otimes k}\left(\|\bar{x} - c\|^2 \le U_{\mathrm{scaled}}(k, \delta)\right) \ge
1 - R_\delta(n, k, v, \rho, \delta).$$ -/
theorem measureReal_centroidScaled_upper_ge {n k : ℕ} (hn : 0 < n) [NeZero k]
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - orthogonalityErrorBound n k C_new v ρ δ ≤
      (Measure.pi fun _ : Fin k ↦ P).real
        {x : Fin k → EuclideanSpace ℝ (Fin n) |
          ‖empiricalMean x - c‖ ^ 2 ≤ centroidScaledUpperBound k v δ} := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have hv0 : 0 ≤ v := hP'.2.1.le
  simp_rw [← centroidUpperBound_mul_eq,
    ← generalOrthogonalityErrorBound_mul_eq n k C_new hv0 ρ δ]
  exact measureReal_centroid_upper_ge_general hn hP (mul_nonneg hδ hv0)

/-! ### 3. Random-Variable Formulations via `ProbabilityTheory.iIndepFun` -/

/-- Random-variable formulation of `measureReal_centroid_twoSided_ge_general` for an `iIndepFun`
family `X : Fin k → Ω → EuclideanSpace ℝ (Fin n)` (arbitrary $v > 0$). -/
theorem measureReal_iIndepFun_centroid_twoSided_ge_general
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n) [NeZero k]
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hX_law : ∀ i, μ.map (X i) = P)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε1 : ε ≤ 1) :
    1 - generalJointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      μ.real {ω : Ω |
        centroidLowerBound k v δ ε ≤ ‖empiricalMean (fun i ↦ X i ω) - c‖ ^ 2 ∧
          ‖empiricalMean (fun i ↦ X i ω) - c‖ ^ 2 ≤ centroidUpperBound k v δ} := by
  change _ ≤ μ.real {ω : Ω | (fun i ↦ X i ω) ∈ {x : Fin k → EuclideanSpace ℝ (Fin n) |
    centroidLowerBound k v δ ε ≤ ‖empiricalMean x - c‖ ^ 2 ∧
      ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ}}
  rw [measureReal_iIndepFun_eq_pi hX_meas h_indep hX_law
    (measurableSet_norm_empiricalMean_sub_sq_mem_Icc c _ _)]
  exact measureReal_centroid_twoSided_ge_general hn hP hδ hε1

/-- Random-variable formulation of `measureReal_centroid_upper_ge_general` for an `iIndepFun`
family `X : Fin k → Ω → EuclideanSpace ℝ (Fin n)` (arbitrary $v > 0$). -/
theorem measureReal_iIndepFun_centroid_upper_ge_general
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n) [NeZero k]
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hX_law : ∀ i, μ.map (X i) = P)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - generalOrthogonalityErrorBound n k C_new v ρ δ ≤
      μ.real {ω : Ω | ‖empiricalMean (fun i ↦ X i ω) - c‖ ^ 2 ≤ centroidUpperBound k v δ} := by
  change _ ≤ μ.real {ω : Ω | (fun i ↦ X i ω) ∈ {x : Fin k → EuclideanSpace ℝ (Fin n) |
    ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ}}
  rw [measureReal_iIndepFun_eq_pi hX_meas h_indep hX_law
    (measurableSet_norm_empiricalMean_sub_sq_le c _)]
  exact measureReal_centroid_upper_ge_general hn hP hδ

/-- Random-variable formulation of `measureReal_centroid_twoSided_ge_of_le_one` for an `iIndepFun`
family `X : Fin k → Ω → EuclideanSpace ℝ (Fin n)` ($v \le 1$). -/
theorem measureReal_iIndepFun_centroid_twoSided_ge_of_le_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n) [NeZero k]
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hX_law : ∀ i, μ.map (X i) = P)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) (hv1 : v ≤ 1)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε1 : ε ≤ 1) :
    1 - jointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      μ.real {ω : Ω |
        centroidLowerBound k v δ ε ≤ ‖empiricalMean (fun i ↦ X i ω) - c‖ ^ 2 ∧
          ‖empiricalMean (fun i ↦ X i ω) - c‖ ^ 2 ≤ centroidUpperBound k v δ} := by
  change _ ≤ μ.real {ω : Ω | (fun i ↦ X i ω) ∈ {x : Fin k → EuclideanSpace ℝ (Fin n) |
    centroidLowerBound k v δ ε ≤ ‖empiricalMean x - c‖ ^ 2 ∧
      ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ}}
  rw [measureReal_iIndepFun_eq_pi hX_meas h_indep hX_law
    (measurableSet_norm_empiricalMean_sub_sq_mem_Icc c _ _)]
  exact measureReal_centroid_twoSided_ge_of_le_one hn hP hv1 hδ hε1

/-- Random-variable formulation of `measureReal_centroid_upper_ge_of_le_one` for an `iIndepFun`
family `X : Fin k → Ω → EuclideanSpace ℝ (Fin n)` ($v \le 1$). -/
theorem measureReal_iIndepFun_centroid_upper_ge_of_le_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n) [NeZero k]
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hX_law : ∀ i, μ.map (X i) = P)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) (hv1 : v ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - orthogonalityErrorBound n k C_new v ρ δ ≤
      μ.real {ω : Ω | ‖empiricalMean (fun i ↦ X i ω) - c‖ ^ 2 ≤ centroidUpperBound k v δ} := by
  change _ ≤ μ.real {ω : Ω | (fun i ↦ X i ω) ∈ {x : Fin k → EuclideanSpace ℝ (Fin n) |
    ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ}}
  rw [measureReal_iIndepFun_eq_pi hX_meas h_indep hX_law
    (measurableSet_norm_empiricalMean_sub_sq_le c _)]
  exact measureReal_centroid_upper_ge_of_le_one hn hP hv1 hδ

/-- Random-variable formulation of `measureReal_centroidScaled_twoSided_ge` for an `iIndepFun`
family `X : Fin k → Ω → EuclideanSpace ℝ (Fin n)` (arbitrary $v > 0$). -/
theorem measureReal_iIndepFun_centroidScaled_twoSided_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n) [NeZero k]
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hX_law : ∀ i, μ.map (X i) = P)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε1 : ε ≤ 1) :
    1 - jointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      μ.real {ω : Ω |
        centroidScaledLowerBound k v δ ε ≤ ‖empiricalMean (fun i ↦ X i ω) - c‖ ^ 2 ∧
          ‖empiricalMean (fun i ↦ X i ω) - c‖ ^ 2 ≤ centroidScaledUpperBound k v δ} := by
  change _ ≤ μ.real {ω : Ω | (fun i ↦ X i ω) ∈ {x : Fin k → EuclideanSpace ℝ (Fin n) |
    centroidScaledLowerBound k v δ ε ≤ ‖empiricalMean x - c‖ ^ 2 ∧
      ‖empiricalMean x - c‖ ^ 2 ≤ centroidScaledUpperBound k v δ}}
  rw [measureReal_iIndepFun_eq_pi hX_meas h_indep hX_law
    (measurableSet_norm_empiricalMean_sub_sq_mem_Icc c _ _)]
  exact measureReal_centroidScaled_twoSided_ge hn hP hδ hε1

/-- Random-variable formulation of `measureReal_centroidScaled_upper_ge` for an `iIndepFun`
family `X : Fin k → Ω → EuclideanSpace ℝ (Fin n)` (arbitrary $v > 0$). -/
theorem measureReal_iIndepFun_centroidScaled_upper_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n) [NeZero k]
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hX_law : ∀ i, μ.map (X i) = P)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - orthogonalityErrorBound n k C_new v ρ δ ≤
      μ.real {ω : Ω |
        ‖empiricalMean (fun i ↦ X i ω) - c‖ ^ 2 ≤ centroidScaledUpperBound k v δ} := by
  change _ ≤ μ.real {ω : Ω | (fun i ↦ X i ω) ∈ {x : Fin k → EuclideanSpace ℝ (Fin n) |
    ‖empiricalMean x - c‖ ^ 2 ≤ centroidScaledUpperBound k v δ}}
  rw [measureReal_iIndepFun_eq_pi hX_meas h_indep hX_law
    (measurableSet_norm_empiricalMean_sub_sq_le c _)]
  exact measureReal_centroidScaled_upper_ge hn hP hδ

end Papers.arxiv_2104_12174
