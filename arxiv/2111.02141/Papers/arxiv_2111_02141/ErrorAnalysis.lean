module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoli Torokhti, "Interpolation Estimator
   for Infinite Sets of Random Vectors", arXiv:2111.02141 (v1),
   https://arxiv.org/abs/2111.02141. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.VectorFiltering.CrossMoment
public import PaperLib.Probability.Moments.VectorFiltering.WienerProjection

import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Error Analysis and Repaired Asymptotic Optimality

This module formalizes the error analysis (Section 2.3) of Anatoli Torokhti, "Interpolation
Estimator for Infinite Sets of Random Vectors" (`arXiv:2111.02141v1`), in Lean with standard
axioms: squared-`L²` `ε`-nets, asymptotic optimality relative to the optimal individual Wiener
filter `P_p`, the exact excess-error Pythagorean identity, the repaired finite-sample Corollary 1,
the repaired general and zero-slack Theorem 3 upper bounds, unconditional convergence of the slack
projection term via `CFC.sqrt` continuity, the repaired asymptotic optimality Theorem 2, and
monotonicity with respect to filter order `p` and net radii `ε_X, ε_Y`.

## Main declarations

- `Papers.arxiv_2111_02141.interpGain`, `Papers.arxiv_2111_02141.interpEstimator`,
  `Papers.arxiv_2111_02141.interpEstimator_def`,
  `Papers.arxiv_2111_02141.interpEstimator_apply`: Moore–Penrose interpolation gain matrix
  and `p`-th order interpolation estimator `F_{(p)}`.
- `Papers.arxiv_2111_02141.IsSquaredL2Net`, `Papers.arxiv_2111_02141.isSquaredL2Net_def`,
  `Papers.arxiv_2111_02141.isSquaredL2Net_iff`,
  `Papers.arxiv_2111_02141.exists_isSquaredL2Net_of_isCompact`,
  `Papers.arxiv_2111_02141.IsAsymptoticallyOptimalFilter`,
  `Papers.arxiv_2111_02141.isAsymptoticallyOptimalFilter_iff_closedForm`: squared-`L²` `ε`-nets,
  compactness existence, and asymptotic optimality relative to `P_p`.
- `Papers.arxiv_2111_02141.interpEstimator_error_eq_general`,
  `Papers.arxiv_2111_02141.interpEstimator_error_eq_of_const_transform`,
  `Papers.arxiv_2111_02141.interpEstimator_error_le_repaired`,
  `Papers.arxiv_2111_02141.interpEstimator_error_le_zeroSlack`,
  `Papers.arxiv_2111_02141.tendsto_slack_term_zero_of_tendsto`,
  `Papers.arxiv_2111_02141.tendsto_interpEstimator_error_repaired`,
  `Papers.arxiv_2111_02141.norm_sq_sub_wienerFilterLp_succ_le`: exact and upper-bound error
  estimates, repaired asymptotic optimality, and order monotonicity.

## Source correspondence

- `interpolation_filter_signal_process_rev.tex`:
  - Section 2.3 (Definition 3, Eq. (16), Definition 4,
    Theorem 2, Theorem 3, Remarks 6–7,
    Corollary 1 / Eq. (26)).

## Formalization Notes

- Section 2.3, Theorem 3 (Eq. (20)): repaired in
  `interpEstimator_error_le_repaired` and `interpEstimator_error_le_zeroSlack` (Cauchy–Schwarz
  factor `4` or `3`, `z_k` vs. `w_k` norms and projectors, removal of spurious `λ_E` on
  `‖x‖^2 E_k`).
- Section 2.3, Theorem 2 (Eq. (17)): repaired in
  `tendsto_interpEstimator_error_repaired` under sample convergence `(x_{a,k}, y_{a,k}) → (x, y)`,
  continuity of `Q_k`, and positive-definite auto-moments `E_{w_k w_k}`.
- Section 2.3, Corollary 1 (Eq. (26)): repaired in
  `interpEstimator_error_eq_of_const_transform` under `w_{jk} = w_{jj}`.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2111_02141

local instance instNonUnitalCFCMatrixRealEA (n : Type*) [Fintype n] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint := by
  classical
  infer_instance

/-! ### Interpolation estimator, squared-`L²` `ε`-nets, and asymptotic optimality -/

section EstimatorAndNets

variable {Ω m n : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype m] [Fintype n]

/-- Moore–Penrose interpolation gain matrix
`T(x, z, A) = E_{x z} E_{z z}⁺ + A (I - E_{z z} E_{z z}⁺)` for sample pair `(x, z)` and slack
matrix `A`. -/
@[expose]
def interpGain [DecidableEq n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (z : Lp (EuclideanSpace ℝ n) 2 μ)
    (A : Matrix m n ℝ) : Matrix m n ℝ :=
  let Szz := crossMoment μ z z
  crossMoment μ x z * Szz.pinv + A * (1 - Szz * Szz.pinv)

/-- Definitional characterization of `interpGain`. -/
theorem interpGain_def [DecidableEq n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (z : Lp (EuclideanSpace ℝ n) 2 μ)
    (A : Matrix m n ℝ) :
    interpGain μ x z A =
      crossMoment μ x z * (crossMoment μ z z).pinv +
        A * (1 - crossMoment μ z z * (crossMoment μ z z).pinv) := rfl

/-- Zero-slack specialization (`A = 0`) of `interpGain`. -/
@[simp, grind =]
theorem interpGain_zero [DecidableEq n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (z : Lp (EuclideanSpace ℝ n) 2 μ) :
    interpGain μ x z 0 = crossMoment μ x z * (crossMoment μ z z).pinv := by
  simp [interpGain_def]

/-- Normal-equation identity `interpGain μ x z A * E_{z z} = E_{x z}` for arbitrary slack `A`. -/
theorem interpGain_mul_crossMoment [DecidableEq n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (z : Lp (EuclideanSpace ℝ n) 2 μ)
    (A : Matrix m n ℝ) :
    interpGain μ x z A * crossMoment μ z z = crossMoment μ x z := by
  rw [interpGain_def, Matrix.add_mul, crossMoment_mul_pinv_mul_self μ x z,
    Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_pinv_mul_self (crossMoment μ z z), sub_self, Matrix.mul_zero, add_zero]

/-- The `p`-th order interpolation estimator
`F_{(p)}(y) = ∑ k : Fin p, applyMatrixLp μ (T k) (R k (Q k y))`. -/
@[expose]
def interpEstimator {p : ℕ}
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (T : Fin p → Matrix m n ℝ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) : Lp (EuclideanSpace ℝ m) 2 μ :=
  ∑ k : Fin p, applyMatrixLp μ (T k) (R k (Q k y))

/-- Definitional characterization of `interpEstimator`. -/
theorem interpEstimator_def {p : ℕ}
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (T : Fin p → Matrix m n ℝ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    interpEstimator μ Q R T y = ∑ k : Fin p, applyMatrixLp μ (T k) (R k (Q k y)) := rfl

/-- Evaluation of `interpEstimator`. -/
@[simp, grind =]
theorem interpEstimator_apply {p : ℕ}
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (T : Fin p → Matrix m n ℝ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    interpEstimator μ Q R T y = ∑ k : Fin p, applyMatrixLp μ (T k) (R k (Q k y)) := rfl

/-- A finite tuple `xRef : Fin p → L²(μ, ℝ^m)` is an `ε`-net (in squared `L²` distance) for
`K : Set (L²(μ, ℝ^m))` if every `x ∈ K` satisfies `‖x - xRef k‖ ^ 2 ≤ ε` for some `k : Fin p`.
(Definition 3 of `arXiv:2111.02141v1`.) -/
@[expose]
def IsSquaredL2Net {p : ℕ} (ε : ℝ) (K : Set (Lp (EuclideanSpace ℝ m) 2 μ))
    (xRef : Fin p → Lp (EuclideanSpace ℝ m) 2 μ) : Prop :=
  ∀ x ∈ K, ∃ k : Fin p, ‖x - xRef k‖ ^ 2 ≤ ε

/-- Definitional characterization of `IsSquaredL2Net`. -/
theorem isSquaredL2Net_def {p : ℕ} (ε : ℝ) (K : Set (Lp (EuclideanSpace ℝ m) 2 μ))
    (xRef : Fin p → Lp (EuclideanSpace ℝ m) 2 μ) :
    IsSquaredL2Net μ ε K xRef ↔ ∀ x ∈ K, ∃ k : Fin p, ‖x - xRef k‖ ^ 2 ≤ ε := Iff.rfl

/-- Simp characterization of `IsSquaredL2Net`. -/
@[simp, grind =]
theorem isSquaredL2Net_iff {p : ℕ} (ε : ℝ) (K : Set (Lp (EuclideanSpace ℝ m) 2 μ))
    (xRef : Fin p → Lp (EuclideanSpace ℝ m) 2 μ) :
    IsSquaredL2Net μ ε K xRef ↔ ∀ x ∈ K, ∃ k : Fin p, ‖x - xRef k‖ ^ 2 ≤ ε := Iff.rfl

/-- Every compact subset `K` of `L²(μ, ℝ^m)` admits a finite `ε`-net inside `K` for any `ε > 0`. -/
theorem exists_isSquaredL2Net_of_isCompact {K : Set (Lp (EuclideanSpace ℝ m) 2 μ)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (xRef : Fin p → Lp (EuclideanSpace ℝ m) 2 μ),
      (∀ k : Fin p, xRef k ∈ K) ∧ IsSquaredL2Net μ ε K xRef := by
  classical
  have hr : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  obtain ⟨s, hsK, hs_fin, hcov⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded _ hr
  let sFin : Finset (Lp (EuclideanSpace ℝ m) 2 μ) := hs_fin.toFinset
  let e := sFin.equivFin
  refine ⟨sFin.card, fun k ↦ (e.symm k).1,
    fun k ↦ hsK (hs_fin.mem_toFinset.mp (e.symm k).2), fun x hx ↦ ?_⟩
  have hx' : x ∈ ⋃ y ∈ s, Metric.ball y (Real.sqrt ε) := hcov hx
  rw [Set.mem_iUnion₂] at hx'
  obtain ⟨y, hy, hdist⟩ := hx'
  let ySub : sFin := ⟨y, hs_fin.mem_toFinset.mpr hy⟩
  refine ⟨e ySub, ?_⟩
  have hsymm : e.symm (e ySub) = ySub := e.symm_apply_apply ySub
  dsimp only
  rw [hsymm]
  have hle : ‖x - y‖ ≤ Real.sqrt ε := (dist_eq_norm x y ▸ Metric.mem_ball.mp hdist).le
  have hsq : ‖x - y‖ ^ 2 ≤ Real.sqrt ε ^ 2 := pow_le_pow_left₀ (norm_nonneg (x - y)) hle 2
  rwa [Real.sq_sqrt hε.le] at hsq

/-- A family of filters `F : ι → L²(μ, ℝ^n) → L²(μ, ℝ^m)` is asymptotically optimal at `(x, y)`
along filter `l` relative to orthogonalized features `w : Fin p → L²(μ, ℝ^n)` if its squared `L²`
estimation error converges to the optimal individual Wiener error `‖x - wienerFilterLp μ x w‖ ^ 2`.
(Definition 4 of `arXiv:2111.02141v1`.) -/
@[expose]
def IsAsymptoticallyOptimalFilter {ι : Type*} (l : Filter ι) {p : ℕ}
    (F : ι → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ m) 2 μ)
    (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) : Prop :=
  Tendsto (fun a ↦ ‖x - F a y‖ ^ 2) l (𝓝 (‖x - wienerFilterLp μ x w‖ ^ 2))

/-- Definitional characterization of `IsAsymptoticallyOptimalFilter`. -/
theorem isAsymptoticallyOptimalFilter_def {ι : Type*} (l : Filter ι) {p : ℕ}
    (F : ι → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ m) 2 μ)
    (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    IsAsymptoticallyOptimalFilter μ l F x w y ↔
      Tendsto (fun a ↦ ‖x - F a y‖ ^ 2) l (𝓝 (‖x - wienerFilterLp μ x w‖ ^ 2)) := Iff.rfl

/-- Closed-form spectral characterization of `IsAsymptoticallyOptimalFilter` when `w` is mutually
orthogonal, matching Eq. (16) of `arXiv:2111.02141v1`. -/
theorem isAsymptoticallyOptimalFilter_iff_closedForm {ι : Type*} (l : Filter ι)
    {p : ℕ} (F : ι → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ m) 2 μ)
    (x : Lp (EuclideanSpace ℝ m) 2 μ)
    {w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ} (hw : MutuallyOrthogonalVec μ w)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    IsAsymptoticallyOptimalFilter μ l F x w y ↔
      Tendsto (fun a ↦ ‖x - F a y‖ ^ 2) l
        (𝓝 (‖CFC.sqrt (crossMoment μ x x)‖ ^ 2 -
          ∑ j : Fin p,
            ‖crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2)) := by
  classical
  rw [isAsymptoticallyOptimalFilter_def, norm_sq_sub_wienerFilterLp_eq μ x hw]

end EstimatorAndNets

/-! ### Exact excess-error decompositions and repaired error theorems (Section 2.3) -/

section RepairedErrorAnalysis

variable {Ω m n : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype m] [Fintype n]

/-- Exact Pythagorean excess-error identity for `interpEstimator`: whenever `w k = R k (Q k y)` is
mutually orthogonal, `‖x - interpEstimator μ Q R T y‖ ^ 2` equals the optimal individual Wiener
error `‖x - wienerFilterLp μ x w‖ ^ 2` plus `excessErrorFrobeniusSq μ x w T`. -/
theorem interpEstimator_error_eq_general {p : ℕ}
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (T : Fin p → Matrix m n ℝ)
    (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ)
    (hw : MutuallyOrthogonalVec μ (fun k ↦ R k (Q k y))) :
    let w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ := fun k ↦ R k (Q k y)
    ‖x - interpEstimator μ Q R T y‖ ^ 2 =
      ‖x - wienerFilterLp μ x w‖ ^ 2 + excessErrorFrobeniusSq μ x w T := by
  classical
  rw [interpEstimator_def]
  exact norm_sq_sub_sum_applyMatrixLp_eq μ x hw T

/-- Repaired Corollary 1 (`arXiv:2111.02141v1`, Eq. (26)): when the transformed sample
signals `wjk j k = R j (Q j (ySample k))` satisfy `wjk j k = wjk j j` for all `j` (for instance,
when `ySample` is constant across `j` or `Q j` is constant on `S_Y`), the exact finite-sample
error formula
`‖xSample k - F_{(p)}(ySample k)‖ ^ 2 = ‖xSample k - P_p(ySample k)‖ ^ 2 +`
`∑ j, ‖(E_{x_j w_j} - E_{x_k w_j}) (E_{w_j w_j}^{1/2})⁺‖ ^ 2`
holds unconditionally for arbitrary slack matrices `A` and singular auto-moments. -/
theorem interpEstimator_error_eq_of_const_transform [DecidableEq n] {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (ySample : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (A : Fin p → Matrix m n ℝ)
    (k : Fin p)
    (hw : MutuallyOrthogonalVec μ (fun j ↦ R j (Q j (ySample k))))
    (hconst : ∀ j : Fin p, R j (Q j (ySample j)) = R j (Q j (ySample k))) :
    let w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ := fun j ↦ R j (Q j (ySample k))
    let T : Fin p → Matrix m n ℝ := fun j ↦ interpGain μ (xSample j) (R j (Q j (ySample j))) (A j)
    ‖xSample k - interpEstimator μ Q R T (ySample k)‖ ^ 2 =
      ‖xSample k - wienerFilterLp μ (xSample k) w‖ ^ 2 +
        ∑ j : Fin p,
          ‖(crossMoment μ (xSample j) (w j) - crossMoment μ (xSample k) (w j)) *
            (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2 := by
  intro w T
  rw [interpEstimator_error_eq_general μ Q R T (xSample k) (ySample k) hw,
    excessErrorFrobeniusSq_def]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hj : T j = interpGain μ (xSample j) (w j) (A j) := by
    dsimp only [T, w]
    rw [hconst j]
  change ‖T j * CFC.sqrt (crossMoment μ (w j) (w j)) -
      crossMoment μ (xSample k) (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2 =
    ‖(crossMoment μ (xSample j) (w j) - crossMoment μ (xSample k) (w j)) *
      (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2
  rw [hj, interpGain_def]
  set Sw := crossMoment μ (w j) (w j)
  set Rw := CFC.sqrt Sw
  have hSw_psd : Sw.PosSemidef := posSemidef_crossMoment_self μ (w j)
  have hslack : A j * (1 - Sw * Sw.pinv) * Rw = 0 := by
    rw [Matrix.mul_assoc, one_sub_mul_pinv_mul_cfc_sqrt hSw_psd, Matrix.mul_zero]
  rw [Matrix.add_mul, hslack, add_zero, Matrix.mul_assoc,
    ← pinv_cfc_sqrt_eq_pinv_mul_sqrt hSw_psd, ← Matrix.sub_mul]

private lemma norm_sq_add_three_le {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add_left (norm_add_le a b) ‖c‖)
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

private lemma norm_sq_add_four_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    (norm_add_le (a + b + c) d).trans
      (add_le_add_left ((norm_add_le (a + b) c).trans
        (add_le_add_left (norm_add_le a b) ‖c‖)) ‖d‖)
  have h2 : ‖a + b + c + d‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

private lemma frobenius_norm_sq_mul_le {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    (A : Matrix p q ℝ) (B : Matrix q r ℝ) :
    ‖A * B‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul A B) 2

private lemma single_term_excess_error_le [DecidableEq n]
    (x xk : Lp (EuclideanSpace ℝ m) 2 μ)
    (y yk : Lp (EuclideanSpace ℝ n) 2 μ)
    (Qk : Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (Rk : Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ)
    (Ak : Matrix m n ℝ)
    {εX εY lamE lamQ Rhat : ℝ}
    (hεX : ‖x - xk‖ ^ 2 ≤ εX)
    (hεY : ‖y - yk‖ ^ 2 ≤ εY)
    (hlamE : ‖(crossMoment μ (Rk (Qk yk)) (Rk (Qk yk))).pinv -
      (crossMoment μ (Rk (Qk y)) (Rk (Qk y))).pinv‖ ^ 2 ≤
        lamE * ‖Rk (Qk yk) - Rk (Qk y)‖ ^ 2)
    (hlamQ : ‖Qk yk - Qk y‖ ^ 2 ≤ lamQ * ‖yk - y‖ ^ 2)
    (hRk : ‖Rk‖ ^ 2 ≤ Rhat)
    (hlamE_nn : 0 ≤ lamE) (hlamQ_nn : 0 ≤ lamQ) (hRhat_nn : 0 ≤ Rhat) :
    let wk := Rk (Qk y)
    let zk := Rk (Qk yk)
    let Sw := crossMoment μ wk wk
    let Rw := CFC.sqrt Sw
    let Sz := crossMoment μ zk zk
    let Ek := ‖Rw.pinv‖ ^ 2
    ‖interpGain μ xk zk Ak * Rw - crossMoment μ x wk * Rw.pinv‖ ^ 2 ≤
      4 * (εX * ‖zk‖ ^ 2 * Ek +
        εY * lamQ * Rhat * (‖x‖ ^ 2 * Ek + lamE * ‖crossMoment μ xk zk‖ ^ 2 * ‖Rw‖ ^ 2) +
        ‖Ak * (1 - Sz * Sz.pinv)‖ ^ 2 * ‖Rw‖ ^ 2) := by
  intro wk zk Sw Rw Sz Ek
  have hSw_psd : Sw.PosSemidef := posSemidef_crossMoment_self μ wk
  have hRw_pinv : Rw.pinv = Sw.pinv * Rw := pinv_cfc_sqrt_eq_pinv_mul_sqrt hSw_psd
  have hdecomp : interpGain μ xk zk Ak * Rw - crossMoment μ x wk * Rw.pinv =
      crossMoment μ xk zk * (Sz.pinv - Sw.pinv) * Rw +
      (crossMoment μ xk zk - crossMoment μ x zk) * Rw.pinv +
      (crossMoment μ x zk - crossMoment μ x wk) * Rw.pinv +
      Ak * (1 - Sz * Sz.pinv) * Rw := by
    rw [interpGain_def, hRw_pinv]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hzw : ‖zk - wk‖ ^ 2 ≤ Rhat * lamQ * εY := by
    have h1 : ‖zk - wk‖ ^ 2 ≤ ‖Rk‖ ^ 2 * ‖Qk yk - Qk y‖ ^ 2 := by
      rw [← map_sub Rk (Qk yk) (Qk y), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (Rk.le_opNorm _) 2
    have h2 : ‖Rk‖ ^ 2 * ‖Qk yk - Qk y‖ ^ 2 ≤ Rhat * (lamQ * εY) := by
      refine mul_le_mul hRk ?_ (sq_nonneg _) hRhat_nn
      refine hlamQ.trans (mul_le_mul_of_nonneg_left ?_ hlamQ_nn)
      rwa [norm_sub_rev]
    linarith
  have hu1 : ‖crossMoment μ xk zk * (Sz.pinv - Sw.pinv) * Rw‖ ^ 2 ≤
      εY * lamQ * Rhat * lamE * ‖crossMoment μ xk zk‖ ^ 2 * ‖Rw‖ ^ 2 := by
    have h1 := (frobenius_norm_sq_mul_le (crossMoment μ xk zk * (Sz.pinv - Sw.pinv)) Rw).trans
      (mul_le_mul_of_nonneg_right
        (frobenius_norm_sq_mul_le (crossMoment μ xk zk) (Sz.pinv - Sw.pinv)) (sq_nonneg _))
    have h2 : ‖Sz.pinv - Sw.pinv‖ ^ 2 ≤ lamE * (Rhat * lamQ * εY) :=
      hlamE.trans (mul_le_mul_of_nonneg_left hzw hlamE_nn)
    have h3 : ‖crossMoment μ xk zk‖ ^ 2 * ‖Sz.pinv - Sw.pinv‖ ^ 2 * ‖Rw‖ ^ 2 ≤
        ‖crossMoment μ xk zk‖ ^ 2 * (lamE * (Rhat * lamQ * εY)) * ‖Rw‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (sq_nonneg _)
    linarith [h1.trans h3]
  have hu2 : ‖(crossMoment μ xk zk - crossMoment μ x zk) * Rw.pinv‖ ^ 2 ≤
      εX * ‖zk‖ ^ 2 * Ek := by
    rw [← crossMoment_sub_left]
    have h1 := frobenius_norm_sq_mul_le (crossMoment μ (xk - x) zk) Rw.pinv
    have h2 : ‖crossMoment μ (xk - x) zk‖ ^ 2 ≤ εX * ‖zk‖ ^ 2 := by
      refine (frobenius_norm_sq_crossMoment_le μ (xk - x) zk).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right hεX (sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  have hu3 : ‖(crossMoment μ x zk - crossMoment μ x wk) * Rw.pinv‖ ^ 2 ≤
      εY * lamQ * Rhat * ‖x‖ ^ 2 * Ek := by
    rw [← crossMoment_sub_right]
    have h1 := frobenius_norm_sq_mul_le (crossMoment μ x (zk - wk)) Rw.pinv
    have h2 : ‖crossMoment μ x (zk - wk)‖ ^ 2 ≤ ‖x‖ ^ 2 * (Rhat * lamQ * εY) :=
      (frobenius_norm_sq_crossMoment_le μ x (zk - wk)).trans
        (mul_le_mul_of_nonneg_left hzw (sq_nonneg _))
    have h3 : ‖x‖ ^ 2 * (Rhat * lamQ * εY) * Ek = εY * lamQ * Rhat * ‖x‖ ^ 2 * Ek := by ring
    linarith [h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))]
  have hu4 : ‖Ak * (1 - Sz * Sz.pinv) * Rw‖ ^ 2 ≤ ‖Ak * (1 - Sz * Sz.pinv)‖ ^ 2 * ‖Rw‖ ^ 2 :=
    frobenius_norm_sq_mul_le (Ak * (1 - Sz * Sz.pinv)) Rw
  rw [hdecomp]
  have hsum := norm_sq_add_four_le
    (crossMoment μ xk zk * (Sz.pinv - Sw.pinv) * Rw)
    ((crossMoment μ xk zk - crossMoment μ x zk) * Rw.pinv)
    ((crossMoment μ x zk - crossMoment μ x wk) * Rw.pinv)
    (Ak * (1 - Sz * Sz.pinv) * Rw)
  linarith

/-- Sharp repaired Theorem 3 (`arXiv:2111.02141v1`, Eq. (20)) for general slack matrices
`A : Fin p → Matrix m n ℝ`: repairs the missing Cauchy–Schwarz factor (`4`), replaces `‖w_k‖^2` and
`‖E_{x_k w_k}‖^2` with `‖z_k‖^2` and `‖E_{x_k z_k}‖^2`, removes the spurious `λ_E` factor on the
`‖x‖^2 E_k` term, and uses `I - E_{z_k z_k} E_{z_k z_k}⁺` in the slack penalty. -/
theorem interpEstimator_error_le_repaired [DecidableEq n] {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (ySample : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (A : Fin p → Matrix m n ℝ)
    (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ)
    (hw : MutuallyOrthogonalVec μ (fun k ↦ R k (Q k y)))
    {εX εY lamE lamQ : ℝ} {Rhat : Fin p → ℝ}
    (hεX : ∀ k : Fin p, ‖x - xSample k‖ ^ 2 ≤ εX)
    (hεY : ∀ k : Fin p, ‖y - ySample k‖ ^ 2 ≤ εY)
    (hlamE : ∀ k : Fin p,
      ‖(crossMoment μ (R k (Q k (ySample k))) (R k (Q k (ySample k)))).pinv -
        (crossMoment μ (R k (Q k y)) (R k (Q k y))).pinv‖ ^ 2 ≤
          lamE * ‖R k (Q k (ySample k)) - R k (Q k y)‖ ^ 2)
    (hlamQ : ∀ k : Fin p, ‖Q k (ySample k) - Q k y‖ ^ 2 ≤ lamQ * ‖ySample k - y‖ ^ 2)
    (hRk : ∀ k : Fin p, ‖R k‖ ^ 2 ≤ Rhat k)
    (hlamE_nn : 0 ≤ lamE) (hlamQ_nn : 0 ≤ lamQ) (hRhat_nn : ∀ k : Fin p, 0 ≤ Rhat k) :
    let w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ := fun k ↦ R k (Q k y)
    let z : Fin p → Lp (EuclideanSpace ℝ n) 2 μ := fun k ↦ R k (Q k (ySample k))
    let T : Fin p → Matrix m n ℝ := fun k ↦ interpGain μ (xSample k) (z k) (A k)
    ‖x - interpEstimator μ Q R T y‖ ^ 2 ≤
      ‖x - wienerFilterLp μ x w‖ ^ 2 +
        4 * ∑ k : Fin p,
          let Sw := crossMoment μ (w k) (w k)
          let Rw := CFC.sqrt Sw
          let Sz := crossMoment μ (z k) (z k)
          let Ek := ‖Rw.pinv‖ ^ 2
          (εX * ‖z k‖ ^ 2 * Ek +
            εY * lamQ * Rhat k *
              (‖x‖ ^ 2 * Ek + lamE * ‖crossMoment μ (xSample k) (z k)‖ ^ 2 * ‖Rw‖ ^ 2) +
            ‖A k * (1 - Sz * Sz.pinv)‖ ^ 2 * ‖Rw‖ ^ 2) := by
  intro w z T
  rw [interpEstimator_error_eq_general μ Q R T x y hw, excessErrorFrobeniusSq_def, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
  exact single_term_excess_error_le μ x (xSample k) y (ySample k) (Q k) (R k) (A k)
    (hεX k) (hεY k) (hlamE k) (hlamQ k) (hRk k) hlamE_nn hlamQ_nn (hRhat_nn k)

/-- Sharp repaired Theorem 3 in the zero-slack case (`A = 0`), with tight Cauchy–Schwarz factor `3`.
-/
theorem interpEstimator_error_le_zeroSlack [DecidableEq n] {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (ySample : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ)
    (hw : MutuallyOrthogonalVec μ (fun k ↦ R k (Q k y)))
    {εX εY lamE lamQ : ℝ} {Rhat : Fin p → ℝ}
    (hεX : ∀ k : Fin p, ‖x - xSample k‖ ^ 2 ≤ εX)
    (hεY : ∀ k : Fin p, ‖y - ySample k‖ ^ 2 ≤ εY)
    (hlamE : ∀ k : Fin p,
      ‖(crossMoment μ (R k (Q k (ySample k))) (R k (Q k (ySample k)))).pinv -
        (crossMoment μ (R k (Q k y)) (R k (Q k y))).pinv‖ ^ 2 ≤
          lamE * ‖R k (Q k (ySample k)) - R k (Q k y)‖ ^ 2)
    (hlamQ : ∀ k : Fin p, ‖Q k (ySample k) - Q k y‖ ^ 2 ≤ lamQ * ‖ySample k - y‖ ^ 2)
    (hRk : ∀ k : Fin p, ‖R k‖ ^ 2 ≤ Rhat k)
    (hlamE_nn : 0 ≤ lamE) (hlamQ_nn : 0 ≤ lamQ) (hRhat_nn : ∀ k : Fin p, 0 ≤ Rhat k) :
    let w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ := fun k ↦ R k (Q k y)
    let z : Fin p → Lp (EuclideanSpace ℝ n) 2 μ := fun k ↦ R k (Q k (ySample k))
    let T : Fin p → Matrix m n ℝ := fun k ↦ interpGain μ (xSample k) (z k) 0
    ‖x - interpEstimator μ Q R T y‖ ^ 2 ≤
      ‖x - wienerFilterLp μ x w‖ ^ 2 +
        3 * ∑ k : Fin p,
          let Sw := crossMoment μ (w k) (w k)
          let Rw := CFC.sqrt Sw
          let Ek := ‖Rw.pinv‖ ^ 2
          (εX * ‖z k‖ ^ 2 * Ek +
            εY * lamQ * Rhat k *
              (‖x‖ ^ 2 * Ek + lamE * ‖crossMoment μ (xSample k) (z k)‖ ^ 2 * ‖Rw‖ ^ 2)) := by
  intro w z T
  rw [interpEstimator_error_eq_general μ Q R T x y hw, excessErrorFrobeniusSq_def, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
  set wk := R k (Q k y)
  set zk := R k (Q k (ySample k))
  set Sw := crossMoment μ wk wk
  set Rw := CFC.sqrt Sw
  set Sz := crossMoment μ zk zk
  have hSw_psd : Sw.PosSemidef := posSemidef_crossMoment_self μ wk
  have hRw_pinv : Rw.pinv = Sw.pinv * Rw := pinv_cfc_sqrt_eq_pinv_mul_sqrt hSw_psd
  have hdecomp : T k * Rw - crossMoment μ x wk * Rw.pinv =
      crossMoment μ (xSample k) zk * (Sz.pinv - Sw.pinv) * Rw +
      (crossMoment μ (xSample k) zk - crossMoment μ x zk) * Rw.pinv +
      (crossMoment μ x zk - crossMoment μ x wk) * Rw.pinv := by
    simp only [T, interpGain_zero]
    rw [hRw_pinv]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hzw : ‖zk - wk‖ ^ 2 ≤ Rhat k * lamQ * εY := by
    have h1 : ‖zk - wk‖ ^ 2 ≤ ‖R k‖ ^ 2 * ‖Q k (ySample k) - Q k y‖ ^ 2 := by
      rw [← map_sub (R k) (Q k (ySample k)) (Q k y), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((R k).le_opNorm _) 2
    have h2 : ‖R k‖ ^ 2 * ‖Q k (ySample k) - Q k y‖ ^ 2 ≤ Rhat k * (lamQ * εY) := by
      refine mul_le_mul (hRk k) ?_ (sq_nonneg _) (hRhat_nn k)
      refine (hlamQ k).trans (mul_le_mul_of_nonneg_left ?_ hlamQ_nn)
      rw [norm_sub_rev]
      exact hεY k
    linarith
  have hu1 : ‖crossMoment μ (xSample k) zk * (Sz.pinv - Sw.pinv) * Rw‖ ^ 2 ≤
      εY * lamQ * Rhat k * lamE * ‖crossMoment μ (xSample k) zk‖ ^ 2 * ‖Rw‖ ^ 2 := by
    have h1 :=
      (frobenius_norm_sq_mul_le (crossMoment μ (xSample k) zk * (Sz.pinv - Sw.pinv)) Rw).trans
      (mul_le_mul_of_nonneg_right
        (frobenius_norm_sq_mul_le (crossMoment μ (xSample k) zk) (Sz.pinv - Sw.pinv)) (sq_nonneg _))
    have h2 : ‖Sz.pinv - Sw.pinv‖ ^ 2 ≤ lamE * (Rhat k * lamQ * εY) :=
      (hlamE k).trans (mul_le_mul_of_nonneg_left hzw hlamE_nn)
    have h3 : ‖crossMoment μ (xSample k) zk‖ ^ 2 * ‖Sz.pinv - Sw.pinv‖ ^ 2 * ‖Rw‖ ^ 2 ≤
        ‖crossMoment μ (xSample k) zk‖ ^ 2 * (lamE * (Rhat k * lamQ * εY)) * ‖Rw‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (sq_nonneg _)
    linarith [h1.trans h3]
  have hu2 : ‖(crossMoment μ (xSample k) zk - crossMoment μ x zk) * Rw.pinv‖ ^ 2 ≤
      εX * ‖zk‖ ^ 2 * ‖Rw.pinv‖ ^ 2 := by
    rw [← crossMoment_sub_left]
    have h1 := frobenius_norm_sq_mul_le (crossMoment μ (xSample k - x) zk) Rw.pinv
    have h2 : ‖crossMoment μ (xSample k - x) zk‖ ^ 2 ≤ εX * ‖zk‖ ^ 2 := by
      refine (frobenius_norm_sq_crossMoment_le μ (xSample k - x) zk).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (hεX k) (sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  have hu3 : ‖(crossMoment μ x zk - crossMoment μ x wk) * Rw.pinv‖ ^ 2 ≤
      εY * lamQ * Rhat k * ‖x‖ ^ 2 * ‖Rw.pinv‖ ^ 2 := by
    rw [← crossMoment_sub_right]
    have h1 := frobenius_norm_sq_mul_le (crossMoment μ x (zk - wk)) Rw.pinv
    have h2 : ‖crossMoment μ x (zk - wk)‖ ^ 2 ≤ ‖x‖ ^ 2 * (Rhat k * lamQ * εY) :=
      (frobenius_norm_sq_crossMoment_le μ x (zk - wk)).trans
        (mul_le_mul_of_nonneg_left hzw (sq_nonneg _))
    have h3 : ‖x‖ ^ 2 * (Rhat k * lamQ * εY) * ‖Rw.pinv‖ ^ 2 =
        εY * lamQ * Rhat k * ‖x‖ ^ 2 * ‖Rw.pinv‖ ^ 2 := by ring
    linarith [h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))]
  rw [hdecomp]
  have hsum := norm_sq_add_three_le
    (crossMoment μ (xSample k) zk * (Sz.pinv - Sw.pinv) * Rw)
    ((crossMoment μ (xSample k) zk - crossMoment μ x zk) * Rw.pinv)
    ((crossMoment μ x zk - crossMoment μ x wk) * Rw.pinv)
  linarith

private lemma frobenius_norm_one_sub_mul_pinv_le [DecidableEq n] (S : Matrix n n ℝ) :
    ‖(1 : Matrix n n ℝ) - S * S.pinv‖ ≤ Real.sqrt (Fintype.card n) := by
  let Q : Matrix n n ℝ := S * S.pinv
  let P : Matrix n n ℝ := 1 - Q
  have hQ_symm : Q.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.isMoorePenroseInverse_pinv S).2.2.1
  have hQ_idem : Q * Q = Q := by
    calc Q * Q
        = S * (S.pinv * S * S.pinv) := by simp only [Q, Matrix.mul_assoc]
      _ = Q := by rw [Matrix.pinv_mul_self_mul_pinv S]
  have hP_symm : P.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, hQ_symm.eq]
  have hP_idem : P * P = P := by
    have h1 : P * P = (1 - Q) - Q + Q * Q := by
      simp only [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [h1, hQ_idem, sub_add_cancel]
  have hQ_tr : 0 ≤ Q.trace := by
    have hsq : ‖Q‖ ^ 2 = Q.trace := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, hQ_symm.eq, hQ_idem]
    linarith [sq_nonneg ‖Q‖]
  have hP_sq : ‖P‖ ^ 2 ≤ (Fintype.card n : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hP_symm.eq, hP_idem]
    simp only [P, Matrix.trace_sub, Matrix.trace_one]
    linarith
  rw [← Real.sqrt_sq (norm_nonneg P)]
  exact Real.sqrt_le_sqrt hP_sq

/-- Unconditional convergence of the slack projection error
`‖A * (1 - E_{z z} E_{z z}⁺) E_{w w}^{1/2}‖ → 0` as `z → w` in `L²(μ, ℝ^n)` (even when
`E_{w w}` is singular), proved via continuity of `CFC.sqrt` on the positive-semidefinite cone. -/
theorem tendsto_slack_term_zero_of_tendsto [DecidableEq n] {ι : Type*} (l : Filter ι)
    {z : ι → Lp (EuclideanSpace ℝ n) 2 μ} {w : Lp (EuclideanSpace ℝ n) 2 μ}
    (hz : Tendsto z l (𝓝 w)) (A : Matrix m n ℝ) :
    Tendsto
      (fun a ↦ ‖A * (1 - crossMoment μ (z a) (z a) * (crossMoment μ (z a) (z a)).pinv) *
        CFC.sqrt (crossMoment μ w w)‖)
      l (𝓝 0) := by
  let Sw := crossMoment μ w w
  let Rw := CFC.sqrt Sw
  have hSw_psd : Sw.PosSemidef := posSemidef_crossMoment_self μ w
  have hSz_tend : Tendsto (fun a ↦ crossMoment μ (z a) (z a)) l (𝓝 Sw) :=
    ((continuous_crossMoment μ).continuousAt (x := (w, w))).tendsto.comp (hz.prodMk_nhds hz)
  have hsqrt_cont : ContinuousWithinAt (CFC.sqrt : Matrix n n ℝ → Matrix n n ℝ)
      {M | M.PosSemidef} Sw :=
    Matrix.continuousOn_cfc_sqrt Sw hSw_psd
  have hsqrt_tend : Tendsto (fun a ↦ CFC.sqrt (crossMoment μ (z a) (z a))) l (𝓝 Rw) :=
    hsqrt_cont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSz_tend
      (Eventually.of_forall fun a ↦ posSemidef_crossMoment_self μ (z a)))
  have hdiff_tend : Tendsto (fun a ↦ Rw - CFC.sqrt (crossMoment μ (z a) (z a))) l (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := Rw)).sub hsqrt_tend
  have hbound : ∀ a,
      ‖A * (1 - crossMoment μ (z a) (z a) * (crossMoment μ (z a) (z a)).pinv) * Rw‖ ≤
        ‖A‖ * Real.sqrt (Fintype.card n) * ‖Rw - CFC.sqrt (crossMoment μ (z a) (z a))‖ := by
    intro a
    let Sz := crossMoment μ (z a) (z a)
    have hSz_psd : Sz.PosSemidef := posSemidef_crossMoment_self μ (z a)
    have hid : (1 - Sz * Sz.pinv) * Rw = (1 - Sz * Sz.pinv) * (Rw - CFC.sqrt Sz) := by
      rw [Matrix.mul_sub, one_sub_mul_pinv_mul_cfc_sqrt hSz_psd, sub_zero]
    have hproj_norm : ‖(1 : Matrix n n ℝ) - Sz * Sz.pinv‖ ≤ Real.sqrt (Fintype.card n) :=
      frobenius_norm_one_sub_mul_pinv_le Sz
    calc ‖A * (1 - Sz * Sz.pinv) * Rw‖
        = ‖A * ((1 - Sz * Sz.pinv) * (Rw - CFC.sqrt Sz))‖ := by
            rw [Matrix.mul_assoc, hid]
      _ ≤ ‖A‖ * ‖(1 - Sz * Sz.pinv) * (Rw - CFC.sqrt Sz)‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ‖A‖ * (‖(1 : Matrix n n ℝ) - Sz * Sz.pinv‖ * ‖Rw - CFC.sqrt Sz‖) :=
            mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg A)
      _ ≤ ‖A‖ * (Real.sqrt (Fintype.card n) * ‖Rw - CFC.sqrt Sz‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hproj_norm (norm_nonneg _)) (norm_nonneg A)
      _ = ‖A‖ * Real.sqrt (Fintype.card n) * ‖Rw - CFC.sqrt Sz‖ := by ring
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  have hmul : Tendsto
      (fun a ↦ ‖A‖ * Real.sqrt (Fintype.card n) * ‖Rw - CFC.sqrt (crossMoment μ (z a) (z a))‖)
      l (𝓝 (‖A‖ * Real.sqrt (Fintype.card n) * ‖(0 : Matrix n n ℝ)‖)) :=
    tendsto_const_nhds.mul hdiff_tend.norm
  simpa using hmul

/-- Repaired Theorem 2 (`arXiv:2111.02141v1`, Eq. (17)): when each sample pair
`(xSample a k, ySample a k)` converges to `(x, y)` along `l`, each `Q k` is continuous at `y`,
and each auto-moment matrix `crossMoment μ (R k (Q k y)) (R k (Q k y))` is positive definite,
the interpolation estimator is asymptotically optimal (`IsAsymptoticallyOptimalFilter`) for
arbitrary slack matrices `A : ι → Fin p → Matrix m n ℝ`. -/
theorem tendsto_interpEstimator_error_repaired [DecidableEq n] {ι : Type*} (l : Filter ι) {p : ℕ}
    (xSample : ι → Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (ySample : ι → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (A : ι → Fin p → Matrix m n ℝ)
    (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ)
    (hw : MutuallyOrthogonalVec μ (fun k ↦ R k (Q k y)))
    (hw_pos : ∀ k : Fin p, (crossMoment μ (R k (Q k y)) (R k (Q k y))).PosDef)
    (hQ : ∀ k : Fin p, ContinuousAt (Q k) y)
    (hx : ∀ k : Fin p, Tendsto (fun a ↦ xSample a k) l (𝓝 x))
    (hy : ∀ k : Fin p, Tendsto (fun a ↦ ySample a k) l (𝓝 y)) :
    let w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ := fun k ↦ R k (Q k y)
    let F : ι → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ m) 2 μ :=
      fun a ↦ interpEstimator μ Q R
        (fun k ↦ interpGain μ (xSample a k) (R k (Q k (ySample a k))) (A a k))
    IsAsymptoticallyOptimalFilter μ l F x w y := by
  intro w F
  rw [isAsymptoticallyOptimalFilter_def]
  let zSeq : ι → Fin p → Lp (EuclideanSpace ℝ n) 2 μ := fun a k ↦ R k (Q k (ySample a k))
  let TSeq : ι → Fin p → Matrix m n ℝ := fun a k ↦
    interpGain μ (xSample a k) (zSeq a k) (A a k)
  have hz : ∀ k : Fin p, Tendsto (fun a ↦ zSeq a k) l (𝓝 (w k)) := fun k ↦
    (R k).continuous.continuousAt.tendsto.comp ((hQ k).tendsto.comp (hy k))
  have hT : ∀ k : Fin p, Tendsto (fun a ↦ TSeq a k) l (𝓝 (wienerGain μ x (w k))) := by
    intro k
    have h1 := tendsto_wienerGain_of_posDef μ (hw_pos k) (hx k) (hz k) (fun a ↦ A a k)
    simpa [TSeq, interpGain_def, zSeq] using h1
  have hJ1 : Tendsto (fun a ↦ excessErrorFrobeniusSq μ x w (TSeq a)) l (𝓝 0) := by
    simp_rw [excessErrorFrobeniusSq_def]
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin p)), Tendsto (fun a ↦
        ‖TSeq a k * CFC.sqrt (crossMoment μ (w k) (w k)) -
          crossMoment μ x (w k) * (CFC.sqrt (crossMoment μ (w k) (w k))).pinv‖ ^ 2) l (𝓝 0) := by
      intro k _
      have hmul : Tendsto (fun a ↦ TSeq a k * CFC.sqrt (crossMoment μ (w k) (w k))) l
          (𝓝 (wienerGain μ x (w k) * CFC.sqrt (crossMoment μ (w k) (w k)))) :=
        (continuous_id.matrix_mul
          (continuous_const (y := CFC.sqrt (crossMoment μ (w k) (w k))))).continuousAt.tendsto.comp
          (hT k)
      have hsub := ((hmul.sub (tendsto_const_nhds
        (x := crossMoment μ x (w k) * (CFC.sqrt (crossMoment μ (w k) (w k))).pinv))).norm).pow 2
      have hzero : ‖wienerGain μ x (w k) * CFC.sqrt (crossMoment μ (w k) (w k)) -
          crossMoment μ x (w k) * (CFC.sqrt (crossMoment μ (w k) (w k))).pinv‖ ^ 2 = 0 := by
        rw [wienerGain_def, Matrix.mul_assoc,
          ← pinv_cfc_sqrt_eq_pinv_mul_sqrt (posSemidef_crossMoment_self μ (w k)), sub_self,
          norm_zero, sq, zero_mul]
      rwa [hzero] at hsub
    have hsum : ∀ s : Finset (Fin p), Tendsto (fun a ↦ ∑ k ∈ s,
        ‖TSeq a k * CFC.sqrt (crossMoment μ (w k) (w k)) -
          crossMoment μ x (w k) * (CFC.sqrt (crossMoment μ (w k) (w k))).pinv‖ ^ 2) l (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [tendsto_const_nhds]
      | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          simpa only [add_zero] using (hterm a (Finset.mem_univ a)).add ih
    exact hsum Finset.univ
  have heq : Tendsto (fun a ↦
      ‖x - wienerFilterLp μ x w‖ ^ 2 + excessErrorFrobeniusSq μ x w (TSeq a)) l
      (𝓝 (‖x - wienerFilterLp μ x w‖ ^ 2)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hJ1
  refine heq.congr fun a ↦ ?_
  exact (interpEstimator_error_eq_general μ Q R (TSeq a) x y hw).symm

/-- Monotone error reduction with respect to filter order `p` (Remark 4 of `arXiv:2111.02141v1`):
adding an `(p + 1)`-th orthogonal feature signal `w p` cannot increase the optimal individual
Wiener estimation error `‖x - wienerFilterLp μ x w‖ ^ 2`. -/
theorem norm_sq_sub_wienerFilterLp_succ_le {p : ℕ}
    (x : Lp (EuclideanSpace ℝ m) 2 μ)
    {w : Fin (p + 1) → Lp (EuclideanSpace ℝ n) 2 μ}
    (hw : MutuallyOrthogonalVec μ w) :
    ‖x - wienerFilterLp μ x w‖ ^ 2 ≤
      ‖x - wienerFilterLp μ x (fun j : Fin p ↦ w j.castSucc)‖ ^ 2 := by
  classical
  have hw' : MutuallyOrthogonalVec μ (fun j : Fin p ↦ w j.castSucc) :=
    fun i j hij ↦ hw (Fin.castSucc_injective p |>.ne hij)
  rw [norm_sq_sub_wienerFilterLp_eq μ x hw, norm_sq_sub_wienerFilterLp_eq μ x hw',
    Fin.sum_univ_castSucc]
  linarith [sq_nonneg ‖crossMoment μ x (w (Fin.last p)) *
    (CFC.sqrt (crossMoment μ (w (Fin.last p)) (w (Fin.last p)))).pinv‖]

end RepairedErrorAnalysis

end Papers.arxiv_2111_02141
