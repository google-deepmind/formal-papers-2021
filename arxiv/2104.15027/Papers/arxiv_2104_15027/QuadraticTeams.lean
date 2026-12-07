module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Emil Björnson, David
   Gesbert, "Team MMSE Precoding with Applications to Cell-free Massive MIMO", arXiv:2104.15027
   (v2), https://arxiv.org/abs/2104.15027. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2104_15027.Defs
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Topology.Instances.Matrix

/-!
# Quadratic Team Formulation and Optimal Distributed Precoding

Formalization of Section III-B (Remark 1, second-moment comparison, gradient-vs-linear
stationarity equivalence, and a.s. positive definiteness of `𝔼[Q_{l, l} | S_l]`) for
`arXiv:2104.15027v2`.

## Main declarations

* `Papers.arxiv_2104_15027.mseIntegrand_eq_unitWeights_weightedChannel`,
  `Papers.arxiv_2104_15027.mseENNReal_eq_unitWeights_weightedChannel`,
  `Papers.arxiv_2104_15027.mseObjective_eq_unitWeights_weightedChannel`,
  `Papers.arxiv_2104_15027.hasFiniteMSE_iff_unitWeights_weightedChannel`,
  `Papers.arxiv_2104_15027.isTeamOptimal_iff_unitWeights_weightedChannel`,
  `Papers.arxiv_2104_15027.mseIntegrand_unitWeights_eq_quadraticTeamCost`,
  `Papers.arxiv_2104_15027.hasFiniteFadingPower_of_hasFiniteGramSecondMoment`
* `Papers.arxiv_2104_15027.fderiv_condQuadraticFunctional`,
  `Papers.arxiv_2104_15027.isStationaryGradient_iff_isStationaryLinear`,
  `Papers.arxiv_2104_15027.posDef_ae_condExpMatrix_gramBlock_diag`
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2104_15027

/-! ### Private Flatten, Measurability, and Positive-Definiteness Helpers -/

section PrivateHelpers

private noncomputable def flatten {L N : ℕ} (v : Fin L → EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin L × Fin N) :=
  WithLp.toLp 2 (fun p : Fin L × Fin N ↦ v p.1 p.2)

private noncomputable def unflatten {L N : ℕ} (x : EuclideanSpace ℂ (Fin L × Fin N)) :
    Fin L → EuclideanSpace ℂ (Fin N) :=
  fun l ↦ WithLp.toLp 2 (fun n ↦ x (l, n))

@[simp]
private lemma flatten_apply {L N : ℕ} (v : Fin L → EuclideanSpace ℂ (Fin N)) (p : Fin L × Fin N) :
    flatten v p = v p.1 p.2 := rfl

@[simp]
private lemma unflatten_apply {L N : ℕ} (x : EuclideanSpace ℂ (Fin L × Fin N))
    (l : Fin L) (n : Fin N) :
    unflatten x l n = x (l, n) := rfl

@[simp]
private lemma unflatten_flatten {L N : ℕ} (v : Fin L → EuclideanSpace ℂ (Fin N)) :
    unflatten (flatten v) = v := by
  ext l n; simp

@[simp]
private lemma flatten_unflatten {L N : ℕ} (x : EuclideanSpace ℂ (Fin L × Fin N)) :
    flatten (unflatten x) = x := by
  ext p; simp

private lemma flatten_zero {L N : ℕ} :
    flatten (0 : Fin L → EuclideanSpace ℂ (Fin N)) = 0 := by
  ext p; simp

private lemma flatten_add {L N : ℕ} (u v : Fin L → EuclideanSpace ℂ (Fin N)) :
    flatten (u + v) = flatten u + flatten v := by
  ext p; simp

private lemma flatten_sub {L N : ℕ} (u v : Fin L → EuclideanSpace ℂ (Fin N)) :
    flatten (u - v) = flatten u - flatten v := by
  ext p; simp

private lemma flatten_smul {L N : ℕ} (c : ℂ) (v : Fin L → EuclideanSpace ℂ (Fin N)) :
    flatten (c • v) = c • flatten v := by
  ext p; simp

private lemma norm_sq_flatten {L N : ℕ} (v : Fin L → EuclideanSpace ℂ (Fin N)) :
    ‖flatten v‖ ^ 2 = ∑ l, ‖v l‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, flatten_apply, Fintype.sum_prod_type]

private lemma norm_sq_unflatten {L N : ℕ} (x : EuclideanSpace ℂ (Fin L × Fin N)) :
    ∑ l, ‖unflatten x l‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa [unflatten_flatten] using (norm_sq_flatten (unflatten x)).symm

private lemma norm_unflatten_le {L N : ℕ} (x : EuclideanSpace ℂ (Fin L × Fin N)) (l : Fin L) :
    ‖unflatten x l‖ ≤ ‖x‖ := by
  have hsq : ‖unflatten x l‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← norm_sq_unflatten x]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖unflatten x j‖) (Finset.mem_univ l)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma inner_flatten {L N : ℕ} (u v : Fin L → EuclideanSpace ℂ (Fin N)) :
    inner ℂ (flatten u) (flatten v) = ∑ l, inner ℂ (u l) (v l) := by
  simp only [PiLp.inner_apply, flatten_apply, Fintype.sum_prod_type]

private noncomputable def stackedChannel {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (ω : Ω) :
    Matrix (Fin K) (Fin L × Fin N) ℂ :=
  Matrix.of fun k p ↦ H p.1 ω k p.2

@[simp]
private lemma stackedChannel_apply {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (ω : Ω) (k : Fin K) (p : Fin L × Fin N) :
    stackedChannel H ω k p = H p.1 ω k p.2 := rfl

private lemma matVec_stackedChannel {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (v : Fin L → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    matVec (stackedChannel H ω) (flatten v) = ∑ l, matVec (H l ω) (v l) := by
  ext k
  simp [matVec_apply, Fintype.sum_prod_type, WithLp.ofLp_sum, Finset.sum_apply,
    Matrix.mulVec, dotProduct]

private lemma matVec_stackedChannel_conjTranspose {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (ω : Ω) (y : EuclideanSpace ℂ (Fin K)) :
    matVec (stackedChannel H ω)ᴴ y = flatten fun l ↦ matVec (H l ω)ᴴ y := by
  ext p
  simp [matVec_apply, Matrix.conjTranspose_apply]

private lemma fullGramMatrix_eq_stacked {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (ω : Ω) :
    fullGramMatrix H P ω =
      (stackedChannel H ω)ᴴ * stackedChannel H ω + ((P⁻¹ : ℝ) : ℂ) • 1 := by
  ext p q
  rw [fullGramMatrix_apply, gramBlock_def]
  by_cases h1 : p.1 = q.1
  · by_cases h2 : p.2 = q.2
    · have hpq : p = q := Prod.ext h1 h2
      simp [hpq, Matrix.mul_apply]
    · have hpq : p ≠ q := fun h ↦ h2 (congrArg Prod.snd h)
      simp [h1, h2, hpq, Matrix.mul_apply]
  · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
    simp [h1, hpq, Matrix.mul_apply]

private lemma inner_matVec_fullGramMatrix {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (ω : Ω)
    (u v : Fin L → EuclideanSpace ℂ (Fin N)) :
    inner ℂ (flatten u) (matVec (fullGramMatrix H P ω) (flatten v)) =
      ∑ l, ∑ j, inner ℂ (u l) (matVec (gramBlock H P l j ω) (v j)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, matVec_apply, fullGramMatrix_apply,
    Fintype.sum_prod_type, flatten_apply, starRingEnd_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.sum_mul]

private lemma fullGramMatrix_isHermitian {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (ω : Ω) :
    (fullGramMatrix H P ω).IsHermitian := by
  rw [fullGramMatrix_eq_stacked]
  exact (Matrix.isHermitian_conjTranspose_mul_self _).add
    (Matrix.isHermitian_one.smul (Complex.conj_ofReal P⁻¹))

private lemma fullGramMatrix_posDef {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {P : ℝ} (hP : 0 < P) (ω : Ω) :
    (fullGramMatrix H P ω).PosDef := by
  rw [fullGramMatrix_eq_stacked]
  have h1 : (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ)).PosDef := by
    have hp : (0 : ℂ) < ((P⁻¹ : ℝ) : ℂ) := Complex.real_lt_real.2 (inv_pos.mpr hP)
    simpa using (Matrix.PosDef.one : (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ).PosDef).smul hp
  exact Matrix.PosDef.posSemidef_add (Matrix.posSemidef_conjTranspose_mul_self _) h1

private lemma re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by
  simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) x)

private lemma re_inner_symm_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x y : E) :
    (inner ℂ x y).re = (inner ℂ y x).re := by
  simpa using (inner_re_symm (𝕜 := ℂ) x y)

private lemma re_inner_matVec_fullGramMatrix_ge {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {P : ℝ} (hP : 0 < P) (ω : Ω)
    (x : EuclideanSpace ℂ (Fin L × Fin N)) :
    P⁻¹ * ‖x‖ ^ 2 ≤ (inner ℂ x (matVec (fullGramMatrix H P ω) x)).re := by
  have _ := hP
  rw [fullGramMatrix_eq_stacked, matVec_add_left]
  have h1 : (inner ℂ x (matVec ((stackedChannel H ω)ᴴ * stackedChannel H ω) x)).re =
      ‖matVec (stackedChannel H ω) x‖ ^ 2 := by
    rw [matVec_mul, inner_matVec_right, Matrix.conjTranspose_conjTranspose,
      re_inner_self_eq_norm_sq]
  have h2 : (inner ℂ x (matVec (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) x)).re =
      P⁻¹ * ‖x‖ ^ 2 := by
    have hsm : matVec (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ)) x =
        ((P⁻¹ : ℝ) : ℂ) • x := by
      ext p; simp [matVec_apply, Matrix.one_apply]
    rw [hsm, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, re_inner_self_eq_norm_sq]
  rw [inner_add_right, Complex.add_re, h1, h2]
  linarith [sq_nonneg ‖matVec (stackedChannel H ω) x‖]

private lemma re_inner_matVec_inv_fullGramMatrix_le {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {P : ℝ} (hP : 0 < P) (ω : Ω)
    (z : EuclideanSpace ℂ (Fin L × Fin N)) :
    (inner ℂ z (matVec (fullGramMatrix H P ω)⁻¹ z)).re ≤ P * ‖z‖ ^ 2 := by
  have hQ : (fullGramMatrix H P ω).PosDef := fullGramMatrix_posDef H hP ω
  let w := matVec (fullGramMatrix H P ω)⁻¹ z
  have hQw : matVec (fullGramMatrix H P ω) w = z := by
    dsimp [w]
    rw [← matVec_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit),
      matVec_one]
  have hre : (inner ℂ z w).re = (inner ℂ w z).re := re_inner_symm_complex z w
  have hw_sq : P⁻¹ * ‖w‖ ^ 2 ≤ (inner ℂ w z).re := by
    simpa [hQw] using re_inner_matVec_fullGramMatrix_ge H hP ω w
  have hcs : (inner ℂ w z).re ≤ ‖w‖ * ‖z‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm w z)
  have hle : P⁻¹ * ‖w‖ ≤ ‖z‖ := by
    by_cases hw0 : ‖w‖ = 0
    · simp [hw0]
    · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      nlinarith
  have hw_le : ‖w‖ ≤ P * ‖z‖ := by
    have : ‖w‖ = P * (P⁻¹ * ‖w‖) := by field_simp [hP.ne']
    rw [this]
    exact mul_le_mul_of_nonneg_left hle hP.le
  rw [hre]
  calc (inner ℂ w z).re ≤ ‖w‖ * ‖z‖ := hcs
    _ ≤ (P * ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right hw_le (norm_nonneg z)
    _ = P * ‖z‖ ^ 2 := by ring

private lemma measurable_fullGramMatrix {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (hH : ∀ l, Measurable (H l)) (P : ℝ) :
    Measurable (fullGramMatrix H P) := by
  rw [Matrix.measurable_iff]
  intro p q
  simp only [fullGramMatrix_apply, gramBlock_def]
  have hprod : ∀ l j, Measurable (fun ω ↦ ((H l ω)ᴴ * H j ω) p.2 q.2) := by
    intro l j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      (Complex.continuous_conj.measurable.comp
        ((hH l).eval_matrix (i := k) (j := p.2))).mul (hH j).eval_matrix
  split_ifs with h
  · exact (hprod p.1 p.1).add measurable_const
  · exact hprod p.1 q.1

private lemma measurable_cfc_sqrt_fullGramMatrix {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) :
    Measurable (fun ω ↦ CFC.sqrt (fullGramMatrix H P ω)) := by
  have heq : (fun ω ↦ CFC.sqrt (fullGramMatrix H P ω)) =
      fun ω ↦ cfc Real.sqrt (fullGramMatrix H P ω) := by
    ext ω
    rw [CFC.sqrt_eq_real_sqrt _ (fullGramMatrix_posDef H hP ω).posSemidef.nonneg, cfcₙ_eq_cfc]
  rw [heq]
  exact (TauCeti.measurable_matrix_cfc Real.continuous_sqrt).comp (measurable_fullGramMatrix H hH P)

private lemma measurable_inv_cfc_sqrt_fullGramMatrix {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) :
    Measurable (fun ω ↦ (CFC.sqrt (fullGramMatrix H P ω))⁻¹) :=
  TauCeti.measurable_matrix_inv.comp (measurable_cfc_sqrt_fullGramMatrix H hH hP)

private lemma continuous_matVec_uncurry (a b : ℕ) :
    Continuous (fun p : Matrix (Fin a) (Fin b) ℂ × EuclideanSpace ℂ (Fin b) ↦
      matVec p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin a ↦ ℂ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  have heq : (fun p : Matrix (Fin a) (Fin b) ℂ × EuclideanSpace ℂ (Fin b) ↦
      (matVec p.1 p.2).ofLp i) =
      fun p ↦ ∑ j : Fin b, p.1 i j * p.2 j := by
    ext p; simp [matVec_apply]
  rw [heq]
  have hsum : ∀ s : Finset (Fin b),
      Continuous (fun p : Matrix (Fin a) (Fin b) ℂ × EuclideanSpace ℂ (Fin b) ↦
        ∑ j ∈ s, p.1 i j * p.2 j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      have h1 : Continuous (fun p : Matrix (Fin a) (Fin b) ℂ × EuclideanSpace ℂ (Fin b) ↦
          p.1 i j) := by
        have hi : Continuous (fun M : Matrix (Fin a) (Fin b) ℂ ↦ M i) :=
          @continuous_apply (Fin a) (fun _ ↦ Fin b → ℂ) _ i
        have hj : Continuous (fun v : Fin b → ℂ ↦ v j) := continuous_apply j
        exact (hj.comp hi).comp continuous_fst
      have h2 : Continuous (fun p : Matrix (Fin a) (Fin b) ℂ × EuclideanSpace ℂ (Fin b) ↦
          p.2 j) :=
        (PiLp.continuous_apply 2 (fun _ : Fin b ↦ ℂ) j).comp continuous_snd
      exact (h1.mul h2).add ih
  exact hsum Finset.univ

private lemma aestronglyMeasurable_matVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : MeasurableSpace Ω} {a b : ℕ}
    {A : Ω → Matrix (Fin a) (Fin b) ℂ} {v : Ω → EuclideanSpace ℂ (Fin b)}
    (hA : AEStronglyMeasurable[m] A μ) (hv : AEStronglyMeasurable[m] v μ) :
    AEStronglyMeasurable[m] (fun ω ↦ matVec (A ω) (v ω)) μ :=
  (continuous_matVec_uncurry a b).comp_aestronglyMeasurable (hA.prodMk hv)

private lemma stronglyMeasurable_matVec {Ω : Type*} {m : MeasurableSpace Ω} {a b : ℕ}
    {A : Ω → Matrix (Fin a) (Fin b) ℂ} {v : Ω → EuclideanSpace ℂ (Fin b)}
    (hA : StronglyMeasurable[m] A) (hv : StronglyMeasurable[m] v) :
    StronglyMeasurable[m] (fun ω ↦ matVec (A ω) (v ω)) :=
  (continuous_matVec_uncurry a b).comp_stronglyMeasurable (hA.prodMk hv)

private lemma norm_sq_cfc_sqrt_matVec_prod {a b : ℕ}
    {Q : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hQ : Q.PosSemidef)
    (x : EuclideanSpace ℂ (Fin a × Fin b)) :
    ‖matVec (CFC.sqrt Q) x‖ ^ 2 = (inner ℂ x (matVec Q x)).re := by
  have hsh : (CFC.sqrt Q).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  calc ‖matVec (CFC.sqrt Q) x‖ ^ 2
      = (inner ℂ (matVec (CFC.sqrt Q) x) (matVec (CFC.sqrt Q) x)).re :=
        (re_inner_self_eq_norm_sq _).symm
    _ = (inner ℂ x (matVec ((CFC.sqrt Q)ᴴ * CFC.sqrt Q) x)).re := by
        rw [matVec_mul, inner_matVec_left]
    _ = (inner ℂ x (matVec Q x)).re := by
        rw [hsh.eq, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]

private lemma norm_sq_inv_cfc_sqrt_matVec_prod {a b : ℕ}
    {Q : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hQ : Q.PosDef)
    (x : EuclideanSpace ℂ (Fin a × Fin b)) :
    ‖matVec (CFC.sqrt Q)⁻¹ x‖ ^ 2 = (inner ℂ x (matVec Q⁻¹ x)).re := by
  have hsh0 : (CFC.sqrt Q).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  have hsh : (CFC.sqrt Q)⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hsh0.eq]
  have hsq_inv : (CFC.sqrt Q)⁻¹ * (CFC.sqrt Q)⁻¹ = Q⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
  calc ‖matVec (CFC.sqrt Q)⁻¹ x‖ ^ 2
      = (inner ℂ (matVec (CFC.sqrt Q)⁻¹ x) (matVec (CFC.sqrt Q)⁻¹ x)).re :=
        (re_inner_self_eq_norm_sq _).symm
    _ = (inner ℂ x (matVec ((CFC.sqrt Q)⁻¹ᴴ * (CFC.sqrt Q)⁻¹) x)).re := by
        rw [matVec_mul, inner_matVec_left]
    _ = (inner ℂ x (matVec Q⁻¹ x)).re := by
        rw [hsh.eq, hsq_inv]

private lemma cfc_sqrt_mul_inv_cfc_sqrt_prod {a b : ℕ}
    {Q : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hQ : Q.PosDef) :
    CFC.sqrt Q * (CFC.sqrt Q)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hQ.isStrictlyPositive.isUnit_cfcSqrt Q))

private lemma inv_cfc_sqrt_mul_cfc_sqrt_prod {a b : ℕ}
    {Q : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hQ : Q.PosDef) :
    (CFC.sqrt Q)⁻¹ * CFC.sqrt Q = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hQ.isStrictlyPositive.isUnit_cfcSqrt Q))

private lemma norm_sq_matVec_le_frobenius {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ)
    (v : EuclideanSpace ℂ (Fin b)) :
    ‖matVec A v‖ ^ 2 ≤ frobeniusNormSq A * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, frobeniusNormSq_def, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [matVec_apply]
  have h1 : ‖∑ j : Fin b, A i j * v j‖ ≤ ∑ j : Fin b, ‖A i j‖ * ‖v j‖ := by
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun j ↦ A i j * v j)
  have h2 : (∑ j : Fin b, ‖A i j‖ * ‖v j‖) ^ 2 ≤
      (∑ j : Fin b, ‖A i j‖ ^ 2) * ∑ j : Fin b, ‖v j‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖v j‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

private lemma measurable_weightedChannel {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    (w : Fin K → ℝ) {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l)) :
    ∀ l, Measurable (weightedChannel w H l) := by
  intro l
  rw [Matrix.measurable_iff]
  intro k n
  simp only [weightedChannel_def, Matrix.mul_apply]
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hH l).eval_matrix

private lemma memLp_localChannelVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L N K : ℕ} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasFiniteFadingPower μ H) (l : Fin L) (k : Fin K) :
    MemLp (localChannelVec H l k) 2 μ := by
  rw [hasFiniteFadingPower_def] at hH
  have hmeas : AEStronglyMeasurable (localChannelVec H l k) μ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℂ)).comp_aestronglyMeasurable ?_
    have heq : (fun ω (n : Fin N) ↦ localChannelVec H l k ω n) =
        fun ω n ↦ star (H l ω k n) := by
      ext ω n; simp
    rw [heq]
    exact (measurable_pi_iff.mpr fun n ↦
      Complex.continuous_conj.measurable.comp ((hH.1 l).eval_matrix)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hsum : Integrable (fun ω ↦ ∑ n : Fin N, ‖H l ω k n‖ ^ 2) μ :=
    MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hH.2 l k n).norm.integrable_sq
  refine hsum.congr (Eventually.of_forall fun ω ↦ ?_)
  simp [EuclideanSpace.norm_sq_eq, localChannelVec_apply]

private lemma integrable_frobeniusNormSq_fullGramMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L N K : ℕ} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ}
    (hQ : HasFiniteGramSecondMoment μ H P) :
    Integrable (fun ω ↦ frobeniusNormSq (fullGramMatrix H P ω)) μ := by
  rw [hasFiniteGramSecondMoment_def] at hQ
  have hmeas : AEStronglyMeasurable (fun ω ↦ frobeniusNormSq (fullGramMatrix H P ω)) μ := by
    have hM := measurable_fullGramMatrix H hQ.1 P
    simp only [frobeniusNormSq_def]
    exact (Finset.measurable_sum _ fun p _ ↦ Finset.measurable_sum _ fun q _ ↦
      (hM.eval_matrix.norm).pow_const 2).aestronglyMeasurable
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas
    (Eventually.of_forall fun ω ↦ frobeniusNormSq_nonneg _)).mp hQ.2.ne

private lemma memLp_gramBlock_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L N K : ℕ} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ}
    (hQ : HasFiniteGramSecondMoment μ H P) (l j : Fin L) (n₁ n₂ : Fin N) :
    MemLp (fun ω ↦ gramBlock H P l j ω n₁ n₂) 2 μ := by
  have hQ' := hQ
  rw [hasFiniteGramSecondMoment_def] at hQ'
  have hM := measurable_fullGramMatrix H hQ'.1 P
  have hmeas : AEStronglyMeasurable (fun ω ↦ gramBlock H P l j ω n₁ n₂) μ :=
    (hM.eval_matrix (i := (l, n₁)) (j := (j, n₂))).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ by simp)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (integrable_frobeniusNormSq_fullGramMatrix hQ).mono'
    (hmeas.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), frobeniusNormSq_def]
  have hle1 : ‖gramBlock H P l j ω n₁ n₂‖ ^ 2 ≤
      ∑ q : Fin L × Fin N, ‖fullGramMatrix H P ω (l, n₁) q‖ ^ 2 := by
    simpa [fullGramMatrix_apply] using Finset.single_le_sum
      (f := fun q ↦ ‖fullGramMatrix H P ω (l, n₁) q‖ ^ 2)
      (fun q _ ↦ sq_nonneg _) (Finset.mem_univ (j, n₂))
  exact hle1.trans (Finset.single_le_sum
    (f := fun p ↦ ∑ q, ‖fullGramMatrix H P ω p q‖ ^ 2)
    (fun p _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (l, n₁)))

end PrivateHelpers

/-! ### Remark 1, Pointwise Cost Identity, and Second-Moment Implication -/

section Remark1AndCost

variable {Ω : Type*} {L N K : ℕ}

/-- Pointwise identity reducing general-weight MSE integrand to unit weights (`W = I`) on the
weighted channel family `W^{1/2} H_l` (`ms.tex:124-126`, Remark 1). -/
theorem mseIntegrand_eq_unitWeights_weightedChannel (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    mseIntegrand w H P k t ω = mseIntegrand (unitWeights K) (weightedChannel w H) P k t ω := by
  simp only [mseIntegrand_def]
  have hact : matVec (weightSqrtMatrix w) (channelAction H t ω) =
      matVec (weightSqrtMatrix (unitWeights K)) (channelAction (weightedChannel w H) t ω) := by
    have hunit : weightSqrtMatrix (unitWeights K) = (1 : Matrix (Fin K) (Fin K) ℂ) := by
      ext i j; simp [weightSqrtMatrix_def, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hunit, matVec_one]
    ext j
    simp only [matVec_apply, weightSqrtMatrix_def, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, channelAction_def,
      WithLp.ofLp_sum, Finset.sum_apply, ofLp_matVec, Matrix.mulVec, dotProduct,
      weightedChannel_def, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [Finset.sum_ite_eq, mul_assoc]
  rw [hact]

/-- Extended-nonnegative MSE objective equality under the Remark 1 weighted-channel reduction. -/
theorem mseENNReal_eq_unitWeights_weightedChannel [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Fin K → ℝ) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    mseENNReal μ w H P k t = mseENNReal μ (unitWeights K) (weightedChannel w H) P k t := by
  rw [mseENNReal_def, mseENNReal_def]
  congr with ω
  exact congrArg ENNReal.ofReal (mseIntegrand_eq_unitWeights_weightedChannel w H P k t ω)

/-- Real-valued MSE objective equality under the Remark 1 weighted-channel reduction. -/
theorem mseObjective_eq_unitWeights_weightedChannel [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Fin K → ℝ) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    mseObjective μ w H P k t = mseObjective μ (unitWeights K) (weightedChannel w H) P k t := by
  rw [mseObjective_def, mseObjective_def, mseENNReal_eq_unitWeights_weightedChannel]

/-- Finiteness of MSE equivalence under the Remark 1 weighted-channel reduction. -/
theorem hasFiniteMSE_iff_unitWeights_weightedChannel [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Fin K → ℝ) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    HasFiniteMSE μ w H P k t ↔ HasFiniteMSE μ (unitWeights K) (weightedChannel w H) P k t := by
  rw [hasFiniteMSE_def, hasFiniteMSE_def, mseENNReal_eq_unitWeights_weightedChannel]

/-- Team optimality equivalence under the Remark 1 weighted-channel reduction. -/
theorem isTeamOptimal_iff_unitWeights_weightedChannel {α : Fin L → Type*} [MeasurableSpace Ω]
    [∀ l, MeasurableSpace (α l)] (μ : Measure Ω) (S : ∀ l, Ω → α l) (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    IsTeamOptimal μ S w H P k t_star ↔
      IsTeamOptimal μ S (unitWeights K) (weightedChannel w H) P k t_star := by
  rw [isTeamOptimal_def, isTeamOptimal_def, hasFiniteMSE_iff_unitWeights_weightedChannel]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have h' := h t ht
    rw [mseENNReal_eq_unitWeights_weightedChannel (w := w),
      mseENNReal_eq_unitWeights_weightedChannel (w := w)] at h'
    exact h'
  · have h' := h t ht
    rw [← mseENNReal_eq_unitWeights_weightedChannel (w := w),
      ← mseENNReal_eq_unitWeights_weightedChannel (w := w)] at h'
    exact h'

/-- Pointwise quadratic team cost identity `‖H t - e_k‖^2 + ‖t‖^2 / P = c_k(H, t_1, …, t_L)`
(`ms.tex:148`, Eq. (7)). -/
theorem mseIntegrand_unitWeights_eq_quadraticTeamCost (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (P : ℝ) (k : Fin K) (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    mseIntegrand (unitWeights K) H P k t ω =
      quadraticTeamCost H P k ω (fun l ↦ t l ω) := by
  have hW : weightSqrtMatrix (unitWeights K) = (1 : Matrix (Fin K) (Fin K) ℂ) := by
    ext i j
    simp [weightSqrtMatrix_def, Matrix.diagonal_apply, Matrix.one_apply]
  have hcross : (inner ℂ (stdBasisVec K k) (channelAction H t ω)).re =
      (∑ l, inner ℂ (localChannelVec H l k ω) (t l ω)).re := by
    have hc : inner ℂ (stdBasisVec K k) (channelAction H t ω) =
        ∑ l, inner ℂ (localChannelVec H l k ω) (t l ω) := by
      simp only [PiLp.inner_apply, stdBasisVec_apply, RCLike.inner_apply, starRingEnd_apply]
      rw [Finset.sum_eq_single k]
      · simp only [ite_true, star_one, mul_one]
        rw [channelAction_apply_eq_effectiveGain, effectiveGain_def]
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
      · intro j _ hj; simp [hj]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hc]
  have hnorm_sub : ‖channelAction H t ω - stdBasisVec K k‖ ^ 2 =
      ‖channelAction H t ω‖ ^ 2 - 2 * (inner ℂ (stdBasisVec K k) (channelAction H t ω)).re +
        1 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_stdBasisVec, one_pow]
    change ‖channelAction H t ω‖ ^ 2 -
        2 * (inner ℂ (channelAction H t ω) (stdBasisVec K k)).re + 1 = _
    rw [re_inner_symm_complex]
  have hquad : ‖channelAction H t ω‖ ^ 2 + precoderNormSq t ω / P =
      ∑ l, ∑ j, (inner ℂ (t l ω) (matVec (gramBlock H P l j ω) (t j ω))).re := by
    let v : Fin L → EuclideanSpace ℂ (Fin N) := fun l ↦ t l ω
    have hact : channelAction H t ω = matVec (stackedChannel H ω) (flatten v) := by
      rw [matVec_stackedChannel, channelAction_def]
    have h1 : ‖channelAction H t ω‖ ^ 2 =
        (inner ℂ (flatten v)
          (matVec ((stackedChannel H ω)ᴴ * stackedChannel H ω) (flatten v))).re := by
      rw [matVec_mul, inner_matVec_right, Matrix.conjTranspose_conjTranspose,
        re_inner_self_eq_norm_sq, ← hact]
    have h2 : precoderNormSq t ω / P =
        (inner ℂ (flatten v)
          (matVec (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ))
            (flatten v))).re := by
      have hsm : matVec (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ))
          (flatten v) = ((P⁻¹ : ℝ) : ℂ) • flatten v := by
        ext p; simp [matVec_apply, Matrix.one_apply]
      rw [hsm, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, re_inner_self_eq_norm_sq, norm_sq_flatten, precoderNormSq_def, div_eq_inv_mul]
    rw [h1, h2, ← Complex.add_re, ← inner_add_right, ← matVec_add_left,
      ← fullGramMatrix_eq_stacked, inner_matVec_fullGramMatrix, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Complex.re_sum, v]
  rw [mseIntegrand_def, hW, matVec_one, hnorm_sub, quadraticTeamCost_def, hcross]
  linarith [hquad]

/-- Finite second Frobenius moment `𝔼[‖Q‖_F^2] < ∞` implies finite fading power
`𝔼[‖H‖_F^2] < ∞` on a probability space for `P > 0` (`ms.tex:181, 562`). -/
theorem hasFiniteFadingPower_of_hasFiniteGramSecondMoment [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {P : ℝ} (hP : 0 < P)
    (hQ : HasFiniteGramSecondMoment μ H P) :
    HasFiniteFadingPower μ H := by
  have hQ' := hQ
  rw [hasFiniteGramSecondMoment_def] at hQ'
  rw [hasFiniteFadingPower_def]
  refine ⟨hQ'.1, fun l k n ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (fun ω ↦ H l ω k n) μ :=
    ((hQ'.1 l).eval_matrix).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hent_int : Integrable (fun ω ↦ gramBlock H P l l ω n n) μ :=
    memLp_one_iff_integrable.mp ((memLp_gramBlock_entry hQ l l n n).mono_exponent one_le_two)
  refine hent_int.norm.mono' (hmeas.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
  have hdiag_re : (gramBlock H P l l ω n n).re = (∑ k', ‖H l ω k' n‖ ^ 2) + P⁻¹ := by
    simp only [gramBlock_diag, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.add_re,
      Complex.re_sum, Complex.ofReal_re]
    congr 1
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [RCLike.star_def, Complex.conj_mul']
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hsq_le : ‖H l ω k n‖ ^ 2 ≤ (gramBlock H P l l ω n n).re := by
    rw [hdiag_re]
    have hk' : ‖H l ω k n‖ ^ 2 ≤ ∑ k', ‖H l ω k' n‖ ^ 2 :=
      Finset.single_le_sum (f := fun k' ↦ ‖H l ω k' n‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    linarith [inv_pos.mpr hP]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hsq_le.trans (Complex.re_le_norm _)

end Remark1AndCost

/-! ### Gradient Stationarity vs Linear Feasibility and Positive Definiteness -/

section StationarityAndPosDef

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
variable {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]

private lemma memLp_gramBlock_mul_precoder_of_isTeamPrecoder {μ : Measure Ω}
    {S : ∀ l, Ω → α l} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {P : ℝ} (hQ : HasFiniteGramSecondMoment μ H P)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t) (l j : Fin L) :
    Integrable (fun ω ↦ matVec (gramBlock H P l j ω) (t j ω)) μ := by
  have hQ' := hQ
  rw [hasFiniteGramSecondMoment_def] at hQ'
  have hM := measurable_fullGramMatrix H hQ'.1 P
  have hMb : Measurable (fun ω ↦ gramBlock H P l j ω) := by
    rw [Matrix.measurable_iff]
    intro n₁ n₂
    have heq : (fun ω ↦ gramBlock H P l j ω n₁ n₂) =
        fun ω ↦ fullGramMatrix H P ω (l, n₁) (j, n₂) := by
      ext ω; simp
    rw [heq]; exact hM.eval_matrix
  have htj := isTeamPrecoder_iff.mp ht j
  rw [isLocalPrecoder_def] at htj
  have hmeas : AEStronglyMeasurable (fun ω ↦ matVec (gramBlock H P l j ω) (t j ω)) μ :=
    aestronglyMeasurable_matVec hMb.aestronglyMeasurable htj.2.aestronglyMeasurable
  have hF : MemLp (fun ω ↦ Real.sqrt (frobeniusNormSq (gramBlock H P l j ω))) 2 μ := by
    have hmeasF : AEStronglyMeasurable
        (fun ω ↦ Real.sqrt (frobeniusNormSq (gramBlock H P l j ω))) μ := by
      have hf : AEStronglyMeasurable (fun ω ↦ frobeniusNormSq (gramBlock H P l j ω)) μ := by
        simp only [frobeniusNormSq_def]
        exact (Finset.measurable_sum _ fun n₁ _ ↦ Finset.measurable_sum _ fun n₂ _ ↦
          (hMb.eval_matrix.norm).pow_const 2).aestronglyMeasurable
      exact Real.continuous_sqrt.comp_aestronglyMeasurable hf
    rw [memLp_two_iff_integrable_sq_norm hmeasF]
    have hsum : Integrable (fun ω ↦ frobeniusNormSq (gramBlock H P l j ω)) μ := by
      simp only [frobeniusNormSq_def]
      exact MeasureTheory.integrable_finsetSum Finset.univ fun n₁ _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun n₂ _ ↦
          (memLp_gramBlock_entry hQ l j n₁ n₂).norm.integrable_sq
    refine hsum.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (frobeniusNormSq_nonneg _)]
  refine (hF.integrable_mul htj.2.norm).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  have hsq : ‖matVec (gramBlock H P l j ω) (t j ω)‖ ^ 2 ≤
      (Real.sqrt (frobeniusNormSq (gramBlock H P l j ω)) * ‖t j ω‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (frobeniusNormSq_nonneg _)]
    exact norm_sq_matVec_le_frobenius _ _
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private lemma integrable_gramBlock_entry {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ}
    (hH : HasFiniteFadingPower μ H) (l j : Fin L) (n₁ n₂ : Fin N) :
    Integrable (fun ω ↦ gramBlock H P l j ω n₁ n₂) μ := by
  rw [hasFiniteFadingPower_def] at hH
  have hprod : Integrable (fun ω ↦ ((H l ω)ᴴ * H j ω) n₁ n₂) μ := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦
      (hH.2 l k n₁).star.integrable_mul (hH.2 j k n₂)
  by_cases hlj : l = j
  · subst hlj
    simp only [gramBlock_diag, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact hprod.add (integrable_const _)
  · simpa only [gramBlock_offDiag _ _ hlj] using hprod

private lemma isHermitian_ae_condExpMatrix_gramBlock_diag {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ∀ l, Ω → α l}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasFiniteFadingPower μ H) (P : ℝ)
    (l : Fin L) :
    ∀ᵐ ω ∂μ, (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω).IsHermitian := by
  have hint : ∀ i j : Fin N, Integrable (fun ω ↦ gramBlock H P l l ω i j) μ :=
    fun i j ↦ integrable_gramBlock_entry hH l l i j
  have hconj : ∀ i j : Fin N, ∀ᵐ ω ∂μ,
      star (MeasureTheory.condExp (infoSubfield (S l)) μ (fun ω' ↦ gramBlock H P l l ω' j i) ω) =
        MeasureTheory.condExp (infoSubfield (S l)) μ (fun ω' ↦ gramBlock H P l l ω' i j) ω := by
    intro i j
    have hcomm := Complex.conjCLE.toContinuousLinearMap.comp_condExp_comm
      (hint j i) (m := infoSubfield (S l))
    have hgramH : ∀ ω', star (gramBlock H P l l ω' j i) = gramBlock H P l l ω' i j := by
      intro ω'
      have hH_diag : (gramBlock H P l l ω').IsHermitian := by
        rw [gramBlock_diag]
        exact (Matrix.isHermitian_conjTranspose_mul_self _).add
          (Matrix.isHermitian_one.smul (Complex.conj_ofReal P⁻¹))
      exact hH_diag.apply i j
    filter_upwards [hcomm] with ω hω
    change (Complex.conjCLE.toContinuousLinearMap ∘
        MeasureTheory.condExp (infoSubfield (S l)) μ (fun ω' ↦ gramBlock H P l l ω' j i)) ω =
      MeasureTheory.condExp (infoSubfield (S l)) μ
        (Complex.conjCLE.toContinuousLinearMap ∘ fun ω' ↦ gramBlock H P l l ω' j i) ω at hω
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, starRingEnd_apply, hgramH] using hω
  have hconj_all : ∀ᵐ ω ∂μ, ∀ i j : Fin N,
      star (MeasureTheory.condExp (infoSubfield (S l)) μ (fun ω' ↦ gramBlock H P l l ω' j i) ω) =
        MeasureTheory.condExp (infoSubfield (S l)) μ (fun ω' ↦ gramBlock H P l l ω' i j) ω :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hconj i j
  filter_upwards [hconj_all] with ω hω
  ext i j
  simp only [Matrix.conjTranspose_apply, condExpMatrix_apply]
  exact hω i j

/-- Fréchet derivative of `condQuadraticFunctional` at `t_star l ω` whenever the conditional
expected local Gram block `𝔼[Q_{l, l} | S_l](ω)` is Hermitian (`ms.tex:154-160`). -/
theorem fderiv_condQuadraticFunctional (μ : Measure Ω) (S : ∀ l, Ω → α l)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (l : Fin L) (ω : Ω)
    (hHerm : (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω).IsHermitian) :
    HasFDerivAt (condQuadraticFunctional μ S H P k t_star l ω)
      ((2 : ℝ) • (Complex.reCLM.comp
        ((innerSL ℂ (stationarityResidual μ S H P k t_star l ω)).restrictScalars ℝ)))
      (t_star l ω) := by
  let Qll := condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω
  let b := (∑ j ∈ Finset.univ.erase l, MeasureTheory.condExp (infoSubfield (S l)) μ
    (fun ω' ↦ matVec (gramBlock H P l j ω') (t_star j ω')) ω) -
    MeasureTheory.condExp (infoSubfield (S l)) μ (localChannelVec H l k) ω
  let Qclm : EuclideanSpace ℂ (Fin N) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
    (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) Qll).restrictScalars ℝ
  have hQclm : ∀ v : EuclideanSpace ℂ (Fin N), Qclm v = matVec Qll v := fun v ↦ by
    ext i; simp [Qclm, matVec_def]
  have hQsymm : ∀ u v : EuclideanSpace ℂ (Fin N),
      inner ℂ (matVec Qll u) v = inner ℂ u (matVec Qll v) := fun u v ↦ by
    rw [inner_matVec_left, hHerm.eq]
  let f1 : EuclideanSpace ℂ (Fin N) → ℝ := fun v ↦ (inner ℂ v (matVec Qll v)).re
  let f2 : EuclideanSpace ℂ (Fin N) → ℝ := fun v ↦ 2 * (inner ℂ v b).re
  let L1 : EuclideanSpace ℂ (Fin N) →L[ℝ] ℝ :=
    (2 : ℝ) • (Complex.reCLM.comp ((innerSL ℂ (matVec Qll (t_star l ω))).restrictScalars ℝ))
  let L2 : EuclideanSpace ℂ (Fin N) →L[ℝ] ℝ :=
    (2 : ℝ) • (Complex.reCLM.comp ((innerSL ℂ b).restrictScalars ℝ))
  have h1 : HasFDerivAt f1 L1 (t_star l ω) := by
    have hin := ((hasFDerivAt_id (𝕜 := ℝ) (t_star l ω)).inner ℂ Qclm.hasFDerivAt)
    have hre := Complex.reCLM.hasFDerivAt.comp (t_star l ω) hin
    refine (hre.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_fderiv ?_
    · simp [f1, hQclm]
    · ext u
      simp only [L1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, hQclm, map_add,
        Complex.reCLM_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_restrictScalars',
        innerSL_apply_apply]
      change (inner ℂ (t_star l ω) (matVec Qll u)).re +
          (inner ℂ u (matVec Qll (t_star l ω))).re =
        2 * (inner ℂ (matVec Qll (t_star l ω)) u).re
      have hswap1 : (inner ℂ (t_star l ω) (matVec Qll u)).re =
          (inner ℂ u (matVec Qll (t_star l ω))).re := by
        rw [← hQsymm, re_inner_symm_complex]
      have hswap2 : (inner ℂ u (matVec Qll (t_star l ω))).re =
          (inner ℂ (matVec Qll (t_star l ω)) u).re := re_inner_symm_complex _ _
      linarith
  have h2 : HasFDerivAt f2 L2 (t_star l ω) := by
    refine L2.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
    simp [f2, L2, smul_eq_mul, re_inner_symm_complex]
  refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_fderiv ?_
  · simp [condQuadraticFunctional_def, f1, f2, Qll, b]
  · ext u
    simp only [L1, L2, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, innerSL_apply_apply,
      stationarityResidual_def, Qll, b]
    rw [← mul_add, ← Complex.add_re, ← inner_add_left, add_sub_assoc]

/-- Equivalence between gradient stationarity (`IsStationaryGradient`, Definition 1) and linear
feasibility (`IsStationaryLinear`, Eq. (9)) (`ms.tex:151-162`). -/
theorem isStationaryGradient_iff_isStationaryLinear {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (_hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasFiniteFadingPower μ H)
    {P : ℝ} (k : Fin K) (t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    IsStationaryGradient μ S H P k t_star ↔ IsStationaryLinear μ S H P k t_star := by
  rw [isStationaryGradient_def, isStationaryLinear_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun l ↦ ?_
  have hherm : ∀ᵐ ω ∂μ, (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω).IsHermitian :=
    isHermitian_ae_condExpMatrix_gramBlock_diag hH P l
  refine ⟨fun hgrad ↦ ?_, fun hlin ↦ ?_⟩
  · filter_upwards [hgrad, hherm] with ω ⟨_, h0⟩ hHω
    have hfd := fderiv_condQuadraticFunctional μ S H P k t_star l ω hHω
    rw [hfd.fderiv] at h0
    have hu := congrFun (congrArg DFunLike.coe h0) (stationarityResidual μ S H P k t_star l ω)
    simp only [zero_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, innerSL_apply_apply,
      re_inner_self_eq_norm_sq] at hu
    exact norm_eq_zero.mp (by nlinarith)
  · filter_upwards [hlin, hherm] with ω h0 hHω
    have hfd := fderiv_condQuadraticFunctional μ S H P k t_star l ω hHω
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hfd.fderiv]
    ext u
    simp [h0]

/-- Almost-sure positive definiteness of `𝔼[Q_{l, l} | S_l]` for `P > 0` (`ms.tex:587-589`). -/
theorem posDef_ae_condExpMatrix_gramBlock_diag {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasFiniteFadingPower μ H)
    {P : ℝ} (hP : 0 < P) (l : Fin L) :
    ∀ᵐ ω ∂μ, (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω).PosDef := by
  let vQ : (Fin N → ℚ × ℚ) → Fin N → ℂ := fun q i ↦ ((q i).1 : ℂ) + ((q i).2 : ℂ) * Complex.I
  have hS_le := infoSubfield_le (hS l)
  have hherm : ∀ᵐ ω ∂μ, (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω).IsHermitian :=
    isHermitian_ae_condExpMatrix_gramBlock_diag hH P l
  have hint_mat : ∀ i j : Fin N, Integrable (fun ω ↦ ((H l ω)ᴴ * H l ω) i j) μ := fun i j ↦ by
    have h := integrable_gramBlock_entry (P := P) hH l l i j
    by_cases hij : i = j
    · subst hij
      have h' : (fun ω ↦ gramBlock H P l l ω i i - ((P⁻¹ : ℝ) : ℂ)) =
          fun ω ↦ ((H l ω)ᴴ * H l ω) i i := by
        ext ω; simp [gramBlock_diag]
      rw [← h']
      exact h.sub (integrable_const _)
    · simpa only [gramBlock_diag, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        smul_eq_mul, mul_zero, add_zero] using h
  have hQll_split : ∀ i j : Fin N, ∀ᵐ ω ∂μ,
      condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω i j =
        condExpMatrix (infoSubfield (S l)) μ (fun ω' ↦ (H l ω')ᴴ * H l ω') ω i j +
          if i = j then ((P⁻¹ : ℝ) : ℂ) else 0 := fun i j ↦ by
    simp only [condExpMatrix_apply]
    have heq : (fun ω' ↦ gramBlock H P l l ω' i j) =
        (fun ω' ↦ ((H l ω')ᴴ * H l ω') i j) + fun _ ↦ if i = j then ((P⁻¹ : ℝ) : ℂ) else 0 := by
      ext ω'; by_cases hij : i = j <;> simp [gramBlock_diag, hij]
    rw [heq]
    filter_upwards [MeasureTheory.condExp_add (hint_mat i j) (integrable_const _)
      (infoSubfield (S l))] with ω hω
    simpa [MeasureTheory.condExp_const hS_le] using hω
  have hQ_nonneg : ∀ q : Fin N → ℚ × ℚ, ∀ᵐ ω ∂μ,
      0 ≤ (star (vQ q) ⬝ᵥ (condExpMatrix (infoSubfield (S l)) μ
        (fun ω' ↦ (H l ω')ᴴ * H l ω') ω *ᵥ vQ q)).re := fun q ↦ by
    have hterm : ∀ i j : Fin N, ∀ᵐ ω ∂μ,
        (star (vQ q i) * (condExpMatrix (infoSubfield (S l)) μ
          (fun ω' ↦ (H l ω')ᴴ * H l ω') ω i j * vQ q j)).re =
          MeasureTheory.condExp (infoSubfield (S l)) μ
            (fun ω' ↦ (star (vQ q i) * (((H l ω')ᴴ * H l ω') i j * vQ q j)).re) ω := by
      intro i j
      let T : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
        ((ContinuousLinearMap.mul ℝ ℂ (star (vQ q i))).comp
          ((ContinuousLinearMap.mul ℝ ℂ).flip (vQ q j)))
      have hT : ∀ z : ℂ, T z = (star (vQ q i) * (z * vQ q j)).re := fun z ↦ by
        simp [T, ContinuousLinearMap.mul_apply']; ring_nf
      filter_upwards [T.comp_condExp_comm (hint_mat i j) (m := infoSubfield (S l))] with ω hω
      change T (MeasureTheory.condExp (infoSubfield (S l)) μ
          (fun ω' ↦ ((H l ω')ᴴ * H l ω') i j) ω) =
        MeasureTheory.condExp (infoSubfield (S l)) μ
          (fun ω' ↦ T (((H l ω')ᴴ * H l ω') i j)) ω at hω
      simpa only [hT, condExpMatrix_apply] using hω
    have hint_ij : ∀ i j : Fin N,
        Integrable (fun ω' ↦ (star (vQ q i) * (((H l ω')ᴴ * H l ω') i j * vQ q j)).re) μ :=
      fun i j ↦ Complex.reCLM.integrable_comp
        (((hint_mat i j).mul_const (vQ q j)).const_mul (star (vQ q i)))
    have hsum_ce := MeasureTheory.condExp_finsetSum (μ := μ) (s := Finset.univ)
      (fun i _ ↦ MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j)
      (infoSubfield (S l))
    have hsum_in : ∀ i : Fin N, ∀ᵐ ω ∂μ,
        MeasureTheory.condExp (infoSubfield (S l)) μ
          (fun ω' ↦ ∑ j : Fin N, (star (vQ q i) * (((H l ω')ᴴ * H l ω') i j * vQ q j)).re) ω =
        ∑ j : Fin N, MeasureTheory.condExp (infoSubfield (S l)) μ
          (fun ω' ↦ (star (vQ q i) * (((H l ω')ᴴ * H l ω') i j * vQ q j)).re) ω := fun i ↦ by
      have hcongr : (fun ω' ↦ ∑ j : Fin N,
            (star (vQ q i) * (((H l ω')ᴴ * H l ω') i j * vQ q j)).re) =
          ∑ j : Fin N, fun ω' ↦ (star (vQ q i) * (((H l ω')ᴴ * H l ω') i j * vQ q j)).re := by
        ext ω'; simp [Finset.sum_apply]
      rw [hcongr]
      filter_upwards [MeasureTheory.condExp_finsetSum (μ := μ) (s := Finset.univ)
        (fun j _ ↦ hint_ij i j) (infoSubfield (S l))] with ω hω
      simpa only [Finset.sum_apply] using hω
    have hnonneg_pt : (0 : Ω → ℝ) ≤ᵐ[μ] fun ω' ↦
        ∑ i : Fin N, ∑ j : Fin N, (star (vQ q i) * (((H l ω')ᴴ * H l ω') i j * vQ q j)).re := by
      filter_upwards with ω'
      have hre := (Matrix.posSemidef_conjTranspose_mul_self (H l ω')).re_dotProduct_nonneg (vQ q)
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, mul_assoc] using hre
    have hce_nn := MeasureTheory.condExp_nonneg hnonneg_pt (m := infoSubfield (S l))
    have hterm_all := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hterm i j
    filter_upwards [hterm_all, hsum_ce, ae_all_iff.mpr hsum_in, hce_nn] with
        ω hωt hωs hωsi hωnn
    have hce_val : 0 ≤ MeasureTheory.condExp (infoSubfield (S l)) μ
        (∑ i : Fin N, fun ω' ↦ ∑ j : Fin N,
          (star (vQ q i) * (((H l ω')ᴴ * H l ω') i j * vQ q j)).re) ω := by
      have hcongr : (∑ i : Fin N, fun ω' ↦ ∑ j : Fin N,
            (star (vQ q i) * (((H l ω')ᴴ * H l ω') i j * vQ q j)).re) =
          fun ω' ↦ ∑ i : Fin N, ∑ j : Fin N,
            (star (vQ q i) * (((H l ω')ᴴ * H l ω') i j * vQ q j)).re := by
        ext ω'; simp [Finset.sum_apply]
      rw [hcongr]; exact hωnn
    have hωs' : MeasureTheory.condExp (infoSubfield (S l)) μ
        (∑ i : Fin N, fun ω' ↦ ∑ j : Fin N,
          (star (vQ q i) * (((H l ω')ᴴ * H l ω') i j * vQ q j)).re) ω =
        ∑ i : Fin N, MeasureTheory.condExp (infoSubfield (S l)) μ
          (fun ω' ↦ ∑ j : Fin N,
            (star (vQ q i) * (((H l ω')ᴴ * H l ω') i j * vQ q j)).re) ω := by
      simpa only [Finset.sum_apply] using hωs
    rw [hωs'] at hce_val
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
    have hswap : (∑ x : Fin N, ∑ x_1 : Fin N,
        (star (vQ q) x * (condExpMatrix (infoSubfield (S l)) μ
          (fun ω' ↦ (H l ω')ᴴ * H l ω') ω x x_1 * vQ q x_1)).re) =
        ∑ i : Fin N, MeasureTheory.condExp (infoSubfield (S l)) μ
          (fun ω' ↦ ∑ j : Fin N,
            (star (vQ q i) * (((H l ω')ᴴ * H l ω') i j * vQ q j)).re) ω := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hωsi i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa [mul_assoc] using hωt i j
    rw [hswap]; exact hce_val
  filter_upwards [hherm, ae_all_iff.mpr hQ_nonneg,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hQll_split i j] with ω hHω hqω hsω
  let M0 := condExpMatrix (infoSubfield (S l)) μ (fun ω' ↦ (H l ω')ᴴ * H l ω') ω
  have hdense : DenseRange vQ := by
    have hC : DenseRange (fun p : ℚ × ℚ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
      have hpair : DenseRange (fun p : ℚ × ℚ ↦ ((p.1 : ℝ), (p.2 : ℝ))) :=
        (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
      have hcont : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
      have hsurj : Function.Surjective (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
        fun z ↦ ⟨(z.re, z.im), by simp [Complex.re_add_im]⟩
      exact hsurj.denseRange.comp hpair hcont
    exact DenseRange.piMap fun _ ↦ hC
  have hM0_cont : Continuous (fun v : Fin N → ℂ ↦ (star v ⬝ᵥ (M0 *ᵥ v)).re) := by
    refine Complex.continuous_re.comp ?_
    simp only [dotProduct, Matrix.mulVec]
    have hs : ∀ (s : Finset (Fin N)) (f : Fin N → (Fin N → ℂ) → ℂ),
        (∀ i ∈ s, Continuous (f i)) → Continuous (fun v ↦ ∑ i ∈ s, f i v) := by
      intro s f hf; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have had : Continuous (fun v ↦ f a v + ∑ i ∈ s, f i v) :=
          (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        simpa only [Finset.sum_insert ha] using had
    refine hs Finset.univ _ fun i _ ↦ (Complex.continuous_conj.comp (continuous_apply i)).mul ?_
    exact hs Finset.univ _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hM0_nn : ∀ v : Fin N → ℂ, 0 ≤ (star v ⬝ᵥ (M0 *ᵥ v)).re := by
    have hcl : IsClosed {v : Fin N → ℂ | 0 ≤ (star v ⬝ᵥ (M0 *ᵥ v)).re} :=
      isClosed_le continuous_const hM0_cont
    have hsub : Set.range vQ ⊆ {v : Fin N → ℂ | 0 ≤ (star v ⬝ᵥ (M0 *ᵥ v)).re} := by
      rintro _ ⟨q, rfl⟩; exact hqω q
    have hsub2 := hcl.closure_subset_iff.mpr hsub
    rw [hdense.closure_range] at hsub2
    exact fun v ↦ hsub2 (Set.mem_univ v)
  have hM0_h : M0.IsHermitian := by
    ext i j
    have h1 := hHω.apply i j
    simp only [Matrix.conjTranspose_apply] at h1 ⊢
    change star (M0 j i) = M0 i j
    have hs1 := hsω j i
    have hs2 := hsω i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte] at hs1 hs2
      change star (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω i i) =
        condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω i i at h1
      rw [hs1] at h1
      change star (M0 i i + ((P⁻¹ : ℝ) : ℂ)) = M0 i i + ((P⁻¹ : ℝ) : ℂ) at h1
      rw [star_add] at h1
      have hc : star ((P⁻¹ : ℝ) : ℂ) = ((P⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal P⁻¹
      rw [hc] at h1
      exact add_right_cancel h1
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, add_zero] at hs1 hs2
      change star (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω j i) =
        condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω i j at h1
      simpa only [hs1, hs2] using h1
  have hM0_psd : M0.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM0_h fun v ↦ ?_
    have him : (star v ⬝ᵥ (M0 *ᵥ v)).im = 0 := by
      have hc : star (star v ⬝ᵥ (M0 *ᵥ v)) = star v ⬝ᵥ (M0 *ᵥ v) := by
        simpa using hM0_h.star_dotProduct_mulVec_comm v v
      exact Complex.conj_eq_iff_im.mp hc
    rw [Complex.nonneg_iff]
    exact ⟨hM0_nn v, him.symm⟩
  have hEq : condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω =
      M0 + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hsω i j]
    by_cases hij : i = j
    · subst hij; simp [M0]
    · simp [M0, hij]
  rw [hEq]
  have hp : (0 : ℂ) < ((P⁻¹ : ℝ) : ℂ) := Complex.real_lt_real.2 (inv_pos.mpr hP)
  exact Matrix.PosDef.posSemidef_add hM0_psd
    ((Matrix.PosDef.one : (1 : Matrix (Fin N) (Fin N) ℂ).PosDef).smul hp)

end StationarityAndPosDef

end Papers.arxiv_2104_15027
