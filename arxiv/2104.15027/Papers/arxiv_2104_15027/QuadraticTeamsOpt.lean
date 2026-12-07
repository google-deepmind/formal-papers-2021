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

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2104_15027.Defs
public import Papers.arxiv_2104_15027.LinearAlgebra
public import Papers.arxiv_2104_15027.QuadraticTeams

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Quadratic Team Existence, Uniqueness, and Orthogonality

Weighted Hilbert space representation `ℋ`, orthogonal projection onto `𝒯_ℋ`, existence and
uniqueness (`lem:quadratic_teams_original`), Pythagorean identity, and Hilbert-space orthogonality
characterization for `arXiv:2104.15027v2`.

## Main declarations

* `Papers.arxiv_2104_15027.weightedMap`, `Papers.arxiv_2104_15027.pointwiseMMSE`,
  `Papers.arxiv_2104_15027.teamWeightedSubmodule`
* `Papers.arxiv_2104_15027.exists_isTeamOptimal`,
  `Papers.arxiv_2104_15027.exists_isTeamOptimal_weighted`,
  `Papers.arxiv_2104_15027.ae_eq_of_isTeamOptimal`,
  `Papers.arxiv_2104_15027.mseObjective_sub_isTeamOptimal_eq`,
  `Papers.arxiv_2104_15027.orthogonality_of_isTeamOptimal`,
  `Papers.arxiv_2104_15027.isTeamOptimal_of_orthogonality`
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2104_15027

section OptBridgeHelpers

private lemma re_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma re_inner_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : (inner ℂ x y).re = (inner ℂ y x).re := by
  simpa using inner_re_symm (𝕜 := ℂ) x y

theorem re_L2_inner {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (φ ψ : Lp E 2 μ) :
    (inner ℂ φ ψ).re = ∫ ω, (inner ℂ (φ ω) (ψ ω)).re ∂μ := by
  rw [L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) φ ψ)]; rfl

theorem unitWeights_weightSqrtMatrix (K : ℕ) :
    weightSqrtMatrix (unitWeights K) = (1 : Matrix (Fin K) (Fin K) ℂ) := by
  ext i j; simp [weightSqrtMatrix_def, Matrix.diagonal_apply, Matrix.one_apply]

theorem tp_sm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L N : ℕ}
    {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] {S : ∀ l, Ω → α l}
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t) (l : Fin L) :
    StronglyMeasurable[infoSubfield (S l)] (t l) :=
  (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht l)).1

theorem tp_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L N : ℕ}
    {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] {S : ∀ l, Ω → α l}
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t) (l : Fin L) :
    MemLp (t l) 2 μ :=
  (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht l)).2

theorem fullGramMatrix_isHermitian {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (ω : Ω) :
    (fullGramMatrix H P ω).IsHermitian := by
  rw [fullGramMatrix_eq_conjTranspose_mul_add]
  exact (Matrix.isHermitian_conjTranspose_mul_self _).add
    (Matrix.isHermitian_one.smul (Complex.conj_ofReal P⁻¹))

private lemma re_inner_matVec_fullGramMatrix_ge {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (ω : Ω)
    (x : EuclideanSpace ℂ (Fin L × Fin N)) :
    P⁻¹ * ‖x‖ ^ 2 ≤ (inner ℂ x (matVec (fullGramMatrix H P ω) x)).re := by
  rw [fullGramMatrix_eq_conjTranspose_mul_add, matVec_add_left, inner_add_right, Complex.add_re]
  have h1 : (inner ℂ x (matVec ((fullChannelMatrix H ω)ᴴ * fullChannelMatrix H ω) x)).re =
      ‖matVec (fullChannelMatrix H ω) x‖ ^ 2 := by
    rw [matVec_mul, inner_matVec_right, Matrix.conjTranspose_conjTranspose, re_inner_self]
  have h2 : (inner ℂ x (matVec (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) x)).re =
      P⁻¹ * ‖x‖ ^ 2 := by
    rw [show matVec (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ)) x =
        ((P⁻¹ : ℝ) : ℂ) • x from by ext p; simp [matVec_apply, Matrix.one_apply],
      inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_inner_self]
  linarith [sq_nonneg ‖matVec (fullChannelMatrix H ω) x‖]

private lemma norm_sq_cfc_sqrt_matVec_prod {a b : ℕ}
    {Q : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hQ : Q.PosSemidef)
    (x : EuclideanSpace ℂ (Fin a × Fin b)) :
    ‖matVec (CFC.sqrt Q) x‖ ^ 2 = (inner ℂ x (matVec Q x)).re := by
  have hsh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  calc ‖matVec (CFC.sqrt Q) x‖ ^ 2
      = (inner ℂ (matVec (CFC.sqrt Q) x) (matVec (CFC.sqrt Q) x)).re := (re_inner_self _).symm
    _ = (inner ℂ x (matVec ((CFC.sqrt Q)ᴴ * CFC.sqrt Q) x)).re := by
        rw [matVec_mul, inner_matVec_left]
    _ = (inner ℂ x (matVec Q x)).re := by rw [hsh.eq, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]

theorem norm_sq_inv_cfc_sqrt_matVec_prod {a b : ℕ}
    {Q : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hQ : Q.PosDef)
    (x : EuclideanSpace ℂ (Fin a × Fin b)) :
    ‖matVec (CFC.sqrt Q)⁻¹ x‖ ^ 2 = (inner ℂ x (matVec Q⁻¹ x)).re := by
  have hsh0 := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  have hsh : (CFC.sqrt Q)⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hsh0.eq]
  calc ‖matVec (CFC.sqrt Q)⁻¹ x‖ ^ 2
      = (inner ℂ (matVec (CFC.sqrt Q)⁻¹ x) (matVec (CFC.sqrt Q)⁻¹ x)).re := (re_inner_self _).symm
    _ = (inner ℂ x (matVec ((CFC.sqrt Q)⁻¹ᴴ * (CFC.sqrt Q)⁻¹) x)).re := by
        rw [matVec_mul, inner_matVec_left]
    _ = (inner ℂ x (matVec Q⁻¹ x)).re := by
        rw [hsh.eq, ← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]

private lemma cfc_sqrt_mul_inv {a b : ℕ}
    {Q : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hQ : Q.PosDef) :
    CFC.sqrt Q * Q⁻¹ = (CFC.sqrt Q)⁻¹ := by
  have hu := hQ.isStrictlyPositive.isUnit_cfcSqrt Q
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu; let _ := hu.invertible
  calc CFC.sqrt Q * Q⁻¹ = CFC.sqrt Q * (CFC.sqrt Q * CFC.sqrt Q)⁻¹ := by
        rw [CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
    _ = (CFC.sqrt Q * (CFC.sqrt Q)⁻¹) * (CFC.sqrt Q)⁻¹ := by
        rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc]
    _ = (CFC.sqrt Q)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

private lemma inv_cfc_sqrt_mul_cfc_sqrt_prod {a b : ℕ}
    {Q : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hQ : Q.PosDef) :
    (CFC.sqrt Q)⁻¹ * CFC.sqrt Q = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hQ.isStrictlyPositive.isUnit_cfcSqrt Q))

private lemma norm_unflattenPrecoder_le {L N : ℕ} (x : EuclideanSpace ℂ (Fin L × Fin N))
    (l : Fin L) : ‖unflattenPrecoder x l‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  conv_rhs => rw [← flattenPrecoder_unflattenPrecoder x, norm_flattenPrecoder_sq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖unflattenPrecoder x j‖) (Finset.mem_univ l)

theorem norm_sq_matVec_le_frobenius {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ)
    (v : EuclideanSpace ℂ (Fin b)) : ‖matVec A v‖ ^ 2 ≤ frobeniusNormSq A * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, frobeniusNormSq_def, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [matVec_apply]
  have h1 : ‖∑ j : Fin b, A i j * v j‖ ≤ ∑ j : Fin b, ‖A i j‖ * ‖v j‖ := by
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun j ↦ A i j * v j)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖v j‖))

theorem continuous_matVec_gen {ι₁ ι₂ : Type*} [Fintype ι₂] :
    Continuous (fun p : Matrix ι₁ ι₂ ℂ × EuclideanSpace ℂ ι₂ ↦ matVec p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : ι₁ ↦ ℂ)).comp (continuous_pi fun i ↦ ?_)
  rw [show (fun p : Matrix ι₁ ι₂ ℂ × EuclideanSpace ℂ ι₂ ↦ (matVec p.1 p.2).ofLp i) =
      fun p ↦ ∑ j : ι₂, p.1 i j * p.2 j from by ext p; simp [matVec_apply]]
  have hj : ∀ j : ι₂,
      Continuous (fun p : Matrix ι₁ ι₂ ℂ × EuclideanSpace ℂ ι₂ ↦ p.1 i j * p.2 j) := fun j ↦
    (((continuous_apply j).comp (@continuous_apply ι₁ (fun _ ↦ ι₂ → ℂ) _ i)).comp
      continuous_fst).mul ((PiLp.continuous_apply 2 (fun _ : ι₂ ↦ ℂ) j).comp continuous_snd)
  classical
  have hsum : ∀ s : Finset ι₂,
      Continuous (fun p : Matrix ι₁ ι₂ ℂ × EuclideanSpace ℂ ι₂ ↦ ∑ j ∈ s, p.1 i j * p.2 j) :=
    fun s ↦ Finset.induction_on s continuous_const fun a s ha hs ↦ by
      rw [show (fun p : Matrix ι₁ ι₂ ℂ × EuclideanSpace ℂ ι₂ ↦
          ∑ j ∈ insert a s, p.1 i j * p.2 j) =
          (fun p ↦ p.1 i a * p.2 a) + (fun p ↦ ∑ j ∈ s, p.1 i j * p.2 j) from by
        ext p; exact Finset.sum_insert ha]
      exact (hj a).add hs
  exact hsum Finset.univ

private lemma stronglyMeasurable_flattenPrecoder {Ω : Type*} {m : MeasurableSpace Ω} {L N : ℕ}
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : ∀ l, StronglyMeasurable[m] (t l)) :
    StronglyMeasurable[m] (fun ω ↦ flattenPrecoder (fun l ↦ t l ω)) := by
  rw [show (fun ω ↦ flattenPrecoder (fun l ↦ t l ω)) =
      WithLp.toLp 2 ∘ fun ω (p : Fin L × Fin N) ↦ t p.1 ω p.2 from by ext ω p; simp]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin L × Fin N ↦ ℂ)).comp_stronglyMeasurable
    (Measurable.stronglyMeasurable (mα := m) (measurable_pi_iff.mpr fun p ↦
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℂ) p.2).measurable.comp (ht p.1).measurable))

theorem measurable_fullGramMatrix {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (hH : ∀ l, Measurable (H l)) (P : ℝ) :
    Measurable (fullGramMatrix H P) := by
  refine Matrix.measurable_iff.mpr fun p q ↦ ?_
  simp only [fullGramMatrix_apply, gramBlock_def]
  have hprod : ∀ l j, Measurable (fun ω ↦ ((H l ω)ᴴ * H j ω) p.2 q.2) := fun l j ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      (Complex.continuous_conj.measurable.comp
        ((hH l).eval_matrix (i := k) (j := p.2))).mul (hH j).eval_matrix
  split_ifs <;> [exact (hprod p.1 p.1).add measurable_const; exact hprod p.1 q.1]

theorem measurable_cfc_sqrt_fullGramMatrix {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) : Measurable (fun ω ↦ CFC.sqrt (fullGramMatrix H P ω)) := by
  rw [show (fun ω ↦ CFC.sqrt (fullGramMatrix H P ω)) =
      fun ω ↦ cfc Real.sqrt (fullGramMatrix H P ω) from by
    ext ω
    rw [CFC.sqrt_eq_real_sqrt _ (posDef_fullGramMatrix H hP ω).posSemidef.nonneg, cfcₙ_eq_cfc]]
  exact (TauCeti.measurable_matrix_cfc Real.continuous_sqrt).comp (measurable_fullGramMatrix H hH P)

theorem lp_norm_sq_eq_integral_norm_sq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (φ : Lp E 2 μ) :
    ‖φ‖ ^ 2 = ∫ ω, ‖φ ω‖ ^ 2 ∂μ := by
  rw [← re_inner_self φ, re_L2_inner]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ re_inner_self (φ ω))

theorem norm_sq_toLp_sub {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ ω, ‖f ω - g ω‖ ^ 2 ∂μ := by
  rw [lp_norm_sq_eq_integral_norm_sq]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with
    ω hs h1 h2; rw [hs, Pi.sub_apply, h1, h2]

theorem memLp_flattenPrecoder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L N : ℕ}
    {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] {S : ∀ l, Ω → α l}
    (hS : ∀ l, Measurable (S l)) {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : IsTeamPrecoder μ S t) :
    MemLp (fun ω ↦ flattenPrecoder (fun l ↦ t l ω)) 2 μ := by
  have hsm := stronglyMeasurable_flattenPrecoder fun l ↦ (tp_sm ht l).mono (infoSubfield_le (hS l))
  rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable]
  exact (MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦
    (tp_mem ht l).norm.integrable_sq).congr
    (Eventually.of_forall fun ω ↦ (norm_flattenPrecoder_sq (fun l ↦ t l ω)).symm)

theorem memLp_localChannelVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L N K : ℕ}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasFiniteFadingPower μ H)
    (l : Fin L) (k : Fin K) : MemLp (localChannelVec H l k) 2 μ := by
  rw [hasFiniteFadingPower_def] at hH
  have hmeas : AEStronglyMeasurable (localChannelVec H l k) μ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℂ)).comp_aestronglyMeasurable ?_
    rw [show (fun ω (n : Fin N) ↦ localChannelVec H l k ω n) = fun ω n ↦ star (H l ω k n) from by
      ext ω n; simp]
    exact (measurable_pi_iff.mpr fun n ↦
      Complex.continuous_conj.measurable.comp ((hH.1 l).eval_matrix)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  exact (MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦
    (hH.2 l k n).norm.integrable_sq).congr (Eventually.of_forall fun ω ↦ by
      simp [EuclideanSpace.norm_sq_eq, localChannelVec_apply])

private lemma integrable_frobeniusNormSq_fullGramMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L N K : ℕ} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ}
    (hQ : HasFiniteGramSecondMoment μ H P) :
    Integrable (fun ω ↦ frobeniusNormSq (fullGramMatrix H P ω)) μ := by
  rw [hasFiniteGramSecondMoment_def] at hQ
  have hM := measurable_fullGramMatrix H hQ.1 P
  have hmeas : AEStronglyMeasurable (fun ω ↦ frobeniusNormSq (fullGramMatrix H P ω)) μ := by
    simp only [frobeniusNormSq_def]
    exact (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
      (hM.eval_matrix.norm).pow_const 2).aestronglyMeasurable
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas
    (Eventually.of_forall fun ω ↦ frobeniusNormSq_nonneg _)).mp hQ.2.ne

private lemma frobeniusNormSq_gramBlock_le {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (l j : Fin L) (ω : Ω) :
    frobeniusNormSq (gramBlock H P l j ω) ≤ frobeniusNormSq (fullGramMatrix H P ω) := by
  simp only [frobeniusNormSq_def, Fintype.sum_prod_type]
  have heq : (∑ n₁ : Fin N, ∑ n₂ : Fin N, ‖gramBlock H P l j ω n₁ n₂‖ ^ 2) =
      ∑ n₁ : Fin N, ∑ n₂ : Fin N, ‖fullGramMatrix H P ω (l, n₁) (j, n₂)‖ ^ 2 := by
    simp
  rw [heq]
  refine (Finset.sum_le_sum fun n₁ _ ↦ Finset.single_le_sum (f := fun j' ↦
    ∑ n₂ : Fin N, ‖fullGramMatrix H P ω (l, n₁) (j', n₂)‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun l' ↦ ∑ n₁ : Fin N, ∑ j' : Fin L, ∑ n₂ : Fin N,
    ‖fullGramMatrix H P ω (l', n₁) (j', n₂)‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)

theorem memLp_gramBlock_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L N K : ℕ} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ}
    (hQ : HasFiniteGramSecondMoment μ H P) (l j : Fin L) (n₁ n₂ : Fin N) :
    MemLp (fun ω ↦ gramBlock H P l j ω n₁ n₂) 2 μ := by
  have hM := measurable_fullGramMatrix H (hasFiniteGramSecondMoment_def μ H P ▸ hQ).1 P
  have hmeas : AEStronglyMeasurable (fun ω ↦ gramBlock H P l j ω n₁ n₂) μ :=
    (hM.eval_matrix (i := (l, n₁)) (j := (j, n₂))).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ by simp)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (integrable_frobeniusNormSq_fullGramMatrix hQ).mono' (hmeas.norm.pow 2)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine le_trans ?_ (frobeniusNormSq_gramBlock_le H P l j ω)
  rw [frobeniusNormSq_def]
  exact (Finset.single_le_sum (f := fun n₂' ↦ ‖gramBlock H P l j ω n₁ n₂'‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ n₂)).trans
    (Finset.single_le_sum (f := fun n₁' ↦ ∑ n₂', ‖gramBlock H P l j ω n₁' n₂'‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ n₁))

theorem integrable_gramBlock_mul_precoder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L N K : ℕ} {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ} (hQ : HasFiniteGramSecondMoment μ H P)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t) (l j : Fin L) :
    Integrable (fun ω ↦ matVec (gramBlock H P l j ω) (t j ω)) μ := by
  have hM := measurable_fullGramMatrix H (hasFiniteGramSecondMoment_def μ H P ▸ hQ).1 P
  have hMb : Measurable (gramBlock H P l j) := Matrix.measurable_iff.mpr fun n₁ n₂ ↦ by
    simpa only [fullGramMatrix_apply] using hM.eval_matrix (i := (l, n₁)) (j := (j, n₂))
  have hmeas : AEStronglyMeasurable (fun ω ↦ matVec (gramBlock H P l j ω) (t j ω)) μ :=
    continuous_matVec_gen.comp_aestronglyMeasurable
      (hMb.aestronglyMeasurable.prodMk
        ((tp_sm ht j).mono (infoSubfield_le (hS j))).aestronglyMeasurable)
  have hF : MemLp (fun ω ↦ Real.sqrt (frobeniusNormSq (fullGramMatrix H P ω))) 2 μ := by
    have hm : AEStronglyMeasurable (fun ω ↦ Real.sqrt (frobeniusNormSq (fullGramMatrix H P ω)))
        μ := Real.continuous_sqrt.comp_aestronglyMeasurable (by
      simp only [frobeniusNormSq_def]
      exact (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
        (hM.eval_matrix.norm).pow_const 2).aestronglyMeasurable)
    rw [memLp_two_iff_integrable_sq_norm hm]
    exact (integrable_frobeniusNormSq_fullGramMatrix hQ).congr (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (frobeniusNormSq_nonneg _)])
  refine (hF.integrable_mul (tp_mem ht j).norm).mono' hmeas (Eventually.of_forall fun ω ↦
    le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  dsimp only [Pi.mul_apply]
  rw [mul_pow, Real.sq_sqrt (frobeniusNormSq_nonneg _)]
  exact (norm_sq_matVec_le_frobenius _ _).trans
    (mul_le_mul_of_nonneg_right (frobeniusNormSq_gramBlock_le H P l j ω) (sq_nonneg _))

theorem integrable_inner_memLp {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun ω ↦ inner ℂ (f ω) (g ω)) μ :=
  (hf.norm.integrable_mul hg.norm).mono' ((continuous_inner (𝕜 := ℂ)).comp_aestronglyMeasurable
    (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
    (Eventually.of_forall fun ω ↦ norm_inner_le_norm (f ω) (g ω))

theorem isTeamPrecoder_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L N : ℕ}
    {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] {S : ∀ l, Ω → α l}
    {t₁ t₂ : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht₁ : IsTeamPrecoder μ S t₁) (ht₂ : IsTeamPrecoder μ S t₂) :
    IsTeamPrecoder μ S (t₁ - t₂) :=
  isTeamPrecoder_iff.mpr fun l ↦
    isLocalPrecoder_iff.mpr ⟨(tp_sm ht₁ l).sub (tp_sm ht₂ l), (tp_mem ht₁ l).sub (tp_mem ht₂ l)⟩

end OptBridgeHelpers

/-! ### Weighted Hilbert Space, Pointwise MMSE, and Lemma 4 -/

section WeightedPointwise

variable {Ω : Type*} {L N K : ℕ}

/-- Weighted Hilbert-space embedding `t ↦ Q^{1/2} t` mapping distributed precoders into
`L²(Ω, μ; ℂ^{LN})` (`ms.tex:531-532`). -/
noncomputable def weightedMap (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    EuclideanSpace ℂ (Fin L × Fin N) :=
  matVec (CFC.sqrt (fullGramMatrix H P ω)) (flattenPrecoder (fun l ↦ t l ω))

theorem weightedMap_def (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    weightedMap H P t ω =
      matVec (CFC.sqrt (fullGramMatrix H P ω)) (flattenPrecoder (fun l ↦ t l ω)) := by rfl

@[simp]
theorem weightedMap_zero (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (ω : Ω) :
    weightedMap H P 0 ω = 0 := by
  rw [weightedMap_def, show (fun l ↦ (0 : Fin L → Ω → EuclideanSpace ℂ (Fin N)) l ω) = 0 from rfl,
    flattenPrecoder_zero, matVec_zero_right]

theorem weightedMap_add (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ)
    (t₁ t₂ : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    weightedMap H P (t₁ + t₂) ω = weightedMap H P t₁ ω + weightedMap H P t₂ ω := by
  rw [weightedMap_def, show (fun l ↦ (t₁ + t₂) l ω) = (fun l ↦ t₁ l ω) + fun l ↦ t₂ l ω from rfl,
    flattenPrecoder_add, matVec_add]; rfl

theorem weightedMap_sub (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ)
    (t₁ t₂ : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    weightedMap H P (t₁ - t₂) ω = weightedMap H P t₁ ω - weightedMap H P t₂ ω := by
  rw [weightedMap_def, show (fun l ↦ (t₁ - t₂) l ω) = (fun l ↦ t₁ l ω) - fun l ↦ t₂ l ω from rfl,
    flattenPrecoder_sub, matVec_sub]; rfl

theorem weightedMap_smul (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (c : ℂ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    weightedMap H P (c • t) ω = c • weightedMap H P t ω := by
  rw [weightedMap_def, show (fun l ↦ (c • t) l ω) = c • fun l ↦ t l ω from rfl,
    flattenPrecoder_smul, matVec_smul]; rfl

/-- Unconstrained pointwise MMSE minimizer `t₀(ω) := Q(ω)⁻¹ g_k(ω)` (`ms.tex:532`). -/
noncomputable def pointwiseMMSE (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ)
    (k : Fin K) (ω : Ω) : Fin L → EuclideanSpace ℂ (Fin N) :=
  unflattenPrecoder
    (matVec (fullGramMatrix H P ω)⁻¹ (matVec (fullChannelMatrix H ω)ᴴ (stdBasisVec K k)))

theorem pointwiseMMSE_def (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ)
    (k : Fin K) (ω : Ω) :
    pointwiseMMSE H P k ω = unflattenPrecoder
      (matVec (fullGramMatrix H P ω)⁻¹ (matVec (fullChannelMatrix H ω)ᴴ (stdBasisVec K k))) := by
  rfl

@[simp]
theorem flattenPrecoder_pointwiseMMSE (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ)
    (k : Fin K) (ω : Ω) :
    flattenPrecoder (pointwiseMMSE H P k ω) =
      matVec (fullGramMatrix H P ω)⁻¹ (matVec (fullChannelMatrix H ω)ᴴ (stdBasisVec K k)) := by
  simp [pointwiseMMSE_def]

theorem weightedMap_pointwiseMMSE_eq (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {P : ℝ}
    (hP : 0 < P) (k : Fin K) (ω : Ω) :
    weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω =
      matVec (CFC.sqrt (fullGramMatrix H P ω))⁻¹
        (matVec (fullChannelMatrix H ω)ᴴ (stdBasisVec K k)) := by
  rw [weightedMap_def, show (fun l ↦ pointwiseMMSE H P k ω l) = pointwiseMMSE H P k ω from rfl,
    flattenPrecoder_pointwiseMMSE, ← matVec_mul, cfc_sqrt_mul_inv (posDef_fullGramMatrix H hP ω)]

theorem norm_sq_weightedMap_eq (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {P : ℝ}
    (hP : 0 < P) (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    ‖weightedMap H P t ω‖ ^ 2 = ‖channelAction H t ω‖ ^ 2 + precoderNormSq t ω / P := by
  let v := fun l ↦ t l ω
  rw [weightedMap_def, norm_sq_cfc_sqrt_matVec_prod (posDef_fullGramMatrix H hP ω).posSemidef,
    fullGramMatrix_eq_conjTranspose_mul_add, matVec_add_left, inner_add_right, Complex.add_re]
  rw [show (inner ℂ (flattenPrecoder v)
      (matVec ((fullChannelMatrix H ω)ᴴ * fullChannelMatrix H ω) (flattenPrecoder v))).re =
      ‖channelAction H t ω‖ ^ 2 from by
    rw [matVec_mul, inner_matVec_right, Matrix.conjTranspose_conjTranspose,
      matVec_fullChannelMatrix_flattenPrecoder, channelAction_def, re_inner_self],
    show (inner ℂ (flattenPrecoder v)
      (matVec (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ))
        (flattenPrecoder v))).re = precoderNormSq t ω / P from by
    rw [show matVec (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ))
          (flattenPrecoder v) = ((P⁻¹ : ℝ) : ℂ) • flattenPrecoder v from by
        ext p; simp [matVec_apply, Matrix.one_apply],
      inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_inner_self, norm_flattenPrecoder_sq, precoderNormSq_def, div_eq_inv_mul]]

theorem norm_sq_weightedMap_pointwiseMMSE_le_one (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {P : ℝ} (hP : 0 < P) (k : Fin K) (ω : Ω) :
    ‖weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 ≤ 1 := by
  rw [weightedMap_pointwiseMMSE_eq H hP k ω,
    norm_sq_inv_cfc_sqrt_matVec_prod (posDef_fullGramMatrix H hP ω)]
  let e : (Fin L × Fin N) ≃ Fin (L * N) := finProdFinEquiv
  let A : Matrix (Fin K) (Fin (L * N)) ℂ := (fullChannelMatrix H ω).submatrix id e.symm
  let Q' : Matrix (Fin (L * N)) (Fin (L * N)) ℂ :=
    Aᴴ * A + 0 + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (L * N)) (Fin (L * N)) ℂ)
  have hinv : (fullGramMatrix H P ω)⁻¹.submatrix e.symm e.symm = Q'⁻¹ := by
    rw [← show (fullGramMatrix H P ω).submatrix e.symm e.symm = Q' from by
      ext i j; simp [Q', A, fullGramMatrix_eq_conjTranspose_mul_add, Matrix.mul_apply,
        Matrix.submatrix_apply, Matrix.one_apply, e.symm.injective.eq_iff],
      Matrix.inv_submatrix_equiv]
  let g := matVec (fullChannelMatrix H ω)ᴴ (stdBasisVec K k)
  let g' : EuclideanSpace ℂ (Fin (L * N)) := matVec Aᴴ (stdBasisVec K k)
  have hinner : (inner ℂ g (matVec (fullGramMatrix H P ω)⁻¹ g)).re =
      (inner ℂ g' (matVec Q'⁻¹ g')).re := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, matVec_apply, ← hinv, Matrix.submatrix_apply,
      show ∀ i, g' i = g (e.symm i) from fun i ↦ by simp [g', g, A, matVec_apply]]
    rw [← Equiv.sum_comp e.symm]
    refine congrArg Complex.re (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← Equiv.sum_comp e.symm]
  have hM_c : inner ℂ g' (matVec Q'⁻¹ g') = (A * Q'⁻¹ * Aᴴ) k k := by
    rw [show g' = matVec Aᴴ (stdBasisVec K k) from rfl, ← inner_matVec_right]
    simp only [← matVec_mul]
    rw [show matVec (A * (Q'⁻¹ * Aᴴ)) (stdBasisVec K k) =
        WithLp.toLp 2 (fun i ↦ (A * Q'⁻¹ * Aᴴ) i k) from by
      ext i
      simp only [matVec_apply, stdBasisVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm]
    simp [PiLp.inner_apply, RCLike.inner_apply, stdBasisVec_apply]
  have hdiag := (Complex.nonneg_iff.mp
    ((posDef_one_sub_mmseProj A Matrix.PosSemidef.zero (inv_pos.mpr hP)).posSemidef.diag_nonneg
      (i := k))).1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hdiag
  rw [hinner, congrArg Complex.re hM_c]; linarith

theorem norm_sq_weightedMap_pointwiseMMSE_le (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {P : ℝ} (hP : 0 < P) (k : Fin K) (ω : Ω) :
    ‖weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 ≤ (N * L : ℝ) := by
  by_cases hLN : L = 0 ∨ N = 0
  · have : IsEmpty (Fin L × Fin N) := by
      rcases hLN with rfl | rfl <;> exact ⟨fun p ↦ Fin.elim0 (by first | exact p.1 | exact p.2)⟩
    have hz : weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero, zero_pow two_ne_zero]; positivity
  · push Not at hLN
    exact (norm_sq_weightedMap_pointwiseMMSE_le_one H hP k ω).trans
      (by exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.pos_of_ne_zero hLN.2)
        (Nat.pos_of_ne_zero hLN.1)))

theorem mseIntegrand_unitWeights_eq_norm_sq_weightedMap_sub
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {P : ℝ} (hP : 0 < P) (k : Fin K)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    mseIntegrand (unitWeights K) H P k t ω =
      ‖weightedMap H P t ω - weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 -
        ‖weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 + 1 := by
  let Q := fullGramMatrix H P ω; let u := flattenPrecoder (fun l ↦ t l ω)
  let u₀ := flattenPrecoder (fun l ↦ pointwiseMMSE H P k ω l)
  let g := matVec (fullChannelMatrix H ω)ᴴ (stdBasisVec K k)
  have hQ_pd := posDef_fullGramMatrix H hP ω
  have hQu₀ : matVec Q u₀ = g := by
    rw [show u₀ = matVec Q⁻¹ g from flattenPrecoder_pointwiseMMSE H P k ω, ← matVec_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_pd.isUnit), matVec_one]
  have hdiff : ‖weightedMap H P t ω -
      weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 =
      (inner ℂ u (matVec Q u)).re - 2 * (inner ℂ (stdBasisVec K k) (channelAction H t ω)).re +
        ‖weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 := by
    rw [show weightedMap H P t ω - weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω =
        matVec (CFC.sqrt Q) (u - u₀) from by rw [weightedMap_def, weightedMap_def, ← matVec_sub],
      norm_sq_cfc_sqrt_matVec_prod hQ_pd.posSemidef, matVec_sub, inner_sub_left,
      inner_sub_right, inner_sub_right, Complex.sub_re, Complex.sub_re, Complex.sub_re,
      show (inner ℂ u₀ (matVec Q u₀)).re =
          ‖weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 from by
        rw [weightedMap_def, norm_sq_cfc_sqrt_matVec_prod hQ_pd.posSemidef],
      show (inner ℂ u₀ (matVec Q u)).re = (inner ℂ u (matVec Q u₀)).re from by
        rw [inner_matVec_right, (fullGramMatrix_isHermitian H P ω).eq, re_inner_symm],
      show (inner ℂ u (matVec Q u₀)).re = (inner ℂ (stdBasisVec K k) (channelAction H t ω)).re from
        by rw [hQu₀, ← inner_matVec_left, matVec_fullChannelMatrix_flattenPrecoder,
          channelAction_def, re_inner_symm]]
    ring
  have hmse : mseIntegrand (unitWeights K) H P k t ω = ‖channelAction H t ω‖ ^ 2 -
      2 * (inner ℂ (stdBasisVec K k) (channelAction H t ω)).re + 1 + precoderNormSq t ω / P := by
    rw [mseIntegrand_def, unitWeights_weightSqrtMatrix, matVec_one, norm_sub_sq (𝕜 := ℂ),
      norm_stdBasisVec, one_pow]
    change ‖channelAction H t ω‖ ^ 2 -
        2 * (inner ℂ (channelAction H t ω) (stdBasisVec K k)).re + 1 + precoderNormSq t ω / P = _
    rw [re_inner_symm]
  have hquad : ‖channelAction H t ω‖ ^ 2 + precoderNormSq t ω / P =
      (inner ℂ u (matVec Q u)).re := by
    rw [← norm_sq_weightedMap_eq H hP t ω, weightedMap_def,
      norm_sq_cfc_sqrt_matVec_prod hQ_pd.posSemidef]
  linarith [hdiff, hmse, hquad]

end WeightedPointwise

section WeightedHilbertAndLemma5

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
variable {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]

private lemma stronglyMeasurable_weightedMap {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l)) {P : ℝ} (hP : 0 < P)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : ∀ l, StronglyMeasurable[infoSubfield (S l)] (t l)) :
    StronglyMeasurable (weightedMap H P t) :=
  continuous_matVec_gen.comp_stronglyMeasurable
    ((measurable_cfc_sqrt_fullGramMatrix H hH hP).stronglyMeasurable.prodMk
      (stronglyMeasurable_flattenPrecoder fun l ↦ (ht l).mono (infoSubfield_le (hS l))))

theorem memLp_weighted_pointwiseMMSE (μ : Measure Ω) [IsFiniteMeasure μ]
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) :
    MemLp (weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l)) 2 μ := by
  rw [show weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) =
      fun ω ↦ matVec (CFC.sqrt (fullGramMatrix H P ω))⁻¹
        (matVec (fullChannelMatrix H ω)ᴴ (stdBasisVec K k)) from
      funext (weightedMap_pointwiseMMSE_eq H hP k)]
  have hH_adj : Measurable (fun ω ↦ (fullChannelMatrix H ω)ᴴ) :=
    Matrix.measurable_iff.mpr fun p j ↦ by
      simp only [Matrix.conjTranspose_apply, fullChannelMatrix_apply]
      exact Complex.continuous_conj.measurable.comp ((hH p.1).eval_matrix)
  refine MemLp.of_bound ((continuous_matVec_gen.measurable.comp
    ((TauCeti.measurable_matrix_inv.comp
      (measurable_cfc_sqrt_fullGramMatrix H hH hP)).prodMk
      (continuous_matVec_gen.measurable.comp
        (hH_adj.prodMk measurable_const)))).aestronglyMeasurable) 1
    (Eventually.of_forall fun ω ↦ le_of_sq_le_sq ?_ zero_le_one)
  rw [← weightedMap_pointwiseMMSE_eq H hP k ω, one_pow]
  exact norm_sq_weightedMap_pointwiseMMSE_le_one H hP k ω

theorem integral_norm_sq_weightedMap_pointwiseMMSE_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) :
    ∫ ω, ‖weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 ∂μ ≤ (N * L : ℝ) := by
  simpa using integral_mono (memLp_weighted_pointwiseMMSE μ hH hP k).norm.integrable_sq
    (integrable_const _) (norm_sq_weightedMap_pointwiseMMSE_le H hP k)

theorem hasFiniteMSE_iff_memLp_weightedMap {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : IsTeamPrecoder μ S t) :
    HasFiniteMSE μ (unitWeights K) H P k t ↔ MemLp (weightedMap H P t) 2 μ := by
  have hmeas := stronglyMeasurable_weightedMap hS hH hP (tp_sm ht)
  have h0_mem := memLp_weighted_pointwiseMMSE μ hH hP k
  have hmse_nn : ∀ ω, 0 ≤ mseIntegrand (unitWeights K) H P k t ω := fun ω ↦ by
    rw [mseIntegrand_def]
    exact add_nonneg (sq_nonneg _) (div_nonneg (precoderNormSq_nonneg t ω) hP.le)
  have heq : mseIntegrand (unitWeights K) H P k t = fun ω ↦
      ‖weightedMap H P t ω - weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 -
        ‖weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 + 1 :=
    funext (mseIntegrand_unitWeights_eq_norm_sq_weightedMap_sub H hP k t)
  have hmeas_mse : AEStronglyMeasurable (mseIntegrand (unitWeights K) H P k t) μ := by
    rw [heq]; exact (((hmeas.aestronglyMeasurable.sub h0_mem.aestronglyMeasurable).norm.pow 2).sub
      (h0_mem.aestronglyMeasurable.norm.pow 2)).add aestronglyMeasurable_const
  rw [hasFiniteMSE_def, mseENNReal_def, lt_top_iff_ne_top,
    lintegral_ofReal_ne_top_iff_integrable hmeas_mse (Eventually.of_forall hmse_nn),
    memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine ⟨fun hint ↦ ?_, fun hint ↦ ?_⟩
  · have hdiff_int : Integrable (fun ω ↦
        ‖weightedMap H P t ω - weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2) μ := by
      rw [show (fun ω ↦ ‖weightedMap H P t ω -
          weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2) = fun ω ↦
          mseIntegrand (unitWeights K) H P k t ω +
            ‖weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 - 1 from by
        funext ω; linarith [mseIntegrand_unitWeights_eq_norm_sq_weightedMap_sub H hP k t ω]]
      exact (hint.add h0_mem.norm.integrable_sq).sub (integrable_const _)
    exact ((((memLp_two_iff_integrable_sq_norm
      (hmeas.aestronglyMeasurable.sub h0_mem.aestronglyMeasurable)).mpr hdiff_int).add h0_mem).ae_eq
        (Eventually.of_forall fun ω ↦ by simp)).norm.integrable_sq
  · have hw_mem := (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr hint
    rw [heq]; exact ((hw_mem.sub h0_mem).norm.integrable_sq.sub h0_mem.norm.integrable_sq).add
      (integrable_const _)

theorem mseObjective_eq_quadNorm_sub {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : IsTeamPrecoder μ S t) (hf : HasFiniteMSE μ (unitWeights K) H P k t) :
    mseObjective μ (unitWeights K) H P k t =
      (∫ ω, ‖weightedMap H P t ω -
          weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 ∂μ) -
        (∫ ω, ‖weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 ∂μ) + 1 := by
  have hw_mem := (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht).mp hf
  have h0_mem := memLp_weighted_pointwiseMMSE μ hH hP k
  have hdiff_int : Integrable (fun ω ↦
      ‖weightedMap H P t ω - weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2) μ :=
    ((hw_mem.sub h0_mem).norm.integrable_sq).congr (Eventually.of_forall fun _ ↦ rfl)
  have h0_int := h0_mem.norm.integrable_sq
  have heq : mseIntegrand (unitWeights K) H P k t = fun ω ↦
      (‖weightedMap H P t ω - weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 -
        ‖weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2) + 1 :=
    funext (mseIntegrand_unitWeights_eq_norm_sq_weightedMap_sub H hP k t)
  have hmse_int : Integrable (mseIntegrand (unitWeights K) H P k t) μ := by
    rw [heq]; exact (hdiff_int.sub h0_int).add (integrable_const _)
  rw [mseObjective_def, mseENNReal_def, ← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun ω ↦ by
      rw [mseIntegrand_def]; exact add_nonneg (sq_nonneg _)
        (div_nonneg (precoderNormSq_nonneg t ω) hP.le)) hmse_int.aestronglyMeasurable, heq,
    integral_add (f := fun ω ↦
      ‖weightedMap H P t ω - weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 -
        ‖weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2) (g := fun _ ↦ 1)
      (hdiff_int.sub h0_int) (integrable_const _), integral_sub hdiff_int h0_int]
  simp

theorem mseObjective_sub_eq_quadDiff {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : IsTeamPrecoder μ S t) (hf : HasFiniteMSE μ (unitWeights K) H P k t) :
    mseObjective μ (unitWeights K) H P k t -
        mseObjective μ (unitWeights K) H P k (fun l ω' ↦ pointwiseMMSE H P k ω' l) =
      ∫ ω, ‖weightedMap H P t ω -
        weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 ∂μ := by
  have h0_int := (memLp_weighted_pointwiseMMSE μ hH hP k).norm.integrable_sq
  have hm0 : ∀ ω, mseIntegrand (unitWeights K) H P k (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω =
      1 - ‖weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 := fun ω ↦ by
    have hpt := mseIntegrand_unitWeights_eq_norm_sq_weightedMap_sub H hP k
      (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω
    simp only [sub_self, norm_zero, zero_pow two_ne_zero] at hpt; linarith
  have hm0_f : mseIntegrand (unitWeights K) H P k (fun l ω' ↦ pointwiseMMSE H P k ω' l) =
      fun ω ↦ 1 - ‖weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 := funext hm0
  have hmse0 : mseObjective μ (unitWeights K) H P k (fun l ω' ↦ pointwiseMMSE H P k ω' l) =
      1 - ∫ ω, ‖weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 ∂μ := by
    rw [mseObjective_def, mseENNReal_def, ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.zero_apply]; rw [hm0]
        linarith [norm_sq_weightedMap_pointwiseMMSE_le_one H hP k ω])
      (by rw [hm0_f]; exact ((integrable_const _).sub h0_int).aestronglyMeasurable),
      hm0_f, integral_sub (integrable_const _) h0_int]
    simp
  rw [mseObjective_eq_quadNorm_sub hS hH hP k ht hf, hmse0]; ring

/-- Submodule `𝒯_ℋ` of `L²(Ω, μ; ℂ^{LN})` representing feasible team precoders with finite
MSE via `weightedMap H P` (`ms.tex:541`). -/
noncomputable def teamWeightedSubmodule (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) :
    Submodule ℂ (Lp (EuclideanSpace ℂ (Fin L × Fin N)) 2 μ) where
  carrier := { φ | ∃ t : Fin L → Ω → EuclideanSpace ℂ (Fin N),
    IsTeamPrecoder μ S t ∧ HasFiniteMSE μ (unitWeights K) H P k t ∧
      (φ : Ω → EuclideanSpace ℂ (Fin L × Fin N)) =ᵐ[μ] weightedMap H P t }
  zero_mem' := by
    have h0 : IsTeamPrecoder μ S (0 : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :=
      isTeamPrecoder_iff.mpr fun _ ↦ isLocalPrecoder_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
    refine ⟨0, h0, (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k h0).mpr (by
      rw [show weightedMap H P 0 = 0 from funext (weightedMap_zero H P)]; exact MemLp.zero),
      (Lp.coeFn_zero _ 2 μ).trans (Eventually.of_forall fun ω ↦ (weightedMap_zero H P ω).symm)⟩
  add_mem' := by
    rintro φ₁ φ₂ ⟨t₁, ht₁, hf₁, hφ₁⟩ ⟨t₂, ht₂, hf₂, hφ₂⟩
    have ht12 : IsTeamPrecoder μ S (t₁ + t₂) := isTeamPrecoder_iff.mpr fun l ↦
      isLocalPrecoder_iff.mpr ⟨(tp_sm ht₁ l).add (tp_sm ht₂ l), (tp_mem ht₁ l).add (tp_mem ht₂ l)⟩
    refine ⟨t₁ + t₂, ht12, (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht12).mpr (by
      rw [show weightedMap H P (t₁ + t₂) = weightedMap H P t₁ + weightedMap H P t₂ from
        funext (weightedMap_add H P t₁ t₂)]
      exact ((hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht₁).mp hf₁).add
        ((hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht₂).mp hf₂)), ?_⟩
    filter_upwards [Lp.coeFn_add φ₁ φ₂, hφ₁, hφ₂] with ω ha h₁ h₂
    rw [ha, Pi.add_apply, h₁, h₂, weightedMap_add]
  smul_mem' := by
    rintro c φ ⟨t, ht, hf, hφ⟩
    have htc : IsTeamPrecoder μ S (c • t) := isTeamPrecoder_iff.mpr fun l ↦
      isLocalPrecoder_iff.mpr ⟨(tp_sm ht l).const_smul c, (tp_mem ht l).const_smul c⟩
    refine ⟨c • t, htc, (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k htc).mpr (by
      rw [show weightedMap H P (c • t) = c • weightedMap H P t from
        funext (weightedMap_smul H P c t)]
      exact ((hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht).mp hf).const_smul c), ?_⟩
    filter_upwards [Lp.coeFn_smul c φ, hφ] with ω hs h₁
    rw [hs, Pi.smul_apply, h₁, weightedMap_smul]

@[simp]
theorem mem_teamWeightedSubmodule_iff {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) {k : Fin K} {φ : Lp (EuclideanSpace ℂ (Fin L × Fin N)) 2 μ} :
    φ ∈ teamWeightedSubmodule μ hS hH hP k ↔
      ∃ t : Fin L → Ω → EuclideanSpace ℂ (Fin N),
        IsTeamPrecoder μ S t ∧ HasFiniteMSE μ (unitWeights K) H P k t ∧
          (φ : Ω → EuclideanSpace ℂ (Fin L × Fin N)) =ᵐ[μ] weightedMap H P t :=
  Iff.rfl

theorem isClosed_teamWeightedSubmodule (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) :
    IsClosed (teamWeightedSubmodule μ hS hH hP k :
      Set (Lp (EuclideanSpace ℂ (Fin L × Fin N)) 2 μ)) := by
  refine isSeqClosed_iff_isClosed.mp fun φs φ hmem htend ↦ ?_
  choose t ht _hf hφ using fun n ↦ (mem_teamWeightedSubmodule_iff hS hH hP).mp (hmem n)
  let v : ℕ → Lp (EuclideanSpace ℂ (Fin L × Fin N)) 2 μ :=
    fun n ↦ MemLp.toLp (fun ω ↦ flattenPrecoder (fun l ↦ t n l ω)) (memLp_flattenPrecoder hS (ht n))
  have hv_eq : ∀ n, (v n : Ω → EuclideanSpace ℂ (Fin L × Fin N)) =ᵐ[μ]
      fun ω ↦ flattenPrecoder (fun l ↦ t n l ω) :=
    fun n ↦ MemLp.coeFn_toLp (memLp_flattenPrecoder hS (ht n))
  have hv_dist : ∀ n m, ‖v n - v m‖ ≤ Real.sqrt P * ‖φs n - φs m‖ := fun n m ↦ by
    have hpt : ∀ᵐ ω ∂μ, P⁻¹ * ‖(v n - v m) ω‖ ^ 2 ≤ ‖(φs n - φs m) ω‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (v n) (v m), hv_eq n, hv_eq m,
        Lp.coeFn_sub (φs n) (φs m), hφ n, hφ m] with ω hvs hvn hvm hφs hφn hφm
      rw [hvs, Pi.sub_apply, hvn, hvm, hφs, Pi.sub_apply, hφn, hφm]
      let dx := flattenPrecoder (fun l ↦ t n l ω - t m l ω)
      have hdx : flattenPrecoder (fun l ↦ t n l ω) - flattenPrecoder (fun l ↦ t m l ω) = dx := by
        rw [← flattenPrecoder_sub]; rfl
      rw [hdx, show weightedMap H P (t n) ω - weightedMap H P (t m) ω =
          matVec (CFC.sqrt (fullGramMatrix H P ω)) dx from by
        rw [weightedMap_def, weightedMap_def, ← matVec_sub, hdx],
        norm_sq_cfc_sqrt_matVec_prod (posDef_fullGramMatrix H hP ω).posSemidef]
      exact re_inner_matVec_fullGramMatrix_ge H P ω dx
    have hint_le : P⁻¹ * ‖v n - v m‖ ^ 2 ≤ ‖φs n - φs m‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral_norm_sq, lp_norm_sq_eq_integral_norm_sq, ← integral_const_mul]
      exact integral_mono_ae (((Lp.memLp (v n - v m)).norm.integrable_sq).const_mul P⁻¹)
        ((Lp.memLp (φs n - φs m)).norm.integrable_sq) hpt
    have hsq : ‖v n - v m‖ ^ 2 ≤ (Real.sqrt P * ‖φs n - φs m‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hP.le,
        show ‖v n - v m‖ ^ 2 = P * (P⁻¹ * ‖v n - v m‖ ^ 2) by field_simp [hP.ne']]
      exact mul_le_mul_of_nonneg_left hint_le hP.le
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq (ε / (Real.sqrt P + 1))
      (div_pos hε (by positivity))
    refine ⟨M, fun n hn m hm ↦ ?_⟩; simp_rw [dist_eq_norm] at hM ⊢
    calc ‖v n - v m‖ ≤ Real.sqrt P * ‖φs n - φs m‖ := hv_dist n m
      _ < (Real.sqrt P + 1) * (ε / (Real.sqrt P + 1)) := by
          nlinarith [hM n hn m hm, norm_nonneg (φs n - φs m), Real.sqrt_nonneg P]
      _ = ε := by field_simp [(by positivity : Real.sqrt P + 1 ≠ 0)]
  obtain ⟨v_lim, hv_tend⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  let u : Fin L → Ω → EuclideanSpace ℂ (Fin N) := fun l ω ↦ unflattenPrecoder (v_lim ω) l
  let t_lim : Fin L → Ω → EuclideanSpace ℂ (Fin N) :=
    fun l ↦ MeasureTheory.condExp (infoSubfield (S l)) μ (u l)
  have hu_mem : ∀ l, MemLp (u l) 2 μ := fun l ↦ (Lp.memLp v_lim).mono
    ((((PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℂ)).comp (continuous_pi fun n ↦
      PiLp.continuous_apply 2 (fun _ : Fin L × Fin N ↦ ℂ) (l, n))).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable v_lim)).congr (Eventually.of_forall fun ω ↦ by
        ext n; simp [u]))
    (Eventually.of_forall fun ω ↦ norm_unflattenPrecoder_le _ l)
  have ht_lim_mem : IsTeamPrecoder μ S t_lim := isTeamPrecoder_iff.mpr fun l ↦
    isLocalPrecoder_iff.mpr ⟨stronglyMeasurable_condExp, (hu_mem l).condExp one_le_two⟩
  have ht_lim_eq_u : ∀ l, t_lim l =ᵐ[μ] u l := fun l ↦ by
    have htu : ∀ n, eLpNorm (t n l - u l) 2 μ ≤ eLpNorm (fun ω ↦ (v n - v_lim) ω) 2 μ := fun n ↦ by
      refine eLpNorm_mono_ae
        ((tp_mem (ht n) l).aestronglyMeasurable.sub (hu_mem l).aestronglyMeasurable) ?_
      filter_upwards [hv_eq n, Lp.coeFn_sub (v n) v_lim] with ω hvn hvs
      rw [hvs, Pi.sub_apply]
      have hpt : t n l ω - u l ω = unflattenPrecoder (flattenPrecoder (fun j ↦ t n j ω) -
          v_lim ω) l := by ext i; simp [u]
      rw [hpt, ← hvn]; exact norm_unflattenPrecoder_le _ l
    have hce : ∀ n, eLpNorm (t n l - t_lim l) 2 μ ≤
        eLpNorm (fun ω ↦ (v n - v_lim) ω) 2 μ := fun n ↦ by
      have hsub_ce : t n l - t_lim l =ᵐ[μ] μ[t n l - u l | infoSubfield (S l)] := by
        have h := (condExp_sub ((tp_mem (ht n) l).integrable one_le_two)
          ((hu_mem l).integrable one_le_two) (infoSubfield (S l))).symm
        rwa [condExp_of_stronglyMeasurable (infoSubfield_le (hS l)) (tp_sm (ht n) l)
          ((tp_mem (ht n) l).integrable one_le_two)] at h
      exact (eLpNorm_congr_ae hsub_ce).le.trans
        ((eLpNorm_condExp_le_eLpNorm (t n l - u l) one_le_two).trans (htu n))
    have htri : ∀ n, eLpNorm (t_lim l - u l) 2 μ ≤ ENNReal.ofReal (2 * ‖v n - v_lim‖) := fun n ↦ by
      have h1 : eLpNorm (t_lim l - t n l) 2 μ ≤ eLpNorm (fun ω ↦ (v n - v_lim) ω) 2 μ := by
        rw [show t_lim l - t n l = -(t n l - t_lim l) from by funext ω; simp, eLpNorm_neg]
        exact hce n
      have hle := (eLpNorm_add_le (f := t_lim l - t n l) (g := t n l - u l) one_le_two).trans
        (add_le_add h1 (htu n))
      have hvnorm : eLpNorm (fun ω ↦ (v n - v_lim) ω) 2 μ = ENNReal.ofReal ‖v n - v_lim‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      rw [show (t_lim l - t n l) + (t n l - u l) = t_lim l - u l from by funext ω; simp,
        hvnorm] at hle
      have hsum_eq : ENNReal.ofReal ‖v n - v_lim‖ + ENNReal.ofReal ‖v n - v_lim‖ =
          ENNReal.ofReal (2 * ‖v n - v_lim‖) := by
        rw [two_mul, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact hle.trans_eq hsum_eq
    have htend0 : Tendsto (fun n ↦ ENNReal.ofReal (2 * ‖v n - v_lim‖)) atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ENNReal.ofReal (2 * 0) by simp]
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_iff_norm_sub_tendsto_zero.mp hv_tend).const_mul 2)
    have hzero : eLpNorm (t_lim l - u l) 2 μ = 0 :=
      le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 htri)
    filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp hzero] with ω hω
    exact sub_eq_zero.mp hω
  obtain ⟨ψ₁, hψ₁_mono, hψ₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  obtain ⟨ψ₂, hψ₂_mono, hψ₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hv_tend.comp hψ₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hφ_ae : (φ : Ω → EuclideanSpace ℂ (Fin L × Fin N)) =ᵐ[μ] weightedMap H P t_lim := by
    filter_upwards [hψ₁_ae, hψ₂_ae, ae_all_iff.mpr fun k ↦ hφ (ψ₁ (ψ₂ k)),
      ae_all_iff.mpr fun k ↦ hv_eq (ψ₁ (ψ₂ k)), ae_all_iff.mpr ht_lim_eq_u] with
      ω h1 h2 h3 h4 h5
    have h1' : Tendsto (fun k ↦ weightedMap H P (t (ψ₁ (ψ₂ k))) ω) atTop (𝓝 (φ ω)) :=
      (h1.comp hψ₂_mono.tendsto_atTop).congr fun k ↦ h3 k
    have hw_lim : Tendsto (fun k ↦ weightedMap H P (t (ψ₁ (ψ₂ k))) ω) atTop
        (𝓝 (weightedMap H P t_lim ω)) := by
      rw [show (fun k ↦ weightedMap H P (t (ψ₁ (ψ₂ k))) ω) =
          fun k ↦ matVec (CFC.sqrt (fullGramMatrix H P ω)) (v (ψ₁ (ψ₂ k)) ω) from by
            funext k; rw [weightedMap_def, h4 k],
          show weightedMap H P t_lim ω = matVec (CFC.sqrt (fullGramMatrix H P ω)) (v_lim ω) from by
            rw [weightedMap_def]; congr 1; ext p; simp [h5 p.1, u]]
      exact ((continuous_matVec_gen.comp (continuous_const.prodMk continuous_id)).tendsto
        (v_lim ω)).comp h2
    exact tendsto_nhds_unique h1' hw_lim
  exact ⟨t_lim, ht_lim_mem, (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht_lim_mem).mpr
    ((Lp.memLp φ).ae_eq hφ_ae), hφ_ae⟩

theorem hasOrthogonalProjection_teamWeightedSubmodule (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) :
    (teamWeightedSubmodule μ hS hH hP k).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.mpr
    (isClosed_teamWeightedSubmodule μ hS hH hP k)

private lemma starProjection_eq_of_isTeamOptimal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) {k : Fin K} {t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht_star : IsTeamOptimal μ S (unitWeights K) H P k t_star)
    [(teamWeightedSubmodule μ hS hH hP k).HasOrthogonalProjection] :
    MemLp.toLp (weightedMap H P t_star)
        ((hasFiniteMSE_iff_memLp_weightedMap hS hH hP k
          (isTeamOptimal_def μ S (unitWeights K) H P k t_star ▸ ht_star).1).mp
          (isTeamOptimal_def μ S (unitWeights K) H P k t_star ▸ ht_star).2.1) =
      (teamWeightedSubmodule μ hS hH hP k).starProjection
        (MemLp.toLp (weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l))
          (memLp_weighted_pointwiseMMSE μ hH hP k)) := by
  let U := teamWeightedSubmodule μ hS hH hP k
  have h0_mem := memLp_weighted_pointwiseMMSE μ hH hP k
  rw [isTeamOptimal_def] at ht_star
  have hs_mem := (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht_star.1).mp ht_star.2.1
  let φ_0 := MemLp.toLp _ h0_mem; let φ_star := MemLp.toLp (weightedMap H P t_star) hs_mem
  let proj := U.starProjection φ_0
  have hproj_mem := U.starProjection_apply_mem φ_0
  have hpyth : ‖φ_0 - φ_star‖ ^ 2 = ‖φ_0 - proj‖ ^ 2 + ‖proj - φ_star‖ ^ 2 := by
    rw [show φ_0 - φ_star = (φ_0 - proj) + (proj - φ_star) from by abel]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (U.starProjection_inner_eq_zero φ_0 (proj - φ_star)
        (U.sub_mem hproj_mem ⟨t_star, ht_star.1, ht_star.2.1, MemLp.coeFn_toLp _⟩))
  obtain ⟨t_proj, ht_proj, hf_proj, hproj_ae⟩ :=
    (mem_teamWeightedSubmodule_iff hS hH hP).mp hproj_mem
  have hp_mem := (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht_proj).mp hf_proj
  have hp_eq : proj = MemLp.toLp (weightedMap H P t_proj) hp_mem :=
    Lp.ext (hproj_ae.trans (MemLp.coeFn_toLp hp_mem).symm)
  have hnorm_star : ‖φ_0 - φ_star‖ ^ 2 = ∫ ω, ‖weightedMap H P t_star ω -
      weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 ∂μ := by
    rw [norm_sub_rev]; exact norm_sq_toLp_sub hs_mem h0_mem
  have hnorm_proj : ‖φ_0 - proj‖ ^ 2 = ∫ ω, ‖weightedMap H P t_proj ω -
      weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω‖ ^ 2 ∂μ := by
    rw [norm_sub_rev, hp_eq]; exact norm_sq_toLp_sub hp_mem h0_mem
  have hmse_le : mseObjective μ (unitWeights K) H P k t_star ≤
      mseObjective μ (unitWeights K) H P k t_proj := by
    rw [mseObjective_def, mseObjective_def]
    exact ENNReal.toReal_mono (hasFiniteMSE_def μ _ H P k t_proj ▸ hf_proj).ne
      (ht_star.2.2 t_proj ht_proj)
  have hm1 := mseObjective_eq_quadNorm_sub hS hH hP k ht_star.1 ht_star.2.1
  have hm2 := mseObjective_eq_quadNorm_sub hS hH hP k ht_proj hf_proj
  exact (sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))).symm

/-- Existence of a globally optimal team precoder (Lemma 4, `ms.tex:528-547`). -/
theorem exists_isTeamOptimal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) :
    ∃ t_star, IsTeamOptimal μ S (unitWeights K) H P k t_star := by
  have := hasOrthogonalProjection_teamWeightedSubmodule μ hS hH hP k
  let U := teamWeightedSubmodule μ hS hH hP k
  have h0_mem := memLp_weighted_pointwiseMMSE μ hH hP k
  let φ_0 := MemLp.toLp _ h0_mem; let proj := U.starProjection φ_0
  obtain ⟨t_star, ht_star, hf_star, hproj_ae⟩ :=
    (mem_teamWeightedSubmodule_iff hS hH hP).mp (U.starProjection_apply_mem φ_0)
  have hs_mem := (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht_star).mp hf_star
  have hproj_eq : proj = MemLp.toLp (weightedMap H P t_star) hs_mem :=
    Lp.ext (hproj_ae.trans (MemLp.coeFn_toLp hs_mem).symm)
  refine ⟨t_star, ?_⟩; rw [isTeamOptimal_def]; refine ⟨ht_star, hf_star, fun t ht ↦ ?_⟩
  by_cases hf : HasFiniteMSE μ (unitWeights K) H P k t
  · have ht_mem := (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht).mp hf
    let φ := MemLp.toLp (weightedMap H P t) ht_mem
    have hpyth : ‖φ_0 - φ‖ ^ 2 = ‖φ_0 - proj‖ ^ 2 + ‖proj - φ‖ ^ 2 := by
      rw [show φ_0 - φ = (φ_0 - proj) + (proj - φ) from by abel]
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
        (U.starProjection_inner_eq_zero φ_0 (proj - φ)
          (U.sub_mem (U.starProjection_apply_mem φ_0) ⟨t, ht, hf, MemLp.coeFn_toLp _⟩))
    have hsq : ‖φ_0 - proj‖ ^ 2 ≤ ‖φ_0 - φ‖ ^ 2 := by linarith [sq_nonneg ‖proj - φ‖]
    rw [norm_sub_rev φ_0 proj, hproj_eq, norm_sq_toLp_sub hs_mem h0_mem,
      norm_sub_rev φ_0 φ, norm_sq_toLp_sub ht_mem h0_mem] at hsq
    have hm1 := mseObjective_eq_quadNorm_sub hS hH hP k ht_star hf_star
    have hm2 := mseObjective_eq_quadNorm_sub hS hH hP k ht hf
    have hobj : mseObjective μ (unitWeights K) H P k t_star ≤
        mseObjective μ (unitWeights K) H P k t := by linarith
    rw [mseObjective_def, mseObjective_def] at hobj
    exact (ENNReal.toReal_le_toReal (hasFiniteMSE_def μ _ H P k t_star ▸ hf_star).ne
      (hasFiniteMSE_def μ _ H P k t ▸ hf).ne).mp hobj
  · rw [hasFiniteMSE_def, not_lt, top_le_iff] at hf; rw [hf]; exact le_top

/-- Existence of a globally optimal team precoder for arbitrary weights `w : Fin K → ℝ` via
the Remark 1 weighted-channel reduction (`ms.tex:124-126, 528-547`). -/
theorem exists_isTeamOptimal_weighted {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l)) (w : Fin K → ℝ)
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) :
    ∃ t_star, IsTeamOptimal μ S w H P k t_star := by
  have hwH : ∀ l, Measurable (weightedChannel w H l) := fun l ↦
    Matrix.measurable_iff.mpr fun k' n' ↦ by
      simp only [weightedChannel_def, Matrix.mul_apply]
      exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hH l).eval_matrix
  obtain ⟨t_star, ht_star⟩ := exists_isTeamOptimal (μ := μ) hS hwH hP k
  exact ⟨t_star, (isTeamOptimal_iff_unitWeights_weightedChannel μ S w H P k t_star).mpr ht_star⟩

/-- Almost-sure uniqueness of the optimal team precoder (Lemma 4, `ms.tex:528-547`). -/
theorem ae_eq_of_isTeamOptimal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) {k : Fin K} {t₁ t₂ : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht₁ : IsTeamOptimal μ S (unitWeights K) H P k t₁)
    (ht₂ : IsTeamOptimal μ S (unitWeights K) H P k t₂) (l : Fin L) :
    t₁ l =ᵐ[μ] t₂ l := by
  have := hasOrthogonalProjection_teamWeightedSubmodule μ hS hH hP k
  have ht₁' := ht₁; have ht₂' := ht₂; rw [isTeamOptimal_def] at ht₁' ht₂'
  have hmem₁ := (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht₁'.1).mp ht₁'.2.1
  have hmem₂ := (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht₂'.1).mp ht₂'.2.1
  have hlpeq : MemLp.toLp (weightedMap H P t₁) hmem₁ = MemLp.toLp (weightedMap H P t₂) hmem₂ :=
    (starProjection_eq_of_isTeamOptimal hS hH hP ht₁).trans
      (starProjection_eq_of_isTeamOptimal hS hH hP ht₂).symm
  have hae : weightedMap H P t₁ =ᵐ[μ] weightedMap H P t₂ :=
    (MemLp.coeFn_toLp hmem₁).symm.trans ((by rw [hlpeq] :
      (MemLp.toLp (weightedMap H P t₁) hmem₁ : Ω → _) =ᵐ[μ] MemLp.toLp _ hmem₂).trans
      (MemLp.coeFn_toLp hmem₂))
  filter_upwards [hae] with ω hω
  have hfl : flattenPrecoder (fun j ↦ t₁ j ω) = flattenPrecoder (fun j ↦ t₂ j ω) := by
    simpa only [weightedMap_def, ← matVec_mul,
      inv_cfc_sqrt_mul_cfc_sqrt_prod (posDef_fullGramMatrix H hP ω), matVec_one] using
      congrArg (matVec (CFC.sqrt (fullGramMatrix H P ω))⁻¹) hω
  simpa using congrFun (congrArg unflattenPrecoder hfl) l

omit [MeasurableSpace Ω] in
theorem inner_weightedMap_sub_pointwiseMMSE_eq
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {P : ℝ} (hP : 0 < P) (k : Fin K)
    (t₁ t₂ : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    inner ℂ (weightedMap H P t₁ ω - weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω)
        (weightedMap H P t₂ ω) =
      inner ℂ (matVec (fullGramMatrix H P ω) (flattenPrecoder (fun j ↦ t₁ j ω)) -
        flattenPrecoder (fun j ↦ localChannelVec H j k ω))
        (flattenPrecoder (fun j ↦ t₂ j ω)) := by
  let Q := fullGramMatrix H P ω; have hQ_pd := posDef_fullGramMatrix H hP ω
  have hQu0 : matVec Q (flattenPrecoder (fun j ↦ pointwiseMMSE H P k ω j)) =
      flattenPrecoder (fun j ↦ localChannelVec H j k ω) := by
    rw [show flattenPrecoder (fun j ↦ pointwiseMMSE H P k ω j) =
        matVec Q⁻¹ (matVec (fullChannelMatrix H ω)ᴴ (stdBasisVec K k)) from
        flattenPrecoder_pointwiseMMSE H P k ω, ← matVec_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_pd.isUnit), matVec_one,
      matVec_fullChannelMatrix_conjTranspose]
    ext p; simp
  have hsh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  rw [weightedMap_def, weightedMap_def, weightedMap_def, ← matVec_sub, inner_matVec_left,
    hsh.eq, ← matVec_mul, CFC.sqrt_mul_sqrt_self Q hQ_pd.posSemidef.nonneg, inner_matVec_right,
    (fullGramMatrix_isHermitian H P ω).eq, matVec_sub, hQu0]

/-- Pythagorean identity for the team MMSE objective around the optimal solution
(`ms.tex:541-547`). -/
theorem mseObjective_sub_isTeamOptimal_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) {k : Fin K} {t_star t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht_star : IsTeamOptimal μ S (unitWeights K) H P k t_star)
    (ht : IsTeamPrecoder μ S t) (hf : HasFiniteMSE μ (unitWeights K) H P k t) :
    mseObjective μ (unitWeights K) H P k t - mseObjective μ (unitWeights K) H P k t_star =
      ∫ ω, ‖weightedMap H P t ω - weightedMap H P t_star ω‖ ^ 2 ∂μ := by
  have := hasOrthogonalProjection_teamWeightedSubmodule μ hS hH hP k
  let U := teamWeightedSubmodule μ hS hH hP k
  have h0_mem := memLp_weighted_pointwiseMMSE μ hH hP k
  have ht_opt := ht_star; rw [isTeamOptimal_def] at ht_opt
  have hs_mem := (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht_opt.1).mp ht_opt.2.1
  have ht_mem := (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht).mp hf
  let φ_0 := MemLp.toLp _ h0_mem; let φ_star := MemLp.toLp (weightedMap H P t_star) hs_mem
  let φ := MemLp.toLp (weightedMap H P t) ht_mem
  have horth : inner ℂ (φ - φ_star) (φ_star - φ_0) = 0 := by
    have h0 := U.starProjection_inner_eq_zero φ_0 (φ - φ_star)
      (U.sub_mem ⟨t, ht, hf, MemLp.coeFn_toLp _⟩ ⟨t_star, ht_opt.1, ht_opt.2.1, MemLp.coeFn_toLp _⟩)
    rw [← starProjection_eq_of_isTeamOptimal hS hH hP ht_star] at h0
    rw [← neg_sub φ_0 φ_star, inner_neg_right, neg_eq_zero, inner_eq_zero_symm]; exact h0
  have hpyth : ‖φ - φ_0‖ ^ 2 = ‖φ - φ_star‖ ^ 2 + ‖φ_star - φ_0‖ ^ 2 := by
    rw [show φ - φ_0 = (φ - φ_star) + (φ_star - φ_0) from by abel]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [norm_sq_toLp_sub ht_mem h0_mem, norm_sq_toLp_sub hs_mem h0_mem,
    norm_sq_toLp_sub ht_mem hs_mem] at hpyth
  linarith [mseObjective_eq_quadNorm_sub hS hH hP k ht hf,
    mseObjective_eq_quadNorm_sub hS hH hP k ht_opt.1 ht_opt.2.1]

/-- Complex Hilbert-space orthogonality condition `⟨t^\star - t₀, t⟩_ℋ = 0` characterizing the
optimal team precoder (`ms.tex:555-558`). -/
theorem orthogonality_of_isTeamOptimal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) {k : Fin K} {t_star t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht_star : IsTeamOptimal μ S (unitWeights K) H P k t_star)
    (ht : IsTeamPrecoder μ S t) (hf : HasFiniteMSE μ (unitWeights K) H P k t) :
    ∫ ω, inner ℂ
      (matVec (fullGramMatrix H P ω) (flattenPrecoder (fun j ↦ t_star j ω)) -
        flattenPrecoder (fun j ↦ localChannelVec H j k ω))
      (flattenPrecoder (fun j ↦ t j ω)) ∂μ = 0 := by
  have := hasOrthogonalProjection_teamWeightedSubmodule μ hS hH hP k
  let U := teamWeightedSubmodule μ hS hH hP k
  have h0_mem := memLp_weighted_pointwiseMMSE μ hH hP k
  have ht_opt := ht_star; rw [isTeamOptimal_def] at ht_opt
  have hs_mem := (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht_opt.1).mp ht_opt.2.1
  have ht_mem := (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht).mp hf
  let φ_0 := MemLp.toLp _ h0_mem; let φ_star := MemLp.toLp (weightedMap H P t_star) hs_mem
  let φ := MemLp.toLp (weightedMap H P t) ht_mem
  have h0 := U.starProjection_inner_eq_zero φ_0 φ ⟨t, ht, hf, MemLp.coeFn_toLp _⟩
  rw [← starProjection_eq_of_isTeamOptimal hS hH hP ht_star] at h0
  have hinner0 : inner ℂ (φ_star - φ_0) φ = 0 := by
    rw [← neg_sub φ_0 φ_star, inner_neg_left, neg_eq_zero]; exact h0
  rw [L2.inner_def] at hinner0; rw [← hinner0]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub φ_star φ_0, MemLp.coeFn_toLp hs_mem, MemLp.coeFn_toLp h0_mem,
    MemLp.coeFn_toLp ht_mem] with ω hs h1 h0w ht_w
  rw [hs, Pi.sub_apply, h1, h0w, ht_w]
  exact (inner_weightedMap_sub_pointwiseMMSE_eq H hP k t_star t ω).symm

/-- Team optimality from the real Hilbert-space orthogonality condition (`ms.tex:555-558`). -/
theorem isTeamOptimal_of_orthogonality {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) {k : Fin K} {t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht_star : IsTeamPrecoder μ S t_star) (hf_star : HasFiniteMSE μ (unitWeights K) H P k t_star)
    (horth : ∀ t, IsTeamPrecoder μ S t → HasFiniteMSE μ (unitWeights K) H P k t →
      ∫ ω, (inner ℂ (weightedMap H P t_star ω -
        weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω)
        (weightedMap H P t ω)).re ∂μ = 0) :
    IsTeamOptimal μ S (unitWeights K) H P k t_star := by
  rw [isTeamOptimal_def]; refine ⟨ht_star, hf_star, fun t ht ↦ ?_⟩
  by_cases hf : HasFiniteMSE μ (unitWeights K) H P k t
  · have h0_mem := memLp_weighted_pointwiseMMSE μ hH hP k
    have hs_mem := (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht_star).mp hf_star
    have ht_mem := (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k ht).mp hf
    let φ_0 := MemLp.toLp _ h0_mem; let φ_star := MemLp.toLp (weightedMap H P t_star) hs_mem
    let φ := MemLp.toLp (weightedMap H P t) ht_mem
    have hdiff_tp := isTeamPrecoder_sub ht ht_star
    have hdiff_hf := (hasFiniteMSE_iff_memLp_weightedMap hS hH hP k hdiff_tp).mpr (by
      rw [show weightedMap H P (t - t_star) = weightedMap H P t - weightedMap H P t_star from
        funext (weightedMap_sub H P t t_star)]
      exact ht_mem.sub hs_mem)
    have hcross_lp : (inner ℂ (φ_star - φ_0) (φ - φ_star)).re = 0 := by
      rw [re_L2_inner, ← horth (t - t_star) hdiff_tp hdiff_hf]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub φ_star φ_0, Lp.coeFn_sub φ φ_star, MemLp.coeFn_toLp hs_mem,
        MemLp.coeFn_toLp h0_mem, MemLp.coeFn_toLp ht_mem] with ω hs1 hs2 h1 h0 h2
      rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply, h1, h0, h2, weightedMap_sub]
    have hpyth : ‖φ - φ_0‖ ^ 2 = ‖φ - φ_star‖ ^ 2 + ‖φ_star - φ_0‖ ^ 2 := by
      rw [show φ - φ_0 = (φ - φ_star) + (φ_star - φ_0) from by abel, norm_add_sq (𝕜 := ℂ),
        inner_re_symm (φ - φ_star) (φ_star - φ_0)]
      change _ + 2 * (inner ℂ (φ_star - φ_0) (φ - φ_star)).re + _ = _
      rw [hcross_lp]; ring
    rw [norm_sq_toLp_sub ht_mem h0_mem, norm_sq_toLp_sub hs_mem h0_mem] at hpyth
    have hobj : mseObjective μ (unitWeights K) H P k t_star ≤
        mseObjective μ (unitWeights K) H P k t := by
      rw [mseObjective_eq_quadNorm_sub hS hH hP k ht hf,
        mseObjective_eq_quadNorm_sub hS hH hP k ht_star hf_star, hpyth]
      linarith [sq_nonneg ‖φ - φ_star‖]
    rw [mseObjective_def, mseObjective_def] at hobj
    exact (ENNReal.toReal_le_toReal (hasFiniteMSE_def μ _ H P k t_star ▸ hf_star).ne
      (hasFiniteMSE_def μ _ H P k t ▸ hf).ne).mp hobj
  · rw [hasFiniteMSE_def, not_lt, top_le_iff] at hf; rw [hf]; exact le_top

end WeightedHilbertAndLemma5

end Papers.arxiv_2104_15027
