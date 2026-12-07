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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2104_15027.Defs
public import Papers.arxiv_2104_15027.LinearAlgebra
public import Papers.arxiv_2104_15027.QuadraticTeams
public import Papers.arxiv_2104_15027.QuadraticTeamsOpt

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Quadratic Team Stationarity Equivalence and Suboptimality Bounds

Necessity of linear stationarity (`lem:necessity`), repaired sufficiency (`lem:sufficiency`),
repaired `th:quadratic_teams_new`, unconditional `th:quadratic_teams`, and repaired `lem:bound`
for `arXiv:2104.15027v2`.

## Main declarations

* `Papers.arxiv_2104_15027.personByPersonOptimal_of_isTeamOptimal`,
  `Papers.arxiv_2104_15027.isStationaryLinear_of_isTeamOptimal`,
  `Papers.arxiv_2104_15027.isStationaryGradient_of_isTeamOptimal`
* `Papers.arxiv_2104_15027.hasFiniteMSE_of_hasBlockGramL2`,
  `Papers.arxiv_2104_15027.isTeamPrecoder_stationarityResidual_of_hasBlockGramL2`,
  `Papers.arxiv_2104_15027.isTeamOptimal_of_isStationaryLinear`,
  `Papers.arxiv_2104_15027.quadratic_teams_new`,
  `Papers.arxiv_2104_15027.quadratic_teams_bounded`
* `Papers.arxiv_2104_15027.weightedInvNormSq`,
  `Papers.arxiv_2104_15027.suboptimality_bound`
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2104_15027

/-! ### Conditional-Expectation Pull-Out Bridge and Lemma 6 (`lem:necessity`) -/

section Lemma7Necessity

private lemma re_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma inv_cfc_sqrt_mul_cfc_sqrt_prod {a b : ℕ}
    {Q : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hQ : Q.PosDef) :
    (CFC.sqrt Q)⁻¹ * CFC.sqrt Q = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hQ.isStrictlyPositive.isUnit_cfcSqrt Q))

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
variable {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]

private noncomputable def innerBilin (N : ℕ) :
    EuclideanSpace ℂ (Fin N) →L[ℝ] EuclideanSpace ℂ (Fin N) →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦ { toFun := fun y ↦ inner ℂ x y
                         map_add' := fun y z ↦ inner_add_right x y z
                         map_smul' := fun r y ↦ inner_smul_real_right x y r }
      map_add' := fun x z ↦ by ext y; exact inner_add_left x z y
      map_smul' := fun r x ↦ by ext y; exact inner_smul_real_left x y r }
    1 (fun x y ↦ by simpa using norm_inner_le_norm x y)

private noncomputable def localResidual (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ)
    (k : Fin K) (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (l : Fin L) (ω : Ω) :
    EuclideanSpace ℂ (Fin N) :=
  (∑ j : Fin L, matVec (gramBlock H P l j ω) (t j ω)) - localChannelVec H l k ω

private lemma integrable_localResidual {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ} (hP : 0 < P)
    (hQ : HasFiniteGramSecondMoment μ H P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t) (l : Fin L) :
    Integrable (localResidual H P k t l) μ :=
  (MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
    integrable_gramBlock_mul_precoder hS hQ ht l j).sub
    ((memLp_localChannelVec
      (hasFiniteFadingPower_of_hasFiniteGramSecondMoment μ H hP hQ) l k).integrable one_le_two)

private lemma condExp_matVec_gramBlock_diag {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ} (hQ : HasFiniteGramSecondMoment μ H P)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t) (l : Fin L) :
    MeasureTheory.condExp (infoSubfield (S l)) μ
        (fun ω ↦ matVec (gramBlock H P l l ω) (t l ω)) =ᵐ[μ]
      fun ω ↦ matVec (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω) (t l ω) := by
  have hint := integrable_gramBlock_mul_precoder hS hQ ht l l
  have hent : ∀ i j : Fin N, ∀ᵐ ω ∂μ, MeasureTheory.condExp (infoSubfield (S l)) μ
      (fun ω' ↦ gramBlock H P l l ω' i j * t l ω' j) ω =
      condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω i j * t l ω j := fun i j ↦ by
    have hgj := memLp_gramBlock_entry hQ l l i j
    have htj_mem : MemLp (fun ω ↦ t l ω j) 2 μ := (tp_mem ht l).mono
      ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℂ) j).comp_aestronglyMeasurable
        ((tp_sm ht l).mono (infoSubfield_le (hS l))).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ PiLp.norm_apply_le (t l ω) j)
    have hpo := condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
      ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℂ) j).comp_stronglyMeasurable (tp_sm ht l))
      (hgj.integrable_mul htj_mem) (hgj.integrable one_le_two) (m := infoSubfield (S l))
    filter_upwards [hpo] with ω hω
    simpa only [condExpMatrix_apply, ContinuousLinearMap.mul_apply'] using hω
  have hrow : ∀ i : Fin N, ∀ᵐ ω ∂μ, MeasureTheory.condExp (infoSubfield (S l)) μ
      (fun ω' ↦ matVec (gramBlock H P l l ω') (t l ω')) ω i =
      matVec (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω) (t l ω) i := fun i ↦ by
    let pr := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin N ↦ ℂ) i).restrictScalars ℝ
    have hint_j : ∀ j : Fin N, Integrable (fun ω ↦ gramBlock H P l l ω i j * t l ω j) μ :=
      fun j ↦ (memLp_gramBlock_entry hQ l l i j).integrable_mul ((tp_mem ht l).mono
        ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℂ) j).comp_aestronglyMeasurable
          ((tp_sm ht l).mono (infoSubfield_le (hS l))).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ PiLp.norm_apply_le (t l ω) j))
    have hsum := condExp_finsetSum (s := Finset.univ) (fun j _ ↦ hint_j j) (infoSubfield (S l))
    filter_upwards [pr.comp_condExp_comm hint (m := infoSubfield (S l)), hsum,
      ae_all_iff.mpr fun j ↦ hent i j] with ω hp hs he
    have hp' : MeasureTheory.condExp (infoSubfield (S l)) μ
        (fun ω' ↦ matVec (gramBlock H P l l ω') (t l ω')) ω i =
        MeasureTheory.condExp (infoSubfield (S l)) μ
          (fun ω' ↦ ∑ j : Fin N, gramBlock H P l l ω' i j * t l ω' j) ω := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', pr, PiLp.proj_apply,
        matVec_apply] using hp
    rw [hp', show (fun ω' ↦ ∑ j : Fin N, gramBlock H P l l ω' i j * t l ω' j) =
        ∑ j : Fin N, fun ω' ↦ gramBlock H P l l ω' i j * t l ω' j from by
      ext ω'; simp [Finset.sum_apply], hs, Finset.sum_apply, matVec_apply]
    exact Finset.sum_congr rfl fun j _ ↦ he j
  filter_upwards [ae_all_iff.mpr hrow] with ω hω; ext i; exact hω i

private lemma stationarityResidual_ae_eq_condExp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ} (hP : 0 < P)
    (hQ : HasFiniteGramSecondMoment μ H P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t) (l : Fin L) :
    stationarityResidual μ S H P k t l =ᵐ[μ]
      MeasureTheory.condExp (infoSubfield (S l)) μ (localResidual H P k t l) := by
  have hH := hasFiniteFadingPower_of_hasFiniteGramSecondMoment μ H hP hQ
  have hint_j : ∀ j, Integrable (fun ω ↦ matVec (gramBlock H P l j ω) (t j ω)) μ :=
    fun j ↦ integrable_gramBlock_mul_precoder hS hQ ht l j
  have hint_sum : Integrable (fun ω ↦ ∑ j ∈ Finset.univ.erase l,
      matVec (gramBlock H P l j ω) (t j ω)) μ :=
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint_j j
  have hsum_fn : (fun ω ↦ ∑ j ∈ Finset.univ.erase l, matVec (gramBlock H P l j ω) (t j ω)) =
      ∑ j ∈ Finset.univ.erase l, fun ω ↦ matVec (gramBlock H P l j ω) (t j ω) := by
    ext ω; simp [Finset.sum_apply]
  rw [show localResidual H P k t l = (fun ω ↦ matVec (gramBlock H P l l ω) (t l ω)) +
      (fun ω ↦ ∑ j ∈ Finset.univ.erase l, matVec (gramBlock H P l j ω) (t j ω)) -
        localChannelVec H l k from by
    funext ω; simp only [localResidual, Pi.sub_apply, Pi.add_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]]
  have hcf := condExp_finsetSum (s := Finset.univ.erase l) (fun j _ ↦ hint_j j) (infoSubfield (S l))
  rw [← hsum_fn] at hcf
  filter_upwards [condExp_sub ((hint_j l).add hint_sum)
      ((memLp_localChannelVec hH l k).integrable one_le_two) (infoSubfield (S l)),
    condExp_add (hint_j l) hint_sum (infoSubfield (S l)), hcf,
    condExp_matVec_gramBlock_diag hS hQ ht l] with ω hs ha hf hd
  simp only [stationarityResidual_def, Pi.sub_apply, Pi.add_apply, Finset.sum_apply] at hs ha hf ⊢
  rw [hs, ha, hd, hf]

private lemma stronglyMeasurable_stationarityResidual {μ : Measure Ω}
    {S : ∀ l, Ω → α l} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ} (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : ∀ l, StronglyMeasurable[infoSubfield (S l)] (t l)) (l : Fin L) :
    StronglyMeasurable[infoSubfield (S l)] (stationarityResidual μ S H P k t l) := by
  have hm_ij : ∀ i j, Measurable[infoSubfield (S l)]
      (fun ω ↦ condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω i j) := fun i j ↦ by
    simp_rw [condExpMatrix_apply]
    exact (stronglyMeasurable_condExp (m := infoSubfield (S l))).measurable
  have hcm : StronglyMeasurable[infoSubfield (S l)]
      (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l)) := by
    let _ : MeasurableSpace Ω := infoSubfield (S l)
    exact (Matrix.measurable_iff.mpr hm_ij).stronglyMeasurable
  have hsum : StronglyMeasurable[infoSubfield (S l)] (fun ω ↦ ∑ j ∈ Finset.univ.erase l,
      MeasureTheory.condExp (infoSubfield (S l)) μ
        (fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω')) ω) := by
    rw [show (fun ω ↦ ∑ j ∈ Finset.univ.erase l, MeasureTheory.condExp (infoSubfield (S l)) μ
        (fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω')) ω) =
        ∑ j ∈ Finset.univ.erase l, MeasureTheory.condExp (infoSubfield (S l)) μ
          (fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω')) from by ext ω; simp [Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum _ fun _ _ ↦ stronglyMeasurable_condExp
  rw [show stationarityResidual μ S H P k t l = fun ω ↦
      matVec (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω) (t l ω) +
        (∑ j ∈ Finset.univ.erase l,
          MeasureTheory.condExp (infoSubfield (S l)) μ
            (fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω')) ω) -
        MeasureTheory.condExp (infoSubfield (S l)) μ (localChannelVec H l k) ω from
    funext (stationarityResidual_def μ S H P k t l)]
  exact ((continuous_matVec_gen.comp_stronglyMeasurable (hcm.prodMk (ht l))).add hsum).sub
    stronglyMeasurable_condExp

private lemma inner_localResidual_sum_eq {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t v : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    ∑ l, inner ℂ (localResidual H P k t l ω) (v l ω) =
      inner ℂ (matVec (fullGramMatrix H P ω) (flattenPrecoder (fun j ↦ t j ω)) -
        flattenPrecoder (fun j ↦ localChannelVec H j k ω))
        (flattenPrecoder (fun j ↦ v j ω)) := by
  rw [inner_sub_left, inner_flattenPrecoder]
  have hmat : inner ℂ (matVec (fullGramMatrix H P ω) (flattenPrecoder (fun j ↦ t j ω)))
      (flattenPrecoder (fun j ↦ v j ω)) =
      ∑ l, inner ℂ (∑ j, matVec (gramBlock H P l j ω) (t j ω)) (v l ω) := by
    rw [inner_matVec_left, (fullGramMatrix_isHermitian H P ω).eq,
      inner_matVec_fullGramMatrix_flattenPrecoder, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgb : (gramBlock H P l j ω)ᴴ = gramBlock H P j l ω := by
      ext n₁ n₂
      simpa only [Matrix.conjTranspose_apply, fullGramMatrix_apply, RCLike.star_def] using
        (fullGramMatrix_isHermitian H P ω).apply (j, n₁) (l, n₂)
    rw [inner_matVec_left, hgb]
  rw [hmat, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ inner_sub_left _ _ _

private lemma integral_inner_stationarityResidual_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ} (hP : 0 < P)
    (hQ : HasFiniteGramSecondMoment μ H P) (k : Fin K)
    {t v : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t)
    (hv : IsTeamPrecoder μ S v)
    (hprod : ∀ l, Integrable (fun ω ↦ inner ℂ (localResidual H P k t l ω) (v l ω)) μ) :
    ∑ l, ∫ ω, inner ℂ (stationarityResidual μ S H P k t l ω) (v l ω) ∂μ =
      ∫ ω, inner ℂ
        (matVec (fullGramMatrix H P ω) (flattenPrecoder (fun j ↦ t j ω)) -
          flattenPrecoder (fun j ↦ localChannelVec H j k ω))
        (flattenPrecoder (fun j ↦ v j ω)) ∂μ := by
  have hterm : ∀ l, ∫ ω, inner ℂ (stationarityResidual μ S H P k t l ω) (v l ω) ∂μ =
      ∫ ω, inner ℂ (localResidual H P k t l ω) (v l ω) ∂μ := fun l ↦ by
    have hcongr : (fun ω ↦ inner ℂ (stationarityResidual μ S H P k t l ω) (v l ω)) =ᵐ[μ]
        MeasureTheory.condExp (infoSubfield (S l)) μ
          (fun ω ↦ inner ℂ (localResidual H P k t l ω) (v l ω)) := by
      filter_upwards [condExp_bilin_of_stronglyMeasurable_right (innerBilin N)
          (tp_sm hv l) (hprod l) (integrable_localResidual hS hP hQ k ht l),
        stationarityResidual_ae_eq_condExp hS hP hQ k ht l] with ω h1 h2
      have h1' : MeasureTheory.condExp (infoSubfield (S l)) μ
          (fun ω' ↦ inner ℂ (localResidual H P k t l ω') (v l ω')) ω =
          inner ℂ (MeasureTheory.condExp (infoSubfield (S l)) μ (localResidual H P k t l) ω)
            (v l ω) := by simpa [innerBilin] using h1
      rw [h1', h2]
    rw [integral_congr_ae hcongr, integral_condExp (infoSubfield_le (hS l))]
  simp_rw [hterm]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦ hprod l]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ inner_localResidual_sum_eq H P k t v ω)

/-- Person-by-person optimality condition for any globally optimal team precoder
(`ms.tex:570-573`). -/
theorem personByPersonOptimal_of_isTeamOptimal {μ : Measure Ω}
    {S : ∀ l, Ω → α l} {w : Fin K → ℝ}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ} {k : Fin K}
    {t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht_star : IsTeamOptimal μ S w H P k t_star) (l : Fin L)
    {v : Ω → EuclideanSpace ℂ (Fin N)} (hv : IsLocalPrecoder μ (S l) v) :
    mseENNReal μ w H P k t_star ≤ mseENNReal μ w H P k (updatePrecoder t_star l v) := by
  rw [isTeamOptimal_def] at ht_star
  refine ht_star.2.2 _ (isTeamPrecoder_iff.mpr fun j ↦ ?_)
  by_cases hjl : j = l
  · subst hjl; simpa using hv
  · simpa [hjl] using isTeamPrecoder_iff.mp ht_star.1 j

/-- Unconditional necessity of linear stationarity (`IsStationaryLinear`,
Eq. (9)) for globally optimal team precoders
(Lemma 6, `ms.tex:566-591`). -/
theorem isStationaryLinear_of_isTeamOptimal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ}
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) {k : Fin K}
    {t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht_star : IsTeamOptimal μ S (unitWeights K) H P k t_star) :
    IsStationaryLinear μ S H P k t_star := by
  have hH := hasFiniteFadingPower_of_hasFiniteGramSecondMoment μ H hP hQ
  have hH_meas : ∀ l, Measurable (H l) := (hasFiniteFadingPower_def μ H ▸ hH).1
  have ht_opt := ht_star; rw [isTeamOptimal_def] at ht_opt
  rw [isStationaryLinear_def]; refine ⟨ht_opt.1, ht_opt.2.1, fun l₀ ↦ ?_⟩
  let r : Ω → EuclideanSpace ℂ (Fin N) := stationarityResidual μ S H P k t_star l₀
  let w : Ω → EuclideanSpace ℂ (Fin N) := fun ω ↦ ((1 + ‖r ω‖)⁻¹ : ℝ) • r ω
  have hr_sm : StronglyMeasurable[infoSubfield (S l₀)] r :=
    stronglyMeasurable_stationarityResidual k (tp_sm ht_opt.1) l₀
  have hw_sm : StronglyMeasurable[infoSubfield (S l₀)] w :=
    ((Continuous.inv₀ (continuous_const.add continuous_norm) fun x ↦
      (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne').smul
        continuous_id).comp_stronglyMeasurable hr_sm
  have hw_bd : ∀ ω, ‖w ω‖ ≤ 1 := fun ω ↦ by
    dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact (inv_mul_le_iff₀ (add_pos_of_pos_of_nonneg one_pos (norm_nonneg (r ω)))).mpr
      (by linarith)
  have hw_mem : MemLp w 2 μ :=
    MemLp.of_bound (hw_sm.mono (infoSubfield_le (hS l₀))).aestronglyMeasurable 1
      (Eventually.of_forall hw_bd)
  let v : Fin L → Ω → EuclideanSpace ℂ (Fin N) := updatePrecoder 0 l₀ w
  have hv_tp : IsTeamPrecoder μ S v := isTeamPrecoder_iff.mpr fun j ↦ by
    by_cases hjl : j = l₀
    · subst hjl; dsimp [v]; rw [updatePrecoder_self]; exact isLocalPrecoder_iff.mpr ⟨hw_sm, hw_mem⟩
    · dsimp [v]; rw [updatePrecoder_ne 0 w hjl]
      exact isLocalPrecoder_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  have hv_mse : HasFiniteMSE μ (unitWeights K) H P k v := by
    have hact_eq : channelAction H v = fun ω ↦ matVec (H l₀ ω) (w ω) := by
      funext ω; rw [channelAction_def, Finset.sum_eq_single l₀ (fun j _ hj ↦ by simp [v, hj])
        (fun hl ↦ (hl (Finset.mem_univ l₀)).elim)]; simp [v]
    have hact_sm : AEStronglyMeasurable (channelAction H v) μ := by
      rw [hact_eq]; exact continuous_matVec_gen.comp_aestronglyMeasurable
        ((hH_meas l₀).stronglyMeasurable.aestronglyMeasurable.prodMk hw_mem.aestronglyMeasurable)
    have hfrob_int : Integrable (fun ω ↦ frobeniusNormSq (H l₀ ω)) μ := by
      rw [hasFiniteFadingPower_def] at hH; simp only [frobeniusNormSq_def]
      exact MeasureTheory.integrable_finsetSum _ fun k' _ ↦
        MeasureTheory.integrable_finsetSum _ fun n' _ ↦ (hH.2 l₀ k' n').norm.integrable_sq
    have hp_eq : (fun ω ↦ precoderNormSq v ω / P) = fun ω ↦ ‖w ω‖ ^ 2 / P := by
      funext ω; rw [precoderNormSq_def, Finset.sum_eq_single l₀ (fun j _ hj ↦ by simp [v, hj])
        (fun hl ↦ (hl (Finset.mem_univ l₀)).elim)]
      dsimp [v]; rw [updatePrecoder_self]
    have hmse_sm : AEStronglyMeasurable (mseIntegrand (unitWeights K) H P k v) μ := by
      rw [show mseIntegrand (unitWeights K) H P k v = fun ω ↦
          ‖channelAction H v ω - stdBasisVec K k‖ ^ 2 + precoderNormSq v ω / P from by
        funext ω; simp [mseIntegrand_def, unitWeights_weightSqrtMatrix]]
      exact ((hact_sm.sub aestronglyMeasurable_const).norm.pow 2).add
        (((hw_mem.aestronglyMeasurable.norm.pow 2).mul_const P⁻¹).congr (by
          filter_upwards with ω; rw [congrFun hp_eq ω, div_eq_mul_inv]; rfl))
    have hmse_int : Integrable (mseIntegrand (unitWeights K) H P k v) μ := by
      refine ((hfrob_int.const_mul 2).add (integrable_const (2 + P⁻¹))).mono' hmse_sm
        (Eventually.of_forall fun ω ↦ ?_)
      rw [mseIntegrand_def, unitWeights_weightSqrtMatrix, matVec_one, Real.norm_of_nonneg
        (add_nonneg (sq_nonneg _) (div_nonneg (precoderNormSq_nonneg v ω) hP.le))]
      have h1 : ‖channelAction H v ω - stdBasisVec K k‖ ^ 2 ≤
          2 * ‖channelAction H v ω‖ ^ 2 + 2 := by
        have ht1 : ‖channelAction H v ω - stdBasisVec K k‖ ≤ ‖channelAction H v ω‖ + 1 := by
          simpa only [norm_stdBasisVec] using norm_sub_le (channelAction H v ω) (stdBasisVec K k)
        have ht2 := pow_le_pow_left₀ (norm_nonneg _) ht1 2
        nlinarith [sq_nonneg (‖channelAction H v ω‖ - 1)]
      have h2 : ‖channelAction H v ω‖ ^ 2 ≤ frobeniusNormSq (H l₀ ω) := by
        rw [hact_eq]
        calc ‖matVec (H l₀ ω) (w ω)‖ ^ 2 ≤ frobeniusNormSq (H l₀ ω) * ‖w ω‖ ^ 2 :=
              norm_sq_matVec_le_frobenius _ _
          _ ≤ frobeniusNormSq (H l₀ ω) * 1 ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hw_bd ω) 2) (frobeniusNormSq_nonneg _)
          _ = frobeniusNormSq (H l₀ ω) := by ring
      have h3 : precoderNormSq v ω / P ≤ P⁻¹ := by
        rw [congrFun hp_eq ω, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (norm_nonneg _) (hw_bd ω) 2).trans_eq (one_pow 2))
          (inv_nonneg.mpr hP.le)).trans_eq (one_mul _)
      change ‖channelAction H v ω - stdBasisVec K k‖ ^ 2 + precoderNormSq v ω / P ≤
        2 * frobeniusNormSq (H l₀ ω) + (2 + P⁻¹)
      linarith
    rw [hasFiniteMSE_def, mseENNReal_def, lt_top_iff_ne_top]
    exact (lintegral_ofReal_ne_top_iff_integrable hmse_sm (Eventually.of_forall fun ω ↦ by
      rw [mseIntegrand_def]; exact add_nonneg (sq_nonneg _)
        (div_nonneg (precoderNormSq_nonneg v ω) hP.le))).mpr hmse_int
  have hprod : ∀ l, Integrable (fun ω ↦ inner ℂ (localResidual H P k t_star l ω) (v l ω)) μ :=
    fun l ↦ by
      by_cases hl : l = l₀
      · subst hl; have hloc := integrable_localResidual hS hP hQ k ht_opt.1 l
        refine hloc.norm.mono' ((continuous_inner (𝕜 := ℂ)).comp_aestronglyMeasurable
          (hloc.aestronglyMeasurable.prodMk
            ((tp_sm hv_tp l).mono (infoSubfield_le (hS l))).aestronglyMeasurable))
          (Eventually.of_forall fun ω ↦ ?_)
        calc ‖inner ℂ (localResidual H P k t_star l ω) (v l ω)‖
            ≤ ‖localResidual H P k t_star l ω‖ * ‖v l ω‖ := norm_inner_le_norm _ _
          _ ≤ ‖localResidual H P k t_star l ω‖ * 1 :=
              mul_le_mul_of_nonneg_left (by simpa [v] using hw_bd ω) (norm_nonneg _)
          _ = ‖localResidual H P k t_star l ω‖ := mul_one _
      · have hv0 : v l = 0 := by ext ω n; simp [v, hl]
        simp [hv0]
  have hsum_eq := integral_inner_stationarityResidual_eq hS hP hQ k ht_opt.1 hv_tp hprod
  rw [orthogonality_of_isTeamOptimal hS hH_meas hP ht_star hv_tp hv_mse] at hsum_eq
  have hsingle : ∫ ω, inner ℂ (r ω) (w ω) ∂μ = 0 := by
    rw [← show ∑ l, ∫ ω, inner ℂ (stationarityResidual μ S H P k t_star l ω) (v l ω) ∂μ =
        ∫ ω, inner ℂ (r ω) (w ω) ∂μ from by
      rw [Finset.sum_eq_single l₀ (fun j _ hj ↦ by simp [v, hj])
        (fun hl ↦ (hl (Finset.mem_univ l₀)).elim)]; simp [r, v], hsum_eq]
  have hrw_int : Integrable (fun ω ↦ inner ℂ (r ω) (w ω)) μ :=
    (integrable_condExp.congr
      (stationarityResidual_ae_eq_condExp hS hP hQ k ht_opt.1 l₀).symm).norm.mono'
      ((continuous_inner (𝕜 := ℂ)).comp_aestronglyMeasurable
        ((hr_sm.mono (infoSubfield_le (hS l₀))).aestronglyMeasurable.prodMk
          (hw_sm.mono (infoSubfield_le (hS l₀))).aestronglyMeasurable))
      (Eventually.of_forall fun ω ↦ by
        calc ‖inner ℂ (r ω) (w ω)‖ ≤ ‖r ω‖ * ‖w ω‖ := norm_inner_le_norm _ _
          _ ≤ ‖r ω‖ * 1 := mul_le_mul_of_nonneg_left (hw_bd ω) (norm_nonneg _)
          _ = ‖r ω‖ := mul_one _)
  have hre0 : ∫ ω, (inner ℂ (r ω) (w ω)).re ∂μ = 0 := by
    have hc := Complex.reCLM.integral_comp_comm hrw_int
    simpa only [Complex.reCLM_apply, hsingle, Complex.zero_re] using hc
  have hnn : ∀ ω, 0 ≤ (inner ℂ (r ω) (w ω)).re := fun ω ↦ by
    dsimp [w]
    rw [← Complex.coe_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, re_inner_self]
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn)
    (Complex.reCLM.integrable_comp hrw_int)).mp hre0] with ω hω
  dsimp [w] at hω
  rw [← Complex.coe_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, re_inner_self] at hω
  rcases mul_eq_zero.mp hω with hinv | hsq
  · exfalso; exact (add_pos_of_pos_of_nonneg one_pos (norm_nonneg (r ω))).ne' (inv_eq_zero.mp hinv)
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Unconditional necessity of gradient stationarity (`IsStationaryGradient`, Definition 1)
for globally optimal team precoders (`ms.tex:566-591`). -/
theorem isStationaryGradient_of_isTeamOptimal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ}
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) {k : Fin K}
    {t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht_star : IsTeamOptimal μ S (unitWeights K) H P k t_star) :
    IsStationaryGradient μ S H P k t_star :=
  (isStationaryGradient_iff_isStationaryLinear hS
    (hasFiniteFadingPower_of_hasFiniteGramSecondMoment μ H hP hQ) k t_star).mpr
    (isStationaryLinear_of_isTeamOptimal hS hQ hP ht_star)

end Lemma7Necessity

/-! ### Repaired Lemma 5, Repaired Theorem 3, and Unconditional Theorem 2 -/

section Lemma6SufficiencyAndTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
variable {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]

omit [MeasurableSpace Ω] in
private lemma localResidual_eq_blockGram {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (P : ℝ)
    (k : Fin K) (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (l : Fin L) (ω : Ω) :
    localResidual H P k t l ω =
      matVec (H l ω)ᴴ (channelAction H t ω) + ((P⁻¹ : ℝ) : ℂ) • t l ω -
        localChannelVec H l k ω := by
  rw [localResidual, channelAction_def]
  have hpt : ∀ j, matVec (gramBlock H P l j ω) (t j ω) =
      matVec (H l ω)ᴴ (matVec (H j ω) (t j ω)) +
        if j = l then ((P⁻¹ : ℝ) : ℂ) • t l ω else 0 := fun j ↦ by
    by_cases hj : j = l
    · subst hj; rw [gramBlock_diag, matVec_add_left, matVec_mul, ite_eq_left_iff.mpr (by tauto)]
      congr 1; ext n; simp [matVec_apply, Matrix.one_apply]
    · rw [gramBlock_offDiag H P (Ne.symm hj), matVec_mul, ite_eq_right_iff.mpr (by tauto),
        add_zero]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 2; ext n; simp only [WithLp.ofLp_sum, Finset.sum_apply, matVec_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma localResidual_memLp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ} (hP : 0 < P)
    (hQ : HasFiniteGramSecondMoment μ H P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t)
    (hL2 : HasBlockGramL2 μ H t) (l : Fin L) :
    MemLp (localResidual H P k t l) 2 μ := by
  have hH := hasFiniteFadingPower_of_hasFiniteGramSecondMoment μ H hP hQ
  rw [show localResidual H P k t l = fun ω ↦ matVec (H l ω)ᴴ (channelAction H t ω) +
      ((P⁻¹ : ℝ) : ℂ) • t l ω - localChannelVec H l k ω from
      funext (localResidual_eq_blockGram P k t l)]
  exact (((hasBlockGramL2_def μ H t ▸ hL2) l).add
    ((tp_mem ht l).const_smul ((P⁻¹ : ℝ) : ℂ))).sub (memLp_localChannelVec hH l k)

/-- Block-Gram square-integrability `HasBlockGramL2 μ H t` implies `HasFiniteMSE` automatically
(`ms.tex:559, 602`). -/
theorem hasFiniteMSE_of_hasBlockGramL2 {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : IsTeamPrecoder μ S t) (hL2 : HasBlockGramL2 μ H t) :
    HasFiniteMSE μ (unitWeights K) H P k t := by
  have hsm : AEStronglyMeasurable (channelAction H t) μ := by
    rw [show channelAction H t = ∑ l, fun ω ↦ matVec (H l ω) (t l ω) from by
      ext ω; simp [channelAction_def, Finset.sum_apply]]
    exact (Finset.stronglyMeasurable_sum Finset.univ fun l _ ↦
      continuous_matVec_gen.comp_stronglyMeasurable ((hH l).stronglyMeasurable.prodMk
        ((tp_sm ht l).mono (infoSubfield_le (hS l))))).aestronglyMeasurable
  have hsq : Integrable (fun ω ↦ ‖channelAction H t ω‖ ^ 2) μ := by
    rw [show (fun ω ↦ ‖channelAction H t ω‖ ^ 2) = fun ω ↦
        ∑ l : Fin L, (inner ℂ (t l ω) (matVec (H l ω)ᴴ (channelAction H t ω))).re from by
      funext ω; rw [← re_inner_self, show channelAction H t ω =
          matVec (fullChannelMatrix H ω) (flattenPrecoder (fun l ↦ t l ω)) from by
          rw [matVec_fullChannelMatrix_flattenPrecoder, channelAction_def],
        inner_matVec_left, matVec_fullChannelMatrix_conjTranspose, inner_flattenPrecoder,
        Complex.re_sum]]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦ Complex.reCLM.integrable_comp
      (integrable_inner_memLp (tp_mem ht l) ((hasBlockGramL2_def μ H t ▸ hL2) l))
  have hmse_int : Integrable (mseIntegrand (unitWeights K) H P k t) μ := by
    rw [show mseIntegrand (unitWeights K) H P k t = fun ω ↦
        ‖channelAction H t ω - stdBasisVec K k‖ ^ 2 + (∑ l, ‖t l ω‖ ^ 2) / P from by
      funext ω; simp [mseIntegrand_def, unitWeights_weightSqrtMatrix, precoderNormSq_def]]
    exact (((memLp_two_iff_integrable_sq_norm hsm).mpr hsq).sub
      (memLp_const (stdBasisVec K k))).norm.integrable_sq.add
      ((MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦
        (tp_mem ht l).norm.integrable_sq).div_const P)
  rw [hasFiniteMSE_def, mseENNReal_def, lt_top_iff_ne_top]
  exact (lintegral_ofReal_ne_top_iff_integrable hmse_int.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [mseIntegrand_def]
      exact add_nonneg (sq_nonneg _) (div_nonneg (precoderNormSq_nonneg t ω) hP.le))).mpr hmse_int

/-- Under `HasBlockGramL2`, the stationarity residual `stationarityResidual μ S H P k t` lies
in `𝒯` (`IsTeamPrecoder μ S`). -/
theorem isTeamPrecoder_stationarityResidual_of_hasBlockGramL2 {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ}
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t)
    (hL2 : HasBlockGramL2 μ H t) :
    IsTeamPrecoder μ S (stationarityResidual μ S H P k t) :=
  isTeamPrecoder_iff.mpr fun l ↦ isLocalPrecoder_iff.mpr
    ⟨stronglyMeasurable_stationarityResidual k (tp_sm ht) l,
      ((localResidual_memLp hP hQ k ht hL2 l).condExp one_le_two).ae_eq
        (stationarityResidual_ae_eq_condExp hS hP hQ k ht l).symm⟩

/-- Essentially entrywise-bounded channel matrices yield `HasBlockGramL2` for every team
precoder. -/
theorem hasBlockGramL2_of_ae_norm_le {μ : Measure Ω}
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {B : ℝ} (hbound : ∀ᵐ ω ∂μ, ∀ l k n, ‖H l ω k n‖ ≤ B)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t) :
    HasBlockGramL2 μ H t := by
  rw [hasBlockGramL2_def]; intro l
  have hsm_act : AEStronglyMeasurable (channelAction H t) μ := by
    rw [show channelAction H t = ∑ j, fun ω ↦ matVec (H j ω) (t j ω) from by
      ext ω; simp [channelAction_def, Finset.sum_apply]]
    exact (Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
      continuous_matVec_gen.comp_stronglyMeasurable ((hH j).stronglyMeasurable.prodMk
        ((tp_sm ht j).mono (infoSubfield_le (hS j))))).aestronglyMeasurable
  have hH_adj : Measurable (fun ω ↦ (H l ω)ᴴ) := Matrix.measurable_iff.mpr fun n k' ↦
    Complex.continuous_conj.measurable.comp ((hH l).eval_matrix (i := k') (j := n))
  have hsm := continuous_matVec_gen.comp_aestronglyMeasurable
    (hH_adj.aestronglyMeasurable.prodMk hsm_act)
  rw [memLp_two_iff_integrable_sq_norm hsm]
  have hfrob_bd : ∀ᵐ ω ∂μ, ∀ j, frobeniusNormSq (H j ω) ≤ (K * N : ℝ) * B ^ 2 := by
    filter_upwards [hbound] with ω hω j
    rw [frobeniusNormSq_def]
    calc ∑ k' : Fin K, ∑ n' : Fin N, ‖H j ω k' n'‖ ^ 2
        ≤ ∑ _k' : Fin K, ∑ _n' : Fin N, B ^ 2 := Finset.sum_le_sum fun k' _ ↦
          Finset.sum_le_sum fun n' _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hω j k' n') 2
      _ = (K * N : ℝ) * B ^ 2 := by simp; ring
  have hsum_int : Integrable (fun ω ↦ ((L : ℝ) * ((K * N : ℝ) * B ^ 2) ^ 2) *
      ∑ j : Fin L, ‖t j ω‖ ^ 2) μ :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
      (tp_mem ht j).norm.integrable_sq).const_mul _
  refine hsum_int.mono' (hsm.norm.pow 2) ?_
  filter_upwards [hfrob_bd] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hact_bd : ‖channelAction H t ω‖ ^ 2 ≤
      (L : ℝ) * ((K * N : ℝ) * B ^ 2) * ∑ j : Fin L, ‖t j ω‖ ^ 2 := by
    rw [channelAction_def]
    calc ‖∑ j : Fin L, matVec (H j ω) (t j ω)‖ ^ 2
        ≤ (∑ j : Fin L, ‖matVec (H j ω) (t j ω)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (L : ℝ) * ∑ j : Fin L, ‖matVec (H j ω) (t j ω)‖ ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun j ↦ ‖matVec (H j ω) (t j ω)‖)
      _ ≤ (L : ℝ) * ∑ j : Fin L, ((K * N : ℝ) * B ^ 2) * ‖t j ω‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _)
          exact (norm_sq_matVec_le_frobenius _ _).trans
            (mul_le_mul_of_nonneg_right (hω j) (sq_nonneg _))
      _ = (L : ℝ) * ((K * N : ℝ) * B ^ 2) * ∑ j : Fin L, ‖t j ω‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring
  have hfrob_adj : frobeniusNormSq (H l ω)ᴴ = frobeniusNormSq (H l ω) := by
    simp only [frobeniusNormSq_def, Matrix.conjTranspose_apply, RCLike.star_def, Complex.norm_conj]
    exact Finset.sum_comm
  calc ‖matVec (H l ω)ᴴ (channelAction H t ω)‖ ^ 2
      ≤ frobeniusNormSq (H l ω)ᴴ * ‖channelAction H t ω‖ ^ 2 := norm_sq_matVec_le_frobenius _ _
    _ = frobeniusNormSq (H l ω) * ‖channelAction H t ω‖ ^ 2 := by rw [hfrob_adj]
    _ ≤ ((K * N : ℝ) * B ^ 2) * ((L : ℝ) * ((K * N : ℝ) * B ^ 2) * ∑ j : Fin L, ‖t j ω‖ ^ 2) :=
        mul_le_mul (hω l) hact_bd (sq_nonneg _) (by positivity)
    _ = ((L : ℝ) * ((K * N : ℝ) * B ^ 2) ^ 2) * ∑ j : Fin L, ‖t j ω‖ ^ 2 := by ring

/-- Almost-sure upper bound `Q ≺ B I` implies finite second Frobenius moment `𝔼[‖Q‖_F^2] < ∞`
on a probability space (`ms.tex:166, 178`). -/
theorem hasFiniteGramSecondMoment_of_ae_gram_posDef {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P B : ℝ} (hP : 0 < P) (hB : 0 < B)
    (hbound : ∀ᵐ ω ∂μ, ((B : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ) -
      fullGramMatrix H P ω).PosDef) :
    HasFiniteGramSecondMoment μ H P := by
  rw [hasFiniteGramSecondMoment_def]; refine ⟨hH, ?_⟩
  have hM := measurable_fullGramMatrix H hH P
  have hmeas : AEStronglyMeasurable (fun ω ↦ frobeniusNormSq (fullGramMatrix H P ω)) μ := by
    simp only [frobeniusNormSq_def]
    exact (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
      (hM.eval_matrix.norm).pow_const 2).aestronglyMeasurable
  rw [lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable hmeas
    (Eventually.of_forall fun ω ↦ frobeniusNormSq_nonneg _)]
  refine (integrable_const ((L * N : ℝ) ^ 2 * B ^ 2)).mono' hmeas ?_
  filter_upwards [hbound] with ω hω
  rw [Real.norm_of_nonneg (frobeniusNormSq_nonneg _), frobeniusNormSq_def]
  have hdiag : ∀ p : Fin L × Fin N, 0 ≤ (fullGramMatrix H P ω p p).re ∧
      (fullGramMatrix H P ω p p).re ≤ B := fun p ↦ by
    have h1 := (Complex.nonneg_iff.mp ((posDef_fullGramMatrix H hP ω).posSemidef.diag_nonneg
      (i := p))).1
    have h2 := (Complex.nonneg_iff.mp (hω.posSemidef.diag_nonneg (i := p))).1
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.sub_re, Complex.ofReal_re] at h2
    exact ⟨h1, by linarith⟩
  calc ∑ p : Fin L × Fin N, ∑ q : Fin L × Fin N, ‖fullGramMatrix H P ω p q‖ ^ 2
      ≤ ∑ _p : Fin L × Fin N, ∑ _q : Fin L × Fin N, B ^ 2 := by
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
        have hns : ‖fullGramMatrix H P ω p q‖ ^ 2 ≤
            (fullGramMatrix H P ω p p).re * (fullGramMatrix H P ω q q).re := by
          simpa [RCLike.normSq_eq_def'] using
            (posDef_fullGramMatrix H hP ω).posSemidef.normSq_le p q
        exact hns.trans ((mul_le_mul (hdiag p).2 (hdiag q).2 (hdiag q).1 hB.le).trans_eq
          (sq B).symm)
    _ = (L * N : ℝ) ^ 2 * B ^ 2 := by simp [Fintype.card_prod, sq]; ring

/-- Almost-sure upper bound `Q ≺ B I` implies `HasBlockGramL2 μ H t` for every team precoder
`t ∈ 𝒯` (`ms.tex:166`). -/
theorem hasBlockGramL2_of_ae_gram_posDef {μ : Measure Ω}
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P B : ℝ} (hP : 0 < P) (_hB : 0 < B)
    (hbound : ∀ᵐ ω ∂μ, ((B : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ) -
      fullGramMatrix H P ω).PosDef)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t) :
    HasBlockGramL2 μ H t := by
  have hnorm_bd : ∀ᵐ ω ∂μ, ∀ l k n, ‖H l ω k n‖ ≤ Real.sqrt B := by
    filter_upwards [hbound] with ω hω l k' n'
    refine Real.le_sqrt_of_sq_le ?_
    have hdiag := (Complex.nonneg_iff.mp (hω.posSemidef.diag_nonneg (i := (l, n')))).1
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.sub_re, Complex.ofReal_re, fullGramMatrix_apply, gramBlock_diag, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.add_re, Complex.re_sum] at hdiag
    have hsum_re : (∑ x : Fin K, (star (H l ω x n') * H l ω x n').re) =
        ∑ x : Fin K, ‖H l ω x n'‖ ^ 2 := Finset.sum_congr rfl fun x _ ↦ by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsum_re] at hdiag
    have h1 := Finset.single_le_sum (f := fun i ↦ ‖H l ω i n'‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k')
    linarith [inv_pos.mpr hP]
  exact hasBlockGramL2_of_ae_norm_le hS hH hnorm_bd ht

/-- Repaired sufficiency of linear stationarity under block-Gram square-integrability
`HasBlockGramL2 μ H t_star` (Lemma 5, `ms.tex:549-563`; see `README.md`). -/
theorem isTeamOptimal_of_isStationaryLinear {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ}
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) {k : Fin K}
    {t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (hstat : IsStationaryLinear μ S H P k t_star) (hL2 : HasBlockGramL2 μ H t_star) :
    IsTeamOptimal μ S (unitWeights K) H P k t_star := by
  have hH_meas := (hasFiniteGramSecondMoment_def μ H P ▸ hQ).1
  have hs := hstat; rw [isStationaryLinear_def] at hs
  refine isTeamOptimal_of_orthogonality hS hH_meas hP hs.1 hs.2.1 fun t ht _ ↦ ?_
  have hprod : ∀ l, Integrable (fun ω ↦ inner ℂ (localResidual H P k t_star l ω) (t l ω)) μ :=
    fun l ↦ integrable_inner_memLp (localResidual_memLp hP hQ k hs.1 hL2 l) (tp_mem ht l)
  have hsum := integral_inner_stationarityResidual_eq hS hP hQ k hs.1 ht hprod
  have hzero : ∑ l, ∫ ω, inner ℂ (stationarityResidual μ S H P k t_star l ω) (t l ω) ∂μ = 0 :=
    Finset.sum_eq_zero fun l _ ↦ integral_eq_zero_of_ae (by
      filter_upwards [hs.2.2 l] with ω hω; simp [hω])
  rw [hzero] at hsum
  have hint_g : Integrable (fun ω ↦ inner ℂ
      (matVec (fullGramMatrix H P ω) (flattenPrecoder (fun j ↦ t_star j ω)) -
        flattenPrecoder (fun j ↦ localChannelVec H j k ω))
      (flattenPrecoder (fun j ↦ t j ω))) μ := by
    rw [show (fun ω ↦ inner ℂ
        (matVec (fullGramMatrix H P ω) (flattenPrecoder (fun j ↦ t_star j ω)) -
          flattenPrecoder (fun j ↦ localChannelVec H j k ω))
        (flattenPrecoder (fun j ↦ t j ω))) = fun ω ↦
        ∑ l, inner ℂ (localResidual H P k t_star l ω) (t l ω) from by
      funext ω; exact (inner_localResidual_sum_eq H P k t_star t ω).symm]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦ hprod l
  have hint_w := hint_g.congr (Eventually.of_forall fun ω ↦
    (inner_weightedMap_sub_pointwiseMMSE_eq H hP k t_star t ω).symm)
  have heq := (Complex.reCLM.integral_comp_comm hint_w).symm
  simp only [Complex.reCLM_apply] at heq
  rw [← heq]
  have heq2 : ∫ ω, inner ℂ (weightedMap H P t_star ω -
      weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω) (weightedMap H P t ω) ∂μ = 0 := by
    rw [hsum]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦
      inner_weightedMap_sub_pointwiseMMSE_eq H hP k t_star t ω)
  rw [heq2, Complex.zero_re]

/-- Equivalence between team optimality and linear stationarity for precoders satisfying
`HasBlockGramL2` (`ms.tex:549-591`). -/
theorem isTeamOptimal_iff_isStationaryLinear_of_hasBlockGramL2 {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ}
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) (k : Fin K)
    {t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (hL2 : HasBlockGramL2 μ H t_star) :
    IsTeamOptimal μ S (unitWeights K) H P k t_star ↔ IsStationaryLinear μ S H P k t_star :=
  ⟨isStationaryLinear_of_isTeamOptimal hS hQ hP, fun hs ↦
    isTeamOptimal_of_isStationaryLinear hS hQ hP hs hL2⟩

/-- Repaired Theorem 3 (`ms.tex:179-183`; see `README.md`). -/
theorem quadratic_teams_new {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ}
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) (k : Fin K) :
    ∃ t_star, IsTeamOptimal μ S (unitWeights K) H P k t_star ∧
      (∀ t, IsTeamOptimal μ S (unitWeights K) H P k t → ∀ l, t l =ᵐ[μ] t_star l) ∧
      IsStationaryLinear μ S H P k t_star ∧
      (∀ t, IsStationaryLinear μ S H P k t → HasBlockGramL2 μ H t → ∀ l, t l =ᵐ[μ] t_star l) := by
  have hH_meas := (hasFiniteGramSecondMoment_def μ H P ▸ hQ).1
  obtain ⟨t_star, ht_star⟩ := exists_isTeamOptimal (μ := μ) hS hH_meas hP k
  exact ⟨t_star, ht_star, fun t ht l ↦ ae_eq_of_isTeamOptimal hS hH_meas hP ht ht_star l,
    isStationaryLinear_of_isTeamOptimal hS hQ hP ht_star, fun t hs hL2 l ↦
      ae_eq_of_isTeamOptimal hS hH_meas hP
        (isTeamOptimal_of_isStationaryLinear hS hQ hP hs hL2) ht_star l⟩

/-- Unconditional Theorem 2 (`ms.tex:164-167`): when
`Q ≺ B I` almost surely, Problem (5) admits a unique optimal solution,
which is also the unique stationary solution solving Eq. (9). -/
theorem quadratic_teams_bounded {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P B : ℝ} (hP : 0 < P) (hB : 0 < B)
    (hbound : ∀ᵐ ω ∂μ, ((B : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ) -
      fullGramMatrix H P ω).PosDef) (k : Fin K) :
    ∃ t_star, IsTeamOptimal μ S (unitWeights K) H P k t_star ∧
      (∀ t, IsTeamOptimal μ S (unitWeights K) H P k t → ∀ l, t l =ᵐ[μ] t_star l) ∧
      IsStationaryLinear μ S H P k t_star ∧
      (∀ t, IsStationaryLinear μ S H P k t → ∀ l, t l =ᵐ[μ] t_star l) := by
  have hQ := hasFiniteGramSecondMoment_of_ae_gram_posDef hH hP hB hbound
  obtain ⟨t_star, ht_opt, ht_uniq, hstat, hs_uniq⟩ := quadratic_teams_new hS hQ hP k
  exact ⟨t_star, ht_opt, ht_uniq, hstat, fun t hs ↦
    hs_uniq t hs (hasBlockGramL2_of_ae_gram_posDef hS hH hP hB hbound
      (isStationaryLinear_def μ S H P k t ▸ hs).1)⟩

end Lemma6SufficiencyAndTheorems

/-! ### Repaired Lemma 1 (`lem:bound`): Suboptimality Bound -/

section Lemma1SuboptimalityBound

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
variable {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]

/-- Inverse-Gram weighted squared `L²` norm `𝔼[zᴴ Q⁻¹ z] = 𝔼[‖Q^{-1/2} z‖^2]`
(`ms.tex:191, 614`). -/
noncomputable def weightedInvNormSq (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ)
    (z : Fin L → Ω → EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∫ ω, (inner ℂ (flattenPrecoder (fun l ↦ z l ω))
    (matVec (fullGramMatrix H P ω)⁻¹ (flattenPrecoder (fun l ↦ z l ω)))).re ∂μ

theorem weightedInvNormSq_def (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ)
    (z : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    weightedInvNormSq μ H P z = ∫ ω, (inner ℂ (flattenPrecoder (fun l ↦ z l ω))
      (matVec (fullGramMatrix H P ω)⁻¹ (flattenPrecoder (fun l ↦ z l ω)))).re ∂μ := by rfl

theorem weightedInvNormSq_eq_inv_sqrt_norm_sq (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {P : ℝ} (hP : 0 < P)
    (z : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    weightedInvNormSq μ H P z =
      ∫ ω, ‖matVec (CFC.sqrt (fullGramMatrix H P ω))⁻¹
        (flattenPrecoder (fun l ↦ z l ω))‖ ^ 2 ∂μ := by
  simp_rw [weightedInvNormSq_def, norm_sq_inv_cfc_sqrt_matVec_prod (posDef_fullGramMatrix H hP _)]

/-- Repaired Lemma 1 (`ms.tex:187-194`; see `README.md`): suboptimality
bounds `MSE_k(t) - MSE_k(t^\star) ≤ 𝔼[‖Q^{-1/2} z‖^2] ≤ P 𝔼[‖z‖^2]` for any precoder
`t ∈ 𝒯` with block-Gram square-integrability `HasBlockGramL2 μ H t`. -/
theorem suboptimality_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ}
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) {k : Fin K}
    {t_star t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht_star : IsTeamOptimal μ S (unitWeights K) H P k t_star)
    (ht : IsTeamPrecoder μ S t) (hL2 : HasBlockGramL2 μ H t) :
    mseObjective μ (unitWeights K) H P k t - mseObjective μ (unitWeights K) H P k t_star ≤
        weightedInvNormSq μ H P (stationarityResidual μ S H P k t) ∧
      weightedInvNormSq μ H P (stationarityResidual μ S H P k t) ≤
        P * ∑ l, ∫ ω, ‖stationarityResidual μ S H P k t l ω‖ ^ 2 ∂μ := by
  have hH_meas := (hasFiniteGramSecondMoment_def μ H P ▸ hQ).1
  let z := stationarityResidual μ S H P k t
  have hz_tp := isTeamPrecoder_stationarityResidual_of_hasBlockGramL2 hS hQ hP k ht hL2
  have hz_sm : AEStronglyMeasurable (fun ω ↦ matVec (CFC.sqrt (fullGramMatrix H P ω))⁻¹
      (flattenPrecoder (fun l ↦ z l ω))) μ :=
    continuous_matVec_gen.comp_aestronglyMeasurable
      ((TauCeti.measurable_matrix_inv.comp
        (measurable_cfc_sqrt_fullGramMatrix H hH_meas hP)).aestronglyMeasurable.prodMk
        (memLp_flattenPrecoder hS hz_tp).aestronglyMeasurable)
  have hz_inv_mem : MemLp (fun ω ↦ matVec (CFC.sqrt (fullGramMatrix H P ω))⁻¹
      (flattenPrecoder (fun l ↦ z l ω))) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hz_sm]
    refine ((MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦
      (tp_mem hz_tp l).norm.integrable_sq).const_mul P).mono' (hz_sm.norm.pow 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),
      norm_sq_inv_cfc_sqrt_matVec_prod (posDef_fullGramMatrix H hP ω),
      ← norm_flattenPrecoder_sq (fun l ↦ z l ω)]
    exact re_inner_matVec_fullGramMatrix_inv_le H hP ω _
  have hbound2 : weightedInvNormSq μ H P z ≤ P * ∑ l, ∫ ω, ‖z l ω‖ ^ 2 ∂μ := by
    rw [weightedInvNormSq_eq_inv_sqrt_norm_sq μ H hP z,
      ← MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦
        (tp_mem hz_tp l).norm.integrable_sq, ← integral_const_mul]
    exact integral_mono hz_inv_mem.norm.integrable_sq
      ((MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦
        (tp_mem hz_tp l).norm.integrable_sq).const_mul P) fun ω ↦ by
        rw [norm_sq_inv_cfc_sqrt_matVec_prod (posDef_fullGramMatrix H hP ω),
          ← norm_flattenPrecoder_sq (fun l ↦ z l ω)]
        exact re_inner_matVec_fullGramMatrix_inv_le H hP ω _
  have hf := hasFiniteMSE_of_hasBlockGramL2 hS hH_meas hP k ht hL2
  have ht_opt := ht_star; rw [isTeamOptimal_def] at ht_opt
  have hdiff_tp := isTeamPrecoder_sub ht ht_opt.1
  have h0_mem := memLp_weighted_pointwiseMMSE μ hH_meas hP k
  have ht_mem := (hasFiniteMSE_iff_memLp_weightedMap hS hH_meas hP k ht).mp hf
  have hs_mem := (hasFiniteMSE_iff_memLp_weightedMap hS hH_meas hP k ht_opt.1).mp ht_opt.2.1
  have hdiff_mem : MemLp (weightedMap H P (t - t_star)) 2 μ := by
    rw [show weightedMap H P (t - t_star) = weightedMap H P t - weightedMap H P t_star from
      funext (weightedMap_sub H P t t_star)]
    exact ht_mem.sub hs_mem
  have hdiff_hf := (hasFiniteMSE_iff_memLp_weightedMap hS hH_meas hP k hdiff_tp).mpr hdiff_mem
  let φ_0 := MemLp.toLp _ h0_mem; let φ_t := MemLp.toLp (weightedMap H P t) ht_mem
  let φ_s := MemLp.toLp (weightedMap H P t_star) hs_mem
  let φ_d := hdiff_mem.toLp (weightedMap H P (t - t_star))
  let φ_z := hz_inv_mem.toLp _
  have hφ_d_eq : φ_d = φ_t - φ_s := Lp.ext (hdiff_mem.coeFn_toLp.trans (by
    filter_upwards [Lp.coeFn_sub φ_t φ_s, ht_mem.coeFn_toLp, hs_mem.coeFn_toLp] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, weightedMap_sub]))
  have hgap : mseObjective μ (unitWeights K) H P k t -
      mseObjective μ (unitWeights K) H P k t_star = ‖φ_d‖ ^ 2 := by
    rw [mseObjective_sub_isTeamOptimal_eq hS hH_meas hP ht_star ht hf, hφ_d_eq,
      norm_sq_toLp_sub ht_mem hs_mem]
  have horth_lp : (inner ℂ (φ_s - φ_0) φ_d).re = 0 := by
    have horth := orthogonality_of_isTeamOptimal hS hH_meas hP ht_star hdiff_tp hdiff_hf
    have hint_o : Integrable (fun ω ↦ inner ℂ (weightedMap H P t_star ω -
        weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω)
        (weightedMap H P (t - t_star) ω)) μ :=
      integrable_inner_memLp (hs_mem.sub h0_mem) hdiff_mem
    have hint_g := hint_o.congr (Eventually.of_forall fun ω ↦
      inner_weightedMap_sub_pointwiseMMSE_eq H hP k t_star (t - t_star) ω)
    have heq := (Complex.reCLM.integral_comp_comm hint_g).symm
    simp only [Complex.reCLM_apply, horth, Complex.zero_re] at heq
    rw [re_L2_inner, heq]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub φ_s φ_0, hs_mem.coeFn_toLp, h0_mem.coeFn_toLp,
      hdiff_mem.coeFn_toLp] with ω hs_sub h1 h2 h3
    rw [hs_sub, Pi.sub_apply, h1, h2, h3, inner_weightedMap_sub_pointwiseMMSE_eq H hP]
  have hprod : ∀ l, Integrable (fun ω ↦ inner ℂ (localResidual H P k t l ω)
      ((t - t_star) l ω)) μ := fun l ↦ integrable_inner_memLp
    (localResidual_memLp hP hQ k ht hL2 l) (tp_mem hdiff_tp l)
  have hsum := integral_inner_stationarityResidual_eq hS hP hQ k ht hdiff_tp hprod
  have hcs_eq : ‖φ_d‖ ^ 2 = (inner ℂ φ_z φ_d).re := by
    have h1 : ‖φ_d‖ ^ 2 = (inner ℂ (φ_t - φ_0) φ_d).re := by
      have hdiff : φ_d = (φ_t - φ_0) - (φ_s - φ_0) := by rw [hφ_d_eq]; abel
      calc ‖φ_d‖ ^ 2 = (inner ℂ φ_d φ_d).re := (re_inner_self φ_d).symm
        _ = (inner ℂ ((φ_t - φ_0) - (φ_s - φ_0)) φ_d).re := by nth_rw 1 [hdiff]
        _ = (inner ℂ (φ_t - φ_0) φ_d).re - (inner ℂ (φ_s - φ_0) φ_d).re := by
            rw [inner_sub_left, Complex.sub_re]
        _ = (inner ℂ (φ_t - φ_0) φ_d).re := by rw [horth_lp, sub_zero]
    have h2 : (inner ℂ (φ_t - φ_0) φ_d).re = ∑ l, (∫ ω, inner ℂ (z l ω)
        ((t - t_star) l ω) ∂μ).re := by
      have hint_w : Integrable (fun ω ↦ inner ℂ (weightedMap H P t ω -
          weightedMap H P (fun l ω' ↦ pointwiseMMSE H P k ω' l) ω)
          (weightedMap H P (t - t_star) ω)) μ :=
        integrable_inner_memLp (ht_mem.sub h0_mem) hdiff_mem
      have hint_g := hint_w.congr (Eventually.of_forall fun ω ↦
        inner_weightedMap_sub_pointwiseMMSE_eq H hP k t (t - t_star) ω)
      have heq_g := (Complex.reCLM.integral_comp_comm hint_g).symm
      simp only [Complex.reCLM_apply] at heq_g
      rw [re_L2_inner]
      have heq_t : ∫ ω, (inner ℂ ((φ_t - φ_0) ω) (φ_d ω)).re ∂μ =
          ∫ ω, (inner ℂ (matVec (fullGramMatrix H P ω) (flattenPrecoder (fun j ↦ t j ω)) -
            flattenPrecoder (fun j ↦ localChannelVec H j k ω))
            (flattenPrecoder (fun j ↦ (t - t_star) j ω))).re ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub φ_t φ_0, ht_mem.coeFn_toLp, h0_mem.coeFn_toLp,
          hdiff_mem.coeFn_toLp] with ω hs h1 h2 h3
        rw [hs, Pi.sub_apply, h1, h2, h3, inner_weightedMap_sub_pointwiseMMSE_eq H hP]
      rw [heq_t, ← heq_g, ← hsum, Complex.re_sum]
    have h3 : (inner ℂ φ_z φ_d).re = ∑ l, (∫ ω, inner ℂ (z l ω) ((t - t_star) l ω) ∂μ).re := by
      have hint_z : ∀ l, Integrable (fun ω ↦ inner ℂ (z l ω) ((t - t_star) l ω)) μ := fun l ↦
        integrable_inner_memLp (tp_mem hz_tp l) (tp_mem hdiff_tp l)
      rw [re_L2_inner]
      have heq_in : ∫ ω, (inner ℂ (φ_z ω) (φ_d ω)).re ∂μ =
          ∫ ω, ∑ l, (inner ℂ (z l ω) ((t - t_star) l ω)).re ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hz_inv_mem.coeFn_toLp, hdiff_mem.coeFn_toLp] with ω h1 h2
        rw [h1, h2, weightedMap_def]
        have hsh0 := (Matrix.nonneg_iff_posSemidef.mp
          (CFC.sqrt_nonneg (fullGramMatrix H P ω))).isHermitian
        have hsh : (CFC.sqrt (fullGramMatrix H P ω))⁻¹.IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hsh0.eq]
        rw [inner_matVec_left, hsh.eq, ← matVec_mul,
          inv_cfc_sqrt_mul_cfc_sqrt_prod (posDef_fullGramMatrix H hP ω), matVec_one,
          inner_flattenPrecoder, Complex.re_sum]
      have hint_re : ∀ l, Integrable (fun ω ↦ (inner ℂ (z l ω) ((t - t_star) l ω)).re) μ :=
        fun l ↦ (Complex.reCLM.integrable_comp (hint_z l)).congr (Eventually.of_forall fun _ ↦ rfl)
      rw [heq_in, MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦ hint_re l]
      exact Finset.sum_congr rfl fun l _ ↦ by
        have hc := Complex.reCLM.integral_comp_comm (hint_z l)
        simpa only [Complex.reCLM_apply] using hc
    rw [h1, h2, h3]
  have hle_z : ‖φ_d‖ ^ 2 ≤ ‖φ_z‖ ^ 2 := by
    have hcs : ‖φ_d‖ ^ 2 ≤ ‖φ_z‖ * ‖φ_d‖ := by
      rw [hcs_eq]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm φ_z φ_d)
    nlinarith [norm_nonneg φ_d, norm_nonneg φ_z, sq_nonneg (‖φ_d‖ - ‖φ_z‖)]
  have hnorm_z : ‖φ_z‖ ^ 2 = weightedInvNormSq μ H P z := by
    rw [weightedInvNormSq_eq_inv_sqrt_norm_sq μ H hP z, lp_norm_sq_eq_integral_norm_sq]
    exact integral_congr_ae (by filter_upwards [hz_inv_mem.coeFn_toLp] with ω hω; rw [hω])
  exact ⟨by linarith, hbound2⟩

end Lemma1SuboptimalityBound

end Papers.arxiv_2104_15027
