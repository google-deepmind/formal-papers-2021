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
public import Papers.arxiv_2104_15027.Defs
public import Papers.arxiv_2104_15027.QuadraticTeams
public import Papers.arxiv_2104_15027.QuadraticTeamsOpt
public import Papers.arxiv_2104_15027.QuadraticTeamsBounds
public import Papers.arxiv_2104_15027.Duality
public import Papers.arxiv_2104_15027.DualityPower

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Sequences

/-!
# Team-Optimal Rate Continuity and Weight-Morphing Monotonicity

Optimal team MMSE precoders and rates (`teamOptPrecoder`, `teamOptMSE`, `teamOptRate`),
all-gains `L²` membership under bounded Gram matrices and positive weights, the subset
weight-morphing contradiction (`ms.tex:504-516`), and semicontinuity/continuity of optimal
team MSE and rates with respect to dual uplink weights under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_15027.teamOptPrecoder`, `Papers.arxiv_2104_15027.teamOptMSE`,
  `Papers.arxiv_2104_15027.teamOptRate`, `Papers.arxiv_2104_15027.uatfRate_le_teamOptRate`
* `Papers.arxiv_2104_15027.hasAllGainsL2_of_ae_gram_posDef`,
  `Papers.arxiv_2104_15027.regHardeningRateRegion_eq_hardeningRateRegion_of_ae_gram_posDef`,
  `Papers.arxiv_2104_15027.hasAllGainsL2_teamOptPrecoder_of_pos`
* `Papers.arxiv_2104_15027.teamOptRate_subset_morph_contradiction`
* `Papers.arxiv_2104_15027.continuousOn_teamOptRate_pos`,
  `Papers.arxiv_2104_15027.continuousOn_teamOptRate_of_hasAllGainsL2`,
  `Papers.arxiv_2104_15027.continuousOn_teamOptRate_of_ae_gram_posDef`

## Source correspondence

* `ms.tex` (`arXiv:2104.15027v2`):
  * Appendix A-A (`ms.tex:498-516`): team-optimal UatF rates,
    subset weight-morphing contradiction, and continuity of optimal team MSE and rates.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2104_15027

/-! ### 1. Team-Optimal Precoder, MSE, and Rate Functionals -/

section TeamOptDefs

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
variable {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]

/-- Selected team-optimal precoder solving Problem Eq. (5) for weights `w` and user
`k` (`ms.tex:120, 498`). -/
noncomputable def teamOptPrecoder (μ : Measure Ω) (S : ∀ l, Ω → α l) (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K) :
    Fin L → Ω → EuclideanSpace ℂ (Fin N) :=
  Classical.epsilon (IsTeamOptimal μ S w H P k)

theorem teamOptPrecoder_def (μ : Measure Ω) (S : ∀ l, Ω → α l) (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K) :
    teamOptPrecoder μ S w H P k = Classical.epsilon (IsTeamOptimal μ S w H P k) := by rfl

/-- Optimal team MMSE objective `MSE_k(t_k^\star)` for weights `w` (`ms.tex:120, 498`). -/
noncomputable def teamOptMSE (μ : Measure Ω) (S : ∀ l, Ω → α l) (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K) : ℝ :=
  mseObjective μ w H P k (teamOptPrecoder μ S w H P k)

theorem teamOptMSE_def (μ : Measure Ω) (S : ∀ l, Ω → α l) (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K) :
    teamOptMSE μ S w H P k = mseObjective μ w H P k (teamOptPrecoder μ S w H P k) := by rfl

/-- Optimal dual uplink UatF / team MMSE rate `R_k^\star(w) := -log₂(MSE_k(t_k^\star))`
(`ms.tex:498-500`). -/
noncomputable def teamOptRate (μ : Measure Ω) (S : ∀ l, Ω → α l) (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K) : ℝ :=
  -Real.logb 2 (teamOptMSE μ S w H P k)

theorem teamOptRate_def (μ : Measure Ω) (S : ∀ l, Ω → α l) (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K) :
    teamOptRate μ S w H P k = -Real.logb 2 (teamOptMSE μ S w H P k) := by rfl

theorem teamOptPrecoder_isTeamOptimal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l)) (w : Fin K → ℝ)
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) :
    IsTeamOptimal μ S w H P k (teamOptPrecoder μ S w H P k) :=
  Classical.epsilon_spec (exists_isTeamOptimal_weighted (μ := μ) hS w hH hP k)

theorem teamOptPrecoder_isTeamPrecoder {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l)) (w : Fin K → ℝ)
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) : IsTeamPrecoder μ S (teamOptPrecoder μ S w H P k) :=
  (isTeamOptimal_def μ S w H P k _ ▸ teamOptPrecoder_isTeamOptimal hS w hH hP k).1

theorem teamOptPrecoder_hasFiniteMSE {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l)) (w : Fin K → ℝ)
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) : HasFiniteMSE μ w H P k (teamOptPrecoder μ S w H P k) :=
  (isTeamOptimal_def μ S w H P k _ ▸ teamOptPrecoder_isTeamOptimal hS w hH hP k).2.1

theorem teamOptMSE_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l)) (w : Fin K → ℝ)
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) : 0 < teamOptMSE μ S w H P k := by
  rw [teamOptMSE_def]
  have htp := teamOptPrecoder_isTeamPrecoder (μ := μ) hS w hH hP k
  exact mseObjective_pos_of_hasFiniteMSE hH hP k
    (fun l ↦ (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp htp l)).2.aestronglyMeasurable)
    (teamOptPrecoder_hasFiniteMSE hS w hH hP k)

theorem teamOptMSE_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l)) {w : Fin K → ℝ}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) {k : Fin K} {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : IsTeamPrecoder μ S t) (hmse : HasFiniteMSE μ w H P k t) :
    teamOptMSE μ S w H P k ≤ mseObjective μ w H P k t := by
  rw [teamOptMSE_def, mseObjective_def, mseObjective_def]
  have hopt := teamOptPrecoder_isTeamOptimal (μ := μ) hS w hH hP k; rw [isTeamOptimal_def] at hopt
  exact ENNReal.toReal_mono (hasFiniteMSE_def μ w H P k t ▸ hmse).ne (hopt.2.2 t ht)

theorem teamOptMSE_le_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l)) (w : Fin K → ℝ)
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) : teamOptMSE μ S w H P k ≤ 1 := by
  have h0_enn : mseENNReal μ w H P k 0 = 1 := by rw [mseENNReal_def]; simp [mseIntegrand_def]
  exact (teamOptMSE_le hS hH hP (isTeamPrecoder_zero μ S)
    (by rw [hasFiniteMSE_def, h0_enn]; simp)).trans_eq (by rw [mseObjective_def, h0_enn]; simp)

theorem mseObjective_eq_teamOptMSE_of_isTeamOptimal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l)) {w : Fin K → ℝ}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) {k : Fin K} {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : IsTeamOptimal μ S w H P k t) :
    mseObjective μ w H P k t = teamOptMSE μ S w H P k := by
  have ht' := ht; rw [isTeamOptimal_def] at ht'
  have hopt := teamOptPrecoder_isTeamOptimal (μ := μ) hS w hH hP k; rw [isTeamOptimal_def] at hopt
  rw [teamOptMSE_def, mseObjective_def, mseObjective_def,
    le_antisymm (ht'.2.2 _ hopt.1) (hopt.2.2 _ ht'.1)]

theorem teamOptRate_nonneg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l)) (w : Fin K → ℝ)
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) : 0 ≤ teamOptRate μ S w H P k := by
  rw [teamOptRate_def, neg_nonneg]
  simpa using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (teamOptMSE_pos (μ := μ) hS w hH hP k) (teamOptMSE_le_one (μ := μ) hS w hH hP k)

theorem teamOptRate_eq_uatfRate {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l)) {w : Fin K → ℝ} (hw : ∀ j, 0 ≤ w j)
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) :
    teamOptRate μ S w H P k = uatfRate μ H w P (teamOptPrecoder μ S w H P k) k := by
  rw [teamOptRate_def, teamOptMSE_def]
  exact (uatfRate_eq_neg_logb2_mseObjective_of_isTeamOptimal hH hw hP k
    (teamOptPrecoder_isTeamOptimal hS w hH hP k)).symm

theorem teamOptRate_zero_weight {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l)) {w : Fin K → ℝ} (hw : ∀ j, 0 ≤ w j)
    {k : Fin K} (hk : w k = 0)
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) : teamOptRate μ S w H P k = 0 := by
  rw [teamOptRate_eq_uatfRate hS hw hH hP k]; exact uatfRate_zero_weight μ H hk P _

theorem uatfRate_le_teamOptRate_of_pos_memLp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l)) {w : Fin K → ℝ} (hw : ∀ j, 0 ≤ w j)
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t)
    (hg : ∀ j, 0 < w j → MemLp (fun ω ↦ effectiveGain H j t ω) 2 μ) :
    uatfRate μ H w P t k ≤ teamOptRate μ S w H P k := by
  obtain ⟨c, hfin_c, _, hrate_c⟩ :=
    exists_smul_mseObjective_eq_inv_one_add_uatfSINR hH hw hP k ht hg
  rw [hrate_c, teamOptRate_def, neg_le_neg_iff]
  exact Real.logb_le_logb_of_le (by norm_num) (teamOptMSE_pos (μ := μ) hS w hH hP k)
    (teamOptMSE_le hS hH hP (isTeamPrecoder_smul ht c) hfin_c)

theorem uatfRate_le_teamOptRate_of_hasAllGainsL2 {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l)) {w : Fin K → ℝ} (hw : ∀ j, 0 ≤ w j)
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t)
    (hg : HasAllGainsL2 μ H t) : uatfRate μ H w P t k ≤ teamOptRate μ S w H P k :=
  uatfRate_le_teamOptRate_of_pos_memLp hS hw hH hP k ht fun j _ ↦
    (hasAllGainsL2_def μ H t ▸ hg) j

/-- Unconditional domination of `uatfRate` by `teamOptRate` for every team precoder `t ∈ 𝒯`. -/
theorem uatfRate_le_teamOptRate {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l)) {w : Fin K → ℝ} (hw : ∀ j, 0 ≤ w j)
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t) :
    uatfRate μ H w P t k ≤ teamOptRate μ S w H P k := by
  rcases eq_or_lt_of_le (uatfSINR_nonneg μ H hw hP.le t k) with h0 | hpos
  · rw [uatfRate_def, ← h0, add_zero, Real.logb_one]; exact teamOptRate_nonneg hS w hH hP k
  · exact uatfRate_le_teamOptRate_of_pos_memLp hS hw hH hP k ht
      (memLp_effectiveGain_of_uatfSINR_pos hH hw hP ht hpos)

end TeamOptDefs

/-! ### 2. All-Gains `L²` Membership under Bounded Gram Matrix and Positive Weights -/

section BoundedGramAndPosWeights

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
variable {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]

/-- Almost-sure upper bound `Q ≺ B I` implies `HasAllGainsL2 μ H t` for every team precoder
`t ∈ 𝒯`. -/
theorem hasAllGainsL2_of_ae_gram_posDef {μ : Measure Ω}
    {S : ∀ l, Ω → α l} (_hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P B : ℝ} (hP : 0 < P) (_hB : 0 < B)
    (hbound : ∀ᵐ ω ∂μ, ((B : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ) -
      fullGramMatrix H P ω).PosDef)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t) :
    HasAllGainsL2 μ H t := by
  have hnorm_bd : ∀ᵐ ω ∂μ, ∀ l k' n', ‖H l ω k' n'‖ ^ 2 ≤ B := by
    filter_upwards [hbound] with ω hω l k' n'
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
  have ht_meas : ∀ l, AEStronglyMeasurable (t l) μ := fun l ↦
    (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht l)).2.aestronglyMeasurable
  rw [hasAllGainsL2_def]; intro j
  have hsm := aestronglyMeasurable_effectiveGain hH ht_meas j
  rw [memLp_two_iff_integrable_sq_norm hsm]
  refine ((integrable_precoderNormSq ht).const_mul ((L : ℝ) * (N : ℝ) * B)).mono'
    (hsm.norm.pow 2) ?_
  filter_upwards [hnorm_bd] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), effectiveGain_def, precoderNormSq_def]
  calc ‖∑ l : Fin L, inner ℂ (localChannelVec H l j ω) (t l ω)‖ ^ 2
      ≤ (∑ l : Fin L, ‖inner ℂ (localChannelVec H l j ω) (t l ω)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (L : ℝ) * ∑ l : Fin L, ‖inner ℂ (localChannelVec H l j ω) (t l ω)‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun l ↦ ‖inner ℂ (localChannelVec H l j ω) (t l ω)‖)
    _ ≤ (L : ℝ) * ∑ l : Fin L, ((N : ℝ) * B) * ‖t l ω‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (Nat.cast_nonneg _)
        have hcs : ‖inner ℂ (localChannelVec H l j ω) (t l ω)‖ ^ 2 ≤
            ‖localChannelVec H l j ω‖ ^ 2 * ‖t l ω‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        have hloc : ‖localChannelVec H l j ω‖ ^ 2 ≤ (N : ℝ) * B := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ n : Fin N, ‖localChannelVec H l j ω n‖ ^ 2
              = ∑ n : Fin N, ‖H l ω j n‖ ^ 2 :=
                Finset.sum_congr rfl fun n _ ↦ by simp [localChannelVec_apply]
            _ ≤ ∑ _n : Fin N, B := Finset.sum_le_sum fun n _ ↦ hω l j n
            _ = (N : ℝ) * B := by simp
        exact hcs.trans (mul_le_mul_of_nonneg_right hloc (sq_nonneg _))
    _ = ((L : ℝ) * (N : ℝ) * B) * ∑ l : Fin L, ‖t l ω‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-- Under almost-sure `Q ≺ B I`, the regularized and full hardening rate regions coincide. -/
theorem regHardeningRateRegion_eq_hardeningRateRegion_of_ae_gram_posDef {μ : Measure Ω}
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P B : ℝ} (hP : 0 < P) (hB : 0 < B)
    (hbound : ∀ᵐ ω ∂μ, ((B : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ) -
      fullGramMatrix H P ω).PosDef) (Psum : ℝ) :
    regHardeningRateRegion μ S H Psum = hardeningRateRegion μ S H Psum := by
  ext R; rw [regHardeningRateRegion_def, hardeningRateRegion_def]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨t, p, ht, _, hp, hpow, hrate⟩ ↦ ⟨t, p, ht, hp, hpow, hrate⟩,
     fun ⟨t, p, ht, hp, hpow, hrate⟩ ↦
      ⟨t, p, ht, fun k ↦ hasAllGainsL2_of_ae_gram_posDef hS hH hP hB hbound (ht k),
        hp, hpow, hrate⟩⟩

/-- Every team-optimal precoder for strictly positive weights `w > 0` satisfies
`HasAllGainsL2`. -/
theorem hasAllGainsL2_teamOptPrecoder_of_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {w : Fin K → ℝ} (hw : ∀ j, 0 < w j)
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) :
    HasAllGainsL2 μ H (teamOptPrecoder μ S w H P k) := by
  rw [hasAllGainsL2_def]; intro j
  have htp := teamOptPrecoder_isTeamPrecoder (μ := μ) hS w hH hP k
  exact memLp_effectiveGain_of_hasFiniteMSE hH hP.le (hw j)
    (fun l ↦ (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp htp l)).2.aestronglyMeasurable)
    (teamOptPrecoder_hasFiniteMSE hS w hH hP k)

end BoundedGramAndPosWeights

/-! ### 3. Subset Weight-Morphing Contradiction (`ms.tex:504-516`) -/

section SubsetWeightMorphing

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
variable {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]

/-- Monotonicity of `teamOptRate` under down-scaling the desired weight by `x ∈ (0, 1]` while
keeping all interference weights at least `x * w₁ j` (`ms.tex:511-515`). -/
theorem teamOptRate_le_of_scaled_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) {w₁ w₂ : Fin K → ℝ} (hw₁ : ∀ j, 0 ≤ w₁ j) (hw₂ : ∀ j, 0 ≤ w₂ j)
    {x : ℝ} (hx_pos : 0 < x) (hx_le : x ≤ 1) {k : Fin K}
    (hk : w₂ k = x * w₁ k) (hother : ∀ j ≠ k, x * w₁ j ≤ w₂ j) :
    teamOptRate μ S w₂ H P k ≤ teamOptRate μ S w₁ H P k := by
  let t := teamOptPrecoder μ S w₂ H P k
  have ht_tp := teamOptPrecoder_isTeamPrecoder (μ := μ) hS w₂ hH hP k
  have ht_fin := teamOptPrecoder_hasFiniteMSE (μ := μ) hS w₂ hH hP k
  have ht_meas : ∀ l, AEStronglyMeasurable (t l) μ := fun l ↦
    (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht_tp l)).2.aestronglyMeasurable
  have hg₁ : ∀ j, 0 < w₁ j → MemLp (fun ω ↦ effectiveGain H j t ω) 2 μ := fun j hw₁j ↦ by
    have hw₂j : 0 < w₂ j := by
      by_cases hjk : j = k
      · subst hjk; rw [hk]; positivity
      · exact lt_of_lt_of_le (mul_pos hx_pos hw₁j) (hother j hjk)
    exact memLp_effectiveGain_of_hasFiniteMSE hH hP.le hw₂j ht_meas ht_fin
  have hg₂ : ∀ j, 0 < w₂ j → MemLp (fun ω ↦ effectiveGain H j t ω) 2 μ := fun j hw₂j ↦
    memLp_effectiveGain_of_hasFiniteMSE hH hP.le hw₂j ht_meas ht_fin
  have hsinr : uatfSINR μ H w₂ P t k ≤ uatfSINR μ H w₁ P t k := by
    rw [uatfSINR_eq_real hw₂ hP ht_tp hg₂ k, uatfSINR_eq_real hw₁ hP ht_tp hg₁ k]
    set a := ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2
    set v := complexVar μ (effectiveGain H k t)
    set d := P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ
    set S₁ := ∑ j ∈ Finset.univ.erase k, w₁ j * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ
    set S₂ := ∑ j ∈ Finset.univ.erase k, w₂ j * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ
    have hv_nn : 0 ≤ v := complexVar_nonneg _ _
    have hd_nn : 0 ≤ d := mul_nonneg (inv_nonneg.mpr hP.le) (integral_precoderNormSq_nonneg μ t)
    have hS₁_nn : 0 ≤ S₁ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw₁ j) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hS_le : x * S₁ ≤ S₂ := by
      rw [show x * S₁ = ∑ j ∈ Finset.univ.erase k, (x * w₁ j) *
          ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ by simp only [S₁, Finset.mul_sum, mul_assoc]]
      exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
        (hother j (Finset.mem_erase.mp hj).1) (integral_nonneg fun _ ↦ sq_nonneg _)
    set den₁ := w₁ k * v + S₁ + d; set den₂ := w₂ k * v + S₂ + d
    have hden₁_nn : 0 ≤ den₁ := by linarith [mul_nonneg (hw₁ k) hv_nn]
    rcases eq_or_lt_of_le hden₁_nn with hden₁0 | hden₁_pos
    · have hd0 : d = 0 := by linarith [mul_nonneg (hw₁ k) hv_nn]
      have hz := (integral_precoderNormSq_eq_zero_iff ht_tp).mp
        ((mul_eq_zero.mp hd0).resolve_left (inv_pos.mpr hP).ne')
      have hg0 : effectiveGain H k t =ᵐ[μ] 0 := by
        filter_upwards [ae_all_iff.mpr hz] with ω hω
        simp [effectiveGain_def, t, hω]
      have ha0 : a = 0 := by simp [a, integral_congr_ae hg0]
      simp [ha0]
    · have hden_le : x * den₁ ≤ den₂ := by
        have hxd : x * d ≤ d := by nlinarith
        dsimp only [den₁, den₂]; rw [hk]; linarith
      have hden₂_pos : 0 < den₂ := lt_of_lt_of_le (mul_pos hx_pos hden₁_pos) hden_le
      change (w₂ k * a) / den₂ ≤ (w₁ k * a) / den₁
      rw [show w₂ k * a = x * (w₁ k * a) by rw [hk]; ring, div_le_div_iff₀ hden₂_pos hden₁_pos]
      nlinarith [mul_nonneg (hw₁ k) (sq_nonneg ‖∫ ω, effectiveGain H k t ω ∂μ‖)]
  have hrate_le : uatfRate μ H w₂ P t k ≤ uatfRate μ H w₁ P t k := by
    rw [uatfRate_def, uatfRate_def]
    exact Real.logb_le_logb_of_le (by norm_num)
      (by linarith [uatfSINR_nonneg μ H hw₂ hP.le t k]) (add_le_add_right hsinr 1)
  calc teamOptRate μ S w₂ H P k
      = uatfRate μ H w₂ P t k := teamOptRate_eq_uatfRate hS hw₂ hH hP k
    _ ≤ uatfRate μ H w₁ P t k := hrate_le
    _ ≤ teamOptRate μ S w₁ H P k := uatfRate_le_teamOptRate_of_pos_memLp hS hw₁ hH hP k ht_tp hg₁

/-- Subset weight-morphing contradiction generalizing the iterative weight-update argument of
`ms.tex:504-516` to any nonempty subset `J ⊆ Fin K`. -/
theorem teamOptRate_subset_morph_contradiction {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) :
    ∀ {J : Finset (Fin K)}, J.Nonempty →
      ∀ {w w' : Fin K → ℝ}, (∀ j, 0 ≤ w j) → (∀ j, 0 ≤ w' j) →
        (∑ j ∈ J, w' j ≤ ∑ j ∈ J, w j) → (∀ j ∉ J, w j ≤ w' j) →
        ¬ ∀ k ∈ J, teamOptRate μ S w H P k < teamOptRate μ S w' H P k := by
  classical
  have hind : ∀ n : ℕ, ∀ {J : Finset (Fin K)}, J.card = n → J.Nonempty →
      ∀ {w w' : Fin K → ℝ}, (∀ j, 0 ≤ w j) → (∀ j, 0 ≤ w' j) →
        (∑ j ∈ J, w' j ≤ ∑ j ∈ J, w j) → (∀ j ∉ J, w j ≤ w' j) →
        ¬ ∀ k ∈ J, teamOptRate μ S w H P k < teamOptRate μ S w' H P k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro J hcard hJ w w' hw hw' hsum hout hstrict
      have hw'_pos : ∀ k ∈ J, 0 < w' k := fun k hk ↦ by
        have hpos := lt_of_le_of_lt (teamOptRate_nonneg (μ := μ) hS w hH hP k) (hstrict k hk)
        refine lt_of_le_of_ne (hw' k) fun h0 ↦ ?_
        linarith [teamOptRate_zero_weight (μ := μ) hS hw' h0.symm hH hP]
      have hcaseA : ∀ {u : Fin K → ℝ}, (∀ j, 0 ≤ u j) →
          (∑ j ∈ J, w' j ≤ ∑ j ∈ J, u j) → (∀ j ∉ J, u j ≤ w' j) →
          (∀ k ∈ J, teamOptRate μ S u H P k < teamOptRate μ S w' H P k) →
          (∃ k₀ ∈ J, u k₀ ≤ w' k₀) → False := by
        rintro u hu hsum_u hout_u hstr_u ⟨k₀, hk₀, huk₀⟩
        let J' := J.erase k₀
        by_cases hJ' : J'.Nonempty
        · have hcard' : J'.card < n := hcard ▸ Finset.card_erase_lt_of_mem hk₀
          have hsum_w'_pos : 0 < ∑ j ∈ J', w' j :=
            Finset.sum_pos (fun j hj ↦ hw'_pos j (Finset.mem_of_mem_erase hj)) hJ'
          have hsum'_le : ∑ j ∈ J', w' j ≤ ∑ j ∈ J', u j := by
            linarith [Finset.add_sum_erase J w' hk₀, Finset.add_sum_erase J u hk₀]
          have hsum_u_pos : 0 < ∑ j ∈ J', u j := lt_of_lt_of_le hsum_w'_pos hsum'_le
          set x : ℝ := (∑ j ∈ J', w' j) / (∑ j ∈ J', u j)
          have hx_pos : 0 < x := div_pos hsum_w'_pos hsum_u_pos
          have hx_le : x ≤ 1 := (div_le_one hsum_u_pos).mpr hsum'_le
          let u₁ : Fin K → ℝ := fun j ↦
            if j = k₀ then w' k₀ else if j ∈ J' then x * u j else u j
          have hu₁ : ∀ j, 0 ≤ u₁ j := fun j ↦ by
            dsimp only [u₁]; split_ifs
            exacts [hw' k₀, mul_nonneg hx_pos.le (hu j), hu j]
          have hsum₁ : ∑ j ∈ J', w' j ≤ ∑ j ∈ J', u₁ j := by
            have heq : ∑ j ∈ J', u₁ j = ∑ j ∈ J', x * u j :=
              Finset.sum_congr rfl fun j hj ↦ by simp [u₁, (Finset.mem_erase.mp hj).1, hj]
            rw [heq, ← Finset.mul_sum]; dsimp only [x]; rw [div_mul_cancel₀ _ hsum_u_pos.ne']
          have hout₁ : ∀ j ∉ J', u₁ j ≤ w' j := fun j hj ↦ by
            by_cases hjk : j = k₀
            · subst hjk; simp [u₁]
            · simp only [u₁, ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
                ite_eq_right_iff.mpr fun h ↦ absurd h hj]
              exact hout_u j fun h ↦ hj (Finset.mem_erase.mpr ⟨hjk, h⟩)
          have hstr₁ : ∀ k ∈ J', teamOptRate μ S u₁ H P k < teamOptRate μ S w' H P k := fun k hk ↦
            lt_of_le_of_lt (teamOptRate_le_of_scaled_le hS hH hP hu hu₁ hx_pos hx_le
              (by simp [u₁, (Finset.mem_erase.mp hk).1, hk]) fun j _ ↦ by
                dsimp only [u₁]; split_ifs with hj0 _
                · subst hj0; exact (mul_le_of_le_one_left (hu j) hx_le).trans huk₀
                · exact le_rfl
                · exact mul_le_of_le_one_left (hu j) hx_le)
              (hstr_u k (Finset.mem_of_mem_erase hk))
          exact ih J'.card hcard' rfl hJ' hu₁ hw' hsum₁ hout₁ hstr₁
        · have hJ'_empty : J' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ'
          have hJ_sing : J = {k₀} := by
            ext j; simp only [Finset.mem_singleton]
            refine ⟨fun hj ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ hk₀⟩
            have : j ∈ J' := Finset.mem_erase.mpr ⟨hne, hj⟩
            rw [hJ'_empty] at this; exact Finset.notMem_empty j this
          rw [hJ_sing, Finset.sum_singleton, Finset.sum_singleton] at hsum_u
          have hle := teamOptRate_le_of_scaled_le (μ := μ) hS hH hP hu hw' one_pos le_rfl
            (by rw [one_mul]; exact le_antisymm hsum_u huk₀) fun j hj ↦ by
              rw [one_mul]; exact hout_u j (by rw [hJ_sing]; simpa using hj)
          exact not_lt_of_ge hle (hstr_u k₀ hk₀)
      by_cases hA : ∃ k₀ ∈ J, w k₀ ≤ w' k₀
      · exact hcaseA hw hsum hout hstrict hA
      · push Not at hA
        have hw_pos : ∀ k ∈ J, 0 < w k := fun k hk ↦ lt_trans (hw'_pos k hk) (hA k hk)
        obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_mem_eq_sup' hJ (fun k ↦ w' k / w k)
        set θ : ℝ := J.sup' hJ (fun k ↦ w' k / w k)
        have hθ_pos : 0 < θ := hmax ▸ div_pos (hw'_pos k₀ hk₀) (hw_pos k₀ hk₀)
        have hθ_le : θ ≤ 1 := hmax ▸ (div_le_one (hw_pos k₀ hk₀)).mpr (hA k₀ hk₀).le
        let u : Fin K → ℝ := fun j ↦ if j ∈ J then θ * w j else w j
        have hu : ∀ j, 0 ≤ u j := fun j ↦ by
          dsimp only [u]; split_ifs; exacts [mul_nonneg hθ_pos.le (hw j), hw j]
        have hsum_u : ∑ j ∈ J, w' j ≤ ∑ j ∈ J, u j := Finset.sum_le_sum fun j hj ↦ by
          simp only [u, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
          exact (div_le_iff₀ (hw_pos j hj)).mp (Finset.le_sup' (fun i ↦ w' i / w i) hj)
        have hout_u : ∀ j ∉ J, u j ≤ w' j := fun j hj ↦ by
          simp only [u, ite_eq_right_iff.mpr fun h ↦ absurd h hj]; exact hout j hj
        have hstr_u : ∀ k ∈ J, teamOptRate μ S u H P k < teamOptRate μ S w' H P k := fun k hk ↦
          lt_of_le_of_lt (teamOptRate_le_of_scaled_le hS hH hP hw hu hθ_pos hθ_le
            (by simp [u, hk]) fun j _ ↦ by
              dsimp only [u]; split_ifs; exacts [le_rfl, mul_le_of_le_one_left (hw j) hθ_le])
            (hstrict k hk)
        exact hcaseA hu hsum_u hout_u hstr_u ⟨k₀, hk₀, by
          simp only [u, ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h, hmax,
            div_mul_cancel₀ _ (hw_pos k₀ hk₀).ne', le_rfl]⟩
  intro J hJ w w' hw hw' hsum hout; exact hind J.card rfl hJ hw hw' hsum hout

end SubsetWeightMorphing

/-! ### 4. Semicontinuity and Continuity of Optimal MSE and Rates -/

section ContinuityAndSemicontinuity

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
variable {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]

private lemma continuousOn_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {S : Set X} (f : ι → X → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x :=
  continuousOn_univ.mp (continuousOn_sum_finset s f fun i hi ↦ (hf i hi).continuousOn)

private lemma integrable_mseIntegrand_of_hasFiniteMSE {μ : Measure Ω}
    {w : Fin K → ℝ} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht_meas : ∀ l, AEStronglyMeasurable (t l) μ) (hmse : HasFiniteMSE μ w H P k t) :
    Integrable (mseIntegrand w H P k t) μ :=
  (lintegral_ofReal_ne_top_iff_integrable (aestronglyMeasurable_mseIntegrand hH P ht_meas k)
    (Eventually.of_forall fun ω ↦ by
      rw [mseIntegrand_def]
      exact add_nonneg (sq_nonneg _) (div_nonneg (precoderNormSq_nonneg t ω) hP.le))).mp
    (by have h := hmse; rw [hasFiniteMSE_def, mseENNReal_def] at h; exact h.ne)

private lemma mseObjective_eq_integral_of_integrable {μ : Measure Ω}
    {w : Fin K → ℝ} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ} (hP : 0 < P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (hint : Integrable (mseIntegrand w H P k t) μ) :
    mseObjective μ w H P k t = ∫ ω, mseIntegrand w H P k t ω ∂μ := by
  have hnn : ∀ ω, 0 ≤ mseIntegrand w H P k t ω := fun ω ↦ by
    rw [mseIntegrand_def]
    exact add_nonneg (sq_nonneg _) (div_nonneg (precoderNormSq_nonneg t ω) hP.le)
  rw [mseObjective_def, mseENNReal_def,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

/-- For any fixed team precoder `t` with `HasAllGainsL2`, the map `w ↦ mseObjective μ w H P k t`
is continuous on the nonnegative orthant `{ w | ∀ j, 0 ≤ w j }`. -/
theorem continuousOn_mseObjective_of_hasAllGainsL2 {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t)
    (hg : HasAllGainsL2 μ H t) :
    ContinuousOn (fun w : Fin K → ℝ ↦ mseObjective μ w H P k t)
      { w : Fin K → ℝ | ∀ j, 0 ≤ w j } := by
  let f : (Fin K → ℝ) → ℝ := fun w ↦
    (w k * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2 +
      (w k * complexVar μ (effectiveGain H k t) +
        (∑ j ∈ Finset.univ.erase k, w j * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ) +
        P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ)) -
      2 * Real.sqrt (w k) * (∫ ω, effectiveGain H k t ω ∂μ).re + 1
  have hf_cont : Continuous f := by
    refine (((((continuous_apply k).mul continuous_const).add
      ((((continuous_apply k).mul continuous_const).add
        (continuous_sum_finset _ _ fun j _ ↦ (continuous_apply j).mul continuous_const)).add
        continuous_const)).sub
      ((continuous_const.mul (Real.continuous_sqrt.comp (continuous_apply k))).mul
        continuous_const)).add continuous_const)
  refine hf_cont.continuousOn.congr fun w hw ↦ ?_
  simpa [f] using (mseObjective_smul_formula hH hw hP k ht
    (fun j _ ↦ (hasAllGainsL2_def μ H t ▸ hg) j) 1).2

/-- Upper semicontinuity of `teamOptMSE` at any nonnegative `w₀` whose optimizer satisfies
`HasAllGainsL2`. -/
theorem teamOptMSE_upper_semicont_at_of_hasAllGainsL2 {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) {w₀ : Fin K → ℝ} (hw₀ : ∀ j, 0 ≤ w₀ j)
    (hL2 : HasAllGainsL2 μ H (teamOptPrecoder μ S w₀ H P k)) :
    ∀ ε > 0, ∀ᶠ w in 𝓝[{ w : Fin K → ℝ | ∀ j, 0 ≤ w j }] w₀,
      teamOptMSE μ S w H P k ≤ teamOptMSE μ S w₀ H P k + ε := by
  intro ε hε; let t₀ := teamOptPrecoder μ S w₀ H P k
  have ht₀_tp := teamOptPrecoder_isTeamPrecoder (μ := μ) hS w₀ hH hP k
  have hev := (continuousOn_mseObjective_of_hasAllGainsL2 hH hP k ht₀_tp hL2 w₀ hw₀).eventually
    (Iio_mem_nhds (by linarith : mseObjective μ w₀ H P k t₀ < mseObjective μ w₀ H P k t₀ + ε))
  filter_upwards [hev, self_mem_nhdsWithin] with w hw_lt hw_nn
  have hfin : HasFiniteMSE μ w H P k t₀ := by
    simpa using (mseObjective_smul_formula hH hw_nn hP k ht₀_tp
      (fun j _ ↦ (hasAllGainsL2_def μ H t₀ ▸ hL2) j) 1).1
  exact (teamOptMSE_le hS hH hP ht₀_tp hfin).trans hw_lt.le

/-- Lower semicontinuity of `teamOptMSE` on the entire nonnegative orthant `{ w | ∀ j, 0 ≤ w j }`
under `HasFiniteFadingPower μ H`. -/
theorem teamOptMSE_lower_semicont_at {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_pow : HasFiniteFadingPower μ H)
    {P : ℝ} (hP : 0 < P) (k : Fin K) {w₀ : Fin K → ℝ} (hw₀ : ∀ j, 0 ≤ w₀ j) :
    ∀ ε > 0, ∀ᶠ w in 𝓝[{ w : Fin K → ℝ | ∀ j, 0 ≤ w j }] w₀,
      teamOptMSE μ S w₀ H P k - ε ≤ teamOptMSE μ S w H P k := by
  have hH : ∀ l, Measurable (H l) := (hasFiniteFadingPower_def μ H ▸ hH_pow).1
  have hH_L2 : ∀ l j n, MemLp (fun ω ↦ H l ω j n) 2 μ :=
    (hasFiniteFadingPower_def μ H ▸ hH_pow).2
  intro ε hε
  rcases eq_or_lt_of_le (hw₀ k) with hwk0 | hwk_pos
  · have hmse0 : teamOptMSE μ S w₀ H P k = 1 := by
      have hrate0 := teamOptRate_zero_weight (μ := μ) hS hw₀ hwk0.symm hH hP
      rw [teamOptRate_def, neg_eq_zero] at hrate0; by_contra hne
      linarith [Real.logb_neg (by norm_num : (1 : ℝ) < 2)
        (teamOptMSE_pos (μ := μ) hS w₀ hH hP k)
        (lt_of_le_of_ne (teamOptMSE_le_one (μ := μ) hS w₀ hH hP k) hne)]
    have hloc_L2 : ∀ l, MemLp (localChannelVec H l k) 2 μ := fun l ↦ by
      have hsm : AEStronglyMeasurable (localChannelVec H l k) μ := by
        rw [show localChannelVec H l k = fun ω ↦ WithLp.toLp 2 (fun n ↦ star (H l ω k n)) by
          ext ω n; simp]
        exact ((PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℂ)).measurable.comp
          (measurable_pi_iff.mpr fun n ↦ Complex.continuous_conj.measurable.comp
            ((hH l).eval_matrix (i := k) (j := n)))).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hsm,
        show (fun ω ↦ ‖localChannelVec H l k ω‖ ^ 2) = fun ω ↦ ∑ n : Fin N, ‖H l ω k n‖ ^ 2 by
          ext ω; rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun n _ ↦ by simp [localChannelVec_apply]]
      exact MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦
        (hH_L2 l k n).norm.integrable_sq
    set C : ℝ := ∑ l : Fin L, Real.sqrt (∫ ω, ‖localChannelVec H l k ω‖ ^ 2 ∂μ)
    have hcont_bd : Continuous fun w : Fin K → ℝ ↦ 2 * Real.sqrt (w k) * (C * Real.sqrt P) :=
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_apply k))).mul continuous_const
    have hev : ∀ᶠ w in 𝓝[{ w : Fin K → ℝ | ∀ j, 0 ≤ w j }] w₀,
        2 * Real.sqrt (w k) * (C * Real.sqrt P) < ε :=
      nhdsWithin_le_nhds (hcont_bd.continuousAt.eventually
        (Iio_mem_nhds (by simp [← hwk0, hε])))
    filter_upwards [hev, self_mem_nhdsWithin] with w hw_small hw_nn
    rw [hmse0]; let t := teamOptPrecoder μ S w H P k
    have ht_tp := teamOptPrecoder_isTeamPrecoder (μ := μ) hS w hH hP k
    have ht_fin := teamOptPrecoder_hasFiniteMSE (μ := μ) hS w hH hP k
    have ht_meas : ∀ l, AEStronglyMeasurable (t l) μ := fun l ↦
      (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht_tp l)).2.aestronglyMeasurable
    have hform := (mseObjective_smul_formula hH hw_nn hP k ht_tp
      (fun j hwj ↦ memLp_effectiveGain_of_hasFiniteMSE hH hP.le hwj ht_meas ht_fin) 1).2
    rw [one_smul, norm_one, one_pow, one_mul, one_mul] at hform
    have hpow_le : ∫ ω, precoderNormSq t ω ∂μ ≤ P := by
      have hint_mse := integrable_mseIntegrand_of_hasFiniteMSE hH hP k ht_meas ht_fin
      have hint_le : ∫ ω, mseIntegrand w H P k t ω ∂μ ≤ 1 := by
        rw [← mseObjective_eq_integral_of_integrable hP k hint_mse]
        exact teamOptMSE_le_one (μ := μ) hS w hH hP k
      refine (div_le_one hP).mp (by rw [← integral_div]; exact (integral_mono
        ((integrable_precoderNormSq ht_tp).div_const P) hint_mse fun ω ↦ by
          rw [mseIntegrand_def]; exact le_add_of_nonneg_left (sq_nonneg _)).trans hint_le)
    have hgain_bd : (∫ ω, effectiveGain H k t ω ∂μ).re ≤ C * Real.sqrt P := by
      have hint_g : Integrable (fun ω ↦ effectiveGain H k t ω) μ := by
        rw [show (fun ω ↦ effectiveGain H k t ω) =
            fun ω ↦ ∑ l : Fin L, inner ℂ (localChannelVec H l k ω) (t l ω) by
          ext ω; rw [effectiveGain_def]]
        exact MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦
          integrable_inner_memLp (hloc_L2 l)
            (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht_tp l)).2
      calc (∫ ω, effectiveGain H k t ω ∂μ).re
          ≤ ‖∫ ω, effectiveGain H k t ω ∂μ‖ := Complex.re_le_norm _
        _ ≤ ∫ ω, ‖effectiveGain H k t ω‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, ∑ l : Fin L, ‖localChannelVec H l k ω‖ * ‖t l ω‖ ∂μ := by
            refine integral_mono hint_g.norm
              (MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦
                (hloc_L2 l).norm.integrable_mul
                  (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht_tp l)).2.norm) fun ω ↦ ?_
            rw [effectiveGain_def]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ norm_inner_le_norm _ _)
        _ = ∑ l : Fin L, ∫ ω, ‖localChannelVec H l k ω‖ * ‖t l ω‖ ∂μ :=
            integral_finsetSum Finset.univ fun l _ ↦
              (hloc_L2 l).norm.integrable_mul
                (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht_tp l)).2.norm
        _ ≤ ∑ l : Fin L, Real.sqrt (∫ ω, ‖localChannelVec H l k ω‖ ^ 2 ∂μ) * Real.sqrt P := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have htl := (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht_tp l)).2
            have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
              Real.HolderConjugate.two_two
              (Eventually.of_forall fun ω ↦ norm_nonneg (localChannelVec H l k ω))
              (Eventually.of_forall fun ω ↦ norm_nonneg (t l ω))
              (by simpa using (hloc_L2 l).norm) (by simpa using htl.norm)
            simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
            have htl_le : ∫ ω, ‖t l ω‖ ^ 2 ∂μ ≤ P :=
              (integral_mono htl.norm.integrable_sq (integrable_precoderNormSq ht_tp) fun ω ↦ by
                rw [precoderNormSq_def]
                exact Finset.single_le_sum (f := fun i ↦ ‖t i ω‖ ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)).trans hpow_le
            exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htl_le)
              (Real.sqrt_nonneg _))
        _ = C * Real.sqrt P := by rw [← Finset.sum_mul]
    have hquad_nn : 0 ≤ w k * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2 +
        (w k * complexVar μ (effectiveGain H k t) +
          (∑ j ∈ Finset.univ.erase k, w j * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ) +
          P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ) :=
      add_nonneg (mul_nonneg (hw_nn k) (sq_nonneg _)) (add_nonneg (add_nonneg
        (mul_nonneg (hw_nn k) (complexVar_nonneg _ _))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nn j) (integral_nonneg fun _ ↦ sq_nonneg _)))
        (mul_nonneg (inv_nonneg.mpr hP.le) (integral_precoderNormSq_nonneg μ t)))
    rw [teamOptMSE_def, hform]
    have hbd2 :=
      mul_le_mul_of_nonneg_left hgain_bd (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (w k))
    linarith
  · set δ : ℝ := min (ε / 6) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_eps : (1 + δ) ^ 2 - 1 ≤ ε / 2 := by
      have h1 : δ ≤ ε / 6 := min_le_left _ _; have h2 : δ ≤ 1 / 2 := min_le_right _ _; nlinarith
    let Spos : Finset (Fin K) := Finset.univ.filter fun j ↦ 0 < w₀ j
    have hk_Spos : k ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hwk_pos⟩
    have h_ratio_all : ∀ᶠ w in 𝓝 w₀, ∀ j ∈ Spos, 0 < w j ∧ w₀ j / w j ≤ 1 + δ := by
      rw [eventually_all_finset]; intro j hj
      have hj_pos : 0 < w₀ j := (Finset.mem_filter.mp hj).2
      have hpos_ev :=
        ((continuous_apply j).continuousAt (x := w₀)).eventually (Ioi_mem_nhds hj_pos)
      have hdiv_cont : ContinuousAt (fun w : Fin K → ℝ ↦ w₀ j / w j) w₀ :=
        ContinuousAt.div (f := fun _ ↦ w₀ j) continuousAt_const
          (continuous_apply j).continuousAt hj_pos.ne'
      have hdiv_ev := hdiv_cont.eventually
        (Iio_mem_nhds (by rw [div_self hj_pos.ne']; linarith : w₀ j / w₀ j < 1 + δ))
      filter_upwards [hpos_ev, hdiv_ev] with w h1 h2; exact ⟨h1, h2.le⟩
    have h_err_ev : ∀ᶠ w in 𝓝 w₀,
        (1 + δ⁻¹) * (Real.sqrt (w₀ k / w k) - 1) ^ 2 < ε / 2 := by
      have hdiv_c : ContinuousAt (fun w : Fin K → ℝ ↦ w₀ k / w k) w₀ :=
        ContinuousAt.div (f := fun _ ↦ w₀ k) continuousAt_const
          (continuous_apply k).continuousAt hwk_pos.ne'
      have hcont_err : ContinuousAt
          (fun w : Fin K → ℝ ↦ (1 + δ⁻¹) * (Real.sqrt (w₀ k / w k) - 1) ^ 2) w₀ :=
        continuousAt_const.mul
          (((Real.continuous_sqrt.continuousAt.comp hdiv_c).sub continuousAt_const).pow 2)
      exact hcont_err.eventually (Iio_mem_nhds (by
        dsimp only
        rw [div_self hwk_pos.ne', Real.sqrt_one, sub_self, zero_pow (by norm_num), mul_zero]
        exact half_pos hε))
    filter_upwards [nhdsWithin_le_nhds h_ratio_all, nhdsWithin_le_nhds h_err_ev,
      self_mem_nhdsWithin] with w hw_rat hw_err hw_nn
    let t := teamOptPrecoder μ S w H P k
    have ht_tp := teamOptPrecoder_isTeamPrecoder (μ := μ) hS w hH hP k
    have ht_fin := teamOptPrecoder_hasFiniteMSE (μ := μ) hS w hH hP k
    have ht_meas : ∀ l, AEStronglyMeasurable (t l) μ := fun l ↦
      (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht_tp l)).2.aestronglyMeasurable
    have hwk_rat := hw_rat k hk_Spos; set r : ℝ := Real.sqrt (w₀ k / w k)
    have hr_sq : r ^ 2 = w₀ k / w k := Real.sq_sqrt (div_nonneg hwk_pos.le hwk_rat.1.le)
    have hr_sq_le : r ^ 2 ≤ 1 + δ := hr_sq.symm ▸ hwk_rat.2
    have hpt : ∀ ω, mseIntegrand w₀ H P k t ω ≤
        (1 + δ) ^ 2 * mseIntegrand w H P k t ω + (1 + δ⁻¹) * (r - 1) ^ 2 := by
      intro ω; rw [mseIntegrand_def, mseIntegrand_def]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsum_le : (∑ j : Fin K, ‖(matVec (weightSqrtMatrix w₀) (channelAction H t ω) -
            stdBasisVec K k) j‖ ^ 2) ≤
          (1 + δ) ^ 2 * (∑ j : Fin K, ‖(matVec (weightSqrtMatrix w) (channelAction H t ω) -
            stdBasisVec K k) j‖ ^ 2) + (1 + δ⁻¹) * (r - 1) ^ 2 := by
        rw [Finset.mul_sum]
        have hterm : ∀ j : Fin K,
            ‖(matVec (weightSqrtMatrix w₀) (channelAction H t ω) - stdBasisVec K k) j‖ ^ 2 ≤
              (1 + δ) ^ 2 * ‖(matVec (weightSqrtMatrix w) (channelAction H t ω) -
                stdBasisVec K k) j‖ ^ 2 + if j = k then (1 + δ⁻¹) * (r - 1) ^ 2 else 0 := by
          intro j
          simp only [PiLp.sub_apply, matVec_apply, weightSqrtMatrix_def, Matrix.diagonal_apply,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            channelAction_apply_eq_effectiveGain, stdBasisVec_apply]
          by_cases hjk : j = k
          · subst hjk; simp only [ite_true]; set z : ℂ := effectiveGain H j t ω
            have hmul_r : r * Real.sqrt (w j) = Real.sqrt (w₀ j) := by
              dsimp only [r]
              rw [← Real.sqrt_mul (div_nonneg hwk_pos.le hwk_rat.1.le),
                div_mul_cancel₀ _ hwk_rat.1.ne']
            have hmul_c : (r : ℂ) * (Real.sqrt (w j) : ℂ) = (Real.sqrt (w₀ j) : ℂ) := by
              exact_mod_cast hmul_r
            have hdecomp : (Real.sqrt (w₀ j) : ℂ) * z - 1 =
                (r : ℂ) * ((Real.sqrt (w j) : ℂ) * z - 1) + ((r - 1 : ℝ) : ℂ) := by
              push_cast; rw [← hmul_c]; ring
            rw [hdecomp]
            set a : ℝ := ‖(r : ℂ) * ((Real.sqrt (w j) : ℂ) * z - 1)‖
            set b : ℝ := ‖((r - 1 : ℝ) : ℂ)‖
            have htri : ‖(r : ℂ) * ((Real.sqrt (w j) : ℂ) * z - 1) + ((r - 1 : ℝ) : ℂ)‖ ^ 2 ≤
                (a + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
            have hyoung : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
              have hsd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ_pos.le
              have hmul1 : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 :=
                mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ_pos).ne'
              have hinv_sq : (Real.sqrt δ)⁻¹ ^ 2 = δ⁻¹ := by rw [inv_pow, hsd]
              nlinarith [sq_nonneg (Real.sqrt δ * a - (Real.sqrt δ)⁻¹ * b), hsd, hmul1, hinv_sq]
            have ha_sq : a ^ 2 = r ^ 2 * ‖(Real.sqrt (w j) : ℂ) * z - 1‖ ^ 2 := by
              dsimp only [a]
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
            have hb_sq : b ^ 2 = (r - 1) ^ 2 := by
              dsimp only [b]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
            have h1 : (1 + δ) * a ^ 2 ≤ (1 + δ) ^ 2 * ‖(Real.sqrt (w j) : ℂ) * z - 1‖ ^ 2 := by
              have h1d : (0 : ℝ) ≤ 1 + δ := by linarith
              rw [ha_sq, sq (1 + δ), mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hr_sq_le (sq_nonneg _)) h1d
            rw [hb_sq] at hyoung; linarith [htri.trans hyoung]
          · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, sub_zero, add_zero]
            rcases eq_or_lt_of_le (hw₀ j) with hw0j | hwposj
            · simp only [← hw0j, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, norm_zero,
                zero_pow (by norm_num : 2 ≠ 0)]; positivity
            · have hj_rat := hw_rat j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwposj⟩)
              simp only [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw₀ j),
                Real.sq_sqrt (hw_nn j)]
              have hratio : w₀ j ≤ (1 + δ) * w j := (div_le_iff₀ hj_rat.1).mp hj_rat.2
              have h1 : w₀ j ≤ (1 + δ) ^ 2 * w j :=
                hratio.trans (by nlinarith [hj_rat.1, hδ_pos])
              nlinarith [sq_nonneg ‖effectiveGain H j t ω‖]
        refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k]; simp
      have hpow_le : precoderNormSq t ω / P ≤ (1 + δ) ^ 2 * (precoderNormSq t ω / P) := by
        have hnn : 0 ≤ precoderNormSq t ω / P := div_nonneg (precoderNormSq_nonneg t ω) hP.le
        have h1le : (1 : ℝ) ≤ (1 + δ) ^ 2 := by nlinarith [hδ_pos]
        nlinarith [h1le, hnn]
      linarith
    have hint_w := integrable_mseIntegrand_of_hasFiniteMSE hH hP k ht_meas ht_fin
    have hnn0 : ∀ ω, 0 ≤ mseIntegrand w₀ H P k t ω := fun ω ↦ by
      rw [mseIntegrand_def]
      exact add_nonneg (sq_nonneg _) (div_nonneg (precoderNormSq_nonneg t ω) hP.le)
    have hint_w0 : Integrable (mseIntegrand w₀ H P k t) μ :=
      ((hint_w.const_mul ((1 + δ) ^ 2)).add
        (integrable_const ((1 + δ⁻¹) * (r - 1) ^ 2))).mono'
        (aestronglyMeasurable_mseIntegrand hH P ht_meas k)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hnn0 ω)]; exact hpt ω)
    have hfin0 : HasFiniteMSE μ w₀ H P k t := by
      rw [hasFiniteMSE_def, mseENNReal_def]
      exact ((lintegral_ofReal_ne_top_iff_integrable
        (aestronglyMeasurable_mseIntegrand hH P ht_meas k)
        (Eventually.of_forall hnn0)).mpr hint_w0).lt_top
    have hineq : teamOptMSE μ S w₀ H P k ≤
        (1 + δ) ^ 2 * teamOptMSE μ S w H P k + (1 + δ⁻¹) * (r - 1) ^ 2 := by
      calc teamOptMSE μ S w₀ H P k
          ≤ mseObjective μ w₀ H P k t := teamOptMSE_le hS hH hP ht_tp hfin0
        _ = ∫ ω, mseIntegrand w₀ H P k t ω ∂μ :=
            mseObjective_eq_integral_of_integrable hP k hint_w0
        _ ≤ ∫ ω, ((1 + δ) ^ 2 * mseIntegrand w H P k t ω + (1 + δ⁻¹) * (r - 1) ^ 2) ∂μ :=
            integral_mono hint_w0 ((hint_w.const_mul _).add (integrable_const _)) hpt
        _ = (1 + δ) ^ 2 * (∫ ω, mseIntegrand w H P k t ω ∂μ) + (1 + δ⁻¹) * (r - 1) ^ 2 := by
            rw [integral_add (hint_w.const_mul _) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ = (1 + δ) ^ 2 * teamOptMSE μ S w H P k + (1 + δ⁻¹) * (r - 1) ^ 2 := by
            rw [← mseObjective_eq_integral_of_integrable hP k hint_w]; rfl
    have hdiff : ((1 + δ) ^ 2 - 1) * teamOptMSE μ S w H P k ≤ ε / 2 := by
      have hnn : 0 ≤ (1 + δ) ^ 2 - 1 := by nlinarith [hδ_pos]
      nlinarith [teamOptMSE_le_one (μ := μ) hS w hH hP k, teamOptMSE_pos (μ := μ) hS w hH hP k]
    linarith

private lemma continuousWithinAt_teamOptMSE_of_hasAllGainsL2 {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_pow : HasFiniteFadingPower μ H)
    {P : ℝ} (hP : 0 < P) (k : Fin K) {w₀ : Fin K → ℝ} (hw₀ : ∀ j, 0 ≤ w₀ j)
    (hL2 : HasAllGainsL2 μ H (teamOptPrecoder μ S w₀ H P k)) :
    ContinuousWithinAt (fun w : Fin K → ℝ ↦ teamOptMSE μ S w H P k)
      { w : Fin K → ℝ | ∀ j, 0 ≤ w j } w₀ := by
  have hH : ∀ l, Measurable (H l) := (hasFiniteFadingPower_def μ H ▸ hH_pow).1
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [teamOptMSE_upper_semicont_at_of_hasAllGainsL2 (μ := μ) hS hH hP k hw₀
      hL2 (ε / 2) (half_pos hε),
    teamOptMSE_lower_semicont_at (μ := μ) hS hH_pow hP k hw₀ (ε / 2) (half_pos hε)] with w h1 h2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Continuity of `w ↦ teamOptMSE μ S w H P k` on `{ w | ∀ j, 0 < w j }`. -/
theorem continuousOn_teamOptMSE_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_pow : HasFiniteFadingPower μ H)
    {P : ℝ} (hP : 0 < P) (k : Fin K) :
    ContinuousOn (fun w : Fin K → ℝ ↦ teamOptMSE μ S w H P k)
      { w : Fin K → ℝ | ∀ j, 0 < w j } := fun _ hw₀ ↦
  (continuousWithinAt_teamOptMSE_of_hasAllGainsL2 hS hH_pow hP k (fun j ↦ (hw₀ j).le)
    (hasAllGainsL2_teamOptPrecoder_of_pos hS hw₀
      (hasFiniteFadingPower_def μ H ▸ hH_pow).1 hP k)).mono
    fun _ hw j ↦ (hw j).le

private lemma continuousWithinAt_teamOptRate_of_mse {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) {T : Set (Fin K → ℝ)} {w₀ : Fin K → ℝ}
    (hmse : ContinuousWithinAt (fun w : Fin K → ℝ ↦ teamOptMSE μ S w H P k) T w₀) :
    ContinuousWithinAt (fun w : Fin K → ℝ ↦ teamOptRate μ S w H P k) T w₀ := by
  have hlog : ContinuousAt (fun x : ℝ ↦ -Real.logb 2 x) (teamOptMSE μ S w₀ H P k) :=
    ((Real.continuousAt_log
      (teamOptMSE_pos (μ := μ) hS w₀ hH hP k).ne').div_const (Real.log 2)).neg
  simpa only [teamOptRate_def, Function.comp_def] using
    ContinuousAt.comp_continuousWithinAt (g := fun x : ℝ ↦ -Real.logb 2 x)
      (f := fun w ↦ teamOptMSE μ S w H P k) hlog hmse

/-- Continuity of `w ↦ teamOptRate μ S w H P k` on `{ w | ∀ j, 0 < w j }`. -/
theorem continuousOn_teamOptRate_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_pow : HasFiniteFadingPower μ H)
    {P : ℝ} (hP : 0 < P) (k : Fin K) :
    ContinuousOn (fun w : Fin K → ℝ ↦ teamOptRate μ S w H P k)
      { w : Fin K → ℝ | ∀ j, 0 < w j } := fun w₀ hw₀ ↦
  continuousWithinAt_teamOptRate_of_mse hS (hasFiniteFadingPower_def μ H ▸ hH_pow).1 hP k
    (continuousOn_teamOptMSE_pos hS hH_pow hP k w₀ hw₀)

/-- Continuity of `w ↦ teamOptRate μ S w H P k` on `{ w | ∀ j, 0 ≤ w j }` whenever every
optimizer satisfies `HasAllGainsL2`. -/
theorem continuousOn_teamOptRate_of_hasAllGainsL2 {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_pow : HasFiniteFadingPower μ H)
    {P : ℝ} (hP : 0 < P) (k : Fin K)
    (hL2 : ∀ w : Fin K → ℝ, (∀ j, 0 ≤ w j) → HasAllGainsL2 μ H (teamOptPrecoder μ S w H P k)) :
    ContinuousOn (fun w : Fin K → ℝ ↦ teamOptRate μ S w H P k)
      { w : Fin K → ℝ | ∀ j, 0 ≤ w j } := fun w₀ hw₀ ↦
  continuousWithinAt_teamOptRate_of_mse hS (hasFiniteFadingPower_def μ H ▸ hH_pow).1 hP k
    (continuousWithinAt_teamOptMSE_of_hasAllGainsL2 hS hH_pow hP k hw₀ (hL2 w₀ hw₀))

/-- Continuity of `w ↦ teamOptRate μ S w H P k` on `{ w | ∀ j, 0 ≤ w j }` under `Q ≺ B I` a.s. -/
theorem continuousOn_teamOptRate_of_ae_gram_posDef {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P B : ℝ} (hP : 0 < P) (hB : 0 < B)
    (hbound : ∀ᵐ ω ∂μ, ((B : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ) -
      fullGramMatrix H P ω).PosDef) (k : Fin K) :
    ContinuousOn (fun w : Fin K → ℝ ↦ teamOptRate μ S w H P k)
      { w : Fin K → ℝ | ∀ j, 0 ≤ w j } :=
  continuousOn_teamOptRate_of_hasAllGainsL2 hS
    (hasFiniteFadingPower_of_hasFiniteGramSecondMoment μ H hP
      (hasFiniteGramSecondMoment_of_ae_gram_posDef hH hP hB hbound)) hP k fun w _ ↦
    hasAllGainsL2_of_ae_gram_posDef hS hH hP hB hbound
      (teamOptPrecoder_isTeamPrecoder hS w hH hP k)

end ContinuityAndSemicontinuity

end Papers.arxiv_2104_15027
