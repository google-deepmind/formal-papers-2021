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

public import Papers.arxiv_2104_15027.Defs
public import Papers.arxiv_2104_15027.QuadraticTeams
public import Papers.arxiv_2104_15027.QuadraticTeamsOpt
public import Papers.arxiv_2104_15027.QuadraticTeamsBounds
public import Papers.arxiv_2104_15027.Duality

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Genuine-Carrier Counterexamples for Unqualified Statements

Concrete probability-space counterexamples under all standing assumptions (`0 < N < K`,
`HasIndependentTxRxSubmatrices`, `HasFiniteGramSecondMoment`) demonstrating the necessity of the
repaired side conditions in `DualityPower.lean`, `DualityBoundary.lean`, and
`QuadraticTeamsBounds.lean` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_15027.th_duality_WMSE_unqualified_negative_rate`
* `Papers.arxiv_2104_15027.th_duality_WMSE_unqualified_zero_precoder_power`
* `Papers.arxiv_2104_15027.th_quadratic_teams_new_unqualified_counterexample`

## Source correspondence

* `ms.tex` (`arXiv:2104.15027v2`):
  * Theorem 1 (`ms.tex:131-136`): unqualified `R ∈ ℝ^K` sign omission and
    unqualified sum-power equality `∑_l 𝔼[‖x_l‖^2] = P_{sum}` for vanishing optimal precoders.
  * Theorem 3 (`ms.tex:179-183`), Lemma 5 (`ms.tex:549-563`), and Lemma 1 (`ms.tex:187-194`):
    statement-level diagonal zig-zag counterexample exhibiting a nonzero finite-MSE stationary
    team precoder under `𝔼[‖Q‖_F^2] < ∞` alone (see `README.md`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2104_15027

/-! ### 1. Counterexamples for Unqualified `th:duality_WMSE` -/

section DualityCounterexamples

private lemma iIndepFun_dirac {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (ω₀ : Ω) {β : ι → Type*} [∀ i, MeasurableSpace (β i)] (f : ∀ i, Ω → β i) :
    iIndepFun f (Measure.dirac ω₀) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets _
  by_cases hall : ∀ i ∈ s, f i ω₀ ∈ sets i
  · have hmem : ω₀ ∈ ⋂ i ∈ s, f i ⁻¹' sets i := Set.mem_iInter₂.mpr fun i hi ↦ hall i hi
    have h1 : Measure.dirac ω₀ (⋂ i ∈ s, f i ⁻¹' sets i) = 1 := by
      rw [Measure.dirac_apply, Set.indicator_of_mem hmem]; rfl
    have h2 : ∏ i ∈ s, Measure.dirac ω₀ (f i ⁻¹' sets i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [Measure.dirac_apply, Set.indicator_of_mem (Set.mem_preimage.mpr (hall i hi))]; rfl
    rw [h1, h2]
  · push Not at hall
    obtain ⟨i₀, hi₀, hnot⟩ := hall
    have hnot_inter : ω₀ ∉ ⋂ i ∈ s, f i ⁻¹' sets i := fun h ↦
      hnot (Set.mem_iInter₂.mp h i₀ hi₀)
    have h1 : Measure.dirac ω₀ (⋂ i ∈ s, f i ⁻¹' sets i) = 0 := by
      rw [Measure.dirac_apply, Set.indicator_of_notMem hnot_inter]
    have hi₀_zero : Measure.dirac ω₀ (f i₀ ⁻¹' sets i₀) = 0 := by
      rw [Measure.dirac_apply, Set.indicator_of_notMem (Set.mem_preimage.not.mpr hnot)]
    have h2 : ∏ i ∈ s, Measure.dirac ω₀ (f i ⁻¹' sets i) = 0 :=
      Finset.prod_eq_zero hi₀ hi₀_zero
    rw [h1, h2]

/-- Unqualified negative-rate counterexample to Theorem 1 (`ms.tex:131-135`):
with `R = (-1, -1) ∈ ℝ^2` (omitting `R ≥ 0`), all standing assumptions
and `R_k ≤ -log₂(MSE_k)` hold, yet `R ∉ hardeningRateRegion`. -/
theorem th_duality_WMSE_unqualified_negative_rate :
    let μ : Measure PUnit.{1} := Measure.dirac ()
    let S : Fin 1 → PUnit.{1} → PUnit.{1} := fun _ _ ↦ ()
    let H : Fin 1 → PUnit.{1} → Matrix (Fin 2) (Fin 1) ℂ := fun _ _ ↦ Matrix.of ![![1], ![0]]
    let w : Fin 2 → ℝ := unitWeights 2
    let Psum : ℝ := 2
    let t : Fin 2 → Fin 1 → PUnit.{1} → EuclideanSpace ℂ (Fin 1) := fun _ ↦ 0
    let R : Fin 2 → ℝ := fun _ ↦ -1
    IsProbabilityMeasure μ ∧
      (0 < 1 ∧ 1 < 2) ∧
      HasIndependentTxRxSubmatrices μ H ∧
      HasFiniteGramSecondMoment μ H (perUserPower Psum 2) ∧
      (∀ k, IsTeamPrecoder μ S (t k)) ∧
      w ∈ weightSimplex 2 ∧
      0 < Psum ∧
      (∀ k, R k ≤ -Real.logb 2 (mseObjective μ w H (perUserPower Psum 2) k (t k))) ∧
      R ∉ hardeningRateRegion μ S H Psum := by
  intro μ S H w Psum t R
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hind : HasIndependentTxRxSubmatrices μ H := by
    rw [hasIndependentTxRxSubmatrices_def]
    exact iIndepFun_dirac () _
  have hQ : HasFiniteGramSecondMoment μ H (perUserPower Psum 2) := by
    rw [hasFiniteGramSecondMoment_def]
    refine ⟨fun _ ↦ measurable_const, ?_⟩
    simp [μ]
  have ht : ∀ k, IsTeamPrecoder μ S (t k) := fun _ ↦ isTeamPrecoder_zero μ S
  have hw : w ∈ weightSimplex 2 := by
    rw [mem_weightSimplex_iff]
    refine ⟨fun _ ↦ by norm_num [w], ?_⟩
    simp [w]
  have hPsum : (0 : ℝ) < Psum := by norm_num [Psum]
  have hR_le : ∀ k,
      R k ≤ -Real.logb 2 (mseObjective μ w H (perUserPower Psum 2) k (t k)) := by
    intro k
    have hmse : mseObjective μ w H (perUserPower Psum 2) k (t k) = 1 := by
      rw [mseObjective_def, mseENNReal_def]
      simp [μ, mseIntegrand_def, t]
    rw [hmse, Real.logb_one, neg_zero]
    norm_num [R]
  have hR_not : R ∉ hardeningRateRegion μ S H Psum := by
    rw [hardeningRateRegion_def]
    rintro ⟨hnn, _⟩
    have h0 := hnn 0
    norm_num [R] at h0
  exact ⟨hprob, by omega, hind, hQ, ht, hw, hPsum, hR_le, hR_not⟩

/-- Unqualified zero-precoder power-equality counterexample to Theorem 1 (`ms.tex:131-136`):
when `H = 0`, the unique team-optimal precoders are `t_k = 0`,
achieving `R_k = -log₂(MSE_k(t_k)) = 0`, yet no nonnegative power allocation achieves
`avgTransmitPower μ t p = Psum`. -/
theorem th_duality_WMSE_unqualified_zero_precoder_power :
    let μ : Measure PUnit.{1} := Measure.dirac ()
    let S : Fin 1 → PUnit.{1} → PUnit.{1} := fun _ _ ↦ ()
    let H : Fin 1 → PUnit.{1} → Matrix (Fin 2) (Fin 1) ℂ := fun _ _ ↦ 0
    let w : Fin 2 → ℝ := unitWeights 2
    let Psum : ℝ := 2
    let t : Fin 2 → Fin 1 → PUnit.{1} → EuclideanSpace ℂ (Fin 1) := fun _ ↦ 0
    let R : Fin 2 → ℝ := fun _ ↦ 0
    IsProbabilityMeasure μ ∧
      (0 < 1 ∧ 1 < 2) ∧
      HasIndependentTxRxSubmatrices μ H ∧
      HasFiniteGramSecondMoment μ H (perUserPower Psum 2) ∧
      w ∈ weightSimplex 2 ∧
      0 < Psum ∧
      (∀ k, IsTeamOptimal μ S w H (perUserPower Psum 2) k (t k)) ∧
      (∀ k, R k = -Real.logb 2 (mseObjective μ w H (perUserPower Psum 2) k (t k))) ∧
      (∀ p : Fin 2 → ℝ, (∀ k, 0 ≤ p k) → avgTransmitPower μ t p ≠ Psum) := by
  intro μ S H w Psum t R
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hind : HasIndependentTxRxSubmatrices μ H := by
    rw [hasIndependentTxRxSubmatrices_def]
    exact iIndepFun_dirac () _
  have hQ : HasFiniteGramSecondMoment μ H (perUserPower Psum 2) := by
    rw [hasFiniteGramSecondMoment_def]
    refine ⟨fun _ ↦ measurable_const, ?_⟩
    simp [μ]
  have hw : w ∈ weightSimplex 2 := by
    rw [mem_weightSimplex_iff]
    refine ⟨fun _ ↦ by norm_num [w], ?_⟩
    simp [w]
  have hPsum : (0 : ℝ) < Psum := by norm_num [Psum]
  have hP : 0 < perUserPower Psum 2 := by rw [perUserPower_def]; norm_num [Psum]
  have hopt : ∀ k, IsTeamOptimal μ S w H (perUserPower Psum 2) k (t k) := by
    intro k
    rw [isTeamOptimal_def]
    refine ⟨isTeamPrecoder_zero μ S, ?_, fun t' _ ↦ ?_⟩
    · rw [hasFiniteMSE_def, mseENNReal_def]
      simp [μ, mseIntegrand_def, t]
    · rw [mseENNReal_def, mseENNReal_def]
      refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
      have hact : channelAction H t' ω = 0 := by
        rw [channelAction_def]
        exact Finset.sum_eq_zero fun l _ ↦ by simp [H]
      rw [mseIntegrand_def, mseIntegrand_def, hact]
      simp only [t, channelAction_zero, matVec_zero_right, zero_sub, norm_neg,
        norm_stdBasisVec, one_pow, precoderNormSq_zero, zero_div, add_zero,
        le_add_iff_nonneg_right]
      exact div_nonneg (precoderNormSq_nonneg t' ω) hP.le
  have hR_eq : ∀ k,
      R k = -Real.logb 2 (mseObjective μ w H (perUserPower Psum 2) k (t k)) := by
    intro k
    have hmse : mseObjective μ w H (perUserPower Psum 2) k (t k) = 1 := by
      rw [mseObjective_def, mseENNReal_def]
      simp [μ, mseIntegrand_def, t]
    simp [R, hmse]
  have hpow_ne : ∀ p : Fin 2 → ℝ, (∀ k, 0 ≤ p k) → avgTransmitPower μ t p ≠ Psum := by
    intro p _
    simp [avgTransmitPower_def, t, Psum]
  exact ⟨hprob, by omega, hind, hQ, hw, hPsum, hopt, hR_eq, hpow_ne⟩

end DualityCounterexamples

/-! ### 2. Statement-Level Counterexample for Unqualified `lem:sufficiency` and `lem:bound` -/

section QuadraticTeamsCounterexample

/-- Geometric probability measure on `ℕ` with point mass `2^{-(n+1)}` at `n`. -/
private noncomputable def geomProb : Measure ℕ :=
  Measure.count.withDensity fun n ↦ ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)

private lemma geomProb_univ : geomProb Set.univ = 1 := by
  rw [geomProb, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count]
  have hshift : (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) =
      (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun n ↦ pow_succ' _ n
  rw [hshift, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.sub_eq_of_eq_add (by simp)]
    rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
  rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]

private lemma isProbabilityMeasure_geomProb : IsProbabilityMeasure geomProb :=
  ⟨geomProb_univ⟩

private noncomputable def prodGeomProb : Measure (ℕ × ℕ) :=
  let _ : IsProbabilityMeasure geomProb := isProbabilityMeasure_geomProb
  geomProb.prod geomProb

private lemma isProbabilityMeasure_prodGeomProb : IsProbabilityMeasure prodGeomProb := by
  let _ : IsProbabilityMeasure geomProb := isProbabilityMeasure_geomProb
  change IsProbabilityMeasure (geomProb.prod geomProb)
  infer_instance

private lemma lintegral_prodGeomProb (f : ℕ × ℕ → ℝ≥0∞) :
    ∫⁻ p, f p ∂prodGeomProb =
      ∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) *
        ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * f (m, n) := by
  let _ : IsProbabilityMeasure geomProb := isProbabilityMeasure_geomProb
  change ∫⁻ p, f p ∂(geomProb.prod geomProb) = _
  rw [lintegral_prod f (Measurable.of_discrete.aemeasurable)]
  simp only [geomProb, lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete
    Measurable.of_discrete, lintegral_count, Pi.mul_apply]

private lemma lintegral_prodGeomProb_diag (g : ℕ → ℝ≥0∞) :
    ∫⁻ p : ℕ × ℕ, (if p.1 = p.2 then g p.1 else 0) ∂prodGeomProb =
      ∑' n : ℕ, ((4 : ℝ≥0∞)⁻¹) ^ (n + 1) * g n := by
  rw [lintegral_prodGeomProb]
  refine tsum_congr fun m ↦ ?_
  have hinner : (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * (if m = n then g m else 0)) =
      ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) * g m := by
    rw [tsum_eq_single m]
    · simp
    · intro n hn
      simp [Ne.symm hn]
  rw [hinner, ← mul_assoc, ← mul_pow]
  have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
    norm_num
  rw [h4]

private lemma pow_inv_mul_ofReal_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (n : ℕ) :
    (ENNReal.ofReal b)⁻¹ ^ n * ENNReal.ofReal (a ^ n) = ENNReal.ofReal ((a / b) ^ n) := by
  rw [ENNReal.ofReal_pow ha, ENNReal.ofReal_pow (div_nonneg ha hb.le), ← mul_pow,
    ENNReal.ofReal_div_of_pos hb, div_eq_mul_inv, mul_comm]

private lemma tsum_ofReal_pow_lt_top {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    (∑' n : ℕ, ENNReal.ofReal (c ^ n)) < ⊤ := by
  have heq : (fun n : ℕ ↦ ENNReal.ofReal (c ^ n)) = fun n ↦ (ENNReal.ofReal c) ^ n := by
    ext n; exact ENNReal.ofReal_pow hc0 n
  rw [heq, ENNReal.tsum_geometric]
  refine ENNReal.inv_lt_top.mpr (tsub_pos_of_lt ?_)
  exact (ENNReal.ofReal_lt_one).mpr hc1

private lemma tsum_ge_one_eq_top {c : ℝ≥0∞} (hc : 0 < c) {f : ℕ → ℝ≥0∞}
    (hf : ∀ n, c ≤ f n) : (∑' n : ℕ, f n) = ⊤ := by
  rw [eq_top_iff]
  have htop : (∑' _ : ℕ, c) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hc.ne'
  exact le_trans (le_of_eq htop.symm) (tsum_le_tsum hf)

private lemma hasIndependentTxRxSubmatrices_ce (h₁ h₂ : ℕ → ℝ) :
    let H : Fin 2 → ℕ × ℕ → Matrix (Fin 2) (Fin 1) ℂ := fun l p ↦
      if l = 0 then Matrix.of ![![(h₁ p.1 : ℂ)], ![0]]
      else Matrix.of ![![(h₂ p.2 : ℂ)], ![0]]
    HasIndependentTxRxSubmatrices prodGeomProb H := by
  intro H
  let _ : IsProbabilityMeasure geomProb := isProbabilityMeasure_geomProb
  let _ : IsProbabilityMeasure prodGeomProb := isProbabilityMeasure_prodGeomProb
  rw [hasIndependentTxRxSubmatrices_def, iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets _
  let F : Fin 2 × Fin 2 → ℕ × ℕ → Fin 1 → ℂ := fun q p n ↦ H q.1 p q.2 n
  change prodGeomProb (⋂ q ∈ s, F q ⁻¹' sets q) = ∏ q ∈ s, prodGeomProb (F q ⁻¹' sets q)
  have hconst01 : ∀ p : ℕ × ℕ, F (0, 1) p = 0 := fun p ↦ by ext n; fin_cases n; simp [F, H]
  have hconst11 : ∀ p : ℕ × ℕ, F (1, 1) p = 0 := fun p ↦ by ext n; fin_cases n; simp [F, H]
  have hF00 : ∀ m n : ℕ, F (0, 0) (m, n) = fun _ : Fin 1 ↦ (h₁ m : ℂ) := fun m n ↦ by
    ext j; fin_cases j; simp [F, H]
  have hF10 : ∀ m n : ℕ, F (1, 0) (m, n) = fun _ : Fin 1 ↦ (h₂ n : ℂ) := fun m n ↦ by
    ext j; fin_cases j; simp [F, H]
  let A : Set ℕ :=
    if (0, 0) ∈ s then { m : ℕ | (fun _ : Fin 1 ↦ (h₁ m : ℂ)) ∈ sets (0, 0) }
    else Set.univ
  let B : Set ℕ :=
    if (1, 0) ∈ s then { n : ℕ | (fun _ : Fin 1 ↦ (h₂ n : ℂ)) ∈ sets (1, 0) }
    else Set.univ
  by_cases hbad : ((0, 1) ∈ s ∧ (0 : Fin 1 → ℂ) ∉ sets (0, 1)) ∨
      ((1, 1) ∈ s ∧ (0 : Fin 1 → ℂ) ∉ sets (1, 1))
  · rcases hbad with ⟨hm, hnot⟩ | ⟨hm, hnot⟩
    · have hempty : (⋂ q ∈ s, F q ⁻¹' sets q) = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦
        hnot (by simpa [hconst01 p] using Set.mem_iInter₂.mp hp (0, 1) hm)
      have hpre : F (0, 1) ⁻¹' sets (0, 1) = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦
        hnot (by simpa [hconst01 p] using hp)
      rw [hempty, measure_empty, Finset.prod_eq_zero hm (by rw [hpre, measure_empty])]
    · have hempty : (⋂ q ∈ s, F q ⁻¹' sets q) = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦
        hnot (by simpa [hconst11 p] using Set.mem_iInter₂.mp hp (1, 1) hm)
      have hpre : F (1, 1) ⁻¹' sets (1, 1) = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦
        hnot (by simpa [hconst11 p] using hp)
      rw [hempty, measure_empty, Finset.prod_eq_zero hm (by rw [hpre, measure_empty])]
  · push Not at hbad
    have hinter : (⋂ q ∈ s, F q ⁻¹' sets q) = A ×ˢ B := by
      ext ⟨m, n⟩
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod]
      constructor
      · intro h
        constructor
        · by_cases h00 : (0, 0) ∈ s
          · simpa only [A, ite_eq_left_iff.mpr fun hc ↦ absurd h00 hc, Set.mem_ofPred_eq,
              ← hF00 m n] using h (0, 0) h00
          · simp [A, h00]
        · by_cases h10 : (1, 0) ∈ s
          · simpa only [B, ite_eq_left_iff.mpr fun hc ↦ absurd h10 hc, Set.mem_ofPred_eq,
              ← hF10 m n] using h (1, 0) h10
          · simp [B, h10]
      · rintro ⟨hmA, hnB⟩ ⟨l, k⟩ hlk
        fin_cases l <;> fin_cases k
        · change F (0, 0) (m, n) ∈ sets (0, 0)
          have h00 : (0, 0) ∈ s := hlk
          rw [hF00 m n]
          simpa only [A, ite_eq_left_iff.mpr fun hc ↦ absurd h00 hc, Set.mem_ofPred_eq] using hmA
        · change F (0, 1) (m, n) ∈ sets (0, 1)
          simpa [hconst01 (m, n)] using hbad.1 hlk
        · change F (1, 0) (m, n) ∈ sets (1, 0)
          have h10 : (1, 0) ∈ s := hlk
          rw [hF10 m n]
          simpa only [B, ite_eq_left_iff.mpr fun hc ↦ absurd h10 hc, Set.mem_ofPred_eq] using hnB
        · change F (1, 1) (m, n) ∈ sets (1, 1)
          simpa [hconst11 (m, n)] using hbad.2 hlk
    rw [hinter]
    have hprod_meas : prodGeomProb (A ×ˢ B) = geomProb A * geomProb B := by
      change (geomProb.prod geomProb) (A ×ˢ B) = _
      exact Measure.prod_prod A B
    rw [hprod_meas]
    have h00_eq : (if (0, 0) ∈ s then prodGeomProb (F (0, 0) ⁻¹' sets (0, 0)) else 1) =
        geomProb A := by
      by_cases h00 : (0, 0) ∈ s
      · simp only [ite_eq_left_iff.mpr fun hc ↦ absurd h00 hc, A]
        have hpre : F (0, 0) ⁻¹' sets (0, 0) =
            { m : ℕ | (fun _ : Fin 1 ↦ (h₁ m : ℂ)) ∈ sets (0, 0) } ×ˢ Set.univ := by
          ext ⟨m, n⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true,
            hF00 m n]
        rw [hpre]
        change (geomProb.prod geomProb) (_ ×ˢ Set.univ) = _
        rw [Measure.prod_prod, geomProb_univ, mul_one]
      · simp [h00, A]
    have h10_eq : (if (1, 0) ∈ s then prodGeomProb (F (1, 0) ⁻¹' sets (1, 0)) else 1) =
        geomProb B := by
      by_cases h10 : (1, 0) ∈ s
      · simp only [ite_eq_left_iff.mpr fun hc ↦ absurd h10 hc, B]
        have hpre : F (1, 0) ⁻¹' sets (1, 0) =
            Set.univ ×ˢ { n : ℕ | (fun _ : Fin 1 ↦ (h₂ n : ℂ)) ∈ sets (1, 0) } := by
          ext ⟨m, n⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, true_and,
            hF10 m n]
        rw [hpre]
        change (geomProb.prod geomProb) (Set.univ ×ˢ _) = _
        rw [Measure.prod_prod, geomProb_univ, one_mul]
      · simp [h10, B]
    have h01_eq : (if (0, 1) ∈ s then prodGeomProb (F (0, 1) ⁻¹' sets (0, 1)) else 1) = 1 := by
      by_cases h01 : (0, 1) ∈ s
      · simp only [ite_eq_left_iff.mpr fun hc ↦ absurd h01 hc]
        have hpre : F (0, 1) ⁻¹' sets (0, 1) = Set.univ := by
          ext p; simp [hconst01 p, hbad.1 h01]
        rw [hpre, measure_univ]
      · simp [h01]
    have h11_eq : (if (1, 1) ∈ s then prodGeomProb (F (1, 1) ⁻¹' sets (1, 1)) else 1) = 1 := by
      by_cases h11 : (1, 1) ∈ s
      · simp only [ite_eq_left_iff.mpr fun hc ↦ absurd h11 hc]
        have hpre : F (1, 1) ⁻¹' sets (1, 1) = Set.univ := by
          ext p; simp [hconst11 p, hbad.2 h11]
        rw [hpre, measure_univ]
      · simp [h11]
    have hprod_expand : (∏ q ∈ s, prodGeomProb (F q ⁻¹' sets q)) =
        ∏ q : Fin 2 × Fin 2, if q ∈ s then prodGeomProb (F q ⁻¹' sets q) else 1 := by
      rw [← Finset.prod_filter]
      congr 1; ext q; simp
    rw [hprod_expand, Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two,
      Fin.prod_univ_two, h00_eq, h01_eq, h10_eq, h11_eq, mul_one, mul_one]

private noncomputable def ceR : ℝ := 7 / 2
private noncomputable def ceS : ℝ := 15 / 8
private noncomputable def ceP (n : ℕ) : ℝ := (4 : ℝ)⁻¹ ^ (n + 1)
private noncomputable def ceA (j : ℕ) : ℝ := ceR ^ j
private noncomputable def ceY (n : ℕ) : ℝ := ceS ^ n

private noncomputable def ceE : ℕ → ℝ
  | 0 => ceP 0 * (ceY 0 ^ 2 + ceA 0 ^ 2)
  | n + 1 =>
    ceE n + (ceP n + ceP (n + 1)) * (ceA ((n + 1) / 2)) ^ 2 + ceP (n + 1) * ceY (n + 1) ^ 2

private noncomputable def ceF : ℕ → ℝ
  | 0 => 0
  | n + 1 => ceE n + (ceP n + ceP (n + 1)) * (ceA ((n + 1) / 2)) ^ 2

private lemma ceP_pos (n : ℕ) : 0 < ceP n := by unfold ceP; positivity
private lemma ceA_pos (j : ℕ) : 0 < ceA j := by unfold ceA ceR; positivity
private lemma ceY_pos (n : ℕ) : 0 < ceY n := by unfold ceY ceS; positivity

private lemma ceE_succ (n : ℕ) :
    ceE (n + 1) = ceF (n + 1) + ceP (n + 1) * ceY (n + 1) ^ 2 := rfl

private lemma ceE_pos (n : ℕ) : 0 < ceE n := by
  induction n with
  | zero =>
    unfold ceE ceP ceY ceA ceR ceS
    norm_num
  | succ n ih =>
    rw [ceE]
    have h1 : 0 ≤ (ceP n + ceP (n + 1)) * (ceA ((n + 1) / 2)) ^ 2 := by
      have := ceP_pos n; have := ceP_pos (n + 1); positivity
    have h2 : 0 ≤ ceP (n + 1) * ceY (n + 1) ^ 2 := by
      have := ceP_pos (n + 1); positivity
    linarith

private lemma ceF_succ_pos (n : ℕ) : 0 < ceF (n + 1) := by
  rw [ceF]
  have h1 : 0 < ceE n := ceE_pos n
  have h2 : 0 ≤ (ceP n + ceP (n + 1)) * (ceA ((n + 1) / 2)) ^ 2 := by
    have := ceP_pos n; have := ceP_pos (n + 1); positivity
  linarith

private lemma ceA_sq_le_pow (n : ℕ) : (ceA ((n + 1) / 2)) ^ 2 ≤ ceR ^ (n + 1) := by
  unfold ceA
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num [ceR]) (by omega)

private lemma ceE_le_upper (n : ℕ) :
    ceE n ≤ 12 - (35 / 4 : ℝ) * (7 / 8 : ℝ) ^ n - (64 / 31 : ℝ) * (225 / 256 : ℝ) ^ n := by
  induction n with
  | zero =>
    unfold ceE ceP ceY ceA ceR ceS
    norm_num
  | succ n ih =>
    rw [ceE]
    have h1 : (ceP n + ceP (n + 1)) * (ceA ((n + 1) / 2)) ^ 2 ≤
      (35 / 32 : ℝ) * (7 / 8 : ℝ) ^ n := by
      have hP : ceP n + ceP (n + 1) = (5 / 16 : ℝ) * ((4 : ℝ)⁻¹) ^ n := by
        unfold ceP
        rw [pow_succ', pow_succ', pow_succ']
        ring
      have hR : ceR ^ (n + 1) = (7 / 2 : ℝ) * (7 / 2 : ℝ) ^ n := by
        unfold ceR; rw [pow_succ']
      calc (ceP n + ceP (n + 1)) * (ceA ((n + 1) / 2)) ^ 2
          ≤ (ceP n + ceP (n + 1)) * ceR ^ (n + 1) :=
            mul_le_mul_of_nonneg_left (ceA_sq_le_pow n) (by linarith [ceP_pos n, ceP_pos (n + 1)])
        _ = (35 / 32 : ℝ) * (7 / 8 : ℝ) ^ n := by
            rw [hP, hR, show (7 / 8 : ℝ) = (4 : ℝ)⁻¹ * (7 / 2 : ℝ) by norm_num, mul_pow]
            ring
    have h2 : ceP (n + 1) * ceY (n + 1) ^ 2 ≤ (1 / 4 : ℝ) * (225 / 256 : ℝ) ^ n := by
      have heq : ceP (n + 1) * ceY (n + 1) ^ 2 = (1 / 4 : ℝ) * (225 / 256 : ℝ) ^ (n + 1) := by
        unfold ceP ceY ceS
        rw [pow_succ', ← pow_mul, mul_comm (n + 1) 2, pow_mul, mul_assoc, ← mul_pow]
        norm_num
      rw [heq, pow_succ']
      have hnn : 0 ≤ (225 / 256 : ℝ) ^ n := by positivity
      nlinarith
    have hstep :
        (12 - (35 / 4 : ℝ) * (7 / 8 : ℝ) ^ (n + 1) - (64 / 31 : ℝ) * (225 / 256 : ℝ) ^ (n + 1)) -
        (12 - (35 / 4 : ℝ) * (7 / 8 : ℝ) ^ n - (64 / 31 : ℝ) * (225 / 256 : ℝ) ^ n) =
        (35 / 32 : ℝ) * (7 / 8 : ℝ) ^ n + (1 / 4 : ℝ) * (225 / 256 : ℝ) ^ n := by
      rw [pow_succ', pow_succ']; ring
    linarith

private lemma ceE_le_twelve (n : ℕ) : ceE n ≤ 12 := by
  have h := ceE_le_upper n
  have h1 : 0 ≤ (35 / 4 : ℝ) * (7 / 8 : ℝ) ^ n := by positivity
  have h2 : 0 ≤ (64 / 31 : ℝ) * (225 / 256 : ℝ) ^ n := by positivity
  linarith

private lemma ceF_succ_le_twelve (n : ℕ) : ceF (n + 1) ≤ 12 := by
  have h := ceE_le_twelve (n + 1)
  rw [ceE_succ] at h
  have hnn : 0 ≤ ceP (n + 1) * ceY (n + 1) ^ 2 := by have := ceP_pos (n + 1); positivity
  linarith

private noncomputable def ceH1 : ℕ → ℝ
  | 0 => -(ceA 0) / ceY 0
  | n + 1 =>
    if n % 2 = 0 then ceE (n + 1) / (ceP (n + 1) * ceA ((n + 2) / 2) * ceY (n + 1))
    else -ceF (n + 1) / (ceP (n + 1) * ceA ((n + 2) / 2) * ceY (n + 1))

private noncomputable def ceH2 (n : ℕ) : ℝ :=
  if n % 2 = 0 then ceE n / (ceP n * ceA (n / 2) * ceY n)
  else -ceF n / (ceP n * ceA (n / 2) * ceY n)

private lemma ceH1_zero : ceH1 0 = -1 := by
  unfold ceH1 ceA ceY; norm_num

private lemma ceH1_odd (j : ℕ) :
    ceH1 (2 * j + 1) = ceE (2 * j + 1) / (ceP (2 * j + 1) * ceA (j + 1) * ceY (2 * j + 1)) := by
  have h1 : (2 * j) % 2 = 0 := by omega
  have h2 : (2 * j + 2) / 2 = j + 1 := by omega
  simp [ceH1, h1, h2]

private lemma ceH1_even_succ (j : ℕ) :
    ceH1 (2 * j + 2) = -ceF (2 * j + 2) / (ceP (2 * j + 2) * ceA (j + 1) * ceY (2 * j + 2)) := by
  have h2 : (2 * j + 1 + 2) / 2 = j + 1 := by omega
  change (if (2 * j + 1) % 2 = 0 then _ else _) = _
  simp [h2]

private lemma ceH2_even (j : ℕ) :
    ceH2 (2 * j) = ceE (2 * j) / (ceP (2 * j) * ceA j * ceY (2 * j)) := by
  have h1 : (2 * j) % 2 = 0 := by omega
  have h2 : (2 * j) / 2 = j := by omega
  simp [ceH2, h1, h2]

private lemma ceH2_odd (j : ℕ) :
    ceH2 (2 * j + 1) = -ceF (2 * j + 1) / (ceP (2 * j + 1) * ceA j * ceY (2 * j + 1)) := by
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp [ceH2, h2]

private lemma ce_channel_eq (k : ℕ) :
    ceH1 k * ceA ((k + 1) / 2) + ceH2 k * ceA (k / 2) = ceY k := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · cases j with
    | zero =>
      have h01 : (0 + 1) / 2 = 0 := rfl
      have h20 : ceH2 0 = ceE 0 / (ceP 0 * ceA 0 * ceY 0) := by
        simpa using ceH2_even 0
      simp only [mul_zero, h01, Nat.zero_div, ceH1_zero, h20]
      have hp := (ceP_pos 0).ne'
      have ha := (ceA_pos 0).ne'
      have hy := (ceY_pos 0).ne'
      rw [show ceE 0 = ceP 0 * (ceY 0 ^ 2 + ceA 0 ^ 2) from rfl]
      field_simp
      unfold ceA ceY; norm_num
    | succ j =>
      have hk : 2 * (j + 1) = 2 * j + 2 := by omega
      have h1 : (2 * j + 2 + 1) / 2 = j + 1 := by omega
      have h2 : (2 * j + 2) / 2 = j + 1 := by omega
      rw [hk, h1, h2, ceH1_even_succ, show 2 * j + 2 = 2 * (j + 1) by omega, ceH2_even,
        show 2 * (j + 1) = 2 * j + 2 by omega]
      have hp := (ceP_pos (2 * j + 2)).ne'
      have ha := (ceA_pos (j + 1)).ne'
      have hy := (ceY_pos (2 * j + 2)).ne'
      rw [show ceE (2 * j + 2) = ceF (2 * j + 2) + ceP (2 * j + 2) * ceY (2 * j + 2) ^ 2 from rfl]
      field_simp
      ring
  · have h1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    rw [h1, h2, ceH1_odd, ceH2_odd]
    have hp := (ceP_pos (2 * j + 1)).ne'
    have ha1 := (ceA_pos (j + 1)).ne'
    have ha0 := (ceA_pos j).ne'
    have hy := (ceY_pos (2 * j + 1)).ne'
    rw [show ceE (2 * j + 1) = ceF (2 * j + 1) + ceP (2 * j + 1) * ceY (2 * j + 1) ^ 2 from rfl]
    field_simp
    ring

private lemma ce_fiber1_zero : ceH1 0 * ceY 0 + ceA 0 = 0 := by
  rw [ceH1_zero]; unfold ceY ceA; norm_num

private lemma ce_fiber1_succ (j : ℕ) :
    ceP (2 * j + 1) * (ceH1 (2 * j + 1) * ceY (2 * j + 1) + ceA (j + 1)) +
      ceP (2 * j + 2) * (ceH1 (2 * j + 2) * ceY (2 * j + 2) + ceA (j + 1)) = 0 := by
  rw [ceH1_odd, ceH1_even_succ]
  have hp1 := (ceP_pos (2 * j + 1)).ne'
  have hp2 := (ceP_pos (2 * j + 2)).ne'
  have ha := (ceA_pos (j + 1)).ne'
  have hy1 := (ceY_pos (2 * j + 1)).ne'
  have hy2 := (ceY_pos (2 * j + 2)).ne'
  have hF : ceF (2 * j + 2) =
      ceE (2 * j + 1) + (ceP (2 * j + 1) + ceP (2 * j + 2)) * ceA (j + 1) ^ 2 := by
    have hd : (2 * j + 2) / 2 = j + 1 := by omega
    change ceE (2 * j + 1) + (ceP (2 * j + 1) + ceP (2 * j + 2)) * (ceA ((2 * j + 2) / 2)) ^ 2 = _
    rw [hd]
  rw [hF]
  field_simp
  ring

private lemma ce_fiber2 (j : ℕ) :
    ceP (2 * j) * (ceH2 (2 * j) * ceY (2 * j) + ceA j) +
      ceP (2 * j + 1) * (ceH2 (2 * j + 1) * ceY (2 * j + 1) + ceA j) = 0 := by
  rw [ceH2_even, ceH2_odd]
  have hp0 := (ceP_pos (2 * j)).ne'
  have hp1 := (ceP_pos (2 * j + 1)).ne'
  have ha := (ceA_pos j).ne'
  have hy0 := (ceY_pos (2 * j)).ne'
  have hy1 := (ceY_pos (2 * j + 1)).ne'
  have hF : ceF (2 * j + 1) =
      ceE (2 * j) + (ceP (2 * j) + ceP (2 * j + 1)) * ceA j ^ 2 := by
    have hd : (2 * j + 1) / 2 = j := by omega
    change ceE (2 * j) + (ceP (2 * j) + ceP (2 * j + 1)) * (ceA ((2 * j + 1) / 2)) ^ 2 = _
    rw [hd]
  rw [hF]
  field_simp
  ring

private lemma ce_denom_inv_le (k : ℕ) :
    12 / (ceP k * ceA (k / 2) * ceY k) ≤ 103 * (2048 / 1575 : ℝ) ^ (k / 2) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hd : (2 * j) / 2 = j := by omega
    rw [hd]
    have heq : 12 / (ceP (2 * j) * ceA j * ceY (2 * j)) = 48 * (2048 / 1575 : ℝ) ^ j := by
      unfold ceP ceA ceY ceR ceS
      rw [pow_succ', pow_mul, pow_mul, show ((4 : ℝ)⁻¹) ^ 2 = (1 / 16 : ℝ) by norm_num,
        show (15 / 8 : ℝ) ^ 2 = (225 / 64 : ℝ) by norm_num,
        show (4 : ℝ)⁻¹ * (1 / 16 : ℝ) ^ j * (7 / 2 : ℝ) ^ j * (225 / 64 : ℝ) ^ j =
          (1 / 4 : ℝ) * ((1 / 16 : ℝ) * (7 / 2 : ℝ) * (225 / 64 : ℝ)) ^ j by
            rw [mul_pow, mul_pow]; ring,
        show (1 / 16 : ℝ) * (7 / 2 : ℝ) * (225 / 64 : ℝ) = (1575 / 2048 : ℝ) by norm_num,
        div_eq_mul_inv, mul_inv, ← inv_pow]
      norm_num
      ring
    rw [heq]
    have hnn : 0 ≤ (2048 / 1575 : ℝ) ^ j := by positivity
    nlinarith
  · have hd : (2 * j + 1) / 2 = j := by omega
    rw [hd]
    have heq : 12 / (ceP (2 * j + 1) * ceA j * ceY (2 * j + 1)) =
        (512 / 5 : ℝ) * (2048 / 1575 : ℝ) ^ j := by
      unfold ceP ceA ceY ceR ceS
      rw [pow_succ', pow_succ', pow_succ', pow_mul, pow_mul,
        show ((4 : ℝ)⁻¹) ^ 2 = (1 / 16 : ℝ) by norm_num,
        show (15 / 8 : ℝ) ^ 2 = (225 / 64 : ℝ) by norm_num,
        show (4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹ * (1 / 16 : ℝ) ^ j) * (7 / 2 : ℝ) ^ j *
            ((15 / 8 : ℝ) * (225 / 64 : ℝ) ^ j) =
          (15 / 128 : ℝ) * ((1 / 16 : ℝ) * (7 / 2 : ℝ) * (225 / 64 : ℝ)) ^ j by
            rw [mul_pow, mul_pow]; ring,
        show (1 / 16 : ℝ) * (7 / 2 : ℝ) * (225 / 64 : ℝ) = (1575 / 2048 : ℝ) by norm_num,
        div_eq_mul_inv, mul_inv, ← inv_pow]
      norm_num
      ring
    rw [heq]
    have hnn : 0 ≤ (2048 / 1575 : ℝ) ^ j := by positivity
    nlinarith

private lemma abs_ceH1_le (k : ℕ) : |ceH1 k| ≤ 103 * (2048 / 1575 : ℝ) ^ (k / 2) := by
  cases k with
  | zero =>
    rw [ceH1_zero]
    norm_num
  | succ n =>
    have hpos : 0 < ceP (n + 1) * ceA ((n + 2) / 2) * ceY (n + 1) := by
      have := ceP_pos (n + 1); have := ceA_pos ((n + 2) / 2); have := ceY_pos (n + 1); positivity
    have hmono : ceP (n + 1) * ceA ((n + 1) / 2) * ceY (n + 1) ≤
        ceP (n + 1) * ceA ((n + 2) / 2) * ceY (n + 1) := by
      have ha : ceA ((n + 1) / 2) ≤ ceA ((n + 2) / 2) :=
        pow_le_pow_right₀ (by norm_num [ceR]) (by omega)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha (ceP_pos (n + 1)).le) (ceY_pos (n + 1)).le
    have hpos0 : 0 < ceP (n + 1) * ceA ((n + 1) / 2) * ceY (n + 1) := by
      have := ceP_pos (n + 1); have := ceA_pos ((n + 1) / 2); have := ceY_pos (n + 1); positivity
    have hbound : |ceH1 (n + 1)| ≤ 12 / (ceP (n + 1) * ceA ((n + 2) / 2) * ceY (n + 1)) := by
      dsimp only [ceH1]
      split_ifs
      · rw [abs_of_pos (div_pos (ceE_pos (n + 1)) hpos)]
        exact div_le_div_of_nonneg_right (ceE_le_twelve (n + 1)) hpos.le
      · rw [neg_div, abs_neg, abs_of_pos (div_pos (ceF_succ_pos n) hpos)]
        exact div_le_div_of_nonneg_right (ceF_succ_le_twelve n) hpos.le
    exact hbound.trans
      ((div_le_div_of_nonneg_left (by norm_num) hpos0 hmono).trans (ce_denom_inv_le (n + 1)))

private lemma abs_ceH2_le (k : ℕ) : |ceH2 k| ≤ 103 * (2048 / 1575 : ℝ) ^ (k / 2) := by
  have hpos : 0 < ceP k * ceA (k / 2) * ceY k := by
    have := ceP_pos k; have := ceA_pos (k / 2); have := ceY_pos k; positivity
  have hbound : |ceH2 k| ≤ 12 / (ceP k * ceA (k / 2) * ceY k) := by
    unfold ceH2
    split_ifs with hpar
    · rw [abs_of_pos (div_pos (ceE_pos k) hpos)]
      exact div_le_div_of_nonneg_right (ceE_le_twelve k) hpos.le
    · cases k with
      | zero => exact absurd rfl hpar
      | succ n =>
        rw [neg_div, abs_neg, abs_of_pos (div_pos (ceF_succ_pos n) hpos)]
        exact div_le_div_of_nonneg_right (ceF_succ_le_twelve n) hpos.le
  exact hbound.trans (ce_denom_inv_le k)

private lemma ceH_pow_four_le {h : ℕ → ℝ}
    (hh : ∀ k, |h k| ≤ 103 * (2048 / 1575 : ℝ) ^ (k / 2)) (k : ℕ) :
    h k ^ 4 ≤ 103 ^ 4 * ((2048 / 1575 : ℝ) ^ 2) ^ k := by
  have h4 : h k ^ 4 = |h k| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [h4]
  calc |h k| ^ 4
      ≤ (103 * (2048 / 1575 : ℝ) ^ (k / 2)) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) (hh k) 4
    _ = 103 ^ 4 * ((2048 / 1575 : ℝ) ^ 2) ^ (2 * (k / 2)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        congr 2; ring
    _ ≤ 103 ^ 4 * ((2048 / 1575 : ℝ) ^ 2) ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by omega)

private lemma geomProb_singleton (n : ℕ) :
    geomProb ({n} : Set ℕ) = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
  rw [geomProb, withDensity_apply _ (MeasurableSet.singleton n), lintegral_singleton]
  simp

private lemma prodGeomProb_singleton (m n : ℕ) :
    prodGeomProb ({(m, n)} : Set (ℕ × ℕ)) =
      ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) * ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
  let _ : IsProbabilityMeasure geomProb := isProbabilityMeasure_geomProb
  change (geomProb.prod geomProb) {(m, n)} = _
  rw [show ({(m, n)} : Set (ℕ × ℕ)) = ({m} : Set ℕ) ×ˢ ({n} : Set ℕ) by ext ⟨a, b⟩; simp,
    Measure.prod_prod, geomProb_singleton, geomProb_singleton]

private lemma prodGeomProb_real_diag (n : ℕ) :
    prodGeomProb.real ({(n, n)} : Set (ℕ × ℕ)) = ceP n := by
  rw [Measure.real, prodGeomProb_singleton, ← mul_pow]
  have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]; norm_num
  rw [h4, ENNReal.toReal_pow, show ((4 : ℝ≥0∞)⁻¹).toReal = (4 : ℝ)⁻¹ by norm_num]
  rfl

private lemma setIntegral_singleton_prodGeomProb {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℕ × ℕ → E) (p : ℕ × ℕ) :
    ∫ ω in ({p} : Set (ℕ × ℕ)), f ω ∂prodGeomProb = prodGeomProb.real {p} • f p := by
  rw [setIntegral_congr_fun (g := fun _ ↦ f p) (MeasurableSet.singleton p)
    (fun ω hω ↦ by rw [Set.mem_singleton_iff.mp hω]), setIntegral_const]

private lemma setIntegral_pair_prodGeomProb {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℕ × ℕ → E) {p₁ p₂ : ℕ × ℕ} (hne : p₁ ≠ p₂) :
    ∫ ω in ({p₁, p₂} : Set (ℕ × ℕ)), f ω ∂prodGeomProb =
      prodGeomProb.real {p₁} • f p₁ + prodGeomProb.real {p₂} • f p₂ := by
  let _ : IsProbabilityMeasure prodGeomProb := isProbabilityMeasure_prodGeomProb
  rw [show ({p₁, p₂} : Set (ℕ × ℕ)) = {p₁} ∪ {p₂} from Set.insert_eq p₁ {p₂},
    setIntegral_union (Set.disjoint_singleton.mpr hne) (MeasurableSet.singleton p₂)
      integrableOn_singleton integrableOn_singleton,
    setIntegral_singleton_prodGeomProb, setIntegral_singleton_prodGeomProb]

private lemma condExp_eq_zero_of_forall_fiber_integral_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (s : ℕ × ℕ → ℤ) {f : ℕ × ℕ → E}
    (hf : Integrable f prodGeomProb)
    (hfiber : ∀ z : ℤ, ∫ ω in s ⁻¹' {z}, f ω ∂prodGeomProb = 0) :
    MeasureTheory.condExp (infoSubfield s) prodGeomProb f =ᵐ[prodGeomProb] 0 := by
  let _ : IsProbabilityMeasure prodGeomProb := isProbabilityMeasure_prodGeomProb
  refine (ae_eq_condExp_of_forall_setIntegral_eq (infoSubfield_le Measurable.of_discrete) hf
    (fun _ _ _ ↦ integrableOn_zero) ?_ aestronglyMeasurable_zero).symm
  intro A hA _
  rw [infoSubfield_def] at hA
  obtain ⟨B, _, rfl⟩ := hA
  rw [integral_zero]
  have hU : s ⁻¹' B = ⋃ z : B, s ⁻¹' {z.1} := by
    ext p; simp
  rw [hU]
  have hsum := hasSum_integral_iUnion (μ := prodGeomProb) (f := f)
    (s := fun z : B ↦ s ⁻¹' {z.1})
    (fun _ ↦ MeasurableSet.of_discrete)
    (fun z₁ z₂ hne ↦ Set.disjoint_left.mpr fun p h1 h2 ↦
      hne (Subtype.ext (h1.symm.trans h2)))
    hf.integrableOn
  have hzero : (fun z : B ↦ ∫ ω in s ⁻¹' {z.1}, f ω ∂prodGeomProb) = 0 := by
    ext z; exact hfiber z.1
  rw [hzero] at hsum
  exact (hsum.unique hasSum_zero).symm

private def ceInfo : Fin 2 → ℕ × ℕ → ℤ
  | 0, (m, n) => if m = n then (((m + 1) / 2 : ℕ) : ℤ) else -1
  | 1, (m, n) => if m = n then ((m / 2 : ℕ) : ℤ) else -1

private noncomputable def ceChannel : Fin 2 → ℕ × ℕ → Matrix (Fin 2) (Fin 1) ℂ :=
  fun l p ↦
    if l = 0 then Matrix.of ![![(ceH1 p.1 : ℂ)], ![0]]
    else Matrix.of ![![(ceH2 p.2 : ℂ)], ![0]]

private noncomputable def cePrecoder : Fin 2 → ℕ × ℕ → EuclideanSpace ℂ (Fin 1)
  | 0, (m, n) => if m = n then WithLp.toLp 2 ![((ceA ((m + 1) / 2) : ℝ) : ℂ)] else 0
  | 1, (m, n) => if m = n then WithLp.toLp 2 ![((ceA (m / 2) : ℝ) : ℂ)] else 0

private lemma ceChannel_gram_second_moment :
    HasFiniteGramSecondMoment prodGeomProb ceChannel 1 := by
  let _ : IsProbabilityMeasure prodGeomProb := isProbabilityMeasure_prodGeomProb
  rw [hasFiniteGramSecondMoment_def]
  refine ⟨fun _ ↦ Measurable.of_discrete, ?_⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let c : ℝ := (2048 / 1575 : ℝ) ^ 2
  have hpt : ∀ p : ℕ × ℕ, frobeniusNormSq (fullGramMatrix ceChannel 1 p) ≤
      4 * 103 ^ 4 * c ^ p.1 + 4 * 103 ^ 4 * c ^ p.2 + 4 := by
    intro ⟨m, n⟩
    have hfrob : frobeniusNormSq (fullGramMatrix ceChannel 1 (m, n)) =
        (ceH1 m ^ 2 + 1) ^ 2 + 2 * (ceH1 m * ceH2 n) ^ 2 + (ceH2 n ^ 2 + 1) ^ 2 := by
      rw [frobeniusNormSq_def]
      simp_rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, fullGramMatrix_apply, gramBlock_def,
        Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, inv_one, Complex.ofReal_one, mul_one,
        Fin.isValue, ite_true, Fin.zero_ne_one, h10, ite_false]
      simp only [ceChannel, Fin.isValue, ite_true, h10, ite_false, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_zero, mul_zero, add_zero,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      have h1c : ∀ x : ℝ, ‖(x : ℂ) + 1‖ ^ 2 = (x + 1) ^ 2 := fun x ↦ by
        rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
      have h2c : ∀ x : ℝ, ‖(x : ℂ)‖ ^ 2 = x ^ 2 := fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [h1c, h1c, h2c, h2c]
      ring
    rw [hfrob]
    have h41 : ceH1 m ^ 4 ≤ 103 ^ 4 * c ^ m := ceH_pow_four_le abs_ceH1_le m
    have h42 : ceH2 n ^ 4 ≤ 103 ^ 4 * c ^ n := ceH_pow_four_le abs_ceH2_le n
    have hsq1 : (ceH1 m ^ 2 + 1) ^ 2 ≤ 2 * ceH1 m ^ 4 + 2 := by
      nlinarith [sq_nonneg (ceH1 m ^ 2 - 1)]
    have hsq2 : (ceH2 n ^ 2 + 1) ^ 2 ≤ 2 * ceH2 n ^ 4 + 2 := by
      nlinarith [sq_nonneg (ceH2 n ^ 2 - 1)]
    have hcross : 2 * (ceH1 m * ceH2 n) ^ 2 ≤ ceH1 m ^ 4 + ceH2 n ^ 4 := by
      nlinarith [sq_nonneg (ceH1 m ^ 2 - ceH2 n ^ 2)]
    dsimp only
    linarith [pow_nonneg (sq_nonneg (ceH1 m)) 2, pow_nonneg (sq_nonneg (ceH2 n)) 2]
  have hle : ∫⁻ p, ENNReal.ofReal (frobeniusNormSq (fullGramMatrix ceChannel 1 p)) ∂prodGeomProb ≤
      ∫⁻ p, (ENNReal.ofReal (4 * 103 ^ 4 * c ^ p.1) +
        ENNReal.ofReal (4 * 103 ^ 4 * c ^ p.2) + 4) ∂prodGeomProb :=
    lintegral_mono fun p ↦ by
      refine (ENNReal.ofReal_le_ofReal (hpt p)).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by norm_num),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_num
  refine hle.trans_lt ?_
  rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left Measurable.of_discrete]
  have h2sum : (∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) *
      ENNReal.ofReal (4 * 103 ^ 4 * c ^ m)) < ⊤ := by
    have hrewrite :
        (∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) * ENNReal.ofReal (4 * 103 ^ 4 * c ^ m)) =
          ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (4 * 103 ^ 4)) *
            ∑' m : ℕ, ENNReal.ofReal ((c / 2) ^ m) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [pow_succ', ENNReal.ofReal_mul (by norm_num)]
      have h2eq : (2 : ℝ≥0∞)⁻¹ = (ENNReal.ofReal 2)⁻¹ := by norm_num
      rw [show (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ m *
            (ENNReal.ofReal (4 * 103 ^ 4) * ENNReal.ofReal (c ^ m)) =
          ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (4 * 103 ^ 4)) *
            ((2 : ℝ≥0∞)⁻¹ ^ m * ENNReal.ofReal (c ^ m)) by ring]
      congr 1
      rw [h2eq, pow_inv_mul_ofReal_pow (by positivity) (by norm_num : (0 : ℝ) < 2)]
    rw [hrewrite]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
      (tsum_ofReal_pow_lt_top (by positivity) (by norm_num [c]))
  have hgeom1 : (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) = 1 := by
    simpa [geomProb, withDensity_apply _ MeasurableSet.univ, lintegral_count] using geomProb_univ
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [lintegral_prodGeomProb]
    simp_rw [ENNReal.tsum_mul_right, hgeom1, one_mul]
    exact h2sum
  · rw [lintegral_prodGeomProb]
    dsimp only
    rw [ENNReal.tsum_mul_right, hgeom1, one_mul]
    exact h2sum
  · simp [measure_univ]

private lemma cePrecoder_isTeamPrecoder : IsTeamPrecoder prodGeomProb ceInfo cePrecoder := by
  let _ : IsProbabilityMeasure prodGeomProb := isProbabilityMeasure_prodGeomProb
  rw [isTeamPrecoder_iff]
  intro l
  rw [isLocalPrecoder_iff]
  have hsm : StronglyMeasurable[infoSubfield (ceInfo l)] (cePrecoder l) := by
    let g : ℤ → EuclideanSpace ℂ (Fin 1) := fun z ↦
      if 0 ≤ z then WithLp.toLp 2 ![((ceA z.toNat : ℝ) : ℂ)] else 0
    have hcomp : cePrecoder l = g ∘ ceInfo l := by
      ext ⟨m, n⟩ j
      have hj : j = 0 := Subsingleton.elim j 0; subst hj
      fin_cases l <;> dsimp only <;> by_cases hmn : m = n
      · subst hmn
        simp only [cePrecoder, ceInfo, g, Function.comp_apply, ite_true, Nat.cast_nonneg,
          Int.toNat_natCast]
      · simp [cePrecoder, ceInfo, g, hmn]
      · subst hmn
        simp only [cePrecoder, ceInfo, g, Function.comp_apply, ite_true, Nat.cast_nonneg,
          Int.toNat_natCast]
      · simp [cePrecoder, ceInfo, g, hmn]
    rw [hcomp, infoSubfield_def]
    exact StronglyMeasurable.of_discrete.comp_measurable (comap_measurable (ceInfo l))
  refine ⟨hsm, ?_⟩
  rw [memLp_two_iff_integrable_sq_norm Measurable.of_discrete.aestronglyMeasurable,
    ← lintegral_ofReal_ne_top_iff_integrable Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have hle : (∫⁻ p, ENNReal.ofReal (‖cePrecoder l p‖ ^ 2) ∂prodGeomProb) ≤
      ∫⁻ p : ℕ × ℕ, (if p.1 = p.2 then ENNReal.ofReal (ceR * ceR ^ p.1) else 0)
        ∂prodGeomProb := by
    refine lintegral_mono fun ⟨m, n⟩ ↦ ?_
    by_cases hmn : m = n
    · subst hmn
      simp only [ite_true]
      refine ENNReal.ofReal_le_ofReal ?_
      fin_cases l <;> dsimp only
      · simp only [cePrecoder, ite_true, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
          Matrix.cons_val_zero, Complex.norm_real, Real.norm_of_nonneg (ceA_pos _).le]
        exact (ceA_sq_le_pow m).trans_eq (pow_succ' ceR m)
      · simp only [cePrecoder, ite_true, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
          Matrix.cons_val_zero, Complex.norm_real, Real.norm_of_nonneg (ceA_pos _).le]
        have h1 : (ceA (m / 2)) ^ 2 ≤ (ceA ((m + 1) / 2)) ^ 2 := by
          have ha : ceA (m / 2) ≤ ceA ((m + 1) / 2) :=
            pow_le_pow_right₀ (by norm_num [ceR]) (by omega)
          nlinarith [ceA_pos (m / 2)]
        exact h1.trans ((ceA_sq_le_pow m).trans_eq (pow_succ' ceR m))
    · fin_cases l <;> simp [cePrecoder, hmn]
  refine (hle.trans_lt ?_).ne
  rw [lintegral_prodGeomProb_diag (fun n ↦ ENNReal.ofReal (ceR * ceR ^ n))]
  have hrew : (∑' n : ℕ, ((4 : ℝ≥0∞)⁻¹) ^ (n + 1) * ENNReal.ofReal (ceR * ceR ^ n)) =
      ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ceR) * ∑' n : ℕ, ENNReal.ofReal ((ceR / 4) ^ n) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ', ENNReal.ofReal_mul (by norm_num [ceR])]
    have h4eq : (4 : ℝ≥0∞)⁻¹ = (ENNReal.ofReal 4)⁻¹ := by norm_num
    rw [show (4 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ ^ n * (ENNReal.ofReal ceR * ENNReal.ofReal (ceR ^ n)) =
        ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ceR) * ((4 : ℝ≥0∞)⁻¹ ^ n * ENNReal.ofReal (ceR ^ n))
        by ring]
    congr 1
    rw [h4eq, pow_inv_mul_ofReal_pow (by norm_num [ceR]) (by norm_num : (0 : ℝ) < 4)]
  rw [hrew]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
    (tsum_ofReal_pow_lt_top (by norm_num [ceR]) (by norm_num [ceR]))

private lemma ceChannel_channelAction (p : ℕ × ℕ) :
    channelAction ceChannel cePrecoder p =
      if p.1 = p.2 then WithLp.toLp 2 ![((ceY p.1 : ℝ) : ℂ), 0] else 0 := by
  rcases p with ⟨m, n⟩
  ext k
  fin_cases k
  · change channelAction ceChannel cePrecoder (m, n) 0 =
        (if m = n then WithLp.toLp 2 ![((ceY m : ℝ) : ℂ), 0] else 0) 0
    by_cases hmn : m = n
    · subst hmn
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [channelAction_def, Fin.sum_univ_two, WithLp.ofLp_add, Pi.add_apply, matVec_apply,
        Fin.sum_univ_one, ceChannel, cePrecoder, Fin.isValue, ite_true, h10, ite_false,
        Matrix.of_apply, Matrix.cons_val_zero, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      exact congrArg Complex.ofReal (ce_channel_eq m)
    · simp [channelAction_def, Fin.sum_univ_two, cePrecoder, hmn]
  · change channelAction ceChannel cePrecoder (m, n) 1 =
        (if m = n then WithLp.toLp 2 ![((ceY m : ℝ) : ℂ), 0] else 0) 1
    by_cases hmn : m = n
    · subst hmn
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [channelAction_def, Fin.sum_univ_two, ceChannel, cePrecoder, h10]
    · simp [channelAction_def, Fin.sum_univ_two, cePrecoder, hmn]

private lemma cePrecoder_hasFiniteMSE :
    HasFiniteMSE prodGeomProb (unitWeights 2) ceChannel 1 1 cePrecoder := by
  let _ : IsProbabilityMeasure prodGeomProb := isProbabilityMeasure_prodGeomProb
  rw [hasFiniteMSE_def, mseENNReal_def]
  have hpt : ∀ p : ℕ × ℕ, mseIntegrand (unitWeights 2) ceChannel 1 1 cePrecoder p ≤
      1 + (if p.1 = p.2 then (ceS ^ 2) ^ p.1 + 2 * ceR * ceR ^ p.1 else 0) := by
    intro ⟨m, n⟩
    rw [mseIntegrand_def, unitWeights_weightSqrtMatrix, matVec_one, ceChannel_channelAction,
      div_one]
    by_cases hmn : m = n
    · subst hmn
      simp only [ite_true]
      have h1 : ‖WithLp.toLp 2 ![((ceY m : ℝ) : ℂ), 0] - stdBasisVec 2 1‖ ^ 2 =
          (ceS ^ 2) ^ m + 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        simp only [PiLp.sub_apply, stdBasisVec_apply, Fin.isValue, h01, ite_false, ite_true,
          Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_sub, norm_neg, norm_one,
          one_pow, Complex.norm_real, Real.norm_of_nonneg (ceY_pos m).le]
        unfold ceY
        rw [← pow_mul, ← pow_mul, mul_comm]
      have h2 : precoderNormSq cePrecoder (m, m) ≤ 2 * ceR * ceR ^ m := by
        rw [precoderNormSq_def, Fin.sum_univ_two]
        simp only [cePrecoder, ite_true, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
          Matrix.cons_val_zero, Complex.norm_real, Real.norm_of_nonneg (ceA_pos _).le]
        have ha1 : (ceA ((m + 1) / 2)) ^ 2 ≤ ceR * ceR ^ m :=
          (ceA_sq_le_pow m).trans_eq (pow_succ' ceR m)
        have ha2 : (ceA (m / 2)) ^ 2 ≤ (ceA ((m + 1) / 2)) ^ 2 := by
          have ha : ceA (m / 2) ≤ ceA ((m + 1) / 2) :=
            pow_le_pow_right₀ (by norm_num [ceR]) (by omega)
          nlinarith [ceA_pos (m / 2)]
        linarith
      linarith
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hmn, zero_sub, norm_neg, norm_stdBasisVec,
        one_pow, add_zero]
      have h2 : precoderNormSq cePrecoder (m, n) = 0 := by
        rw [precoderNormSq_def, Fin.sum_univ_two]; simp [cePrecoder, hmn]
      linarith
  refine (lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (hpt p)).trans_lt ?_
  have hsplit : (fun p : ℕ × ℕ ↦
      ENNReal.ofReal (1 + if p.1 = p.2 then (ceS ^ 2) ^ p.1 + 2 * ceR * ceR ^ p.1 else 0)) =
      fun p ↦ 1 + (if p.1 = p.2 then ENNReal.ofReal ((ceS ^ 2) ^ p.1) else 0) +
        (if p.1 = p.2 then ENNReal.ofReal (2 * ceR * ceR ^ p.1) else 0) := by
    ext p
    by_cases hp : p.1 = p.2
    · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      rw [ENNReal.ofReal_add (by norm_num) (by unfold ceS ceR; positivity),
        ENNReal.ofReal_add (by unfold ceS; positivity) (by unfold ceR; positivity),
        ENNReal.ofReal_one, add_assoc]
    · simp [hp]
  rw [hsplit, lintegral_add_left Measurable.of_discrete, lintegral_add_left Measurable.of_discrete]
  have hs_lt : (∫⁻ p : ℕ × ℕ, (if p.1 = p.2 then ENNReal.ofReal ((ceS ^ 2) ^ p.1) else 0)
      ∂prodGeomProb) < ⊤ := by
    rw [lintegral_prodGeomProb_diag (fun n ↦ ENNReal.ofReal ((ceS ^ 2) ^ n))]
    have hrew : (∑' n : ℕ, ((4 : ℝ≥0∞)⁻¹) ^ (n + 1) * ENNReal.ofReal ((ceS ^ 2) ^ n)) =
        (4 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, ENNReal.ofReal ((ceS ^ 2 / 4) ^ n) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [pow_succ', mul_assoc]
      congr 1
      have h4eq : (4 : ℝ≥0∞)⁻¹ = (ENNReal.ofReal 4)⁻¹ := by norm_num
      rw [h4eq, pow_inv_mul_ofReal_pow (by unfold ceS; positivity) (by norm_num : (0 : ℝ) < 4)]
    rw [hrew]
    exact ENNReal.mul_lt_top (by simp)
      (tsum_ofReal_pow_lt_top (by unfold ceS; positivity) (by norm_num [ceS]))
  have hr_lt : (∫⁻ p : ℕ × ℕ, (if p.1 = p.2 then ENNReal.ofReal (2 * ceR * ceR ^ p.1) else 0)
      ∂prodGeomProb) < ⊤ := by
    rw [lintegral_prodGeomProb_diag (fun n ↦ ENNReal.ofReal (2 * ceR * ceR ^ n))]
    have hrew : (∑' n : ℕ, ((4 : ℝ≥0∞)⁻¹) ^ (n + 1) * ENNReal.ofReal (2 * ceR * ceR ^ n)) =
        ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * ceR)) * ∑' n : ℕ, ENNReal.ofReal ((ceR / 4) ^ n) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [pow_succ', ENNReal.ofReal_mul (by norm_num [ceR])]
      have h4eq : (4 : ℝ≥0∞)⁻¹ = (ENNReal.ofReal 4)⁻¹ := by norm_num
      rw [show (4 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ ^ n *
            (ENNReal.ofReal (2 * ceR) * ENNReal.ofReal (ceR ^ n)) =
          ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * ceR)) *
            ((4 : ℝ≥0∞)⁻¹ ^ n * ENNReal.ofReal (ceR ^ n)) by ring]
      congr 1
      rw [h4eq, pow_inv_mul_ofReal_pow (by norm_num [ceR]) (by norm_num : (0 : ℝ) < 4)]
    rw [hrew]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
      (tsum_ofReal_pow_lt_top (by norm_num [ceR]) (by norm_num [ceR]))
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨by simp [measure_univ], hs_lt⟩, hr_lt⟩

private lemma ceChannel_localChannelVec_one (l : Fin 2) (p : ℕ × ℕ) :
    localChannelVec ceChannel l 1 p = 0 := by
  ext i; fin_cases i; fin_cases l <;> simp [ceChannel]

private lemma cePrecoder_stationarityResidual_ae_zero (l : Fin 2) :
    stationarityResidual prodGeomProb ceInfo ceChannel 1 1 cePrecoder l =ᵐ[prodGeomProb] 0 := by
  let _ : IsProbabilityMeasure prodGeomProb := isProbabilityMeasure_prodGeomProb
  have hQ := ceChannel_gram_second_moment
  have ht := cePrecoder_isTeamPrecoder
  have hS : ∀ j, Measurable (ceInfo j) := fun _ ↦ Measurable.of_discrete
  let loc : ℕ × ℕ → EuclideanSpace ℂ (Fin 1) := fun p ↦
    ∑ j : Fin 2, matVec (gramBlock ceChannel 1 l j p) (cePrecoder j p)
  have hint_j : ∀ j : Fin 2,
      Integrable (fun p ↦ matVec (gramBlock ceChannel 1 l j p) (cePrecoder j p)) prodGeomProb :=
    fun j ↦ integrable_gramBlock_mul_precoder hS hQ ht l j
  have hloc_int : Integrable loc prodGeomProb :=
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_j j
  have hdiag_pull : MeasureTheory.condExp (infoSubfield (ceInfo l)) prodGeomProb
      (fun p ↦ matVec (gramBlock ceChannel 1 l l p) (cePrecoder l p)) =ᵐ[prodGeomProb]
      fun p ↦ matVec (condExpMatrix (infoSubfield (ceInfo l)) prodGeomProb
        (gramBlock ceChannel 1 l l) p) (cePrecoder l p) := by
    have hg := memLp_gramBlock_entry hQ l l 0 0
    have ht0_sm : StronglyMeasurable[infoSubfield (ceInfo l)] (fun p ↦ cePrecoder l p 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℂ) 0).comp_stronglyMeasurable (tp_sm ht l)
    have ht0_mem : MemLp (fun p ↦ cePrecoder l p 0) 2 prodGeomProb :=
      (tp_mem ht l).mono
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℂ) 0).comp_aestronglyMeasurable
          Measurable.of_discrete.aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ PiLp.norm_apply_le (cePrecoder l p) 0)
    have hpo := condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ) ht0_sm
      (hg.integrable_mul ht0_mem) (hg.integrable one_le_two) (m := infoSubfield (ceInfo l))
    let pr := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 1 ↦ ℂ) 0).restrictScalars ℝ
    filter_upwards [pr.comp_condExp_comm (hint_j l) (m :=
      infoSubfield (ceInfo l)), hpo] with p hp hq
    ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have hp' : MeasureTheory.condExp (infoSubfield (ceInfo l)) prodGeomProb
        (fun ω ↦ matVec (gramBlock ceChannel 1 l l ω) (cePrecoder l ω)) p 0 =
        MeasureTheory.condExp (infoSubfield (ceInfo l)) prodGeomProb
          (fun ω ↦ gramBlock ceChannel 1 l l ω 0 0 * cePrecoder l ω 0) p := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', pr, PiLp.proj_apply,
        matVec_apply, Fin.sum_univ_one] using hp
    simpa only [hp', matVec_apply, Fin.sum_univ_one, condExpMatrix_apply,
      ContinuousLinearMap.mul_apply'] using hq
  have hres_eq :
      stationarityResidual prodGeomProb ceInfo ceChannel 1 1 cePrecoder l =ᵐ[prodGeomProb]
        MeasureTheory.condExp (infoSubfield (ceInfo l)) prodGeomProb loc := by
    have hloc_split : loc = (fun p ↦ matVec (gramBlock ceChannel 1 l l p) (cePrecoder l p)) +
        fun p ↦ ∑ j ∈ Finset.univ.erase l,
          matVec (gramBlock ceChannel 1 l j p) (cePrecoder j p) := by
      funext p
      simp only [loc, Pi.add_apply]
      exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)).symm
    have hint_erase : Integrable (fun p ↦ ∑ j ∈ Finset.univ.erase l,
        matVec (gramBlock ceChannel 1 l j p) (cePrecoder j p)) prodGeomProb :=
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint_j j
    have hcf := condExp_finsetSum (s := Finset.univ.erase l) (fun j _ ↦ hint_j j)
      (infoSubfield (ceInfo l))
    have hsum_fn : (fun p ↦ ∑ j ∈ Finset.univ.erase l,
        matVec (gramBlock ceChannel 1 l j p) (cePrecoder j p)) =
        ∑ j ∈ Finset.univ.erase l,
          fun p ↦ matVec (gramBlock ceChannel 1 l j p) (cePrecoder j p) := by
      ext p; simp [Finset.sum_apply]
    rw [← hsum_fn] at hcf
    have hg0 : localChannelVec ceChannel l 1 = 0 := funext (ceChannel_localChannelVec_one l)
    rw [hloc_split]
    filter_upwards [condExp_add (hint_j l) hint_erase (infoSubfield (ceInfo l)), hcf,
      hdiag_pull] with p ha hf hd
    simp only [stationarityResidual_def, hg0, condExp_zero, Pi.zero_apply, sub_zero,
      Pi.add_apply, Finset.sum_apply] at ha hf ⊢
    rw [ha, hd, hf]
  refine hres_eq.trans ?_
  refine condExp_eq_zero_of_forall_fiber_integral_zero (ceInfo l) hloc_int fun z ↦ ?_
  have hloc_off : ∀ m n : ℕ, m ≠ n → loc (m, n) = 0 := fun m n hmn ↦ by
    simp [loc, Fin.sum_univ_two, cePrecoder, hmn]
  have hloc_diag0 : ∀ m : ℕ, l = 0 →
      loc (m, m) = WithLp.toLp 2 ![((ceH1 m * ceY m + ceA ((m + 1) / 2) : ℝ) : ℂ)] := fun m hl ↦ by
    subst hl
    ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [loc, Fin.sum_univ_two, WithLp.ofLp_add, Pi.add_apply, matVec_apply, Fin.sum_univ_one,
      gramBlock_diag, gramBlock_offDiag _ _ (Ne.symm h10), Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, inv_one,
      Complex.ofReal_one, mul_one, ceChannel, cePrecoder, Fin.isValue, ite_true, h10, ite_false,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    have hreal : (ceH1 m * ceH1 m + 1) * ceA ((m + 1) / 2) +
        ceH1 m * ceH2 m * ceA (m / 2) = ceH1 m * ceY m + ceA ((m + 1) / 2) := by
      rw [← ce_channel_eq m]; ring
    exact_mod_cast hreal
  have hloc_diag1 : ∀ m : ℕ, l = 1 →
      loc (m, m) = WithLp.toLp 2 ![((ceH2 m * ceY m + ceA (m / 2) : ℝ) : ℂ)] := fun m hl ↦ by
    subst hl
    ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [loc, Fin.sum_univ_two, WithLp.ofLp_add, Pi.add_apply, matVec_apply, Fin.sum_univ_one,
      gramBlock_diag, gramBlock_offDiag _ _ h10, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, inv_one,
      Complex.ofReal_one, mul_one, ceChannel, cePrecoder, Fin.isValue, ite_true, h10, ite_false,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    have hreal : ceH2 m * ceH1 m * ceA ((m + 1) / 2) +
        (ceH2 m * ceH2 m + 1) * ceA (m / 2) = ceH2 m * ceY m + ceA (m / 2) := by
      rw [← ce_channel_eq m]; ring
    exact_mod_cast hreal
  by_cases hz : z < 0
  · refine setIntegral_eq_zero_of_forall_eq_zero fun ⟨m, n⟩ hp ↦ ?_
    have hmn : m ≠ n := by
      intro h; subst h
      fin_cases l <;> dsimp only at hp
      · simp [ceInfo] at hp; omega
      · simp [ceInfo] at hp; omega
    exact hloc_off m n hmn
  · push Not at hz
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    fin_cases l
    · change ∫ ω in ceInfo 0 ⁻¹' {(k : ℤ)}, loc ω ∂prodGeomProb = 0
      cases k with
      | zero =>
        have hfib : ceInfo 0 ⁻¹' {(0 : ℤ)} = {((0 : ℕ), (0 : ℕ))} := by
          ext ⟨m, n⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff, ceInfo, Prod.mk.injEq]
          by_cases hmn : m = n
          · subst hmn; simp only [ite_true]; omega
          · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hmn]; omega
        rw [Nat.cast_zero, hfib, setIntegral_singleton_prodGeomProb, hloc_diag0 0 rfl]
        have h0 : ceH1 0 * ceY 0 + ceA ((0 + 1) / 2) = 0 := ce_fiber1_zero
        simp [h0]
      | succ j =>
        have hfib : ceInfo 0 ⁻¹' {((j + 1 : ℕ) : ℤ)} =
            {(2 * j + 1, 2 * j + 1), (2 * j + 2, 2 * j + 2)} := by
          ext ⟨m, n⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, ceInfo,
            Prod.mk.injEq]
          by_cases hmn : m = n
          · subst hmn; simp only [ite_true]; omega
          · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hmn]; omega
        have hne : ((2 * j + 1 : ℕ), (2 * j + 1 : ℕ)) ≠ (2 * j + 2, 2 * j + 2) := by
          intro h; have := congrArg Prod.fst h; omega
        rw [hfib, setIntegral_pair_prodGeomProb _ hne, prodGeomProb_real_diag,
          prodGeomProb_real_diag, hloc_diag0 (2 * j + 1) rfl, hloc_diag0 (2 * j + 2) rfl]
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        have hd1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
        have hd2 : (2 * j + 2 + 1) / 2 = j + 1 := by omega
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          Complex.real_smul, Matrix.cons_val_zero, hd1, hd2, ← Complex.ofReal_mul,
          ← Complex.ofReal_add, PiLp.zero_apply]
        rw [ce_fiber1_succ j, Complex.ofReal_zero]
    · change ∫ ω in ceInfo 1 ⁻¹' {(k : ℤ)}, loc ω ∂prodGeomProb = 0
      have hfib : ceInfo 1 ⁻¹' {((k : ℕ) : ℤ)} =
          {(2 * k, 2 * k), (2 * k + 1, 2 * k + 1)} := by
        ext ⟨m, n⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, ceInfo,
          Prod.mk.injEq]
        by_cases hmn : m = n
        · subst hmn; simp only [ite_true]; omega
        · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hmn]; omega
      have hne : ((2 * k : ℕ), (2 * k : ℕ)) ≠ (2 * k + 1, 2 * k + 1) := by
        intro h; have := congrArg Prod.fst h; omega
      rw [hfib, setIntegral_pair_prodGeomProb _ hne, prodGeomProb_real_diag,
        prodGeomProb_real_diag, hloc_diag1 (2 * k) rfl, hloc_diag1 (2 * k + 1) rfl]
      ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      have hd0 : (2 * k) / 2 = k := by omega
      have hd1 : (2 * k + 1) / 2 = k := by omega
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        Complex.real_smul, Matrix.cons_val_zero, hd0, hd1, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, PiLp.zero_apply]
      rw [ce_fiber2 k, Complex.ofReal_zero]

private lemma cePrecoder_stationarityResidual_isTeamPrecoder :
    IsTeamPrecoder prodGeomProb ceInfo
      (stationarityResidual prodGeomProb ceInfo ceChannel 1 1 cePrecoder) := by
  let _ : IsProbabilityMeasure prodGeomProb := isProbabilityMeasure_prodGeomProb
  rw [isTeamPrecoder_iff]
  intro l
  rw [isLocalPrecoder_iff]
  refine ⟨?_, MemLp.zero.ae_eq (cePrecoder_stationarityResidual_ae_zero l).symm⟩
  have h1 : StronglyMeasurable[infoSubfield (ceInfo l)]
      (fun p ↦ matVec (condExpMatrix (infoSubfield (ceInfo l)) prodGeomProb
        (gramBlock ceChannel 1 l l) p) (cePrecoder l p)) := by
    have h0 : StronglyMeasurable[infoSubfield (ceInfo l)]
        (fun p ↦ MeasureTheory.condExp (infoSubfield (ceInfo l)) prodGeomProb
          (fun ω ↦ gramBlock ceChannel 1 l l ω 0 0) p * cePrecoder l p 0) :=
      stronglyMeasurable_condExp.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℂ) 0).comp_stronglyMeasurable
          (tp_sm cePrecoder_isTeamPrecoder l))
    have hvec : (fun p ↦ matVec (condExpMatrix (infoSubfield (ceInfo l)) prodGeomProb
        (gramBlock ceChannel 1 l l) p) (cePrecoder l p)) =
        (fun z : ℂ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ z)) ∘
          fun p ↦ MeasureTheory.condExp (infoSubfield (ceInfo l)) prodGeomProb
            (fun ω ↦ gramBlock ceChannel 1 l l ω 0 0) p * cePrecoder l p 0 := by
      ext p i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      simp [matVec_apply, condExpMatrix_apply]
    rw [hvec]
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℂ)).comp
      (continuous_pi fun _ ↦ continuous_id)).comp_stronglyMeasurable h0
  have h2 : StronglyMeasurable[infoSubfield (ceInfo l)]
      (fun p ↦ ∑ j ∈ Finset.univ.erase l,
        MeasureTheory.condExp (infoSubfield (ceInfo l)) prodGeomProb
          (fun ω ↦ matVec (gramBlock ceChannel 1 l j ω) (cePrecoder j ω)) p) := by
    rw [show (fun p ↦ ∑ j ∈ Finset.univ.erase l,
        MeasureTheory.condExp (infoSubfield (ceInfo l)) prodGeomProb
          (fun ω ↦ matVec (gramBlock ceChannel 1 l j ω) (cePrecoder j ω)) p) =
        ∑ j ∈ Finset.univ.erase l, MeasureTheory.condExp (infoSubfield (ceInfo l)) prodGeomProb
          (fun ω ↦ matVec (gramBlock ceChannel 1 l j ω) (cePrecoder j ω)) from by
      ext p; simp [Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum _ fun _ _ ↦ stronglyMeasurable_condExp
  rw [show stationarityResidual prodGeomProb ceInfo ceChannel 1 1 cePrecoder l = fun p ↦
      matVec (condExpMatrix (infoSubfield (ceInfo l)) prodGeomProb
        (gramBlock ceChannel 1 l l) p) (cePrecoder l p) +
      (∑ j ∈ Finset.univ.erase l,
        MeasureTheory.condExp (infoSubfield (ceInfo l)) prodGeomProb
          (fun ω ↦ matVec (gramBlock ceChannel 1 l j ω) (cePrecoder j ω)) p) -
      MeasureTheory.condExp (infoSubfield (ceInfo l)) prodGeomProb
        (localChannelVec ceChannel l 1) p from
    funext (stationarityResidual_def prodGeomProb ceInfo ceChannel 1 1 cePrecoder l)]
  exact (h1.add h2).sub stronglyMeasurable_condExp

/-- Statement-level diagonal zig-zag counterexample refuting unqualified Lemma 5
(`lem:sufficiency`, `ms.tex:549-563`), stationary uniqueness in Theorem 3
(`th:quadratic_teams_new`, `ms.tex:179-183`), and both inequalities of Lemma 1
(`lem:bound`, `ms.tex:187-194`): under all standing assumptions (`0 < N < K`,
`HasIndependentTxRxSubmatrices`, `HasFiniteGramSecondMoment`), `t_star = 0` is uniquely
team-optimal (`MSE_1(0) = 1`), yet a nonzero finite-MSE team precoder `t ∈ 𝒯` satisfies both
`IsStationaryLinear` and `IsStationaryGradient` (so `z_1 = 0 ∈ 𝒯` a.e.), strictly violating
optimality, uniqueness, and both suboptimality bounds (see `README.md`). -/
theorem th_quadratic_teams_new_unqualified_counterexample :
    ∃ (μ : Measure (ℕ × ℕ)) (S : Fin 2 → ℕ × ℕ → ℤ)
      (H : Fin 2 → ℕ × ℕ → Matrix (Fin 2) (Fin 1) ℂ)
      (t_star t : Fin 2 → ℕ × ℕ → EuclideanSpace ℂ (Fin 1)),
      IsProbabilityMeasure μ ∧
        (0 < 1 ∧ 1 < 2) ∧
        (∀ l, Measurable (S l)) ∧
        HasIndependentTxRxSubmatrices μ H ∧
        HasFiniteGramSecondMoment μ H 1 ∧
        IsTeamOptimal μ S (unitWeights 2) H 1 1 t_star ∧
        IsStationaryLinear μ S H 1 1 t ∧
        IsStationaryGradient μ S H 1 1 t ∧
        ¬ IsTeamOptimal μ S (unitWeights 2) H 1 1 t ∧
        (¬ ∀ l, t l =ᵐ[μ] t_star l) ∧
        IsTeamPrecoder μ S (stationarityResidual μ S H 1 1 t) ∧
        weightedInvNormSq μ H 1 (stationarityResidual μ S H 1 1 t) <
          mseObjective μ (unitWeights 2) H 1 1 t -
            mseObjective μ (unitWeights 2) H 1 1 t_star ∧
        1 * ∑ l, ∫ ω, ‖stationarityResidual μ S H 1 1 t l ω‖ ^ 2 ∂μ <
          mseObjective μ (unitWeights 2) H 1 1 t -
            mseObjective μ (unitWeights 2) H 1 1 t_star := by
  refine ⟨prodGeomProb, ceInfo, ceChannel, 0, cePrecoder, ?_⟩
  let _ : IsProbabilityMeasure prodGeomProb := isProbabilityMeasure_prodGeomProb
  have hprob : IsProbabilityMeasure prodGeomProb := isProbabilityMeasure_prodGeomProb
  have hS : ∀ l, Measurable (ceInfo l) := fun _ ↦ Measurable.of_discrete
  have hind : HasIndependentTxRxSubmatrices prodGeomProb ceChannel :=
    hasIndependentTxRxSubmatrices_ce ceH1 ceH2
  have hQ : HasFiniteGramSecondMoment prodGeomProb ceChannel 1 := ceChannel_gram_second_moment
  have hmse0_enn : mseENNReal prodGeomProb (unitWeights 2) ceChannel 1 1 0 = 1 := by
    rw [mseENNReal_def]
    simp [mseIntegrand_def, measure_univ]
  have hmse0_obj : mseObjective prodGeomProb (unitWeights 2) ceChannel 1 1 0 = 1 := by
    rw [mseObjective_def, hmse0_enn, ENNReal.toReal_one]
  have hge1_pt : ∀ (t' : Fin 2 → ℕ × ℕ → EuclideanSpace ℂ (Fin 1)) (p : ℕ × ℕ),
      1 ≤ mseIntegrand (unitWeights 2) ceChannel 1 1 t' p := fun t' p ↦ by
    rw [mseIntegrand_def, unitWeights_weightSqrtMatrix, matVec_one, div_one]
    have h1 : 1 ≤ ‖channelAction ceChannel t' p - stdBasisVec 2 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hrow1 : channelAction ceChannel t' p 1 = 0 := by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp [channelAction_def, Fin.sum_univ_two, ceChannel, h10]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [PiLp.sub_apply, hrow1, stdBasisVec_apply, Fin.isValue, h01, ite_false, ite_true,
        sub_zero, zero_sub, norm_neg, norm_one, one_pow]
      linarith [sq_nonneg ‖channelAction ceChannel t' p 0‖]
    linarith [precoderNormSq_nonneg t' p]
  have hopt0 : IsTeamOptimal prodGeomProb ceInfo (unitWeights 2) ceChannel 1 1 0 := by
    rw [isTeamOptimal_def]
    refine ⟨isTeamPrecoder_zero prodGeomProb ceInfo, ?_, fun t' _ ↦ ?_⟩
    · rw [hasFiniteMSE_def, hmse0_enn]; simp
    · rw [hmse0_enn, mseENNReal_def]
      calc (1 : ℝ≥0∞) = ∫⁻ _ : ℕ × ℕ, (1 : ℝ≥0∞) ∂prodGeomProb := by simp [measure_univ]
        _ ≤ ∫⁻ p, ENNReal.ofReal (mseIntegrand (unitWeights 2) ceChannel 1 1 t' p) ∂prodGeomProb :=
            lintegral_mono fun p ↦
              (ENNReal.ofReal_one.symm ▸ ENNReal.ofReal_le_ofReal (hge1_pt t' p))
  have hstat_lin : IsStationaryLinear prodGeomProb ceInfo ceChannel 1 1 cePrecoder := by
    rw [isStationaryLinear_def]
    exact ⟨cePrecoder_isTeamPrecoder, cePrecoder_hasFiniteMSE,
      cePrecoder_stationarityResidual_ae_zero⟩
  have hH_fad : HasFiniteFadingPower prodGeomProb ceChannel :=
    hasFiniteFadingPower_of_hasFiniteGramSecondMoment prodGeomProb ceChannel (by norm_num) hQ
  have hstat_grad : IsStationaryGradient prodGeomProb ceInfo ceChannel 1 1 cePrecoder :=
    (isStationaryGradient_iff_isStationaryLinear hS hH_fad 1 cePrecoder).mpr hstat_lin
  have hmse_t_ge : (1 : ℝ≥0∞) + (4 : ℝ≥0∞)⁻¹ ≤
      mseENNReal prodGeomProb (unitWeights 2) ceChannel 1 1 cePrecoder := by
    rw [mseENNReal_def]
    have hpt : ∀ p : ℕ × ℕ,
        (1 : ℝ≥0∞) + Set.indicator ({((0 : ℕ), (0 : ℕ))} : Set (ℕ × ℕ)) (fun _ ↦ 1) p ≤
          ENNReal.ofReal (mseIntegrand (unitWeights 2) ceChannel 1 1 cePrecoder p) := by
      intro p
      by_cases hp : p = (0, 0)
      · subst hp
        simp only [Set.indicator_of_mem (Set.mem_singleton _)]
        rw [show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mseIntegrand_def, unitWeights_weightSqrtMatrix, matVec_one, ceChannel_channelAction,
          div_one]
        have h1 : 1 ≤ ‖WithLp.toLp 2 ![((ceY 0 : ℝ) : ℂ), 0] - stdBasisVec 2 1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          simp [h01, ceY]
        have h2 : 1 ≤ precoderNormSq cePrecoder (0, 0) := by
          rw [precoderNormSq_def, Fin.sum_univ_two]
          simp [cePrecoder, EuclideanSpace.norm_sq_eq, ceA]
        simp only [ite_true]
        linarith
      · simp only [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hp), add_zero]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hge1_pt cePrecoder p)
    calc (1 : ℝ≥0∞) + (4 : ℝ≥0∞)⁻¹
        = ∫⁻ p : ℕ × ℕ,
            ((1 : ℝ≥0∞) + Set.indicator ({((0 : ℕ), (0 : ℕ))} : Set (ℕ × ℕ)) (fun _ ↦ 1) p)
            ∂prodGeomProb := by
          rw [lintegral_add_left measurable_const,
            lintegral_indicator (MeasurableSet.singleton _)]
          simp only [lintegral_const, measure_univ, mul_one, Measure.restrict_apply_univ]
          rw [prodGeomProb_singleton]
          have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
            rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]; norm_num
          simp [h4]
      _ ≤ ∫⁻ p, ENNReal.ofReal (mseIntegrand (unitWeights 2) ceChannel 1 1 cePrecoder p)
            ∂prodGeomProb := lintegral_mono hpt
  have hmse_strict : (1 : ℝ≥0∞) <
      mseENNReal prodGeomProb (unitWeights 2) ceChannel 1 1 cePrecoder :=
    lt_of_lt_of_le (ENNReal.lt_add_right (by simp) (by simp)) hmse_t_ge
  have hnot_opt : ¬ IsTeamOptimal prodGeomProb ceInfo (unitWeights 2) ceChannel 1 1 cePrecoder := by
    rw [isTeamOptimal_def]
    rintro ⟨_, _, hmin⟩
    have hle := hmin 0 (isTeamPrecoder_zero prodGeomProb ceInfo)
    rw [hmse0_enn] at hle
    exact (not_le_of_gt hmse_strict) hle
  have hnot_ae : ¬ ∀ l, cePrecoder l =ᵐ[prodGeomProb] (0 : Fin 2 → ℕ × ℕ →
    EuclideanSpace ℂ (Fin 1)) l := by
    intro hall
    have h0 := hall 0
    have hnull : prodGeomProb { p | cePrecoder 0 p ≠ 0 } = 0 := h0
    have hsub : ({((0 : ℕ), (0 : ℕ))} : Set (ℕ × ℕ)) ⊆ { p | cePrecoder 0 p ≠ 0 } := by
      intro p hp
      rw [Set.mem_singleton_iff.mp hp, Set.mem_ofPred_eq]
      intro hzero
      have hcoord := congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v 0) hzero
      simp [cePrecoder, ceA] at hcoord
    have hpos : (0 : ℝ≥0∞) < prodGeomProb ({((0 : ℕ), (0 : ℕ))} : Set (ℕ × ℕ)) := by
      rw [prodGeomProb_singleton]; simp
    exact hpos.ne' (le_antisymm ((measure_mono hsub).trans (le_of_eq hnull)) bot_le)
  have hgap_pos : 0 < mseObjective prodGeomProb (unitWeights 2) ceChannel 1 1 cePrecoder -
      mseObjective prodGeomProb (unitWeights 2) ceChannel 1 1 0 := by
    rw [mseObjective_def, hmse0_obj]
    have hlt : mseENNReal prodGeomProb (unitWeights 2) ceChannel 1 1 cePrecoder ≠ ⊤ :=
      (hasFiniteMSE_def prodGeomProb (unitWeights 2) ceChannel 1 1 cePrecoder ▸
        cePrecoder_hasFiniteMSE).ne
    have h1 : (1 : ℝ) <
        (mseENNReal prodGeomProb (unitWeights 2) ceChannel 1 1 cePrecoder).toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal (by simp) hlt).mpr hmse_strict
    linarith
  have hz_tp := cePrecoder_stationarityResidual_isTeamPrecoder
  let z := stationarityResidual prodGeomProb ceInfo ceChannel 1 1 cePrecoder
  have hw_zero : weightedInvNormSq prodGeomProb ceChannel 1 z = 0 := by
    rw [weightedInvNormSq_def]
    have hae : (fun ω ↦ (inner ℂ (flattenPrecoder fun l ↦ z l ω)
        (matVec (fullGramMatrix ceChannel 1 ω)⁻¹ (flattenPrecoder fun l ↦ z l ω))).re)
          =ᵐ[prodGeomProb] fun _ ↦ 0 := by
      filter_upwards [cePrecoder_stationarityResidual_ae_zero 0,
        cePrecoder_stationarityResidual_ae_zero 1] with ω h0 h1
      have hfl : flattenPrecoder (fun l ↦ z l ω) = 0 := by
        ext ⟨l, j⟩; fin_cases l <;> dsimp only <;> simp [flattenPrecoder_apply, z, h0, h1]
      simp [hfl]
    rw [integral_congr_ae hae, integral_zero]
  have hnorm_zero : 1 * ∑ l, ∫ ω, ‖z l ω‖ ^ 2 ∂prodGeomProb = 0 := by
    rw [one_mul]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hae : (fun ω ↦ ‖z l ω‖ ^ 2) =ᵐ[prodGeomProb] fun _ ↦ 0 := by
      filter_upwards [cePrecoder_stationarityResidual_ae_zero l] with ω hω
      simp [z, hω]
    rw [integral_congr_ae hae, integral_zero]
  exact ⟨hprob, by omega, hS, hind, hQ, hopt0, hstat_lin, hstat_grad, hnot_opt, hnot_ae, hz_tp,
    by rw [hw_zero]; exact hgap_pos, by rw [hnorm_zero]; exact hgap_pos⟩

end QuadraticTeamsCounterexample

end Papers.arxiv_2104_15027
