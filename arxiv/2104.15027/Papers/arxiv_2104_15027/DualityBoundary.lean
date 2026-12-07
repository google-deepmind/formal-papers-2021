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
public import Papers.arxiv_2104_15027.Duality
public import Papers.arxiv_2104_15027.DualityPower
public import Papers.arxiv_2104_15027.DualityContinuity

import Mathlib.Topology.Sequences
import Papers.arxiv_2104_15027.QuadraticTeams
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Pareto Optimality and Brouwer Parametrization of the Hardening Rate Boundary

Pareto optimality of team-optimal rates and Brouwer fixed-point parametrization of the weak
Pareto boundary (Theorem 1, Part 2) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_15027.teamOptRate_mem_hardeningRateRegion`,
  `Papers.arxiv_2104_15027.teamOptRate_not_strictly_dominated`,
  `Papers.arxiv_2104_15027.teamOptRate_mem_weakParetoBoundary`,
  `Papers.arxiv_2104_15027.mem_regHardeningRateRegion_of_mem_hardeningRateRegion_pos`,
  `Papers.arxiv_2104_15027.regHardeningRateRegion_eq_hardeningRateRegion_of_hasAllGainsL2`
* `Papers.arxiv_2104_15027.duality_boundary_pos`,
  `Papers.arxiv_2104_15027.teamOptRate_mem_weakParetoBoundary_reg`,
  `Papers.arxiv_2104_15027.duality_boundary_reg_pos`,
  `Papers.arxiv_2104_15027.duality_boundary_reg`
* `Papers.arxiv_2104_15027.duality_WMSE_reg`, `Papers.arxiv_2104_15027.duality_WMSE_hardening`,
  `Papers.arxiv_2104_15027.duality_WMSE_bounded`,
  `Papers.arxiv_2104_15027.duality_WMSE_bounded_nonvacuous`

## Source correspondence

* `ms.tex` (`arXiv:2104.15027v2`):
  * Theorem 1 (`ms.tex:131-136`) and Appendix A-A (`ms.tex:498-524`): Pareto optimality of
    team-optimal rates and surjectivity of the weight-simplex parametrization onto the weak Pareto
    boundary (`ms.tex:135, 500-504`; see `README.md`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2104_15027

/-! ### 1. Pareto Optimality and Brouwer Boundary Parametrization (`th:duality_WMSE`) -/

section ParetoAndBrouwer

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

/-- Unconditional membership of `teamOptRate` in `hardeningRateRegion` for every simplex weight. -/
theorem teamOptRate_mem_hardeningRateRegion {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {w : Fin K → ℝ} (hw : w ∈ weightSimplex K) {Psum : ℝ} (hPsum : 0 < Psum) :
    teamOptRate μ S w H (perUserPower Psum K) ∈ hardeningRateRegion μ S H Psum := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [hardeningRateRegion_def]
    exact ⟨fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
      by simp [avgTransmitPower_def, hPsum.le], fun k ↦ k.elim0⟩
  · have hP : 0 < perUserPower Psum K := by rw [perUserPower_def]; positivity
    exact (duality_achievable hH hw hPsum (fun k ↦ teamOptPrecoder_isTeamPrecoder hS w hH hP k)
      (fun k ↦ teamOptPrecoder_hasFiniteMSE hS w hH hP k)
      (fun k ↦ teamOptRate_nonneg hS w hH hP k)
      (fun k ↦ le_of_eq (by rw [teamOptRate_def, teamOptMSE_def]))).1

/-- Unconditional weak Pareto non-domination of `teamOptRate` on `hardeningRateRegion`. -/
theorem teamOptRate_not_strictly_dominated {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {w : Fin K → ℝ} (hw : w ∈ weightSimplex K) {Psum : ℝ} (hPsum : 0 < Psum) (hK : 0 < K) :
    ¬ ∃ R' ∈ hardeningRateRegion μ S H Psum,
      ∀ k, teamOptRate μ S w H (perUserPower Psum K) k < R' k := by
  rintro ⟨R', hR', hdom⟩
  rw [← uatfRateRegion_eq_hardeningRateRegion μ S H hPsum, uatfRateRegion_def] at hR'
  rcases hR' with ⟨_, w', t', ht', hw'_nn, hsum', hrate'⟩
  have hP : 0 < perUserPower Psum K := by rw [perUserPower_def]; positivity
  have hsum_le : ∑ j : Fin K, w' j ≤ ∑ j : Fin K, w j := by
    rw [(mem_weightSimplex_iff.mp hw).2]; refine le_of_mul_le_mul_left ?_ hP; rw [Finset.mul_sum]
    exact hsum'.trans (le_of_eq (by
      rw [perUserPower_def]; field_simp [Nat.cast_ne_zero.mpr hK.ne']))
  exact teamOptRate_subset_morph_contradiction (μ := μ) hS hH hP ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    (mem_weightSimplex_iff.mp hw).1 hw'_nn hsum_le (fun j hj ↦ absurd (Finset.mem_univ j) hj)
    fun k _ ↦ lt_of_lt_of_le (hdom k) ((hrate' k).trans
      (uatfRate_le_teamOptRate hS hw'_nn hH hP k (ht' k)))

/-- Unconditional weak Pareto optimality of `teamOptRate` on `hardeningRateRegion`. -/
theorem teamOptRate_mem_weakParetoBoundary {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {w : Fin K → ℝ} (hw : w ∈ weightSimplex K) {Psum : ℝ} (hPsum : 0 < Psum) (hK : 0 < K) :
    teamOptRate μ S w H (perUserPower Psum K) ∈
      weakParetoBoundary (hardeningRateRegion μ S H Psum) :=
  mem_weakParetoBoundary_iff.mpr
    ⟨teamOptRate_mem_hardeningRateRegion hS hH hw hPsum,
      teamOptRate_not_strictly_dominated hS hH hw hPsum hK⟩

/-- Any strictly positive achievable hardening rate vector lies in `regHardeningRateRegion`. -/
theorem mem_regHardeningRateRegion_of_mem_hardeningRateRegion_pos {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : ∀ l, Ω → α l}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {Psum : ℝ} (hPsum : 0 < Psum) {R : Fin K → ℝ}
    (hR : R ∈ hardeningRateRegion μ S H Psum) (hR_pos : ∀ k, 0 < R k) :
    R ∈ regHardeningRateRegion μ S H Psum := by
  rw [← uatfRateRegion_eq_hardeningRateRegion μ S H hPsum, uatfRateRegion_def] at hR
  rw [← regUatFRateRegion_eq_regHardeningRateRegion μ S H hPsum, regUatFRateRegion_def]
  rcases hR with ⟨hR0, w, t, ht, hw, hsum, hrate⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨hR0, w, t, ht, fun k ↦ k.elim0, hw, hsum, hrate⟩
  · have hP : 0 < perUserPower Psum K := by rw [perUserPower_def]; positivity
    have hsinr_pos : ∀ k, 0 < uatfSINR μ H w (perUserPower Psum K) (t k) k := fun k ↦ by
      by_contra hle
      have h0 := le_antisymm (not_lt.mp hle) (uatfSINR_nonneg μ H hw hP.le (t k) k)
      have hlt := lt_of_lt_of_le (hR_pos k) (hrate k)
      rw [uatfRate_def, h0, add_zero, Real.logb_one] at hlt; exact lt_irrefl 0 hlt
    have hw_pos : ∀ j, 0 < w j := fun j ↦ (uatfSINR_eq_real_of_pos hw hP (ht j) (hsinr_pos j)).1
    exact ⟨hR0, w, t, ht, fun k ↦ by
      rw [hasAllGainsL2_def]
      exact fun j ↦ memLp_effectiveGain_of_uatfSINR_pos hH hw hP (ht k) (hsinr_pos k) j (hw_pos j),
      hw, hsum, hrate⟩

theorem teamOptRate_mem_regHardeningRateRegion_of_hasAllGainsL2 {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {w : Fin K → ℝ} (hw : w ∈ weightSimplex K) {Psum : ℝ} (hPsum : 0 < Psum)
    (hL2 : ∀ k, HasAllGainsL2 μ H (teamOptPrecoder μ S w H (perUserPower Psum K) k)) :
    teamOptRate μ S w H (perUserPower Psum K) ∈ regHardeningRateRegion μ S H Psum := by
  rw [← regUatFRateRegion_eq_regHardeningRateRegion μ S H hPsum, regUatFRateRegion_def]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨fun k ↦ k.elim0, w, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
      fun k ↦ k.elim0, by simp [hPsum.le], fun k ↦ k.elim0⟩
  · have hP : 0 < perUserPower Psum K := by rw [perUserPower_def]; positivity
    have hw_nn := (mem_weightSimplex_iff.mp hw).1
    have hw_sum : ∑ k, perUserPower Psum K * w k ≤ Psum := by
      rw [← Finset.mul_sum, (mem_weightSimplex_iff.mp hw).2, perUserPower_def]
      field_simp [Nat.cast_ne_zero.mpr hK.ne']; rfl
    exact ⟨fun k ↦ teamOptRate_nonneg hS w hH hP k, w,
      fun k ↦ teamOptPrecoder μ S w H (perUserPower Psum K) k,
      fun k ↦ teamOptPrecoder_isTeamPrecoder hS w hH hP k, hL2, hw_nn, hw_sum,
      fun k ↦ (teamOptRate_eq_uatfRate hS hw_nn hH hP k).le⟩

theorem teamOptRate_mem_regHardeningRateRegion_of_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {w : Fin K → ℝ} (hw : w ∈ weightSimplex K) (hw_pos : ∀ k, 0 < w k)
    {Psum : ℝ} (hPsum : 0 < Psum) :
    teamOptRate μ S w H (perUserPower Psum K) ∈ regHardeningRateRegion μ S H Psum := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact teamOptRate_mem_regHardeningRateRegion_of_hasAllGainsL2 hS hH hw hPsum fun k ↦ k.elim0
  · have hP : 0 < perUserPower Psum K := by rw [perUserPower_def]; positivity
    exact teamOptRate_mem_regHardeningRateRegion_of_hasAllGainsL2 hS hH hw hPsum fun k ↦
      hasAllGainsL2_teamOptPrecoder_of_pos hS hw_pos hH hP k

theorem teamOptRate_not_strictly_dominated_reg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {w : Fin K → ℝ} (hw : w ∈ weightSimplex K) {Psum : ℝ} (hPsum : 0 < Psum) (hK : 0 < K) :
    ¬ ∃ R' ∈ regHardeningRateRegion μ S H Psum,
      ∀ k, teamOptRate μ S w H (perUserPower Psum K) k < R' k := by
  rintro ⟨R', hR', hdom⟩
  rw [regHardeningRateRegion_def] at hR'
  rcases hR' with ⟨hR0, t, p, ht, _, hp, hpow, hrate⟩
  exact teamOptRate_not_strictly_dominated hS hH hw hPsum hK
    ⟨R', by rw [hardeningRateRegion_def]; exact ⟨hR0, t, p, ht, hp, hpow, hrate⟩, hdom⟩

theorem teamOptRate_mem_weakParetoBoundary_reg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {w : Fin K → ℝ} (hw : w ∈ weightSimplex K) {Psum : ℝ} (hPsum : 0 < Psum) (hK : 0 < K)
    (hreg : (∀ k, 0 < w k) ∨
      ∀ k, HasAllGainsL2 μ H (teamOptPrecoder μ S w H (perUserPower Psum K) k)) :
    teamOptRate μ S w H (perUserPower Psum K) ∈
      weakParetoBoundary (regHardeningRateRegion μ S H Psum) := by
  rw [mem_weakParetoBoundary_iff]
  refine ⟨?_, teamOptRate_not_strictly_dominated_reg hS hH hw hPsum hK⟩
  rcases hreg with hw_pos | hL2
  · exact teamOptRate_mem_regHardeningRateRegion_of_pos hS hH hw hw_pos hPsum
  · exact teamOptRate_mem_regHardeningRateRegion_of_hasAllGainsL2 hS hH hw hPsum hL2

private lemma isCompact_weightSimplex_floor (K : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    IsCompact { w ∈ weightSimplex K | ∀ k, c ≤ w k } := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin K ↦ Set.Icc (0 : ℝ) (K : ℝ)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : { w ∈ weightSimplex K | ∀ k, c ≤ w k } ⊆
      Set.pi Set.univ fun _ : Fin K ↦ Set.Icc (0 : ℝ) (K : ℝ) := fun w hw k _ ↦ by
    have hws := mem_weightSimplex_iff.mp hw.1
    exact ⟨hws.1 k, hws.2 ▸ Finset.single_le_sum (fun j _ ↦ hws.1 j) (Finset.mem_univ k)⟩
  have hclosed : IsClosed { w ∈ weightSimplex K | ∀ k, c ≤ w k } := by
    have heq : { w ∈ weightSimplex K | ∀ k, c ≤ w k } =
        (⋂ k : Fin K, { w : Fin K → ℝ | c ≤ w k }) ∩
          { w : Fin K → ℝ | ∑ k : Fin K, w k = (K : ℝ) } := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_weightSimplex_iff]
      exact ⟨fun ⟨⟨_, hsum⟩, hge⟩ ↦ ⟨hge, hsum⟩,
        fun ⟨hge, hsum⟩ ↦ ⟨⟨fun k ↦ hc.trans (hge k), hsum⟩, hge⟩⟩
    rw [heq]
    exact (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_eq (continuous_sum_finset _ _ fun k _ ↦ continuous_apply k) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

private lemma continuousAt_uatfRate_of_pos {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : ∀ l, Ω → α l} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ}
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t)
    (hg : HasAllGainsL2 μ H t) {k : Fin K} {w' : Fin K → ℝ} (hw'_nn : ∀ j, 0 ≤ w' j)
    (hP : 0 < P) (hpos : 0 < uatfRate μ H w' P t k) :
    ContinuousAt (fun u : Fin K → ℝ ↦ uatfRate μ H u P t k) w' := by
  have hsinr_pos : 0 < uatfSINR μ H w' P t k := by
    by_contra hle
    have h0 := le_antisymm (not_lt.mp hle) (uatfSINR_nonneg μ H hw'_nn hP.le t k)
    rw [uatfRate_def, h0, add_zero, Real.logb_one] at hpos; exact lt_irrefl 0 hpos
  let num : (Fin K → ℝ) → ℝ := fun u ↦ max (u k) 0 * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2
  let den : (Fin K → ℝ) → ℝ := fun u ↦
    max (u k) 0 * complexVar μ (effectiveGain H k t) +
      (∑ j ∈ Finset.univ.erase k, max (u j) 0 * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ) +
      P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ
  have hsinr_eq : (fun u ↦ uatfSINR μ H u P t k) = fun u ↦ num u / den u := by
    ext u; exact uatfSINR_eq_real_max u hP ht hg k
  have hden_ne : den w' ≠ 0 := fun h0 ↦ by
    have hs : uatfSINR μ H w' P t k = num w' / den w' := congrFun hsinr_eq w'
    rw [hs, h0, div_zero] at hsinr_pos; exact lt_irrefl 0 hsinr_pos
  have hmax_c : ∀ j, Continuous fun u : Fin K → ℝ ↦ max (u j) 0 := fun j ↦
    (continuous_apply j).max continuous_const
  have hsinr_c : ContinuousAt (fun u ↦ uatfSINR μ H u P t k) w' := by
    rw [hsinr_eq]
    exact ((hmax_c k).mul continuous_const).continuousAt.div
      ((((hmax_c k).mul continuous_const).add
        (continuous_sum_finset _ _ fun j _ ↦ (hmax_c j).mul continuous_const)).add
        continuous_const).continuousAt hden_ne
  have hlog_c : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x) (1 + uatfSINR μ H w' P t k) :=
    (Real.continuousAt_log (by linarith)).div_const (Real.log 2)
  rw [show (fun u ↦ uatfRate μ H u P t k) = fun u ↦ Real.logb 2 (1 + uatfSINR μ H u P t k) by
    ext u; rw [uatfRate_def]]
  exact ContinuousAt.comp (g := fun x : ℝ ↦ Real.logb 2 x) hlog_c
    (ContinuousAt.add (f := fun _ ↦ (1 : ℝ)) continuousAt_const hsinr_c)

/-- Core Brouwer fixed-point parametrization theorem on
`weakParetoBoundary (regHardeningRateRegion)` assuming only `HasFiniteFadingPower μ H`
(`ms.tex:135, 500-516`). -/
theorem duality_boundary_reg_aux {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_pow : HasFiniteFadingPower μ H)
    (hK : 0 < K) {Psum : ℝ} (hPsum : 0 < Psum)
    {R : Fin K → ℝ} (hR : R ∈ weakParetoBoundary (regHardeningRateRegion μ S H Psum)) :
    ∃ w ∈ weightSimplex K,
      (∀ k, R k ≤ teamOptRate μ S w H (perUserPower Psum K) k) ∧
      (∀ k, w k = 0 → R k = 0) ∧
      (∀ k, HasAllGainsL2 μ H (teamOptPrecoder μ S w H (perUserPower Psum K) k) →
        R k = teamOptRate μ S w H (perUserPower Psum K) k) := by
  classical
  have hH : ∀ l, Measurable (H l) := (hasFiniteFadingPower_def μ H ▸ hH_pow).1
  set P : ℝ := perUserPower Psum K
  have hP : 0 < P := by dsimp only [P]; rw [perUserPower_def]; positivity
  have hR_ndom := (mem_weakParetoBoundary_iff.mp hR).2
  have hR_uatf : R ∈ regUatFRateRegion μ S H Psum :=
    (regUatFRateRegion_eq_regHardeningRateRegion μ S H hPsum).symm ▸
      (mem_weakParetoBoundary_iff.mp hR).1
  rw [regUatFRateRegion_def] at hR_uatf
  rcases hR_uatf with ⟨hR0, w', t', ht', hg', hw'_nn, hsum_w', hrate_w'⟩
  have hsum_w'_le : ∑ j : Fin K, w' j ≤ (K : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hP; rw [Finset.mul_sum]
    exact hsum_w'.trans (le_of_eq (by
      simp only [P, perUserPower_def]; field_simp [Nat.cast_ne_zero.mpr hK.ne']))
  let ε : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ)⁻¹; let δ : ℕ → ℝ := fun n ↦ (ε n) ^ 2
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  have hε_le : ∀ n, ε n ≤ 1 / 2 := fun n ↦ by
    dsimp only [ε]; rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 2 ≤ n + 2 by omega))
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ sq_pos_of_pos (hε_pos n)
  let g : ℕ → (Fin K → ℝ) → Fin K → ℝ := fun n w k ↦
    max ((w k - ε n) + (R k - teamOptRate μ S w H P k)) (δ n)
  let f : ℕ → (Fin K → ℝ) → Fin K → ℝ := fun n w k ↦
    ε n + ((K : ℝ) * (1 - ε n)) * g n w k / ∑ j : Fin K, g n w j
  have hfp : ∀ n : ℕ, ∃ w ∈ weightSimplex K, (∀ k, ε n ≤ w k) ∧ f n w = w := fun n ↦ by
    let W : Set (Fin K → ℝ) := { w ∈ weightSimplex K | ∀ k, ε n ≤ w k }
    have hW_ne : W.Nonempty := ⟨unitWeights K,
      mem_weightSimplex_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩,
      fun _ ↦ by simp only [unitWeights_apply]; linarith [hε_le n]⟩
    have hW_conv : Convex ℝ W := fun u hu v hv a b ha hb hab ↦ by
      have hu_s := mem_weightSimplex_iff.mp hu.1; have hv_s := mem_weightSimplex_iff.mp hv.1
      refine ⟨mem_weightSimplex_iff.mpr ⟨fun k ↦ add_nonneg (mul_nonneg ha (hu_s.1 k))
        (mul_nonneg hb (hv_s.1 k)), by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hu_s.2, hv_s.2]; nlinarith⟩, fun k ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 := mul_le_mul_of_nonneg_left (hu.2 k) ha
        have h2 := mul_le_mul_of_nonneg_left (hv.2 k) hb
        linarith [show a * ε n + b * ε n = ε n by rw [← add_mul, hab, one_mul]]⟩
    have hW_compact : IsCompact W := isCompact_weightSimplex_floor K (hε_pos n).le
    have hW_pos : W ⊆ { w : Fin K → ℝ | ∀ j, 0 < w j } := fun w hw j ↦
      lt_of_lt_of_le (hε_pos n) (hw.2 j)
    have hsum_g_pos : ∀ w, 0 < ∑ j : Fin K, g n w j := fun w ↦
      Finset.sum_pos (fun j _ ↦ lt_of_lt_of_le (hδ_pos n) (le_max_right _ _))
        ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    have hf_cont : ContinuousOn (f n) W := by
      rw [continuousOn_pi]; intro k
      have hg_cont : ∀ j, ContinuousOn (fun w ↦ g n w j) W := fun j ↦
        ContinuousOn.sup (((continuous_apply j).continuousOn.sub continuousOn_const).add
          (continuousOn_const.sub ((continuousOn_teamOptRate_pos hS hH_pow hP j).mono hW_pos)))
          continuousOn_const
      exact continuousOn_const.add ((continuousOn_const.mul (hg_cont k)).div
        (continuousOn_sum_finset _ _ fun j _ ↦ hg_cont j) fun w _ ↦ (hsum_g_pos w).ne')
    have hf_maps : Set.MapsTo (f n) W W := fun w _ ↦ by
      have hK1 : 0 < (K : ℝ) * (1 - ε n) :=
        mul_pos (Nat.cast_pos.mpr hK) (by linarith [hε_le n])
      have hg_nn : ∀ k, 0 ≤ g n w k := fun k ↦ (hδ_pos n).le.trans (le_max_right _ _)
      have hge : ∀ k, ε n ≤ f n w k := fun k ↦ by
        dsimp only [f]
        linarith [div_nonneg (mul_nonneg hK1.le (hg_nn k)) (hsum_g_pos w).le]
      refine ⟨mem_weightSimplex_iff.mpr ⟨fun k ↦ (hε_pos n).le.trans (hge k), ?_⟩, hge⟩
      dsimp only [f]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum,
        mul_div_cancel_right₀ _ (hsum_g_pos w).ne']; ring
    obtain ⟨w, hwW, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
      hW_compact hW_conv hW_ne hf_cont hf_maps
    exact ⟨w, hwW.1, hwW.2, hfix⟩
  choose w_seq hw_simp hw_ge hw_fix using hfp
  let lam : ℕ → ℝ := fun n ↦ (∑ j : Fin K, g n (w_seq n) j) / ((K : ℝ) * (1 - ε n))
  have hK1_pos : ∀ n, 0 < (K : ℝ) * (1 - ε n) := fun n ↦
    mul_pos (Nat.cast_pos.mpr hK) (by linarith [hε_le n])
  have hsum_g_pos : ∀ n, 0 < ∑ j : Fin K, g n (w_seq n) j := fun n ↦
    Finset.sum_pos (fun j _ ↦ lt_of_lt_of_le (hδ_pos n) (le_max_right _ _))
      ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hfp_eq : ∀ n k, lam n * (w_seq n k - ε n) = g n (w_seq n) k := fun n k ↦ by
    have hfk := congrFun (hw_fix n) k; dsimp only [f] at hfk
    have hsub : w_seq n k - ε n =
        ((K : ℝ) * (1 - ε n)) * g n (w_seq n) k / ∑ j : Fin K, g n (w_seq n) j := by linarith
    rw [hsub]; dsimp only [lam]
    have h1e : 1 - ε n ≠ 0 := by linarith [hε_le n]
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'; have h2 := (hsum_g_pos n).ne'
    field_simp [hKne, h1e, h2]
  have hlam_ge_one : ∀ n, 1 ≤ lam n := fun n ↦ by
    by_contra hlt; push Not at hlt
    have hlam_pos : 0 < lam n := div_pos (hsum_g_pos n) (hK1_pos n)
    have hdom : ∀ k, R k < teamOptRate μ S (w_seq n) H P k := fun k ↦ by
      have hpos_diff : 0 < w_seq n k - ε n := by
        nlinarith [hfp_eq n k, lt_of_lt_of_le (hδ_pos n) (le_max_right
          ((w_seq n k - ε n) + (R k - teamOptRate μ S (w_seq n) H P k)) (δ n))]
      nlinarith [hfp_eq n k, le_max_left
        ((w_seq n k - ε n) + (R k - teamOptRate μ S (w_seq n) H P k)) (δ n)]
    exact hR_ndom ⟨teamOptRate μ S (w_seq n) H P,
      teamOptRate_mem_regHardeningRateRegion_of_pos hS hH (hw_simp n)
        (fun k ↦ lt_of_lt_of_le (hε_pos n) (hw_ge n k)) hPsum, hdom⟩
  set C : ℝ := (∑ k : Fin K, max ((K : ℝ) + R k) 1) / ((K : ℝ) / 2)
  have hlam_le_C : ∀ n, lam n ≤ C := fun n ↦ by
    dsimp only [lam, C]
    have hden_ge : (K : ℝ) / 2 ≤ (K : ℝ) * (1 - ε n) := by
      nlinarith [(Nat.cast_pos (α := ℝ)).mpr hK, hε_le n]
    have hnum_le : ∑ j : Fin K, g n (w_seq n) j ≤ ∑ j : Fin K, max ((K : ℝ) + R j) 1 :=
      Finset.sum_le_sum fun j _ ↦ max_le_max (by
        have hwj_le : w_seq n j ≤ K :=
          (mem_weightSimplex_iff.mp (hw_simp n)).2 ▸ Finset.single_le_sum
            (fun i _ ↦ (mem_weightSimplex_iff.mp (hw_simp n)).1 i) (Finset.mem_univ j)
        linarith [hε_pos n, teamOptRate_nonneg (μ := μ) hS (w_seq n) hH hP j])
        (by dsimp only [δ]; nlinarith [hε_pos n, hε_le n])
    exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
  have hsimp_compact : IsCompact (weightSimplex K) := by
    have heq : weightSimplex K = { w ∈ weightSimplex K | ∀ k, (0 : ℝ) ≤ w k } := by
      ext w; simp only [Set.mem_ofPred_eq, mem_weightSimplex_iff]
      exact ⟨fun h ↦ ⟨h, h.1⟩, fun h ↦ h.1⟩
    rw [heq]; exact isCompact_weightSimplex_floor K le_rfl
  obtain ⟨⟨w_star, lam_star⟩, ⟨hw_star, hlam_star_Icc⟩, φ, hφ_mono, hφ_tend⟩ :=
    (hsimp_compact.prod isCompact_Icc).tendsto_subseq (x := fun n ↦ (w_seq n, lam n)) fun n ↦
      ⟨hw_simp n, hlam_ge_one n, hlam_le_C n⟩
  have hw_tend : Tendsto (fun m ↦ w_seq (φ m)) atTop (𝓝 w_star) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have hlam_tend : Tendsto (fun m ↦ lam (φ m)) atTop (𝓝 lam_star) :=
    (continuous_snd.tendsto _).comp hφ_tend
  have hε_tend : Tendsto (fun m ↦ ε (φ m)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 2))).comp hφ_mono.tendsto_atTop
  have hδ_tend : Tendsto (fun m ↦ δ (φ m)) atTop (𝓝 0) := by simpa [δ] using hε_tend.pow 2
  have hbranch_pos : ∀ k, 0 < w_star k →
      ∀ᶠ m in atTop, R k - teamOptRate μ S (w_seq (φ m)) H P k =
        (lam (φ m) - 1) * (w_seq (φ m) k - ε (φ m)) := by
    intro k hk_pos
    have hlim_lhs : Tendsto (fun m ↦ lam (φ m) * (w_seq (φ m) k - ε (φ m))) atTop
        (𝓝 (lam_star * w_star k)) := by
      simpa using hlam_tend.mul ((((continuous_apply k).tendsto w_star).comp hw_tend).sub hε_tend)
    have hpos_lim : 0 < lam_star * w_star k := mul_pos (by linarith [hlam_star_Icc.1]) hk_pos
    filter_upwards [(hlim_lhs.sub hδ_tend).eventually
      (Ioi_mem_nhds (by linarith : (0 : ℝ) < lam_star * w_star k - 0))] with m hm
    have hfp_m := hfp_eq (φ m) k
    have hmax_ne : g (φ m) (w_seq (φ m)) k ≠ δ (φ m) := by linarith
    have hmax_eq : g (φ m) (w_seq (φ m)) k =
        (w_seq (φ m) k - ε (φ m)) + (R k - teamOptRate μ S (w_seq (φ m)) H P k) := by
      dsimp only [g] at hmax_ne ⊢
      exact (max_choice _ _).resolve_right hmax_ne
    linarith
  have hlam_eq_one : lam_star = 1 := by
    refine le_antisymm ?_ hlam_star_Icc.1; by_contra hgt; push Not at hgt
    let J : Finset (Fin K) := Finset.univ.filter fun k ↦ 0 < w_star k
    have hJ_ne : J.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ k, w_star k = 0 := fun k ↦ le_antisymm (by
        by_contra hpos; push Not at hpos
        have : k ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩
        rw [hempty] at this; exact Finset.notMem_empty k this)
        ((mem_weightSimplex_iff.mp hw_star).1 k)
      have hsum0 := (mem_weightSimplex_iff.mp hw_star).2; simp [hall0] at hsum0
      exact (Nat.cast_ne_zero.mpr hK.ne') hsum0.symm
    have hgap_ev : ∀ k ∈ J, ∀ᶠ m in atTop,
        teamOptRate μ S (w_seq (φ m)) H P k < R k - (lam_star - 1) * w_star k / 2 := by
      intro k hk; have hk_pos := (Finset.mem_filter.mp hk).2
      have hlim_rhs : Tendsto (fun m ↦ (lam (φ m) - 1) * (w_seq (φ m) k - ε (φ m))) atTop
          (𝓝 ((lam_star - 1) * w_star k)) := by
        simpa using (hlam_tend.sub tendsto_const_nhds).mul
          ((((continuous_apply k).tendsto w_star).comp hw_tend).sub hε_tend)
      have hhalf_lt : (lam_star - 1) * w_star k / 2 < (lam_star - 1) * w_star k := by
        nlinarith [mul_pos (by linarith : 0 < lam_star - 1) hk_pos]
      filter_upwards [hbranch_pos k hk_pos,
        hlim_rhs.eventually (Ioi_mem_nhds hhalf_lt)] with m heq hlt
      linarith
    let d_seq : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.univ \ J, w_seq (φ m) j
    have hd_tend : Tendsto d_seq atTop (𝓝 0) := by
      have h0 : ∑ j ∈ Finset.univ \ J, w_star j = 0 := Finset.sum_eq_zero fun j hj ↦
        le_antisymm (by
          by_contra hpos; push Not at hpos
          exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩))
          ((mem_weightSimplex_iff.mp hw_star).1 j)
      have hcont := continuous_sum_finset (Finset.univ \ J)
        (fun j (w : Fin K → ℝ) ↦ w j) fun j _ ↦ continuous_apply j
      exact h0 ▸ (hcont.tendsto w_star).comp hw_tend
    let α_seq : ℕ → ℝ := fun m ↦ ((K : ℝ) - d_seq m) / (K : ℝ)
    have hα_tend : Tendsto α_seq atTop (𝓝 1) := by
      have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      have h1 := ((tendsto_const_nhds (x := (K : ℝ))).sub hd_tend).div_const (K : ℝ)
      simpa [α_seq, hKne] using h1
    let w'' : ℕ → Fin K → ℝ := fun m j ↦
      if j ∈ J then α_seq m * w' j else max (w' j) (w_seq (φ m) j)
    have hw''_tend : Tendsto w'' atTop (𝓝 w') := by
      rw [tendsto_pi_nhds]; intro j
      by_cases hj : j ∈ J
      · simp only [w'', ite_eq_left_iff.mpr fun h ↦ absurd hj h]
        simpa using hα_tend.mul tendsto_const_nhds
      · simp only [w'', ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        have hwj0 : w_star j = 0 := le_antisymm (by
          by_contra hpos; push Not at hpos
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩))
          ((mem_weightSimplex_iff.mp hw_star).1 j)
        have hmax : Tendsto (fun m ↦ max (w' j) (w_seq (φ m) j)) atTop (𝓝 (max (w' j) 0)) :=
          (tendsto_const_nhds (x := w' j)).max
            (hwj0 ▸ ((continuous_apply j).tendsto w_star).comp hw_tend)
        rwa [max_eq_left (hw'_nn j)] at hmax
    have huatf_ev : ∀ k ∈ J, ∀ᶠ m in atTop,
        R k - (lam_star - 1) * w_star k / 2 < uatfRate μ H (w'' m) P (t' k) k := by
      intro k hk; have hk_pos := (Finset.mem_filter.mp hk).2
      obtain ⟨m₀, hm₀⟩ := (hgap_ev k hk).exists
      have hpos_half : 0 < (lam_star - 1) * w_star k / 2 := by
        nlinarith [mul_pos (by linarith : 0 < lam_star - 1) hk_pos]
      have hRk_pos : 0 < R k := by
        linarith [teamOptRate_nonneg (μ := μ) hS (w_seq (φ m₀)) hH hP k]
      have hcont := (continuousAt_uatfRate_of_pos (ht' k) (hg' k) hw'_nn hP
        (lt_of_lt_of_le hRk_pos (hrate_w' k))).tendsto.comp hw''_tend
      exact hcont.eventually (Ioi_mem_nhds (by linarith [hrate_w' k]))
    have hgap_all : ∀ᶠ m in atTop, ∀ k ∈ J,
        teamOptRate μ S (w_seq (φ m)) H P k < R k - (lam_star - 1) * w_star k / 2 := by
      rw [eventually_all_finset]; exact hgap_ev
    have huatf_all : ∀ᶠ m in atTop, ∀ k ∈ J,
        R k - (lam_star - 1) * w_star k / 2 < uatfRate μ H (w'' m) P (t' k) k := by
      rw [eventually_all_finset]; exact huatf_ev
    obtain ⟨m, hα_nn, hgap_m, huatf_m⟩ :=
      ((hα_tend.eventually (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
        (hgap_all.and huatf_all)).exists
    have hw''_nn : ∀ j, 0 ≤ w'' m j := fun j ↦ by
      dsimp only [w'']; split_ifs
      exacts [mul_nonneg hα_nn (hw'_nn j), le_trans (hw'_nn j) (le_max_left _ _)]
    have hsum_cmp : ∑ j ∈ J, w'' m j ≤ ∑ j ∈ J, w_seq (φ m) j := by
      have hlhs : ∑ j ∈ J, w'' m j = α_seq m * ∑ j ∈ J, w' j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by simp [w'', hj]
      have hrhs : ∑ j ∈ J, w_seq (φ m) j = (K : ℝ) - d_seq m := by
        have htot := (mem_weightSimplex_iff.mp (hw_simp (φ m))).2
        have hsplit := Finset.sum_sdiff (s₁ := J) (s₂ := Finset.univ)
          (Finset.subset_univ J) (f := w_seq (φ m))
        dsimp only [d_seq]; linarith
      rw [hlhs, hrhs]
      calc α_seq m * ∑ j ∈ J, w' j
          ≤ α_seq m * (K : ℝ) :=
            mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg hw'_nn).trans hsum_w'_le)
              hα_nn
        _ = (K : ℝ) - d_seq m := by dsimp only [α_seq]; field_simp [Nat.cast_ne_zero.mpr hK.ne']
    exact teamOptRate_subset_morph_contradiction (μ := μ) hS hH hP hJ_ne
      (mem_weightSimplex_iff.mp (hw_simp (φ m))).1 hw''_nn hsum_cmp
      (fun j hj ↦ by
        simp only [w'', ite_eq_right_iff.mpr fun h ↦ absurd h hj]; exact le_max_right _ _)
      fun k hk ↦ lt_trans (hgap_m k hk) ((huatf_m k hk).trans_le
        (uatfRate_le_teamOptRate_of_hasAllGainsL2 hS hw''_nn hH hP k (ht' k) (hg' k)))
  have hwithin : Tendsto (fun m ↦ w_seq (φ m)) atTop
      (𝓝[{ w : Fin K → ℝ | ∀ j, 0 ≤ w j }] w_star) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_tend
      (Eventually.of_forall fun m ↦ (mem_weightSimplex_iff.mp (hw_simp (φ m))).1)
  have hlim_zero : ∀ k, Tendsto (fun m ↦ (lam (φ m) - 1) * (w_seq (φ m) k - ε (φ m))) atTop
      (𝓝 0) := fun k ↦ by
    simpa [hlam_eq_one] using (hlam_tend.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul
      ((((continuous_apply k).tendsto w_star).comp hw_tend).sub hε_tend)
  have hR_le_opt : ∀ k, R k ≤ teamOptRate μ S w_star H P k := fun k ↦ by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hpos_mse := teamOptMSE_pos (μ := μ) hS w_star hH hP k
    obtain ⟨δ_m, hδ_m_pos, hδ_m⟩ := Metric.continuousAt_iff.mp
      ((Real.continuousAt_log hpos_mse.ne').div_const (Real.log 2)).neg (η / 2) (half_pos hη)
    set δ' : ℝ := min (δ_m / 2) (teamOptMSE μ S w_star H P k / 2)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_m_pos) (half_pos hpos_mse)
    have hev_rate : ∀ᶠ m in atTop,
        teamOptRate μ S (w_seq (φ m)) H P k ≤ teamOptRate μ S w_star H P k + η / 2 := by
      filter_upwards [hwithin.eventually (teamOptMSE_lower_semicont_at (μ := μ) hS hH_pow hP k
        (mem_weightSimplex_iff.mp hw_star).1 δ' hδ'_pos)] with m hm
      have hpos_sub : 0 < teamOptMSE μ S w_star H P k - δ' := by
        linarith [min_le_right (δ_m / 2) (teamOptMSE μ S w_star H P k / 2)]
      have hlog_le : -Real.logb 2 (teamOptMSE μ S (w_seq (φ m)) H P k) ≤
          -Real.logb 2 (teamOptMSE μ S w_star H P k - δ') := by
        rw [neg_le_neg_iff]; exact Real.logb_le_logb_of_le (by norm_num) hpos_sub hm
      have hclose := hδ_m (x := teamOptMSE μ S w_star H P k - δ') (by
        rw [Real.dist_eq, abs_lt]
        have : δ' ≤ δ_m / 2 := min_le_left _ _; constructor <;> linarith)
      simp only [Real.dist_eq, abs_lt, Pi.neg_apply] at hclose
      rw [Real.logb, Real.logb] at hlog_le
      rw [teamOptRate_def, teamOptRate_def, Real.logb, Real.logb]; linarith
    have hev_lb : ∀ᶠ m in atTop, R k - η / 2 ≤ teamOptRate μ S (w_seq (φ m)) H P k := by
      filter_upwards [(hlim_zero k).eventually (Iio_mem_nhds (half_pos hη))] with m hm
      linarith [hfp_eq (φ m) k, le_max_left
        ((w_seq (φ m) k - ε (φ m)) + (R k - teamOptRate μ S (w_seq (φ m)) H P k)) (δ (φ m))]
    obtain ⟨m, h1, h2⟩ := (hev_lb.and hev_rate).exists; linarith
  have hzero_k : ∀ k, w_star k = 0 → R k = 0 := fun k hk0 ↦ le_antisymm (by
    have h := hR_le_opt k
    rwa [teamOptRate_zero_weight hS (mem_weightSimplex_iff.mp hw_star).1 hk0 hH hP] at h) (hR0 k)
  refine ⟨w_star, hw_star, hR_le_opt, hzero_k, fun k hL2_k ↦ ?_⟩
  rcases eq_or_lt_of_le ((mem_weightSimplex_iff.mp hw_star).1 k) with hk0 | hk_pos
  · rw [hzero_k k hk0.symm,
      teamOptRate_zero_weight hS (mem_weightSimplex_iff.mp hw_star).1 hk0.symm hH hP]
  · refine le_antisymm (hR_le_opt k) (le_of_forall_pos_le_add fun η hη ↦ ?_)
    have hpos_mse := teamOptMSE_pos (μ := μ) hS w_star hH hP k
    obtain ⟨δ_m, hδ_m_pos, hδ_m⟩ := Metric.continuousAt_iff.mp
      ((Real.continuousAt_log hpos_mse.ne').div_const (Real.log 2)).neg (η / 2) (half_pos hη)
    have hev_rate_lb : ∀ᶠ m in atTop,
        teamOptRate μ S w_star H P k - η / 2 ≤ teamOptRate μ S (w_seq (φ m)) H P k := by
      filter_upwards [hwithin.eventually (teamOptMSE_upper_semicont_at_of_hasAllGainsL2 (μ := μ)
        hS hH hP k (mem_weightSimplex_iff.mp hw_star).1 hL2_k
        (δ_m / 2) (half_pos hδ_m_pos))] with m hm
      have hlog_le : -Real.logb 2 (teamOptMSE μ S w_star H P k + δ_m / 2) ≤
          -Real.logb 2 (teamOptMSE μ S (w_seq (φ m)) H P k) := by
        rw [neg_le_neg_iff]
        exact Real.logb_le_logb_of_le (by norm_num)
          (teamOptMSE_pos (μ := μ) hS (w_seq (φ m)) hH hP k) hm
      have hclose := hδ_m (x := teamOptMSE μ S w_star H P k + δ_m / 2) (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      simp only [Real.dist_eq, abs_lt, Pi.neg_apply] at hclose
      rw [Real.logb, Real.logb] at hlog_le
      rw [teamOptRate_def, teamOptRate_def, Real.logb, Real.logb]; linarith
    have hev_ub : ∀ᶠ m in atTop, teamOptRate μ S (w_seq (φ m)) H P k ≤ R k + η / 2 := by
      filter_upwards [hbranch_pos k hk_pos,
        (hlim_zero k).eventually (Ioi_mem_nhds (by linarith : -(η / 2) < 0))] with m heq hgt
      linarith
    obtain ⟨m, h1, h2⟩ := (hev_rate_lb.and hev_ub).exists; linarith

/-- Unconditional Brouwer boundary parametrization for strictly positive weak Pareto boundary
points under `HasFiniteFadingPower μ H` alone (`ms.tex:135`). -/
theorem duality_boundary_reg_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_pow : HasFiniteFadingPower μ H)
    (hK : 0 < K) {Psum : ℝ} (hPsum : 0 < Psum)
    {R : Fin K → ℝ} (hR : R ∈ weakParetoBoundary (regHardeningRateRegion μ S H Psum))
    (hR_pos : ∀ k, 0 < R k) :
    ∃ w ∈ weightSimplex K, (∀ k, 0 < w k) ∧
      ∀ k, R k = teamOptRate μ S w H (perUserPower Psum K) k := by
  have hH : ∀ l, Measurable (H l) := (hasFiniteFadingPower_def μ H ▸ hH_pow).1
  have hP : 0 < perUserPower Psum K := by rw [perUserPower_def]; positivity
  obtain ⟨w, hw, _, hzero, heq⟩ := duality_boundary_reg_aux hS hH_pow hK hPsum hR
  have hw_pos : ∀ k, 0 < w k := fun k ↦
    lt_of_le_of_ne ((mem_weightSimplex_iff.mp hw).1 k) fun h0 ↦ (hR_pos k).ne' (hzero k h0.symm)
  exact ⟨w, hw, hw_pos, fun k ↦ heq k (hasAllGainsL2_teamOptPrecoder_of_pos hS hw_pos hH hP k)⟩

/-- Unconditional Brouwer boundary parametrization for strictly positive weak Pareto boundary
points of `hardeningRateRegion` under `HasFiniteFadingPower μ H` alone (`ms.tex:135`). -/
theorem duality_boundary_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_pow : HasFiniteFadingPower μ H)
    (hK : 0 < K) {Psum : ℝ} (hPsum : 0 < Psum)
    {R : Fin K → ℝ} (hR : R ∈ weakParetoBoundary (hardeningRateRegion μ S H Psum))
    (hR_pos : ∀ k, 0 < R k) :
    ∃ w ∈ weightSimplex K, (∀ k, 0 < w k) ∧
      ∀ k, R k = teamOptRate μ S w H (perUserPower Psum K) k := by
  have hH : ∀ l, Measurable (H l) := (hasFiniteFadingPower_def μ H ▸ hH_pow).1
  obtain ⟨hR_mem, hR_ndom⟩ := mem_weakParetoBoundary_iff.mp hR
  refine duality_boundary_reg_pos hS hH_pow hK hPsum
    (mem_weakParetoBoundary_iff.mpr
      ⟨mem_regHardeningRateRegion_of_mem_hardeningRateRegion_pos hH hPsum hR_mem hR_pos,
        fun ⟨R', hR', hdom⟩ ↦ ?_⟩) hR_pos
  rw [regHardeningRateRegion_def] at hR'
  rcases hR' with ⟨hR0, t, p, ht, _, hp, hpow, hrate⟩
  exact hR_ndom ⟨R', by rw [hardeningRateRegion_def]; exact ⟨hR0, t, p, ht, hp, hpow, hrate⟩, hdom⟩

/-- Full Brouwer boundary parametrization of `weakParetoBoundary (regHardeningRateRegion)`
whenever every simplex optimizer satisfies `HasAllGainsL2` (`ms.tex:135`). -/
theorem duality_boundary_reg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_pow : HasFiniteFadingPower μ H)
    (hK : 0 < K) {Psum : ℝ} (hPsum : 0 < Psum)
    (hL2 : ∀ w ∈ weightSimplex K, ∀ k,
      HasAllGainsL2 μ H (teamOptPrecoder μ S w H (perUserPower Psum K) k))
    {R : Fin K → ℝ} (hR : R ∈ weakParetoBoundary (regHardeningRateRegion μ S H Psum)) :
    ∃ w ∈ weightSimplex K, ∀ k, R k = teamOptRate μ S w H (perUserPower Psum K) k := by
  obtain ⟨w, hw, _, _, heq⟩ := duality_boundary_reg_aux hS hH_pow hK hPsum hR
  exact ⟨w, hw, fun k ↦ heq k (hL2 w hw k)⟩

/-- Complete regularized Theorem 1 (`ms.tex:131-136`). -/
theorem duality_WMSE_reg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_pow : HasFiniteFadingPower μ H)
    (hK : 0 < K) {Psum : ℝ} (hPsum : 0 < Psum) :
    (∀ (w : Fin K → ℝ), w ∈ weightSimplex K →
      ∀ (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)), (∀ k, IsTeamPrecoder μ S (t k)) →
      (∀ k, HasFiniteMSE μ w H (perUserPower Psum K) k (t k)) →
      ∀ (R : Fin K → ℝ), (∀ k, 0 ≤ R k) →
        (∀ k, R k ≤ -Real.logb 2 (mseObjective μ w H (perUserPower Psum K) k (t k))) →
        R ∈ hardeningRateRegion μ S H Psum ∧
          ((∃ k, ¬ ∀ l, t k l =ᵐ[μ] 0) →
            ∃ p : Fin K → ℝ, (∀ k, 0 ≤ p k) ∧ avgTransmitPower μ t p = Psum ∧
              ∀ k, R k ≤ hardeningRate μ H p t k)) ∧
    (∀ (w : Fin K → ℝ), w ∈ weightSimplex K →
      ((∀ k, 0 < w k) ∨
        ∀ k, HasAllGainsL2 μ H (teamOptPrecoder μ S w H (perUserPower Psum K) k)) →
      ∀ (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)),
        (∀ k, IsTeamOptimal μ S w H (perUserPower Psum K) k (t k)) →
        (fun k ↦ -Real.logb 2 (mseObjective μ w H (perUserPower Psum K) k (t k))) ∈
          weakParetoBoundary (regHardeningRateRegion μ S H Psum)) ∧
    (∀ (R : Fin K → ℝ), R ∈ weakParetoBoundary (regHardeningRateRegion μ S H Psum) →
      (∀ k, 0 < R k) →
      ∃ w ∈ weightSimplex K, (∀ k, 0 < w k) ∧
        ∀ k, R k = teamOptRate μ S w H (perUserPower Psum K) k) ∧
    ((∀ w ∈ weightSimplex K, ∀ k,
        HasAllGainsL2 μ H (teamOptPrecoder μ S w H (perUserPower Psum K) k)) →
      ∀ (R : Fin K → ℝ), R ∈ weakParetoBoundary (regHardeningRateRegion μ S H Psum) →
        ∃ w ∈ weightSimplex K, ∀ k, R k = teamOptRate μ S w H (perUserPower Psum K) k) := by
  have hH : ∀ l, Measurable (H l) := (hasFiniteFadingPower_def μ H ▸ hH_pow).1
  have hP : 0 < perUserPower Psum K := by rw [perUserPower_def]; positivity
  refine ⟨fun w hw t ht hmse R hR0 hR ↦ duality_achievable hH hw hPsum ht hmse hR0 hR, ?_,
    fun R hR hR_pos ↦ duality_boundary_reg_pos hS hH_pow hK hPsum hR hR_pos,
    fun hL2 R hR ↦ duality_boundary_reg hS hH_pow hK hPsum hL2 hR⟩
  intro w hw hreg t ht_opt
  have hfun : (fun k ↦ -Real.logb 2 (mseObjective μ w H (perUserPower Psum K) k (t k))) =
      teamOptRate μ S w H (perUserPower Psum K) := by
    ext k; rw [teamOptRate_def, mseObjective_eq_teamOptMSE_of_isTeamOptimal hS hH hP (ht_opt k)]
  rw [hfun]; exact teamOptRate_mem_weakParetoBoundary_reg hS hH hw hPsum hK hreg

/-- Whenever every simplex optimizer satisfies `HasAllGainsL2`, the regularized and full
hardening rate regions coincide (`regHardeningRateRegion = hardeningRateRegion`). -/
theorem regHardeningRateRegion_eq_hardeningRateRegion_of_hasAllGainsL2
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {Psum : ℝ} (hPsum : 0 < Psum)
    (hL2 : ∀ w ∈ weightSimplex K, ∀ k,
      HasAllGainsL2 μ H (teamOptPrecoder μ S w H (perUserPower Psum K) k)) :
    regHardeningRateRegion μ S H Psum = hardeningRateRegion μ S H Psum := by
  refine Set.Subset.antisymm (fun R hR ↦ ?_) (fun R hR ↦ ?_)
  · rw [regHardeningRateRegion_def] at hR; rw [hardeningRateRegion_def]
    rcases hR with ⟨hR0, t, p, ht, _, hp, hpow, hrate⟩
    exact ⟨hR0, t, p, ht, hp, hpow, hrate⟩
  · rcases Nat.eq_zero_or_pos K with rfl | hK
    · rw [hardeningRateRegion_def] at hR; rw [regHardeningRateRegion_def]
      exact ⟨hR.1, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
        fun k ↦ k.elim0, by simp [avgTransmitPower_def, hPsum.le], fun k ↦ k.elim0⟩
    · have hP : 0 < perUserPower Psum K := by rw [perUserPower_def]; positivity
      rw [← regUatFRateRegion_eq_regHardeningRateRegion μ S H hPsum, regUatFRateRegion_def]
      rw [← uatfRateRegion_eq_hardeningRateRegion μ S H hPsum, uatfRateRegion_def] at hR
      rcases hR with ⟨hR0, w, t, ht, hw, hsum, hrate⟩
      have hsum_nn : 0 ≤ ∑ k, w k := Finset.sum_nonneg fun k _ ↦ hw k
      rcases eq_or_lt_of_le hsum_nn with hsum0 | hsum_pos
      · have hw0 : ∀ k, w k = 0 := fun k ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw j).mp hsum0.symm k (Finset.mem_univ k)
        refine ⟨hR0, w, fun _ ↦ 0, fun _ ↦ isTeamPrecoder_zero μ S, fun _ ↦ hasAllGainsL2_zero μ H,
          hw, hsum, fun k ↦ ?_⟩
        simpa [uatfRate_zero_weight μ H (hw0 k) (perUserPower Psum K)] using hrate k
      · have hsum_le_K : ∑ k, w k ≤ (K : ℝ) := by
          have h1 : perUserPower Psum K * ∑ k, w k ≤ perUserPower Psum K * (K : ℝ) := by
            rw [Finset.mul_sum]; refine hsum.trans_eq ?_
            rw [perUserPower_def]; field_simp [Nat.cast_ne_zero.mpr hK.ne']
          exact le_of_mul_le_mul_left h1 hP
        set lam : ℝ := (K : ℝ) / ∑ k, w k
        have hlam_ge : 1 ≤ lam := (one_le_div hsum_pos).mpr hsum_le_K
        have hlam_pos : 0 < lam := by linarith
        let w' : Fin K → ℝ := fun k ↦ lam * w k
        have hw'_simp : w' ∈ weightSimplex K := by
          rw [mem_weightSimplex_iff]
          refine ⟨fun k ↦ mul_nonneg hlam_pos.le (hw k), ?_⟩
          simp only [w', ← Finset.mul_sum, lam]; field_simp [hsum_pos.ne']
        have hw'_nn : ∀ k, 0 ≤ w' k := (mem_weightSimplex_iff.mp hw'_simp).1
        refine ⟨hR0, w', fun k ↦ teamOptPrecoder μ S w' H (perUserPower Psum K) k,
          fun k ↦ teamOptPrecoder_isTeamPrecoder hS w' hH hP k, fun k ↦ hL2 w' hw'_simp k,
          hw'_nn, ?_, fun k ↦ ?_⟩
        · rw [← Finset.mul_sum, (mem_weightSimplex_iff.mp hw'_simp).2, perUserPower_def]
          field_simp [Nat.cast_ne_zero.mpr hK.ne']; rfl
        · have hmono : uatfRate μ H w (perUserPower Psum K) (t k) k ≤
              uatfRate μ H w' (perUserPower Psum K) (t k) k := by
            rw [uatfRate_def, uatfRate_def]
            exact Real.logb_le_logb_of_le (by norm_num)
              (by linarith [uatfSINR_nonneg μ H hw hP.le (t k) k])
              (add_le_add_right (uatfSINR_mono_scale H hw hP hlam_ge (ht k) k) 1)
          rw [← teamOptRate_eq_uatfRate hS hw'_nn hH hP k]
          exact ((hrate k).trans hmono).trans (uatfRate_le_teamOptRate hS hw'_nn hH hP k (ht k))

/-- Unconditional Theorem 1 (`ms.tex:131-136`) on `hardeningRateRegion`
under `HasFiniteFadingPower μ H` alone, plus full boundary parametrization whenever simplex
optimizers satisfy `HasAllGainsL2`. -/
theorem duality_WMSE_hardening {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_pow : HasFiniteFadingPower μ H)
    (hK : 0 < K) {Psum : ℝ} (hPsum : 0 < Psum) :
    (∀ (w : Fin K → ℝ), w ∈ weightSimplex K →
      ∀ (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)), (∀ k, IsTeamPrecoder μ S (t k)) →
      (∀ k, HasFiniteMSE μ w H (perUserPower Psum K) k (t k)) →
      ∀ (R : Fin K → ℝ), (∀ k, 0 ≤ R k) →
        (∀ k, R k ≤ -Real.logb 2 (mseObjective μ w H (perUserPower Psum K) k (t k))) →
        R ∈ hardeningRateRegion μ S H Psum ∧
          ((∃ k, ¬ ∀ l, t k l =ᵐ[μ] 0) →
            ∃ p : Fin K → ℝ, (∀ k, 0 ≤ p k) ∧ avgTransmitPower μ t p = Psum ∧
              ∀ k, R k ≤ hardeningRate μ H p t k)) ∧
    (∀ (w : Fin K → ℝ), w ∈ weightSimplex K →
      ∀ (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)),
        (∀ k, IsTeamOptimal μ S w H (perUserPower Psum K) k (t k)) →
        (fun k ↦ -Real.logb 2 (mseObjective μ w H (perUserPower Psum K) k (t k))) ∈
          weakParetoBoundary (hardeningRateRegion μ S H Psum)) ∧
    (∀ (R : Fin K → ℝ), R ∈ weakParetoBoundary (hardeningRateRegion μ S H Psum) →
      (∀ k, 0 < R k) →
      ∃ w ∈ weightSimplex K, (∀ k, 0 < w k) ∧
        ∀ k, R k = teamOptRate μ S w H (perUserPower Psum K) k) ∧
    ((∀ w ∈ weightSimplex K, ∀ k,
        HasAllGainsL2 μ H (teamOptPrecoder μ S w H (perUserPower Psum K) k)) →
      ∀ (R : Fin K → ℝ), R ∈ weakParetoBoundary (hardeningRateRegion μ S H Psum) →
        ∃ w ∈ weightSimplex K, ∀ k, R k = teamOptRate μ S w H (perUserPower Psum K) k) := by
  have hH : ∀ l, Measurable (H l) := (hasFiniteFadingPower_def μ H ▸ hH_pow).1
  have hP : 0 < perUserPower Psum K := by rw [perUserPower_def]; positivity
  refine ⟨fun w hw t ht hmse R hR0 hR ↦ duality_achievable hH hw hPsum ht hmse hR0 hR,
    fun w hw t ht_opt ↦ ?_, fun R hR hR_pos ↦ duality_boundary_pos hS hH_pow hK hPsum hR hR_pos,
    fun hL2 R hR ↦ ?_⟩
  · have hfun : (fun k ↦ -Real.logb 2 (mseObjective μ w H (perUserPower Psum K) k (t k))) =
        teamOptRate μ S w H (perUserPower Psum K) := by
      ext k; rw [teamOptRate_def, mseObjective_eq_teamOptMSE_of_isTeamOptimal hS hH hP (ht_opt k)]
    rw [hfun]; exact teamOptRate_mem_weakParetoBoundary hS hH hw hPsum hK
  · rw [← regHardeningRateRegion_eq_hardeningRateRegion_of_hasAllGainsL2 hS hH hPsum hL2] at hR
    exact duality_boundary_reg hS hH_pow hK hPsum hL2 hR

/-- Complete bounded-channel Theorem 1 (`ms.tex:131-136`): under the
almost-sure Gram matrix bound `Q ≺ B I`, `regHardeningRateRegion` equals `hardeningRateRegion` and
the weight simplex parametrizes the entire weak Pareto boundary. -/
theorem duality_WMSE_bounded {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    (hK : 0 < K) {Psum B : ℝ} (hPsum : 0 < Psum) (hB : 0 < B)
    (hbound : ∀ᵐ ω ∂μ, ((B : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ) -
      fullGramMatrix H (perUserPower Psum K) ω).PosDef) :
    (∀ (w : Fin K → ℝ), w ∈ weightSimplex K →
      ∀ (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)), (∀ k, IsTeamPrecoder μ S (t k)) →
      ∀ (R : Fin K → ℝ), (∀ k, 0 ≤ R k) →
        (∀ k, R k ≤ -Real.logb 2 (mseObjective μ w H (perUserPower Psum K) k (t k))) →
        R ∈ hardeningRateRegion μ S H Psum ∧
          ((∃ k, ¬ ∀ l, t k l =ᵐ[μ] 0) →
            ∃ p : Fin K → ℝ, (∀ k, 0 ≤ p k) ∧ avgTransmitPower μ t p = Psum ∧
              ∀ k, R k ≤ hardeningRate μ H p t k)) ∧
    (∀ (w : Fin K → ℝ), w ∈ weightSimplex K →
      ∀ (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)),
        (∀ k, IsTeamOptimal μ S w H (perUserPower Psum K) k (t k)) →
        (fun k ↦ -Real.logb 2 (mseObjective μ w H (perUserPower Psum K) k (t k))) ∈
          weakParetoBoundary (hardeningRateRegion μ S H Psum)) ∧
    (∀ (R : Fin K → ℝ), R ∈ weakParetoBoundary (hardeningRateRegion μ S H Psum) →
      ∃ w ∈ weightSimplex K, ∀ k, R k = teamOptRate μ S w H (perUserPower Psum K) k) := by
  have hP : 0 < perUserPower Psum K := by rw [perUserPower_def]; positivity
  have hQ := hasFiniteGramSecondMoment_of_ae_gram_posDef hH hP hB hbound
  have hH_pow := hasFiniteFadingPower_of_hasFiniteGramSecondMoment μ H hP hQ
  have hreg_eq :=
    regHardeningRateRegion_eq_hardeningRateRegion_of_ae_gram_posDef hS hH hP hB hbound Psum
  have hL2 : ∀ w ∈ weightSimplex K, ∀ k,
      HasAllGainsL2 μ H (teamOptPrecoder μ S w H (perUserPower Psum K) k) := fun w _ k ↦
    hasAllGainsL2_of_ae_gram_posDef hS hH hP hB hbound
      (teamOptPrecoder_isTeamPrecoder hS w hH hP k)
  obtain ⟨h1, h2, _, h4⟩ := duality_WMSE_reg hS hH_pow hK hPsum
  refine ⟨fun w hw t ht R hR0 hR ↦ h1 w hw t ht (fun k ↦ ?_) R hR0 hR,
    fun w hw t ht ↦ ?_, fun R hR ↦ ?_⟩
  · have hg := hasAllGainsL2_of_ae_gram_posDef hS hH hP hB hbound (ht k)
    simpa using (mseObjective_smul_formula hH (mem_weightSimplex_iff.mp hw).1 hP k (ht k)
      (fun j _ ↦ (hasAllGainsL2_def μ H (t k) ▸ hg) j) 1).1
  · rw [← hreg_eq]; exact h2 w hw (Or.inr (hL2 w hw)) t ht
  · rw [← hreg_eq] at hR; exact h4 hL2 R hR

/-- Joint non-vacuity witness for `duality_WMSE_bounded` on a genuine distributed-CSIT probability
space `Ω = Bool × Bool` with `L = 2, N = 2, K = 3` (`0 < N < K`), distinct local observations
`S 0 = Prod.fst`, `S 1 = Prod.snd`, random channels active for all `3` users, and `Q ≺ 5 I`
everywhere. -/
theorem duality_WMSE_bounded_nonvacuous :
    let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    let μ : Measure (Bool × Bool) := ν.prod ν
    let S : Fin 2 → Bool × Bool → Bool := fun l ω ↦ if l = 0 then ω.1 else ω.2
    let H : Fin 2 → Bool × Bool → Matrix (Fin 3) (Fin 2) ℂ := fun l ω ↦
      if l = 0 then
        (if ω.1 then (1 : ℂ) else -1) • Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
      else
        (if ω.2 then (1 : ℂ) else -1) • Matrix.of ![![0, 0], ![1, 0], ![0, 1]]
    let Psum : ℝ := 3
    let B : ℝ := 5
    IsProbabilityMeasure μ ∧ (0 < 2 ∧ 2 < 3) ∧ (∀ l, Measurable (S l)) ∧
      (∀ l, Measurable (H l)) ∧ (0 < Psum ∧ 0 < B) ∧
      (∀ᵐ ω ∂μ, ((B : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        fullGramMatrix H (perUserPower Psum 3) ω).PosDef) := by
  intro ν μ S H Psum B
  have hν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hμ : IsProbabilityMeasure μ := @Measure.prod.instIsProbabilityMeasure _ _ _ _ ν ν hν hν
  have hP1 : perUserPower Psum 3 = 1 := by rw [perUserPower_def]; norm_num [Psum]
  have hpdQ : ∀ ω : Bool × Bool,
      ((B : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        fullGramMatrix H (perUserPower Psum 3) ω).PosDef := fun ω ↦ by
    let s : ℂ := (if ω.1 then (1 : ℂ) else -1) * (if ω.2 then (1 : ℂ) else -1)
    let u : Matrix (Fin 1) (Fin 2 × Fin 2) ℂ :=
      fun _ ij ↦ if ij = (0, 1) then 1 else if ij = (1, 0) then -s else 0
    let D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.diagonal fun ij ↦ if ij = (0, 0) ∨ ij = (1, 1) then (1 : ℂ) else 0
    have heq : (B : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        fullGramMatrix H (perUserPower Psum 3) ω =
        ((2 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + D + uᴴ * u := by
      rcases ω with ⟨b₁, b₂⟩
      ext ⟨l₁, n₁⟩ ⟨l₂, n₂⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_one]
      cases b₁ <;> cases b₂ <;> fin_cases l₁ <;> fin_cases n₁ <;> fin_cases l₂ <;> fin_cases n₂ <;>
        simp [B, hP1, fullGramMatrix_apply, gramBlock_diag, gramBlock_offDiag, H, D, u, s,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] <;>
        norm_num
    rw [heq]
    have hD : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun ij ↦ by
      by_cases h : ij = (0, 0) ∨ ij = (1, 1) <;> simp [h]
    exact ((Matrix.PosDef.one.smul
      (Complex.zero_lt_real.mpr (by norm_num : (0 : ℝ) < 2))).add_posSemidef
      hD).add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self u)
  exact ⟨hμ, by omega, fun _ ↦ measurable_of_finite _,
    fun _ ↦ measurable_of_finite _, by norm_num [Psum, B],
    Eventually.of_forall hpdQ⟩

end ParetoAndBrouwer

end Papers.arxiv_2104_15027
