module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyan Ding, Qin Li, "Constrained Ensemble
   Langevin Monte Carlo", arXiv:2102.04279 (v4), https://arxiv.org/abs/2102.04279, DOI:
   https://doi.org/10.3934/fods.2021034. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.LogConcaveGibbs
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2102_04279.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Papers.arxiv_2102_04279.CEnLMCDiscError
import Papers.arxiv_2102_04279.CEnLMCError
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Large-N Neighbor Probability and Iterated Discrepancy Convergence for CEnLMC

Formalizes Lemma `lem:largeN2` (Section 4.3, `pfthm:ratioofcalculation`) of Zhiyan Ding &
Qin Li, *Constrained Ensemble Langevin Monte Carlo* (`arXiv:2102.04279v4`, `submit_revision.tex`),
including the Case 1 counterexample refuting `eqn:iterationboundnew2` and the repaired uniform
iterated-limit convergence theorems.

## Main declarations

* `lem_largeN2_literal_counterexample`: counterexample refuting `P(N^m_i <= N^*) <= 1 - B(eps_m)`
  with `N'` independent of `eps_m`.
* `lmcDriftLaw`, `isProbabilityMeasure_lmcDriftLaw`: stationary law of the single-particle
  classical LMC drift `lmcDriftSingle` at step `m`.
* `cEnLMC_neighbors_le_prob_bound`: single-step neighbor-count probability comparison bound.
* `cEnLMC_excess_step_le`: single-step contraction recursion for the excess discrepancy above
  the finite-difference bias `(L * d / (2 * mu)) * eta`.
* `cEnLMC_neighbor_prob_tendsto_zero`: uniform-in-`i` convergence `P(N^m_i <= K) -> 0` and
  vanishing excess discrepancy as `N -> infty` for fixed `eta <= mu * R2 / (4 * L * d)`.
* `cEnLMC_dist_lmc_iterated_tendsto_zero`: repaired iterated-limit convergence
  `lim_{eta -> 0+} limsup_{N -> infty} sup_{m <= M, i} E‖x^m_i - z^m_i‖ = 0`.

## Source correspondence (`arXiv:2102.04279v4`, `submit_revision.tex`)

* Lemma `lem:largeN2` (`eqn:iterationboundnew2`, `submit_revision.tex:1113-1125`) -> refuted by
  `lem_largeN2_literal_counterexample`; repaired by `cEnLMC_neighbors_le_prob_bound`,
  `cEnLMC_excess_step_le`, `cEnLMC_neighbor_prob_tendsto_zero`, and
  `cEnLMC_dist_lmc_iterated_tendsto_zero`.
-/

public section

namespace Papers.arxiv_2102_04279

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open PaperLib.Optimization.FirstOrder (hasGradientAt_iff_hasFDerivAt_innerSL)
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Private Helpers and Iterated-Limit Convergence -/

private lemma hasLipschitzGrad_of_diff_lip {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f)) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  ⟨hL, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt,
    fun x y ↦ by have h := hf_lip.dist_le_mul x y; rwa [dist_eq_norm, dist_eq_norm] at h⟩

private lemma nontrivial_euclideanSpace {d : ℕ} (hd : 0 < d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
    have := congr_fun (congrArg WithLp.ofLp h) ⟨0, hd⟩; simp [EuclideanSpace.single] at this⟩⟩

private lemma le_R2_of_le_threshold {d : ℕ} {μ L R2 η : ℝ} (hd : 0 < d) (hμL : μ ≤ L)
    (hL : 0 < L) (hR2 : 0 ≤ R2) (hη_le : η ≤ μ * R2 / (4 * L * d)) : η ≤ R2 :=
  hη_le.trans ((div_le_iff₀ (by positivity)).mpr <| by
    linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast hd : (1 : ℝ) ≤ d)
      (mul_nonneg hL.le hR2), mul_le_mul_of_nonneg_right hμL hR2, mul_nonneg hL.le hR2])

private lemma iSup_fin_le_of_nonneg {N : ℕ} {f : Fin N → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i, f i ≤ c) : (⨆ i : Fin N, f i) ≤ c := by
  rcases N with _ | _ <;> [simpa using hc; exact ciSup_le hf]

private lemma iSup_fin_nonneg {N : ℕ} {f : Fin N → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ⨆ i : Fin N, f i := by
  rcases N with _ | _ <;> [simp; exact le_ciSup_of_le (Finite.bddAbove_range _) 0 (hf 0)]

private lemma le_iSup2_fin {ι : Type*} [Finite ι] {N : ℕ} (u : ι → Fin N → ℝ) (m : ι)
    (j : Fin N) : u m j ≤ ⨆ m', ⨆ k, u m' k :=
  have : Nonempty (Fin N) := ⟨j⟩
  (le_ciSup (Finite.bddAbove_range _) j).trans
    (le_ciSup (f := fun m' ↦ ⨆ k, u m' k) (Finite.bddAbove_range _) m)

private lemma ciSup2_le_of_nonneg {ι : Type*} {N : ℕ} {u : ι → Fin N → ℝ} {c : ℝ}
    (hu : ∀ m i, u m i ≤ c) (hc : 0 ≤ c) : (⨆ m, ⨆ i, u m i) ≤ c := by
  rcases isEmpty_or_nonempty ι with _ | _ <;>
    [simpa using hc; exact ciSup_le fun m ↦ iSup_fin_le_of_nonneg hc (hu m)]

private lemma tendsto_iSup_of_finite {α β : Type*} [Finite α] {l : Filter β}
    {f : α → β → ℝ} (hf_nn : ∀ a b, 0 ≤ f a b) (hf : ∀ a, Tendsto (f a) l (𝓝 0)) :
    Tendsto (fun b ↦ ⨆ a : α, f a b) l (𝓝 0) := by
  rcases isEmpty_or_nonempty α with _ | _
  · simp [tendsto_const_nhds]
  · rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Set.Finite.eventually_all Set.finite_univ).mpr fun a _ ↦
      (hf a).eventually (Iio_mem_nhds (half_pos hε))] with b hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_ciSup_of_le (Finite.bddAbove_range _)
      (Classical.arbitrary α) (hf_nn _ _))]
    exact (ciSup_le fun a ↦ (hb a (Set.mem_univ a)).le).trans_lt (half_lt_self hε)

private lemma markov_measureReal_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_nn : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X P)
    {c : ℝ} (hc : 0 < c) : P.real {ω | c < X ω} ≤ (∫ ω, X ω ∂P) / c :=
  have hsub : {ω | c < X ω} ⊆ {ω | c ≤ X ω} := fun _ (h : c < X _) ↦ le_of_lt h
  (measureReal_mono hsub (measure_ne_top P _)).trans
    ((le_div_iff₀' hc).mpr (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hX_nn) hX_int c))

private lemma limsup_bounds {α : Type*} {l : Filter α} [l.NeBot] {u : α → ℝ} {C : ℝ}
    (h0 : ∀ x, 0 ≤ u x) (hC : ∀ x, u x ≤ C) : 0 ≤ Filter.limsup u l ∧ Filter.limsup u l ≤ C :=
  ⟨le_limsup_of_le (isBoundedUnder_of_eventually_le (.of_forall hC)) fun _ hb ↦
      let ⟨x, hx⟩ := hb.exists; (h0 x).trans hx,
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le l (.of_forall h0)) (.of_forall hC)⟩

private lemma measurable_cEnLMCPos_sub_lmcPos {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f) {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f)) (h η R1 R2 Mf Nstar : ℝ)
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ j, Measurable (x0 j)) (hξ : ∀ k j, Measurable (ξ k j)) (m : ℕ) (i : Fin N) :
    Measurable (fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω)
      m i - lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) :=
  ((measurable_pi_apply i).comp (measurable_cEnLMCPos hf_diff.continuous.measurable
    hf_lip.continuous.measurable h η R1 R2 Mf Nstar hx0 hξ m)).sub
    ((measurable_pi_apply i).comp (measurable_lmcPos hf_lip.continuous.measurable h hx0 hξ m))

private lemma hasGradientAt_half_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) x x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x)

private lemma hasLaw_eval0_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 1)} (hX : HasLaw X (stdGaussian _) P) :
    HasLaw (fun ω ↦ X ω 0) (gaussianReal 0 1) P := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (multivariateGaussian 0 1) (gaussianReal 0 1) := by
    simpa using measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
      (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosDef.one.posSemidef (i := 0)
  rw [← multivariateGaussian_zero_one] at hX
  exact hmp.fun_comp_hasLaw hX

/-- Counterexample refuting the literal neighbor-count probability inequality with `N'`
independent of `ε`: for `d = 1`, `f(x) = ‖x‖^2 / 2`, `h = 1/2`, `R1 = R2 = Nstar = 1`, `Mf = 2`,
`q0 = stdGaussian`, at `m = 1` we have `x^1_i = z^1_i`, yet `P(N^1_i ≤ 1) > 0` for all `N ≥ 1`. -/
theorem lem_largeN2_literal_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let q0 : Measure (EuclideanSpace ℝ (Fin 1)) := stdGaussian (EuclideanSpace ℝ (Fin 1))
    ∃ (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N)) (P : ∀ N, Measure (Ω N))
      (x0 : ∀ N, Fin N → Ω N → EuclideanSpace ℝ (Fin 1))
      (ξ : ∀ N, ℕ → Fin N → Ω N → EuclideanSpace ℝ (Fin 1)),
      (∀ N, IsParticleNoise q0 (x0 N) (ξ N) (P N)) ∧
      (∀ N, 2 ≤ N → ∀ η : ℝ, ∀ i : Fin N, ∀ ω,
        cEnLMCPos f (1 / 2) η 1 1 2 1 (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 1 i =
          lmcPos f (1 / 2) (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 1 i) ∧
      (∀ N (_ : 1 ≤ N) (η : ℝ) (i : Fin N),
        0 < (P N).real {ω | (cEnLMCNeighborsAt f (1 / 2) η 1 1 2 1
          (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 1 i : ℝ) ≤ 1}) ∧
      (¬ ∃ (N' : ℕ) (B : ℝ → ℝ), Tendsto B (𝓝[>] 0) (𝓝 0) ∧
        ∀ N > N', ∀ ε > 0, ∀ η, 0 < η → η ≤ 1 / 4 →
          (∀ i : Fin N, ∫ ω, ‖cEnLMCPos f (1 / 2) η 1 1 2 1
              (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 1 i -
            lmcPos f (1 / 2) (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 1 i‖ ∂(P N) ≤ ε) →
          ∀ (hN : 1 ≤ N), (P N).real {ω | (cEnLMCNeighborsAt f (1 / 2) η 1 1 2 1
            (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 1 ⟨0, hN⟩ : ℝ) ≤ 1} ≤ B ε) := by
  intro f q0
  choose Ω mΩ P x0 ξ hNoise using fun N : ℕ ↦ exists_isParticleNoise 1 N q0; let _ := mΩ
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), gradient f x = x :=
    fun x ↦ (hasGradientAt_half_norm_sq x).gradient
  have hpos : ∀ N (_ : 1 ≤ N) (η : ℝ) (i : Fin N),
      0 < (P N).real {ω | (cEnLMCNeighborsAt f (1 / 2) η 1 1 2 1
        (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 1 i : ℝ) ≤ 1} := fun N _ η i ↦ by
    have : IsProbabilityMeasure (P N) := (hNoise N).isProbabilityMeasure
    let T : Fin N → Set ℝ := fun j ↦ if j = i then Ioo (-1 / 2 : ℝ) (1 / 2) else Ioi (4 : ℝ)
    let E : Set (Ω N) := ⋂ j : Fin N, (fun ω ↦ x0 N j ω 0) ⁻¹' T j
    have hE_sub : E ⊆ {ω | (cEnLMCNeighborsAt f (1 / 2) η 1 1 2 1
        (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 1 i : ℝ) ≤ 1} := fun ω hω ↦ by
      rw [Set.mem_iInter] at hω
      have hw : ∀ r, cEnLMCDrift f (1 / 2) η 1 1 2 1 (fun s ↦ x0 N s ω)
          (fun k s ↦ ξ N k s ω) 1 r = (1 / 2 : ℝ) • x0 N r ω := fun r ↦ by
        rw [cEnLMCDrift_succ, cEnLMCPos_zero, cEnLMCForceAt_zero]; dsimp only
        rw [hgrad]; ext k; simp; ring
      have hcard0 : cEnLMCNeighborsAt f (1 / 2) η 1 1 2 1
          (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 1 i = 0 := by
        rw [cEnLMCNeighborsAt_succ, cEnLMCNeighbors_def, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]; intro j hj
        have hwi : x0 N i ω 0 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by simpa [T] using hω i
        have hwj : (4 : ℝ) < x0 N j ω 0 := by simpa [T, Finset.ne_of_mem_erase hj] using hω j
        rw [hw j, hw i, not_le]
        exact (lt_of_lt_of_le (by linarith [hwi.1, hwi.2, hwj]) (le_abs_self _)).trans_le
          (by simpa using PiLp.norm_apply_le ((1 / 2 : ℝ) • x0 N j ω - (1 / 2 : ℝ) • x0 N i ω) 0 :
            |(1 / 2 : ℝ) * x0 N j ω 0 - (1 / 2 : ℝ) * x0 N i ω 0| ≤ _)
      simp only [Set.mem_ofPred_eq, hcard0, Nat.cast_zero]; norm_num
    have hind : iIndepFun (fun j ω ↦ x0 N j ω 0) (P N) :=
      (hNoise N).iIndepFun_particleStreams.comp (fun _ p ↦ p.1 0)
        fun _ ↦ (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable.comp measurable_fst
    have hTm : ∀ j ∈ (Finset.univ : Finset (Fin N)), MeasurableSet (T j) := fun j _ ↦ by
      dsimp only [T]; split_ifs <;> [exact measurableSet_Ioo; exact measurableSet_Ioi]
    have hpeq : (P N) E = ∏ j : Fin N, (gaussianReal 0 1) (T j) := by
      rw [show E = ⋂ j ∈ Finset.univ, (fun ω ↦ x0 N j ω 0) ⁻¹' T j by ext ω; simp [E],
        hind.measure_inter_preimage_eq_mul Finset.univ hTm]
      exact Finset.prod_congr rfl fun j _ ↦ by
        have hm0 : Measurable (fun ω ↦ x0 N j ω 0) :=
          (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable.comp ((hNoise N).measurable_x0 j)
        rw [← (hasLaw_eval0_stdGaussian ((hNoise N).hasLaw_x0 j)).map_eq,
          Measure.map_apply hm0 (hTm j (Finset.mem_univ j))]
    have hTp : ∀ j : Fin N, 0 < (gaussianReal 0 1) (T j) := fun j ↦ by
      dsimp only [T]; split_ifs
      · simpa only [EReal.preimage_coe_Ioo] using
          TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero
            (EReal.coe_lt_coe_iff.mpr (by norm_num : (-1 / 2 : ℝ) < 1 / 2))
      · rw [show Ioi (4 : ℝ) = Real.toEReal ⁻¹' Ioo ((4 : ℝ) : EReal) ⊤ by ext x; simp]
        exact TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero (EReal.coe_lt_top _)
    exact (ENNReal.toReal_pos (hpeq ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hTp j).ne')
      (measure_ne_top _ _)).trans_le (measureReal_mono hE_sub)
  refine ⟨Ω, mΩ, P, x0, ξ, hNoise,
    fun N _ η i ω ↦ cEnLMCPos_one_eq_lmcPos_one f (1 / 2) _ _ η 1 1 2 1 i, hpos, ?_⟩
  rintro ⟨N', B, hB_lim, hB⟩; let N : ℕ := max (N' + 1) 2; have hN1 : 1 ≤ N := by omega
  have hp0 := hpos N hN1 (1 / 4) ⟨0, hN1⟩
  have hle_B : ∀ ε > 0, (P N).real {ω | (cEnLMCNeighborsAt f (1 / 2) (1 / 4) 1 1 2 1
      (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 1 ⟨0, hN1⟩ : ℝ) ≤ 1} ≤ B ε := fun ε hε ↦
    hB N (by omega) ε hε (1 / 4) (by norm_num) le_rfl (fun i ↦ by
      simp only [cEnLMCPos_one_eq_lmcPos_one, sub_self, norm_zero, integral_zero, hε.le]) hN1
  linarith [ge_of_tendsto hB_lim (eventually_nhdsWithin_of_forall fun ε hε ↦
    hle_B ε (Set.mem_Ioi.mp hε))]

/-- Stationary law of the single-particle classical LMC drift `\tilde{w}^m` at step `m`. -/
def lmcDriftLaw {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (q0 : Measure (EuclideanSpace ℝ (Fin d))) (m : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (q0.prod (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).map
    (fun p ↦ lmcDriftSingle f h p.1 p.2 m)

theorem isProbabilityMeasure_lmcDriftLaw {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgf : Measurable (gradient f)) (h : ℝ) (q0 : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure q0] (m : ℕ) : IsProbabilityMeasure (lmcDriftLaw f h q0 m) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_lmcDriftSingle hgf h measurable_fst
    (fun k ↦ (measurable_pi_apply k).comp measurable_snd) m).aemeasurable).mpr inferInstance

/-- Single-step neighbor probability comparison: for `m ≥ 1` and `1 ≤ Nz ≤ N`, `P(N^m_i ≤ K)` is
bounded by the i.i.d. classical-LMC neighbor tail over `Nz` particles plus `Nz * ε`, whenever
`P(‖x^m_j - z^m_j‖ > R2 / 4) ≤ ε` for all `j`. -/
theorem cEnLMC_neighbors_le_prob_bound {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hgf : Measurable (gradient f))
    {h η R1 R2 Mf Nstar ε : ℝ} {m : ℕ} (hm : 1 ≤ m) {Nz K : ℕ}
    (hNz1 : 1 ≤ Nz) (hNzN : Nz ≤ N) {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure q0] {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (i : Fin N)
    (hε : ∀ j : Fin N, P.real {ω | R2 / 4 < ‖cEnLMCPos f h η R1 R2 Mf Nstar
      (fun r ↦ x0 r ω) (fun k r ↦ ξ k r ω) m j -
      lmcPos f h (fun r ↦ x0 r ω) (fun k r ↦ ξ k r ω) m j‖} ≤ ε) :
    P.real {ω | cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
        (fun r ↦ x0 r ω) (fun k r ↦ ξ k r ω) m i ≤ K} ≤
      (1 - (Measure.infinitePi fun _ : ℕ ↦ lmcDriftLaw f h q0 m).real
        {w | K < ((Finset.Ico 1 Nz).filter (fun j ↦ ‖w j - w 0‖ < R2 / 2)).card}) +
        (Nz : ℝ) * ε := by
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  obtain ⟨k₀, rfl⟩ : ∃ k₀, m = k₀ + 1 := ⟨m - 1, by omega⟩
  have : IsProbabilityMeasure (lmcDriftLaw f h q0 (k₀ + 1)) :=
    isProbabilityMeasure_lmcDriftLaw hgf h q0 (k₀ + 1)
  let E := EuclideanSpace ℝ (Fin d)
  let φ : Fin Nz → Fin N := fun r ↦ Equiv.swap ⟨0, lt_of_lt_of_le hNz1 hNzN⟩ i (Fin.castLE hNzN r)
  have hφ_inj : Function.Injective φ :=
    (Equiv.swap _ _).injective.comp (Fin.castLE_injective hNzN)
  have hφ_zero : φ ⟨0, hNz1⟩ = i := Equiv.swap_apply_left _ _
  let φ_nat : ℕ → Fin N := fun k ↦ if hk : k < Nz then φ ⟨k, hk⟩ else i
  let pos :=
    fun ω j ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k₀ + 1) j
  let zpos := fun ω j ↦ lmcPos f h (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k₀ + 1) j
  let wLmc := fun ω j ↦ lmcDrift f h (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k₀ + 1) j
  let w :=
    fun ω j ↦ cEnLMCDrift f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k₀ + 1) j
  let A_lmc : Set Ω :=
    {ω | ((Finset.Ico 1 Nz).filter fun k ↦ ‖wLmc ω (φ_nat k) - wLmc ω i‖ < R2 / 2).card ≤ K}
  let B_bad : Set Ω := ⋃ r : Fin Nz, {ω | R2 / 4 < ‖pos ω (φ r) - zpos ω (φ r)‖}
  have hsub : {ω | cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
      (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k₀ + 1) i ≤ K} ⊆ A_lmc ∪ B_bad := fun ω hω ↦ by
    by_cases hbad : ω ∈ B_bad
    · exact Or.inr hbad
    · refine Or.inl ?_; simp only [Set.mem_ofPred_eq, not_exists, Set.mem_iUnion, not_lt, B_bad]
        at hbad
      refine le_trans ?_ (Set.mem_ofPred_eq.mp hω)
      rw [cEnLMCNeighborsAt_succ, cEnLMCNeighbors_def]
      refine Finset.card_le_card_of_injOn φ_nat (fun k hk ↦ ?_) fun k₁ hk₁ k₂ hk₂ heq ↦ ?_
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hk ⊢
        have hkNz : k < Nz := hk.1.2; have hφ_eq : φ_nat k = φ ⟨k, hkNz⟩ := by simp [φ_nat, hkNz]
        have hk0 : (⟨k, hkNz⟩ : Fin Nz) ≠ ⟨0, hNz1⟩ :=
          fun h0 ↦ (by omega : k ≠ 0) (congrArg Fin.val h0)
        refine ⟨Finset.mem_erase.mpr ⟨by rw [hφ_eq, ← hφ_zero]; exact fun h ↦ hk0 (hφ_inj h),
          Finset.mem_univ _⟩, ?_⟩
        have h_j := cEnLMCDrift_sub_lmcDrift_eq f h (fun s ↦ x0 s ω) (fun s t ↦ ξ s t ω)
          η R1 R2 Mf Nstar hm (φ ⟨k, hkNz⟩)
        have h_i : w ω i - wLmc ω i = pos ω (φ ⟨0, hNz1⟩) - zpos ω (φ ⟨0, hNz1⟩) := by
          rw [hφ_zero]; exact cEnLMCDrift_sub_lmcDrift_eq f h _ _ η R1 R2 Mf Nstar hm i
        have htri : ‖w ω (φ_nat k) - w ω i‖ ≤ ‖pos ω (φ ⟨k, hkNz⟩) - zpos ω (φ ⟨k, hkNz⟩)‖ +
            ‖wLmc ω (φ_nat k) - wLmc ω i‖ + ‖pos ω (φ ⟨0, hNz1⟩) - zpos ω (φ ⟨0, hNz1⟩)‖ := by
          rw [hφ_eq, show w ω (φ ⟨k, hkNz⟩) - w ω i = (w ω (φ ⟨k, hkNz⟩) - wLmc ω (φ ⟨k, hkNz⟩)) +
            (wLmc ω (φ ⟨k, hkNz⟩) - wLmc ω i) - (w ω i - wLmc ω i) by abel, h_j, h_i]
          exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        linarith [hbad ⟨k, hkNz⟩, hbad ⟨0, hNz1⟩, hk.2]
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂
        simp only [φ_nat, hk₁.1.2, hk₂.1.2, ↓reduceDIte] at heq
        exact congrArg Fin.val (hφ_inj heq)
  have hlaw_wLmc : ∀ j : Fin N, HasLaw (fun ω ↦ wLmc ω j) (lmcDriftLaw f h q0 (k₀ + 1)) P := by
    intro j
    have hm_s : Measurable (fun p : E × (ℕ → E) ↦ lmcDriftSingle f h p.1 p.2 (k₀ + 1)) :=
      measurable_lmcDriftSingle hgf h measurable_fst
        (fun k ↦ (measurable_pi_apply k).comp measurable_snd) (k₀ + 1)
    rw [show (fun ω ↦ wLmc ω j) = (fun p : E × (ℕ → E) ↦ lmcDriftSingle f h p.1 p.2 (k₀ + 1)) ∘
      fun ω ↦ (x0 j ω, fun k ↦ ξ k j ω) from funext fun ω ↦ lmcDrift_eq_single f h _ _ (k₀ + 1) j]
    exact (hasLaw_map hm_s.aemeasurable).comp (hNoise.hasLaw_particleStream j)
  let μ_inf := Measure.infinitePi fun _ : ℕ ↦ lmcDriftLaw f h q0 (k₀ + 1)
  have hmap_fin : P.map (fun ω (r : Fin Nz) ↦ wLmc ω (φ r)) =
      μ_inf.map (fun w (r : Fin Nz) ↦ w r.1) := by
    rw [((hNoise.iIndepFun_lmcDrift f h hgf (k₀ + 1)).precomp hφ_inj).map_fun_eq_pi_map
        fun r ↦ (hlaw_wLmc (φ r)).aemeasurable, ((TauCeti.Probability.iIndepFun_eval_infinitePi
        _).precomp Fin.val_injective).map_fun_eq_pi_map
        fun r ↦ (measurePreserving_eval_infinitePi _ r.1).aemeasurable]
    congr 1; ext1 r
    rw [(hlaw_wLmc (φ r)).map_eq, (measurePreserving_eval_infinitePi _ r.1).map_eq]
  let z0 : Fin Nz := ⟨0, hNz1⟩
  let S_fin : Set (Fin Nz → E) :=
    {v | K < ((Finset.univ.filter fun r : Fin Nz ↦ r ≠ z0 ∧ ‖v r - v z0‖ < R2 / 2)).card}
  have hS_meas : MeasurableSet S_fin := by
    have hS_eq : S_fin = (fun v : Fin Nz → E ↦ ∑ r : Fin Nz,
        if r = z0 then 0 else if ‖v r - v z0‖ < R2 / 2 then 1 else 0) ⁻¹' Set.Ioi K := by
      ext v
      simp only [S_fin, Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, Finset.card_filter]
      exact iff_of_eq (congrArg (K < ·) (Finset.sum_congr rfl fun r _ ↦ by
        by_cases hr : r = z0 <;> simp [hr]))
    exact hS_eq ▸ measurableSet_Ioi.preimage (Finset.measurable_sum _ fun r _ ↦
      if hr : r = z0 then by simp [hr] else by
        simp only [hr, ↓reduceIte]; exact Measurable.ite (measurableSet_lt
          ((measurable_pi_apply r).sub (measurable_pi_apply z0)).norm measurable_const)
          measurable_const measurable_const)
  have hcard_bij : ∀ v : ℕ → E, ((Finset.Ico 1 Nz).filter fun k ↦ ‖v k - v 0‖ < R2 / 2).card =
      (Finset.univ.filter fun r : Fin Nz ↦ r ≠ z0 ∧ ‖v r.1 - v 0‖ < R2 / 2).card := fun v ↦
    Finset.card_bij (fun k hk ↦ ⟨k, (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2⟩)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_univ,
        true_and] at hk ⊢; exact ⟨fun h0 ↦ (by omega : k ≠ 0) (congrArg Fin.val h0), hk.2⟩)
      (fun _ _ _ _ h ↦ by simpa using congrArg Fin.val h) (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦
          hr.1 (Fin.ext h0), r.2⟩, hr.2⟩, Fin.ext rfl⟩)
  have hP_compl : A_lmc = ((fun ω (r : Fin Nz) ↦ wLmc ω (φ r)) ⁻¹' S_fin)ᶜ := by
    ext ω
    have hL : ω ∈ A_lmc ↔
        ((Finset.Ico 1 Nz).filter fun k ↦ ‖wLmc ω (φ_nat k) - wLmc ω i‖ < R2 / 2).card ≤ K :=
      Iff.rfl
    have hR : ω ∈ ((fun ω (r : Fin Nz) ↦ wLmc ω (φ r)) ⁻¹' S_fin)ᶜ ↔
        (Finset.univ.filter fun r : Fin Nz ↦
          r ≠ z0 ∧ ‖wLmc ω (φ r) - wLmc ω (φ z0)‖ < R2 / 2).card ≤ K := by
      change ¬ (K < _) ↔ _; exact not_lt
    rw [hL, hR, show wLmc ω i = wLmc ω (φ_nat 0) by simp [φ_nat, hφ_zero],
      hcard_bij (fun k ↦ wLmc ω (φ_nat k))]
    exact iff_of_eq (congrArg (· ≤ K) (congrArg Finset.card
      (Finset.filter_congr fun (r : Fin Nz) _ ↦ by simp [φ_nat, r.2, z0, hφ_zero])))
  have hμ_compl : {w : ℕ → E | K < ((Finset.Ico 1 Nz).filter fun j ↦
      ‖w j - w 0‖ < R2 / 2).card} = (fun w (r : Fin Nz) ↦ w r.1) ⁻¹' S_fin := by
    ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_fin, z0, hcard_bij w]
  have hm_P : Measurable (fun ω (r : Fin Nz) ↦ wLmc ω (φ r)) := measurable_pi_iff.mpr fun r ↦
    (measurable_pi_apply (φ r)).comp (measurable_lmcDrift hgf h hNoise.measurable_x0
      hNoise.measurable_xi (k₀ + 1))
  have hA_eq : P.real A_lmc = 1 - μ_inf.real
      {w | K < ((Finset.Ico 1 Nz).filter fun j ↦ ‖w j - w 0‖ < R2 / 2).card} := by
    rw [hP_compl, probReal_compl_eq_one_sub (hS_meas.preimage hm_P),
      ← map_measureReal_apply hm_P hS_meas, hmap_fin,
      map_measureReal_apply (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1) hS_meas,
      ← hμ_compl]
  have hB_le : P.real B_bad ≤ (Nz : ℝ) * ε := (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun r _ ↦ hε (φ r)).trans_eq (by simp))
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add hA_eq.le hB_le))

/-- Single-step excess-above-bias recursion: for `b = L * d / (2 * μ)`,
`excess(m, i, ω) = max 0 (‖x^m_i ω - z^m_i ω‖ - b * η)` is integrable and contracts by
`(1 - μ * h)` up to the neighbor-dependent fluctuation bound. -/
theorem cEnLMC_excess_step_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf fStar Nstar μ L : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hhL : h ≤ 1 / L) (hη : 0 < η) (hR1 : 0 ≤ R1) (hηR2 : η ≤ R2)
    (hMf : fStar ≤ Mf) (hNstar : 0 < Nstar) (hμ : 0 < μ) (hL : 0 < L)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_min : ∀ x, fStar ≤ f x)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    let b : ℝ := L * (d : ℝ) / (2 * μ)
    let excess : ℕ → Ω → ℝ := fun r ω ↦ max 0
      (‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) r i -
        lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) r i‖ - b * η)
    Integrable (excess m) P ∧ Integrable (excess (m + 1)) P ∧
      ∫ ω, excess (m + 1) ω ∂P ≤ (1 - μ * h) * ∫ ω, excess m ω ∂P + h *
        (√(2 * R1 ^ d * (d : ℝ) ^ 2 * L * (Mf - fStar) / η ^ d) +
          √(R1 ^ d * (d : ℝ) ^ 2 * L ^ 2 * η ^ 2 / η ^ d)) *
        Real.exp (R2 * (R2 + R1) / (2 * h)) *
        √(∫ ω, (if Nstar ≤ (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
            (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)
          then (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
            (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)⁻¹ else 0) ∂P) := by
  intro b excess; have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  have hsmooth := hasLipschitzGrad_of_diff_lip hL.le hf_diff hf_lip
  have hμL : μ ≤ L := hf_sc.le_of_hasLipschitzGrad hsmooth
  have hh_step : h ≤ 2 / (μ + L) := hhL.trans <| by
    rw [one_div, le_div_iff₀ (add_pos hμ hL), inv_mul_le_iff₀ hL]; linarith
  have hcontr_nn : 0 ≤ 1 - μ * h := sub_nonneg.mpr <| by
    nlinarith [mul_le_mul_of_nonneg_right hμL hh.le, (le_div_iff₀' hL).mp hhL]
  have hex_int : ∀ r : ℕ, Integrable (excess r) P := fun r ↦ by
    refine (cEnLMC_dist_lmc_stronglyConvex hd hh hhL hη hR1 hηR2 hMf hNstar hμ hL hf_diff hf_lip
      hf_sc hf_min hNoise r i).1.mono' (measurable_const.max ((measurable_cEnLMCPos_sub_lmcPos
      hf_diff hL.le hf_lip h η R1 R2 Mf Nstar hNoise.measurable_x0 hNoise.measurable_xi
      r i).norm.sub measurable_const)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (norm_nonneg _) (sub_le_self _ (by dsimp [b]; positivity))
  have hfluct := cEnLMC_fluctuation_integrable_and_le hd hh hη hR1 hηR2 hMf hNstar hL
    hf_diff hf_lip hf_min hNoise m i
  have hpt : ∀ ω, excess (m + 1) ω ≤ (1 - μ * h) * excess m ω +
      h * ‖cEnLMCFluctAt f h η R1 R2 Mf Nstar x0 ξ m i ω‖ := fun ω ↦ by
    let xm := cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i
    let zm := lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i
    have hgrad : ‖(xm - zm) - h • (gradient f xm - gradient f zm)‖ ≤
        (1 - μ * h) * ‖xm - zm‖ := by
      rw [show (xm - zm) - h • (gradient f xm - gradient f zm) =
          (xm - h • gradient f xm) - (zm - h • gradient f zm) by rw [smul_sub]; abel]
      exact TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
        hμ hL hf_sc hsmooth hh.le hh_step xm zm
    have hsplit : ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω)
        (m + 1) i - lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) (m + 1) i‖ ≤
        (1 - μ * h) * ‖xm - zm‖ + h * (L * η * (d : ℝ) / 2) +
          h * ‖cEnLMCFluctAt f h η R1 R2 Mf Nstar x0 ξ m i ω‖ := by
      rw [cEnLMCPos_sub_lmcPos_succ, cEnLMCErrorAt_eq_discBias_add_fluctAt, smul_add, ← add_assoc]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hh.le]
      exact add_le_add (add_le_add hgrad (mul_le_mul_of_nonneg_left
        (norm_cEnLMCDiscBias_le_half hη hf_diff hf_lip x0 ξ m i ω) hh.le)) le_rfl
    have hbal : (1 - μ * h) * (b * η) + h * (L * η * (d : ℝ) / 2) = b * η := by
      dsimp only [b]; field_simp [hμ.ne']; ring
    have hu_le : ‖xm - zm‖ ≤ excess m ω + b * η := by
      linarith [le_max_right (0 : ℝ) (‖xm - zm‖ - b * η)]
    exact max_le (add_nonneg (mul_nonneg hcontr_nn (le_max_left _ _))
      (mul_nonneg hh.le (norm_nonneg _)))
      (by nlinarith [mul_le_mul_of_nonneg_left hu_le hcontr_nn])
  have hint_mono := integral_mono (hex_int (m + 1))
    (((hex_int m).const_mul (1 - μ * h)).add (hfluct.1.const_mul h)) hpt
  rw [Pi.add_def, integral_add ((hex_int m).const_mul _) (hfluct.1.const_mul h),
    integral_const_mul, integral_const_mul] at hint_mono
  exact ⟨hex_int m, hex_int (m + 1), hint_mono.trans (by
    nlinarith [mul_le_mul_of_nonneg_left hfluct.2 hh.le])⟩

private lemma integral_inv_neighbors_le_cutoff {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f)
    {L : ℝ} (hL : 0 ≤ L) (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f))
    {h η R1 R2 Mf Nstar : ℝ} (hNstar : 0 < Nstar)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) (K : ℕ) :
    ∫ ω, (if Nstar ≤ (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)
      then (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)⁻¹ else 0) ∂P ≤
      ((K : ℝ) + 1)⁻¹ + Nstar⁻¹ * P.real {ω | cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i ≤ K} := by
  classical
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  let N_fn : Ω → ℕ := fun ω ↦
    cEnLMCNeighborsAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i
  have hN_meas : Measurable N_fn := by
    cases m with
    | zero => simp [N_fn, cEnLMCNeighborsAt_zero]
    | succ k =>
      simp only [N_fn, cEnLMCNeighborsAt_succ]
      exact (measurable_cEnLMCNeighbors R2 i).comp (measurable_cEnLMCDrift
        hf_diff.continuous.measurable hf_lip.continuous.measurable h η R1 R2 Mf Nstar
        hNoise.measurable_x0 hNoise.measurable_xi (k + 1))
  let φ : Ω → ℝ := fun ω ↦ if Nstar ≤ (N_fn ω : ℝ) then (N_fn ω : ℝ)⁻¹ else 0
  have hφ_int : Integrable φ P := Integrable.of_bound
    (Measurable.ite (measurableSet_le measurable_const (measurable_from_top.comp hN_meas))
      (measurable_from_top.comp hN_meas).inv measurable_const).aestronglyMeasurable Nstar⁻¹
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (by dsimp only [φ]; split_ifs <;> positivity)]
      dsimp only [φ]; split_ifs with hle <;> [exact inv_anti₀ hNstar hle; positivity])
  let S : Set Ω := {ω | N_fn ω ≤ K}
  have hS_meas : MeasurableSet S := measurableSet_le hN_meas measurable_const
  have hpt : ∀ ω, φ ω ≤ ((K : ℝ) + 1)⁻¹ + S.indicator (fun _ ↦ Nstar⁻¹) ω := fun ω ↦ by
    dsimp only [φ]; by_cases hK : N_fn ω ≤ K
    · rw [Set.indicator_of_mem (by simpa [S] using hK)]
      split_ifs with hle <;> [linarith [inv_anti₀ hNstar hle,
        show (0 : ℝ) ≤ ((K : ℝ) + 1)⁻¹ by positivity]; positivity]
    · have hK1 : (K : ℝ) + 1 ≤ N_fn ω := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge hK)
      rw [Set.indicator_of_notMem (by simpa [S] using hK), add_zero]
      split_ifs with hle <;> [exact inv_anti₀ (by positivity) hK1; positivity]
  refine (integral_mono hφ_int ((integrable_const _).add
    ((integrable_const Nstar⁻¹).indicator hS_meas)) hpt).trans_eq ?_
  rw [Pi.add_def, integral_add (integrable_const _)
    ((integrable_const Nstar⁻¹).indicator hS_meas), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_indicator_const Nstar⁻¹ hS_meas, smul_eq_mul,
    mul_comm _ Nstar⁻¹]

/-- For every fixed step size `η ∈ (0, μ * R2 / (4 * L * d)]` and every step `m : ℕ`, both the
maximal expected excess above bias `(L * d / (2 * μ)) * η` and (for `m ≥ 1`) the maximal
probability `P(N^m_i ≤ K)` vanish uniformly in `i` as `N → ∞`. -/
theorem cEnLMC_neighbor_prob_tendsto_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h η R1 R2 Mf fStar Nstar μ L : ℝ} (hd : 0 < d) (hh : 0 < h) (hhL : h ≤ 1 / L) (hη : 0 < η)
    (hR2 : 0 < R2) (hη_le : η ≤ μ * R2 / (4 * L * d)) (hR1 : 0 ≤ R1) (hMf : fStar ≤ Mf)
    (hNstar : 0 < Nstar) (hμ : 0 < μ) (hL : 0 < L) (hf_diff : Differentiable ℝ f)
    (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f)) (hf_sc : StrongConvexOn Set.univ μ f)
    (hf_min : ∀ x, fStar ≤ f x) {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure q0] {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {x0 : ∀ N, Fin N → Ω N → EuclideanSpace ℝ (Fin d)}
    {ξ : ∀ N, ℕ → Fin N → Ω N → EuclideanSpace ℝ (Fin d)}
    (hNoise : ∀ N, IsParticleNoise q0 (x0 N) (ξ N) (P N)) (m : ℕ) :
    let b : ℝ := L * (d : ℝ) / (2 * μ)
    Tendsto (fun N ↦ ⨆ i : Fin N, ∫ ω, max 0 (‖cEnLMCPos f h η R1 R2 Mf Nstar
        (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m i -
        lmcPos f h (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m i‖ - b * η) ∂(P N))
      atTop (𝓝 0) ∧
    (1 ≤ m → ∀ K : ℕ, Tendsto (fun N ↦ ⨆ i : Fin N, (P N).real {ω | cEnLMCNeighborsAt f h η
        R1 R2 Mf Nstar (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m i ≤ K})
      atTop (𝓝 0)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  have hμL : μ ≤ L :=
    hf_sc.le_of_hasLipschitzGrad (hasLipschitzGrad_of_diff_lip hL.le hf_diff hf_lip)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hηR2 : η ≤ R2 := le_R2_of_le_threshold hd hμL hL hR2.le hη_le
  let b : ℝ := L * (d : ℝ) / (2 * μ)
  have hbη_le : b * η ≤ R2 / 8 := calc
    b * η ≤ b * (μ * R2 / (4 * L * d)) := mul_le_mul_of_nonneg_left hη_le (by positivity)
    _ = R2 / 8 := by dsimp only [b]; field_simp [hμ.ne', hL.ne', hd_ge1]; ring
  let diff : ℕ → ∀ N, Fin N → Ω N → ℝ := fun r N i ω ↦
    ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) r i -
      lmcPos f h (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) r i‖
  let exc : ℕ → ∀ N, Fin N → ℝ := fun r N i ↦ ∫ ω, max 0 (diff r N i ω - b * η) ∂(P N)
  let prob : ℕ → ℕ → ∀ N, Fin N → ℝ := fun r K N i ↦ (P N).real {ω | cEnLMCNeighborsAt f h η
    R1 R2 Mf Nstar (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) r i ≤ K}
  have h_ex_nn : ∀ r N i, 0 ≤ exc r N i := fun _ _ _ ↦ integral_nonneg fun _ ↦ le_max_left _ _
  have h_pr_nn : ∀ r K N i, 0 ≤ prob r K N i := fun _ _ _ _ ↦ measureReal_nonneg
  have h_exc0 : ∀ r : ℕ, (∀ N i ω, diff r N i ω = 0) →
      Tendsto (fun N ↦ ⨆ i : Fin N, exc r N i) atTop (𝓝 0) := fun r hz ↦ by
    rw [show (fun N ↦ ⨆ i : Fin N, exc r N i) = fun _ ↦ 0 from funext fun N ↦ le_antisymm
      (iSup_fin_le_of_nonneg le_rfl fun i ↦ by
        simp only [exc, hz, zero_sub]
        rw [max_eq_left (by dsimp [b]; linarith [show 0 ≤ b * η by dsimp [b]; positivity]),
          integral_zero]) (iSup_fin_nonneg (h_ex_nn r N))]
    exact tendsto_const_nhds
  have h_ind : ∀ r : ℕ, Tendsto (fun N ↦ ⨆ i : Fin N, exc r N i) atTop (𝓝 0) ∧
      (1 ≤ r → ∀ K : ℕ, Tendsto (fun N ↦ ⨆ i : Fin N, prob r K N i) atTop (𝓝 0)) := by
    intro r; induction r with
    | zero => exact ⟨h_exc0 0 fun _ _ _ ↦ by simp [diff], fun h0 ↦ absurd h0 (by decide)⟩
    | succ r ih =>
      have hex_succ : Tendsto (fun N ↦ ⨆ i : Fin N, exc (r + 1) N i) atTop (𝓝 0) := by
        rcases r with _ | k
        · exact h_exc0 1 fun _ _ _ ↦ by simp [diff, cEnLMCPos_one_eq_lmcPos_one]
        · let C_fl : ℝ := h * (√(2 * R1 ^ d * (d : ℝ) ^ 2 * L * (Mf - fStar) / η ^ d) +
              √(R1 ^ d * (d : ℝ) ^ 2 * L ^ 2 * η ^ 2 / η ^ d)) *
            Real.exp (R2 * (R2 + R1) / (2 * h))
          have hC_nn : 0 ≤ C_fl := by positivity
          have hcontr_nn : 0 ≤ 1 - μ * h := sub_nonneg.mpr <| by
            nlinarith [mul_le_mul_of_nonneg_right hμL hh.le, (le_div_iff₀' hL).mp hhL]
          let invFn : ∀ N, Fin N → Ω N → ℝ := fun N i ω ↦
            if Nstar ≤ (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
              (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) (k + 1) i : ℝ)
            then (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
              (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) (k + 1) i : ℝ)⁻¹ else 0
          let invN : ℕ → ℝ := fun N ↦ ⨆ i : Fin N, ∫ ω, invFn N i ω ∂(P N)
          have hinvN_nn : ∀ N, 0 ≤ invN N := fun N ↦ iSup_fin_nonneg fun i ↦
            integral_nonneg fun ω ↦ by dsimp only [invFn]; split_ifs <;> positivity
          have hinvN_tend : Tendsto invN atTop (𝓝 0) := by
            rw [Metric.tendsto_atTop]; intro ε hε
            obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
            obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (ih.2 (Nat.succ_pos k) K)
              (ε / 2 * Nstar) (by positivity)
            refine ⟨N₀, fun N hN ↦ ?_⟩
            have h_inv_le : invN N ≤ ((K : ℝ) + 1)⁻¹ + Nstar⁻¹ *
                ⨆ j : Fin N, prob (k + 1) K N j :=
              iSup_fin_le_of_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity)
                (iSup_fin_nonneg (h_pr_nn _ _ N)))) fun i ↦ by
                have : Nonempty (Fin N) := ⟨i⟩
                exact (integral_inv_neighbors_le_cutoff hf_diff hL.le hf_lip hNstar (hNoise N)
                  (k + 1) i K).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_ciSup
                    (f := fun j : Fin N ↦ prob (k + 1) K N j) (Finite.bddAbove_range _) i)
                    (inv_nonneg.2 hNstar.le)))
            have h_pr_lt := hN₀ N hN
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (iSup_fin_nonneg (h_pr_nn _ _ N))] at h_pr_lt
            have h_K1 : ((K : ℝ) + 1)⁻¹ < ε / 2 := by simpa only [one_div] using hK
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (hinvN_nn N)]
            calc invN N ≤ ((K : ℝ) + 1)⁻¹ + Nstar⁻¹ * (ε / 2 * Nstar) := by
                  nlinarith [inv_nonneg.2 hNstar.le]
              _ < ε := by rw [mul_comm, mul_assoc, mul_inv_cancel₀ hNstar.ne', mul_one]; linarith
          have hstep_le : ∀ N, ⨆ i : Fin N, exc (k + 1 + 1) N i ≤
              (1 - μ * h) * (⨆ j : Fin N, exc (k + 1) N j) + C_fl * √(invN N) := fun N ↦
            iSup_fin_le_of_nonneg (add_nonneg
              (mul_nonneg hcontr_nn (iSup_fin_nonneg (h_ex_nn _ _)))
              (mul_nonneg hC_nn (Real.sqrt_nonneg _))) fun i ↦ by
              have : Nonempty (Fin N) := ⟨i⟩
              exact (cEnLMC_excess_step_le hd hh hhL hη hR1 hηR2 hMf hNstar hμ hL hf_diff hf_lip
                hf_sc hf_min (hNoise N) (k + 1) i).2.2.trans (add_le_add
                  (mul_le_mul_of_nonneg_left (le_ciSup (f := fun j : Fin N ↦ exc (k + 1) N j)
                    (Finite.bddAbove_range _) i) hcontr_nn)
                  (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_ciSup
                    (f := fun j : Fin N ↦ ∫ ω, invFn N j ω ∂(P N))
                    (Finite.bddAbove_range _) i)) hC_nn))
          have hrhs_tend : Tendsto (fun N ↦ (1 - μ * h) * (⨆ j : Fin N, exc (k + 1) N j) +
              C_fl * √(invN N)) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds.mul ih.1).add
              (tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp hinvN_tend))
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
            (.of_forall fun N ↦ iSup_fin_nonneg (h_ex_nn _ _)) (.of_forall hstep_le)
      refine ⟨hex_succ, fun _ K ↦ ?_⟩
      let ε_N : ℕ → ℝ := fun N ↦ (8 / R2) * ⨆ j : Fin N, exc (r + 1) N j
      have hε_lim : Tendsto ε_N atTop (𝓝 0) := by
        simpa [ε_N] using tendsto_const_nhds.mul hex_succ
      let μ_inf := Measure.infinitePi fun _ : ℕ ↦ lmcDriftLaw f h q0 (r + 1)
      have : IsProbabilityMeasure (lmcDriftLaw f h q0 (r + 1)) :=
        isProbabilityMeasure_lmcDriftLaw hf_lip.continuous.measurable h q0 (r + 1)
      let tail : ℕ → ℝ := fun Nz ↦ 1 - μ_inf.real
        {w | K < ((Finset.Ico 1 Nz).filter (fun j ↦ ‖w j - w 0‖ < R2 / 2)).card}
      have h_tail_lim : Tendsto tail atTop (𝓝 0) := by
        simpa [tail] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_measure_card_ball_gt_one (P := μ_inf) (ν := lmcDriftLaw f h q0 (r + 1))
            (half_pos hR2) K (TauCeti.Probability.iIndepFun_eval_infinitePi _)
            fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩)
      have h_prob_le : ∀ Nz N : ℕ, 1 ≤ Nz → Nz ≤ N →
          ⨆ i : Fin N, prob (r + 1) K N i ≤ tail Nz + (Nz : ℝ) * ε_N N := fun Nz N hNz hNNz ↦ by
        have : IsProbabilityMeasure (P N) := (hNoise N).isProbabilityMeasure
        refine iSup_fin_le_of_nonneg (add_nonneg (sub_nonneg.mpr measureReal_le_one)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
            (iSup_fin_nonneg (h_ex_nn (r + 1) N))))) fun i ↦
          cEnLMC_neighbors_le_prob_bound hf_lip.continuous.measurable (Nat.succ_pos r)
            hNz hNNz (hNoise N) i fun j ↦ ?_
        have hex_int := (cEnLMC_excess_step_le hd hh hhL hη hR1 hηR2 hMf hNstar hμ hL
          hf_diff hf_lip hf_sc hf_min (hNoise N) r j).2.1
        have hsub_ev : {ω | R2 / 4 < diff (r + 1) N j ω} ⊆
            {ω | R2 / 8 < max 0 (diff (r + 1) N j ω - b * η)} := fun ω hω ↦ by
          rw [Set.mem_ofPred_eq] at hω ⊢; exact lt_max_of_lt_right (by linarith [hbη_le])
        have hmark : (P N).real {ω | R2 / 4 < diff (r + 1) N j ω} ≤
            (8 / R2) * exc (r + 1) N j := by
          refine (measureReal_mono hsub_ev).trans ((markov_measureReal_gt_le
            (fun _ ↦ le_max_left _ _) hex_int (by positivity)).trans_eq ?_)
          rw [div_div_eq_mul_div, mul_div_assoc, mul_comm]
        have : Nonempty (Fin N) := ⟨j⟩
        exact hmark.trans (mul_le_mul_of_nonneg_left (le_ciSup (f := fun s : Fin N ↦
          exc (r + 1) N s) (Finite.bddAbove_range _) j) (by positivity))
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨Nz₀, hNz₀⟩ := Metric.tendsto_atTop.mp h_tail_lim (ε / 2) (half_pos hε)
      let Nz : ℕ := max Nz₀ 1
      have htail_lt := hNz₀ Nz (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)] at htail_lt
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (by simpa using tendsto_const_nhds.mul hε_lim :
        Tendsto (fun N ↦ (Nz : ℝ) * ε_N N) atTop (𝓝 0)) (ε / 2) (half_pos hε)
      refine ⟨max Nz N₁, fun N hN ↦ ?_⟩
      have h_mul_lt := hN₁ N ((le_max_right Nz N₁).trans hN)
      rw [Real.dist_eq, sub_zero] at h_mul_lt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (iSup_fin_nonneg (h_pr_nn _ _ N))]
      exact (h_prob_le Nz N (le_max_right _ _) ((le_max_left Nz N₁).trans hN)).trans_lt
        (by linarith [le_abs_self ((Nz : ℝ) * ε_N N)])
  exact h_ind m

/-- Iterated limit of the `L^1` coupling discrepancy: for every fixed horizon `M : ℕ`, at any
small `η ∈ (0, μ * R2 / (4 * L * d)]` the asymptotic discrepancy as `N → ∞` is at most
`(L * d / (2 * μ)) * η`, and hence vanishes as `η → 0⁺`. -/
theorem cEnLMC_dist_lmc_iterated_tendsto_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h R1 R2 Mf fStar Nstar μ L : ℝ} (hd : 0 < d) (hh : 0 < h) (hhL : h ≤ 1 / L)
    (hR2 : 0 < R2) (hR1 : 0 ≤ R1) (hMf : fStar ≤ Mf) (hNstar : 0 < Nstar)
    (hμ : 0 < μ) (hL : 0 < L) (hf_diff : Differentiable ℝ f)
    (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f)) (hf_sc : StrongConvexOn Set.univ μ f)
    (hf_min : ∀ x, fStar ≤ f x) {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure q0] {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {x0 : ∀ N, Fin N → Ω N → EuclideanSpace ℝ (Fin d)}
    {ξ : ∀ N, ℕ → Fin N → Ω N → EuclideanSpace ℝ (Fin d)}
    (hNoise : ∀ N, IsParticleNoise q0 (x0 N) (ξ N) (P N)) (M : ℕ) :
    (∀ {η : ℝ}, 0 < η → η ≤ μ * R2 / (4 * L * d) →
      Filter.limsup (fun N ↦ ⨆ m : Fin (M + 1), ⨆ i : Fin N, ∫ ω,
        ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i -
          lmcPos f h (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i‖ ∂(P N)) atTop ≤
        (L * (d : ℝ) / (2 * μ)) * η) ∧
    Tendsto (fun η ↦ Filter.limsup (fun N ↦ ⨆ m : Fin (M + 1), ⨆ i : Fin N, ∫ ω,
      ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i -
        lmcPos f h (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i‖ ∂(P N)) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  have hμL : μ ≤ L :=
    hf_sc.le_of_hasLipschitzGrad (hasLipschitzGrad_of_diff_lip hL.le hf_diff hf_lip)
  have hsmall_R2 : ∀ {η : ℝ}, η ≤ μ * R2 / (4 * L * d) → η ≤ R2 :=
    fun hη_le ↦ le_R2_of_le_threshold hd hμL hL hR2.le hη_le
  let b : ℝ := L * (d : ℝ) / (2 * μ)
  let D : ℝ → ℕ → ℝ := fun η N ↦ ⨆ m : Fin (M + 1), ⨆ i : Fin N, ∫ ω,
    ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i -
      lmcPos f h (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i‖ ∂(P N)
  have hD_nn : ∀ η N, 0 ≤ D η N := fun η N ↦ le_ciSup_of_le (Finite.bddAbove_range _) 0
    (iSup_fin_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  have hbound : ∀ {η : ℝ}, 0 < η → η ≤ μ * R2 / (4 * L * d) →
      Filter.limsup (D η) atTop ≤ b * η := fun {η} hη hη_le ↦ by
    have hηR2 : η ≤ R2 := hsmall_R2 hη_le
    let exc : Fin (M + 1) → ∀ N, Fin N → ℝ := fun m N i ↦ ∫ ω, max 0
      (‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i -
        lmcPos f h (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i‖ - b * η) ∂(P N)
    have hexc_tend : Tendsto (fun N ↦ ⨆ m : Fin (M + 1), ⨆ i : Fin N, exc m N i) atTop (𝓝 0) :=
      tendsto_iSup_of_finite (fun _ _ ↦ iSup_fin_nonneg fun _ ↦ integral_nonneg fun _ ↦
        le_max_left _ _) fun m ↦ (cEnLMC_neighbor_prob_tendsto_zero hd hh hhL hη hR2 hη_le hR1 hMf
          hNstar hμ hL hf_diff hf_lip hf_sc hf_min hNoise m.1).1
    have hD_le : ∀ N, D η N ≤ (⨆ m : Fin (M + 1), ⨆ i : Fin N, exc m N i) + b * η := fun N ↦
      ciSup_le fun m ↦ iSup_fin_le_of_nonneg (add_nonneg (le_ciSup_of_le (Finite.bddAbove_range _)
        0 (iSup_fin_nonneg fun _ ↦ integral_nonneg fun _ ↦ le_max_left _ _))
        (by dsimp [b]; positivity)) fun i ↦ by
        have hint_exc := (cEnLMC_excess_step_le hd hh hhL hη hR1 hηR2 hMf hNstar hμ hL hf_diff
          hf_lip hf_sc hf_min (hNoise N) m.1 i).1
        have hint_d := (cEnLMC_dist_lmc_stronglyConvex hd hh hhL hη hR1 hηR2 hMf hNstar hμ hL
          hf_diff hf_lip hf_sc hf_min (hNoise N) m.1 i).1
        have : IsProbabilityMeasure (P N) := (hNoise N).isProbabilityMeasure
        have hint_mono := integral_mono hint_d (hint_exc.add (integrable_const (b * η)))
          fun ω ↦ by
            dsimp only [Pi.add_apply, b]
            linarith [le_max_right (0 : ℝ) (‖cEnLMCPos f h η R1 R2 Mf Nstar
              (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i - lmcPos f h
              (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i‖ - (L * (d : ℝ) / (2 * μ)) * η)]
        rw [Pi.add_def, integral_add hint_exc (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul] at hint_mono
        exact hint_mono.trans (add_le_add (le_iSup2_fin (fun m' j ↦ exc m' N j) m i) le_rfl)
    have hrhs_tend : Tendsto (fun N ↦ (⨆ m : Fin (M + 1), ⨆ i : Fin N, exc m N i) + b * η)
        atTop (𝓝 (b * η)) := by simpa using hexc_tend.add tendsto_const_nhds
    exact (limsup_le_limsup (.of_forall hD_le) (isCoboundedUnder_le_of_eventually_le atTop
      (.of_forall (hD_nn η))) hrhs_tend.isBoundedUnder_le).trans_eq hrhs_tend.limsup_eq
  have hlim_rhs : Tendsto (fun η ↦ b * η) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := b)).mul
      (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0))
  have hev_nn : ∀ᶠ η in 𝓝[>] 0, 0 ≤ Filter.limsup (D η) atTop := by
    filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < μ * R2 / (4 * L * d))] with η hη
    have hη_pos : 0 < η := hη.1
    exact (limsup_bounds (l := atTop) (hD_nn η) fun N ↦ ciSup2_le_of_nonneg
      (fun m i ↦ (cEnLMC_dist_lmc_stronglyConvex hd hh hhL hη.1 hR1 (hsmall_R2 hη.2) hMf hNstar
        hμ hL hf_diff hf_lip hf_sc hf_min (hNoise N) m.1 i).2)
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) (by positivity))).1
  have hev_le : ∀ᶠ η in 𝓝[>] 0, Filter.limsup (D η) atTop ≤ b * η := by
    filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < μ * R2 / (4 * L * d))] with η hη
    exact hbound hη.1 hη.2
  exact ⟨hbound, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs hev_nn
    hev_le⟩

end

end Papers.arxiv_2102_04279
