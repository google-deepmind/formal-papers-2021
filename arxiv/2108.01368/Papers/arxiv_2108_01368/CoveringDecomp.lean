/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajil Jalal, Marius Arvinte, Giannis Daras,
   Eric Price, Alexandros G. Dimakis, Jonathan I. Tamir, "Robust Compressed Sensing MRI with
   Deep Generative Priors", arXiv:2108.01368 (v2), https://arxiv.org/abs/2108.01368. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01368.PosteriorTransfer

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ball-Partition Covering Decomposition and Measurement Integrability Helpers

This module provides the covering-coupling mixture decomposition and measure-theoretic
integrability tools needed for the proof of Theorem 3.3 (`\label{thm: main}`, Section 3 and
Appendix B, `main.tex:991-1111`) of Jalal et al. (`arXiv:2108.01368v2`):

* `posteriorFailureProbAt_antitone_radius`, `posteriorFailureProbAt_add_smul`, and
  `integral_posteriorFailureProbAt_finsetSum`: monotonicity, convex-combination linearity, and
  finite-mixture linearity of `posteriorFailureProbAt`.
* `covering_coupling_mixture_decomp`: given an `(r, 0)`-cover of `R` of size at most `k` and
  `W_∞(R, P) ≤ ε` on a Polish pseudometric space, decomposes `P` into a finite convex mixture
  `∑ i ∈ I, q_i Γ_i` (`I.card ≤ k`) where each `Γ_i` is supported in a closed `(r + ε)`-ball.
* Shared Gaussian density integrability and total variation measurability lemmas used in the
  componentwise posterior bound.

All results are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2108_01368

/-! ### Basic Properties and Linearity of `posteriorFailureProbAt` -/

/-- Rescaling any finite measure by `ENNReal.ofReal c` yields a finite measure. -/
lemma isFiniteMeasure_ofReal_smul {α : Type*} [MeasurableSpace α] (c : ℝ) (μ : Measure α)
    [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)⟩

/-- Increasing the error threshold `r` cannot increase `posteriorFailureProbAt`. -/
theorem posteriorFailureProbAt_antitone_radius {m n : ℕ}
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure Q]
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    [IsMarkovKernel K]
    (A : Matrix (Fin m) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin m)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    posteriorFailureProbAt Q K A w r₂ ≤ posteriorFailureProbAt Q K A w r₁ := by
  have hm : ∀ r : ℝ, Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      (K (A, Matrix.toEuclideanLin A x + w)).real {xHat | r ≤ ‖x - xHat‖}) := by
    intro r
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        ((A, Matrix.toEuclideanLin A x + w), x)) :=
      (continuous_const.prodMk
        ((Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.add continuous_const)).prodMk
        continuous_id
    exact (measurable_kernel_tail_eval K r).comp hcont.measurable
  have hint : ∀ r : ℝ, Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (K (A, Matrix.toEuclideanLin A x + w)).real {xHat | r ≤ ‖x - xHat‖}) Q := fun r =>
    Integrable.of_bound (hm r).aestronglyMeasurable 1 (ae_of_all _ fun _ => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  simp only [posteriorFailureProbAt_def]
  refine integral_mono (hint r₂) (hint r₁) fun x => measureReal_mono fun xHat hxHat => ?_
  exact hr.trans hxHat

/-- Linearity of `posteriorFailureProbAt` under convex combinations of source priors. -/
theorem posteriorFailureProbAt_add_smul {m n : ℕ}
    (μ μ' μ'' : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μ'] [IsFiniteMeasure μ'']
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    [IsMarkovKernel K]
    (A : Matrix (Fin m) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hμ : μ = ENNReal.ofReal (1 - δ) • μ' + ENNReal.ofReal δ • μ'') :
    posteriorFailureProbAt μ K A w r =
      (1 - δ) * posteriorFailureProbAt μ' K A w r +
        δ * posteriorFailureProbAt μ'' K A w r := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      (K (A, Matrix.toEuclideanLin A x + w)).real {xHat | r ≤ ‖x - xHat‖}) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        ((A, Matrix.toEuclideanLin A x + w), x)) :=
      (continuous_const.prodMk
        ((Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.add continuous_const)).prodMk
        continuous_id
    exact (measurable_kernel_tail_eval K r).comp hcont.measurable
  have hint : ∀ Q : Measure (EuclideanSpace ℝ (Fin n)), [IsFiniteMeasure Q] →
      Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        (K (A, Matrix.toEuclideanLin A x + w)).real {xHat | r ≤ ‖x - xHat‖}) Q := fun Q _ =>
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hfin1 : IsFiniteMeasure (ENNReal.ofReal (1 - δ) • μ') := isFiniteMeasure_ofReal_smul _ _
  have hfin2 : IsFiniteMeasure (ENNReal.ofReal δ • μ'') := isFiniteMeasure_ofReal_smul _ _
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (K (A, Matrix.toEuclideanLin A x + w)).real {xHat | r ≤ ‖x - xHat‖})
      (ENNReal.ofReal (1 - δ) • μ') := hint _
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (K (A, Matrix.toEuclideanLin A x + w)).real {xHat | r ≤ ‖x - xHat‖})
      (ENNReal.ofReal δ • μ'') := hint _
  rw [posteriorFailureProbAt_def, hμ, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1), ENNReal.toReal_ofReal hδ0]
  simp only [smul_eq_mul, posteriorFailureProbAt_def]

/-- Expected `posteriorFailureProbAt` decomposes linearly over a finite convex mixture of priors. -/
theorem integral_posteriorFailureProbAt_finsetSum {m n : ℕ} (σ : ℝ)
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    [IsMarkovKernel K]
    {ι : Type*} (I : Finset ι) (q : ι → ℝ) (hq : ∀ i ∈ I, 0 ≤ q i)
    (Γ : ι → Measure (EuclideanSpace ℝ (Fin n))) (hΓ : ∀ i ∈ I, IsProbabilityMeasure (Γ i))
    (ν' : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν']
    (hν'_eq : ν' = ∑ i ∈ I, ENNReal.ofReal (q i) • Γ i) (r : ℝ) :
    ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        posteriorFailureProbAt ν' K p.1 p.2 r
        ∂((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) =
      ∑ i ∈ I, q i * ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        posteriorFailureProbAt (Γ i) K p.1 p.2 r
        ∂((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) := by
  let μAW := (gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)
  have hm_joint : Measurable (fun q : (Matrix (Fin m) (Fin n) ℝ ×
      EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n) =>
      (K (q.1.1, Matrix.toEuclideanLin q.1.1 q.2 + q.1.2)).real {xHat | r ≤ ‖q.2 - xHat‖}) := by
    have hmap : Continuous (fun q : (Matrix (Fin m) (Fin n) ℝ ×
        EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n) =>
        ((q.1.1, Matrix.toEuclideanLin q.1.1 q.2 + q.1.2), q.2)) :=
      ((continuous_fst.comp continuous_fst).prodMk
        (((continuous_toEuclideanLin_uncurry m n).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).add
          (continuous_snd.comp continuous_fst))).prodMk continuous_snd
    exact (measurable_kernel_tail_eval K r).comp hmap.measurable
  have hmeas_x : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        (K (p.1, Matrix.toEuclideanLin p.1 x + p.2)).real {xHat | r ≤ ‖x - xHat‖} ∂μAW) :=
    hm_joint.stronglyMeasurable.integral_prod_left'.measurable
  have hint_joint : ∀ (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure Q],
      Integrable (fun q : (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin n) =>
        (K (q.1.1, Matrix.toEuclideanLin q.1.1 q.2 + q.1.2)).real {xHat | r ≤ ‖q.2 - xHat‖})
        (μAW.prod Q) := by
    intro Q _
    exact Integrable.of_bound hm_joint.aestronglyMeasurable 1 (ae_of_all _ fun _ => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have h_swap : ∀ (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure Q],
      ∫ p, posteriorFailureProbAt Q K p.1 p.2 r ∂μAW =
        ∫ x, ∫ p, (K (p.1, Matrix.toEuclideanLin p.1 x + p.2)).real {xHat | r ≤ ‖x - xHat‖}
          ∂μAW ∂Q := by
    intro Q _
    have h1 := (integral_prod _ (hint_joint Q)).symm.trans (integral_prod_symm _ (hint_joint Q))
    simpa only [posteriorFailureProbAt_def] using h1
  have hint_sum : ∀ i ∈ I, Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        (K (p.1, Matrix.toEuclideanLin p.1 x + p.2)).real {xHat | r ≤ ‖x - xHat‖} ∂μAW)
      (ENNReal.ofReal (q i) • Γ i) := by
    intro i hi
    have : IsProbabilityMeasure (Γ i) := hΓ i hi
    have : IsFiniteMeasure (ENNReal.ofReal (q i) • Γ i) := isFiniteMeasure_ofReal_smul _ _
    refine Integrable.of_bound hmeas_x.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => measureReal_nonneg)]
    have h1 : ∫ p, (K (p.1, Matrix.toEuclideanLin p.1 x + p.2)).real {xHat | r ≤ ‖x - xHat‖}
        ∂μAW ≤ ∫ _, (1 : ℝ) ∂μAW :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg) (integrable_const 1)
        (ae_of_all _ fun _ => measureReal_le_one)
    simpa [μAW, probReal_univ] using h1
  rw [h_swap ν', hν'_eq, integral_finsetSum_measure hint_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : IsProbabilityMeasure (Γ i) := hΓ i hi
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hq i hi), smul_eq_mul, h_swap (Γ i)]

/-! ### Disjoint Ball-Partition Covering Decomposition -/

private lemma measure_biUnion_finset_univ {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (f : ι → Set α)
    (hd : Pairwise fun i j => Disjoint (f i) (f j)) (hm : ∀ i, MeasurableSet (f i)) :
    μ (⋃ i : ι, f i) = ∑ i : ι, μ (f i) := by
  have h1 : (⋃ i : ι, f i) = ⋃ i ∈ (Finset.univ : Finset ι), f i := by simp
  rw [h1, measure_biUnion_finset (fun i _ j _ hij => hd hij) (fun i _ => hm i)]

private lemma finsetSum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma measure_restrict_biUnion_univ {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (f : ι → Set α)
    (hd : Pairwise fun i j => Disjoint (f i) (f j)) (hm : ∀ i, MeasurableSet (f i)) :
    μ.restrict (⋃ i : ι, f i) = ∑ i : ι, μ.restrict (f i) := by
  ext s hs
  rw [Measure.restrict_apply hs, finsetSum_measure_apply]
  have hinter : s ∩ (⋃ i : ι, f i) = ⋃ i : ι, (s ∩ f i) := Set.inter_iUnion _ _
  rw [hinter, measure_biUnion_finset_univ μ (fun i => s ∩ f i)
    (fun _ _ hij => (hd hij).mono Set.inter_subset_right Set.inter_subset_right)
    (fun i => hs.inter (hm i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.restrict_apply hs]

private lemma measure_snd_finsetSum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure (α × β)) :
    (∑ i ∈ s, μ i).snd = ∑ i ∈ s, (μ i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.snd_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.snd_add, ih]

/-- Given an `(r, 0)`-cover of `R` by at most `k` closed balls and a coupling `W_∞(R, P) ≤ ε`,
decomposes `P` into a finite convex mixture `∑ i ∈ I, q_i Γ_i` (`I.card ≤ k`) where each `Γ_i`
is supported in the closed `(r + ε)`-ball around `xTilde i`. -/
theorem covering_coupling_mixture_decomp {E : Type*} [PseudoMetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {R P : Measure E}
    [IsProbabilityMeasure R] [IsProbabilityMeasure P]
    {r ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hcov : approxCoveringNumber r 0 R ≤ k)
    (hW : TauCeti.wassersteinEDist ⊤ R P ≤ ENNReal.ofReal ε) :
    ∃ (m₀ : ℕ) (I : Finset (Fin m₀)) (xTilde : Fin m₀ → E) (q : Fin m₀ → ℝ)
      (Γ : Fin m₀ → Measure E),
      m₀ ≤ k ∧ 1 ≤ m₀ ∧ (∀ i ∈ I, 0 < q i) ∧ (∑ i ∈ I, q i = 1) ∧
      (P = ∑ i ∈ I, ENNReal.ofReal (q i) • Γ i) ∧
      (∀ i ∈ I, IsProbabilityMeasure (Γ i)) ∧
      (∀ i ∈ I, ∀ᵐ z ∂(Γ i), dist z (xTilde i) ≤ r + ε) := by
  classical
  obtain ⟨m₀, hm₀k, xTilde, hxTilde⟩ := exists_centers_of_approxCoveringNumber_le hcov
  have hR_union : R (⋃ i : Fin m₀, Metric.closedBall (xTilde i) r) = 1 := by
    refine le_antisymm prob_le_one ?_
    simpa using hxTilde
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra hm0
    have hz : m₀ = 0 := by omega
    subst hz
    simp at hR_union
  let D : Fin m₀ → Set E := fun i =>
    Metric.closedBall (xTilde i) r \ ⋃ (j : Fin m₀) (_ : j < i), Metric.closedBall (xTilde j) r
  have hD_meas : ∀ i : Fin m₀, MeasurableSet (D i) := fun i =>
    MeasurableSet.inter measurableSet_closedBall
      (MeasurableSet.compl (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
        measurableSet_closedBall))
  have hD_disj : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hxi.1⟩⟩)
    · exact hxi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hgt, hxj.1⟩⟩)
  have hD_union : (⋃ i : Fin m₀, D i) = ⋃ i : Fin m₀, Metric.closedBall (xTilde i) r := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, hi.1⟩
    · rintro ⟨i₀, hi₀⟩
      let S : Finset (Fin m₀) := Finset.univ.filter (fun i => x ∈ Metric.closedBall (xTilde i) r)
      have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
      let i := S.min' hS
      have hiS : i ∈ S := Finset.min'_mem S hS
      refine ⟨i, (Finset.mem_filter.mp hiS).2, ?_⟩
      intro hmem
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨j, hji, hjmem⟩ := hmem
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjmem⟩
      exact (not_le_of_gt hji) (Finset.min'_le S j hjS)
  obtain ⟨Γ_coup, hΓ_prob, hΓ_coup, hΓ_ae⟩ :=
    exists_isCoupling_ae_dist_le_of_wassersteinEDist_top_le hε hW
  let E_set : Fin m₀ → Set (E × E) := fun i => D i ×ˢ Set.univ
  have hE_meas : ∀ i : Fin m₀, MeasurableSet (E_set i) := fun i =>
    (hD_meas i).prod MeasurableSet.univ
  have hE_disj : Pairwise fun i j => Disjoint (E_set i) (E_set j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro ⟨u, v⟩ ⟨h1, _⟩ ⟨h2, _⟩
    exact (Set.disjoint_left.mp (hD_disj hij)) h1 h2
  have hΓ_union : Γ_coup (⋃ i : Fin m₀, E_set i) = 1 := by
    have hpre : (⋃ i : Fin m₀, E_set i) = Prod.fst ⁻¹' (⋃ i : Fin m₀, D i) := by
      ext ⟨u, v⟩
      simp [E_set]
    rw [hpre, ← Measure.fst_apply (MeasurableSet.iUnion hD_meas), hΓ_coup.fst_eq,
      hD_union, hR_union]
  let I : Finset (Fin m₀) := Finset.univ.filter (fun i => Γ_coup (E_set i) ≠ 0)
  let q : Fin m₀ → ℝ := fun i => (Γ_coup (E_set i)).toReal
  let Γ : Fin m₀ → Measure E := fun i =>
    ((ENNReal.ofReal (q i))⁻¹ • Γ_coup.restrict (E_set i)).snd
  have hq_pos : ∀ i ∈ I, 0 < q i := fun i hi => by
    have hne : Γ_coup (E_set i) ≠ 0 := (Finset.mem_filter.mp hi).2
    exact ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hq_ofReal : ∀ i, ENNReal.ofReal (q i) = Γ_coup (E_set i) := fun i =>
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hsum_enn : ∑ i ∈ I, Γ_coup (E_set i) = 1 := by
    have h_all : ∑ i : Fin m₀, Γ_coup (E_set i) = 1 := by
      rw [← measure_biUnion_finset_univ Γ_coup E_set hE_disj hE_meas, hΓ_union]
    rw [← h_all, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hne
    · rfl
    · exact (not_not.mp hne).symm
  have hq_sum : ∑ i ∈ I, q i = 1 := by
    have h1 : ENNReal.ofReal (∑ i ∈ I, q i) = ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg), ENNReal.ofReal_one]
      calc
        ∑ i ∈ I, ENNReal.ofReal (q i) = ∑ i ∈ I, Γ_coup (E_set i) :=
          Finset.sum_congr rfl fun i _ => hq_ofReal i
        _ = 1 := hsum_enn
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      zero_le_one).mp h1
  have hΓ_prob_comp : ∀ i ∈ I, IsProbabilityMeasure (Γ i) := by
    intro i hi
    have hne : Γ_coup (E_set i) ≠ 0 := (Finset.mem_filter.mp hi).2
    have h_norm : ((ENNReal.ofReal (q i))⁻¹ • Γ_coup.restrict (E_set i)) Set.univ = 1 := by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hq_ofReal i,
        ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]
    have : IsProbabilityMeasure ((ENNReal.ofReal (q i))⁻¹ • Γ_coup.restrict (E_set i)) := ⟨h_norm⟩
    dsimp only [Γ, Measure.snd]
    infer_instance
  have hP_eq : P = ∑ i ∈ I, ENNReal.ofReal (q i) • Γ i := by
    have hΓ_eq : Γ_coup = ∑ i ∈ I, Γ_coup.restrict (E_set i) := by
      have hcompl : Γ_coup (⋃ i : Fin m₀, E_set i)ᶜ = 0 := by
        rw [measure_compl (MeasurableSet.iUnion hE_meas) (measure_ne_top _ _), hΓ_union,
          measure_univ, tsub_self]
      have hrest : Γ_coup = Γ_coup.restrict (⋃ i : Fin m₀, E_set i) := by
        ext s hs
        rw [Measure.restrict_apply hs]
        have hsplit := measure_inter_add_sdiff s (MeasurableSet.iUnion hE_meas) (μ := Γ_coup)
        have hzero : Γ_coup (s \ ⋃ i : Fin m₀, E_set i) = 0 :=
          measure_mono_null (Set.sdiff_subset_compl s (⋃ i : Fin m₀, E_set i)) hcompl
        rw [hzero, add_zero] at hsplit
        exact hsplit.symm
      conv_lhs => rw [hrest, measure_restrict_biUnion_univ Γ_coup E_set hE_disj hE_meas]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hne
      · rfl
      · exact Measure.restrict_eq_zero.mpr (not_not.mp hne)
    have hterm : ∀ i ∈ I, ENNReal.ofReal (q i) • Γ i = (Γ_coup.restrict (E_set i)).snd := by
      intro i hi
      have hqp : 0 < q i := hq_pos i hi
      dsimp only [Γ, Measure.snd]
      rw [← Measure.map_smul _ measurable_snd.aemeasurable, smul_smul,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hqp).ne' ENNReal.ofReal_ne_top, one_smul]
    calc
      P = Γ_coup.snd := hΓ_coup.snd_eq.symm
      _ = (∑ i ∈ I, Γ_coup.restrict (E_set i)).snd := by rw [← hΓ_eq]
      _ = ∑ i ∈ I, (Γ_coup.restrict (E_set i)).snd := measure_snd_finsetSum I _
      _ = ∑ i ∈ I, ENNReal.ofReal (q i) • Γ i :=
        Finset.sum_congr rfl fun i hi => (hterm i hi).symm
  have hΓ_ae_comp : ∀ i ∈ I, ∀ᵐ z ∂(Γ i), dist z (xTilde i) ≤ r + ε := by
    intro i _
    let Γ_i := (ENNReal.ofReal (q i))⁻¹ • Γ_coup.restrict (E_set i)
    have hΓ_i_ac : Γ_i ≪ Γ_coup :=
      (Measure.restrict_le_self.absolutelyContinuous).smul_left _
    have hae_dist : ∀ᵐ p ∂Γ_i, dist p.1 p.2 ≤ ε := hΓ_i_ac.ae_le hΓ_ae
    have hae_mem : ∀ᵐ p ∂Γ_i, p ∈ E_set i :=
      (Measure.AbsolutelyContinuous.rfl.smul_left _).ae_le (ae_restrict_mem (hE_meas i))
    have hae_both : ∀ᵐ p ∂Γ_i, dist p.2 (xTilde i) ≤ r + ε := by
      filter_upwards [hae_dist, hae_mem] with p hp_d hp_m
      have h1 : dist p.1 (xTilde i) ≤ r := hp_m.1.1
      have h2 : dist p.2 p.1 ≤ ε := by rw [dist_comm]; exact hp_d
      exact (dist_triangle p.2 p.1 (xTilde i)).trans ((add_le_add h2 h1).trans_eq (add_comm ε r))
    have hmeas_ball : MeasurableSet {z : E | dist z (xTilde i) ≤ r + ε} :=
      (isClosed_le (continuous_id.dist continuous_const) continuous_const).measurableSet
    change ∀ᵐ z ∂(Γ_i.map Prod.snd), z ∈ {z : E | dist z (xTilde i) ≤ r + ε}
    exact (ae_map_iff measurable_snd.aemeasurable hmeas_ball).mpr hae_both
  exact ⟨m₀, I, xTilde, q, Γ, hm₀k, hm₀_pos, hq_pos, hq_sum, hP_eq, hΓ_prob_comp, hΓ_ae_comp⟩

/-! ### Shared Gaussian Density Integrability and TV Helpers -/

/-- Monotonicity of Bochner integrals of nonnegative functions with respect to measure order. -/
lemma integral_mono_measure_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (hμν : μ ≤ ν) {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hint_μ : Integrable f μ) (hint_ν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  have h1 : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf_nn
  have h2 : 0 ≤ ∫ x, f x ∂ν := integral_nonneg hf_nn
  rw [← ENNReal.ofReal_le_ofReal_iff h2,
    ofReal_integral_eq_lintegral_ofReal hint_μ (ae_of_all _ hf_nn),
    ofReal_integral_eq_lintegral_ofReal hint_ν (ae_of_all _ hf_nn)]
  exact lintegral_mono' hμν le_rfl

/-- Integrability of the scalar Gaussian measurement density against Lebesgue measure. -/
lemma integrable_scalar_gaussianPDF {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (A : Matrix (Fin m) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) =>
      TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A z)
        ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) y) volume := by
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have h1 : Integrable (fun _ => (1 : ℝ))
      (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF
        (Matrix.toEuclideanLin A z) S)) := by
    rw [← gaussianMeasKernel_eq_withDensity hm hσ A z]
    exact integrable_const 1
  have hiff := integrable_withDensity_iff (μ := volume) (g := fun _ => (1 : ℝ))
    (TauCeti.Probability.measurable_multivariateGaussianPDF (Matrix.toEuclideanLin A z) S)
    (ae_of_all _ fun _ => TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _)
  simpa [TauCeti.Probability.toReal_multivariateGaussianPDF] using hiff.mp h1

/-- Normalization of the scalar Gaussian measurement density over `ℝ^m`. -/
lemma integral_scalar_gaussianPDF_eq_one {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (A : Matrix (Fin m) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin m),
      TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A z)
        ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) y ∂volume = 1 := by
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have h1 : (gaussianMeasKernel A σ z).real Set.univ = 1 := probReal_univ
  rw [gaussianMeasKernel_eq_withDensity hm hσ A z, Measure.real,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  have hint := integrable_scalar_gaussianPDF hm hσ A z
  have heq : ∫⁻ y, TauCeti.Probability.multivariateGaussianPDF (Matrix.toEuclideanLin A z) S y
        ∂volume =
      ENNReal.ofReal (∫ y, TauCeti.Probability.multivariateGaussianPDFReal
        (Matrix.toEuclideanLin A z) S y ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ => TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
    refine lintegral_congr fun y => ?_
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
  rw [heq] at h1
  have hnn : 0 ≤ ∫ y, TauCeti.Probability.multivariateGaussianPDFReal
      (Matrix.toEuclideanLin A z) S y ∂volume :=
    integral_nonneg fun _ => TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
  rwa [ENNReal.toReal_ofReal hnn] at h1

/-- Integrability of `x ↦ p(y | A x)` against any finite measure `Q`. -/
lemma integrable_gaussianPDF_x_on_finite {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure Q]
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x)
        ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) y) Q := by
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x) S y) :=
    (continuous_multivariateGaussianPDFReal_scalar m n σ).comp
      ((continuous_const.prodMk continuous_const).prodMk continuous_id)
  refine Integrable.of_bound hcont.aestronglyMeasurable
    ((2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
  exact multivariateGaussianPDFReal_scalar_le hm hσ _ _

private lemma tvDist_withDensity_ofReal_eq_integral_abs_robust {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {h₀ h₁ : α → ℝ} (hm₀ : Measurable h₀) (hm₁ : Measurable h₁)
    (hnn₀ : ∀ y, 0 ≤ h₀ y) (hnn₁ : ∀ y, 0 ≤ h₁ y)
    (hint₀ : Integrable h₀ ρ) (hint₁ : Integrable h₁ ρ) :
    MeasureTheory.tvDist
      (ρ.withDensity fun y => ENNReal.ofReal (h₀ y))
      (ρ.withDensity fun y => ENNReal.ofReal (h₁ y)) =
      ∫ y, |h₀ y - h₁ y| ∂ρ := by
  let H₀ := ρ.withDensity fun y => ENNReal.ofReal (h₀ y)
  let H₁ := ρ.withDensity fun y => ENNReal.ofReal (h₁ y)
  have hfin : ∀ {h : α → ℝ}, (∀ y, 0 ≤ h y) → Integrable h ρ →
      IsFiniteMeasure (ρ.withDensity fun y => ENNReal.ofReal (h y)) := by
    intro h hnn hint
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have heq : (fun x => ENNReal.ofReal (h x)) = fun x => ‖h x‖ₑ := by
      ext x; rw [← ofReal_norm, Real.norm_of_nonneg (hnn x)]
    rw [heq]; exact hint.2
  have : IsFiniteMeasure H₀ := hfin hnn₀ hint₀
  have : IsFiniteMeasure H₁ := hfin hnn₁ hint₁
  have hreal : ∀ {h : α → ℝ}, (∀ y, 0 ≤ h y) → Integrable h ρ → ∀ {s : Set α}, MeasurableSet s →
      (ρ.withDensity fun y => ENNReal.ofReal (h y)).real s = ∫ y in s, h y ∂ρ := by
    intro h hnn hint s hs
    rw [Measure.real, withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal hint.restrict (ae_of_all _ hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn)]
  let s : Set α := {y | h₀ y ≤ h₁ y}
  have hs : MeasurableSet s := measurableSet_le hm₀ hm₁
  have hHahn : IsHahnDecomposition H₀ H₁ s := by
    refine ⟨hs, ?_, ?_⟩
    · rw [Measure.le_iff]
      intro t ht
      simp only [H₀, H₁, Measure.restrict_apply ht, withDensity_apply _ (ht.inter hs)]
      exact setLIntegral_mono' (ht.inter hs) fun y hy => ENNReal.ofReal_le_ofReal hy.2
    · rw [Measure.le_iff]
      intro t ht
      simp only [H₀, H₁, Measure.restrict_apply ht, withDensity_apply _ (ht.inter hs.compl)]
      exact setLIntegral_mono' (ht.inter hs.compl) fun y hy =>
        ENNReal.ofReal_le_ofReal (le_of_not_ge hy.2)
  rw [hHahn.tvDist_eq, hreal hnn₁ hint₁ hs, hreal hnn₀ hint₀ hs,
    hreal hnn₀ hint₀ hs.compl, hreal hnn₁ hint₁ hs.compl,
    ← integral_sub hint₁.integrableOn hint₀.integrableOn,
    ← integral_sub hint₀.integrableOn hint₁.integrableOn]
  have h1 : ∫ y in s, (h₁ y - h₀ y) ∂ρ = ∫ y in s, |h₀ y - h₁ y| ∂ρ := by
    refine setIntegral_congr_fun hs fun y hy => ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hy), neg_sub]
  have h2 : ∫ y in sᶜ, (h₀ y - h₁ y) ∂ρ = ∫ y in sᶜ, |h₀ y - h₁ y| ∂ρ := by
    refine setIntegral_congr_fun hs.compl fun y hy => ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hy))]
  rw [h1, h2]
  exact integral_add_compl hs (hint₀.sub hint₁).abs

/-- Integrability of `A ↦ TV(P₀.bind (gaussianMeasKernel A σ), P₁.bind (gaussianMeasKernel A σ))`
with respect to `gaussianMatrixMeasure m n`. -/
lemma integrable_tvDistHalf_bind_gaussian {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    Integrable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      tvDistHalf (P₀.bind (gaussianMeasKernel A σ)) (P₁.bind (gaussianMeasKernel A σ)))
      (gaussianMatrixMeasure m n) := by
  have heq : (fun A : Matrix (Fin m) (Fin n) ℝ =>
      tvDistHalf (P₀.bind (gaussianMeasKernel A σ)) (P₁.bind (gaussianMeasKernel A σ))) =
      fun A => (1 / 2 : ℝ) * ∫ y, |mixtureMeasDensity P₀ σ A y - mixtureMeasDensity P₁ σ A y|
        ∂volume := by
    ext A
    rw [tvDistHalf_def, bind_gaussianMeasKernel_eq_withDensity hm hσ P₀ A,
      bind_gaussianMeasKernel_eq_withDensity hm hσ P₁ A]
    have hm₀ : Measurable (mixtureMeasDensity P₀ σ A) :=
      ((stronglyMeasurable_mixtureMeasDensity_uncurry P₀ σ).comp_measurable
        (measurable_const.prodMk measurable_id)).measurable
    have hm₁ : Measurable (mixtureMeasDensity P₁ σ A) :=
      ((stronglyMeasurable_mixtureMeasDensity_uncurry P₁ σ).comp_measurable
        (measurable_const.prodMk measurable_id)).measurable
    rw [tvDist_withDensity_ofReal_eq_integral_abs_robust hm₀ hm₁
      (mixtureMeasDensity_nonneg P₀ σ A) (mixtureMeasDensity_nonneg P₁ σ A)
      (integrable_mixtureMeasDensity hm hσ P₀ A) (integrable_mixtureMeasDensity hm hσ P₁ A)]
  have hsm : StronglyMeasurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      (1 / 2 : ℝ) * ∫ y, |mixtureMeasDensity P₀ σ A y - mixtureMeasDensity P₁ σ A y|
        ∂volume) := by
    refine StronglyMeasurable.const_mul ?_ _
    exact (continuous_abs.comp_stronglyMeasurable
      ((stronglyMeasurable_mixtureMeasDensity_uncurry P₀ σ).sub
        (stronglyMeasurable_mixtureMeasDensity_uncurry P₁ σ))).integral_prod_right'
  rw [heq]
  refine Integrable.of_bound hsm.aestronglyMeasurable 1 (ae_of_all _ fun A => ?_)
  have hA := congrFun heq A
  rw [← hA, Real.norm_of_nonneg (tvDistHalf_nonneg _ _)]
  have : IsProbabilityMeasure (P₀.bind (gaussianMeasKernel A σ)) :=
    MeasureTheory.isProbabilityMeasure_bind (gaussianMeasKernel A σ).aemeasurable
      (ae_of_all _ fun _ => inferInstance)
  have : IsProbabilityMeasure (P₁.bind (gaussianMeasKernel A σ)) :=
    MeasureTheory.isProbabilityMeasure_bind (gaussianMeasKernel A σ).aemeasurable
      (ae_of_all _ fun _ => inferInstance)
  exact tvDistHalf_le_one _ _

end Papers.arxiv_2108_01368
