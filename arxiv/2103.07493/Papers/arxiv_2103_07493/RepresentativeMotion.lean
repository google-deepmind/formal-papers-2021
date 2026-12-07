module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Control theory approach to
continuous-time finite state mean field games", arXiv:2103.07493 (v2),
https://arxiv.org/abs/2103.07493. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2103_07493.Defs
public import Papers.arxiv_2103_07493.ProbabilityRep
public import TauCeti.Probability.PointProcess.Poisson.Finite

import PaperLib.Probability.MarkovProcess.MatrixUniformization
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2103_07493.OptimalControl
import Papers.arxiv_2103_07493.PoissonJumpMeasure
import Papers.arxiv_2103_07493.WellPosedness
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.Determination
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Poisson-Uniformized Representative-Player Motion and Probabilistic Equivalence

Construction of a filtered probability space `(Ω, ℱ, P)` and adapted finite-state jump process `X`
realizing `MeanFieldGame.IsRepresentativeMotion` on `[s, r]` with prescribed initial law `μ₀` via
Poisson uniformization, Slivnyak–Mecke insertion, and universe lifting, together with the expected
payoff functional `MeanFieldGame.representativePayoff` (``) and the
probabilistic dynamic-programming equivalence
`MeanFieldGame.IsRegular.isMFGSolutionWith_iff_representativeMotion_optimal`
(``).

## Source correspondence

`averboukh_finite_mfg_b.tex`, Section ``
(lines 163–188):
* Existence of a representative-player motion for every initial distribution (line 166):
  `MeanFieldGame.IsRegular.exists_isRepresentativeMotion`,
  `MeanFieldGame.IsRegular.exists_isRepresentativeMotion_ulift`.
* Probabilistic payoff functional `` and equivalence
  `` (lines 172–188): `MeanFieldGame.representativePayoff`,
  `MeanFieldGame.IsRegular.isMFGSolutionWith_iff_representativeMotion_optimal`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_07493

/-! ### 1. Simple point configurations with distinct jump times -/

section PoissonSimple

private lemma isFiniteMeasure_Ioc (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_Icc01 : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (C : ℝ) (hm : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hb x)

private lemma integrable_max_zero_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (C : ℝ) (hC : 0 ≤ C) (hm : Measurable f)
    (hb : ∀ x, |f x| ≤ C) : Integrable (fun x ↦ max (f x) 0) μ :=
  integrable_of_abs_le C (hm.max measurable_const) fun x ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((le_abs_self _).trans (hb x)) hC

private lemma isFiniteMeasure_markedIntensity (u v Λ : ℝ) :
    IsFiniteMeasure ((ENNReal.ofReal Λ • volume.restrict (Ioc u v)).prod
      (volume.restrict (Icc (0 : ℝ) 1))) :=
  have : IsFiniteMeasure (volume.restrict (Ioc u v)) := isFiniteMeasure_Ioc u v
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_Icc01
  have h1 : IsFiniteMeasure (ENNReal.ofReal Λ • volume.restrict (Ioc u v)) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  @Measure.prod.instIsFiniteMeasure _ _ _ _ _ _ h1 this

private lemma isCountablySpanning_Iic_rat :
    IsCountablySpanning (⋃ a : ℚ, ({Iic (a : ℝ)} : Set (Set ℝ))) := by
  refine ⟨fun n : ℕ ↦ Iic ((n : ℚ) : ℝ), fun n ↦ mem_iUnion.mpr ⟨(n : ℚ), rfl⟩, ?_⟩
  ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_ge x; exact ⟨n, by exact_mod_cast hn⟩

private lemma measurable_countable_prod_rep {ι α β : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] [MeasurableSpace α] [MeasurableSpace β]
    {f : ι × α → β} (hf : ∀ i : ι, Measurable fun a ↦ f (i, a)) : Measurable f := fun s hs ↦ by
  rw [show f ⁻¹' s = ⋃ i : ι, ({i} : Set ι) ×ˢ ((fun a ↦ f (i, a)) ⁻¹' s) by ext ⟨_, _⟩; simp]
  exact .iUnion fun i ↦ (measurableSet_singleton i).prod (hf i hs)

private lemma measurable_measure_restrict {X : Type*} [MeasurableSpace X]
    {W : Set X} (hW : MeasurableSet W) : Measurable fun ν : Measure X ↦ ν.restrict W :=
  Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hW)

/-- Almost surely under the Poisson point measure law with intensity
`(ENNReal.ofReal Λ • volume.restrict (Ioc u v)).prod (volume.restrict (Icc 0 1))`, every
realization is a finite simple configuration on `(u, v] × [0, 1]` with strictly increasing jump
times. -/
theorem ae_simple_distinct_times_finitePoissonLaw (u v Λ : ℝ) :
    ∀ᵐ ξ ∂((ENNReal.ofReal Λ • volume.restrict (Ioc u v)).prod
        (volume.restrict (Icc (0 : ℝ) 1))).finitePoissonLawOf,
      ∃ (n : ℕ) (p : ℕ → ℝ × ℝ), ξ = ∑ k ∈ Finset.range n, Measure.dirac (p k) ∧
        (∀ k < n, p k ∈ Ioc u v ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ j k, j < k → k < n → (p j).1 < (p k).1) := by
  let μ : Measure (ℝ × ℝ) :=
    (ENNReal.ofReal Λ • volume.restrict (Ioc u v)).prod (volume.restrict (Icc (0 : ℝ) 1))
  have : IsFiniteMeasure μ := isFiniteMeasure_markedIntensity u v Λ
  let W : Set (ℝ × ℝ) := Ioc u v ×ˢ Icc (0 : ℝ) 1
  have hW_meas : MeasurableSet W := measurableSet_Ioc.prod measurableSet_Icc
  let p₀ (ξ : Measure (ℝ × ℝ)) (k : ℕ) : ℝ × ℝ := (jumpTime u ξ k, markAt ξ (jumpTime u ξ k))
  have hp₀_meas (k : ℕ) : Measurable (p₀ · k) := (measurable_jumpTime u k).prodMk
    (measurable_markAt.comp ((measurable_jumpTime u k).prodMk measurable_id))
  let rect (a b : ℚ) : Set (ℝ × ℝ) := Iic (a : ℝ) ×ˢ Iic (b : ℝ)
  let S₀ : Set (Measure (ℝ × ℝ)) :=
    {ξ | ξ Set.univ = (jumpCount ξ : ℝ≥0∞) ∧ ξ Wᶜ = 0 ∧ (∀ k < jumpCount ξ, p₀ ξ k ∈ W) ∧
      (∀ j k, j < k → k < jumpCount ξ → (p₀ ξ j).1 < (p₀ ξ k).1) ∧ (∀ a b : ℚ, ξ (rect a b) =
        (∑ k ∈ Finset.range (jumpCount ξ), Measure.dirac (p₀ ξ k)) (rect a b))}
  have hS₀_meas : MeasurableSet S₀ := by
    have h3 : MeasurableSet {ξ : Measure (ℝ × ℝ) | ∀ k < jumpCount ξ, p₀ ξ k ∈ W} := by
      rw [show {ξ : Measure (ℝ × ℝ) | ∀ k < jumpCount ξ, p₀ ξ k ∈ W} = ⋂ k,
          ({ξ | jumpCount ξ ≤ k} ∪ (p₀ · k) ⁻¹' W) by
        ext ξ; simp only [mem_iInter, mem_union, mem_preimage, mem_ofPred_eq]
        exact ⟨fun h k ↦ (lt_or_ge k (jumpCount ξ)).elim (Or.inr ∘ h k) Or.inl,
          fun h k hk ↦ (h k).resolve_left (not_le_of_gt hk)⟩]
      exact .iInter fun k ↦
        (measurableSet_le measurable_jumpCount measurable_const).union (hp₀_meas k hW_meas)
    have h4 : MeasurableSet
        {ξ : Measure (ℝ × ℝ) | ∀ j k, j < k → k < jumpCount ξ → (p₀ ξ j).1 < (p₀ ξ k).1} := by
      rw [show {ξ : Measure (ℝ × ℝ) | ∀ j k, j < k → k < jumpCount ξ →
            (p₀ ξ j).1 < (p₀ ξ k).1} = ⋂ j, ⋂ k,
          ({ξ | k ≤ j} ∪ {ξ | jumpCount ξ ≤ k} ∪ {ξ | (p₀ ξ j).1 < (p₀ ξ k).1}) by
        ext ξ; simp only [mem_iInter, mem_union, mem_ofPred_eq]
        exact ⟨fun h j k ↦ (lt_or_ge j k).elim (fun h1 ↦ (lt_or_ge k (jumpCount ξ)).elim
          (fun h2 ↦ Or.inr (h j k h1 h2)) (Or.inl ∘ Or.inr)) (Or.inl ∘ Or.inl),
          fun h j k h1 h2 ↦ (h j k).resolve_left (not_or.mpr ⟨not_le_of_gt h1, not_le_of_gt h2⟩)⟩]
      exact .iInter fun j ↦ .iInter fun k ↦ ((measurableSet_le measurable_const
        measurable_const).union (measurableSet_le measurable_jumpCount measurable_const)).union
        (measurableSet_lt (measurable_fst.comp (hp₀_meas j)) (measurable_fst.comp (hp₀_meas k)))
    have h5 : MeasurableSet {ξ : Measure (ℝ × ℝ) | ∀ a b : ℚ, ξ (rect a b) =
        (∑ k ∈ Finset.range (jumpCount ξ), Measure.dirac (p₀ ξ k)) (rect a b)} := by
      rw [show {ξ : Measure (ℝ × ℝ) | ∀ a b : ℚ, ξ (rect a b) = (∑ k ∈ Finset.range
          (jumpCount ξ), Measure.dirac (p₀ ξ k)) (rect a b)} = ⋂ a : ℚ, ⋂ b : ℚ,
          {ξ | ξ (rect a b) = (∑ k ∈ Finset.range (jumpCount ξ),
            Measure.dirac (p₀ ξ k)) (rect a b)} by ext; simp]
      refine .iInter fun a ↦ .iInter fun b ↦ ?_
      have hr : MeasurableSet (rect a b) := measurableSet_Iic.prod measurableSet_Iic
      let g : ℕ × Measure (ℝ × ℝ) → ℝ≥0∞ := fun p ↦
        ∑ k ∈ Finset.range p.1, (rect a b).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p₀ p.2 k)
      have hg : Measurable g := measurable_countable_prod_rep fun m ↦ Finset.measurable_sum
        (Finset.range m) fun k _ ↦ (measurable_const.indicator hr).comp (hp₀_meas k)
      simp_rw [show ∀ ξ : Measure (ℝ × ℝ), (∑ k ∈ Finset.range (jumpCount ξ),
          Measure.dirac (p₀ ξ k)) (rect a b) = g (jumpCount ξ, ξ) from
        fun ξ ↦ by simp [g, sum_apply, Measure.dirac_apply' _ hr]; rfl]
      exact measurableSet_eq_fun (Measure.measurable_coe hr)
        (hg.comp (measurable_jumpCount.prodMk measurable_id))
    exact (measurableSet_eq_fun (Measure.measurable_coe .univ)
      (measurable_from_top.comp measurable_jumpCount)).inter ((measurableSet_eq_fun
        (Measure.measurable_coe hW_meas.compl) measurable_const).inter (h3.inter (h4.inter h5)))
  have hS₀_imp {ξ : Measure (ℝ × ℝ)} (hξ : ξ ∈ S₀) :
      ∃ (n : ℕ) (p : ℕ → ℝ × ℝ), ξ = ∑ k ∈ Finset.range n, Measure.dirac (p k) ∧
        (∀ k < n, p k ∈ W) ∧ (∀ j k, j < k → k < n → (p j).1 < (p k).1) := by
    rcases hξ with ⟨huniv, _, hmem, hinc, hrect⟩; refine ⟨jumpCount ξ, p₀ ξ, ?_, hmem, hinc⟩
    have : IsFiniteMeasure ξ := ⟨huniv ▸ ENNReal.natCast_lt_top _⟩
    let C₁ : Set (Set ℝ) := ⋃ a : ℚ, {Iic (a : ℝ)}
    let C : Set (Set (ℝ × ℝ)) := Set.image2 (· ×ˢ ·) C₁ C₁
    have hprod_eq : (inferInstance : MeasurableSpace (ℝ × ℝ)) = MeasurableSpace.generateFrom C := by
      rw [show (inferInstance : MeasurableSpace (ℝ × ℝ)) = @Prod.instMeasurableSpace ℝ ℝ
        (MeasurableSpace.generateFrom C₁) (MeasurableSpace.generateFrom C₁) by
          rw [← Real.borel_eq_generateFrom_Iic_rat]]
      exact generateFrom_prod_eq isCountablySpanning_Iic_rat isCountablySpanning_Iic_rat
    have hpi : IsPiSystem C := by
      rintro _ ⟨_, hs₁, _, ht₁, rfl⟩ _ ⟨_, hs₂, _, ht₂, rfl⟩ _
      obtain ⟨a₁, rfl⟩ := mem_iUnion.mp hs₁; obtain ⟨b₁, rfl⟩ := mem_iUnion.mp ht₁
      obtain ⟨a₂, rfl⟩ := mem_iUnion.mp hs₂; obtain ⟨b₂, rfl⟩ := mem_iUnion.mp ht₂
      refine ⟨_, mem_iUnion.mpr ⟨min a₁ a₂, rfl⟩, _, mem_iUnion.mpr ⟨min b₁ b₂, rfl⟩, ?_⟩
      ext ⟨x, y⟩; simp [Rat.cast_min, le_min_iff]
    refine ext_of_generate_finite C hprod_eq hpi (fun s hs ↦ ?_) (by simpa [sum_apply] using huniv)
    rcases hs with ⟨_, hs₁, _, hs₂, rfl⟩
    obtain ⟨a, rfl⟩ := mem_iUnion.mp hs₁; obtain ⟨b, rfl⟩ := mem_iUnion.mp hs₂; exact hrect a b
  have hS₀_ae : ∀ᵐ ξ ∂μ.finitePoissonLawOf, ξ ∈ S₀ := by
    by_cases hμ0 : μ = 0
    · have hj0 : jumpCount (0 : Measure (ℝ × ℝ)) = 0 := by
        simpa using jumpCount_sum_dirac (n := 0) (fun _ ↦ (0, 0))
      rw [hμ0, Measure.finitePoissonLawOf_zero]; exact (mem_ae_dirac_iff hS₀_meas).mpr
        ⟨by simp [hj0], by simp, fun _ hk ↦ absurd hk (by simp [hj0]),
          fun _ _ _ hk ↦ absurd hk (by simp [hj0]), fun _ _ ↦ by simp [hj0]⟩
    · let r₀ : ℝ≥0 := (μ Set.univ).toNNReal; let Q : Measure (ℝ × ℝ) := (μ Set.univ)⁻¹ • μ
      have hQ_prob : IsProbabilityMeasure Q := ⟨by rw [smul_apply, smul_eq_mul,
        ENNReal.inv_mul_cancel (mt Measure.measure_univ_eq_zero.mp hμ0) (measure_ne_top μ _)]⟩
      let Φ : ℕ × (ℕ → ℝ × ℝ) → Measure (ℝ × ℝ) := fun p ↦
        ∑ k ∈ Finset.range p.1, Measure.dirac (p.2 k)
      have hΦ_meas : Measurable Φ := measurable_countable_prod_rep fun n ↦ Finset.measurable_sum
        (Finset.range n) fun k _ ↦ Measure.measurable_dirac.comp (measurable_pi_apply k)
      rw [Measure.finitePoissonLawOf_def]; change ∀ᵐ ξ ∂(finitePoissonLaw r₀ Q), ξ ∈ S₀
      rw [@finitePoissonLaw_eq_map_prod_infinitePi _ _ r₀ Q hQ_prob]
      refine (ae_map_iff hΦ_meas.aemeasurable hS₀_meas).mpr ?_
      have hQ_W : Q Wᶜ = 0 := by
        have hsub (t : ℝ) (ht : t ∈ Ioc u v) : Prod.mk t ⁻¹' Wᶜ ⊆ (Icc (0 : ℝ) 1)ᶜ :=
          fun _ hy h1 ↦ hy ⟨ht, h1⟩
        have h0 : volume.restrict (Ioc u v) {x | ¬volume.restrict (Icc (0 : ℝ) 1)
            (Prod.mk x ⁻¹' Wᶜ) = 0} = 0 := ae_iff.mp (ae_restrict_of_forall_mem
          measurableSet_Ioc fun t ht ↦ le_antisymm ((measure_mono (hsub t ht)).trans_eq
            (by simp)) bot_le)
        have hμWc : μ Wᶜ = 0 := by rw [Measure.prod_apply hW_meas.compl]; refine
          lintegral_eq_zero_of_ae_eq_zero ?_; change ∀ᵐ t ∂(ENNReal.ofReal Λ •
            volume.restrict (Ioc u v)), _ = 0; rw [ae_iff, smul_apply, smul_eq_mul, h0, mul_zero]
        simp [Q, smul_apply, hμWc]
      have hdiag_m : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.1 = z.2.1} :=
        measurableSet_eq_fun (measurable_fst.comp measurable_fst)
          (measurable_fst.comp measurable_snd)
      have hQ_diag : (Q.prod Q) {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.1 = z.2.1} = 0 := by
        rw [Measure.measure_prod_null hdiag_m]; refine ae_of_all _ fun x ↦ ?_
        have hμx : μ ({x.1} ×ˢ Set.univ) = 0 := by rw [Measure.prod_prod, smul_apply, smul_eq_mul,
          show volume.restrict (Ioc u v) {x.1} = 0 from le_antisymm
            ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) bot_le]; simp
        have hsub : Prod.mk x ⁻¹' {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.1 = z.2.1} ⊆ {x.1} ×ˢ Set.univ :=
          fun _ hy ↦ ⟨hy.symm, mem_univ _⟩
        exact le_antisymm ((measure_mono hsub).trans_eq (by simp [Q, hμx])) bot_le
      have hae_mem : ∀ᵐ q ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ k : ℕ, q k ∈ W :=
        ae_all_iff.mpr fun k ↦ (ae_map_iff (measurable_pi_apply k).aemeasurable hW_meas).mp
          ((Measure.infinitePi_map_eval (fun _ : ℕ ↦ Q) k).symm ▸ (ae_iff.mpr hQ_W))
      have hae_dist : ∀ᵐ q ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
          ∀ j k : ℕ, j < k → (q j).1 ≠ (q k).1 := ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ by
        by_cases hjk : j < k; swap; · exact ae_of_all _ fun _ h ↦ absurd h hjk
        refine ((ae_map_iff ((measurable_pi_apply j).prodMk (measurable_pi_apply k)).aemeasurable
          hdiag_m.compl).mp ?_).mono fun q hq _ ↦ hq
        rw [Measure.infinitePi_map_eval_prod hjk.ne]; exact ae_iff.mpr (by simpa using hQ_diag)
      refine (Measure.quasiMeasurePreserving_snd.ae (hae_mem.and hae_dist)).mono
        fun ⟨n, q⟩ ⟨hq_mem, hq_dist⟩ ↦ ?_
      obtain ⟨p, hp_eq, hp_mem, hp_inc⟩ := exists_sorted_sum_dirac (s := u) (r := v) (n := n)
        (fun k _ ↦ hq_mem k) (fun j k hjk _ ↦ hq_dist j k hjk)
      have hξ_eq : Φ (n, q) = ∑ k ∈ Finset.range n, Measure.dirac (p k) := hp_eq
      change Φ (n, q) ∈ S₀; have hcnt : jumpCount (Φ (n, q)) = n := hξ_eq ▸ jumpCount_sum_dirac p
      have hp₀_eq (k : ℕ) (hk : k < n) : p₀ (Φ (n, q)) k = p k := by
        dsimp [p₀]; rw [hξ_eq, jumpTime_sum_dirac (fun j hj ↦ (hp_mem j hj).1.1) hp_inc hk,
          markAt_sum_dirac (fun j hj ↦ (hp_mem j hj).2) hp_inc hk]
      refine ⟨by rw [hcnt, hξ_eq]; simp, by
        rw [hξ_eq, sum_apply]; exact Finset.sum_eq_zero fun k hk ↦ by
          rw [Measure.dirac_apply' _ hW_meas.compl, Set.indicator_of_notMem
            (notMem_compl_iff.mpr (hp_mem k (Finset.mem_range.mp hk)))],
        fun k hk ↦ by rw [hcnt] at hk; rw [hp₀_eq k hk]; exact hp_mem k hk,
        fun j k hjk hk ↦ by
          rw [hcnt] at hk; rw [hp₀_eq j (hjk.trans hk), hp₀_eq k hk]; exact hp_inc j k hjk hk,
        fun a b ↦ by rw [hcnt, show (∑ k ∈ Finset.range n, Measure.dirac (p₀ (Φ (n, q)) k)) =
          ∑ k ∈ Finset.range n, Measure.dirac (p k) from Finset.sum_congr rfl fun k hk ↦ by
            rw [hp₀_eq k (Finset.mem_range.mp hk)], hξ_eq]⟩
  exact hS₀_ae.mono fun _ hξ ↦ hS₀_imp hξ

end PoissonSimple

/-! ### 2. Slivnyak–Mecke martingale identity on a subinterval -/

section MeckeMartingale

private lemma measurable_matrixSample_Xminus {d : ℕ} [NeZero d]
    {P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ} (hP : ∀ i j : Fin d, Measurable fun τ ↦ P_mat τ i j)
    (u : ℝ) (x₀ : Fin d) : Measurable fun p : (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      matrixSample (P_mat p.1.1) (Xminus P_mat u x₀ p.1.1 p.2) p.1.2 :=
  (measurable_countable_prod_rep (f := fun q : Fin d × ((ℝ × ℝ) × Measure (ℝ × ℝ)) ↦
      matrixSample (P_mat q.2.1.1) q.1 q.2.1.2) fun x ↦ measurable_matrixSample_of_eval
    (fun i j ↦ (hP i j).comp (measurable_fst.comp measurable_fst))
    (measurable_snd.comp measurable_fst) x).comp (((measurable_Xminus hP u x₀).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk measurable_id)

private lemma abs_sub_psi_le {d : ℕ} (ψ : Fin d → ℝ) (x y : Fin d) :
    |ψ x - ψ y| ≤ 2 * ∑ i : Fin d, |ψ i| :=
  have hb (z : Fin d) : |ψ z| ≤ ∑ i : Fin d, |ψ i| :=
    Finset.single_le_sum (f := fun k ↦ |ψ k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z)
  (abs_sub _ _).trans (by linarith [hb x, hb y])

private lemma mecke_evalPoissonChain_eq {d : ℕ} [NeZero d]
    {Q : ℝ → Matrix (Fin d) (Fin d) ℝ} (hQ_gen : ∀ τ, (Q τ).IsMarkovGenerator)
    (hQ_meas : ∀ i j : Fin d, Measurable fun τ ↦ Q τ i j)
    {Λ : ℝ} (hΛ : 0 < Λ) (hΛ_dom : ∀ τ i, Matrix.departureRate (Q τ) i ≤ Λ)
    {u v : ℝ} (huv : u ≤ v) (x₀ : Fin d) (ψ : Fin d → ℝ) :
    let P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ ↦ Matrix.uniformizedChain (Q τ) Λ
    let μ_uv : Measure (ℝ × ℝ) :=
      (ENNReal.ofReal Λ • volume.restrict (Ioc u v)).prod (volume.restrict (Icc (0 : ℝ) 1))
    ∫ ξ, (ψ (evalPoissonChain P_mat u x₀ ξ) - ψ x₀) ∂μ_uv.finitePoissonLawOf =
      ∫ ξ, (∫ τ in u..v, ∑ j : Fin d, Q τ (evalPoissonChain P_mat u x₀
        ((finitePart ξ).restrict (Ioc u τ ×ˢ Set.univ))) j * ψ j) ∂μ_uv.finitePoissonLawOf := by
  intro P_mat μ_uv; have : IsFiniteMeasure μ_uv := isFiniteMeasure_markedIntensity u v Λ
  let P_uv : Measure (Measure (ℝ × ℝ)) := μ_uv.finitePoissonLawOf
  have hP_meas (i j : Fin d) : Measurable fun τ ↦ P_mat τ i j :=
    measurable_const.add (measurable_const.mul (hQ_meas i j))
  let F : (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ := fun p ↦ ψ (matrixSample (P_mat p.1.1)
    (Xminus P_mat u x₀ p.1.1 p.2) p.1.2) - ψ (Xminus P_mat u x₀ p.1.1 p.2)
  have hF_meas : Measurable F := (measurable_from_top.comp
    (measurable_matrixSample_Xminus hP_meas u x₀)).sub (measurable_from_top.comp
      ((measurable_Xminus hP_meas u x₀).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  let Bψ : ℝ := ∑ i : Fin d, |ψ i|; have hBψ : 0 ≤ Bψ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hF_bdd (p) : |F p| ≤ 2 * Bψ := abs_sub_psi_le ψ _ _
  have hF_add (q : ℝ × ℝ) (ξ : Measure (ℝ × ℝ)) : F (q, ξ + Measure.dirac q) = F (q, ξ) := by
    dsimp [F]; rw [show q = (q.1, q.2) from rfl, Xminus_add_dirac]
  have hF_split (p) : F p = max (F p) 0 - max (-F p) 0 := by
    rcases le_total (F p) 0 with h | h <;> [rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)];
      rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]] <;> ring
  have hprm : IsPoissonRandomMeasure P_uv id μ_uv := isPoissonRandomMeasure_of_laplaceFunctional
    measurable_id fun _ hf ↦ μ_uv.laplaceFunctional_finitePoissonLawOf hf
  have hae_fin : ∀ᵐ ξ ∂P_uv, IsFiniteMeasure ξ := by
    dsimp only [P_uv]; rw [Measure.finitePoissonLawOf_def]
    exact ae_isFiniteMeasure_finitePoissonLaw _ _
  have hae_simp := ae_simple_distinct_times_finitePoissonLaw u v Λ
  have hint_pos {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] {G : (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ}
      (hGm : Measurable G) (hGb : ∀ p, |G p| ≤ 2 * Bψ) (ξ : Measure (ℝ × ℝ)) :
      Integrable (fun q ↦ max (G (q, ξ)) 0) ν := integrable_max_zero_of_abs_le (2 * Bψ)
    (by positivity) (hGm.comp (measurable_id.prodMk measurable_const)) fun q ↦ hGb (q, ξ)
  let partInt (G : (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ) (ξ : Measure (ℝ × ℝ)) : ℝ :=
    ({ξ : Measure (ℝ × ℝ) | ξ Set.univ < ∞}.indicator
      (fun ξ ↦ ∫⁻ q in Set.univ, ENNReal.ofReal (max (G (q, ξ)) 0) ∂ξ) ξ).toReal
  have hpart {G : (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ} (hGm : Measurable G)
      (hGb : ∀ p, |G p| ≤ 2 * Bψ) (hGadd : ∀ q ξ, G (q, ξ + Measure.dirac q) = G (q, ξ)) :
      Integrable (partInt G) P_uv ∧
      (∀ ξ : Measure (ℝ × ℝ), IsFiniteMeasure ξ → partInt G ξ = ∫ q, max (G (q, ξ)) 0 ∂ξ) ∧
      ∫ ξ, partInt G ξ ∂P_uv = ∫ ξ, ∫ q, max (G (q, ξ)) 0 ∂μ_uv ∂P_uv := by
    let Gp : (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (max (G p) 0)
    have hGp_m : Measurable Gp := ENNReal.measurable_ofReal.comp (hGm.max measurable_const)
    have hmax_le (p) : max (G p) 0 ≤ 2 * Bψ := max_le ((le_abs_self _).trans (hGb p)) (by linarith)
    have hlt_ξ {ξ : Measure (ℝ × ℝ)} (hξ : ξ Set.univ < ∞) : ∫⁻ q, Gp (q, ξ) ∂ξ < ∞ :=
      (lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal (hmax_le (q, ξ))).trans_lt
        (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hξ)
    have hmecke : ∫⁻ ξ, ∫⁻ q, Gp (q, ξ) ∂ξ ∂P_uv = ∫⁻ q, ∫⁻ ξ, Gp (q, ξ) ∂P_uv ∂μ_uv := by
      have h := hprm.lintegral_mecke hGp_m; dsimp only [id_eq] at h; simp_rw [show ∀ q ξ,
        Gp (q, ξ + Measure.dirac q) = Gp (q, ξ) from fun q ξ ↦ by dsimp only [Gp]; rw [hGadd]]
        at h; exact h
    have hI_int : Integrable (partInt G) P_uv := ⟨(ENNReal.measurable_toReal.comp
        (Measure.measurable_indicator_lt_top_setLIntegral .univ hGp_m)).aestronglyMeasurable, by
      dsimp only [HasFiniteIntegral, partInt]; simp_rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
      refine (lintegral_mono fun ξ ↦ ?_).trans_lt (hmecke ▸ (lintegral_mono fun q ↦
        lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal (hmax_le (q, ξ))).trans_lt (by
          rw [lintegral_const, lintegral_const, measure_univ, mul_one]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ_uv _)))
      by_cases hξ : ξ Set.univ < ∞
      · rw [indicator_of_mem hξ, Measure.restrict_univ, ENNReal.ofReal_toReal (hlt_ξ hξ).ne]
      · simp [hξ]⟩
    have hprod_int : Integrable (fun p ↦ max (G p) 0) (μ_uv.prod P_uv) :=
      integrable_max_zero_of_abs_le (2 * Bψ) (by positivity) hGm hGb
    refine ⟨hI_int, fun ξ hfin ↦ by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q ↦ le_max_right (G (q, ξ)) 0)
        (@hint_pos ξ hfin G hGm hGb ξ).aestronglyMeasurable]
      dsimp only [partInt]; rw [indicator_of_mem (measure_lt_top ξ _), Measure.restrict_univ], ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
      hI_int.aestronglyMeasurable, show ∫⁻ ξ, ENNReal.ofReal (partInt G ξ) ∂P_uv =
        ∫⁻ ξ, ∫⁻ q, Gp (q, ξ) ∂ξ ∂P_uv from lintegral_congr_ae (hae_fin.mono fun ξ hfin ↦ by
          have hξ : ξ Set.univ < ∞ := @measure_lt_top _ _ ξ hfin _; dsimp only [partInt]
          rw [indicator_of_mem hξ, Measure.restrict_univ, ENNReal.ofReal_toReal (hlt_ξ hξ).ne]),
      hmecke, ← lintegral_prod Gp hGp_m.aemeasurable]
    dsimp only [Gp]; rw [← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun p ↦ le_max_right (G p) 0) hprod_int.aestronglyMeasurable,
      integral_prod _ hprod_int, integral_integral_swap hprod_int]
  obtain ⟨hp_int, hp_val, hp_eq⟩ := hpart hF_meas hF_bdd hF_add
  obtain ⟨hn_int, hn_val, hn_eq⟩ := hpart hF_meas.neg
    (fun p ↦ by simpa [abs_neg] using hF_bdd p) (fun q ξ ↦ by simp [hF_add q ξ])
  have hLHS : ∫ ξ, (ψ (evalPoissonChain P_mat u x₀ ξ) - ψ x₀) ∂P_uv =
      ∫ ξ, ∫ q, F (q, ξ) ∂μ_uv ∂P_uv := by
    have hcongr : (fun ξ ↦ ψ (evalPoissonChain P_mat u x₀ ξ) - ψ x₀) =ᵐ[P_uv]
        fun ξ ↦ partInt F ξ - partInt (-F) ξ := by
      filter_upwards [hae_fin, hae_simp] with ξ hfin ⟨n, p, hξ_eq, hp_mem, hp_inc⟩
      rw [hp_val ξ hfin, hn_val ξ hfin, ← integral_sub (@hint_pos ξ hfin F hF_meas hF_bdd ξ)
        (@hint_pos ξ hfin (-F) hF_meas.neg (fun p ↦ by simpa [abs_neg] using hF_bdd p) ξ)]
      simp_rw [show ∀ q, max (F (q, ξ)) 0 - max ((-F) (q, ξ)) 0 = F (q, ξ) from fun q ↦
        (hF_split (q, ξ)).symm, hξ_eq]; exact evalPoissonChain_telescope P_mat x₀ ψ hp_mem hp_inc
    have hint_g (g : (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ) (hgm : Measurable g)
        (hgb : ∀ p, |g p| ≤ 2 * Bψ) : Integrable (fun ξ ↦ ∫ q, max (g (q, ξ)) 0 ∂μ_uv) P_uv :=
      (integrable_max_zero_of_abs_le (2 * Bψ) (by positivity) hgm hgb).integral_prod_right
    rw [integral_congr_ae hcongr, integral_sub hp_int hn_int, hp_eq, hn_eq,
      ← integral_sub (hint_g F hF_meas hF_bdd)
        (hint_g (-F) hF_meas.neg (fun p ↦ by simpa [abs_neg] using hF_bdd p))]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
    have heq : (∫ q, max (F (q, ξ)) 0 ∂μ_uv) - ∫ q, max ((-F) (q, ξ)) 0 ∂μ_uv =
        ∫ q, F (q, ξ) ∂μ_uv := by
      rw [← integral_sub (hint_pos hF_meas hF_bdd ξ)
        (hint_pos hF_meas.neg (fun p ↦ by simpa [abs_neg] using hF_bdd p) ξ)]
      exact integral_congr_ae (ae_of_all _ fun q ↦ (hF_split (q, ξ)).symm)
    exact heq
  change ∫ ξ, (ψ (evalPoissonChain P_mat u x₀ ξ) - ψ x₀) ∂P_uv = _
  rw [hLHS]; refine integral_congr_ae (hae_simp.mono fun ξ ⟨n, p, hξ_eq, hp_mem, _⟩ ↦ ?_)
  dsimp only
  have hF_ξ : Integrable (fun q ↦ F (q, ξ)) μ_uv := integrable_of_abs_le (2 * Bψ)
    (hF_meas.comp (measurable_id.prodMk measurable_const)) fun q ↦ hF_bdd (q, ξ)
  have hinner (τ : ℝ) : ∫ w in Icc (0 : ℝ) 1, F ((τ, w), ξ) =
      (∑ j : Fin d, P_mat τ (Xminus P_mat u x₀ τ ξ) j * ψ j) - ψ (Xminus P_mat u x₀ τ ξ) := by
    let xτ := Xminus P_mat u x₀ τ ξ
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_Icc01
    have h1 : Integrable (fun w ↦ ψ (matrixSample (P_mat τ) xτ w))
        (volume.restrict (Icc (0 : ℝ) 1)) := integrable_of_abs_le Bψ (measurable_from_top.comp
      (measurable_matrixSample_of_eval (P := fun _ ↦ P_mat τ) (f := id)
        (fun _ _ ↦ measurable_const) measurable_id xτ))
      fun _ ↦ Finset.single_le_sum (f := fun k ↦ |ψ k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    change ∫ w in Icc (0 : ℝ) 1, (ψ (matrixSample (P_mat τ) xτ w) - ψ xτ) = _
    rw [integral_sub h1 (integrable_const _), setIntegral_matrixSample
      (Matrix.isStochasticMatrix_uniformizedChain (hQ_gen τ) hΛ (hΛ_dom τ)) xτ ψ]
    simp [Measure.real_def]; rfl
  have hlin (τ : ℝ) : Λ * ((∑ j : Fin d, P_mat τ (Xminus P_mat u x₀ τ ξ) j * ψ j) -
      ψ (Xminus P_mat u x₀ τ ξ)) = ∑ j : Fin d, Q τ (Xminus P_mat u x₀ τ ξ) j * ψ j := by
    let xτ := Xminus P_mat u x₀ τ ξ
    have hrow : ∑ j : Fin d, P_mat τ xτ j * ψ j = ψ xτ + Λ⁻¹ * ∑ j : Fin d, Q τ xτ j * ψ j := by
      simp_rw [P_mat, Matrix.uniformizedChain_apply, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum]; congr 1; simp [Matrix.one_apply]
    change Λ * ((∑ j : Fin d, P_mat τ xτ j * ψ j) - ψ xτ) = _
    rw [hrow, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hΛ.ne', one_mul]
  rw [integral_prod _ hF_ξ]; simp_rw [hinner]
  rw [integral_smul_measure, ENNReal.toReal_ofReal hΛ.le, smul_eq_mul,
    ← intervalIntegral.integral_of_le huv, ← intervalIntegral.integral_const_mul]
  simp_rw [hlin]; rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
  refine integral_congr_ae ((ae_restrict_of_ae (compl_mem_ae_iff.mpr
    (Finset.finite_toSet ((Finset.range n).image (fun k ↦ (p k).1)) |>.measure_zero volume))).mono
    fun τ hτ ↦ ?_)
  have hXeq : evalPoissonChain P_mat u x₀ ((finitePart ξ).restrict (Ioc u τ ×ˢ Set.univ)) =
      Xminus P_mat u x₀ τ ξ := by
    rw [hξ_eq, finitePart_eq_self]
    exact evalPoissonChain_restrict_Ioc_eq_Xminus P_mat x₀ hp_mem fun k hk heq ↦
      hτ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, heq⟩))
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun x ↦ Q τ x j * ψ j) hXeq.symm

end MeckeMartingale

/-! ### 3. Construction of the representative-player motion -/

section RepresentativeConstruction

variable {d : ℕ} {U : Type*}

private lemma abs_intervalIntegral_le_of_bound {a b s r M : ℝ} (hab : a ≤ b) (hsa : s ≤ a)
    (hbr : b ≤ r) (hM : 0 ≤ M) {f : ℝ → ℝ} (hm : Measurable f) (hb : ∀ τ, |f τ| ≤ M) :
    |∫ τ in a..b, f τ| ≤ (r - s) * M := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_Ioc a b
  have hii : IntervalIntegrable (fun τ ↦ |f τ|) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (integrable_of_abs_le M
      (continuous_abs.measurable.comp hm) fun τ ↦ by rw [abs_abs]; exact hb τ)
  calc |∫ τ in a..b, f τ|
    _ ≤ ∫ τ in a..b, |f τ| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _ in a..b, M := intervalIntegral.integral_mono hab hii intervalIntegrable_const hb
    _ = (b - a) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (r - s) * M := mul_le_mul_of_nonneg_right (sub_le_sub hbr hsa) hM

private lemma continuous_integral_prob_pair_rep [MetricSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] :
    Continuous fun p : C(U, ℝ) × ProbabilityMeasure U ↦ ∫ u, p.1 u ∂(p.2 : Measure U) := by
  rw [continuous_iff_continuousAt]; rintro ⟨f₀, μ₀⟩; rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε; have hε2 : 0 < ε / 2 := half_pos hε
  have hμ : {μ : ProbabilityMeasure U | |∫ u, f₀ u ∂(μ : Measure U) -
      ∫ u, f₀ u ∂(μ₀ : Measure U)| < ε / 2} ∈ 𝓝 μ₀ := (Metric.tendsto_nhds.mp
    ((ProbabilityMeasure.continuous_integral_continuousMap f₀).continuousAt (x := μ₀)))
    (ε / 2) hε2
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds f₀ hε2) hμ] with ⟨f, μ⟩ hp
  have hdiff : |∫ u, f u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ : Measure U)| < ε / 2 := by
    rcases isEmpty_or_nonempty U with _ | _
    · simp [Measure.eq_zero_of_isEmpty (μ : Measure U), hε2]
    · have hi (g : C(U, ℝ)) : Integrable g (μ : Measure U) :=
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub (hi f) (hi f₀)]
      calc |∫ u, f u - f₀ u ∂(μ : Measure U)|
        _ ≤ ∫ u, ‖f u - f₀ u‖ ∂(μ : Measure U) :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ _, dist f f₀ ∂(μ : Measure U) := integral_mono ((hi f).sub (hi f₀)).norm
            (integrable_const _) fun u ↦ by
              rw [Real.norm_eq_abs, ← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist u
        _ = dist f f₀ := by simp [integral_const]
        _ < ε / 2 := hp.1
  have hp2 : |∫ u, f₀ u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ₀ : Measure U)| < ε / 2 := hp.2
  dsimp only; rw [Real.dist_eq]; linarith [abs_sub_le (∫ u, f u ∂(μ : Measure U))
    (∫ u, f₀ u ∂(μ : Measure U)) (∫ u, f₀ u ∂(μ₀ : Measure U)), hdiff, hp2]

private lemma measurable_relaxedRateMatrix_Icc [MetricSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hr : r ≤ G.horizon) {m : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc s r)) (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν) (i j : Fin d) :
    Measurable fun t : Icc s r ↦ G.relaxedRateMatrix t.1 (m t.1) (ν t.1) i j := by
  let _ : BorelSpace (ProbabilityMeasure U) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  let F : C((Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d))) × U, ℝ) :=
    ⟨fun q ↦ G.rateMatrix q.1.1.1 q.1.2.1 q.2 i j,
      (hG.continuous_rateMatrix i j).comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  have hF'_cont : Continuous (fun t : Icc s r ↦
      F.curry (⟨t.1, ⟨hs.trans t.2.1, t.2.2.trans hr⟩⟩, ⟨m t.1, hm_simp t.1 t.2⟩)) :=
    F.curry.continuous.comp ((continuous_subtype_val.subtype_mk _).prodMk
      ((continuousOn_iff_continuous_domRestrict.mp hm_cont).subtype_mk _))
  exact continuous_integral_prob_pair_rep.measurable.comp
    (hF'_cont.measurable.prodMk ((isRelaxedStrategyOn_iff_measurable.mp hν) i))

private lemma measurable_Icc_dite_zero_rep {E : Type*} [MeasurableSpace E] [Zero E]
    {s r : ℝ} (hsr : s ≤ r) {g : Icc s r → E} (hg : Measurable g) :
    Measurable fun τ : ℝ ↦ if h : τ ∈ Icc s r then g ⟨τ, h⟩ else 0 := by
  have heq : (fun τ : ℝ ↦ if h : τ ∈ Icc s r then g ⟨τ, h⟩ else 0) =
      (Icc s r).indicator (fun τ ↦ g (Set.projIcc s r hsr τ)) := by
    ext τ; by_cases hτ : τ ∈ Icc s r
    · simp only [hτ, ↓reduceDIte, indicator_of_mem]
      congr 1; exact (Set.projIcc_val hsr ⟨τ, hτ⟩).symm
    · simp [hτ]
  rw [heq]; exact (hg.comp continuous_projIcc.measurable).indicator measurableSet_Icc

private lemma abs_relaxedRateMatrix_coord_le_rep [MetricSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] {G : MeanFieldGame d U} (hG : G.IsRegular)
    {C : ℝ} (hC : ∀ t ∈ Icc 0 G.horizon, ∀ m ∈ Convex.probSimplex (Fin d), ∀ u : U,
      ∀ i j : Fin d, |G.rateMatrix t m u i j| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 G.horizon) {m : EuclideanSpace ℝ (Fin d)}
    (hm : m ∈ Convex.probSimplex (Fin d)) (ν : Fin d → ProbabilityMeasure U) (i j : Fin d) :
    |G.relaxedRateMatrix t m ν i j| ≤ C := by
  rw [MeanFieldGame.relaxedRateMatrix_apply]
  have hmap : Continuous fun u : U ↦
      ((⟨t, ht⟩ : Icc (0 : ℝ) G.horizon), (⟨m, hm⟩ : ↥(Convex.probSimplex (Fin d))), u) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun u ↦ G.rateMatrix t m u i j) (ν i : Measure U) :=
    ((hG.continuous_rateMatrix i j).comp hmap).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact abs_integral_le_integral_abs.trans
    ((integral_mono hi.abs (integrable_const C) fun u ↦ hC t ht m hm u i j).trans_eq (by simp))

private lemma isProbabilityMeasure_fin_simplex {μ₀ : EuclideanSpace ℝ (Fin d)}
    (hμ₀ : μ₀ ∈ Convex.probSimplex (Fin d)) :
    IsProbabilityMeasure (∑ i : Fin d, ENNReal.ofReal (μ₀ i) • Measure.dirac i) :=
  ⟨by simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (fun i _ ↦ (Convex.mem_probSimplex_iff.mp hμ₀).1 i),
        (Convex.mem_probSimplex_iff.mp hμ₀).2, ENNReal.ofReal_one]⟩

private lemma measurable_genY {d : ℕ} [NeZero d] {P_mat Q : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ i j : Fin d, Measurable fun τ ↦ P_mat τ i j)
    (hQ : ∀ i j : Fin d, Measurable fun τ ↦ Q τ i j) (s r t₀ : ℝ) (ψ : Fin d → ℝ) :
    Measurable fun z : (Fin d × Measure (ℝ × ℝ)) × ℝ ↦
      if z.2 ∈ Icc s r then ∑ j : Fin d, Q z.2 (evalPoissonChain P_mat t₀ z.1.1
        ((finitePart z.1.2).restrict (Ioc t₀ z.2 ×ˢ Set.univ))) j * ψ j else 0 :=
  (measurable_countable_prod_rep
    (f := fun z : Fin d × ℝ ↦ if z.2 ∈ Icc s r then ∑ j : Fin d, Q z.2 z.1 j * ψ j else 0)
    fun x ↦ Measurable.ite measurableSet_Icc
      (Finset.measurable_sum Finset.univ fun j _ ↦ (hQ x j).mul_const _) measurable_const).comp
    (((measurable_evalPoissonChain hP t₀).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_finitePart_restrict_Ioc t₀).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))).prodMk measurable_snd)

/-- Existence of a filtered probability space `(Ω, ℱ, P)` and adapted jump process `X` realizing
`MeanFieldGame.IsRepresentativeMotion` on `[s, r]` with prescribed initial law `μ₀ ∈ Σ^d`. -/
theorem MeanFieldGame.IsRegular.exists_isRepresentativeMotion [NeZero d]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {η : ℝ → Fin d → ProbabilityMeasure U} (hη : IsRelaxedStrategyOn s r η)
    {μ₀ : EuclideanSpace ℝ (Fin d)} (hμ₀ : μ₀ ∈ Convex.probSimplex (Fin d)) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration (Icc s r) mΩ)
      (P : Measure Ω) (X : Icc s r → Ω → Fin d),
      G.IsRepresentativeMotion m η mΩ ℱ P X ∧
      ∀ i : Fin d, P.real {ω | X ⟨s, left_mem_Icc.mpr hsr⟩ ω = i} = μ₀ i := by
  let P_init : Measure (Fin d) := ∑ i : Fin d, ENNReal.ofReal (μ₀ i) • Measure.dirac i
  have hP_init : IsProbabilityMeasure P_init := isProbabilityMeasure_fin_simplex hμ₀
  have hP_init_real (i : Fin d) : P_init.real {i} = μ₀ i := by
    have hev : P_init {i} = ENNReal.ofReal (μ₀ i) := by
      simp only [P_init, sum_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton i)]
      rw [Finset.sum_eq_single i]
      exacts [by simp, fun j _ hj ↦ by simp [hj.symm], fun h ↦ absurd (Finset.mem_univ _) h]
    rw [Measure.real_def, hev, ENNReal.toReal_ofReal ((Convex.mem_probSimplex_iff.mp hμ₀).1 i)]
  rcases eq_or_lt_of_le hsr with rfl | hsr_lt
  · let ℱ : Filtration (Icc s s) (inferInstance : MeasurableSpace (Fin d)) :=
      ⟨fun _ ↦ inferInstance, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    refine ⟨Fin d, inferInstance, ℱ, P_init, fun _ ω ↦ ω, ⟨hP_init,
      fun _ ↦ measurable_id.stronglyMeasurable, measurable_snd, fun ψ ↦ ?_⟩,
      fun i ↦ by simpa using hP_init_real i⟩
    have hconst : (fun (t : Icc s s) (ω : Fin d) ↦ ψ ω - ∫ τ in s..t.1,
        G.generatorOp τ (m τ) (η τ) ψ (if h : τ ∈ Icc s s then ω else 0)) = fun _ ω ↦ ψ ω := by
      ext t ω; have ht : t.1 = s := le_antisymm t.2.2 t.2.1; simp [ht]
    have hψ_sm (t : Icc s s) : StronglyMeasurable[ℱ t] ψ :=
      (measurable_from_top (f := ψ)).stronglyMeasurable
    have hψ_int : Integrable ψ P_init := integrable_of_abs_le (∑ i : Fin d, |ψ i|)
      measurable_from_top fun x ↦ Finset.single_le_sum (f := fun k ↦ |ψ k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
    rw [hconst]; exact ⟨hψ_sm, fun u _ _ ↦ EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (ℱ.le u) (hψ_sm u) hψ_int)⟩
  · obtain ⟨C, hC0, hC⟩ := hG.exists_rateMatrix_bound
    let Λ : ℝ := (d : ℝ) * C + 1; have hΛ : 0 < Λ := by positivity
    let Q : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ ↦
      if h : τ ∈ Icc s r then G.relaxedRateMatrix τ (m τ) (η τ) else 0
    let P_mat : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ ↦ Matrix.uniformizedChain (Q τ) Λ
    have hQ_gen (τ : ℝ) : (Q τ).IsMarkovGenerator := by
      by_cases hτ : τ ∈ Icc s r <;> simp only [Q, hτ, ↓reduceDIte]
      exacts [hG.isMarkovGenerator_relaxedRateMatrix ⟨hs.trans hτ.1, hτ.2.trans hr⟩
        (hm_simp τ hτ) (η τ), Matrix.isMarkovGenerator_zero]
    have hQ_meas (i j : Fin d) : Measurable fun τ ↦ Q τ i j := by
      rw [show (fun τ ↦ Q τ i j) = fun τ ↦ if h : τ ∈ Icc s r then G.relaxedRateMatrix τ (m τ)
          (η τ) i j else 0 from funext fun τ ↦ by dsimp only [Q]; split_ifs <;> rfl]
      exact measurable_Icc_dite_zero_rep hsr
        (measurable_relaxedRateMatrix_Icc hG hs hr hm_cont hm_simp hη i j)
    have hQ_bdd (τ : ℝ) (i j : Fin d) : |Q τ i j| ≤ C := by
      by_cases hτ : τ ∈ Icc s r <;> simp only [Q, hτ, ↓reduceDIte]
      exacts [abs_relaxedRateMatrix_coord_le_rep hG hC ⟨hs.trans hτ.1, hτ.2.trans hr⟩
        (hm_simp τ hτ) (η τ) i j, by simpa using hC0]
    have hΛ_dom (τ : ℝ) (i : Fin d) : Matrix.departureRate (Q τ) i ≤ Λ := calc
      Matrix.departureRate (Q τ) i = ∑ j ∈ Finset.univ.erase i, Q τ i j := rfl
      _ ≤ ∑ _j ∈ Finset.univ.erase i, C :=
          Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hQ_bdd τ i j)
      _ ≤ ∑ _j : Fin d, C :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ hC0
      _ = (d : ℝ) * C := by simp
      _ ≤ Λ := by dsimp [Λ]; linarith
    have hP_meas (i j : Fin d) : Measurable fun τ ↦ P_mat τ i j :=
      measurable_const.add (measurable_const.mul (hQ_meas i j))
    let μ_sr : Measure (ℝ × ℝ) :=
      (ENNReal.ofReal Λ • volume.restrict (Ioc s r)).prod (volume.restrict (Icc (0 : ℝ) 1))
    have : IsFiniteMeasure μ_sr := isFiniteMeasure_markedIntensity s r Λ
    let P_sr : Measure (Measure (ℝ × ℝ)) := μ_sr.finitePoissonLawOf
    let Ω : Type := Fin d × Measure (ℝ × ℝ); let P : Measure Ω := P_init.prod P_sr
    let π (t : Icc s r) (ω : Ω) : Fin d × Measure (ℝ × ℝ) :=
      (ω.1, (finitePart ω.2).restrict (Ioc s t.1 ×ˢ Set.univ))
    have hπ_meas (t : Icc s r) : Measurable (π t) := measurable_fst.prodMk
      (((measurable_measure_restrict (measurableSet_Ioc.prod .univ)).comp
        measurable_finitePart).comp measurable_snd)
    let ℱ : Filtration (Icc s r) (inferInstance : MeasurableSpace Ω) :=
      { seq := fun t ↦ MeasurableSpace.comap (π t) inferInstance
        mono' := fun u v huv ↦ by
          let res : Fin d × Measure (ℝ × ℝ) → Fin d × Measure (ℝ × ℝ) :=
            fun q ↦ (q.1, q.2.restrict (Ioc s u.1 ×ˢ Set.univ))
          have hcomp : π u = res ∘ π v := funext fun ω ↦ Prod.ext rfl <| by
            dsimp [π, res]
            rw [Measure.restrict_restrict (measurableSet_Ioc.prod .univ), prod_inter_prod,
              univ_inter, Ioc_inter_Ioc, max_self, min_eq_left (Subtype.coe_le_coe.mpr huv)]
          dsimp only
          rw [hcomp, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_fst.prodMk
            ((measurable_measure_restrict (measurableSet_Ioc.prod .univ)).comp
              measurable_snd)).comap_le
        le' := fun t ↦ (hπ_meas t).comap_le }
    let X (t : Icc s r) (ω : Ω) : Fin d := evalPoissonChain P_mat s (π t ω).1 (π t ω).2
    have hX_adp : StronglyAdapted ℱ X := fun t ↦ ((measurable_evalPoissonChain hP_meas s).comp
      (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
    have hX_joint : Measurable (fun p : Icc s r × Ω ↦ X p.1 p.2) :=
      (measurable_evalPoissonChain hP_meas s).comp ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_finitePart_restrict_Ioc s).comp ((measurable_subtype_coe.comp
          measurable_fst).prodMk (measurable_snd.comp measurable_snd))))
    have hinit (i : Fin d) : P.real {ω | X ⟨s, left_mem_Icc.mpr hsr⟩ ω = i} = μ₀ i := by
      have hset : {ω : Ω | X ⟨s, left_mem_Icc.mpr hsr⟩ ω = i} = {i} ×ˢ Set.univ := by
        ext ⟨x, ξ⟩; dsimp [X, π]; rw [Ioc_self, empty_prod, Measure.restrict_empty,
          evalPoissonChain_zero]; exact ⟨fun h ↦ ⟨h, mem_univ _⟩, fun h ↦ h.1⟩
      rw [hset, Measure.real_def, Measure.prod_prod, measure_univ, mul_one]; exact hP_init_real i
    refine ⟨Ω, inferInstance, ℱ, P, X, ⟨inferInstance, hX_adp, hX_joint, fun ψ ↦ ?_⟩, hinit⟩
    let M (t : Icc s r) (ω : Ω) : ℝ := ψ (X t ω) -
      ∫ τ in s..t.1, G.generatorOp τ (m τ) (η τ) ψ (if h : τ ∈ Icc s r then X ⟨τ, h⟩ ω else 0)
    let Bψ : ℝ := ∑ i : Fin d, |ψ i|
    have hψ_bdd (i : Fin d) : |ψ i| ≤ Bψ :=
      Finset.single_le_sum (f := fun k ↦ |ψ k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hBψ_nn : 0 ≤ Bψ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hgen_bdd (τ : ℝ) (i : Fin d) : |∑ j : Fin d, Q τ i j * ψ j| ≤ C * Bψ := calc
      |∑ j : Fin d, Q τ i j * ψ j| ≤ ∑ j : Fin d, |Q τ i j * ψ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, C * |ψ j| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hQ_bdd τ i j) (abs_nonneg _)
      _ = C * Bψ := by dsimp [Bψ]; rw [← Finset.mul_sum]
    have hgen_eq (τ : ℝ) (hτ : τ ∈ Icc s r) (x : Fin d) :
        G.generatorOp τ (m τ) (η τ) ψ x = ∑ j : Fin d, Q τ x j * ψ j := by
      simp only [MeanFieldGame.generatorOp_apply, Q, hτ, ↓reduceDIte]
    let Y (q : Fin d × Measure (ℝ × ℝ)) (τ : ℝ) : ℝ := if τ ∈ Icc s r then ∑ j : Fin d,
      Q τ (evalPoissonChain P_mat s q.1 ((finitePart q.2).restrict (Ioc s τ ×ˢ Set.univ))) j * ψ j
      else 0
    have hY_meas : Measurable (fun p : (Fin d × Measure (ℝ × ℝ)) × ℝ ↦ Y p.1 p.2) :=
      measurable_genY hP_meas hQ_meas s r s ψ
    have hY_bdd (q : Fin d × Measure (ℝ × ℝ)) (τ : ℝ) : |Y q τ| ≤ C * Bψ := by
      dsimp [Y]; split_ifs; exacts [hgen_bdd _ _, by rw [abs_zero]; exact mul_nonneg hC0 hBψ_nn]
    have hgen_ii {a b : ℝ} (hab : a ≤ b) (hsa : s ≤ a) (hbr : b ≤ r) (ω : Ω) :
        IntervalIntegrable (fun τ ↦ G.generatorOp τ (m τ) (η τ) ψ
          (if h : τ ∈ Icc s r then X ⟨τ, h⟩ ω else 0)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      have : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_Ioc a b
      refine (integrable_of_abs_le (C * Bψ) (hY_meas.comp (measurable_const.prodMk measurable_id))
        fun τ ↦ hY_bdd ω τ).congr (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_)
      have hτ_sr : τ ∈ Icc s r := ⟨hsa.trans hτ.1.le, hτ.2.trans hbr⟩
      dsimp only [Function.comp_apply, id_eq, Y]
      simp only [hτ_sr, ↓reduceDIte, ↓reduceIte, hgen_eq τ hτ_sr]; rfl
    have hIt_eq (t : Icc s r) (ω : Ω) : (∫ τ in s..t.1, Y (π t ω) τ) = ∫ τ in s..t.1,
        G.generatorOp τ (m τ) (η τ) ψ (if h : τ ∈ Icc s r then X ⟨τ, h⟩ ω else 0) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le t.2.1] at hτ; have hτ_sr : τ ∈ Icc s r := ⟨hτ.1, hτ.2.trans t.2.2⟩
      simp only [Y, hτ_sr, ↓reduceIte, ↓reduceDIte, hgen_eq τ hτ_sr]; congr 2; dsimp [X, π]
      have : IsFiniteMeasure ((finitePart ω.2).restrict (Ioc s t.1 ×ˢ Set.univ)) := inferInstance
      rw [finitePart_eq_self, Measure.restrict_restrict (measurableSet_Ioc.prod .univ),
        prod_inter_prod, univ_inter, Ioc_inter_Ioc, max_self, min_eq_left hτ.2]
    have hM_adp : StronglyAdapted ℱ M := fun t ↦ by
      let ν_t : Measure ℝ := volume.restrict (Ioc s t.1)
      have : IsFiniteMeasure ν_t := isFiniteMeasure_Ioc s t.1
      have hIt_int (ω : Ω) : (∫ τ, Y (π t ω) τ ∂ν_t) = ∫ τ in s..t.1,
          G.generatorOp τ (m τ) (η τ) ψ (if h : τ ∈ Icc s r then X ⟨τ, h⟩ ω else 0) := by
        dsimp only [ν_t]; rw [← intervalIntegral.integral_of_le t.2.1]; exact hIt_eq t ω
      have hI_adp : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ τ, Y (π t ω) τ ∂ν_t) :=
        (((hY_meas.stronglyMeasurable.integral_prod_right' (ν := ν_t)).measurable).comp
          (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
      exact ((measurable_from_top.comp (hX_adp t).measurable).stronglyMeasurable).sub
        ((funext hIt_int) ▸ hI_adp)
    have hM_int (t : Icc s r) : Integrable (M t) P :=
      Integrable.of_bound ((hM_adp t).mono (ℱ.le t)).aestronglyMeasurable
        (Bψ + (r - s) * (C * Bψ)) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans (add_le_add (hψ_bdd _) ?_)
          rw [← hIt_eq t ω]
          exact abs_intervalIntegral_le_of_bound t.2.1 le_rfl t.2.2 (mul_nonneg hC0 hBψ_nn)
            (hY_meas.comp (measurable_const.prodMk measurable_id)) (hY_bdd _))
    refine ⟨hM_adp, fun u v huv ↦ (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le u) (hM_int v)
      (fun _ _ _ ↦ (hM_int u).integrableOn) (fun A hA _ ↦ ?_)
      (hM_adp u).aestronglyMeasurable).symm⟩
    obtain ⟨B, hB, rfl⟩ := hA; have hAm : MeasurableSet (π u ⁻¹' B) := (hπ_meas u) hB
    rw [eq_comm, ← sub_eq_zero, ← integral_sub ((hM_int v).integrableOn (s := π u ⁻¹' B))
      ((hM_int u).integrableOn (s := π u ⁻¹' B)), ← integral_indicator hAm]
    have hf_ind : Integrable ((π u ⁻¹' B).indicator fun ω ↦ M v ω - M u ω) (P_init.prod P_sr) :=
      ((hM_int v).sub (hM_int u)).indicator hAm
    dsimp only [Ω, P]; rw [integral_prod _ hf_ind]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x₀ ↦ ?_)
    classical
    dsimp only
    let μ_uv : Measure (ℝ × ℝ) :=
      (ENNReal.ofReal Λ • volume.restrict (Ioc u.1 v.1)).prod (volume.restrict (Icc (0 : ℝ) 1))
    have : IsFiniteMeasure μ_uv := isFiniteMeasure_markedIntensity u.1 v.1 Λ
    let P_uv : Measure (Measure (ℝ × ℝ)) := μ_uv.finitePoissonLawOf
    let R_su (ξ : Measure (ℝ × ℝ)) := (finitePart ξ).restrict (Ioc s u.1 ×ˢ Set.univ)
    let R_uv (ξ : Measure (ℝ × ℝ)) := (finitePart ξ).restrict (Ioc u.1 v.1 ×ˢ Set.univ)
    have hR_m (a b : ℝ) :
        Measurable fun ξ ↦ (finitePart ξ).restrict (Ioc a b ×ˢ (Set.univ : Set ℝ)) :=
      (measurable_measure_restrict (measurableSet_Ioc.prod .univ)).comp measurable_finitePart
    have hae_fin_sr : ∀ᵐ ξ ∂P_sr, IsFiniteMeasure ξ := by
      dsimp only [P_sr]; rw [Measure.finitePoissonLawOf_def]
      exact ae_isFiniteMeasure_finitePoissonLaw _ _
    have hind_R : IndepFun R_su R_uv P_sr :=
      ((isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
        μ_sr.laplaceFunctional_finitePoissonLawOf hf).congr measurable_finitePart
        (hae_fin_sr.mono fun ξ _ ↦ (finitePart_eq_self ξ).symm)).indepFun_restrict
        (measurableSet_Ioc.prod .univ) (measurableSet_Ioc.prod .univ)
        (Set.disjoint_left.mpr fun p h1 h2 ↦ not_le_of_gt h2.1.1 h1.1.2)
    have hlaw_uv : P_sr.map R_uv = P_uv := by
      rw [← Measure.map_id (μ := P_uv)]
      refine Measure.map_eq_of_laplaceFunctional_eq (hR_m u.1 v.1).aemeasurable
        measurable_id.aemeasurable fun f hf ↦ ?_
      rw [Measure.laplaceFunctional_congr_ae (M := fun ξ ↦ ξ.restrict (Ioc u.1 v.1 ×ˢ Set.univ))
          (hae_fin_sr.mono fun ξ _ ↦ by dsimp [R_uv]; rw [finitePart_eq_self]),
        show (fun ξ : Measure (ℝ × ℝ) ↦ ξ.restrict (Ioc u.1 v.1 ×ˢ Set.univ)) =
          fun ξ ↦ (id ξ).restrict (Ioc u.1 v.1 ×ˢ Set.univ) from rfl,
        Measure.laplaceFunctional_restrict P_sr id (measurableSet_Ioc.prod .univ) f,
        Measure.laplaceFunctional_finitePoissonLawOf μ_sr
          (hf.indicator (measurableSet_Ioc.prod .univ)),
        Measure.laplaceFunctional_finitePoissonLawOf μ_uv hf]
      congr 2; rw [show (fun x : ℝ × ℝ ↦
            1 - (ENNReal.expNeg ((Ioc u.1 v.1 ×ˢ Set.univ).indicator f x) : ℝ≥0∞)) =
          (Ioc u.1 v.1 ×ˢ Set.univ).indicator (fun x ↦ 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) by
            ext x; by_cases hx : x ∈ Ioc u.1 v.1 ×ˢ Set.univ <;> simp [hx],
        lintegral_indicator (measurableSet_Ioc.prod .univ)]
      congr 1; simp only [μ_sr, μ_uv]
      rw [← Measure.prod_restrict, Measure.restrict_smul,
        Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_univ, Ioc_inter_Ioc,
        max_eq_left u.2.1, min_eq_left v.2.2]
    have hmap_pair : P_sr.map (fun ξ ↦ (R_su ξ, R_uv ξ)) = (P_sr.map R_su).prod P_uv := by
      rw [hind_R.map_prod_eq_prod_map_map (hR_m s u.1).aemeasurable (hR_m u.1 v.1).aemeasurable,
        hlaw_uv]
    let Xuv (p : (Fin d × Measure (ℝ × ℝ)) × Measure (ℝ × ℝ)) : Fin d :=
      evalPoissonChain P_mat s p.1.1 p.1.2
    have hXuv_m : Measurable Xuv := (measurable_evalPoissonChain hP_meas s).comp measurable_fst
    let Y_uv (z : ((Fin d × Measure (ℝ × ℝ)) × Measure (ℝ × ℝ)) × ℝ) : ℝ :=
      if z.2 ∈ Icc s r then ∑ j : Fin d, Q z.2 (evalPoissonChain P_mat u.1 (Xuv z.1)
        ((finitePart z.1.2).restrict (Ioc u.1 z.2 ×ˢ Set.univ))) j * ψ j else 0
    have hY_uv_m : Measurable Y_uv := (measurable_genY hP_meas hQ_meas s r u.1 ψ).comp
      (((hXuv_m.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd)
    have hY_uv_bdd (z) : |Y_uv z| ≤ C * Bψ := by
      dsimp only [Y_uv]; split_ifs
      exacts [hgen_bdd _ _, by rw [abs_zero]; exact mul_nonneg hC0 hBψ_nn]
    let ν_uv : Measure ℝ := volume.restrict (Ioc u.1 v.1)
    have : IsFiniteMeasure ν_uv := isFiniteMeasure_Ioc u.1 v.1
    let Gval_int (p : (Fin d × Measure (ℝ × ℝ)) × Measure (ℝ × ℝ)) : ℝ :=
      ∫ τ in u.1..v.1, ∑ j : Fin d, Q τ (evalPoissonChain P_mat u.1 (Xuv p)
        ((finitePart p.2).restrict (Ioc u.1 τ ×ˢ Set.univ))) j * ψ j
    have h2_eq (p) : Gval_int p = ∫ τ, Y_uv (p, τ) ∂ν_uv := by
      dsimp only [Gval_int]; rw [intervalIntegral.integral_of_le (Subtype.coe_le_coe.mpr huv)]
      refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_)
      have hτ_sr : τ ∈ Icc s r := ⟨u.2.1.trans hτ.1.le, hτ.2.trans v.2.2⟩
      dsimp only [Y_uv]; simp only [hτ_sr, ↓reduceIte]
    have hGval_int_m : Measurable Gval_int := by simpa only [← h2_eq] using
      (hY_uv_m.stronglyMeasurable.integral_prod_right' (ν := ν_uv)).measurable
    let Gval (q : Fin d × Measure (ℝ × ℝ)) (η_uv : Measure (ℝ × ℝ)) : ℝ :=
      ψ (evalPoissonChain P_mat u.1 (Xuv (q, η_uv)) η_uv) - ψ (Xuv (q, η_uv)) - Gval_int (q, η_uv)
    have hGval_meas : Measurable (Function.uncurry Gval) :=
      ((measurable_from_top.comp ((measurable_evalPoissonChain hP_meas u.1).comp
        (hXuv_m.prodMk measurable_snd))).sub (measurable_from_top.comp hXuv_m)).sub hGval_int_m
    have hGval_bdd (q : Fin d × Measure (ℝ × ℝ)) (η_uv : Measure (ℝ × ℝ)) :
        |Gval q η_uv| ≤ 2 * Bψ + (r - s) * (C * Bψ) := by
      refine (abs_sub _ _).trans (add_le_add (abs_sub_psi_le ψ _ _) ?_)
      rw [h2_eq, ← intervalIntegral.integral_of_le (Subtype.coe_le_coe.mpr huv)]
      exact abs_intervalIntegral_le_of_bound (Subtype.coe_le_coe.mpr huv) u.2.1 v.2.2
        (mul_nonneg hC0 hBψ_nn) (hY_uv_m.comp (measurable_const.prodMk measurable_id))
        fun _ ↦ hY_uv_bdd _
    let H : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ := fun z ↦
      if (x₀, z.1) ∈ B then Gval (x₀, z.1) z.2 else 0
    have hH_m : Measurable H := Measurable.ite
      (hB.preimage (measurable_const.prodMk measurable_fst))
      (hGval_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
      measurable_const
    have hH_int : Integrable H ((P_sr.map R_su).prod P_uv) :=
      integrable_of_abs_le (2 * Bψ + (r - s) * (C * Bψ)) hH_m fun z ↦ by
        dsimp only [H]; split_ifs; exacts [hGval_bdd (x₀, z.1) z.2, by rw [abs_zero]; positivity]
    have hae_H : (fun ξ ↦ (π u ⁻¹' B).indicator (fun ω ↦ M v ω - M u ω) (x₀, ξ)) =ᵐ[P_sr]
        fun ξ ↦ H (R_su ξ, R_uv ξ) := by
      refine (ae_simple_distinct_times_finitePoissonLaw s r Λ).mono
        fun ξ ⟨n, p, hξ_eq, hp_mem, hp_inc⟩ ↦ ?_
      have : IsFiniteMeasure ξ := ⟨hξ_eq ▸ by simp⟩; dsimp only [H]
      by_cases hmem : (x₀, R_su ξ) ∈ B
      · rw [indicator_of_mem (show (x₀, ξ) ∈ π u ⁻¹' B from hmem)]; simp only [hmem, ↓reduceIte]
        have hsub : M v (x₀, ξ) - M u (x₀, ξ) = ψ (X v (x₀, ξ)) - ψ (X u (x₀, ξ)) -
            ∫ τ in u.1..v.1, G.generatorOp τ (m τ) (η τ) ψ
              (if h : τ ∈ Icc s r then X ⟨τ, h⟩ (x₀, ξ) else 0) := by
          dsimp only [M]; rw [sub_sub_sub_comm, ← intervalIntegral.integral_interval_sub_left
            (hgen_ii v.2.1 le_rfl v.2.2 (x₀, ξ)) (hgen_ii u.2.1 le_rfl u.2.2 (x₀, ξ))]
        rw [hsub]; dsimp only [Gval, Gval_int, Xuv]
        rw [show X v (x₀, ξ) = evalPoissonChain P_mat u.1 (evalPoissonChain P_mat s x₀ (R_su ξ))
            (R_uv ξ) by
          dsimp only [X, π, R_su, R_uv]; rw [finitePart_eq_self, hξ_eq]
          exact evalPoissonChain_restrict_split P_mat u.2.1 huv v.2.2 x₀ hp_mem hp_inc]; congr 1
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le (Subtype.coe_le_coe.mpr huv)] at hτ
        have hτ_sr : τ ∈ Icc s r := ⟨u.2.1.trans hτ.1, hτ.2.trans v.2.2⟩
        simp only [hτ_sr, ↓reduceDIte, hgen_eq τ hτ_sr]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun x ↦ Q τ x j * ψ j) ?_
        dsimp only [X, π, R_su, R_uv]
        have : IsFiniteMeasure ((finitePart ξ).restrict (Ioc u.1 v.1 ×ˢ Set.univ)) := inferInstance
        rw [finitePart_eq_self, finitePart_eq_self,
          Measure.restrict_restrict (measurableSet_Ioc.prod .univ), prod_inter_prod, univ_inter,
          Ioc_inter_Ioc, max_self, min_eq_left hτ.2, hξ_eq]
        exact evalPoissonChain_restrict_split P_mat u.2.1 hτ.1 hτ_sr.2 x₀ hp_mem hp_inc
      · rw [indicator_of_notMem (show (x₀, ξ) ∉ π u ⁻¹' B from hmem)]; simp [hmem]
    rw [integral_congr_ae hae_H, ← integral_map ((hR_m s u.1).prodMk (hR_m u.1 v.1)).aemeasurable
      (hmap_pair ▸ hH_m.aestronglyMeasurable), hmap_pair, integral_prod _ hH_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun ξ₁ ↦ ?_)
    dsimp only [H]; rw [Pi.zero_apply]; by_cases hmem : (x₀, ξ₁) ∈ B
    · simp only [hmem, ↓reduceIte]; let xu := evalPoissonChain P_mat s x₀ ξ₁
      have h1_int : Integrable (fun η_uv ↦ ψ (evalPoissonChain P_mat u.1 xu η_uv) - ψ xu) P_uv :=
        integrable_of_abs_le (2 * Bψ) ((measurable_from_top.comp ((measurable_evalPoissonChain
          hP_meas u.1).comp (measurable_const.prodMk measurable_id))).sub measurable_const)
          fun _ ↦ abs_sub_psi_le ψ _ _
      have h2_int : Integrable (fun η_uv ↦ Gval_int ((x₀, ξ₁), η_uv)) P_uv :=
        integrable_of_abs_le (4 * Bψ + (r - s) * (C * Bψ)) (hGval_int_m.comp
          (measurable_const.prodMk measurable_id)) fun η_uv ↦ by
            have h1 : Gval_int ((x₀, ξ₁), η_uv) = (ψ (evalPoissonChain P_mat u.1 xu η_uv) - ψ xu) -
                Gval (x₀, ξ₁) η_uv := by dsimp only [Gval, xu, Xuv]; ring
            have hge := hGval_bdd (x₀, ξ₁) η_uv; dsimp only [Bψ] at hge ⊢; rw [h1]
            exact (abs_sub _ _).trans (by
              linarith [abs_sub_psi_le ψ (evalPoissonChain P_mat u.1 xu η_uv) xu, hge])
      change ∫ η_uv, ((ψ (evalPoissonChain P_mat u.1 xu η_uv) - ψ xu) -
        Gval_int ((x₀, ξ₁), η_uv)) ∂P_uv = 0
      rw [integral_sub h1_int h2_int, sub_eq_zero]
      exact mecke_evalPoissonChain_eq hQ_gen hQ_meas hΛ hΛ_dom huv xu ψ
    · simp [hmem]

/-- Universe-polymorphic existence of a representative-player motion on `Ω : Type v`. -/
theorem MeanFieldGame.IsRegular.exists_isRepresentativeMotion_ulift.{v, u} {U : Type u} [NeZero d]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {η : ℝ → Fin d → ProbabilityMeasure U} (hη : IsRelaxedStrategyOn s r η)
    {μ₀ : EuclideanSpace ℝ (Fin d)} (hμ₀ : μ₀ ∈ Convex.probSimplex (Fin d)) :
    ∃ (Ω : Type v) (mΩ : MeasurableSpace Ω) (ℱ : Filtration (Icc s r) mΩ)
      (P : Measure Ω) (X : Icc s r → Ω → Fin d),
      G.IsRepresentativeMotion m η mΩ ℱ P X ∧
      ∀ i : Fin d, P.real {ω | X ⟨s, left_mem_Icc.mpr hsr⟩ ω = i} = μ₀ i := by
  obtain ⟨Ω₀, mΩ₀, ℱ₀, P₀, X₀, ⟨hP₀, hadp₀, hjoint₀, hmart₀⟩, hinit₀⟩ :=
    hG.exists_isRepresentativeMotion hs hsr hr hm_cont hm_simp hη hμ₀
  let _ : MeasurableSpace Ω₀ := mΩ₀; let Ω : Type v := ULift.{v, 0} Ω₀
  let e : Ω ≃ᵐ Ω₀ := MeasurableEquiv.ulift
  let ℱ : Filtration (Icc s r) inferInstance :=
    ⟨fun t ↦ (ℱ₀ t).map ULift.up, fun _ _ h ↦ MeasurableSpace.map_mono (ℱ₀.mono h),
      fun t ↦ MeasurableSpace.map_mono (ℱ₀.le t)⟩
  let P : Measure Ω := P₀.map e.symm; let X : Icc s r → Ω → Fin d := fun t ω ↦ X₀ t ω.down
  have hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr hP₀
  have he_t (t : Icc s r) : Measurable[ℱ t, ℱ₀ t] ULift.down := fun _ hs ↦ hs
  refine ⟨Ω, inferInstance, ℱ, P, X, ⟨hP, fun t ↦ (hadp₀ t).comp_measurable (he_t t),
    hjoint₀.comp (measurable_fst.prodMk (e.measurable.comp measurable_snd)), fun ψ ↦ ?_⟩,
    fun i ↦ ?_⟩
  · let M₀ (t : Icc s r) (ω₀ : Ω₀) : ℝ := ψ (X₀ t ω₀) -
      ∫ τ in s..t.1, G.generatorOp τ (m τ) (η τ) ψ
        (if h : τ ∈ Icc s r then X₀ ⟨τ, h⟩ ω₀ else 0)
    let M (t : Icc s r) (ω : Ω) : ℝ := ψ (X t ω) -
      ∫ τ in s..t.1, G.generatorOp τ (m τ) (η τ) ψ (if h : τ ∈ Icc s r then X ⟨τ, h⟩ ω else 0)
    have hMeq (t : Icc s r) (ω : Ω) : M t ω = M₀ t (e ω) := rfl
    have hM_adp : StronglyAdapted ℱ M := fun t ↦
      ((hmart₀ ψ).stronglyAdapted t).comp_measurable (he_t t)
    have hM_int (t : Icc s r) : Integrable (M t) P :=
      (integrable_map_measure ((hM_adp t).mono (ℱ.le t)).aestronglyMeasurable
        e.symm.measurable.aemeasurable).mpr ((hmart₀ ψ).integrable t)
    refine ⟨hM_adp, fun u v huv ↦ (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le u) (hM_int v)
      (fun _ _ _ ↦ (hM_int u).integrableOn) (fun A hA _ ↦ ?_) (hM_adp u).aestronglyMeasurable).symm⟩
    have hA₀ : MeasurableSet[ℱ₀ u] (ULift.up ⁻¹' A) := hA
    have hpre : e.symm ⁻¹' A = ULift.up ⁻¹' A := rfl
    rw [setIntegral_map_equiv e.symm (M v) A, setIntegral_map_equiv e.symm (M u) A, hpre]
    simp_rw [hMeq, e.apply_symm_apply]; exact (hmart₀ ψ).setIntegral_eq huv hA₀
  · have hS₀ : MeasurableSet {ω₀ : Ω₀ | X₀ ⟨s, left_mem_Icc.mpr hsr⟩ ω₀ = i} :=
      (hadp₀ ⟨s, left_mem_Icc.mpr hsr⟩).measurable.mono (ℱ₀.le _) le_rfl (measurableSet_singleton i)
    dsimp only [P]
    rw [show {ω : Ω | X ⟨s, left_mem_Icc.mpr hsr⟩ ω = i} =
          e ⁻¹' {ω₀ : Ω₀ | X₀ ⟨s, left_mem_Icc.mpr hsr⟩ ω₀ = i} from rfl,
      Measure.real_def, Measure.map_apply e.symm.measurable (e.measurable hS₀),
      show e.symm ⁻¹' (e ⁻¹' {ω₀ : Ω₀ | X₀ ⟨s, left_mem_Icc.mpr hsr⟩ ω₀ = i}) =
          {ω₀ : Ω₀ | X₀ ⟨s, left_mem_Icc.mpr hsr⟩ ω₀ = i} from by ext ω₀; simp [e],
      ← Measure.real_def]; exact hinit₀ i

end RepresentativeConstruction

/-! ### 4. Probabilistic dynamic-programming equivalence (``) -/

section ProbabilisticEquivalence

/-- Expected total payoff
`𝔼[σ(X(T), m(T)) + ∫_{t₀}^T g(t, X(t), m(t), η(t)) dt]` (``) of a
representative-player motion `X` on `[t₀, G.horizon]` under distribution flow `m` and relaxed
feedback strategy `η`. -/
@[expose] def MeanFieldGame.representativePayoff {d : ℕ} [NeZero d] {U : Type*}
    [MeasurableSpace U] (G : MeanFieldGame d U) (t₀ : ℝ) (m : ℝ → EuclideanSpace ℝ (Fin d))
    (η : ℝ → Fin d → ProbabilityMeasure U) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Icc t₀ G.horizon → Ω → Fin d) : ℝ :=
  ∫ ω,
    (G.terminalPayoff
        (if h : G.horizon ∈ Icc t₀ G.horizon then X ⟨G.horizon, h⟩ ω else 0)
        (m G.horizon) +
      ∫ t in t₀..G.horizon,
        G.relaxedRunningPayoff t (m t) (η t)
          (if h : t ∈ Icc t₀ G.horizon then X ⟨t, h⟩ ω else 0)) ∂P

/-- Definitional expansion of `MeanFieldGame.representativePayoff`. -/
theorem MeanFieldGame.representativePayoff_def {d : ℕ} [NeZero d] {U : Type*} [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m : ℝ → EuclideanSpace ℝ (Fin d))
    (η : ℝ → Fin d → ProbabilityMeasure U) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Icc t₀ G.horizon → Ω → Fin d) :
    G.representativePayoff t₀ m η P X =
      ∫ ω,
        (G.terminalPayoff
            (if h : G.horizon ∈ Icc t₀ G.horizon then X ⟨G.horizon, h⟩ ω else 0)
            (m G.horizon) +
          ∫ t in t₀..G.horizon,
            G.relaxedRunningPayoff t (m t) (η t)
              (if h : t ∈ Icc t₀ G.horizon then X ⟨t, h⟩ ω else 0)) ∂P := rfl

/-- When `t₀ ≤ G.horizon`, `G.representativePayoff t₀ m η P X` evaluates the terminal payoff at
`X ⟨G.horizon, right_mem_Icc.mpr ht₀⟩`. -/
theorem MeanFieldGame.representativePayoff_eq_of_le {d : ℕ} [NeZero d] {U : Type*}
    [MeasurableSpace U] (G : MeanFieldGame d U) {t₀ : ℝ} (ht₀ : t₀ ≤ G.horizon)
    (m : ℝ → EuclideanSpace ℝ (Fin d)) (η : ℝ → Fin d → ProbabilityMeasure U)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Icc t₀ G.horizon → Ω → Fin d) :
    G.representativePayoff t₀ m η P X =
      ∫ ω,
        (G.terminalPayoff (X ⟨G.horizon, right_mem_Icc.mpr ht₀⟩ ω) (m G.horizon) +
          ∫ t in t₀..G.horizon,
            G.relaxedRunningPayoff t (m t) (η t)
              (if h : t ∈ Icc t₀ G.horizon then X ⟨t, h⟩ ω else 0)) ∂P := by
  simp only [MeanFieldGame.representativePayoff_def, right_mem_Icc.mpr ht₀, ↓reduceDIte]

/-- Representation of `G.representativePayoff` in terms of the marginal law
`MeanFieldGame.processLaw P X` (``). -/
theorem MeanFieldGame.IsRepresentativeMotion.representativePayoff_eq_integral {d : ℕ} [NeZero d]
    {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc t₀ G.horizon))
    (hm_simp : ∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d))
    {η : ℝ → Fin d → ProbabilityMeasure U} (hη : IsRelaxedStrategyOn t₀ G.horizon η)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration (Icc t₀ G.horizon) mΩ} {P : Measure Ω}
    {X : Icc t₀ G.horizon → Ω → Fin d} (hX : G.IsRepresentativeMotion m η mΩ ℱ P X) :
    G.representativePayoff t₀ m η P X =
      ∑ i : Fin d, MeanFieldGame.processLaw P X G.horizon i * G.terminalVec (m G.horizon) i +
        ∫ t in t₀..G.horizon,
          ∑ i : Fin d,
            MeanFieldGame.processLaw P X t i * G.relaxedRunningPayoff t (m t) (η t) i := by
  rw [G.representativePayoff_eq_of_le ht₀.2]
  exact hX.integral_payoff_eq hG ht₀ hm_cont hm_simp hη

/-- Upper bound on `G.representativePayoff` over all motions of the representative player along a
Bellman solution `(m, φ)` with terminal condition `φ(T) = σ(m(T))`. -/
theorem MeanFieldGame.IsRegular.representativePayoff_le_of_solvesBellmanOn {d : ℕ} [NeZero d]
    {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m φ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc t₀ G.horizon))
    (hm_simp : ∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d))
    (hφ : G.SolvesBellmanOn t₀ G.horizon m φ)
    (hφT : φ G.horizon = G.terminalVec (m G.horizon))
    {η : ℝ → Fin d → ProbabilityMeasure U} (hη : IsRelaxedStrategyOn t₀ G.horizon η)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration (Icc t₀ G.horizon) mΩ} {P : Measure Ω}
    {X : Icc t₀ G.horizon → Ω → Fin d} (hX : G.IsRepresentativeMotion m η mΩ ℱ P X) :
    G.representativePayoff t₀ m η P X ≤
      ∑ i : Fin d, MeanFieldGame.processLaw P X t₀ i * φ t₀ i := by
  rw [G.representativePayoff_eq_of_le ht₀.2]
  exact hG.representativeMotion_payoff_le ht₀ hm_cont hm_simp hφ hφT hη hX

/-- Along any witnessed relaxed MFG equilibrium `(φ, m, νHat)`, every representative-player motion
`X` under `(m, νHat)` attains expected payoff `∑ i, P(X(t₀) = i) * φ_i(t₀)`. -/
theorem MeanFieldGame.IsRegular.representativePayoff_eq_of_isMFGSolutionWith {d : ℕ} [NeZero d]
    {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} {φ m : ℝ → EuclideanSpace ℝ (Fin d)}
    {νHat : ℝ → Fin d → ProbabilityMeasure U}
    (hsol : G.IsMFGSolutionWith t₀ m₀ φ m νHat)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration (Icc t₀ G.horizon) mΩ} {P : Measure Ω}
    {X : Icc t₀ G.horizon → Ω → Fin d} (hX : G.IsRepresentativeMotion m νHat mΩ ℱ P X) :
    G.representativePayoff t₀ m νHat P X =
      ∑ i : Fin d, MeanFieldGame.processLaw P X t₀ i * φ t₀ i := by
  have hm_cont := hsol.2.1.1
  have hm_simp := hsol.2.1.2.1
  have hlaw := hX.law_solvesLinearKolmogorovOn hG ht₀.1 ht₀.2 le_rfl hm_cont hm_simp hsol.1
  have hJ0 := hG.controlObjective_eq_zero_of_isMFGSolutionWith ht₀ hsol hlaw
  have hpay := hX.representativePayoff_eq_integral hG ht₀ hm_cont hm_simp hsol.1
  rw [MeanFieldGame.controlObjective_apply] at hJ0
  simp only [MeanFieldGame.terminalVec_apply] at hpay
  linarith

/-- **Probabilistic dynamic-programming equivalence** (``):
`(φ, m, νHat)` is a witnessed relaxed MFG equilibrium from `(t₀, m₀)` if and only if
`(m, νHat)` solves the forward Kolmogorov equation from `m(t₀) = m₀`, `(m, φ)` solves the
backward Bellman equation with `φ(T) = σ(m(T))`, and for every initial distribution `μ₀ ∈ Σ^d`,
every relaxed feedback strategy `η`, and every pair of representative-player motions `XStar` (under
`νHat`) and `X` (under `η`) with initial law `μ₀`, the expected payoff under `νHat` dominates that
under `η`. -/
theorem MeanFieldGame.IsRegular.isMFGSolutionWith_iff_representativeMotion_optimal.{v, u}
    {d : ℕ} [NeZero d] {U : Type u} [MetricSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} {φ m : ℝ → EuclideanSpace ℝ (Fin d)}
    {νHat : ℝ → Fin d → ProbabilityMeasure U} :
    G.IsMFGSolutionWith t₀ m₀ φ m νHat ↔
      IsRelaxedStrategyOn t₀ G.horizon νHat ∧
      G.SolvesKolmogorovOn t₀ G.horizon νHat m ∧
      m t₀ = m₀ ∧
      G.SolvesBellmanOn t₀ G.horizon m φ ∧
      φ G.horizon = G.terminalVec (m G.horizon) ∧
      ∀ μ₀ ∈ Convex.probSimplex (Fin d), ∀ η : ℝ → Fin d → ProbabilityMeasure U,
        IsRelaxedStrategyOn t₀ G.horizon η →
        ∀ (ΩStar : Type v) (mΩStar : MeasurableSpace ΩStar)
          (ℱStar : Filtration (Icc t₀ G.horizon) mΩStar) (PStar : Measure ΩStar)
          (XStar : Icc t₀ G.horizon → ΩStar → Fin d),
          G.IsRepresentativeMotion m νHat mΩStar ℱStar PStar XStar →
          (∀ i : Fin d, PStar.real {ω | XStar ⟨t₀, left_mem_Icc.mpr ht₀.2⟩ ω = i} = μ₀ i) →
          ∀ (Ω : Type v) (mΩ : MeasurableSpace Ω)
            (ℱ : Filtration (Icc t₀ G.horizon) mΩ) (P : Measure Ω)
            (X : Icc t₀ G.horizon → Ω → Fin d),
            G.IsRepresentativeMotion m η mΩ ℱ P X →
            (∀ i : Fin d, P.real {ω | X ⟨t₀, left_mem_Icc.mpr ht₀.2⟩ ω = i} = μ₀ i) →
            G.representativePayoff t₀ m η P X ≤
              G.representativePayoff t₀ m νHat PStar XStar := by
  constructor
  · intro hsol
    refine ⟨hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1, hsol.2.2.2.2.1, ?_⟩
    intro μ₀ _ η hη ΩStar mΩStar ℱStar PStar XStar hXStar hinitStar Ω mΩ ℱ P X hX hinit
    have hle := hG.representativePayoff_le_of_solvesBellmanOn ht₀ hsol.2.1.1 hsol.2.1.2.1
      hsol.2.2.2.1 hsol.2.2.2.2.1 hη hX
    have heq := hG.representativePayoff_eq_of_isMFGSolutionWith ht₀ hsol hXStar
    have hlaw_init (i : Fin d) :
        MeanFieldGame.processLaw P X t₀ i = MeanFieldGame.processLaw PStar XStar t₀ i := by
      simp only [MeanFieldGame.processLaw_apply_of_mem _ _ ⟨le_rfl, ht₀.2⟩]
      rw [hinit i, hinitStar i]
    calc G.representativePayoff t₀ m η P X
      _ ≤ ∑ i : Fin d, MeanFieldGame.processLaw P X t₀ i * φ t₀ i := hle
      _ = ∑ i : Fin d, MeanFieldGame.processLaw PStar XStar t₀ i * φ t₀ i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hlaw_init i]
      _ = G.representativePayoff t₀ m νHat PStar XStar := heq.symm
  · rintro ⟨hνHat, hm, hm0, hφ, hφT, hopt⟩
    have hne_u : Nonempty U := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 : ((νHat t₀ 0 : ProbabilityMeasure U) : Measure U) Set.univ = 1 := measure_univ
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
      exact zero_ne_one h1
    let μ₀ : EuclideanSpace ℝ (Fin d) := Convex.simplexBarycenter (Fin d)
    have hμ₀_simp : μ₀ ∈ Convex.probSimplex (Fin d) := Convex.simplexBarycenter_mem_probSimplex
    have hμ₀_nz : ∀ i : Fin d, μ₀ i ≠ 0 :=
      (mem_probSimplex_and_forall_ne_zero_iff.mpr Convex.simplexBarycenter_mem_probSimplexInt).2
    obtain ⟨ΩStar, mΩStar, ℱStar, PStar, XStar, hXStar, hinitStar⟩ :=
      hG.exists_isRepresentativeMotion_ulift.{v, u} ht₀.1 ht₀.2 le_rfl hm.1 hm.2.1 hνHat hμ₀_simp
    obtain ⟨uOpt, huOpt_meas, huOpt_max⟩ :=
      hG.exists_measurable_optimal_pure_strategy ht₀ hm.1 hm.2.1 hφ.1
    let ηOpt : ℝ → Fin d → ProbabilityMeasure U := diracRelaxedStrategy uOpt
    have hηOpt : IsRelaxedStrategyOn t₀ G.horizon ηOpt :=
      huOpt_meas.isRelaxedStrategyOn_diracRelaxedStrategy
    obtain ⟨ΩOpt, mΩOpt, ℱOpt, POpt, XOpt, hXOpt, hinitOpt⟩ :=
      hG.exists_isRepresentativeMotion_ulift.{v, u} ht₀.1 ht₀.2 le_rfl hm.1 hm.2.1 hηOpt hμ₀_simp
    have hlawOpt := hXOpt.law_solvesLinearKolmogorovOn hG ht₀.1 ht₀.2 le_rfl hm.1 hm.2.1 hηOpt
    have hJOpt : G.controlObjective t₀ φ m (MeanFieldGame.processLaw POpt XOpt) ηOpt = 0 := by
      rw [hG.controlObjective_eq_integral_hamiltonian_gap ht₀ hm.1 hm.2.1 hηOpt hlawOpt hφ hφT]
      have h0 :
          (∫ t in t₀..G.horizon, ∑ i : Fin d, MeanFieldGame.processLaw POpt XOpt t i *
            (G.hamiltonianCoord t (m t) (φ t) i -
              (∑ j : Fin d, G.relaxedRateMatrix t (m t) (ηOpt t) i j * φ t j +
                G.relaxedRunningPayoff t (m t) (ηOpt t) i))) =
          ∫ _ in t₀..G.horizon, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        have htI : t ∈ Icc t₀ G.horizon := uIcc_of_le ht₀.2 ▸ ht
        have hq (j : Fin d) :
            G.relaxedRateMatrix t (m t) (ηOpt t) i j = G.rateMatrix t (m t) (uOpt t i) i j := by
          change ∫ x, G.rateMatrix t (m t) x i j ∂Measure.dirac (uOpt t i) = _
          exact integral_dirac _ (uOpt t i)
        have hg : G.relaxedRunningPayoff t (m t) (ηOpt t) i =
            G.runningPayoff t i (m t) (uOpt t i) := by
          change ∫ x, G.runningPayoff t i (m t) x ∂Measure.dirac (uOpt t i) = _
          exact integral_dirac _ (uOpt t i)
        have hsum_eq :
            ∑ j : Fin d, G.relaxedRateMatrix t (m t) (ηOpt t) i j * φ t j +
              G.relaxedRunningPayoff t (m t) (ηOpt t) i =
            G.hamiltonianCoord t (m t) (φ t) i := by
          simp_rw [hq, hg]
          rw [← G.hamiltonianPre_def t (m t) (φ t) i (uOpt t i)]
          exact huOpt_max t htI i
        rw [hsum_eq, sub_self, mul_zero]
      rw [h0, intervalIntegral.integral_zero]
    have hpayOpt_eq :
        G.representativePayoff t₀ m ηOpt POpt XOpt = ∑ i : Fin d, μ₀ i * φ t₀ i := by
      have hpay := hXOpt.representativePayoff_eq_integral hG ht₀ hm.1 hm.2.1 hηOpt
      rw [MeanFieldGame.controlObjective_apply] at hJOpt
      simp only [MeanFieldGame.terminalVec_apply] at hpay
      have hinit_eq :
          ∑ i : Fin d, MeanFieldGame.processLaw POpt XOpt t₀ i * φ t₀ i =
            ∑ i : Fin d, μ₀ i * φ t₀ i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [MeanFieldGame.processLaw_apply_of_mem _ _ ⟨le_rfl, ht₀.2⟩, hinitOpt i]
      linarith
    have hopt_val := hopt μ₀ hμ₀_simp ηOpt hηOpt ΩStar mΩStar ℱStar PStar XStar hXStar hinitStar
      ΩOpt mΩOpt ℱOpt POpt XOpt hXOpt hinitOpt
    have hupper := hG.representativePayoff_le_of_solvesBellmanOn ht₀ hm.1 hm.2.1 hφ hφT hνHat hXStar
    have hinitStar_vec : MeanFieldGame.processLaw PStar XStar t₀ = μ₀ := by
      ext i
      rw [MeanFieldGame.processLaw_apply_of_mem _ _ ⟨le_rfl, ht₀.2⟩, hinitStar i]
    have hStar_eq :
        G.representativePayoff t₀ m νHat PStar XStar = ∑ i : Fin d, μ₀ i * φ t₀ i := by
      rw [hinitStar_vec] at hupper
      linarith
    have hlawStar := hXStar.law_solvesLinearKolmogorovOn hG ht₀.1 ht₀.2 le_rfl hm.1 hm.2.1 hνHat
    have hJStar : G.controlObjective t₀ φ m (MeanFieldGame.processLaw PStar XStar) νHat = 0 := by
      have hpay := hXStar.representativePayoff_eq_integral hG ht₀ hm.1 hm.2.1 hνHat
      rw [MeanFieldGame.controlObjective_apply, hinitStar_vec]
      simp only [MeanFieldGame.terminalVec_apply] at hpay
      linarith
    exact (hG.isMFGSolutionWith_iff_exists_zero_objective ht₀).mpr
      ⟨μ₀, hμ₀_simp, hμ₀_nz, MeanFieldGame.processLaw PStar XStar,
        ⟨hνHat, hm, hlawStar, hφ, hm0, hinitStar_vec, hφT⟩, hJStar⟩

end ProbabilisticEquivalence

end Papers.arxiv_2103_07493
