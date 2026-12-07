module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farid Shahandeh, "Quantum computational
   advantage implies contextuality", arXiv:2112.00024, https://arxiv.org/abs/2112.00024.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00024.WeakSimulation

import CslibFrontier.Probability.PMF.ToMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Continuous-Variable Discretization and TV Error Accumulation (`arXiv:2112.00024`)

This module formalizes total-variation error accumulation for discretizing general measurable
(possibly continuous-variable) locally factorized ontological models (`main.tex:414-418`):

- `tvDist`, `tvDist_map_le`, `tvDist_bind_le_left`, `tvDist_bind_le_right`,
  `abs_sub_bool_le_tvDist`, `tvDist_prod_le`, `tvDist_piPMF_le`: total variation distance on
  finite `PMF`s, data-processing inequalities, and product bounds.
- `quantizePMF`, `quantizePMF_bind_tvDist_le`, `tvDist_discretize_circuit`: quantizing probability
  measures and Markov kernels along any measurable finite partition `q : S → D`, bounding the
  accumulated output error by `ε₀ + steps.length * ε_step + ε_meas`.
- `factorizedMeasSpace`, `MeasurableFactorizedModel`, `measurableFactorizedModel_discretize_error`:
  general measurable locally factorized models on `FactorizedOnticState w Λ₁ Λ₂` and the
  `w * ε_init + gs.length * ε_gate + ε_meas` circuit discretization error bound.
-/

public section

namespace Papers.arxiv_2112_00024

open Cslib Cslib.Quantum MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-! ### Total Variation Distance and Discretization Error (`main.tex:414-418`) -/

/-- Total variation distance between two `PMF`s on a finite type `D`:
`tvDist p q = (1 / 2) ∑ d, |(p d).toReal - (q d).toReal|`. -/
noncomputable def tvDist {D : Type*} [Fintype D] (p q : PMF D) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : D, |(p d).toReal - (q d).toReal|

theorem tvDist_nonneg {D : Type*} [Fintype D] (p q : PMF D) : 0 ≤ tvDist p q := by
  unfold tvDist
  positivity

theorem tvDist_self {D : Type*} [Fintype D] (p : PMF D) : tvDist p p = 0 := by
  simp [tvDist]

theorem tvDist_symm {D : Type*} [Fintype D] (p q : PMF D) : tvDist p q = tvDist q p := by
  simp only [tvDist, abs_sub_comm]

theorem tvDist_triangle {D : Type*} [Fintype D] (p q r : PMF D) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  gcongr
  exact abs_sub_le _ _ _

private lemma pmf_sum_toReal {D : Type*} [Fintype D] (p : PMF D) :
    ∑ d : D, (p d).toReal = 1 := by
  have htsum : ∑ d : D, p d = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  have hne : ∀ d ∈ (Finset.univ : Finset D), p d ≠ ⊤ := fun d _ => PMF.apply_ne_top p d
  rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]

private lemma pmf_bind_toReal {D E : Type*} [Fintype D] (p : PMF D) (K : D → PMF E) (e : E) :
    ((p.bind K) e).toReal = ∑ d : D, (p d).toReal * (K d e).toReal := by
  rw [PMF.bind_apply, tsum_fintype]
  have hne : ∀ d ∈ (Finset.univ : Finset D), p d * K d e ≠ ⊤ := fun d _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top p d) (PMF.apply_ne_top (K d) e)
  rw [ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun d _ => ENNReal.toReal_mul

private lemma pmf_map_toReal {D E : Type*} [Fintype D] [DecidableEq E]
    (p : PMF D) (f : D → E) (e : E) :
    ((p.map f) e).toReal = ∑ d ∈ Finset.univ.filter (fun d => f d = e), (p d).toReal := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  have hsum : (∑ d : D, if e = f d then p d else 0) =
      ∑ d ∈ Finset.univ.filter (fun d => f d = e), p d := by
    rw [← Finset.sum_filter (s := (Finset.univ : Finset D)) (p := fun d => e = f d)]
    refine Finset.sum_congr (by ext d; simp [eq_comm]) fun _ _ => rfl
  have hne : ∀ d ∈ Finset.univ.filter (fun d => f d = e), p d ≠ ⊤ :=
    fun d _ => PMF.apply_ne_top p d
  have hcast := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum hne] at hcast
  convert hcast

/-- Data-processing inequality for `PMF.map`. -/
theorem tvDist_map_le {D E : Type*} [Fintype D] [Fintype E]
    (p q : PMF D) (f : D → E) :
    tvDist (p.map f) (q.map f) ≤ tvDist p q := by
  classical
  unfold tvDist
  gcongr
  calc ∑ e : E, |((p.map f) e).toReal - ((q.map f) e).toReal|
      = ∑ e : E, |∑ d ∈ Finset.univ.filter (fun d => f d = e),
          ((p d).toReal - (q d).toReal)| := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [pmf_map_toReal, pmf_map_toReal, Finset.sum_sub_distrib]
    _ ≤ ∑ e : E, ∑ d ∈ Finset.univ.filter (fun d => f d = e),
          |(p d).toReal - (q d).toReal| := by
        gcongr with e
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d : D, |(p d).toReal - (q d).toReal| := by
        rw [← Finset.sum_fiberwise (Finset.univ : Finset D) f
          fun d => |(p d).toReal - (q d).toReal|]

/-- Data-processing inequality for `PMF.bind` (left argument). -/
theorem tvDist_bind_le_left {D E : Type*} [Fintype D] [Fintype E]
    (p q : PMF D) (K : D → PMF E) :
    tvDist (p.bind K) (q.bind K) ≤ tvDist p q := by
  unfold tvDist
  gcongr
  calc ∑ e : E, |((p.bind K) e).toReal - ((q.bind K) e).toReal|
      = ∑ e : E, |∑ d : D, ((p d).toReal - (q d).toReal) * (K d e).toReal| := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [pmf_bind_toReal, pmf_bind_toReal, ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun d _ => by ring
    _ ≤ ∑ e : E, ∑ d : D, |((p d).toReal - (q d).toReal) * (K d e).toReal| := by
        gcongr with e
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d : D, |(p d).toReal - (q d).toReal| * ∑ e : E, (K d e).toReal := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = ∑ d : D, |(p d).toReal - (q d).toReal| := by
        refine Finset.sum_congr rfl fun d _ => by rw [pmf_sum_toReal (K d), mul_one]

/-- Total variation bound for `PMF.bind` under pointwise kernel error (right argument). -/
theorem tvDist_bind_le_right {D E : Type*} [Finite D] [Fintype E]
    (p : PMF D) (K₁ K₂ : D → PMF E) {ε : ℝ} (hK : ∀ d, tvDist (K₁ d) (K₂ d) ≤ ε) :
    tvDist (p.bind K₁) (p.bind K₂) ≤ ε := by
  let _ : Fintype D := Fintype.ofFinite D
  have hbound : ∑ e : E, |((p.bind K₁) e).toReal - ((p.bind K₂) e).toReal| ≤ 2 * ε := by
    calc ∑ e : E, |((p.bind K₁) e).toReal - ((p.bind K₂) e).toReal|
        = ∑ e : E, |∑ d : D, (p d).toReal * ((K₁ d e).toReal - (K₂ d e).toReal)| := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [pmf_bind_toReal, pmf_bind_toReal, ← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun d _ => by ring
      _ ≤ ∑ e : E, ∑ d : D, (p d).toReal * |(K₁ d e).toReal - (K₂ d e).toReal| := by
          gcongr with e
          calc |∑ d : D, (p d).toReal * ((K₁ d e).toReal - (K₂ d e).toReal)|
              ≤ ∑ d : D, |(p d).toReal * ((K₁ d e).toReal - (K₂ d e).toReal)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ d : D, (p d).toReal * |(K₁ d e).toReal - (K₂ d e).toReal| := by
                refine Finset.sum_congr rfl fun d _ => ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ = ∑ d : D, (p d).toReal * ∑ e : E, |(K₁ d e).toReal - (K₂ d e).toReal| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
      _ ≤ ∑ d : D, (p d).toReal * (2 * ε) := by
          refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hd := hK d
          unfold tvDist at hd
          linarith
      _ = (∑ d : D, (p d).toReal) * (2 * ε) := by rw [← Finset.sum_mul]
      _ = 2 * ε := by rw [pmf_sum_toReal p, one_mul]
  unfold tvDist
  linarith

/-- Total variation distance on `Bool` bounds the difference in `true` probabilities. -/
theorem abs_sub_bool_le_tvDist (p q : PMF Bool) :
    |(p true).toReal - (q true).toReal| ≤ tvDist p q := by
  have hp : (p true).toReal + (p false).toReal = 1 := by
    simpa [Fintype.sum_bool] using pmf_sum_toReal p
  have hq : (q true).toReal + (q false).toReal = 1 := by
    simpa [Fintype.sum_bool] using pmf_sum_toReal q
  have hfalse : (p false).toReal - (q false).toReal = -((p true).toReal - (q true).toReal) := by
    linarith
  unfold tvDist
  rw [Fintype.sum_bool, hfalse, abs_neg]
  linarith

/-- Independent product of two `PMF`s satisfies `tvDist ≤ tvDist₁ + tvDist₂`. -/
theorem tvDist_prod_le {A B : Type*} [Fintype A] [Fintype B]
    (p₁ q₁ : PMF A) (p₂ q₂ : PMF B) :
    tvDist (p₁.bind fun a => p₂.map fun b => (a, b))
      (q₁.bind fun a => q₂.map fun b => (a, b)) ≤ tvDist p₁ q₁ + tvDist p₂ q₂ := by
  classical
  refine (tvDist_triangle _ (q₁.bind fun a => p₂.map fun b => (a, b)) _).trans ?_
  refine add_le_add (tvDist_bind_le_left p₁ q₁ _) ?_
  exact tvDist_bind_le_right q₁ _ _ fun _ => tvDist_map_le p₂ q₂ _

private lemma piPMF_succ {w : ℕ} {D : Type*} [Fintype D]
    (p : Fin (w + 1) → PMF D) :
    piPMF p =
      (p 0).bind (fun a => (piPMF fun i : Fin w => p i.succ).map fun f => Fin.cons a f) := by
  classical
  ext f
  rw [piPMF_apply, Fin.prod_univ_succ, PMF.bind_apply]
  have hterm : ∀ a : D,
      ((piPMF fun i : Fin w => p i.succ).map (fun g => Fin.cons a g)) f =
        if a = f 0 then ∏ i : Fin w, p i.succ (f i.succ) else 0 := fun a => by
    rw [PMF.map_apply]
    by_cases ha : a = f 0
    · subst ha
      have huniq : ∀ g : Fin w → D, f = Fin.cons (f 0) g ↔ g = fun i => f i.succ := fun g => by
        constructor
        · intro hg
          funext i
          have := congrFun hg i.succ
          simpa using this.symm
        · intro hg
          subst hg
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
      simp only [huniq, tsum_ite_eq, piPMF_apply, ↓reduceIte]
    · have hnone : ∀ g : Fin w → D, ¬ (f = Fin.cons a g) := fun g hg => by
        have := congrFun hg 0
        exact ha (by simpa using this.symm)
      simp [hnone, ha]
  simp_rw [hterm]
  rw [tsum_fintype, Finset.sum_eq_single (f 0)]
  · simp
  · intro a _ hne
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Total variation distance between independent product `PMF`s over `Fin w` is at most the sum
of marginal total variation distances. -/
theorem tvDist_piPMF_le {D : Type*} [Fintype D] :
    ∀ {w : ℕ} (p q : Fin w → PMF D),
      tvDist (piPMF p) (piPMF q) ≤ ∑ i : Fin w, tvDist (p i) (q i)
  | 0, p, q => by
    have heq : piPMF p = piPMF q := by
      ext f
      simp [piPMF_apply]
    simp [heq, tvDist_self]
  | w + 1, p, q => by
    have hmap : ∀ r : Fin (w + 1) → PMF D,
        piPMF r = ((r 0).bind fun a => (piPMF fun i : Fin w => r i.succ).map fun b => (a, b)).map
          (fun q => Fin.cons q.1 q.2) := fun r => by
      rw [piPMF_succ r, PMF.map_bind]
      congr 1
      funext a
      rw [PMF.map_comp]
      rfl
    rw [hmap p, hmap q, Fin.sum_univ_succ]
    refine (tvDist_map_le _ _ _).trans ?_
    refine (tvDist_prod_le (p 0) (q 0)
      (piPMF fun i : Fin w => p i.succ) (piPMF fun i : Fin w => q i.succ)).trans ?_
    exact add_le_add le_rfl
      (tvDist_piPMF_le (fun i : Fin w => p i.succ) (fun i : Fin w => q i.succ))

/-- Discretize (quantize) any probability measure `μ` on an arbitrary measurable space `Λ` along a
measurable map `q : Λ → D` into a finite discretized space `D`. -/
@[expose] noncomputable def quantizePMF {Λ D : Type*} [MeasurableSpace Λ] [Fintype D]
    (μ : Measure Λ) [IsProbabilityMeasure μ] (q : Λ → D)
    (hq : ∀ d : D, MeasurableSet (q ⁻¹' {d})) : PMF D :=
  ⟨fun d => μ (q ⁻¹' {d}), by
    have hdisj : ((Finset.univ : Finset D) : Set D).PairwiseDisjoint (fun d => q ⁻¹' {d}) := by
      intro d₁ _ d₂ _ hne
      exact Set.disjoint_left.mpr fun x hx1 hx2 => hne (hx1.symm.trans hx2)
    have hsum : ∑ d : D, μ (q ⁻¹' {d}) = μ (⋃ d : D, q ⁻¹' {d}) := by
      simpa only [Finset.mem_univ, Set.iUnion_true] using
        (measure_biUnion_finset hdisj (fun d _ => hq d)).symm
    have huniv : (⋃ d : D, q ⁻¹' {d}) = Set.univ := by
      ext x; simp
    have h1 : ∑ d : D, μ (q ⁻¹' {d}) = 1 := by rw [hsum, huniv, measure_univ]
    rw [← h1]
    exact hasSum_fintype _⟩

@[simp] theorem quantizePMF_apply {Λ D : Type*} [MeasurableSpace Λ] [Fintype D]
    (μ : Measure Λ) [IsProbabilityMeasure μ] (q : Λ → D)
    (hq : ∀ d : D, MeasurableSet (q ⁻¹' {d})) (d : D) :
    quantizePMF μ q hq d = μ (q ⁻¹' {d}) :=
  rfl

/-- Quantizing a `Measure.map` composes the quantizer. -/
theorem quantizePMF_map {Λ₁ Λ₂ D : Type*} [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] [Fintype D]
    (μ : Measure Λ₁) [IsProbabilityMeasure μ] (f : Λ₁ → Λ₂) (hf : Measurable f)
    (q : Λ₂ → D) (hq : ∀ d : D, MeasurableSet (q ⁻¹' {d})) :
    quantizePMF (μ.map f) q hq =
      quantizePMF μ (fun x => q (f x)) (fun d => hf (hq d)) := by
  ext d
  simp only [quantizePMF_apply]
  rw [Measure.map_apply hf (hq d)]
  rfl

/-- Single-step perturbation bound for discretizing a Markov kernel `T` on an arbitrary measurable
space `S` via a finite stochastic kernel `Kd` (`main.tex:418`). -/
theorem quantizePMF_bind_tvDist_le {S D : Type*} [MeasurableSpace S] [Fintype D]
    (μ : Measure S) [IsProbabilityMeasure μ] (T : Kernel S S) [IsMarkovKernel T]
    (q : S → D) (hq : ∀ d : D, MeasurableSet (q ⁻¹' {d})) (Kd : D → PMF D)
    {ε : ℝ} (hε : ∀ s : S, tvDist (quantizePMF (T s) q hq) (Kd (q s)) ≤ ε) :
    tvDist (quantizePMF (μ.bind T) q hq) ((quantizePMF μ q hq).bind Kd) ≤ ε := by
  have hq_meas : @Measurable S D _ ⊤ q := fun s _ => by
    classical
    have hunion : q ⁻¹' s = ⋃ d ∈ s, q ⁻¹' {d} := by
      ext x; simp
    rw [hunion]
    exact MeasurableSet.biUnion (Set.to_countable s) fun d _ => hq d
  have h_lhs : ∀ d' : D,
      (quantizePMF (μ.bind T) q hq d').toReal = ∫ s, (T s (q ⁻¹' {d'})).toReal ∂μ := fun d' => by
    rw [quantizePMF_apply, Measure.bind_apply (hq d') T.measurable.aemeasurable]
    have hmeas : Measurable (fun s => T s (q ⁻¹' {d'})) := T.measurable_coe (hq d')
    have hlt : ∀ᵐ s ∂μ, T s (q ⁻¹' {d'}) < ⊤ :=
      ae_of_all μ fun s => lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (by simp)
    exact (integral_toReal hmeas.aemeasurable hlt).symm
  have h_rhs : ∀ d' : D,
      ((quantizePMF μ q hq).bind Kd d').toReal = ∫ s, (Kd (q s) d').toReal ∂μ := fun d' => by
    classical
    rw [pmf_bind_toReal]
    have hint : ∀ d : D,
        (μ (q ⁻¹' {d})).toReal * (Kd d d').toReal =
          ∫ s, (q ⁻¹' {d}).indicator (fun _ => (Kd d d').toReal) s ∂μ := fun d => by
      rw [integral_indicator_const _ (hq d), smul_eq_mul, Measure.real_def, mul_comm]
    simp_rw [quantizePMF_apply, hint]
    have hint_all : ∀ d ∈ (Finset.univ : Finset D),
        Integrable (fun s => (q ⁻¹' {d}).indicator (fun _ => (Kd d d').toReal) s) μ := fun d _ =>
      (integrable_const _).indicator (hq d)
    rw [← integral_finsetSum Finset.univ hint_all]
    refine integral_congr_ae (ae_of_all μ fun s => ?_)
    have hsingle : ∀ d : D,
        (q ⁻¹' {d}).indicator (fun _ => (Kd d d').toReal) s =
          if q s = d then (Kd (q s) d').toReal else 0 := fun d => by
      by_cases hd : q s = d
      · subst hd; simp [Set.indicator]
      · simp [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hd]
    simp_rw [hsingle]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hint1 : ∀ d' : D, Integrable (fun s => (T s (q ⁻¹' {d'})).toReal) μ := fun d' => by
    have hm1 : Measurable (fun s => (T s (q ⁻¹' {d'})).toReal) :=
      (T.measurable_coe (hq d')).ennreal_toReal
    exact Integrable.of_bound hm1.aestronglyMeasurable 1 (ae_of_all μ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ prob_le_one))
  have hint2 : ∀ d' : D, Integrable (fun s => (Kd (q s) d').toReal) μ := fun d' => by
    have hm2 : Measurable (fun s => (Kd (q s) d').toReal) := by
      let _ : MeasurableSpace D := ⊤
      exact (measurable_of_finite (fun d : D => (Kd d d').toReal)).comp hq_meas
    exact Integrable.of_bound hm2.aestronglyMeasurable 1 (ae_of_all μ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (ENNReal.ofReal_one ▸ PMF.coe_le_one _ _))
  have hsum_int :
      ∫ s, ∑ d' : D, |(T s (q ⁻¹' {d'})).toReal - (Kd (q s) d').toReal| ∂μ =
        ∑ d' : D, ∫ s, |(T s (q ⁻¹' {d'})).toReal - (Kd (q s) d').toReal| ∂μ :=
    integral_finsetSum Finset.univ fun d' _ => (hint1 d' |>.sub (hint2 d')).abs
  have hsum_le : ∑ d' : D,
      |(quantizePMF (μ.bind T) q hq d').toReal - ((quantizePMF μ q hq).bind Kd d').toReal| ≤
      2 * ε := by
    calc ∑ d' : D,
          |(quantizePMF (μ.bind T) q hq d').toReal - ((quantizePMF μ q hq).bind Kd d').toReal|
        = ∑ d' : D, |∫ s, ((T s (q ⁻¹' {d'})).toReal - (Kd (q s) d').toReal) ∂μ| := by
          refine Finset.sum_congr rfl fun d' _ => ?_
          rw [h_lhs, h_rhs, ← integral_sub (hint1 d') (hint2 d')]
      _ ≤ ∑ d' : D, ∫ s, |(T s (q ⁻¹' {d'})).toReal - (Kd (q s) d').toReal| ∂μ := by
          gcongr with d'
          exact abs_integral_le_integral_abs
      _ = ∫ s, ∑ d' : D, |(T s (q ⁻¹' {d'})).toReal - (Kd (q s) d').toReal| ∂μ :=
          hsum_int.symm
      _ ≤ ∫ _s : S, 2 * ε ∂μ := by
          refine integral_mono ?_ (integrable_const (2 * ε)) fun s => ?_
          · exact integrable_finsetSum Finset.univ fun d' _ => (hint1 d' |>.sub (hint2 d')).abs
          · have hs := hε s
            unfold tvDist at hs
            simp only [quantizePMF_apply] at hs
            linarith
      _ = 2 * ε := by
          rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
            one_mul]
  unfold tvDist
  linarith

/-- Fold a list of Markov kernels on an arbitrary measurable space `S`. -/
noncomputable def foldMeasureKernels {S : Type*} [MeasurableSpace S]
    (μ : Measure S) : List { κ : Kernel S S // IsMarkovKernel κ } → Measure S
  | [] => μ
  | κ :: rest => foldMeasureKernels (μ.bind κ.1) rest

/-- Fold a list of stochastic maps on a discrete space `D`. -/
@[expose] noncomputable def foldPMFKernels {D : Type*}
    (p : PMF D) : List (D → PMF D) → PMF D
  | [] => p
  | K :: rest => foldPMFKernels (p.bind K) rest

@[simp] theorem foldPMFKernels_nil {D : Type*} (p : PMF D) :
    foldPMFKernels p [] = p := rfl

@[simp] theorem foldPMFKernels_cons {D : Type*} (p : PMF D) (K : D → PMF D)
    (rest : List (D → PMF D)) :
    foldPMFKernels p (K :: rest) = foldPMFKernels (p.bind K) rest := rfl

/-- **General Continuous-to-Discrete Circuit Error-Accumulation Theorem (`main.tex:414-418`)**:
for any measurable space `S` (including continuous-variable ontic spaces) and any finite
discretization `q : S → D`, bounding the initial discretization TV error by `ε₀`, each
stochastic gate step's TV error by `ε_step`, and the readout error by `ε_meas` bounds the
difference in acceptance probabilities by `ε₀ + steps.length * ε_step + ε_meas`. -/
theorem tvDist_discretize_circuit {S D : Type*} [MeasurableSpace S] [Fintype D]
    (q : S → D) (hq : ∀ d : D, MeasurableSet (q ⁻¹' {d}))
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (μd₀ : PMF D)
    (steps : List { κ : Kernel S S // IsMarkovKernel κ })
    (stepsd : List (D → PMF D))
    (hlen : steps.length = stepsd.length)
    (ξ : Kernel S Bool) [hξ : IsMarkovKernel ξ]
    (ξd : D → PMF Bool)
    {ε₀ ε_step ε_meas : ℝ}
    (_hε_step : 0 ≤ ε_step)
    (hinit : tvDist (quantizePMF μ₀ q hq) μd₀ ≤ ε₀)
    (hsteps : ∀ (i : Fin steps.length) (s : S),
      let _ : IsProbabilityMeasure (steps[i].1 s) := steps[i].2.isProbabilityMeasure s
      tvDist (quantizePMF (steps[i].1 s) q hq) ((stepsd[i]'(hlen ▸ i.2)) (q s)) ≤ ε_step)
    (hmeas : ∀ s : S, |(ξ s {true}).toReal - (ξd (q s) true).toReal| ≤ ε_meas) :
    |((Measure.bind (foldMeasureKernels μ₀ steps) ξ) {true}).toReal -
        ((foldPMFKernels μd₀ stepsd).bind ξd true).toReal| ≤
      ε₀ + (steps.length : ℝ) * ε_step + ε_meas := by
  have hfold_tv : ∀ (L : List { κ : Kernel S S // IsMarkovKernel κ }) (Ld : List (D → PMF D))
      (hL : L.length = Ld.length) (ν : Measure S) [IsProbabilityMeasure ν] (νd : PMF D)
      (hstepsL : ∀ (i : Fin L.length) (s : S),
        let _ : IsProbabilityMeasure (L[i].1 s) := L[i].2.isProbabilityMeasure s
        tvDist (quantizePMF (L[i].1 s) q hq) ((Ld[i]'(hL ▸ i.2)) (q s)) ≤ ε_step)
      (δ : ℝ) (hν : tvDist (quantizePMF ν q hq) νd ≤ δ),
      ∃ (_ : IsProbabilityMeasure (foldMeasureKernels ν L)),
        tvDist (quantizePMF (foldMeasureKernels ν L) q hq) (foldPMFKernels νd Ld) ≤
          δ + (L.length : ℝ) * ε_step := by
    intro L
    induction L with
    | nil =>
      intro Ld hL ν hprob νd _ δ hν
      cases Ld with
      | nil =>
        refine ⟨hprob, ?_⟩
        simpa [foldMeasureKernels, foldPMFKernels] using hν
      | cons _ _ => simp at hL
    | cons κ rest ih =>
      intro Ld hL ν hprob νd hstepsL δ hν
      cases Ld with
      | nil => simp at hL
      | cons Kd restd =>
        simp only [List.length_cons, Nat.succ.injEq] at hL
        let _ : IsMarkovKernel κ.1 := κ.2
        have hprob' : IsProbabilityMeasure (ν.bind κ.1) := inferInstance
        have hstep0 : ∀ s : S, tvDist (quantizePMF (κ.1 s) q hq) (Kd (q s)) ≤ ε_step :=
          fun s => hstepsL ⟨0, Nat.zero_lt_succ _⟩ s
        have htri : tvDist (quantizePMF (ν.bind κ.1) q hq) (νd.bind Kd) ≤ δ + ε_step := by
          refine (tvDist_triangle _ ((quantizePMF ν q hq).bind Kd) _).trans ?_
          rw [add_comm δ ε_step]
          exact add_le_add (quantizePMF_bind_tvDist_le ν κ.1 q hq Kd hstep0)
            ((tvDist_bind_le_left _ _ Kd).trans hν)
        have hsteps_rest : ∀ (i : Fin rest.length) (s : S),
            let _ : IsProbabilityMeasure (rest[i].1 s) := rest[i].2.isProbabilityMeasure s
            tvDist (quantizePMF (rest[i].1 s) q hq) ((restd[i]'(hL ▸ i.2)) (q s)) ≤ ε_step :=
          fun i s => hstepsL ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ s
        obtain ⟨hprob_final, htv⟩ := ih restd hL (ν.bind κ.1) (νd.bind Kd) hsteps_rest
          (δ + ε_step) htri
        refine ⟨hprob_final, ?_⟩
        simp only [foldMeasureKernels, foldPMFKernels, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
  obtain ⟨hprob_D, htv_D⟩ := hfold_tv steps stepsd hlen μ₀ μd₀ hsteps ε₀ hinit
  let νD := foldMeasureKernels μ₀ steps
  let νdD := foldPMFKernels μd₀ stepsd
  have hsing : MeasurableSet ({true} : Set Bool) := MeasurableSet.of_discrete
  have hq_meas_bool : tvDist
      (quantizePMF (Measure.bind νD ξ) id (fun _ => MeasurableSet.of_discrete))
      ((quantizePMF νD q hq).bind ξd) ≤ ε_meas := by
    have h_lhs :
        (quantizePMF (Measure.bind νD ξ) id (fun _ => MeasurableSet.of_discrete) true).toReal =
          ∫ s, (ξ s {true}).toReal ∂νD := by
      rw [quantizePMF_apply, Set.preimage_id_eq, id_eq,
        Measure.bind_apply hsing ξ.measurable.aemeasurable]
      have hm : Measurable (fun s => ξ s {true}) := ξ.measurable_coe hsing
      have hlt : ∀ᵐ s ∂νD, ξ s {true} < ⊤ :=
        ae_of_all νD fun s => lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (by simp)
      exact (integral_toReal hm.aemeasurable hlt).symm
    have h_rhs : ((quantizePMF νD q hq).bind ξd true).toReal =
        ∫ s, (ξd (q s) true).toReal ∂νD := by
      classical
      rw [pmf_bind_toReal]
      have hint : ∀ d : D,
          (νD (q ⁻¹' {d})).toReal * (ξd d true).toReal =
            ∫ s, (q ⁻¹' {d}).indicator (fun _ => (ξd d true).toReal) s ∂νD := fun d => by
        rw [integral_indicator_const _ (hq d), smul_eq_mul, Measure.real_def, mul_comm]
      simp_rw [quantizePMF_apply, hint]
      rw [← integral_finsetSum Finset.univ fun d _ => (integrable_const _).indicator (hq d)]
      refine integral_congr_ae (ae_of_all νD fun s => ?_)
      have hsingle : ∀ d : D,
          (q ⁻¹' {d}).indicator (fun _ => (ξd d true).toReal) s =
            if q s = d then (ξd (q s) true).toReal else 0 := fun d => by
        by_cases hd : q s = d
        · subst hd; simp [Set.indicator]
        · simp [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hd]
      simp_rw [hsingle]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
    have hq_meas : @Measurable S D _ ⊤ q := fun s _ => by
      classical
      have hunion : q ⁻¹' s = ⋃ d ∈ s, q ⁻¹' {d} := by ext x; simp
      rw [hunion]
      exact MeasurableSet.biUnion (Set.to_countable s) fun d _ => hq d
    have hint1 : Integrable (fun s => (ξ s {true}).toReal) νD :=
      Integrable.of_bound (ξ.measurable_coe hsing).ennreal_toReal.aestronglyMeasurable 1
        (ae_of_all νD fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ prob_le_one))
    have hint2 : Integrable (fun s => (ξd (q s) true).toReal) νD := by
      let _ : MeasurableSpace D := ⊤
      have hm2 : Measurable (fun s => (ξd (q s) true).toReal) :=
        (measurable_of_finite (fun d : D => (ξd d true).toReal)).comp hq_meas
      exact Integrable.of_bound hm2.aestronglyMeasurable 1
        (ae_of_all νD fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one
            (ENNReal.ofReal_one ▸ PMF.coe_le_one _ _))
    have hdiff_true :
        |((Measure.bind νD ξ) {true}).toReal -
            ((quantizePMF νD q hq).bind ξd true).toReal| ≤ ε_meas := by
      have h1 : ((Measure.bind νD ξ) {true}).toReal = ∫ s, (ξ s {true}).toReal ∂νD := by
        simpa using h_lhs
      rw [h1, h_rhs, ← integral_sub hint1 hint2]
      calc |∫ s, ((ξ s {true}).toReal - (ξd (q s) true).toReal) ∂νD|
          ≤ ∫ s, |(ξ s {true}).toReal - (ξd (q s) true).toReal| ∂νD :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _s : S, ε_meas ∂νD :=
            integral_mono (hint1.sub hint2).abs (integrable_const ε_meas) hmeas
        _ = ε_meas := by
            rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
              one_mul]
    have hsum_q :
        ((Measure.bind νD ξ) {true}).toReal +
          ((Measure.bind νD ξ) {false}).toReal = 1 := by
      have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
      have hunion : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
      have h1 : Measure.bind νD ξ {true} ≠ ⊤ := measure_ne_top _ _
      have h2 : Measure.bind νD ξ {false} ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.toReal_add h1 h2, ← measure_union hdisj MeasurableSet.of_discrete,
        hunion, measure_univ, ENNReal.toReal_one]
    have hsum_p : ((quantizePMF νD q hq).bind ξd true).toReal +
        ((quantizePMF νD q hq).bind ξd false).toReal = 1 := by
      simpa [Fintype.sum_bool] using pmf_sum_toReal ((quantizePMF νD q hq).bind ξd)
    have hfalse_eq :
        ((Measure.bind νD ξ) {false}).toReal -
            ((quantizePMF νD q hq).bind ξd false).toReal =
          -(((Measure.bind νD ξ) {true}).toReal -
            ((quantizePMF νD q hq).bind ξd true).toReal) := by linarith
    unfold tvDist
    rw [Fintype.sum_bool]
    simp only [quantizePMF_apply, Set.preimage_id_eq, id_eq]
    rw [hfalse_eq, abs_neg]
    linarith
  have hfinal_tv : tvDist
      (quantizePMF (Measure.bind νD ξ) id (fun _ => MeasurableSet.of_discrete))
      (νdD.bind ξd) ≤ ε₀ + (steps.length : ℝ) * ε_step + ε_meas := by
    refine (tvDist_triangle _ ((quantizePMF νD q hq).bind ξd) _).trans ?_
    have h1 := tvDist_bind_le_left (quantizePMF νD q hq) νdD ξd
    linarith
  have hbool := abs_sub_bool_le_tvDist
    (quantizePMF (Measure.bind νD ξ) id (fun _ => MeasurableSet.of_discrete))
    (νdD.bind ξd)
  simp only [quantizePMF_apply, Set.preimage_id_eq, id_eq] at hbool
  exact hbool.trans hfinal_tv

/-! ### Continuous-Variable / Arbitrary-Space Locally Factorized Ontological Models -/

/-- Measurable space structure on `FactorizedOnticState w Λ₁ Λ₂` induced by its coordinate product
`(Fin w → Λ₁) × ({p : Fin w × Fin w // p.1 < p.2} → Λ₂)`. -/
@[instance_reducible]
def factorizedMeasSpace (w : ℕ) (Λ₁ Λ₂ : Type*) [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] :
    MeasurableSpace (FactorizedOnticState w Λ₁ Λ₂) :=
  MeasurableSpace.comap (fun s : FactorizedOnticState w Λ₁ Λ₂ => (s.localState, s.pairState))
    inferInstance

private lemma measurable_factorized_toProd {w : ℕ} {Λ₁ Λ₂ : Type*}
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] :
    @Measurable (FactorizedOnticState w Λ₁ Λ₂)
      ((Fin w → Λ₁) × ({p : Fin w × Fin w // p.1 < p.2} → Λ₂))
      (factorizedMeasSpace w Λ₁ Λ₂) inferInstance
      (fun s => (s.localState, s.pairState)) :=
  fun _ hs => ⟨_, hs, rfl⟩

private lemma measurable_factorized_mk {w : ℕ} {Λ₁ Λ₂ α : Type*}
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] [MeasurableSpace α]
    {f : α → Fin w → Λ₁} {g : α → {p : Fin w × Fin w // p.1 < p.2} → Λ₂}
    (hf : Measurable f) (hg : Measurable g) :
    @Measurable α (FactorizedOnticState w Λ₁ Λ₂) _ (factorizedMeasSpace w Λ₁ Λ₂)
      (fun a => ⟨f a, g a⟩) := by
  intro s hs
  rcases hs with ⟨t, ht, rfl⟩
  exact (hf.prodMk hg) ht

private lemma measurable_factorized_localState {w : ℕ} {Λ₁ Λ₂ : Type*}
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] (i : Fin w) :
    @Measurable (FactorizedOnticState w Λ₁ Λ₂) Λ₁ (factorizedMeasSpace w Λ₁ Λ₂) _
      (fun s => s.localState i) :=
  (measurable_pi_apply i).comp (measurable_fst.comp measurable_factorized_toProd)

private lemma measurable_factorized_pairState {w : ℕ} {Λ₁ Λ₂ : Type*}
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] (p : {p : Fin w × Fin w // p.1 < p.2}) :
    @Measurable (FactorizedOnticState w Λ₁ Λ₂) Λ₂ (factorizedMeasSpace w Λ₁ Λ₂) _
      (fun s => s.pairState p) :=
  (measurable_pi_apply p).comp (measurable_snd.comp measurable_factorized_toProd)

private lemma measurable_factorized_updateLocal {w : ℕ} {Λ₁ Λ₂ : Type*}
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] {α : Type*} [MeasurableSpace α]
    {base : α → FactorizedOnticState w Λ₁ Λ₂}
    (hbase : @Measurable α _ _ (factorizedMeasSpace w Λ₁ Λ₂) base)
    (i : Fin w) {val : α → Λ₁} (hval : Measurable val) :
    @Measurable α (Fin w → Λ₁) _ inferInstance
      (fun a => Function.update (base a).localState i (val a)) := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j = i
  · subst hj; simpa using hval
  · simp only [Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp (measurable_fst.comp
      (measurable_factorized_toProd.comp hbase))

private lemma measurable_factorized_updatePair {w : ℕ} {Λ₁ Λ₂ : Type*}
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] {α : Type*} [MeasurableSpace α]
    {base : α → FactorizedOnticState w Λ₁ Λ₂}
    (hbase : @Measurable α _ _ (factorizedMeasSpace w Λ₁ Λ₂) base)
    (p : {p : Fin w × Fin w // p.1 < p.2}) {val : α → Λ₂} (hval : Measurable val) :
    @Measurable α ({p : Fin w × Fin w // p.1 < p.2} → Λ₂) _ inferInstance
      (fun a => Function.update (base a).pairState p (val a)) := by
  refine Measurable.of_eval fun q => ?_
  by_cases hq : q = p
  · subst hq; simpa using hval
  · simp only [Function.update_of_ne hq]
    exact (measurable_pi_apply q).comp (measurable_snd.comp
      (measurable_factorized_toProd.comp hbase))

/-- A **general measurable (possibly continuous-variable) locally factorized ontological model** on
`FactorizedOnticState w Λ₁ Λ₂` with arbitrary measurable spaces `(Λ₁, Λ₂)` (`main.tex:414-418`). -/
structure MeasurableFactorizedModel (w : ℕ) (Λ₁ Λ₂ : Type)
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] where
  /-- Zero/unpopulated pairwise nonlocal value (`main.tex:388`). -/
  pairZero : Λ₂
  /-- Initial single-qubit ontic probability measure `μ₀^{(i)}(· | bit)`. -/
  initMeas : Bool → Measure Λ₁
  [isProb_init : ∀ b, IsProbabilityMeasure (initMeas b)]
  /-- Markov kernel for Hadamard. -/
  updateH : Kernel Λ₁ Λ₁
  [isMarkov_H : IsMarkovKernel updateH]
  /-- Markov kernel for NOT. -/
  updateNot : Kernel Λ₁ Λ₁
  [isMarkov_Not : IsMarkovKernel updateNot]
  /-- Markov kernel for CNOT. -/
  updateCnot : Kernel (Λ₁ × Λ₁ × Λ₂) (Λ₁ × Λ₁ × Λ₂)
  [isMarkov_Cnot : IsMarkovKernel updateCnot]
  /-- Markov kernel for Toffoli. -/
  updateToffoli :
    Kernel ((Λ₁ × Λ₁ × Λ₁) × (Λ₂ × Λ₂ × Λ₂)) ((Λ₁ × Λ₁ × Λ₁) × (Λ₂ × Λ₂ × Λ₂))
  [isMarkov_Toffoli : IsMarkovKernel updateToffoli]
  /-- Readout Markov kernel on qubit `0`'s local ontic state. -/
  readout : Kernel Λ₁ Bool
  [isMarkov_readout : IsMarkovKernel readout]

scoped instance instIsProbInit {w : ℕ} {Λ₁ Λ₂ : Type} [MeasurableSpace Λ₁] [MeasurableSpace Λ₂]
    (M : MeasurableFactorizedModel w Λ₁ Λ₂) (b : Bool) :
    IsProbabilityMeasure (M.initMeas b) := M.isProb_init b
scoped instance instIsMarkovUpdateH {w : ℕ} {Λ₁ Λ₂ : Type} [MeasurableSpace Λ₁] [MeasurableSpace Λ₂]
    (M : MeasurableFactorizedModel w Λ₁ Λ₂) :
    IsMarkovKernel M.updateH := M.isMarkov_H
scoped instance instIsMarkovUpdateNot {w : ℕ} {Λ₁ Λ₂ : Type}
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] (M : MeasurableFactorizedModel w Λ₁ Λ₂) :
    IsMarkovKernel M.updateNot := M.isMarkov_Not
scoped instance instIsMarkovUpdateCnot {w : ℕ} {Λ₁ Λ₂ : Type}
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] (M : MeasurableFactorizedModel w Λ₁ Λ₂) :
    IsMarkovKernel M.updateCnot := M.isMarkov_Cnot
scoped instance instIsMarkovUpdateToffoli {w : ℕ} {Λ₁ Λ₂ : Type}
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] (M : MeasurableFactorizedModel w Λ₁ Λ₂) :
    IsMarkovKernel M.updateToffoli := M.isMarkov_Toffoli
scoped instance instIsMarkovReadout {w : ℕ} {Λ₁ Λ₂ : Type}
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] (M : MeasurableFactorizedModel w Λ₁ Λ₂) :
    IsMarkovKernel M.readout := M.isMarkov_readout

namespace MeasurableFactorizedModel

section Instances

/-- Section-local `MeasurableSpace` instance on `FactorizedOnticState`. -/
local instance instFactorizedMeasSpace (w : ℕ) (Λ₁ Λ₂ : Type*)
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] :
    MeasurableSpace (FactorizedOnticState w Λ₁ Λ₂) :=
  factorizedMeasSpace w Λ₁ Λ₂

variable {w : ℕ} {Λ₁ Λ₂ : Type} [MeasurableSpace Λ₁] [MeasurableSpace Λ₂]

/-- Initial product probability measure on `FactorizedOnticState w Λ₁ Λ₂` (`main.tex:386-388`). -/
noncomputable def initMeasure (M : MeasurableFactorizedModel w Λ₁ Λ₂) (x₀ : Fin w → Bool) :
    Measure (FactorizedOnticState w Λ₁ Λ₂) :=
  (Measure.pi fun i => M.initMeas (x₀ i)).map (fun loc => ⟨loc, fun _ => M.pairZero⟩)

theorem isProb_initMeasure (M : MeasurableFactorizedModel w Λ₁ Λ₂) (x₀ : Fin w → Bool) :
    @IsProbabilityMeasure (FactorizedOnticState w Λ₁ Λ₂) (factorizedMeasSpace w Λ₁ Λ₂)
      (M.initMeasure x₀) := by
  have hf : @Measurable (Fin w → Λ₁) (FactorizedOnticState w Λ₁ Λ₂) inferInstance
      (factorizedMeasSpace w Λ₁ Λ₂) (fun loc => ⟨loc, fun _ => M.pairZero⟩) :=
    measurable_factorized_mk measurable_id measurable_const
  refine ⟨by rw [initMeasure, Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

private noncomputable def liftLocalKernel
    (i : Fin w) (κ : Kernel Λ₁ Λ₁) [IsMarkovKernel κ] :
    { K : @Kernel (FactorizedOnticState w Λ₁ Λ₂) (FactorizedOnticState w Λ₁ Λ₂)
        (factorizedMeasSpace w Λ₁ Λ₂) (factorizedMeasSpace w Λ₁ Λ₂) //
      @IsMarkovKernel (FactorizedOnticState w Λ₁ Λ₂) (FactorizedOnticState w Λ₁ Λ₂)
        (factorizedMeasSpace w Λ₁ Λ₂) (factorizedMeasSpace w Λ₁ Λ₂) K } :=
  let ext : FactorizedOnticState w Λ₁ Λ₂ → Λ₁ := fun s => s.localState i
  let hext : Measurable ext := measurable_factorized_localState i
  let ins : FactorizedOnticState w Λ₁ Λ₂ × Λ₁ → FactorizedOnticState w Λ₁ Λ₂ :=
    fun p => ⟨Function.update p.1.localState i p.2, p.1.pairState⟩
  let hins : Measurable ins :=
    measurable_factorized_mk
      (measurable_factorized_updateLocal measurable_fst i measurable_snd)
      (Measurable.of_eval fun q => (measurable_factorized_pairState q).comp measurable_fst)
  ⟨Kernel.deterministic ins hins ∘ₖ (Kernel.id.prod (κ.comap ext hext)), inferInstance⟩

private noncomputable def liftCnotKernel (M : MeasurableFactorizedModel w Λ₁ Λ₂)
    (ic it : Fin w) (p : {p : Fin w × Fin w // p.1 < p.2}) :
    { K : @Kernel (FactorizedOnticState w Λ₁ Λ₂) (FactorizedOnticState w Λ₁ Λ₂)
        (factorizedMeasSpace w Λ₁ Λ₂) (factorizedMeasSpace w Λ₁ Λ₂) //
      @IsMarkovKernel (FactorizedOnticState w Λ₁ Λ₂) (FactorizedOnticState w Λ₁ Λ₂)
        (factorizedMeasSpace w Λ₁ Λ₂) (factorizedMeasSpace w Λ₁ Λ₂) K } :=
  let ext : FactorizedOnticState w Λ₁ Λ₂ → Λ₁ × Λ₁ × Λ₂ :=
    fun s => (s.localState ic, s.localState it, s.pairState p)
  let hext : Measurable ext :=
    (measurable_factorized_localState ic).prodMk
      ((measurable_factorized_localState it).prodMk (measurable_factorized_pairState p))
  let ins : FactorizedOnticState w Λ₁ Λ₂ × (Λ₁ × Λ₁ × Λ₂) → FactorizedOnticState w Λ₁ Λ₂ :=
    fun q =>
      ⟨Function.update (Function.update q.1.localState ic q.2.1) it q.2.2.1,
        Function.update q.1.pairState p q.2.2.2⟩
  let hins : Measurable ins := by
    refine measurable_factorized_mk ?_ ?_
    · refine Measurable.of_eval fun j => ?_
      by_cases hjt : j = it
      · subst hjt; simp only [Function.update_self]
        exact measurable_fst.comp (measurable_snd.comp measurable_snd)
      · by_cases hjc : j = ic
        · subst hjc; simp only [Function.update_of_ne hjt, Function.update_self]
          exact measurable_fst.comp measurable_snd
        · simp only [Function.update_of_ne hjt, Function.update_of_ne hjc]
          exact (measurable_factorized_localState j).comp measurable_fst
    · exact measurable_factorized_updatePair measurable_fst p
        (measurable_snd.comp (measurable_snd.comp measurable_snd))
  ⟨Kernel.deterministic ins hins ∘ₖ (Kernel.id.prod (M.updateCnot.comap ext hext)), inferInstance⟩

private noncomputable def liftToffoliKernel (M : MeasurableFactorizedModel w Λ₁ Λ₂)
    (i1 i2 it : Fin w) (p12 p1t p2t : {p : Fin w × Fin w // p.1 < p.2}) :
    { K : @Kernel (FactorizedOnticState w Λ₁ Λ₂) (FactorizedOnticState w Λ₁ Λ₂)
        (factorizedMeasSpace w Λ₁ Λ₂) (factorizedMeasSpace w Λ₁ Λ₂) //
      @IsMarkovKernel (FactorizedOnticState w Λ₁ Λ₂) (FactorizedOnticState w Λ₁ Λ₂)
        (factorizedMeasSpace w Λ₁ Λ₂) (factorizedMeasSpace w Λ₁ Λ₂) K } :=
  let ext : FactorizedOnticState w Λ₁ Λ₂ → (Λ₁ × Λ₁ × Λ₁) × (Λ₂ × Λ₂ × Λ₂) :=
    fun s =>
      ((s.localState i1, s.localState i2, s.localState it),
        (s.pairState p12, s.pairState p1t, s.pairState p2t))
  let hext : Measurable ext :=
    ((measurable_factorized_localState i1).prodMk
      ((measurable_factorized_localState i2).prodMk (measurable_factorized_localState it))).prodMk
      ((measurable_factorized_pairState p12).prodMk
        ((measurable_factorized_pairState p1t).prodMk (measurable_factorized_pairState p2t)))
  let ins : FactorizedOnticState w Λ₁ Λ₂ × ((Λ₁ × Λ₁ × Λ₁) × (Λ₂ × Λ₂ × Λ₂)) →
      FactorizedOnticState w Λ₁ Λ₂ := fun q =>
    ⟨Function.update (Function.update (Function.update q.1.localState i1 q.2.1.1)
        i2 q.2.1.2.1) it q.2.1.2.2,
      Function.update (Function.update (Function.update q.1.pairState p12 q.2.2.1)
        p1t q.2.2.2.1) p2t q.2.2.2.2⟩
  let hins : Measurable ins := by
    refine measurable_factorized_mk ?_ ?_
    · refine Measurable.of_eval fun j => ?_
      by_cases hjt : j = it
      · subst hjt; simp only [Function.update_self]
        exact measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
      · by_cases hj2 : j = i2
        · subst hj2; simp only [Function.update_of_ne hjt, Function.update_self]
          exact measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
        · by_cases hj1 : j = i1
          · subst hj1
            simp only [Function.update_of_ne hjt, Function.update_of_ne hj2, Function.update_self]
            exact measurable_fst.comp (measurable_fst.comp measurable_snd)
          · simp only [Function.update_of_ne hjt, Function.update_of_ne hj2,
              Function.update_of_ne hj1]
            exact (measurable_factorized_localState j).comp measurable_fst
    · refine Measurable.of_eval fun r => ?_
      by_cases hr2t : r = p2t
      · subst hr2t; simp only [Function.update_self]
        exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      · by_cases hr1t : r = p1t
        · subst hr1t; simp only [Function.update_of_ne hr2t, Function.update_self]
          exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
        · by_cases hr12 : r = p12
          · subst hr12
            simp only [Function.update_of_ne hr2t, Function.update_of_ne hr1t, Function.update_self]
            exact measurable_fst.comp (measurable_snd.comp measurable_snd)
          · simp only [Function.update_of_ne hr2t, Function.update_of_ne hr1t,
              Function.update_of_ne hr12]
            exact (measurable_factorized_pairState r).comp measurable_fst
  ⟨Kernel.deterministic ins hins ∘ₖ (Kernel.id.prod (M.updateToffoli.comap ext hext)),
    inferInstance⟩

/-- Markov kernel on `FactorizedOnticState w Λ₁ Λ₂` for a `GateCode`. -/
noncomputable def stepKernel (M : MeasurableFactorizedModel w Λ₁ Λ₂) (g : GateCode) :
    { K : @Kernel (FactorizedOnticState w Λ₁ Λ₂) (FactorizedOnticState w Λ₁ Λ₂)
        (factorizedMeasSpace w Λ₁ Λ₂) (factorizedMeasSpace w Λ₁ Λ₂) //
      @IsMarkovKernel (FactorizedOnticState w Λ₁ Λ₂) (FactorizedOnticState w Λ₁ Λ₂)
        (factorizedMeasSpace w Λ₁ Λ₂) (factorizedMeasSpace w Λ₁ Λ₂) K } :=
  match g with
  | (true, t, []) =>
    if ht : t < w then liftLocalKernel ⟨t, ht⟩ M.updateH
    else ⟨Kernel.id, inferInstance⟩
  | (false, t, []) =>
    if ht : t < w then liftLocalKernel ⟨t, ht⟩ M.updateNot
    else ⟨Kernel.id, inferInstance⟩
  | (false, t, [c]) =>
    if h : c < w ∧ t < w ∧ c ≠ t then
      let ic : Fin w := ⟨c, h.1⟩
      let it : Fin w := ⟨t, h.2.1⟩
      let p := orderedPair ic it (by simp [ic, it, Fin.ext_iff, h.2.2])
      M.liftCnotKernel ic it p
    else ⟨Kernel.id, inferInstance⟩
  | (false, t, [c₁, c₂]) =>
    if h : c₁ < w ∧ c₂ < w ∧ t < w ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then
      let i1 : Fin w := ⟨c₁, h.1⟩
      let i2 : Fin w := ⟨c₂, h.2.1⟩
      let it : Fin w := ⟨t, h.2.2.1⟩
      let p12 := orderedPair i1 i2 (by simp [i1, i2, Fin.ext_iff, h.2.2.2.1])
      let p1t := orderedPair i1 it (by simp [i1, it, Fin.ext_iff, h.2.2.2.2.1])
      let p2t := orderedPair i2 it (by simp [i2, it, Fin.ext_iff, h.2.2.2.2.2])
      M.liftToffoliKernel i1 i2 it p12 p1t p2t
    else ⟨Kernel.id, inferInstance⟩
  | _ => ⟨Kernel.id, inferInstance⟩

/-- Acceptance probability of `M` on circuit `gs` from input `x₀`, reading qubit `0`
(`hw : 0 < w`). -/
noncomputable def simulateAcceptProb (M : MeasurableFactorizedModel w Λ₁ Λ₂)
    (hw : 0 < w) (gs : List GateCode) (x₀ : Fin w → Bool) : ℝ :=
  let μD := foldMeasureKernels (M.initMeasure x₀) (gs.map M.stepKernel)
  let ξ : Kernel (FactorizedOnticState w Λ₁ Λ₂) Bool :=
    M.readout.comap (fun s => s.localState ⟨0, hw⟩) (measurable_factorized_localState ⟨0, hw⟩)
  ((Measure.bind μD ξ) {true}).toReal

end Instances

end MeasurableFactorizedModel

/-- Measurability of preimages of a product quantizer on `FactorizedOnticState w Λ₁ Λ₂`. -/
lemma quantize_factorizedState_measurable {w k₁ k₂ : ℕ}
    {Λ₁ Λ₂ : Type} [MeasurableSpace Λ₁] [MeasurableSpace Λ₂]
    (q₁ : Λ₁ → Fin k₁) (hq₁ : ∀ d : Fin k₁, MeasurableSet (q₁ ⁻¹' {d}))
    (q₂ : Λ₂ → Fin k₂) (hq₂ : ∀ d : Fin k₂, MeasurableSet (q₂ ⁻¹' {d}))
    (d : FactorizedOnticState w (Fin k₁) (Fin k₂)) :
    @MeasurableSet (FactorizedOnticState w Λ₁ Λ₂) (factorizedMeasSpace w Λ₁ Λ₂)
      ((fun s : FactorizedOnticState w Λ₁ Λ₂ =>
          (⟨fun i => q₁ (s.localState i), fun p => q₂ (s.pairState p)⟩ :
            FactorizedOnticState w (Fin k₁) (Fin k₂))) ⁻¹' {d}) := by
  let _ : MeasurableSpace (FactorizedOnticState w Λ₁ Λ₂) := factorizedMeasSpace w Λ₁ Λ₂
  have heq :
      ((fun s : FactorizedOnticState w Λ₁ Λ₂ =>
          (⟨fun i => q₁ (s.localState i), fun p => q₂ (s.pairState p)⟩ :
            FactorizedOnticState w (Fin k₁) (Fin k₂))) ⁻¹' {d}) =
      (⋂ i : Fin w, (fun s : FactorizedOnticState w Λ₁ Λ₂ => s.localState i) ⁻¹'
        (q₁ ⁻¹' {d.localState i})) ∩
      (⋂ p : {p : Fin w × Fin w // p.1 < p.2},
        (fun s : FactorizedOnticState w Λ₁ Λ₂ => s.pairState p) ⁻¹' (q₂ ⁻¹' {d.pairState p})) := by
    ext s
    simp [FactorizedOnticState.ext_iff, funext_iff]
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun i =>
      measurable_factorized_localState i (hq₁ (d.localState i))
  · exact MeasurableSet.iInter fun p =>
      measurable_factorized_pairState p (hq₂ (d.pairState p))

section QuantizeDiscretize

/-- Section-local `MeasurableSpace` instance on `FactorizedOnticState`. -/
local instance instFactorizedMeasSpaceQ (w : ℕ) (Λ₁ Λ₂ : Type*)
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] :
    MeasurableSpace (FactorizedOnticState w Λ₁ Λ₂) :=
  factorizedMeasSpace w Λ₁ Λ₂

/-- Section-local `Fintype` instance on `FactorizedOnticState` for finite factors. -/
local instance instFintypeFactorizedOnticState {w : ℕ} {Λ₁ Λ₂ : Type*}
    [Fintype Λ₁] [Fintype Λ₂] : Fintype (FactorizedOnticState w Λ₁ Λ₂) :=
  Fintype.ofEquiv ((Fin w → Λ₁) × ({p : Fin w × Fin w // p.1 < p.2} → Λ₂))
    ⟨fun p => ⟨p.1, p.2⟩, fun s => (s.localState, s.pairState),
     fun _ => rfl, fun _ => rfl⟩

private lemma quantize_initMeasure_eq {w k₁ k₂ : ℕ} (hk₂ : 0 < k₂)
    {Λ₁ Λ₂ : Type} [MeasurableSpace Λ₁] [MeasurableSpace Λ₂]
    (M : MeasurableFactorizedModel w Λ₁ Λ₂)
    (q₁ : Λ₁ → Fin k₁) (hq₁ : ∀ d : Fin k₁, MeasurableSet (q₁ ⁻¹' {d}))
    (q₂ : Λ₂ → Fin k₂) (hq₂ : ∀ d : Fin k₂, MeasurableSet (q₂ ⁻¹' {d}))
    (hq₂_zero : q₂ M.pairZero = ⟨0, hk₂⟩)
    (x₀ : Fin w → Bool) :
    let _ : IsProbabilityMeasure (M.initMeasure x₀) := M.isProb_initMeasure x₀
    let qS : FactorizedOnticState w Λ₁ Λ₂ → FactorizedOnticState w (Fin k₁) (Fin k₂) :=
      fun s => ⟨fun i => q₁ (s.localState i), fun p => q₂ (s.pairState p)⟩
    quantizePMF (M.initMeasure x₀) qS (quantize_factorizedState_measurable q₁ hq₁ q₂ hq₂) =
      (piPMF fun i => quantizePMF (M.initMeas (x₀ i)) q₁ hq₁).map
        (fun loc => ⟨loc, fun _ => ⟨0, hk₂⟩⟩) := by
  let _ : IsProbabilityMeasure (M.initMeasure x₀) := M.isProb_initMeasure x₀
  ext d
  simp only [quantizePMF_apply]
  have hmap : M.initMeasure x₀ =
      (Measure.pi fun i => M.initMeas (x₀ i)).map (fun loc => ⟨loc, fun _ => M.pairZero⟩) := rfl
  have hf : @Measurable (Fin w → Λ₁) (FactorizedOnticState w Λ₁ Λ₂) inferInstance
      (factorizedMeasSpace w Λ₁ Λ₂) (fun loc => ⟨loc, fun _ => M.pairZero⟩) :=
    measurable_factorized_mk measurable_id measurable_const
  rw [hmap, Measure.map_apply hf (quantize_factorizedState_measurable q₁ hq₁ q₂ hq₂ d)]
  have hpre :
      (fun loc : Fin w → Λ₁ => (⟨loc, fun _ => M.pairZero⟩ : FactorizedOnticState w Λ₁ Λ₂)) ⁻¹'
        ((fun s : FactorizedOnticState w Λ₁ Λ₂ =>
          (⟨fun i => q₁ (s.localState i), fun p => q₂ (s.pairState p)⟩ :
            FactorizedOnticState w (Fin k₁) (Fin k₂))) ⁻¹' {d}) =
      if d.pairState = fun _ => ⟨0, hk₂⟩ then
        Set.pi Set.univ (fun i => q₁ ⁻¹' {d.localState i})
      else ∅ := by
    ext loc
    by_cases hp : d.pairState = fun _ => ⟨0, hk₂⟩
    · simp [hp, hq₂_zero, FactorizedOnticState.ext_iff, funext_iff]
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, FactorizedOnticState.ext_iff,
        funext_iff, hq₂_zero, hp, ↓reduceIte, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hforall
      exact hp (funext fun p => (hforall p).symm)
  rw [hpre, PMF.map_apply, tsum_fintype]
  by_cases hp : d.pairState = fun _ => ⟨0, hk₂⟩
  · simp only [hp, ↓reduceIte, Measure.pi_pi]
    have huniq : ∀ loc : Fin w → Fin k₁,
        d = ⟨loc, fun _ => ⟨0, hk₂⟩⟩ ↔ loc = d.localState := fun loc => by
      constructor
      · intro h; subst h; rfl
      · intro h; subst h; exact FactorizedOnticState.ext rfl hp
    simp only [huniq, piPMF_apply]
    simp [quantizePMF_apply]
  · simp only [hp, ↓reduceIte, measure_empty]
    symm
    refine Finset.sum_eq_zero fun loc _ => ?_
    have hne : d ≠ ⟨loc, fun _ => ⟨0, hk₂⟩⟩ :=
      fun h => hp (congrArg FactorizedOnticState.pairState h)
    simp [hne]

/-- **Continuous-Variable Factorized Discretization Bound (`main.tex:414-418`)**:
for any `MeasurableFactorizedModel w Λ₁ Λ₂` (arbitrary measurable spaces `Λ₁, Λ₂`),
measurable quantizers `q₁ : Λ₁ → Fin k₁`, `q₂ : Λ₂ → Fin k₂`, and finite stochastic factorized
simulation (`initPMF`, `stepsd`, `readoutPMF`) with initial error `≤ ε_init` per wire, gate error
`≤ ε_gate` per gate, and readout error `≤ ε_meas` on qubit `0`, the acceptance probability error
is at most `w * ε_init + gs.length * ε_gate + ε_meas`. -/
theorem measurableFactorizedModel_discretize_error {w k₁ k₂ : ℕ} (hw : 0 < w)
    (_hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {Λ₁ Λ₂ : Type} [MeasurableSpace Λ₁] [MeasurableSpace Λ₂]
    (M : MeasurableFactorizedModel w Λ₁ Λ₂)
    (q₁ : Λ₁ → Fin k₁) (hq₁ : ∀ d : Fin k₁, MeasurableSet (q₁ ⁻¹' {d}))
    (q₂ : Λ₂ → Fin k₂) (hq₂ : ∀ d : Fin k₂, MeasurableSet (q₂ ⁻¹' {d}))
    (hq₂_zero : q₂ M.pairZero = ⟨0, hk₂⟩)
    (initPMF : Bool → PMF (Fin k₁))
    (gs : List GateCode)
    (stepsd : List (FactorizedOnticState w (Fin k₁) (Fin k₂) →
      PMF (FactorizedOnticState w (Fin k₁) (Fin k₂))))
    (hlen : gs.length = stepsd.length)
    (readoutPMF : Fin k₁ → PMF Bool)
    (x₀ : Fin w → Bool)
    {ε_init ε_gate ε_meas : ℝ}
    (hε_gate : 0 ≤ ε_gate)
    (hinit : ∀ b : Bool, tvDist (quantizePMF (M.initMeas b) q₁ hq₁) (initPMF b) ≤ ε_init)
    (hsteps : ∀ (i : Fin gs.length) (s : FactorizedOnticState w Λ₁ Λ₂),
      let qS : FactorizedOnticState w Λ₁ Λ₂ → FactorizedOnticState w (Fin k₁) (Fin k₂) :=
        fun s => ⟨fun j => q₁ (s.localState j), fun p => q₂ (s.pairState p)⟩
      let _ : IsProbabilityMeasure ((M.stepKernel gs[i]).1 s) :=
        (M.stepKernel gs[i]).2.isProbabilityMeasure s
      tvDist (quantizePMF ((M.stepKernel gs[i]).1 s) qS
        (quantize_factorizedState_measurable q₁ hq₁ q₂ hq₂))
        ((stepsd[i]'(hlen ▸ i.2)) (qS s)) ≤ ε_gate)
    (hmeas : ∀ v : Λ₁, |(M.readout v {true}).toReal - (readoutPMF (q₁ v) true).toReal| ≤ ε_meas) :
    let μd₀ : PMF (FactorizedOnticState w (Fin k₁) (Fin k₂)) :=
      (piPMF fun i => initPMF (x₀ i)).map (fun loc => ⟨loc, fun _ => ⟨0, hk₂⟩⟩)
    |M.simulateAcceptProb hw gs x₀ -
        ((foldPMFKernels μd₀ stepsd).bind
          (fun d => readoutPMF (d.localState ⟨0, hw⟩)) true).toReal| ≤
      (w : ℝ) * ε_init + (gs.length : ℝ) * ε_gate + ε_meas := by
  let _ : IsProbabilityMeasure (M.initMeasure x₀) := M.isProb_initMeasure x₀
  let qS : FactorizedOnticState w Λ₁ Λ₂ → FactorizedOnticState w (Fin k₁) (Fin k₂) :=
    fun s => ⟨fun j => q₁ (s.localState j), fun p => q₂ (s.pairState p)⟩
  have hqS := quantize_factorizedState_measurable (w := w) q₁ hq₁ q₂ hq₂
  let μd₀ : PMF (FactorizedOnticState w (Fin k₁) (Fin k₂)) :=
    (piPMF fun i => initPMF (x₀ i)).map (fun loc => ⟨loc, fun _ => ⟨0, hk₂⟩⟩)
  have hinit_tv : tvDist (quantizePMF (M.initMeasure x₀) qS hqS) μd₀ ≤ (w : ℝ) * ε_init := by
    rw [quantize_initMeasure_eq hk₂ M q₁ hq₁ q₂ hq₂ hq₂_zero x₀]
    refine (tvDist_map_le _ _ _).trans ?_
    refine (tvDist_piPMF_le _ _).trans ?_
    calc ∑ i : Fin w, tvDist (quantizePMF (M.initMeas (x₀ i)) q₁ hq₁) (initPMF (x₀ i))
        ≤ ∑ _i : Fin w, ε_init := Finset.sum_le_sum fun i _ => hinit (x₀ i)
      _ = (w : ℝ) * ε_init := by simp
  let ξ : Kernel (FactorizedOnticState w Λ₁ Λ₂) Bool :=
    M.readout.comap (fun s => s.localState ⟨0, hw⟩) (measurable_factorized_localState ⟨0, hw⟩)
  have hlen' : (gs.map M.stepKernel).length = stepsd.length := by simpa using hlen
  have hsteps' : ∀ (i : Fin (gs.map M.stepKernel).length) (s : FactorizedOnticState w Λ₁ Λ₂),
      let _ : IsProbabilityMeasure ((gs.map M.stepKernel)[i].1 s) :=
        (gs.map M.stepKernel)[i].2.isProbabilityMeasure s
      tvDist (quantizePMF ((gs.map M.stepKernel)[i].1 s) qS hqS)
        ((stepsd[i]'(hlen' ▸ i.2)) (qS s)) ≤ ε_gate := fun i s => by
    have hi : i.1 < gs.length := by simpa using i.2
    simpa [List.getElem_map] using hsteps ⟨i.1, hi⟩ s
  have hmeas' : ∀ s : FactorizedOnticState w Λ₁ Λ₂,
      |(ξ s {true}).toReal - (readoutPMF ((qS s).localState ⟨0, hw⟩) true).toReal| ≤ ε_meas :=
    fun s => hmeas (s.localState ⟨0, hw⟩)
  have hres := tvDist_discretize_circuit qS hqS (M.initMeasure x₀) μd₀ (gs.map M.stepKernel) stepsd
    hlen' ξ (fun d => readoutPMF (d.localState ⟨0, hw⟩)) hε_gate hinit_tv hsteps' hmeas'
  rw [List.length_map] at hres
  exact hres

end QuantizeDiscretize

section DeterministicHelpers

/-- Section-local `MeasurableSpace` instance on `FactorizedOnticState`. -/
local instance instFactorizedMeasSpaceD (w : ℕ) (Λ₁ Λ₂ : Type*)
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂] :
    MeasurableSpace (FactorizedOnticState w Λ₁ Λ₂) :=
  factorizedMeasSpace w Λ₁ Λ₂

theorem quantizePMF_dirac {Λ D : Type*} [MeasurableSpace Λ] [Fintype D]
    (x : Λ) (q : Λ → D) (hq : ∀ d : D, MeasurableSet (q ⁻¹' {d})) :
    quantizePMF (Measure.dirac x) q hq = PMF.pure (q x) := by
  classical
  ext d
  simp only [quantizePMF_apply, Measure.dirac_apply' _ (hq d), PMF.pure_apply]
  by_cases h : d = q x
  · subst h; simp
  · simp [h, eq_comm]

theorem stepKernel_cnot_deterministic {w : ℕ} {Λ₁ Λ₂ : Type}
    [MeasurableSpace Λ₁] [MeasurableSpace Λ₂]
    (M : MeasurableFactorizedModel w Λ₁ Λ₂)
    {f : Λ₁ × Λ₁ × Λ₂ → Λ₁ × Λ₁ × Λ₂} (hf : Measurable f)
    (hupd : M.updateCnot = Kernel.deterministic f hf)
    {t c : ℕ} (hc : c < w) (ht : t < w) (hct : c ≠ t)
    (s : FactorizedOnticState w Λ₁ Λ₂) :
    let ic : Fin w := ⟨c, hc⟩
    let it : Fin w := ⟨t, ht⟩
    let p := orderedPair ic it (by simp [ic, it, Fin.ext_iff, hct])
    let out := f (s.localState ic, s.localState it, s.pairState p)
    (M.stepKernel (false, t, [c])).1 s =
      Measure.dirac
        ⟨Function.update (Function.update s.localState ic out.1) it out.2.1,
          Function.update s.pairState p out.2.2⟩ := by
  dsimp only
  let p := orderedPair (⟨c, hc⟩ : Fin w) ⟨t, ht⟩ (by simp [Fin.ext_iff, hct])
  unfold MeasurableFactorizedModel.stepKernel
  dsimp only
  rw [dite_eq_left ⟨hc, ht, hct⟩]
  dsimp only [MeasurableFactorizedModel.liftCnotKernel]
  refine Measure.ext fun A hA => ?_
  rw [Kernel.comp_apply' _ _ _ hA]
  have hprod : (Kernel.id.prod (M.updateCnot.comap
      (fun s : FactorizedOnticState w Λ₁ Λ₂ =>
        (s.localState ⟨c, hc⟩, s.localState ⟨t, ht⟩, s.pairState p))
      ((measurable_factorized_localState ⟨c, hc⟩).prodMk
        ((measurable_factorized_localState ⟨t, ht⟩).prodMk
          (measurable_factorized_pairState p))))) s =
      Measure.dirac (s, f (s.localState ⟨c, hc⟩, s.localState ⟨t, ht⟩, s.pairState p)) := by
    rw [Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply, hupd,
      Kernel.deterministic_apply, Measure.dirac_prod_dirac]
  rw [hprod, lintegral_dirac' _ (Kernel.measurable_coe _ hA), Kernel.deterministic_apply]

theorem simulateAcceptProb_single_cnot_deterministic {w : ℕ} (hw : 0 < w)
    {Λ₁ Λ₂ : Type} [MeasurableSpace Λ₁] [MeasurableSpace Λ₂]
    (M : MeasurableFactorizedModel w Λ₁ Λ₂)
    {f : Λ₁ × Λ₁ × Λ₂ → Λ₁ × Λ₁ × Λ₂} (hf : Measurable f)
    (hupd : M.updateCnot = Kernel.deterministic f hf)
    {g : Λ₁ → Bool} (hg : Measurable g)
    (hread : M.readout = Kernel.deterministic g hg)
    {t c : ℕ} (hc : c < w) (ht : t < w) (hct : c ≠ t)
    (x₀ : Fin w → Bool) :
    let ic : Fin w := ⟨c, hc⟩
    let it : Fin w := ⟨t, ht⟩
    let p := orderedPair ic it (by simp [ic, it, Fin.ext_iff, hct])
    let stepFn : FactorizedOnticState w Λ₁ Λ₂ → FactorizedOnticState w Λ₁ Λ₂ := fun s =>
      let out := f (s.localState ic, s.localState it, s.pairState p)
      ⟨Function.update (Function.update s.localState ic out.1) it out.2.1,
        Function.update s.pairState p out.2.2⟩
    let pred : (Fin w → Λ₁) → Bool := fun loc =>
      g ((stepFn ⟨loc, fun _ => M.pairZero⟩).localState ⟨0, hw⟩)
    M.simulateAcceptProb hw [(false, t, [c])] x₀ =
      ((Measure.pi fun i => M.initMeas (x₀ i)) (pred ⁻¹' {true})).toReal := by
  let _ : ∀ b, IsProbabilityMeasure (M.initMeas b) := M.isProb_init
  dsimp only
  let p := orderedPair (⟨c, hc⟩ : Fin w) ⟨t, ht⟩ (by simp [Fin.ext_iff, hct])
  unfold MeasurableFactorizedModel.simulateAcceptProb foldMeasureKernels
  simp only [List.map_cons, List.map_nil]
  have hsing : MeasurableSet ({true} : Set Bool) := MeasurableSet.of_discrete
  have hread_meas : Measurable (fun s : FactorizedOnticState w Λ₁ Λ₂ =>
      g (s.localState ⟨0, hw⟩)) := hg.comp (measurable_factorized_localState ⟨0, hw⟩)
  have hread_dirac :
      (M.readout.comap (fun s : FactorizedOnticState w Λ₁ Λ₂ => s.localState ⟨0, hw⟩)
        (measurable_factorized_localState ⟨0, hw⟩)) =
      Kernel.deterministic
        (fun s : FactorizedOnticState w Λ₁ Λ₂ => g (s.localState ⟨0, hw⟩)) hread_meas := by
    ext s A hA
    rw [Kernel.comap_apply, hread, Kernel.deterministic_apply, Kernel.deterministic_apply]
  let stepFn : FactorizedOnticState w Λ₁ Λ₂ → FactorizedOnticState w Λ₁ Λ₂ := fun s =>
    let out := f (s.localState ⟨c, hc⟩, s.localState ⟨t, ht⟩, s.pairState p)
    ⟨Function.update (Function.update s.localState ⟨c, hc⟩ out.1) ⟨t, ht⟩ out.2.1,
      Function.update s.pairState p out.2.2⟩
  have hstep_meas : Measurable stepFn := by
    let outF : FactorizedOnticState w Λ₁ Λ₂ → Λ₁ × Λ₁ × Λ₂ := fun s =>
      f (s.localState ⟨c, hc⟩, s.localState ⟨t, ht⟩, s.pairState p)
    have houtF : Measurable outF := hf.comp
      ((measurable_factorized_localState ⟨c, hc⟩).prodMk
        ((measurable_factorized_localState ⟨t, ht⟩).prodMk
          (measurable_factorized_pairState p)))
    let s1 : FactorizedOnticState w Λ₁ Λ₂ → FactorizedOnticState w Λ₁ Λ₂ := fun s =>
      ⟨Function.update s.localState ⟨c, hc⟩ (outF s).1, s.pairState⟩
    have hs1 : Measurable s1 := measurable_factorized_mk
      (measurable_factorized_updateLocal measurable_id ⟨c, hc⟩ (measurable_fst.comp houtF))
      (measurable_snd.comp measurable_factorized_toProd)
    refine measurable_factorized_mk ?_ ?_
    · exact measurable_factorized_updateLocal hs1 ⟨t, ht⟩
        (measurable_fst.comp (measurable_snd.comp houtF))
    · exact measurable_factorized_updatePair measurable_id p
        (measurable_snd.comp (measurable_snd.comp houtF))
  have hbind1 : Measure.bind (M.initMeasure x₀) (M.stepKernel (false, t, [c])).1 =
      (M.initMeasure x₀).map stepFn := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.bind_apply hA (M.stepKernel (false, t, [c])).1.measurable.aemeasurable,
      Measure.map_apply hstep_meas hA]
    have hstep_eq : ∀ s, (M.stepKernel (false, t, [c])).1 s A =
        (stepFn ⁻¹' A).indicator 1 s := fun s => by
      rw [stepKernel_cnot_deterministic M hf hupd hc ht hct s,
        Measure.dirac_apply' _ hA]
      simp [Set.indicator]
      rfl
    simp_rw [hstep_eq]
    rw [lintegral_indicator_one (hstep_meas hA)]
  change ((Measure.bind (Measure.bind (M.initMeasure x₀) (M.stepKernel (false, t, [c])).1)
      (M.readout.comap (fun s => s.localState ⟨0, hw⟩)
        (measurable_factorized_localState ⟨0, hw⟩))) {true}).toReal = _
  rw [hbind1, hread_dirac]
  have hbind2 : Measure.bind ((M.initMeasure x₀).map stepFn)
      (Kernel.deterministic (fun s => g (s.localState ⟨0, hw⟩)) hread_meas) {true} =
      (M.initMeasure x₀) ((fun s => g ((stepFn s).localState ⟨0, hw⟩)) ⁻¹' {true}) := by
    rw [Measure.bind_apply hsing (Kernel.measurable _).aemeasurable]
    have hdir : ∀ s : FactorizedOnticState w Λ₁ Λ₂,
        (Kernel.deterministic (fun s => g (s.localState ⟨0, hw⟩)) hread_meas) s {true} =
          ((fun s : FactorizedOnticState w Λ₁ Λ₂ =>
            g (s.localState ⟨0, hw⟩)) ⁻¹' {true}).indicator 1 s := fun s => by
      rw [Kernel.deterministic_apply, Measure.dirac_apply' _ hsing]
      simp [Set.indicator]
    simp_rw [hdir]
    rw [lintegral_indicator_one (hread_meas hsing),
      Measure.map_apply hstep_meas (hread_meas hsing)]
    rfl
  rw [hbind2]
  have hinit_map : M.initMeasure x₀ =
      (Measure.pi fun i => M.initMeas (x₀ i)).map (fun loc => ⟨loc, fun _ => M.pairZero⟩) := rfl
  have hmk_meas : Measurable (fun loc : Fin w → Λ₁ =>
      (⟨loc, fun _ => M.pairZero⟩ : FactorizedOnticState w Λ₁ Λ₂)) :=
    measurable_factorized_mk measurable_id measurable_const
  have hpre_meas : MeasurableSet
      ((fun s : FactorizedOnticState w Λ₁ Λ₂ => g ((stepFn s).localState ⟨0, hw⟩)) ⁻¹' {true}) :=
    hstep_meas (hread_meas hsing)
  rw [hinit_map, Measure.map_apply hmk_meas hpre_meas]
  rfl

end DeterministicHelpers

end Papers.arxiv_2112_00024
