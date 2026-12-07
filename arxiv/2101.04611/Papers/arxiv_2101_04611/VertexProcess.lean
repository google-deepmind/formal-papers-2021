module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiandong Wang, Panpan Zhang, "Directed
   Hybrid Random Networks Mixing Preferential Attachment with Uniform Attachment Mechanisms",
   arXiv:2101.04611 (v2), https://arxiv.org/abs/2101.04611. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2101_04611.Model

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Directed Hybrid Random Networks: Vertex-Count Process, Concentration, and Birth Times

This module develops the exact stochastic law, moment identities, Chernoff concentration bounds,
inverse-moment estimates, almost-sure scaling limits, and vertex-creation stopping times $S_i$
for the vertex-count sequence $(|V_n|)_{n \ge 0}$ of a directed hybrid random network (HRN) under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04611».oneSubBetaUnit`, `Papers.«arxiv-2101.04611».vertexInc`:
  new-vertex arrival probability $1 - \beta \in [0, 1]$ and single-step vertex increments
  $\Delta |V_n| = |V_{n+1}| - |V_n|$.
* `Papers.«arxiv-2101.04611».hasLaw_vertexCount_sub_one`,
  `Papers.«arxiv-2101.04611».hasLaw_vertexInc`, `Papers.«arxiv-2101.04611».iIndepFun_vertexInc`:
  exact binomial law $|V_n| - 1 \sim \mathrm{Bin}(n, 1 - \beta)$ and mutual independence of
  $\mathrm{Bernoulli}(1 - \beta)$ vertex increments.
* `Papers.«arxiv-2101.04611».integral_vertexCount`,
  `Papers.«arxiv-2101.04611».integral_sq_dev_vertexCount`,
  `Papers.«arxiv-2101.04611».integral_sq_dev_vertexCount_le`,
  `Papers.«arxiv-2101.04611».integral_abs_dev_vertexCount_le`:
  exact expectation $\mathbb{E}[|V_n|] = 1 + n(1 - \beta)$, exact $L^2$ deviation around
  $(1 - \beta)(n + 1)$, and $L^2$ / $L^1$ upper bounds.
* `Papers.«arxiv-2101.04611».measureReal_vertexCount_le_half_mean`,
  `Papers.«arxiv-2101.04611».measureReal_abs_dev_vertexCount_sub_one_ge_le`,
  `Papers.«arxiv-2101.04611».measureReal_abs_dev_vertexCount_ge_sqrt_log`,
  `Papers.«arxiv-2101.04611».measureReal_abs_dev_vertexCount_ge_le`,
  `Papers.«arxiv-2101.04611».measureReal_vertexCount_eq_sub_one_le_exp`,
  `Papers.«arxiv-2101.04611».exists_const_integral_inv_vertexCount_sq_le`,
  `Papers.«arxiv-2101.04611».exists_const_integral_inv_vertexCount_le`:
  multiplicative and sub-Gaussian Chernoff concentration bounds and $O(n^{-2})$ / $O(n^{-1})$
  inverse moment bounds.
* `Papers.«arxiv-2101.04611».ae_tendsto_vertexCount_div`,
  `Papers.«arxiv-2101.04611».ae_tendsto_natCast_div_vertexCount`,
  `Papers.«arxiv-2101.04611».ae_tendsto_vertexCount_atTop`:
  almost-sure convergence $|V_n| / (n + 1) \to 1 - \beta$, $(n + 1) / |V_n| \to (1 - \beta)^{-1}$,
  and $|V_n| \to \infty$.
* `Papers.«arxiv-2101.04611».birthTime`, `Papers.«arxiv-2101.04611».isStoppingTime_birthTime`,
  `Papers.«arxiv-2101.04611».isStoppingTime_birthTime_add`,
  `Papers.«arxiv-2101.04611».birthTime_one_ae`, `Papers.«arxiv-2101.04611».birthTime_lt_top_ae`,
  `Papers.«arxiv-2101.04611».vertexCount_at_birthTime_ae`,
  `Papers.«arxiv-2101.04611».tsum_measureReal_vertexCount_eq`:
  vertex creation stopping times $S_i = \inf\{n \ge 0 : |V_n| = i\}$, shifted stopping times
  $S_i + k$, almost-sure finiteness for $\beta < 1$, and exact expected occupation time
  $\sum_{t = 0}^{\infty} \mathbb{P}(|V_t| = i) = (1 - \beta)^{-1}$.

## Source correspondence

* Section 2 (`\label{Sec:HRNs}`), Section 3 (`\label{Sec:degdist}`, Equations `\eqref{eq:Mg_in}`
  and `\eqref{eq:Mg_out}`), and Section 4 (Cesàro convergence of $|V_{n-1}| / n$) in
  `HRN-arxiv.tex` (`arXiv:2101.04611v2`).
* Appendix A (`\label{sec:appthm1}`), stopping times $S_i$ and $S_i + k$, Chernoff bound
  `\eqref{eq:chernoff}`, and inverse second-moment bound $\mathbb{E}[|V_n|^{-2}] = O(n^{-2})$.
* Appendix B (`\label{sec:appthm2}`), inverse first-moment concentration bound.

## Source discrepancies

None.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators unitInterval

noncomputable section

/-! ### Binomial Law and Independent Bernoulli Vertex Increments -/

/-- New-vertex arrival probability $1 - \beta \in [0, 1]$ per evolutionary step. -/
def oneSubBetaUnit (θ : HRNParams) : unitInterval :=
  ⟨1 - θ.beta, θ.one_sub_beta_nonneg, by linarith [θ.beta_nonneg]⟩

@[simp]
theorem coe_oneSubBetaUnit (θ : HRNParams) :
    ((oneSubBetaUnit θ : unitInterval) : ℝ) = 1 - θ.beta := by
  rw [oneSubBetaUnit]

theorem symm_oneSubBetaUnit (θ : HRNParams) :
    (unitInterval.symm (oneSubBetaUnit θ) : ℝ) = θ.beta := by
  simp [unitInterval.coe_symm_eq]

/-- Single-step vertex-count increment $\Delta |V_n| = |V_{n + 1}| - |V_n|$. -/
def vertexInc (n : ℕ) (ω : ℕ → HRNState) : ℕ :=
  (ω (n + 1)).vertexCount - (ω n).vertexCount

@[simp]
theorem vertexInc_apply (n : ℕ) (ω : ℕ → HRNState) :
    vertexInc n ω = (ω (n + 1)).vertexCount - (ω n).vertexCount := by
  rw [vertexInc]

private def stepChoiceEquiv (s : HRNState) :
    StepChoice s ≃ (↥s.vertexSet ⊕ (↥s.vertexSet × ↥s.vertexSet) ⊕ ↥s.vertexSet) where
  toFun
    | .sc1 i => Sum.inl i
    | .sc2 j i => Sum.inr (Sum.inl (j, i))
    | .sc3 j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl i => .sc1 i
    | Sum.inr (Sum.inl (j, i)) => .sc2 j i
    | Sum.inr (Sum.inr j) => .sc3 j
  left_inv c := by cases c <;> rfl
  right_inv x := by
    rcases x with i | ⟨j, i⟩ | j <;> rfl

private theorem sum_stepChoice_applyStep (s : HRNState) {M : Type*} [AddCommMonoid M]
    (f : StepChoice s → M) :
    ∑ c : StepChoice s, f c =
      (∑ i : ↥s.vertexSet, f (.sc1 i)) +
      (∑ j : ↥s.vertexSet, ∑ i : ↥s.vertexSet, f (.sc2 j i)) +
      (∑ j : ↥s.vertexSet, f (.sc3 j)) := by
  rw [Fintype.sum_equiv (stepChoiceEquiv s) f
    (fun x => f ((stepChoiceEquiv s).symm x)) (fun c => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, stepChoiceEquiv, Equiv.coe_fn_symm_mk,
    add_assoc]

private theorem sum_stepWeight_sc1 (θ : HRNParams) (s : HRNState) :
    ∑ i : ↥s.vertexSet, (stepWeight θ s (.sc1 i) : ℝ) = θ.alpha := by
  simp only [coe_stepWeight_sc1, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort s.vertexSet (inAttachProb θ s), sum_inAttachProb, mul_one]

private theorem sum_stepWeight_sc2 (θ : HRNParams) (s : HRNState) :
    ∑ j : ↥s.vertexSet, ∑ i : ↥s.vertexSet, (stepWeight θ s (.sc2 j i) : ℝ) = θ.beta := by
  simp only [coe_stepWeight_sc2, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort s.vertexSet (inAttachProb θ s), sum_inAttachProb]
  simp only [mul_one]
  rw [Finset.sum_coe_sort s.vertexSet (outAttachProb θ s), sum_outAttachProb, mul_one]

private theorem sum_stepWeight_sc3 (θ : HRNParams) (s : HRNState) :
    ∑ j : ↥s.vertexSet, (stepWeight θ s (.sc3 j) : ℝ) = θ.gamma := by
  simp only [coe_stepWeight_sc3, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort s.vertexSet (outAttachProb θ s), sum_outAttachProb, mul_one]

private theorem sum_stepWeight_vertexInc_eq (θ : HRNParams) (s : HRNState) (k : ℕ) :
    ∑ c : StepChoice s, (stepWeight θ s c : ℝ) *
      (if (applyStep s c).vertexCount - s.vertexCount = k then 1 else 0) =
      (ProbabilityTheory.bernoulliMeasure 1 0 (oneSubBetaUnit θ)).real {k} := by
  rw [sum_stepChoice_applyStep]
  have hsc1 : ∀ i : ↥s.vertexSet, (applyStep s (.sc1 i)).vertexCount - s.vertexCount = 1 := by
    intro i; simp
  have hsc2 : ∀ j i : ↥s.vertexSet, (applyStep s (.sc2 j i)).vertexCount - s.vertexCount = 0 := by
    intro j i; simp
  have hsc3 : ∀ j : ↥s.vertexSet, (applyStep s (.sc3 j)).vertexCount - s.vertexCount = 1 := by
    intro j; simp
  simp_rw [hsc1, hsc2, hsc3]
  by_cases hk1 : k = 1
  · subst hk1
    simp only [zero_ne_one, ite_true, ite_false, mul_one, mul_zero, Finset.sum_const_zero,
      add_zero, sum_stepWeight_sc1, sum_stepWeight_sc3]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl
      (by decide), coe_oneSubBetaUnit]
    linarith [θ.one_sub_beta_eq]
  · by_cases hk0 : k = 0
    · subst hk0
      simp only [one_ne_zero, ite_true, ite_false, mul_one, mul_zero, Finset.sum_const_zero,
        zero_add, add_zero, sum_stepWeight_sc2]
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _)
        (by decide) rfl, coe_oneSubBetaUnit]
      ring
    · have h1k : 1 ≠ k := Ne.symm hk1
      have h0k : 0 ≠ k := Ne.symm hk0
      simp only [h1k, h0k, ite_false, mul_zero, Finset.sum_const_zero, add_zero]
      symm
      exact bernoulliMeasure_real_apply_of_notMem_of_notMem _ (measurableSet_singleton _) h1k h0k

private lemma measurable_state_eval {β : Type*} [MeasurableSpace β] (f : HRNState → β) (n : ℕ) :
    Measurable (fun ω : ℕ → HRNState => f (ω n)) :=
  (measurable_of_countable f).comp (measurable_pi_apply n)

private lemma measurable_vertexInc (n : ℕ) :
    Measurable (vertexInc n) := by
  have heq : vertexInc n = fun ω : ℕ → HRNState =>
      (fun p : HRNState × HRNState => p.1.vertexCount - p.2.vertexCount) (ω (n + 1), ω n) := by
    funext ω; simp
  rw [heq]
  exact (measurable_of_countable
    (fun p : HRNState × HRNState => p.1.vertexCount - p.2.vertexCount)).comp
    ((measurable_pi_apply (n + 1)).prodMk (measurable_pi_apply n))

private lemma measurable_piLE_vertexInc {k n : ℕ} (hkn : k + 1 ≤ n) :
    Measurable[MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState) n] (vertexInc k) := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  have hm1 : Measurable[ℱ n] (fun ω : ℕ → HRNState => (ω (k + 1)).vertexCount) :=
    (measurable_of_countable HRNState.vertexCount).comp
      ((MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ => HRNState) (k + 1)).mono
        (ℱ.mono hkn) le_rfl)
  have hm2 : Measurable[ℱ n] (fun ω : ℕ → HRNState => (ω k).vertexCount) :=
    (measurable_of_countable HRNState.vertexCount).comp
      ((MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ => HRNState) k).mono
        (ℱ.mono ((Nat.le_succ k).trans hkn)) le_rfl)
  have heq : vertexInc k = fun ω : ℕ → HRNState =>
      (fun p : ℕ × ℕ => p.1 - p.2) ((ω (k + 1)).vertexCount, (ω k).vertexCount) := by
    funext ω; simp
  rw [heq]
  exact (measurable_of_countable (fun p : ℕ × ℕ => p.1 - p.2)).comp (hm1.prodMk hm2)

private theorem measureReal_inter_vertexInc_eq (θ : HRNParams) (n k : ℕ)
    {A : Set (ℕ → HRNState)}
    (hA : MeasurableSet[MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState) n] A) :
    (hrnPathLaw θ).real (A ∩ {ω | vertexInc n ω = k}) =
      (ProbabilityTheory.bernoulliMeasure 1 0 (oneSubBetaUnit θ)).real {k} *
        (hrnPathLaw θ).real A := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  let g : HRNState → HRNState → ℝ := fun s s' => if s'.vertexCount - s.vertexCount = k then 1 else 0
  have hg_bdd : ∃ C : ℝ, ∀ s s', |g s s'| ≤ C :=
    ⟨1, fun s s' => by dsimp only [g]; split_ifs <;> norm_num⟩
  have hce := condExp_piLE_step θ n g hg_bdd
  have hce_const : (hrnPathLaw θ)[fun ω => g (ω n) (ω (n + 1)) | ℱ n] =ᵐ[hrnPathLaw θ]
      fun _ => (ProbabilityTheory.bernoulliMeasure 1 0 (oneSubBetaUnit θ)).real {k} := by
    filter_upwards [hce] with ω hω
    exact hω.trans (sum_stepWeight_vertexInc_eq θ (ω n) k)
  have hg_meas : Measurable (fun ω : ℕ → HRNState => g (ω n) (ω (n + 1))) :=
    (measurable_of_countable (fun p : HRNState × HRNState => g p.1 p.2)).comp
      ((measurable_pi_apply (X := fun _ : ℕ => HRNState) n).prodMk
        (measurable_pi_apply (X := fun _ : ℕ => HRNState) (n + 1)))
  have hg_int : Integrable (fun ω : ℕ → HRNState => g (ω n) (ω (n + 1))) (hrnPathLaw θ) :=
    (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by dsimp only [g]; split_ifs <;> simp)
  have hset_int := setIntegral_condExp (ℱ.le n) hg_int hA
  rw [setIntegral_congr_ae (ℱ.le n A hA) (hce_const.mono fun ω h _ => h)] at hset_int
  have hE : MeasurableSet {ω : ℕ → HRNState | vertexInc n ω = k} :=
    (measurableSet_singleton k).preimage (measurable_vertexInc n)
  have hg_ind : (fun ω : ℕ → HRNState => g (ω n) (ω (n + 1))) =
      {ω : ℕ → HRNState | vertexInc n ω = k}.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    dsimp only [g]
    rw [Set.indicator_apply]
    rfl
  rw [hg_ind, setIntegral_indicator hE, setIntegral_const, setIntegral_const] at hset_int
  simp only [smul_eq_mul, mul_one] at hset_int
  linarith

private theorem map_pi_vertexInc (θ : HRNParams) (N : ℕ) :
    (hrnPathLaw θ).map (fun ω (i : Fin N) => vertexInc i.1 ω) =
      Measure.pi (fun _ : Fin N => ProbabilityTheory.bernoulliMeasure 1 0 (oneSubBetaUnit θ)) := by
  let q := oneSubBetaUnit θ
  let μ_ber : Measure ℕ := ProbabilityTheory.bernoulliMeasure 1 0 q
  induction N with
  | zero =>
    refine Measure.ext_of_singleton fun w => ?_
    have huniv : ({w} : Set (Fin 0 → ℕ)) = Set.univ := by ext x; simp [Subsingleton.elim x w]
    have hm0 : Measurable (fun (ω : ℕ → HRNState) (i : Fin 0) => vertexInc i.1 ω) :=
      measurable_pi_iff.mpr fun i => Fin.elim0 i
    rw [huniv, Measure.map_apply hm0 MeasurableSet.univ, Set.preimage_univ, measure_univ,
      measure_univ]
  | succ N ih =>
    let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
    have hm_succ : Measurable (fun (ω : ℕ → HRNState) (i : Fin (N + 1)) => vertexInc i.1 ω) :=
      measurable_pi_iff.mpr fun i => measurable_vertexInc i.1
    have hm_init : Measurable (fun (ω : ℕ → HRNState) (i : Fin N) => vertexInc i.1 ω) :=
      measurable_pi_iff.mpr fun i => measurable_vertexInc i.1
    refine Measure.ext_of_singleton fun w => ?_
    refine (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans
      ((congrArg ENNReal.ofReal ?_).trans (ENNReal.ofReal_toReal (measure_ne_top _ _)))
    change ((hrnPathLaw θ).map (fun ω (i : Fin (N + 1)) => vertexInc i.1 ω)).real {w} =
      (Measure.pi (fun _ : Fin (N + 1) => μ_ber)).real {w}
    rw [map_measureReal_apply hm_succ (measurableSet_singleton w)]
    let A : Set (ℕ → HRNState) := ⋂ i : Fin N, (vertexInc i.1) ⁻¹' {w i.castSucc}
    have hA_piLE : MeasurableSet[ℱ N] A :=
      MeasurableSet.iInter fun i => (measurable_piLE_vertexInc i.2) (measurableSet_singleton _)
    have hpre_eq : (fun (ω : ℕ → HRNState) (i : Fin (N + 1)) => vertexInc i.1 ω) ⁻¹' {w} =
        A ∩ {ω | vertexInc N ω = w (Fin.last N)} := by
      ext ω
      simp only [A, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
        Set.mem_inter_iff, Set.mem_ofPred_eq, funext_iff]
      exact ⟨fun h => ⟨fun i => h i.castSucc, h (Fin.last N)⟩,
        fun ⟨h1, h2⟩ i => Fin.lastCases h2 (fun j => h1 j) i⟩
    rw [hpre_eq, measureReal_inter_vertexInc_eq θ N (w (Fin.last N)) hA_piLE]
    have hA_real : (hrnPathLaw θ).real A =
        (Measure.pi (fun _ : Fin N => μ_ber)).real {Fin.init w} := by
      have hA_pre :
          A = (fun (ω : ℕ → HRNState) (i : Fin N) => vertexInc i.1 ω) ⁻¹' {Fin.init w} := by
        ext ω; simp [A, Fin.init, funext_iff]
      rw [hA_pre, ← map_measureReal_apply hm_init (measurableSet_singleton (Fin.init w)), ih]
    rw [hA_real]
    have hpi_sing : ∀ (m : ℕ) (v : Fin m → ℕ),
        (Measure.pi (fun _ : Fin m => μ_ber)).real {v} = ∏ i : Fin m, μ_ber.real {v i} := by
      intro m v
      have hset : ({v} : Set (Fin m → ℕ)) = Set.univ.pi (fun i => {v i}) := by
        ext x; simp [funext_iff]
      rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      rfl
    rw [hpi_sing N (Fin.init w), hpi_sing (N + 1) w, Fin.prod_univ_castSucc, mul_comm]
    rfl

private theorem ae_vertexCount_zero (θ : HRNParams) :
    ∀ᵐ ω ∂(hrnPathLaw θ), (ω 0).vertexCount = 1 := by
  filter_upwards [ae_isHRNTraj θ] with ω hω
  have hle : (ω 0).vertexCount ≤ 1 := hω.vertexCount_le 0
  have hge : 1 ≤ (ω 0).vertexCount := (ω 0).vertexCount_pos
  omega

private theorem ae_vertexCount_succ_eq (θ : HRNParams) (n : ℕ) :
    ∀ᵐ ω ∂(hrnPathLaw θ),
      (ω (n + 1)).vertexCount = (ω n).vertexCount ∨
        (ω (n + 1)).vertexCount = (ω n).vertexCount + 1 := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  let g : HRNState → HRNState → ℝ :=
    fun s s' => if s'.vertexCount = s.vertexCount ∨ s'.vertexCount = s.vertexCount + 1 then 1 else 0
  have hg_bdd : ∃ C : ℝ, ∀ s s', |g s s'| ≤ C :=
    ⟨1, fun s s' => by dsimp only [g]; split_ifs <;> norm_num⟩
  have hce := condExp_piLE_step θ n g hg_bdd
  have hce_one : (hrnPathLaw θ)[fun ω => g (ω n) (ω (n + 1)) | ℱ n] =ᵐ[hrnPathLaw θ]
      fun _ => (1 : ℝ) := by
    filter_upwards [hce] with ω hω
    refine hω.trans ?_
    have hall : ∀ c : StepChoice (ω n), g (ω n) (applyStep (ω n) c) = 1 := by
      intro c
      have hc : (applyStep (ω n) c).vertexCount = (ω n).vertexCount ∨
          (applyStep (ω n) c).vertexCount = (ω n).vertexCount + 1 := by
        cases c with
        | sc1 _ => exact Or.inr (vertexCount_applyStep_sc1 _ _)
        | sc2 _ _ => exact Or.inl (vertexCount_applyStep_sc2 _ _ _)
        | sc3 _ => exact Or.inr (vertexCount_applyStep_sc3 _ _)
      simp [g, hc]
    simp_rw [hall, mul_one]
    simpa using congrArg NNReal.toReal (sum_stepWeight θ (ω n))
  have hg_meas : Measurable (fun ω : ℕ → HRNState => g (ω n) (ω (n + 1))) :=
    (measurable_of_countable (fun p : HRNState × HRNState => g p.1 p.2)).comp
      ((measurable_pi_apply (X := fun _ : ℕ => HRNState) n).prodMk
        (measurable_pi_apply (X := fun _ : ℕ => HRNState) (n + 1)))
  have hg_int : Integrable (fun ω : ℕ → HRNState => g (ω n) (ω (n + 1))) (hrnPathLaw θ) :=
    (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by dsimp only [g]; split_ifs <;> simp)
  have hint_eq : ∫ ω, g (ω n) (ω (n + 1)) ∂(hrnPathLaw θ) = 1 := by
    rw [← integral_condExp (ℱ.le n), integral_congr_ae hce_one, integral_const,
      probReal_univ, one_smul]
  have hnonneg : (fun _ : ℕ → HRNState => (0 : ℝ)) ≤ᵐ[hrnPathLaw θ]
      fun ω => 1 - g (ω n) (ω (n + 1)) := by
    filter_upwards with ω
    dsimp only [g]
    split_ifs <;> norm_num
  have hint_zero : ∫ ω, (1 - g (ω n) (ω (n + 1))) ∂(hrnPathLaw θ) = 0 := by
    rw [integral_sub (integrable_const 1) hg_int, integral_const, probReal_univ,
      one_smul, hint_eq, sub_self]
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg
    ((integrable_const 1).sub hg_int)).mp hint_zero
  filter_upwards [hae0] with ω hω
  dsimp only [g] at hω
  by_contra hnot
  split_ifs at hω
  norm_num at hω

private theorem ae_forall_vertexCount_succ_eq (θ : HRNParams) :
    ∀ᵐ ω ∂(hrnPathLaw θ), ∀ n : ℕ,
      (ω (n + 1)).vertexCount = (ω n).vertexCount ∨
        (ω (n + 1)).vertexCount = (ω n).vertexCount + 1 :=
  ae_all_iff.mpr (ae_vertexCount_succ_eq θ)

/-- Each single-step vertex-count increment $\Delta |V_n| = |V_{n+1}| - |V_n|$ has the
$\mathrm{Bernoulli}(1 - \beta)$ distribution. -/
theorem hasLaw_vertexInc (θ : HRNParams) (n : ℕ) :
    HasLaw (vertexInc n)
      (ProbabilityTheory.bernoulliMeasure 1 0 (oneSubBetaUnit θ)) (hrnPathLaw θ) := by
  refine ⟨(measurable_vertexInc n).aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun k => ?_
  refine (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans
    ((congrArg ENNReal.ofReal ?_).trans (ENNReal.ofReal_toReal (measure_ne_top _ _)))
  change ((hrnPathLaw θ).map (vertexInc n)).real {k} =
    (ProbabilityTheory.bernoulliMeasure 1 0 (oneSubBetaUnit θ)).real {k}
  rw [map_measureReal_apply (measurable_vertexInc n) (measurableSet_singleton k)]
  have h := measureReal_inter_vertexInc_eq θ n k MeasurableSet.univ
  simpa only [Set.univ_inter, probReal_univ, mul_one, Set.preimage, Set.mem_singleton_iff] using h

/-- The sequence of single-step vertex-count increments $(\Delta |V_n|)_{n \ge 0}$ is mutually
independent under `hrnPathLaw θ`. -/
theorem iIndepFun_vertexInc (θ : HRNParams) :
    ProbabilityTheory.iIndepFun vertexInc (hrnPathLaw θ) := by
  rw [iIndepFun_iff_finset]
  intro s
  let N : ℕ := s.sup id + 1
  have hfin : iIndepFun (fun (i : Fin N) (ω : ℕ → HRNState) => vertexInc i.1 ω) (hrnPathLaw θ) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (f := fun (i : Fin N) (ω : ℕ → HRNState) => vertexInc i.1 ω)
      (fun i => (measurable_vertexInc i.1).aemeasurable), map_pi_vertexInc]
    congr 1
    funext i
    exact (hasLaw_vertexInc θ i.1).map_eq.symm
  let e : s → Fin N := fun i => ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
  have he : Function.Injective e := fun a b h => Subtype.ext (congrArg Fin.val h)
  exact hfin.precomp (g := e) he

private theorem ae_vertexCount_sub_one_eq_sum (θ : HRNParams) (n : ℕ) :
    ∀ᵐ ω ∂(hrnPathLaw θ), (ω n).vertexCount - 1 = ∑ i ∈ Finset.range n, vertexInc i ω := by
  filter_upwards [ae_vertexCount_zero θ, ae_forall_vertexCount_succ_eq θ] with ω h0 hstep
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, vertexInc_apply]
    have hpos : 1 ≤ (ω k).vertexCount := (ω k).vertexCount_pos
    rcases hstep k with hsame | hinc <;> omega

/-- For every step $n \ge 0$, the shifted vertex count $|V_n| - 1$ follows the binomial
distribution $\mathrm{Bin}(n, 1 - \beta)$. -/
theorem hasLaw_vertexCount_sub_one (θ : HRNParams) (n : ℕ) :
    HasLaw (fun ω : ℕ → HRNState => (ω n).vertexCount - 1)
      (ProbabilityTheory.binomial n (oneSubBetaUnit θ)) (hrnPathLaw θ) := by
  have hind : iIndepFun (fun (i : Fin n) (ω : ℕ → HRNState) => vertexInc i.1 ω) (hrnPathLaw θ) :=
    (iIndepFun_vertexInc θ).precomp (g := Fin.val) Fin.val_injective
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind
    (fun i => hasLaw_vertexInc θ i.1)
  simp only [Fintype.card_fin] at hsum
  refine hsum.congr ?_
  filter_upwards [ae_vertexCount_sub_one_eq_sum θ n] with ω hω
  rwa [Fin.sum_univ_eq_sum_range (fun k => vertexInc k ω) n]

/-! ### Exact Moments and Second-Moment Deviation Bounds -/

private theorem hasLaw_natCast_vertexCount_sub_one (θ : HRNParams) (n : ℕ) :
    HasLaw (fun ω : ℕ → HRNState => (((ω n).vertexCount - 1 : ℕ) : ℝ))
      Bin(ℝ, n, oneSubBetaUnit θ) (hrnPathLaw θ) :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, oneSubBetaUnit θ)
      (ProbabilityTheory.binomial n (oneSubBetaUnit θ))).fun_comp
    (hasLaw_vertexCount_sub_one θ n)

/-- Integrability of `((ω n).vertexCount : ℝ)` under `hrnPathLaw θ`. -/
theorem integrable_vertexCount (θ : HRNParams) (n : ℕ) :
    Integrable (fun ω : ℕ → HRNState => ((ω n).vertexCount : ℝ)) (hrnPathLaw θ) := by
  have hmeas : Measurable (fun ω : ℕ → HRNState => ((ω n).vertexCount : ℝ)) :=
    measurable_state_eval (fun s => (s.vertexCount : ℝ)) n
  refine (integrable_const ((n : ℝ) + 1)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_isHRNTraj θ] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hω.vertexCount_le n

/-- Exact expected vertex count $\mathbb{E}[|V_n|] = 1 + n(1 - \beta)$ at step $n$. -/
theorem integral_vertexCount (θ : HRNParams) (n : ℕ) :
    ∫ ω, ((ω n).vertexCount : ℝ) ∂(hrnPathLaw θ) = 1 + (n : ℝ) * (1 - θ.beta) := by
  have hlaw := hasLaw_natCast_vertexCount_sub_one θ n
  have hint_sub : Integrable (fun ω : ℕ → HRNState => (((ω n).vertexCount - 1 : ℕ) : ℝ))
      (hrnPathLaw θ) := by
    refine (integrable_const (n : ℝ)).mono' hlaw.aemeasurable.aestronglyMeasurable ?_
    filter_upwards [ae_isHRNTraj θ] with ω hω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle := hω.vertexCount_le n
    exact_mod_cast (by omega : (ω n).vertexCount - 1 ≤ n)
  have hmean : ∫ ω, (((ω n).vertexCount - 1 : ℕ) : ℝ) ∂(hrnPathLaw θ) =
      (n : ℝ) * (1 - θ.beta) := by
    rw [ProbabilityTheory.integral_of_hasLaw_binomial hlaw, coe_oneSubBetaUnit]
    ring
  have hdecomp : (fun ω : ℕ → HRNState => ((ω n).vertexCount : ℝ)) =
      fun ω => 1 + (((ω n).vertexCount - 1 : ℕ) : ℝ) := by
    funext ω
    have hpos : 1 ≤ (ω n).vertexCount := (ω n).vertexCount_pos
    rw [Nat.cast_sub hpos]
    push_cast
    ring
  rw [hdecomp, integral_add (integrable_const 1) hint_sub, integral_const, probReal_univ,
    one_smul, hmean]

/-- Exact mean-square deviation of $|V_n|$ around $(1 - \beta)(n + 1)$:
$\mathbb{E}[((1 - \beta)(n + 1) - |V_n|)^2] = n\beta(1 - \beta) + \beta^2$. -/
theorem integral_sq_dev_vertexCount (θ : HRNParams) (n : ℕ) :
    ∫ ω, (((1 - θ.beta) * ((n : ℝ) + 1) - ((ω n).vertexCount : ℝ)) ^ 2) ∂(hrnPathLaw θ) =
      (n : ℝ) * θ.beta * (1 - θ.beta) + θ.beta ^ 2 := by
  let X : (ℕ → HRNState) → ℝ := fun ω => (((ω n).vertexCount - 1 : ℕ) : ℝ)
  have hlaw : HasLaw X Bin(ℝ, n, oneSubBetaUnit θ) (hrnPathLaw θ) :=
    hasLaw_natCast_vertexCount_sub_one θ n
  have hX_meas : Measurable X :=
    measurable_state_eval (fun s => ((s.vertexCount - 1 : ℕ) : ℝ)) n
  have hX_bdd : ∀ᵐ ω ∂(hrnPathLaw θ), X ω ∈ Set.Icc (0 : ℝ) (n : ℝ) := by
    filter_upwards [ae_isHRNTraj θ] with ω hω
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hle := hω.vertexCount_le n
    dsimp only [X]
    exact_mod_cast (by omega : (ω n).vertexCount - 1 ≤ n)
  have hX_memLp : MemLp X 2 (hrnPathLaw θ) :=
    memLp_of_bounded hX_bdd hX_meas.aestronglyMeasurable 2
  have hX_int : Integrable X (hrnPathLaw θ) := hX_memLp.integrable one_le_two
  let μX : ℝ := (1 - θ.beta) * (n : ℝ)
  have hmean : (hrnPathLaw θ)[X] = μX := by
    rw [ProbabilityTheory.integral_of_hasLaw_binomial hlaw, coe_oneSubBetaUnit]
  have hvar : Var[X; hrnPathLaw θ] = (n : ℝ) * θ.beta * (1 - θ.beta) := by
    rw [TauCeti.Probability.variance_of_hasLaw_binomial hlaw, coe_oneSubBetaUnit]
    ring
  have hvar_int : Var[X; hrnPathLaw θ] = ∫ ω, (X ω - μX) ^ 2 ∂(hrnPathLaw θ) := by
    rw [variance_eq_integral hX_meas.aemeasurable, hmean]
  have hsq_int : Integrable (fun ω => (X ω - μX) ^ 2) (hrnPathLaw θ) :=
    (hX_memLp.sub (memLp_const μX)).integrable_sq
  have hlin_int : Integrable (fun ω => 2 * θ.beta * (X ω - μX)) (hrnPathLaw θ) :=
    (hX_int.sub (integrable_const μX)).const_mul (2 * θ.beta)
  have hlin_zero : ∫ ω, 2 * θ.beta * (X ω - μX) ∂(hrnPathLaw θ) = 0 := by
    rw [integral_const_mul, integral_sub hX_int (integrable_const μX), integral_const,
      probReal_univ, one_smul]
    change 2 * θ.beta * ((hrnPathLaw θ)[X] - μX) = 0
    rw [hmean, sub_self, mul_zero]
  have hpt : (fun ω : ℕ → HRNState =>
        ((1 - θ.beta) * ((n : ℝ) + 1) - ((ω n).vertexCount : ℝ)) ^ 2) =
      fun ω => ((X ω - μX) ^ 2 + 2 * θ.beta * (X ω - μX)) + θ.beta ^ 2 := by
    funext ω
    have hvc : ((ω n).vertexCount : ℝ) = 1 + X ω := by
      dsimp only [X]; rw [Nat.cast_sub (ω n).vertexCount_pos]; push_cast; ring
    rw [hvc]; dsimp only [μX]; ring
  rw [hpt,
    integral_add (f := fun ω => (X ω - μX) ^ 2 + 2 * θ.beta * (X ω - μX))
      (g := fun _ => θ.beta ^ 2) (hsq_int.add hlin_int) (integrable_const _),
    integral_add (f := fun ω => (X ω - μX) ^ 2) (g := fun ω => 2 * θ.beta * (X ω - μX))
      hsq_int hlin_int,
    ← hvar_int, hvar, hlin_zero, integral_const, probReal_univ, one_smul, add_zero]

/-- Upper bound $\mathbb{E}[((1 - \beta)(n + 1) - |V_n|)^2] \le n + 1$. -/
theorem integral_sq_dev_vertexCount_le (θ : HRNParams) (n : ℕ) :
    ∫ ω, (((1 - θ.beta) * ((n : ℝ) + 1) - ((ω n).vertexCount : ℝ)) ^ 2) ∂(hrnPathLaw θ) ≤
      (n : ℝ) + 1 := by
  rw [integral_sq_dev_vertexCount]
  have hβ0 : 0 ≤ θ.beta := θ.beta_nonneg
  have hβ1 : θ.beta ≤ 1 := θ.beta_le_one
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg hβ0 (sub_nonneg.mpr hβ1), sq_nonneg (1 - θ.beta)]

private theorem integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun ω => f ω ^ 2) μ) :
    ∫ ω, |f ω| ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  have habs_meas : AEStronglyMeasurable (fun ω => |f ω|) μ := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have habs_int : Integrable (fun ω => |f ω|) μ := by
    refine ((integrable_const (1 : ℝ)).add hf2).mono' habs_meas ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    change |f ω| ≤ 1 + f ω ^ 2
    nlinarith [sq_abs (f ω), abs_nonneg (f ω)]
  let c : ℝ := ∫ ω, |f ω| ∂μ
  have hc_nonneg : 0 ≤ c := integral_nonneg fun ω => abs_nonneg (f ω)
  have hnonneg : (0 : ℝ) ≤ ∫ ω, ((f ω ^ 2 - 2 * c * |f ω|) + c ^ 2) ∂μ := by
    refine integral_nonneg fun ω => ?_
    dsimp only [Pi.zero_apply]
    have hsq : 0 ≤ (|f ω| - c) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (f ω)]
  rw [integral_add (f := fun ω => f ω ^ 2 - 2 * c * |f ω|) (g := fun _ => c ^ 2)
      (hf2.sub (habs_int.const_mul (2 * c))) (integrable_const (c ^ 2)),
    integral_sub (f := fun ω => f ω ^ 2) (g := fun ω => 2 * c * |f ω|)
      hf2 (habs_int.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnonneg
  have hc_sq : c ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
    change (∫ ω, f ω ^ 2 ∂μ) - 2 * c * c + c ^ 2 ≥ 0 at hnonneg
    linarith
  calc
    c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc_nonneg).symm
    _ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := Real.sqrt_le_sqrt hc_sq

/-- First-moment deviation bound
$\mathbb{E}[|(1 - \beta)(n + 1) - |V_n||] \le \sqrt{n + 1}$. -/
theorem integral_abs_dev_vertexCount_le (θ : HRNParams) (n : ℕ) :
    ∫ ω, |(1 - θ.beta) * ((n : ℝ) + 1) - ((ω n).vertexCount : ℝ)| ∂(hrnPathLaw θ) ≤
      Real.sqrt ((n : ℝ) + 1) := by
  let f : (ℕ → HRNState) → ℝ := fun ω => (1 - θ.beta) * ((n : ℝ) + 1) - ((ω n).vertexCount : ℝ)
  have hf_meas : Measurable f :=
    measurable_const.sub (measurable_state_eval (fun s => (s.vertexCount : ℝ)) n)
  have hf2_int : Integrable (fun ω => f ω ^ 2) (hrnPathLaw θ) := by
    have hbdd : ∀ᵐ ω ∂(hrnPathLaw θ), f ω ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      filter_upwards [ae_isHRNTraj θ] with ω hω
      have h1 : (1 : ℝ) ≤ (ω n).vertexCount := by exact_mod_cast (ω n).vertexCount_pos
      have h2 : ((ω n).vertexCount : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hω.vertexCount_le n
      have hβ0 : 0 ≤ θ.beta := θ.beta_nonneg
      have hβ1 : θ.beta ≤ 1 := θ.beta_le_one
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      refine ⟨?_, ?_⟩ <;> dsimp only [f] <;> nlinarith
    exact (memLp_of_bounded hbdd hf_meas.aestronglyMeasurable 2).integrable_sq
  exact (integral_abs_le_sqrt_integral_sq hf_meas.aestronglyMeasurable hf2_int).trans
    (Real.sqrt_le_sqrt (integral_sq_dev_vertexCount_le θ n))

/-! ### Chernoff Concentration Inequalities and Inverse Moment Bounds -/

/-- Multiplicative lower-tail Chernoff bound for $|V_n|$ below half its expected growth:
$\mathbb{P}(|V_n| \le 1 + (1 - \beta)n / 2) \le \exp(-(1 - \beta)n / 8)$. -/
theorem measureReal_vertexCount_le_half_mean (θ : HRNParams) (n : ℕ) :
    (hrnPathLaw θ).real {ω | ((ω n).vertexCount : ℝ) ≤ 1 + (1 - θ.beta) * (n : ℝ) / 2} ≤
      Real.exp (-(1 - θ.beta) * (n : ℝ) / 8) := by
  have hsub : {ω : ℕ → HRNState | ((ω n).vertexCount : ℝ) ≤ 1 + (1 - θ.beta) * (n : ℝ) / 2} ⊆
      {ω : ℕ → HRNState | (((ω n).vertexCount - 1 : ℕ) : ℝ) ≤
        (1 - 1 / 2) * (((oneSubBetaUnit θ : unitInterval) : ℝ) * (n : ℝ))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, coe_oneSubBetaUnit] at hω ⊢
    have hpos : 1 ≤ (ω n).vertexCount := (ω n).vertexCount_pos
    rw [Nat.cast_sub hpos]
    push_cast
    linarith
  refine (measureReal_mono hsub).trans ?_
  have hch := ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
    (hasLaw_vertexCount_sub_one θ n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine hch.trans_eq ?_
  rw [coe_oneSubBetaUnit]
  congr 1
  ring

private theorem measureReal_abs_dev_binomial_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {q : unitInterval} (hX : HasLaw X (ProbabilityTheory.binomial n q) P)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | δ * ((q : ℝ) * (n : ℝ)) ≤ |(X ω : ℝ) - (q : ℝ) * (n : ℝ)|} ≤
      2 * Real.exp (-((q : ℝ) * (n : ℝ)) * δ ^ 2 / 3) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure_iff.mpr inferInstance
  let μ : ℝ := (q : ℝ) * (n : ℝ)
  have hsub : {ω | δ * μ ≤ |(X ω : ℝ) - μ|} ⊆
      {ω | (1 + δ) * μ ≤ (X ω : ℝ)} ∪ {ω | (X ω : ℝ) ≤ (1 - δ) * μ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hup := ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
    hX hδ0 hδ1
  have hlow := ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX hδ0
  have hlow' : P.real {ω | (X ω : ℝ) ≤ (1 - δ) * μ} ≤ Real.exp (-μ * δ ^ 2 / 3) := by
    refine hlow.trans (Real.exp_le_exp.mpr ?_)
    have hμ : 0 ≤ μ := mul_nonneg (unitInterval.nonneg q) (Nat.cast_nonneg n)
    have hsq : 0 ≤ μ * δ ^ 2 := mul_nonneg hμ (sq_nonneg δ)
    linarith
  calc
    P.real {ω | δ * μ ≤ |(X ω : ℝ) - μ|}
      ≤ P.real ({ω | (1 + δ) * μ ≤ (X ω : ℝ)} ∪ {ω | (X ω : ℝ) ≤ (1 - δ) * μ}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | (1 + δ) * μ ≤ (X ω : ℝ)} + P.real {ω | (X ω : ℝ) ≤ (1 - δ) * μ} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-μ * δ ^ 2 / 3) + Real.exp (-μ * δ ^ 2 / 3) := add_le_add hup hlow'
    _ = 2 * Real.exp (-μ * δ ^ 2 / 3) := by ring

/-- Centered binomial Chernoff bound for $|V_n| - 1$ at scale $\sqrt{12(1 - \beta)n \log n}$
whenever $12 \log n \le (1 - \beta) n$. -/
theorem measureReal_abs_dev_vertexCount_sub_one_ge_le (θ : HRNParams) {n : ℕ} (hn : 1 ≤ n)
    (hlog : 12 * Real.log (n : ℝ) ≤ (1 - θ.beta) * (n : ℝ)) :
    (hrnPathLaw θ).real {ω | Real.sqrt (12 * (1 - θ.beta) * (n : ℝ) * Real.log (n : ℝ)) ≤
        |((ω n).vertexCount : ℝ) - 1 - (1 - θ.beta) * (n : ℝ)|} ≤
      2 / (n : ℝ) ^ 4 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine measureReal_le_one.trans ?_
    norm_num
  · have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    let μ : ℝ := (1 - θ.beta) * (n : ℝ)
    have hμ_pos : 0 < μ := by dsimp only [μ]; linarith
    let ε : ℝ := Real.sqrt (12 * μ * Real.log (n : ℝ))
    have hε_nonneg : 0 ≤ ε := Real.sqrt_nonneg _
    let δ : ℝ := ε / μ
    have hδ0 : 0 ≤ δ := div_nonneg hε_nonneg hμ_pos.le
    have hδ_sq : δ ^ 2 = 12 * Real.log (n : ℝ) / μ := by
      dsimp only [δ, ε]
      rw [div_pow, Real.sq_sqrt (by positivity), sq]
      field_simp [hμ_pos.ne']
    have hδ1 : δ ≤ 1 := by
      have hsq1 : δ ^ 2 ≤ 1 := by
        rw [hδ_sq, div_le_one hμ_pos]
        exact hlog
      nlinarith
    have hδμ : δ * μ = ε := div_mul_cancel₀ ε hμ_pos.ne'
    have hsub : {ω : ℕ → HRNState |
          Real.sqrt (12 * (1 - θ.beta) * (n : ℝ) * Real.log (n : ℝ)) ≤
            |((ω n).vertexCount : ℝ) - 1 - (1 - θ.beta) * (n : ℝ)|} ⊆
        {ω : ℕ → HRNState | δ * (((oneSubBetaUnit θ : unitInterval) : ℝ) * (n : ℝ)) ≤
          |(((ω n).vertexCount - 1 : ℕ) : ℝ) -
            ((oneSubBetaUnit θ : unitInterval) : ℝ) * (n : ℝ)|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, coe_oneSubBetaUnit] at hω ⊢
      have hpos : 1 ≤ (ω n).vertexCount := (ω n).vertexCount_pos
      have hvc : (((ω n).vertexCount - 1 : ℕ) : ℝ) = ((ω n).vertexCount : ℝ) - 1 := by
        rw [Nat.cast_sub hpos]; push_cast; ring
      rw [hvc, hδμ]
      simpa only [ε, μ, mul_assoc] using hω
    refine (measureReal_mono hsub).trans ?_
    have hch := measureReal_abs_dev_binomial_ge_le (hasLaw_vertexCount_sub_one θ n) hδ0 hδ1
    rw [coe_oneSubBetaUnit] at hch
    refine hch.trans_eq ?_
    have hexp_arg : -μ * δ ^ 2 / 3 = -(4 : ℝ) * Real.log (n : ℝ) := by
      rw [hδ_sq]
      field_simp [hμ_pos.ne']
      ring
    have hlog4 : (4 : ℝ) * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ (4 : ℕ)) := by
      rw [Real.log_pow]
      norm_num
    change 2 * Real.exp (-μ * δ ^ 2 / 3) = 2 / (n : ℝ) ^ 4
    rw [hexp_arg, show -(4 : ℝ) * Real.log (n : ℝ) = -((4 : ℝ) * Real.log (n : ℝ)) by ring,
      Real.exp_neg, hlog4, Real.exp_log (pow_pos (zero_lt_one.trans hn_gt1) 4), div_eq_mul_inv]

private theorem exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hneg : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
  have hprod := Real.exp_add (1 / 2 : ℝ) (-(1 / 2 : ℝ))
  rw [add_neg_cancel, Real.exp_zero] at hprod
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Unshifted Chernoff tail bound for $||V_n| - (1 - \beta)n|$ at scale
$\sqrt{24(1 - \beta)n \log n}$ whenever $24 \log n \le (1 - \beta) n$. -/
theorem measureReal_abs_dev_vertexCount_ge_sqrt_log (θ : HRNParams) {n : ℕ} (hn : 1 ≤ n)
    (hlog : 24 * Real.log (n : ℝ) ≤ (1 - θ.beta) * (n : ℝ)) :
    (hrnPathLaw θ).real {ω | Real.sqrt (24 * (1 - θ.beta) * (n : ℝ) * Real.log (n : ℝ)) ≤
        |((ω n).vertexCount : ℝ) - (1 - θ.beta) * (n : ℝ)|} ≤
      2 / (n : ℝ) ^ 4 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine measureReal_le_one.trans ?_
    norm_num
  · have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlog2 : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
      (Real.lt_log_iff_exp_lt (by linarith)).mpr (exp_half_lt_two.trans_le hn_ge2)
    have hlog12 : 12 * Real.log (n : ℝ) ≤ (1 - θ.beta) * (n : ℝ) := by linarith
    let A : ℝ := Real.sqrt (12 * (1 - θ.beta) * (n : ℝ) * Real.log (n : ℝ))
    have hA_sq : A ^ 2 = 12 * (1 - θ.beta) * (n : ℝ) * Real.log (n : ℝ) :=
      Real.sq_sqrt (by have := θ.one_sub_beta_nonneg; positivity)
    have hA_ge : 4 ≤ A := by
      have hsq : 16 ≤ A ^ 2 := by
        rw [hA_sq]
        have h1 : 12 * Real.log (n : ℝ) ≤ (1 - θ.beta) * (n : ℝ) := hlog12
        nlinarith
      nlinarith [Real.sqrt_nonneg (12 * (1 - θ.beta) * (n : ℝ) * Real.log (n : ℝ))]
    have hsqrt24 : Real.sqrt (24 * (1 - θ.beta) * (n : ℝ) * Real.log (n : ℝ)) =
        Real.sqrt 2 * A := by
      dsimp only [A]
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1
      ring
    have hsub : {ω : ℕ → HRNState |
          Real.sqrt (24 * (1 - θ.beta) * (n : ℝ) * Real.log (n : ℝ)) ≤
            |((ω n).vertexCount : ℝ) - (1 - θ.beta) * (n : ℝ)|} ⊆
        {ω : ℕ → HRNState | A ≤ |((ω n).vertexCount : ℝ) - 1 - (1 - θ.beta) * (n : ℝ)|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hsqrt24] at hω
      have htri : |((ω n).vertexCount : ℝ) - (1 - θ.beta) * (n : ℝ)| ≤
          |((ω n).vertexCount : ℝ) - 1 - (1 - θ.beta) * (n : ℝ)| + 1 := by
        have hrew : ((ω n).vertexCount : ℝ) - (1 - θ.beta) * (n : ℝ) =
            (((ω n).vertexCount : ℝ) - 1 - (1 - θ.beta) * (n : ℝ)) + 1 := by ring
        rw [hrew]
        exact (abs_add_le _ _).trans (by norm_num)
      have hrt2 : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith
    exact (measureReal_mono hsub).trans (measureReal_abs_dev_vertexCount_sub_one_ge_le θ hn hlog12)

/-- Unconditional polynomial-tail Chernoff bound for $|V_n|$ around $(1 - \beta)(n + 1)$,
holding for all parameter tuples $\bm{\theta}$ and all $n \ge 0$. -/
theorem measureReal_abs_dev_vertexCount_ge_le (θ : HRNParams) (n : ℕ) :
    (hrnPathLaw θ).real {ω | Real.sqrt (24 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) ≤
        |((ω n).vertexCount : ℝ) - (1 - θ.beta) * ((n : ℝ) + 1)|} ≤
      2 / ((n : ℝ) + 2) ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hlog2_0 : (1 / 2 : ℝ) < Real.log 2 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr exp_half_lt_two
    have hgt1 : (1 : ℝ) < Real.sqrt (24 * Real.log 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hnull : (hrnPathLaw θ)
        {ω : ℕ → HRNState | Real.sqrt (24 * (((0 : ℕ) : ℝ) + 1) * Real.log (((0 : ℕ) : ℝ) + 2)) ≤
          |((ω 0).vertexCount : ℝ) - (1 - θ.beta) * (((0 : ℕ) : ℝ) + 1)|} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp (ae_vertexCount_zero θ))
      simp only [Set.mem_ofPred_eq, Nat.cast_zero, zero_add, mul_one] at hω ⊢
      intro h0
      rw [h0, Nat.cast_one] at hω
      have habs : |(1 : ℝ) - (1 - θ.beta)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [θ.beta_nonneg, θ.beta_le_one]
      linarith
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    positivity
  · let q : ℝ := 1 - θ.beta
    let B : ℝ := Real.sqrt (12 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2))
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hlog2 : (1 / 2 : ℝ) < Real.log ((n : ℝ) + 2) :=
      (Real.lt_log_iff_exp_lt (by linarith)).mpr (exp_half_lt_two.trans_le (by linarith))
    have hB_sq : B ^ 2 = 12 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2) :=
      Real.sq_sqrt (by positivity)
    have hB_ge : 3 ≤ B := by
      have hsq : 9 ≤ B ^ 2 := by rw [hB_sq]; nlinarith
      nlinarith [Real.sqrt_nonneg (12 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2))]
    have hsqrt24 : Real.sqrt (24 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) = Real.sqrt 2 * B := by
      dsimp only [B]
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1
      ring
    have hsub_ae : ∀ᵐ ω ∂(hrnPathLaw θ),
        ω ∈ {ω | Real.sqrt (24 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) ≤
          |((ω n).vertexCount : ℝ) - (1 - θ.beta) * ((n : ℝ) + 1)|} →
        ω ∈ {ω | B ≤ |∑ i ∈ Finset.range n, ((vertexInc i ω : ℝ) - q)|} := by
      filter_upwards [ae_vertexCount_sub_one_eq_sum θ n] with ω hnat hmem
      change Real.sqrt (24 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) ≤
        |((ω n).vertexCount : ℝ) - (1 - θ.beta) * ((n : ℝ) + 1)| at hmem
      rw [hsqrt24] at hmem
      have htele : ∑ i ∈ Finset.range n, (vertexInc i ω : ℝ) =
          ((ω n).vertexCount : ℝ) - 1 := by
        rw [← Nat.cast_sum, ← hnat, Nat.cast_sub (ω n).vertexCount_pos]
        push_cast
        ring
      have hsum_eq : ∑ i ∈ Finset.range n, ((vertexInc i ω : ℝ) - q) =
          ((ω n).vertexCount : ℝ) - 1 - q * (n : ℝ) := by
        rw [Finset.sum_sub_distrib, htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      rw [hsum_eq]
      have htri : |((ω n).vertexCount : ℝ) - q * ((n : ℝ) + 1)| ≤
          |((ω n).vertexCount : ℝ) - 1 - q * (n : ℝ)| + 1 := by
        have hrew : ((ω n).vertexCount : ℝ) - q * ((n : ℝ) + 1) =
            (((ω n).vertexCount : ℝ) - 1 - q * (n : ℝ)) + (1 - q) := by ring
        have h1q : |1 - q| ≤ 1 := by
          dsimp only [q]
          rw [abs_le]
          constructor <;> linarith [θ.beta_nonneg, θ.beta_le_one]
        rw [hrew]
        exact (abs_add_le _ _).trans (by linarith)
      have hrt2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hmul : (7 / 5 : ℝ) * B ≤ Real.sqrt 2 * B :=
        mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg _)
      change |((ω n).vertexCount : ℝ) - (1 - θ.beta) * ((n : ℝ) + 1)| ≤
        |((ω n).vertexCount : ℝ) - 1 - (1 - θ.beta) * (n : ℝ)| + 1 at htri
      change B ≤ |((ω n).vertexCount : ℝ) - 1 - (1 - θ.beta) * (n : ℝ)|
      linarith
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans ?_
    let Y : ℕ → (ℕ → HRNState) → ℝ := fun i ω => (vertexInc i ω : ℝ) - q
    have hY_indep : iIndepFun Y (hrnPathLaw θ) :=
      (iIndepFun_vertexInc θ).comp (fun _ (k : ℕ) => (k : ℝ) - q)
        (fun _ => Measurable.of_discrete)
    have hY_subG : ∀ i < n, HasSubgaussianMGF (Y i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) (hrnPathLaw θ) := by
      intro i _
      have hinc_meas : Measurable (fun ω : ℕ → HRNState => (vertexInc i ω : ℝ)) :=
        (Measurable.of_discrete (f := Nat.cast (R := ℝ))).comp (measurable_vertexInc i)
      have hinc_01 : ∀ᵐ ω ∂(hrnPathLaw θ), (vertexInc i ω : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        filter_upwards [ae_vertexCount_succ_eq θ i] with ω hstep
        refine ⟨Nat.cast_nonneg _, ?_⟩
        have hle1 : vertexInc i ω ≤ 1 := by
          rw [vertexInc_apply]
          rcases hstep with hsame | hinc <;> omega
        exact_mod_cast hle1
      have hinc_mean : (hrnPathLaw θ)[fun ω : ℕ → HRNState => (vertexInc i ω : ℝ)] = q := by
        have hcast : HasLaw (fun ω : ℕ → HRNState => (vertexInc i ω : ℝ))
            Ber((1 : ℝ), 0, oneSubBetaUnit θ) (hrnPathLaw θ) :=
          (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure (oneSubBetaUnit θ)).fun_comp
            (hasLaw_vertexInc θ i)
        rw [TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hcast, coe_oneSubBetaUnit]
      have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hinc_meas.aemeasurable hinc_01
      simpa only [Y, hinc_mean] using hsg
    have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
    have hup := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hY_indep hY_subG hB_nonneg
    have hlow := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
      (X := fun i ω => -Y i ω)
      (hY_indep.comp (fun _ x => -x) (fun _ => measurable_neg))
      (fun i hi => (hY_subG i hi).neg) hB_nonneg
    have hunion : {ω : ℕ → HRNState | B ≤ |∑ i ∈ Finset.range n, Y i ω|} ⊆
        {ω : ℕ → HRNState | B ≤ ∑ i ∈ Finset.range n, Y i ω} ∪
        {ω : ℕ → HRNState | B ≤ ∑ i ∈ Finset.range n, (-Y i ω)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib] at hω ⊢
      rcases le_abs.mp hω with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by linarith)
    have hc_val : (2 : ℝ) * (n : ℝ) * (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (n : ℝ) / 2 := by
      simp
      ring
    have hexp_le : Real.exp (-B ^ 2 / (2 * (n : ℝ) * (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ))) ≤
        1 / ((n : ℝ) + 2) ^ 4 := by
      rw [hc_val, hB_sq]
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hn1_ge : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hdiv_ge : (1 : ℝ) ≤ ((n : ℝ) + 1) / (n : ℝ) := (one_le_div hn_pos_r).mpr hn1_ge
      have harg : -(12 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) / ((n : ℝ) / 2) ≤
          -(4 : ℝ) * Real.log ((n : ℝ) + 2) := by
        have halg : -(12 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) / ((n : ℝ) / 2) =
            -24 * (((n : ℝ) + 1) / (n : ℝ)) * Real.log ((n : ℝ) + 2) := by ring
        rw [halg]
        nlinarith
      have hlog4 : (4 : ℝ) * Real.log ((n : ℝ) + 2) = Real.log (((n : ℝ) + 2) ^ (4 : ℕ)) := by
        rw [Real.log_pow]
        norm_num
      calc
        Real.exp (-(12 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) / ((n : ℝ) / 2))
          ≤ Real.exp (-(4 : ℝ) * Real.log ((n : ℝ) + 2)) := Real.exp_le_exp.mpr harg
        _ = 1 / ((n : ℝ) + 2) ^ 4 := by
          rw [show -(4 : ℝ) * Real.log ((n : ℝ) + 2) = -((4 : ℝ) * Real.log ((n : ℝ) + 2)) by ring,
            Real.exp_neg, hlog4, Real.exp_log (pow_pos (by linarith) 4), one_div]
    calc
      ((hrnPathLaw θ) {ω : ℕ → HRNState | B ≤ |∑ i ∈ Finset.range n, Y i ω|}).toReal
        = (hrnPathLaw θ).real {ω : ℕ → HRNState | B ≤ |∑ i ∈ Finset.range n, Y i ω|} := rfl
      _ ≤ (hrnPathLaw θ).real ({ω : ℕ → HRNState | B ≤ ∑ i ∈ Finset.range n, Y i ω} ∪
            {ω : ℕ → HRNState | B ≤ ∑ i ∈ Finset.range n, (-Y i ω)}) := measureReal_mono hunion
      _ ≤ (hrnPathLaw θ).real {ω : ℕ → HRNState | B ≤ ∑ i ∈ Finset.range n, Y i ω} +
            (hrnPathLaw θ).real {ω : ℕ → HRNState | B ≤ ∑ i ∈ Finset.range n, (-Y i ω)} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-B ^ 2 / (2 * (n : ℝ) * (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ))) +
            Real.exp (-B ^ 2 / (2 * (n : ℝ) * (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ))) :=
          add_le_add hup hlow
      _ ≤ 1 / ((n : ℝ) + 2) ^ 4 + 1 / ((n : ℝ) + 2) ^ 4 := add_le_add hexp_le hexp_le
      _ = 2 / ((n : ℝ) + 2) ^ 4 := by ring

/-- Early-time birth-window Chernoff bound: for $i \ge 3$ and $(1 - \beta)(t + 1) \le (i - 1)/4$,
$\mathbb{P}(|V_t| = i - 1) \le \exp(-\frac{3}{16}(i - 2))$. -/
theorem measureReal_vertexCount_eq_sub_one_le_exp (θ : HRNParams) (hβ : θ.beta < 1) {i t : ℕ}
    (hi : 3 ≤ i) (ht : (1 - θ.beta) * ((t : ℝ) + 1) ≤ ((i : ℝ) - 1) / 4) :
    (hrnPathLaw θ).real {ω | (ω t).vertexCount = i - 1} ≤
      Real.exp (-(3 / 16 : ℝ) * ((i : ℝ) - 2)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have hnull : (hrnPathLaw θ) {ω | (ω 0).vertexCount = i - 1} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp (ae_vertexCount_zero θ))
      simp only [Set.mem_ofPred_eq] at hω ⊢
      omega
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · have hq_pos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
    have ht_pos_r : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
    let μ : ℝ := (1 - θ.beta) * (t : ℝ)
    have hμ_pos : 0 < μ := mul_pos hq_pos ht_pos_r
    let m : ℝ := (i : ℝ) - 2
    have hi_r : (3 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hm_ge1 : 1 ≤ m := by dsimp only [m]; linarith
    have hμ_le_half : μ ≤ m / 2 := by
      have h1 : μ ≤ (1 - θ.beta) * ((t : ℝ) + 1) := by dsimp only [μ]; nlinarith
      have h2 : ((i : ℝ) - 1) / 4 ≤ m / 2 := by dsimp only [m]; linarith
      linarith
    let δ : ℝ := m / μ - 1
    have hδ_ge1 : 1 ≤ δ := by
      have hdiv : 2 ≤ m / μ := (le_div_iff₀ hμ_pos).mpr (by linarith)
      dsimp only [δ]; linarith
    have hδ_nonneg : 0 ≤ δ := by linarith
    have h1δμ : (1 + δ) * μ = m := by
      dsimp only [δ]
      field_simp [hμ_pos.ne']
      ring
    have hsub : {ω : ℕ → HRNState | (ω t).vertexCount = i - 1} ⊆
        {ω : ℕ → HRNState | (1 + δ) * (((oneSubBetaUnit θ : unitInterval) : ℝ) * (t : ℝ)) ≤
          (((ω t).vertexCount - 1 : ℕ) : ℝ)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, coe_oneSubBetaUnit] at hω ⊢
      change (1 + δ) * μ ≤ (((ω t).vertexCount - 1 : ℕ) : ℝ)
      rw [h1δμ]
      have hpos : 1 ≤ (ω t).vertexCount := (ω t).vertexCount_pos
      rw [Nat.cast_sub hpos, hω, Nat.cast_sub (by omega : 1 ≤ i)]
      simp only [Nat.cast_one]
      dsimp only [m]
      linarith
    refine (measureReal_mono hsub).trans ?_
    have hch := ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial
      (hasLaw_vertexCount_sub_one θ t) hδ_nonneg
    rw [coe_oneSubBetaUnit] at hch
    have hden_pos : 0 < 2 + 2 * δ / 3 := by linarith
    have hden_le : 2 + 2 * δ / 3 ≤ (8 / 3 : ℝ) * δ := by linarith
    have hμδ_eq : μ * δ = m - μ := by
      dsimp only [δ]
      field_simp [hμ_pos.ne']
    have hμδ_ge : m / 2 ≤ μ * δ := by linarith
    have hfrac : (3 / 16 : ℝ) * m ≤ μ * δ ^ 2 / (2 + 2 * δ / 3) := by
      have h1 : μ * δ ^ 2 / ((8 / 3 : ℝ) * δ) ≤ μ * δ ^ 2 / (2 + 2 * δ / 3) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have h2 : μ * δ ^ 2 / ((8 / 3 : ℝ) * δ) = (3 / 8 : ℝ) * (μ * δ) := by
        field_simp [hδ_ge1]
      linarith
    have hexp_le : Real.exp (-((1 - θ.beta) * (t : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3)) ≤
        Real.exp (-(3 / 16 : ℝ) * ((i : ℝ) - 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hneg : -μ * δ ^ 2 / (2 + 2 * δ / 3) = -(μ * δ ^ 2 / (2 + 2 * δ / 3)) := by ring
      change -μ * δ ^ 2 / (2 + 2 * δ / 3) ≤ -(3 / 16 : ℝ) * m
      rw [hneg]
      linarith
    exact hch.trans hexp_le

/-- Inverse second-moment bound for $|V_n|$: for $\beta < 1$, there exists $C > 0$ such that
$\mathbb{E}[|V_n|^{-2}] \le C (n + 1)^{-2}$ for all $n \ge 0$. -/
theorem exists_const_integral_inv_vertexCount_sq_le (θ : HRNParams) (hβ : θ.beta < 1) :
    ∃ C > 0, ∀ n : ℕ,
      ∫ ω, (((ω n).vertexCount : ℝ)⁻¹) ^ 2 ∂(hrnPathLaw θ) ≤ C / ((n : ℝ) + 1) ^ 2 := by
  let q : ℝ := 1 - θ.beta
  have hq_pos : 0 < q := θ.one_sub_beta_pos hβ
  have hq_le1 : q ≤ 1 := by dsimp only [q]; linarith [θ.beta_nonneg]
  refine ⟨260 / q ^ 2, by positivity, fun n => ?_⟩
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  let f : (ℕ → HRNState) → ℝ := fun ω => (((ω n).vertexCount : ℝ)⁻¹) ^ 2
  have hf_meas : Measurable f :=
    measurable_state_eval (fun s : HRNState => ((s.vertexCount : ℝ)⁻¹) ^ 2) n
  have hf_le1 : ∀ ω : ℕ → HRNState, f ω ≤ 1 := by
    intro ω
    have h1 : (1 : ℝ) ≤ (ω n).vertexCount := by exact_mod_cast (ω n).vertexCount_pos
    have hinv : ((ω n).vertexCount : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    dsimp only [f]
    nlinarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (ω n).vertexCount)]
  have hf_nonneg : ∀ ω : ℕ → HRNState, 0 ≤ f ω := fun ω => sq_nonneg _
  have hf_int : Integrable f (hrnPathLaw θ) :=
    (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hf_nonneg ω)]; exact hf_le1 ω)
  let E : Set (ℕ → HRNState) := {ω | ((ω n).vertexCount : ℝ) ≤ 1 + q * (n : ℝ) / 2}
  have hE_meas : MeasurableSet E :=
    measurableSet_Iic.preimage (measurable_state_eval (fun s : HRNState => (s.vertexCount : ℝ)) n)
  rw [← integral_add_compl hE_meas hf_int]
  have h_on_E : ∫ ω in E, f ω ∂(hrnPathLaw θ) ≤ (hrnPathLaw θ).real E := by
    have h1 : ∫ ω in E, f ω ∂(hrnPathLaw θ) ≤ ∫ _ in E, (1 : ℝ) ∂(hrnPathLaw θ) :=
      setIntegral_mono_on hf_int.integrableOn (integrableOn_const (measure_ne_top _ _)) hE_meas
        (fun ω _ => hf_le1 ω)
    simpa [measureReal_def] using h1
  have hE_prob : (hrnPathLaw θ).real E ≤ Real.exp (-q * (n : ℝ) / 8) :=
    measureReal_vertexCount_le_half_mean θ n
  have hexp_bound : Real.exp (-q * (n : ℝ) / 8) ≤ (256 / q ^ 2) / ((n : ℝ) + 1) ^ 2 := by
    have hlin : (q / 16) * ((n : ℝ) + 1) ≤ Real.exp (q * (n : ℝ) / 16) := by
      have h1 : (q / 16) * ((n : ℝ) + 1) ≤ 1 + q * (n : ℝ) / 16 := by nlinarith
      exact h1.trans (by linarith [Real.add_one_le_exp (q * (n : ℝ) / 16)])
    have hsq : ((q / 16) * ((n : ℝ) + 1)) ^ 2 ≤ Real.exp (q * (n : ℝ) / 8) := by
      calc
        ((q / 16) * ((n : ℝ) + 1)) ^ 2 ≤ (Real.exp (q * (n : ℝ) / 16)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlin 2
        _ = Real.exp (q * (n : ℝ) / 8) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hprod := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-q * (n : ℝ) / 8)).le
    rw [← Real.exp_add, show q * (n : ℝ) / 8 + -q * (n : ℝ) / 8 = 0 by ring, Real.exp_zero] at hprod
    rw [le_div_iff₀ (pow_pos hn1_pos 2)]
    calc
      Real.exp (-q * (n : ℝ) / 8) * ((n : ℝ) + 1) ^ 2
        = (256 / q ^ 2) * (((q / 16) * ((n : ℝ) + 1)) ^ 2 * Real.exp (-q * (n : ℝ) / 8)) := by
          field_simp [hq_pos.ne']
          ring
      _ ≤ (256 / q ^ 2) * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 256 / q ^ 2 := mul_one _
  have h_on_Ec : ∫ ω in Eᶜ, f ω ∂(hrnPathLaw θ) ≤ (4 / q ^ 2) / ((n : ℝ) + 1) ^ 2 := by
    let M : ℝ := (4 / q ^ 2) / ((n : ℝ) + 1) ^ 2
    have hM_nonneg : 0 ≤ M := by positivity
    have hpt : ∀ ω ∈ Eᶜ, f ω ≤ M := by
      intro ω hω
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      have hlow : (q / 2) * ((n : ℝ) + 1) ≤ ((ω n).vertexCount : ℝ) := by nlinarith
      have hlow_pos : 0 < (q / 2) * ((n : ℝ) + 1) := by positivity
      have hinv : ((ω n).vertexCount : ℝ)⁻¹ ≤ ((q / 2) * ((n : ℝ) + 1))⁻¹ :=
        inv_anti₀ hlow_pos hlow
      dsimp only [f, M]
      calc
        (((ω n).vertexCount : ℝ)⁻¹) ^ 2 ≤ (((q / 2) * ((n : ℝ) + 1))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (ω n).vertexCount)) hinv 2
        _ = (4 / q ^ 2) / ((n : ℝ) + 1) ^ 2 := by
          field_simp [hq_pos.ne', hn1_pos.ne']
          ring
    have h1 : ∫ ω in Eᶜ, f ω ∂(hrnPathLaw θ) ≤ ∫ _ in Eᶜ, M ∂(hrnPathLaw θ) :=
      setIntegral_mono_on hf_int.integrableOn (integrableOn_const (measure_ne_top _ _))
        hE_meas.compl hpt
    have h2 : ∫ _ in Eᶜ, M ∂(hrnPathLaw θ) = (hrnPathLaw θ).real Eᶜ * M := by
      simp [measureReal_def]
    calc
      ∫ ω in Eᶜ, f ω ∂(hrnPathLaw θ) ≤ (hrnPathLaw θ).real Eᶜ * M := h1.trans_eq h2
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right measureReal_le_one hM_nonneg
      _ = M := one_mul M
  calc
    (∫ ω in E, f ω ∂(hrnPathLaw θ)) + ∫ ω in Eᶜ, f ω ∂(hrnPathLaw θ)
      ≤ (256 / q ^ 2) / ((n : ℝ) + 1) ^ 2 + (4 / q ^ 2) / ((n : ℝ) + 1) ^ 2 :=
        add_le_add (h_on_E.trans (hE_prob.trans hexp_bound)) h_on_Ec
    _ = (260 / q ^ 2) / ((n : ℝ) + 1) ^ 2 := by ring

/-- Inverse first-moment bound for $|V_n|$: for $\beta < 1$, there exists $C > 0$ such that
$\mathbb{E}[|V_n|^{-1}] \le C (n + 1)^{-1}$ for all $n \ge 0$. -/
theorem exists_const_integral_inv_vertexCount_le (θ : HRNParams) (hβ : θ.beta < 1) :
    ∃ C > 0, ∀ n : ℕ,
      ∫ ω, ((ω n).vertexCount : ℝ)⁻¹ ∂(hrnPathLaw θ) ≤ C / ((n : ℝ) + 1) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_integral_inv_vertexCount_sq_le θ hβ
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC_pos, fun n => ?_⟩
  let g : (ℕ → HRNState) → ℝ := fun ω => ((ω n).vertexCount : ℝ)⁻¹
  have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω => inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _)
  have hg_meas : Measurable g :=
    measurable_state_eval (fun s : HRNState => (s.vertexCount : ℝ)⁻¹) n
  have hg2_int : Integrable (fun ω => g ω ^ 2) (hrnPathLaw θ) := by
    refine (integrable_const (1 : ℝ)).mono' (hg_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with ω
    have h1 : (1 : ℝ) ≤ (ω n).vertexCount := by exact_mod_cast (ω n).vertexCount_pos
    have hinv : g ω ≤ 1 := inv_le_one_of_one_le₀ h1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hg_nonneg ω]
  have habs_eq : (fun ω => |g ω|) = g := funext fun ω => abs_of_nonneg (hg_nonneg ω)
  have hcs := integral_abs_le_sqrt_integral_sq hg_meas.aestronglyMeasurable hg2_int
  rw [habs_eq] at hcs
  have hn1_nonneg : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  calc
    ∫ ω, g ω ∂(hrnPathLaw θ) ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂(hrnPathLaw θ)) := hcs
    _ ≤ Real.sqrt (C / ((n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (hC n)
    _ = Real.sqrt C / ((n : ℝ) + 1) := by
      rw [Real.sqrt_div hC_pos.le, Real.sqrt_sq hn1_nonneg]

/-! ### Almost Sure Asymptotics of the Vertex Count -/

private theorem tendsto_sqrt_log_div_add_one :
    Tendsto (fun n : ℕ =>
      Real.sqrt (24 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) / ((n : ℝ) + 1))
      atTop (nhds 0) := by
  have hrew : (fun n : ℕ =>
        Real.sqrt (24 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) / ((n : ℝ) + 1)) =
      fun n : ℕ => Real.sqrt (24 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
    funext n
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    calc
      Real.sqrt (24 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) / ((n : ℝ) + 1)
        = Real.sqrt (24 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) /
            Real.sqrt (((n : ℝ) + 1) ^ 2) := by rw [Real.sqrt_sq hn1_pos.le]
      _ = Real.sqrt (24 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2) :=
          (Real.sqrt_div (by positivity) _).symm
      _ = Real.sqrt (24 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
          congr 1; field_simp [hn1_pos.ne']
  rw [hrew]
  have hinner : Tendsto (fun n : ℕ => 24 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1))
      atTop (nhds 0) := by
    have hupper : Tendsto (fun n : ℕ => (48 * Real.sqrt 2) / Real.sqrt ((n : ℝ) + 1))
        atTop (nhds 0) := by
      have hsqrt_atTop : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.div_atTop hsqrt_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      hupper ?_ ?_
    · filter_upwards with n
      have hlog : 0 ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
      let u : ℝ := Real.sqrt ((n : ℝ) + 2)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr hn2_pos
      have hu_sq : u ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt hn2_pos.le
      have hlog_le : Real.log ((n : ℝ) + 2) ≤ 2 * u := by
        rw [← hu_sq, Real.log_pow]
        push_cast
        linarith [Real.log_le_sub_one_of_pos hu_pos]
      have hu_le : u ≤ Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) := by
        dsimp only [u]
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsq_n1 : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
        Real.mul_self_sqrt hn1_pos.le
      rw [div_le_div_iff₀ hn1_pos (Real.sqrt_pos.mpr hn1_pos)]
      calc
        24 * Real.log ((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 1)
          ≤ 24 * (2 * u) * Real.sqrt ((n : ℝ) + 1) := by gcongr
        _ ≤ 24 * (2 * (Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1))) * Real.sqrt ((n : ℝ) + 1) := by
          gcongr
        _ = 48 * Real.sqrt 2 * (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by ring
        _ = 48 * Real.sqrt 2 * ((n : ℝ) + 1) := by rw [hsq_n1]
  have hcomp : Tendsto ((fun x : ℝ => Real.sqrt x) ∘
      fun n : ℕ => 24 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (nhds 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hinner)
  exact hcomp

/-- Strong law scaling for the vertex count: $|V_n| / (n + 1) \to 1 - \beta$ almost surely
under `hrnPathLaw θ`. -/
theorem ae_tendsto_vertexCount_div (θ : HRNParams) :
    ∀ᵐ ω ∂(hrnPathLaw θ),
      Tendsto (fun n : ℕ => ((ω n).vertexCount : ℝ) / ((n : ℝ) + 1))
        atTop (nhds (1 - θ.beta)) := by
  let B : ℕ → Set (ℕ → HRNState) := fun n =>
    {ω | Real.sqrt (24 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) ≤
      |((ω n).vertexCount : ℝ) - (1 - θ.beta) * ((n : ℝ) + 1)|}
  have hsum_real : Summable (fun n : ℕ => 2 / ((n : ℝ) + 2) ^ 4) := by
    have h4 : Summable (fun k : ℕ => ((k : ℝ) ^ 4)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have hshift : Summable (fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ 4)⁻¹) :=
      (summable_nat_add_iff 2).mpr h4
    simpa [div_eq_mul_inv, Nat.cast_add] using hshift.mul_left 2
  have hsum_meas : (∑' n : ℕ, (hrnPathLaw θ) (B n)) ≠ ⊤ := by
    have hle : (fun n : ℕ => (hrnPathLaw θ) (B n)) ≤
        fun n : ℕ => ENNReal.ofReal (2 / ((n : ℝ) + 2) ^ 4) := by
      intro n
      dsimp only
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (measureReal_abs_dev_vertexCount_ge_le θ n)
    exact ne_top_of_le_ne_top hsum_real.tsum_ofReal_ne_top (tsum_le_tsum hle)
  filter_upwards [ae_eventually_notMem hsum_meas] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
    tendsto_sqrt_log_div_add_one (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hω] with n hn
  simp only [B, Set.mem_ofPred_eq, not_le] at hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs]
  have habs_eq : |((ω n).vertexCount : ℝ) / ((n : ℝ) + 1) - (1 - θ.beta)| =
      |((ω n).vertexCount : ℝ) - (1 - θ.beta) * ((n : ℝ) + 1)| / ((n : ℝ) + 1) := by
    have hsub : ((ω n).vertexCount : ℝ) / ((n : ℝ) + 1) - (1 - θ.beta) =
        (((ω n).vertexCount : ℝ) - (1 - θ.beta) * ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
      field_simp [hn1_pos.ne']
    rw [hsub, abs_div, abs_of_pos hn1_pos]
  rw [habs_eq]
  exact div_le_div_of_nonneg_right hn.le hn1_pos.le

/-- Reciprocal scaling limit: $(n + 1) / |V_n| \to (1 - \beta)^{-1}$ almost surely whenever
$\beta < 1$. -/
theorem ae_tendsto_natCast_div_vertexCount (θ : HRNParams) (hβ : θ.beta < 1) :
    ∀ᵐ ω ∂(hrnPathLaw θ),
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((ω n).vertexCount : ℝ))
        atTop (nhds ((1 - θ.beta)⁻¹)) := by
  have hne : 1 - θ.beta ≠ 0 := (θ.one_sub_beta_pos hβ).ne'
  filter_upwards [ae_tendsto_vertexCount_div θ] with ω hω
  have hinv := hω.inv₀ hne
  simpa only [inv_div] using hinv

/-- Almost-sure divergence of the vertex count: $|V_n| \to \infty$ as $n \to \infty$ whenever
$\beta < 1$. -/
theorem ae_tendsto_vertexCount_atTop (θ : HRNParams) (hβ : θ.beta < 1) :
    ∀ᵐ ω ∂(hrnPathLaw θ),
      Tendsto (fun n : ℕ => (ω n).vertexCount) atTop atTop := by
  have hpos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  let c : ℝ := (1 - θ.beta) / 2
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < 1 - θ.beta := by dsimp only [c]; linarith
  filter_upwards [ae_tendsto_vertexCount_div θ] with ω hω
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  have hlin : Tendsto (fun n : ℕ => c * ((n : ℝ) + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [hω.eventually (lt_mem_nhds hc_lt)] with n hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact (le_div_iff₀ hn1_pos).mp hn.le

/-! ### Vertex Creation Stopping Times $S_i$ and Expected Occupation Time -/

private noncomputable def birthTimeTop (i : ℕ) (ω : ℕ → HRNState) : WithTop ℕ :=
  MeasureTheory.hittingAfter (fun (n : ℕ) (ω : ℕ → HRNState) => ω n)
    {s : HRNState | s.vertexCount = i} 0 ω

/-- Vertex creation stopping time $S_i = \inf\{n \ge 0 : |V_n| = i\} \in \mathbb{N}_\infty$,
returning $\top$ if vertex count $i$ is never reached. -/
noncomputable def birthTime (i : ℕ) (ω : ℕ → HRNState) : ℕ∞ :=
  birthTimeTop i ω

/-- `birthTime i ω` coincides with the extended-natural infimum
$\inf\{(n : \mathbb{N}_\infty) : |V_n(\omega)| = i\}$. -/
theorem birthTime_eq_sInf (i : ℕ) (ω : ℕ → HRNState) :
    birthTime i ω = sInf ((↑) '' {n : ℕ | (ω n).vertexCount = i}) := by
  classical
  by_cases hex : ∃ n : ℕ, (ω n).vertexCount = i
  · let m : ℕ := sInf {n : ℕ | (ω n).vertexCount = i}
    have htop : birthTimeTop i ω = (m : WithTop ℕ) := by
      rw [birthTimeTop, MeasureTheory.hittingAfter_def]
      simp only [zero_le, true_and, Set.mem_ofPred_eq, hex, ↓reduceIte]; rfl
    rw [birthTime, htop]
    refine le_antisymm (le_sInf ?_) (sInf_le ⟨m, Nat.sInf_mem hex, rfl⟩)
    rintro _ ⟨k, hk, rfl⟩
    exact Nat.cast_le.mpr (Nat.sInf_le hk)
  · have htop : birthTimeTop i ω = ⊤ := by
      rw [birthTimeTop, MeasureTheory.hittingAfter_def]
      simp only [zero_le, true_and, Set.mem_ofPred_eq, hex, ↓reduceIte]
    have henat : birthTime i ω = (⊤ : ℕ∞) := htop
    rw [henat]
    symm
    rw [sInf_eq_top]
    rintro _ ⟨k, hk, rfl⟩
    exact False.elim (hex ⟨k, hk⟩)

/-- For every $i \ge 0$, $S_i$ is a stopping time with respect to the natural filtration
`MeasureTheory.Filtration.piLE`. -/
theorem isStoppingTime_birthTime (i : ℕ) :
    MeasureTheory.IsStoppingTime
      (MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)) (birthTime i) :=
  (MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ => HRNState)).isStoppingTime_hittingAfter
    (Set.to_countable _).measurableSet

/-- For every $i \ge 0$ and $k \ge 0$, the shifted time $S_i + k$ is a stopping time with
respect to `MeasureTheory.Filtration.piLE`. -/
theorem isStoppingTime_birthTime_add (i k : ℕ) :
    MeasureTheory.IsStoppingTime
      (MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState))
      (fun ω => birthTime i ω + (k : ℕ∞)) := by
  intro n
  change MeasurableSet[MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState) n]
    {ω : ℕ → HRNState | birthTime i ω + (k : ℕ∞) ≤ (n : ℕ∞)}
  by_cases hkn : k ≤ n
  · have hset : {ω : ℕ → HRNState | birthTime i ω + (k : ℕ∞) ≤ (n : ℕ∞)} =
        {ω : ℕ → HRNState | birthTime i ω ≤ ((n - k : ℕ) : ℕ∞)} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      cases h : birthTime i ω with
      | top => simp
      | coe m => norm_cast; omega
    rw [hset]
    exact (MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)).mono (Nat.sub_le n k) _
      ((isStoppingTime_birthTime i).measurableSet_le (n - k))
  · have hemp : {ω : ℕ → HRNState | birthTime i ω + (k : ℕ∞) ≤ (n : ℕ∞)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      cases h : birthTime i ω with
      | top => simp
      | coe m => norm_cast; omega
    rw [hemp]
    exact @MeasurableSet.empty _ (MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState) n)

private theorem exists_vertexCount_eq_of_le {ω : ℕ → HRNState} (h0 : (ω 0).vertexCount = 1)
    (hstep : ∀ n : ℕ, (ω (n + 1)).vertexCount = (ω n).vertexCount ∨
      (ω (n + 1)).vertexCount = (ω n).vertexCount + 1)
    {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ (ω n).vertexCount) :
    ∃ m ≤ n, (ω m).vertexCount = i := by
  induction n with
  | zero => rw [h0] at hin; exact ⟨0, le_rfl, by rw [h0]; omega⟩
  | succ k ih =>
    rcases hstep k with hsame | hinc
    · obtain ⟨m, hm, hvm⟩ := ih (hsame ▸ hin)
      exact ⟨m, hm.trans (Nat.le_succ k), hvm⟩
    · by_cases hik : i ≤ (ω k).vertexCount
      · obtain ⟨m, hm, hvm⟩ := ih hik
        exact ⟨m, hm.trans (Nat.le_succ k), hvm⟩
      · exact ⟨k + 1, le_rfl, by omega⟩

private theorem birthTime_le_iff_of_traj {ω : ℕ → HRNState} (h0 : (ω 0).vertexCount = 1)
    (hstep : ∀ n : ℕ, (ω (n + 1)).vertexCount = (ω n).vertexCount ∨
      (ω (n + 1)).vertexCount = (ω n).vertexCount + 1)
    (hmono : ∀ {m n : ℕ}, m ≤ n → (ω m).vertexCount ≤ (ω n).vertexCount)
    {i t : ℕ} (hi : 1 ≤ i) :
    birthTime i ω ≤ (t : ℕ∞) ↔ i ≤ (ω t).vertexCount := by
  change birthTimeTop i ω ≤ WithTop.some t ↔ i ≤ (ω t).vertexCount
  rw [birthTimeTop, MeasureTheory.hittingAfter_le_iff]
  simp only [Set.mem_Icc, zero_le, true_and, Set.mem_ofPred_eq]
  refine ⟨?_, fun hit => exists_vertexCount_eq_of_le h0 hstep hi hit⟩
  rintro ⟨m, hmt, hvm⟩
  exact hvm ▸ hmono hmt

/-- Almost surely, the initial vertex $1$ is already present at time $S_1 = 0$. -/
theorem birthTime_one_ae (θ : HRNParams) :
    ∀ᵐ ω ∂(hrnPathLaw θ), birthTime 1 ω = 0 := by
  filter_upwards [ae_vertexCount_zero θ] with ω h0
  change birthTimeTop 1 ω = (0 : WithTop ℕ)
  rw [birthTimeTop]
  exact le_antisymm
    (MeasureTheory.hittingAfter_le_of_mem (u := fun (n : ℕ) (ω : ℕ → HRNState) => ω n)
      (s := {s : HRNState | s.vertexCount = 1}) (n := 0) le_rfl h0)
    (MeasureTheory.le_hittingAfter (u := fun (n : ℕ) (ω : ℕ → HRNState) => ω n)
      (s := {s : HRNState | s.vertexCount = 1}) (n := 0) ω)

/-- Whenever $\beta < 1$, every vertex index $i \ge 1$ is created in finite time almost surely:
$S_i < \top$. -/
theorem birthTime_lt_top_ae (θ : HRNParams) (hβ : θ.beta < 1) (i : ℕ) (hi : 1 ≤ i) :
    ∀ᵐ ω ∂(hrnPathLaw θ), birthTime i ω ≠ ⊤ := by
  filter_upwards [ae_isHRNTraj θ, ae_vertexCount_zero θ, ae_forall_vertexCount_succ_eq θ,
    ae_tendsto_vertexCount_atTop θ hβ] with ω htraj h0 hstep htend
  obtain ⟨n, hn⟩ := (htend.eventually (Filter.eventually_ge_atTop i)).exists
  have hle : birthTime i ω ≤ (n : ℕ∞) :=
    (birthTime_le_iff_of_traj h0 hstep (fun hmn => htraj.vertexCount_mono hmn) hi).mpr hn
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle

/-- Whenever $\beta < 1$, at the stopping time $S_i$ the network has almost surely exactly $i$
vertices: $|V_{S_i}| = i$. -/
theorem vertexCount_at_birthTime_ae (θ : HRNParams) (hβ : θ.beta < 1) (i : ℕ) (hi : 1 ≤ i) :
    ∀ᵐ ω ∂(hrnPathLaw θ), (ω (birthTime i ω).toNat).vertexCount = i := by
  filter_upwards [birthTime_lt_top_ae θ hβ i hi] with ω hne
  have hne_top : birthTimeTop i ω ≠ ⊤ := hne
  have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top
    (u := fun (n : ℕ) (ω : ℕ → HRNState) => ω n) (s := {s : HRNState | s.vertexCount = i})
    (n := 0) hne_top
  simp only [Set.mem_ofPred_eq] at hmem
  have htoNat : (birthTime i ω).toNat = (birthTimeTop i ω).untopA := by
    cases h : birthTimeTop i ω with
    | top => exact absurd h hne_top
    | coe m =>
      have henat : birthTime i ω = (m : ℕ∞) := h
      rw [henat, ENat.toNat_natCast]; rfl
  rwa [htoNat]

private theorem measureReal_vertexCount_le_sub (θ : HRNParams) (i t : ℕ) :
    (hrnPathLaw θ).real {ω | (ω t).vertexCount ≤ i} -
      (hrnPathLaw θ).real {ω | (ω (t + 1)).vertexCount ≤ i} =
      (1 - θ.beta) * (hrnPathLaw θ).real {ω | (ω t).vertexCount = i} := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  let B : Set (ℕ → HRNState) := {ω | (ω t).vertexCount = i}
  have hB : MeasurableSet[ℱ t] B := by
    have hmeas_t : Measurable[ℱ t] (fun ω : ℕ → HRNState => (ω t).vertexCount) :=
      (measurable_of_countable HRNState.vertexCount).comp
        (MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ => HRNState) t)
    exact hmeas_t (measurableSet_singleton i)
  have hstep : (hrnPathLaw θ).real (B ∩ {ω | vertexInc t ω = 1}) =
      (1 - θ.beta) * (hrnPathLaw θ).real B := by
    have h := measureReal_inter_vertexInc_eq θ t 1 hB
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl
      (by decide), coe_oneSubBetaUnit] at h
    exact h
  have hdisj : Disjoint {ω : ℕ → HRNState | (ω (t + 1)).vertexCount ≤ i}
      (B ∩ {ω : ℕ → HRNState | vertexInc t ω = 1}) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, B, vertexInc_apply] at h1 h2
    omega
  have hm2 : MeasurableSet (B ∩ {ω : ℕ → HRNState | vertexInc t ω = 1}) :=
    ((measurableSet_singleton i).preimage (measurable_state_eval HRNState.vertexCount t)).inter
      ((measurableSet_singleton 1).preimage (measurable_vertexInc t))
  have hae_eq : ({ω : ℕ → HRNState | (ω t).vertexCount ≤ i} : Set (ℕ → HRNState)) =ᵐ[hrnPathLaw θ]
      {ω : ℕ → HRNState | (ω (t + 1)).vertexCount ≤ i} ∪
        (B ∩ {ω : ℕ → HRNState | vertexInc t ω = 1}) := by
    filter_upwards [ae_vertexCount_succ_eq θ t] with ω hvc
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, B, vertexInc_apply]
    rcases hvc with hsame | hinc <;> omega
  rw [measureReal_congr hae_eq, measureReal_union hdisj hm2, hstep]
  ring

/-- Exact finite-horizon telescoping identity for the expected number of steps spent at vertex
count $i \ge 1$. -/
theorem sum_range_measureReal_vertexCount_eq (θ : HRNParams) (i : ℕ) (hi : 1 ≤ i) (N : ℕ) :
    (1 - θ.beta) * ∑ t ∈ Finset.range N, (hrnPathLaw θ).real {ω | (ω t).vertexCount = i} =
      1 - (hrnPathLaw θ).real {ω | (ω N).vertexCount ≤ i} := by
  have htele : ∑ t ∈ Finset.range N,
        ((hrnPathLaw θ).real {ω | (ω t).vertexCount ≤ i} -
          (hrnPathLaw θ).real {ω | (ω (t + 1)).vertexCount ≤ i}) =
      (hrnPathLaw θ).real {ω | (ω 0).vertexCount ≤ i} -
        (hrnPathLaw θ).real {ω | (ω N).vertexCount ≤ i} :=
    Finset.sum_range_sub' (fun t => (hrnPathLaw θ).real {ω | (ω t).vertexCount ≤ i}) N
  simp_rw [measureReal_vertexCount_le_sub θ i, ← Finset.mul_sum] at htele
  have h0 : (hrnPathLaw θ).real {ω | (ω 0).vertexCount ≤ i} = 1 := by
    have hae : ({ω : ℕ → HRNState | (ω 0).vertexCount ≤ i} : Set (ℕ → HRNState)) =ᵐ[hrnPathLaw θ]
        Set.univ := by
      filter_upwards [ae_vertexCount_zero θ] with ω h0ω
      exact ⟨fun _ => trivial, fun _ => h0ω ▸ hi⟩
    rw [measureReal_congr hae, probReal_univ]
  rwa [h0] at htele

/-- Uniform finite-horizon bound $\sum_{t = 0}^{N - 1} \mathbb{P}(|V_t| = i) \le (1 - \beta)^{-1}$
for every $i \ge 1$ and $N \ge 0$ whenever $\beta < 1$. -/
theorem sum_range_measureReal_vertexCount_eq_le (θ : HRNParams) (hβ : θ.beta < 1) (i : ℕ)
    (hi : 1 ≤ i) (N : ℕ) :
    ∑ t ∈ Finset.range N, (hrnPathLaw θ).real {ω | (ω t).vertexCount = i} ≤ (1 - θ.beta)⁻¹ := by
  have hq : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have hid := sum_range_measureReal_vertexCount_eq θ i hi N
  have hnonneg : 0 ≤ (hrnPathLaw θ).real {ω | (ω N).vertexCount ≤ i} := measureReal_nonneg
  have hres := (le_inv_mul_iff₀ hq).mpr (by linarith :
    (1 - θ.beta) * ∑ t ∈ Finset.range N, (hrnPathLaw θ).real {ω | (ω t).vertexCount = i} ≤ 1)
  rwa [mul_one] at hres

/-- Exact expected occupation time at vertex count $i \ge 1$:
$\sum_{t = 0}^{\infty} \mathbb{P}(|V_t| = i) = (1 - \beta)^{-1}$ whenever $\beta < 1$. -/
theorem tsum_measureReal_vertexCount_eq (θ : HRNParams) (hβ : θ.beta < 1) (i : ℕ) (hi : 1 ≤ i) :
    ∑' t : ℕ, (hrnPathLaw θ).real {ω | (ω t).vertexCount = i} = (1 - θ.beta)⁻¹ := by
  have hq : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have htail_zero : Tendsto (fun N : ℕ => (hrnPathLaw θ).real {ω | (ω N).vertexCount ≤ i})
      atTop (nhds 0) := by
    have hexp_zero : Tendsto (fun N : ℕ => Real.exp (-(1 - θ.beta) * (N : ℝ) / 8))
        atTop (nhds 0) := by
      have harg : Tendsto (fun N : ℕ => -(1 - θ.beta) * (N : ℝ) / 8) atTop atBot := by
        have hlin : Tendsto (fun N : ℕ => ((1 - θ.beta) / 8) * (N : ℝ)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop (R := ℝ))
        have hcomp : (fun N : ℕ => -(1 - θ.beta) * (N : ℝ) / 8) =
            Neg.neg ∘ fun N : ℕ => ((1 - θ.beta) / 8) * (N : ℝ) := by
          funext N; simp only [Function.comp_apply]; ring
        rw [hcomp]
        exact tendsto_neg_atTop_atBot.comp hlin
      exact Real.tendsto_exp_atBot.comp harg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      hexp_zero (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_
    have hN0 : Tendsto (fun N : ℕ => (1 : ℝ) + ((1 - θ.beta) / 2) * (N : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop (1 : ℝ)
        (Filter.Tendsto.const_mul_atTop (by positivity : 0 < (1 - θ.beta) / 2)
          (tendsto_natCast_atTop_atTop (R := ℝ)))
    filter_upwards [hN0.eventually (Filter.eventually_ge_atTop (i : ℝ))] with N hN
    have hsub : {ω : ℕ → HRNState | (ω N).vertexCount ≤ i} ⊆
        {ω : ℕ → HRNState | ((ω N).vertexCount : ℝ) ≤ 1 + (1 - θ.beta) * (N : ℝ) / 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hle_N : (i : ℝ) ≤ 1 + (1 - θ.beta) * (N : ℝ) / 2 := by linarith
      exact (Nat.cast_le.mpr hω).trans hle_N
    exact (measureReal_mono hsub).trans (measureReal_vertexCount_le_half_mean θ N)
  have hpartial : Tendsto
      (fun N : ℕ => ∑ t ∈ Finset.range N, (hrnPathLaw θ).real {ω | (ω t).vertexCount = i})
      atTop (nhds ((1 - θ.beta)⁻¹)) := by
    have hrew :
        (fun N : ℕ => ∑ t ∈ Finset.range N, (hrnPathLaw θ).real {ω | (ω t).vertexCount = i}) =
        fun N : ℕ => (1 - θ.beta)⁻¹ * (1 - (hrnPathLaw θ).real {ω | (ω N).vertexCount ≤ i}) := by
      funext N
      rw [← sum_range_measureReal_vertexCount_eq θ i hi N, inv_mul_cancel_left₀ hq.ne']
    rw [hrew]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htail_zero).const_mul (1 - θ.beta)⁻¹
  exact ((hasSum_iff_tendsto_nat_of_nonneg (fun _ => measureReal_nonneg) (1 - θ.beta)⁻¹).mpr
    hpartial).tsum_eq

end

end Papers.arxiv_2101_04611
