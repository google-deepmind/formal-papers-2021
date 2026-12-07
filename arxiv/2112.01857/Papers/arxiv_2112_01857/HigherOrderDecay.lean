module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Chen, Hau-Tieng Wu, "Disentangling
   modes with crossover instantaneous frequencies by synchrosqueezed chirplet transforms, from
   theory to application", arXiv:2112.01857 (v2), https://arxiv.org/abs/2112.01857, DOI:
   https://doi.org/10.1016/j.acha.2022.08.004. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01857.ChirpTransform
public import Papers.arxiv_2112_01857.ChirpletTransform
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Higher-Order Decay of the Chirp Transform under Vanishing at the Origin

This module formalizes the function space `C₀^{2n}(ℝ)` and the faster chirp-rate decay bound
obtained when a signal vanishes to even order `2n` at the origin (Section 2.2, Proposition 5 of
Chen and Wu, `arXiv:2112.01857v2`).

## Main declarations

- `Papers.«arxiv-2112.01857».InC02n`: membership of `f : ℝ → ℂ` in `C₀^{2n}(ℝ)`, i.e. `2n`-times
  continuous differentiability with `f^{(k)}(x) → 0` as `|x| → ∞` for `1 ≤ k ≤ 2n`.
- `Papers.«arxiv-2112.01857».exists_bound_iteratedDeriv_of_inC02n`,
  `Papers.«arxiv-2112.01857».exists_bound_and_tendsto_of_inC02n`: uniform boundedness and decay at
  infinity for functions in `C₀^{2n}(ℝ) ∩ L¹(ℝ)`.
- `Papers.«arxiv-2112.01857».norm_chirpTransform_le_of_vanish_origin`: `O(λ^{-(2n+1)/3})` decay of
  the chirp transform `Tf(λ)` when `f ∈ C₀^{2n}(ℝ) ∩ L¹(ℝ)` satisfies
  `f(0) = f''(0) = ⋯ = f^{(2n-2)}(0) = 0`.

## Source correspondence

- Function space `C₀^{2n}(ℝ)` (`arxiv.tex:231`): `InC02n`.
- Proposition 5 (`prop2`, `arxiv.tex:360-396`): `norm_chirpTransform_le_of_vanish_origin`.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_01857

open Complex MeasureTheory SchwartzMap Filter Topology

/-! ### Function Space `C₀^{2n}(ℝ)` -/

/-- Membership of `f : ℝ → ℂ` in `C₀^{2n}(ℝ)` (`arxiv.tex:231`, `360`): `f` is `2n` times
continuously differentiable on `ℝ`, and `f^{(k)}(x) → 0` as `|x| → ∞` for every `1 ≤ k ≤ 2n`. -/
def InC02n (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ (2 * n) f ∧
    ∀ k ∈ Finset.Icc 1 (2 * n), Filter.Tendsto (iteratedDeriv k f) (Filter.cocompact ℝ) (nhds 0)

/-- Definitional characterization of `InC02n`. -/
theorem inC02n_def (n : ℕ) (f : ℝ → ℂ) :
    InC02n n f ↔
      ContDiff ℝ (2 * n) f ∧
        ∀ k ∈ Finset.Icc 1 (2 * n),
          Filter.Tendsto (iteratedDeriv k f) (Filter.cocompact ℝ) (nhds 0) :=
  Iff.rfl

/-- Unfolding characterization of `InC02n`. -/
@[simp]
theorem inC02n_iff (n : ℕ) (f : ℝ → ℂ) :
    InC02n n f ↔
      ContDiff ℝ (2 * n) f ∧
        ∀ k ∈ Finset.Icc 1 (2 * n),
          Filter.Tendsto (iteratedDeriv k f) (Filter.cocompact ℝ) (nhds 0) :=
  Iff.rfl

/-! ### General `Finset`, Filter, and Oscillatory Kernel Helpers -/

private lemma norm_cexp_real_mul_I (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

private lemma norm_chirpKernel (lam x : ℝ) :
    ‖Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)‖ = 1 := by
  have h1 : (-Real.pi * Complex.I * lam * (x : ℂ) ^ 2 : ℂ) =
      ((-Real.pi * lam * x ^ 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, norm_cexp_real_mul_I]

private lemma integrable_chirpKernel_mul {g : ℝ → ℂ} (hg : Integrable g volume) (lam : ℝ) :
    Integrable (fun x : ℝ ↦ g x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)) volume := by
  have hc : Continuous (fun x : ℝ ↦ Complex.exp (-Real.pi * Complex.I * lam * (x : ℂ) ^ 2)) := by
    fun_prop
  refine hg.norm.mono' (hg.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, norm_chirpKernel, mul_one]

private lemma tendsto_intervalIntegral_symm {g : ℝ → ℂ} (hg : Integrable g volume) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, g x) atTop (nhds (∫ x : ℝ, g x)) := by
  have hdom : Tendsto (fun R : ℝ ↦ ∫ x : ℝ, Set.indicator (Set.Ioc (-R) R) g x)
      atTop (nhds (∫ x : ℝ, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖)
      (Eventually.of_forall fun R ↦ (hg.indicator measurableSet_Ioc).aestronglyMeasurable)
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self _ _)
      hg.norm ?_
    filter_upwards with x
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop |x|] with R hR
    obtain ⟨hx1, hx2⟩ := abs_lt.mp hR
    exact Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx1, hx2.le⟩) _
  refine hdom.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [intervalIntegral.integral_of_le (by linarith), integral_indicator measurableSet_Ioc]

private lemma tendsto_abs_cocompact : Tendsto (fun x : ℝ ↦ |x|) (cocompact ℝ) atTop := by
  rw [tendsto_atTop]
  intro B
  refine mem_cocompact.mpr ⟨Set.Icc (-(max B 0)) (max B 0), isCompact_Icc, fun x hx ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
  simp only [Set.mem_ofPred_eq]
  rcases hx with hx1 | hx2
  · rw [abs_of_neg (by linarith [le_max_right B 0])]
    linarith [le_max_left B 0]
  · rw [abs_of_pos (by linarith [le_max_right B 0])]
    linarith [le_max_left B 0]

private lemma tendsto_cocompact_zero_of_atBot_atTop {g : ℝ → ℝ}
    (hbot : Tendsto g atBot (nhds 0)) (htop : Tendsto g atTop (nhds 0)) :
    Tendsto g (cocompact ℝ) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := eventually_atBot.mp ((Metric.tendsto_nhds.mp hbot) ε hε)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htop) ε hε)
  let R : ℝ := max |M₁| |M₂| + 1
  refine mem_cocompact.mpr ⟨Set.Icc (-R) R, isCompact_Icc, fun x hx ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
  simp only [Set.mem_ofPred_eq]
  rcases hx with hx1 | hx2
  · exact hM₁ x (by linarith [neg_le_abs M₁, le_max_left |M₁| |M₂|])
  · exact hM₂ x (by linarith [le_abs_self M₂, le_max_right |M₁| |M₂|])

private lemma tendsto_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {l : Filter ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds 0)) :
    Tendsto (fun x : ℝ ↦ ∑ i ∈ s, f i x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa using ha0.add hs0

private lemma integrable_finset_sum_fun {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_finset_sum_fun {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_iteratedDeriv_one : ∀ (r : ℕ) {g : ℝ → ℂ},
    ContDiff ℝ (r + 1) g → ContDiff ℝ 1 (iteratedDeriv r g)
  | 0, _, hg => by simpa using hg
  | r + 1, _, hg => by
    rw [iteratedDeriv_succ']
    exact contDiff_iteratedDeriv_one r hg.deriv'

/-! ### Smooth Even Cutoff and Boundedness Helpers -/

private def evenBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

private lemma evenBump_even (x : ℝ) : evenBump (-x) = evenBump x :=
  ContDiffBump.neg evenBump x

private lemma evenBump_eq_one {x : ℝ} (hx : |x| ≤ 1) : evenBump x = 1 :=
  evenBump.one_of_mem_closedBall (by simpa [evenBump, Real.closedBall_eq_Icc] using abs_le.mp hx)

private lemma evenBump_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : evenBump x = 0 :=
  evenBump.zero_of_le_dist (by simpa [evenBump, dist_zero_right] using hx)

private lemma evenBump_nonneg (x : ℝ) : 0 ≤ evenBump x := evenBump.nonneg

private lemma evenBump_le_one (x : ℝ) : evenBump x ≤ 1 := evenBump.le_one

private lemma contDiff_evenBump_complex {m : ℕ} :
    ContDiff ℝ m (fun x : ℝ ↦ (evenBump x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (evenBump.contDiff (n := m))

private lemma exists_bound_of_tendsto_cocompact {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_lim : Tendsto g (cocompact ℝ) (nhds 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖g x‖ ≤ M := by
  have hmem : {x : ℝ | ‖g x‖ < 1} ∈ cocompact ℝ := by
    have := (Metric.tendsto_nhds.mp hg_lim) 1 zero_lt_one
    simpa [dist_zero_right] using this
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp hmem
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ)
  let R₀ : ℝ := max R 0
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn (s := Set.Icc (-R₀) R₀))
  refine ⟨max M₀ 1, le_trans zero_le_one (le_max_right _ _), fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (-R₀) R₀
  · exact (hM₀ x hx).trans (le_max_left _ _)
  · have hxK : x ∉ K := by
      intro hxK
      have hdist := hR hxK
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hdist
      exact hx ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
    exact (hK_sub hxK).le.trans (le_max_right _ _)

private lemma exists_bound_iteratedDeriv_evenBump (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖iteratedDeriv r (fun y : ℝ ↦ (evenBump y : ℂ)) x‖ ≤ B := by
  refine exists_bound_of_tendsto_cocompact
    (contDiff_evenBump_complex.continuous_iteratedDeriv (m := r) le_rfl) ?_
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [tendsto_abs_cocompact.eventually_gt_atTop 2] with x hx
  have hopen : IsOpen {y : ℝ | 2 < |y|} := isOpen_lt continuous_const continuous_abs
  have hev : (fun y : ℝ ↦ (evenBump y : ℂ)) =ᶠ[nhds x] fun _ : ℝ ↦ (0 : ℂ) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp [evenBump_eq_zero hy.le]
  rw [hev.iteratedDeriv_eq r, iteratedDeriv_const]
  split_ifs <;> rfl

private def cutoff (ε x : ℝ) : ℂ := ((evenBump (x / ε) : ℝ) : ℂ)

private def extCutoff (ε x : ℝ) : ℂ := 1 - cutoff ε x

private lemma cutoff_even (ε x : ℝ) : cutoff ε (-x) = cutoff ε x := by
  simp only [cutoff, neg_div, evenBump_even]

private lemma cutoff_eq_one {ε x : ℝ} (hε : 0 < ε) (hx : |x| ≤ ε) : cutoff ε x = 1 := by
  have hx' : |x / ε| ≤ 1 := by rw [abs_div, abs_of_pos hε, div_le_one hε]; exact hx
  simp [cutoff, evenBump_eq_one hx']

private lemma cutoff_eq_zero {ε x : ℝ} (hε : 0 < ε) (hx : 2 * ε ≤ |x|) : cutoff ε x = 0 := by
  have hx' : 2 ≤ |x / ε| := by rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]; exact hx
  simp [cutoff, evenBump_eq_zero hx']

private lemma norm_cutoff_le_one (ε x : ℝ) : ‖cutoff ε x‖ ≤ 1 := by
  dsimp [cutoff]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (evenBump_nonneg _)]
  exact evenBump_le_one _

private lemma norm_extCutoff_le_one (ε x : ℝ) : ‖extCutoff ε x‖ ≤ 1 := by
  dsimp [extCutoff, cutoff]
  have h1 : (1 : ℂ) - ((evenBump (x / ε) : ℝ) : ℂ) = ((1 - evenBump (x / ε) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (evenBump_le_one _))]
  linarith [evenBump_nonneg (x / ε)]

private lemma extCutoff_eq_zero {ε x : ℝ} (hε : 0 < ε) (hx : |x| ≤ ε) : extCutoff ε x = 0 := by
  simp [extCutoff, cutoff_eq_one hε hx]

private lemma extCutoff_eq_one {ε x : ℝ} (hε : 0 < ε) (hx : 2 * ε ≤ |x|) : extCutoff ε x = 1 := by
  simp [extCutoff, cutoff_eq_zero hε hx]

private lemma contDiff_cutoff {m : ℕ} (ε : ℝ) : ContDiff ℝ m (cutoff ε) :=
  contDiff_evenBump_complex.comp (contDiff_id.div_const ε)

private lemma contDiff_extCutoff {m : ℕ} (ε : ℝ) : ContDiff ℝ m (extCutoff ε) :=
  contDiff_const.sub (contDiff_cutoff ε)

private lemma iteratedDeriv_comp_div_const (g : ℝ → ℂ) (ε : ℝ) (r : ℕ) (x : ℝ) :
    iteratedDeriv r (fun y : ℝ ↦ g (y / ε)) x = (ε⁻¹ : ℂ) ^ r * iteratedDeriv r g (x / ε) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    by_cases hε0 : ε = 0
    · subst hε0
      have hconst : (fun y : ℝ ↦ g (y / 0)) = fun _ : ℝ ↦ g 0 := by ext y; simp
      rw [hconst, iteratedDeriv_const]
      simp
    · rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hderiv : deriv (fun y : ℝ ↦ iteratedDeriv r (fun z : ℝ ↦ g (z / ε)) y) x =
          (ε⁻¹ : ℂ) ^ r * ((ε⁻¹ : ℂ) * deriv (iteratedDeriv r g) (x / ε)) := by
        have heq : (fun y : ℝ ↦ iteratedDeriv r (fun z : ℝ ↦ g (z / ε)) y) =
            fun y : ℝ ↦ (ε⁻¹ : ℂ) ^ r * iteratedDeriv r g (y / ε) := funext ih
        rw [heq, deriv_const_mul_field]
        congr 1
        have hinner : HasDerivAt (fun y : ℝ ↦ y / ε) ε⁻¹ x := by
          simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const ε⁻¹
        by_cases hdiff : DifferentiableAt ℝ (iteratedDeriv r g) (x / ε)
        · have hcomp := hdiff.hasDerivAt.scomp x hinner
          simpa [Function.comp_def, Complex.real_smul, mul_comm] using hcomp.deriv
        · have hndiff : ¬ DifferentiableAt ℝ (fun y : ℝ ↦ iteratedDeriv r g (y / ε)) x := by
            intro hd
            have hsc : HasDerivAt (fun y : ℝ ↦ y * ε) ε (x / ε) := by
              simpa using (hasDerivAt_id (x / ε)).mul_const ε
            have hd' :
                DifferentiableAt ℝ (fun y : ℝ ↦ iteratedDeriv r g (y / ε)) ((x / ε) * ε) := by
              rwa [div_mul_cancel₀ x hε0]
            have hcomp := hd'.hasDerivAt.scomp (x / ε) hsc
            have heq2 : ((fun y : ℝ ↦ iteratedDeriv r g (y / ε)) ∘ fun y : ℝ ↦ y * ε) =
                iteratedDeriv r g := by
              ext y
              simp [mul_div_cancel_right₀ _ hε0]
            rw [heq2] at hcomp
            exact hdiff hcomp.differentiableAt
          rw [deriv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hndiff,
            mul_zero]
      rw [hderiv]
      ring

private lemma iteratedDeriv_succ_const (m : ℕ) (c : ℂ) :
    iteratedDeriv (m + 1) (fun _ : ℝ ↦ c) = fun _ : ℝ ↦ 0 := by
  induction m with
  | zero => ext x; simp [iteratedDeriv_one]
  | succ m ih => rw [iteratedDeriv_succ, ih]; ext x; simp

private lemma exists_bound_iteratedDeriv_extCutoff (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ x : ℝ,
      ‖iteratedDeriv r (extCutoff ε) x‖ ≤ B * (ε ^ r)⁻¹ := by
  cases r with
  | zero =>
    refine ⟨1, zero_le_one, fun {ε} _ _ x ↦ ?_⟩
    simpa using norm_extCutoff_le_one ε x
  | succ r =>
    obtain ⟨B, hB, hB_bound⟩ := exists_bound_iteratedDeriv_evenBump (r + 1)
    refine ⟨B, hB, fun {ε} hε _ x ↦ ?_⟩
    have hsub : extCutoff ε = (fun _ : ℝ ↦ (1 : ℂ)) - cutoff ε := rfl
    have hconst_zero : iteratedDeriv (r + 1) (fun _ : ℝ ↦ (1 : ℂ)) x = 0 := by
      rw [iteratedDeriv_succ_const]
    rw [hsub, iteratedDeriv_sub contDiff_const.contDiffAt (contDiff_cutoff ε).contDiffAt,
      hconst_zero, zero_sub, norm_neg]
    change ‖iteratedDeriv (r + 1) (fun y : ℝ ↦ ((evenBump (y / ε) : ℝ) : ℂ)) x‖ ≤
      B * (ε ^ (r + 1))⁻¹
    rw [iteratedDeriv_comp_div_const (fun y : ℝ ↦ (evenBump y : ℂ)) ε (r + 1) x, norm_mul,
      norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, inv_pow]
    exact (mul_le_mul_of_nonneg_left (hB_bound (x / ε))
      (inv_nonneg.mpr (pow_nonneg hε.le (r + 1)))).trans_eq (mul_comm _ _)

/-- Uniform boundedness of the `k`-th derivative (`1 ≤ k ≤ 2n`) for `f ∈ C₀^{2n}(ℝ)`. -/
theorem exists_bound_iteratedDeriv_of_inC02n {n : ℕ} {f : ℝ → ℂ} (hfC : InC02n n f)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖iteratedDeriv k f x‖ ≤ M :=
  exists_bound_of_tendsto_cocompact
    (hfC.1.continuous_iteratedDeriv (m := k) (by exact_mod_cast hk2))
    (hfC.2 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩))

/-- Uniform boundedness and decay at infinity for `f ∈ C₀^{2n}(ℝ) ∩ L¹(ℝ)` (`1 ≤ n`). -/
theorem exists_bound_and_tendsto_of_inC02n {n : ℕ} {f : ℝ → ℂ} (hn : 1 ≤ n)
    (hfC : InC02n n f) (hfL1 : Integrable f volume) :
    (∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x : ℝ, ‖f x‖ ≤ M₀) ∧ Tendsto f (cocompact ℝ) (nhds 0) := by
  have h1_le : 1 ≤ 2 * n := by omega
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_bound_iteratedDeriv_of_inC02n hfC le_rfl h1_le
  have hderiv_f : ∀ x : ℝ, HasDerivAt f (iteratedDeriv 1 f x) x := fun x ↦ by
    rw [iteratedDeriv_one]
    exact (hfC.1.differentiable
      (by exact_mod_cast (show 2 * n ≠ 0 by omega))).differentiableAt.hasDerivAt
  have hderiv_cont : Continuous (iteratedDeriv 1 f) :=
    hfC.1.continuous_iteratedDeriv (m := 1) (by exact_mod_cast h1_le)
  have hstep : ∀ (x δ : ℝ), 0 < δ →
      ‖f x‖ ≤ δ⁻¹ * (∫ y in Set.Ioc x (x + δ), ‖f y‖) + M₁ * δ := by
    intro x δ hδ
    have hpt : ∀ y ∈ Set.Icc x (x + δ), ‖f x‖ ≤ ‖f y‖ + M₁ * δ := by
      intro y hy
      have hftc : f y - f x = ∫ t in x..y, iteratedDeriv 1 f t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_f t)
          (hderiv_cont.intervalIntegrable x y)).symm
      have hint_le : ‖∫ t in x..y, iteratedDeriv 1 f t‖ ≤ M₁ * δ := by
        calc ‖∫ t in x..y, iteratedDeriv 1 f t‖
            ≤ ∫ t in x..y, ‖iteratedDeriv 1 f t‖ :=
              intervalIntegral.norm_integral_le_integral_norm hy.1
          _ ≤ ∫ _ in x..y, M₁ :=
              intervalIntegral.integral_mono_on hy.1
                (hderiv_cont.norm.intervalIntegrable x y)
                (continuous_const.intervalIntegrable x y) fun t _ ↦ hM₁ t
          _ = M₁ * (y - x) := by simp [mul_comm]
          _ ≤ M₁ * δ := mul_le_mul_of_nonneg_left (by linarith [hy.2]) hM₁_nn
      calc ‖f x‖ = ‖f y - (f y - f x)‖ := by ring_nf
        _ ≤ ‖f y‖ + ‖f y - f x‖ := norm_sub_le _ _
        _ ≤ ‖f y‖ + M₁ * δ := by linarith [hftc ▸ hint_le]
    have hconst : ∫ _ in Set.Ioc x (x + δ), ‖f x‖ = δ * ‖f x‖ := by
      rw [MeasureTheory.integral_const]
      simp [Real.volume_real_Ioc, max_eq_left hδ.le]
    have hconst2 : ∫ _ in Set.Ioc x (x + δ), (M₁ * δ) = δ * (M₁ * δ) := by
      rw [MeasureTheory.integral_const]
      simp [Real.volume_real_Ioc, max_eq_left hδ.le]
    have hint_mono :
        δ * ‖f x‖ ≤ (∫ y in Set.Ioc x (x + δ), ‖f y‖) + δ * (M₁ * δ) := by
      rw [← hconst, ← hconst2,
        ← integral_add hfL1.norm.integrableOn (integrableOn_const (hs := measure_Ioc_lt_top.ne))]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hfL1.norm.integrableOn.add (integrableOn_const (hs := measure_Ioc_lt_top.ne)))
        measurableSet_Ioc fun y hy ↦ hpt y (Set.Ioc_subset_Icc_self hy)
    have hdiv := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hδ.le)
    rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hδ.ne', one_mul] at hdiv
    exact hdiv
  refine ⟨⟨(∫ y : ℝ, ‖f y‖) + M₁,
    add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hM₁_nn, fun x ↦ ?_⟩, ?_⟩
  · have h1 := hstep x 1 zero_lt_one
    rw [inv_one, one_mul, mul_one] at h1
    have hset : ∫ y in Set.Ioc x (x + 1), ‖f y‖ ≤ ∫ y : ℝ, ‖f y‖ :=
      setIntegral_le_integral hfL1.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    linarith
  · rw [Metric.tendsto_nhds]
    intro η hη
    let δ : ℝ := min 1 (η / (2 * (M₁ + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    have hM₁δ : M₁ * δ < η / 2 := by
      have h1 : M₁ * δ ≤ M₁ * (η / (2 * (M₁ + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hM₁_nn
      have h2 : M₁ * (η / (2 * (M₁ + 1))) < η / 2 := by
        have hpos : 0 < 2 * (M₁ + 1) := by positivity
        have hfac : M₁ * (η / (2 * (M₁ + 1))) = (η / 2) * (M₁ / (M₁ + 1)) := by
          field_simp [hpos.ne', (show M₁ + 1 ≠ 0 by linarith)]
        rw [hfac]
        calc (η / 2) * (M₁ / (M₁ + 1))
            < (η / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith))
              (half_pos hη)
          _ = η / 2 := mul_one _
      linarith
    have hlim_top : Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioc x (x + δ), ‖f y‖) atTop (nhds 0) := by
      have hdom : Tendsto (fun x : ℝ ↦ ∫ y : ℝ, Set.indicator (Set.Ioc x (x + δ)) (fun z ↦ ‖f z‖) y)
          atTop (nhds (∫ _ : ℝ, (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
          (Eventually.of_forall fun x ↦
            (hfL1.norm.indicator measurableSet_Ioc).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ Eventually.of_forall fun y ↦
            (norm_indicator_le_norm_self _ _).trans_eq (norm_norm _))
          hfL1.norm ?_
        filter_upwards with y
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [eventually_gt_atTop y] with x hx
        exact Set.indicator_of_notMem (fun h ↦ by rcases h with ⟨h1, _⟩; linarith) _
      simpa using hdom.congr fun x ↦ integral_indicator measurableSet_Ioc
    have hlim_bot : Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioc x (x + δ), ‖f y‖) atBot (nhds 0) := by
      have hdom : Tendsto (fun x : ℝ ↦ ∫ y : ℝ, Set.indicator (Set.Ioc x (x + δ)) (fun z ↦ ‖f z‖) y)
          atBot (nhds (∫ _ : ℝ, (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
          (Eventually.of_forall fun x ↦
            (hfL1.norm.indicator measurableSet_Ioc).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ Eventually.of_forall fun y ↦
            (norm_indicator_le_norm_self _ _).trans_eq (norm_norm _))
          hfL1.norm ?_
        filter_upwards with y
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [eventually_lt_atBot (y - δ)] with x hx
        exact Set.indicator_of_notMem (fun h ↦ by rcases h with ⟨_, h2⟩; linarith) _
      simpa using hdom.congr fun x ↦ integral_indicator measurableSet_Ioc
    have hlim_int : Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioc x (x + δ), ‖f y‖)
        (cocompact ℝ) (nhds 0) :=
      tendsto_cocompact_zero_of_atBot_atTop hlim_bot hlim_top
    have hlim_scaled : Tendsto (fun x : ℝ ↦ δ⁻¹ * ∫ y in Set.Ioc x (x + δ), ‖f y‖)
        (cocompact ℝ) (nhds 0) := by
      simpa using hlim_int.const_mul δ⁻¹
    have hev := (Metric.tendsto_nhds.mp hlim_scaled) (η / 2) (half_pos hη)
    filter_upwards [hev] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ_pos.le)
      (integral_nonneg fun _ ↦ norm_nonneg _))] at hx
    rw [dist_eq_norm, sub_zero]
    linarith [hstep x δ hδ_pos]

/-! ### Exterior Repeated Integration by Parts -/

private def divX (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x = 0 then 0 else u x / (x : ℂ)

private def divXDeriv (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x = 0 then 0 else deriv (fun t : ℝ ↦ u t / (t : ℂ)) x

private def iterDivXDeriv : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, u => u
  | m + 1, u => divXDeriv (iterDivXDeriv m u)

private lemma divX_eq_zero_of_lt {u : ℝ → ℂ} {ε x : ℝ}
    (hu0 : ∀ y ∈ Set.Ioo (-ε) ε, u y = 0) (hx : |x| < ε) : divX u x = 0 := by
  dsimp [divX]
  split_ifs with hx0
  · rfl
  · rw [hu0 x (abs_lt.mp hx), zero_div]

private lemma divXDeriv_eq_zero_of_lt {u : ℝ → ℂ} {ε x : ℝ}
    (hu0 : ∀ y ∈ Set.Ioo (-ε) ε, u y = 0) (hx : |x| < ε) : divXDeriv u x = 0 := by
  dsimp [divXDeriv]
  split_ifs with hx0
  · rfl
  · have hev : (fun t : ℝ ↦ u t / (t : ℂ)) =ᶠ[nhds x] fun _ : ℝ ↦ (0 : ℂ) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo (abs_lt.mp hx)] with t ht
      simp [hu0 t ht]
    rw [hev.deriv_eq, deriv_const]

private lemma contDiff_divXDeriv {m : ℕ} {u : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (huC : ContDiff ℝ (m + 1) u) (hu0 : ∀ y ∈ Set.Ioo (-ε) ε, u y = 0) :
    ContDiff ℝ m (divXDeriv u) := by
  refine contDiff_of_contDiffOn_union_of_isOpen (s := ({0} : Set ℝ)ᶜ) (t := Set.Ioo (-ε) ε)
    ?_ ?_ ?_ isOpen_compl_singleton isOpen_Ioo
  · have hinv_on : ContDiffOn ℝ (m + 1) (fun t : ℝ ↦ ((t : ℂ))⁻¹) ({0} : Set ℝ)ᶜ :=
      Complex.ofRealCLM.contDiff.contDiffOn.inv fun t ht ↦ Complex.ofReal_ne_zero.mpr ht
    have hdiv_on : ContDiffOn ℝ (m + 1) (fun t : ℝ ↦ u t / (t : ℂ)) ({0} : Set ℝ)ᶜ := by
      simpa [div_eq_mul_inv] using huC.contDiffOn.mul hinv_on
    have hderiv_on : ContDiffOn ℝ m (deriv (fun t : ℝ ↦ u t / (t : ℂ))) ({0} : Set ℝ)ᶜ :=
      hdiv_on.deriv_of_isOpen isOpen_compl_singleton le_rfl
    exact hderiv_on.congr fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht
  · refine (contDiffOn_const (c := (0 : ℂ))).congr fun t ht ↦ ?_
    exact divXDeriv_eq_zero_of_lt hu0 (abs_lt.mpr ht)
  · ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_Ioo,
      Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · right; subst hx; exact ⟨neg_lt_zero.mpr hε, hε⟩
    · exact Or.inl hx

private lemma iterDivXDeriv_eq_zero_and_contDiff {m : ℕ} {u : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (huC : ContDiff ℝ m u) (hu0 : ∀ y ∈ Set.Ioo (-ε) ε, u y = 0) :
    ∀ k ≤ m, ContDiff ℝ ((m - k : ℕ)) (iterDivXDeriv k u) ∧
      ∀ x ∈ Set.Ioo (-ε) ε, iterDivXDeriv k u x = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨by simpa [iterDivXDeriv] using huC, fun x hx ↦ hu0 x hx⟩
  | succ k ih =>
    intro hk
    obtain ⟨hC_k, h0_k⟩ := ih (Nat.le_of_succ_le hk)
    have hC_k' : ContDiff ℝ ((m - (k + 1) + 1 : ℕ)) (iterDivXDeriv k u) := by
      rw [show m - (k + 1) + 1 = m - k by omega]
      exact hC_k
    exact ⟨contDiff_divXDeriv hε hC_k' h0_k,
      fun x hx ↦ divXDeriv_eq_zero_of_lt h0_k (abs_lt.mpr hx)⟩

private lemma divXDeriv_iteratedDeriv_div_pow {u : ℝ → ℂ} {j : ℕ}
    (hu_j : ContDiff ℝ 1 (iteratedDeriv j u)) (r : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (fun t : ℝ ↦ iteratedDeriv j u t / (t : ℂ) ^ (r + 1)) x =
      iteratedDeriv (j + 1) u x / (x : ℂ) ^ (r + 1) -
        ((r + 1 : ℕ) : ℂ) * (iteratedDeriv j u x / (x : ℂ) ^ (r + 2)) := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hnum : HasDerivAt (iteratedDeriv j u) (iteratedDeriv (j + 1) u x) x := by
    rw [iteratedDeriv_succ]
    exact (hu_j.differentiable (by simp)).differentiableAt.hasDerivAt
  have hden : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (r + 1))
      (((r + 1 : ℕ) : ℂ) * (x : ℂ) ^ r) x := by
    refine (((Complex.ofRealCLM.hasDerivAt (x := x)).pow (r + 1)).congr_deriv ?_)
    simp
  refine (hnum.div hden (pow_ne_zero _ hxc)).deriv.trans ?_
  have hpow1 : (x : ℂ) ^ (r + 1) = (x : ℂ) ^ r * (x : ℂ) := pow_succ (x : ℂ) r
  have hpow2 : (x : ℂ) ^ (r + 2) = (x : ℂ) ^ r * (x : ℂ) ^ 2 := by ring
  rw [hpow1, hpow2]
  field_simp [hxc, pow_ne_zero r hxc]

private lemma exists_coeffs_iterDivXDeriv (m : ℕ) :
    ∃ a : ℕ → ℝ, ∀ {u : ℝ → ℂ} {ε : ℝ}, 0 < ε → ContDiff ℝ m u →
      (∀ y ∈ Set.Ioo (-ε) ε, u y = 0) → ∀ {x : ℝ}, x ≠ 0 →
        iterDivXDeriv m u x =
          ∑ j ∈ Finset.range (m + 1),
            (a j : ℂ) * (iteratedDeriv j u x / (x : ℂ) ^ (2 * m - j)) := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 1, fun {_ _} _ _ _ {x} _ ↦ ?_⟩
    simp [iterDivXDeriv]
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    let b : ℕ → ℝ := fun j ↦
      (if j = 0 then 0 else a (j - 1)) -
        (if j ≤ m then ((2 * m - j + 1 : ℕ) : ℝ) * a j else 0)
    refine ⟨b, fun {u ε} hε huC hu0 {x} hx ↦ ?_⟩
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have huC_m : ContDiff ℝ m u := huC.of_le (by exact_mod_cast Nat.le_succ m)
    have hev : (fun t : ℝ ↦ iterDivXDeriv m u t / (t : ℂ)) =ᶠ[nhds x]
        fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
          (a j : ℂ) * (iteratedDeriv j u t / (t : ℂ) ^ (2 * m - j + 1)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with t ht
      rw [ha hε huC_m hu0 ht, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_div_assoc, div_div, ← pow_succ]
    have hderiv_sum :
        deriv (fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
          (a j : ℂ) * (iteratedDeriv j u t / (t : ℂ) ^ (2 * m - j + 1))) x =
        ∑ j ∈ Finset.range (m + 1),
          (a j : ℂ) * (iteratedDeriv (j + 1) u x / (x : ℂ) ^ (2 * m - j + 1) -
            ((2 * m - j + 1 : ℕ) : ℂ) *
              (iteratedDeriv j u x / (x : ℂ) ^ (2 * m - j + 2))) := by
      have hdiff_term : ∀ j ∈ Finset.range (m + 1),
          DifferentiableAt ℝ
            (fun t : ℝ ↦ (a j : ℂ) * (iteratedDeriv j u t / (t : ℂ) ^ (2 * m - j + 1))) x := by
        intro j hj
        have hj_lt : j < m + 1 := Finset.mem_range.mp hj
        have hu_j : ContDiff ℝ 1 (iteratedDeriv j u) :=
          contDiff_iteratedDeriv_one j (huC.of_le (by exact_mod_cast hj_lt))
        refine ((hu_j.differentiable (by simp)).differentiableAt.div
          ((Complex.ofRealCLM.differentiableAt).pow _) (pow_ne_zero _ hxc)).const_mul _
      rw [deriv_fun_sum hdiff_term]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m + 1 := Finset.mem_range.mp hj
      have hu_j : ContDiff ℝ 1 (iteratedDeriv j u) :=
        contDiff_iteratedDeriv_one j (huC.of_le (by exact_mod_cast hj_lt))
      rw [deriv_const_mul_field]
      congr 1
      exact divXDeriv_iteratedDeriv_div_pow hu_j (2 * m - j) hx
    dsimp [iterDivXDeriv, divXDeriv]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, hev.deriv_eq, hderiv_sum]
    have hsplit :
        (∑ j ∈ Finset.range (m + 1),
          ((a j : ℂ) * (iteratedDeriv (j + 1) u x / (x : ℂ) ^ (2 * m - j + 1) -
            ((2 * m - j + 1 : ℕ) : ℂ) *
              (iteratedDeriv j u x / (x : ℂ) ^ (2 * m - j + 2))))) =
        (∑ j ∈ Finset.range (m + 1),
          (a j : ℂ) * (iteratedDeriv (j + 1) u x / (x : ℂ) ^ (2 * (m + 1) - (j + 1)))) -
        (∑ j ∈ Finset.range (m + 1),
          (((2 * m - j + 1 : ℕ) : ℝ) * a j : ℝ) *
            (iteratedDeriv j u x / (x : ℂ) ^ (2 * (m + 1) - j))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show 2 * m - j + 1 = 2 * (m + 1) - (j + 1) by omega,
        show 2 * m - j + 2 = 2 * (m + 1) - j by omega]
      push_cast
      ring
    rw [hsplit]
    have hshift :
        (∑ j ∈ Finset.range (m + 1),
          (a j : ℂ) * (iteratedDeriv (j + 1) u x / (x : ℂ) ^ (2 * (m + 1) - (j + 1)))) =
        ∑ j ∈ Finset.range (m + 2),
          ((if j = 0 then (0 : ℝ) else a (j - 1) : ℝ) : ℂ) *
            (iteratedDeriv j u x / (x : ℂ) ^ (2 * (m + 1) - j)) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp
    have hext :
        (∑ j ∈ Finset.range (m + 1),
          (((2 * m - j + 1 : ℕ) : ℝ) * a j : ℝ) *
            (iteratedDeriv j u x / (x : ℂ) ^ (2 * (m + 1) - j))) =
        ∑ j ∈ Finset.range (m + 2),
          ((if j ≤ m then ((2 * m - j + 1 : ℕ) : ℝ) * a j else 0 : ℝ) : ℂ) *
            (iteratedDeriv j u x / (x : ℂ) ^ (2 * (m + 1) - j)) := by
      conv_rhs => rw [Finset.sum_range_succ]
      have hnot : ¬ (m + 1 ≤ m) := by omega
      simp only [hnot, ↓reduceIte, Complex.ofReal_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj_le h)]
    rw [hshift, hext, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [b]
    rw [Complex.ofReal_sub]
    ring

private lemma integrableOn_and_integral_inv_pow_Ioi {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 2 ≤ p) :
    IntegrableOn (fun x : ℝ ↦ (x ^ p)⁻¹) (Set.Ioi ε) volume ∧
      ∫ x in Set.Ioi ε, (x ^ p)⁻¹ = ((p - 1 : ℕ) : ℝ)⁻¹ * (ε ^ (p - 1))⁻¹ := by
  let q : ℕ := p - 1
  have hq : 1 ≤ q := by omega
  have hp_eq : p = q + 1 := by omega
  let G : ℝ → ℝ := fun x : ℝ ↦ -((q : ℝ)⁻¹ * (x ^ q)⁻¹)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ x ∈ Set.Ioi ε, HasDerivAt G ((x ^ p)⁻¹) x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hε hx
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ q) ((q : ℝ) * x ^ (q - 1)) x := by
      refine (((hasDerivAt_id x).pow q).congr_deriv ?_); simp
    have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ q)⁻¹)
        (-((q : ℝ) * x ^ (q - 1)) / (x ^ q) ^ 2) x := hpow.inv (pow_ne_zero q hx_ne)
    refine (hinv.const_mul ((q : ℝ)⁻¹)).neg.congr_deriv ?_
    have hxq : x ^ q = x ^ (q - 1) * x := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
    rw [hp_eq, pow_succ x q, hxq]
    field_simp [hq_ne, hx_ne, pow_ne_zero (q - 1) hx_ne]
  have hcont : ContinuousWithinAt G (Set.Ici ε) ε := by
    refine ContinuousAt.continuousWithinAt ?_
    dsimp [G]
    fun_prop (disch := exact pow_ne_zero q hε.ne')
  have htend : Tendsto G atTop (nhds 0) := by
    have hinv_zero : Tendsto (fun x : ℝ ↦ (x ^ q)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))
    simpa [G] using (hinv_zero.const_mul (q : ℝ)⁻¹).neg
  have hpos : ∀ x ∈ Set.Ioi ε, 0 ≤ (x ^ p)⁻¹ := fun x hx ↦
    inv_nonneg.mpr (pow_nonneg (lt_trans hε hx).le _)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos htend]
  simp [G, q]

private lemma integrableOn_and_integral_inv_abs_pow_ge {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 2 ≤ p) :
    IntegrableOn (fun x : ℝ ↦ (|x| ^ p)⁻¹) {x : ℝ | ε ≤ |x|} volume ∧
      ∫ x in {x : ℝ | ε ≤ |x|}, (|x| ^ p)⁻¹ ≤ 2 * (ε ^ (p - 1))⁻¹ := by
  obtain ⟨hint_pos, hval_pos⟩ := integrableOn_and_integral_inv_pow_Ioi hε hp
  have hint_pos_abs : IntegrableOn (fun x : ℝ ↦ (|x| ^ p)⁻¹) (Set.Ioi ε) volume :=
    hint_pos.congr_fun (fun x hx ↦ by rw [abs_of_pos (lt_trans hε hx)]) measurableSet_Ioi
  have hint_neg : IntegrableOn (fun x : ℝ ↦ (|x| ^ p)⁻¹) (Set.Iio (-ε)) volume := by
    have hmap := hint_pos_abs.comp_neg
    rw [Set.neg_Ioi ε] at hmap
    exact hmap.congr_fun (fun x _ ↦ by simp) measurableSet_Iio
  have hae_eq : ({x : ℝ | ε ≤ |x|} : Set ℝ) =ᵐ[volume] Set.Iio (-ε) ∪ Set.Ioi ε := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    have hsub : {a : ℝ | ¬ (a ∈ ({x : ℝ | ε ≤ |x|} : Set ℝ) ↔ a ∈ Set.Iio (-ε) ∪ Set.Ioi ε)} ⊆
        {-ε, ε} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      by_contra hne
      push Not at hne
      exact hx ⟨fun hle ↦ by
        rcases le_abs.mp hle with h1 | h2
        · exact Or.inr (lt_of_le_of_ne h1 (Ne.symm hne.2))
        · exact Or.inl (lt_of_le_of_ne (by linarith) hne.1),
        by rintro (h1 | h2)
           · rw [abs_of_neg (by linarith)]; linarith
           · rw [abs_of_pos (by linarith)]; linarith⟩
    exact measure_mono_null hsub (measure_union_null (measure_singleton _) (measure_singleton _))
  refine ⟨(hint_neg.union hint_pos_abs).congr_set_ae hae_eq, ?_⟩
  rw [setIntegral_congr_set hae_eq]
  have hdisj : Disjoint (Set.Iio (-ε)) (Set.Ioi ε) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.out, hx2.out]
  rw [setIntegral_union hdisj measurableSet_Ioi hint_neg hint_pos_abs]
  have hneg_eq : ∫ x in Set.Iio (-ε), (|x| ^ p)⁻¹ = ∫ x in Set.Ioi ε, (x ^ p)⁻¹ := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic, ← integral_comp_neg_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [abs_neg, abs_of_pos (lt_trans hε hx)]
  have hpos_eq : ∫ x in Set.Ioi ε, (|x| ^ p)⁻¹ = ∫ x in Set.Ioi ε, (x ^ p)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [abs_of_pos (lt_trans hε hx)]
  rw [hneg_eq, hpos_eq, hval_pos]
  have hq_ge : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ p - 1 by omega)
  have hinv_le : ((p - 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq_ge
  have hpow_nonneg : 0 ≤ (ε ^ (p - 1))⁻¹ := inv_nonneg.mpr (pow_nonneg hε.le _)
  nlinarith

private lemma intervalIntegral_ibp_step {u : ℝ → ℂ} {ε lam R : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (huC : ContDiff ℝ 1 u) (hu0 : ∀ y ∈ Set.Ioo (-ε) ε, u y = 0) :
    ∫ x in (-R)..R, u x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) =
      (divX u R * Complex.exp (-Real.pi * Complex.I * lam * R ^ 2) -
        divX u (-R) * Complex.exp (-Real.pi * Complex.I * lam * (-R) ^ 2)) /
        (-2 * Real.pi * Complex.I * lam) +
      (1 / (2 * Real.pi * Complex.I * lam)) *
        ∫ x in (-R)..R, divXDeriv u x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) := by
  let c : ℂ := -2 * Real.pi * Complex.I * lam
  have hc_ne : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hlam.ne']
  let F : ℝ → ℂ := fun x ↦ divX u x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) / c
  let F' : ℝ → ℂ := fun x ↦
    divXDeriv u x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) / c +
      u x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have hev : F =ᶠ[nhds (0 : ℝ)] fun _ : ℝ ↦ (0 : ℂ) := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨neg_lt_zero.mpr hε, hε⟩] with t ht
        simp [F, divX_eq_zero_of_lt hu0 (abs_lt.mpr ht)]
      have h0 : F' 0 = 0 := by
        simp [F', divXDeriv_eq_zero_of_lt hu0 (abs_lt.mpr ⟨neg_lt_zero.mpr hε, hε⟩),
          hu0 0 ⟨neg_lt_zero.mpr hε, hε⟩]
      rw [h0]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev
    · have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      have huv_eq : (fun t : ℝ ↦ u t / (t : ℂ)) =ᶠ[nhds x] divX u := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hx] with t ht
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h ht).symm
      have hdiv_deriv : HasDerivAt (divX u) (divXDeriv u x) x := by
        have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ u t / (t : ℂ)) x :=
          (huC.differentiable (by simp)).differentiableAt.div Complex.ofRealCLM.differentiableAt hxc
        dsimp [divXDeriv]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
        exact hdiff.hasDerivAt.congr_of_eventuallyEq huv_eq.symm
      have hexp_deriv : HasDerivAt
          (fun t : ℝ ↦ Complex.exp (-Real.pi * Complex.I * lam * (t : ℂ) ^ 2))
          ((c * (x : ℂ)) * Complex.exp (-Real.pi * Complex.I * lam * (x : ℂ) ^ 2)) x := by
        have harg : HasDerivAt (fun t : ℝ ↦ -Real.pi * Complex.I * lam * (t : ℂ) ^ 2)
            (c * (x : ℂ)) x := by
          refine (((Complex.ofRealCLM.hasDerivAt (x := x)).pow 2).const_mul
            (-Real.pi * Complex.I * lam)).congr_deriv ?_
          dsimp [c]; simp only [pow_one, mul_one]; ring
        exact (harg.cexp).congr_deriv (by ring)
      refine ((hdiv_deriv.mul hexp_deriv).div_const c).congr_deriv ?_
      dsimp [F']
      have hdivX_val : divX u x = u x / (x : ℂ) := ite_eq_right_iff.mpr fun h ↦ absurd h hx
      rw [hdivX_val]
      field_simp [hc_ne, hxc]
  have hF'_cont : Continuous F' := by
    have h1 : Continuous (divXDeriv u) := (contDiff_divXDeriv hε huC hu0).continuous
    have h2 : Continuous u := huC.continuous
    dsimp [F']; fun_prop
  have hftc : ∫ x in (-R)..R, F' x = F R - F (-R) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (hF'_cont.intervalIntegrable (-R) R)
  have hsplit : ∫ x in (-R)..R, F' x =
      (∫ x in (-R)..R, divXDeriv u x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) / c) +
      ∫ x in (-R)..R, u x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) := by
    have hc1 : Continuous (fun x : ℝ ↦
        divXDeriv u x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) / c) := by
      have h1 : Continuous (divXDeriv u) := (contDiff_divXDeriv hε huC hu0).continuous; fun_prop
    have hc2 : Continuous (fun x : ℝ ↦
        u x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)) := by
      have h2 : Continuous u := huC.continuous; fun_prop
    exact intervalIntegral.integral_add (hc1.intervalIntegrable (-R) R)
      (hc2.intervalIntegrable (-R) R)
  rw [hftc, intervalIntegral.integral_div c _] at hsplit
  have hsolve : ∫ x in (-R)..R, u x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) =
      (F R - F (-R)) -
        (∫ x in (-R)..R, divXDeriv u x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)) / c :=
    eq_sub_of_add_eq' hsplit.symm
  have hnegR : ((-R : ℝ) : ℂ) ^ 2 = (R : ℂ) ^ 2 := by push_cast; ring
  rw [hsolve]
  dsimp [F, c]
  rw [hnegR]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hlam.ne']
  ring

private lemma tendsto_divX_iterDivXDeriv_atTop_and_atBot {n k : ℕ} {f : ℝ → ℂ} (hn : 1 ≤ n)
    (hfC : InC02n n f) (hfL1 : Integrable f volume) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hk : k < 2 * n) :
    let u := fun x : ℝ ↦ f x * extCutoff ε x
    Tendsto (fun R : ℝ ↦ divX (iterDivXDeriv k u) R) atTop (nhds 0) ∧
      Tendsto (fun R : ℝ ↦ divX (iterDivXDeriv k u) (-R)) atTop (nhds 0) := by
  intro u
  obtain ⟨_, hf_lim⟩ := exists_bound_and_tendsto_of_inC02n hn hfC hfL1
  have huC : ContDiff ℝ (2 * n) u := hfC.1.mul (contDiff_extCutoff ε)
  have hu0 : ∀ y ∈ Set.Ioo (-ε) ε, u y = 0 := fun y hy ↦ by
    simp [u, extCutoff_eq_zero hε (abs_lt.mpr hy).le]
  have hu_eq_f : ∀ {x : ℝ}, 3 ≤ |x| → ∀ j : ℕ, iteratedDeriv j u x = iteratedDeriv j f x := by
    intro x hx j
    have hev : u =ᶠ[nhds x] f := by
      have hopen : IsOpen {y : ℝ | 2 * ε < |y|} := isOpen_lt continuous_const continuous_abs
      have hmem : x ∈ {y : ℝ | 2 * ε < |y|} := by simp only [Set.mem_ofPred_eq]; linarith [hε1]
      filter_upwards [hopen.mem_nhds hmem] with y hy
      simp [u, extCutoff_eq_one hε hy.le]
    exact hev.iteratedDeriv_eq j
  obtain ⟨a, ha⟩ := exists_coeffs_iterDivXDeriv k
  have hlim_cocompact : Tendsto (divX (iterDivXDeriv k u)) (cocompact ℝ) (nhds 0) := by
    have hsum_lim : Tendsto
        (fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
          (a j : ℂ) * (iteratedDeriv j f x / (x : ℂ) ^ (2 * k - j + 1)))
        (cocompact ℝ) (nhds 0) := by
      refine tendsto_finset_sum_fun (Finset.range (k + 1)) fun j hj ↦ ?_
      have hj_le : j ≤ 2 * n := by have := Finset.mem_range.mp hj; omega
      have hf_j : Tendsto (iteratedDeriv j f) (cocompact ℝ) (nhds 0) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · simpa using hf_lim
        · exact hfC.2 j (Finset.mem_Icc.mpr ⟨hj1, hj_le⟩)
      have hpow_lim : Tendsto (fun x : ℝ ↦ ((x : ℂ) ^ (2 * k - j + 1))⁻¹)
          (cocompact ℝ) (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm_eq : (fun x : ℝ ↦ ‖((x : ℂ) ^ (2 * k - j + 1))⁻¹‖) =
            fun x : ℝ ↦ (|x| ^ (2 * k - j + 1))⁻¹ := by
          ext x; rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm_eq]
        exact tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (by omega)).comp tendsto_abs_cocompact)
      have hmul := hf_j.mul hpow_lim
      rw [mul_zero] at hmul
      simpa [div_eq_mul_inv] using hmul.const_mul (a j : ℂ)
    refine hsum_lim.congr' ?_
    filter_upwards [tendsto_abs_cocompact.eventually_gt_atTop 3] with x hx
    have hx_ne : x ≠ 0 := by intro hx0; subst hx0; simp at hx; linarith
    dsimp [divX]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx_ne,
      ha hε (huC.of_le (by exact_mod_cast hk.le)) hu0 hx_ne, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hu_eq_f hx.le j, mul_div_assoc, div_div, ← pow_succ]
  exact ⟨hlim_cocompact.mono_left atTop_le_cocompact,
    (hlim_cocompact.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot⟩

private lemma exists_exterior_decay_const {n : ℕ} {f : ℝ → ℂ} (hn : 1 ≤ n)
    (hfC : InC02n n f) (hfL1 : Integrable f volume) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {ε lam : ℝ}, 0 < ε → ε ≤ 1 → 0 < lam →
      ‖chirpTransform (fun x : ℝ ↦ f x * extCutoff ε x) lam‖ ≤
        C₁ * lam ^ (-(2 * (n : ℝ))) * ε ^ (-((4 * (n : ℝ) - 1))) := by
  let m : ℕ := 2 * n
  obtain ⟨⟨M₀, hM₀_nn, hM₀⟩, _⟩ := exists_bound_and_tendsto_of_inC02n hn hfC hfL1
  obtain ⟨a, ha⟩ := exists_coeffs_iterDivXDeriv m
  have hderiv_f_bound : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, i ≤ m → ‖iteratedDeriv i f x‖ ≤ M := by
    intro i
    by_cases hi : i ≤ m
    · rcases Nat.eq_zero_or_pos i with rfl | hi1
      · exact ⟨M₀, hM₀_nn, fun x _ ↦ by simpa using hM₀ x⟩
      · obtain ⟨M, hM_nn, hM⟩ := exists_bound_iteratedDeriv_of_inC02n hfC hi1 hi
        exact ⟨M, hM_nn, fun x _ ↦ hM x⟩
    · exact ⟨0, le_rfl, fun _ hle ↦ absurd hle hi⟩
  choose Mf hMf_nn hMf using hderiv_f_bound
  choose Bc hBc_nn hBc using exists_bound_iteratedDeriv_extCutoff
  let Mj : ℕ → ℝ := fun j ↦
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mf i * Bc (j - i)
  have hMj_nn : ∀ j, 0 ≤ Mj j := fun j ↦
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMf_nn i)) (hBc_nn (j - i))
  let C_int : ℝ := ∑ j ∈ Finset.range (m + 1), |a j| * (2 * Mj j)
  let C₁ : ℝ := (2 * Real.pi) ^ (-(m : ℝ)) * C_int + 1
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ (2 * Real.pi) ^ (-(m : ℝ)) * C_int :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (hMj_nn j)))
    linarith
  refine ⟨C₁, hC₁_pos, fun {ε lam} hε hε1 hlam ↦ ?_⟩
  let u : ℝ → ℂ := fun x ↦ f x * extCutoff ε x
  have huC : ContDiff ℝ m u := hfC.1.mul (contDiff_extCutoff ε)
  have hu0 : ∀ y ∈ Set.Ioo (-ε) ε, u y = 0 := fun y hy ↦ by
    simp [u, extCutoff_eq_zero hε (abs_lt.mpr hy).le]
  have hu_int : Integrable u volume := by
    refine hfL1.norm.mono'
      (hfL1.aestronglyMeasurable.mul
        (contDiff_extCutoff (m := 0) ε).continuous.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left (norm_extCutoff_le_one ε x) (norm_nonneg (f x))
  have hu_deriv_bound : ∀ j ≤ m, ∀ x : ℝ, ‖iteratedDeriv j u x‖ ≤ Mj j * (ε ^ j)⁻¹ := by
    intro j hj x
    have hmul_eq : iteratedDeriv j u x =
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (j - i) (extCutoff ε) x :=
      iteratedDeriv_mul (hfC.1.of_le (by exact_mod_cast hj)).contDiffAt
        ((contDiff_extCutoff ε).contDiffAt)
    rw [hmul_eq]
    calc ‖∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (j - i) (extCutoff ε) x‖
        ≤ ∑ i ∈ Finset.range (j + 1),
            ‖(j.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (j - i) (extCutoff ε) x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (j + 1),
            ((j.choose i : ℝ) * Mf i * Bc (j - i)) * (ε ^ j)⁻¹ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have h1 : ‖iteratedDeriv i f x‖ ≤ Mf i := hMf i x (hi_le.trans hj)
          have h2 : ‖iteratedDeriv (j - i) (extCutoff ε) x‖ ≤ Bc (j - i) * (ε ^ (j - i))⁻¹ :=
            hBc (j - i) hε hε1 x
          have hpow_le : (ε ^ (j - i))⁻¹ ≤ (ε ^ j)⁻¹ := by
            rw [inv_le_inv₀ (pow_pos hε _) (pow_pos hε _)]
            exact pow_le_pow_of_le_one hε.le hε1 (Nat.sub_le j i)
          have hnonneg1 : 0 ≤ (j.choose i : ℝ) * Mf i :=
            mul_nonneg (Nat.cast_nonneg _) (hMf_nn i)
          calc (j.choose i : ℝ) * ‖iteratedDeriv i f x‖ *
                  ‖iteratedDeriv (j - i) (extCutoff ε) x‖
              ≤ (j.choose i : ℝ) * Mf i * (Bc (j - i) * (ε ^ (j - i))⁻¹) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                    (norm_nonneg _) hnonneg1
            _ ≤ (j.choose i : ℝ) * Mf i * (Bc (j - i) * (ε ^ j)⁻¹) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hpow_le (hBc_nn (j - i))) hnonneg1
            _ = ((j.choose i : ℝ) * Mf i * Bc (j - i)) * (ε ^ j)⁻¹ := by ring
      _ = Mj j * (ε ^ j)⁻¹ := by rw [← Finset.sum_mul]
  let term : ℕ → ℝ → ℂ := fun j x ↦
    if x = 0 then 0 else (a j : ℂ) * (iteratedDeriv j u x / (x : ℂ) ^ (2 * m - j))
  have hterm_supp : ∀ j : ℕ, ∀ x : ℝ, |x| < ε → term j x = 0 := by
    intro j x hx
    dsimp [term]
    split_ifs with hx0
    · rfl
    · have hev : u =ᶠ[nhds x] fun _ : ℝ ↦ (0 : ℂ) := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo (abs_lt.mp hx)] with y hy
        exact hu0 y hy
      rw [hev.iteratedDeriv_eq j]; simp
  have hterm_dom : ∀ j ∈ Finset.range (m + 1),
      Integrable (term j) volume ∧
        ∫ x : ℝ, ‖term j x‖ ≤ |a j| * (2 * Mj j) * ε ^ (-((4 * (n : ℝ) - 1))) := by
    intro j hj
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hp_ge : 2 ≤ 2 * m - j := by omega
    obtain ⟨hint_pow, hval_pow⟩ := integrableOn_and_integral_inv_abs_pow_ge hε hp_ge
    let S : Set ℝ := {x : ℝ | ε ≤ |x|}
    have hS_meas : MeasurableSet S := (isClosed_le continuous_const continuous_abs).measurableSet
    have hcoef_nn : 0 ≤ |a j| * (Mj j * (ε ^ j)⁻¹) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (hMj_nn j) (by positivity))
    let dom : ℝ → ℝ :=
      S.indicator (fun x : ℝ ↦ |a j| * (Mj j * (ε ^ j)⁻¹) * (|x| ^ (2 * m - j))⁻¹)
    have hdom_int : Integrable dom volume := by
      rw [integrable_indicator_iff hS_meas]; exact hint_pow.const_mul _
    have hcont_j : Continuous (iteratedDeriv j u) :=
      huC.continuous_iteratedDeriv (m := j) (by exact_mod_cast hj_le)
    have hmeas : AEStronglyMeasurable (term j) volume := by
      have hpow_meas : Measurable (fun x : ℝ ↦ ((x : ℂ) ^ (2 * m - j))⁻¹) :=
        ((Complex.continuous_ofReal.pow _).measurable).inv
      have hmeas_div : AEStronglyMeasurable
          (fun x : ℝ ↦ (a j : ℂ) * (iteratedDeriv j u x / (x : ℂ) ^ (2 * m - j))) volume := by
        simpa [div_eq_mul_inv] using
          (hcont_j.aestronglyMeasurable.mul hpow_meas.aestronglyMeasurable).const_mul (a j : ℂ)
      have heq_ae :
          (fun x : ℝ ↦ (a j : ℂ) * (iteratedDeriv j u x / (x : ℂ) ^ (2 * m - j))) =ᵐ[volume]
            term j := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hx).symm
      exact hmeas_div.congr heq_ae
    have hptj : ∀ x : ℝ, ‖term j x‖ ≤ dom x := by
      intro x
      by_cases hx : |x| < ε
      · rw [hterm_supp j x hx, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hcoef_nn (by positivity)) x
      · push Not at hx
        have hx0 : x ≠ 0 := fun h ↦ by subst h; simp at hx; linarith
        dsimp [dom, S, term]
        rw [Set.indicator_of_mem hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx0,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow, Complex.norm_real,
          Real.norm_eq_abs]
        have h1 := hu_deriv_bound j hj_le x
        calc |a j| * (‖iteratedDeriv j u x‖ / |x| ^ (2 * m - j))
            = |a j| * ‖iteratedDeriv j u x‖ * (|x| ^ (2 * m - j))⁻¹ := by ring
          _ ≤ |a j| * (Mj j * (ε ^ j)⁻¹) * (|x| ^ (2 * m - j))⁻¹ := by gcongr
    have hint_j : Integrable (term j) volume :=
      hdom_int.mono' hmeas (Eventually.of_forall hptj)
    have hpow_comb : (ε ^ j)⁻¹ * (ε ^ (2 * m - j - 1))⁻¹ = ε ^ (-((4 * (n : ℝ) - 1))) := by
      rw [← mul_inv, ← pow_add, show j + (2 * m - j - 1) = 4 * n - 1 by omega,
        ← Real.rpow_natCast ε (4 * n - 1), ← Real.rpow_neg hε.le]
      congr 1; rw [Nat.cast_sub (by omega : 1 ≤ 4 * n)]; push_cast; ring
    refine ⟨hint_j, ?_⟩
    calc ∫ x : ℝ, ‖term j x‖ ≤ ∫ x : ℝ, dom x := integral_mono hint_j.norm hdom_int hptj
      _ = |a j| * (Mj j * (ε ^ j)⁻¹) * ∫ x in S, (|x| ^ (2 * m - j))⁻¹ := by
          rw [integral_indicator hS_meas, integral_const_mul]
      _ ≤ |a j| * (Mj j * (ε ^ j)⁻¹) * (2 * (ε ^ (2 * m - j - 1))⁻¹) :=
          mul_le_mul_of_nonneg_left hval_pow hcoef_nn
      _ = |a j| * (2 * Mj j) * ((ε ^ j)⁻¹ * (ε ^ (2 * m - j - 1))⁻¹) := by ring
      _ = |a j| * (2 * Mj j) * ε ^ (-((4 * (n : ℝ) - 1))) := by rw [hpow_comb]
  have hQ_eq : iterDivXDeriv m u = fun x : ℝ ↦ ∑ j ∈ Finset.range (m + 1), term j x := by
    ext x
    by_cases hx : x = 0
    · subst hx
      have h0 : iterDivXDeriv m u 0 = 0 :=
        (iterDivXDeriv_eq_zero_and_contDiff hε huC hu0 m le_rfl).2 0 ⟨neg_lt_zero.mpr hε, hε⟩
      simp [h0, term]
    · rw [ha hε huC hu0 hx]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [term]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  have hQ_int : Integrable (iterDivXDeriv m u) volume := by
    rw [hQ_eq]; exact integrable_finset_sum_fun _ fun j hj ↦ (hterm_dom j hj).1
  have hQ_norm_bound : ∫ x : ℝ, ‖iterDivXDeriv m u x‖ ≤ C_int * ε ^ (-((4 * (n : ℝ) - 1))) := by
    have hpt : ∀ x : ℝ, ‖iterDivXDeriv m u x‖ ≤ ∑ j ∈ Finset.range (m + 1), ‖term j x‖ := fun x ↦ by
      rw [hQ_eq]; exact norm_sum_le _ _
    have hsum_int : Integrable (fun x : ℝ ↦ ∑ j ∈ Finset.range (m + 1), ‖term j x‖) volume :=
      integrable_finset_sum_fun _ fun j hj ↦ (hterm_dom j hj).1.norm
    calc ∫ x : ℝ, ‖iterDivXDeriv m u x‖
        ≤ ∑ j ∈ Finset.range (m + 1), ∫ x : ℝ, ‖term j x‖ :=
          (integral_mono hQ_int.norm hsum_int hpt).trans_eq
            (integral_finset_sum_fun _ fun j hj ↦ (hterm_dom j hj).1.norm)
      _ ≤ ∑ j ∈ Finset.range (m + 1), |a j| * (2 * Mj j) * ε ^ (-((4 * (n : ℝ) - 1))) :=
          Finset.sum_le_sum fun j hj ↦ (hterm_dom j hj).2
      _ = C_int * ε ^ (-((4 * (n : ℝ) - 1))) := by dsimp [C_int]; rw [← Finset.sum_mul]
  let c : ℂ := 2 * Real.pi * Complex.I * lam
  have hc_ne : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hlam.ne']
  have hibp_ind : ∀ k ≤ m, ∃ B : ℝ → ℂ, Tendsto B atTop (nhds 0) ∧
      ∀ R : ℝ, ∫ x in (-R)..R, u x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) =
        B R + (c ^ k)⁻¹ *
          ∫ x in (-R)..R,
            iterDivXDeriv k u x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro _; refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun R ↦ by simp [iterDivXDeriv]⟩
    | succ k ih =>
      intro hk
      obtain ⟨B, hB_lim, hB_eq⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hC_k, h0_k⟩ := iterDivXDeriv_eq_zero_and_contDiff hε huC hu0 k (Nat.le_of_succ_le hk)
      have hC_k1 : ContDiff ℝ 1 (iterDivXDeriv k u) :=
        hC_k.of_le (by exact_mod_cast (show 1 ≤ m - k by omega))
      obtain ⟨hdiv_top, hdiv_bot⟩ :=
        tendsto_divX_iterDivXDeriv_atTop_and_atBot hn hfC hfL1 hε hε1 hk
      let stepB : ℝ → ℂ := fun R ↦
        (c ^ k)⁻¹ *
          ((divX (iterDivXDeriv k u) R * Complex.exp (-Real.pi * Complex.I * lam * R ^ 2) -
            divX (iterDivXDeriv k u) (-R) *
              Complex.exp (-Real.pi * Complex.I * lam * (-R) ^ 2)) / (-c))
      have hstep_lim : Tendsto stepB atTop (nhds 0) := by
        have h1 : Tendsto
            (fun R : ℝ ↦ divX (iterDivXDeriv k u) R *
              Complex.exp (-Real.pi * Complex.I * lam * R ^ 2))
            atTop (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hnorm : (fun R : ℝ ↦
              ‖divX (iterDivXDeriv k u) R * Complex.exp (-Real.pi * Complex.I * lam * R ^ 2)‖) =
              fun R : ℝ ↦ ‖divX (iterDivXDeriv k u) R‖ := by
            ext R; rw [norm_mul, norm_chirpKernel, mul_one]
          rw [hnorm]
          simpa using hdiv_top.norm
        have h2 : Tendsto
            (fun R : ℝ ↦ divX (iterDivXDeriv k u) (-R) *
              Complex.exp (-Real.pi * Complex.I * lam * (-R) ^ 2))
            atTop (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hnorm : (fun R : ℝ ↦
              ‖divX (iterDivXDeriv k u) (-R) *
                Complex.exp (-Real.pi * Complex.I * lam * (-R) ^ 2)‖) =
              fun R : ℝ ↦ ‖divX (iterDivXDeriv k u) (-R)‖ := by
            ext R; rw [norm_mul, neg_sq, norm_chirpKernel, mul_one]
          rw [hnorm]
          simpa using hdiv_bot.norm
        have hdiff := h1.sub h2
        rw [sub_zero] at hdiff
        simpa [stepB] using (hdiff.div_const (-c)).const_mul (c ^ k)⁻¹
      refine ⟨fun R ↦ B R + stepB R, by simpa using hB_lim.add hstep_lim, fun R ↦ ?_⟩
      have hc_pow : (c ^ (k + 1))⁻¹ = (c ^ k)⁻¹ * c⁻¹ := by
        rw [pow_succ, mul_inv_rev, mul_comm]
      rw [hB_eq R, intervalIntegral_ibp_step hε hlam hC_k1 h0_k, hc_pow]
      dsimp [stepB, iterDivXDeriv, c]
      ring
  obtain ⟨B, hB_lim, hB_eq⟩ := hibp_ind m le_rfl
  have hlim_lhs := tendsto_intervalIntegral_symm (integrable_chirpKernel_mul hu_int lam)
  have hlim_rhs : Tendsto
      (fun R : ℝ ↦ B R + (c ^ m)⁻¹ *
        ∫ x in (-R)..R, iterDivXDeriv m u x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2))
      atTop (nhds ((c ^ m)⁻¹ * chirpTransform (iterDivXDeriv m u) lam)) := by
    simpa [chirpTransform_apply] using
      hB_lim.add ((tendsto_intervalIntegral_symm (integrable_chirpKernel_mul hQ_int lam)).const_mul
        (c ^ m)⁻¹)
  have hct_eq : chirpTransform u lam = (c ^ m)⁻¹ * chirpTransform (iterDivXDeriv m u) lam :=
    tendsto_nhds_unique (hlim_lhs.congr hB_eq) hlim_rhs
  have hc_norm : ‖(c ^ m)⁻¹‖ = (2 * Real.pi) ^ (-(m : ℝ)) * lam ^ (-(2 * (n : ℝ))) := by
    rw [norm_inv, norm_pow]
    have hcn : ‖c‖ = 2 * Real.pi * lam := by
      have hc_eq : c = ((2 * Real.pi * lam : ℝ) : ℂ) * Complex.I := by dsimp [c]; push_cast; ring
      rw [hc_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    rw [hcn, mul_pow, mul_inv, ← Real.rpow_natCast (2 * Real.pi) m, ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast lam m, ← Real.rpow_neg hlam.le]
    dsimp [m]; push_cast; rfl
  calc ‖chirpTransform u lam‖
      = ‖(c ^ m)⁻¹‖ * ‖chirpTransform (iterDivXDeriv m u) lam‖ := by rw [hct_eq, norm_mul]
    _ ≤ ((2 * Real.pi) ^ (-(m : ℝ)) * lam ^ (-(2 * (n : ℝ)))) *
          (∫ x : ℝ, ‖iterDivXDeriv m u x‖) := by
        rw [hc_norm]
        exact mul_le_mul_of_nonneg_left (norm_chirpTransform_le_integral_norm _ lam) (by positivity)
    _ ≤ ((2 * Real.pi) ^ (-(m : ℝ)) * lam ^ (-(2 * (n : ℝ)))) *
          (C_int * ε ^ (-((4 * (n : ℝ) - 1)))) := by gcongr
    _ = ((2 * Real.pi) ^ (-(m : ℝ)) * C_int) *
          lam ^ (-(2 * (n : ℝ))) * ε ^ (-((4 * (n : ℝ) - 1))) := by ring
    _ ≤ C₁ * lam ^ (-(2 * (n : ℝ))) * ε ^ (-((4 * (n : ℝ) - 1))) := by
        dsimp [C₁]; gcongr; linarith

/-! ### Interior Taylor Expansion and Symmetry -/

private def taylorPolyAtZero (n : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (2 * n), (((k.factorial : ℝ)⁻¹ * x ^ k) : ℂ) * iteratedDeriv k f 0

private lemma taylorPolyAtZero_eq_taylorWithinEval {n : ℕ} {f : ℝ → ℂ} (hn : 1 ≤ n)
    (hfC : ContDiff ℝ (2 * n) f) (x : ℝ) :
    taylorPolyAtZero n f x = taylorWithinEval f (2 * n - 1) (Set.Icc (0 : ℝ) 2) 0 x := by
  have hm : 2 * n - 1 + 1 = 2 * n := by omega
  rw [taylor_within_apply, hm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ 2 * n := by have := Finset.mem_range.mp hk; omega
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2))
    (hfC.of_le (by exact_mod_cast hk_le)).contDiffAt
    ⟨le_rfl, by norm_num⟩, sub_zero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_pow]

private lemma iteratedDeriv_comp_neg (f : ℝ → ℂ) (k : ℕ) (y : ℝ) :
    iteratedDeriv k (fun z : ℝ ↦ f (-z)) y = (-1 : ℂ) ^ k * iteratedDeriv k f (-y) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun z : ℝ ↦ f (-z)) =
        fun z : ℝ ↦ (-1 : ℂ) ^ k * iteratedDeriv k f (-z) := funext ih
    rw [heq, deriv_const_mul_field]
    have hderiv :
        deriv (fun z : ℝ ↦ iteratedDeriv k f (-z)) y = -deriv (iteratedDeriv k f) (-y) := by
      by_cases hd : DifferentiableAt ℝ (iteratedDeriv k f) (-y)
      · have hcomp := hd.hasDerivAt.scomp y (hasDerivAt_neg y)
        simpa [Function.comp_def, neg_one_smul] using hcomp.deriv
      · have hnd : ¬ DifferentiableAt ℝ (fun z : ℝ ↦ iteratedDeriv k f (-z)) y := by
          intro hdy
          have hdy' : DifferentiableAt ℝ (fun z : ℝ ↦ iteratedDeriv k f (-z)) (-(-y)) := by
            rwa [neg_neg]
          have hcomp := hdy'.hasDerivAt.scomp (-y) (hasDerivAt_neg (-y))
          have hcomp_eq : ((fun z : ℝ ↦ iteratedDeriv k f (-z)) ∘ fun z : ℝ ↦ -z) =
              iteratedDeriv k f := by ext z; simp
          rw [hcomp_eq] at hcomp
          exact hd hcomp.differentiableAt
        rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, neg_zero]
    rw [hderiv, pow_succ]
    ring

private lemma exists_taylor_bound_Icc_two {n : ℕ} {f : ℝ → ℂ} (hn : 1 ≤ n)
    (hfC : ContDiff ℝ (2 * n) f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (-2 : ℝ) 2,
      ‖f x - taylorPolyAtZero n f x‖ ≤ M * |x| ^ (2 * n) := by
  have hm : 2 * n - 1 + 1 = 2 * n := by omega
  have hC_pos_ex : ∃ C, ∀ x ∈ Set.Icc (0 : ℝ) 2,
      ‖f x - taylorWithinEval f (2 * n - 1) (Set.Icc 0 2) 0 x‖ ≤
        C * (x - 0) ^ (2 * n - 1 + 1) := by
    refine exists_taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 2) (n := 2 * n - 1) ?_
    exact hfC.contDiffOn.of_le (by exact_mod_cast hm.le)
  obtain ⟨C_pos, hC_pos⟩ := hC_pos_ex
  let f_neg : ℝ → ℂ := fun y : ℝ ↦ f (-y)
  have hf_negC : ContDiff ℝ (2 * n) f_neg := hfC.comp contDiff_neg
  have hC_neg_ex : ∃ C, ∀ x ∈ Set.Icc (0 : ℝ) 2,
      ‖f_neg x - taylorWithinEval f_neg (2 * n - 1) (Set.Icc 0 2) 0 x‖ ≤
        C * (x - 0) ^ (2 * n - 1 + 1) := by
    refine exists_taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 2) (n := 2 * n - 1) ?_
    exact hf_negC.contDiffOn.of_le (by exact_mod_cast hm.le)
  obtain ⟨C_neg, hC_neg⟩ := hC_neg_ex
  refine ⟨max (max C_pos C_neg) 0, le_max_right _ _, fun x hx ↦ ?_⟩
  rcases le_total 0 x with hx0 | hx0
  · have h1 := hC_pos x ⟨hx0, hx.2⟩
    rw [← taylorPolyAtZero_eq_taylorWithinEval hn hfC x, sub_zero, hm] at h1
    rw [abs_of_nonneg hx0]
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (pow_nonneg hx0 _))
  · have h1 := hC_neg (-x) ⟨neg_nonneg.mpr hx0, by linarith [hx.1]⟩
    rw [← taylorPolyAtZero_eq_taylorWithinEval hn hf_negC (-x), sub_zero, hm] at h1
    have hpoly_eq : taylorPolyAtZero n f_neg (-x) = taylorPolyAtZero n f x := by
      dsimp [taylorPolyAtZero, f_neg]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDeriv_comp_neg f k 0, neg_zero]
      push_cast
      have hpow : (-1 : ℂ) ^ k * (- (x : ℂ)) ^ k = (x : ℂ) ^ k := by rw [← mul_pow]; ring
      calc ((k.factorial : ℂ)⁻¹ * (- (x : ℂ)) ^ k) * ((-1 : ℂ) ^ k * iteratedDeriv k f 0)
          = (k.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ k * (- (x : ℂ)) ^ k) * iteratedDeriv k f 0 := by ring
        _ = (k.factorial : ℂ)⁻¹ * (x : ℂ) ^ k * iteratedDeriv k f 0 := by rw [hpow]
    rw [show f_neg (-x) = f x by simp [f_neg], hpoly_eq] at h1
    rw [abs_of_nonpos hx0]
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (pow_nonneg (neg_nonneg.mpr hx0) _))

private lemma integral_odd_mul_cutoff_chirp_eq_zero {k : ℕ} (hk : Odd k) (ε lam : ℝ) :
    ∫ x : ℝ, (x : ℂ) ^ k * cutoff ε x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) = 0 := by
  let g : ℝ → ℂ := fun x ↦
    (x : ℂ) ^ k * cutoff ε x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)
  have hodd : ∀ x : ℝ, g (-x) = -g x := fun x ↦ by
    dsimp [g]; rw [Complex.ofReal_neg, hk.neg_pow, cutoff_even, neg_sq]; ring
  have hcomp : (∫ x : ℝ, g (-x)) = ∫ x : ℝ, g x := by
    have hcont : Continuous g := by
      dsimp [g]; have hc := (contDiff_cutoff (m := 0) ε).continuous; fun_prop
    calc (∫ x : ℝ, g (-x))
        = ∫ x : ℝ, g x ∂(Measure.map (Neg.neg : ℝ → ℝ) volume) :=
          (integral_map measurable_neg.aemeasurable hcont.aestronglyMeasurable).symm
      _ = ∫ x : ℝ, g x := by rw [Measure.map_neg_eq_self volume]
  simp_rw [hodd, integral_neg] at hcomp
  have h2 : (2 : ℂ) * ∫ x : ℝ, g x = 0 := by linear_combination -hcomp
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma integrable_mul_cutoff {g : ℝ → ℂ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : ℝ ↦ g x * cutoff ε x) volume := by
  have hsupp : HasCompactSupport (fun x : ℝ ↦ g x * cutoff ε x) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2 * ε) (b := 2 * ε))
      fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hmem
    simp only [Set.mem_Icc, not_and_or, not_le] at hmem
    have habs : 2 * ε ≤ |x| := by
      rcases hmem with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hx (by simp [cutoff_eq_zero hε habs])
  exact (hg.mul (contDiff_cutoff (m := 0) ε).continuous).integrable_of_hasCompactSupport hsupp

private lemma norm_chirpTransform_interior_le {n : ℕ} {f : ℝ → ℂ} (hn : 1 ≤ n)
    (hfC : ContDiff ℝ (2 * n) f) (hvanish : ∀ j < n, iteratedDeriv (2 * j) f 0 = 0) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {ε lam : ℝ}, 0 < ε → ε ≤ 1 →
      ‖chirpTransform (fun x : ℝ ↦ f x * cutoff ε x) lam‖ ≤ C₂ * ε ^ (2 * (n : ℝ) + 1) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_taylor_bound_Icc_two hn hfC
  let C₂ : ℝ := M * (2 : ℝ) ^ (2 * n + 2) + 1
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₂, hC₂_pos, fun {ε lam} hε hε1 ↦ ?_⟩
  let P : ℝ → ℂ := taylorPolyAtZero n f
  let E : ℝ → ℂ := fun x ↦ Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)
  have hP_cont : Continuous P := continuous_finset_sum_fun _ fun k _ ↦ by fun_prop
  have hint_P : Integrable (fun x : ℝ ↦ P x * cutoff ε x * E x) volume :=
    integrable_chirpKernel_mul (integrable_mul_cutoff hP_cont hε) lam
  have hint_rem : Integrable (fun x : ℝ ↦ (f x - P x) * cutoff ε x * E x) volume :=
    integrable_chirpKernel_mul (integrable_mul_cutoff (hfC.continuous.sub hP_cont) hε) lam
  have hsplit : chirpTransform (fun x : ℝ ↦ f x * cutoff ε x) lam =
      (∫ x : ℝ, P x * cutoff ε x * E x) + ∫ x : ℝ, (f x - P x) * cutoff ε x * E x := by
    rw [chirpTransform_apply, ← integral_add hint_P hint_rem]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp [E]; ring
  have hP_zero : ∫ x : ℝ, P x * cutoff ε x * E x = 0 := by
    have hsum_eq : (fun x : ℝ ↦ P x * cutoff ε x * E x) =
        fun x : ℝ ↦ ∑ k ∈ Finset.range (2 * n),
          ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0) * ((x : ℂ) ^ k * cutoff ε x * E x) := by
      ext x; dsimp [P, taylorPolyAtZero]; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
    have hterm_int : ∀ k ∈ Finset.range (2 * n),
        Integrable (fun x : ℝ ↦
          ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0) *
            ((x : ℂ) ^ k * cutoff ε x * E x)) volume := by
      intro k _
      have h1 := integrable_chirpKernel_mul
        (integrable_mul_cutoff (Complex.continuous_ofReal.pow k) hε) lam
      simpa [E, mul_assoc] using h1.const_mul ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0)
    rw [hsum_eq, integral_finset_sum_fun _ hterm_int]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [integral_const_mul]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hodd
    · have hj_lt : j < n := by have := Finset.mem_range.mp hk; omega
      rw [show j + j = 2 * j by ring, hvanish j hj_lt, mul_zero, zero_mul]
    · dsimp [E]; rw [integral_odd_mul_cutoff_chirp_eq_zero hodd ε lam, mul_zero]
  rw [hsplit, hP_zero, zero_add]
  let S : Set ℝ := Set.Icc (-2 * ε) (2 * ε)
  let B : ℝ := M * (2 * ε) ^ (2 * n)
  have hdom_int : Integrable (S.indicator (fun _ : ℝ ↦ B)) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hpt : ∀ x : ℝ, ‖(f x - P x) * cutoff ε x * E x‖ ≤ S.indicator (fun _ : ℝ ↦ B) x := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, norm_mul, norm_mul, norm_chirpKernel, mul_one]
      have hx2 : x ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have habs_le : |x| ≤ 2 * ε := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      calc ‖f x - P x‖ * ‖cutoff ε x‖
          ≤ (M * |x| ^ (2 * n)) * 1 :=
            mul_le_mul (hM x hx2) (norm_cutoff_le_one ε x) (norm_nonneg _) (by positivity)
        _ ≤ M * (2 * ε) ^ (2 * n) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs_le _) hM_nn
    · rw [Set.indicator_of_notMem hx]
      simp only [S, Set.mem_Icc, not_and_or, not_le] at hx
      have habs : 2 * ε ≤ |x| := by
        rcases hx with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [cutoff_eq_zero hε habs]
  calc ‖∫ x : ℝ, (f x - P x) * cutoff ε x * E x‖
      ≤ ∫ x : ℝ, ‖(f x - P x) * cutoff ε x * E x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, S.indicator (fun _ : ℝ ↦ B) x := integral_mono hint_rem.norm hdom_int hpt
    _ = (M * (2 : ℝ) ^ (2 * n + 2)) * ε ^ (2 * (n : ℝ) + 1) := by
        rw [integral_indicator measurableSet_Icc]
        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
          Set.univ_inter, Real.volume_real_Icc]
        have hlen : max (2 * ε - -2 * ε) 0 = 4 * ε := by
          rw [show 2 * ε - -2 * ε = 4 * ε by ring]; exact max_eq_left (by positivity)
        rw [hlen, smul_eq_mul]; dsimp [B]
        rw [show ε ^ (2 * (n : ℝ) + 1) = ε ^ (2 * n) * ε by
          rw [Real.rpow_add hε, show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast, Real.rpow_one]]
        ring
    _ ≤ C₂ * ε ^ (2 * (n : ℝ) + 1) := by
        dsimp [C₂]; have : 0 ≤ ε ^ (2 * (n : ℝ) + 1) := Real.rpow_nonneg hε.le _; nlinarith

/-! ### Proposition 5: Decay of the Chirp Transform under Even-Order Vanishing at `0` -/

/-- **Proposition 5 (`prop2`, `arxiv.tex:360-396`)**: suppose `1 ≤ n`, `f ∈ C₀^{2n}(ℝ) ∩ L¹(ℝ)`,
and `f(0) = f''(0) = ⋯ = f^{(2n-2)}(0) = 0` (the paper's extra assumption `f^{(2n)}(0) ≠ 0` is not
needed in the proof and is dropped). Then there exists a constant `C > 0` (depending on `n` and `f`)
such that for all `λ > 0`, `‖Tf(λ)‖ ≤ C * λ^{-(2n+1)/3}`. -/
theorem norm_chirpTransform_le_of_vanish_origin {n : ℕ} {f : ℝ → ℂ} (hn : 1 ≤ n)
    (hfC : InC02n n f) (hfL1 : MeasureTheory.Integrable f MeasureTheory.volume)
    (hvanish : ∀ j < n, iteratedDeriv (2 * j) f 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 0 < lam →
      ‖chirpTransform f lam‖ ≤ C * lam ^ (-((2 * (n : ℝ) + 1) / 3)) := by
  obtain ⟨C₁, hC₁, h_ext⟩ := exists_exterior_decay_const hn hfC hfL1
  obtain ⟨C₂, hC₂, h_int⟩ := norm_chirpTransform_interior_le hn hfC.1 hvanish
  let I₁ : ℝ := ∫ x : ℝ, ‖f x‖
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ norm_nonneg _
  let C : ℝ := max (C₁ + C₂) I₁ + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max (C₁ + C₂) I₁ := le_trans hI₁_nn (le_max_right _ _)
    linarith
  refine ⟨C, hC_pos, fun lam hlam ↦ ?_⟩
  rcases le_total 1 lam with hlam1 | hlam1
  · let ε : ℝ := lam ^ (-(1 / 3 : ℝ))
    have hε : 0 < ε := Real.rpow_pos_of_pos hlam _
    have hε1 : ε ≤ 1 := by
      calc lam ^ (-(1 / 3 : ℝ))
          ≤ (1 : ℝ) ^ (-(1 / 3 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one hlam1 (by norm_num)
        _ = 1 := Real.one_rpow _
    let f_in : ℝ → ℂ := fun x ↦ f x * cutoff ε x
    let f_out : ℝ → ℂ := fun x ↦ f x * extCutoff ε x
    have hf_in_int : Integrable f_in volume := by
      refine hfL1.norm.mono'
        (hfL1.aestronglyMeasurable.mul
          (contDiff_cutoff (m := 0) ε).continuous.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_left (norm_cutoff_le_one ε x) (norm_nonneg (f x))
    have hf_out_int : Integrable f_out volume := by
      refine hfL1.norm.mono'
        (hfL1.aestronglyMeasurable.mul
          (contDiff_extCutoff (m := 0) ε).continuous.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_left (norm_extCutoff_le_one ε x) (norm_nonneg (f x))
    have hdecomp : chirpTransform f lam = chirpTransform f_in lam + chirpTransform f_out lam := by
      rw [chirpTransform_apply, chirpTransform_apply, chirpTransform_apply,
        ← integral_add (integrable_chirpKernel_mul hf_in_int lam)
          (integrable_chirpKernel_mul hf_out_int lam)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp [f_in, f_out, extCutoff]; ring
    have hexp1 : lam ^ (-(2 * (n : ℝ))) * ε ^ (-((4 * (n : ℝ) - 1))) =
        lam ^ (-((2 * (n : ℝ) + 1) / 3)) := by
      dsimp [ε]; rw [← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]; congr 1; ring
    have hexp2 : ε ^ (2 * (n : ℝ) + 1) = lam ^ (-((2 * (n : ℝ) + 1) / 3)) := by
      dsimp [ε]; rw [← Real.rpow_mul hlam.le]; congr 1; ring
    calc ‖chirpTransform f lam‖
        ≤ ‖chirpTransform f_in lam‖ + ‖chirpTransform f_out lam‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ ≤ C₂ * ε ^ (2 * (n : ℝ) + 1) +
            C₁ * lam ^ (-(2 * (n : ℝ))) * ε ^ (-((4 * (n : ℝ) - 1))) :=
          add_le_add (h_int hε hε1) (h_ext hε hε1 hlam)
      _ = C₂ * lam ^ (-((2 * (n : ℝ) + 1) / 3)) +
            C₁ * (lam ^ (-(2 * (n : ℝ))) * ε ^ (-((4 * (n : ℝ) - 1)))) := by
          rw [hexp2]; ring
      _ = (C₁ + C₂) * lam ^ (-((2 * (n : ℝ) + 1) / 3)) := by rw [hexp1]; ring
      _ ≤ C * lam ^ (-((2 * (n : ℝ) + 1) / 3)) := by
          have hC_ge : C₁ + C₂ ≤ C := by dsimp [C]; linarith [le_max_left (C₁ + C₂) I₁]
          exact mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hlam.le _)
  · have hpow_ge : 1 ≤ lam ^ (-((2 * (n : ℝ) + 1) / 3)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc ‖chirpTransform f lam‖
        ≤ I₁ := norm_chirpTransform_le_integral_norm f lam
      _ = I₁ * 1 := (mul_one I₁).symm
      _ ≤ I₁ * lam ^ (-((2 * (n : ℝ) + 1) / 3)) :=
          mul_le_mul_of_nonneg_left hpow_ge hI₁_nn
      _ ≤ C * lam ^ (-((2 * (n : ℝ) + 1) / 3)) := by
          have hC_ge : I₁ ≤ C := by dsimp [C]; linarith [le_max_right (C₁ + C₂) I₁]
          exact mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hlam.le _)

end Papers.arxiv_2112_01857
