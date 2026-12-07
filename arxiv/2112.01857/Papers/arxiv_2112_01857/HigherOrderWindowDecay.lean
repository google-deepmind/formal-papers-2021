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

public import Papers.arxiv_2112_01857.HigherOrderDecay
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Chirplet Transform Decay for Higher-Order Gaussian Windows

This module formalizes Corollary 2 (`corollary of prop2`, `arxiv.tex:611-617`) of Chen and Wu
(`arXiv:2112.01857v2`), establishing `O(λ^{-(2n+1)/3})` chirp-rate decay of the chirplet transform
when the window is `g(x) = x^{2n} exp(-π α x²)` and `f ∈ C₀^{2n}(ℝ) ∩ L¹(ℝ)`, together with an
explicit counterexample showing that the literal statement assuming only `f ∈ C^{2n}(ℝ) ∩ S'(ℝ)`
and `f ∈ L¹(ℝ)` fails.

## Main declarations

- `Papers.«arxiv-2112.01857».evenPowGaussianWindow`: the higher-order Gaussian window
  `x ↦ x^{2n} exp(-π α x²)` in `𝓢(ℝ, ℂ)`.
- `Papers.«arxiv-2112.01857».norm_chirpletTransform_evenPowGaussian_le`: `O(λ^{-(2n+1)/3})`
  chirp-rate decay of the chirplet transform `T_f^{(g)}(t, ξ, λ)` with window
  `g(x) = x^{2n} exp(-π α x²)` whenever `f ∈ C₀^{2n}(ℝ) ∩ L¹(ℝ)` (for all `t, ξ ∈ ℝ`).
- `Papers.«arxiv-2112.01857».corollary2_counterexample`: counterexample to the literal statement
  of Corollary 2 (`arxiv.tex:611-617`) without `C₀^{2n}(ℝ)` derivative decay/boundedness.

## Source correspondence

- Corollary 2 (`corollary of prop2`, `arxiv.tex:611-617`): `evenPowGaussianWindow`,
  `norm_chirpletTransform_evenPowGaussian_le` (repaired under `C₀^{2n}(ℝ) ∩ L¹(ℝ)`),
  `corollary2_counterexample` (refuting the literal `C^{2n}(ℝ) ∩ L¹(ℝ) ∩ S'(ℝ)` statement).
-/

public section

noncomputable section

namespace Papers.arxiv_2112_01857

open Complex MeasureTheory SchwartzMap Filter Topology

/-! ### Local Helpers -/

private lemma norm_cexp_real_mul_I (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

private lemma tendsto_abs_cocompact : Tendsto (fun x : ℝ ↦ |x|) (cocompact ℝ) atTop := by
  rw [tendsto_atTop]; intro B
  refine mem_cocompact.mpr ⟨Set.Icc (-(max B 0)) (max B 0), isCompact_Icc, fun x hx ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
  simp only [Set.mem_ofPred_eq]
  rcases hx with hx1 | hx2
  · rw [abs_of_neg (by linarith [le_max_right B 0])]; linarith [le_max_left B 0]
  · rw [abs_of_pos (by linarith [le_max_right B 0])]; linarith [le_max_left B 0]

private lemma tendsto_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {l : Filter ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds 0)) :
    Tendsto (fun x : ℝ ↦ ∑ i ∈ s, f i x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_iteratedDeriv_one : ∀ (r : ℕ) {g : ℝ → ℂ},
    ContDiff ℝ (r + 1) g → ContDiff ℝ 1 (iteratedDeriv r g)
  | 0, _, hg => by simpa using hg
  | r + 1, _, hg => by rw [iteratedDeriv_succ']; exact contDiff_iteratedDeriv_one r hg.deriv'

private lemma exists_bound_of_tendsto_cocompact {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_lim : Tendsto g (cocompact ℝ) (nhds 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖g x‖ ≤ M := by
  have hmem : {x : ℝ | ‖g x‖ < 1} ∈ cocompact ℝ := by
    simpa [dist_zero_right] using (Metric.tendsto_nhds.mp hg_lim) 1 zero_lt_one
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp hmem
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn (s := Set.Icc (-(max R 0)) (max R 0)))
  refine ⟨max M₀ 1, le_trans zero_le_one (le_max_right _ _), fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (-(max R 0)) (max R 0)
  · exact (hM₀ x hx).trans (le_max_left _ _)
  · have hxK : x ∉ K := fun hxK ↦ by
      have hdist := hR hxK
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hdist
      exact hx ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
    exact (hK_sub hxK).le.trans (le_max_right _ _)

private lemma iteratedDeriv_succ_const (m : ℕ) (c : ℂ) :
    iteratedDeriv (m + 1) (fun _ : ℝ ↦ c) = fun _ : ℝ ↦ 0 := by
  induction m with
  | zero => ext x; simp [iteratedDeriv_one]
  | succ m ih => rw [iteratedDeriv_succ, ih]; ext x; simp

/-! ### Corollary 2: Higher-Order Gaussian Windows -/

/-- The higher-order Gaussian window `x ↦ x^{2n} exp(-π α x²)` (`α > 0`) as a Schwartz function
in `𝓢(ℝ, ℂ)` (`arxiv.tex:612`). -/
def evenPowGaussianWindow (n : ℕ) {α : ℝ} (hα : 0 < α) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ (2 * n)) (gaussianWindow hα)

/-- Definitional equation for `evenPowGaussianWindow`. -/
theorem evenPowGaussianWindow_def (n : ℕ) {α : ℝ} (hα : 0 < α) :
    evenPowGaussianWindow n hα =
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ (2 * n)) (gaussianWindow hα) := by
  unfold evenPowGaussianWindow
  rfl

/-- Pointwise evaluation of `evenPowGaussianWindow`. -/
@[simp]
theorem evenPowGaussianWindow_apply (n : ℕ) {α : ℝ} (hα : 0 < α) (x : ℝ) :
    evenPowGaussianWindow n hα x = (x : ℂ) ^ (2 * n) * Complex.exp (-Real.pi * α * x ^ 2) := by
  have htg : (fun y : ℝ ↦ (y : ℂ) ^ (2 * n)).HasTemperateGrowth :=
    (Complex.ofRealCLM.hasTemperateGrowth).pow (2 * n)
  rw [evenPowGaussianWindow_def, SchwartzMap.smulLeftCLM_apply_apply htg, gaussianWindow_apply]
  simp [smul_eq_mul, mul_comm]

private lemma iteratedDeriv_pow_at_zero (l k : ℕ) :
    iteratedDeriv l (fun x : ℝ ↦ (x : ℂ) ^ k) 0 = if l = k then (k.factorial : ℂ) else 0 := by
  induction l generalizing k with
  | zero => cases k <;> simp
  | succ l ih =>
    cases k with
    | zero =>
      rw [show (fun x : ℝ ↦ (x : ℂ) ^ 0) = fun _ : ℝ ↦ (1 : ℂ) by ext; simp,
        iteratedDeriv_succ_const]; simp
    | succ k =>
      have hderiv : deriv (fun x : ℝ ↦ (x : ℂ) ^ (k + 1)) =
          fun x : ℝ ↦ ((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k := funext fun x ↦
        (((Complex.ofRealCLM.hasDerivAt (x := x)).pow (k + 1)).congr_deriv (by simp)).deriv
      rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih k]
      split_ifs with h1 h2 h2
      · rw [Nat.factorial_succ]; push_cast; ring
      · omega
      · omega
      · simp

private lemma iteratedDeriv_star_evenPowGaussian_at_zero (n : ℕ) {α : ℝ} (hα : 0 < α) (r : ℕ)
    (hr : r ≤ 2 * n) :
    iteratedDeriv r (fun x : ℝ ↦ star (evenPowGaussianWindow n hα x)) 0 =
      if r = 2 * n then ((2 * n).factorial : ℂ) else 0 := by
  let E : ℝ → ℂ := fun x ↦ Complex.exp (-Real.pi * α * x ^ 2)
  have hE_smooth : ContDiff ℝ r E := (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)).cexp
  have hpow_smooth : ContDiff ℝ r (fun x : ℝ ↦ (x : ℂ) ^ (2 * n)) :=
    Complex.ofRealCLM.contDiff.pow (2 * n)
  have hstar_eq : (fun x : ℝ ↦ star (evenPowGaussianWindow n hα x)) =
      (fun x : ℝ ↦ (x : ℂ) ^ (2 * n)) * E := by
    ext x
    simp only [Pi.mul_apply, evenPowGaussianWindow_apply, star_mul', Complex.star_def,
      map_pow, Complex.conj_ofReal]
    have hreal : (-Real.pi * α * (x : ℂ) ^ 2 : ℂ) = ((-Real.pi * α * x ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hreal, ← Complex.exp_conj, Complex.conj_ofReal]; dsimp [E]; congr 2; push_cast; ring
  rw [hstar_eq, iteratedDeriv_mul hpow_smooth.contDiffAt hE_smooth.contDiffAt]
  split_ifs with hr_eq
  · subst hr_eq
    rw [Finset.sum_eq_single (2 * n)]
    · rw [Nat.choose_self, Nat.sub_self, iteratedDeriv_pow_at_zero]; simp [E]
    · intro l hl hne
      have hl_lt : l < 2 * n :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hne
      rw [iteratedDeriv_pow_at_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hl_lt.ne]; simp
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hmem
  · refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl_lt : l < 2 * n := by have := Finset.mem_range.mp hl; omega
    rw [iteratedDeriv_pow_at_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hl_lt.ne]; simp

private lemma tendsto_cocompact_of_schwartz_decay (g : 𝓢(ℝ, ℂ)) (r : ℕ) :
    Tendsto (iteratedDeriv r g) (cocompact ℝ) (nhds 0) := by
  obtain ⟨C₀, _, hC₀⟩ := g.decay 0 r
  obtain ⟨C₁, _, hC₁⟩ := g.decay 1 r
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun x : ℝ ↦ (C₀ + C₁) * (1 + |x|)⁻¹)
    (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) ?_
  · rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have h0 := hC₀ x; have h1 := hC₁ x
    rw [pow_zero, one_mul] at h0; rw [pow_one, Real.norm_eq_abs] at h1
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg (iteratedFDeriv ℝ r g x)]
  · have hadd : Tendsto (fun x : ℝ ↦ 1 + |x|) (cocompact ℝ) atTop :=
      tendsto_atTop_mono (fun x ↦ by linarith [abs_nonneg x]) tendsto_abs_cocompact
    simpa using (tendsto_inv_atTop_zero.comp hadd).const_mul (C₀ + C₁)

/-- **Corollary 2 (`corollary of prop2`, `arxiv.tex:611-617`, repaired under `C₀^{2n}(ℝ)`)**:
suppose `1 ≤ n`, `0 < α`, `f ∈ C₀^{2n}(ℝ) ∩ L¹(ℝ)`, and `t, ξ ∈ ℝ`. For the higher-order
Gaussian window `g(x) = x^{2n} exp(-π α x²)`, there exists `C > 0` such that for all `λ > 0`,
`‖T_f^{(g)}(t, ξ, λ)‖ ≤ C * λ^{-(2n+1)/3}`. -/
theorem norm_chirpletTransform_evenPowGaussian_le {n : ℕ} {α : ℝ} {f : ℝ → ℂ}
    (hn : 1 ≤ n) (hα : 0 < α) (hfC : InC02n n f)
    (hfL1 : MeasureTheory.Integrable f MeasureTheory.volume) (t ξ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 0 < lam →
      ‖chirpletTransform
        (MeasureTheory.Lp.toTemperedDistribution
          ((MeasureTheory.memLp_one_iff_integrable.mpr hfL1).toLp f))
        (evenPowGaussianWindow n hα) t ξ lam‖ ≤ C * lam ^ (-((2 * (n : ℝ) + 1) / 3)) := by
  let g : 𝓢(ℝ, ℂ) := evenPowGaussianWindow n hα
  let c₀ : ℂ := -2 * Real.pi * Complex.I * ξ
  let F : ℝ → ℂ := fun x ↦ f (x + t) * Complex.exp (c₀ * x)
  let G : ℝ → ℂ := fun x ↦ star (g x)
  let h : ℝ → ℂ := F * G
  obtain ⟨hfC_smooth, _⟩ := (inC02n_iff n f).mp hfC
  obtain ⟨⟨M₀, hM₀_nn, hM₀⟩, _⟩ := exists_bound_and_tendsto_of_inC02n hn hfC hfL1
  have hexp_smooth : ∀ m : ℕ, ContDiff ℝ m (fun y : ℝ ↦ Complex.exp (c₀ * (y : ℂ))) := fun _ ↦
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hF_smooth : ContDiff ℝ (2 * n) F :=
    (hfC_smooth.comp (contDiff_id.add contDiff_const)).mul (hexp_smooth (2 * n))
  have hG_smooth : ContDiff ℝ (2 * n) G := Complex.conjCLE.contDiff.comp (g.smooth (2 * n))
  have hh_smooth : ContDiff ℝ (2 * n) h := hF_smooth.mul hG_smooth
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (c₀ * (x : ℂ))‖ = 1 := fun x ↦ by
    have : c₀ * (x : ℂ) = ((-2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I := by
      dsimp [c₀]; push_cast; ring
    rw [this, norm_cexp_real_mul_I]
  have hF_deriv_bound : ∀ i ≤ 2 * n, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖iteratedDeriv i F x‖ ≤ M := by
    intro i hi
    have hshift : ∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ,
        r ≤ 2 * n → ‖iteratedDeriv r (fun y : ℝ ↦ f (y + t)) x‖ ≤ M := fun r ↦ by
      by_cases hr : r ≤ 2 * n
      · simp_rw [iteratedDeriv_comp_add_const]
        rcases Nat.eq_zero_or_pos r with rfl | hr1
        · exact ⟨M₀, hM₀_nn, fun x _ ↦ by simpa using hM₀ (x + t)⟩
        · obtain ⟨M, hM_nn, hM⟩ := exists_bound_iteratedDeriv_of_inC02n hfC hr1 hr
          exact ⟨M, hM_nn, fun x _ ↦ hM (x + t)⟩
      · exact ⟨0, le_rfl, fun _ hle ↦ absurd hle hr⟩
    choose Mf hMf_nn hMf using hshift
    have hexp_deriv : ∀ r : ℕ, ∀ x : ℝ,
        iteratedDeriv r (fun y : ℝ ↦ Complex.exp (c₀ * y)) x = c₀ ^ r * Complex.exp (c₀ * x) := by
      intro r; induction r with
      | zero => intro x; simp
      | succ r ihr =>
        intro x
        rw [iteratedDeriv_succ, show iteratedDeriv r (fun y : ℝ ↦ Complex.exp (c₀ * y)) =
          fun y : ℝ ↦ c₀ ^ r * Complex.exp (c₀ * y) from funext ihr, deriv_const_mul_field]
        have hd : HasDerivAt (fun y : ℝ ↦ Complex.exp (c₀ * (y : ℂ)))
            (c₀ * Complex.exp (c₀ * (x : ℂ))) x :=
          (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c₀).cexp).congr_deriv
            (by simp [Complex.ofRealCLM_apply]; ring)
        rw [hd.deriv]; ring
    refine ⟨∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) * Mf r * ‖c₀‖ ^ (i - r),
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMf_nn r))
        (pow_nonneg (norm_nonneg _) _), fun x ↦ ?_⟩
    have hmul_eq : iteratedDeriv i F x =
        ∑ r ∈ Finset.range (i + 1),
          (i.choose r : ℂ) * iteratedDeriv r (fun y : ℝ ↦ f (y + t)) x *
            iteratedDeriv (i - r) (fun y : ℝ ↦ Complex.exp (c₀ * y)) x :=
      iteratedDeriv_mul
        ((hfC_smooth.comp (contDiff_id.add contDiff_const)).of_le
          (by exact_mod_cast hi)).contDiffAt
        (hexp_smooth i).contDiffAt
    rw [hmul_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
    have hr_le : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [norm_mul, norm_mul, Complex.norm_natCast, hexp_deriv, norm_mul, norm_pow, hexp_norm,
      mul_one]
    have h1 := hMf r x (hr_le.trans hi); gcongr
  choose MF hMF_nn hMF using hF_deriv_bound
  have hG_lim : ∀ r : ℕ, Tendsto (iteratedDeriv r G) (cocompact ℝ) (nhds 0) := by
    have hconj_eq : ∀ r : ℕ, ∀ x : ℝ, iteratedDeriv r G x = star (iteratedDeriv r g x) := by
      intro r; induction r with
      | zero => intro x; simp [G]
      | succ r ihr =>
        intro x
        rw [iteratedDeriv_succ, iteratedDeriv_succ,
          show iteratedDeriv r G = fun y : ℝ ↦ star (iteratedDeriv r g y) from funext ihr]
        have hdiff := ((contDiff_iteratedDeriv_one r (g.smooth (r + 1))).differentiable
          (by simp)).differentiableAt (x := x)
        exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).deriv
    intro r
    have hlim := (tendsto_cocompact_of_schwartz_decay g r).norm
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [hconj_eq, norm_star] using hlim
  have hh_inC02n : InC02n n h := by
    refine (inC02n_iff n h).mpr ⟨hh_smooth, fun k hk ↦ ?_⟩
    obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk
    rw [show iteratedDeriv k h = fun x : ℝ ↦ ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℂ) * iteratedDeriv i F x * iteratedDeriv (k - i) G x from funext fun _ ↦
      iteratedDeriv_mul ((hF_smooth.of_le (by exact_mod_cast hk2)).contDiffAt)
        ((hG_smooth.of_le (by exact_mod_cast hk2)).contDiffAt)]
    refine tendsto_finset_sum_fun (Finset.range (k + 1)) fun i hi ↦ ?_
    have hi_le : i ≤ 2 * n := by have := Finset.mem_range.mp hi; omega
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero
      (g := fun x : ℝ ↦ ((k.choose i : ℝ) * MF i hi_le) * ‖iteratedDeriv (k - i) G x‖)
      (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
      (by simpa using (hG_lim (k - i)).norm.const_mul ((k.choose i : ℝ) * MF i hi_le))
    rw [norm_mul, norm_mul, Complex.norm_natCast]; have h1 := hMF i hi_le x; gcongr
  have hh_int : Integrable h volume := by
    obtain ⟨MG, _, hMG⟩ :=
      exists_bound_of_tendsto_cocompact ((g.smooth 0).continuous.star) (hG_lim 0)
    refine ((hfL1.comp_add_right t).norm.const_mul MG).mono'
      hh_smooth.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    dsimp [h, F]; rw [norm_mul, norm_mul, hexp_norm, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hMG x) (norm_nonneg _)
  have hvanish_h : ∀ j < n, iteratedDeriv (2 * j) h 0 = 0 := fun j hj ↦ by
    have hj_lt : 2 * j < 2 * n := by omega
    dsimp [h]
    rw [iteratedDeriv_mul ((hF_smooth.of_le (by exact_mod_cast hj_lt.le)).contDiffAt)
      ((hG_smooth.of_le (by exact_mod_cast hj_lt.le)).contDiffAt)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub_lt : 2 * j - i < 2 * n := by omega
    rw [iteratedDeriv_star_evenPowGaussian_at_zero n hα (2 * j - i) hsub_lt.le,
      ite_eq_right_iff.mpr fun h ↦ absurd h hsub_lt.ne]; simp
  obtain ⟨C, hC_pos, hC⟩ :=
    norm_chirpTransform_le_of_vanish_origin hn hh_inC02n hh_int hvanish_h
  refine ⟨C, hC_pos, fun lam hlam ↦ ?_⟩
  have hct_eq : chirpletTransform (MeasureTheory.Lp.toTemperedDistribution
      ((MeasureTheory.memLp_one_iff_integrable.mpr hfL1).toLp f))
      (evenPowGaussianWindow n hα) t ξ lam = chirpTransform h lam := by
    rw [chirpletTransform_integrable_apply hfL1 (evenPowGaussianWindow n hα) t ξ lam,
      chirpTransform_apply, ← integral_add_right_eq_self (μ := volume) _ t]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp [h, F, G, g, c₀]; simp only [Complex.ofReal_add, add_sub_cancel_right]
    rw [show Complex.exp (-2 * Real.pi * Complex.I * ξ * x - Real.pi * Complex.I * lam * x ^ 2) =
      Complex.exp (-2 * Real.pi * Complex.I * ξ * x) *
        Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) by rw [← Complex.exp_add]; congr 1; ring]
    ring
  rw [hct_eq]; exact hC lam hlam

/-! ### Counterexample to Literal Corollary 2 without Derivative Decay/Boundedness -/

private def ceBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma ceBump_eq_one {x : ℝ} (hx : |x| ≤ 1 / 8) : ceBump x = 1 :=
  ceBump.one_of_mem_closedBall
    (by simpa [ceBump, Real.closedBall_eq_Icc] using abs_le.mp hx)

private lemma ceBump_eq_zero {x : ℝ} (hx : 1 / 4 ≤ |x|) : ceBump x = 0 :=
  ceBump.zero_of_le_dist (by simpa [ceBump, dist_zero_right] using hx)

private def ceLam (k : ℕ) : ℝ :=
  Real.exp (10 * ((k : ℝ) + 2) ^ 2)

private lemma ceLam_pos (k : ℕ) : 0 < ceLam k := Real.exp_pos _

private def ceTerm (k : ℕ) (x : ℝ) : ℂ :=
  (((((k : ℝ) + 1) ^ 2)⁻¹ * ceBump (x - ((k : ℝ) + 2)) : ℝ) : ℂ) *
    Complex.exp (Real.pi * Complex.I * ceLam k * (x : ℂ) ^ 2)

private def ceSignal (x : ℝ) : ℂ :=
  ∑' k : ℕ, ceTerm k x

private def ceSupp (k : ℕ) : Set ℝ :=
  Set.Icc ((k : ℝ) + 2 - 1 / 4) ((k : ℝ) + 2 + 1 / 4)

private lemma ceSupp_integral_const (k : ℕ) (c : ℝ) :
    ∫ _ in ceSupp k, c = (1 / 2) * c := by
  rw [MeasureTheory.integral_const]
  simp only [ceSupp, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
    Real.volume_real_Icc, smul_eq_mul]
  rw [show (k : ℝ) + 2 + 1 / 4 - ((k : ℝ) + 2 - 1 / 4) = 1 / 2 by ring,
    max_eq_left (by norm_num)]

private lemma ceTerm_eq_zero_of_notMem {k : ℕ} {x : ℝ} (hx : x ∉ ceSupp k) :
    ceTerm k x = 0 := by
  simp only [ceSupp, Set.mem_Icc, not_and_or, not_le] at hx
  have habs : 1 / 4 ≤ |x - ((k : ℝ) + 2)| := by
    rcases hx with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  simp [ceTerm, ceBump_eq_zero habs]

private lemma ceSupp_disjoint {j k : ℕ} (hjk : j ≠ k) : Disjoint (ceSupp j) (ceSupp k) := by
  rw [Set.disjoint_left]; intro x hxj hxk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    linarith [hxj.2, hxk.1]
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hgt
    linarith [hxk.2, hxj.1]

private lemma ceTerm_contDiff (k : ℕ) : ContDiff ℝ (2 * 1) (ceTerm k) := by
  have hb : ContDiff ℝ (2 * 1) (fun x : ℝ ↦ (ceBump (x - ((k : ℝ) + 2)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((ceBump.contDiff (n := 2 * 1)).comp (contDiff_id.sub contDiff_const))
  have he : ContDiff ℝ (2 * 1)
      (fun x : ℝ ↦ Complex.exp (Real.pi * Complex.I * ceLam k * (x : ℂ) ^ 2)) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)).cexp
  rw [show ceTerm k = fun x : ℝ ↦ (((((k : ℝ) + 1) ^ 2)⁻¹ : ℝ) : ℂ) *
      (ceBump (x - ((k : ℝ) + 2)) : ℂ) *
      Complex.exp (Real.pi * Complex.I * ceLam k * (x : ℂ) ^ 2) from
    funext fun x ↦ by simp [ceTerm]]
  exact (contDiff_const.mul hb).mul he

private lemma ceSignal_eqOn_finset (x : ℝ) :
    ∃ N : ℕ, ∀ y ∈ Set.Ioo (x - 1 / 2) (x + 1 / 2),
      (∀ k ≥ N, ceTerm k y = 0) ∧ ceSignal y = ∑ k ∈ Finset.range N, ceTerm k y := by
  let N : ℕ := Nat.ceil (max x 0) + 1
  refine ⟨N, fun y hy ↦ ?_⟩
  have hxN : x + 1 ≤ N := by
    have := (le_max_left x 0).trans (Nat.le_ceil (max x 0))
    dsimp [N]; push_cast; linarith
  have hzero : ∀ k ≥ N, ceTerm k y = 0 := fun k hk ↦
    ceTerm_eq_zero_of_notMem fun hmem ↦ by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith [hy.2, hmem.1]
  exact ⟨hzero, tsum_eq_sum fun k hk ↦ hzero k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))⟩

private lemma ceSignal_contDiff : ContDiff ℝ (2 * 1) ceSignal := by
  rw [contDiff_iff_contDiffAt]; intro x
  obtain ⟨N, hN⟩ := ceSignal_eqOn_finset x
  have hsum_cd : ContDiff ℝ (2 * 1) (fun y : ℝ ↦ ∑ k ∈ Finset.range N, ceTerm k y) := by
    induction Finset.range N using Finset.induction_on with
    | empty => simp [contDiff_const]
    | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (ceTerm_contDiff a).add ih
  have hev : (fun y : ℝ ↦ ∑ k ∈ Finset.range N, ceTerm k y) =ᶠ[nhds x] ceSignal := by
    filter_upwards [Ioo_mem_nhds (by linarith : x - 1 / 2 < x) (by linarith : x < x + 1 / 2)]
      with y hy
    exact (hN y hy).2.symm
  exact hsum_cd.contDiffAt.congr_of_eventuallyEq hev.symm

private lemma norm_ceTerm_le (k : ℕ) (x : ℝ) : ‖ceTerm k x‖ ≤ (((k : ℝ) + 1) ^ 2)⁻¹ := by
  have hexp : ‖Complex.exp (Real.pi * Complex.I * ceLam k * (x : ℂ) ^ 2)‖ = 1 := by
    rw [show (Real.pi * Complex.I * ceLam k * (x : ℂ) ^ 2 : ℂ) =
      ((Real.pi * ceLam k * x ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_cexp_real_mul_I]
  rw [ceTerm, norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) ceBump.nonneg)]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg _)) ceBump.le_one

private lemma ceSignal_eq_ceTerm_on {k : ℕ} {x : ℝ} (hx : x ∈ ceSupp k) :
    ceSignal x = ceTerm k x :=
  tsum_eq_single k fun _ hjk ↦
    ceTerm_eq_zero_of_notMem fun hxj ↦ (ceSupp_disjoint hjk).le_bot ⟨hxj, hx⟩

private lemma ceSignal_eq_zero_of_notMem_iUnion {x : ℝ} (hx : x ∉ ⋃ k : ℕ, ceSupp k) :
    ceSignal x = 0 := by
  have hall : ∀ k : ℕ, ceTerm k x = 0 := fun k ↦
    ceTerm_eq_zero_of_notMem fun hxk ↦ hx (Set.mem_iUnion.mpr ⟨k, hxk⟩)
  simp [ceSignal, hall]

private lemma summable_inv_nat_add_one_sq :
    Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹) := by
  simpa [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)

private lemma ceSignal_integrable : Integrable ceSignal volume := by
  have hi : ∀ k : ℕ, IntegrableOn ceSignal (ceSupp k) volume := fun _ ↦
    ceSignal_contDiff.continuous.continuousOn.integrableOn_Icc
  have hint_norm : ∀ k : ℕ, ∫ x in ceSupp k, ‖ceSignal x‖ ≤ (1 / 2) * (((k : ℝ) + 1) ^ 2)⁻¹ :=
    fun k ↦ by
      rw [← ceSupp_integral_const]
      refine setIntegral_mono_on (hi k).norm (integrableOn_const (hs := measure_Icc_lt_top.ne))
        measurableSet_Icc fun x hx ↦ ?_
      rw [ceSignal_eq_ceTerm_on hx]; exact norm_ceTerm_le k x
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ x in ceSupp k, ‖ceSignal x‖) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
      hint_norm (summable_inv_nat_add_one_sq.mul_left _)
  have hon_u := MeasureTheory.integrableOn_iUnion_of_summable_integral_norm hi hsum_norm
  have hon_c : IntegrableOn ceSignal (⋃ k : ℕ, ceSupp k)ᶜ volume :=
    integrableOn_zero.congr_fun
      (fun x hx ↦ (ceSignal_eq_zero_of_notMem_iUnion hx).symm)
      (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).compl
  rw [← integrableOn_univ, ← Set.union_compl_self (⋃ k : ℕ, ceSupp k)]
  exact hon_u.union hon_c

private lemma exists_bound_deriv_ceBump :
    ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ x : ℝ, ‖deriv (fun y : ℝ ↦ (ceBump y : ℂ)) x‖ ≤ Mb := by
  have hc : Continuous (deriv (fun y : ℝ ↦ (ceBump y : ℂ))) :=
    (Complex.ofRealCLM.contDiff.comp (ceBump.contDiff (n := 2))).continuous_deriv (by norm_num)
  obtain ⟨Mb₀, hMb₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  refine ⟨max Mb₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · exact (hMb₀ x hx).trans (le_max_left _ _)
  · simp only [Set.mem_Icc, not_and_or, not_le] at hx
    have h14 : 1 / 4 < |x| := by
      rcases hx with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hev : (fun y : ℝ ↦ (ceBump y : ℂ)) =ᶠ[nhds x] fun _ : ℝ ↦ (0 : ℂ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h14] with y hy
      simp [ceBump_eq_zero hy.le]
    rw [hev.deriv_eq, deriv_const, norm_zero]; exact le_max_right _ _

private lemma star_evenPowGaussian_one (x : ℝ) :
    star (evenPowGaussianWindow 1 one_pos x) =
      ((x ^ 2 * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) := by
  rw [evenPowGaussianWindow_apply]
  have hpow : (x : ℂ) ^ (2 * 1) = (x : ℂ) ^ 2 := by simp
  have hreal : (-Real.pi * (1 : ℝ) * (x : ℂ) ^ 2 : ℂ) = ((-Real.pi * x ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hpow, hreal, ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.star_def, Complex.conj_ofReal]

private lemma norm_ceWindow_le (lam x : ℝ) :
    ‖star (evenPowGaussianWindow 1 one_pos x) *
      Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)‖ ≤ 1 := by
  have hexp : ‖Complex.exp (-Real.pi * Complex.I * lam * (x : ℂ) ^ 2)‖ = 1 := by
    rw [show (-Real.pi * Complex.I * lam * (x : ℂ) ^ 2 : ℂ) =
      ((-Real.pi * lam * x ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_cexp_real_mul_I]
  rw [norm_mul, hexp, mul_one, star_evenPowGaussian_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_pos _).le)]
  have hpi : x ^ 2 ≤ Real.pi * x ^ 2 := by
    have : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [sq_nonneg x]
  have hexp_le : x ^ 2 ≤ Real.exp (Real.pi * x ^ 2) :=
    hpi.trans (by linarith [Real.add_one_le_exp (Real.pi * x ^ 2)])
  rw [show -Real.pi * x ^ 2 = -(Real.pi * x ^ 2) by ring, Real.exp_neg]
  exact (mul_le_mul_of_nonneg_right hexp_le (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq
    (mul_inv_cancel₀ (Real.exp_pos _).ne')

private lemma ceLam_diff_lower {k m : ℕ} (hkm : k ≠ m) :
    (1 / 2 : ℝ) * ceLam m ≤ |ceLam k - ceLam m| := by
  have hck := ceLam_pos k; have hcm := ceLam_pos m
  have hexp30 : (2 : ℝ) ≤ Real.exp 30 :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by norm_num))
  have hstep : ∀ {a b : ℕ}, a < b → 2 * ceLam a ≤ ceLam b := fun {a b} hab ↦ by
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have hdiff : 30 ≤ 10 * ((b : ℝ) + 2) ^ 2 - 10 * ((a : ℝ) + 2) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
    calc 2 * ceLam a ≤ Real.exp (10 * ((b : ℝ) + 2) ^ 2 - 10 * ((a : ℝ) + 2) ^ 2) * ceLam a :=
          mul_le_mul_of_nonneg_right (hexp30.trans (Real.exp_le_exp.mpr hdiff)) (ceLam_pos a).le
      _ = ceLam b := by dsimp [ceLam]; rw [← Real.exp_add]; congr 1; ring
  rcases lt_or_gt_of_ne hkm with hlt | hgt
  · have := hstep hlt; rw [abs_of_neg (by linarith)]; linarith
  · have := hstep hgt; rw [abs_of_pos (by linarith)]; linarith

private lemma ceTerm_self_integral_lower (m : ℕ) :
    (1 / 4 : ℝ) * (((m : ℝ) + 1) ^ 2)⁻¹ * Real.exp (-Real.pi * ((m : ℝ) + 3) ^ 2) ≤
      ‖∫ x : ℝ, ceTerm m x * (star (evenPowGaussianWindow 1 one_pos x) *
        Complex.exp (-Real.pi * Complex.I * ceLam m * x ^ 2))‖ := by
  let gm : ℝ → ℝ := fun x ↦
    (((m : ℝ) + 1) ^ 2)⁻¹ * ceBump (x - ((m : ℝ) + 2)) * x ^ 2 * Real.exp (-Real.pi * x ^ 2)
  have hgm_nn : ∀ x : ℝ, 0 ≤ gm x := fun x ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (inv_nonneg.mpr (sq_nonneg _)) ceBump.nonneg) (sq_nonneg x)) (Real.exp_pos _).le
  have hgm_cont : Continuous gm := by
    have hb : Continuous (fun x : ℝ ↦ ceBump (x - ((m : ℝ) + 2))) :=
      (ceBump.contDiff (n := 0)).continuous.comp (continuous_id.sub continuous_const)
    dsimp [gm]; fun_prop
  have hgm_supp : HasCompactSupport gm := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (m : ℝ) + 2 - 1 / 4)
      (b := (m : ℝ) + 2 + 1 / 4)) fun x hx ↦ ?_
    by_contra hmem; simp only [Set.mem_Icc, not_and_or, not_le] at hmem
    have habs : 1 / 4 ≤ |x - ((m : ℝ) + 2)| := by
      rcases hmem with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hx (by simp [gm, ceBump_eq_zero habs])
  have hgm_int : Integrable gm volume := hgm_cont.integrable_of_hasCompactSupport hgm_supp
  have heq : (fun x : ℝ ↦ ceTerm m x * (star (evenPowGaussianWindow 1 one_pos x) *
        Complex.exp (-Real.pi * Complex.I * ceLam m * x ^ 2))) = fun x : ℝ ↦ (gm x : ℂ) := by
    ext x; rw [star_evenPowGaussian_one]; dsimp [ceTerm, gm]
    have hcancel : Complex.exp (Real.pi * Complex.I * ceLam m * (x : ℂ) ^ 2) *
        Complex.exp (-Real.pi * Complex.I * ceLam m * (x : ℂ) ^ 2) = 1 := by
      rw [← Complex.exp_add, show Real.pi * Complex.I * ceLam m * (x : ℂ) ^ 2 +
        -Real.pi * Complex.I * ceLam m * (x : ℂ) ^ 2 = 0 by ring, Complex.exp_zero]
    calc (((((m : ℝ) + 1) ^ 2)⁻¹ * ceBump (x - ((m : ℝ) + 2)) : ℝ) : ℂ) *
          Complex.exp (Real.pi * Complex.I * ceLam m * (x : ℂ) ^ 2) *
          (((x ^ 2 * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) *
            Complex.exp (-Real.pi * Complex.I * ceLam m * (x : ℂ) ^ 2))
        = (((((m : ℝ) + 1) ^ 2)⁻¹ * ceBump (x - ((m : ℝ) + 2)) : ℝ) : ℂ) *
            ((x ^ 2 * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) *
            (Complex.exp (Real.pi * Complex.I * ceLam m * (x : ℂ) ^ 2) *
              Complex.exp (-Real.pi * Complex.I * ceLam m * (x : ℂ) ^ 2)) := by ring
      _ = (gm x : ℂ) := by rw [hcancel, mul_one]; dsimp [gm]; push_cast; ring
  have hcomp : ∫ x : ℝ, (gm x : ℂ) = ((∫ x : ℝ, gm x : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hgm_int
  rw [heq, hcomp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hgm_nn)]
  let Jm : Set ℝ := Set.Icc ((m : ℝ) + 2 - 1 / 8) ((m : ℝ) + 2 + 1 / 8)
  have hconst_int : ∫ _ in Jm, ((((m : ℝ) + 1) ^ 2)⁻¹ * Real.exp (-Real.pi * ((m : ℝ) + 3) ^ 2)) =
      (1 / 4 : ℝ) * (((m : ℝ) + 1) ^ 2)⁻¹ * Real.exp (-Real.pi * ((m : ℝ) + 3) ^ 2) := by
    rw [MeasureTheory.integral_const]
    simp only [Jm, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
      Real.volume_real_Icc, smul_eq_mul]
    rw [show (m : ℝ) + 2 + 1 / 8 - ((m : ℝ) + 2 - 1 / 8) = 1 / 4 by ring,
      max_eq_left (by norm_num)]; ring
  refine hconst_int.symm.le.trans ((setIntegral_mono_on (integrableOn_const
    (hs := measure_Icc_lt_top.ne)) hgm_int.integrableOn measurableSet_Icc fun x hx ↦ ?_).trans
      (setIntegral_le_integral hgm_int (Eventually.of_forall hgm_nn)))
  have hbm : ceBump (x - ((m : ℝ) + 2)) = 1 :=
    ceBump_eq_one (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx1 : 1 ≤ x := by linarith [hx.1]
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hxsq : x ^ 2 ≤ ((m : ℝ) + 3) ^ 2 := by nlinarith [hx.2]
  have hexp_le : Real.exp (-Real.pi * ((m : ℝ) + 3) ^ 2) ≤ Real.exp (-Real.pi * x ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  dsimp [gm]; rw [hbm, mul_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hexp_le.trans (le_mul_of_one_le_left (Real.exp_pos _).le hx2)) (by positivity)

private lemma norm_exp_neg_pi_sq (x : ℝ) :
    ‖Complex.exp (-Real.pi * (x : ℂ) ^ 2)‖ = Real.exp (-Real.pi * x ^ 2) := by
  have h1 : (-Real.pi * (x : ℂ) ^ 2 : ℂ) = ((-Real.pi * x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma abs_mul_exp_neg_pi_sq_le (x : ℝ) : |x| * Real.exp (-Real.pi * x ^ 2) ≤ 1 := by
  have habs_le : |x| ≤ Real.exp (Real.pi * x ^ 2) := by
    by_cases hx1 : |x| ≤ 1
    · exact hx1.trans (Real.one_le_exp (by positivity))
    · have hx_gt : 1 < |x| := lt_of_not_ge hx1
      have hpi : |x| ≤ Real.pi * x ^ 2 := by
        have : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
        nlinarith [sq_abs x, sq_nonneg x]
      exact hpi.trans (by linarith [Real.add_one_le_exp (Real.pi * x ^ 2)])
  rw [show -Real.pi * x ^ 2 = -(Real.pi * x ^ 2) by ring, Real.exp_neg]
  exact (mul_le_mul_of_nonneg_right habs_le (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq
    (mul_inv_cancel₀ (Real.exp_pos _).ne')

private lemma norm_one_sub_two_pi_sq_mul_exp_le (x : ℝ) :
    ‖(1 - 2 * Real.pi * (x : ℂ) ^ 2) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)‖ ≤ 2 := by
  rw [norm_mul, norm_exp_neg_pi_sq]
  have h1 : (2 * Real.pi * (x : ℂ) ^ 2 : ℂ) = ((2 * Real.pi * x ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have htri : ‖(1 : ℂ) - 2 * Real.pi * (x : ℂ) ^ 2‖ ≤ 1 + 2 * Real.pi * x ^ 2 :=
    (norm_sub_le _ _).trans_eq (by
      rw [norm_one, h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  have h2exp : 1 + 2 * Real.pi * x ^ 2 ≤ 2 * Real.exp (Real.pi * x ^ 2) := by
    linarith [Real.add_one_le_exp (Real.pi * x ^ 2)]
  rw [show -Real.pi * x ^ 2 = -(Real.pi * x ^ 2) by ring, Real.exp_neg]
  refine (mul_le_mul_of_nonneg_right (htri.trans h2exp)
    (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq ?_
  field_simp [(Real.exp_pos _).ne']

private lemma ceTerm_off_integral_norm_le {Mb : ℝ} (hMb_nn : 0 ≤ Mb)
    (hMb : ∀ x : ℝ, ‖deriv (fun y : ℝ ↦ (ceBump y : ℂ)) x‖ ≤ Mb)
    {k m : ℕ} (hkm : k ≠ m) :
    ‖∫ x : ℝ, ceTerm k x * (star (evenPowGaussianWindow 1 one_pos x) *
        Complex.exp (-Real.pi * Complex.I * ceLam m * x ^ 2))‖ ≤
      (((k : ℝ) + 1) ^ 2)⁻¹ * ((Mb + 2) / (2 * Real.pi)) * (ceLam m)⁻¹ := by
  let a : ℝ := (k : ℝ) + 2 - 1 / 4; let b : ℝ := (k : ℝ) + 2 + 1 / 4
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let W : ℝ → ℂ := fun x ↦
    star (evenPowGaussianWindow 1 one_pos x) *
      Complex.exp (-Real.pi * Complex.I * ceLam m * x ^ 2)
  have hint_eq : ∫ x : ℝ, ceTerm k x * W x = ∫ x in a..b, ceTerm k x * W x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
    congr 1; ext x
    by_cases hx : x ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_Ioc, not_and_or, not_le, not_lt] at hx
      rcases hx with h1 | h2
      · rcases eq_or_lt_of_le h1 with hxa | hlt
        · have h : |a - ((k : ℝ) + 2)| = 1 / 4 := by dsimp [a]; norm_num
          rw [hxa]; simp [ceTerm, ceBump_eq_zero h.ge]
        · dsimp [a] at hlt
          rw [ceTerm_eq_zero_of_notMem fun h ↦ by simp only [ceSupp, Set.mem_Icc] at h; linarith,
            zero_mul]
      · dsimp [b] at h2
        rw [ceTerm_eq_zero_of_notMem fun h ↦ by simp only [ceSupp, Set.mem_Icc] at h; linarith,
          zero_mul]
  let δ : ℝ := ceLam k - ceLam m
  have hδ_abs : (1 / 2 : ℝ) * ceLam m ≤ |δ| := ceLam_diff_lower hkm
  have hδ_ne : δ ≠ 0 := fun h0 ↦ by have := ceLam_pos m; rw [h0, abs_zero] at hδ_abs; linarith
  let ck : ℂ := (((((k : ℝ) + 1) ^ 2)⁻¹ : ℝ) : ℂ)
  let φ : ℝ → ℂ := fun x ↦ (ceBump (x - ((k : ℝ) + 2)) : ℂ)
  let ψ : ℝ → ℂ := fun x ↦ (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)
  let u : ℝ → ℂ := fun x ↦ ck * (φ x * ψ x)
  let u' : ℝ → ℂ := fun x ↦ ck *
    (deriv (fun y : ℝ ↦ (ceBump y : ℂ)) (x - ((k : ℝ) + 2)) * ψ x +
      φ x * ((1 - 2 * Real.pi * (x : ℂ) ^ 2) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)))
  let v : ℝ → ℂ := fun x ↦
    Complex.exp (Real.pi * Complex.I * δ * (x : ℂ) ^ 2) / (2 * Real.pi * Complex.I * δ)
  let v' : ℝ → ℂ := fun x ↦ (x : ℂ) * Complex.exp (Real.pi * Complex.I * δ * (x : ℂ) ^ 2)
  have hb_cd : ContDiff ℝ 2 (fun y : ℝ ↦ (ceBump y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ceBump.contDiff (n := 2))
  have hx_d : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := fun x ↦
    (Complex.ofRealCLM.hasDerivAt (x := x)).congr_deriv (by simp)
  have hu : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
    have hφ : HasDerivAt φ (deriv (fun y : ℝ ↦ (ceBump y : ℂ)) (x - ((k : ℝ) + 2))) x :=
      ((hb_cd.differentiable (by norm_num) (x - ((k : ℝ) + 2))).hasDerivAt.scomp x
        ((hasDerivAt_id x).sub_const _)).congr_deriv (one_smul _ _)
    have hexp_d : HasDerivAt (fun y : ℝ ↦ Complex.exp (-Real.pi * (y : ℂ) ^ 2))
        ((-2 * Real.pi * (x : ℂ)) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) x :=
      ((((hx_d x).pow 2).const_mul (-Real.pi : ℂ)).cexp).congr_deriv (by simp; ring)
    exact (hφ.mul (((hx_d x).mul hexp_d).congr_deriv (by ring))).const_mul ck
  have hv : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x ↦ by
    have hexp2 : HasDerivAt (fun y : ℝ ↦ Complex.exp (Real.pi * Complex.I * δ * (y : ℂ) ^ 2))
        ((2 * Real.pi * Complex.I * δ * (x : ℂ)) *
          Complex.exp (Real.pi * Complex.I * δ * (x : ℂ) ^ 2)) x :=
      ((((hx_d x).pow 2).const_mul (Real.pi * Complex.I * δ : ℂ)).cexp).congr_deriv
        (by simp; ring)
    refine (hexp2.div_const (2 * Real.pi * Complex.I * δ)).congr_deriv ?_
    dsimp [v']; field_simp [Real.pi_ne_zero, Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hδ_ne]
  have hu'_cont : Continuous u' := by
    have hc1 := hb_cd.continuous_deriv (by norm_num)
    have hc2 : Continuous φ := hb_cd.continuous.comp (continuous_id.sub continuous_const)
    have hc3 : Continuous ψ := by dsimp [ψ]; fun_prop
    exact continuous_const.mul
      (((hc1.comp (continuous_id.sub continuous_const)).mul hc3).add (hc2.mul (by fun_prop)))
  have hv_cont : Continuous v :=
    (continuous_const.mul (Complex.ofRealCLM.continuous.pow 2)).cexp.div_const _
  have hv'_cont : Continuous v' := by dsimp [v']; fun_prop
  have hua : u a = 0 := by
    simp [u, φ, ceBump_eq_zero (show (1 / 4 : ℝ) ≤ |a - ((k : ℝ) + 2)| by dsimp [a]; norm_num)]
  have hub : u b = 0 := by
    simp [u, φ, ceBump_eq_zero (show (1 / 4 : ℝ) ≤ |b - ((k : ℝ) + 2)| by dsimp [b]; norm_num)]
  have hprod : ∀ x : ℝ, u x * v' x = ceTerm k x * W x := fun x ↦ by
    rw [show W x = ((x ^ 2 * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) *
        Complex.exp (-Real.pi * Complex.I * ceLam m * (x : ℂ) ^ 2) by
      rw [← star_evenPowGaussian_one]]
    dsimp [u, φ, ψ, v', ceTerm, ck, δ]
    have hexp_eq : Complex.exp (-Real.pi * (x : ℂ) ^ 2) *
        Complex.exp (Real.pi * Complex.I * (ceLam k - ceLam m : ℝ) * (x : ℂ) ^ 2) =
        Complex.exp (Real.pi * Complex.I * ceLam k * (x : ℂ) ^ 2) *
          Complex.exp (-Real.pi * Complex.I * ceLam m * (x : ℂ) ^ 2) *
          Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [show ck * (ceBump (x - ((k : ℝ) + 2)) * (x * Complex.exp (-Real.pi * (x : ℂ) ^ 2))) *
        (x * Complex.exp (Real.pi * Complex.I * (ceLam k - ceLam m : ℝ) * (x : ℂ) ^ 2)) =
        ck * (ceBump (x - ((k : ℝ) + 2)) : ℂ) * (x : ℂ) ^ 2 *
          (Complex.exp (-Real.pi * (x : ℂ) ^ 2) *
            Complex.exp (Real.pi * Complex.I * (ceLam k - ceLam m : ℝ) * (x : ℂ) ^ 2)) by ring,
      hexp_eq]
    dsimp [ck]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
    push_cast; ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hu x) (fun x _ ↦ hv x) (hu'_cont.intervalIntegrable a b)
    (hv'_cont.intervalIntegrable a b)
  simp_rw [hprod] at hibp
  rw [hua, hub, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  rw [hint_eq, hibp, norm_neg]
  have hpt : ∀ x : ℝ, ‖u' x * v x‖ ≤
      (((k : ℝ) + 1) ^ 2)⁻¹ * (Mb + 2) * (Real.pi * ceLam m)⁻¹ := fun x ↦ by
    have hψ_le : ‖ψ x‖ ≤ 1 := by
      dsimp [ψ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_neg_pi_sq]
      exact abs_mul_exp_neg_pi_sq_le x
    have hφ_le : ‖φ x‖ ≤ 1 := by
      dsimp [φ]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ceBump.nonneg]
      exact ceBump.le_one
    have hu'_le : ‖u' x‖ ≤ (((k : ℝ) + 1) ^ 2)⁻¹ * (Mb + 2) := by
      dsimp [u']
      rw [norm_mul, show ‖ck‖ = (((k : ℝ) + 1) ^ 2)⁻¹ by
        dsimp [ck]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : ‖deriv (fun y : ℝ ↦ (ceBump y : ℂ)) (x - ((k : ℝ) + 2)) * ψ x‖ ≤ Mb * 1 := by
        rw [norm_mul]; exact mul_le_mul (hMb _) hψ_le (norm_nonneg _) hMb_nn
      have h2 : ‖φ x * ((1 - 2 * Real.pi * (x : ℂ) ^ 2) *
          Complex.exp (-Real.pi * (x : ℂ) ^ 2))‖ ≤ 1 * 2 := by
        rw [norm_mul]
        exact mul_le_mul hφ_le (norm_one_sub_two_pi_sq_mul_exp_le x) (norm_nonneg _) zero_le_one
      linarith [norm_add_le
        (deriv (fun y : ℝ ↦ (ceBump y : ℂ)) (x - ((k : ℝ) + 2)) * ψ x)
        (φ x * ((1 - 2 * Real.pi * (x : ℂ) ^ 2) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)))]
    have hv_le : ‖v x‖ ≤ (Real.pi * ceLam m)⁻¹ := by
      dsimp [v]
      have hnum : ‖Complex.exp (Real.pi * Complex.I * δ * (x : ℂ) ^ 2)‖ = 1 := by
        rw [show (Real.pi * Complex.I * δ * (x : ℂ) ^ 2 : ℂ) =
          ((Real.pi * δ * x ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_cexp_real_mul_I]
      have hden : ‖(2 * Real.pi * Complex.I * δ : ℂ)‖ = 2 * Real.pi * |δ| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          Complex.norm_real, Real.norm_eq_abs]
      rw [norm_div, hnum, hden, one_div]
      exact inv_anti₀ (mul_pos Real.pi_pos (ceLam_pos m)) (by nlinarith [Real.pi_pos])
    rw [norm_mul]
    exact mul_le_mul hu'_le hv_le (norm_nonneg _) (mul_nonneg (by positivity) (by linarith))
  refine (intervalIntegral.norm_integral_le_integral_norm
    (f := fun x ↦ u' x * v x) (μ := volume) hab).trans
    ((intervalIntegral.integral_mono_on hab ((hu'_cont.mul hv_cont).norm.intervalIntegrable a b)
      intervalIntegrable_const (fun x _ ↦ hpt x)).trans_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show b - a = 1 / 2 by dsimp [a, b]; ring, mul_inv]; ring

theorem corollary2_counterexample :
    ∃ f : ℝ → ℂ, ContDiff ℝ (2 * 1) f ∧
      ∃ hfL1 : MeasureTheory.Integrable f MeasureTheory.volume,
        ∀ C : ℝ, 0 < C → ∃ lam : ℝ, 0 < lam ∧
          C * lam ^ (-((2 * (1 : ℕ) + 1 : ℝ) / 3)) <
            ‖chirpletTransform
              (MeasureTheory.Lp.toTemperedDistribution
                ((MeasureTheory.memLp_one_iff_integrable.mpr hfL1).toLp f))
              (evenPowGaussianWindow 1 one_pos) 0 0 lam‖ := by
  refine ⟨ceSignal, ceSignal_contDiff, ceSignal_integrable, fun C hC ↦ ?_⟩
  obtain ⟨Mb, hMb_nn, hMb⟩ := exists_bound_deriv_ceBump
  let S₂ : ℝ := ∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹
  let K₀ : ℝ := S₂ * ((Mb + 2) / (2 * Real.pi))
  let m : ℕ := Nat.ceil (C + K₀) + 1
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg (tsum_nonneg fun _ ↦ inv_nonneg.mpr (sq_nonneg _))
    (div_nonneg (by linarith) (mul_nonneg zero_le_two Real.pi_pos.le))
  refine ⟨ceLam m, ceLam_pos m, ?_⟩
  let W : ℝ → ℂ := fun x ↦
    star (evenPowGaussianWindow 1 one_pos x) *
      Complex.exp (-Real.pi * Complex.I * ceLam m * x ^ 2)
  let I : ℕ → ℂ := fun k ↦ ∫ x : ℝ, ceTerm k x * W x
  have hF_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ ceTerm k x * W x) volume := fun k ↦ by
    have hc : Continuous (fun x : ℝ ↦ ceTerm k x * W x) :=
      (ceTerm_contDiff k).continuous.mul
        (((evenPowGaussianWindow 1 one_pos).continuous.star).mul (by fun_prop))
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (k : ℝ) + 2 - 1 / 4) (b := (k : ℝ) + 2 + 1 / 4)) fun x hx ↦ ?_)
    rw [Function.mem_support] at hx; by_contra hmem
    exact hx (by rw [ceTerm_eq_zero_of_notMem hmem, zero_mul])
  have hF_bound : ∀ k : ℕ, ∫ x : ℝ, ‖ceTerm k x * W x‖ ≤ (1 / 2) * (((k : ℝ) + 1) ^ 2)⁻¹ :=
    fun k ↦ by
      have hmeas : MeasurableSet (ceSupp k) := measurableSet_Icc
      have h_ind : ∫ x : ℝ, ‖ceTerm k x * W x‖ = ∫ x in ceSupp k, ‖ceTerm k x * W x‖ := by
        rw [← integral_indicator hmeas]; congr 1; ext x
        by_cases hx : x ∈ ceSupp k
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, ceTerm_eq_zero_of_notMem hx, zero_mul, norm_zero]
      rw [h_ind, ← ceSupp_integral_const]
      refine setIntegral_mono_on (hF_int k).norm.integrableOn
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) hmeas fun x _ ↦ ?_
      rw [norm_mul]
      exact (mul_le_mul (norm_ceTerm_le k x) (norm_ceWindow_le (ceLam m) x)
        (norm_nonneg _) (inv_nonneg.mpr (sq_nonneg _))).trans_eq (mul_one _)
  have hF_sum : Summable (fun k : ℕ ↦ ∫ x : ℝ, ‖ceTerm k x * W x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hF_bound (summable_inv_nat_add_one_sq.mul_left _)
  have hI_tsum :
      chirpletTransform
        (MeasureTheory.Lp.toTemperedDistribution
          ((MeasureTheory.memLp_one_iff_integrable.mpr ceSignal_integrable).toLp ceSignal))
        (evenPowGaussianWindow 1 one_pos) 0 0 (ceLam m) = ∑' k : ℕ, I k := by
    rw [chirpletTransform_integrable_apply ceSignal_integrable,
      MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hpt := Summable.of_norm_bounded summable_inv_nat_add_one_sq (fun k ↦ norm_ceTerm_le k x)
    have hsimp : ceSignal x * star (evenPowGaussianWindow 1 one_pos (x - 0)) *
        Complex.exp (-2 * Real.pi * Complex.I * (0 : ℝ) * (x - (0 : ℝ)) -
          Real.pi * Complex.I * (ceLam m : ℝ) * (x - (0 : ℝ)) ^ 2) = ceSignal x * W x := by
      dsimp [W]; simp [mul_assoc]
    dsimp only; rw [hsimp]; exact (hpt.tsum_mul_right (W x)).symm
  have hI_summ : Summable I :=
    Summable.of_norm_bounded hF_sum (fun _ ↦ norm_integral_le_integral_norm _)
  let Ioff : ℕ → ℂ := fun k ↦ if k = m then 0 else I k
  have hI_split := hI_summ.tsum_eq_add_tsum_ite m
  have hIoff_norm_bound : ‖∑' k : ℕ, Ioff k‖ ≤ K₀ * (ceLam m)⁻¹ := by
    have hpt_off : ∀ k : ℕ, ‖Ioff k‖ ≤
        (((k : ℝ) + 1) ^ 2)⁻¹ * ((Mb + 2) / (2 * Real.pi)) * (ceLam m)⁻¹ := fun k ↦ by
      by_cases hkm : k = m
      · subst hkm; simp only [Ioff, ite_true, norm_zero]; have hcm := ceLam_pos m; positivity
      · dsimp [Ioff]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm]
        exact ceTerm_off_integral_norm_le hMb_nn hMb hkm
    have hsum_rhs : Summable (fun k : ℕ ↦
        (((k : ℝ) + 1) ^ 2)⁻¹ * ((Mb + 2) / (2 * Real.pi)) * (ceLam m)⁻¹) :=
      (summable_inv_nat_add_one_sq.mul_right _).mul_right _
    have hsum_off := hsum_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_off
    refine (norm_tsum_le_tsum_norm hsum_off).trans
      ((Summable.tsum_le_tsum hpt_off hsum_off hsum_rhs).trans_eq ?_)
    rw [Summable.tsum_mul_right _ (summable_inv_nat_add_one_sq.mul_right _),
      Summable.tsum_mul_right _ summable_inv_nat_add_one_sq]
  have hlower : ‖I m‖ - K₀ * (ceLam m)⁻¹ ≤ ‖∑' k : ℕ, I k‖ := by
    change ∑' k : ℕ, I k = I m + ∑' k : ℕ, Ioff k at hI_split
    have htri : ‖I m‖ ≤ ‖I m + ∑' k : ℕ, Ioff k‖ + ‖∑' k : ℕ, Ioff k‖ := by
      simpa using norm_sub_le (I m + ∑' k : ℕ, Ioff k) (∑' k : ℕ, Ioff k)
    rw [hI_split]; linarith
  have hm_ge1 : (1 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hCK_le_m : C + K₀ ≤ (m : ℝ) := by
    dsimp [m]; exact (Nat.le_ceil _).trans (by push_cast; linarith)
  have hpow_neg1 : (ceLam m) ^ (-((2 * (1 : ℕ) + 1 : ℝ) / 3)) = (ceLam m)⁻¹ := by
    rw [show -((2 * (1 : ℕ) + 1 : ℝ) / 3) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hmain_lt : (C + K₀) * (ceLam m)⁻¹ <
      (1 / 4 : ℝ) * (((m : ℝ) + 1) ^ 2)⁻¹ * Real.exp (-Real.pi * ((m : ℝ) + 3) ^ 2) := by
    let xm : ℝ := (m : ℝ)
    have hxm1 : 1 ≤ xm := hm_ge1; have hxm0 : 0 ≤ xm := by linarith
    have hCK_le_xm : C + K₀ ≤ xm := hCK_le_m
    have hquad_poly : 4 * (C + K₀) * (xm + 1) ^ 2 < 1 + 6 * xm ^ 2 + 18 * xm ^ 4 := by
      have h2 : (xm + 1) ^ 2 ≤ 4 * xm ^ 2 := by nlinarith
      have h3 : 4 * (C + K₀) * (xm + 1) ^ 2 ≤ 16 * xm ^ 3 :=
        (mul_le_mul (show 4 * (C + K₀) ≤ 4 * xm by linarith) h2 (sq_nonneg _)
          (by positivity)).trans_eq (by ring)
      have h4 : xm ^ 3 ≤ xm ^ 4 := by nlinarith [pow_nonneg hxm0 2]
      have h5 : (0 : ℝ) < 1 + 6 * xm ^ 2 + 2 * xm ^ 4 := by positivity
      linarith
    have hexp_bound : 1 + 6 * xm ^ 2 + 18 * xm ^ 4 ≤
        Real.exp (10 * (xm + 2) ^ 2 - Real.pi * (xm + 3) ^ 2) := by
      have hq := Real.quadratic_le_exp_of_nonneg (x := 6 * xm ^ 2) (by positivity)
      have hsq : Real.pi * (xm + 3) ^ 2 ≤ 4 * (xm + 3) ^ 2 :=
        mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg _)
      exact (by ring : 1 + 6 * xm ^ 2 + (6 * xm ^ 2) ^ 2 / 2 = 1 + 6 * xm ^ 2 + 18 * xm ^ 4) ▸
        hq.trans (Real.exp_le_exp.mpr (by nlinarith))
    have hdiv := div_lt_div_of_pos_right (lt_of_lt_of_le hquad_poly hexp_bound)
      (by have := ceLam_pos m; positivity : 0 < 4 * (xm + 1) ^ 2 * ceLam m)
    have hne1 : xm + 1 ≠ 0 := by linarith
    have hne2 : ceLam m ≠ 0 := (ceLam_pos m).ne'
    have hleft : (4 * (C + K₀) * (xm + 1) ^ 2) / (4 * (xm + 1) ^ 2 * ceLam m) =
        (C + K₀) * (ceLam m)⁻¹ := by field_simp [hne1, hne2]
    have hright : Real.exp (10 * (xm + 2) ^ 2 - Real.pi * (xm + 3) ^ 2) /
        (4 * (xm + 1) ^ 2 * ceLam m) =
        (1 / 4 : ℝ) * ((xm + 1) ^ 2)⁻¹ * Real.exp (-Real.pi * (xm + 3) ^ 2) := by
      rw [show Real.exp (10 * (xm + 2) ^ 2 - Real.pi * (xm + 3) ^ 2) =
        ceLam m * Real.exp (-Real.pi * (xm + 3) ^ 2) by
          dsimp [ceLam, xm]; rw [← Real.exp_add]; congr 1; ring]
      field_simp [hne1, hne2]
    rwa [hleft, hright] at hdiv
  have hIm_lower := ceTerm_self_integral_lower m
  rw [hI_tsum, hpow_neg1]; rw [add_mul] at hmain_lt; linarith

end Papers.arxiv_2112_01857
