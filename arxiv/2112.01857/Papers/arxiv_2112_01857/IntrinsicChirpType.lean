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

public import Papers.arxiv_2112_01857.ChirpletTransform
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Intrinsic Chirp Type Functions and Local Chirplet Approximations

This module formalizes $\epsilon$-intrinsic chirp type ($\epsilon$-ICT) functions (Definition 5),
superpositions of well-separated $\epsilon$-ICT components (Definition 6), resonant
time-frequency-chirp rate zones $Z_k$, disjointness of resonant zones (Appendix Lemma 1), and
off-zone decay and cross-component tail bounds (Appendix Lemma 2) under standard Lean axioms.

## Main declarations

* `supNormReal`: uniform supremum norm `⨆ x : ℝ, |f x|` on `ℝ`.
* `IsEpsICT`, `ictComponent`, `ictComponentDistribution`: Definition 5 (`\epsilon`-ICT function)
  and its canonical tempered distribution in `𝓢'(ℝ, ℂ)`.
* `IsWellSeparatedICTSuperposition`, `ictSuperposition`, `ictSuperpositionDistribution`:
  Definition 6 (`\mathcal{A}_{\epsilon, \Delta}`) and its tempered distribution.
* `HasWindowDecay`, `windowMoment`, `resonantZone`: window chirp-transform decay condition,
  absolute window moments `I_n`, and resonant neighborhoods `Z_k`.
* `resonantZone_disjoint`: Appendix Lemma 1 (`Z_k` and `Z_l` are disjoint for `k ≠ l`).
* `ictErrorE`, `norm_chirpletTransform_ictComponent_off_zone`,
  `norm_chirpletTransform_ictSuperposition_sub_component`: Appendix Lemma 2.


## Source correspondence

* `arxiv.tex` (`arXiv:2112.01857v2`), Section 3.1
  (`arxiv.tex:533-575`): Definition 5, Definition 6, and Eq. (7) (`\label{definition Zk}`);
  Appendix A.2 (`\label{section:supp}`, `arxiv.tex:1210-1269`): Lemmas 3 and 4 (`\label{lemma:1}`
  and `\label{lemma:2}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2112_01857

open Complex Filter MeasureTheory SchwartzMap Topology
open scoped Real

/-! ### Uniform supremum norm and Taylor remainder bounds -/

/-- The uniform supremum norm `‖f‖_∞ = ⨆ x : ℝ, |f x|` of a real-valued function on `ℝ`. -/
def supNormReal (f : ℝ → ℝ) : ℝ :=
  ⨆ x : ℝ, |f x|

/-- Definitional equation for `supNormReal`. -/
theorem supNormReal_def (f : ℝ → ℝ) : supNormReal f = ⨆ x : ℝ, |f x| := by
  rw [supNormReal]

/-- Nonnegativity of `supNormReal`. -/
theorem supNormReal_nonneg (f : ℝ → ℝ) : 0 ≤ supNormReal f :=
  Real.iSup_nonneg fun x ↦ abs_nonneg (f x)

/-- Pointwise bound by `supNormReal` for a bounded real-valued function. -/
theorem abs_le_supNormReal {f : ℝ → ℝ} (hf : ∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M) (x : ℝ) :
    |f x| ≤ supNormReal f := by
  rcases hf with ⟨M, hM⟩
  exact le_ciSup ⟨M, Set.forall_mem_range.mpr hM⟩ x

/-- Upper bound for `supNormReal` from a uniform pointwise bound. -/
theorem supNormReal_le {f : ℝ → ℝ} {M : ℝ} (hM : ∀ x : ℝ, |f x| ≤ M) :
    supNormReal f ≤ M :=
  ciSup_le hM

/-- First-order mean-value increment bound `|f x - f t| ≤ M₁ * |x - t|`. -/
theorem abs_sub_le_of_abs_deriv_le {f : ℝ → ℝ} {M₁ : ℝ}
    (hf : Differentiable ℝ f) (hM : ∀ y : ℝ, |deriv f y| ≤ M₁) (t x : ℝ) :
    |f x - f t| ≤ M₁ * |x - t| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := deriv f) (s := Set.univ)
    (fun y _ ↦ (hf y).hasDerivAt.hasDerivWithinAt)
    (fun y _ ↦ by simpa [Real.norm_eq_abs] using hM y)
    convex_univ (Set.mem_univ t) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hmvt

/-- Second-order Taylor remainder bound `|f x - f t - deriv f t * (x - t)| ≤ M₂ / 2 * |x - t|^2`. -/
theorem abs_sub_sub_deriv_mul_le {f : ℝ → ℝ} {M₂ : ℝ}
    (hf : ContDiff ℝ 2 f) (hM : ∀ y : ℝ, |iteratedDeriv 2 f y| ≤ M₂) (t x : ℝ) :
    |f x - f t - deriv f t * (x - t)| ≤ M₂ / 2 * |x - t| ^ 2 := by
  set h : ℝ := x - t
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf_succ : ContDiff ℝ (1 + 1 : ℕ) f := hf
  have hdf : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf_succ).2.2
  let g : ℝ → ℝ := fun s : ℝ ↦ f (t + s * h)
  let g' : ℝ → ℝ := fun s : ℝ ↦ deriv f (t + s * h) * h
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ ↦ t + u * h) h s := by
      simpa using ((hasDerivAt_id s).mul_const h).const_add t
    simpa [g, g', Function.comp_def, mul_comm] using
      ((hf1.differentiable one_ne_zero (t + s * h)).hasDerivAt.scomp s hlin)
  have hg'_diff : Differentiable ℝ g' :=
    ((hdf.differentiable one_ne_zero).comp (differentiable_const t |>.add
      (differentiable_id.mul_const h))).mul_const h
  have hg'_bound : ∀ s : ℝ, |g' s - g' 0| ≤ M₂ * |h| ^ 2 * |s| := by
    intro s
    have hderiv_g' : ∀ u : ℝ, deriv g' u = iteratedDeriv 2 f (t + u * h) * h ^ 2 := by
      intro u
      have hlin : HasDerivAt (fun v : ℝ ↦ t + v * h) h u := by
        simpa using ((hasDerivAt_id u).mul_const h).const_add t
      have hd1 : HasDerivAt g' (iteratedDeriv 2 f (t + u * h) * h ^ 2) u := by
        have h0 :=
          ((hdf.differentiable one_ne_zero (t + u * h)).hasDerivAt.scomp u hlin).mul_const h
        have heq : deriv (deriv f) = iteratedDeriv 2 f := by
          ext y; rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [heq] at h0
        simpa [g', Function.comp_def, mul_comm, mul_assoc, sq] using h0
      exact hd1.deriv
    have hmvt := abs_sub_le_of_abs_deriv_le hg'_diff (fun u ↦ by
      rw [hderiv_g', abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (hM _) (sq_nonneg _)) 0 s
    rw [sub_zero] at hmvt
    calc |g' s - g' 0| ≤ (M₂ * |h| ^ 2) * |s| := hmvt
      _ = M₂ * |h| ^ 2 * |s| := rfl
  have hftc : g 1 - g 0 - g' 0 = ∫ s in (0 : ℝ)..1, (g' s - g' 0) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
      (hg'_diff.continuous.intervalIntegrable 0 1)
    have h2 : ∫ _s in (0 : ℝ)..1, g' 0 = g' 0 := by simp
    rw [← h1, intervalIntegral.integral_sub (hg'_diff.continuous.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1), h2]
  have hint_le : |∫ s in (0 : ℝ)..1, (g' s - g' 0)| ≤ M₂ / 2 * |h| ^ 2 := by
    have hdom : ∫ s in (0 : ℝ)..1, M₂ * |h| ^ 2 * s = M₂ / 2 * |h| ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      norm_num; ring
    rw [← hdom]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hg'_diff.continuous.sub continuous_const).abs.intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun s hs ↦ ?_
    calc |g' s - g' 0| ≤ M₂ * |h| ^ 2 * |s| := hg'_bound s
      _ = M₂ * |h| ^ 2 * s := by rw [abs_of_nonneg hs.1]
  have heq_lhs : f x - f t - deriv f t * (x - t) = g 1 - g 0 - g' 0 := by
    simp [g, g', h, add_sub_cancel]
  rw [heq_lhs, hftc]
  exact hint_le

/-- Third-order Taylor remainder bound
`|φ x - (φ t + deriv φ t * (x - t) + 1 / 2 * iteratedDeriv 2 φ t * (x - t)^2)| ≤`
`M₃ / 6 * |x - t|^3`. -/
private theorem abs_taylor2_remainder_le {φ : ℝ → ℝ} {M₃ : ℝ}
    (hφ : ContDiff ℝ 3 φ) (hM : ∀ y : ℝ, |iteratedDeriv 3 φ y| ≤ M₃) (t x : ℝ) :
    |φ x - (φ t + deriv φ t * (x - t) + 1 / 2 * iteratedDeriv 2 φ t * (x - t) ^ 2)| ≤
      M₃ / 6 * |x - t| ^ 3 := by
  set h : ℝ := x - t
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφ_succ : ContDiff ℝ (2 + 1 : ℕ) φ := hφ
  have hdφ : ContDiff ℝ 2 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ_succ).2.2
  have hdφ_bound : ∀ y : ℝ, |iteratedDeriv 2 (deriv φ) y| ≤ M₃ := by
    intro y
    have heq : iteratedDeriv 2 (deriv φ) y = iteratedDeriv 3 φ y := by
      rw [← iteratedDeriv_succ']
    rw [heq]; exact hM y
  let g : ℝ → ℝ := fun s : ℝ ↦ φ (t + s * h)
  let r : ℝ → ℝ := fun s : ℝ ↦
    deriv φ (t + s * h) * h - deriv φ t * h - iteratedDeriv 2 φ t * h ^ 2 * s
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ g u - (φ t + deriv φ t * h * u +
        1 / 2 * iteratedDeriv 2 φ t * h ^ 2 * u ^ 2)) (r s) s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ ↦ t + u * h) h s := by
      simpa using ((hasDerivAt_id s).mul_const h).const_add t
    have hdg : HasDerivAt g (deriv φ (t + s * h) * h) s := by
      simpa [g, Function.comp_def, mul_comm] using
        ((hφ1.differentiable one_ne_zero (t + s * h)).hasDerivAt.scomp s hlin)
    have hdpoly : HasDerivAt
        (fun u : ℝ ↦ φ t + deriv φ t * h * u + 1 / 2 * iteratedDeriv 2 φ t * h ^ 2 * u ^ 2)
        (deriv φ t * h + iteratedDeriv 2 φ t * h ^ 2 * s) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ φ t + deriv φ t * h * u) (deriv φ t * h) s := by
        simpa using ((hasDerivAt_id s).const_mul (deriv φ t * h)).const_add (φ t)
      have h2 : HasDerivAt (fun u : ℝ ↦ 1 / 2 * iteratedDeriv 2 φ t * h ^ 2 * u ^ 2)
          (iteratedDeriv 2 φ t * h ^ 2 * s) s := by
        convert ((hasDerivAt_pow 2 s).const_mul (1 / 2 * iteratedDeriv 2 φ t * h ^ 2)) using 1
        ring
      exact h1.add h2
    convert hdg.sub hdpoly using 1
    simp only [r]; ring
  have hr_cont : Continuous r := by
    unfold r
    exact ((hdφ.continuous.comp
      (continuous_const.add (continuous_id.mul_const h))).mul_const h).sub
      continuous_const |>.sub (continuous_const.mul continuous_id)
  have hr_bound : ∀ s : ℝ, |r s| ≤ M₃ / 2 * |h| ^ 3 * s ^ 2 := by
    intro s
    have htay := abs_sub_sub_deriv_mul_le hdφ hdφ_bound t (t + s * h)
    have heq_d2 : deriv (deriv φ) t = iteratedDeriv 2 φ t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq_d2] at htay
    have heq_r : r s =
        (deriv φ (t + s * h) - deriv φ t - iteratedDeriv 2 φ t * ((t + s * h) - t)) * h := by
      simp only [r, add_sub_cancel_left]; ring
    rw [heq_r, abs_mul]
    have hsub : |(t + s * h) - t| = |s| * |h| := by rw [add_sub_cancel_left, abs_mul]
    rw [hsub] at htay
    calc |deriv φ (t + s * h) - deriv φ t - iteratedDeriv 2 φ t * ((t + s * h) - t)| * |h|
        ≤ (M₃ / 2 * (|s| * |h|) ^ 2) * |h| := mul_le_mul_of_nonneg_right htay (abs_nonneg h)
      _ = M₃ / 2 * |h| ^ 3 * s ^ 2 := by rw [mul_pow, sq_abs]; ring
  have hftc : g 1 - (φ t + deriv φ t * h * 1 + 1 / 2 * iteratedDeriv 2 φ t * h ^ 2 * 1 ^ 2) =
      ∫ s in (0 : ℝ)..1, r s := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
      (hr_cont.intervalIntegrable 0 1)
    simpa [g] using h1.symm
  have hint_le : |∫ s in (0 : ℝ)..1, r s| ≤ M₃ / 6 * |h| ^ 3 := by
    have hdom : ∫ s in (0 : ℝ)..1, M₃ / 2 * |h| ^ 3 * s ^ 2 = M₃ / 6 * |h| ^ 3 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num; ring
    rw [← hdom]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      (hr_cont.abs.intervalIntegrable 0 1)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1) fun s _ ↦ hr_bound s
  have heq_lhs :
      φ x - (φ t + deriv φ t * (x - t) + 1 / 2 * iteratedDeriv 2 φ t * (x - t) ^ 2) =
        g 1 - (φ t + deriv φ t * h * 1 + 1 / 2 * iteratedDeriv 2 φ t * h ^ 2 * 1 ^ 2) := by
    simp only [g, h]; ring_nf
  rw [heq_lhs, hftc]
  exact hint_le

/-! ### Definition 5: $\epsilon$-Intrinsic Chirp Type functions -/

/-- Definition 5 (`arxiv.tex:533-544`): a signal `x ↦ A x * exp (2π i φ x)` is of the
`ε`-intrinsic chirp type (`ε`-ICT) if `ε > 0`, `A ∈ C^2(ℝ) ∩ L^∞(ℝ)` with `A(x) > 0`,
`φ ∈ C^3(ℝ)` with `0 < inf_x φ'(x)` and `sup_x φ'(x) < ∞`, and
`|A'(x)|, |A''(x)|, |φ'''(x)| ≤ ε * φ'(x)` for all `x ∈ ℝ`. -/
def IsEpsICT (ε : ℝ) (A φ : ℝ → ℝ) : Prop :=
  0 < ε ∧
  ContDiff ℝ 2 A ∧
  (∃ M_A : ℝ, ∀ x : ℝ, |A x| ≤ M_A) ∧
  ContDiff ℝ 3 φ ∧
  (∃ c_min : ℝ, 0 < c_min ∧ ∀ x : ℝ, c_min ≤ deriv φ x) ∧
  (∃ c_max : ℝ, ∀ x : ℝ, deriv φ x ≤ c_max) ∧
  (∀ x : ℝ, 0 < A x) ∧
  (∀ x : ℝ, |deriv A x| ≤ ε * deriv φ x) ∧
  (∀ x : ℝ, |iteratedDeriv 2 A x| ≤ ε * deriv φ x) ∧
  (∀ x : ℝ, |iteratedDeriv 3 φ x| ≤ ε * deriv φ x)

/-- Definitional equation for `IsEpsICT`. -/
theorem isEpsICT_def (ε : ℝ) (A φ : ℝ → ℝ) :
    IsEpsICT ε A φ =
      (0 < ε ∧
        ContDiff ℝ 2 A ∧
        (∃ M_A : ℝ, ∀ x : ℝ, |A x| ≤ M_A) ∧
        ContDiff ℝ 3 φ ∧
        (∃ c_min : ℝ, 0 < c_min ∧ ∀ x : ℝ, c_min ≤ deriv φ x) ∧
        (∃ c_max : ℝ, ∀ x : ℝ, deriv φ x ≤ c_max) ∧
        (∀ x : ℝ, 0 < A x) ∧
        (∀ x : ℝ, |deriv A x| ≤ ε * deriv φ x) ∧
        (∀ x : ℝ, |iteratedDeriv 2 A x| ≤ ε * deriv φ x) ∧
        (∀ x : ℝ, |iteratedDeriv 3 φ x| ≤ ε * deriv φ x)) := by
  rw [IsEpsICT]

/-- Simplification lemma unfolding `IsEpsICT`. -/
@[simp]
theorem isEpsICT_iff (ε : ℝ) (A φ : ℝ → ℝ) :
    IsEpsICT ε A φ ↔
      0 < ε ∧
      ContDiff ℝ 2 A ∧
      (∃ M_A : ℝ, ∀ x : ℝ, |A x| ≤ M_A) ∧
      ContDiff ℝ 3 φ ∧
      (∃ c_min : ℝ, 0 < c_min ∧ ∀ x : ℝ, c_min ≤ deriv φ x) ∧
      (∃ c_max : ℝ, ∀ x : ℝ, deriv φ x ≤ c_max) ∧
      (∀ x : ℝ, 0 < A x) ∧
      (∀ x : ℝ, |deriv A x| ≤ ε * deriv φ x) ∧
      (∀ x : ℝ, |iteratedDeriv 2 A x| ≤ ε * deriv φ x) ∧
      (∀ x : ℝ, |iteratedDeriv 3 φ x| ≤ ε * deriv φ x) :=
  Iff.rfl

namespace IsEpsICT

variable {ε : ℝ} {A φ : ℝ → ℝ}

theorem eps_pos (h : IsEpsICT ε A φ) : 0 < ε := h.1

theorem contDiff_A (h : IsEpsICT ε A φ) : ContDiff ℝ 2 A := h.2.1

theorem bdd_A (h : IsEpsICT ε A φ) : ∃ M_A : ℝ, ∀ x : ℝ, |A x| ≤ M_A := h.2.2.1

theorem contDiff_phi (h : IsEpsICT ε A φ) : ContDiff ℝ 3 φ := h.2.2.2.1

theorem deriv_phi_pos_lower (h : IsEpsICT ε A φ) :
    ∃ c_min : ℝ, 0 < c_min ∧ ∀ x : ℝ, c_min ≤ deriv φ x := h.2.2.2.2.1

theorem deriv_phi_upper (h : IsEpsICT ε A φ) :
    ∃ c_max : ℝ, ∀ x : ℝ, deriv φ x ≤ c_max := h.2.2.2.2.2.1

theorem A_pos (h : IsEpsICT ε A φ) (x : ℝ) : 0 < A x := h.2.2.2.2.2.2.1 x

theorem abs_deriv_A_le (h : IsEpsICT ε A φ) (x : ℝ) : |deriv A x| ≤ ε * deriv φ x :=
  h.2.2.2.2.2.2.2.1 x

theorem abs_iteratedDeriv_two_A_le (h : IsEpsICT ε A φ) (x : ℝ) :
    |iteratedDeriv 2 A x| ≤ ε * deriv φ x :=
  h.2.2.2.2.2.2.2.2.1 x

theorem abs_iteratedDeriv_three_phi_le (h : IsEpsICT ε A φ) (x : ℝ) :
    |iteratedDeriv 3 φ x| ≤ ε * deriv φ x :=
  h.2.2.2.2.2.2.2.2.2 x

theorem deriv_phi_pos (h : IsEpsICT ε A φ) (x : ℝ) : 0 < deriv φ x := by
  rcases h.deriv_phi_pos_lower with ⟨c_min, hc_pos, hc_le⟩
  exact hc_pos.trans_le (hc_le x)

theorem bdd_deriv_phi (h : IsEpsICT ε A φ) : ∃ M : ℝ, ∀ x : ℝ, |deriv φ x| ≤ M := by
  rcases h.deriv_phi_upper with ⟨c_max, hc_max⟩
  refine ⟨c_max, fun x ↦ ?_⟩
  rw [abs_of_pos (h.deriv_phi_pos x)]
  exact hc_max x

theorem supNorm_deriv_phi_pos (h : IsEpsICT ε A φ) : 0 < supNormReal (deriv φ) := by
  rcases h.deriv_phi_pos_lower with ⟨c_min, hc_pos, hc_le⟩
  calc 0 < c_min := hc_pos
    _ ≤ |deriv φ 0| := (hc_le 0).trans (le_abs_self _)
    _ ≤ supNormReal (deriv φ) := abs_le_supNormReal h.bdd_deriv_phi 0

theorem bdd_deriv_A (h : IsEpsICT ε A φ) : ∃ M : ℝ, ∀ x : ℝ, |deriv A x| ≤ M := by
  refine ⟨ε * supNormReal (deriv φ), fun x ↦ (h.abs_deriv_A_le x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_le_supNormReal h.bdd_deriv_phi x)) h.eps_pos.le

theorem bdd_iteratedDeriv_two_A (h : IsEpsICT ε A φ) :
    ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv 2 A x| ≤ M := by
  refine ⟨ε * supNormReal (deriv φ), fun x ↦ (h.abs_iteratedDeriv_two_A_le x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_le_supNormReal h.bdd_deriv_phi x)) h.eps_pos.le

theorem bdd_iteratedDeriv_three_phi (h : IsEpsICT ε A φ) :
    ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv 3 φ x| ≤ M := by
  refine ⟨ε * supNormReal (deriv φ), fun x ↦ (h.abs_iteratedDeriv_three_phi_le x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_le_supNormReal h.bdd_deriv_phi x)) h.eps_pos.le

theorem bdd_iteratedDeriv_two_phi (h : IsEpsICT ε A φ) :
    ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv 2 φ x| ≤ M := by
  rcases h.bdd_deriv_phi with ⟨M₁, hM₁⟩
  rcases h.bdd_iteratedDeriv_three_phi with ⟨M₃, hM₃⟩
  have hM₃_nonneg : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃ 0)
  have hφ_succ : ContDiff ℝ (2 + 1 : ℕ) φ := h.contDiff_phi
  have hdφ : ContDiff ℝ 2 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ_succ).2.2
  have hdφ3 : ∀ y : ℝ, |iteratedDeriv 2 (deriv φ) y| ≤ M₃ := by
    intro y
    rw [← iteratedDeriv_succ']
    exact hM₃ y
  refine ⟨2 * M₁ + M₃ / 2, fun t ↦ ?_⟩
  have htay := abs_sub_sub_deriv_mul_le hdφ hdφ3 t (t + 1)
  have heq_d2 : deriv (deriv φ) t = iteratedDeriv 2 φ t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [heq_d2] at htay
  have heq : iteratedDeriv 2 φ t =
      deriv φ (t + 1) - deriv φ t - (deriv φ (t + 1) - deriv φ t -
        iteratedDeriv 2 φ t * ((t + 1) - t)) := by
    ring
  have htri1 : |deriv φ (t + 1) - deriv φ t -
      (deriv φ (t + 1) - deriv φ t - iteratedDeriv 2 φ t * ((t + 1) - t))| ≤
      |deriv φ (t + 1) - deriv φ t| +
        |deriv φ (t + 1) - deriv φ t - iteratedDeriv 2 φ t * ((t + 1) - t)| :=
    abs_sub _ _
  have htri2 : |deriv φ (t + 1) - deriv φ t| ≤ |deriv φ (t + 1)| + |deriv φ t| :=
    abs_sub _ _
  simp only [add_sub_cancel_left, abs_one, one_pow, mul_one] at htay heq htri1
  rw [heq]
  linarith [hM₁ (t + 1), hM₁ t]

end IsEpsICT

/-- The complex-valued $\epsilon$-ICT component `x ↦ A x * exp (2π i φ x)`. -/
def ictComponent (A φ : ℝ → ℝ) (x : ℝ) : ℂ :=
  (A x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ x)

/-- Definitional equation for `ictComponent`. -/
theorem ictComponent_def (A φ : ℝ → ℝ) :
    ictComponent A φ = fun x : ℝ ↦ (A x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ x) := by
  funext x; rw [ictComponent]

/-- Pointwise evaluation of `ictComponent`. -/
@[simp]
theorem ictComponent_apply (A φ : ℝ → ℝ) (x : ℝ) :
    ictComponent A φ x = (A x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ x) := by
  rw [ictComponent]

/-- Unit modulus of the oscillatory phase factor `exp (2π i θ)` for real `θ`. -/
theorem norm_exp_two_pi_I_mul_real (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * θ)‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (θ : ℂ)).re = 0 := by
    have h1 : (2 * Real.pi * Complex.I * (θ : ℂ) : ℂ) =
        ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

/-- Pointwise norm of `ictComponent` when `0 < A x`. -/
theorem norm_ictComponent_of_pos {A φ : ℝ → ℝ} {x : ℝ} (hA : 0 < A x) :
    ‖ictComponent A φ x‖ = A x := by
  rw [ictComponent_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le]
  rw [norm_exp_two_pi_I_mul_real, mul_one]

/-- Continuity of `ictComponent` under `IsEpsICT`. -/
theorem continuous_ictComponent {ε : ℝ} {A φ : ℝ → ℝ} (hICT : IsEpsICT ε A φ) :
    Continuous (ictComponent A φ) := by
  have hA : Continuous A := hICT.contDiff_A.continuous
  have hφ : Continuous φ := hICT.contDiff_phi.continuous
  unfold ictComponent
  exact (Complex.continuous_ofReal.comp hA).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ)))

/-- Membership of `ictComponent A φ` in `L^∞(ℝ, ℂ)` when `IsEpsICT ε A φ`. -/
theorem memLp_ictComponent {ε : ℝ} {A φ : ℝ → ℝ} (hICT : IsEpsICT ε A φ) :
    MemLp (ictComponent A φ) ⊤ volume := by
  rcases hICT.bdd_A with ⟨M_A, hM_A⟩
  refine MeasureTheory.memLp_top_of_bound (continuous_ictComponent hICT).aestronglyMeasurable M_A
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_ictComponent_of_pos (hICT.A_pos x)]
  exact (le_abs_self (A x)).trans (hM_A x)

/-- Canonical tempered distribution in `𝓢'(ℝ, ℂ)` associated with an `ε`-ICT component. -/
def ictComponentDistribution {ε : ℝ} {A φ : ℝ → ℝ} (hICT : IsEpsICT ε A φ) : 𝓢'(ℝ, ℂ) :=
  MeasureTheory.Lp.toTemperedDistribution ((memLp_ictComponent hICT).toLp (ictComponent A φ))

/-- Definitional equation for `ictComponentDistribution`. -/
theorem ictComponentDistribution_def {ε : ℝ} {A φ : ℝ → ℝ} (hICT : IsEpsICT ε A φ) :
    ictComponentDistribution hICT =
      MeasureTheory.Lp.toTemperedDistribution
        ((memLp_ictComponent hICT).toLp (ictComponent A φ)) := by
  rw [ictComponentDistribution]

/-- Integral representation of `chirpletTransform` on `ictComponentDistribution`. -/
theorem chirpletTransform_ictComponentDistribution_apply {ε : ℝ} {A φ : ℝ → ℝ}
    (hICT : IsEpsICT ε A φ) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpletTransform (ictComponentDistribution hICT) g t ξ lam =
      ∫ x : ℝ, ictComponent A φ x * star (g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2) := by
  rw [chirpletTransform_apply, ictComponentDistribution_def,
    MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_ictComponent hICT).coeFn_toLp] with x hx
  rw [hx, chirpletAtom_apply, smul_eq_mul]
  ring

/-! ### Definition 6: Superposition of well-separated $\epsilon$-ICT components -/

/-- Definition 6 (`arxiv.tex:548-557`): a `K`-component signal `∑ k, A k x * exp (2π i φ k x)` lies
in the space `\mathcal{A}_{\epsilon, \Delta}` of superpositions of well-separated `ε`-ICT
components with separation `Δ > 0` if each component is `ε`-ICT and for all `k ≠ l` and `t ∈ ℝ`,
`|φ_k'(t) - φ_l'(t)| + |φ_k''(t) - φ_l''(t)| ≥ 2Δ`. -/
def IsWellSeparatedICTSuperposition {K : ℕ} (ε Δ : ℝ) (A φ : Fin K → ℝ → ℝ) : Prop :=
  0 < ε ∧
  0 < Δ ∧
  (∀ k : Fin K, IsEpsICT ε (A k) (φ k)) ∧
  (∀ k l : Fin K, k ≠ l → ∀ t : ℝ,
    2 * Δ ≤ |deriv (φ k) t - deriv (φ l) t| + |iteratedDeriv 2 (φ k) t - iteratedDeriv 2 (φ l) t|)

/-- Definitional equation for `IsWellSeparatedICTSuperposition`. -/
theorem isWellSeparatedICTSuperposition_def {K : ℕ} (ε Δ : ℝ) (A φ : Fin K → ℝ → ℝ) :
    IsWellSeparatedICTSuperposition ε Δ A φ =
      (0 < ε ∧
        0 < Δ ∧
        (∀ k : Fin K, IsEpsICT ε (A k) (φ k)) ∧
        (∀ k l : Fin K, k ≠ l → ∀ t : ℝ,
          2 * Δ ≤ |deriv (φ k) t - deriv (φ l) t| +
            |iteratedDeriv 2 (φ k) t - iteratedDeriv 2 (φ l) t|)) := by
  rw [IsWellSeparatedICTSuperposition]

/-- Simplification lemma unfolding `IsWellSeparatedICTSuperposition`. -/
@[simp]
theorem isWellSeparatedICTSuperposition_iff {K : ℕ} (ε Δ : ℝ) (A φ : Fin K → ℝ → ℝ) :
    IsWellSeparatedICTSuperposition ε Δ A φ ↔
      0 < ε ∧
      0 < Δ ∧
      (∀ k : Fin K, IsEpsICT ε (A k) (φ k)) ∧
      (∀ k l : Fin K, k ≠ l → ∀ t : ℝ,
        2 * Δ ≤ |deriv (φ k) t - deriv (φ l) t| +
          |iteratedDeriv 2 (φ k) t - iteratedDeriv 2 (φ l) t|) :=
  Iff.rfl

namespace IsWellSeparatedICTSuperposition

variable {K : ℕ} {ε Δ : ℝ} {A φ : Fin K → ℝ → ℝ}

theorem eps_pos (h : IsWellSeparatedICTSuperposition ε Δ A φ) : 0 < ε := h.1

theorem delta_pos (h : IsWellSeparatedICTSuperposition ε Δ A φ) : 0 < Δ := h.2.1

theorem ict (h : IsWellSeparatedICTSuperposition ε Δ A φ) (k : Fin K) :
    IsEpsICT ε (A k) (φ k) := h.2.2.1 k

theorem sep (h : IsWellSeparatedICTSuperposition ε Δ A φ) {k l : Fin K} (hkl : k ≠ l) (t : ℝ) :
    2 * Δ ≤ |deriv (φ k) t - deriv (φ l) t| + |iteratedDeriv 2 (φ k) t - iteratedDeriv 2 (φ l) t| :=
  h.2.2.2 k l hkl t

end IsWellSeparatedICTSuperposition

/-- The superposition `f(x) = ∑ k : Fin K, A_k(x) exp (2π i φ_k(x))`. -/
def ictSuperposition {K : ℕ} (A φ : Fin K → ℝ → ℝ) (x : ℝ) : ℂ :=
  ∑ k : Fin K, ictComponent (A k) (φ k) x

/-- Definitional equation for `ictSuperposition`. -/
theorem ictSuperposition_def {K : ℕ} (A φ : Fin K → ℝ → ℝ) :
    ictSuperposition A φ = fun x : ℝ ↦ ∑ k : Fin K, ictComponent (A k) (φ k) x := by
  funext x; rw [ictSuperposition]

/-- Pointwise evaluation of `ictSuperposition`. -/
@[simp]
theorem ictSuperposition_apply {K : ℕ} (A φ : Fin K → ℝ → ℝ) (x : ℝ) :
    ictSuperposition A φ x = ∑ k : Fin K, ictComponent (A k) (φ k) x := by
  rw [ictSuperposition]

/-- Canonical tempered distribution in `𝓢'(ℝ, ℂ)` associated with a well-separated `ε`-ICT
superposition. -/
def ictSuperpositionDistribution {K : ℕ} {ε Δ : ℝ} {A φ : Fin K → ℝ → ℝ}
    (hWS : IsWellSeparatedICTSuperposition ε Δ A φ) : 𝓢'(ℝ, ℂ) :=
  ∑ k : Fin K, ictComponentDistribution (hWS.ict k)

/-- Definitional equation for `ictSuperpositionDistribution`. -/
theorem ictSuperpositionDistribution_def {K : ℕ} {ε Δ : ℝ} {A φ : Fin K → ℝ → ℝ}
    (hWS : IsWellSeparatedICTSuperposition ε Δ A φ) :
    ictSuperpositionDistribution hWS = ∑ k : Fin K, ictComponentDistribution (hWS.ict k) := by
  rw [ictSuperpositionDistribution]

/-- Linearity decomposition of the chirplet transform of `ictSuperpositionDistribution`. -/
theorem chirpletTransform_ictSuperpositionDistribution_eq_sum {K : ℕ} {ε Δ : ℝ}
    {A φ : Fin K → ℝ → ℝ} (hWS : IsWellSeparatedICTSuperposition ε Δ A φ)
    (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam =
      ∑ k : Fin K, chirpletTransform (ictComponentDistribution (hWS.ict k)) g t ξ lam := by
  rw [ictSuperpositionDistribution_def, chirpletTransform_sum]

/-! ### Window decay, window moments, and resonant zones -/

/-- Multiplication of a Schwartz window `g : 𝓢(ℝ, ℂ)` by `x ↦ (x : ℂ) ^ n`. -/
def ictMulXSchwartz (n : ℕ) (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ n) g

/-- Pointwise evaluation of `ictMulXSchwartz`. -/
@[simp]
theorem ictMulXSchwartz_apply (n : ℕ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ictMulXSchwartz n g x = (x : ℂ) ^ n * g x := by
  rw [ictMulXSchwartz,
    SchwartzMap.smulLeftCLM_apply_apply
      (by fun_prop : (fun y : ℝ ↦ (y : ℂ) ^ n).HasTemperateGrowth),
    smul_eq_mul]

/-- The 2D chirp-Fourier transform `ǧ(ξ, λ) = ∫ g(x) exp(-2π i ξ x - π i λ x^2) dx`. -/
def ictWindowChirpTransform (g : 𝓢(ℝ, ℂ)) (ξ lam : ℝ) : ℂ :=
  ∫ x : ℝ, g x * Complex.exp (-2 * Real.pi * Complex.I * ξ * x -
    Real.pi * Complex.I * lam * x ^ 2)

/-- Definitional equation for `ictWindowChirpTransform`. -/
theorem ictWindowChirpTransform_def (g : 𝓢(ℝ, ℂ)) (ξ lam : ℝ) :
    ictWindowChirpTransform g ξ lam =
      ∫ x : ℝ, g x * Complex.exp (-2 * Real.pi * Complex.I * ξ * x -
        Real.pi * Complex.I * lam * x ^ 2) := by
  rw [ictWindowChirpTransform]

/-- Decay condition on the 2D chirp-Fourier transforms `\widecheck{(x^n g)}(\xi, \lambda)` for
`n = 0, 1, 2` away from `(0, 0)` (`arxiv.tex:569`, `1212`). -/
def HasWindowDecay (g : 𝓢(ℝ, ℂ)) (G : Fin 3 → ℝ) : Prop :=
  ∀ n : Fin 3, 0 < G n ∧
    ∀ ξ lam : ℝ, (ξ, lam) ≠ (0, 0) →
      ‖ictWindowChirpTransform (ictMulXSchwartz n g) ξ lam‖ ≤ G n / Real.sqrt (|ξ| + |lam|)

/-- Definitional equation for `HasWindowDecay`. -/
theorem hasWindowDecay_def (g : 𝓢(ℝ, ℂ)) (G : Fin 3 → ℝ) :
    HasWindowDecay g G =
      ∀ n : Fin 3, 0 < G n ∧
        ∀ ξ lam : ℝ, (ξ, lam) ≠ (0, 0) →
          ‖ictWindowChirpTransform (ictMulXSchwartz n g) ξ lam‖ ≤
            G n / Real.sqrt (|ξ| + |lam|) := by
  rw [HasWindowDecay]

/-- Simplification lemma unfolding `HasWindowDecay`. -/
@[simp]
theorem hasWindowDecay_iff (g : 𝓢(ℝ, ℂ)) (G : Fin 3 → ℝ) :
    HasWindowDecay g G ↔
      ∀ n : Fin 3, 0 < G n ∧
        ∀ ξ lam : ℝ, (ξ, lam) ≠ (0, 0) →
          ‖ictWindowChirpTransform (ictMulXSchwartz n g) ξ lam‖ ≤ G n / Real.sqrt (|ξ| + |lam|) :=
  Iff.rfl

/-- The `n`-th absolute moment `I_n := ∫ x, |x|^n * ‖g(x)‖ dx` of a Schwartz window `g`
(`arxiv.tex:1214`). -/
def windowMoment (g : 𝓢(ℝ, ℂ)) (n : ℕ) : ℝ :=
  ∫ x : ℝ, |x| ^ n * ‖g x‖

/-- Definitional equation for `windowMoment`. -/
theorem windowMoment_def (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    windowMoment g n = ∫ x : ℝ, |x| ^ n * ‖g x‖ := by
  rw [windowMoment]

/-- Pointwise integral evaluation of `windowMoment`. -/
@[simp]
theorem windowMoment_apply (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    windowMoment g n = ∫ x : ℝ, |x| ^ n * ‖g x‖ := by
  rw [windowMoment]

/-- Nonnegativity of `windowMoment`. -/
theorem windowMoment_nonneg (g : 𝓢(ℝ, ℂ)) (n : ℕ) : 0 ≤ windowMoment g n :=
  integral_nonneg fun x ↦ mul_nonneg (pow_nonneg (abs_nonneg x) n) (norm_nonneg (g x))

/-- Integrability of `x ↦ |x|^n * ‖g x‖` for any Schwartz window `g : 𝓢(ℝ, ℂ)`. -/
theorem integrable_abs_pow_mul_norm_schwartz (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ n * ‖g x‖) volume := by
  have hint := ((ictMulXSchwartz n g).integrable (μ := volume)).norm
  refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [ictMulXSchwartz_apply]

/-- The resonant neighborhood `Z_k := {(t, ξ, λ) : |ξ - φ'(t)| + |λ - φ''(t)| < Δ}`
(`arxiv.tex:573`). -/
def resonantZone (φ : ℝ → ℝ) (Δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ | |p.2.1 - deriv φ p.1| + |p.2.2 - iteratedDeriv 2 φ p.1| < Δ}

/-- Definitional equation for `resonantZone`. -/
theorem resonantZone_def (φ : ℝ → ℝ) (Δ : ℝ) :
    resonantZone φ Δ =
      {p : ℝ × ℝ × ℝ | |p.2.1 - deriv φ p.1| + |p.2.2 - iteratedDeriv 2 φ p.1| < Δ} := by
  rw [resonantZone]

/-- Membership characterization for `resonantZone`. -/
@[simp]
theorem mem_resonantZone_iff (φ : ℝ → ℝ) (Δ : ℝ) (p : ℝ × ℝ × ℝ) :
    p ∈ resonantZone φ Δ ↔ |p.2.1 - deriv φ p.1| + |p.2.2 - iteratedDeriv 2 φ p.1| < Δ :=
  Iff.rfl

/-! ### Appendix Lemma 1: Disjointness of resonant zones -/

/-- Appendix Lemma 1 (`arxiv.tex:1217-1229`): for a superposition of well-separated `ε`-ICT
components with separation `Δ`, the resonant zones `Z_k` and `Z_l` are pairwise disjoint for
`k ≠ l`. -/
theorem resonantZone_disjoint {K : ℕ} {ε Δ : ℝ} {A φ : Fin K → ℝ → ℝ}
    (hWS : IsWellSeparatedICTSuperposition ε Δ A φ) {k l : Fin K} (hkl : k ≠ l) :
    Disjoint (resonantZone (φ k) Δ) (resonantZone (φ l) Δ) := by
  rw [Set.disjoint_left]
  rintro ⟨t, ξ, lam⟩ hk hl
  rw [mem_resonantZone_iff] at hk hl
  have hsep := hWS.sep hkl t
  have h1 : |deriv (φ k) t - deriv (φ l) t| ≤
      |ξ - deriv (φ k) t| + |ξ - deriv (φ l) t| := by
    calc |deriv (φ k) t - deriv (φ l) t|
        = |(deriv (φ k) t - ξ) + (ξ - deriv (φ l) t)| := by ring_nf
      _ ≤ |deriv (φ k) t - ξ| + |ξ - deriv (φ l) t| := abs_add_le _ _
      _ = |ξ - deriv (φ k) t| + |ξ - deriv (φ l) t| := by rw [abs_sub_comm]
  have h2 : |iteratedDeriv 2 (φ k) t - iteratedDeriv 2 (φ l) t| ≤
      |lam - iteratedDeriv 2 (φ k) t| + |lam - iteratedDeriv 2 (φ l) t| := by
    calc |iteratedDeriv 2 (φ k) t - iteratedDeriv 2 (φ l) t|
        = |(iteratedDeriv 2 (φ k) t - lam) + (lam - iteratedDeriv 2 (φ l) t)| := by ring_nf
      _ ≤ |iteratedDeriv 2 (φ k) t - lam| + |lam - iteratedDeriv 2 (φ l) t| := abs_add_le _ _
      _ = |lam - iteratedDeriv 2 (φ k) t| + |lam - iteratedDeriv 2 (φ l) t| := by
        rw [abs_sub_comm]
  linarith

/-! ### Reusable chirplet-window integral bound helper -/

/-- Unit modulus of the quadratic chirp modulation factor. -/
theorem norm_chirpMod_eq_one (ξ lam y : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * ξ * y -
      Real.pi * Complex.I * lam * y ^ 2)‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ) -
      Real.pi * Complex.I * (lam : ℂ) * (y : ℂ) ^ 2).re = 0 := by
    have h1 : (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ) -
        Real.pi * Complex.I * (lam : ℂ) * (y : ℂ) ^ 2 : ℂ) =
        (((-2 * Real.pi * ξ * y - Real.pi * lam * y ^ 2 : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

/-- Integrability of `x ↦ H x * star (ictMulXSchwartz n g (x - t)) * chirpMod` for a continuous
function `H` with polynomial growth `‖H x‖ ≤ C * |x - t| ^ m`. -/
theorem integrable_mul_chirpWindow_of_bound {H : ℝ → ℂ} (hH_cont : Continuous H)
    {C : ℝ} {m : ℕ} (t : ℝ) (hH : ∀ x : ℝ, ‖H x‖ ≤ C * |x - t| ^ m)
    (g : 𝓢(ℝ, ℂ)) (n : ℕ) (ξ lam : ℝ) :
    Integrable (fun x : ℝ ↦ H x * star (ictMulXSchwartz n g (x - t)) *
      Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
        Real.pi * Complex.I * lam * (x - t) ^ 2)) volume := by
  have hdom : Integrable (fun x : ℝ ↦ C * (|x - t| ^ (n + m) * ‖g (x - t)‖)) volume :=
    ((integrable_abs_pow_mul_norm_schwartz g (n + m)).comp_sub_right t).const_mul C
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ H x * star (ictMulXSchwartz n g (x - t)) *
      Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
        Real.pi * Complex.I * lam * (x - t) ^ 2)) volume := by
    have hg_cont : Continuous (fun x : ℝ ↦ star (ictMulXSchwartz n g (x - t))) :=
      continuous_star.comp
        ((ictMulXSchwartz n g).continuous.comp (continuous_id.sub continuous_const))
    have hexp_cont : Continuous (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
        Real.pi * Complex.I * lam * (x - t) ^ 2)) := by
      fun_prop
    exact ((hH_cont.mul hg_cont).mul hexp_cont).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_mul, norm_star, ictMulXSchwartz_apply, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_sub,
    norm_chirpMod_eq_one ξ lam (x - t), mul_one]
  calc ‖H x‖ * (|x - t| ^ n * ‖g (x - t)‖)
      ≤ (C * |x - t| ^ m) * (|x - t| ^ n * ‖g (x - t)‖) :=
        mul_le_mul_of_nonneg_right (hH x) (by positivity)
    _ = C * (|x - t| ^ (n + m) * ‖g (x - t)‖) := by
        rw [pow_add]; ring

/-- Integral norm bound `‖∫ x, H x * star (ictMulXSchwartz n g (x - t)) * chirpMod‖ ≤ C * I_{n+m}`
when `‖H x‖ ≤ C * |x - t| ^ m`. -/
theorem norm_integral_mul_chirpWindow_le {H : ℝ → ℂ} (hH_cont : Continuous H)
    {C : ℝ} {m : ℕ} (t : ℝ) (hH : ∀ x : ℝ, ‖H x‖ ≤ C * |x - t| ^ m)
    (g : 𝓢(ℝ, ℂ)) (n : ℕ) (ξ lam : ℝ) :
    ‖∫ x : ℝ, H x * star (ictMulXSchwartz n g (x - t)) *
      Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
        Real.pi * Complex.I * lam * (x - t) ^ 2)‖ ≤
      C * windowMoment g (n + m) := by
  have hint := integrable_mul_chirpWindow_of_bound hH_cont t hH g n ξ lam
  have hdom_int : ∫ x : ℝ, C * (|x - t| ^ (n + m) * ‖g (x - t)‖) =
      C * windowMoment g (n + m) := by
    rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self
      (fun y : ℝ ↦ |y| ^ (n + m) * ‖g y‖) t, windowMoment_apply]
  rw [← hdom_int]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (((integrable_abs_pow_mul_norm_schwartz g (n + m)).comp_sub_right t).const_mul C)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul, norm_mul, norm_star, ictMulXSchwartz_apply, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_sub,
    norm_chirpMod_eq_one ξ lam (x - t), mul_one]
  calc ‖H x‖ * (|x - t| ^ n * ‖g (x - t)‖)
      ≤ (C * |x - t| ^ m) * (|x - t| ^ n * ‖g (x - t)‖) :=
        mul_le_mul_of_nonneg_right (hH x) (by positivity)
    _ = C * (|x - t| ^ (n + m) * ‖g (x - t)‖) := by
        rw [pow_add]; ring

/-- Norm bound `‖Complex.exp (I * θ) - 1‖ ≤ |θ|` for real `θ`. -/
private theorem norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
    (f' := fun s : ℝ ↦ Complex.I * Complex.exp (Complex.I * (s : ℂ)))
    (s := Set.univ)
    (fun s _ ↦ by
      have hs : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      convert ((hs.const_mul Complex.I).cexp).hasDerivWithinAt using 1; ring)
    (fun s _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
      have hre : (Complex.I * (s : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero])
    convex_univ (Set.mem_univ 0) (Set.mem_univ θ)
  simpa [Real.norm_eq_abs] using hmvt

/-- Norm bound `‖Complex.exp (2π i α) - Complex.exp (2π i β)‖ ≤ 2π * |α - β|` for real `α, β`. -/
private theorem norm_cexp_two_pi_I_sub_le (α β : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * α) -
      Complex.exp (2 * Real.pi * Complex.I * β)‖ ≤ 2 * Real.pi * |α - β| := by
  have hfac : Complex.exp (2 * Real.pi * Complex.I * α) -
      Complex.exp (2 * Real.pi * Complex.I * β) =
      Complex.exp (2 * Real.pi * Complex.I * β) *
        (Complex.exp (Complex.I * ((2 * Real.pi * (α - β) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (β : ℂ)).re = 0 := by
    have h1 : (2 * Real.pi * Complex.I * (β : ℂ) : ℂ) =
        ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero, one_mul]
  refine (norm_cexp_I_mul_sub_one_le (2 * Real.pi * (α - β))).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

/-! ### Appendix Lemma 2: Off-zone decay and cross-component tail bounds -/

/-- The component-wise error factor `E_{k, n}(t)` (`arxiv.tex:1235`):
`E_{k, n}(t) := ‖φ'‖_{L^∞} I_{n+1} + (G_n + (π / 3) ‖φ'‖_{L^∞} I_{n+3}) A(t)`. -/
def ictErrorE (g : 𝓢(ℝ, ℂ)) (G : Fin 3 → ℝ) (A φ : ℝ → ℝ) (n : Fin 3) (t : ℝ) : ℝ :=
  supNormReal (deriv φ) * windowMoment g (n.1 + 1) +
    (G n + Real.pi / 3 * supNormReal (deriv φ) * windowMoment g (n.1 + 3)) * A t

/-- Definitional equation for `ictErrorE`. -/
theorem ictErrorE_def (g : 𝓢(ℝ, ℂ)) (G : Fin 3 → ℝ) (A φ : ℝ → ℝ) (n : Fin 3) (t : ℝ) :
    ictErrorE g G A φ n t =
      supNormReal (deriv φ) * windowMoment g (n.1 + 1) +
        (G n + Real.pi / 3 * supNormReal (deriv φ) * windowMoment g (n.1 + 3)) * A t := by
  rw [ictErrorE]

/-- Nonnegativity of `ictErrorE`. -/
theorem ictErrorE_nonneg {ε : ℝ} {A φ : ℝ → ℝ} (hICT : IsEpsICT ε A φ)
    {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ} (hG : HasWindowDecay g G) (n : Fin 3) (t : ℝ) :
    0 ≤ ictErrorE g G A φ n t := by
  rw [ictErrorE_def]
  have h1 := supNormReal_nonneg (deriv φ)
  have h2 := windowMoment_nonneg g (n.1 + 1)
  have h3 := windowMoment_nonneg g (n.1 + 3)
  have hGn := (hG n).1.le
  have hAt := (hICT.A_pos t).le
  positivity

/-- Uniform upper bound on `ictErrorE g G A φ n t` independent of `t`. -/
theorem ictErrorE_bdd {ε : ℝ} {A φ : ℝ → ℝ} (hICT : IsEpsICT ε A φ)
    {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ} (hG : HasWindowDecay g G) (n : Fin 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ictErrorE g G A φ n t ≤ M := by
  refine ⟨supNormReal (deriv φ) * windowMoment g (n.1 + 1) +
      (G n + Real.pi / 3 * supNormReal (deriv φ) * windowMoment g (n.1 + 3)) * supNormReal A,
    ?_, fun t ↦ ?_⟩
  · have h1 := supNormReal_nonneg (deriv φ)
    have h2 := windowMoment_nonneg g (n.1 + 1)
    have h3 := windowMoment_nonneg g (n.1 + 3)
    have hGn := (hG n).1.le
    have hA := supNormReal_nonneg A
    positivity
  · rw [ictErrorE_def]
    have h1 := supNormReal_nonneg (deriv φ)
    have h3 := windowMoment_nonneg g (n.1 + 3)
    have hGn := (hG n).1.le
    have hAt : A t ≤ supNormReal A := (le_abs_self _).trans (abs_le_supNormReal hICT.bdd_A t)
    gcongr

/-- Appendix Lemma 2, first estimate (`arxiv.tex:1233-1235`): when `√Δ = ε⁻¹` and
`(t, ξ, λ) ∉ Z_k`, the chirplet transform of a single `ε`-ICT component `f_k` against
`x^n g` satisfies `‖T_{f_k}^{(x^n g)}(t, ξ, λ)‖ ≤ ε * E_{k, n}(t)`. -/
theorem norm_chirpletTransform_ictComponent_off_zone {ε Δ : ℝ} {A φ : ℝ → ℝ}
    (hICT : IsEpsICT ε A φ) {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ} (hG : HasWindowDecay g G)
    (hΔ : Real.sqrt Δ = ε⁻¹) (n : Fin 3) {t ξ lam : ℝ}
    (hoff : (t, ξ, lam) ∉ resonantZone φ Δ) :
    ‖chirpletTransform (ictComponentDistribution hICT) (ictMulXSchwartz n.1 g) t ξ lam‖ ≤
      ε * ictErrorE g G A φ n t := by
  rw [chirpletTransform_ictComponentDistribution_apply]
  have hA_cont : Continuous A := hICT.contDiff_A.continuous
  have hφ_cont : Continuous φ := hICT.contDiff_phi.continuous
  have hφ1 : ContDiff ℝ 1 φ := hICT.contDiff_phi.of_le (by norm_num)
  have hA1 : ContDiff ℝ 1 A := hICT.contDiff_A.of_le (by norm_num)
  let p2 : ℝ → ℝ := fun x : ℝ ↦
    φ t + deriv φ t * (x - t) + 1 / 2 * iteratedDeriv 2 φ t * (x - t) ^ 2
  have hp2_cont : Continuous p2 := by
    unfold p2
    fun_prop
  let f₁ : ℝ → ℂ := fun x : ℝ ↦
    ((A x - A t : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ x)
  let f₂ : ℝ → ℂ := fun x : ℝ ↦
    (A t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * p2 x)
  let f₃ : ℝ → ℂ := fun x : ℝ ↦
    (A t : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * φ x) -
      Complex.exp (2 * Real.pi * Complex.I * p2 x))
  have hf_split : ∀ x : ℝ, ictComponent A φ x = f₁ x + f₂ x + f₃ x := by
    intro x
    simp only [ictComponent_apply, f₁, f₂, f₃, Complex.ofReal_sub]
    ring
  let W : ℝ → ℂ := fun x : ℝ ↦ star (ictMulXSchwartz n.1 g (x - t)) *
    Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
      Real.pi * Complex.I * lam * (x - t) ^ 2)
  have hf₁_cont : Continuous f₁ :=
    (Complex.continuous_ofReal.comp (hA_cont.sub continuous_const)).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ_cont)))
  have hf₂_cont : Continuous f₂ :=
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hp2_cont)))
  have hf₃_cont : Continuous f₃ :=
    continuous_const.mul
      ((Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp hφ_cont))).sub
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp hp2_cont))))
  have hf₁_bnd : ∀ x : ℝ, ‖f₁ x‖ ≤ (ε * supNormReal (deriv φ)) * |x - t| ^ 1 := by
    intro x
    simp only [f₁, norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_one,
      norm_exp_two_pi_I_mul_real, mul_one]
    exact abs_sub_le_of_abs_deriv_le (hA1.differentiable one_ne_zero)
      (fun y ↦ (hICT.abs_deriv_A_le y).trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_le_supNormReal hICT.bdd_deriv_phi y)) hICT.eps_pos.le)) t x
  have hf₂_bnd : ∀ x : ℝ, ‖f₂ x‖ ≤ A t * |x - t| ^ 0 := by
    intro x
    simp only [f₂, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hICT.A_pos t).le, pow_zero,
      mul_one]
    have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (p2 x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * (p2 x : ℂ)).re = 0 := by
        have h1 : (2 * Real.pi * Complex.I * (p2 x : ℂ) : ℂ) =
            ((2 * Real.pi * p2 x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [hre, Real.exp_zero]
    rw [hexp1, mul_one]
  have hf₃_bnd : ∀ x : ℝ,
      ‖f₃ x‖ ≤ (ε * (Real.pi / 3 * supNormReal (deriv φ)) * A t) * |x - t| ^ 3 := by
    intro x
    simp only [f₃, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hICT.A_pos t).le]
    have htay := abs_taylor2_remainder_le hICT.contDiff_phi
      (fun y ↦ (hICT.abs_iteratedDeriv_three_phi_le y).trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_le_supNormReal hICT.bdd_deriv_phi y)) hICT.eps_pos.le)) t x
    have hexp_sub := (norm_cexp_two_pi_I_sub_le (φ x) (p2 x)).trans
      (mul_le_mul_of_nonneg_left htay (by positivity))
    calc A t * ‖Complex.exp (2 * Real.pi * Complex.I * φ x) -
            Complex.exp (2 * Real.pi * Complex.I * p2 x)‖
        ≤ A t * (2 * Real.pi * (ε * supNormReal (deriv φ) / 6 * |x - t| ^ 3)) :=
          mul_le_mul_of_nonneg_left hexp_sub (hICT.A_pos t).le
      _ = (ε * (Real.pi / 3 * supNormReal (deriv φ)) * A t) * |x - t| ^ 3 := by ring
  have hint₁ : Integrable (fun x : ℝ ↦ f₁ x * W x) volume := by
    dsimp only [W]
    simp_rw [← mul_assoc]
    exact integrable_mul_chirpWindow_of_bound hf₁_cont t hf₁_bnd g n.1 ξ lam
  have hint₂ : Integrable (fun x : ℝ ↦ f₂ x * W x) volume := by
    dsimp only [W]
    simp_rw [← mul_assoc]
    exact integrable_mul_chirpWindow_of_bound hf₂_cont t hf₂_bnd g n.1 ξ lam
  have hint₃ : Integrable (fun x : ℝ ↦ f₃ x * W x) volume := by
    dsimp only [W]
    simp_rw [← mul_assoc]
    exact integrable_mul_chirpWindow_of_bound hf₃_cont t hf₃_bnd g n.1 ξ lam
  have hint_eq : (∫ x : ℝ, ictComponent A φ x * star (ictMulXSchwartz n.1 g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2)) =
      (∫ x : ℝ, f₁ x * W x) + (∫ x : ℝ, f₂ x * W x) + (∫ x : ℝ, f₃ x * W x) := by
    have h12 : (∫ x : ℝ, (f₁ x * W x + f₂ x * W x)) =
        (∫ x : ℝ, f₁ x * W x) + (∫ x : ℝ, f₂ x * W x) :=
      integral_add hint₁ hint₂
    have h123 : (∫ x : ℝ, ((f₁ x * W x + f₂ x * W x) + f₃ x * W x)) =
        (∫ x : ℝ, (f₁ x * W x + f₂ x * W x)) + (∫ x : ℝ, f₃ x * W x) :=
      integral_add (hint₁.add hint₂) hint₃
    rw [← h12, ← h123]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [W]
    rw [hf_split x]; ring
  have hbnd₁ : ‖∫ x : ℝ, f₁ x * W x‖ ≤ ε * (supNormReal (deriv φ) * windowMoment g (n.1 + 1)) := by
    have h : ‖∫ x : ℝ, f₁ x * W x‖ ≤ (ε * supNormReal (deriv φ)) * windowMoment g (n.1 + 1) := by
      dsimp only [W]
      simp_rw [← mul_assoc]
      exact norm_integral_mul_chirpWindow_le hf₁_cont t hf₁_bnd g n.1 ξ lam
    linarith [show (ε * supNormReal (deriv φ)) * windowMoment g (n.1 + 1) =
      ε * (supNormReal (deriv φ) * windowMoment g (n.1 + 1)) by ring]
  have hbnd₂ : ‖∫ x : ℝ, f₂ x * W x‖ ≤ ε * (G n * A t) := by
    have hrew₂ : (∫ x : ℝ, f₂ x * W x) =
        ((A t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ t)) *
          star (ictWindowChirpTransform (ictMulXSchwartz n.1 g)
            (-(ξ - deriv φ t)) (-(lam - iteratedDeriv 2 φ t))) := by
      rw [ictWindowChirpTransform_def, Complex.star_def, ← integral_conj, ← integral_const_mul]
      conv_rhs => rw [← MeasureTheory.integral_sub_right_eq_self _ t]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [f₂, p2, W]
      rw [← Complex.star_def, star_mul, Complex.star_def, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ
          (-2 * Real.pi * Complex.I * ((-(ξ - deriv φ t) : ℝ) : ℂ) * ((x - t : ℝ) : ℂ) -
            Real.pi * Complex.I * ((-(lam - iteratedDeriv 2 φ t) : ℝ) : ℂ) *
              ((x - t : ℝ) : ℂ) ^ 2) =
          2 * Real.pi * Complex.I * ((-(ξ - deriv φ t) : ℝ) : ℂ) * ((x - t : ℝ) : ℂ) +
          Real.pi * Complex.I * ((-(lam - iteratedDeriv 2 φ t) : ℝ) : ℂ) *
            ((x - t : ℝ) : ℂ) ^ 2 := by
        simp only [map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
          map_ofNat, map_pow]
        ring
      rw [hconj]
      calc _
          = (A t : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (p2 x : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x - t : ℝ) : ℂ) -
                Real.pi * Complex.I * (lam : ℂ) * ((x - t : ℝ) : ℂ) ^ 2)) *
              starRingEnd ℂ ((ictMulXSchwartz n.1 g) (x - t)) := by
            dsimp only [p2]; push_cast; ring
        _ = (A t : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (φ t : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((-(ξ - deriv φ t) : ℝ) : ℂ) *
                  ((x - t : ℝ) : ℂ) +
                Real.pi * Complex.I * ((-(lam - iteratedDeriv 2 φ t) : ℝ) : ℂ) *
                  ((x - t : ℝ) : ℂ) ^ 2)) *
              starRingEnd ℂ ((ictMulXSchwartz n.1 g) (x - t)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 3; dsimp only [p2]; push_cast; ring
        _ = _ := by ring
    rw [hrew₂, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hICT.A_pos t).le,
      norm_star, norm_exp_two_pi_I_mul_real, mul_one]
    rw [mem_resonantZone_iff, not_lt] at hoff
    dsimp only at hoff
    have hsqrt_pos : 0 < Real.sqrt Δ := by rw [hΔ]; exact inv_pos.mpr hICT.eps_pos
    have hΔ_pos : 0 < Δ := by
      have : 0 < Real.sqrt Δ ^ 2 := sq_pos_of_pos hsqrt_pos
      rwa [Real.sq_sqrt (by
        by_contra h
        push Not at h
        rw [Real.sqrt_eq_zero_of_nonpos h.le] at hsqrt_pos
        exact lt_irrefl 0 hsqrt_pos)] at this
    have hne0 : (-(ξ - deriv φ t), -(lam - iteratedDeriv 2 φ t)) ≠ (0, 0) := by
      intro h0
      rw [Prod.mk.injEq, neg_eq_zero, neg_eq_zero] at h0
      simp only [h0.1, h0.2, abs_zero, add_zero] at hoff
      linarith
    have hdec := (hG n).2 (-(ξ - deriv φ t)) (-(lam - iteratedDeriv 2 φ t)) hne0
    rw [abs_neg, abs_neg] at hdec
    have hsqrt_le : Real.sqrt Δ ≤ Real.sqrt (|ξ - deriv φ t| + |lam - iteratedDeriv 2 φ t|) :=
      Real.sqrt_le_sqrt hoff
    have hdiv_le :
        G n / Real.sqrt (|ξ - deriv φ t| + |lam - iteratedDeriv 2 φ t|) ≤ G n / Real.sqrt Δ :=
      div_le_div_of_nonneg_left (hG n).1.le hsqrt_pos hsqrt_le
    rw [hΔ, div_inv_eq_mul] at hdiv_le
    calc A t * ‖ictWindowChirpTransform (ictMulXSchwartz n.1 g)
            (-(ξ - deriv φ t)) (-(lam - iteratedDeriv 2 φ t))‖
        ≤ A t * (G n * ε) := mul_le_mul_of_nonneg_left (hdec.trans hdiv_le) (hICT.A_pos t).le
      _ = ε * (G n * A t) := by ring
  have hbnd₃ : ‖∫ x : ℝ, f₃ x * W x‖ ≤
      ε * (Real.pi / 3 * supNormReal (deriv φ) * windowMoment g (n.1 + 3) * A t) := by
    have h := norm_integral_mul_chirpWindow_le hf₃_cont t hf₃_bnd g n.1 ξ lam
    dsimp only [W]
    simp_rw [← mul_assoc]
    convert h using 1
    ring
  rw [hint_eq, ictErrorE_def]
  have htri : ‖(∫ x : ℝ, f₁ x * W x) + (∫ x : ℝ, f₂ x * W x) + (∫ x : ℝ, f₃ x * W x)‖ ≤
      ‖∫ x : ℝ, f₁ x * W x‖ + ‖∫ x : ℝ, f₂ x * W x‖ + ‖∫ x : ℝ, f₃ x * W x‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith [show ε * (supNormReal (deriv φ) * windowMoment g (n.1 + 1) +
      (G n + Real.pi / 3 * supNormReal (deriv φ) * windowMoment g (n.1 + 3)) * A t) =
    ε * (supNormReal (deriv φ) * windowMoment g (n.1 + 1)) +
      ε * (G n * A t) +
      ε * (Real.pi / 3 * supNormReal (deriv φ) * windowMoment g (n.1 + 3) * A t) by ring]

/-- Appendix Lemma 2, second estimate (`arxiv.tex:1235-1236`): when `√Δ = ε⁻¹` and
`(t, ξ, lam) ∈ Z_k`, the interference from all other components `l ≠ k` satisfies
`‖T_f^{(x^n g)}(t, ξ, λ) - T_{f_k}^{(x^n g)}(t, ξ, λ)‖ ≤ ε * ∑ l ∈ univ.erase k, E_{l, n}(t)`. -/
theorem norm_chirpletTransform_ictSuperposition_sub_component {K : ℕ} {ε Δ : ℝ}
    {A φ : Fin K → ℝ → ℝ} (hWS : IsWellSeparatedICTSuperposition ε Δ A φ)
    {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ} (hG : HasWindowDecay g G)
    (hΔ : Real.sqrt Δ = ε⁻¹) (n : Fin 3) {k : Fin K} {t ξ lam : ℝ}
    (hin : (t, ξ, lam) ∈ resonantZone (φ k) Δ) :
    ‖chirpletTransform (ictSuperpositionDistribution hWS) (ictMulXSchwartz n.1 g) t ξ lam -
        chirpletTransform (ictComponentDistribution (hWS.ict k)) (ictMulXSchwartz n.1 g) t ξ lam‖ ≤
      ε * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) n t := by
  rw [chirpletTransform_ictSuperpositionDistribution_eq_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), add_sub_cancel_left,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
  have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
  have hoff : (t, ξ, lam) ∉ resonantZone (φ l) Δ :=
    Set.disjoint_left.mp (resonantZone_disjoint hWS hlk.symm) hin
  exact norm_chirpletTransform_ictComponent_off_zone (hWS.ict l) hG hΔ n hoff


end Papers.arxiv_2112_01857
