module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, "Observer Path Planning for
   Maximum Information", arXiv:2103.02059v2, https://arxiv.org/abs/2103.02059, DOI:
   https://doi.org/10.1080/02331934.2021.2011868. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2103_02059.MaximumPrincipleP1

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimal Control Characterization, Switching Function, and Singular Arcs

This module formalizes the analytical optimality results in Sections 2.1 and 2.2 of
C. Yalçın Kaya, *Observer Path Planning for Maximum Information* (`arXiv:2103.02059v2`),
deriving them from the Maximum Principle established in `MaximumPrinciple.lean` and
`MaximumPrincipleP1.lean`.

Note on multi-valued / two-argument inverse tangent notation: as explained in `bot6.tex`
(Section 1 after Eq. `(2)` and Section 3.1 where `θ(0) = π` satisfies Proposition 3),
`arctan(y / x)` in Propositions 2 and 3 denotes the multi-valued / quadrant-aware inverse tangent
solving `tan θ = λ_y / λ_x` (and minimizing `H̃` in `(P1)`). We state the tangent and modulo-`π`
identities (`Real.arctan (λ_y / λ_x) + k * π`), the exact modulo-`2π` minimizer characterization
`Real.arctan2 (-λ_y) (-λ_x) + k * (2 * π)` whenever `(λ_x, λ_y) ≠ (0, 0)`, and the principal
branch identity `θ(t) = Real.arctan (λ_y(t) / λ_x(t))` when `λ_x(t) < 0` and
`θ(t) ∈ (-π / 2, π / 2)`.

## Main declarations

* `Papers.arxiv_2103_02059.optimalControlP3_of_switching`,
  `Papers.arxiv_2103_02059.IsBangBangOn`, `Papers.arxiv_2103_02059.IsSingularOn`,
  `Papers.arxiv_2103_02059.bangBang_ae_abs_eq`: bang-bang control law and switching/singular
  regimes for Problem `(P3)`.
* `Papers.arxiv_2103_02059.hasDerivWithinAt_switching_terminal`,
  `Papers.arxiv_2103_02059.hasDerivWithinAt_switching_terminal_of_admissible`: vanishing
  terminal derivative `λ̇_θ(tf) = 0` of the switching function.
* `Papers.arxiv_2103_02059.singular_control_eq_zero`,
  `Papers.arxiv_2103_02059.singular_control_tan_eq`,
  `Papers.arxiv_2103_02059.singular_control_arctan_mod_pi`,
  `Papers.arxiv_2103_02059.singular_control_of_optimalP3`: characterization of singular
  (interior) arcs for Problem `(P3)`.
* `Papers.arxiv_2103_02059.optimalControlP1_minimizer_eq`,
  `Papers.arxiv_2103_02059.optimalControlP1_principal_arctan_eq`,
  `Papers.arxiv_2103_02059.optimalControlP1_stationarity`,
  `Papers.arxiv_2103_02059.optimalControlP1_terminal_indeterminate`,
  `Papers.arxiv_2103_02059.optimalControlP1_terminal_indeterminate_of_admissible`: optimal
  control law and terminal indeterminacy for Problem `(P1)`.
* `Papers.arxiv_2103_02059.bang_and_interior_arcs_P3`: synthesis of bang arcs and interior
  arcs for Problem `(P3)` sharing the `(P1)`/`(P3)` adjoint equations for `(λ_x, λ_y)`.

## Source correspondence

* `bot6.tex`, Section 2.1:
  - Eq. `\eqref{eqn:u_opt1}` and Proposition 1 (``,
    Eq. `\eqref{eqn:u_opt2}`): `optimalControlP3_bang_pos`, `optimalControlP3_bang_neg`,
    `optimalControlP3_of_switching`.
  - "Bang–bang and singular control": `IsBangBangOn`, `IsSingularOn`, `bangBang_ae_abs_eq`.
  - Fact 1 (``): `hasDerivWithinAt_switching_terminal`,
    `hasDerivWithinAt_switching_terminal_of_admissible`.
  - Proposition 2 (``, Eq. `\eqref{eqn:theta_sing}`):
    `singular_control_eq_zero`, `singular_control_tan_eq`, `singular_control_arctan_mod_pi`,
    `singular_control_of_optimalP3`.
* `bot6.tex`, Section 2.2:
  - Eqs. `\eqref{eqn:theta_opt}`–`\eqref{eqn:theta_opt1}` and Proposition 3
    (``, Eq. `\eqref{eqn:theta_opt2}`): `optimalControlP1_minimizer_eq`,
    `optimalControlP1_principal_arctan_eq`, `optimalControlP1_stationarity`.
  - Remark 2: `optimalControlP1_terminal_indeterminate`,
    `optimalControlP1_terminal_indeterminate_of_admissible`.
  - Corollary 1 (``, Eqs. `\eqref{ODE_lambda_x}`–`\eqref{ODE_lambda_y}` and
    `\eqref{lambdat_x}`–`\eqref{lambdat_y}`): `bang_and_interior_arcs_P3`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2103_02059

/-! ### Bang-bang and singular regimes for Problem `(P3)` -/

section BangBangAndSwitching

/-- Pointwise bang-bang consequence of switching-function minimization: if `λ_θ < 0` and
`λ_θ * u ≤ λ_θ * w` for all `w ∈ [-v * a, v * a]` (with `u ∈ [-v * a, v * a]`), then
`u = v * a`. -/
theorem optimalControlP3_bang_pos {v a lamθ u : ℝ} (hva : -v * a ≤ v * a)
    (hu : u ∈ Icc (-v * a) (v * a)) (hlam : lamθ < 0)
    (hmin : ∀ w ∈ Icc (-v * a) (v * a), lamθ * u ≤ lamθ * w) : u = v * a := by
  nlinarith [hmin (v * a) ⟨hva, le_rfl⟩, hu.2]

/-- Pointwise bang-bang consequence of switching-function minimization: if `0 < λ_θ` and
`λ_θ * u ≤ λ_θ * w` for all `w ∈ [-v * a, v * a]` (with `u ∈ [-v * a, v * a]`), then
`u = -v * a`. -/
theorem optimalControlP3_bang_neg {v a lamθ u : ℝ} (hva : -v * a ≤ v * a)
    (hu : u ∈ Icc (-v * a) (v * a)) (hlam : 0 < lamθ)
    (hmin : ∀ w ∈ Icc (-v * a) (v * a), lamθ * u ≤ lamθ * w) : u = -v * a := by
  nlinarith [hmin (-v * a) ⟨le_rfl, hva⟩, hu.1]

/-- Optimal control law for Problem `(P3)` in terms of the switching function: every
`(P3)`-optimal pair `(s, u)` admits a nonvanishing adjoint `lam` satisfying `IsAdjointP3` such
that for a.e. `t ∈ [0, tf]`, `λ_θ(t) < 0 → u(t) = v * a`, `0 < λ_θ(t) → u(t) = -v * a`, and
`|u(t)| ≤ v * a`. -/
theorem optimalControlP3_of_switching {tf v x0 y0 θ0 a : ℝ}
    {s : Fin 6 → W12Interval tf} {u : LinfInterval tf}
    (hopt : IsOptimalP3 tf v x0 y0 θ0 a s u) :
    ∃ lam : Fin 6 → W12Interval tf,
      IsAdjointP3 tf v s lam ∧
      (∀ t ∈ Icc 0 tf, w12VecRep hopt.1.1.1 lam t ≠ 0) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tf),
        (w12VecRep hopt.1.1.1 lam t 2 < 0 → u t = v * a) ∧
        (0 < w12VecRep hopt.1.1.1 lam t 2 → u t = -v * a) ∧
        |u t| ≤ v * a := by
  obtain ⟨lam, hadj, hnz, -, hsw⟩ := maximumPrinciple_P3 hopt
  obtain ⟨⟨_, hv, -, -, -⟩, ha, hu_bnd⟩ := hopt.1
  have hva : -v * a ≤ v * a := by linarith [mul_nonneg hv.le ha]
  refine ⟨lam, hadj, hnz, ?_⟩
  filter_upwards [hsw, hu_bnd] with t ht hbd
  have hmem : u t ∈ Icc (-v * a) (v * a) :=
    ⟨by linarith [(abs_le.mp hbd).1], (abs_le.mp hbd).2⟩
  exact ⟨fun hlt ↦ optimalControlP3_bang_pos hva hmem hlt ht,
    fun hgt ↦ optimalControlP3_bang_neg hva hmem hgt ht, hbd⟩

/-- Bang-bang regime predicate on `[r', r''] ⊆ [0, tf]`: the switching function `λ_θ` is nonzero
almost everywhere on `[r', r'']`. -/
def IsBangBangOn {tf : ℝ} (htf : 0 < tf) (lam : Fin 6 → W12Interval tf) (r' r'' : ℝ) : Prop :=
  Icc r' r'' ⊆ Icc 0 tf ∧ ∀ᵐ t ∂volume.restrict (Icc r' r''), w12VecRep htf lam t 2 ≠ 0

/-- Definitional unfolding of `IsBangBangOn`. -/
theorem isBangBangOn_def {tf : ℝ} (htf : 0 < tf) (lam : Fin 6 → W12Interval tf) (r' r'' : ℝ) :
    IsBangBangOn htf lam r' r'' =
      (Icc r' r'' ⊆ Icc 0 tf ∧ ∀ᵐ t ∂volume.restrict (Icc r' r''), w12VecRep htf lam t 2 ≠ 0) :=
  rfl

/-- Equivalence characterization of `IsBangBangOn`. -/
@[simp, grind =]
theorem isBangBangOn_iff {tf : ℝ} (htf : 0 < tf) (lam : Fin 6 → W12Interval tf) (r' r'' : ℝ) :
    IsBangBangOn htf lam r' r'' ↔
      Icc r' r'' ⊆ Icc 0 tf ∧ ∀ᵐ t ∂volume.restrict (Icc r' r''), w12VecRep htf lam t 2 ≠ 0 :=
  Iff.rfl

/-- Singular regime predicate on `[t', t''] ⊆ [0, tf]`: the switching function `λ_θ` vanishes
almost everywhere on `[t', t'']`. -/
def IsSingularOn {tf : ℝ} (htf : 0 < tf) (lam : Fin 6 → W12Interval tf) (t' t'' : ℝ) : Prop :=
  Icc t' t'' ⊆ Icc 0 tf ∧ ∀ᵐ t ∂volume.restrict (Icc t' t''), w12VecRep htf lam t 2 = 0

/-- Definitional unfolding of `IsSingularOn`. -/
theorem isSingularOn_def {tf : ℝ} (htf : 0 < tf) (lam : Fin 6 → W12Interval tf) (t' t'' : ℝ) :
    IsSingularOn htf lam t' t'' =
      (Icc t' t'' ⊆ Icc 0 tf ∧ ∀ᵐ t ∂volume.restrict (Icc t' t''), w12VecRep htf lam t 2 = 0) :=
  rfl

/-- Equivalence characterization of `IsSingularOn`. -/
@[simp, grind =]
theorem isSingularOn_iff {tf : ℝ} (htf : 0 < tf) (lam : Fin 6 → W12Interval tf) (t' t'' : ℝ) :
    IsSingularOn htf lam t' t'' ↔
      Icc t' t'' ⊆ Icc 0 tf ∧ ∀ᵐ t ∂volume.restrict (Icc t' t''), w12VecRep htf lam t 2 = 0 :=
  Iff.rfl

/-- On any bang-bang subinterval `[r', r''] ⊆ [0, tf]` where `λ_θ` minimizes the switching
product, `|u(t)| = v * a` and `|θ'(t)| = a` hold almost everywhere on `[r', r'']`. -/
theorem bangBang_ae_abs_eq {tf v x0 y0 θ0 a : ℝ}
    {s lam : Fin 6 → W12Interval tf} {u : LinfInterval tf}
    (hs : IsAdmissibleP3 tf v x0 y0 θ0 a s u)
    (hsw : ∀ᵐ t ∂volume.restrict (Icc 0 tf), ∀ w ∈ Icc (-v * a) (v * a),
      w12VecRep hs.1.1 lam t 2 * u t ≤ w12VecRep hs.1.1 lam t 2 * w)
    {r' r'' : ℝ} (hbb : IsBangBangOn hs.1.1 lam r' r'') :
    (∀ᵐ t ∂volume.restrict (Icc r' r''), |u t| = v * a) ∧
    (∀ᵐ t ∂volume.restrict (Icc r' r''),
      HasDerivAt (fun r ↦ w12VecRep hs.1.1 s r 2) (u t / v) t ∧
      |u t / v| = a) := by
  have hs' := hs
  obtain ⟨⟨htf, hv, -, -, hode⟩, ha, hu_bnd⟩ := hs'
  have hva : -v * a ≤ v * a := by
    have : 0 ≤ v * a := mul_nonneg hv.le ha
    linarith
  have hsub : Measure.restrict volume (Icc r' r'') ≤ Measure.restrict volume (Icc 0 tf) :=
    Measure.restrict_mono hbb.1 le_rfl
  have hsw' := ae_mono hsub hsw
  have hu' := ae_mono hsub hu_bnd
  have hode' := ae_mono hsub hode
  have habs : ∀ᵐ t ∂volume.restrict (Icc r' r''), |u t| = v * a := by
    filter_upwards [hsw', hu', hbb.2] with t ht hbd hne
    have hmem : u t ∈ Icc (-v * a) (v * a) := by
      rw [abs_le] at hbd
      exact ⟨by linarith [hbd.1], hbd.2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [optimalControlP3_bang_pos hva hmem hlt ht, abs_of_nonneg (mul_nonneg hv.le ha)]
    · rw [optimalControlP3_bang_neg hva hmem hgt ht, show -v * a = -(v * a) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg hv.le ha)]
  refine ⟨habs, ?_⟩
  filter_upwards [hode', habs] with t ht hab
  have hd2 : HasDerivAt (fun r ↦ w12VecRep htf s r 2) (u t / v) t := by
    have h2 := (hasDerivAt_euclideanSpace_iff.mp ht) 2
    rwa [dynP3_2] at h2
  refine ⟨hd2, ?_⟩
  rw [abs_div, abs_of_pos hv, hab, mul_div_cancel_left₀ _ hv.ne']

/-- Under `IsAdjointP3` along a non-colliding trajectory, the switching function `λ_θ` has zero
derivative within `[0, tf]` at the terminal time `tf`: `λ̇_θ(tf) = 0`. -/
theorem hasDerivWithinAt_switching_terminal {tf v : ℝ}
    {s lam : Fin 6 → W12Interval tf} (hadj : IsAdjointP3 tf v s lam)
    (hnc : ∀ t ∈ Icc 0 tf, w12VecRep hadj.1 s t 0 ^ 2 + w12VecRep hadj.1 s t 1 ^ 2 ≠ 0) :
    HasDerivWithinAt (fun r ↦ w12VecRep hadj.1 lam r 2) 0 (Icc 0 tf) tf := by
  have hadj' := hadj
  obtain ⟨htf, -, -⟩ := hadj'
  have hexp := (adjointP3_expanded_iff htf s lam hnc).mp hadj
  set rep_s := w12VecRep htf s
  set rep_lam := w12VecRep htf lam
  let g : ℝ → ℝ := fun τ ↦
    v * (rep_lam τ 0 * Real.sin (rep_s τ 2) - rep_lam τ 1 * Real.cos (rep_s τ 2))
  have hs_c : ContinuousOn rep_s (Icc 0 tf) := w12VecRep_continuousOn htf s
  have hlam_c : ContinuousOn rep_lam (Icc 0 tf) := w12VecRep_continuousOn htf lam
  have hs0 : ContinuousOn (fun t ↦ rep_s t 2) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).continuous.comp_continuousOn hs_c
  have hl0 : ContinuousOn (fun t ↦ rep_lam t 0) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).continuous.comp_continuousOn hlam_c
  have hl1 : ContinuousOn (fun t ↦ rep_lam t 1) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).continuous.comp_continuousOn hlam_c
  have hg_cont : ContinuousOn g (Icc 0 tf) :=
    continuousOn_const.mul
      ((hl0.mul (Real.continuous_sin.comp_continuousOn hs0)).sub
        (hl1.mul (Real.continuous_cos.comp_continuousOn hs0)))
  have hg_int : IntegrableOn g (Icc 0 tf) := hg_cont.integrableOn_Icc
  have hlam2_ac : AbsolutelyContinuousOnInterval (fun r ↦ rep_lam r 2) 0 tf :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL htf (lam 2)
  have hlam2_ae : ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt (fun r ↦ rep_lam r 2) (g t) t := by
    filter_upwards [hexp.2.2.2.2] with t ht
    exact ht.2.2
  have hlam2_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      htf.le hg_int).mp ⟨hlam2_ac, hlam2_ae⟩
  let gExt : ℝ → ℝ := fun τ ↦ g (projIcc 0 tf htf.le τ)
  have hgExt_cont : Continuous gExt :=
    hg_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun τ ↦ (projIcc 0 tf htf.le τ).2
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hgExt_cont.intervalIntegrable 0 tf)
    (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 tf))
    hgExt_cont.continuousAt
  have htf_mem : tf ∈ Icc 0 tf := right_mem_Icc.mpr htf.le
  have hgExt_tf : gExt tf = 0 := by
    dsimp only [gExt, g]
    rw [projIcc_of_mem htf.le htf_mem, hexp.2.1, hexp.2.2.1]
    ring
  rw [hgExt_tf] at hftc
  have hadd := ((hasDerivAt_const tf (rep_lam 0 2)).add hftc).hasDerivWithinAt (s := Icc 0 tf)
  rw [zero_add] at hadd
  refine hadd.congr (fun t ht ↦ ?_) ?_
  · rw [hlam2_eq t ht]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    dsimp only [gExt]
    rw [projIcc_of_mem htf.le ⟨hτ.1, hτ.2.trans ht.2⟩]
  · rw [hlam2_eq tf htf_mem]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le htf.le] at hτ
    dsimp only [gExt]
    rw [projIcc_of_mem htf.le hτ]

/-- For any `(P3)`-admissible trajectory `(s, u)` and adjoint `lam` satisfying `IsAdjointP3`,
the switching function `λ_θ` has zero derivative within `[0, tf]` at `tf`. -/
theorem hasDerivWithinAt_switching_terminal_of_admissible {tf v x0 y0 θ0 a : ℝ}
    {s lam : Fin 6 → W12Interval tf} {u : LinfInterval tf}
    (hs : IsAdmissibleP3 tf v x0 y0 θ0 a s u) (hadj : IsAdjointP3 tf v s lam) :
    HasDerivWithinAt (fun r ↦ w12VecRep hadj.1 lam r 2) 0 (Icc 0 tf) tf :=
  hasDerivWithinAt_switching_terminal hadj hs.1.2.2.2.1

end BangBangAndSwitching

/-! ### Singular (interior) arcs for Problem `(P3)` -/

section SingularArcs

/-- Any function continuous on a non-degenerate closed interval `[a, b]` (`a < b`) that vanishes
almost everywhere on `[a, b]` vanishes identically at every point of `[a, b]`. -/
theorem eq_zero_on_Icc_of_ae_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b), f t = 0) :
    ∀ t ∈ Icc a b, f t = 0 := by
  intro t ht
  by_contra hne
  have hcw : ContinuousWithinAt f (Icc a b) t := hf.continuousWithinAt ht
  have hev : ∀ᶠ r in 𝓝[Icc a b] t, f r ≠ 0 := hcw.eventually_ne hne
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let l := max a (t - δ / 2)
  let r := min b (t + δ / 2)
  have hlr : l < r := by
    have ht1 : a < min b (t + δ / 2) := lt_min hab (by linarith [ht.1])
    have ht2 : t - δ / 2 < b := by linarith [ht.2]
    have ht3 : t - δ / 2 < t + δ / 2 := by linarith
    exact max_lt ht1 (lt_min ht2 ht3)
  have hsub : Icc l r ⊆ Icc a b := fun x hx ↦
    ⟨le_trans (le_max_left _ _) hx.1, le_trans hx.2 (min_le_left _ _)⟩
  have h_ae_lr := ae_mono (Measure.restrict_mono hsub le_rfl) hae
  have h_nonzero_lr : ∀ x ∈ Icc l r, f x ≠ 0 := fun x hx ↦ by
    apply hball
    · rw [Real.dist_eq, abs_lt]
      have hx1 : t - δ / 2 ≤ x := le_trans (le_max_right _ _) hx.1
      have hx2 : x ≤ t + δ / 2 := le_trans hx.2 (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    · exact hsub hx
  have h_vol : volume.restrict (Icc l r) {x | f x = 0} = 0 := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    have : {x | f x = 0} ∩ Icc l r = ∅ := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun hfx hx ↦ h_nonzero_lr x hx hfx
    rw [this, measure_empty]
  have h_univ : volume.restrict (Icc l r) univ = 0 := by
    have : (univ : Set ℝ) =ᵐ[volume.restrict (Icc l r)] {x | f x = 0} := by
      filter_upwards [h_ae_lr] with x hx
      simp [hx]
    rw [measure_congr this, h_vol]
  rw [Measure.restrict_apply_univ, Real.volume_Icc] at h_univ
  have hpos : (0 : ENNReal) < ENNReal.ofReal (r - l) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hlr)
  exact hpos.ne' h_univ

/-- Orthogonality condition on singular arcs for Problem `(P3)`: if a non-colliding trajectory
satisfies `IsAdjointP3` with `0 < v` and is singular (`λ_θ = 0` a.e.) on a non-trivial interval
`[t', t''] ⊆ [0, tf]` (`t' < t''`), then `λ_x(t) sin θ(t) - λ_y(t) cos θ(t) = 0` for all
`t ∈ [t', t'']`. -/
theorem singular_control_eq_zero {tf v : ℝ} (hv : 0 < v)
    {s lam : Fin 6 → W12Interval tf} (hadj : IsAdjointP3 tf v s lam)
    (hnc : ∀ t ∈ Icc 0 tf, w12VecRep hadj.1 s t 0 ^ 2 + w12VecRep hadj.1 s t 1 ^ 2 ≠ 0)
    {t' t'' : ℝ} (htt : t' < t'') (hsing : IsSingularOn hadj.1 lam t' t'') :
    ∀ t ∈ Icc t' t'',
      w12VecRep hadj.1 lam t 0 * Real.sin (w12VecRep hadj.1 s t 2) -
        w12VecRep hadj.1 lam t 1 * Real.cos (w12VecRep hadj.1 s t 2) = 0 := by
  have hadj' := hadj
  obtain ⟨htf, -, -⟩ := hadj'
  have hexp := (adjointP3_expanded_iff htf s lam hnc).mp hadj
  set rep_s := w12VecRep htf s
  set rep_lam := w12VecRep htf lam
  have hlam2_c : ContinuousOn (fun t ↦ rep_lam t 2) (Icc t' t'') :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).continuous.comp_continuousOn
      (w12VecRep_continuousOn htf lam)).mono hsing.1
  have hlam2_zero : ∀ t ∈ Icc t' t'', rep_lam t 2 = 0 :=
    eq_zero_on_Icc_of_ae_eq_zero htt hlam2_c hsing.2
  let g : ℝ → ℝ := fun t ↦
    v * (rep_lam t 0 * Real.sin (rep_s t 2) - rep_lam t 1 * Real.cos (rep_s t 2))
  have hs_c : ContinuousOn rep_s (Icc 0 tf) := w12VecRep_continuousOn htf s
  have hlam_c : ContinuousOn rep_lam (Icc 0 tf) := w12VecRep_continuousOn htf lam
  have hs2 : ContinuousOn (fun t ↦ rep_s t 2) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).continuous.comp_continuousOn hs_c
  have hl0 : ContinuousOn (fun t ↦ rep_lam t 0) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).continuous.comp_continuousOn hlam_c
  have hl1 : ContinuousOn (fun t ↦ rep_lam t 1) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).continuous.comp_continuousOn hlam_c
  have hg_cont : ContinuousOn g (Icc t' t'') :=
    (continuousOn_const.mul
      ((hl0.mul (Real.continuous_sin.comp_continuousOn hs2)).sub
        (hl1.mul (Real.continuous_cos.comp_continuousOn hs2)))).mono hsing.1
  have hg_ae : ∀ᵐ t ∂volume.restrict (Icc t' t''), g t = 0 := by
    have hd_sub := ae_mono (Measure.restrict_mono hsing.1 le_rfl) hexp.2.2.2.2
    have hIoo := ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hd_sub
    refine ae_mono (le_of_eq restrict_Ioo_eq_restrict_Icc.symm) ?_
    filter_upwards [hIoo, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have hzero_nhds : (fun r ↦ rep_lam r 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with r hr
      exact hlam2_zero r (Ioo_subset_Icc_self hr)
    have h0 := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero_nhds
    exact ht.2.2.unique h0
  have hg_zero := eq_zero_on_Icc_of_ae_eq_zero htt hg_cont hg_ae
  intro t ht
  have hgt := hg_zero t ht
  dsimp only [g] at hgt
  exact (mul_eq_zero.mp hgt).resolve_left hv.ne'

/-- Tangent characterization on singular arcs for Problem `(P3)`: on a non-trivial singular
interval `[t', t''] ⊆ [0, tf]` (`t' < t''`) with `0 < v`, at every `t ∈ [t', t'']` with
`λ_x(t) ≠ 0`, `tan θ(t) = λ_y(t) / λ_x(t)`. -/
theorem singular_control_tan_eq {tf v : ℝ} (hv : 0 < v)
    {s lam : Fin 6 → W12Interval tf} (hadj : IsAdjointP3 tf v s lam)
    (hnc : ∀ t ∈ Icc 0 tf, w12VecRep hadj.1 s t 0 ^ 2 + w12VecRep hadj.1 s t 1 ^ 2 ≠ 0)
    {t' t'' : ℝ} (htt : t' < t'') (hsing : IsSingularOn hadj.1 lam t' t'')
    {t : ℝ} (ht : t ∈ Icc t' t'') (hlx : w12VecRep hadj.1 lam t 0 ≠ 0) :
    Real.tan (w12VecRep hadj.1 s t 2) =
      w12VecRep hadj.1 lam t 1 / w12VecRep hadj.1 lam t 0 := by
  have heq := singular_control_eq_zero hv hadj hnc htt hsing t ht
  have hcos : Real.cos (w12VecRep hadj.1 s t 2) ≠ 0 := by
    intro hc
    rw [hc, mul_zero, sub_zero, mul_eq_zero] at heq
    rcases heq with h0 | hs
    · exact hlx h0
    · nlinarith [Real.sin_sq_add_cos_sq (w12VecRep hadj.1 s t 2)]
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos hlx]
  linarith

private lemma eq_arctan_add_mul_pi_of_tan_eq {θ q : ℝ} (hcos : Real.cos θ ≠ 0)
    (htan : Real.tan θ = q) :
    ∃ k : ℤ, θ = Real.arctan q + k * Real.pi := by
  have hsin : Real.sin (θ - Real.arctan q) = 0 := by
    rw [Real.sin_sub, Real.sin_arctan, Real.cos_arctan]
    have htan' : Real.sin θ = q * Real.cos θ := by
      rw [Real.tan_eq_sin_div_cos] at htan
      exact (div_eq_iff hcos).mp htan
    have hpos : 0 < √(1 + q ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [htan']
    field_simp [hpos.ne']
    ring
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  exact ⟨k, by linarith⟩

/-- Arctangent modulo `π` characterization on singular arcs for Problem `(P3)`: on a non-trivial
singular interval `[t', t''] ⊆ [0, tf]` (`t' < t''`) with `0 < v`, at every `t ∈ [t', t'']` with
`λ_x(t) ≠ 0`, `θ(t) = arctan(λ_y(t) / λ_x(t)) + k * π` for some `k : ℤ`. -/
theorem singular_control_arctan_mod_pi {tf v : ℝ} (hv : 0 < v)
    {s lam : Fin 6 → W12Interval tf} (hadj : IsAdjointP3 tf v s lam)
    (hnc : ∀ t ∈ Icc 0 tf, w12VecRep hadj.1 s t 0 ^ 2 + w12VecRep hadj.1 s t 1 ^ 2 ≠ 0)
    {t' t'' : ℝ} (htt : t' < t'') (hsing : IsSingularOn hadj.1 lam t' t'')
    {t : ℝ} (ht : t ∈ Icc t' t'') (hlx : w12VecRep hadj.1 lam t 0 ≠ 0) :
    ∃ k : ℤ, w12VecRep hadj.1 s t 2 =
      Real.arctan (w12VecRep hadj.1 lam t 1 / w12VecRep hadj.1 lam t 0) + k * Real.pi := by
  have heq := singular_control_eq_zero hv hadj hnc htt hsing t ht
  have hcos : Real.cos (w12VecRep hadj.1 s t 2) ≠ 0 := by
    intro hc
    rw [hc, mul_zero, sub_zero, mul_eq_zero] at heq
    rcases heq with h0 | hs
    · exact hlx h0
    · nlinarith [Real.sin_sq_add_cos_sq (w12VecRep hadj.1 s t 2)]
  exact eq_arctan_add_mul_pi_of_tan_eq hcos
    (singular_control_tan_eq hv hadj hnc htt hsing ht hlx)

/-- Singular-arc heading law along optimal trajectories of Problem `(P3)`: every `(P3)`-optimal
pair `(s, u)` admits a nonvanishing adjoint `lam` satisfying `IsAdjointP3` such that on every
non-trivial singular interval `[t', t''] ⊆ [0, tf]` (`t' < t''`),
`λ_x(t) sin θ(t) - λ_y(t) cos θ(t) = 0`, and whenever `λ_x(t) ≠ 0`,
`tan θ(t) = λ_y(t) / λ_x(t)` and `θ(t) = arctan(λ_y(t) / λ_x(t)) + k * π` for some `k : ℤ`. -/
theorem singular_control_of_optimalP3 {tf v x0 y0 θ0 a : ℝ}
    {s : Fin 6 → W12Interval tf} {u : LinfInterval tf}
    (hopt : IsOptimalP3 tf v x0 y0 θ0 a s u) :
    ∃ lam : Fin 6 → W12Interval tf,
      IsAdjointP3 tf v s lam ∧
      (∀ t ∈ Icc 0 tf, w12VecRep hopt.1.1.1 lam t ≠ 0) ∧
      ∀ {t' t'' : ℝ}, t' < t'' → IsSingularOn hopt.1.1.1 lam t' t'' →
        ∀ t ∈ Icc t' t'',
          w12VecRep hopt.1.1.1 lam t 0 * Real.sin (w12VecRep hopt.1.1.1 s t 2) -
            w12VecRep hopt.1.1.1 lam t 1 * Real.cos (w12VecRep hopt.1.1.1 s t 2) = 0 ∧
          (w12VecRep hopt.1.1.1 lam t 0 ≠ 0 →
            Real.tan (w12VecRep hopt.1.1.1 s t 2) =
              w12VecRep hopt.1.1.1 lam t 1 / w12VecRep hopt.1.1.1 lam t 0 ∧
            ∃ k : ℤ, w12VecRep hopt.1.1.1 s t 2 =
              Real.arctan (w12VecRep hopt.1.1.1 lam t 1 / w12VecRep hopt.1.1.1 lam t 0) +
                k * Real.pi) := by
  obtain ⟨lam, hadj, hnz, -, -⟩ := maximumPrinciple_P3 hopt
  have hv := hopt.1.1.2.1
  have hnc := hopt.1.1.2.2.2.1
  refine ⟨lam, hadj, hnz, fun htt hsing t ht ↦ ?_⟩
  exact ⟨singular_control_eq_zero hv hadj hnc htt hsing t ht,
    fun hlx ↦ ⟨singular_control_tan_eq hv hadj hnc htt hsing ht hlx,
      singular_control_arctan_mod_pi hv hadj hnc htt hsing ht hlx⟩⟩

end SingularArcs

/-! ### Problem `(P1)` optimality and arc synthesis for Problem `(P3)` -/

section ProblemP1AndCorollary1

private lemma trig_hamiltonian_minimizer {v lx ly θ : ℝ} (hv : 0 < v)
    (hmin : ∀ α : ℝ, lx * (v * Real.cos θ) + ly * (v * Real.sin θ) ≤
      lx * (v * Real.cos α) + ly * (v * Real.sin α)) :
    lx * Real.cos θ + ly * Real.sin θ = -√(lx ^ 2 + ly ^ 2) ∧
      lx * Real.sin θ - ly * Real.cos θ = 0 := by
  have h1 : ∀ α : ℝ, lx * Real.cos θ + ly * Real.sin θ ≤ lx * Real.cos α + ly * Real.sin α := by
    intro α
    have h := hmin α
    have hmul : v * (lx * Real.cos θ + ly * Real.sin θ) ≤
        v * (lx * Real.cos α + ly * Real.sin α) := by
      linarith
    exact le_of_mul_le_mul_left hmul hv
  have hcs : -(√(lx ^ 2 + ly ^ 2)) ≤ lx * Real.cos θ + ly * Real.sin θ := by
    have hsq : (lx * Real.cos θ + ly * Real.sin θ) ^ 2 ≤ lx ^ 2 + ly ^ 2 := by
      have hid : (lx * Real.cos θ + ly * Real.sin θ) ^ 2 +
          (lx * Real.sin θ - ly * Real.cos θ) ^ 2 = lx ^ 2 + ly ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      nlinarith [sq_nonneg (lx * Real.sin θ - ly * Real.cos θ)]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at hsqrt
    linarith [neg_abs_le (lx * Real.cos θ + ly * Real.sin θ)]
  by_cases h0 : lx ^ 2 + ly ^ 2 = 0
  · have hlx : lx = 0 := by nlinarith [sq_nonneg lx, sq_nonneg ly]
    have hly : ly = 0 := by nlinarith [sq_nonneg lx, sq_nonneg ly]
    simp [hlx, hly]
  · have hpos : 0 < √(lx ^ 2 + ly ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    set r := √(lx ^ 2 + ly ^ 2)
    have hr2 : r ^ 2 = lx ^ 2 + ly ^ 2 := Real.sq_sqrt (by positivity)
    let z : ℂ := ((-lx / r : ℝ) : ℂ) + ((-ly / r : ℝ) : ℂ) * Complex.I
    have hz_re : z.re = -lx / r := by simp [z]
    have hz_im : z.im = -ly / r := by simp [z]
    have hz_norm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]
        field_simp [hpos.ne']
        linarith
      nlinarith [norm_nonneg z]
    have hz_ne : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz_norm
      norm_num at hz_norm
    let α : ℝ := Complex.arg z
    have hα_cos : Real.cos α = -lx / r := by
      have h := Complex.cos_arg hz_ne
      rw [hz_norm, div_one, hz_re] at h
      exact h
    have hα_sin : Real.sin α = -ly / r := by
      have h := Complex.sin_arg z
      rw [hz_norm, div_one, hz_im] at h
      exact h
    have hval := h1 α
    rw [hα_cos, hα_sin] at hval
    have hrhs : lx * (-lx / r) + ly * (-ly / r) = -r := by
      field_simp [hpos.ne']
      linarith
    rw [hrhs] at hval
    have hmin_eq : lx * Real.cos θ + ly * Real.sin θ = -r := le_antisymm hval hcs
    have hid : (lx * Real.cos θ + ly * Real.sin θ) ^ 2 +
        (lx * Real.sin θ - ly * Real.cos θ) ^ 2 = r ^ 2 := by
      rw [hr2]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hmin_eq, neg_sq] at hid
    have hsq0 : (lx * Real.sin θ - ly * Real.cos θ) ^ 2 = 0 := by linarith
    exact ⟨hmin_eq, sq_eq_zero_iff.mp hsq0⟩

private lemma eq_arctan2_neg_add_mul_two_pi {lx ly θ : ℝ} (hne : (lx, ly) ≠ (0, 0))
    (hmin : lx * Real.cos θ + ly * Real.sin θ = -√(lx ^ 2 + ly ^ 2))
    (hstat : lx * Real.sin θ - ly * Real.cos θ = 0) :
    ∃ k : ℤ, θ = Real.arctan2 (-ly) (-lx) + k * (2 * Real.pi) := by
  have hsq_pos : 0 < lx ^ 2 + ly ^ 2 := by
    refine lt_of_le_of_ne (by positivity) (Ne.symm fun h ↦ hne ?_)
    exact Prod.ext (by nlinarith [sq_nonneg lx, sq_nonneg ly])
      (by nlinarith [sq_nonneg lx, sq_nonneg ly])
  have hr_pos : 0 < √(lx ^ 2 + ly ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hr2 : √(lx ^ 2 + ly ^ 2) ^ 2 = lx ^ 2 + ly ^ 2 := Real.sq_sqrt hsq_pos.le
  have hneg_ne : (-lx, -ly) ≠ (0, 0) := fun h ↦
    hne (Prod.ext (neg_eq_zero.mp (congrArg Prod.fst h))
      (neg_eq_zero.mp (congrArg Prod.snd h)))
  have hcos_θ : Real.cos θ = -lx / √(lx ^ 2 + ly ^ 2) := by
    have hmul : (lx ^ 2 + ly ^ 2) * Real.cos θ = -lx * √(lx ^ 2 + ly ^ 2) := by
      calc (lx ^ 2 + ly ^ 2) * Real.cos θ
        _ = lx * (lx * Real.cos θ + ly * Real.sin θ) -
              ly * (lx * Real.sin θ - ly * Real.cos θ) := by ring
        _ = lx * (-√(lx ^ 2 + ly ^ 2)) - ly * 0 := by rw [hmin, hstat]
        _ = -lx * √(lx ^ 2 + ly ^ 2) := by ring
    refine (eq_div_iff hr_pos.ne').mpr ?_
    apply mul_right_cancel₀ hr_pos.ne'
    calc Real.cos θ * √(lx ^ 2 + ly ^ 2) * √(lx ^ 2 + ly ^ 2)
      _ = (√(lx ^ 2 + ly ^ 2) ^ 2) * Real.cos θ := by ring
      _ = (lx ^ 2 + ly ^ 2) * Real.cos θ := by rw [hr2]
      _ = -lx * √(lx ^ 2 + ly ^ 2) := hmul
  have hsin_θ : Real.sin θ = -ly / √(lx ^ 2 + ly ^ 2) := by
    have hmul : (lx ^ 2 + ly ^ 2) * Real.sin θ = -ly * √(lx ^ 2 + ly ^ 2) := by
      calc (lx ^ 2 + ly ^ 2) * Real.sin θ
        _ = ly * (lx * Real.cos θ + ly * Real.sin θ) +
              lx * (lx * Real.sin θ - ly * Real.cos θ) := by ring
        _ = ly * (-√(lx ^ 2 + ly ^ 2)) + lx * 0 := by rw [hmin, hstat]
        _ = -ly * √(lx ^ 2 + ly ^ 2) := by ring
    refine (eq_div_iff hr_pos.ne').mpr ?_
    apply mul_right_cancel₀ hr_pos.ne'
    calc Real.sin θ * √(lx ^ 2 + ly ^ 2) * √(lx ^ 2 + ly ^ 2)
      _ = (√(lx ^ 2 + ly ^ 2) ^ 2) * Real.sin θ := by ring
      _ = (lx ^ 2 + ly ^ 2) * Real.sin θ := by rw [hr2]
      _ = -ly * √(lx ^ 2 + ly ^ 2) := hmul
  have hcos_a : Real.cos (Real.arctan2 (-ly) (-lx)) = -lx / √(lx ^ 2 + ly ^ 2) := by
    simpa [neg_sq] using cos_arctan2 hneg_ne
  have hsin_a : Real.sin (Real.arctan2 (-ly) (-lx)) = -ly / √(lx ^ 2 + ly ^ 2) := by
    simpa [neg_sq] using sin_arctan2 hneg_ne
  have hsin_sub : Real.sin ((θ - Real.arctan2 (-ly) (-lx)) / 2) = 0 := by
    have hcos_sub : Real.cos (θ - Real.arctan2 (-ly) (-lx)) = 1 := by
      rw [Real.cos_sub, hcos_θ, hsin_θ, hcos_a, hsin_a]
      field_simp [hr_pos.ne']
      linarith [hr2]
    have hdouble : Real.cos (θ - Real.arctan2 (-ly) (-lx)) =
        1 - 2 * Real.sin ((θ - Real.arctan2 (-ly) (-lx)) / 2) ^ 2 := by
      have hd := Real.cos_two_mul ((θ - Real.arctan2 (-ly) (-lx)) / 2)
      rw [show 2 * ((θ - Real.arctan2 (-ly) (-lx)) / 2) =
          θ - Real.arctan2 (-ly) (-lx) by ring] at hd
      nlinarith [hd, Real.sin_sq_add_cos_sq ((θ - Real.arctan2 (-ly) (-lx)) / 2)]
    have hsq0 : Real.sin ((θ - Real.arctan2 (-ly) (-lx)) / 2) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq0
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_sub
  exact ⟨k, by linarith⟩

/-- Optimal control characterization for Problem `(P1)`: any `(P1)`-optimal pair `(st, θ)` admits
a nonvanishing adjoint vector `lamt` satisfying `IsAdjointP1` such that for a.e. `t ∈ [0, tf]`:
* `λ_x(t) cos θ(t) + λ_y(t) sin θ(t) = -√(λ_x(t)² + λ_y(t)²)` (Hamiltonian minimization),
* `λ_x(t) sin θ(t) - λ_y(t) cos θ(t) = 0` (stationarity `H̃_θ = 0`),
* whenever `λ_x(t) ≠ 0`, `tan θ(t) = λ_y(t) / λ_x(t)` and
  `θ(t) = arctan(λ_y(t) / λ_x(t)) + k * π` for some `k : ℤ`, and
* whenever `(λ_x(t), λ_y(t)) ≠ (0, 0)`,
  `θ(t) = Real.arctan2 (-λ_y(t)) (-λ_x(t)) + k * (2 * π)` for some `k : ℤ`. -/
theorem optimalControlP1_minimizer_eq {tf v x0 y0 : ℝ}
    {st : Fin 5 → W12Interval tf} {θ : L2Interval tf}
    (hopt : IsOptimalP1 tf v x0 y0 st θ) :
    ∃ lamt : Fin 5 → W12Interval tf,
      IsAdjointP1 tf v st lamt ∧
      (∀ t ∈ Icc 0 tf, w12VecRep hopt.1.1 lamt t ≠ 0) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tf),
        let lx := w12VecRep hopt.1.1 lamt t 0
        let ly := w12VecRep hopt.1.1 lamt t 1
        lx * Real.cos (θ t) + ly * Real.sin (θ t) = -√(lx ^ 2 + ly ^ 2) ∧
        lx * Real.sin (θ t) - ly * Real.cos (θ t) = 0 ∧
        (lx ≠ 0 → Real.tan (θ t) = ly / lx ∧
          ∃ k : ℤ, θ t = Real.arctan (ly / lx) + k * Real.pi) ∧
        ((lx, ly) ≠ (0, 0) →
          ∃ k : ℤ, θ t = Real.arctan2 (-ly) (-lx) + k * (2 * Real.pi)) := by
  obtain ⟨lamt, hadj, hnz, hmin⟩ := maximumPrinciple_P1 hopt
  have hv := hopt.1.2.1
  refine ⟨lamt, hadj, hnz, ?_⟩
  filter_upwards [hmin] with t ht
  have htrig : ∀ α : ℝ,
      w12VecRep hopt.1.1 lamt t 0 * (v * Real.cos (θ t)) +
        w12VecRep hopt.1.1 lamt t 1 * (v * Real.sin (θ t)) ≤
      w12VecRep hopt.1.1 lamt t 0 * (v * Real.cos α) +
        w12VecRep hopt.1.1 lamt t 1 * (v * Real.sin α) := by
    intro α
    have hα := ht α
    simp only [hamiltonianP1_def] at hα
    linarith
  obtain ⟨hmin_val, hstat⟩ := trig_hamiltonian_minimizer hv htrig
  refine ⟨hmin_val, hstat, fun hlx ↦ ?_,
    fun hne ↦ eq_arctan2_neg_add_mul_two_pi hne hmin_val hstat⟩
  have hcos : Real.cos (θ t) ≠ 0 := by
    intro hc
    rw [hc, mul_zero, sub_zero, mul_eq_zero] at hstat
    rcases hstat with h0 | hs
    · exact hlx h0
    · nlinarith [Real.sin_sq_add_cos_sq (θ t)]
  have htan : Real.tan (θ t) =
      w12VecRep hopt.1.1 lamt t 1 / w12VecRep hopt.1.1 lamt t 0 := by
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos hlx]
    linarith
  exact ⟨htan, eq_arctan_add_mul_pi_of_tan_eq hcos htan⟩

/-- Principal-branch optimal control formula for Problem `(P1)`: any `(P1)`-optimal pair `(st, θ)`
admits a nonvanishing adjoint vector `lamt` satisfying `IsAdjointP1` such that for a.e.
`t ∈ [0, tf]`, whenever `λ_x(t) < 0` and `θ(t) ∈ (-π / 2, π / 2)`,
`θ(t) = Real.arctan (λ_y(t) / λ_x(t))`. -/
theorem optimalControlP1_principal_arctan_eq {tf v x0 y0 : ℝ}
    {st : Fin 5 → W12Interval tf} {θ : L2Interval tf}
    (hopt : IsOptimalP1 tf v x0 y0 st θ) :
    ∃ lamt : Fin 5 → W12Interval tf,
      IsAdjointP1 tf v st lamt ∧
      (∀ t ∈ Icc 0 tf, w12VecRep hopt.1.1 lamt t ≠ 0) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tf),
        w12VecRep hopt.1.1 lamt t 0 < 0 →
        θ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
        θ t = Real.arctan (w12VecRep hopt.1.1 lamt t 1 / w12VecRep hopt.1.1 lamt t 0) := by
  obtain ⟨lamt, hadj, hnz, hae⟩ := optimalControlP1_minimizer_eq hopt
  refine ⟨lamt, hadj, hnz, hae.mono fun t ht hlx hθ ↦ ?_⟩
  set lx := w12VecRep hopt.1.1 lamt t 0
  set ly := w12VecRep hopt.1.1 lamt t 1
  obtain ⟨k, hk⟩ := ht.2.2.2 (fun h ↦ hlx.ne (congrArg Prod.fst h))
  rw [Real.arctan2_of_pos (neg_pos.mpr hlx), neg_div_neg_eq] at hk
  have ha1 := Real.neg_pi_div_two_lt_arctan (ly / lx)
  have ha2 := Real.arctan_lt_pi_div_two (ly / lx)
  have hk_gt : (-1 : ℤ) < k :=
    Int.cast_lt.mp (by simpa using (by nlinarith [Real.pi_pos, hθ.1, ha2] : (-1 : ℝ) < k))
  have hk_lt : k < (1 : ℤ) :=
    Int.cast_lt.mp (by simpa using (by nlinarith [Real.pi_pos, hθ.2, ha1] : (k : ℝ) < 1))
  have hk0 : k = 0 := by omega
  simp [hk, hk0]

/-- Stationarity condition for Problem `(P1)`: for any `(P1)`-optimal pair `(st, θ)`, there
exists an adjoint `lamt` satisfying `IsAdjointP1` such that
`λ_x(t) sin θ(t) - λ_y(t) cos θ(t) = 0` almost everywhere on `[0, tf]`. -/
theorem optimalControlP1_stationarity {tf v x0 y0 : ℝ}
    {st : Fin 5 → W12Interval tf} {θ : L2Interval tf}
    (hopt : IsOptimalP1 tf v x0 y0 st θ) :
    ∃ lamt : Fin 5 → W12Interval tf,
      IsAdjointP1 tf v st lamt ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tf),
        w12VecRep hopt.1.1 lamt t 0 * Real.sin (θ t) -
          w12VecRep hopt.1.1 lamt t 1 * Real.cos (θ t) = 0 := by
  obtain ⟨lamt, hadj, -, hae⟩ := optimalControlP1_minimizer_eq hopt
  exact ⟨lamt, hadj, hae.mono fun _ ht ↦ ht.2.1⟩

/-- Under `IsAdjointP1` along a non-colliding trajectory, `λ_x(tf) = λ_y(tf) = 0`, so at the
terminal time `tf` the `(P1)` Hamiltonian `H̃(s̃(tf), α, λ̃(tf))` is independent of the control
angle `α` (making `θ(tf)` indeterminate). -/
theorem optimalControlP1_terminal_indeterminate {tf v : ℝ}
    {st lamt : Fin 5 → W12Interval tf} (hadj : IsAdjointP1 tf v st lamt)
    (hnc : ∀ t ∈ Icc 0 tf, w12VecRep hadj.1 st t 0 ^ 2 + w12VecRep hadj.1 st t 1 ^ 2 ≠ 0) :
    w12VecRep hadj.1 lamt tf 0 = 0 ∧
      w12VecRep hadj.1 lamt tf 1 = 0 ∧
      ∀ α₁ α₂ : ℝ,
        hamiltonianP1 v (w12VecRep hadj.1 st tf) α₁ (w12VecRep hadj.1 lamt tf) =
          hamiltonianP1 v (w12VecRep hadj.1 st tf) α₂ (w12VecRep hadj.1 lamt tf) := by
  have hadj' := hadj
  obtain ⟨htf, -, -⟩ := hadj'
  have hexp := (adjointP1_expanded_iff htf st lamt hnc).mp hadj
  refine ⟨hexp.2.1, hexp.2.2.1, fun α₁ α₂ ↦ ?_⟩
  simp only [hamiltonianP1_def, hexp.2.1, hexp.2.2.1, zero_mul, zero_add]

/-- For any `(P1)`-admissible trajectory `(st, θ)` and adjoint `lamt` satisfying `IsAdjointP1`,
`λ_x(tf) = λ_y(tf) = 0` and `H̃(s̃(tf), α, λ̃(tf))` is independent of `α`. -/
theorem optimalControlP1_terminal_indeterminate_of_admissible {tf v x0 y0 : ℝ}
    {st lamt : Fin 5 → W12Interval tf} {θ : L2Interval tf}
    (hst : IsAdmissibleP1 tf v x0 y0 st θ) (hadj : IsAdjointP1 tf v st lamt) :
    w12VecRep hadj.1 lamt tf 0 = 0 ∧
      w12VecRep hadj.1 lamt tf 1 = 0 ∧
      ∀ α₁ α₂ : ℝ,
        hamiltonianP1 v (w12VecRep hadj.1 st tf) α₁ (w12VecRep hadj.1 lamt tf) =
          hamiltonianP1 v (w12VecRep hadj.1 st tf) α₂ (w12VecRep hadj.1 lamt tf) :=
  optimalControlP1_terminal_indeterminate hadj hst.2.2.2.1

/-- Synthesis of optimal controls for Problem `(P3)` into bang arcs and singular (interior) arcs:
every `(P3)`-optimal pair `(s, u)` admits a nonvanishing adjoint `lam` satisfying `IsAdjointP3`
whose position costates `(λ_x, λ_y)` solve the terminal-zero ODE system governed by `adjointDx`
and `adjointDy` (matching Problem `(P1)`), such that a.e. time `t` with `λ_θ(t) ≠ 0` satisfies
`θ'(t) = a` or `θ'(t) = -a`, and every non-trivial singular interval `[t', t''] ⊆ [0, tf]`
(`t' < t''`) satisfies `λ_x(t) sin θ(t) - λ_y(t) cos θ(t) = 0` (and `tan θ(t) = λ_y(t) / λ_x(t)`
whenever `λ_x(t) ≠ 0`). -/
theorem bang_and_interior_arcs_P3 {tf v x0 y0 θ0 a : ℝ}
    {s : Fin 6 → W12Interval tf} {u : LinfInterval tf}
    (hopt : IsOptimalP3 tf v x0 y0 θ0 a s u) :
    ∃ lam : Fin 6 → W12Interval tf,
      IsAdjointP3 tf v s lam ∧
      (∀ t ∈ Icc 0 tf, w12VecRep hopt.1.1.1 lam t ≠ 0) ∧
      (w12VecRep hopt.1.1.1 lam tf 0 = 0 ∧ w12VecRep hopt.1.1.1 lam tf 1 = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 tf),
          HasDerivAt (fun r ↦ w12VecRep hopt.1.1.1 lam r 0)
            (adjointDx (w12VecRep hopt.1.1.1 s t 0) (w12VecRep hopt.1.1.1 s t 1)
              (w12VecRep hopt.1.1.1 s tf 3) (w12VecRep hopt.1.1.1 s tf 4)
              (w12VecRep hopt.1.1.1 s tf 5)) t ∧
          HasDerivAt (fun r ↦ w12VecRep hopt.1.1.1 lam r 1)
            (adjointDy (w12VecRep hopt.1.1.1 s t 0) (w12VecRep hopt.1.1.1 s t 1)
              (w12VecRep hopt.1.1.1 s tf 3) (w12VecRep hopt.1.1.1 s tf 4)
              (w12VecRep hopt.1.1.1 s tf 5)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf),
        w12VecRep hopt.1.1.1 lam t 2 ≠ 0 →
          HasDerivAt (fun r ↦ w12VecRep hopt.1.1.1 s r 2) (u t / v) t ∧
          (u t / v = a ∨ u t / v = -a)) ∧
      (∀ t' t'', t' < t'' → IsSingularOn hopt.1.1.1 lam t' t'' →
        ∀ t ∈ Icc t' t'',
          w12VecRep hopt.1.1.1 lam t 0 * Real.sin (w12VecRep hopt.1.1.1 s t 2) -
            w12VecRep hopt.1.1.1 lam t 1 * Real.cos (w12VecRep hopt.1.1.1 s t 2) = 0 ∧
          (w12VecRep hopt.1.1.1 lam t 0 ≠ 0 →
            Real.tan (w12VecRep hopt.1.1.1 s t 2) =
              w12VecRep hopt.1.1.1 lam t 1 / w12VecRep hopt.1.1.1 lam t 0)) := by
  obtain ⟨lam, hadj, hnz, -, hsw⟩ := maximumPrinciple_P3 hopt
  have h1 := hopt.1
  obtain ⟨⟨htf, hv, -, hnc, hode⟩, ha, hu_bnd⟩ := h1
  have hva : -v * a ≤ v * a := by
    have : 0 ≤ v * a := mul_nonneg hv.le ha
    linarith
  have hexp := (adjointP3_expanded_iff htf s lam hnc).mp hadj
  refine ⟨lam, hadj, hnz,
    ⟨hexp.2.1, hexp.2.2.1, hexp.2.2.2.2.mono fun _ ht ↦ ⟨ht.1, ht.2.1⟩⟩, ?_, ?_⟩
  · filter_upwards [hode, hsw, hu_bnd] with t hdt ht hbd hne
    have hd2 : HasDerivAt (fun r ↦ w12VecRep htf s r 2) (u t / v) t := by
      have h2 := (hasDerivAt_euclideanSpace_iff.mp hdt) 2
      rwa [dynP3_2] at h2
    have hmem : u t ∈ Icc (-v * a) (v * a) := by
      rw [abs_le] at hbd
      exact ⟨by linarith [hbd.1], hbd.2⟩
    refine ⟨hd2, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      rw [optimalControlP3_bang_pos hva hmem hlt ht, mul_div_cancel_left₀ _ hv.ne']
    · right
      rw [optimalControlP3_bang_neg hva hmem hgt ht, show -v * a = -(v * a) by ring, neg_div,
        mul_div_cancel_left₀ _ hv.ne']
  · intro t' t'' htt hsing t ht
    exact ⟨singular_control_eq_zero hv hadj hnc htt hsing t ht,
      fun hlx ↦ singular_control_tan_eq hv hadj hnc htt hsing ht hlx⟩

end ProblemP1AndCorollary1

end Papers.arxiv_2103_02059
