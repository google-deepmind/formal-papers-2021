module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Garbaczewski, Vladimir A.
   Stephanovich, "Superharmonic double-well systems with zero-energy ground states: Relevance
   for diffusive relaxation scenarios", arXiv:2104.11905 (v3), https://arxiv.org/abs/2104.11905,
   DOI: https://doi.org/10.5506/APhysPolB.53.3-A2. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11905.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rectangular Double-Well Spectral Analysis (`arXiv:2104.11905v3`, Section III)

This module formalizes Section III of Piotr Garbaczewski and Vladimir A. Stephanovich,
*Superharmonic double-well systems with zero-energy ground states: Relevance for diffusive
relaxation scenarios* (`arXiv:2104.11905v3`), Eqs. (16)–(27), under standard Lean axioms:

1. **Symmetry, Dirichlet boundary conditions, piecewise ODEs, and source discrepancies (Eqs.
(16)–(21))**:
   even symmetry, Dirichlet boundary conditions at `0` and `π`, and piecewise Schrödinger
   eigenvalue equations for `rectWellEvenTrial` (`E ≤ V₀`) and `rectWellAboveBarrierTrial`
   (`E ≥ V₀`), together with formal disproofs of two typographical sign errors in the paper:
   - Erratum 5 (Eq. (17), line 331): `α sin(k (x - π))` is odd rather than even about `π / 2`,
     forcing `β = 0` under continuity matching with `β cosh(𝒦 (x - π / 2))`; the even branch is
     `α sin(k (π - x))`.
   - Erratum 6 (Eq. (20), line 347 & line 349): `(-1/2) Δ + V₀` applied to `β cosh(𝒦 (x - π / 2))`
     gives `(-𝒦² / 2 + V₀)` rather than `(+𝒦² / 2 + V₀)`, corresponding to `E ≤ V₀` rather than
     `E ≥ V₀`.
2. **`C¹`-matching and transcendental secular equations (Eqs. (22)–(23) & line 364, line 393)**:
   exact equivalence between differentiability at `(π - a) / 2`, global `ContDiff ℝ 1`, and the
   value/derivative matching system; derivation of the even-state secular equations for both
   tunneling (`E ≤ V₀`) and above-barrier (`E > V₀`) regimes; and non-vanishing of the derivative
   at the barrier endpoints for nontrivial tunneling states (`𝒦 > 0`).
3. **Zero-energy transition curve (Eqs. (24)–(26), Fig. 8)**: equivalence of `a = a(V₀)` and
   `V₀ = V₀(a)`, range bounds, strict monotonicity, and asymptotic limits as `V₀ → ∞` and
   `a → π⁻`.
4. **Exact zero-energy ground state and strict minimality (Eqs. (24), (27), lines 392–399)**:
   evenness, Dirichlet boundary conditions, strict positivity (nodelessness) on `(0, π)`,
   constant plateau on `[(π - a) / 2, (π + a) / 2]`, global `C¹` regularity, piecewise solution
   of `(-1/2 Δ + (V - V₀)) ψ = 0`, characterization of `V₀ = V₀(a)` via existence of a nodeless
   `C¹` zero-energy (`𝒦 = 0`) even state, and strict non-negativity of the renormalized Rayleigh
   energy functional via the Picone identity (with equality at `rectWellGroundState`).
-/

public section

namespace Papers.arxiv_2104_11905

open Filter MeasureTheory Real Set Topology

/-! ### Private piecewise-calculus and algebraic helpers -/

private lemma hasDerivAt_piecewise_left {c₁ c₂ : ℝ} {fL fM fR : ℝ → ℝ}
    {x dL : ℝ} (hfL : HasDerivAt fL dL x) (hx : x < c₁) :
    HasDerivAt (fun y ↦ if y < c₁ then fL y else if y ≤ c₂ then fM y else fR y) dL x := by
  refine hfL.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  simp [mem_Iio.mp hy]

private lemma hasDerivAt_piecewise_mid {c₁ c₂ : ℝ} {fL fM fR : ℝ → ℝ}
    {x dM : ℝ} (hfM : HasDerivAt fM dM x) (hx1 : c₁ < x) (hx2 : x < c₂) :
    HasDerivAt (fun y ↦ if y < c₁ then fL y else if y ≤ c₂ then fM y else fR y) dM x := by
  refine hfM.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
  simp [not_lt.mpr hy.1.le, hy.2.le]

private lemma hasDerivAt_piecewise_right {c₁ c₂ : ℝ} {fL fM fR : ℝ → ℝ}
    {x dR : ℝ} (hfR : HasDerivAt fR dR x) (hc : c₁ ≤ c₂) (hx : c₂ < x) :
    HasDerivAt (fun y ↦ if y < c₁ then fL y else if y ≤ c₂ then fM y else fR y) dR x := by
  refine hfR.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  have hy' : c₂ < y := mem_Ioi.mp hy
  simp [not_lt.mpr (hc.trans hy'.le), not_le.mpr hy']

private lemma hasDerivAt_piecewise_left_join {c₁ c₂ : ℝ} (hc : c₁ < c₂) {fL fM fR : ℝ → ℝ}
    {dL dM : ℝ} (hfL : HasDerivAt fL dL c₁) (hfM : HasDerivAt fM dM c₁)
    (hval : fL c₁ = fM c₁) (hder : dL = dM) :
    HasDerivAt (fun y ↦ if y < c₁ then fL y else if y ≤ c₂ then fM y else fR y) dL c₁ := by
  let F : ℝ → ℝ := fun y ↦ if y < c₁ then fL y else if y ≤ c₂ then fM y else fR y
  have hFc : F c₁ = fM c₁ := by simp [F, hc.le]
  have hleft : HasDerivWithinAt F dL (Iic c₁) c₁ := by
    refine hfL.hasDerivWithinAt.congr (fun y hy ↦ ?_) (by rw [hFc, hval])
    rcases lt_or_eq_of_le (mem_Iic.mp hy) with hlt | rfl
    · simp [F, hlt]
    · simp [F, hc.le, hval]
  have hright : HasDerivWithinAt F dL (Ici c₁) c₁ := by
    rw [hder]
    refine hfM.hasDerivWithinAt.congr_of_eventuallyEq ?_ hFc
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hc), self_mem_nhdsWithin] with y hy2 hy1
    simp [F, not_lt.mpr (mem_Ici.mp hy1), (mem_Iio.mp hy2).le]
  simpa [Iic_union_Ici] using hleft.union hright

private lemma hasDerivAt_piecewise_right_join {c₁ c₂ : ℝ} (hc : c₁ < c₂) {fL fM fR : ℝ → ℝ}
    {dM dR : ℝ} (hfM : HasDerivAt fM dM c₂) (hfR : HasDerivAt fR dR c₂)
    (hval : fM c₂ = fR c₂) (hder : dM = dR) :
    HasDerivAt (fun y ↦ if y < c₁ then fL y else if y ≤ c₂ then fM y else fR y) dM c₂ := by
  let F : ℝ → ℝ := fun y ↦ if y < c₁ then fL y else if y ≤ c₂ then fM y else fR y
  have hFc : F c₂ = fM c₂ := by simp [F, not_lt.mpr hc.le]
  have hleft : HasDerivWithinAt F dM (Iic c₂) c₂ := by
    refine hfM.hasDerivWithinAt.congr_of_eventuallyEq ?_ hFc
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hc), self_mem_nhdsWithin] with y hy1 hy2
    simp [F, not_lt.mpr (mem_Ioi.mp hy1).le, mem_Iic.mp hy2]
  have hright : HasDerivWithinAt F dM (Ici c₂) c₂ := by
    rw [hder]
    refine hfR.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hFc, hval])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hc), self_mem_nhdsWithin] with y hy1 hy2
    rcases eq_or_lt_of_le (mem_Ici.mp hy2) with rfl | hgt
    · simp [F, not_lt.mpr hc.le, hval]
    · simp [F, not_lt.mpr (mem_Ioi.mp hy1).le, not_le.mpr hgt]
  simpa [Iic_union_Ici] using hleft.union hright

private lemma differentiableAt_piecewise_left_join_iff {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    {fL fM fR : ℝ → ℝ} {dL dM : ℝ} (hfL : HasDerivAt fL dL c₁) (hfM : HasDerivAt fM dM c₁) :
    DifferentiableAt ℝ (fun y ↦ if y < c₁ then fL y else if y ≤ c₂ then fM y else fR y) c₁ ↔
      fL c₁ = fM c₁ ∧ dL = dM := by
  let F : ℝ → ℝ := fun y ↦ if y < c₁ then fL y else if y ≤ c₂ then fM y else fR y
  have hFc : F c₁ = fM c₁ := by simp [F, hc.le]
  constructor
  · intro hdiff
    have hval : fL c₁ = fM c₁ := by
      have h1 : Tendsto F (𝓝[<] c₁) (𝓝 (fL c₁)) := by
        refine (hfL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp [F, mem_Iio.mp hy]
      have h2 : Tendsto F (𝓝[<] c₁) (𝓝 (fM c₁)) := by
        rw [← hFc]
        exact hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique h1 h2
    refine ⟨hval, ?_⟩
    have hF : HasDerivAt F (deriv F c₁) c₁ := hdiff.hasDerivAt
    have hL' : HasDerivWithinAt F dL (Iio c₁) c₁ := by
      refine hfL.hasDerivWithinAt.congr (fun y hy ↦ ?_) (by rw [hFc, hval])
      simp [F, mem_Iio.mp hy]
    have hM' : HasDerivWithinAt F dM (Ici c₁) c₁ := by
      refine hfM.hasDerivWithinAt.congr_of_eventuallyEq ?_ hFc
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hc), self_mem_nhdsWithin] with y hy2 hy1
      simp [F, not_lt.mpr (mem_Ici.mp hy1), (mem_Iio.mp hy2).le]
    have hdL : deriv F c₁ = dL :=
      UniqueDiffWithinAt.eq_deriv (Iio c₁) (uniqueDiffWithinAt_Iio c₁) hF.hasDerivWithinAt hL'
    have hdM : deriv F c₁ = dM :=
      UniqueDiffWithinAt.eq_deriv (Ici c₁) (uniqueDiffWithinAt_Ici c₁) hF.hasDerivWithinAt hM'
    exact hdL.symm.trans hdM
  · rintro ⟨hval, hder⟩
    exact (hasDerivAt_piecewise_left_join hc hfL hfM hval hder).differentiableAt

private lemma contDiff_one_piecewise_three {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    {fL fM fR dL dM dR : ℝ → ℝ}
    (hfL : ∀ x, HasDerivAt fL (dL x) x) (hfM : ∀ x, HasDerivAt fM (dM x) x)
    (hfR : ∀ x, HasDerivAt fR (dR x) x)
    (hdL : Continuous dL) (hdM : Continuous dM) (hdR : Continuous dR)
    (hv1 : fL c₁ = fM c₁) (hd1 : dL c₁ = dM c₁)
    (hv2 : fM c₂ = fR c₂) (hd2 : dM c₂ = dR c₂) :
    ContDiff ℝ 1 (fun y ↦ if y < c₁ then fL y else if y ≤ c₂ then fM y else fR y) := by
  let F : ℝ → ℝ := fun y ↦ if y < c₁ then fL y else if y ≤ c₂ then fM y else fR y
  let D : ℝ → ℝ := fun y ↦ if y < c₁ then dL y else if y ≤ c₂ then dM y else dR y
  have hderiv : ∀ x, HasDerivAt F (D x) x := by
    intro x
    by_cases h1 : x < c₁
    · simpa [F, D, h1] using hasDerivAt_piecewise_left (fM := fM) (fR := fR) (c₂ := c₂) (hfL x) h1
    · by_cases h1eq : x = c₁
      · rw [h1eq]
        simpa [F, D, hc.le, hd1] using
          hasDerivAt_piecewise_left_join (fR := fR) hc (hfL c₁) (hfM c₁) hv1 hd1
      · have h1gt : c₁ < x := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1eq)
        by_cases h2 : x < c₂
        · simpa [F, D, h1, h2.le] using
            hasDerivAt_piecewise_mid (fL := fL) (fR := fR) (hfM x) h1gt h2
        · by_cases h2eq : x = c₂
          · rw [h2eq]
            simpa [F, D, not_lt.mpr hc.le] using
              hasDerivAt_piecewise_right_join (fL := fL) hc (hfM c₂) (hfR c₂) hv2 hd2
          · have h2gt : c₂ < x := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h2eq)
            simpa [F, D, h1, not_le.mpr h2gt] using
              hasDerivAt_piecewise_right (fL := fL) (fM := fM) (hfR x) hc.le h2gt
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hderiv x).differentiableAt, ?_⟩
  have heq : deriv F = D := funext fun x ↦ (hderiv x).deriv
  rw [heq]
  have hinner : Continuous (fun y ↦ if y ≤ c₂ then dM y else dR y) :=
    Continuous.if_le hdM hdR continuous_id continuous_const (fun x hx ↦ by rw [hx, hd2])
  have hcongr : D = fun y ↦ if y ≤ c₁ then dL y else if y ≤ c₂ then dM y else dR y := by
    funext y
    by_cases hy : y < c₁
    · simp [D, hy, hy.le]
    · by_cases hy' : y = c₁
      · rw [hy']; simp [D, hc.le, hd1]
      · simp [D, hy, not_le.mpr (lt_of_le_of_ne (not_lt.mp hy) (Ne.symm hy'))]
  rw [hcongr]
  exact Continuous.if_le hdL hinner continuous_id continuous_const
    (fun x hx ↦ by rw [hx]; simp [hc.le, hd1])

private lemma hasDerivAt_sin_mul (k α x : ℝ) :
    HasDerivAt (fun y ↦ α * Real.sin (k * y)) (α * k * Real.cos (k * x)) x := by
  convert (((hasDerivAt_id' x).const_mul k).sin).const_mul α using 1; ring

private lemma hasDerivAt_cos_mul (k α x : ℝ) :
    HasDerivAt (fun y ↦ α * k * Real.cos (k * y)) (-α * k ^ 2 * Real.sin (k * x)) x := by
  convert (((hasDerivAt_id' x).const_mul k).cos).const_mul (α * k) using 1; ring

private lemma hasDerivAt_sin_pi_sub (k α x : ℝ) :
    HasDerivAt (fun y ↦ α * Real.sin (k * (Real.pi - y)))
      (-α * k * Real.cos (k * (Real.pi - x))) x := by
  convert ((((hasDerivAt_id' x).const_sub Real.pi).const_mul k).sin).const_mul α using 1; ring

private lemma hasDerivAt_neg_cos_pi_sub (k α x : ℝ) :
    HasDerivAt (fun y ↦ -α * k * Real.cos (k * (Real.pi - y)))
      (-α * k ^ 2 * Real.sin (k * (Real.pi - x))) x := by
  convert ((((hasDerivAt_id' x).const_sub Real.pi).const_mul k).cos).const_mul (-α * k) using 1
  ring

private lemma hasDerivAt_cosh_shift (K β x : ℝ) :
    HasDerivAt (fun y ↦ β * Real.cosh (K * (y - Real.pi / 2)))
      (β * K * Real.sinh (K * (x - Real.pi / 2))) x := by
  convert ((((hasDerivAt_id' x).sub_const (Real.pi / 2)).const_mul K).cosh).const_mul β using 1
  ring

private lemma hasDerivAt_sinh_shift (K β x : ℝ) :
    HasDerivAt (fun y ↦ β * K * Real.sinh (K * (y - Real.pi / 2)))
      (β * K ^ 2 * Real.cosh (K * (x - Real.pi / 2))) x := by
  convert ((((hasDerivAt_id' x).sub_const (Real.pi / 2)).const_mul K).sinh).const_mul (β * K)
    using 1
  ring

private lemma hasDerivAt_cos_shift (K β x : ℝ) :
    HasDerivAt (fun y ↦ β * Real.cos (K * (y - Real.pi / 2)))
      (-β * K * Real.sin (K * (x - Real.pi / 2))) x := by
  convert ((((hasDerivAt_id' x).sub_const (Real.pi / 2)).const_mul K).cos).const_mul β using 1
  ring

private lemma hasDerivAt_neg_sin_shift (K β x : ℝ) :
    HasDerivAt (fun y ↦ -β * K * Real.sin (K * (y - Real.pi / 2)))
      (-β * K ^ 2 * Real.cos (K * (x - Real.pi / 2))) x := by
  convert ((((hasDerivAt_id' x).sub_const (Real.pi / 2)).const_mul K).sin).const_mul (-β * K)
    using 1
  ring

private lemma second_deriv_of_eventuallyEq {f g g' : ℝ → ℝ} {x g'' : ℝ}
    (heq : f =ᶠ[𝓝 x] g) (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : HasDerivAt g' g'' x) :
    deriv (deriv f) x = g'' := by
  have hd1 : deriv f =ᶠ[𝓝 x] g' := by
    filter_upwards [heq.deriv] with y hy
    rw [hy, (hg y).deriv]
  rw [hd1.deriv_eq, hg'.deriv]

private lemma secular_eq_algebra {k s c b d : ℝ} (hs : s ≠ 0) (hb : b ≠ 0) :
    (∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α * s = β * b ∧ α * k * c = β * d) ↔
      k * (c / s) = d / b := by
  constructor
  · rintro ⟨α, β, hne, h1, h2⟩
    have hα : α ≠ 0 := by
      intro hα0
      rw [hα0, zero_mul] at h1
      exact hne.elim (fun h ↦ h hα0)
        (fun h ↦ h ((mul_eq_zero.mp h1.symm).resolve_right hb))
    have hcross : α * (k * c * b - d * s) = 0 := by
      have : α * k * c * b = β * b * d := by rw [h2]; ring
      rw [← h1] at this
      linarith
    have hzero : k * c * b - d * s = 0 := (mul_eq_zero.mp hcross).resolve_left hα
    field_simp [hs, hb]
    linarith
  · intro hsec
    refine ⟨b, s, Or.inl hb, mul_comm b s, ?_⟩
    field_simp [hs, hb] at hsec
    linarith

/-! ### Part 1: Symmetry, boundary conditions, piecewise ODEs, and Errata 5–6 (Eqs. (16)–(21)) -/

/-- Even symmetry of the tunneling trial wavefunction about the midpoint `π / 2`. -/
theorem rectWellEvenTrial_even {a : ℝ} (ha0 : 0 < a) (k K α β x : ℝ) :
    rectWellEvenTrial a k K α β (Real.pi - x) = rectWellEvenTrial a k K α β x := by
  simp only [rectWellEvenTrial_apply]
  by_cases h1 : x < (Real.pi - a) / 2
  · have h1' : ¬ Real.pi - x < (Real.pi - a) / 2 := by linarith
    have h2' : ¬ Real.pi - x ≤ (Real.pi + a) / 2 := by linarith
    simp [h1, h1', h2']
  · by_cases h2 : x ≤ (Real.pi + a) / 2
    · have h1' : ¬ Real.pi - x < (Real.pi - a) / 2 := by linarith
      have h2' : Real.pi - x ≤ (Real.pi + a) / 2 := by linarith
      simp only [h1, h2, h1', h2', ↓reduceIte]
      rw [show K * (Real.pi - x - Real.pi / 2) = -(K * (x - Real.pi / 2)) by ring, Real.cosh_neg]
    · have h1' : Real.pi - x < (Real.pi - a) / 2 := by linarith
      simp [h1, h2, h1']

/-- Dirichlet boundary conditions at `0` and `π` for the tunneling trial wavefunction. -/
theorem rectWellEvenTrial_dirichlet {a : ℝ} (ha0 : 0 < a) (hapi : a < Real.pi)
    (k K α β : ℝ) :
    rectWellEvenTrial a k K α β 0 = 0 ∧ rectWellEvenTrial a k K α β Real.pi = 0 := by
  constructor
  · simp [rectWellEvenTrial_apply, show (0 : ℝ) < (Real.pi - a) / 2 by linarith]
  · simp [rectWellEvenTrial_apply, show ¬ Real.pi < (Real.pi - a) / 2 by linarith,
      show ¬ Real.pi ≤ (Real.pi + a) / 2 by linarith]

/-- Piecewise Schrödinger eigenvalue equation for the tunneling trial wavefunction in the
left well `(0, (π - a) / 2)`. -/
theorem rectWellEvenTrial_left_ode {a V₀ k K α β x : ℝ}
    (hx : x ∈ Ioo 0 ((Real.pi - a) / 2)) :
    schrodingerOp (1 / 2) (rectWellPotential a V₀) (rectWellEvenTrial a k K α β) x =
      (k ^ 2 / 2) * rectWellEvenTrial a k K α β x := by
  have hd2 : deriv (deriv (rectWellEvenTrial a k K α β)) x = -α * k ^ 2 * Real.sin (k * x) :=
    second_deriv_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hx.2] with y hy
          simp [rectWellEvenTrial_apply, mem_Iio.mp hy])
      (hasDerivAt_sin_mul k α) (hasDerivAt_cos_mul k α x)
  have hV : rectWellPotential a V₀ x = 0 := by
    simp [rectWellPotential_apply, not_le.mpr hx.2]
  simp only [schrodingerOp_apply, hd2, hV, rectWellEvenTrial_apply, hx.2, ↓reduceIte]
  ring

/-- Piecewise Schrödinger eigenvalue equation for the tunneling trial wavefunction in the
right well `((π + a) / 2, π)`. -/
theorem rectWellEvenTrial_right_ode {a V₀ k K α β x : ℝ} (ha0 : 0 < a)
    (hx : x ∈ Ioo ((Real.pi + a) / 2) Real.pi) :
    schrodingerOp (1 / 2) (rectWellPotential a V₀) (rectWellEvenTrial a k K α β) x =
      (k ^ 2 / 2) * rectWellEvenTrial a k K α β x := by
  have hd2 : deriv (deriv (rectWellEvenTrial a k K α β)) x =
      -α * k ^ 2 * Real.sin (k * (Real.pi - x)) :=
    second_deriv_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx.1] with y hy
          have hy' : (Real.pi + a) / 2 < y := mem_Ioi.mp hy
          simp [rectWellEvenTrial_apply, show ¬ y < (Real.pi - a) / 2 by linarith,
            not_le.mpr hy'])
      (hasDerivAt_sin_pi_sub k α) (hasDerivAt_neg_cos_pi_sub k α x)
  have h1 : ¬ x < (Real.pi - a) / 2 := by linarith [hx.1]
  have h2 : ¬ x ≤ (Real.pi + a) / 2 := by linarith [hx.1]
  have hV : rectWellPotential a V₀ x = 0 := by simp [rectWellPotential_apply, h2]
  simp only [schrodingerOp_apply, hd2, hV, rectWellEvenTrial_apply, h1, h2, ↓reduceIte]
  ring

/-- Piecewise Schrödinger equation for the tunneling trial wavefunction inside the central
barrier `((π - a) / 2, (π + a) / 2)`, with the corrected sign `-K² / 2 + V₀`. -/
theorem rectWellEvenTrial_barrier_ode {a V₀ k K α β x : ℝ}
    (hx : x ∈ Ioo ((Real.pi - a) / 2) ((Real.pi + a) / 2)) :
    schrodingerOp (1 / 2) (rectWellPotential a V₀) (rectWellEvenTrial a k K α β) x =
      (-K ^ 2 / 2 + V₀) * rectWellEvenTrial a k K α β x := by
  have hd2 : deriv (deriv (rectWellEvenTrial a k K α β)) x =
      β * K ^ 2 * Real.cosh (K * (x - Real.pi / 2)) :=
    second_deriv_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
          simp [rectWellEvenTrial_apply, not_lt.mpr hy.1.le, hy.2.le])
      (hasDerivAt_cosh_shift K β) (hasDerivAt_sinh_shift K β x)
  have hV : rectWellPotential a V₀ x = V₀ := by
    simp [rectWellPotential_apply, hx.1.le, hx.2.le]
  simp only [schrodingerOp_apply, hd2, hV, rectWellEvenTrial_apply,
    not_lt.mpr hx.1.le, hx.2.le, ↓reduceIte]
  ring

/-- In the tunneling regime `k² ≤ 2 V₀` with `K = √(2 V₀ - k²)`, the barrier ODE eigenvalue
equals `k² / 2`, matching the well energy. -/
theorem rectWellEvenTrial_barrier_ode_of_sqrt {a V₀ k K α β x : ℝ}
    (hk : k ^ 2 ≤ 2 * V₀) (hK : K = Real.sqrt (2 * V₀ - k ^ 2))
    (hx : x ∈ Ioo ((Real.pi - a) / 2) ((Real.pi + a) / 2)) :
    schrodingerOp (1 / 2) (rectWellPotential a V₀) (rectWellEvenTrial a k K α β) x =
      (k ^ 2 / 2) * rectWellEvenTrial a k K α β x := by
  rw [rectWellEvenTrial_barrier_ode hx, hK, Real.sq_sqrt (by linarith)]
  ring

/-- Even symmetry of the above-barrier trial wavefunction about `π / 2`. -/
theorem rectWellAboveBarrierTrial_even {a : ℝ} (ha0 : 0 < a) (k K α β x : ℝ) :
    rectWellAboveBarrierTrial a k K α β (Real.pi - x) =
      rectWellAboveBarrierTrial a k K α β x := by
  simp only [rectWellAboveBarrierTrial_apply]
  by_cases h1 : x < (Real.pi - a) / 2
  · have h1' : ¬ Real.pi - x < (Real.pi - a) / 2 := by linarith
    have h2' : ¬ Real.pi - x ≤ (Real.pi + a) / 2 := by linarith
    simp [h1, h1', h2']
  · by_cases h2 : x ≤ (Real.pi + a) / 2
    · have h1' : ¬ Real.pi - x < (Real.pi - a) / 2 := by linarith
      have h2' : Real.pi - x ≤ (Real.pi + a) / 2 := by linarith
      simp only [h1, h2, h1', h2', ↓reduceIte]
      rw [show K * (Real.pi - x - Real.pi / 2) = -(K * (x - Real.pi / 2)) by ring, Real.cos_neg]
    · have h1' : Real.pi - x < (Real.pi - a) / 2 := by linarith
      simp [h1, h2, h1']

/-- Dirichlet boundary conditions at `0` and `π` for the above-barrier trial wavefunction. -/
theorem rectWellAboveBarrierTrial_dirichlet {a : ℝ} (ha0 : 0 < a) (hapi : a < Real.pi)
    (k K α β : ℝ) :
    rectWellAboveBarrierTrial a k K α β 0 = 0 ∧
      rectWellAboveBarrierTrial a k K α β Real.pi = 0 := by
  constructor
  · simp [rectWellAboveBarrierTrial_apply, show (0 : ℝ) < (Real.pi - a) / 2 by linarith]
  · simp [rectWellAboveBarrierTrial_apply, show ¬ Real.pi < (Real.pi - a) / 2 by linarith,
      show ¬ Real.pi ≤ (Real.pi + a) / 2 by linarith]

/-- Piecewise Schrödinger eigenvalue equation for the above-barrier trial wavefunction in
the left well `(0, (π - a) / 2)`. -/
theorem rectWellAboveBarrierTrial_left_ode {a V₀ k K α β x : ℝ}
    (hx : x ∈ Ioo 0 ((Real.pi - a) / 2)) :
    schrodingerOp (1 / 2) (rectWellPotential a V₀) (rectWellAboveBarrierTrial a k K α β) x =
      (k ^ 2 / 2) * rectWellAboveBarrierTrial a k K α β x := by
  have hd2 : deriv (deriv (rectWellAboveBarrierTrial a k K α β)) x =
      -α * k ^ 2 * Real.sin (k * x) :=
    second_deriv_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hx.2] with y hy
          simp [rectWellAboveBarrierTrial_apply, mem_Iio.mp hy])
      (hasDerivAt_sin_mul k α) (hasDerivAt_cos_mul k α x)
  have hV : rectWellPotential a V₀ x = 0 := by
    simp [rectWellPotential_apply, not_le.mpr hx.2]
  simp only [schrodingerOp_apply, hd2, hV, rectWellAboveBarrierTrial_apply, hx.2, ↓reduceIte]
  ring

/-- Piecewise Schrödinger eigenvalue equation for the above-barrier trial wavefunction in
the right well `((π + a) / 2, π)`. -/
theorem rectWellAboveBarrierTrial_right_ode {a V₀ k K α β x : ℝ} (ha0 : 0 < a)
    (hx : x ∈ Ioo ((Real.pi + a) / 2) Real.pi) :
    schrodingerOp (1 / 2) (rectWellPotential a V₀) (rectWellAboveBarrierTrial a k K α β) x =
      (k ^ 2 / 2) * rectWellAboveBarrierTrial a k K α β x := by
  have hd2 : deriv (deriv (rectWellAboveBarrierTrial a k K α β)) x =
      -α * k ^ 2 * Real.sin (k * (Real.pi - x)) :=
    second_deriv_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx.1] with y hy
          have hy' : (Real.pi + a) / 2 < y := mem_Ioi.mp hy
          simp [rectWellAboveBarrierTrial_apply, show ¬ y < (Real.pi - a) / 2 by linarith,
            not_le.mpr hy'])
      (hasDerivAt_sin_pi_sub k α) (hasDerivAt_neg_cos_pi_sub k α x)
  have h1 : ¬ x < (Real.pi - a) / 2 := by linarith [hx.1]
  have h2 : ¬ x ≤ (Real.pi + a) / 2 := by linarith [hx.1]
  have hV : rectWellPotential a V₀ x = 0 := by simp [rectWellPotential_apply, h2]
  simp only [schrodingerOp_apply, hd2, hV, rectWellAboveBarrierTrial_apply, h1, h2, ↓reduceIte]
  ring

/-- Piecewise Schrödinger equation for the above-barrier trial wavefunction inside the
central barrier `((π - a) / 2, (π + a) / 2)`, giving eigenvalue `K² / 2 + V₀`. -/
theorem rectWellAboveBarrierTrial_barrier_ode {a V₀ k K α β x : ℝ}
    (hx : x ∈ Ioo ((Real.pi - a) / 2) ((Real.pi + a) / 2)) :
    schrodingerOp (1 / 2) (rectWellPotential a V₀) (rectWellAboveBarrierTrial a k K α β) x =
      (K ^ 2 / 2 + V₀) * rectWellAboveBarrierTrial a k K α β x := by
  have hd2 : deriv (deriv (rectWellAboveBarrierTrial a k K α β)) x =
      -β * K ^ 2 * Real.cos (K * (x - Real.pi / 2)) :=
    second_deriv_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
          simp [rectWellAboveBarrierTrial_apply, not_lt.mpr hy.1.le, hy.2.le])
      (hasDerivAt_cos_shift K β) (hasDerivAt_neg_sin_shift K β x)
  have hV : rectWellPotential a V₀ x = V₀ := by
    simp [rectWellPotential_apply, hx.1.le, hx.2.le]
  simp only [schrodingerOp_apply, hd2, hV, rectWellAboveBarrierTrial_apply,
    not_lt.mpr hx.1.le, hx.2.le, ↓reduceIte]
  ring

/-- In the above-barrier regime `2 V₀ ≤ k²` with `K = √(k² - 2 V₀)`, the barrier ODE
eigenvalue equals `k² / 2`, matching the well energy. -/
theorem rectWellAboveBarrierTrial_barrier_ode_of_sqrt {a V₀ k K α β x : ℝ}
    (hk : 2 * V₀ ≤ k ^ 2) (hK : K = Real.sqrt (k ^ 2 - 2 * V₀))
    (hx : x ∈ Ioo ((Real.pi - a) / 2) ((Real.pi + a) / 2)) :
    schrodingerOp (1 / 2) (rectWellPotential a V₀) (rectWellAboveBarrierTrial a k K α β) x =
      (k ^ 2 / 2) * rectWellAboveBarrierTrial a k K α β x := by
  rw [rectWellAboveBarrierTrial_barrier_ode hx, hK, Real.sq_sqrt (by linarith)]
  ring

/-- Disproof of the literal right-well branch sign in the paper: `α sin(k (x - π))` equals
`-α sin(k (π - x))` (odd rather than even under `x ↦ π - x`), so continuity matching with
`β cosh(K (x - π / 2))` at both barrier endpoints `(π ± a) / 2` forces `β = 0`. -/
theorem eq17_literal_right_well_odd_not_even (a k K α β : ℝ) :
    (∀ x : ℝ, α * Real.sin (k * (x - Real.pi)) = -(α * Real.sin (k * (Real.pi - x)))) ∧
    (α * Real.sin (k * ((Real.pi - a) / 2)) =
        β * Real.cosh (K * ((Real.pi - a) / 2 - Real.pi / 2)) →
      α * Real.sin (k * ((Real.pi + a) / 2 - Real.pi)) =
        β * Real.cosh (K * ((Real.pi + a) / 2 - Real.pi / 2)) →
      β = 0) := by
  constructor
  · intro x
    rw [show k * (x - Real.pi) = -(k * (Real.pi - x)) by ring, Real.sin_neg]
    ring
  · intro hL hR
    rw [show K * ((Real.pi - a) / 2 - Real.pi / 2) = -(K * a / 2) by ring, Real.cosh_neg] at hL
    rw [show K * ((Real.pi + a) / 2 - Real.pi / 2) = K * a / 2 by ring,
      show k * ((Real.pi + a) / 2 - Real.pi) = -(k * ((Real.pi - a) / 2)) by ring,
      Real.sin_neg] at hR
    have hsum : 2 * β * Real.cosh (K * a / 2) = 0 := by linarith
    have : 2 * β = 0 := (mul_eq_zero.mp hsum).resolve_right (Real.cosh_pos _).ne'
    linarith

/-- Disproof of the literal `+K² / 2 + V₀` barrier eigenvalue sign for the hyperbolic cosine
branch: for `β ≠ 0`, `K ≠ 0`, and `x ∈ ((π - a) / 2, (π + a) / 2)`, the Schrödinger operator
gives `(-K² / 2 + V₀)` times the wavefunction, which differs strictly from `(K² / 2 + V₀)`
times the wavefunction. -/
theorem eq20_literal_plus_sign_false {a V₀ K β x : ℝ} (hβ : β ≠ 0) (hK : K ≠ 0)
    (hx : x ∈ Ioo ((Real.pi - a) / 2) ((Real.pi + a) / 2)) :
    schrodingerOp (1 / 2) (rectWellPotential a V₀)
        (fun y ↦ β * Real.cosh (K * (y - Real.pi / 2))) x ≠
      (K ^ 2 / 2 + V₀) * (β * Real.cosh (K * (x - Real.pi / 2))) := by
  have hd2 : deriv (deriv (fun y ↦ β * Real.cosh (K * (y - Real.pi / 2)))) x =
      β * K ^ 2 * Real.cosh (K * (x - Real.pi / 2)) :=
    second_deriv_of_eventuallyEq EventuallyEq.rfl
      (hasDerivAt_cosh_shift K β) (hasDerivAt_sinh_shift K β x)
  have hV : rectWellPotential a V₀ x = V₀ := by
    simp [rectWellPotential_apply, hx.1.le, hx.2.le]
  rw [schrodingerOp_apply, hd2, hV]
  intro heq
  have hzero : K ^ 2 * β * Real.cosh (K * (x - Real.pi / 2)) = 0 := by linarith
  have hKb : K ^ 2 * β = 0 := (mul_eq_zero.mp hzero).resolve_right (Real.cosh_pos _).ne'
  rcases mul_eq_zero.mp hKb with hK2 | hβ0
  · exact hK (sq_eq_zero_iff.mp hK2)
  · exact hβ hβ0

/-! ### Part 2: `C¹`-matching and transcendental secular equations (Eqs. (22)–(23)) -/

/-- Exact value-and-derivative matching characterization of differentiability at the left
barrier endpoint `(π - a) / 2` for the tunneling trial wavefunction. -/
theorem rectWellEvenTrial_hasDerivAt_matching_iff {a k K α β : ℝ} (ha0 : 0 < a) :
    DifferentiableAt ℝ (rectWellEvenTrial a k K α β) ((Real.pi - a) / 2) ↔
      α * Real.sin (k * ((Real.pi - a) / 2)) = β * Real.cosh (K * a / 2) ∧
      α * k * Real.cos (k * ((Real.pi - a) / 2)) = -β * K * Real.sinh (K * a / 2) := by
  have hc : (Real.pi - a) / 2 < (Real.pi + a) / 2 := by linarith
  rw [rectWellEvenTrial_def, differentiableAt_piecewise_left_join_iff hc
    (hasDerivAt_sin_mul k α ((Real.pi - a) / 2))
    (hasDerivAt_cosh_shift K β ((Real.pi - a) / 2))]
  rw [show K * ((Real.pi - a) / 2 - Real.pi / 2) = -(K * a / 2) by ring,
    Real.cosh_neg, Real.sinh_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- Global `C¹` regularity of the tunneling trial wavefunction is equivalent to the two
matching conditions at `(π - a) / 2` (and hence to differentiability at `(π - a) / 2`). -/
theorem rectWellEvenTrial_contDiff_one_iff {a k K α β : ℝ} (ha0 : 0 < a) :
    ContDiff ℝ 1 (rectWellEvenTrial a k K α β) ↔
      α * Real.sin (k * ((Real.pi - a) / 2)) = β * Real.cosh (K * a / 2) ∧
      α * k * Real.cos (k * ((Real.pi - a) / 2)) = -β * K * Real.sinh (K * a / 2) := by
  constructor
  · intro hcd
    exact (rectWellEvenTrial_hasDerivAt_matching_iff ha0).mp
      ((hcd.differentiable one_ne_zero).differentiableAt)
  · rintro ⟨hval, hder⟩
    have hc : (Real.pi - a) / 2 < (Real.pi + a) / 2 := by linarith
    rw [rectWellEvenTrial_def]
    refine contDiff_one_piecewise_three hc
      (hasDerivAt_sin_mul k α) (hasDerivAt_cosh_shift K β) (hasDerivAt_sin_pi_sub k α)
      (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ ?_ ?_
    · rw [show K * ((Real.pi - a) / 2 - Real.pi / 2) = -(K * a / 2) by ring,
        Real.cosh_neg, hval]
    · rw [show K * ((Real.pi - a) / 2 - Real.pi / 2) = -(K * a / 2) by ring, Real.sinh_neg]
      linarith
    · rw [show K * ((Real.pi + a) / 2 - Real.pi / 2) = K * a / 2 by ring,
        show Real.pi - (Real.pi + a) / 2 = (Real.pi - a) / 2 by ring, hval]
    · rw [show K * ((Real.pi + a) / 2 - Real.pi / 2) = K * a / 2 by ring,
        show Real.pi - (Real.pi + a) / 2 = (Real.pi - a) / 2 by ring]
      linarith

/-- Transcendental secular equation for nontrivial even `C¹` tunneling states (`E ≤ V₀`):
assuming `sin(k (π - a) / 2) ≠ 0`, a nontrivial matched pair `(α, β) ≠ (0, 0)` exists if and
only if `k cot(k (π - a) / 2) = -K tanh(K a / 2)`. -/
theorem rectWellEvenTrial_secular_eq_iff {a k K : ℝ} (ha0 : 0 < a)
    (hsin : Real.sin (k * ((Real.pi - a) / 2)) ≠ 0) :
    (∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ ContDiff ℝ 1 (rectWellEvenTrial a k K α β)) ↔
      k * (Real.cos (k * ((Real.pi - a) / 2)) / Real.sin (k * ((Real.pi - a) / 2))) =
        -K * Real.tanh (K * a / 2) := by
  have heq : (∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ ContDiff ℝ 1 (rectWellEvenTrial a k K α β)) ↔
      (∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
        α * Real.sin (k * ((Real.pi - a) / 2)) = β * Real.cosh (K * a / 2) ∧
        α * k * Real.cos (k * ((Real.pi - a) / 2)) = β * (-K * Real.sinh (K * a / 2))) := by
    refine exists_congr fun α ↦ exists_congr fun β ↦ ?_
    rw [rectWellEvenTrial_contDiff_one_iff ha0]
    constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨h0, h1, by linarith⟩
  rw [heq, secular_eq_algebra hsin (Real.cosh_pos _).ne', Real.tanh_eq_sinh_div_cosh]
  ring_nf

/-- Exact value-and-derivative matching characterization of differentiability at `(π - a) / 2`
for the above-barrier trial wavefunction. -/
theorem rectWellAboveBarrierTrial_hasDerivAt_matching_iff {a k K α β : ℝ} (ha0 : 0 < a) :
    DifferentiableAt ℝ (rectWellAboveBarrierTrial a k K α β) ((Real.pi - a) / 2) ↔
      α * Real.sin (k * ((Real.pi - a) / 2)) = β * Real.cos (K * a / 2) ∧
      α * k * Real.cos (k * ((Real.pi - a) / 2)) = β * K * Real.sin (K * a / 2) := by
  have hc : (Real.pi - a) / 2 < (Real.pi + a) / 2 := by linarith
  rw [rectWellAboveBarrierTrial_def, differentiableAt_piecewise_left_join_iff hc
    (hasDerivAt_sin_mul k α ((Real.pi - a) / 2))
    (hasDerivAt_cos_shift K β ((Real.pi - a) / 2))]
  rw [show K * ((Real.pi - a) / 2 - Real.pi / 2) = -(K * a / 2) by ring,
    Real.cos_neg, Real.sin_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- Global `C¹` regularity of the above-barrier trial wavefunction is equivalent to the two
matching conditions at `(π - a) / 2`. -/
theorem rectWellAboveBarrierTrial_contDiff_one_iff {a k K α β : ℝ} (ha0 : 0 < a) :
    ContDiff ℝ 1 (rectWellAboveBarrierTrial a k K α β) ↔
      α * Real.sin (k * ((Real.pi - a) / 2)) = β * Real.cos (K * a / 2) ∧
      α * k * Real.cos (k * ((Real.pi - a) / 2)) = β * K * Real.sin (K * a / 2) := by
  constructor
  · intro hcd
    exact (rectWellAboveBarrierTrial_hasDerivAt_matching_iff ha0).mp
      ((hcd.differentiable one_ne_zero).differentiableAt)
  · rintro ⟨hval, hder⟩
    have hc : (Real.pi - a) / 2 < (Real.pi + a) / 2 := by linarith
    rw [rectWellAboveBarrierTrial_def]
    refine contDiff_one_piecewise_three hc
      (hasDerivAt_sin_mul k α) (hasDerivAt_cos_shift K β) (hasDerivAt_sin_pi_sub k α)
      (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ ?_ ?_
    · rw [show K * ((Real.pi - a) / 2 - Real.pi / 2) = -(K * a / 2) by ring,
        Real.cos_neg, hval]
    · rw [show K * ((Real.pi - a) / 2 - Real.pi / 2) = -(K * a / 2) by ring, Real.sin_neg]
      linarith
    · rw [show K * ((Real.pi + a) / 2 - Real.pi / 2) = K * a / 2 by ring,
        show Real.pi - (Real.pi + a) / 2 = (Real.pi - a) / 2 by ring, hval]
    · rw [show K * ((Real.pi + a) / 2 - Real.pi / 2) = K * a / 2 by ring,
        show Real.pi - (Real.pi + a) / 2 = (Real.pi - a) / 2 by ring]
      linarith

/-- Transcendental secular equation for nontrivial even `C¹` above-barrier states (`E > V₀`):
assuming `sin(k (π - a) / 2) ≠ 0` and `cos(K a / 2) ≠ 0`, a nontrivial matched pair
`(α, β) ≠ (0, 0)` exists if and only if `k cot(k (π - a) / 2) = K tan(K a / 2)`. -/
theorem rectWellAboveBarrierTrial_secular_eq_iff {a k K : ℝ} (ha0 : 0 < a)
    (hsin : Real.sin (k * ((Real.pi - a) / 2)) ≠ 0) (hcos : Real.cos (K * a / 2) ≠ 0) :
    (∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ ContDiff ℝ 1 (rectWellAboveBarrierTrial a k K α β)) ↔
      k * (Real.cos (k * ((Real.pi - a) / 2)) / Real.sin (k * ((Real.pi - a) / 2))) =
        K * Real.tan (K * a / 2) := by
  have heq : (∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ ContDiff ℝ 1 (rectWellAboveBarrierTrial a k K α β)) ↔
      (∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
        α * Real.sin (k * ((Real.pi - a) / 2)) = β * Real.cos (K * a / 2) ∧
        α * k * Real.cos (k * ((Real.pi - a) / 2)) = β * (K * Real.sin (K * a / 2))) := by
    refine exists_congr fun α ↦ exists_congr fun β ↦ ?_
    rw [rectWellAboveBarrierTrial_contDiff_one_iff ha0]
    constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨h0, h1, by linarith⟩
  rw [heq, secular_eq_algebra hsin hcos, Real.tan_eq_sin_div_cos]
  ring_nf

/-- For any nontrivial matched tunneling state (`0 < a`, `0 < K`, `β ≠ 0`), the derivative at
the barrier endpoint `(π - a) / 2` is strictly nonzero: logarithmic derivative matching does
not enforce a Neumann boundary condition at the barrier interface. -/
theorem rectWellEvenTrial_deriv_ne_zero_of_tunneling {a k K α β : ℝ}
    (ha0 : 0 < a) (hK : 0 < K) (hβ : β ≠ 0)
    (hdiff : DifferentiableAt ℝ (rectWellEvenTrial a k K α β) ((Real.pi - a) / 2)) :
    deriv (rectWellEvenTrial a k K α β) ((Real.pi - a) / 2) ≠ 0 := by
  rcases (rectWellEvenTrial_hasDerivAt_matching_iff ha0).mp hdiff with ⟨hval, hder⟩
  have hc : (Real.pi - a) / 2 < (Real.pi + a) / 2 := by linarith
  have harg : K * ((Real.pi - a) / 2 - Real.pi / 2) = -(K * a / 2) := by ring
  have hhas : HasDerivAt (rectWellEvenTrial a k K α β)
      (α * k * Real.cos (k * ((Real.pi - a) / 2))) ((Real.pi - a) / 2) := by
    rw [rectWellEvenTrial_def]
    exact hasDerivAt_piecewise_left_join hc
      (hasDerivAt_sin_mul k α ((Real.pi - a) / 2))
      (hasDerivAt_cosh_shift K β ((Real.pi - a) / 2))
      (by rw [harg, Real.cosh_neg, hval])
      (by rw [harg, Real.sinh_neg]; linarith)
  rw [hhas.deriv, hder]
  have hsinh : Real.sinh (K * a / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hβ) hK.ne') hsinh

/-! ### Part 3: Zero-energy transition curve (Eqs. (24)–(26), Fig. 8) -/

/-- Inverse relation between the zero-energy barrier width `a(V₀)` and height `V₀(a)` on
`a < π` and `0 < V₀` (in particular on `0 < a < π` and `1 / 2 < V₀`). -/
theorem rectWellBarrierWidth_iff_height {a V₀ : ℝ}
    (hapi : a < Real.pi) (hV : (0 : ℝ) < V₀) :
    a = rectWellBarrierWidth V₀ ↔ V₀ = rectWellBarrierHeight a := by
  rw [rectWellBarrierWidth_def, rectWellBarrierHeight_def]
  have hpa : 0 < Real.pi - a := by linarith
  have h2V : 0 < 2 * V₀ := by linarith
  have hsq : 0 < Real.sqrt (2 * V₀) := Real.sqrt_pos.mpr h2V
  constructor
  · intro ha
    have hdiff : Real.pi - a = Real.pi / Real.sqrt (2 * V₀) := by
      have : a = Real.pi - Real.pi / Real.sqrt (2 * V₀) := by rw [ha]; ring
      linarith
    have hsq_eq : Real.sqrt (2 * V₀) = Real.pi / (Real.pi - a) := by
      field_simp [hpa.ne', hsq.ne'] at hdiff ⊢; linarith
    have h2V_eq : 2 * V₀ = (Real.pi / (Real.pi - a)) ^ 2 := by
      rw [← Real.sq_sqrt h2V.le, hsq_eq]
    field_simp [hpa.ne'] at h2V_eq ⊢; linarith
  · intro hVeq
    have h2V_eq : 2 * V₀ = (Real.pi / (Real.pi - a)) ^ 2 := by
      rw [hVeq]; field_simp [hpa.ne']
    rw [show Real.sqrt (2 * V₀) = Real.pi / (Real.pi - a) by
      rw [h2V_eq, Real.sqrt_sq (by positivity)]]
    field_simp [hpa.ne', Real.pi_pos.ne']; ring

/-- For `V₀ > 1 / 2`, the zero-energy barrier width lies strictly inside `(0, π)`. -/
theorem rectWellBarrierWidth_mem_Ioo {V₀ : ℝ} (hV : (1 / 2 : ℝ) < V₀) :
    rectWellBarrierWidth V₀ ∈ Ioo 0 Real.pi := by
  rw [rectWellBarrierWidth_def]
  have h1 : (1 : ℝ) < Real.sqrt (2 * V₀) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hinv_pos : 0 < 1 / Real.sqrt (2 * V₀) := by positivity
  have hinv_lt : 1 / Real.sqrt (2 * V₀) < 1 := (div_lt_one (by linarith)).mpr h1
  exact ⟨mul_pos Real.pi_pos (by linarith), by nlinarith [Real.pi_pos]⟩

/-- For `0 < a < π`, the zero-energy barrier height is strictly greater than `1 / 2`. -/
theorem rectWellBarrierHeight_gt_half {a : ℝ} (ha0 : 0 < a) (hapi : a < Real.pi) :
    (1 / 2 : ℝ) < rectWellBarrierHeight a := by
  rw [rectWellBarrierHeight_def]
  have hpa : 0 < Real.pi - a := by linarith
  have hlt : (Real.pi - a) ^ 2 < Real.pi ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- Strict monotonicity of the zero-energy barrier width `a(V₀)` on `(1 / 2, ∞)`. -/
theorem strictMonoOn_rectWellBarrierWidth :
    StrictMonoOn rectWellBarrierWidth (Ioi (1 / 2 : ℝ)) := by
  intro x hx y _ hxy
  rw [rectWellBarrierWidth_def, rectWellBarrierWidth_def]
  have hx0 : 0 < 2 * x := by linarith [mem_Ioi.mp hx]
  have hinv : 1 / Real.sqrt (2 * y) < 1 / Real.sqrt (2 * x) :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hx0) (Real.sqrt_lt_sqrt hx0.le (by linarith))
  exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos

/-- Strict monotonicity of the zero-energy barrier height `V₀(a)` on `(0, π)`. -/
theorem strictMonoOn_rectWellBarrierHeight :
    StrictMonoOn rectWellBarrierHeight (Ioo 0 Real.pi) := by
  intro x hx y hy hxy
  rw [rectWellBarrierHeight_def, rectWellBarrierHeight_def]
  have hpx : 0 < Real.pi - x := by linarith [hx.2]
  have hpy : 0 < Real.pi - y := by linarith [hy.2]
  have hsq : (Real.pi - y) ^ 2 < (Real.pi - x) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  exact div_lt_div_of_pos_left (sq_pos_of_pos Real.pi_pos) (by positivity) (by linarith)

/-- As the barrier height `V₀ → ∞`, the zero-energy barrier width `a(V₀)` approaches `π`. -/
theorem tendsto_rectWellBarrierWidth_atTop :
    Tendsto rectWellBarrierWidth atTop (𝓝 Real.pi) := by
  rw [show rectWellBarrierWidth = fun V₀ ↦ Real.pi * (1 - 1 / Real.sqrt (2 * V₀)) from
    funext rectWellBarrierWidth_def]
  have hsq : Tendsto (fun V₀ : ℝ ↦ Real.sqrt (2 * V₀)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨(max b 0) ^ 2 / 2, fun x hx ↦
      calc b ≤ max b 0 := le_max_left _ _
        _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
        _ ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt (by linarith)⟩
  have hsub : Tendsto (fun V₀ : ℝ ↦ 1 - 1 / Real.sqrt (2 * V₀)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsq)
  simpa using hsub.const_mul Real.pi

/-- As the barrier width `a → π⁻`, the zero-energy barrier height `V₀(a)` diverges to `+∞`. -/
theorem tendsto_rectWellBarrierHeight_nhdsWithin_pi :
    Tendsto rectWellBarrierHeight (𝓝[<] Real.pi) atTop := by
  rw [show rectWellBarrierHeight = fun a ↦ Real.pi ^ 2 / (2 * (Real.pi - a) ^ 2) from
    funext rectWellBarrierHeight_def]
  have hsub : Tendsto (fun a : ℝ ↦ Real.pi - a) (𝓝[<] Real.pi) (𝓝 0) := by
    have h0 : Tendsto (fun a : ℝ ↦ Real.pi - a) (𝓝 Real.pi) (𝓝 (Real.pi - Real.pi)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun a : ℝ ↦ 2 * (Real.pi - a) ^ 2) (𝓝[<] Real.pi) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (hsub.pow 2).const_mul 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with a ha
    have : 0 < Real.pi - a := sub_pos.mpr (mem_Iio.mp ha)
    exact mem_Ioi.mpr (by positivity)
  have hmul : Tendsto (fun a : ℝ ↦ Real.pi ^ 2 * (2 * (Real.pi - a) ^ 2)⁻¹)
      (𝓝[<] Real.pi) atTop :=
    Filter.Tendsto.const_mul_atTop (sq_pos_of_pos Real.pi_pos) (tendsto_inv_nhdsGT_zero.comp hden)
  simpa [div_eq_mul_inv] using hmul

/-! ### Part 4: Zero-energy ground state and Picone minimality (Eqs. (24), (27)) -/

/-- The zero-energy ground state coincides with the tunneling trial wavefunction at
wavenumber `k = π / (π - a)`, decay rate `K = 0`, and equal amplitudes `α = β`. -/
theorem rectWellGroundState_eq_evenTrial (a β : ℝ) :
    rectWellGroundState a β = rectWellEvenTrial a (Real.pi / (Real.pi - a)) 0 β β := by
  funext x
  simp only [rectWellGroundState_apply, rectWellEvenTrial_apply, zero_mul, Real.cosh_zero,
    mul_one]
  congr 1
  · ring_nf
  · congr 1; ring_nf

/-- Even symmetry of the zero-energy ground state about `π / 2`. -/
theorem rectWellGroundState_even {a : ℝ} (ha0 : 0 < a) (β x : ℝ) :
    rectWellGroundState a β (Real.pi - x) = rectWellGroundState a β x := by
  rw [rectWellGroundState_eq_evenTrial]
  exact rectWellEvenTrial_even ha0 _ _ _ _ x

/-- Dirichlet boundary conditions at `0` and `π` for the zero-energy ground state. -/
theorem rectWellGroundState_dirichlet {a : ℝ} (ha0 : 0 < a) (hapi : a < Real.pi) (β : ℝ) :
    rectWellGroundState a β 0 = 0 ∧ rectWellGroundState a β Real.pi = 0 := by
  rw [rectWellGroundState_eq_evenTrial]
  exact rectWellEvenTrial_dirichlet ha0 hapi _ _ _ _

/-- Strict positivity (nodelessness) of the zero-energy ground state on `(0, π)` for `β > 0`. -/
theorem rectWellGroundState_pos {a β x : ℝ} (ha0 : 0 < a) (hapi : a < Real.pi)
    (hβ : 0 < β) (hx0 : 0 < x) (hxpi : x < Real.pi) :
    0 < rectWellGroundState a β x := by
  have hpa : 0 < Real.pi - a := by linarith
  simp only [rectWellGroundState_apply]
  split_ifs with h1 h2
  · refine mul_pos hβ (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    rw [div_lt_iff₀ hpa]; nlinarith [Real.pi_pos]
  · exact hβ
  · have hpx : 0 < Real.pi - x := by linarith
    refine mul_pos hβ (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    rw [div_lt_iff₀ hpa]; nlinarith [Real.pi_pos]

/-- The zero-energy ground state is constant with value `β` across the central barrier. -/
theorem rectWellGroundState_eq_const_on_barrier {a β x : ℝ}
    (hx : x ∈ Icc ((Real.pi - a) / 2) ((Real.pi + a) / 2)) :
    rectWellGroundState a β x = β := by
  simp [rectWellGroundState_apply, not_lt.mpr hx.1, hx.2]

/-- Global `C¹` regularity of the zero-energy ground state on `ℝ`. -/
theorem rectWellGroundState_contDiff_one {a : ℝ} (ha0 : 0 < a) (hapi : a < Real.pi) (β : ℝ) :
    ContDiff ℝ 1 (rectWellGroundState a β) := by
  rw [rectWellGroundState_eq_evenTrial, rectWellEvenTrial_contDiff_one_iff ha0]
  have hpa : Real.pi - a ≠ 0 := by linarith
  rw [show Real.pi / (Real.pi - a) * ((Real.pi - a) / 2) = Real.pi / 2 by field_simp [hpa],
    Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp

/-- The zero-energy ground state solves the renormalized Schrödinger equation
`(-1/2 Δ + (V - V₀(a))) ψ = 0` on all three open subintervals of `(0, π)`. -/
theorem rectWellGroundState_solves_renormalized_eq {a β x : ℝ}
    (ha0 : 0 < a) (hapi : a < Real.pi)
    (hx : x ∈ Ioo 0 ((Real.pi - a) / 2) ∪ Ioo ((Real.pi - a) / 2) ((Real.pi + a) / 2) ∪
      Ioo ((Real.pi + a) / 2) Real.pi) :
    schrodingerOp (1 / 2)
      (fun y ↦ rectWellPotential a (rectWellBarrierHeight a) y - rectWellBarrierHeight a)
      (rectWellGroundState a β) x = 0 := by
  let V₀ := rectWellBarrierHeight a
  let k := Real.pi / (Real.pi - a)
  have hpa : Real.pi - a ≠ 0 := by linarith
  have hV₀ : k ^ 2 / 2 = V₀ := by
    simp only [V₀, k, rectWellBarrierHeight_def]
    field_simp [hpa]
  have hshift : schrodingerOp (1 / 2) (fun y ↦ rectWellPotential a V₀ y - V₀)
      (rectWellGroundState a β) x =
      schrodingerOp (1 / 2) (rectWellPotential a V₀) (rectWellGroundState a β) x -
        V₀ * rectWellGroundState a β x := by
    simp only [schrodingerOp_apply]; ring
  rw [hshift, rectWellGroundState_eq_evenTrial]
  rcases hx with (hxL | hxM) | hxR
  · rw [rectWellEvenTrial_left_ode hxL, hV₀, sub_self]
  · rw [rectWellEvenTrial_barrier_ode hxM]; ring
  · rw [rectWellEvenTrial_right_ode ha0 hxR, hV₀, sub_self]

/-- Characterization of the zero-energy transition curve: for `0 < a < π`, `0 < V₀`, and
`k = √(2 V₀)`, there exists a strictly positive (`> 0` on `(0, π)`) `C¹` matched trial state
with `K = 0` if and only if `V₀ = rectWellBarrierHeight a`. -/
theorem nodeless_zero_energy_iff_barrierHeight {a V₀ k : ℝ}
    (ha0 : 0 < a) (hapi : a < Real.pi) (hV₀ : 0 < V₀) (hk : k = Real.sqrt (2 * V₀)) :
    (∃ α β : ℝ, ContDiff ℝ 1 (rectWellEvenTrial a k 0 α β) ∧
        ∀ x ∈ Ioo 0 Real.pi, 0 < rectWellEvenTrial a k 0 α β x) ↔
      V₀ = rectWellBarrierHeight a := by
  have hpa : 0 < Real.pi - a := by linarith
  have hk_pos : 0 < k := by rw [hk]; exact Real.sqrt_pos.mpr (by linarith)
  constructor
  · rintro ⟨α, β, hcd, hpos⟩
    have hβ_pos : 0 < β := by
      have hmid := hpos (Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
      simpa [rectWellEvenTrial_apply, show ¬ Real.pi / 2 < (Real.pi - a) / 2 by linarith,
        show Real.pi / 2 ≤ (Real.pi + a) / 2 by linarith] using hmid
    rcases (rectWellEvenTrial_contDiff_one_iff ha0).mp hcd with ⟨hval, hder⟩
    simp only [zero_mul, zero_div, Real.cosh_zero, mul_one, Real.sinh_zero, mul_zero] at hval hder
    have hα_ne : α ≠ 0 := fun hα0 ↦ by rw [hα0, zero_mul] at hval; linarith
    have hcos0 : Real.cos (k * ((Real.pi - a) / 2)) = 0 :=
      (mul_eq_zero.mp hder).resolve_left (mul_ne_zero hα_ne hk_pos.ne')
    let θ := k * ((Real.pi - a) / 2)
    have hθ_pos : 0 < θ := by positivity
    have hθ_eq : θ = Real.pi / 2 := by
      rcases lt_trichotomy θ (Real.pi / 2) with hlt | heq | hgt
      · exfalso
        have : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
        linarith
      · exact heq
      · exfalso
        rcases lt_trichotomy θ Real.pi with hlt' | heq' | hgt'
        · have : Real.cos θ < 0 :=
            Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])
          linarith
        · change Real.cos θ = 0 at hcos0
          rw [heq', Real.cos_pi] at hcos0
          norm_num at hcos0
        · let x₀ := Real.pi / k
          have hx₀_lt : x₀ < (Real.pi - a) / 2 :=
            (div_lt_iff₀ hk_pos).mpr (by rw [mul_comm]; exact hgt')
          have hnode := hpos x₀ ⟨div_pos Real.pi_pos hk_pos, by linarith⟩
          simp only [rectWellEvenTrial_apply, hx₀_lt, ↓reduceIte] at hnode
          rw [show k * x₀ = Real.pi from mul_div_cancel₀ Real.pi hk_pos.ne',
            Real.sin_pi, mul_zero] at hnode
          exact lt_irrefl 0 hnode
    have hk_eq : k = Real.pi / (Real.pi - a) := by
      field_simp [hpa.ne']; linarith [show k * ((Real.pi - a) / 2) = Real.pi / 2 from hθ_eq]
    have hsq : 2 * V₀ = (Real.pi / (Real.pi - a)) ^ 2 := by
      rw [← Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * V₀), ← hk, hk_eq]
    rw [rectWellBarrierHeight_def]
    field_simp [hpa.ne'] at hsq ⊢; linarith
  · intro hVeq
    have hk_eq : k = Real.pi / (Real.pi - a) := by
      rw [hk, hVeq, rectWellBarrierHeight_def]
      rw [show 2 * (Real.pi ^ 2 / (2 * (Real.pi - a) ^ 2)) = (Real.pi / (Real.pi - a)) ^ 2 by
        field_simp [hpa.ne'], Real.sqrt_sq (by positivity)]
    refine ⟨1, 1, ?_, fun x hx ↦ ?_⟩
    · rw [hk_eq, ← rectWellGroundState_eq_evenTrial]
      exact rectWellGroundState_contDiff_one ha0 hapi 1
    · rw [hk_eq, ← rectWellGroundState_eq_evenTrial]
      exact rectWellGroundState_pos ha0 hapi zero_lt_one hx.1 hx.2

/-! ### Private Picone identity and 3-interval Rayleigh splitting helpers -/

private lemma hasDerivAt_picone_term {ω : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x : ℝ} (hsin : Real.sin (ω * x) ≠ 0) :
    HasDerivAt
      (fun y ↦ (1 / 2 : ℝ) * (ω * Real.cos (ω * y) / Real.sin (ω * y)) * (φ y) ^ 2)
      ((1 / 2 : ℝ) * (deriv φ x) ^ 2 - (ω ^ 2 / 2) * (φ x) ^ 2 -
        (1 / 2 : ℝ) * (deriv φ x - (ω * Real.cos (ω * x) / Real.sin (ω * x)) * φ x) ^ 2) x := by
  have hcos2 : Real.cos (ω * x) ^ 2 = 1 - Real.sin (ω * x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (ω * x)]
  have hq : HasDerivAt (fun y ↦ ω * Real.cos (ω * y) / Real.sin (ω * y))
      (-(ω ^ 2) / (Real.sin (ω * x)) ^ 2) x := by
    have h1 := (((hasDerivAt_id' x).const_mul ω).cos).const_mul ω
    have h2 := ((hasDerivAt_id' x).const_mul ω).sin
    convert h1.div h2 hsin using 1
    field_simp [hsin]
    linear_combination ω ^ 2 * hcos2
  have hφd : HasDerivAt φ (deriv φ x) x := ((hφ.differentiable one_ne_zero) x).hasDerivAt
  have hφ2 : HasDerivAt (fun y ↦ (φ y) ^ 2) (2 * φ x * deriv φ x) x := by
    have hmul := hφd.mul hφd
    simp only [← sq] at hmul
    convert hmul using 1
    ring
  convert (hq.const_mul (1 / 2 : ℝ)).mul hφ2 using 1
  field_simp [hsin]
  linear_combination -ω ^ 2 * (φ x) ^ 2 * hcos2

private lemma left_well_picone_identity {ω c₁ ε : ℝ} (hω : 0 < ω) (hc : ω * c₁ = Real.pi / 2)
    (hε0 : 0 < ε) (hεc : ε ≤ c₁) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in ε..c₁, ((1 / 2 : ℝ) * (deriv φ x) ^ 2 - (ω ^ 2 / 2) * (φ x) ^ 2) =
      (∫ x in ε..c₁, (1 / 2 : ℝ) *
        (deriv φ x - (ω * Real.cos (ω * x) / Real.sin (ω * x)) * φ x) ^ 2) -
      (1 / 2 : ℝ) * (ω * Real.cos (ω * ε) / Real.sin (ω * ε)) * (φ ε) ^ 2 := by
  have hsin_ne : ∀ x ∈ uIcc ε c₁, Real.sin (ω * x) ≠ 0 := by
    intro x hx
    rw [uIcc_of_le hεc] at hx
    exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hx.1])
      (by nlinarith [hx.2, Real.pi_pos])).ne'
  let g : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (deriv φ x) ^ 2 - (ω ^ 2 / 2) * (φ x) ^ 2
  let r : ℝ → ℝ := fun x ↦
    (1 / 2 : ℝ) * (deriv φ x - (ω * Real.cos (ω * x) / Real.sin (ω * x)) * φ x) ^ 2
  have hφ_cont : Continuous φ := hφ.continuous
  have hdφ_cont : Continuous (deriv φ) := (contDiff_one_iff_deriv.mp hφ).2
  have hg_int : IntervalIntegrable g volume ε c₁ :=
    Continuous.intervalIntegrable (by fun_prop) ε c₁
  have hr_int : IntervalIntegrable r volume ε c₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.pow ?_ 2)
    refine hdφ_cont.continuousOn.sub (ContinuousOn.mul ?_ hφ_cont.continuousOn)
    refine ContinuousOn.div ?_ ?_ hsin_ne
    · exact (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hftc : ∫ x in ε..c₁, (g x - r x) =
      (1 / 2 : ℝ) * (ω * Real.cos (ω * c₁) / Real.sin (ω * c₁)) * (φ c₁) ^ 2 -
      (1 / 2 : ℝ) * (ω * Real.cos (ω * ε) / Real.sin (ω * ε)) * (φ ε) ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y ↦ (1 / 2 : ℝ) * (ω * Real.cos (ω * y) / Real.sin (ω * y)) * (φ y) ^ 2)
      (fun x hx ↦ hasDerivAt_picone_term hφ (hsin_ne x hx)) (hg_int.sub hr_int)
  rw [hc, Real.cos_pi_div_two] at hftc
  simp only [mul_zero, zero_div, zero_mul, zero_sub] at hftc
  rw [intervalIntegral.integral_sub hg_int hr_int] at hftc
  linarith

private lemma tendsto_picone_boundary_zero {ω : ℝ} (hω : 0 < ω) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0) :
    Tendsto
      (fun ε ↦ -((1 / 2 : ℝ) * (ω * Real.cos (ω * ε) / Real.sin (ω * ε)) * (φ ε) ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
  have hsin_slope : Tendsto (fun ε : ℝ ↦ Real.sin (ω * ε) / ε) (𝓝[>] 0) (𝓝 ω) := by
    have h0 : HasDerivAt (fun y : ℝ ↦ Real.sin (ω * y)) ω 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ω).sin
    simpa [slope_def_field, div_eq_inv_mul] using h0.tendsto_slope_zero_right
  have hinv_sin : Tendsto (fun ε : ℝ ↦ ε / Real.sin (ω * ε)) (𝓝[>] 0) (𝓝 (ω⁻¹)) := by
    simpa [inv_div] using hsin_slope.inv₀ hω.ne'
  have hφ_slope : Tendsto (fun ε : ℝ ↦ φ ε / ε) (𝓝[>] 0) (𝓝 (deriv φ 0)) := by
    have h0 : HasDerivAt φ (deriv φ 0) 0 := ((hφ.differentiable one_ne_zero) 0).hasDerivAt
    simpa [slope_def_field, hφ0, div_eq_inv_mul] using h0.tendsto_slope_zero_right
  have hφ_zero : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have hc0 : Tendsto φ (𝓝 0) (𝓝 (φ 0)) := hφ.continuous.continuousAt.tendsto
    rw [hφ0] at hc0
    exact hc0.mono_left nhdsWithin_le_nhds
  have hcos : Tendsto (fun ε : ℝ ↦ ω * Real.cos (ω * ε)) (𝓝[>] 0) (𝓝 ω) := by
    have hc : Tendsto (fun ε : ℝ ↦ ω * Real.cos (ω * ε)) (𝓝 0) (𝓝 (ω * Real.cos (ω * 0))) :=
      Continuous.tendsto (by fun_prop) 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto
      (fun ε : ℝ ↦ -(1 / 2 : ℝ) * (ω * Real.cos (ω * ε)) *
        (ε / Real.sin (ω * ε)) * (φ ε / ε) * φ ε)
      (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ) * ω * ω⁻¹ * deriv φ 0 * 0)) :=
    (((tendsto_const_nhds.mul hcos).mul hinv_sin).mul hφ_slope).mul hφ_zero
  simp only [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_ne : ε ≠ 0 := (mem_Ioi.mp hε).ne'
  field_simp [hε_ne]

private lemma tendsto_integral_left_zero {g : ℝ → ℝ} (hg : Continuous g) (c₁ : ℝ) :
    Tendsto (fun ε ↦ ∫ x in ε..c₁, g x) (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..c₁, g x)) := by
  have hsym : (fun ε ↦ ∫ x in ε..c₁, g x) = fun ε ↦ -(∫ x in c₁..ε, g x) :=
    funext fun ε ↦ intervalIntegral.integral_symm c₁ ε
  have hcont : Continuous (fun ε ↦ ∫ x in ε..c₁, g x) := by
    rw [hsym]
    exact (intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) c₁).neg
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma left_well_rayleigh_nonneg {ω c₁ : ℝ} (hω : 0 < ω) (hc : ω * c₁ = Real.pi / 2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0) :
    0 ≤ ∫ x in (0 : ℝ)..c₁, ((1 / 2 : ℝ) * (deriv φ x) ^ 2 - (ω ^ 2 / 2) * (φ x) ^ 2) := by
  have hc_pos : 0 < c₁ := by nlinarith [Real.pi_pos]
  have hφ_cont : Continuous φ := hφ.continuous
  have hdφ_cont : Continuous (deriv φ) := (contDiff_one_iff_deriv.mp hφ).2
  have hlhs := tendsto_integral_left_zero (g := fun x ↦
    (1 / 2 : ℝ) * (deriv φ x) ^ 2 - (ω ^ 2 / 2) * (φ x) ^ 2) (by fun_prop) c₁
  refine le_of_tendsto_of_tendsto (tendsto_picone_boundary_zero hω hφ hφ0) hlhs ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hc_pos), self_mem_nhdsWithin] with ε hεc hε0
  rw [left_well_picone_identity hω hc (mem_Ioi.mp hε0) (mem_Iio.mp hεc).le hφ]
  have hrem_nonneg : 0 ≤ ∫ x in ε..c₁, (1 / 2 : ℝ) *
      (deriv φ x - (ω * Real.cos (ω * x) / Real.sin (ω * x)) * φ x) ^ 2 :=
    intervalIntegral.integral_nonneg (mem_Iio.mp hεc).le fun x _ ↦ by positivity
  linarith

private lemma rayleigh_split {a : ℝ} (ha0 : 0 < a) (hapi : a < Real.pi)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in (0 : ℝ)..Real.pi,
      ((1 / 2 : ℝ) * (deriv φ x) ^ 2 +
        (rectWellPotential a (rectWellBarrierHeight a) x - rectWellBarrierHeight a) *
          (φ x) ^ 2) =
    (∫ x in (0 : ℝ)..((Real.pi - a) / 2),
      ((1 / 2 : ℝ) * (deriv φ x) ^ 2 -
        ((Real.pi / (Real.pi - a)) ^ 2 / 2) * (φ x) ^ 2)) +
    (∫ x in ((Real.pi - a) / 2)..((Real.pi + a) / 2), (1 / 2 : ℝ) * (deriv φ x) ^ 2) +
    (∫ y in (0 : ℝ)..((Real.pi - a) / 2),
      ((1 / 2 : ℝ) * (deriv (fun t ↦ φ (Real.pi - t)) y) ^ 2 -
        ((Real.pi / (Real.pi - a)) ^ 2 / 2) * (φ (Real.pi - y)) ^ 2)) := by
  let V₀ := rectWellBarrierHeight a
  let ω := Real.pi / (Real.pi - a)
  let c₁ := (Real.pi - a) / 2
  let c₂ := (Real.pi + a) / 2
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; linarith
  have hc₁₂ : c₁ < c₂ := by dsimp only [c₁, c₂]; linarith
  have hc₂_lt : c₂ < Real.pi := by dsimp only [c₂]; linarith
  have hpa : Real.pi - a ≠ 0 := by linarith
  have hV₀ : V₀ = ω ^ 2 / 2 := by
    simp only [V₀, ω, rectWellBarrierHeight_def]
    field_simp [hpa]
  let F : ℝ → ℝ := fun x ↦
    (1 / 2 : ℝ) * (deriv φ x) ^ 2 + (rectWellPotential a V₀ x - V₀) * (φ x) ^ 2
  let FL : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (deriv φ x) ^ 2 - (ω ^ 2 / 2) * (φ x) ^ 2
  let FM : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (deriv φ x) ^ 2
  have hφ_cont : Continuous φ := hφ.continuous
  have hdφ_cont : Continuous (deriv φ) := (contDiff_one_iff_deriv.mp hφ).2
  have hFL_int : ∀ u v, IntervalIntegrable FL volume u v :=
    fun u v ↦ Continuous.intervalIntegrable (by fun_prop) u v
  have hFM_int : ∀ u v, IntervalIntegrable FM volume u v :=
    fun u v ↦ Continuous.intervalIntegrable (by fun_prop) u v
  have hF_L_ae : ∀ᵐ x ∂volume, x ∈ uIoc 0 c₁ → F x = FL x := by
    have hne : ∀ᵐ x ∂volume, x ≠ c₁ := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hx hmem
    rw [uIoc_of_le hc₁_pos.le] at hmem
    have hlt : x < c₁ := lt_of_le_of_ne hmem.2 hx
    simp only [F, FL, rectWellPotential_apply, hV₀]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr hlt))]; ring
  have hF_M_eq : EqOn F FM (uIoc c₁ c₂) := by
    intro x hx
    rw [uIoc_of_le hc₁₂.le] at hx
    simp only [F, FM, rectWellPotential_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx.1.le, hx.2⟩ h)]; ring
  have hF_R_eq : EqOn F FL (uIoc c₂ Real.pi) := by
    intro x hx
    rw [uIoc_of_le hc₂_lt.le] at hx
    simp only [F, FL, rectWellPotential_apply, hV₀]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_le.mpr hx.1))]; ring
  have hInt1 : IntervalIntegrable F volume 0 c₁ :=
    (hFL_int 0 c₁).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (hF_L_ae.mono fun x hx hmem ↦ (hx hmem).symm))
  have hInt2 : IntervalIntegrable F volume c₁ c₂ :=
    (hFM_int c₁ c₂).congr fun x hx ↦ (hF_M_eq hx).symm
  have hInt3 : IntervalIntegrable F volume c₂ Real.pi :=
    (hFL_int c₂ Real.pi).congr fun x hx ↦ (hF_R_eq hx).symm
  have hsplit : ∫ x in (0 : ℝ)..Real.pi, F x =
      (∫ x in (0 : ℝ)..c₁, F x) + (∫ x in c₁..c₂, F x) + (∫ x in c₂..Real.pi, F x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2,
        intervalIntegral.integral_add_adjacent_intervals (hInt1.trans hInt2) hInt3]
  have hI1 : ∫ x in (0 : ℝ)..c₁, F x = ∫ x in (0 : ℝ)..c₁, FL x :=
    intervalIntegral.integral_congr_ae hF_L_ae
  have hI2 : ∫ x in c₁..c₂, F x = ∫ x in c₁..c₂, FM x :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ hF_M_eq hx)
  have hI3 : ∫ x in c₂..Real.pi, F x = ∫ y in (0 : ℝ)..c₁,
      ((1 / 2 : ℝ) * (deriv (fun t ↦ φ (Real.pi - t)) y) ^ 2 -
        (ω ^ 2 / 2) * (φ (Real.pi - y)) ^ 2) := by
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ hF_R_eq hx)]
    have hcomp := intervalIntegral.integral_comp_sub_left FL Real.pi (a := (0 : ℝ)) (b := c₁)
    rw [show Real.pi - c₁ = c₂ by dsimp only [c₁, c₂]; ring, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hdψ : deriv (fun t ↦ φ (Real.pi - t)) y = -deriv φ (Real.pi - y) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi - t) (-1) y := (hasDerivAt_id' y).const_sub Real.pi
      have h2 : HasDerivAt φ (deriv φ (Real.pi - y)) (Real.pi - y) :=
        ((hφ.differentiable one_ne_zero) (Real.pi - y)).hasDerivAt
      change deriv (φ ∘ fun t : ℝ ↦ Real.pi - t) y = _
      rw [(h2.comp y h1).deriv]
      ring
    simp only [FL, hdψ, neg_sq]
  change ∫ x in (0 : ℝ)..Real.pi, F x = _
  rw [hsplit, hI1, hI2, hI3]

/-- Strict ground-state minimality via the Picone identity: for `0 < a < π` and
`V₀ = rectWellBarrierHeight a`, the renormalized Rayleigh energy functional
`∫₀^π ((1/2) φ'(x)² + (V(x) - V₀) φ(x)²) dx` is non-negative for every `C¹` test function `φ`
satisfying Dirichlet boundary conditions `φ(0) = φ(π) = 0`. -/
theorem rectWell_renormalized_rayleigh_nonneg {a : ℝ} (ha0 : 0 < a) (hapi : a < Real.pi)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0) (hφpi : φ Real.pi = 0) :
    0 ≤ ∫ x in (0 : ℝ)..Real.pi,
      ((1 / 2 : ℝ) * (deriv φ x) ^ 2 +
        (rectWellPotential a (rectWellBarrierHeight a) x - rectWellBarrierHeight a) *
          (φ x) ^ 2) := by
  rw [rayleigh_split ha0 hapi hφ]
  have hpa : 0 < Real.pi - a := by linarith
  have hω : 0 < Real.pi / (Real.pi - a) := div_pos Real.pi_pos hpa
  have hωc : (Real.pi / (Real.pi - a)) * ((Real.pi - a) / 2) = Real.pi / 2 := by
    field_simp [hpa.ne']
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..((Real.pi - a) / 2),
      ((1 / 2 : ℝ) * (deriv φ x) ^ 2 - ((Real.pi / (Real.pi - a)) ^ 2 / 2) * (φ x) ^ 2) :=
    left_well_rayleigh_nonneg hω hωc hφ hφ0
  have h2 : 0 ≤ ∫ x in ((Real.pi - a) / 2)..((Real.pi + a) / 2),
      (1 / 2 : ℝ) * (deriv φ x) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ by positivity
  have hψ : ContDiff ℝ 1 (fun t ↦ φ (Real.pi - t)) := hφ.comp (contDiff_const.sub contDiff_id)
  have h3 : 0 ≤ ∫ y in (0 : ℝ)..((Real.pi - a) / 2),
      ((1 / 2 : ℝ) * (deriv (fun t ↦ φ (Real.pi - t)) y) ^ 2 -
        ((Real.pi / (Real.pi - a)) ^ 2 / 2) * (φ (Real.pi - y)) ^ 2) :=
    left_well_rayleigh_nonneg hω hωc hψ (by simp [hφpi])
  linarith

/-- The zero-energy ground state attains the exact minimum value `0` of the renormalized
Rayleigh energy functional. -/
theorem rectWell_renormalized_rayleigh_groundState_eq_zero {a : ℝ}
    (ha0 : 0 < a) (hapi : a < Real.pi) (β : ℝ) :
    ∫ x in (0 : ℝ)..Real.pi,
      ((1 / 2 : ℝ) * (deriv (rectWellGroundState a β) x) ^ 2 +
        (rectWellPotential a (rectWellBarrierHeight a) x - rectWellBarrierHeight a) *
          (rectWellGroundState a β x) ^ 2) = 0 := by
  let φ := rectWellGroundState a β
  let ω := Real.pi / (Real.pi - a)
  let c₁ := (Real.pi - a) / 2
  let c₂ := (Real.pi + a) / 2
  have hpa : 0 < Real.pi - a := by linarith
  have hω : 0 < ω := div_pos Real.pi_pos hpa
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; linarith
  have hc₁₂ : c₁ < c₂ := by dsimp only [c₁, c₂]; linarith
  have hωc : ω * c₁ = Real.pi / 2 := by dsimp only [ω, c₁]; field_simp [hpa.ne']
  have hφ : ContDiff ℝ 1 φ := rectWellGroundState_contDiff_one ha0 hapi β
  have hφ0 : φ 0 = 0 := (rectWellGroundState_dirichlet ha0 hapi β).1
  rw [rayleigh_split ha0 hapi hφ]
  have hleft : ∫ x in (0 : ℝ)..c₁,
      ((1 / 2 : ℝ) * (deriv φ x) ^ 2 - (ω ^ 2 / 2) * (φ x) ^ 2) = 0 := by
    have hφ_cont : Continuous φ := hφ.continuous
    have hdφ_cont : Continuous (deriv φ) := (contDiff_one_iff_deriv.mp hφ).2
    have hlhs := tendsto_integral_left_zero (g := fun x ↦
      (1 / 2 : ℝ) * (deriv φ x) ^ 2 - (ω ^ 2 / 2) * (φ x) ^ 2) (by fun_prop) c₁
    have hev : (fun ε ↦ ∫ x in ε..c₁,
          ((1 / 2 : ℝ) * (deriv φ x) ^ 2 - (ω ^ 2 / 2) * (φ x) ^ 2)) =ᶠ[𝓝[>] 0]
        fun ε ↦ -((1 / 2 : ℝ) * (ω * Real.cos (ω * ε) / Real.sin (ω * ε)) * (φ ε) ^ 2) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hc₁_pos), self_mem_nhdsWithin] with
        ε hεc hε0
      have hε0' : 0 < ε := mem_Ioi.mp hε0
      have hεc' : ε < c₁ := mem_Iio.mp hεc
      rw [left_well_picone_identity hω hωc hε0' hεc'.le hφ]
      have hrem : ∫ x in ε..c₁, (1 / 2 : ℝ) *
          (deriv φ x - (ω * Real.cos (ω * x) / Real.sin (ω * x)) * φ x) ^ 2 = 0 := by
        have hzero_ae : ∀ᵐ x ∂volume, x ∈ uIoc ε c₁ →
            (1 / 2 : ℝ) *
              (deriv φ x - (ω * Real.cos (ω * x) / Real.sin (ω * x)) * φ x) ^ 2 = 0 := by
          have hne : ∀ᵐ x ∂volume, x ≠ c₁ := ae_iff.mpr (by simp)
          filter_upwards [hne] with x hx hmem
          rw [uIoc_of_le hεc'.le] at hmem
          have hlt : x < c₁ := lt_of_le_of_ne hmem.2 hx
          have hsin_ne : Real.sin (ω * x) ≠ 0 :=
            (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω (hε0'.trans hmem.1))
              (by nlinarith [hlt, Real.pi_pos])).ne'
          have hφx : φ x = β * Real.sin (ω * x) := by
            change rectWellGroundState a β x = _
            rw [rectWellGroundState_eq_evenTrial, rectWellEvenTrial_apply]
            exact ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)
          have hdφx : deriv φ x = β * ω * Real.cos (ω * x) := by
            have heq : φ =ᶠ[𝓝 x] fun y ↦ β * Real.sin (ω * y) := by
              filter_upwards [Iio_mem_nhds hlt] with y hy
              change rectWellGroundState a β y = _
              rw [rectWellGroundState_eq_evenTrial, rectWellEvenTrial_apply]
              exact ite_eq_left_iff.mpr (fun h ↦ absurd (mem_Iio.mp hy) h)
            rw [heq.deriv_eq, (hasDerivAt_sin_mul ω β x).deriv]
          rw [hφx, hdφx]
          have hcancel : β * ω * Real.cos (ω * x) -
              ω * Real.cos (ω * x) / Real.sin (ω * x) * (β * Real.sin (ω * x)) = 0 := by
            field_simp [hsin_ne]; ring
          rw [hcancel]; ring
        rw [intervalIntegral.integral_congr_ae hzero_ae, intervalIntegral.integral_zero]
      rw [hrem, zero_sub]
    exact tendsto_nhds_unique hlhs ((tendsto_picone_boundary_zero hω hφ hφ0).congr' hev.symm)
  have hmid : ∫ x in c₁..c₂, (1 / 2 : ℝ) * (deriv φ x) ^ 2 = 0 := by
    have hzero_ae : ∀ᵐ x ∂volume, x ∈ uIoc c₁ c₂ → (1 / 2 : ℝ) * (deriv φ x) ^ 2 = 0 := by
      have hne : ∀ᵐ x ∂volume, x ≠ c₂ := ae_iff.mpr (by simp)
      filter_upwards [hne] with x hx hmem
      rw [uIoc_of_le hc₁₂.le] at hmem
      have hlt : x < c₂ := lt_of_le_of_ne hmem.2 hx
      have heq : φ =ᶠ[𝓝 x] fun _ ↦ β := by
        filter_upwards [Ioo_mem_nhds hmem.1 hlt] with y hy
        exact rectWellGroundState_eq_const_on_barrier ⟨hy.1.le, hy.2.le⟩
      rw [heq.deriv_eq]; simp
    rw [intervalIntegral.integral_congr_ae hzero_ae, intervalIntegral.integral_zero]
  have heven : ∀ y, φ (Real.pi - y) = φ y := rectWellGroundState_even ha0 β
  have hright : ∫ y in (0 : ℝ)..c₁,
      ((1 / 2 : ℝ) * (deriv (fun t ↦ φ (Real.pi - t)) y) ^ 2 -
        (ω ^ 2 / 2) * (φ (Real.pi - y)) ^ 2) = 0 := by
    simp only [heven]
    exact hleft
  change (∫ x in (0 : ℝ)..c₁, _) + (∫ x in c₁..c₂, _) + (∫ y in (0 : ℝ)..c₁, _) = 0
  rw [hleft, hmid, hright]; ring

end Papers.arxiv_2104_11905
