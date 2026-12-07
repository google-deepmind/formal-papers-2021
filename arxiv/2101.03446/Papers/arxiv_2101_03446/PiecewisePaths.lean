module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.PreliminaryInequalities

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise Linear Path Approximations and Pathwise Brownian Integrals (Section 3.2, Appendix E)

Formalizes the Section 3.2 pathwise piecewise linear path approximations and Brownian integral
identities:

* Integration-by-parts identity `intervalIntegral_iterated_eq_sub` for iterated integrals on
  `[s, t]`.
* Two-piece linear path (`twoPiecePath`) with exact endpoint increment, repaired single integral
  (`1/2 * (t - s) b + 1/2 * (t - a) c`), explicit iterated integral (`linear` in `(b, c)`,
  `quadratic` in `a`), and uniform norm bound on `a ∈ (s, t)`.
* Pathwise integrals `H_{s,t}`, `K_{s,t}`, `M_{s,t}`, `N_{s,t}` (`brownianH`, `brownianK`,
  `brownianM`, `brownianN`), exact identities `eq:k_st_ident_1` and `eq:k_st_ident_2`, and
  Appendix E neighboring-interval combining formulas.
* Repaired three-piece piecewise-linear path with vertical jumps (`shiftedPiecewisePath`, adding
  `+ W s` on `(s, t)`), matching `W_{s,t}`, `∫ W_{s,r} dr`, and `∫ ∫ W_{s,r₂} dr₂ dr₁`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section IteratedIntegralHelper

/-- Integration-by-parts reduction for iterated integrals on `[s, t]`:
`∫ r₁ in s..t, ∫ r₂ in s..r₁, g r₂ = (t - s) • (∫ r in s..t, g r) - ∫ r in s..t, (r - s) • g r`.
-/
lemma intervalIntegral_iterated_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s t : ℝ} (hst : s ≤ t) {g : ℝ → E} (hg : ContinuousOn g (Icc s t)) :
    (∫ r₁ in s..t, ∫ r₂ in s..r₁, g r₂) =
      (t - s) • (∫ r in s..t, g r) - ∫ r in s..t, (r - s) • g r := by
  let gExt : ℝ → E := fun r ↦ g (projIcc s t hst r)
  have hgExt_cont : Continuous gExt :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r ↦ (projIcc s t hst r).2
  have hgExt_eq : EqOn gExt g (Icc s t) := fun r hr ↦ by
    simp [gExt, projIcc_of_mem hst hr]
  have h1 : ∀ r₁ ∈ Icc s t, ∫ r₂ in s..r₁, g r₂ = ∫ r₂ in s..r₁, gExt r₂ := by
    intro r₁ hr₁
    refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
    rw [uIcc_of_le hr₁.1] at hr₂
    exact (hgExt_eq ⟨hr₂.1, hr₂.2.trans hr₁.2⟩).symm
  have hL : ∫ r₁ in s..t, ∫ r₂ in s..r₁, g r₂ = ∫ r₁ in s..t, ∫ r₂ in s..r₁, gExt r₂ := by
    refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
    rw [uIcc_of_le hst] at hr₁
    exact h1 r₁ hr₁
  have hR1 : ∫ r in s..t, g r = ∫ r in s..t, gExt r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hst] at hr
    exact (hgExt_eq hr).symm
  have hR2 : ∫ r in s..t, (r - s) • g r = ∫ r in s..t, (r - s) • gExt r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hst] at hr
    rw [hgExt_eq hr]
  let G : ℝ → E := fun r₁ ↦ ∫ r₂ in s..r₁, gExt r₂
  have hG_deriv : ∀ r₁ : ℝ, HasDerivAt G (gExt r₁) r₁ := fun r₁ ↦
    intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable _ _)
      (hgExt_cont.stronglyMeasurableAtFilter _ _) hgExt_cont.continuousAt
  have hprod_deriv : ∀ r₁ ∈ uIcc s t,
      HasDerivAt (fun r ↦ (r - s) • G r) ((r₁ - s) • gExt r₁ + (1 : ℝ) • G r₁) r₁ :=
    fun r₁ _ ↦ HasDerivAt.smul (HasDerivAt.sub_const s (hasDerivAt_id r₁)) (hG_deriv r₁)
  have hint_G : IntervalIntegrable G volume s t := by
    have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun r ↦ (hG_deriv r).continuousAt
    exact hG_cont.intervalIntegrable s t
  have hint_rg : IntervalIntegrable (fun r ↦ (r - s) • gExt r) volume s t :=
    (((continuous_id.sub continuous_const).smul hgExt_cont)).intervalIntegrable s t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv
    (by simpa using hint_rg.add hint_G)
  simp only [one_smul, sub_self, zero_smul, sub_zero] at hftc
  rw [intervalIntegral.integral_add hint_rg hint_G] at hftc
  have hG_t : G t = ∫ r in s..t, gExt r := rfl
  have hExt : (∫ r₁ in s..t, G r₁) =
      (t - s) • (∫ r in s..t, gExt r) - ∫ r in s..t, (r - s) • gExt r := by
    rw [← hG_t]
    exact eq_sub_of_add_eq' hftc
  calc
    (∫ r₁ in s..t, ∫ r₂ in s..r₁, g r₂)
        = ∫ r₁ in s..t, G r₁ := hL
    _ = (t - s) • (∫ r in s..t, gExt r) - ∫ r in s..t, (r - s) • gExt r := hExt
    _ = (t - s) • (∫ r in s..t, g r) - ∫ r in s..t, (r - s) • g r := by rw [← hR1, ← hR2]

end IteratedIntegralHelper

section TwoPiecePath

private lemma hasDerivAt_sub_pow (s : ℝ) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun x ↦ (x - s) ^ n) ((n : ℝ) * (r - s) ^ (n - 1)) r := by
  have h : HasDerivAt (fun x ↦ x - s) 1 r := HasDerivAt.sub_const s (hasDerivAt_id r)
  simpa using HasDerivAt.fun_pow h n

/-- Two-piece linear path on `[s, t]` through breakpoint `a ∈ (s, t)` with values `b` at `a`
and `c` at `t` (`Section 3.2`). -/
noncomputable def twoPiecePath {E : Type*} [SMul ℝ E] [Add E] [Sub E]
    (s a t : ℝ) (b c : E) (r : ℝ) : E :=
  if r ≤ a then ((r - s) / (a - s)) • b else b + ((r - a) / (t - a)) • (c - b)

lemma twoPiecePath_def {E : Type*} [SMul ℝ E] [Add E] [Sub E]
    (s a t : ℝ) (b c : E) (r : ℝ) :
    twoPiecePath s a t b c r =
      if r ≤ a then ((r - s) / (a - s)) • b else b + ((r - a) / (t - a)) • (c - b) :=
  rfl

lemma twoPiecePath_start {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s a t : ℝ} (hsa : s < a) (b c : E) :
    twoPiecePath s a t b c s = 0 := by
  simp [twoPiecePath, hsa.le]

lemma twoPiecePath_end {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s a t : ℝ} (hat : a < t) (b c : E) :
    twoPiecePath s a t b c t = c := by
  have hta : t - a ≠ 0 := sub_ne_zero.mpr hat.ne'
  simp [twoPiecePath, not_le_of_gt hat, div_self hta]

lemma twoPiecePath_sub_end {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s a t : ℝ} (hsa : s < a) (hat : a < t) (b c : E) :
    twoPiecePath s a t b c t - twoPiecePath s a t b c s = c := by
  rw [twoPiecePath_end hat b c, twoPiecePath_start hsa b c, sub_zero]

lemma continuousOn_twoPiecePath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s a t : ℝ} (hsa : s < a) (hat : a < t) (b c : E) :
    ContinuousOn (twoPiecePath s a t b c) (Icc s t) := by
  have h1 : Continuous (fun r ↦ ((r - s) / (a - s)) • b) := by fun_prop
  have h2 : Continuous (fun r ↦ b + ((r - a) / (t - a)) • (c - b)) := by fun_prop
  have hmatch : ∀ r, r = a → ((r - s) / (a - s)) • b = b + ((r - a) / (t - a)) • (c - b) := by
    intro r hr
    subst hr
    rw [div_self (sub_ne_zero.mpr hsa.ne'), one_smul, sub_self, zero_div, zero_smul, add_zero]
  have hcont : Continuous (twoPiecePath s a t b c) :=
    Continuous.if_le h1 h2 continuous_id continuous_const hmatch
  exact hcont.continuousOn

private lemma intervalIntegral_twoPiecePath_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s a t : ℝ} (hsa : s < a) (b c : E) :
    ∫ r in s..a, twoPiecePath s a t b c r = ((a - s) / 2) • b := by
  have hcongr : EqOn (twoPiecePath s a t b c) (fun r ↦ ((r - s) / (a - s)) • b) (uIcc s a) := by
    intro r hr
    rw [uIcc_of_le hsa.le] at hr
    simp [twoPiecePath, hr.2]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const]
  have hint : ∫ r in s..a, (r - s) / (a - s) = (a - s) / 2 := by
    have hne : a - s ≠ 0 := sub_ne_zero.mpr hsa.ne'
    have hderiv : ∀ r ∈ uIcc s a,
        HasDerivAt (fun x ↦ (x - s) ^ 2 / (2 * (a - s))) ((r - s) / (a - s)) r := by
      intro r _
      convert HasDerivAt.div_const (hasDerivAt_sub_pow s 2 r) (2 * (a - s)) using 1
      field_simp [hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) s a)]
    field_simp [hne]; ring
  rw [hint]

private lemma intervalIntegral_twoPiecePath_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s a t : ℝ} (hat : a < t) (b c : E) :
    ∫ r in a..t, twoPiecePath s a t b c r = ((t - a) / 2) • b + ((t - a) / 2) • c := by
  have hcongr : ∀ᵐ r ∂volume, r ∈ uIoc a t →
      twoPiecePath s a t b c r = b + ((r - a) / (t - a)) • (c - b) := by
    filter_upwards with r hr
    rw [uIoc_of_le hat.le] at hr
    simp [twoPiecePath, not_le_of_gt hr.1]
  rw [intervalIntegral.integral_congr_ae hcongr]
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ b) volume a t := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun r : ℝ ↦ ((r - a) / (t - a)) • (c - b)) volume a t :=
    (by fun_prop : Continuous fun r ↦ ((r - a) / (t - a)) • (c - b)).intervalIntegrable a t
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
    intervalIntegral.integral_smul_const]
  have hint : ∫ r in a..t, (r - a) / (t - a) = (t - a) / 2 := by
    have hne : t - a ≠ 0 := sub_ne_zero.mpr hat.ne'
    have hderiv : ∀ r ∈ uIcc a t,
        HasDerivAt (fun x ↦ (x - a) ^ 2 / (2 * (t - a))) ((r - a) / (t - a)) r := by
      intro r _
      convert HasDerivAt.div_const (hasDerivAt_sub_pow a 2 r) (2 * (t - a)) using 1
      field_simp [hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) a t)]
    field_simp [hne]; ring
  rw [hint, smul_sub]
  module

/-- Repaired single integral of the two-piece linear path (`L605`):
`∫ r in s..t, (X r - X s) = ((t - s) / 2) • b + ((t - a) / 2) • c`. -/
theorem twoPiecePath_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s a t : ℝ} (hsa : s < a) (hat : a < t) (b c : E) :
    ∫ r in s..t, (twoPiecePath s a t b c r - twoPiecePath s a t b c s) =
      ((t - s) / 2) • b + ((t - a) / 2) • c := by
  have hcont := continuousOn_twoPiecePath hsa hat b c
  have hi1 : IntervalIntegrable (twoPiecePath s a t b c) volume s a :=
    (hcont.mono (Icc_subset_Icc_right hat.le)).intervalIntegrable_of_Icc hsa.le
  have hi2 : IntervalIntegrable (twoPiecePath s a t b c) volume a t :=
    (hcont.mono (Icc_subset_Icc_left hsa.le)).intervalIntegrable_of_Icc hat.le
  simp_rw [twoPiecePath_start hsa b c, sub_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral_twoPiecePath_left hsa b c, intervalIntegral_twoPiecePath_right hat b c,
    ← add_assoc, ← add_smul]
  have hsum : (a - s) / 2 + (t - a) / 2 = (t - s) / 2 := by ring
  rw [hsum]

private lemma intervalIntegral_sub_mul_twoPiecePath_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s a t : ℝ} (hsa : s < a) (b c : E) :
    ∫ r in s..a, (r - s) • twoPiecePath s a t b c r = ((a - s) ^ 2 / 3) • b := by
  have hcongr : EqOn (fun r ↦ (r - s) • twoPiecePath s a t b c r)
      (fun r ↦ ((r - s) ^ 2 / (a - s)) • b) (uIcc s a) := by
    intro r hr
    rw [uIcc_of_le hsa.le] at hr
    simp only [twoPiecePath, hr.2, ↓reduceIte, smul_smul]
    congr 1; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const]
  have hint : ∫ r in s..a, (r - s) ^ 2 / (a - s) = (a - s) ^ 2 / 3 := by
    have hne : a - s ≠ 0 := sub_ne_zero.mpr hsa.ne'
    have hderiv : ∀ r ∈ uIcc s a,
        HasDerivAt (fun x ↦ (x - s) ^ 3 / (3 * (a - s))) ((r - s) ^ 2 / (a - s)) r := by
      intro r _
      convert HasDerivAt.div_const (hasDerivAt_sub_pow s 3 r) (3 * (a - s)) using 1
      field_simp [hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) s a)]
    field_simp [hne]; ring
  rw [hint]

private lemma intervalIntegral_sub_mul_twoPiecePath_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s a t : ℝ} (hat : a < t) (b c : E) :
    ∫ r in a..t, (r - s) • twoPiecePath s a t b c r =
      ((t - a) * (2 * t + a - 3 * s) / 6) • c +
        ((t - a) * (3 * a - 3 * s + t - a) / 6) • b := by
  have hne : t - a ≠ 0 := sub_ne_zero.mpr hat.ne'
  have hcongr : ∀ᵐ r ∂volume, r ∈ uIoc a t → (r - s) • twoPiecePath s a t b c r =
      ((r - s) * ((t - r) / (t - a))) • b + ((r - s) * ((r - a) / (t - a))) • c := by
    filter_upwards with r hr
    rw [uIoc_of_le hat.le] at hr
    simp only [twoPiecePath, not_le_of_gt hr.1, ↓reduceIte]
    have h1 : r - s - (r - s) * ((r - a) / (t - a)) = (r - s) * ((t - r) / (t - a)) := by
      field_simp [hne]; ring
    calc
      (r - s) • (b + ((r - a) / (t - a)) • (c - b))
          = (r - s - (r - s) * ((r - a) / (t - a))) • b +
              ((r - s) * ((r - a) / (t - a))) • c := by module
      _ = ((r - s) * ((t - r) / (t - a))) • b + ((r - s) * ((r - a) / (t - a))) • c := by rw [h1]
  rw [intervalIntegral.integral_congr_ae hcongr]
  have hi1 : IntervalIntegrable (fun r : ℝ ↦ ((r - s) * ((t - r) / (t - a))) • b) volume a t :=
    (by fun_prop : Continuous fun r : ℝ ↦ ((r - s) * ((t - r) / (t - a))) • b).intervalIntegrable
      a t
  have hi2 : IntervalIntegrable (fun r : ℝ ↦ ((r - s) * ((r - a) / (t - a))) • c) volume a t :=
    (by fun_prop : Continuous fun r : ℝ ↦ ((r - s) * ((r - a) / (t - a))) • c).intervalIntegrable
      a t
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const]
  have hint_b : ∫ r in a..t, (r - s) * ((t - r) / (t - a)) =
      (t - a) * (3 * a - 3 * s + t - a) / 6 := by
    let F : ℝ → ℝ := fun r ↦
      ((t - a) * (r - a) ^ 2 / 2 - (r - a) ^ 3 / 3 + (a - s) * (t - a) * (r - a) -
        (a - s) * (r - a) ^ 2 / 2) / (t - a)
    have hderiv : ∀ r ∈ uIcc a t, HasDerivAt F ((r - s) * ((t - r) / (t - a))) r := by
      intro r _
      have ha : HasDerivAt (fun x ↦ x - a) 1 r := HasDerivAt.sub_const a (hasDerivAt_id r)
      have d1 := HasDerivAt.div_const (HasDerivAt.const_mul (t - a) (hasDerivAt_sub_pow a 2 r)) 2
      have d2 := HasDerivAt.div_const (hasDerivAt_sub_pow a 3 r) 3
      have d3 := HasDerivAt.const_mul ((a - s) * (t - a)) ha
      have d4 := HasDerivAt.div_const (HasDerivAt.const_mul (a - s) (hasDerivAt_sub_pow a 2 r)) 2
      convert HasDerivAt.div_const (HasDerivAt.sub (HasDerivAt.add (HasDerivAt.sub d1 d2) d3) d4)
        (t - a) using 1
      field_simp [hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) a t)]
    dsimp [F]; field_simp [hne]; ring
  have hint_c : ∫ r in a..t, (r - s) * ((r - a) / (t - a)) =
      (t - a) * (2 * t + a - 3 * s) / 6 := by
    let F : ℝ → ℝ := fun r ↦ ((r - a) ^ 3 / 3 + (a - s) * (r - a) ^ 2 / 2) / (t - a)
    have hderiv : ∀ r ∈ uIcc a t, HasDerivAt F ((r - s) * ((r - a) / (t - a))) r := by
      intro r _
      have d1 := HasDerivAt.div_const (hasDerivAt_sub_pow a 3 r) 3
      have d2 := HasDerivAt.div_const (HasDerivAt.const_mul (a - s) (hasDerivAt_sub_pow a 2 r)) 2
      convert HasDerivAt.div_const (HasDerivAt.add d1 d2) (t - a) using 1
      field_simp [hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) a t)]
    dsimp [F]; field_simp [hne]; ring
  rw [hint_b, hint_c, add_comm]

/-- **Two-piece linear path iterated integral (`L603–606`)**: For `s < a < t`, the iterated
integral of the two-piece linear path is
`(1/6 * (t - s) * (2 * t - s - a)) • b + (1/6 * (t - a)^2) • c`, which is linear in `(b, c)`,
quadratic in `a`, and uniformly bounded on `a ∈ (s, t)`. -/
theorem twoPiecePath_iterated_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s a t : ℝ} (hsa : s < a) (hat : a < t) (b c : E) :
    (∫ r₁ in s..t, ∫ r₂ in s..r₁, (twoPiecePath s a t b c r₂ - twoPiecePath s a t b c s)) =
      (1 / 6 * (t - s) * (2 * t - s - a)) • b + (1 / 6 * (t - a) ^ 2) • c := by
  have hst : s ≤ t := (hsa.trans hat).le
  have hcont := continuousOn_twoPiecePath hsa hat b c
  have hcont_sub : ContinuousOn (fun r ↦ twoPiecePath s a t b c r - twoPiecePath s a t b c s)
      (Icc s t) := hcont.fun_sub continuousOn_const
  rw [intervalIntegral_iterated_eq_sub hst hcont_sub, twoPiecePath_integral hsa hat b c]
  simp_rw [twoPiecePath_start hsa b c, sub_zero]
  have hi1 : IntervalIntegrable (fun r ↦ (r - s) • twoPiecePath s a t b c r) volume s a :=
    ((continuousOn_id.fun_sub continuousOn_const).smul
      (hcont.mono (Icc_subset_Icc_right hat.le))).intervalIntegrable_of_Icc hsa.le
  have hi2 : IntervalIntegrable (fun r ↦ (r - s) • twoPiecePath s a t b c r) volume a t :=
    ((continuousOn_id.fun_sub continuousOn_const).smul
      (hcont.mono (Icc_subset_Icc_left hsa.le))).intervalIntegrable_of_Icc hat.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral_sub_mul_twoPiecePath_left hsa b c,
    intervalIntegral_sub_mul_twoPiecePath_right hat b c]
  rw [smul_add, smul_smul, smul_smul]
  have hb_coef : (t - s) * ((t - s) / 2) -
      ((a - s) ^ 2 / 3 + (t - a) * (3 * a - 3 * s + t - a) / 6) =
      1 / 6 * (t - s) * (2 * t - s - a) := by ring
  have hc_coef : (t - s) * ((t - a) / 2) - (t - a) * (2 * t + a - 3 * s) / 6 =
      1 / 6 * (t - a) ^ 2 := by ring
  rw [← hb_coef, ← hc_coef]
  module

theorem twoPiecePath_iterated_integral_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s a t : ℝ} (hsa : s < a) (hat : a < t) (b c : E) :
    ‖∫ r₁ in s..t, ∫ r₂ in s..r₁, (twoPiecePath s a t b c r₂ - twoPiecePath s a t b c s)‖ ≤
      (1 / 3) * (t - s) ^ 2 * ‖b‖ + (1 / 6) * (t - s) ^ 2 * ‖c‖ := by
  rw [twoPiecePath_iterated_integral hsa hat b c]
  have h1 : 0 ≤ 1 / 6 * (t - s) * (2 * t - s - a) := by
    have hts : 0 ≤ t - s := by linarith
    have h2 : 0 ≤ 2 * t - s - a := by linarith
    positivity
  have h1_le : 1 / 6 * (t - s) * (2 * t - s - a) ≤ (1 / 3) * (t - s) ^ 2 := by
    have hts : 0 ≤ t - s := by linarith
    nlinarith
  have h2_le : 1 / 6 * (t - a) ^ 2 ≤ (1 / 6) * (t - s) ^ 2 := by
    have h1' : 0 ≤ t - a := by linarith
    have h2' : t - a ≤ t - s := by linarith
    nlinarith
  calc
    ‖(1 / 6 * (t - s) * (2 * t - s - a)) • b + (1 / 6 * (t - a) ^ 2) • c‖
      ≤ ‖(1 / 6 * (t - s) * (2 * t - s - a)) • b‖ + ‖(1 / 6 * (t - a) ^ 2) • c‖ :=
          norm_add_le _ _
    _ = |1 / 6 * (t - s) * (2 * t - s - a)| * ‖b‖ + |1 / 6 * (t - a) ^ 2| * ‖c‖ := by
          simp [norm_smul, Real.norm_eq_abs]
    _ = (1 / 6 * (t - s) * (2 * t - s - a)) * ‖b‖ + (1 / 6 * (t - a) ^ 2) * ‖c‖ := by
          rw [abs_of_nonneg h1, abs_of_nonneg (by positivity)]
    _ ≤ (1 / 3) * (t - s) ^ 2 * ‖b‖ + (1 / 6) * (t - s) ^ 2 * ‖c‖ := by
          gcongr

end TwoPiecePath

section PathwiseBrownianIntegrals

/-- Pathwise stochastic integral `H_{s,t}` (`eq:h_st`). -/
noncomputable def brownianH {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t : ℝ) : E :=
  (1 / (t - s)) • ∫ r in s..t, ((W r - W s) - ((r - s) / (t - s)) • (W t - W s))

lemma brownianH_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t : ℝ) :
    brownianH W s t =
      (1 / (t - s)) • ∫ r in s..t, ((W r - W s) - ((r - s) / (t - s)) • (W t - W s)) :=
  rfl

/-- Pathwise stochastic integral `K_{s,t}` (`eq:k_st`). -/
noncomputable def brownianK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t : ℝ) : E :=
  (1 / (t - s) ^ 2) •
    ∫ r in s..t, ((1 / 2) * (t - s) - (r - s)) • ((W r - W s) - ((r - s) / (t - s)) • (W t - W s))

lemma brownianK_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t : ℝ) :
    brownianK W s t = (1 / (t - s) ^ 2) •
      ∫ r in s..t,
        ((1 / 2) * (t - s) - (r - s)) • ((W r - W s) - ((r - s) / (t - s)) • (W t - W s)) :=
  rfl

/-- Pathwise integral `M_{s,t} = ∫_s^t (W_r - W_s) dr` (`Appendix E`). -/
noncomputable def brownianM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t : ℝ) : E :=
  ∫ r in s..t, (W r - W s)

lemma brownianM_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t : ℝ) :
    brownianM W s t = ∫ r in s..t, (W r - W s) :=
  rfl

/-- Pathwise moment integral `N_{s,t} = ∫_s^t (r - s) (W_r - W_s) dr` (`Appendix E`). -/
noncomputable def brownianN {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t : ℝ) : E :=
  ∫ r in s..t, (r - s) • (W r - W s)

lemma brownianN_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t : ℝ) :
    brownianN W s t = ∫ r in s..t, (r - s) • (W r - W s) :=
  rfl

@[simp]
lemma brownianH_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s : ℝ) : brownianH W s s = 0 := by
  simp [brownianH]

@[simp]
lemma brownianK_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s : ℝ) : brownianK W s s = 0 := by
  simp [brownianK]

@[simp]
lemma brownianM_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s : ℝ) : brownianM W s s = 0 := by
  simp [brownianM]

@[simp]
lemma brownianN_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s : ℝ) : brownianN W s s = 0 := by
  simp [brownianN]

/-- Repaired three-piece piecewise-linear path with vertical jumps at `s` and `t` (`L651-656`,
adding `+ W s` on `(s, t)` so that `X_{s,r} = X r - W s`). -/
noncomputable def shiftedPiecewisePath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t r : ℝ) : E :=
  if r = s then W s
  else if r = t then W t
  else W s + (brownianH W s t + (6 : ℝ) • brownianK W s t) +
    ((r - s) / (t - s)) • ((W t - W s) - (12 : ℝ) • brownianK W s t)

lemma shiftedPiecewisePath_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t r : ℝ) :
    shiftedPiecewisePath W s t r =
      if r = s then W s
      else if r = t then W t
      else W s + (brownianH W s t + (6 : ℝ) • brownianK W s t) +
        ((r - s) / (t - s)) • ((W t - W s) - (12 : ℝ) • brownianK W s t) :=
  rfl

lemma shiftedPiecewisePath_sub_end {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) {s t : ℝ} (hst : s < t) :
    shiftedPiecewisePath W s t t - shiftedPiecewisePath W s t s = W t - W s := by
  simp [shiftedPiecewisePath, hst.ne']

/-- Identity `eq:k_st_ident_1` and Appendix E expression for `M_{s,t}`:
`M_{s,t} = (1/2) (t - s) W_{s,t} + (t - s) H_{s,t}`. -/
theorem brownianM_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : ℝ → E} {s t : ℝ} (hst : s ≤ t) (hW : ContinuousOn W (Icc s t)) :
    brownianM W s t = ((1 / 2) * (t - s)) • (W t - W s) + (t - s) • brownianH W s t := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  have hne : t - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hi1 : IntervalIntegrable (fun r ↦ W r - W s) volume s t :=
    (hW.fun_sub continuousOn_const).intervalIntegrable_of_Icc hst
  have hi2 : IntervalIntegrable (fun r ↦ ((r - s) / (t - s)) • (W t - W s)) volume s t :=
    (by fun_prop : Continuous fun r ↦ ((r - s) / (t - s)) • (W t - W s)).intervalIntegrable s t
  have hlin : ∫ r in s..t, ((r - s) / (t - s)) • (W t - W s) =
      ((1 / 2) * (t - s)) • (W t - W s) := by
    rw [intervalIntegral.integral_smul_const]
    have h1 : ∫ r in s..t, (r - s) / (t - s) = (1 / 2) * (t - s) := by
      have hderiv : ∀ r ∈ uIcc s t,
          HasDerivAt (fun x ↦ (x - s) ^ 2 / (2 * (t - s))) ((r - s) / (t - s)) r := by
        intro r _
        convert HasDerivAt.div_const (hasDerivAt_sub_pow s 2 r) (2 * (t - s)) using 1
        field_simp [hne]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) s t)]
      field_simp [hne]; ring
    rw [h1]
  have hH : (t - s) • brownianH W s t = brownianM W s t - ((1 / 2) * (t - s)) • (W t - W s) := by
    rw [brownianH, smul_smul, mul_one_div_cancel hne, one_smul,
      intervalIntegral.integral_sub hi1 hi2, hlin, brownianM]
  rw [← add_eq_of_eq_sub hH, add_comm]

/-- Appendix E expression for `N_{s,t}`:
`N_{s,t} = (1/3) (t - s)^2 W_{s,t} + (1/2) (t - s)^2 H_{s,t} - (t - s)^2 K_{s,t}`. -/
theorem brownianN_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : ℝ → E} {s t : ℝ} (hst : s ≤ t) (hW : ContinuousOn W (Icc s t)) :
    brownianN W s t =
      ((1 / 3) * (t - s) ^ 2) • (W t - W s) + ((1 / 2) * (t - s) ^ 2) • brownianH W s t -
        (t - s) ^ 2 • brownianK W s t := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  have hne : t - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hne2 : (t - s) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hK : (t - s) ^ 2 • brownianK W s t =
      ((1 / 2) * (t - s)) • brownianM W s t - brownianN W s t +
        ((1 / 12) * (t - s) ^ 2) • (W t - W s) := by
    rw [brownianK, smul_smul, mul_one_div_cancel hne2, one_smul]
    have hpt : (fun r ↦ ((1 / 2) * (t - s) - (r - s)) •
        ((W r - W s) - ((r - s) / (t - s)) • (W t - W s))) =
        fun r ↦ (((1 / 2) * (t - s)) • (W r - W s) - (r - s) • (W r - W s)) -
          (((1 / 2) * (t - s) - (r - s)) * ((r - s) / (t - s))) • (W t - W s) := by
      ext r; module
    have hiA : IntervalIntegrable (fun r ↦ ((1 / 2) * (t - s)) • (W r - W s)) volume s t :=
      ((hW.fun_sub continuousOn_const).const_smul _).intervalIntegrable_of_Icc hst
    have hiB : IntervalIntegrable (fun r ↦ (r - s) • (W r - W s)) volume s t :=
      ((continuousOn_id.fun_sub continuousOn_const).smul
        (hW.fun_sub continuousOn_const)).intervalIntegrable_of_Icc hst
    have hiC : IntervalIntegrable
        (fun r ↦ (((1 / 2) * (t - s) - (r - s)) * ((r - s) / (t - s))) • (W t - W s))
        volume s t :=
      (by fun_prop : Continuous fun r ↦
        (((1 / 2) * (t - s) - (r - s)) * ((r - s) / (t - s))) • (W t - W s)).intervalIntegrable s t
    rw [hpt, intervalIntegral.integral_sub (hiA.sub hiB) hiC,
      intervalIntegral.integral_sub hiA hiB, intervalIntegral.integral_smul,
      intervalIntegral.integral_smul_const]
    have hcoef : ∫ r in s..t, ((1 / 2) * (t - s) - (r - s)) * ((r - s) / (t - s)) =
        -(1 / 12) * (t - s) ^ 2 := by
      let F : ℝ → ℝ := fun r ↦ ((1 / 4) * (t - s) * (r - s) ^ 2 - (r - s) ^ 3 / 3) / (t - s)
      have hderiv : ∀ r ∈ uIcc s t,
          HasDerivAt F (((1 / 2) * (t - s) - (r - s)) * ((r - s) / (t - s))) r := by
        intro r _
        have d1 := HasDerivAt.const_mul ((1 / 4) * (t - s)) (hasDerivAt_sub_pow s 2 r)
        have d2 := HasDerivAt.div_const (hasDerivAt_sub_pow s 3 r) 3
        convert HasDerivAt.div_const (HasDerivAt.sub d1 d2) (t - s) using 1
        field_simp [hne]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) s t)]
      dsimp [F]; field_simp [hne]; ring
    rw [hcoef, neg_mul, neg_smul, sub_neg_eq_add]
    rfl
  rw [brownianM_eq hst hW, smul_add, smul_smul, smul_smul] at hK
  have h1 : (1 / 2 * (t - s) * (1 / 2 * (t - s)) + 1 / 12 * (t - s) ^ 2) =
      1 / 3 * (t - s) ^ 2 := by ring
  have h2 : 1 / 2 * (t - s) * (t - s) = 1 / 2 * (t - s) ^ 2 := by ring
  rw [h2] at hK
  have hK' : (t - s) ^ 2 • brownianK W s t =
      ((1 / 3) * (t - s) ^ 2) • (W t - W s) + ((1 / 2) * (t - s) ^ 2) • brownianH W s t -
        brownianN W s t := by
    calc (t - s) ^ 2 • brownianK W s t
        = ((1 / 2 * (t - s) * (1 / 2 * (t - s))) • (W t - W s) +
            (1 / 2 * (t - s) ^ 2) • brownianH W s t) -
            brownianN W s t + (1 / 12 * (t - s) ^ 2) • (W t - W s) := hK
      _ = ((1 / 2 * (t - s) * (1 / 2 * (t - s)) + 1 / 12 * (t - s) ^ 2) • (W t - W s) +
            (1 / 2 * (t - s) ^ 2) • brownianH W s t) - brownianN W s t := by
          rw [add_smul]; abel
      _ = ((1 / 3) * (t - s) ^ 2) • (W t - W s) + ((1 / 2) * (t - s) ^ 2) • brownianH W s t -
            brownianN W s t := by rw [h1]
  exact eq_sub_of_add_eq' (add_eq_of_eq_sub hK')

/-- Identity `eq:k_st_ident_2`:
`∫ r₁ in s..t, ∫ r₂ in s..r₁, (W r₂ - W s) =`
`(1/6)(t-s)^2 W_{s,t} + (1/2)(t-s)^2 H_{s,t} + (t-s)^2 K_{s,t}`. -/
theorem iteratedIntegral_brownian_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W : ℝ → E} {s t : ℝ} (hst : s ≤ t) (hW : ContinuousOn W (Icc s t)) :
    (∫ r₁ in s..t, ∫ r₂ in s..r₁, (W r₂ - W s)) =
      ((1 / 6) * (t - s) ^ 2) • (W t - W s) + ((1 / 2) * (t - s) ^ 2) • brownianH W s t +
        (t - s) ^ 2 • brownianK W s t := by
  have hsub : ContinuousOn (fun r ↦ W r - W s) (Icc s t) := hW.fun_sub continuousOn_const
  rw [intervalIntegral_iterated_eq_sub hst hsub]
  have hM : (∫ r in s..t, (W r - W s)) = brownianM W s t := rfl
  have hN : (∫ r in s..t, (r - s) • (W r - W s)) = brownianN W s t := rfl
  rw [hM, hN, brownianM_eq hst hW, brownianN_eq hst hW, smul_add, smul_smul, smul_smul]
  have ha : (t - s) * (1 / 2 * (t - s)) - 1 / 3 * (t - s) ^ 2 = 1 / 6 * (t - s) ^ 2 := by ring
  have hb : (t - s) * (t - s) - 1 / 2 * (t - s) ^ 2 = 1 / 2 * (t - s) ^ 2 := by ring
  calc
    ((t - s) * (1 / 2 * (t - s))) • (W t - W s) + ((t - s) * (t - s)) • brownianH W s t -
        (((1 / 3) * (t - s) ^ 2) • (W t - W s) + ((1 / 2) * (t - s) ^ 2) • brownianH W s t -
          (t - s) ^ 2 • brownianK W s t)
      = ((t - s) * (1 / 2 * (t - s)) - 1 / 3 * (t - s) ^ 2) • (W t - W s) +
          ((t - s) * (t - s) - 1 / 2 * (t - s) ^ 2) • brownianH W s t +
          (t - s) ^ 2 • brownianK W s t := by module
    _ = ((1 / 6) * (t - s) ^ 2) • (W t - W s) + ((1 / 2) * (t - s) ^ 2) • brownianH W s t +
          (t - s) ^ 2 • brownianK W s t := by rw [ha, hb]

/-- Appendix E combining formula for `M` on neighboring intervals `[s, u]` and `[u, t]`. -/
theorem brownianM_combine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : ℝ → E} {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) (hW : ContinuousOn W (Icc s t)) :
    brownianM W s t = brownianM W s u + brownianM W u t + (t - u) • (W u - W s) := by
  have hi_su : IntervalIntegrable (fun r ↦ W r - W s) volume s u :=
    ((hW.mono (Icc_subset_Icc_right hut)).fun_sub continuousOn_const).intervalIntegrable_of_Icc hsu
  have hi_ut : IntervalIntegrable (fun r ↦ W r - W s) volume u t :=
    ((hW.mono (Icc_subset_Icc_left hsu)).fun_sub continuousOn_const).intervalIntegrable_of_Icc hut
  have hi_ut' : IntervalIntegrable (fun r ↦ W r - W u) volume u t :=
    ((hW.mono (Icc_subset_Icc_left hsu)).fun_sub continuousOn_const).intervalIntegrable_of_Icc hut
  have hsplit : brownianM W s t = brownianM W s u + ∫ r in u..t, (W r - W s) :=
    (intervalIntegral.integral_add_adjacent_intervals hi_su hi_ut).symm
  have hmid : ∫ r in u..t, (W r - W s) = brownianM W u t + (t - u) • (W u - W s) := by
    have hpt : (fun r ↦ W r - W s) = fun r ↦ (W r - W u) + (W u - W s) := by
      ext r; abel
    rw [hpt, intervalIntegral.integral_add hi_ut' intervalIntegrable_const,
      intervalIntegral.integral_const, brownianM]
  rw [hsplit, hmid, add_assoc]

/-- Appendix E combining formula for `N` on neighboring intervals `[s, u]` and `[u, t]`. -/
theorem brownianN_combine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : ℝ → E} {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) (hW : ContinuousOn W (Icc s t)) :
    brownianN W s t = brownianN W s u + brownianN W u t + (u - s) • brownianM W u t +
      ((1 / 2) * (t - u) ^ 2 + (t - u) * (u - s)) • (W u - W s) := by
  have hi_su : IntervalIntegrable (fun r ↦ (r - s) • (W r - W s)) volume s u :=
    ((continuousOn_id.fun_sub continuousOn_const).smul
      ((hW.mono (Icc_subset_Icc_right hut)).fun_sub
        continuousOn_const)).intervalIntegrable_of_Icc hsu
  have hi_ut : IntervalIntegrable (fun r ↦ (r - s) • (W r - W s)) volume u t :=
    ((continuousOn_id.fun_sub continuousOn_const).smul
      ((hW.mono (Icc_subset_Icc_left hsu)).fun_sub
        continuousOn_const)).intervalIntegrable_of_Icc hut
  have hi1 : IntervalIntegrable (fun r ↦ (r - u) • (W r - W u)) volume u t :=
    ((continuousOn_id.fun_sub continuousOn_const).smul
      ((hW.mono (Icc_subset_Icc_left hsu)).fun_sub
        continuousOn_const)).intervalIntegrable_of_Icc hut
  have hi2 : IntervalIntegrable (fun r ↦ (u - s) • (W r - W u)) volume u t :=
    (((hW.mono (Icc_subset_Icc_left hsu)).fun_sub
      continuousOn_const).const_smul _).intervalIntegrable_of_Icc hut
  have hi3 : IntervalIntegrable (fun r ↦ (r - s) • (W u - W s)) volume u t :=
    ((continuousOn_id.fun_sub continuousOn_const).smul
      continuousOn_const).intervalIntegrable_of_Icc hut
  have hmid : ∫ r in u..t, (r - s) • (W r - W s) = brownianN W u t + (u - s) • brownianM W u t +
      ((1 / 2) * (t - u) ^ 2 + (t - u) * (u - s)) • (W u - W s) := by
    have hpt : (fun r ↦ (r - s) • (W r - W s)) = fun r ↦
        ((r - u) • (W r - W u) + (u - s) • (W r - W u)) + (r - s) • (W u - W s) := by
      ext r; module
    rw [hpt, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_smul,
      intervalIntegral.integral_smul_const]
    have hlin : ∫ r in u..t, (r - s) = (1 / 2) * (t - u) ^ 2 + (t - u) * (u - s) := by
      have hderiv : ∀ r ∈ uIcc u t, HasDerivAt (fun x ↦ (x - s) ^ 2 / 2) (r - s) r := by
        intro r _
        convert HasDerivAt.div_const (hasDerivAt_sub_pow s 2 r) 2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) u t)]
      ring
    rw [hlin]; rfl
  rw [brownianN, ← intervalIntegral.integral_add_adjacent_intervals hi_su hi_ut, hmid]
  have hNu : (∫ r in s..u, (r - s) • (W r - W s)) = brownianN W s u := rfl
  rw [hNu]; abel

private lemma ae_ne_two (s t : ℝ) : ∀ᵐ r ∂volume, r ≠ s ∧ r ≠ t := by
  have hs0 : ∀ᵐ r ∂volume, r ≠ s := ae_iff.mpr (by simp)
  have ht0 : ∀ᵐ r ∂volume, r ≠ t := ae_iff.mpr (by simp)
  exact hs0.and ht0

/-- Repaired three-piece path (`L654`) matches the single integral of `W`. -/
theorem shiftedPiecewisePath_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W : ℝ → E} {s t : ℝ} (hst : s < t) (hW : ContinuousOn W (Icc s t)) :
    (∫ r in s..t, (shiftedPiecewisePath W s t r - shiftedPiecewisePath W s t s)) =
      ∫ r in s..t, (W r - W s) := by
  have hne : t - s ≠ 0 := sub_ne_zero.mpr hst.ne'
  let aff : ℝ → E := fun r ↦ (brownianH W s t + (6 : ℝ) • brownianK W s t) +
    ((r - s) / (t - s)) • ((W t - W s) - (12 : ℝ) • brownianK W s t)
  have hae : ∀ᵐ r ∂volume, r ∈ uIoc s t →
      shiftedPiecewisePath W s t r - shiftedPiecewisePath W s t s = aff r := by
    filter_upwards [ae_ne_two s t] with r ⟨hrs, hrt⟩ _
    simp only [shiftedPiecewisePath, hrs, ↓reduceIte, hrt, aff]
    abel
  rw [intervalIntegral.integral_congr_ae hae]
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ brownianH W s t + (6 : ℝ) • brownianK W s t)
      volume s t := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun r : ℝ ↦
      ((r - s) / (t - s)) • ((W t - W s) - (12 : ℝ) • brownianK W s t)) volume s t :=
    (by fun_prop : Continuous fun r ↦
      ((r - s) / (t - s)) • ((W t - W s) - (12 : ℝ) • brownianK W s t)).intervalIntegrable s t
  rw [show aff = _ from rfl, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
    intervalIntegral.integral_smul_const]
  have hint : ∫ r in s..t, (r - s) / (t - s) = (t - s) / 2 := by
    have hderiv : ∀ r ∈ uIcc s t,
        HasDerivAt (fun x ↦ (x - s) ^ 2 / (2 * (t - s))) ((r - s) / (t - s)) r := by
      intro r _
      convert HasDerivAt.div_const (hasDerivAt_sub_pow s 2 r) (2 * (t - s)) using 1
      field_simp [hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) s t)]
    field_simp [hne]; ring
  rw [hint, ← brownianM_def, brownianM_eq hst.le hW]
  module

/-- Repaired three-piece path (`L654`) matches the iterated integral of `W`. -/
theorem shiftedPiecewisePath_iterated_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {W : ℝ → E} {s t : ℝ} (hst : s < t)
    (hW : ContinuousOn W (Icc s t)) :
    (∫ r₁ in s..t, ∫ r₂ in s..r₁,
        (shiftedPiecewisePath W s t r₂ - shiftedPiecewisePath W s t s)) =
      ∫ r₁ in s..t, ∫ r₂ in s..r₁, (W r₂ - W s) := by
  have hne : t - s ≠ 0 := sub_ne_zero.mpr hst.ne'
  let a : E := brownianH W s t + (6 : ℝ) • brownianK W s t
  let b : E := (W t - W s) - (12 : ℝ) • brownianK W s t
  let aff : ℝ → E := fun r ↦ a + ((r - s) / (t - s)) • b
  have hinner : ∀ r₁ ∈ uIcc s t,
      ∫ r₂ in s..r₁, (shiftedPiecewisePath W s t r₂ - shiftedPiecewisePath W s t s) =
        (r₁ - s) • a + ((r₁ - s) ^ 2 / (2 * (t - s))) • b := by
    intro r₁ _
    have hae : ∀ᵐ r₂ ∂volume, r₂ ∈ uIoc s r₁ →
        shiftedPiecewisePath W s t r₂ - shiftedPiecewisePath W s t s = aff r₂ := by
      filter_upwards [ae_ne_two s t] with r₂ ⟨hrs, hrt⟩ _
      simp only [shiftedPiecewisePath, hrs, ↓reduceIte, hrt, aff, a, b]
      abel
    rw [intervalIntegral.integral_congr_ae hae]
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ a) volume s r₁ := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun r₂ ↦ ((r₂ - s) / (t - s)) • b) volume s r₁ :=
      (by fun_prop : Continuous fun r₂ ↦ ((r₂ - s) / (t - s)) • b).intervalIntegrable s r₁
    rw [show aff = _ from rfl, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_smul_const]
    have hint : ∫ r₂ in s..r₁, (r₂ - s) / (t - s) = (r₁ - s) ^ 2 / (2 * (t - s)) := by
      have hderiv : ∀ r₂ ∈ uIcc s r₁,
          HasDerivAt (fun x ↦ (x - s) ^ 2 / (2 * (t - s))) ((r₂ - s) / (t - s)) r₂ := by
        intro r₂ _
        convert HasDerivAt.div_const (hasDerivAt_sub_pow s 2 r₂) (2 * (t - s)) using 1
        field_simp [hne]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) s r₁)]
      ring
    rw [hint]
  rw [intervalIntegral.integral_congr hinner]
  have hi1 : IntervalIntegrable (fun r₁ ↦ (r₁ - s) • a) volume s t :=
    (by fun_prop : Continuous fun r₁ ↦ (r₁ - s) • a).intervalIntegrable s t
  have hi2 : IntervalIntegrable (fun r₁ ↦ ((r₁ - s) ^ 2 / (2 * (t - s))) • b) volume s t :=
    (by fun_prop : Continuous fun r₁ ↦ ((r₁ - s) ^ 2 / (2 * (t - s))) • b).intervalIntegrable s t
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const]
  have hint1 : ∫ r₁ in s..t, (r₁ - s) = (t - s) ^ 2 / 2 := by
    have hderiv : ∀ r₁ ∈ uIcc s t, HasDerivAt (fun x ↦ (x - s) ^ 2 / 2) (r₁ - s) r₁ := by
      intro r₁ _
      convert HasDerivAt.div_const (hasDerivAt_sub_pow s 2 r₁) 2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) s t)]
    ring
  have hint2 : ∫ r₁ in s..t, (r₁ - s) ^ 2 / (2 * (t - s)) = (t - s) ^ 2 / 6 := by
    have hderiv : ∀ r₁ ∈ uIcc s t,
        HasDerivAt (fun x ↦ (x - s) ^ 3 / (6 * (t - s))) ((r₁ - s) ^ 2 / (2 * (t - s))) r₁ := by
      intro r₁ _
      convert HasDerivAt.div_const (hasDerivAt_sub_pow s 3 r₁) (6 * (t - s)) using 1
      field_simp [hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) s t)]
    field_simp [hne]; ring
  rw [hint1, hint2, iteratedIntegral_brownian_eq hst.le hW]
  dsimp [a, b]
  module

end PathwiseBrownianIntegrals

end Papers.arxiv_2101_03446
