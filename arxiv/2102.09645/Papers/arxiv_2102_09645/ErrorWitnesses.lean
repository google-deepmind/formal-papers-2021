/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Dubois-Taine, Sharan Vaswani, Reza
   Babanezhad, Mark Schmidt, Simon Lacoste-Julien, "SVRG Meets AdaGrad: Painless Variance
   Reduction", arXiv:2102.09645 (v2), https://arxiv.org/abs/2102.09645. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09645.Counterexample

import Papers.arxiv_2102_09645.Defs

/-!
# Concrete Counterexamples for Compiled-Source Discrepancies

Explicit genuine-carrier counterexamples checking every standing assumption and strict conclusion
failure for the six mathematical discrepancies in *SVRG Meets AdaGrad: Painless Variance
Reduction* (`arXiv:2102.09645v2`):

1. `Papers.arxiv_2102_09645.erratum_kovalev_without_component_convexity`: failure of Kovalev
   et al.'s SVRG variance bound when `f` is convex and each `f_i` is `L_max`-smooth but `f_0` is
   non-convex (`Problem-Setup`, `Proofs-AdaSVRG`).
2. `Papers.arxiv_2102_09645.erratum_constrained_minimizer_breaks_adasvrg`: failure of the
   single outer-loop bound (`lemma:adasvrg-outerloop`), multi-loop bound (`thm:adasvrg-main`), and
   phase-transition bound (`thm:phase_trns`) when `w*` minimizes `f` on `X` without `∇f(w*) = 0`.
3. `Papers.arxiv_2102_09645.erratum_adaptive_termination_b1_unconditional`: failure of
   `thm:adasvrg-at` case (b1) (`m_k = ⌈4 ρ^2 / ε⌉₊`) when `ε > f(w_0) - f*`.
4. `Papers.arxiv_2102_09645.erratum_phase_trns_at_T0`: failure of `O(√(t - T_0))` at `t = T_0`
   in `thm:phase_trns`.
5. `Papers.arxiv_2102_09645.erratum_armijo_full_obj_misprint`: full-objective Armijo line search
   (`Problem-Setup`) shrinks `|x_0|` on the `Proofs-Counterexample` quadratic.
6. `Papers.arxiv_2102_09645.erratum_outerloop_general_missing_rho_prime`: failure of the
   full-matrix and diagonal `lemma:adasvrg-outerloop-general` bound when `ρ'` is omitted from
   `√(d δ / (4 L_max))` (`Proofs-AdaSVRG`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2102_09645

/-! ### Shared 1-Dimensional Euclidean, Quadratic, and Uniform-Integral Helpers -/

private lemma ew_norm_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma ew_norm_sq_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [ew_norm_eq_abs, sq_abs]

private lemma ew_inner_eq (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫ = u 0 * v 0 := by
  rw [PiLp.inner_apply]; simp [mul_comm]

private lemma ew_ext_fin1 {u v : EuclideanSpace ℝ (Fin 1)} (h : u 0 = v 0) : u = v := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i; exact h

private lemma ew_integral_unif_eq_const {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {φ : α → ℝ} {c : ℝ}
    (h : ∀ ω, φ ω = c) : ∫ ω, φ ω ∂(unifMeasure α) = c := by
  rw [integral_unifMeasure_eq_avg, Finset.sum_congr rfl fun ω _ ↦ h ω, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

private lemma ew_le_integral_unif {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {φ : α → ℝ} {c : ℝ}
    (h : ∀ ω, c ≤ φ ω) : c ≤ ∫ ω, φ ω ∂(unifMeasure α) := by
  rw [integral_unifMeasure_eq_avg]
  have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) ↦ h ω
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  calc c = (Fintype.card α : ℝ)⁻¹ * ((Fintype.card α : ℝ) * c) := by field_simp [hpos.ne']
    _ ≤ (Fintype.card α : ℝ)⁻¹ * ∑ ω : α, φ ω := mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma ew_interval_set_props {lo hi : ℝ} (hle : lo ≤ hi) :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc lo hi}
    X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ hi - lo := by
  intro X
  refine ⟨⟨WithLp.toLp 2 (fun _ ↦ lo), le_rfl, hle⟩,
    isClosed_Icc.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)),
    fun x hx y hy u v hu hv huv ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hlo : lo = u * lo + v * lo := by rw [← add_mul, huv, one_mul]
    have hhi : u * hi + v * hi = hi := by rw [← add_mul, huv, one_mul]
    exact ⟨by change lo ≤ u * x 0 + v * y 0; nlinarith [hx.1, hy.1],
      by change u * x 0 + v * y 0 ≤ hi; nlinarith [hx.2, hy.2]⟩
  · rw [ew_norm_eq_abs]; change |x 0 - y 0| ≤ hi - lo
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma ew_convexOn_quad {a b c : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * x 0 ^ 2 + b * x 0 + c) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  change a * (u * x 0 + v * y 0) ^ 2 + b * (u * x 0 + v * y 0) + c ≤
    u * (a * x 0 ^ 2 + b * x 0 + c) + v * (a * y 0 ^ 2 + b * y 0 + c)
  have hid : u * (a * x 0 ^ 2 + b * x 0 + c) + v * (a * y 0 ^ 2 + b * y 0 + c) -
      (a * (u * x 0 + v * y 0) ^ 2 + b * (u * x 0 + v * y 0) + c) =
      a * u * v * (x 0 - y 0) ^ 2 := by rw [show u = 1 - v by linarith]; ring
  linarith [show 0 ≤ a * u * v * (x 0 - y 0) ^ 2 by positivity]

private lemma ew_hasLipschitzGrad_quad (a b c : ℝ) :
    TauCeti.HasLipschitzGrad (2 * |a|)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * x 0 ^ 2 + b * x 0 + c)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun _ ↦ 2 * a * x 0 + b)) := by
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hasFDerivAt_iff_tendsto]
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ |a| * ‖y - x‖) :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hc.tendsto x) (fun _ ↦ by positivity) (fun y ↦ ?_)
    have hrem : (a * y 0 ^ 2 + b * y 0 + c) - (a * x 0 ^ 2 + b * x 0 + c) -
        (innerSL ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * a * x 0 + b))) (y - x) =
        a * (y 0 - x 0) ^ 2 := by
      simp only [innerSL_apply_apply, ew_inner_eq, PiLp.sub_apply]
      change a * y 0 ^ 2 + b * y 0 + c - (a * x 0 ^ 2 + b * x 0 + c) -
        (2 * a * x 0 + b) * (y 0 - x 0) = a * (y 0 - x 0) ^ 2; ring
    rw [hrem, Real.norm_eq_abs, abs_mul, abs_sq,
      show y.ofLp 0 - x.ofLp 0 = (y - x) 0 from rfl, ← ew_norm_sq_eq (y - x)]
    by_cases hyx : ‖y - x‖ = 0
    · simp [hyx]
    · have hpos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hyx)
      calc ‖y - x‖⁻¹ * (|a| * ‖y - x‖ ^ 2) = |a| * (‖y - x‖⁻¹ * ‖y - x‖ * ‖y - x‖) := by ring
        _ ≤ |a| * ‖y - x‖ := by rw [inv_mul_cancel₀ hpos.ne', one_mul]
  · rw [ew_norm_eq_abs, ew_norm_eq_abs]
    have hsub : (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * a * x 0 + b) -
        WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * a * y 0 + b)) 0 = 2 * a * (x 0 - y 0) := by
      simp only [PiLp.sub_apply]
      change 2 * a * x 0 + b - (2 * a * y 0 + b) = 2 * a * (x 0 - y 0); ring
    rw [hsub, abs_mul, abs_mul, abs_two, show (x - y).ofLp 0 = x.ofLp 0 - y.ofLp 0 from rfl]

private lemma ew_convexOn_shift_sq {a s : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * (x 0 + s) ^ 2) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * (x 0 + s) ^ 2) =
      fun x ↦ a * x 0 ^ 2 + (2 * a * s) * x 0 + a * s ^ 2 by funext x; ring]
  exact ew_convexOn_quad ha

private lemma ew_hasLipschitzGrad_shift_sq {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    TauCeti.HasLipschitzGrad (2 * a)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * (x 0 + s) ^ 2)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun _ ↦ 2 * a * (x 0 + s))) := by
  have hs := ew_hasLipschitzGrad_quad a (2 * a * s) (a * s ^ 2)
  rw [abs_of_nonneg ha,
    show (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * x 0 ^ 2 + (2 * a * s) * x 0 + a * s ^ 2) =
      fun x ↦ a * (x 0 + s) ^ 2 by funext x; ring,
    show (fun x : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * a * x 0 + 2 * a * s)) =
      fun x ↦ WithLp.toLp 2 (fun _ ↦ 2 * a * (x 0 + s)) by
      funext x; apply ew_ext_fin1
      change 2 * a * x 0 + 2 * a * s = 2 * a * (x 0 + s); ring] at hs
  exact hs

private def ewSymX : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-1 : ℝ) 1}

private def ewSymF (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (x 0 + if i.1 = 0 then (-1 : ℝ) else 1) ^ 2 / 2

private def ewSymG (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ x 0 + if i.1 = 0 then (-1 : ℝ) else 1)

private lemma ew_sym_pair_props :
    let fObj := TauCeti.finiteSumObj ewSymF
    ewSymX.Nonempty ∧ IsClosed ewSymX ∧ Convex ℝ ewSymX ∧
    (∀ x ∈ ewSymX, ∀ y ∈ ewSymX, ‖x - y‖ ≤ 2) ∧
    (∀ i : Fin 2, ConvexOn ℝ univ (ewSymF i)) ∧ ConvexOn ℝ univ fObj ∧
    (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (ewSymF i) (ewSymG i)) ∧
    TauCeti.HasLipschitzGrad 1 fObj (TauCeti.finiteSumGrad ewSymG) ∧
    (∀ x, fObj x = (x 0 ^ 2 + 1) / 2) ∧ IsMinOn fObj univ (0 : EuclideanSpace ℝ (Fin 1)) := by
  intro fObj
  have hX := ew_interval_set_props (by norm_num : (-1 : ℝ) ≤ 1)
  have hfObj_eq : ∀ x : EuclideanSpace ℝ (Fin 1), fObj x = (x 0 ^ 2 + 1) / 2 := fun x ↦ by
    simp only [fObj, TauCeti.finiteSumObj_def, Fin.sum_univ_two, ewSymF]; norm_num; ring
  have hconv_comp : ∀ i : Fin 2, ConvexOn ℝ univ (ewSymF i) := fun i ↦ by
    rw [show ewSymF i = fun x ↦ (1 / 2 : ℝ) * (x 0 + if i.1 = 0 then (-1 : ℝ) else 1) ^ 2 by
      funext x; dsimp [ewSymF]; ring]
    exact ew_convexOn_shift_sq (by norm_num)
  have hsmooth_comp : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (ewSymF i) (ewSymG i) := fun i ↦ by
    have hs := ew_hasLipschitzGrad_shift_sq (a := (1 / 2 : ℝ)) (by norm_num)
      (if i.1 = 0 then (-1 : ℝ) else 1)
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      show (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * (x 0 + if i.1 = 0 then (-1 : ℝ) else 1) ^ 2) = ewSymF i by
        funext x; dsimp [ewSymF]; ring,
      show (fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2
        (fun _ ↦ 2 * (1 / 2 : ℝ) * (x 0 + if i.1 = 0 then (-1 : ℝ) else 1))) = ewSymG i by
        funext x; apply ew_ext_fin1; dsimp [ewSymG]; ring] at hs
    exact hs
  have hmin : IsMinOn fObj univ (0 : EuclideanSpace ℝ (Fin 1)) := fun x _ ↦ by
    change fObj 0 ≤ fObj x; rw [hfObj_eq, hfObj_eq]; simp only [PiLp.zero_apply]
    nlinarith [sq_nonneg (x 0)]
  refine ⟨hX.1, hX.2.1, hX.2.2.1, fun x hx y hy ↦ by linarith [hX.2.2.2 x hx y hy], hconv_comp,
    TauCeti.convexOn_finiteSumObj hconv_comp, hsmooth_comp,
    TauCeti.hasLipschitzGrad_finiteSumObj (by norm_num) hsmooth_comp, hfObj_eq, hmin⟩

private lemma ew_rho_2_sqrt2 : adaRho 2 (Real.sqrt 2) 1 = 4 * Real.sqrt 2 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [adaRho_def, Real.sqrt_one, mul_one,
    show (2 : ℝ) ^ 2 / Real.sqrt 2 = 2 * Real.sqrt 2 by field_simp [hpos.ne']; norm_num]
  ring

/-! ### 1. Missing Component Convexity in Kovalev's Variance Bound -/

/-- Counterexample showing that Kovalev et al.'s variance bound
`E[‖g_t‖^2] ≤ 4 L_max (f(w) - f*) + 4 L_max (f(x) - f*)` fails when `f` is convex and each
`f_i` is `L_max`-smooth, without convexity of the individual components `f_i`
(`Problem-Setup.tex`, `Proofs-AdaSVRG.tex`). Here `f_0(x) = -x^2`, `f_1(x) = (101 / 100) x^2`,
`L_max = 202 / 100`, `w = 0`, and `x = 1`, giving `404 / 10000 < 40402 / 10000`. -/
theorem erratum_kovalev_without_component_convexity :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {u | u 0 ∈ Icc (-1 : ℝ) 1}
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i u ↦ if i.1 = 0 then -(u 0 ^ 2) else (101 / 100 : ℝ) * u 0 ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i u ↦ WithLp.toLp 2 (fun _ ↦ if i.1 = 0 then -2 * u 0 else (202 / 100 : ℝ) * u 0)
    let Lmax : ℝ := 202 / 100
    let w : EuclideanSpace ℝ (Fin 1) := 0
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let wStar : EuclideanSpace ℝ (Fin 1) := 0
    let fObj := TauCeti.finiteSumObj f
    X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ 2) ∧
    0 < Lmax ∧ ConvexOn ℝ univ fObj ∧
    (∀ i : Fin 2, TauCeti.HasLipschitzGrad Lmax (f i) (g i)) ∧
    TauCeti.HasLipschitzGrad Lmax fObj (TauCeti.finiteSumGrad g) ∧
    w ∈ X ∧ x ∈ X ∧ wStar ∈ X ∧ IsMinOn fObj univ wStar ∧ ¬ ConvexOn ℝ univ (f 0) ∧
    4 * Lmax * (fObj w - fObj wStar) + 4 * Lmax * (fObj x - fObj wStar) <
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖svrgGrad g w x i‖ ^ 2 := by
  intro X f g Lmax w x wStar fObj
  have hX := ew_interval_set_props (by norm_num : (-1 : ℝ) ≤ 1)
  have hfObj_eq : ∀ u : EuclideanSpace ℝ (Fin 1), fObj u = (1 / 200 : ℝ) * u 0 ^ 2 := fun u ↦ by
    simp only [fObj, TauCeti.finiteSumObj_def, Fin.sum_univ_two, f]; norm_num; ring
  have hconv : ConvexOn ℝ univ fObj := by
    rw [show fObj = fun u ↦ (1 / 200 : ℝ) * u 0 ^ 2 + 0 * u 0 + 0 by
      funext u; rw [hfObj_eq]; ring]
    exact ew_convexOn_quad (by norm_num)
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad Lmax (f i) (g i) := fun i ↦ by
    fin_cases i
    · have hf0 : f 0 = fun u ↦ (-1 : ℝ) * u 0 ^ 2 + 0 * u 0 + 0 := by funext u; simp [f]
      have hg0 : g 0 = fun u ↦ WithLp.toLp 2 (fun _ ↦ 2 * (-1 : ℝ) * u 0 + 0) := by
        funext u; apply ew_ext_fin1; dsimp [g]; norm_num
      have h0 := ew_hasLipschitzGrad_quad (-1 : ℝ) 0 0
      rw [← hf0, ← hg0] at h0; exact h0.mono (by norm_num [Lmax])
    · have hf1 : f 1 = fun u ↦ (101 / 100 : ℝ) * u 0 ^ 2 + 0 * u 0 + 0 := by funext u; simp [f]
      have hg1 : g 1 = fun u ↦ WithLp.toLp 2 (fun _ ↦ 2 * (101 / 100 : ℝ) * u 0 + 0) := by
        funext u; apply ew_ext_fin1; dsimp [g]; norm_num
      have h1 := ew_hasLipschitzGrad_quad (101 / 100 : ℝ) 0 0
      rw [← hf1, ← hg1] at h1; exact h1.mono (by norm_num [Lmax])
  have hmin : IsMinOn fObj univ wStar := fun u _ ↦ by
    change fObj wStar ≤ fObj u; rw [hfObj_eq, hfObj_eq]
    simp only [wStar, PiLp.zero_apply]; nlinarith [sq_nonneg (u 0)]
  have hnotconv : ¬ ConvexOn ℝ univ (f 0) := by
    intro hc
    have hmid : (1 / 2 : ℝ) • EuclideanSpace.single 0 (-1 : ℝ) +
        (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 1)) := by
      apply ew_ext_fin1; simp
    have hineq := hc.2 (mem_univ (EuclideanSpace.single 0 (-1 : ℝ)))
      (mem_univ (EuclideanSpace.single 0 (1 : ℝ))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid] at hineq; simp [f, PiLp.zero_apply] at hineq; norm_num at hineq
  have hfail : 4 * Lmax * (fObj w - fObj wStar) + 4 * Lmax * (fObj x - fObj wStar) <
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖svrgGrad g w x i‖ ^ 2 := by
    have hs0 : (svrgGrad g w x 0) 0 = -2 := by
      simp [svrgGrad_eq, TauCeti.finiteSumGrad_def, g, w, x]
    have hs1 : (svrgGrad g w x 1) 0 = 202 / 100 := by
      simp [svrgGrad_eq, TauCeti.finiteSumGrad_def, g, w, x]
    rw [Fin.sum_univ_two, ew_norm_sq_eq, ew_norm_sq_eq, hs0, hs1, hfObj_eq w, hfObj_eq x]
    simp [w, x, PiLp.zero_apply]; norm_num [Lmax]
  exact ⟨hX.1, hX.2.1, hX.2.2.1, fun u hu v hv ↦ by linarith [hX.2.2.2 u hu v hv],
    by norm_num [Lmax], hconv, hsmooth,
    TauCeti.hasLipschitzGrad_finiteSumObj (by norm_num) hsmooth,
    ⟨by simp [w], by simp [w]⟩,
    by change (EuclideanSpace.single 0 (1 : ℝ)) 0 ∈ Icc (-1 : ℝ) 1; simp,
    ⟨by simp [wStar], by simp [wStar]⟩, hmin, hnotconv, hfail⟩

/-! ### 2. Constrained Minimizer without Vanishing Gradient (`∇f(w*) ≠ 0`) -/

/-- Counterexample showing that when `w* ∈ X` minimizes `f` only on the compact convex constraint
`X` (`IsMinOn f X w*`, without `∇f(w*) = 0`), `lemma:adasvrg-outerloop` (for `m = 1` and `m = 2`),
`thm:adasvrg-main` (`m = n = 1, K = 1`), and `thm:phase_trns` (both the `T = 1` deterministic
bound and the global `O(1)` claim) all fail (`Problem-Setup.tex`, `AdaSVRG.tex`,
`Adaptive-Termination.tex`). -/
theorem erratum_constrained_minimizer_breaks_adasvrg :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ 100 * x 0 + x 0 ^ 2 / 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 (fun _ ↦ 100 + x 0)
    let fObj := TauCeti.finiteSumObj f
    let wStar : EuclideanSpace ℝ (Fin 1) := 0
    let w₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let η : ℝ := (Real.sqrt 2)⁻¹
    let ρ : ℝ := adaRho 1 η 1
    X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ (∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ 1) ∧
    (∀ i : Fin 1, ConvexOn ℝ univ (f i)) ∧ ConvexOn ℝ univ fObj ∧
    (∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (f i) (g i)) ∧
    TauCeti.HasLipschitzGrad 1 fObj (TauCeti.finiteSumGrad g) ∧
    wStar ∈ X ∧ IsMinOn fObj X wStar ∧ ¬ IsMinOn fObj univ wStar ∧ w₀ ∈ X ∧ 0 < η ∧
    (∀ x ∈ X, (1 : ℝ)⁻¹ * ∑ i : Fin 1, ‖g i x - TauCeti.finiteSumGrad g x‖ ^ 2 = 0) ∧
    (ρ ^ 2 / 1 + ρ * Real.sqrt (fObj w₀ - fObj wStar) / Real.sqrt 1 <
      ∫ ω : Fin 1 → Fin 1, (fObj (adaSVRGOuter .scalar X g η 0 w₀ ω) - fObj wStar)
        ∂(unifMeasure (Fin 1 → Fin 1))) ∧
    (ρ ^ 2 / 2 + ρ * Real.sqrt (fObj w₀ - fObj wStar) / Real.sqrt 2 <
      ∫ ω : Fin 2 → Fin 1, (fObj (adaSVRGOuter .scalar X g η 0 w₀ ω) - fObj wStar)
        ∂(unifMeasure (Fin 2 → Fin 1))) ∧
    ((ρ ^ 2 * (1 + Real.sqrt 5) + ρ * Real.sqrt (2 * (fObj w₀ - fObj wStar))) / 1 <
      ∫ ω : Fin 1 → Fin 1 → Fin 1,
        (fObj (adaSVRGAvg .scalar X g (fun _ ↦ η) 0 w₀ ω) - fObj wStar)
          ∂(unifMeasure (Fin 1 → Fin 1 → Fin 1))) ∧
    (2 * ρ * Real.sqrt 1 <
      ∫ ω : Fin 1 → Fin 1, Real.sqrt (adaGradInnerScalar X g η w₀ ω 1).2
        ∂(unifMeasure (Fin 1 → Fin 1))) ∧
    (∀ C : ℝ, ∃ T : ℕ, C <
      ∫ ω : Fin T → Fin 1, Real.sqrt (adaGradInnerScalar X g η w₀ ω T).2
        ∂(unifMeasure (Fin T → Fin 1))) := by
  intro X f g fObj wStar w₀ η ρ
  have hX := ew_interval_set_props (by norm_num : (0 : ℝ) ≤ 1)
  have hfObj_eq : ∀ x : EuclideanSpace ℝ (Fin 1), fObj x = 100 * x 0 + x 0 ^ 2 / 2 := fun x ↦ by
    simp [fObj, TauCeti.finiteSumObj_def, f]
  have hconv_comp : ∀ i : Fin 1, ConvexOn ℝ univ (f i) := fun i ↦ by
    rw [show f i = fun x ↦ (1 / 2 : ℝ) * x 0 ^ 2 + 100 * x 0 + 0 by funext x; simp [f]; ring]
    exact ew_convexOn_quad (by norm_num)
  have hsmooth_comp : ∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (f i) (g i) := fun i ↦ by
    have hfn : f i = fun x ↦ (1 / 2 : ℝ) * x 0 ^ 2 + 100 * x 0 + 0 := by funext x; simp [f]; ring
    have hgn : g i = fun x ↦ WithLp.toLp 2 (fun _ ↦ 2 * (1 / 2 : ℝ) * x 0 + 100) := by
      funext x; apply ew_ext_fin1; dsimp [g]; ring
    have hs := ew_hasLipschitzGrad_quad (1 / 2 : ℝ) 100 0
    rw [← hfn, ← hgn, show 2 * |(1 / 2 : ℝ)| = 1 by norm_num] at hs; exact hs
  have hminX : IsMinOn fObj X wStar := fun x hx ↦ by
    change fObj wStar ≤ fObj x; rw [hfObj_eq, hfObj_eq]
    have hx0 : 0 ≤ x 0 := hx.1; simp only [wStar, PiLp.zero_apply]; nlinarith [sq_nonneg (x 0)]
  have hnotmin : ¬ IsMinOn fObj univ wStar := by
    intro hmin
    have hle := hmin (mem_univ (EuclideanSpace.single 0 (-1 : ℝ)))
    change fObj wStar ≤ fObj (EuclideanSpace.single 0 (-1 : ℝ)) at hle
    rw [hfObj_eq, hfObj_eq] at hle; simp [wStar] at hle; norm_num at hle
  have hw₀ : w₀ ∈ X := by change (EuclideanSpace.single 0 (1 : ℝ)) 0 ∈ Icc (0 : ℝ) 1; simp
  have hη_pos : 0 < η := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))
  have hf_wStar : fObj wStar = 0 := by rw [hfObj_eq]; simp [wStar]
  have hf_w₀ : fObj w₀ = 201 / 2 := by rw [hfObj_eq]; simp [w₀]; norm_num
  have hρ_eq : ρ = 2 * Real.sqrt 2 := by
    rw [show ρ = adaRho 1 η 1 from rfl, adaRho_def, Real.sqrt_one, mul_one,
      show η = (Real.sqrt 2)⁻¹ from rfl, one_pow, div_inv_eq_mul, one_mul,
      show 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 by
        field_simp [Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]; norm_num]
    ring
  have hρ_sq : ρ ^ 2 = 8 := by rw [hρ_eq, mul_pow]; norm_num
  have hsqrt5_lt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt402_lt : Real.sqrt 402 < 21 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt804_lt : 2 * Real.sqrt 2 * Real.sqrt (201 / 2) < 29 := by
    have h2 : (2 : ℝ) * Real.sqrt 2 = Real.sqrt 8 := by
      rw [show (2 : ℝ) * Real.sqrt 2 = Real.sqrt (2 ^ 2) * Real.sqrt 2 by
        rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]; norm_num
    rw [h2, ← Real.sqrt_mul (by norm_num), show 8 * (201 / 2 : ℝ) = 804 by norm_num,
      Real.sqrt_lt' (by norm_num)]; norm_num
  have hm1_outer : ∀ ω : Fin 1 → Fin 1, adaSVRGOuter .scalar X g η 0 w₀ ω = w₀ := fun ω ↦ by
    rw [adaSVRGOuter_def]; simp [adaSVRGInnerScalar_zero]
  have hfail_outer1 : ρ ^ 2 / 1 + ρ * Real.sqrt (fObj w₀ - fObj wStar) / Real.sqrt 1 <
      ∫ ω : Fin 1 → Fin 1, (fObj (adaSVRGOuter .scalar X g η 0 w₀ ω) - fObj wStar)
        ∂(unifMeasure (Fin 1 → Fin 1)) := by
    rw [ew_integral_unif_eq_const fun ω ↦ by rw [hm1_outer, hf_w₀, hf_wStar],
      hρ_sq, hρ_eq, hf_w₀, hf_wStar, sub_zero, Real.sqrt_one, div_one, div_one]; linarith
  have hm2_outer : ∀ ω : Fin 2 → Fin 1,
      (adaSVRGOuter .scalar X g η 0 w₀ ω) 0 = 1 - 1 / (2 * Real.sqrt 2) := fun ω ↦ by
    have hg_step : svrgGrad g w₀ w₀ (ω ⟨0, by norm_num⟩) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (101 : ℝ)) := by
      apply ew_ext_fin1; simp [svrgGrad_eq, TauCeti.finiteSumGrad_def, g, w₀]; norm_num
    have hx1_u : w₀ - (η / Real.sqrt (0 + ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (101 : ℝ))‖ ^ 2)) •
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (101 : ℝ)) = WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 - η) := by
      apply ew_ext_fin1
      rw [ew_norm_sq_eq, zero_add, show (WithLp.toLp 2 (fun _ : Fin 1 ↦ (101 : ℝ)) :
        EuclideanSpace ℝ (Fin 1)) 0 = 101 from rfl, Real.sqrt_sq (by norm_num)]
      simp [w₀]
    have hx1_mem : WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 - η) ∈ X := by
      have hsqrt2_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hη_lt1 : η < 1 := inv_lt_one_of_one_lt₀ hsqrt2_gt
      exact ⟨by linarith, by linarith⟩
    have hx1 : (adaSVRGInnerScalar X g η w₀ ω 1).1 = WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 - η) := by
      rw [adaSVRGInnerScalar_succ_of_lt _ _ _ _ _ (by norm_num), adaSVRGInnerScalar_zero,
        scalarAdaStep_def]
      dsimp only
      rw [hg_step, hx1_u, PaperLib.Optimization.convexProj_eq_self_of_mem hX.2.2.1 hx1_mem]
    rw [adaSVRGOuter_def]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, adaSVRGInnerScalar_zero, hx1]
    have hw₀_0 : w₀ 0 = 1 := by simp [w₀]
    change (2 : ℝ)⁻¹ * (w₀ 0 + (1 - η)) = 1 - 1 / (2 * Real.sqrt 2)
    rw [hw₀_0]; dsimp [η]; ring
  have hfail_outer2 : ρ ^ 2 / 2 + ρ * Real.sqrt (fObj w₀ - fObj wStar) / Real.sqrt 2 <
      ∫ ω : Fin 2 → Fin 1, (fObj (adaSVRGOuter .scalar X g η 0 w₀ ω) - fObj wStar)
        ∂(unifMeasure (Fin 2 → Fin 1)) := by
    rw [ew_integral_unif_eq_const fun ω ↦ by rw [hfObj_eq, hm2_outer, hf_wStar, sub_zero]]
    have hsqrt2_gt : 7 / 5 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hinv : 1 / (2 * Real.sqrt 2) < 5 / 14 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hlhs_gt : 60 < 100 * (1 - 1 / (2 * Real.sqrt 2)) +
        (1 - 1 / (2 * Real.sqrt 2)) ^ 2 / 2 := by
      nlinarith [sq_nonneg (1 - 1 / (2 * Real.sqrt 2))]
    have hterm2 : 2 * Real.sqrt 2 * Real.sqrt (201 / 2) / Real.sqrt 2 = Real.sqrt 402 := by
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      calc 2 * Real.sqrt 2 * Real.sqrt (201 / 2) / Real.sqrt 2
          = Real.sqrt (2 ^ 2) * Real.sqrt (201 / 2) := by
            field_simp [hsq2]; rw [Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (2 ^ 2 * (201 / 2)) := (Real.sqrt_mul (by norm_num) _).symm
        _ = Real.sqrt 402 := by norm_num
    rw [hρ_sq, hρ_eq, hf_w₀, hf_wStar, sub_zero, hterm2]; linarith
  have hfail_main :
      (ρ ^ 2 * (1 + Real.sqrt 5) + ρ * Real.sqrt (2 * (fObj w₀ - fObj wStar))) / 1 <
        ∫ ω : Fin 1 → Fin 1 → Fin 1,
          (fObj (adaSVRGAvg .scalar X g (fun _ ↦ η) 0 w₀ ω) - fObj wStar)
            ∂(unifMeasure (Fin 1 → Fin 1 → Fin 1)) := by
    have hcon : ∀ ω : Fin 1 → Fin 1 → Fin 1,
        fObj (adaSVRGAvg .scalar X g (fun _ ↦ η) 0 w₀ ω) - fObj wStar = 201 / 2 := fun ω ↦ by
      rw [adaSVRGAvg_def]
      simp only [Nat.cast_one, inv_one, one_smul, Fin.sum_univ_one, Fin.val_zero, zero_add]
      rw [adaSVRGOuterSeq_succ_of_lt .scalar X g (fun _ ↦ η) 0 w₀ ω (k := 0) (by norm_num),
        adaSVRGOuterSeq_zero, hm1_outer, hf_w₀, hf_wStar]; norm_num
    rw [ew_integral_unif_eq_const hcon, hρ_sq, hρ_eq, hf_w₀, hf_wStar, sub_zero,
      show 2 * (201 / 2 : ℝ) = 201 by norm_num, mul_assoc, ← Real.sqrt_mul (by norm_num),
      show (2 : ℝ) * 201 = 402 by norm_num]; linarith
  have hadaGrad_lb : ∀ (T : ℕ) (ω : Fin T → Fin 1) (t : ℕ), t ≤ T →
      (adaGradInnerScalar X g η w₀ ω t).1 ∈ X ∧
        10000 * (t : ℝ) ≤ (adaGradInnerScalar X g η w₀ ω t).2 := by
    intro T ω t; induction t with
    | zero => intro _; rw [adaGradInnerScalar_zero]; exact ⟨hw₀, by norm_num⟩
    | succ t ih =>
      intro ht; have htT : t < T := lt_of_lt_of_le (Nat.lt_succ_self t) ht
      obtain ⟨hx_mem, hG_lb⟩ := ih (Nat.le_of_lt htT)
      rw [adaGradInnerScalar_succ_of_lt _ _ _ _ _ htT, scalarAdaStep_def]; dsimp only
      have hg_sq : 10000 ≤ ‖g (ω ⟨t, htT⟩) (adaGradInnerScalar X g η w₀ ω t).1‖ ^ 2 := by
        rw [ew_norm_sq_eq]; change 10000 ≤ (100 + (adaGradInnerScalar X g η w₀ ω t).1 0) ^ 2
        nlinarith [hx_mem.1]
      refine ⟨PaperLib.Optimization.convexProj_mem hX.1 hX.2.1 hX.2.2.1 _, ?_⟩
      push_cast; linarith
  have hadaGrad_int_lb : ∀ T : ℕ, 100 * Real.sqrt T ≤
      ∫ ω : Fin T → Fin 1, Real.sqrt (adaGradInnerScalar X g η w₀ ω T).2
        ∂(unifMeasure (Fin T → Fin 1)) := fun T ↦ ew_le_integral_unif fun ω ↦ by
    have hlb := (hadaGrad_lb T ω T le_rfl).2
    calc 100 * Real.sqrt T = Real.sqrt (100 ^ 2) * Real.sqrt T := by
          rw [Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (100 ^ 2 * (T : ℝ)) := (Real.sqrt_mul (by norm_num) (T : ℝ)).symm
      _ ≤ Real.sqrt (adaGradInnerScalar X g η w₀ ω T).2 :=
          Real.sqrt_le_sqrt (by norm_num at hlb ⊢; exact hlb)
  have hfail_phase1 : 2 * ρ * Real.sqrt 1 <
      ∫ ω : Fin 1 → Fin 1, Real.sqrt (adaGradInnerScalar X g η w₀ ω 1).2
        ∂(unifMeasure (Fin 1 → Fin 1)) := by
    have h1 := hadaGrad_int_lb 1; simp only [Nat.cast_one, Real.sqrt_one, mul_one] at h1
    have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hρ_eq, Real.sqrt_one]; linarith
  have hfail_phase_unbdd : ∀ C : ℝ, ∃ T : ℕ, C <
      ∫ ω : Fin T → Fin 1, Real.sqrt (adaGradInnerScalar X g η w₀ ω T).2
        ∂(unifMeasure (Fin T → Fin 1)) := fun C ↦ by
    let M : ℝ := max C 0 / 100 + 1; refine ⟨Nat.ceil (M ^ 2), ?_⟩
    have hM_pos : 0 < M := by positivity
    have hmul : 100 * M ≤ 100 * Real.sqrt (Nat.ceil (M ^ 2) : ℝ) := mul_le_mul_of_nonneg_left
      ((Real.sqrt_sq hM_pos.le).symm.trans_le (Real.sqrt_le_sqrt (Nat.le_ceil _))) (by norm_num)
    have hC_lt : C < 100 * Real.sqrt (Nat.ceil (M ^ 2) : ℝ) := by
      have hmax : C ≤ max C 0 := le_max_left _ _
      have hM_eq : 100 * M = max C 0 + 100 := by dsimp [M]; ring
      linarith
    exact hC_lt.trans_le (hadaGrad_int_lb (Nat.ceil (M ^ 2)))
  exact ⟨hX.1, hX.2.1, hX.2.2.1, fun x hx y hy ↦ by linarith [hX.2.2.2 x hx y hy], hconv_comp,
    TauCeti.convexOn_finiteSumObj hconv_comp, hsmooth_comp,
    TauCeti.hasLipschitzGrad_finiteSumObj (by norm_num) hsmooth_comp, ⟨le_rfl, zero_le_one⟩,
    hminX, hnotmin, hw₀, hη_pos, fun x _ ↦ by simp [TauCeti.finiteSumGrad_def], hfail_outer1,
    hfail_outer2, hfail_main, hfail_phase1, hfail_phase_unbdd⟩

/-! ### 3. Unconditional Linear Rate in `thm:adasvrg-at` (b1) without `ε ≤ E[f(w_k) - f*]` -/

/-- Counterexample showing that `thm:adasvrg-at` case (b1) (`m_k = ⌈4 ρ^2 / ε⌉₊`) fails when `ε`
exceeds `f(w_0) - f*`, a silent assumption in `Proofs-AdaSVRG.tex` omitted from the theorem
statement (`Adaptive-Termination.tex`). Here `n = 2`, `X = [-1, 1]`, `f_0(x) = (x - 1)^2 / 2`,
`f_1(x) = (x + 1)^2 / 2`, `w_0 = 1`, `η = √2`, `ν = 128`, `ε = 128`, `m = 1`, `K = 1`, yielding
`3 / 8 < 1 / 2 = E[f(w_1) - f*]`. -/
theorem erratum_adaptive_termination_b1_unconditional :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-1 : ℝ) 1}
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i x ↦ (x 0 + if i.1 = 0 then (-1 : ℝ) else 1) ^ 2 / 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i x ↦ WithLp.toLp 2 (fun _ ↦ x 0 + if i.1 = 0 then (-1 : ℝ) else 1)
    let fObj := TauCeti.finiteSumObj f
    let wStar : EuclideanSpace ℝ (Fin 1) := 0
    let w₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let η : ℝ := Real.sqrt 2
    let ρ : ℝ := adaRho 2 η 1
    let ν : ℝ := adaNuScalar ρ
    let ε : ℝ := 128
    let m : ℕ := Nat.ceil (ν / ε)
    X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ (∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ 2) ∧
    (∀ i : Fin 2, ConvexOn ℝ univ (f i)) ∧ ConvexOn ℝ univ fObj ∧
    (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (g i)) ∧
    TauCeti.HasLipschitzGrad 1 fObj (TauCeti.finiteSumGrad g) ∧
    wStar ∈ X ∧ IsMinOn fObj univ wStar ∧ w₀ ∈ X ∧ 0 < η ∧ 0 < ε ∧ ν = 128 ∧ m = 1 ∧
    (3 / 4 : ℝ) ^ 1 * (fObj w₀ - fObj wStar) <
      ∫ ω : Fin 1 → Fin m → Fin 2,
        (fObj (adaSVRGOuterSeq .scalar X g (fun _ ↦ η) 0 w₀ ω 1) - fObj wStar)
          ∂(unifMeasure (Fin 1 → Fin m → Fin 2)) := by
  intro X f g fObj wStar w₀ η ρ ν ε m
  obtain ⟨hXne, hXcl, hXcv, hXdiam, hconv_comp, hconv, hsmooth_comp, hsmooth, hfObj_eq, hmin⟩ :=
    ew_sym_pair_props
  have hη_pos : 0 < η := Real.sqrt_pos.2 (by norm_num)
  have hρ_eq : ρ = 4 * Real.sqrt 2 := ew_rho_2_sqrt2
  have hν_eq : ν = 128 := by
    rw [show ν = adaNuScalar ρ from rfl, adaNuScalar_def, hρ_eq, mul_pow]; norm_num
  have hm_eq : m = 1 := by
    rw [show m = Nat.ceil (ν / ε) from rfl, hν_eq, show ε = 128 from rfl]; norm_num
  have hfail :
      (3 / 4 : ℝ) ^ 1 * (fObj w₀ - fObj wStar) <
        ∫ ω : Fin 1 → Fin m → Fin 2,
          (fObj (adaSVRGOuterSeq .scalar X g (fun _ ↦ η) 0 w₀ ω 1) - fObj wStar)
            ∂(unifMeasure (Fin 1 → Fin m → Fin 2)) := by
    have hcon : ∀ ω : Fin 1 → Fin m → Fin 2,
        fObj (adaSVRGOuterSeq .scalar X g (fun _ ↦ η) 0 w₀ ω 1) - fObj wStar = 1 / 2 := fun ω ↦ by
      rw [adaSVRGOuterSeq_succ_of_lt .scalar X g (fun _ ↦ η) 0 w₀ ω (k := 0) (by norm_num),
        adaSVRGOuterSeq_zero, adaSVRGOuter_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      have hsum1 : ∑ t : Fin m, (adaSVRGInnerScalar X g η w₀ (ω ⟨0, by norm_num⟩) t.1).1 =
          (adaSVRGInnerScalar X g η w₀ (ω ⟨0, by norm_num⟩) 0).1 :=
        Finset.sum_eq_single ⟨0, by omega⟩
          (fun t _ ht ↦ False.elim (ht (Fin.ext (Nat.lt_one_iff.1 (hm_eq ▸ t.2)))))
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
      rw [hsum1, adaSVRGInnerScalar_zero]; dsimp only
      rw [hm_eq, Nat.cast_one, inv_one, one_smul,
        show fObj w₀ = (w₀ 0 ^ 2 + 1) / 2 from hfObj_eq w₀,
        show fObj wStar = (wStar 0 ^ 2 + 1) / 2 from hfObj_eq wStar]
      simp [w₀, wStar]; norm_num
    rw [ew_integral_unif_eq_const hcon,
      show fObj w₀ = (w₀ 0 ^ 2 + 1) / 2 from hfObj_eq w₀,
      show fObj wStar = (wStar 0 ^ 2 + 1) / 2 from hfObj_eq wStar]
    simp [w₀, wStar]; norm_num
  exact ⟨hXne, hXcl, hXcv, hXdiam, hconv_comp, hconv, hsmooth_comp, hsmooth,
    ⟨by simp [wStar], by simp [wStar]⟩, hmin,
    by change (EuclideanSpace.single 0 (1 : ℝ)) 0 ∈ Icc (-1 : ℝ) 1; simp,
    hη_pos, by norm_num [ε], hν_eq, hm_eq, hfail⟩

/-! ### 4. AdaGrad Phase-Transition `O(√(t - T_0))` Bound at `t = T_0` -/

/-- Counterexample showing that the `thm:phase_trns` bound `E‖G_t‖_* = O(√(t - T_0))` for
`t ≥ T_0` fails at `t = T_0` whenever `E‖G_{T_0}‖_* > 0` (`Adaptive-Termination.tex`). Here
`n = 2`, `X = [-1, 1]`, `f_0(x) = (x - 1)^2 / 2`, `f_1(x) = (x + 1)^2 / 2`, `η = √2`,
`σ^2 = 1`, `T_0 = 32`, and `x_0 = 0`, giving `E‖G_{32}‖_* ≥ 1 > 0 = C √(32 - T_0)` for every
constant `C : ℝ`. -/
theorem erratum_phase_trns_at_T0 :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-1 : ℝ) 1}
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦
      (x 0 + if i.1 = 0 then (-1 : ℝ) else 1) ^ 2 / 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun i x ↦
      WithLp.toLp 2 (fun _ ↦ x 0 + if i.1 = 0 then (-1 : ℝ) else 1)
    let fObj := TauCeti.finiteSumObj f
    let wStar : EuclideanSpace ℝ (Fin 1) := 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let η : ℝ := Real.sqrt 2
    let σSq : ℝ := 1
    let ρ : ℝ := adaRho 2 η 1
    let T₀ : ℝ := adaPhaseT0Scalar ρ 1 σSq
    X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ (∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ 2) ∧
    (∀ i : Fin 2, ConvexOn ℝ univ (f i)) ∧ ConvexOn ℝ univ fObj ∧
    (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (g i)) ∧
    TauCeti.HasLipschitzGrad 1 fObj (TauCeti.finiteSumGrad g) ∧
    wStar ∈ X ∧ IsMinOn fObj univ wStar ∧ x₀ ∈ X ∧ 0 < η ∧ 0 < σSq ∧
    (∀ x ∈ X, (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖g i x - TauCeti.finiteSumGrad g x‖ ^ 2 ≤ σSq) ∧
    T₀ = 32 ∧
    ∀ C : ℝ, C * Real.sqrt ((32 : ℝ) - T₀) <
      ∫ ω : Fin 32 → Fin 2, Real.sqrt (adaGradInnerScalar X g η x₀ ω 32).2
        ∂(unifMeasure (Fin 32 → Fin 2)) := by
  intro X f g fObj wStar x₀ η σSq ρ T₀
  obtain ⟨hXne, hXcl, hXcv, hXdiam, hconv_comp, hconv, hsmooth_comp, hsmooth, _, hmin⟩ :=
    ew_sym_pair_props
  have hvar : ∀ x ∈ X,
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖g i x - TauCeti.finiteSumGrad g x‖ ^ 2 ≤ σSq := fun x _ ↦ by
    have hfg : (TauCeti.finiteSumGrad g x) 0 = x 0 := by
      simp [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, g]; ring
    have hd : ∀ i : Fin 2, ‖g i x - TauCeti.finiteSumGrad g x‖ ^ 2 = 1 := fun i ↦ by
      rw [ew_norm_sq_eq, PiLp.sub_apply, hfg]; change (g i x 0 - x 0) ^ 2 = 1
      fin_cases i <;> simp [g]
    rw [Fin.sum_univ_two, hd 0, hd 1]; norm_num [σSq]
  have hT₀_eq : T₀ = 32 := by
    rw [show T₀ = adaPhaseT0Scalar ρ 1 σSq from rfl, adaPhaseT0Scalar_def,
      show ρ = 4 * Real.sqrt 2 from ew_rho_2_sqrt2, show σSq = 1 from rfl, mul_pow]
    norm_num
  have hmono : ∀ (ω : Fin 32 → Fin 2) (t : ℕ), 1 ≤ t → t ≤ 32 →
      1 ≤ (adaGradInnerScalar X g η x₀ ω t).2 := by
    intro ω t; induction t with
    | zero => intro h0 _; omega
    | succ t ih =>
      intro _ ht
      rcases eq_or_ne t 0 with rfl | _
      · rw [adaGradInnerScalar_succ_of_lt _ _ _ _ _ (by norm_num), adaGradInnerScalar_zero,
          scalarAdaStep_def]; dsimp only
        have hsq1 : ‖g (ω ⟨0, by norm_num⟩) x₀‖ ^ 2 = 1 := by
          rw [ew_norm_sq_eq]; generalize ω ⟨0, by norm_num⟩ = idx; fin_cases idx <;> simp [g, x₀]
        rw [zero_add, hsq1]
      · have hle := ih (by omega) (by omega)
        rw [adaGradInnerScalar_succ_of_lt _ _ _ _ _ (by omega), scalarAdaStep_def]; dsimp only
        linarith [sq_nonneg ‖g (ω ⟨t, by omega⟩) (adaGradInnerScalar X g η x₀ ω t).1‖]
  have hint_ge : 1 ≤ ∫ ω : Fin 32 → Fin 2, Real.sqrt (adaGradInnerScalar X g η x₀ ω 32).2
      ∂(unifMeasure (Fin 32 → Fin 2)) :=
    ew_le_integral_unif fun ω ↦ Real.one_le_sqrt.2 (hmono ω 32 (by norm_num) le_rfl)
  exact ⟨hXne, hXcl, hXcv, hXdiam, hconv_comp, hconv, hsmooth_comp, hsmooth,
    ⟨by simp [wStar], by simp [wStar]⟩, hmin, ⟨by simp [x₀], by simp [x₀]⟩,
    Real.sqrt_pos.2 (by norm_num), by norm_num [σSq], hvar, hT₀_eq, fun C ↦ by
      rw [hT₀_eq, sub_self, Real.sqrt_zero, mul_zero]; linarith⟩

/-! ### 5. Full-Objective Armijo Misprint in `Problem-Setup.tex` -/

/-- Counterexample showing that using the full objective `f` instead of the sampled component
`f_i` in `alg:SVRG-Armijo` (`Problem-Setup.tex` misprint vs. `Proofs-Counterexample.tex`)
fails to reproduce `prop:line-search-counterexample` on `f(x) = a (x^2 + 1)`: for `c = 1 / 2`,
`x 0 ≠ 0`, and every `ηMax > 0`, the full-objective Armijo step strictly decreases `|x 0|`, and
whenever `1 / (2 * a) ≤ ηMax` it yields `η = 1 / (2 * a)` and `xNext 0 = 0`. -/
theorem erratum_armijo_full_obj_misprint {a ηMax : ℝ} (ha : 0 < a) (hηMax : 0 < ηMax) :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i x ↦ a * (x 0 + if i.1 = 0 then (-1 : ℝ) else 1) ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i x ↦ WithLp.toLp 2 (fun _ ↦ 2 * a * (x 0 + if i.1 = 0 then (-1 : ℝ) else 1))
    let fObj := TauCeti.finiteSumObj f
    (∀ i : Fin 2, ConvexOn ℝ univ (f i)) ∧
    (∀ i : Fin 2, TauCeti.HasLipschitzGrad (2 * a) (f i) (g i)) ∧
    ConvexOn ℝ univ fObj ∧
    TauCeti.HasLipschitzGrad (2 * a) fObj (TauCeti.finiteSumGrad g) ∧
    IsMinOn fObj univ 0 ∧
    ∀ (w x : EuclideanSpace ℝ (Fin 1)), x 0 ≠ 0 → ∀ i : Fin 2,
      let gVec := svrgGrad g w x i
      let ηStep := svrgArmijoLargestStep fObj ηMax (1 / 2 : ℝ) x gVec
      let xNext := x - ηStep • gVec
      |xNext 0| < |x 0| ∧ (1 / (2 * a) ≤ ηMax → ηStep = 1 / (2 * a) ∧ xNext 0 = 0) := by
  intro f g fObj
  have hfObj_eq : ∀ x : EuclideanSpace ℝ (Fin 1), fObj x = a * x 0 ^ 2 + 0 * x 0 + a := fun x ↦ by
    simp only [fObj, TauCeti.finiteSumObj_def, Fin.sum_univ_two, f]; norm_num; ring
  have hconv_comp : ∀ i : Fin 2, ConvexOn ℝ univ (f i) := fun _ ↦ ew_convexOn_shift_sq ha.le
  have hsmooth_comp : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (2 * a) (f i) (g i) := fun i ↦
    ew_hasLipschitzGrad_shift_sq ha.le (if i.1 = 0 then (-1 : ℝ) else 1)
  have hmin : IsMinOn fObj univ 0 := fun x _ ↦ by
    change fObj 0 ≤ fObj x; rw [hfObj_eq, hfObj_eq]; simp only [PiLp.zero_apply]
    nlinarith [sq_nonneg (x 0)]
  refine ⟨hconv_comp, hsmooth_comp, TauCeti.convexOn_finiteSumObj hconv_comp,
    TauCeti.hasLipschitzGrad_finiteSumObj (by norm_num) hsmooth_comp, hmin, fun w x hx0 i ↦ ?_⟩
  intro gVec ηStep xNext
  have hgVec_eq : gVec = WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * a * x 0) := by
    apply ew_ext_fin1
    simp only [gVec, svrgGrad_eq, TauCeti.finiteSumGrad_def, Fin.sum_univ_two, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, g]
    fin_cases i <;> norm_num <;> ring
  have hcond_iff : ∀ η : ℝ,
      svrgArmijoCondition fObj (1 / 2 : ℝ) x gVec η ↔
        4 * a ^ 2 * x 0 ^ 2 * η * (a * η - 1 / 2) ≤ 0 := fun η ↦ by
    rw [svrgArmijoCondition_iff, hgVec_eq, ew_norm_sq_eq, hfObj_eq, hfObj_eq]
    have hx_coord : (x - η • WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * a * x 0)) 0 =
        (1 - 2 * a * η) * x 0 := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change x 0 - η * (2 * a * x 0) = (1 - 2 * a * η) * x 0; ring
    rw [hx_coord, show (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * a * x 0) :
        EuclideanSpace ℝ (Fin 1)) 0 = 2 * a * x 0 from rfl, ← sub_nonpos,
      show a * ((1 - 2 * a * η) * x 0) ^ 2 + 0 * ((1 - 2 * a * η) * x 0) + a -
        (a * x 0 ^ 2 + 0 * x 0 + a - (1 / 2 : ℝ) * η * (2 * a * x 0) ^ 2) =
        4 * a ^ 2 * x 0 ^ 2 * η * (a * η - 1 / 2) by ring]
  have hpos_coeff : 0 < 4 * a ^ 2 * x 0 ^ 2 := by positivity
  have hηStep_eq : ηStep = min ηMax (1 / (2 * a)) := by
    refine svrgArmijoLargestStep_eq_of_max (le_min hηMax.le (by positivity))
      (min_le_left _ _) ?_ fun η' h0' hmax' hcond' ↦ ?_
    · rw [hcond_iff]
      have hmul := mul_le_mul_of_nonneg_left (min_le_right ηMax (1 / (2 * a))) ha.le
      rw [show a * (1 / (2 * a)) = 1 / 2 by field_simp [ha.ne']] at hmul
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hpos_coeff.le (le_min hηMax.le (by positivity))) (by linarith)
    · refine le_min hmax' ?_
      rcases eq_or_lt_of_le h0' with rfl | hpos'
      · positivity
      · rw [hcond_iff] at hcond'
        have hlin := nonpos_of_mul_nonpos_right hcond' (mul_pos hpos_coeff hpos')
        rw [le_div_iff₀ (by positivity)]; linarith
  have hηStep_pos : 0 < ηStep := hηStep_eq ▸ lt_min hηMax (by positivity)
  have hxNext_coord : xNext 0 = (1 - 2 * a * ηStep) * x 0 := by
    simp only [xNext, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgVec_eq]
    change x 0 - ηStep * (2 * a * x 0) = (1 - 2 * a * ηStep) * x 0; ring
  have hcoef_nonneg : 0 ≤ 1 - 2 * a * ηStep := by
    have hmul := mul_le_mul_of_nonneg_left (hηStep_eq ▸ min_le_right ηMax (1 / (2 * a)))
      (by positivity : (0 : ℝ) ≤ 2 * a)
    rw [show 2 * a * (1 / (2 * a)) = 1 by field_simp [ha.ne']] at hmul; linarith
  refine ⟨?_, fun hge ↦ ?_⟩
  · rw [hxNext_coord, abs_mul, abs_of_nonneg hcoef_nonneg]
    exact mul_lt_of_lt_one_left (abs_pos.2 hx0)
      (by linarith [show 0 < 2 * a * ηStep by positivity])
  · have heq : ηStep = 1 / (2 * a) := by rw [hηStep_eq, min_eq_right hge]
    refine ⟨heq, ?_⟩; rw [hxNext_coord, heq]; field_simp [ha.ne']; ring

/-! ### 6. Missing `ρ'` Factor in `lemma:adasvrg-outerloop-general` -/

private lemma ce6_sqrt_smul_one (r : ℝ) (hr : 0 ≤ r) :
    CFC.sqrt (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      Real.sqrt r • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hdiag : ∀ c : ℝ, 0 ≤ c →
      (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun c hc ↦ by
    rw [Matrix.nonneg_iff_posSemidef, show c • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.diagonal (fun _ ↦ c) by ext i j; fin_cases i; fin_cases j; simp]
    exact Matrix.PosSemidef.diagonal fun _ ↦ hc
  refine (CFC.sqrt_eq_iff _ _ (hdiag r hr) (hdiag _ (Real.sqrt_nonneg r))).2 ?_
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, one_mul, smul_smul, Real.mul_self_sqrt hr]

private lemma ce6_inv_smul_one {s : ℝ} (hs : s ≠ 0) :
    (s • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  Matrix.inv_eq_right_inv (by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, one_mul,
    smul_smul, inv_mul_cancel₀ hs, one_smul])

private lemma ce6_inner_bounds (full : Bool) (m : ℕ) (hm : m ≤ 10000)
    (X : Set (EuclideanSpace ℝ (Fin 1))) (hX_eq : X = {x | x 0 ∈ Icc (-1 : ℝ) 1})
    (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (hg_eq : ∀ i x, g i x = WithLp.toLp 2 (fun _ ↦ 1000 * x 0))
    (w : EuclideanSpace ℝ (Fin 1)) (hw : w = EuclideanSpace.single 0 (1 : ℝ))
    (ω : Fin m → Fin 1) :
    ∀ t : ℕ, t ≤ m →
      1 - (t : ℝ) / 100000 ≤ (adaSVRGInnerMatrix full X g 1 (10 ^ 16 : ℝ) w ω t).1 0 ∧
      (adaSVRGInnerMatrix full X g 1 (10 ^ 16 : ℝ) w ω t).1 0 ≤ 1 ∧
      ∃ g00 : ℝ, (10 ^ 16 : ℝ) ≤ g00 ∧
        (adaSVRGInnerMatrix full X g 1 (10 ^ 16 : ℝ) w ω t).2 =
          g00 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro t; induction t with
  | zero =>
    intro _; rw [adaSVRGInnerMatrix_zero, hw]; exact ⟨by norm_num, by simp, 10 ^ 16, le_rfl, rfl⟩
  | succ t ih =>
    intro ht; have ht_lt : t < m := lt_of_lt_of_le (Nat.lt_succ_self t) ht
    obtain ⟨hx_lo, hx_hi, g00, hg00, hG_eq⟩ := ih (Nat.le_of_lt ht_lt)
    rw [adaSVRGInnerMatrix_succ_of_lt _ _ _ _ _ _ _ ht_lt, matrixAdaStep_def]; dsimp only
    set x_t := (adaSVRGInnerMatrix full X g 1 (10 ^ 16 : ℝ) w ω t).1
    have hxt_lo : (9 / 10 : ℝ) ≤ x_t 0 := by
      have : (t : ℝ) ≤ 10000 := by exact_mod_cast ht_lt.le.trans hm
      linarith
    have hsvrg : svrgGrad g w x_t (ω ⟨t, ht_lt⟩) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ 1000 * x_t 0) := by
      apply ew_ext_fin1; simp [svrgGrad_eq, TauCeti.finiteSumGrad_def, hg_eq]
    have houter : adaOuterProd full (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1000 * x_t 0)) =
        (1000 * x_t 0) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      cases full <;> simp [adaOuterProd_def, Matrix.vecMulVec_apply, sq]
    set gNext : ℝ := g00 + (1000 * x_t 0) ^ 2
    have hgNext_ge : (10 ^ 16 : ℝ) ≤ gNext := by nlinarith [sq_nonneg (1000 * x_t 0)]
    have hgNext_pos : 0 < gNext := lt_of_lt_of_le (by norm_num) hgNext_ge
    have hsqrt_gNext_ge : (10 ^ 8 : ℝ) ≤ Real.sqrt gNext := by
      rw [show (10 ^ 8 : ℝ) = Real.sqrt ((10 ^ 8 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num at hgNext_ge ⊢; linarith)
    have hsqrt_pos : 0 < Real.sqrt gNext := Real.sqrt_pos.2 hgNext_pos
    have hlin_eq : ((Real.sqrt gNext)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1000 * x_t 0)) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1000 * x_t 0) / Real.sqrt gNext) := by
      apply ew_ext_fin1; simp [div_eq_mul_inv, mul_comm]
    set u := x_t -
      (1 : ℝ) • ((CFC.sqrt (gNext • (1 : Matrix (Fin 1) (Fin 1) ℝ)))⁻¹).toEuclideanLin
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1000 * x_t 0))
    have hu_coord : u 0 = x_t 0 - 1000 * x_t 0 / Real.sqrt gNext := by
      dsimp only [u]; rw [ce6_sqrt_smul_one gNext hgNext_pos.le,
        ce6_inv_smul_one hsqrt_pos.ne', hlin_eq]; simp
    have hstep_nonneg : 0 ≤ 1000 * x_t 0 / Real.sqrt gNext := by
      have : 0 ≤ x_t 0 := by linarith
      positivity
    have hstep_le : 1000 * x_t 0 / Real.sqrt gNext ≤ (1 / 100000 : ℝ) := by
      rw [div_le_iff₀ hsqrt_pos]; linarith
    have hu_lo : 1 - ((t + 1 : ℕ) : ℝ) / 100000 ≤ u 0 := by rw [hu_coord]; push_cast; linarith
    have hu_hi : u 0 ≤ 1 := by rw [hu_coord]; linarith
    have hu_mem : u ∈ X := by
      rw [hX_eq]; have : ((t + 1 : ℕ) : ℝ) ≤ 10000 := by exact_mod_cast ht.trans hm
      exact ⟨by linarith, hu_hi⟩
    rw [show (adaSVRGInnerMatrix full X g 1 (10 ^ 16 : ℝ) w ω t).2 +
        adaOuterProd full (svrgGrad g w x_t (ω ⟨t, ht_lt⟩)) =
        gNext • (1 : Matrix (Fin 1) (Fin 1) ℝ) by rw [hG_eq, hsvrg, houter, ← add_smul], hsvrg,
      PaperLib.Optimization.weightedProj_eq_self hu_mem]
    exact ⟨hu_lo, hu_hi, gNext, hgNext_ge, rfl⟩

private lemma ce6_bad_rhs_lt :
    let fObj := TauCeti.finiteSumObj (fun (_ : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) ↦
      500 * x 0 ^ 2)
    let ρ' : ℝ := adaRhoPrime 2 1 1 1000
    (ρ' ^ 2 + Real.sqrt ((1 : ℝ) * (10 ^ 16 : ℝ) / (4 * 1000))) / (10000 : ℝ) +
      ρ' * Real.sqrt (fObj (EuclideanSpace.single 0 (1 : ℝ)) - fObj 0) /
        Real.sqrt (10000 : ℝ) < 210 := by
  intro fObj ρ'
  have hρ' : ρ' = 6 * Real.sqrt 1000 := by
    rw [show ρ' = adaRhoPrime 2 1 1 1000 from rfl, adaRhoPrime_def]; norm_num
  have hsqrt1 : Real.sqrt ((1 : ℝ) * (10 ^ 16 : ℝ) / (4 * 1000)) < 1600000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt2 : Real.sqrt 500000 < 710 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hterm2 : ρ' * Real.sqrt (fObj (EuclideanSpace.single 0 (1 : ℝ)) - fObj 0) /
      Real.sqrt (10000 : ℝ) = 6 * Real.sqrt 500000 / 100 := by
    rw [hρ', show fObj (EuclideanSpace.single 0 (1 : ℝ)) - fObj 0 = 500 by
      simp [fObj, TauCeti.finiteSumObj_def], show Real.sqrt 10000 = 100 by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      mul_assoc, ← Real.sqrt_mul (by norm_num)]; norm_num
  rw [hterm2, show ρ' ^ 2 = 36000 by rw [hρ', mul_pow]; norm_num]; linarith

private lemma ce6_variant_lb (full : Bool) (m : ℕ) (hm0 : 0 < m) (hm : m ≤ 10000) :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-1 : ℝ) 1}
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ 500 * x 0 ^ 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 (fun _ ↦ 1000 * x 0)
    let fObj := TauCeti.finiteSumObj f
    405 ≤ ∫ ω : Fin m → Fin 1,
      (fObj (adaSVRGOuter (if full then .full else .diag) X g 1 (10 ^ 16 : ℝ)
        (EuclideanSpace.single 0 (1 : ℝ)) ω) - fObj 0) ∂(unifMeasure (Fin m → Fin 1)) := by
  intro X f g fObj; refine ew_le_integral_unif fun ω ↦ ?_
  set w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  set out := adaSVRGOuter (if full then .full else .diag) X g 1 (10 ^ 16 : ℝ) w ω
  have hcoord : ∀ t : Fin m, (9 / 10 : ℝ) ≤
      (adaSVRGInnerMatrix full X g 1 (10 ^ 16 : ℝ) w ω t.1).1 0 := fun t ↦ by
    have hbt := (ce6_inner_bounds full m hm X rfl g (fun _ _ ↦ rfl) w rfl ω t.1 t.2.le).1
    have : (t.1 : ℝ) ≤ 10000 := by exact_mod_cast (t.2.le.trans hm)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm0
  have hsum_ge : (m : ℝ) * (9 / 10) ≤
      ∑ t : Fin m, (adaSVRGInnerMatrix full X g 1 (10 ^ 16 : ℝ) w ω t.1).1 0 := by
    calc (m : ℝ) * (9 / 10) = ∑ _t : Fin m, (9 / 10 : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun t _ ↦ hcoord t
  have havg_ge : (9 / 10 : ℝ) ≤ out 0 := by
    dsimp only [out]; rw [adaSVRGOuter_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm0.ne')]
    have hmul : (9 / 10 : ℝ) ≤
        (m : ℝ)⁻¹ * ∑ t : Fin m, (adaSVRGInnerMatrix full X g 1 (10 ^ 16 : ℝ) w ω t.1).1 0 := by
      rw [← div_eq_inv_mul, le_div_iff₀ hm_pos]; linarith
    cases full <;> simpa [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul] using hmul
  rw [show fObj out - fObj 0 = 500 * out 0 ^ 2 by simp [fObj, TauCeti.finiteSumObj_def, f]]
  have hsq : (81 / 100 : ℝ) ≤ out 0 ^ 2 := by nlinarith [sq_nonneg (out 0 - 9 / 10)]
  exact (by norm_num : (405 : ℝ) ≤ 500 * (81 / 100)).trans
    (mul_le_mul_of_nonneg_left hsq (by norm_num))

/-- Counterexample showing that `lemma:adasvrg-outerloop-general` in `Proofs-AdaSVRG.tex` fails
for both the full-matrix and diagonal variants when `ρ'` is omitted from `√(d δ / (4 L_max))`:
with `d = 1`, `n = 1`, `X = [-1, 1]`, `f_0(x) = 500 x^2`, `L_max = 1000`, `w = 1`, `η = 1`,
`m = 10000`, and `δ = 10^16`, every inner iterate stays in `[9 / 10, 1]`, giving
`E[f(w_1) - f*] ≥ 405 > 210 > ((ρ')^2 + √(d δ / (4 L_max))) / m + ρ' √(f(w) - f*) / √m`. -/
theorem erratum_outerloop_general_missing_rho_prime :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-1 : ℝ) 1}
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ 500 * x 0 ^ 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 (fun _ ↦ 1000 * x 0)
    let fObj := TauCeti.finiteSumObj f
    let wStar : EuclideanSpace ℝ (Fin 1) := 0
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let Lmax : ℝ := 1000
    let D : ℝ := 2
    let η : ℝ := 1
    let δ : ℝ := 10 ^ 16
    let m : ℕ := 10000
    let ρ' : ℝ := adaRhoPrime D η 1 Lmax
    let badRhs : ℝ := (ρ' ^ 2 + Real.sqrt ((1 : ℝ) * δ / (4 * Lmax))) / (m : ℝ) +
      ρ' * Real.sqrt (fObj w - fObj wStar) / Real.sqrt (m : ℝ)
    X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ D) ∧
    (∀ i : Fin 1, ConvexOn ℝ univ (f i)) ∧ ConvexOn ℝ univ fObj ∧
    (∀ i : Fin 1, TauCeti.HasLipschitzGrad Lmax (f i) (g i)) ∧
    TauCeti.HasLipschitzGrad Lmax fObj (TauCeti.finiteSumGrad g) ∧
    wStar ∈ X ∧ IsMinOn fObj univ wStar ∧ w ∈ X ∧
    badRhs < 210 ∧
    (405 ≤ ∫ ω : Fin m → Fin 1, (fObj (adaSVRGOuter .full X g η δ w ω) - fObj wStar)
      ∂(unifMeasure (Fin m → Fin 1))) ∧
    badRhs < ∫ ω : Fin m → Fin 1, (fObj (adaSVRGOuter .full X g η δ w ω) - fObj wStar)
      ∂(unifMeasure (Fin m → Fin 1)) ∧
    (405 ≤ ∫ ω : Fin m → Fin 1, (fObj (adaSVRGOuter .diag X g η δ w ω) - fObj wStar)
      ∂(unifMeasure (Fin m → Fin 1))) ∧
    badRhs < ∫ ω : Fin m → Fin 1, (fObj (adaSVRGOuter .diag X g η δ w ω) - fObj wStar)
      ∂(unifMeasure (Fin m → Fin 1)) := by
  intro X f g fObj wStar w Lmax D η δ m ρ' badRhs
  have hX := ew_interval_set_props (by norm_num : (-1 : ℝ) ≤ 1)
  have hfObj_eq : ∀ x : EuclideanSpace ℝ (Fin 1), fObj x = 500 * x 0 ^ 2 := fun x ↦ by
    simp [fObj, TauCeti.finiteSumObj_def, f]
  have hconv_comp : ∀ i : Fin 1, ConvexOn ℝ univ (f i) := fun i ↦ by
    rw [show f i = fun x ↦ (500 : ℝ) * x 0 ^ 2 + 0 * x 0 + 0 by funext x; simp [f]]
    exact ew_convexOn_quad (by norm_num)
  have hsmooth_comp : ∀ i : Fin 1, TauCeti.HasLipschitzGrad Lmax (f i) (g i) := fun i ↦ by
    have hfn : f i = fun x ↦ (500 : ℝ) * x 0 ^ 2 + 0 * x 0 + 0 := by funext x; simp [f]
    have hgn : g i = fun x ↦ WithLp.toLp 2 (fun _ ↦ 2 * (500 : ℝ) * x 0 + 0) := by
      funext x; apply ew_ext_fin1; dsimp [g]; norm_num
    have hs := ew_hasLipschitzGrad_quad (500 : ℝ) 0 0
    rw [← hfn, ← hgn, show 2 * |(500 : ℝ)| = Lmax by norm_num [Lmax]] at hs; exact hs
  have hmin : IsMinOn fObj univ wStar := fun x _ ↦ by
    change fObj wStar ≤ fObj x; rw [hfObj_eq, hfObj_eq]
    simp only [wStar, PiLp.zero_apply]; nlinarith [sq_nonneg (x 0)]
  have hbad_lt : badRhs < 210 := ce6_bad_rhs_lt
  have hfull : 405 ≤ ∫ ω : Fin m → Fin 1, (fObj (adaSVRGOuter .full X g η δ w ω) - fObj wStar)
      ∂(unifMeasure (Fin m → Fin 1)) := ce6_variant_lb true m (by norm_num [m]) (by norm_num [m])
  have hdiag : 405 ≤ ∫ ω : Fin m → Fin 1, (fObj (adaSVRGOuter .diag X g η δ w ω) - fObj wStar)
      ∂(unifMeasure (Fin m → Fin 1)) := ce6_variant_lb false m (by norm_num [m]) (by norm_num [m])
  exact ⟨hX.1, hX.2.1, hX.2.2.1, fun u hu v hv ↦ by linarith [hX.2.2.2 u hu v hv],
    hconv_comp, TauCeti.convexOn_finiteSumObj hconv_comp, hsmooth_comp,
    TauCeti.hasLipschitzGrad_finiteSumObj (by norm_num) hsmooth_comp,
    ⟨by simp [wStar], by simp [wStar]⟩, hmin,
    by change (EuclideanSpace.single 0 (1 : ℝ)) 0 ∈ Icc (-1 : ℝ) 1; simp,
    hbad_lt, hfull, hbad_lt.trans_le (by linarith), hdiag, hbad_lt.trans_le (by linarith)⟩

end Papers.arxiv_2102_09645
