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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.ConditionalExpectation
public import PaperLib.Optimization.FirstOrder.StrongSmooth

import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Notation, Regularity Assumptions, and Constants for Shifted ODE ULD

Core spaces (`Euc d`, `Euc2 d`), unconditional and conditional `L_p` norms (`lpNorm`, `condLpNorm`),
potential regularity predicates (`HasC1ULDBounds`, `HasULDBounds`, `HasLipschitzHessian`,
`HasLipschitzThirdDeriv`), operator-norm bounds on `∇²f` and `∇³f`, and every explicit scalar
constant (`constC`, `constCB`, `constCK`, `constC1`–`constC11Paper`, `constLeadC1`) from
Section 2, Section 3.5, and Appendices B–D of Foster–Lyons–Oberhauser (`arXiv:2101.03446`).
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2101_03446

section Spaces

/-- Standard `d`-dimensional Euclidean space `ℝ^d` equipped with `InnerProductSpace ℝ`. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Phase space `ℝ^{2d}` represented as `PiLp 2` over two copies of `Euc d`, carrying the
canonical product inner product `‖vec2 x v‖² = ‖x‖² + ‖v‖²` and Borel measurable space. -/
abbrev Euc2 (d : ℕ) : Type := PiLp 2 (fun _ : Fin 2 ↦ Euc d)

/-- Construct a phase-space vector `(x, v) ∈ Euc2 d`. -/
def vec2 {d : ℕ} (x v : Euc d) : Euc2 d :=
  WithLp.toLp 2 ![x, v]

@[simp]
lemma vec2_zero {d : ℕ} (x v : Euc d) : vec2 x v 0 = x := rfl

@[simp]
lemma vec2_one {d : ℕ} (x v : Euc d) : vec2 x v 1 = v := rfl

lemma vec2_ext {d : ℕ} {z w : Euc2 d} (h0 : z 0 = w 0) (h1 : z 1 = w 1) : z = w := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1

@[simp]
lemma vec2_add {d : ℕ} (x₁ v₁ x₂ v₂ : Euc d) :
    vec2 x₁ v₁ + vec2 x₂ v₂ = vec2 (x₁ + x₂) (v₁ + v₂) := by
  apply vec2_ext <;> simp

@[simp]
lemma vec2_sub {d : ℕ} (x₁ v₁ x₂ v₂ : Euc d) :
    vec2 x₁ v₁ - vec2 x₂ v₂ = vec2 (x₁ - x₂) (v₁ - v₂) := by
  apply vec2_ext <;> simp

@[simp]
lemma vec2_neg {d : ℕ} (x v : Euc d) : -vec2 x v = vec2 (-x) (-v) := by
  apply vec2_ext <;> simp

@[simp]
lemma vec2_smul {d : ℕ} (c : ℝ) (x v : Euc d) :
    c • vec2 x v = vec2 (c • x) (c • v) := by
  apply vec2_ext <;> simp

@[simp]
lemma vec2_zero_zero {d : ℕ} : vec2 (0 : Euc d) 0 = 0 := by
  apply vec2_ext <;> simp

lemma norm_vec2_sq {d : ℕ} (x v : Euc d) :
    ‖vec2 x v‖ ^ 2 = ‖x‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp

lemma norm_vec2_eq {d : ℕ} (x v : Euc d) :
    ‖vec2 x v‖ = √(‖x‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [← norm_vec2_sq, Real.sqrt_sq (norm_nonneg _)]

lemma norm_fst_le_vec2 {d : ℕ} (z : Euc2 d) : ‖z 0‖ ≤ ‖z‖ := by
  have h2 : ‖z‖ ^ 2 = ∑ i : Fin 2, ‖z i‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ Euc d) z
  have h : ‖z 0‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [h2, Fin.sum_univ_two]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_of_sq_le_sq h (norm_nonneg _)

lemma norm_snd_le_vec2 {d : ℕ} (z : Euc2 d) : ‖z 1‖ ≤ ‖z‖ := by
  have h2 : ‖z‖ ^ 2 = ∑ i : Fin 2, ‖z i‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ Euc d) z
  have h : ‖z 1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [h2, Fin.sum_univ_two]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact le_of_sq_le_sq h (norm_nonneg _)

lemma inner_vec2 {d : ℕ} (x₁ v₁ x₂ v₂ : Euc d) :
    ⟪vec2 x₁ v₁, vec2 x₂ v₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪v₁, v₂⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

@[fun_prop]
lemma continuous_vec2 {d : ℕ} :
    Continuous (fun p : Euc d × Euc d ↦ vec2 p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ Euc d)).comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · simpa using continuous_fst
  · simpa using continuous_snd

@[fun_prop]
lemma measurable_vec2 {d : ℕ} :
    Measurable (fun p : Euc d × Euc d ↦ vec2 p.1 p.2) :=
  continuous_vec2.measurable

lemma measurable_vec2_apply {d : ℕ} {α : Type*} [MeasurableSpace α]
    {fx fv : α → Euc d} (hfx : Measurable fx) (hfv : Measurable fv) :
    Measurable (fun a ↦ vec2 (fx a) (fv a)) :=
  continuous_vec2.measurable.comp (hfx.prodMk hfv)

end Spaces

section LpNorms

/-- Unconditional `L_p` norm `‖X‖_{L_p} = (𝔼[‖X‖^p])^{1/p}` for a normed-space random variable. -/
noncomputable def lpNorm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (p : ℝ) (X : Ω → E) : ℝ :=
  (∫ ω, ‖X ω‖ ^ p ∂P) ^ (1 / p)

/-- Conditional `L_p` norm `‖X‖_{L_p(m)} = (max 0 (𝔼[‖X‖^p | m]))^{1/p}`, clamped at `0` so the
real power is everywhere nonnegative regardless of null-set choices of `condExp`. -/
noncomputable def condLpNorm {Ω E : Type*} {m₀ : MeasurableSpace Ω} [NormedAddCommGroup E]
    (P : Measure Ω) (m : MeasurableSpace Ω) (p : ℝ) (X : Ω → E) (ω : Ω) : ℝ :=
  (max 0 (P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω)) ^ (1 / p)

lemma lpNorm_nonneg {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (p : ℝ) (X : Ω → E) : 0 ≤ lpNorm P p X :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _

lemma condLpNorm_nonneg {Ω E : Type*} {m₀ : MeasurableSpace Ω} [NormedAddCommGroup E]
    (P : Measure Ω) (m : MeasurableSpace Ω) (p : ℝ) (X : Ω → E) (ω : Ω) :
    0 ≤ condLpNorm P m p X ω :=
  Real.rpow_nonneg (le_max_left 0 _) _

@[simp]
lemma lpNorm_zero {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) {p : ℝ} (hp : 0 < p) :
    lpNorm P p (fun _ : Ω ↦ (0 : E)) = 0 := by
  simp [lpNorm, hp.ne', Real.zero_rpow]

lemma lpNorm_const {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) [IsProbabilityMeasure P] {p : ℝ} (hp : 0 < p) (c : E) :
    lpNorm P p (fun _ : Ω ↦ c) = ‖c‖ := by
  simp only [lpNorm, integral_const, probReal_univ, smul_eq_mul, one_mul, one_div]
  exact Real.rpow_rpow_inv (norm_nonneg c) hp.ne'

lemma lpNorm_smul {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) {p : ℝ} (hp : 0 < p) (c : ℝ) (X : Ω → E) :
    lpNorm P p (fun ω ↦ c • X ω) = |c| * lpNorm P p X := by
  simp only [lpNorm, norm_smul, Real.norm_eq_abs, one_div]
  have hrw : (fun ω ↦ (|c| * ‖X ω‖) ^ p) = fun ω ↦ |c| ^ p * ‖X ω‖ ^ p := by
    ext ω
    exact Real.mul_rpow (abs_nonneg c) (norm_nonneg _)
  rw [hrw, integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    Real.rpow_rpow_inv (abs_nonneg c) hp.ne']

lemma lpNorm_neg {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (p : ℝ) (X : Ω → E) :
    lpNorm P p (fun ω ↦ -X ω) = lpNorm P p X := by
  simp [lpNorm]

lemma lpNorm_congr_ae {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} (p : ℝ) {X Y : Ω → E} (h : X =ᵐ[P] Y) :
    lpNorm P p X = lpNorm P p Y := by
  unfold lpNorm
  congr 1
  exact integral_congr_ae (h.mono fun _ hω ↦ by dsimp only; rw [hω])

lemma lpNorm_sq_eq_integral {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : Ω → E) :
    lpNorm P 2 X ^ 2 = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  unfold lpNorm
  have hnn : 0 ≤ ∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  simp

lemma lpNorm_rpow_eq_integral {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) {p : ℝ} (hp : 0 < p) (X : Ω → E) :
    lpNorm P p X ^ p = ∫ ω, ‖X ω‖ ^ p ∂P := by
  unfold lpNorm
  have hnn : 0 ≤ ∫ ω, ‖X ω‖ ^ p ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_mul hnn, one_div_mul_cancel hp.ne', Real.rpow_one]

lemma lpNorm_eq_sqrt_integral {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : Ω → E) :
    lpNorm P 2 X = √(∫ ω, ‖X ω‖ ^ 2 ∂P) := by
  unfold lpNorm
  rw [one_div, Real.sqrt_eq_rpow]
  simp

lemma condLpNorm_eq_of_nonneg {Ω E : Type*} {m₀ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {P : Measure Ω} {m : MeasurableSpace Ω} (p : ℝ) (X : Ω → E) :
    (fun ω ↦ (P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω) ^ (1 / p)) =ᵐ[P] condLpNorm P m p X := by
  have hnn : (0 : Ω → ℝ) ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω :=
    condExp_nonneg (ae_of_all P fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  filter_upwards [hnn] with ω hω
  simp only [Pi.zero_apply] at hω
  change (P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω) ^ (1 / p) =
    (max 0 (P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω)) ^ (1 / p)
  rw [max_eq_right hω]

lemma condLpNorm_rpow_eq_ae {Ω E : Type*} {m₀ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {P : Measure Ω} {m : MeasurableSpace Ω} {p : ℝ} (hp : 0 < p) (X : Ω → E) :
    (fun ω ↦ condLpNorm P m p X ω ^ p) =ᵐ[P] P[fun ω' ↦ ‖X ω'‖ ^ p | m] := by
  have hnn : (0 : Ω → ℝ) ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω :=
    condExp_nonneg (ae_of_all P fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  filter_upwards [hnn] with ω hω
  simp only [Pi.zero_apply] at hω
  change (max 0 (P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω) ^ (1 / p)) ^ p = P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω
  rw [max_eq_right hω, one_div]
  exact Real.rpow_inv_rpow hω hp.ne'

lemma measurable_condLpNorm {Ω E : Type*} {m₀ : MeasurableSpace Ω} [NormedAddCommGroup E]
    (P : Measure Ω) (m : MeasurableSpace Ω) (p : ℝ) (X : Ω → E) :
    Measurable[m] (condLpNorm P m p X) :=
  (measurable_const.max stronglyMeasurable_condExp.measurable).pow_const (1 / p)

lemma condLpNorm_const_of_stronglyMeasurable {Ω E : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    [SigmaFinite (P.trim hm)] {p : ℝ} (hp : 0 < p) {X : Ω → E}
    (hXm : StronglyMeasurable[m] X) (hX : Integrable (fun ω ↦ ‖X ω‖ ^ p) P) :
    condLpNorm P m p X =ᵐ[P] fun ω ↦ ‖X ω‖ := by
  have hnorm_m : StronglyMeasurable[m] (fun ω ↦ ‖X ω‖ ^ p) :=
    (hXm.norm.measurable.pow_const p).stronglyMeasurable
  have hce := condExp_of_stronglyMeasurable hm hnorm_m hX
  filter_upwards with ω
  change (max 0 (P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω)) ^ (1 / p) = ‖X ω‖
  rw [congrFun hce ω, max_eq_right (Real.rpow_nonneg (norm_nonneg _) p), one_div]
  exact Real.rpow_rpow_inv (norm_nonneg _) hp.ne'

end LpNorms

section PotentialRegularity

/-- Minimal `C^1` regularity assumptions for ULD (`thm:global_bounds`, `thm:growth_bounds`):
`f : Euc d → ℝ` is `C^1`, `m`-strongly convex (`0 < m`), and has `M`-Lipschitz gradient
(`0 ≤ M`, with `m ≤ M` when `d ≥ 1`). -/
structure HasC1ULDBounds {d : ℕ} (m M : ℝ) (f : Euc d → ℝ) : Prop where
  hm : 0 < m
  hM : 0 ≤ M
  contDiff : ContDiff ℝ 1 f
  strongConvex : StrongConvexOn univ m f
  lipGrad : TauCeti.HasLipschitzGrad M f (gradient f)

/-- Standard `C^2` regularity assumptions for ULD (`Section 2.1`): `f` is `C^2`, `m`-strongly
convex (`0 < m`), and has `M`-Lipschitz gradient (`0 ≤ M`). -/
structure HasULDBounds {d : ℕ} (m M : ℝ) (f : Euc d → ℝ) : Prop where
  hm : 0 < m
  hM : 0 ≤ M
  contDiff : ContDiff ℝ 2 f
  strongConvex : StrongConvexOn univ m f
  lipGrad : TauCeti.HasLipschitzGrad M f (gradient f)

lemma HasULDBounds.toHasC1ULDBounds {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) : HasC1ULDBounds m M f where
  hm := hf.hm
  hM := hf.hM
  contDiff := hf.contDiff.of_le (by norm_num)
  strongConvex := hf.strongConvex
  lipGrad := hf.lipGrad

/-- Hessian operator `∇²f(x) : Euc d →L[ℝ] Euc d` represented as the Fréchet derivative of
`gradient f` at `x`. -/
noncomputable def hessianOperator {d : ℕ} (f : Euc d → ℝ) (x : Euc d) :
    Euc d →L[ℝ] Euc d :=
  fderiv ℝ (gradient f) x

/-- Third derivative operator `∇³f(x) : Euc d →L[ℝ] (Euc d →L[ℝ] Euc d)` represented as the
Fréchet derivative of `x ↦ hessianOperator f x`. -/
noncomputable def thirdDerivMap {d : ℕ} (f : Euc d → ℝ) (x : Euc d) :
    Euc d →L[ℝ] (Euc d →L[ℝ] Euc d) :=
  fderiv ℝ (hessianOperator f) x

/-- Additional `M₂`-Lipschitz Hessian assumption (`Section 2.1` / `Appendix D.1`). -/
structure HasLipschitzHessian {d : ℕ} (M₂ : ℝ) (f : Euc d → ℝ) : Prop where
  hM₂ : 0 ≤ M₂
  lipHess : ∀ x y : Euc d, ‖hessianOperator f x - hessianOperator f y‖ ≤ M₂ * ‖x - y‖

/-- Additional `C^3` and `M₃`-Lipschitz third derivative assumption
(`Section 2.1` / `Appendix D.2`). We write `M₃` cleanly (avoiding the `M_2` typo in `.tex`). -/
structure HasLipschitzThirdDeriv {d : ℕ} (M₃ : ℝ) (f : Euc d → ℝ) : Prop where
  hM₃ : 0 ≤ M₃
  contDiff : ContDiff ℝ 3 f
  lipThird : ∀ x y : Euc d, ‖thirdDerivMap f x - thirdDerivMap f y‖ ≤ M₃ * ‖x - y‖

lemma HasC1ULDBounds.hasFDerivAt_gradient {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (x : Euc d) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
  hf.lipGrad.hasFDerivAt x

lemma HasC1ULDBounds.lipschitzWith_gradient {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) :
    LipschitzWith ⟨M, hf.hM⟩ (gradient f) :=
  lipschitzWith_iff_norm_sub_le.2 hf.lipGrad.lipschitz

lemma HasC1ULDBounds.norm_gradient_sub_le {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (x y : Euc d) :
    ‖gradient f x - gradient f y‖ ≤ M * ‖x - y‖ :=
  hf.lipGrad.lipschitz x y

lemma HasC1ULDBounds.mul_norm_sq_le_inner_grad_sub {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (x y : Euc d) :
    m * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ :=
  TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf.strongConvex
    hf.hasFDerivAt_gradient x y

lemma HasC1ULDBounds.m_le_M {d : ℕ} (hd : 0 < d) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) : m ≤ M := by
  let e : Euc d := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have h1 := hf.mul_norm_sq_le_inner_grad_sub e 0
  have h2 : ⟪gradient f e - gradient f 0, e - 0⟫_ℝ ≤
      ‖gradient f e - gradient f 0‖ * ‖e - 0‖ := real_inner_le_norm _ _
  have h3 : ‖gradient f e - gradient f 0‖ * ‖e - 0‖ ≤ M * ‖e - 0‖ ^ 2 := by
    calc
      ‖gradient f e - gradient f 0‖ * ‖e - 0‖ ≤ (M * ‖e - 0‖) * ‖e - 0‖ :=
        mul_le_mul_of_nonneg_right (hf.norm_gradient_sub_le e 0) (norm_nonneg _)
      _ = M * ‖e - 0‖ ^ 2 := by ring
  have hne : e ≠ 0 := by
    intro h0
    have := congrArg (fun v : Euc d ↦ v ⟨0, hd⟩) h0
    simp [e] at this
  have hpos : 0 < ‖e - 0‖ ^ 2 := by simpa using sq_pos_of_pos (norm_pos_iff.2 hne)
  nlinarith

lemma HasULDBounds.continuous_gradient {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) : Continuous (gradient f) :=
  hf.toHasC1ULDBounds.lipschitzWith_gradient.continuous

lemma HasULDBounds.contDiff_gradient {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) : ContDiff ℝ 1 (gradient f) :=
  hf.contDiff.gradient_right (by norm_num)

lemma HasULDBounds.differentiable_gradient {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) : Differentiable ℝ (gradient f) :=
  hf.contDiff_gradient.differentiable (by norm_num)

lemma HasULDBounds.hasFDerivAt_hessian {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (x : Euc d) :
    HasFDerivAt (gradient f) (hessianOperator f x) x :=
  (hf.differentiable_gradient x).hasFDerivAt

lemma HasULDBounds.continuous_hessianOperator {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) : Continuous (hessianOperator f) :=
  (hf.contDiff_gradient.continuous_fderiv (by norm_num)).congr (fun _ ↦ rfl)

lemma HasULDBounds.isSymmetric_hessianOperator {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (x : Euc d) :
    (hessianOperator f x : Euc d →ₗ[ℝ] Euc d).IsSymmetric :=
  TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall fun y ↦
      (hf.toHasC1ULDBounds.hasFDerivAt_gradient y).differentiableAt)
    (hf.hasFDerivAt_hessian x)

private lemma norm_fderiv_le_of_norm_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x : E} {L : ℝ} (hL : 0 ≤ L) (hg : ∀ y, ‖g y - g x‖ ≤ L * ‖y - x‖) :
    ‖fderiv ℝ g x‖ ≤ L := by
  by_cases hdiff : DifferentiableAt ℝ g x
  · refine ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ ?_
    have hderiv : HasDerivAt (g ∘ fun t : ℝ ↦ x + t • v) (fderiv ℝ g x v) 0 := by
      have hc : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hd0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact hdiff.hasFDerivAt
      exact hd0.comp_hasDerivAt 0 hc
    have hnorm : Filter.Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (g (x + t • v) - g x)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖fderiv ℝ g x v‖) := by
      have ht := hderiv.tendsto_slope_zero_right
      simpa [slope, sub_zero, vsub_eq_sub, Function.comp_apply] using ht.norm
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t⁻¹ • (g (x + t • v) - g x)‖ ≤ L * ‖v‖ := by
      filter_upwards [eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ht] with t ht
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
      have hl := hg (x + t • v)
      have hsub : x + t • v - x = t • v := by abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.le] at hl
      calc
        t⁻¹ * ‖g (x + t • v) - g x‖ ≤ t⁻¹ * (L * (t * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hl (inv_nonneg.2 ht.le)
        _ = L * ‖v‖ := by field_simp [ht.ne']
    exact le_of_tendsto hnorm hbound
  · simp [fderiv_zero_of_not_differentiableAt hdiff, hL]

lemma HasULDBounds.norm_hessianOperator_le {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (x : Euc d) :
    ‖hessianOperator f x‖ ≤ M :=
  norm_fderiv_le_of_norm_sub_le hf.hM fun y ↦ hf.toHasC1ULDBounds.norm_gradient_sub_le y x

lemma HasULDBounds.inner_hessian_bounds {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (x v : Euc d) :
    m * ‖v‖ ^ 2 ≤ ⟪hessianOperator f x v, v⟫_ℝ ∧
      ⟪hessianOperator f x v, v⟫_ℝ ≤ M * ‖v‖ ^ 2 := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ ⟪(gradient f ∘ fun t : ℝ ↦ x + t • v) t, v⟫_ℝ)
      ⟪hessianOperator f x v, v⟫_ℝ 0 := by
    have hg : HasDerivAt (gradient f ∘ fun t : ℝ ↦ x + t • v) (hessianOperator f x v) 0 := by
      have hc : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hd0 : HasFDerivAt (gradient f) (hessianOperator f x) (x + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact hf.hasFDerivAt_hessian x
      exact hd0.comp_hasDerivAt 0 hc
    simpa using hg.inner ℝ (hasDerivAt_const 0 v)
  have hlow : m * ‖v‖ ^ 2 ≤ ⟪hessianOperator f x v, v⟫_ℝ := by
    have hslope : ∀ t : ℝ, 0 < t →
        m * ‖v‖ ^ 2 ≤ t⁻¹ * (⟪gradient f (x + t • v), v⟫_ℝ - ⟪gradient f x, v⟫_ℝ) := by
      intro t ht
      have hm1 := hf.toHasC1ULDBounds.mul_norm_sq_le_inner_grad_sub (x + t • v) x
      have htv : x + t • v - x = t • v := by abel
      rw [htv, norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_right,
        inner_sub_left] at hm1
      have hdiv2 : (m * (t * ‖v‖) ^ 2) / t ^ 2 ≤
          (t * (⟪gradient f (x + t • v), v⟫_ℝ - ⟪gradient f x, v⟫_ℝ)) / t ^ 2 :=
        div_le_div_of_nonneg_right hm1 (sq_nonneg t)
      have hl : m * (t * ‖v‖) ^ 2 / t ^ 2 = m * ‖v‖ ^ 2 := by field_simp [ht.ne']
      have hr : t * (⟪gradient f (x + t • v), v⟫_ℝ - ⟪gradient f x, v⟫_ℝ) / t ^ 2 =
          t⁻¹ * (⟪gradient f (x + t • v), v⟫_ℝ - ⟪gradient f x, v⟫_ℝ) := by
        field_simp [ht.ne']
      rwa [hl, hr] at hdiv2
    have htend : Filter.Tendsto
        (fun t : ℝ ↦ t⁻¹ * (⟪gradient f (x + t • v), v⟫_ℝ - ⟪gradient f x, v⟫_ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪hessianOperator f x v, v⟫_ℝ) := by
      simpa [slope, sub_zero, vsub_eq_sub, smul_eq_mul, Function.comp_apply] using
        hderiv.tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, m * ‖v‖ ^ 2 ≤
        t⁻¹ * (⟪gradient f (x + t • v), v⟫_ℝ - ⟪gradient f x, v⟫_ℝ) :=
      eventually_nhdsWithin_of_forall fun t ht ↦ hslope t ht
    exact ge_of_tendsto htend hev
  have hupp : ⟪hessianOperator f x v, v⟫_ℝ ≤ M * ‖v‖ ^ 2 := by
    have hcs := real_inner_le_norm (hessianOperator f x v) v
    have h1 : ‖hessianOperator f x v‖ ≤ M * ‖v‖ :=
      (hessianOperator f x).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right (hf.norm_hessianOperator_le x) (norm_nonneg v))
    nlinarith [norm_nonneg v]
  exact ⟨hlow, hupp⟩

lemma HasLipschitzHessian.norm_thirdDerivMap_le {d : ℕ} {M₂ : ℝ} {f : Euc d → ℝ}
    (hf : HasLipschitzHessian M₂ f) (x : Euc d) :
    ‖thirdDerivMap f x‖ ≤ M₂ :=
  norm_fderiv_le_of_norm_sub_le hf.hM₂ fun y ↦ hf.lipHess y x

lemma HasLipschitzThirdDeriv.contDiff_hessianOperator {d : ℕ} {M₃ : ℝ} {f : Euc d → ℝ}
    (hf : HasLipschitzThirdDeriv M₃ f) : ContDiff ℝ 1 (hessianOperator f) := by
  have hgrad : ContDiff ℝ 2 (gradient f) := hf.contDiff.gradient_right (by norm_num)
  exact hgrad.fderiv_right (by norm_num)

lemma HasLipschitzThirdDeriv.differentiable_hessianOperator {d : ℕ} {M₃ : ℝ} {f : Euc d → ℝ}
    (hf : HasLipschitzThirdDeriv M₃ f) : Differentiable ℝ (hessianOperator f) :=
  hf.contDiff_hessianOperator.differentiable (by norm_num)

lemma HasLipschitzThirdDeriv.hasFDerivAt_thirdDeriv {d : ℕ} {M₃ : ℝ} {f : Euc d → ℝ}
    (hf : HasLipschitzThirdDeriv M₃ f) (x : Euc d) :
    HasFDerivAt (hessianOperator f) (thirdDerivMap f x) x :=
  (hf.differentiable_hessianOperator x).hasFDerivAt

lemma HasLipschitzThirdDeriv.continuous_thirdDerivMap {d : ℕ} {M₃ : ℝ} {f : Euc d → ℝ}
    (hf : HasLipschitzThirdDeriv M₃ f) : Continuous (thirdDerivMap f) :=
  (hf.contDiff_hessianOperator.continuous_fderiv (by norm_num)).congr (fun _ ↦ rfl)

lemma HasLipschitzThirdDeriv.thirdDerivMap_symm {d : ℕ} {M₃ : ℝ} {f : Euc d → ℝ}
    (hf : HasLipschitzThirdDeriv M₃ f) (x a b : Euc d) :
    thirdDerivMap f x a b = thirdDerivMap f x b a := by
  have hgrad : ContDiff ℝ 2 (gradient f) := hf.contDiff.gradient_right (by norm_num)
  have hdiff : ∀ y, HasFDerivAt (gradient f) (hessianOperator f y) y := fun y ↦
    ((hgrad.differentiable (by norm_num)) y).hasFDerivAt
  exact second_derivative_symmetric hdiff (hf.hasFDerivAt_thirdDeriv x) a b

end PotentialRegularity

section Constants

/-- Diffusion scale `σ = √(2 γ u)` (`Section 2.4`). -/
noncomputable def sigmaVal (γ u : ℝ) : ℝ := √(2 * γ * u)

/-- Coordinate change parameter `η = γ - λ` (`Section 2.4`). -/
def etaVal (γ lam : ℝ) : ℝ := γ - lam

/-- Contraction rate `α = (((γ - λ)² - u M) ∨ (u m - λ²)) / (γ - 2 λ)`
(`thm:the_estimates`, `eq:contraction_rate`). -/
noncomputable def alphaVal (γ u m M lam : ℝ) : ℝ :=
  max ((γ - lam) ^ 2 - u * M) (u * m - lam ^ 2) / (γ - 2 * lam)

/-- Standard `d`-dimensional normal `L_p` ratio `C(p)` for `p ∈ {2, 4, 8}` (`thm:bm_scaling`). -/
noncomputable def constC (d : ℕ) (p : ℕ) : ℝ :=
  if p = 2 then 1
  else if p = 4 then (1 + 2 * (d : ℝ)⁻¹) ^ ((1 : ℝ) / 4)
  else if p = 8 then
    (1 + 12 * (d : ℝ)⁻¹ + 44 * (d : ℝ)⁻¹ ^ 2 + 48 * (d : ℝ)⁻¹ ^ 3) ^ ((1 : ℝ) / 8)
  else 0

/-- Shifted Brownian bridge constant `C_B(p) = (1 + √5 / 5) C(p)` (`thm:bm_scaling`). -/
noncomputable def constCB (d p : ℕ) : ℝ :=
  (1 + √5 / 5) * constC d p

/-- Constant `C_K(p) = (√30 / 15) C(p)` for `H_n + 6 K_n` (`thm:bm_scaling`). -/
noncomputable def constCK (d p : ℕ) : ℝ :=
  (√30 / 15) * constC d p

/-- `C_1` from `thm:error_flow` (`Appendix B`). -/
noncomputable def constC1 (γ u M lam h : ℝ) : ℝ :=
  let η := etaVal γ lam
  (√2 * η / (η - lam)) * Real.exp (γ * h + (1 / 2) * u * M * h ^ 2) * (γ + u * M * h)

/-- `C_2(p)` from `thm:inside_estimate` (`Appendix C`). -/
noncomputable def constC2 (d p : ℕ) (γ u M h : ℝ) : ℝ :=
  sigmaVal γ u *
    ((2 / 3) * constCB d p + (1 / 2) * γ * constCK d p * h +
      (1 / 6) * u * M * constCK d p * h ^ 2) *
    Real.exp (γ * h + (1 / 2) * u * M * h ^ 2)

/-- `C_3(p)` from `thm:inside_estimate` (`Appendix C`). -/
noncomputable def constC3 (d p : ℕ) (γ u M h : ℝ) : ℝ :=
  constC2 d p γ u M h + sigmaVal γ u * constCK d p

/-- Paper's literal `C_4(p)` from `L1558` (omits `σ` on `C_B(p)`). -/
noncomputable def constC4Paper (d p : ℕ) (γ u M h : ℝ) : ℝ :=
  constCB d p + constC3 d p γ u M h * (γ + (1 / 2) * u * M * h) * h

/-- Repaired `C_4^{rep}(p) = σ C_B(p) + C_3(p)(γ + ½ u M h) h`. -/
noncomputable def constC4Rep (d p : ℕ) (γ u M h : ℝ) : ℝ :=
  sigmaVal γ u * constCB d p + constC3 d p γ u M h * (γ + (1 / 2) * u * M * h) * h

/-- `C_5(p)` from `thm:inside_mean_estimate` (`Appendix C`). -/
noncomputable def constC5 (d p : ℕ) (γ u M h : ℝ) : ℝ :=
  u * M * constC3 d p γ u M h * Real.exp (γ * h)

/-- `C_6(p, λ)` from `thm:first_local_estimate` (`Appendix C`). -/
noncomputable def constC6Lam (d p : ℕ) (γ u M lam h : ℝ) : ℝ :=
  (1 / 2) * u * M * constC3 d p γ u M h +
    (γ - lam) * (((4 / 35) * γ ^ 2 + (1 / 6) * u * M) * constC2 d p γ u M h +
      (1 / 6) * γ ^ 2 * sigmaVal γ u * constCK d p) * h +
    (1 / 24) * γ * u * M * (γ - lam) * constC3 d p γ u M h * h ^ 2

/-- `C_6` from `thm:first_local_estimate_y` (`Appendix C`). -/
noncomputable def constC6 (d : ℕ) (γ u M h : ℝ) : ℝ :=
  u * M * constC3 d 2 γ u M h +
    (1 / 6) * γ * ((γ ^ 2 + u * M) * constC2 d 2 γ u M h +
      γ ^ 2 * sigmaVal γ u * constCK d 2 +
      (1 / 4) * γ * u * M * constC3 d 2 γ u M h * h) * h

/-- `C_{|v|}(p)` from `thm:global_bounds` (`Appendix D`). -/
noncomputable def constCAbsV (d p : ℕ) (u : ℝ) : ℝ :=
  constC d p * √u

/-- Literal paper `C_{|\wv|}(p)` using `constC4Paper`. -/
noncomputable def constCAbsWVPaper (d p : ℕ) (γ u M h : ℝ) : ℝ :=
  constCAbsV d p u + constC4Paper d p γ u M h * √h

/-- Repaired `C_{|\wv|}^{rep}(p)` using `constC4Rep`. -/
noncomputable def constCAbsWVRep (d p : ℕ) (γ u M h : ℝ) : ℝ :=
  constCAbsV d p u + constC4Rep d p γ u M h * √h

/-- `C_x(p)` from `thm:growth_bounds` (`Appendix D`). -/
noncomputable def constCX (d p : ℕ) (u : ℝ) : ℝ :=
  constC d p * √u

/-- `C_{\wx}(p)` from `thm:growth_bounds` (`Appendix D`). -/
noncomputable def constCWX (d p : ℕ) (γ u M h : ℝ) : ℝ :=
  constCX d p u + constC3 d p γ u M h * √h

/-- `C_v(p)` for `p ∈ {2, 4}` from `thm:growth_bounds` (`Appendix D`). -/
noncomputable def constCV (d p : ℕ) (γ u M h : ℝ) : ℝ :=
  if p = 2 then
    sigmaVal γ u * constC d 2 + (γ * constCAbsV d 2 u + u * √M) * √h
  else
    sigmaVal γ u * constC d p + (γ * constCAbsV d p u + (3 : ℝ) ^ ((1 : ℝ) / 4) * u * √M) * √h

/-- Literal paper `C_{\wv}(p)` using `constC4Paper`. -/
noncomputable def constCWVPaper (d p : ℕ) (γ u M h : ℝ) : ℝ :=
  constCV d p γ u M h + constC4Paper d p γ u M h

/-- Repaired `C_{\wv}^{rep}(p)` using `constC4Rep`. -/
noncomputable def constCWVRep (d p : ℕ) (γ u M h : ℝ) : ℝ :=
  constCV d p γ u M h + constC4Rep d p γ u M h

/-- Literal `C_7` from `thm:fx_hessian_estimate` (`L1931-1932`). -/
noncomputable def constC7 (d : ℕ) (γ u M M₂ h : ℝ) : ℝ :=
  M₂ * ((1 / 6) * constC3 d 4 γ u M h * constCAbsWVPaper d 4 γ u M h +
      (4 / 35) * constC4Paper d 4 γ u M h * constCWX d 4 γ u M h +
      (1 / 6) * sigmaVal γ u * constCX d 4 u * constCK d 4) +
    M * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((8 / 105) * γ * constC4Paper d 2 γ u M h +
        (1 / 6) * γ * sigmaVal γ u * constCK d 2 +
        (1 / 24) * u * M * constC3 d 2 γ u M h * h)

/-- `C_8(λ)` from `thm:second_local_estimate` (`L1989`). -/
noncomputable def constC8Lam (d : ℕ) (γ u M M₂ lam h : ℝ) : ℝ :=
  u * constC7 d γ u M M₂ h +
    (γ - lam) * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((4 / 35) * γ ^ 2 * constC2 d 2 γ u M h +
        (1 / 6) * u * M * constC3 d 2 γ u M h +
        (1 / 6) * γ ^ 2 * sigmaVal γ u * constCK d 2 +
        (1 / 24) * γ * u * M * constC3 d 2 γ u M h * h)

/-- Literal paper `C_8` from `thm:second_local_estimate_y` (`L2022`). -/
noncomputable def constC8Paper (d : ℕ) (γ u M h : ℝ) : ℝ :=
  2 * u * constC6 d γ u M h +
    (1 / 6) * γ * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
      (γ ^ 2 * constC2 d 2 γ u M h + u * M * constC3 d 2 γ u M h +
        γ ^ 2 * sigmaVal γ u * constCK d 2 + (1 / 4) * γ * u * M * constC3 d 2 γ u M h * h)

/-- `C_8^{(1)}` from `thm:high_order_taylor` (`L2096`). -/
noncomputable def constC8_1 (d : ℕ) (u M₃ : ℝ) : ℝ :=
  (1 / 6) * M₃ * constCX d 4 u * constCAbsV d 8 u ^ 2

/-- `C_8^{(2)}` from `thm:high_order_taylor` (`L2097`), using repaired `constCAbsWVRep`. -/
noncomputable def constC8_2 (d : ℕ) (γ u M M₃ h : ℝ) : ℝ :=
  (1 / 6) * M₃ * constCWX d 4 γ u M h *
    (constCAbsWVRep d 8 γ u M h + sigmaVal γ u * constCK d 8 * √h) ^ 2

/-- `C_8 = C_8^{(1)} + C_8^{(2)}` from `thm:fx_third_estimate` (`L2134`). -/
noncomputable def constC8Third (d : ℕ) (γ u M M₃ h : ℝ) : ℝ :=
  constC8_1 d u M₃ + constC8_2 d γ u M M₃ h

/-- `C_9` from `thm:fx_third_estimate` (`L2136-2137`, with `p = 2` in `C_5(p)`). -/
noncomputable def constC9 (d : ℕ) (γ u M M₂ h : ℝ) : ℝ :=
  M₂ * ((2 / 9) * constCWVPaper d 4 γ u M h ^ 2 +
      (14 / 25) * constCWVPaper d 4 γ u M h * constCK d 4 +
      (1 / 2) * constCK d 4 ^ 2 +
      (1 / 6) * constCV d 4 γ u M h ^ 2) +
    (1 / 3) * M * constC5 d 2 γ u M h * (d : ℝ) ^ (-(1 / 2 : ℝ)) * √h +
    (1 / 3) * M₂ * constC5 d 4 γ u M h * constCAbsV d 4 u * h ^ ((3 : ℝ) / 2)

/-- `C_{10}(λ)` from `thm:third_local_estimate` (`L2182-2183`). -/
noncomputable def constC10Lam (d : ℕ) (γ u M M₂ M₃ lam h : ℝ) : ℝ :=
  let c8 := constC8Third d γ u M M₃ h
  let c9 := constC9 d γ u M M₂ h
  (1 / 4) * u * c8 + (1 / 3) * u * c9 * (d : ℝ) ^ (-(1 / 2 : ℝ)) +
    (1 / 24) * γ * u * M * (γ - lam) * constC3 d 2 γ u M h * (d : ℝ)⁻¹ * √h +
    u * (γ - lam) * ((1 / 20) * c8 + (1 / 12) * c9 * (d : ℝ) ^ (-(1 / 2 : ℝ))) * h +
    (1 / 60) * γ ^ 2 * (γ - lam) * constC5 d 2 γ u M h * (d : ℝ)⁻¹ * h ^ ((3 : ℝ) / 2)

/-- `C_{10}` from `thm:third_local_estimate_y` (`L2217-2218`). -/
noncomputable def constC10 (d : ℕ) (γ u M M₂ M₃ h : ℝ) : ℝ :=
  let c8 := constC8Third d γ u M M₃ h
  let c9 := constC9 d γ u M M₂ h
  (1 / 2) * u * c8 + (2 / 3) * u * c9 * (d : ℝ) ^ (-(1 / 2 : ℝ)) +
    (1 / 24) * γ ^ 2 * u * M * constC3 d 2 γ u M h * (d : ℝ)⁻¹ * √h +
    u * γ * ((1 / 20) * c8 + (1 / 12) * c9 * (d : ℝ) ^ (-(1 / 2 : ℝ))) * h +
    (1 / 60) * γ ^ 3 * constC5 d 2 γ u M h * (d : ℝ)⁻¹ * h ^ ((3 : ℝ) / 2)

/-- Literal paper `C_{11}` (`L2237`: uses `C_8^{third}` and omits `(C_8^{rep})^2` in term 3). -/
noncomputable def constC11Paper (d : ℕ) (γ u M M₂ M₃ lam h α : ℝ) : ℝ :=
  let c8 := constC8Third d γ u M M₃ h
  let c10 := constC10 d γ u M M₂ M₃ h
  let c1 := constC1 γ u M lam h
  (2 / α) * c10 ^ 2 + c8 ^ 2 * (d : ℝ)⁻¹ +
    (2 / α) * Real.exp (2 * α * h) * c1 ^ 2 * h * (d : ℝ)⁻¹

/-- Leading condition-number asymptotic constant `c_1^{(0)}` (`L759`). -/
noncomputable def constLeadC1 (γ u m M lam : ℝ) : ℝ :=
  2 * sigmaVal γ u * u * M * (√2 / 3 + (√10 + √15) / 15) /
    max ((γ - lam) ^ 2 - u * M) (u * m - lam ^ 2)

lemma sigmaVal_nonneg (γ u : ℝ) : 0 ≤ sigmaVal γ u :=
  Real.sqrt_nonneg _

lemma constC_nonneg (d p : ℕ) : 0 ≤ constC d p := by
  unfold constC
  split_ifs <;> positivity

lemma constC_two (d : ℕ) : constC d 2 = 1 := by simp [constC]

lemma constC_four (d : ℕ) : constC d 4 = (1 + 2 * (d : ℝ)⁻¹) ^ ((1 : ℝ) / 4) := by
  simp [constC]

lemma constC_eight (d : ℕ) :
    constC d 8 =
      (1 + 12 * (d : ℝ)⁻¹ + 44 * (d : ℝ)⁻¹ ^ 2 + 48 * (d : ℝ)⁻¹ ^ 3) ^ ((1 : ℝ) / 8) := by
  simp [constC]

lemma lpNorm_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (p : ℝ) (X : Ω → E) :
    lpNorm P p X = (∫ ω, ‖X ω‖ ^ p ∂P) ^ (1 / p) := rfl

lemma condLpNorm_def {Ω E : Type*} {m₀ : MeasurableSpace Ω} [NormedAddCommGroup E]
    (P : Measure Ω) (m : MeasurableSpace Ω) (p : ℝ) (X : Ω → E) (ω : Ω) :
    condLpNorm P m p X ω = (max 0 (P[fun ω' ↦ ‖X ω'‖ ^ p | m] ω)) ^ (1 / p) := rfl

lemma sigmaVal_def (γ u : ℝ) : sigmaVal γ u = √(2 * γ * u) := rfl
lemma etaVal_def (γ lam : ℝ) : etaVal γ lam = γ - lam := rfl
lemma alphaVal_def (γ u m M lam : ℝ) :
    alphaVal γ u m M lam = max ((γ - lam) ^ 2 - u * M) (u * m - lam ^ 2) / (γ - 2 * lam) := rfl
lemma constCB_def (d p : ℕ) : constCB d p = (1 + √5 / 5) * constC d p := rfl
lemma constCK_def (d p : ℕ) : constCK d p = (√30 / 15) * constC d p := rfl
lemma constC1_def (γ u M lam h : ℝ) :
    constC1 γ u M lam h =
      (√2 * etaVal γ lam / (etaVal γ lam - lam)) * Real.exp (γ * h + (1 / 2) * u * M * h ^ 2) *
        (γ + u * M * h) := rfl
lemma constC2_def (d p : ℕ) (γ u M h : ℝ) :
    constC2 d p γ u M h = sigmaVal γ u * ((2 / 3) * constCB d p + (1 / 2) * γ * constCK d p * h +
      (1 / 6) * u * M * constCK d p * h ^ 2) * Real.exp (γ * h + (1 / 2) * u * M * h ^ 2) := rfl
lemma constC3_def (d p : ℕ) (γ u M h : ℝ) :
    constC3 d p γ u M h = constC2 d p γ u M h + sigmaVal γ u * constCK d p := rfl
lemma constC4Paper_def (d p : ℕ) (γ u M h : ℝ) :
    constC4Paper d p γ u M h = constCB d p + constC3 d p γ u M h * (γ + (1 / 2) * u * M * h) * h :=
  rfl
lemma constC4Rep_def (d p : ℕ) (γ u M h : ℝ) :
    constC4Rep d p γ u M h =
      sigmaVal γ u * constCB d p + constC3 d p γ u M h * (γ + (1 / 2) * u * M * h) * h := rfl
lemma constC5_def (d p : ℕ) (γ u M h : ℝ) :
    constC5 d p γ u M h = u * M * constC3 d p γ u M h * Real.exp (γ * h) := rfl
lemma constC6Lam_def (d p : ℕ) (γ u M lam h : ℝ) :
    constC6Lam d p γ u M lam h = (1 / 2) * u * M * constC3 d p γ u M h +
      (γ - lam) * (((4 / 35) * γ ^ 2 + (1 / 6) * u * M) * constC2 d p γ u M h +
        (1 / 6) * γ ^ 2 * sigmaVal γ u * constCK d p) * h +
      (1 / 24) * γ * u * M * (γ - lam) * constC3 d p γ u M h * h ^ 2 := rfl
lemma constC6_def (d : ℕ) (γ u M h : ℝ) :
    constC6 d γ u M h = u * M * constC3 d 2 γ u M h +
      (1 / 6) * γ * ((γ ^ 2 + u * M) * constC2 d 2 γ u M h +
        γ ^ 2 * sigmaVal γ u * constCK d 2 +
        (1 / 4) * γ * u * M * constC3 d 2 γ u M h * h) * h := rfl
lemma constCAbsV_def (d p : ℕ) (u : ℝ) : constCAbsV d p u = constC d p * √u := rfl
lemma constCAbsWVPaper_def (d p : ℕ) (γ u M h : ℝ) :
    constCAbsWVPaper d p γ u M h = constCAbsV d p u + constC4Paper d p γ u M h * √h := rfl
lemma constCAbsWVRep_def (d p : ℕ) (γ u M h : ℝ) :
    constCAbsWVRep d p γ u M h = constCAbsV d p u + constC4Rep d p γ u M h * √h := rfl
lemma constCX_def (d p : ℕ) (u : ℝ) : constCX d p u = constC d p * √u := rfl
lemma constCWX_def (d p : ℕ) (γ u M h : ℝ) :
    constCWX d p γ u M h = constCX d p u + constC3 d p γ u M h * √h := rfl
lemma constCV_def (d p : ℕ) (γ u M h : ℝ) :
    constCV d p γ u M h = if p = 2 then
      sigmaVal γ u * constC d 2 + (γ * constCAbsV d 2 u + u * √M) * √h
    else sigmaVal γ u * constC d p +
      (γ * constCAbsV d p u + (3 : ℝ) ^ ((1 : ℝ) / 4) * u * √M) * √h := rfl
lemma constCWVPaper_def (d p : ℕ) (γ u M h : ℝ) :
    constCWVPaper d p γ u M h = constCV d p γ u M h + constC4Paper d p γ u M h := rfl
lemma constCWVRep_def (d p : ℕ) (γ u M h : ℝ) :
    constCWVRep d p γ u M h = constCV d p γ u M h + constC4Rep d p γ u M h := rfl
lemma constC7_def (d : ℕ) (γ u M M₂ h : ℝ) :
    constC7 d γ u M M₂ h = M₂ * ((1 / 6) * constC3 d 4 γ u M h * constCAbsWVPaper d 4 γ u M h +
        (4 / 35) * constC4Paper d 4 γ u M h * constCWX d 4 γ u M h +
        (1 / 6) * sigmaVal γ u * constCX d 4 u * constCK d 4) +
      M * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((8 / 105) * γ * constC4Paper d 2 γ u M h +
        (1 / 6) * γ * sigmaVal γ u * constCK d 2 +
        (1 / 24) * u * M * constC3 d 2 γ u M h * h) := rfl
lemma constC8Lam_def (d : ℕ) (γ u M M₂ lam h : ℝ) :
    constC8Lam d γ u M M₂ lam h = u * constC7 d γ u M M₂ h +
      (γ - lam) * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((4 / 35) * γ ^ 2 * constC2 d 2 γ u M h + (1 / 6) * u * M * constC3 d 2 γ u M h +
          (1 / 6) * γ ^ 2 * sigmaVal γ u * constCK d 2 +
          (1 / 24) * γ * u * M * constC3 d 2 γ u M h * h) := rfl
lemma constC8Paper_def (d : ℕ) (γ u M h : ℝ) :
    constC8Paper d γ u M h = 2 * u * constC6 d γ u M h +
      (1 / 6) * γ * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
        (γ ^ 2 * constC2 d 2 γ u M h + u * M * constC3 d 2 γ u M h +
          γ ^ 2 * sigmaVal γ u * constCK d 2 +
          (1 / 4) * γ * u * M * constC3 d 2 γ u M h * h) := rfl
lemma constC8_1_def (d : ℕ) (u M₃ : ℝ) :
    constC8_1 d u M₃ = (1 / 6) * M₃ * constCX d 4 u * constCAbsV d 8 u ^ 2 := rfl
lemma constC8_2_def (d : ℕ) (γ u M M₃ h : ℝ) :
    constC8_2 d γ u M M₃ h = (1 / 6) * M₃ * constCWX d 4 γ u M h *
      (constCAbsWVRep d 8 γ u M h + sigmaVal γ u * constCK d 8 * √h) ^ 2 := rfl
lemma constC8Third_def (d : ℕ) (γ u M M₃ h : ℝ) :
    constC8Third d γ u M M₃ h = constC8_1 d u M₃ + constC8_2 d γ u M M₃ h := rfl
lemma constC9_def (d : ℕ) (γ u M M₂ h : ℝ) :
    constC9 d γ u M M₂ h = M₂ * ((2 / 9) * constCWVPaper d 4 γ u M h ^ 2 +
        (14 / 25) * constCWVPaper d 4 γ u M h * constCK d 4 +
        (1 / 2) * constCK d 4 ^ 2 + (1 / 6) * constCV d 4 γ u M h ^ 2) +
      (1 / 3) * M * constC5 d 2 γ u M h * (d : ℝ) ^ (-(1 / 2 : ℝ)) * √h +
      (1 / 3) * M₂ * constC5 d 4 γ u M h * constCAbsV d 4 u * h ^ ((3 : ℝ) / 2) := rfl
lemma constC10Lam_def (d : ℕ) (γ u M M₂ M₃ lam h : ℝ) :
    constC10Lam d γ u M M₂ M₃ lam h = (1 / 4) * u * constC8Third d γ u M M₃ h +
      (1 / 3) * u * constC9 d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ)) +
      (1 / 24) * γ * u * M * (γ - lam) * constC3 d 2 γ u M h * (d : ℝ)⁻¹ * √h +
      u * (γ - lam) * ((1 / 20) * constC8Third d γ u M M₃ h +
        (1 / 12) * constC9 d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ))) * h +
      (1 / 60) * γ ^ 2 * (γ - lam) * constC5 d 2 γ u M h * (d : ℝ)⁻¹ * h ^ ((3 : ℝ) / 2) := rfl
lemma constC10_def (d : ℕ) (γ u M M₂ M₃ h : ℝ) :
    constC10 d γ u M M₂ M₃ h = (1 / 2) * u * constC8Third d γ u M M₃ h +
      (2 / 3) * u * constC9 d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ)) +
      (1 / 24) * γ ^ 2 * u * M * constC3 d 2 γ u M h * (d : ℝ)⁻¹ * √h +
      u * γ * ((1 / 20) * constC8Third d γ u M M₃ h +
        (1 / 12) * constC9 d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ))) * h +
      (1 / 60) * γ ^ 3 * constC5 d 2 γ u M h * (d : ℝ)⁻¹ * h ^ ((3 : ℝ) / 2) := rfl
lemma constC11Paper_def (d : ℕ) (γ u M M₂ M₃ lam h α : ℝ) :
    constC11Paper d γ u M M₂ M₃ lam h α = (2 / α) * constC10 d γ u M M₂ M₃ h ^ 2 +
      constC8Third d γ u M M₃ h ^ 2 * (d : ℝ)⁻¹ +
      (2 / α) * Real.exp (2 * α * h) * constC1 γ u M lam h ^ 2 * h * (d : ℝ)⁻¹ := rfl
lemma constLeadC1_def (γ u m M lam : ℝ) :
    constLeadC1 γ u m M lam = 2 * sigmaVal γ u * u * M * (√2 / 3 + (√10 + √15) / 15) /
      max ((γ - lam) ^ 2 - u * M) (u * m - lam ^ 2) := rfl

lemma one_le_constC_four (d : ℕ) : 1 ≤ constC d 4 := by
  rw [constC_four]
  exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num)

lemma one_le_constC_eight (d : ℕ) : 1 ≤ constC d 8 := by
  unfold constC
  have h82 : (8 : ℕ) ≠ 2 := by decide
  have h84 : (8 : ℕ) ≠ 4 := by decide
  simp only [h82, h84, ↓reduceIte]
  refine Real.one_le_rpow ?_ (by norm_num)
  have hpos : 0 ≤ 12 * (d : ℝ)⁻¹ + 44 * (d : ℝ)⁻¹ ^ 2 + 48 * (d : ℝ)⁻¹ ^ 3 := by positivity
  linarith

lemma constCB_nonneg (d p : ℕ) : 0 ≤ constCB d p :=
  mul_nonneg (by positivity) (constC_nonneg d p)

lemma constCK_nonneg (d p : ℕ) : 0 ≤ constCK d p :=
  mul_nonneg (by positivity) (constC_nonneg d p)

lemma constC2_nonneg (d p : ℕ) {γ u M h : ℝ}
    (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M) (hh : 0 ≤ h) :
    0 ≤ constC2 d p γ u M h := by
  unfold constC2
  have h1 := constCB_nonneg d p
  have h2 := constCK_nonneg d p
  have h3 := sigmaVal_nonneg γ u
  positivity

lemma constC3_nonneg (d p : ℕ) {γ u M h : ℝ}
    (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M) (hh : 0 ≤ h) :
    0 ≤ constC3 d p γ u M h :=
  add_nonneg (constC2_nonneg d p hγ hu hM hh)
    (mul_nonneg (sigmaVal_nonneg γ u) (constCK_nonneg d p))

lemma constC4Rep_nonneg (d p : ℕ) {γ u M h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hh : 0 ≤ h) :
    0 ≤ constC4Rep d p γ u M h := by
  unfold constC4Rep
  have h1 := sigmaVal_nonneg γ u
  have h2 := constCB_nonneg d p
  have h3 := constC3_nonneg d p hγ hu hM hh
  positivity

lemma constC4Paper_nonneg (d p : ℕ) {γ u M h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hh : 0 ≤ h) :
    0 ≤ constC4Paper d p γ u M h := by
  unfold constC4Paper
  have h1 := constCB_nonneg d p
  have h2 := constC3_nonneg d p hγ hu hM hh
  positivity

lemma constC4Rep_le_constC4Paper_of_sigma_le_one (d p : ℕ) {γ u M h : ℝ}
    (hσ : sigmaVal γ u ≤ 1) :
    constC4Rep d p γ u M h ≤ constC4Paper d p γ u M h := by
  unfold constC4Rep constC4Paper
  have h1 : sigmaVal γ u * constCB d p ≤ 1 * constCB d p :=
    mul_le_mul_of_nonneg_right hσ (constCB_nonneg d p)
  linarith

lemma constC5_nonneg (d p : ℕ) {γ u M h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M) (hh : 0 ≤ h) :
    0 ≤ constC5 d p γ u M h := by
  unfold constC5
  have h3 := constC3_nonneg d p hγ hu hM hh
  positivity

lemma constC7_nonneg (d : ℕ) {γ u M M₂ h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hM₂ : 0 ≤ M₂) (hh : 0 ≤ h) :
    0 ≤ constC7 d γ u M M₂ h := by
  unfold constC7 constCAbsWVPaper constCAbsV constCWX constCX
  have hC4 := constC_nonneg d 4
  have hC2 := constC_nonneg d 2
  have hCK4 := constCK_nonneg d 4
  have hCK2 := constCK_nonneg d 2
  have hC3_4 := constC3_nonneg d 4 hγ hu hM hh
  have hC3_2 := constC3_nonneg d 2 hγ hu hM hh
  have hC4p_4 := constC4Paper_nonneg d 4 hγ hu hM hh
  have hC4p_2 := constC4Paper_nonneg d 2 hγ hu hM hh
  have hσ := sigmaVal_nonneg γ u
  have hd : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  positivity

end Constants

end Papers.arxiv_2101_03446
