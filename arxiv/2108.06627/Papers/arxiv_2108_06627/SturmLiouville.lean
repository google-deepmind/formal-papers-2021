module

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Papers.arxiv_2108_06627.IntervalBridges

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Sturm–Liouville Weak Theory, Lax–Milgram, and `H²` Regularity

This module formalizes the continuous Sturm–Liouville boundary value problem for Sections 1, 2,
and 4 of Baiying Dong and Zhilin Li, *A simple third order compact finite element method for 1D BVP*
(`arXiv:2108.06627v1`), building on `Papers.arxiv_2108_06627.IntervalBridges`:

1. **Energy norm and continuous bilinear/linear forms**: `sturmLiouvilleEnergyNorm`,
   `sturmLiouvilleBilin`, `sturmLiouvilleBilinH10`, and `sturmLiouvilleLoad`, together with
   coercivity on `H¹₀(x_l, x_r)` and two-sided equivalence between the energy and `H¹` norms.
2. **Lax–Milgram well-posedness and `H²` elliptic regularity**: `IsSturmLiouvilleWeakSol`,
   `existsUnique_isSturmLiouvilleWeakSol`, `norm_le_of_isSturmLiouvilleWeakSol`,
   uniform `H²(x_l, x_r)` regularity (`exists_wkp_two_of_isSturmLiouvilleWeakSol`), the pointwise
   a.e. ODE identity (`sturmLiouville_ode_ae`, `h3Deriv2Rep_ae_eq_of_isSturmLiouvilleWeakSol`),
   and the classical-to-weak bridge (`isSturmLiouvilleWeakSol_of_contDiffOn`,
   `exists_isSturmLiouvilleWeakSol_of_contDiffOn`).

## Main declarations

* `sturmLiouvilleEnergyNorm`, `sturmLiouvilleBilin`,
  `sturmLiouvilleBilinH10`, `isCoercive_sturmLiouvilleBilinH10`,
  `sturmLiouvilleLoad`, `IsSturmLiouvilleWeakSol`,
  `existsUnique_isSturmLiouvilleWeakSol`,
  `exists_wkp_two_of_isSturmLiouvilleWeakSol`,
  `sturmLiouville_ode_ae`,
  `h3Deriv2Rep_ae_eq_of_isSturmLiouvilleWeakSol`,
  `isSturmLiouvilleWeakSol_of_contDiffOn`,
  `exists_isSturmLiouvilleWeakSol_of_contDiffOn`.

## Source correspondence

* `Third_order_1D_FEM_v1.tex` (`arXiv:2108.06627v1`):
  * Section 1 (lines 133–143): Sturm–Liouville BVP, ellipticity hypotheses,
    Lax–Milgram existence and uniqueness, and `H²(x_l, x_r)` solution regularity.
  * Section 2 (lines 157–171): homogeneous Dirichlet weak formulation on
    `H¹₀(x_l, x_r)`.
  * Section 4 (lines 254–277): solved second-derivative ODE identity for `H³(x_l, x_r)` solutions.

## Formalization notes

* In Section 1 (line 142), the text writes `x = x_r` twice ("specified at `x = x_r` or `x = x_r`")
  for the interval endpoints `x_l` and `x_r`; Section 2 (line 170) specifies the
  homogeneous two-point Dirichlet condition `u(x_l) = u(x_r) = 0` on `H¹₀(x_l, x_r)`.
* In Section 1 (lines 140–142), bare `L^∞(x_l, x_r)` regularity of `β` suffices for Lax–Milgram
  well-posedness in `H¹₀(x_l, x_r)`, whereas global `H²(x_l, x_r)` regularity requires weak
  differentiability of `β` (formalized here under the paper's Section 4 hypothesis
  `β ∈ C¹(x_l, x_r) ∩ H²(x_l, x_r)`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Interval NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

namespace Papers.arxiv_2108_06627

/-! ### Sturm–Liouville Weak Formulation, Lax–Milgram, and `H²` Regularity -/

section SturmLiouvilleWeakForm

/-- The Sturm–Liouville energy norm (or seminorm)
`‖w‖_e = √(∫_{x_l}^{x_r} (β(x) w'(x)² + q(x) w(x)²))` on `H¹(xl, xr)`. -/
def sturmLiouvilleEnergyNorm (xl xr : ℝ) (β q : ℝ → ℝ)
    (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) : ℝ :=
  Real.sqrt (∫ x in Ioo xl xr, (β x * (W1p.gradient w x) ^ 2 + q x * (W1p.value w x) ^ 2))

/-- Definitional formula for `sturmLiouvilleEnergyNorm`. -/
theorem sturmLiouvilleEnergyNorm_def (xl xr : ℝ) (β q : ℝ → ℝ)
    (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleEnergyNorm xl xr β q w =
      Real.sqrt (∫ x in Ioo xl xr,
        (β x * (W1p.gradient w x) ^ 2 + q x * (W1p.value w x) ^ 2)) := by
  rfl

/-- Nonnegativity of `sturmLiouvilleEnergyNorm`. -/
theorem sturmLiouvilleEnergyNorm_nonneg (xl xr : ℝ) (β q : ℝ → ℝ)
    (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    0 ≤ sturmLiouvilleEnergyNorm xl xr β q w :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem sturmLiouvilleEnergyNorm_zero (xl xr : ℝ) (β q : ℝ → ℝ) :
    sturmLiouvilleEnergyNorm xl xr β q 0 = 0 := by
  rw [sturmLiouvilleEnergyNorm_def]
  have hv : W1p.value (0 : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  have hg : W1p.gradient (0 : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) = 0 := by
    rw [← W1p.gradientL_apply, map_zero]
  have hae : (fun x ↦
      β x * (W1p.gradient (0 : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x) ^ 2 +
        q x * (W1p.value (0 : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x) ^ 2) =ᵐ[
      volume.restrict (Ioo xl xr)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo xl xr))] with x hx
    rw [hv, hg, hx, Pi.zero_apply]
    ring
  rw [integral_congr_ae hae]
  simp

@[simp, grind =]
theorem sturmLiouvilleEnergyNorm_neg (xl xr : ℝ) (β q : ℝ → ℝ)
    (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleEnergyNorm xl xr β q (-w) = sturmLiouvilleEnergyNorm xl xr β q w := by
  rw [sturmLiouvilleEnergyNorm_def, sturmLiouvilleEnergyNorm_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_neg_ae w, W1p.gradient_neg w ▸ Lp.coeFn_neg (W1p.gradient w)]
    with x hv hg
  dsimp only [Pi.neg_apply] at hv hg ⊢
  rw [hv, hg]
  ring

private lemma ae_norm_le_toLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : α → ℝ}
    (hc : MemLp c ∞ μ) : ∀ᵐ x ∂μ, ‖c x‖ ≤ ‖hc.toLp c‖ := by
  filter_upwards [hc.coeFn_toLp, Lp.ae_norm_le_norm_top (hc.toLp c)] with x hx hle
  rwa [← hx]

private def mulTopL2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : α → ℝ}
    (hc : MemLp c ∞ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 (hc.toLp c)

private lemma mulTopL2_coeFn_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : α → ℝ}
    (hc : MemLp c ∞ μ) (f : Lp ℝ 2 μ) :
    (mulTopL2 hc f : α → ℝ) =ᵐ[μ] fun x ↦ c x * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hc.toLp c) f,
    hc.coeFn_toLp] with x h1 h2
  rw [mulTopL2, ContinuousLinearMap.holderL_apply_apply, h1, h2, ContinuousLinearMap.mul_apply']

private lemma norm_mulTopL2_apply_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : α → ℝ}
    (hc : MemLp c ∞ μ) (f : Lp ℝ 2 μ) : ‖mulTopL2 hc f‖ ≤ ‖hc.toLp c‖ * ‖f‖ := by
  have h1 := (ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (r := 2) (hc.toLp c) f
  have h2 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun a b ↦ by simp [one_mul]
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) h2) (norm_nonneg _))

private lemma integrable_mul_l2_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : α → ℝ}
    (hc : MemLp c ∞ μ) (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ c x * (f x * g x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (mulTopL2 hc f) g).congr ?_
  filter_upwards [mulTopL2_coeFn_ae hc f] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx]
  ring

private lemma sturmLiouvilleRaw_eq_inner {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (u v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    (∫ x in Ioo xl xr,
        (β x * (W1p.gradient u x * W1p.gradient v x) +
          q x * (W1p.value u x * W1p.value v x))) =
      ⟪mulTopL2 hβ (W1p.gradient u), W1p.gradient v⟫_ℝ +
        ⟪mulTopL2 hq (W1p.value u), W1p.value v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def,
    integral_add (integrable_mul_l2_top hβ (W1p.gradient u) (W1p.gradient v))
      (integrable_mul_l2_top hq (W1p.value u) (W1p.value v))]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [mulTopL2_coeFn_ae hβ (W1p.gradient u)] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring
  · refine integral_congr_ae ?_
    filter_upwards [mulTopL2_coeFn_ae hq (W1p.value u)] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring

private lemma abs_sturmLiouvilleRaw_le {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (u v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    |∫ x in Ioo xl xr,
        (β x * (W1p.gradient u x * W1p.gradient v x) +
          q x * (W1p.value u x * W1p.value v x))| ≤
      (‖hβ.toLp β‖ + ‖hq.toLp q‖) * ‖u‖ * ‖v‖ := by
  rw [sturmLiouvilleRaw_eq_inner hβ hq u v]
  have h1 : |⟪mulTopL2 hβ (W1p.gradient u), W1p.gradient v⟫_ℝ| ≤
      ‖hβ.toLp β‖ * ‖u‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul (norm_mulTopL2_apply_le hβ _) (W1p.norm_gradient_le v)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
        (by gcongr; exact W1p.norm_gradient_le u)
  have h2 : |⟪mulTopL2 hq (W1p.value u), W1p.value v⟫_ℝ| ≤
      ‖hq.toLp q‖ * ‖u‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul (norm_mulTopL2_apply_le hq _) (W1p.norm_value_le v)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
        (by gcongr; exact W1p.norm_value_le u)
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- The continuous Sturm–Liouville bilinear form
`a(u, v) = ∫_{x_l}^{x_r} (β(x) u'(x) v'(x) + q(x) u(x) v(x)) dx` on `H¹(xl, xr)`. -/
def sturmLiouvilleBilin {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr))) :
    W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ]
      W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun u v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 ↦
        ∫ x in Ioo xl xr,
          (β x * (W1p.gradient u x * W1p.gradient v x) +
            q x * (W1p.value u x * W1p.value v x)))
      (fun u₁ u₂ v ↦ by
        simp only [sturmLiouvilleRaw_eq_inner hβ hq]
        simp only [← W1p.valueL_apply, ← W1p.gradientL_apply, map_add, inner_add_left]
        ring)
      (fun c u v ↦ by
        simp only [sturmLiouvilleRaw_eq_inner hβ hq]
        simp only [← W1p.valueL_apply, ← W1p.gradientL_apply, map_smul, real_inner_smul_left]
        ring)
      (fun u v₁ v₂ ↦ by
        simp only [sturmLiouvilleRaw_eq_inner hβ hq]
        simp only [← W1p.valueL_apply, ← W1p.gradientL_apply, map_add, inner_add_right]
        ring)
      (fun c u v ↦ by
        simp only [sturmLiouvilleRaw_eq_inner hβ hq]
        simp only [← W1p.valueL_apply, ← W1p.gradientL_apply, map_smul, real_inner_smul_right]
        ring))
    (‖hβ.toLp β‖ + ‖hq.toLp q‖)
    (fun u v ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs]
      exact abs_sturmLiouvilleRaw_le hβ hq u v)

/-- Definitional formula for `sturmLiouvilleBilin`. -/
theorem sturmLiouvilleBilin_def {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (u v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleBilin hβ hq u v =
      ∫ x in Ioo xl xr,
        (β x * (W1p.gradient u x * W1p.gradient v x) +
          q x * (W1p.value u x * W1p.value v x)) := by
  rfl

/-- Pointwise integral formula for `sturmLiouvilleBilin`. -/
@[grind =]
theorem sturmLiouvilleBilin_apply {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (u v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleBilin hβ hq u v =
      ∫ x in Ioo xl xr,
        (β x * (W1p.gradient u x * W1p.gradient v x) +
          q x * (W1p.value u x * W1p.value v x)) := by
  rfl

/-- The continuous Sturm–Liouville bilinear form restricted to `H¹₀(xl, xr) = W1p0 ... 2`. -/
def sturmLiouvilleBilinH10 {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr))) :
    W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ]
      W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun u v : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 ↦
        sturmLiouvilleBilin hβ hq u.1 v.1)
      (fun u₁ u₂ v ↦ by simp [map_add])
      (fun c u v ↦ by simp [map_smul])
      (fun u v₁ v₂ ↦ by simp [map_add])
      (fun c u v ↦ by simp [map_smul]))
    (‖hβ.toLp β‖ + ‖hq.toLp q‖)
    (fun u v ↦ by
      rw [LinearMap.mk₂_apply, sturmLiouvilleBilin_apply, Real.norm_eq_abs]
      change |∫ x in Ioo xl xr, _| ≤
        (‖hβ.toLp β‖ + ‖hq.toLp q‖) *
          ‖(u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ *
          ‖(v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖
      exact abs_sturmLiouvilleRaw_le hβ hq u.1 v.1)

/-- Definitional formula for `sturmLiouvilleBilinH10`. -/
theorem sturmLiouvilleBilinH10_def {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (u v : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleBilinH10 hβ hq u v =
      sturmLiouvilleBilin hβ hq (u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
        (v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) := by
  rfl

/-- Pointwise integral formula for `sturmLiouvilleBilinH10`. -/
@[grind =]
theorem sturmLiouvilleBilinH10_apply {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (u v : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleBilinH10 hβ hq u v =
      ∫ x in Ioo xl xr,
        (β x * (W1p.gradient (u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x *
            W1p.gradient (v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x) +
          q x * (W1p.value (u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x *
            W1p.value (v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x)) := by
  rw [sturmLiouvilleBilinH10_def, sturmLiouvilleBilin_apply]

/-- Symmetry of `sturmLiouvilleBilin`. -/
theorem sturmLiouvilleBilin_comm {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (u v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleBilin hβ hq u v = sturmLiouvilleBilin hβ hq v u := by
  rw [sturmLiouvilleBilin_apply, sturmLiouvilleBilin_apply]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

@[simp]
theorem sturmLiouvilleBilin_flip {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr))) :
    (sturmLiouvilleBilin hβ hq).flip = sturmLiouvilleBilin hβ hq := by
  ext u v
  exact sturmLiouvilleBilin_comm hβ hq v u

/-- Symmetry of `sturmLiouvilleBilinH10`. -/
theorem sturmLiouvilleBilinH10_comm {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (u v : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleBilinH10 hβ hq u v = sturmLiouvilleBilinH10 hβ hq v u :=
  sturmLiouvilleBilin_comm hβ hq u.1 v.1

@[simp]
theorem sturmLiouvilleBilinH10_flip {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr))) :
    (sturmLiouvilleBilinH10 hβ hq).flip = sturmLiouvilleBilinH10 hβ hq := by
  ext u v
  exact sturmLiouvilleBilinH10_comm hβ hq v u

/-- Pointwise continuity bound for `sturmLiouvilleBilin`. -/
theorem abs_sturmLiouvilleBilin_le {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (u v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    |sturmLiouvilleBilin hβ hq u v| ≤
      (‖hβ.toLp β‖ + ‖hq.toLp q‖) * ‖u‖ * ‖v‖ :=
  abs_sturmLiouvilleRaw_le hβ hq u v

/-- Operator-norm bound for `sturmLiouvilleBilin`. -/
theorem norm_sturmLiouvilleBilin_le {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr))) :
    ‖sturmLiouvilleBilin hβ hq‖ ≤ ‖hβ.toLp β‖ + ‖hq.toLp q‖ :=
  LinearMap.mkContinuous₂_norm_le _ (by positivity) _

/-- Operator-norm bound for `sturmLiouvilleBilinH10`. -/
theorem norm_sturmLiouvilleBilinH10_le {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr))) :
    ‖sturmLiouvilleBilinH10 hβ hq‖ ≤ ‖hβ.toLp β‖ + ‖hq.toLp q‖ :=
  LinearMap.mkContinuous₂_norm_le _ (by positivity) _

/-- For nonnegative coefficients `β ≥ 0` and `q ≥ 0` on `(xl, xr)`, the squared energy norm
equals the diagonal bilinear form `sturmLiouvilleBilin hβ hq w w`. -/
theorem sturmLiouvilleEnergyNorm_sq_eq {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hβ0 : ∀ x ∈ Ioo xl xr, 0 ≤ β x) (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleEnergyNorm xl xr β q w ^ 2 = sturmLiouvilleBilin hβ hq w w := by
  rw [sturmLiouvilleEnergyNorm_def, sturmLiouvilleBilin_apply]
  have hcongr : (∫ x in Ioo xl xr,
      (β x * (W1p.gradient w x) ^ 2 + q x * (W1p.value w x) ^ 2)) =
      ∫ x in Ioo xl xr,
        (β x * (W1p.gradient w x * W1p.gradient w x) +
          q x * (W1p.value w x * W1p.value w x)) :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [hcongr, Real.sq_sqrt]
  refine setIntegral_nonneg measurableSet_Ioo fun x hx ↦ add_nonneg ?_ ?_
  · exact mul_nonneg (hβ0 x hx) (mul_self_nonneg _)
  · exact mul_nonneg (hq0 x hx) (mul_self_nonneg _)

/-- Upper energy-norm bound in terms of the `H¹` norm on all of `W1p`. -/
theorem sturmLiouvilleEnergyNorm_le_mul_norm {xl xr : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleEnergyNorm xl xr β q w ≤
      Real.sqrt (‖hβ.toLp β‖ + ‖hq.toLp q‖) * ‖w‖ := by
  rw [sturmLiouvilleEnergyNorm_def]
  have hcongr : (∫ x in Ioo xl xr,
      (β x * (W1p.gradient w x) ^ 2 + q x * (W1p.value w x) ^ 2)) =
      sturmLiouvilleBilin hβ hq w w := by
    rw [sturmLiouvilleBilin_apply]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hcongr]
  have hle : sturmLiouvilleBilin hβ hq w w ≤ (‖hβ.toLp β‖ + ‖hq.toLp q‖) * ‖w‖ ^ 2 := by
    calc
      sturmLiouvilleBilin hβ hq w w ≤ |sturmLiouvilleBilin hβ hq w w| := le_abs_self _
      _ ≤ (‖hβ.toLp β‖ + ‖hq.toLp q‖) * ‖w‖ * ‖w‖ := abs_sturmLiouvilleBilin_le hβ hq w w
      _ = (‖hβ.toLp β‖ + ‖hq.toLp q‖) * ‖w‖ ^ 2 := by ring
  calc
    Real.sqrt (sturmLiouvilleBilin hβ hq w w)
        ≤ Real.sqrt ((‖hβ.toLp β‖ + ‖hq.toLp q‖) * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (‖hβ.toLp β‖ + ‖hq.toLp q‖) * ‖w‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg w)]

/-- Gradient-norm lower bound `β₀ * ‖W1p.gradient w‖ ^ 2 ≤ sturmLiouvilleBilin hβ hq w w`. -/
theorem mul_norm_gradient_sq_le_sturmLiouvilleBilin {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x) (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    β₀ * ‖W1p.gradient w‖ ^ 2 ≤ sturmLiouvilleBilin hβ hq w w := by
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w, ← MeasureTheory.integral_const_mul,
    sturmLiouvilleBilin_apply]
  refine integral_mono_ae (((Lp.memLp (W1p.gradient w)).norm.integrable_sq).const_mul β₀)
    ((integrable_mul_l2_top hβ (W1p.gradient w) (W1p.gradient w)).add
      (integrable_mul_l2_top hq (W1p.value w) (W1p.value w))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, sq_abs]
  have h1 : β₀ * (W1p.gradient w x) ^ 2 ≤ β x * (W1p.gradient w x * W1p.gradient w x) := by
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (hβ_ge x hx) (sq_nonneg _)
  have h2 : 0 ≤ q x * (W1p.value w x * W1p.value w x) :=
    mul_nonneg (hq0 x hx) (mul_self_nonneg _)
  linarith

/-- Quantitative `H¹` coercivity lower bound on `w1p0Submodule`. -/
theorem coercive_bound_sturmLiouvilleBilin_of_mem_w1p0 {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x) (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    {w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hw : w ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    (β₀ / (1 + (xr - xl) ^ 2)) * ‖w‖ ^ 2 ≤ sturmLiouvilleBilin hβ hq w w := by
  have hp := norm_sq_le_one_add_sq_mul_norm_gradient_sq_of_mem_w1p0 hw
  have hg := mul_norm_gradient_sq_le_sturmLiouvilleBilin hβ hq hβ_ge hq0 w
  have hden : 0 < 1 + (xr - xl) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  calc
    β₀ * ‖w‖ ^ 2 ≤ β₀ * ((1 + (xr - xl) ^ 2) * ‖W1p.gradient w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hp hβ₀.le
    _ = (β₀ * ‖W1p.gradient w‖ ^ 2) * (1 + (xr - xl) ^ 2) := by ring
    _ ≤ sturmLiouvilleBilin hβ hq w w * (1 + (xr - xl) ^ 2) :=
      mul_le_mul_of_nonneg_right hg hden.le

/-- Quantitative coercivity bound on `H¹₀(xl, xr) = W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2`. -/
theorem coercive_bound_sturmLiouvilleBilinH10 {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x) (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (u : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    (β₀ / (1 + (xr - xl) ^ 2)) * ‖u‖ ^ 2 ≤ sturmLiouvilleBilinH10 hβ hq u u := by
  rw [sturmLiouvilleBilinH10_def]
  exact coercive_bound_sturmLiouvilleBilin_of_mem_w1p0 hβ hq hβ₀ hβ_ge hq0 u.2

/-- **Coercivity of `sturmLiouvilleBilinH10`** under `β ≥ β₀ > 0` and `q ≥ 0` on `(xl, xr)`. -/
theorem isCoercive_sturmLiouvilleBilinH10 {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x) (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x) :
    IsCoercive (sturmLiouvilleBilinH10 hβ hq) := by
  refine ⟨β₀ / (1 + (xr - xl) ^ 2), by positivity, fun u ↦ ?_⟩
  simpa only [mul_assoc, ← sq] using coercive_bound_sturmLiouvilleBilinH10 hβ hq hβ₀ hβ_ge hq0 u

/-- Lower bound for `sturmLiouvilleEnergyNorm` in terms of `‖w‖` on `H¹₀(xl, xr)`. -/
theorem mul_norm_le_sturmLiouvilleEnergyNorm_of_mem_w1p0 {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x) (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    {w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hw : w ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    Real.sqrt (β₀ / (1 + (xr - xl) ^ 2)) * ‖w‖ ≤ sturmLiouvilleEnergyNorm xl xr β q w := by
  have hcoer := coercive_bound_sturmLiouvilleBilin_of_mem_w1p0 hβ hq hβ₀ hβ_ge hq0 hw
  rw [← sturmLiouvilleEnergyNorm_sq_eq hβ hq (fun x hx ↦ hβ₀.le.trans (hβ_ge x hx)) hq0 w] at hcoer
  have hsq := Real.sqrt_le_sqrt hcoer
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg w),
    Real.sqrt_sq (sturmLiouvilleEnergyNorm_nonneg xl xr β q w)] at hsq

/-- `H¹` norm bound in terms of `sturmLiouvilleEnergyNorm` on `H¹₀(xl, xr)`. -/
theorem norm_le_mul_sturmLiouvilleEnergyNorm_of_mem_w1p0 {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x) (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    {w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hw : w ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    ‖w‖ ≤ Real.sqrt ((1 + (xr - xl) ^ 2) / β₀) * sturmLiouvilleEnergyNorm xl xr β q w := by
  have hcoer := coercive_bound_sturmLiouvilleBilin_of_mem_w1p0 hβ hq hβ₀ hβ_ge hq0 hw
  rw [← sturmLiouvilleEnergyNorm_sq_eq hβ hq (fun x hx ↦ hβ₀.le.trans (hβ_ge x hx)) hq0 w] at hcoer
  have hden : 0 < 1 + (xr - xl) ^ 2 := by positivity
  have hle : ‖w‖ ^ 2 ≤ ((1 + (xr - xl) ^ 2) / β₀) * sturmLiouvilleEnergyNorm xl xr β q w ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ₀]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden] at hcoer
    linarith
  have hsq := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq (norm_nonneg w), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (sturmLiouvilleEnergyNorm_nonneg xl xr β q w)] at hsq

/-- Two-sided norm equivalence between `sturmLiouvilleEnergyNorm` and the `H¹` norm on
`H¹₀(xl, xr)`. -/
theorem sturmLiouvilleEnergyNorm_equiv_of_mem_w1p0 {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x) (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    {w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hw : w ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    Real.sqrt (β₀ / (1 + (xr - xl) ^ 2)) * ‖w‖ ≤ sturmLiouvilleEnergyNorm xl xr β q w ∧
      sturmLiouvilleEnergyNorm xl xr β q w ≤
        Real.sqrt (‖hβ.toLp β‖ + ‖hq.toLp q‖) * ‖w‖ :=
  ⟨mul_norm_le_sturmLiouvilleEnergyNorm_of_mem_w1p0 hβ hq hβ₀ hβ_ge hq0 hw,
    sturmLiouvilleEnergyNorm_le_mul_norm hβ hq w⟩

/-- The continuous linear load functional `L(v) = ∫_{x_l}^{x_r} f(x) v(x) dx` on `H¹₀(xl, xr)` for
`f ∈ L²(xl, xr)`. -/
def sturmLiouvilleLoad {xl xr : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr))) :
    StrongDual ℝ (W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :=
  (innerSL ℝ (hf.toLp f)).comp W1p0.valueL

/-- Definitional formula for `sturmLiouvilleLoad`. -/
theorem sturmLiouvilleLoad_def {xl xr : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    (v : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleLoad hf v =
      ⟪hf.toLp f, W1p.value (v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)⟫_ℝ := by
  rw [sturmLiouvilleLoad, ContinuousLinearMap.comp_apply, W1p0.valueL_apply, innerSL_apply_apply]

/-- Pointwise integral formula for `sturmLiouvilleLoad`. -/
@[grind =]
theorem sturmLiouvilleLoad_apply {xl xr : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    (v : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleLoad hf v =
      ∫ x in Ioo xl xr, f x * W1p.value (v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x := by
  rw [sturmLiouvilleLoad_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- Operator-norm bound `‖sturmLiouvilleLoad hf‖ ≤ ‖hf.toLp f‖`. -/
theorem norm_sturmLiouvilleLoad_le {xl xr : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr))) :
    ‖sturmLiouvilleLoad hf‖ ≤ ‖hf.toLp f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [sturmLiouvilleLoad_def, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (W1p.norm_value_le v.1) (norm_nonneg _))

/-- Homogeneous Dirichlet weak solution predicate for the 1D Sturm–Liouville BVP
`-(β u')' + q u = f` on `(xl, xr)`: `u ∈ H¹₀(xl, xr)` and
`∫ (β u' v' + q u v) = ∫ f v` for all `v ∈ H¹₀(xl, xr)`. -/
def IsSturmLiouvilleWeakSol (xl xr : ℝ) (β q f : ℝ → ℝ)
    (u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) : Prop :=
  u ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 ∧
    ∀ v ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      ∫ x in Ioo xl xr,
        (β x * (W1p.gradient u x * W1p.gradient v x) +
          q x * (W1p.value u x * W1p.value v x)) =
        ∫ x in Ioo xl xr, f x * W1p.value v x

/-- Definitional expansion of `IsSturmLiouvilleWeakSol`. -/
theorem isSturmLiouvilleWeakSol_def (xl xr : ℝ) (β q f : ℝ → ℝ)
    (u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    IsSturmLiouvilleWeakSol xl xr β q f u =
      (u ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 ∧
        ∀ v ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
          ∫ x in Ioo xl xr,
            (β x * (W1p.gradient u x * W1p.gradient v x) +
              q x * (W1p.value u x * W1p.value v x)) =
            ∫ x in Ioo xl xr, f x * W1p.value v x) := by
  rfl

theorem isSturmLiouvilleWeakSol_iff {xl xr : ℝ} {β q f : ℝ → ℝ}
    {u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2} :
    IsSturmLiouvilleWeakSol xl xr β q f u ↔
      u ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 ∧
        ∀ v ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
          ∫ x in Ioo xl xr,
            (β x * (W1p.gradient u x * W1p.gradient v x) +
              q x * (W1p.value u x * W1p.value v x)) =
            ∫ x in Ioo xl xr, f x * W1p.value v x := by
  rfl

/-- Characterization of `IsSturmLiouvilleWeakSol` via `sturmLiouvilleBilinH10` and
`sturmLiouvilleLoad`. -/
theorem isSturmLiouvilleWeakSol_iff_bilinH10 {xl xr : ℝ} {β q f : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2} :
    IsSturmLiouvilleWeakSol xl xr β q f u ↔
      ∃ hu : u ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
        ∀ v : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
          sturmLiouvilleBilinH10 hβ hq ⟨u, hu⟩ v = sturmLiouvilleLoad hf v := by
  rw [isSturmLiouvilleWeakSol_iff]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨hu, fun v ↦ ?_⟩, fun ⟨hu, h⟩ ↦ ⟨hu, fun v hv ↦ ?_⟩⟩
  · rw [sturmLiouvilleBilinH10_apply, sturmLiouvilleLoad_apply]
    exact h v.1 v.2
  · have hv' := h ⟨v, hv⟩
    rwa [sturmLiouvilleBilinH10_apply, sturmLiouvilleLoad_apply] at hv'

/-- **Lax–Milgram existence and uniqueness** for the homogeneous Dirichlet Sturm–Liouville weak
formulation on `(xl, xr)`. -/
theorem existsUnique_isSturmLiouvilleWeakSol {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr))) :
    ∃! u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2, IsSturmLiouvilleWeakSol xl xr β q f u := by
  have hcoer := isCoercive_sturmLiouvilleBilinH10 hβ hq hβ₀ hβ_ge hq0
  obtain ⟨u₀, hu₀, huniq⟩ := hcoer.existsUnique_forall_eq (sturmLiouvilleLoad hf)
  refine ⟨u₀.1, (isSturmLiouvilleWeakSol_iff_bilinH10 hβ hq hf).2 ⟨u₀.2, hu₀⟩, fun w hw ↦ ?_⟩
  obtain ⟨hw_mem, hw_eq⟩ := (isSturmLiouvilleWeakSol_iff_bilinH10 hβ hq hf).1 hw
  exact congrArg Subtype.val (huniq ⟨w, hw_mem⟩ hw_eq)

/-- A priori `H¹` stability bound for any Sturm–Liouville weak solution. -/
theorem norm_le_of_isSturmLiouvilleWeakSol {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleWeakSol xl xr β q f u) :
    ‖u‖ ≤ ((1 + (xr - xl) ^ 2) / β₀) * ‖hf.toLp f‖ := by
  have hcoer := isCoercive_sturmLiouvilleBilinH10 hβ hq hβ₀ hβ_ge hq0
  obtain ⟨hu_mem, hu_eq⟩ := (isSturmLiouvilleWeakSol_iff_bilinH10 hβ hq hf).1 hu
  have heq : (⟨u, hu_mem⟩ : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =
      hcoer.solutionOfFunctional (sturmLiouvilleLoad hf) :=
    hcoer.eq_solutionOfFunctional hu_eq
  have hstab := hcoer.norm_solutionOfFunctional_le (α := β₀ / (1 + (xr - xl) ^ 2)) (by positivity)
    (coercive_bound_sturmLiouvilleBilinH10 hβ hq hβ₀ hβ_ge hq0) (sturmLiouvilleLoad hf)
  change ‖(⟨u, hu_mem⟩ : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ≤ _
  rw [heq]
  exact (hstab.trans (div_le_div_of_nonneg_right (norm_sturmLiouvilleLoad_le hf)
    (by positivity))).trans_eq (by field_simp)

private theorem hasWeakLineDerivOn_flux_of_isSturmLiouvilleWeakSol {xl xr : ℝ} {β q f : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleWeakSol xl xr β q f u) :
    HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
      (fun x ↦ β x * W1p.gradient u x) (fun x ↦ q x * W1p.value u x - f x) 1 := by
  let Ω : Opens ℝ := ⟨Ioo xl xr, isOpen_Ioo⟩
  have : IsFiniteMeasure (volume.restrict (Ioo xl xr)) := Real.isFiniteMeasure_restrict_Ioo xl xr
  have hflux_lp : MemLp (fun x ↦ β x * W1p.gradient u x) 2 (volume.restrict (Ioo xl xr)) :=
    MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hβ (Lp.memLp (W1p.gradient u))
  have hqu_lp : MemLp (fun x ↦ q x * W1p.value u x) 2 (volume.restrict (Ioo xl xr)) :=
    MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hq (Lp.memLp (W1p.value u))
  have hflux_int : IntegrableOn (fun x ↦ β x * W1p.gradient u x) (Ioo xl xr) volume :=
    hflux_lp.integrable one_le_two
  have hrhs_int : IntegrableOn (fun x ↦ q x * W1p.value u x - f x) (Ioo xl xr) volume :=
    (hqu_lp.sub hf).integrable one_le_two
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    hflux_int.locallyIntegrableOn, hrhs_int.locallyIntegrableOn, fun φ ↦ ?_⟩
  let v := W1p.ofTestFunctionₗ volume Ω 2 φ
  have hweak_eq := hu.2 v (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
  have hv_val : (W1p.value v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] φ :=
    W1p.value_ofTestFunctionₗ_ae φ
  have hv_grad : (W1p.gradient v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
    rw [W1p.gradient_ofTestFunctionₗ]
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
    rw [hx, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
      ← inner_gradient_left (𝕜 := ℝ) (f := (φ : ℝ → ℝ)) (x := x) (y := (1 : ℝ))]
    simp [RCLike.inner_apply]
  have eL : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (β x * W1p.gradient u x) =
      ∫ x in Ioo xl xr, β x * (W1p.gradient u x * W1p.gradient v x) := by
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
    refine integral_congr_ae ?_
    filter_upwards [hv_grad] with x hx using by simp only [smul_eq_mul, hx]; ring
  have eR : ∫ x, (φ : ℝ → ℝ) x • (q x * W1p.value u x - f x) =
      (∫ x in Ioo xl xr, q x * (W1p.value u x * W1p.value v x)) -
        ∫ x in Ioo xl xr, f x * W1p.value v x := by
    rw [← setIntegral_smul_eq_integral_smul]
    have hq_int := integrable_mul_l2_top hq (W1p.value u) (W1p.value v)
    have hf_int : IntegrableOn (fun x ↦ f x * W1p.value v x) (Ioo xl xr) volume := by
      refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (W1p.value v)).congr ?_
      filter_upwards [hf.coeFn_toLp] with x hx using by
        simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    rw [← integral_sub hq_int hf_int]
    refine integral_congr_ae ?_
    filter_upwards [hv_val] with x hx using by simp only [smul_eq_mul, hx]; ring
  rw [eL, eR]
  have hsplit := integral_add
    (integrable_mul_l2_top hβ (W1p.gradient u) (W1p.gradient v))
    (integrable_mul_l2_top hq (W1p.value u) (W1p.value v))
  linarith [hweak_eq, hsplit]

/-- **Pointwise almost-everywhere Sturm–Liouville ODE identity** for an `H²(xl, xr)` weak solution.
-/
theorem sturmLiouville_ode_ae {xl xr : ℝ} {β q f : ℝ → ℝ}
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2}
    (hu : IsSturmLiouvilleWeakSol xl xr β q f (Wkp.lowerOrder 1 u)) :
    ∀ᵐ x ∂volume.restrict (Ioo xl xr),
      -β x * Wkp.iteratedGradient 1 u x 1 -
        deriv β x * W1p.gradient (Wkp.lowerOrder 1 u) x +
        q x * Wkp.value 2 u x = f x := by
  have hdβ_cont : ContinuousOn (deriv β) (Ioo xl xr) :=
    hβ_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hw_β : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩ β (deriv β) 1 := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      (hβ_cd.continuousOn.locallyIntegrableOn measurableSet_Ioo)
      (hdβ_cont.locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (((hβ_cd x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt
        one_ne_zero).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hu''_lp : MemLp (fun x ↦ Wkp.iteratedGradient 1 u x 1) 2 (volume.restrict (Ioo xl xr)) :=
    (Lp.memLp ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Ioo xl xr))
      (Wkp.iteratedGradient 1 u))).ae_eq
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
        (μ := volume.restrict (Ioo xl xr)) (p := 2) (Wkp.iteratedGradient 1 u))
  have hw_prod : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
      (fun x ↦ β x * W1p.gradient (Wkp.lowerOrder 1 u) x)
      (fun x ↦ deriv β x * W1p.gradient (Wkp.lowerOrder 1 u) x +
        β x * Wkp.iteratedGradient 1 u x 1) 1 := by
    simpa only [ContinuousLinearMap.mul_apply'] using
      hw_β.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2) (q := 2) (q' := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ENNReal.inv_two_add_inv_two.le ENNReal.inv_two_add_inv_two.le
        ENNReal.inv_two_add_inv_two.le (Wkp.hasWeakLineDerivOn_gradient_lowerOrder u)
        (fun K hK hKΩ ↦ (hβ_cd.continuousOn.mono hKΩ).memLp_restrict_of_subset_isCompact
          hK hK.isClosed.measurableSet subset_rfl 2)
        (fun K hK hKΩ ↦ (hdβ_cont.mono hKΩ).memLp_restrict_of_subset_isCompact
          hK hK.isClosed.measurableSet subset_rfl 2)
        (fun _ _ hKΩ ↦ (Lp.memLp (W1p.gradient (Wkp.lowerOrder 1 u))).mono_measure
          (Measure.restrict_mono hKΩ le_rfl))
        (fun _ _ hKΩ ↦ hu''_lp.mono_measure (Measure.restrict_mono hKΩ le_rfl))
  have hae := hw_prod.ae_eq (hasWeakLineDerivOn_flux_of_isSturmLiouvilleWeakSol hβ hq hf hu)
  rw [← Wkp.value_lowerOrder_one u]
  filter_upwards [hae] with x hx using by linarith

/-- **Solved second-derivative ODE identity** almost everywhere on `(xl, xr)` for an `H³(xl, xr)`
Sturm–Liouville weak solution (`u'' = -(β'/β) u' + (q/β) u - f/β`, Section 4). -/
theorem h3Deriv2Rep_ae_eq_of_isSturmLiouvilleWeakSol {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3}
    (hu : IsSturmLiouvilleWeakSol xl xr β q f (Wkp.firstOrder 2 u)) :
    ∀ᵐ x ∂volume.restrict (Ioo xl xr),
      h3Deriv2Rep hlr u x =
        -(deriv β x / β x) * h3Deriv1Rep hlr u x +
          (q x / β x) * h3Rep hlr u x - f x / β x := by
  have hfo : Wkp.firstOrder 2 u = Wkp.lowerOrder 1 (Wkp.lowerOrder 2 u) := by
    rw [Wkp.firstOrder_succ, Wkp.firstOrder_one]
  rw [hfo] at hu
  have hode := sturmLiouville_ode_ae hβ_cd hβ hq hf hu
  have hu0 : (Wkp.value 2 (Wkp.lowerOrder 2 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      h3Rep hlr u := by rw [← Wkp.value_succ 2 u]; exact value_ae_eq_h3Rep hlr u
  have hu1 : (W1p.gradient (Wkp.lowerOrder 1 (Wkp.lowerOrder 2 u)) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo xl xr)] h3Deriv1Rep hlr u := by
    rw [← hfo]; exact gradient_firstOrder_ae_eq_h3Deriv1Rep hlr u
  have hu2 := (value_wkpThreeSecondDerivW1p_ae u).symm.trans
    (value_wkpThreeSecondDerivW1p_ae_eq_h3Deriv2Rep hlr u)
  filter_upwards [hode, hu0, hu1, hu2, ae_restrict_mem measurableSet_Ioo]
    with x hx h0 h1 h2 hxI
  have hβ_ne : β x ≠ 0 := (hβ₀.trans_le (hβ_ge x hxI)).ne'
  rw [h0, h1, h2] at hx
  field_simp [hβ_ne]
  linarith

/-- **One-dimensional `H²` elliptic regularity** for the Sturm–Liouville Dirichlet problem on
`(xl, xr)`, with a uniform constant `C_reg > 0` depending only on `xl, xr, β, q, β₀`. -/
theorem exists_wkp_two_of_isSturmLiouvilleWeakSol {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x) :
    ∃ C_reg > 0, ∀ (g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Ioo xl xr)))
      (z : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2),
      IsSturmLiouvilleWeakSol xl xr β q g z →
      ∃ Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
        Wkp.lowerOrder 1 Z = z ∧ ‖Z‖ ≤ C_reg * ‖hg.toLp g‖ := by
  have hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  obtain ⟨Md, hMd0, hMd⟩ := exists_abs_deriv_le_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  obtain ⟨B, hB_ae⟩ := hB
  have hB_low : W1p.value (Wkp.lowerOrder 1 B) =ᵐ[volume.restrict (Ioo xl xr)] β := by
    rwa [Wkp.value_lowerOrder_one]
  have hdβ_eq := eqOn_deriv_wkp_two_of_contDiffOn hlr hβ_cd hB_ae
  have hB_grad : (W1p.gradient (Wkp.lowerOrder 1 B) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      deriv β := by
    filter_upwards [Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hlr B,
      ae_restrict_mem measurableSet_Ioo] with x hx hxI using hx.trans (hdβ_eq hxI).symm
  set Mq : ℝ := ‖hq.toLp q‖
  have hMq0 : 0 ≤ Mq := norm_nonneg _
  set C₁ : ℝ := (1 + (xr - xl) ^ 2) / β₀
  have hC₁ : 0 < C₁ := by positivity
  set C_reg : ℝ := C₁ + β₀⁻¹ * (1 + (Mq + Md) * C₁)
  refine ⟨C_reg, by positivity, fun g hg z hz ↦ ?_⟩
  have hz_norm : ‖z‖ ≤ C₁ * ‖hg.toLp g‖ :=
    norm_le_of_isSturmLiouvilleWeakSol hβ_inf hβ₀ hβ_ge hq hq0 hg hz
  have hflux_lp : MemLp (fun x ↦ β x * W1p.gradient z x) 2 (volume.restrict (Ioo xl xr)) :=
    MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hβ_inf (Lp.memLp (W1p.gradient z))
  have hqu_lp : MemLp (fun x ↦ q x * W1p.value z x) 2 (volume.restrict (Ioo xl xr)) :=
    MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hq (Lp.memLp (W1p.value z))
  obtain ⟨W_flux, hWf_val, hWf_grad⟩ := mk_w1p_of_hasWeakLineDerivOn hflux_lp (hqu_lp.sub hg)
    (hasWeakLineDerivOn_flux_of_isSturmLiouvilleWeakSol hβ_inf hq hg hz)
  obtain ⟨W_z', hWz'_val, hWz'_grad⟩ := exists_w1p_div_of_le hlr hβ₀ hWf_val hB_low hβ_ge
  have hval_eq : W1p.value W_z' = W1p.gradient z := by
    apply Lp.ext
    filter_upwards [hWz'_val, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, mul_div_cancel_left₀ _ (hβ₀.trans_le (hβ_ge x hxI)).ne']
  let D : Lp (ℝ →L[ℝ] ℝ) 2 (volume.restrict (Ioo xl xr)) :=
    (innerSL ℝ (E := ℝ)).compLpL 2 (volume.restrict (Ioo xl xr)) (W1p.gradient W_z')
  have hF₂ : HasWeakFDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
      (Wkp.iteratedGradient 0 (z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 1)) D := by
    rw [Wkp.iteratedGradient_zero (z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 1), ← hval_eq]
    refine (W1p.hasWeakFDerivOn W_z').congr_ae_deriv ?_
    change (fun x ↦ (innerSL ℝ (E := ℝ)) (W1p.gradient W_z' x)) =ᵐ[
        volume.restrict (Ioo xl xr)] D
    exact ((innerSL ℝ (E := ℝ)).coeFn_compLpL (μ := volume.restrict (Ioo xl xr)) (p := 2)
      (W1p.gradient W_z')).symm
  let Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2 := Wkp.mk 0 z D hF₂
  have hD_norm : ‖D‖ ≤ ‖W1p.gradient W_z'‖ := by
    have hinner : ‖(innerSL ℝ (E := ℝ))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
        rw [one_mul, innerSL_apply_norm]
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := volume.restrict (Ioo xl xr))
          (L := innerSL ℝ (E := ℝ))).trans hinner) (norm_nonneg _)).trans_eq (one_mul _)
  have hWz'_norm : ‖W1p.gradient W_z'‖ ≤ β₀⁻¹ * (1 + (Mq + Md) * C₁) * ‖hg.toLp g‖ := by
    let G₀ : Lp ℝ 2 (volume.restrict (Ioo xl xr)) := (Lp.memLp (hg.toLp g)).norm.toLp _
    let H₁ : Lp ℝ 2 (volume.restrict (Ioo xl xr)) := (Lp.memLp (W1p.value z)).norm.toLp _
    let H₂ : Lp ℝ 2 (volume.restrict (Ioo xl xr)) := (Lp.memLp (W1p.gradient z)).norm.toLp _
    have hG₀_n : ‖G₀‖ = ‖hg.toLp g‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
    have hH₁_n : ‖H₁‖ = ‖W1p.value z‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
    have hH₂_n : ‖H₂‖ = ‖W1p.gradient z‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
    let Bnd : Lp ℝ 2 (volume.restrict (Ioo xl xr)) :=
      β₀⁻¹ • G₀ + (β₀⁻¹ * Mq) • H₁ + (β₀⁻¹ * Md) • H₂
    have hae_le : ∀ᵐ x ∂volume.restrict (Ioo xl xr), ‖W1p.gradient W_z' x‖ ≤ ‖Bnd x‖ := by
      filter_upwards [hWz'_grad, hWf_grad, hB_grad, hg.coeFn_toLp, ae_norm_le_toLp_top hq,
        (Lp.memLp (hg.toLp g)).norm.coeFn_toLp, (Lp.memLp (W1p.value z)).norm.coeFn_toLp,
        (Lp.memLp (W1p.gradient z)).norm.coeFn_toLp,
        Lp.coeFn_add (β₀⁻¹ • G₀ + (β₀⁻¹ * Mq) • H₁) ((β₀⁻¹ * Md) • H₂),
        Lp.coeFn_add (β₀⁻¹ • G₀) ((β₀⁻¹ * Mq) • H₁),
        Lp.coeFn_smul β₀⁻¹ G₀, Lp.coeFn_smul (β₀⁻¹ * Mq) H₁, Lp.coeFn_smul (β₀⁻¹ * Md) H₂,
        ae_restrict_mem measurableSet_Ioo] with
        x h1 h2 h3 hg_ae hq_ae cG cH1 cH2 ca1 ca2 cs0 cs1 cs2 hxI
      have hβ_pos : 0 < β x := hβ₀.trans_le (hβ_ge x hxI)
      have hsimp : W1p.gradient W_z' x =
          (q x * W1p.value z x - g x - deriv β x * W1p.gradient z x) / β x := by
        rw [h1, h2, Pi.sub_apply, h3]
        field_simp [hβ_pos.ne']
      have hq_abs : |q x| ≤ Mq := by rwa [← Real.norm_eq_abs]
      have hnum : |q x * W1p.value z x - g x - deriv β x * W1p.gradient z x| ≤
          |g x| + Mq * |W1p.value z x| + Md * |W1p.gradient z x| := by
        have hq_mul : |q x * W1p.value z x| ≤ Mq * |W1p.value z x| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq_abs (abs_nonneg _)
        have hd_mul : |deriv β x * W1p.gradient z x| ≤ Md * |W1p.gradient z x| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hMd x hxI) (abs_nonneg _)
        have ht1 := abs_sub (q x * W1p.value z x - g x) (deriv β x * W1p.gradient z x)
        have ht2 := abs_sub (q x * W1p.value z x) (g x)
        linarith
      have hdiv : ‖W1p.gradient W_z' x‖ ≤
          β₀⁻¹ * |g x| + (β₀⁻¹ * Mq) * |W1p.value z x| + (β₀⁻¹ * Md) * |W1p.gradient z x| := by
        rw [hsimp, Real.norm_eq_abs, abs_div, abs_of_pos hβ_pos]
        exact (div_le_div₀ (by positivity) hnum hβ₀ (hβ_ge x hxI)).trans_eq (by ring)
      have hBnd_eq : Bnd x =
          β₀⁻¹ * |g x| + (β₀⁻¹ * Mq) * |W1p.value z x| + (β₀⁻¹ * Md) * |W1p.gradient z x| := by
        change ((β₀⁻¹ • G₀ + (β₀⁻¹ * Mq) • H₁) + (β₀⁻¹ * Md) • H₂) x = _
        rw [ca1, Pi.add_apply, ca2, Pi.add_apply, cs0, cs1, cs2, Pi.smul_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, cG, cH1, cH2, hg_ae,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hBnd_nn : 0 ≤ Bnd x := by rw [hBnd_eq]; positivity
      rw [Real.norm_of_nonneg hBnd_nn, hBnd_eq]
      exact hdiv
    have h1 := Lp.norm_le_norm_of_ae_le hae_le
    have h2 : ‖Bnd‖ ≤ β₀⁻¹ * ‖hg.toLp g‖ + (β₀⁻¹ * Mq) * ‖W1p.value z‖ +
        (β₀⁻¹ * Md) * ‖W1p.gradient z‖ := by
      have ht1 := norm_add_le (β₀⁻¹ • G₀ + (β₀⁻¹ * Mq) • H₁) ((β₀⁻¹ * Md) • H₂)
      have ht2 := norm_add_le (β₀⁻¹ • G₀) ((β₀⁻¹ * Mq) • H₁)
      have hs0 : ‖β₀⁻¹ • G₀‖ = β₀⁻¹ * ‖hg.toLp g‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hG₀_n]
      have hs1 : ‖(β₀⁻¹ * Mq) • H₁‖ = (β₀⁻¹ * Mq) * ‖W1p.value z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hH₁_n]
      have hs2 : ‖(β₀⁻¹ * Md) • H₂‖ = (β₀⁻¹ * Md) * ‖W1p.gradient z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hH₂_n]
      linarith
    have hvz' := mul_le_mul_of_nonneg_left ((W1p.norm_value_le z).trans hz_norm)
      (by positivity : 0 ≤ β₀⁻¹ * Mq)
    have hgz' := mul_le_mul_of_nonneg_left ((W1p.norm_gradient_le z).trans hz_norm)
      (by positivity : 0 ≤ β₀⁻¹ * Md)
    linarith
  refine ⟨Z, Wkp.lowerOrder_mk 0 z D hF₂, ?_⟩
  have hZ_le := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 Z
  rw [Wkp.lowerOrder_mk 0 z D hF₂, Wkp.iteratedGradient_mk 0 z D hF₂] at hZ_le
  exact (hZ_le.trans (add_le_add hz_norm (hD_norm.trans hWz'_norm))).trans_eq (by ring)

/-- **Classical-to-weak Sturm–Liouville bridge**: if `u ∈ C²([xl, xr])` satisfies `u xl = 0`,
`u xr = 0`, `β ∈ C¹([xl, xr])`, `q ∈ C([xl, xr])`, and
`f x = -deriv (fun t ↦ β t * deriv u t) x + q x * u x` for all `x ∈ (xl, xr)`, then any
`H¹(xl, xr)` class `u_w1p` agreeing almost everywhere with `u` satisfies
`IsSturmLiouvilleWeakSol xl xr β q f u_w1p`. -/
theorem isSturmLiouvilleWeakSol_of_contDiffOn {xl xr : ℝ} (hlr : xl < xr)
    {u β q f : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Icc xl xr))
    (huxl : u xl = 0) (huxr : u xr = 0)
    (hβ : ContDiffOn ℝ 1 β (Icc xl xr)) (hq : ContinuousOn q (Icc xl xr))
    (hf : ∀ x ∈ Ioo xl xr, f x = -deriv (fun t ↦ β t * deriv u t) x + q x * u x)
    {u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu_ae : (W1p.value u_w1p : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] u) :
    IsSturmLiouvilleWeakSol xl xr β q f u_w1p := by
  have huniq_Icc := uniqueDiffOn_Icc hlr
  have hu1 : ContDiffOn ℝ 1 u (Icc xl xr) := hu.of_le (by norm_num)
  have hrep_u : W1p.intervalRepresentativeL hlr u_w1p =
      ⟨fun t : Icc xl xr ↦ u t, hu.continuousOn.domRestrict⟩ := by
    apply (W1p.intervalRepresentativeL_eq_iff hlr _ _).2
    filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rwa [projIcc_of_mem hlr.le (Ioo_subset_Icc_self hxI)]
  have hu_mem : u_w1p ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 := by
    rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hlr,
      W1p.intervalTraceL_apply, hrep_u]
    exact Prod.ext huxl huxr
  have hdu_eq : EqOn (derivWithin u (Icc xl xr)) (deriv u) (Ioo xl xr) := fun x hx ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hw_u : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩ u (deriv u) 1 := by
    have hdu_cont : ContinuousOn (deriv u) (Ioo xl xr) :=
      (hu1.continuousOn_derivWithin huniq_Icc le_rfl).mono Ioo_subset_Icc_self |>.congr hdu_eq.symm
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((hu.continuousOn.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      (hdu_cont.locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (((hu1 x (Ioo_subset_Icc_self hx)).contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt
        one_ne_zero).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hgrad_u_ae : (W1p.gradient u_w1p : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] deriv u := by
    have hw1 : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
        (W1p.value u_w1p) (W1p.gradient u_w1p) 1 := by
      simpa using (W1p.hasWeakFDerivOn u_w1p).hasWeakLineDerivOn (1 : ℝ)
    exact (hw1.congr_ae hu_ae).ae_eq hw_u
  let flux : ℝ → ℝ := fun t ↦ β t * derivWithin u (Icc xl xr) t
  have hflux_cd : ContDiffOn ℝ 1 flux (Icc xl xr) :=
    hβ.mul (hu.derivWithin huniq_Icc (m := 1) (by norm_num))
  have hflux_eq : EqOn flux (fun t ↦ β t * deriv u t) (Ioo xl xr) := fun x hx ↦ by
    simp only [flux, hdu_eq hx]
  have hdflux_eq : EqOn (derivWithin flux (Icc xl xr))
      (deriv fun t ↦ β t * deriv u t) (Ioo xl xr) := fun x hx ↦ by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦ hflux_eq ht).deriv_eq
  have hflux_lp : MemLp flux 2 (volume.restrict (Ioo xl xr)) :=
    hflux_cd.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hdflux_lp : MemLp (derivWithin flux (Icc xl xr)) 2 (volume.restrict (Ioo xl xr)) :=
    (hflux_cd.continuousOn_derivWithin huniq_Icc le_rfl).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hw_flux : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
      flux (derivWithin flux (Icc xl xr)) 1 := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((hflux_cd.continuousOn.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      (((hflux_cd.continuousOn_derivWithin huniq_Icc le_rfl).mono
        Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (((hflux_cd x (Ioo_subset_Icc_self hx)).contDiffAt
        (Icc_mem_nhds hx.1 hx.2)).differentiableAt
          one_ne_zero).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  obtain ⟨W_flux, hWf_val, hWf_grad⟩ := mk_w1p_of_hasWeakLineDerivOn hflux_lp hdflux_lp hw_flux
  have hrep_flux : W1p.intervalRepresentativeL hlr W_flux =
      ⟨fun t : Icc xl xr ↦ flux t, hflux_cd.continuousOn.domRestrict⟩ := by
    apply (W1p.intervalRepresentativeL_eq_iff hlr _ _).2
    filter_upwards [hWf_val, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rwa [projIcc_of_mem hlr.le (Ioo_subset_Icc_self hxI)]
  refine ⟨hu_mem, fun v hv ↦ ?_⟩
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hlr W_flux v
  rw [W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr hv, Prod.fst_zero, Prod.snd_zero,
    mul_zero, mul_zero, sub_self, zero_sub, intervalIntegral.integral_of_le hlr.le,
    integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hlr.le,
    integral_Ioc_eq_integral_Ioo] at hibp
  have hL_eq : (∫ x in Ioo xl xr, β x * (W1p.gradient u_w1p x * W1p.gradient v x)) =
      ∫ t in Ioo xl xr, W1p.intervalRepresentativeL hlr W_flux (projIcc xl xr hlr.le t) *
        W1p.gradient v t := by
    refine integral_congr_ae ?_
    filter_upwards [hgrad_u_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hrep_flux, projIcc_of_mem hlr.le (Ioo_subset_Icc_self hxI)]
    change β x * (W1p.gradient u_w1p x * W1p.gradient v x) = flux x * W1p.gradient v x
    rw [hx, hflux_eq hxI]; ring
  have hR_eq : (∫ t in Ioo xl xr, W1p.gradient W_flux t *
      W1p.intervalRepresentativeL hlr v (projIcc xl xr hlr.le t)) =
      ∫ x in Ioo xl xr, deriv (fun t ↦ β t * deriv u t) x * W1p.value v x := by
    refine integral_congr_ae ?_
    filter_upwards [hWf_grad, W1p.value_ae_eq_intervalRepresentativeL hlr v,
      ae_restrict_mem measurableSet_Ioo] with x hx hvx hxI
    rw [hx, hdflux_eq hxI, hvx]
  have hQ_eq : (∫ x in Ioo xl xr, q x * (W1p.value u_w1p x * W1p.value v x)) =
      ∫ x in Ioo xl xr, q x * u x * W1p.value v x := by
    refine integral_congr_ae ?_
    filter_upwards [hu_ae] with x hx using by rw [hx]; ring
  have hβ_inf : MemLp β ∞ (volume.restrict (Ioo xl xr)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ.continuousOn
    refine memLp_top_of_bound
      ((hβ.continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hM x (Ioo_subset_Icc_self hx)
  have hq_inf : MemLp q ∞ (volume.restrict (Ioo xl xr)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
    refine memLp_top_of_bound
      ((hq.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hM x (Ioo_subset_Icc_self hx)
  have hd_int : IntegrableOn (fun x ↦ deriv (fun t ↦ β t * deriv u t) x * W1p.value v x)
      (Ioo xl xr) volume := by
    have h1 : MemLp (deriv fun t ↦ β t * deriv u t) 2 (volume.restrict (Ioo xl xr)) :=
      hdflux_lp.ae_eq (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
                          exact hdflux_eq hx)
    refine (L2.integrable_inner (𝕜 := ℝ) (h1.toLp _) (W1p.value v)).congr ?_
    filter_upwards [h1.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  have hqu_int : IntegrableOn (fun x ↦ q x * u x * W1p.value v x) (Ioo xl xr) volume := by
    refine (integrable_mul_l2_top hq_inf (W1p.value u_w1p) (W1p.value v)).congr ?_
    filter_upwards [hu_ae] with x hx
    rw [hx]; ring
  have hnd_int : IntegrableOn (fun x ↦ -(deriv (fun t ↦ β t * deriv u t) x * W1p.value v x))
      (Ioo xl xr) volume := hd_int.neg
  rw [integral_add (integrable_mul_l2_top hβ_inf (W1p.gradient u_w1p) (W1p.gradient v))
    (integrable_mul_l2_top hq_inf (W1p.value u_w1p) (W1p.value v)),
    hL_eq, hibp, hR_eq, hQ_eq, ← MeasureTheory.integral_neg, ← integral_add hnd_int hqu_int]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [hf x hx]; ring

/-- Existential classical-to-weak Sturm–Liouville constructor lifting `u ∈ C²([xl, xr])` with
`u xl = 0` and `u xr = 0` directly to a weak solution `u_w1p ∈ H¹₀(xl, xr)`. -/
theorem exists_isSturmLiouvilleWeakSol_of_contDiffOn {xl xr : ℝ} (hlr : xl < xr)
    {u β q f : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Icc xl xr))
    (huxl : u xl = 0) (huxr : u xr = 0)
    (hβ : ContDiffOn ℝ 1 β (Icc xl xr)) (hq : ContinuousOn q (Icc xl xr))
    (hf : ∀ x ∈ Ioo xl xr, f x = -deriv (fun t ↦ β t * deriv u t) x + q x * u x) :
    ∃ u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      (W1p.value u_w1p : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] u ∧
      (W1p.gradient u_w1p : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] deriv u ∧
      IsSturmLiouvilleWeakSol xl xr β q f u_w1p := by
  have hu1 : ContDiffOn ℝ 1 u (Icc xl xr) := hu.of_le (by norm_num)
  have hdu_eq : EqOn (derivWithin u (Icc xl xr)) (deriv u) (Ioo xl xr) := fun x hx ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hu_lp : MemLp u 2 (volume.restrict (Ioo xl xr)) :=
    hu.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hdu_lp : MemLp (deriv u) 2 (volume.restrict (Ioo xl xr)) :=
    ((hu1.continuousOn_derivWithin (uniqueDiffOn_Icc hlr) le_rfl)
      |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2).ae_eq
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hdu_eq hx)
  have hw_u : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩ u (deriv u) 1 := by
    have hdu_cont : ContinuousOn (deriv u) (Ioo xl xr) :=
      ((hu1.continuousOn_derivWithin (uniqueDiffOn_Icc hlr) le_rfl).mono
        Ioo_subset_Icc_self).congr hdu_eq.symm
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((hu.continuousOn.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      (hdu_cont.locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (((hu1 x (Ioo_subset_Icc_self hx)).contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt
        one_ne_zero).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  obtain ⟨u_w1p, hu_val, hu_grad⟩ := mk_w1p_of_hasWeakLineDerivOn hu_lp hdu_lp hw_u
  exact ⟨u_w1p, hu_val, hu_grad,
    isSturmLiouvilleWeakSol_of_contDiffOn hlr hu huxl huxr hβ hq hf hu_val⟩

end SturmLiouvilleWeakForm

end Papers.arxiv_2108_06627

end
